module

public import WordRAM.Module
public import Mathlib.Data.List.Nodup
public meta import Lean
import MinorDecomp.Wram.FastArithHook

/-!
# General Word-RAM module linking automation (`LinkAuto`)

Provides zero-axiom, low-node, fast-kernel building blocks for linking Word-RAM `Module`s:

1. **`placed_get_at` and `get_proc h "name"`:** looks up `"name"` in `h : m.Placed p idx` at
   elaboration time, infers the procedure body `b` automatically (eliminating the duplicated
   `(b := fun idx => ...)` specification in every `*_meets` proof), and emits an `O(1)`-node
   `rfl` proof via `List.mem_of_getElem?` instead of an `O(k²)` `List.Mem.tail` chain.
2. **`concatMods` / `placed_concatMods_at` / `concatMods_noRand`:** flat `List (Module α)`
   composition with `O(1)` submodule placement extraction (`rfl`) instead of `k`-way nested `++`
   and `simp` rewrites.
3. **`ByteTrie` and `fast_string_nodup`:** proves `L.Nodup` for concrete `List String` module name
   lists by synthesizing a byte-level trie `t : ByteTrie` at elaboration time and checking
   `checkSeq (L.map fun s => t.eval s.toByteArray.data.toList) 0 = true` by `rfl`. This evaluates
   each string once (`O(N)`) instead of pairwise (`O(N²)`), speeding up kernel checking of large
   module `Nodup` proofs by more than 10×.
4. **`listNoBytePrefixes` / `nodup_prefixed_chain`:** `O(N)` byte-level prefix exclusion for
   disjointness between a base module name list and prefixed name lists `l.map (p ++ ·)`,
   avoiding UTF-8 `String.toList` decoding in the kernel.
-/

@[expose] public section

namespace MinorDecomp.Wram

open WordRAM

/-! ## Section 1: `O(1)` indexed lookup from `Module.Placed` -/

/-- Extract `p.procs[idx n]? = some (b idx)` from `h : m.Placed p idx` using the index `k` in
`m.procs`, so the membership proof is a single `rfl` (`O(1)` proof-term nodes). -/
theorem placed_get_at {α : Type} {m : WordRAM.Module α} {p : Program} {idx : α → ℕ}
    (h : m.Placed p idx) (k : ℕ) {n : α} {b : (α → ℕ) → Stmt}
    (hk : m.procs[k]? = some (n, b)) :
    p.procs[idx n]? = some (b idx) :=
  h.get (List.mem_of_getElem? hk)

/-- Extract `p.procs[idx n]? = some s` from `h : m.Placed p idx` for a closed procedure body `s`. -/
theorem placed_get_const_at {α : Type} {m : WordRAM.Module α} {p : Program} {idx : α → ℕ}
    (h : m.Placed p idx) (k : ℕ) {n : α} {s : Stmt}
    (hk : m.procs[k]? = some (n, fun _ => s)) :
    p.procs[idx n]? = some s :=
  h.get (List.mem_of_getElem? hk)

/-! ## Section 2: Flat module concatenation `concatMods` -/

/-- Concatenate a list of modules into a single module. -/
def concatMods {α : Type} (ms : List (WordRAM.Module α)) : WordRAM.Module α :=
  ⟨ms.flatMap WordRAM.Module.procs⟩

theorem concatMods_noRand {α : Type} {ms : List (WordRAM.Module α)}
    (h : ∀ m ∈ ms, m.NoRand) : (concatMods ms).NoRand := by
  intro q hq idx
  rw [concatMods, List.mem_flatMap] at hq
  obtain ⟨m, hm, hqm⟩ := hq
  exact h m hm q hqm idx

theorem placed_concatMods_mem {α : Type} {ms : List (WordRAM.Module α)} {p : Program} {idx : α → ℕ}
    (h : (concatMods ms).Placed p idx) {m : WordRAM.Module α} (hm : m ∈ ms) :
    m.Placed p idx :=
  fun n b hq => h n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)

/-- Extract `m.Placed p idx` for the `k`-th module in `concatMods ms` in `O(1)` nodes (`rfl`). -/
theorem placed_concatMods_at {α : Type} {ms : List (WordRAM.Module α)} {p : Program} {idx : α → ℕ}
    (h : (concatMods ms).Placed p idx) (k : ℕ) {m : WordRAM.Module α} (hk : ms[k]? = some m) :
    m.Placed p idx :=
  placed_concatMods_mem h (List.mem_of_getElem? hk)

theorem concatMods_names {α : Type} (ms : List (WordRAM.Module α)) :
    (concatMods ms).names = ms.flatMap WordRAM.Module.names := by
  simp only [concatMods, WordRAM.Module.names, List.map_flatMap]
  rfl

theorem mem_concatMods_names_at {α : Type} {ms : List (WordRAM.Module α)} (k : ℕ)
    {m : WordRAM.Module α} (hk : ms[k]? = some m) {n : α} (hn : n ∈ m.names) :
    n ∈ (concatMods ms).names := by
  rw [concatMods_names, List.mem_flatMap]
  exact ⟨m, List.mem_of_getElem? hk, hn⟩

/-! ## Section 3: `O(N)` byte-trie `Nodup` certification for `List String` -/

/-- A binary decision trie over the UTF-8 bytes of a `String`. -/
inductive ByteTrie where
  | leaf (val : ℕ)
  | splitHead (mid : ℕ) (lo hi : ByteTrie)
  | drop (n : ℕ) (next : ByteTrie)
  deriving Inhabited

/-- Evaluate a `ByteTrie` on a byte list in a single forward pass. -/
def ByteTrie.eval : List UInt8 → ByteTrie → ℕ
  | _, .leaf v => v
  | bs, .splitHead mid lo hi =>
      let b := match bs with | [] => 0 | x :: _ => x.toNat
      if Nat.blt b mid then lo.eval bs else hi.eval bs
  | bs, .drop n next => next.eval (bs.drop n)

/-- Verify that a list of natural numbers equals `[k, k+1, ...]`. -/
def checkSeq : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, i => x == i && checkSeq xs (i + 1)

theorem checkSeq_eq_range' : ∀ (l : List ℕ) (k : ℕ), checkSeq l k = true → l = List.range' k l.length
  | [], _, _ => rfl
  | x :: xs, k, h => by
    simp only [checkSeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, List.length_cons, List.range'_succ]
    exact congrArg (k :: ·) (checkSeq_eq_range' xs (k + 1) h.2)

/-- Certify `L.Nodup` in `O(N)` kernel time via a `ByteTrie` mapping `L[i] ↦ i`. -/
theorem nodup_of_byteTrie {L : List String} (t : ByteTrie)
    (h : checkSeq (L.map fun s => t.eval s.toByteArray.data.toList) 0 = true) : L.Nodup :=
  List.Nodup.of_map (fun s => t.eval s.toByteArray.data.toList)
    (checkSeq_eq_range' _ 0 h ▸ List.nodup_range')

/-! ## Section 4: `O(N)` byte-level prefix exclusion for renamed modules -/

/-- Check whether `pref` is a byte-list prefix of `bs`. -/
def byteListHasPrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => p == b && byteListHasPrefix ps bs

theorem byteListHasPrefix_append (ps bs : List UInt8) :
    byteListHasPrefix ps (ps ++ bs) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [byteListHasPrefix, ih]

/-- Check that `bs` does not start with any byte-prefix in `prefs`. -/
def bytesNotInPrefixes (prefs : List (List UInt8)) (bs : List UInt8) : Bool :=
  prefs.all fun p => !byteListHasPrefix p bs

/-- Check that no string in `L` starts with any byte-prefix in `prefs`. -/
def listNoBytePrefixes (prefs : List (List UInt8)) (L : List String) : Bool :=
  L.all fun s => bytesNotInPrefixes prefs s.toByteArray.data.toList

theorem ne_append_of_byteListHasPrefix_false {p s t : String}
    (h : byteListHasPrefix p.toByteArray.data.toList s.toByteArray.data.toList = false) :
    s ≠ p ++ t := by
  intro heq
  subst heq
  have happ : (p ++ t).toByteArray.data.toList =
      p.toByteArray.data.toList ++ t.toByteArray.data.toList := by
    simp [String.toByteArray_append, ByteArray.data_append, Array.toList_append]
  rw [happ, byteListHasPrefix_append] at h
  exact Bool.noConfusion h

theorem forall_ne_append_of_listNoBytePrefixes {prefs : List (List UInt8)} {L : List String}
    (hall : listNoBytePrefixes prefs L = true) {p : String}
    (hp : p.toByteArray.data.toList ∈ prefs) :
    ∀ s ∈ L, ∀ t : String, s ≠ p ++ t := by
  intro s hs t
  have h1 : bytesNotInPrefixes prefs s.toByteArray.data.toList = true :=
    List.all_eq_true.mp hall s hs
  have h2 : (!byteListHasPrefix p.toByteArray.data.toList s.toByteArray.data.toList) = true :=
    List.all_eq_true.mp h1 _ hp
  have h3 : byteListHasPrefix p.toByteArray.data.toList s.toByteArray.data.toList = false := by
    cases hb : byteListHasPrefix p.toByteArray.data.toList s.toByteArray.data.toList
    · rfl
    · simp [hb] at h2
  exact ne_append_of_byteListHasPrefix_false h3

theorem rename_ne_of_prefix_byte_ne {p₁ p₂ a b : String}
    (h : byteListHasPrefix p₁.toByteArray.data.toList p₂.toByteArray.data.toList = false ∧
         byteListHasPrefix p₂.toByteArray.data.toList p₁.toByteArray.data.toList = false) :
    p₁ ++ a ≠ p₂ ++ b := by
  intro heq
  have happ := congrArg (fun x => x.toByteArray.data.toList) heq
  simp only [String.toByteArray_append, ByteArray.data_append, Array.toList_append] at happ
  rcases List.append_eq_append_iff.mp happ with ⟨c, h1, _⟩ | ⟨c, h1, _⟩
  · rw [h1, byteListHasPrefix_append] at h; exact Bool.noConfusion h.1
  · rw [h1, byteListHasPrefix_append] at h; exact Bool.noConfusion h.2

/-- Prefix concatenation `p ++ ·` is injective on `String`. -/
theorem string_append_right_injective (p : String) : Function.Injective (p ++ ·) := fun a b h => by
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact String.ext this

/-- `Nodup` of `base ++ (ps.flatMap fun (p, ls) => ls.map (p ++ ·))` where each `ls` is `Nodup`,
the prefixes `p` are mutually prefix-free, and no element of `base` starts with any `p`. -/
theorem nodup_prefixed_chain {base : List String} {ps : List (String × List String)}
    (hbase : base.Nodup)
    (hls : ∀ pl ∈ ps, pl.2.Nodup)
    (hnoPref : listNoBytePrefixes (ps.map fun pl => pl.1.toByteArray.data.toList) base = true)
    (hpairs : (ps.map Prod.fst).Pairwise fun p₁ p₂ =>
      byteListHasPrefix p₁.toByteArray.data.toList p₂.toByteArray.data.toList = false ∧
      byteListHasPrefix p₂.toByteArray.data.toList p₁.toByteArray.data.toList = false) :
    (base ++ ps.flatMap fun pl => pl.2.map (pl.1 ++ ·)).Nodup := by
  rw [List.nodup_append]
  refine ⟨hbase, ?_, ?_⟩
  · clear hbase hnoPref
    induction ps with
    | nil => exact List.nodup_nil
    | cons pl rest ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      simp only [List.map_cons, List.pairwise_cons] at hpairs
      refine ⟨(hls pl (List.mem_cons_self ..)).map (string_append_right_injective pl.1),
        ih (fun q hq => hls q (List.mem_cons_of_mem _ hq)) hpairs.2, ?_⟩
      intro a ha b hb
      rw [List.mem_map] at ha
      obtain ⟨sa, _, rfl⟩ := ha
      rw [List.mem_flatMap] at hb
      obtain ⟨q, hq, hb'⟩ := hb
      rw [List.mem_map] at hb'
      obtain ⟨sb, _, rfl⟩ := hb'
      exact rename_ne_of_prefix_byte_ne (hpairs.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
  · intro a ha b hb
    rw [List.mem_flatMap] at hb
    obtain ⟨pl, hpl, hb'⟩ := hb
    rw [List.mem_map] at hb'
    obtain ⟨t, _, rfl⟩ := hb'
    exact forall_ne_append_of_listNoBytePrefixes hnoPref
      (List.mem_map.mpr ⟨pl, hpl, rfl⟩) a ha t

end MinorDecomp.Wram

/-! ## Section 5: Meta elaborators `get_proc` and `fast_string_nodup` -/

public meta section

namespace MinorDecomp.Wram.Meta

open Lean Elab Term Tactic Meta

/-- Walk a `List (α × ((α → ℕ) → Stmt))` expression (reducing `whnf` at each step) to find the
index `k` and body expression `b` of entry named `targetName`. -/
partial def findProcInList (procs : Expr) (targetName : String) (k : ℕ) :
    MetaM (Option (ℕ × Expr)) := do
  let e ← whnf procs
  if e.isAppOfArity ``List.nil 1 then
    return none
  if e.isAppOfArity ``List.cons 3 then
    let entry ← whnf (e.getArg! 1)
    if entry.isAppOfArity ``Prod.mk 4 then
      let nameExpr ← whnf (entry.getArg! 2)
      match nameExpr with
      | .lit (.strVal s) =>
        if s == targetName then
          return some (k, entry.getArg! 3)
      | _ => pure ()
    return ← findProcInList (e.getArg! 2) targetName (k + 1)
  return none

/-- `get_proc h "name"` extracts `p.procs[idx "name"]? = some (b idx)` from `h : m.Placed p idx`
without repeating the body `b` or running `mem_step`. Produces an `O(1)`-node `rfl` proof. -/
elab "get_proc " h:term:max s:str : term => do
  let hExpr ← elabTerm h none
  let hTy ← instantiateMVars (← inferType hExpr)
  let hTy ← if hTy.isAppOfArity ``WordRAM.Module.Placed 4 then pure hTy
            else withTransparency .reducible (whnf hTy)
  unless hTy.isAppOfArity ``WordRAM.Module.Placed 4 do
    throwError "get_proc: expected `Module.Placed`, got {hTy}"
  let α := hTy.getArg! 0
  let m := hTy.getArg! 1
  let p := hTy.getArg! 2
  let idx := hTy.getArg! 3
  let targetName := s.getString
  let procsExpr := mkApp2 (mkConst ``WordRAM.Module.procs) α m
  let some (k, bodyExpr) ← findProcInList procsExpr targetName 0
    | throwError "get_proc: procedure \"{targetName}\" not found in module {m}"
  let nameLit := mkStrLit targetName
  let kLit := mkNatLit k
  let idxFnTy ← mkArrow α (mkConst ``Nat)
  let bodyTy ← mkArrow idxFnTy (mkConst ``WordRAM.Stmt)
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) α bodyTy
  let optTy := mkApp (mkConst ``Option [0]) pairTy
  let somePair := mkApp2 (mkConst ``Option.some [0]) pairTy
    (mkApp4 (mkConst ``Prod.mk [0, 0]) α bodyTy nameLit bodyExpr)
  let reflProof := mkApp2 (mkConst ``Eq.refl [1]) optTy somePair
  return mkAppN (mkConst ``MinorDecomp.Wram.placed_get_at)
    #[α, m, p, idx, hExpr, kLit, nameLit, bodyExpr, reflProof]

/-- Build a balanced single-pass `ByteTrie` separating all `(bytes, idx)` pairs. -/
partial def buildByteTrie (items : Array (List UInt8 × ℕ)) :
    MinorDecomp.Wram.ByteTrie :=
  if items.size ≤ 1 then
    if items.size = 1 then .leaf items[0]!.2 else .leaf 0
  else
    let rec commonPref (acc : ℕ) (rem : Array (List UInt8 × ℕ)) :
        ℕ × Array (List UInt8 × ℕ) :=
      let heads := rem.map fun p => match p.1 with | [] => 0 | b :: _ => b.toNat
      let minH := heads.foldl Nat.min heads[0]!
      let maxH := heads.foldl Nat.max heads[0]!
      if minH == maxH && minH != 0 then
        commonPref (acc + 1) (rem.map fun p => (p.1.tail, p.2))
      else
        (acc, rem)
    let (skip, rem) := commonPref 0 items
    let heads := rem.map fun p => match p.1 with | [] => 0 | b :: _ => b.toNat
    let minH := heads.foldl Nat.min heads[0]!
    let maxH := heads.foldl Nat.max heads[0]!
    let node :=
      if minH < maxH then
        let mid := (minH + maxH + 1) / 2
        let lo := rem.filter fun p => (match p.1 with | [] => 0 | b :: _ => b.toNat) < mid
        let hi := rem.filter fun p => !((match p.1 with | [] => 0 | b :: _ => b.toNat) < mid)
        MinorDecomp.Wram.ByteTrie.splitHead mid (buildByteTrie lo) (buildByteTrie hi)
      else
        MinorDecomp.Wram.ByteTrie.leaf rem[0]!.2
    if skip > 0 then MinorDecomp.Wram.ByteTrie.drop skip node else node

def byteTrieToExpr : MinorDecomp.Wram.ByteTrie → Expr
  | .leaf v => mkApp (mkConst ``MinorDecomp.Wram.ByteTrie.leaf) (mkNatLit v)
  | .splitHead mid lo hi =>
      mkApp3 (mkConst ``MinorDecomp.Wram.ByteTrie.splitHead) (mkNatLit mid)
        (byteTrieToExpr lo) (byteTrieToExpr hi)
  | .drop n next =>
      mkApp2 (mkConst ``MinorDecomp.Wram.ByteTrie.drop) (mkNatLit n) (byteTrieToExpr next)

partial def extractStringList (e : Expr) : MetaM (Option (Array String)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf (e.getArg! 1)
    let some s := (match hd with | .lit (.strVal s) => some s | _ => none) | return none
    let some tl ← extractStringList (e.getArg! 2) | return none
    return some (#[s] ++ tl)
  return none

/-- Prove `L.Nodup` for any concrete `L : List String` (including `m.names` for a concrete module)
in `O(N)` kernel time using `nodup_of_byteTrie`. -/
elab "fast_string_nodup" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some L := (if target.isAppOfArity ``List.Nodup 2 then some (target.getArg! 1) else none)
    | throwError "fast_string_nodup: goal must be `L.Nodup`, got {target}"
  let some strs ← extractStringList L
    | throwError "fast_string_nodup: could not reduce list to concrete string literals"
  let mut seen : Std.HashSet String := {}
  for s in strs do
    if seen.contains s then
      throwError "fast_string_nodup: duplicate string \"{s}\" in list"
    seen := seen.insert s
  let items := strs.mapIdx fun i s => (s.toByteArray.data.toList, i)
  let tree := buildByteTrie items
  let reflProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  goal.assign (mkApp3 (mkConst ``MinorDecomp.Wram.nodup_of_byteTrie) L (byteTrieToExpr tree) reflProof)

/-- Assign `Eq.refl true` directly to a `b = true` goal so the kernel reduces it without
elaborator `maxRecDepth` limits (zero custom axioms; checked purely by the Lean kernel). -/
elab "kernel_bool_rfl" : tactic => do
  let goal ← getMainGoal
  let reflProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  goal.assign reflProof

end MinorDecomp.Wram.Meta
