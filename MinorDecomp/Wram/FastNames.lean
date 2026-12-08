module

public import WordRAM.Module
public import Mathlib.Data.List.Nodup
import Lean

/-!
# Fast kernel-checked proofs for `Module String` name side conditions (`FastNames`)

In Lean 4, comparing `String` literals via `decide` or `String.toByteArray` forces the kernel to
run UTF-8 encoding (`List.flatMap String.utf8EncodeChar ...`) on every string literal (~13–85 ms
per name). Instead, comparing a `String` literal with `String.ofList [Char.ofNat c₀, …]` uses the
kernel's built-in literal unfolding with zero UTF-8 computation.

Packing each ASCII procedure name as a single little-endian base-128 natural number (`encodeAscii`)
and unpacking it with native GMP `Nat.mod`/`Nat.div` (`natToChars`) gives:
* small proof terms (~6×–10× smaller than explicit `List (List Char)` witnesses);
* ~50× faster kernel verification than `decide` and ~7×–8× faster than byte-array tries/keys;
* single-pass `Nat.mod` prefix exclusion, exact-target exclusion, head-character checks,
  disjointness, and `getD` checks;
* zero-unfolding `rfl` `getElem?` proofs for `∈`, permutation/subset, and `CallsForward`.
-/

namespace MinorDecomp.Wram.FastNames

@[expose] public section

/-! ## Base-128 ASCII packing and unpacking -/

/-- Unpack a little-endian base-128 natural number into a `List Char`, using `fuel` steps and
native `Nat.mod`/`Nat.div` (no typeclass projections in the kernel). -/
def natToChars : ℕ → ℕ → List Char
  | 0, _ => []
  | fuel + 1, n =>
    match Nat.beq n 0 with
    | true => []
    | false => Char.ofNat (Nat.mod n 128) :: natToChars fuel (Nat.div n 128)

/-- Unpack a list of base-128 codes into `List String`. -/
def natsToStrs (fuel : ℕ) : List ℕ → List String
  | [] => []
  | n :: r => String.ofList (natToChars fuel n) :: natsToStrs fuel r

/-- Balanced binary search tree mapping packed `Nat` codes to their list indices. -/
inductive NatBST where
  | empty
  | node (k : ℕ) (v : ℕ) (lo hi : NatBST)
  deriving Inhabited

/-- Lookup in a `NatBST` using native `Nat.beq` and `Nat.blt`. -/
def bstLookup : NatBST → ℕ → ℕ
  | .empty, _ => 0
  | .node k v lo hi, key =>
    match Nat.beq key k with
    | true => v
    | false =>
      match Nat.blt key k with
      | true => bstLookup lo key
      | false => bstLookup hi key

/-- Verify that every code `n` satisfies `n < bound` and maps via `t` to its sequential index. -/
def checkCodesNodup (bound : ℕ) (t : NatBST) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, n :: ns =>
    match Nat.blt n bound with
    | false => false
    | true =>
      match Nat.beq (bstLookup t n) i with
      | true => checkCodesNodup bound t (i + 1) ns
      | false => false

/-- Check that `n` avoids every `(128 ^ k, pCode)` prefix pair via `Nat.mod`. -/
def checkNoPrefixesOne (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (pow128, pCode) :: rest =>
    match Nat.beq (Nat.mod n pow128) pCode with
    | true => false
    | false => checkNoPrefixesOne n rest

/-- Check that all codes in `ns` avoid every `(128 ^ k, pCode)` prefix pair. -/
def checkNoPrefixes (pfxs : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    match checkNoPrefixesOne n pfxs with
    | true => checkNoPrefixes pfxs ns
    | false => false

/-- Check that `n` is distinct from every forbidden target code. -/
def checkNoTargetsOne (n : ℕ) : List ℕ → Bool
  | [] => true
  | t :: rest =>
    match Nat.beq n t with
    | true => false
    | false => checkNoTargetsOne n rest

/-- Check that all codes in `ns` are `< bound`, avoid all target codes, and avoid all prefixes. -/
def checkAvoids (bound : ℕ) (targets : List ℕ) (pfxs : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    match Nat.blt n bound with
    | false => false
    | true =>
      match checkNoTargetsOne n targets with
      | false => false
      | true =>
        match checkNoPrefixesOne n pfxs with
        | true => checkAvoids bound targets pfxs ns
        | false => false

/-- Check that an ASCII byte code is an ASCII letter (`A-Z` or `a-z`). -/
def isAsciiAlpha (c : ℕ) : Bool :=
  match Nat.ble 65 c with
  | true =>
    match Nat.ble c 90 with
    | true => true
    | false =>
      match Nat.ble 97 c with
      | true => Nat.ble c 122
      | false => false
  | false => false

/-- Check that every string code is empty or starts with an ASCII letter. -/
def checkHeadAlpha : List ℕ → Bool
  | [] => true
  | n :: ns =>
    match Nat.beq n 0 with
    | true => checkHeadAlpha ns
    | false =>
      match isAsciiAlpha (Nat.mod n 128) with
      | true => checkHeadAlpha ns
      | false => false

/-- Check that every string code is non-empty and its first byte lies in `allowed`. -/
def checkHeadIn (allowed : List ℕ) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    match Nat.beq n 0 with
    | true => false
    | false =>
      match checkNoTargetsOne (Nat.mod n 128) allowed with
      | true => false
      | false => checkHeadIn allowed ns

/-- Check that for every code `n`, the `idx`-th character (or `d` if out of bounds) is `≠ cCode`.
Here `pow128 = 128 ^ idx`. -/
def checkGetDNe (pow128 cCode : ℕ) (dNeC : Bool) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    let q := Nat.div n pow128
    match Nat.beq q 0 with
    | true =>
      match dNeC with
      | true => checkGetDNe pow128 cCode dNeC ns
      | false => false
    | false =>
      match Nat.beq (Nat.mod q 128) cCode with
      | true => false
      | false => checkGetDNe pow128 cCode dNeC ns

/-- Check that every code `n` in `ns` is `< bound` and `≠ targetCode`. -/
def checkNotMem (bound targetCode : ℕ) : List ℕ → Bool
  | [] => true
  | n :: ns =>
    match Nat.blt n bound with
    | false => false
    | true =>
      match Nat.beq n targetCode with
      | true => false
      | false => checkNotMem bound targetCode ns

/-- Encode a `List Char` into little-endian base-128. -/
def encodeChars : List Char → ℕ
  | [] => 0
  | c :: cs => encodeChars cs * 128 + c.toNat

/-- Encode a `String` into little-endian base-128. -/
def encodeAscii (s : String) : ℕ :=
  encodeChars s.toList

end

/-! ## Soundness theorems -/

private theorem char_ofNat_inj {a b : ℕ} (ha : a < 128) (hb : b < 128)
    (h : Char.ofNat a = Char.ofNat b) : a = b := by
  have ha' : a.isValidChar := Or.inl (Nat.lt_trans ha (by decide))
  have hb' : b.isValidChar := Or.inl (Nat.lt_trans hb (by decide))
  have h1 : Char.ofNatAux a ha' = Char.ofNat a := by simp [Char.ofNat, ha']
  have h2 : Char.ofNatAux b hb' = Char.ofNat b := by simp [Char.ofNat, hb']
  rw [← h1, ← h2] at h
  exact congrArg (fun c => c.val.toNat) h

private theorem char_ofNat_toNat_lt {a : ℕ} (ha : a < 128) : (Char.ofNat a).toNat = a := by
  have ha' : a.isValidChar := Or.inl (Nat.lt_trans ha (by decide))
  have h1 : Char.ofNatAux a ha' = Char.ofNat a := by simp [Char.ofNat, ha']
  rw [← h1]
  rfl

private theorem natToChars_inj : ∀ {fuel n m : ℕ},
    n < 128 ^ fuel → m < 128 ^ fuel →
    natToChars fuel n = natToChars fuel m → n = m
  | 0, n, m, hn, hm, _ => by omega
  | fuel + 1, n, m, hn, hm, heq => by
    unfold natToChars at heq
    cases hn0 : Nat.beq n 0 <;> cases hm0 : Nat.beq m 0 <;> simp [hn0, hm0] at heq
    · have hmod := char_ofNat_inj (Nat.mod_lt n (by decide)) (Nat.mod_lt m (by decide)) heq.1
      have hdiv_n : Nat.div n 128 < 128 ^ fuel := by
        change n / 128 < 128 ^ fuel
        rw [Nat.pow_succ'] at hn; omega
      have hdiv_m : Nat.div m 128 < 128 ^ fuel := by
        change m / 128 < 128 ^ fuel
        rw [Nat.pow_succ'] at hm; omega
      have hdiv := natToChars_inj hdiv_n hdiv_m heq.2
      have hmod' : n % 128 = m % 128 := hmod
      have hdiv' : n / 128 = m / 128 := hdiv
      omega
    · have := Nat.eq_of_beq_eq_true hn0
      have := Nat.eq_of_beq_eq_true hm0
      omega

public theorem string_ofList_inj : Function.Injective String.ofList := by
  intro a b h
  have := congrArg String.toList h
  simpa [String.toList_ofList] using this

private theorem natsToStrs_eq_map (fuel : ℕ) (ns : List ℕ) :
    natsToStrs fuel ns = ns.map (fun n => String.ofList (natToChars fuel n)) := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp [natsToStrs, ih]

private theorem checkCodesNodup_sound (bound : ℕ) (t : NatBST) :
    ∀ (i : ℕ) (ns : List ℕ), checkCodesNodup bound t i ns = true →
      ns.map (bstLookup t) = List.range' i ns.length ∧ ∀ n ∈ ns, n < bound
  | _, [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | i, n :: ns, h => by
    unfold checkCodesNodup at h
    cases hb : Nat.blt n bound with
    | false => simp [hb] at h
    | true =>
      simp only [hb] at h
      cases heq : Nat.beq (bstLookup t n) i with
      | false => simp [heq] at h
      | true =>
        simp only [heq] at h
        have ⟨hmap, hall⟩ := checkCodesNodup_sound bound t (i + 1) ns h
        have hlt : n < bound := Nat.blt_eq.mp hb
        have hi : bstLookup t n = i := Nat.eq_of_beq_eq_true heq
        refine ⟨by simp [List.range'_succ, hi, hmap], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact hall y hy

public theorem nodup_of_packed {l : List String} (fuel bound : ℕ) (codes : List ℕ) (t : NatBST)
    (hbound : bound = 128 ^ fuel)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkCodesNodup bound t 0 codes = true) : l.Nodup := by
  subst hbound
  rw [heq, natsToStrs_eq_map]
  have ⟨hmap, hall⟩ := checkCodesNodup_sound (128 ^ fuel) t 0 codes hchk
  have hnd : codes.Nodup := List.Nodup.of_map (bstLookup t) (hmap ▸ List.nodup_range')
  exact (List.nodup_map_iff_inj_on hnd).mpr fun a ha b hb hab =>
    natToChars_inj (hall a ha) (hall b hb) (string_ofList_inj hab)

public theorem disj_of_packed {l₁ l₂ : List String} (fuel bound : ℕ) (codes : List ℕ) (t : NatBST)
    (hbound : bound = 128 ^ fuel)
    (heq : l₁ ++ l₂ = natsToStrs fuel codes)
    (hchk : checkCodesNodup bound t 0 codes = true) :
    ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y :=
  (List.nodup_append.mp (nodup_of_packed fuel bound codes t hbound heq hchk)).2.2

private theorem mod_pow_eq_of_take_eq :
    ∀ {k fuel n : ℕ} {cs : List Char},
      k ≤ fuel →
      (natToChars fuel n).take k = cs →
      cs.length = k →
      (∀ c ∈ cs, c.toNat < 128) →
      Nat.mod n (128 ^ k) = encodeChars cs
  | 0, _, n, cs, _, _, hlen, _ => by
    cases cs with
    | nil => exact Nat.mod_one n
    | cons _ _ => simp at hlen
  | k + 1, 0, _, _, hk, _, _, _ => by omega
  | k + 1, fuel + 1, n, cs, hk, htake, hlen, hsmall => by
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      unfold natToChars at htake
      cases hn0 : Nat.beq n 0 with
      | true => simp [hn0] at htake
      | false =>
        simp only [hn0, List.take_succ_cons, List.cons.injEq] at htake
        have hc : c.toNat = n % 128 := by
          rw [← htake.1]
          exact char_ofNat_toNat_lt (Nat.mod_lt n (by decide))
        have ih := mod_pow_eq_of_take_eq (k := k) (fuel := fuel) (n := Nat.div n 128) (cs := cs')
          (by omega) htake.2 (by simpa using hlen) (fun x hx => hsmall x (List.mem_cons_of_mem _ hx))
        change n % (128 ^ (k + 1)) = encodeChars cs' * 128 + c.toNat
        have ih' : (n / 128) % (128 ^ k) = encodeChars cs' := ih
        have hstep : n % (128 * 128 ^ k) = 128 * ((n / 128) % (128 ^ k)) + n % 128 := by
          have h1 := Nat.div_add_mod n 128
          have h2 := Nat.div_add_mod (n / 128) (128 ^ k)
          have hlt1 : n % 128 < 128 := Nat.mod_lt n (by decide)
          have hlt2 : (n / 128) % (128 ^ k) < 128 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have hmul : n = (128 * 128 ^ k) * ((n / 128) / (128 ^ k)) +
              (128 * ((n / 128) % (128 ^ k)) + n % 128) := by
            calc n = 128 * (n / 128) + n % 128 := h1.symm
              _ = 128 * (128 ^ k * ((n / 128) / (128 ^ k)) + (n / 128) % (128 ^ k)) + n % 128 := by
                rw [h2]
              _ = (128 * 128 ^ k) * ((n / 128) / (128 ^ k)) +
                  (128 * ((n / 128) % (128 ^ k)) + n % 128) := by ring
          have hrem_lt : 128 * ((n / 128) % (128 ^ k)) + n % 128 < 128 * 128 ^ k := by
            have : 128 * ((n / 128) % (128 ^ k) + 1) ≤ 128 * 128 ^ k :=
              Nat.mul_le_mul_left 128 hlt2
            omega
          conv_lhs => rw [hmul]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        rw [Nat.pow_succ', hstep, ih', hc, Nat.mul_comm]

private theorem checkNoPrefixesOne_sound {n : ℕ} :
    ∀ {pfxs : List (ℕ × ℕ)}, checkNoPrefixesOne n pfxs = true →
      ∀ p ∈ pfxs, Nat.mod n p.1 ≠ p.2
  | [], _ => fun _ hp => nomatch hp
  | (pow128, pCode) :: rest, h => by
    unfold checkNoPrefixesOne at h
    cases hb : Nat.beq (Nat.mod n pow128) pCode with
    | true => simp [hb] at h
    | false =>
      simp only [hb] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · intro heq
        have : Nat.beq (Nat.mod n pow128) pCode = true := Nat.beq_eq.mpr heq
        rw [hb] at this; cases this
      · exact checkNoPrefixesOne_sound h p hp

private theorem checkNoPrefixes_sound {pfxs : List (ℕ × ℕ)} :
    ∀ {ns : List ℕ}, checkNoPrefixes pfxs ns = true →
      ∀ n ∈ ns, ∀ p ∈ pfxs, Nat.mod n p.1 ≠ p.2
  | [], _ => fun _ hn => nomatch hn
  | n :: ns, h => by
    unfold checkNoPrefixes at h
    cases h1 : checkNoPrefixesOne n pfxs with
    | false => simp [h1] at h
    | true =>
      simp only [h1] at h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact checkNoPrefixesOne_sound h1
      · exact checkNoPrefixes_sound h m hm

private theorem checkNoTargetsOne_sound {n : ℕ} :
    ∀ {targets : List ℕ}, checkNoTargetsOne n targets = true →
      ∀ t ∈ targets, n ≠ t
  | [], _ => fun _ ht => nomatch ht
  | t :: rest, h => by
    unfold checkNoTargetsOne at h
    cases hb : Nat.beq n t with
    | true => simp [hb] at h
    | false =>
      simp only [hb] at h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · intro heq
        have : Nat.beq n u = true := Nat.beq_eq.mpr heq
        rw [hb] at this; cases this
      · exact checkNoTargetsOne_sound h u hu

private theorem checkAvoids_sound {bound : ℕ} {targets : List ℕ} {pfxs : List (ℕ × ℕ)} :
    ∀ {ns : List ℕ}, checkAvoids bound targets pfxs ns = true →
      ∀ n ∈ ns, n < bound ∧ (∀ t ∈ targets, n ≠ t) ∧ (∀ p ∈ pfxs, Nat.mod n p.1 ≠ p.2)
  | [], _ => fun _ hn => nomatch hn
  | n :: ns, h => by
    unfold checkAvoids at h
    cases hb : Nat.blt n bound with
    | false => simp [hb] at h
    | true =>
      simp only [hb] at h
      cases ht : checkNoTargetsOne n targets with
      | false => simp [ht] at h
      | true =>
        simp only [ht] at h
        cases hp : checkNoPrefixesOne n pfxs with
        | false => simp [hp] at h
        | true =>
          simp only [hp] at h
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨Nat.blt_eq.mp hb, checkNoTargetsOne_sound ht, checkNoPrefixesOne_sound hp⟩
          · exact checkAvoids_sound h m hm

public theorem take_ne_of_mod_ne {fuel n k : ℕ} {pfx : String}
    (hk : k ≤ fuel)
    (hlen : pfx.toList.length = k)
    (hsmall : ∀ c ∈ pfx.toList, c.toNat < 128)
    (hmod : Nat.mod n (128 ^ k) ≠ encodeAscii pfx) :
    (String.ofList (natToChars fuel n)).toList.take k ≠ pfx.toList := by
  rw [String.toList_ofList]
  intro htake
  exact hmod (mod_pow_eq_of_take_eq hk htake hlen hsmall)

public theorem not_prefix_of_take_ne {s pfx : String}
    (h : s.toList.take pfx.toList.length ≠ pfx.toList) :
    ¬ pfx.toList <+: s.toList := by
  intro ⟨rest, hrest⟩
  apply h
  rw [← hrest, List.take_left]

public theorem ne_append_of_take_ne {s pfx t : String}
    (h : s.toList.take pfx.toList.length ≠ pfx.toList) :
    s ≠ pfx ++ t := by
  intro heq
  apply h
  rw [heq, String.toList_append, List.take_left]

public theorem not_prefix_of_take_ne_len {k : ℕ} {s pfx : String}
    (hlen : pfx.toList.length = k)
    (h : s.toList.take k ≠ pfx.toList) :
    ¬ pfx.toList <+: s.toList := by
  subst hlen
  exact not_prefix_of_take_ne h

public theorem ne_append_of_take_ne_len {k : ℕ} {s pfx t : String}
    (hlen : pfx.toList.length = k)
    (h : s.toList.take k ≠ pfx.toList) :
    s ≠ pfx ++ t := by
  subst hlen
  exact ne_append_of_take_ne h

/-- Prove `∀ s ∈ l, s.toList.take k ≠ pfx.toList` for a single prefix via `checkNoPrefixes`. -/
public theorem noPrefix_take_of_packed {l : List String} (fuel k pow128 pCode : ℕ) (codes : List ℕ)
    {pfx : String}
    (hk : k ≤ fuel)
    (hpow : pow128 = 128 ^ k)
    (hlen : pfx.toList.length = k)
    (hcode : pCode = encodeAscii pfx)
    (hsmall : ∀ c ∈ pfx.toList, c.toNat < 128)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkNoPrefixes [(pow128, pCode)] codes = true) :
    ∀ s ∈ l, s.toList.take k ≠ pfx.toList := by
  subst hpow; subst hcode
  rw [heq, natsToStrs_eq_map]
  have hall := checkNoPrefixes_sound hchk
  intro s hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  exact take_ne_of_mod_ne hk hlen hsmall (hall n hn _ List.mem_cons_self)

/-- Prove `∀ s ∈ l, ¬ pfx.toList <+: s.toList` for a single prefix via `checkNoPrefixes`. -/
public theorem noPrefix_isPrefix_of_packed {l : List String} (fuel k pow128 pCode : ℕ)
    (codes : List ℕ) {pfx : String}
    (hk : k ≤ fuel) (hpow : pow128 = 128 ^ k) (hlen : pfx.toList.length = k)
    (hcode : pCode = encodeAscii pfx) (hsmall : ∀ c ∈ pfx.toList, c.toNat < 128)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkNoPrefixes [(pow128, pCode)] codes = true) :
    ∀ s ∈ l, ¬ pfx.toList <+: s.toList := by
  have ht := noPrefix_take_of_packed fuel k pow128 pCode codes hk hpow hlen hcode hsmall heq hchk
  intro s hs
  exact not_prefix_of_take_ne (hlen.symm ▸ ht s hs)

/-- Prove `∀ s ∈ l, ∀ t, s ≠ pfx ++ t` for a single prefix via `checkNoPrefixes`. -/
public theorem noPrefix_append_of_packed {l : List String} (fuel k pow128 pCode : ℕ)
    (codes : List ℕ) {pfx : String}
    (hk : k ≤ fuel) (hpow : pow128 = 128 ^ k) (hlen : pfx.toList.length = k)
    (hcode : pCode = encodeAscii pfx) (hsmall : ∀ c ∈ pfx.toList, c.toNat < 128)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkNoPrefixes [(pow128, pCode)] codes = true) :
    ∀ s ∈ l, ∀ t, s ≠ pfx ++ t := by
  have ht := noPrefix_take_of_packed fuel k pow128 pCode codes hk hpow hlen hcode hsmall heq hchk
  intro s hs t
  exact ne_append_of_take_ne (hlen.symm ▸ ht s hs)

/-- Generalized single-pass checker: given a packed list `l = natsToStrs fuel codes`, proves every
element of `l` is `String.ofList (natToChars fuel n)` with `n < 128 ^ fuel`, avoiding all
`targets` and all `pfxs`. Callers project whichever conjuncts they need. -/
public theorem avoids_of_packed {l : List String} (fuel bound : ℕ) (codes targets : List ℕ)
    (pfxs : List (ℕ × ℕ))
    (hbound : bound = 128 ^ fuel)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkAvoids bound targets pfxs codes = true) :
    ∀ s ∈ l, ∃ n, n < 128 ^ fuel ∧ s = String.ofList (natToChars fuel n) ∧
      (∀ t ∈ targets, n ≠ t) ∧ (∀ p ∈ pfxs, Nat.mod n p.1 ≠ p.2) := by
  subst hbound
  rw [heq, natsToStrs_eq_map]
  have hall := checkAvoids_sound hchk
  intro s hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  have ⟨hlt, hnt, hnp⟩ := hall n hn
  exact ⟨n, hlt, rfl, hnt, hnp⟩

public theorem ne_of_code_ne {fuel n tCode : ℕ} {target : String}
    (hn : n < 128 ^ fuel) (ht : tCode < 128 ^ fuel)
    (htEq : target = String.ofList (natToChars fuel tCode))
    (hne : n ≠ tCode) :
    String.ofList (natToChars fuel n) ≠ target := by
  rw [htEq]
  intro heq
  exact hne (natToChars_inj hn ht (string_ofList_inj heq))

private theorem checkNotMem_sound {bound tCode : ℕ} :
    ∀ {ns : List ℕ}, checkNotMem bound tCode ns = true →
      ∀ m ∈ ns, m < bound ∧ m ≠ tCode
  | [], _ => fun _ hm => nomatch hm
  | a :: as, h => by
    unfold checkNotMem at h
    cases hb : Nat.blt a bound with
    | false => simp [hb] at h
    | true =>
      simp only [hb] at h
      cases he : Nat.beq a tCode with
      | true => simp [he] at h
      | false =>
        simp only [he] at h
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · refine ⟨Nat.blt_eq.mp hb, fun hmt => ?_⟩
          have : Nat.beq m tCode = true := Nat.beq_eq.mpr hmt
          rw [he] at this; cases this
        · exact checkNotMem_sound h m hm

public theorem not_mem_of_packed {l : List String} (fuel bound tCode : ℕ) (codes : List ℕ)
    {target : String}
    (hbound : bound = 128 ^ fuel)
    (ht : tCode < bound)
    (htEq : target = String.ofList (natToChars fuel tCode))
    (heq : l = natsToStrs fuel codes)
    (hchk : checkNotMem bound tCode codes = true) :
    target ∉ l := by
  subst hbound
  rw [heq, natsToStrs_eq_map, List.mem_map]
  rintro ⟨n, hn, hEq⟩
  have ⟨hnLt, hnNe⟩ := checkNotMem_sound hchk n hn
  exact ne_of_code_ne hnLt ht htEq hnNe hEq

/-! ## Head character and `getD` checks -/

private theorem isAlpha_of_isAsciiAlpha {c : ℕ} (hc : c < 128) (h : isAsciiAlpha c = true) :
    (Char.ofNat c).isAlpha = true := by
  have h1 : (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) := by
    unfold isAsciiAlpha at h
    cases h65 : Nat.ble 65 c with
    | false => simp [h65] at h
    | true =>
      simp only [h65] at h
      cases h90 : Nat.ble c 90 with
      | true => exact Or.inl ⟨Nat.le_of_ble_eq_true h65, Nat.le_of_ble_eq_true h90⟩
      | false =>
        simp only [h90] at h
        cases h97 : Nat.ble 97 c with
        | false => simp [h97] at h
        | true =>
          simp only [h97] at h
          exact Or.inr ⟨Nat.le_of_ble_eq_true h97, Nat.le_of_ble_eq_true h⟩
  have hto : (Char.ofNat c).toNat = c := char_ofNat_toNat_lt hc
  have hval : (Char.ofNat c).val.toNat = c := hto
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rcases h1 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · left
    exact ⟨by change 65 ≤ (Char.ofNat c).val.toNat; omega,
           by change (Char.ofNat c).val.toNat ≤ 90; omega⟩
  · right
    exact ⟨by change 97 ≤ (Char.ofNat c).val.toNat; omega,
           by change (Char.ofNat c).val.toNat ≤ 122; omega⟩

private theorem checkHeadAlpha_sound (fuel' : ℕ) :
    ∀ {ns : List ℕ}, checkHeadAlpha ns = true →
      ∀ n ∈ ns, ((String.ofList (natToChars (fuel' + 1) n)).toList.head?.all Char.isAlpha) = true
  | [], _ => fun _ hn => nomatch hn
  | n :: ns, h => by
    unfold checkHeadAlpha at h
    cases hn0 : Nat.beq n 0 with
    | true =>
      simp only [hn0] at h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp [natToChars, hn0]
      · exact checkHeadAlpha_sound fuel' h m hm
    | false =>
      simp only [hn0] at h
      cases ha : isAsciiAlpha (Nat.mod n 128) with
      | false => simp [ha] at h
      | true =>
        simp only [ha] at h
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp only [String.toList_ofList, natToChars, hn0, List.head?_cons, Option.all_some]
          exact isAlpha_of_isAsciiAlpha (Nat.mod_lt m (by decide)) ha
        · exact checkHeadAlpha_sound fuel' h m hm

public theorem headAlpha_of_packed {l : List String} (fuel : ℕ) (codes : List ℕ)
    (hf : 1 ≤ fuel)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkHeadAlpha codes = true) :
    (l.all fun s => s.toList.head?.all Char.isAlpha) = true := by
  rw [heq, natsToStrs_eq_map, List.all_map, List.all_eq_true]
  obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  exact checkHeadAlpha_sound fuel' hchk

private theorem checkHeadIn2_sound (fuel' : ℕ) {c₁ c₂ : Char}
    (hc₁ : c₁.toNat < 128) (hc₂ : c₂.toNat < 128) :
    ∀ {ns : List ℕ}, checkHeadIn [c₁.toNat, c₂.toNat] ns = true →
      ∀ n ∈ ns, (String.ofList (natToChars (fuel' + 1) n)).toList.head? = some c₁ ∨
                (String.ofList (natToChars (fuel' + 1) n)).toList.head? = some c₂
  | [], _ => fun _ hn => nomatch hn
  | n :: ns, h => by
    unfold checkHeadIn at h
    cases hn0 : Nat.beq n 0 with
    | true => simp [hn0] at h
    | false =>
      simp only [hn0] at h
      cases hnt : checkNoTargetsOne (Nat.mod n 128) [c₁.toNat, c₂.toNat] with
      | true => simp [hnt] at h
      | false =>
        simp only [hnt] at h
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp only [String.toList_ofList, natToChars, hn0, List.head?_cons, Option.some.injEq]
          unfold checkNoTargetsOne at hnt
          cases h1 : Nat.beq (Nat.mod m 128) c₁.toNat with
          | true =>
            left
            rw [Nat.eq_of_beq_eq_true h1]
            exact Char.ofNat_toNat c₁
          | false =>
            simp only [h1] at hnt
            cases h2 : Nat.beq (Nat.mod m 128) c₂.toNat with
            | true =>
              right
              rw [Nat.eq_of_beq_eq_true h2]
              exact Char.ofNat_toNat c₂
            | false =>
              simp only [h2, checkNoTargetsOne] at hnt
              cases hnt
        · exact checkHeadIn2_sound fuel' hc₁ hc₂ h m hm

public theorem headIn2_of_packed {l : List String} (fuel : ℕ) (codes : List ℕ)
    {c₁ c₂ : Char}
    (hf : 1 ≤ fuel)
    (hc₁ : c₁.toNat < 128) (hc₂ : c₂.toNat < 128)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkHeadIn [c₁.toNat, c₂.toNat] codes = true) :
    ∀ s ∈ l, s.toList.head? = some c₁ ∨ s.toList.head? = some c₂ := by
  rw [heq, natsToStrs_eq_map]
  obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  intro s hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  exact checkHeadIn2_sound fuel' hc₁ hc₂ hchk n hn

private theorem natToChars_getD :
    ∀ {idx fuel n : ℕ} {d : Char},
      idx < fuel →
      (natToChars fuel n).getD idx d =
        if Nat.div n (128 ^ idx) = 0 then d
        else Char.ofNat (Nat.mod (Nat.div n (128 ^ idx)) 128)
  | 0, 0, _, _, h => by omega
  | 0, fuel + 1, n, d, _ => by
    unfold natToChars
    have hdiv1 : Nat.div n (128 ^ 0) = n := Nat.div_one n
    rw [hdiv1]
    cases hn0 : Nat.beq n 0 with
    | true =>
      have hn : n = 0 := Nat.eq_of_beq_eq_true hn0
      simp [hn]
    | false =>
      have hn : n ≠ 0 := fun h => by rw [h] at hn0; cases hn0
      simp [hn]
  | idx + 1, 0, _, _, h => by omega
  | idx + 1, fuel + 1, n, d, h => by
    unfold natToChars
    have hdiv_step : Nat.div n (128 ^ (idx + 1)) = Nat.div (Nat.div n 128) (128 ^ idx) := by
      change n / (128 ^ (idx + 1)) = (n / 128) / (128 ^ idx)
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    cases hn0 : Nat.beq n 0 with
    | true =>
      have hn : n = 0 := Nat.eq_of_beq_eq_true hn0
      have h0 : Nat.div 0 (128 ^ (idx + 1)) = 0 := Nat.zero_div _
      simp [hn, h0]
    | false =>
      simp only [List.getD_cons_succ]
      rw [natToChars_getD (idx := idx) (fuel := fuel) (by omega), hdiv_step]

private theorem checkGetDNe_sound (fuel idx : ℕ) {d c : Char}
    (hidx : idx < fuel) (hd : d ≠ c) :
    ∀ {ns : List ℕ}, checkGetDNe (128 ^ idx) c.toNat true ns = true →
      ∀ n ∈ ns, (String.ofList (natToChars fuel n)).toList.getD idx d ≠ c
  | [], _ => fun _ hn => nomatch hn
  | n :: ns, h => by
    unfold checkGetDNe at h
    dsimp only at h
    cases hq : Nat.beq (Nat.div n (128 ^ idx)) 0 with
    | true =>
      simp only [hq] at h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [String.toList_ofList, natToChars_getD hidx, ite_eq_left_iff.mpr (fun hc => absurd (Nat.eq_of_beq_eq_true hq) hc)]
        exact hd
      · exact checkGetDNe_sound fuel idx hidx hd h m hm
    | false =>
      simp only [hq] at h
      cases hne : Nat.beq (Nat.mod (Nat.div n (128 ^ idx)) 128) c.toNat with
      | true => simp [hne] at h
      | false =>
        simp only [hne] at h
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · have hq0 : Nat.div m (128 ^ idx) ≠ 0 := fun hz => by rw [hz] at hq; cases hq
          rw [String.toList_ofList, natToChars_getD hidx, ite_eq_right_iff.mpr (fun hz => absurd hz hq0)]
          intro heqc
          have hto := congrArg Char.toNat heqc
          have hmod_lt : Nat.mod (Nat.div m (128 ^ idx)) 128 < 128 :=
            Nat.mod_lt (Nat.div m (128 ^ idx)) (by decide)
          rw [char_ofNat_toNat_lt hmod_lt] at hto
          have : Nat.beq (Nat.mod (Nat.div m (128 ^ idx)) 128) c.toNat = true := Nat.beq_eq.mpr hto
          rw [hne] at this; cases this
        · exact checkGetDNe_sound fuel idx hidx hd h m hm

public theorem getD_ne_of_packed {l : List String} (fuel idx pow128 cCode : ℕ) (codes : List ℕ)
    {d c : Char}
    (hidx : idx < fuel)
    (hpow : pow128 = 128 ^ idx)
    (hc : cCode = c.toNat)
    (hd : d ≠ c)
    (heq : l = natsToStrs fuel codes)
    (hchk : checkGetDNe pow128 cCode true codes = true) :
    ∀ s ∈ l, s.toList.getD idx d ≠ c := by
  subst hpow; subst hc
  rw [heq, natsToStrs_eq_map]
  intro s hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  exact checkGetDNe_sound fuel idx hidx hd hchk n hn

/-! ## Zero-unfolding `getElem?` membership, permutation, and `CallsForward` -/

public theorem mem_of_getElem?_eq_some {α : Type} {l : List α} {x : α} (i : ℕ)
    (h : l[i]? = some x) : x ∈ l :=
  List.mem_of_getElem? h

public theorem nodup_of_perm_range {perm invPerm : List ℕ}
    (hinv : perm.map (fun i => invPerm.getD i 0) = List.range perm.length) :
    perm.Nodup :=
  List.Nodup.of_map (fun i => invPerm.getD i 0) (hinv ▸ List.nodup_range)

public theorem nodup_and_subset_of_perm {α : Type} (d : α) {src dst : List α}
    {perm invPerm : List ℕ}
    (hsrc : src.Nodup)
    (heq : dst = perm.map (fun i => src.getD i d))
    (hinv : perm.map (fun i => invPerm.getD i 0) = List.range perm.length)
    (hbnd : (perm.all fun i => decide (i < src.length)) = true) :
    dst.Nodup ∧ ∀ x ∈ dst, x ∈ src := by
  have hperm : perm.Nodup := nodup_of_perm_range hinv
  have hi_lt : ∀ i ∈ perm, i < src.length :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp hbnd i hi)
  refine ⟨?_, ?_⟩
  · rw [heq]
    refine (List.nodup_map_iff_inj_on hperm).mpr ?_
    intro i hi j hj he
    have h1 := hi_lt i hi
    have h2 := hi_lt j hj
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
    exact (List.Nodup.getElem_inj_iff hsrc).mp he
  · intro x hx
    rw [heq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hlt := hi_lt i hi
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt

public theorem exists_callsForward_of_getElem? {ι : Type} [DecidableEq ι] {N : List ι}
    (hN : N.Nodup) {n n' : ι} {idx : ι → ℕ} {j : ℕ} (i k : ℕ)
    (hj : idx n' = j)
    (hi : N[i]? = some n) (hk : N[k]? = some n') (hlt : decide (i < k) = true) :
    ∃ n'' ∈ N, N.idxOf n < N.idxOf n'' ∧ j = idx n'' := by
  obtain ⟨hiLen, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hkLen, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact ⟨N[k], List.getElem_mem hkLen,
    by rw [hN.idxOf_getElem i hiLen, hN.idxOf_getElem k hkLen]; exact of_decide_eq_true hlt,
    hj.symm⟩

/-! ## Prefixed-module chain helper (zero `String.toList` kernel decoding) -/

/-- `Nodup` of `base ++ concat (renameModule (p_i ++ ·) m_i)` from `base.Nodup`, each `m_i.Nodup`,
distinct equal-length prefixes `p_i`, and `base` avoiding every `p_i`. -/
public theorem nodup_prefixed_chain_fast {base : List String} {k : ℕ}
    {ps : List (String × List String)}
    (hbase : base.Nodup)
    (hplen : ∀ p ∈ ps, p.1.toList.length = k)
    (hpairs : (ps.map Prod.fst).Pairwise (· ≠ ·))
    (hsubs : ∀ p ∈ ps, p.2.Nodup)
    (hno : ∀ p ∈ ps, ∀ s ∈ base, s.toList.take k ≠ p.1.toList) :
    (base ++ (ps.map fun p => p.2.map (p.1 ++ ·)).flatten).Nodup := by
  have hpref_inj : ∀ p : String, Function.Injective (p ++ ·) := fun p a b h => by
    have := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at this
    exact String.toList_inj.mp this
  have htake_app : ∀ (p s : String), p.toList.length = k → (p ++ s).toList.take k = p.toList :=
    fun p s hlen => by
      rw [String.toList_append, ← hlen, List.take_left]
  have htail : ∀ (qs : List (String × List String)),
      (∀ p ∈ qs, p.1.toList.length = k) →
      (qs.map Prod.fst).Pairwise (· ≠ ·) →
      (∀ p ∈ qs, p.2.Nodup) →
      (qs.map fun p => p.2.map (p.1 ++ ·)).flatten.Nodup := by
    intro qs
    induction qs with
    | nil => intros; exact List.nodup_nil
    | cons q rest ih =>
      intro hlen' hp' hsubs'
      simp only [List.map_cons, List.flatten_cons, List.nodup_append]
      refine ⟨(hsubs' q List.mem_cons_self).map (hpref_inj q.1),
        ih (fun p hp => hlen' p (List.mem_cons_of_mem _ hp))
          (List.pairwise_cons.mp hp').2
          (fun p hp => hsubs' p (List.mem_cons_of_mem _ hp)), ?_⟩
      intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys, hys, hy'⟩ := List.mem_flatten.mp hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hys
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy'
      have hne : q.1 ≠ p.1 := (List.pairwise_cons.mp hp').1 p.1 (List.mem_map_of_mem hp)
      have ht := congrArg (fun s : String => s.toList.take k) hxy
      rw [htake_app q.1 a (hlen' q List.mem_cons_self),
          htake_app p.1 b (hlen' p (List.mem_cons_of_mem _ hp))] at ht
      exact hne (String.toList_inj.mp ht)
  rw [List.nodup_append]
  refine ⟨hbase, htail ps hplen hpairs hsubs, ?_⟩
  intro x hx y hy hxy
  subst hxy
  obtain ⟨ys, hys, hy'⟩ := List.mem_flatten.mp hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hys
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy'
  exact hno p hp _ hx (htake_app p.1 b (hplen p hp))

public theorem le_of_ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

public theorem lt_of_blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.blt_eq.mp h

public theorem all_char_lt_128 {cs : List Char}
    (h : cs.all (fun c => Nat.blt c.toNat 128) = true) :
    ∀ c ∈ cs, c.toNat < 128 := by
  intro c hc
  exact Nat.blt_eq.mp (List.all_eq_true.mp h c hc)

public theorem char_ne_of_beq_false {a b : Char}
    (h : Nat.beq a.toNat b.toNat = false) : a ≠ b := by
  intro heq
  subst heq
  have : Nat.beq a.toNat a.toNat = true := Nat.beq_eq.mpr rfl
  rw [h] at this; cases this

/-! ## Meta helpers and tactics -/

public section

open Lean Meta Elab Tactic

meta def encodeCharsMeta : List Char → ℕ
  | [] => 0
  | c :: cs => encodeCharsMeta cs * 128 + c.toNat

meta def encodeAsciiMeta (s : String) : ℕ :=
  encodeCharsMeta s.toList

meta def extractStrLit (e : Expr) : MetaM String := do
  let e ← whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ => throwError "FastNames: expected string literal, got {e}"

meta def extractStrList (e : Expr) : MetaM (List String) := do
  let mut acc : Array String := #[]
  let mut cur := e
  while true do
    let c ← whnf cur
    match_expr c with
    | List.nil _ => return acc.toList
    | List.cons _ hd tl =>
      let s ← extractStrLit hd
      acc := acc.push s
      cur := tl
    | _ => throwError "FastNames: expected concrete List String, got {c}"
  return acc.toList

meta def mkNatListExpr (ns : List ℕ) : Expr :=
  ns.foldr
    (fun k acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit k) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))

meta def mkNatPairListExpr (ps : List (ℕ × ℕ)) : Expr :=
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
  ps.foldr
    (fun (a, b) acc =>
      let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``Nat) (mkConst ``Nat) (mkNatLit a) (mkNatLit b)
      mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pr acc)
    (mkApp (mkConst ``List.nil [Level.zero]) pairTy)

meta def buildBST (sorted : Array (ℕ × ℕ)) : NatBST :=
  go sorted 0 sorted.size
where
  go (arr : Array (ℕ × ℕ)) (lo hi : ℕ) : NatBST :=
    if _h : lo < hi then
      let mid := lo + (hi - lo) / 2
      let (k, v) := arr[mid]!
      .node k v (go arr lo mid) (go arr (mid + 1) hi)
    else .empty
  termination_by hi - lo

meta def mkBSTExpr : NatBST → Expr
  | .empty => mkConst ``NatBST.empty
  | .node k v lo hi =>
    mkApp4 (mkConst ``NatBST.node) (mkNatLit k) (mkNatLit v) (mkBSTExpr lo) (mkBSTExpr hi)

meta def mkBoolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

meta def mkBoolFalseRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

meta def mkNatLeProof (a b : ℕ) : Expr :=
  mkApp3 (mkConst ``le_of_ble_true) (mkNatLit a) (mkNatLit b) mkBoolTrueRefl

meta def mkNatLtProof (a b : ℕ) : Expr :=
  mkApp3 (mkConst ``lt_of_blt_true) (mkNatLit a) (mkNatLit b) mkBoolTrueRefl

meta def mkCharLt128Proof (cE : Expr) : MetaM Expr := do
  let nE ← mkAppM ``Char.toNat #[cE]
  return mkApp3 (mkConst ``lt_of_blt_true) nE (mkNatLit 128) mkBoolTrueRefl

meta def mkCharNeProof (aE bE : Expr) : Expr :=
  mkApp3 (mkConst ``char_ne_of_beq_false) aE bE mkBoolFalseRefl

meta def mkAllCharLt128Proof (pfxStrExpr : Expr) : MetaM Expr := do
  let csE ← mkAppM ``String.toList #[pfxStrExpr]
  return mkApp2 (mkConst ``all_char_lt_128) csE mkBoolTrueRefl

meta def extractCharNat (e : Expr) : MetaM ℕ := do
  match e.getAppFnArgs with
  | (``Char.ofNat, #[nE]) =>
    if let some n ← getNatValue? nE then return n
  | _ => pure ()
  let e' ← whnf e
  match e'.getAppFnArgs with
  | (``Char.ofNat, #[nE]) =>
    if let some n ← getNatValue? nE then return n
  | (``Char.mk, #[u32, _]) =>
    let nE ← reduce (← mkAppM ``UInt32.toNat #[u32])
    if let some n ← getNatValue? nE then return n
  | _ => pure ()
  let nE ← reduce (← mkAppM ``Char.toNat #[e])
  if let some n ← getNatValue? nE then return n
  throwError "FastNames: expected char literal, got {e}"

/-- Unpack `a ≠ b` (whether represented as `Ne ty a b` or `Not (Eq ty a b)`). -/
meta def unpackNe? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Ne, #[ty, a, b]) => some (ty, a, b)
  | (``Not, #[inner]) =>
    match inner.getAppFnArgs with
    | (``Eq, #[ty, a, b]) => some (ty, a, b)
    | _ => none
  | _ => none

meta def mkNatRefl (n : ℕ) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit n)

meta def mkListStrRefl (l : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) l

meta def mkListNatRefl (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) e

meta def checkAllAscii (strs : List String) : MetaM Unit := do
  for s in strs do
    for c in s.toList do
      unless c.toNat < 128 do
        throwError "FastNames: non-ASCII character '{c}' in \"{s}\""

/-- Build a proof of `l.Nodup` for any concrete `l : List String`. -/
meta def mkNodupProof (l : Expr) : MetaM Expr := do
  let strs ← extractStrList l
  checkAllAscii strs
  let fuel := (strs.map String.length).foldl max 0
  let bound := 128 ^ fuel
  let codes := strs.map encodeAsciiMeta
  let pairs := codes.zipIdx.toArray
  let sorted := pairs.qsort (fun a b => a.1 < b.1)
  for i in [0:sorted.size - 1] do
    if sorted[i]!.1 == sorted[i + 1]!.1 then
      throwError "FastNames: duplicate string at indices {sorted[i]!.2} and {sorted[i + 1]!.2}"
  let tE := mkBSTExpr (buildBST sorted)
  let codesE := mkNatListExpr codes
  return mkAppN (mkConst ``nodup_of_packed)
    #[l, mkNatLit fuel, mkNatLit bound, codesE, tE,
      mkNatRefl bound, mkListStrRefl l, mkBoolTrueRefl]

/-- Close `(l : List String).Nodup` via base-128 packed `Nat` + `NatBST`. -/
syntax (name := fastNamesNodupStx) "fast_names_nodup" : tactic

@[tactic fastNamesNodupStx] meta def evalFastNamesNodup : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some l := tgt.getAppArgs[1]? | throwError "fast_names_nodup: expected List.Nodup, got {tgt}"
  let pf ← mkNodupProof l
  g.assign pf

/-- Close `∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y` via packed `Nodup` of `l₁ ++ l₂`. -/
syntax (name := fastNamesDisjStx) "fast_names_disj" : tactic

@[tactic fastNamesDisjStx] meta def evalFastNamesDisj : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  forallTelescope tgt fun fvars _ => do
    unless fvars.size == 4 do
      throwError "fast_names_disj: expected `∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y`, got {tgt}"
    let h1Ty ← instantiateMVars (← inferType fvars[1]!)
    let h2Ty ← instantiateMVars (← inferType fvars[3]!)
    let (``Membership.mem, #[_, _, _, l1, _]) := h1Ty.getAppFnArgs |
      throwError "fast_names_disj: expected x ∈ l₁, got {h1Ty}"
    let (``Membership.mem, #[_, _, _, l2, _]) := h2Ty.getAppFnArgs |
      throwError "fast_names_disj: expected y ∈ l₂, got {h2Ty}"
    let lApp ← mkAppM ``HAppend.hAppend #[l1, l2]
    let strs ← extractStrList lApp
    checkAllAscii strs
    let fuel := (strs.map String.length).foldl max 0
    let bound := 128 ^ fuel
    let codes := strs.map encodeAsciiMeta
    let pairs := codes.zipIdx.toArray
    let sorted := pairs.qsort (fun a b => a.1 < b.1)
    for i in [0:sorted.size - 1] do
      if sorted[i]!.1 == sorted[i + 1]!.1 then
        throwError "FastNames: overlapping string in disjointness check"
    let tE := mkBSTExpr (buildBST sorted)
    let codesE := mkNatListExpr codes
    let pf := mkAppN (mkConst ``disj_of_packed)
      #[l1, l2, mkNatLit fuel, mkNatLit bound, codesE, tE,
        mkNatRefl bound, mkListStrRefl lApp, mkBoolTrueRefl]
    g.assign pf

/-- Close `∀ s ∈ l, s.toList.take k ≠ pfx.toList`, `∀ s ∈ l, ¬ pfx.toList <+: s.toList`,
or `∀ s ∈ l, ∀ t, s ≠ pfx ++ t`. -/
syntax (name := fastNamesNoPrefixStx) "fast_names_no_prefix" : tactic

@[tactic fastNamesNoPrefixStx] meta def evalFastNamesNoPrefix : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    forallTelescope tgt fun fvars body => do
      unless fvars.size >= 2 do
        throwError "fast_names_no_prefix: expected `∀ s ∈ l, ...`, got {tgt}"
      let hMemTy ← instantiateMVars (← inferType fvars[1]!)
      let (``Membership.mem, #[_, _, _, l, _]) := hMemTy.getAppFnArgs |
        throwError "fast_names_no_prefix: expected s ∈ l, got {hMemTy}"
      let strs ← extractStrList l
      checkAllAscii strs
      let mut pfxExpr? : Option Expr := none
      let mut mode : ℕ := 0
      if fvars.size == 2 then
        if let some (_, _, rhs) := unpackNe? body then
          mode := 0
          pfxExpr? := some rhs
        else
          match body.getAppFnArgs with
          | (``Not, #[inner]) =>
            match inner.getAppFnArgs with
            | (``List.IsPrefix, #[_, lhs, _]) =>
              mode := 1
              pfxExpr? := some lhs
            | _ => throwError "fast_names_no_prefix: unexpected inner {inner}"
          | _ => throwError "fast_names_no_prefix: unexpected body {body}"
      else if fvars.size == 3 then
        let some (_, _, rhs) := unpackNe? body |
          throwError "fast_names_no_prefix: expected s ≠ pfx ++ t, got {body}"
        let (``HAppend.hAppend, #[_, _, _, _, pfxE, _]) := rhs.getAppFnArgs |
          throwError "fast_names_no_prefix: expected pfx ++ t, got {rhs}"
        mode := 2
        pfxExpr? := some pfxE
      else
        throwError "fast_names_no_prefix: unexpected binder count in {tgt}"
      let some pfxRaw := pfxExpr? | throwError "fast_names_no_prefix: no prefix"
      let (pfxStr, pfxStrExpr) : String × Expr ←
        if mode == 2 then
          let s ← extractStrLit pfxRaw
          pure (s, pfxRaw)
        else
          match pfxRaw.getAppFnArgs with
          | (``String.toList, #[sE]) =>
            let s ← extractStrLit sE
            pure (s, sE)
          | _ =>
            let mut cs : Array Char := #[]
            let mut cur := pfxRaw
            while true do
              let c ← whnf cur
              match_expr c with
              | List.nil _ => break
              | List.cons _ hd tl =>
                let n ← extractCharNat hd
                cs := cs.push (Char.ofNat n)
                cur := tl
              | _ => throwError "fast_names_no_prefix: expected List Char, got {c}"
            let s := String.ofList cs.toList
            pure (s, mkStrLit s)
      let k := pfxStr.length
      let fuel := max k ((strs.map String.length).foldl max 0)
      let pow128 := 128 ^ k
      let pCode := encodeAsciiMeta pfxStr
      let codes := strs.map encodeAsciiMeta
      let codesE := mkNatListExpr codes
      let hkPf := mkNatLeProof k fuel
      let hlenPf := mkNatRefl k
      let hsmallPf ← mkAllCharLt128Proof pfxStrExpr
      let thmName :=
        match mode with
        | 0 => ``noPrefix_take_of_packed
        | 1 => ``noPrefix_isPrefix_of_packed
        | _ => ``noPrefix_append_of_packed
      let pf := mkAppN (mkConst thmName)
        #[l, mkNatLit fuel, mkNatLit k, mkNatLit pow128, mkNatLit pCode, codesE, pfxStrExpr,
          hkPf, mkNatRefl pow128, hlenPf, mkNatRefl pCode, hsmallPf,
          mkListStrRefl l, mkBoolTrueRefl]
      g.assign pf

/-- Close `(l.all fun s => s.toList.head?.all Char.isAlpha) = true`. -/
syntax (name := fastNamesHeadAlphaStx) "fast_names_head_alpha" : tactic

@[tactic fastNamesHeadAlphaStx] meta def evalFastNamesHeadAlpha : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let (``Eq, #[_, lhs, _]) := tgt.getAppFnArgs |
      throwError "fast_names_head_alpha: expected `l.all ... = true`, got {tgt}"
    let (``List.all, #[_, l, _]) := lhs.getAppFnArgs |
      throwError "fast_names_head_alpha: expected `List.all`, got {lhs}"
    let strs ← extractStrList l
    checkAllAscii strs
    let fuel := max 1 ((strs.map String.length).foldl max 0)
    let codes := strs.map encodeAsciiMeta
    let codesE := mkNatListExpr codes
    let hfPf := mkNatLeProof 1 fuel
    let pf := mkAppN (mkConst ``headAlpha_of_packed)
      #[l, mkNatLit fuel, codesE, hfPf, mkListStrRefl l, mkBoolTrueRefl]
    g.assign pf

/-- Close `∀ s ∈ l, s.toList.head? = some c₁ ∨ s.toList.head? = some c₂`. -/
syntax (name := fastNamesHeadIn2Stx) "fast_names_head_in2" : tactic

@[tactic fastNamesHeadIn2Stx] meta def evalFastNamesHeadIn2 : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    forallTelescope tgt fun fvars body => do
      let hMemTy ← instantiateMVars (← inferType fvars[1]!)
      let (``Membership.mem, #[_, _, _, l, _]) := hMemTy.getAppFnArgs |
        throwError "fast_names_head_in2: expected s ∈ l"
      let (``Or, #[e1, e2]) := body.getAppFnArgs |
        throwError "fast_names_head_in2: expected disjunction"
      let (``Eq, #[_, _, some1]) := e1.getAppFnArgs | throwError "expected eq 1"
      let (``Eq, #[_, _, some2]) := e2.getAppFnArgs | throwError "expected eq 2"
      let (``Option.some, #[_, c1E]) := some1.getAppFnArgs | throwError "expected some c1"
      let (``Option.some, #[_, c2E]) := some2.getAppFnArgs | throwError "expected some c2"
      let strs ← extractStrList l
      checkAllAscii strs
      let fuel := max 1 ((strs.map String.length).foldl max 0)
      let codes := strs.map encodeAsciiMeta
      let codesE := mkNatListExpr codes
      let hfPf := mkNatLeProof 1 fuel
      let hc1Pf ← mkCharLt128Proof c1E
      let hc2Pf ← mkCharLt128Proof c2E
      let pf := mkAppN (mkConst ``headIn2_of_packed)
        #[l, mkNatLit fuel, codesE, c1E, c2E, hfPf, hc1Pf, hc2Pf,
          mkListStrRefl l, mkBoolTrueRefl]
      g.assign pf

/-- Close `∀ s ∈ l, s.toList.getD idx d ≠ c`. -/
syntax (name := fastNamesGetDNeStx) "fast_names_getD_ne" : tactic

@[tactic fastNamesGetDNeStx] meta def evalFastNamesGetDNe : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    forallTelescope tgt fun fvars body => do
      let hMemTy ← instantiateMVars (← inferType fvars[1]!)
      let (``Membership.mem, #[_, _, _, l, _]) := hMemTy.getAppFnArgs |
        throwError "fast_names_getD_ne: expected s ∈ l"
      let some (_, lhs, cE) := unpackNe? body | throwError "expected Ne, got {body}"
      let (``List.getD, #[_, _, idxE, dE]) := lhs.getAppFnArgs | throwError "expected List.getD"
      let some idx ← getNatValue? idxE | throwError "expected concrete idx, got {idxE}"
      let strs ← extractStrList l
      checkAllAscii strs
      let fuel := max (idx + 1) ((strs.map String.length).foldl max 0)
      let pow128 := 128 ^ idx
      let codes := strs.map encodeAsciiMeta
      let codesE := mkNatListExpr codes
      let cCode ← extractCharNat cE
      let hidxPf := mkNatLtProof idx fuel
      let hdPf := mkCharNeProof dE cE
      let pf := mkAppN (mkConst ``getD_ne_of_packed)
        #[l, mkNatLit fuel, mkNatLit idx, mkNatLit pow128, mkNatLit cCode, codesE, dE, cE,
          hidxPf, mkNatRefl pow128, mkNatRefl cCode, hdPf,
          mkListStrRefl l, mkBoolTrueRefl]
      g.assign pf

/-- Close `target ∉ l` via packed base-128 codes. -/
syntax (name := fastNamesNotMemStx) "fast_names_not_mem" : tactic

@[tactic fastNamesNotMemStx] meta def evalFastNamesNotMem : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let (``Not, #[memE]) := tgt.getAppFnArgs |
      throwError "fast_names_not_mem: expected `target ∉ l`, got {tgt}"
    let (``Membership.mem, #[_, _, _, l, targetE]) := memE.getAppFnArgs |
      throwError "fast_names_not_mem: expected `target ∈ l`, got {memE}"
    let targetStr ← extractStrLit targetE
    let strs ← extractStrList l
    checkAllAscii (targetStr :: strs)
    let fuel := max targetStr.length ((strs.map String.length).foldl max 0)
    let bound := 128 ^ fuel
    let tCode := encodeAsciiMeta targetStr
    let codes := strs.map encodeAsciiMeta
    let codesE := mkNatListExpr codes
    let htPf := mkNatLtProof tCode bound
    let htEq := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``String) targetE
    let pf := mkAppN (mkConst ``not_mem_of_packed)
      #[l, mkNatLit fuel, mkNatLit bound, mkNatLit tCode, codesE, targetE,
        mkNatRefl bound, htPf, htEq, mkListStrRefl l, mkBoolTrueRefl]
    g.assign pf

/-- Close `∀ s ∈ l, P₁ s ∧ P₂ s ∧ …` where each `Pᵢ s` is `s ≠ t`, `s.toList.take k ≠ p.toList`,
`¬ p.toList <+: s.toList`, or `∀ t, s ≠ p ++ t`, unpacking `l` only once via `avoids_of_packed`. -/
syntax (name := fastNamesAvoidsStx) "fast_names_avoids" : tactic

meta def extractListCharStr (e : Expr) : MetaM (String × Expr) := do
  match e.getAppFnArgs with
  | (``String.toList, #[sE]) =>
    let s ← extractStrLit sE
    pure (s, sE)
  | _ =>
    let mut cs : Array Char := #[]
    let mut cur := e
    while true do
      let c ← whnf cur
      match_expr c with
      | List.nil _ => break
      | List.cons _ hd tl =>
        let n ← extractCharNat hd
        cs := cs.push (Char.ofNat n)
        cur := tl
      | _ => throwError "FastNames: expected List Char, got {c}"
    let s := String.ofList cs.toList
    pure (s, mkStrLit s)

meta partial def splitAnds (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) => a :: splitAnds b
  | _ => [e]

meta def mkListMemProof (idx : ℕ) (ty : Expr) (xs : Expr) : MetaM Expr := do
  -- Proof of `xs[idx] ∈ xs` using `List.mem_cons_self` / `List.mem_cons_of_mem`
  let mut cur := xs
  let mut heads : Array Expr := #[]
  for _ in [0:idx] do
    let (_, #[_, hd, tl]) := cur.getAppFnArgs | throwError "mkListMemProof: out of range"
    heads := heads.push hd
    cur := tl
  let (_, #[_, hd, tl]) := cur.getAppFnArgs | throwError "mkListMemProof: out of range at idx"
  let mut pf := mkApp3 (mkConst ``List.mem_cons_self [Level.zero]) ty hd tl
  for h in heads.reverse do
    pf ← mkAppM ``List.mem_cons_of_mem #[h, pf]
  return pf

@[tactic fastNamesAvoidsStx] meta def evalFastNamesAvoids : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    forallTelescope tgt fun fvars body => do
      unless fvars.size == 2 do
        throwError "fast_names_avoids: expected `∀ s ∈ l, P₁ ∧ ...`, got {tgt}"
      let sVar := fvars[0]!
      let hsVar := fvars[1]!
      let hMemTy ← instantiateMVars (← inferType hsVar)
      let (``Membership.mem, #[_, _, _, l, _]) := hMemTy.getAppFnArgs |
        throwError "fast_names_avoids: expected s ∈ l, got {hMemTy}"
      let strs ← extractStrList l
      checkAllAscii strs
      let conjuncts := splitAnds body
      -- Parse each conjunct:
      -- kind 0: `s ≠ target` → (targetStr, targetExpr)
      -- kind 1: `s.toList.take k ≠ pfx` → (pfxStr, pfxStrExpr)
      -- kind 2: `¬ pfx.toList <+: s.toList` → (pfxStr, pfxStrExpr)
      -- kind 3: `∀ t, s ≠ pfx ++ t` → (pfxStr, pfxStrExpr)
      let mut parsed : Array (ℕ × String × Expr) := #[]
      let mut targets : Array (String × Expr) := #[]
      let mut pfxs : Array (String × Expr) := #[]
      for cj in conjuncts do
        if cj.isForall then
          let pfxE ← forallTelescope cj fun _ b => do
            let some (_, _, rhs) := unpackNe? b | throwError "fast_names_avoids: expected ≠ in {b}"
            let (``HAppend.hAppend, #[_, _, _, _, pE, _]) := rhs.getAppFnArgs |
              throwError "fast_names_avoids: expected pfx ++ t in {rhs}"
            pure pE
          let pStr ← extractStrLit pfxE
          parsed := parsed.push (3, pStr, pfxE)
          pfxs := pfxs.push (pStr, pfxE)
        else if let some (ty, _, rhs) := unpackNe? cj then
          if ty == mkConst ``String then
            let tStr ← extractStrLit rhs
            parsed := parsed.push (0, tStr, rhs)
            targets := targets.push (tStr, rhs)
          else
            let (pStr, pE) ← extractListCharStr rhs
            parsed := parsed.push (1, pStr, pE)
            pfxs := pfxs.push (pStr, pE)
        else
          let (``Not, #[inner]) := cj.getAppFnArgs |
            throwError "fast_names_avoids: expected negation in {cj}"
          match inner.getAppFnArgs with
          | (``List.IsPrefix, #[_, lhs, _]) =>
            let (pStr, pE) ← extractListCharStr lhs
            parsed := parsed.push (2, pStr, pE)
            pfxs := pfxs.push (pStr, pE)
          | _ => throwError "fast_names_avoids: unrecognized conjunct {cj}"
      checkAllAscii (targets.toList.map Prod.fst ++ pfxs.toList.map Prod.fst)
      let maxTargetLen := (targets.toList.map fun p => p.1.length).foldl max 0
      let maxPfxLen := (pfxs.toList.map fun p => p.1.length).foldl max 0
      let fuel := max (max maxTargetLen maxPfxLen) ((strs.map String.length).foldl max 0)
      let bound := 128 ^ fuel
      let codes := strs.map encodeAsciiMeta
      let targetCodes := targets.toList.map fun p => encodeAsciiMeta p.1
      let pfxPairs := pfxs.toList.map fun p => (128 ^ p.1.length, encodeAsciiMeta p.1)
      let codesE := mkNatListExpr codes
      let targetsE := mkNatListExpr targetCodes
      let pfxsE := mkNatPairListExpr pfxPairs
      let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)
      let hav := mkAppN (mkConst ``avoids_of_packed)
        #[l, mkNatLit fuel, mkNatLit bound, codesE, targetsE, pfxsE,
          mkNatRefl bound, mkListStrRefl l, mkBoolTrueRefl]
      -- Now construct `fun s hs => Exists.elim (hav s hs) fun n ⟨hnLt, hsEq, hnt, hnp⟩ => ...`
      let bodyPf ← do
        let hEx := mkApp2 hav sVar hsVar
        let hExTy ← inferType hEx
        let .app (.app (.const ``Exists _) _) (.lam _ _ exBody _) := hExTy |
          throwError "fast_names_avoids: unexpected avoids_of_packed type"
        Meta.withLocalDeclD `n (mkConst ``Nat) fun nVar => do
          let exBodyN := exBody.instantiate1 nVar
          Meta.withLocalDeclD `hAll exBodyN fun hAllVar => do
            let hnLt ← mkAppM ``And.left #[hAllVar]
            let hRest1 ← mkAppM ``And.right #[hAllVar]
            let hsEq ← mkAppM ``And.left #[hRest1]
            let hRest2 ← mkAppM ``And.right #[hRest1]
            let hnt ← mkAppM ``And.left #[hRest2]
            let hnp ← mkAppM ``And.right #[hRest2]
            let mut tIdx := 0
            let mut pIdx := 0
            let mut cjPfs : Array Expr := #[]
            for (kind, str, expr) in parsed do
              if kind == 0 then
                let tCode := encodeAsciiMeta str
                let hmemT ← mkListMemProof tIdx (mkConst ``Nat) targetsE
                let hne := mkApp2 hnt (mkNatLit tCode) hmemT
                let htLt := mkNatLtProof tCode bound
                let htEq := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``String) expr
                let pf0 := mkAppN (mkConst ``ne_of_code_ne)
                  #[mkNatLit fuel, nVar, mkNatLit tCode, expr, hnLt, htLt, htEq, hne]
                -- transport along `hsEq : s = String.ofList (natToChars fuel n)`
                let pf ← mkEqMP (← mkAppM ``congrArg #[← mkLambdaFVars #[sVar] (← mkAppM ``Ne #[sVar, expr]), ← mkEqSymm hsEq]) pf0
                cjPfs := cjPfs.push pf
                tIdx := tIdx + 1
              else
                let k := str.length
                let pow128 := 128 ^ k
                let pCode := encodeAsciiMeta str
                let pr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
                  (mkConst ``Nat) (mkConst ``Nat) (mkNatLit pow128) (mkNatLit pCode)
                let hmemP ← mkListMemProof pIdx pairTy pfxsE
                let hmod := mkApp2 hnp pr hmemP
                let hkPf := mkNatLeProof k fuel
                let hlenPf := mkNatRefl k
                let hsmallPf ← mkAllCharLt128Proof expr
                let htake0 := mkAppN (mkConst ``take_ne_of_mod_ne)
                  #[mkNatLit fuel, nVar, mkNatLit k, expr, hkPf, hlenPf, hsmallPf, hmod]
                let htake ← do
                  let m ← mkLambdaFVars #[sVar] (← mkAppM ``Ne
                    #[← mkAppM ``List.take #[mkNatLit k, ← mkAppM ``String.toList #[sVar]],
                      ← mkAppM ``String.toList #[expr]])
                  mkEqMP (← mkAppM ``congrArg #[m, ← mkEqSymm hsEq]) htake0
                let pf ←
                  if kind == 1 then pure htake
                  else if kind == 2 then
                    pure (mkAppN (mkConst ``not_prefix_of_take_ne_len) #[mkNatLit k, sVar, expr, hlenPf, htake])
                  else
                    Meta.withLocalDeclD `t (mkConst ``String) fun tVar => do
                      let body3 := mkAppN (mkConst ``ne_append_of_take_ne_len)
                        #[mkNatLit k, sVar, expr, tVar, hlenPf, htake]
                      mkLambdaFVars #[tVar] body3
                cjPfs := cjPfs.push pf
                pIdx := pIdx + 1
            -- Combine `cjPfs` right-associatively with `And.intro`
            let mut combined := cjPfs.back!
            for pf in cjPfs.pop.reverse do
              combined ← mkAppM ``And.intro #[pf, combined]
            let cont ← mkLambdaFVars #[nVar, hAllVar] combined
            mkAppM ``Exists.elim #[hEx, cont]
      let fullPf ← mkLambdaFVars #[sVar, hsVar] bodyPf
      g.assign fullPf

/-- Close `(s : String) ∈ (l : List String)` via `l[i]? = some s` (`rfl`, zero string unfoldings). -/
syntax (name := fastNamesMemStx) "fast_names_mem" : tactic

@[tactic fastNamesMemStx] meta def evalFastNamesMem : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let (``Membership.mem, #[_, _, _, l, s]) := tgt.getAppFnArgs |
    throwError "fast_names_mem: expected `s ∈ l`, got {tgt}"
  let sv ← extractStrLit s
  let strs ← extractStrList l
  let i := strs.idxOf sv
  unless i < strs.length do
    throwError "fast_names_mem: {sv} not found in list"
  let someS := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) s
  let eqRefl := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)) someS
  let pf ← mkAppOptM ``mem_of_getElem?_eq_some #[none, some l, some s, some (mkNatLit i), some eqRefl]
  g.assign pf

/-- Given `hsrc : src.Nodup`, close `dst.Nodup ∧ ∀ x ∈ dst, x ∈ src` with zero string unfoldings. -/
syntax (name := fastNamesPermStx) "fast_names_perm_nodup_subset " term : tactic

@[tactic fastNamesPermStx] meta def evalFastNamesPerm : Tactic := fun stx => withMainContext do
  let hExpr ← elabTerm stx[1] none
  let hType ← instantiateMVars (← inferType hExpr)
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let (``And, #[lhs, _]) := tgt.getAppFnArgs |
    throwError "fast_names_perm_nodup_subset: expected `dst.Nodup ∧ ∀ x ∈ dst, x ∈ src`"
  let some dst := lhs.getAppArgs[1]? | throwError "fast_names_perm_nodup_subset: expected dst.Nodup"
  let some src := hType.getAppArgs[1]? | throwError "fast_names_perm_nodup_subset: expected src.Nodup"
  let srcStrs ← extractStrList src
  let dstStrs ← extractStrList dst
  let perm := dstStrs.map (fun s => srcStrs.idxOf s)
  let invPerm := (List.range srcStrs.length).map (fun i => perm.idxOf i)
  let permE := mkNatListExpr perm
  let invPermE := mkNatListExpr invPerm
  let rangeE := mkApp (mkConst ``List.range) (mkNatLit perm.length)
  let dstRefl := mkListStrRefl dst
  let emptyStr := mkStrLit ""
  let pf := mkAppN (mkConst ``nodup_and_subset_of_perm)
    #[mkConst ``String, emptyStr, src, dst, permE, invPermE,
      hExpr, dstRefl, mkListNatRefl rangeE, mkBoolTrueRefl]
  g.assign pf

/-- Close `∃ n'' ∈ N, N.idxOf n < N.idxOf n'' ∧ j = idx n''` using `hN : N.Nodup` and
`hj : idx n' = j` with zero kernel string unfoldings. -/
syntax (name := fastNamesCallsForwardStx) "fast_names_calls_forward " term:arg term:arg : tactic

@[tactic fastNamesCallsForwardStx] meta def evalFastNamesCallsForward : Tactic := fun stx =>
  withMainContext do
    let hNExpr ← elabTerm stx[1] none
    let hjExpr ← elabTerm stx[2] none
    let hjType ← whnf (← instantiateMVars (← inferType hjExpr))
    let (``Eq, #[_, lhsEq, _]) := hjType.getAppFnArgs |
      throwError "fast_names_calls_forward: expected equality hypothesis"
    let some n'Expr := lhsEq.getAppArgs[0]? |
      throwError "fast_names_calls_forward: expected `idx n' = j`, got {hjType}"
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let hNType ← instantiateMVars (← inferType hNExpr)
    let some NExpr := hNType.getAppArgs[1]? |
      throwError "fast_names_calls_forward: expected N.Nodup"
    let .app (.app (.const ``Exists _) _) (.lam _ _ body1 _) := tgt |
      throwError "fast_names_calls_forward: unexpected goal shape {tgt}"
    let (``And, #[_, body2]) := body1.getAppFnArgs |
      throwError "fast_names_calls_forward: unexpected goal shape 2: {body1}"
    let (``And, #[ltExpr, _]) := body2.getAppFnArgs |
      throwError "fast_names_calls_forward: unexpected goal shape 3: {body2}"
    let (``LT.lt, #[_, _, idxOfN, _]) := ltExpr.getAppFnArgs |
      throwError "fast_names_calls_forward: expected idxOf < idxOf"
    let some nExpr := idxOfN.getAppArgs[2]? |
      throwError "fast_names_calls_forward: cannot extract caller name from {idxOfN}"
    let nStr ← extractStrLit nExpr
    let n'Str ← extractStrLit n'Expr
    let NStrs ← extractStrList NExpr
    let i := NStrs.idxOf nStr
    let k := NStrs.idxOf n'Str
    unless i < NStrs.length && k < NStrs.length && i < k do
      throwError "fast_names_calls_forward: invalid order ({nStr}@{i}, {n'Str}@{k})"
    let someN := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) nExpr
    let someN' := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) n'Expr
    let optStrTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``String)
    let hiRefl := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optStrTy someN
    let hkRefl := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optStrTy someN'
    let pf ← mkAppOptM ``exists_callsForward_of_getElem?
      #[some (mkConst ``String), none, some NExpr, some hNExpr,
        some nExpr, some n'Expr, none, none,
        some (mkNatLit i), some (mkNatLit k),
        some hjExpr, some hiRefl, some hkRefl, some mkBoolTrueRefl]
    g.assign pf

end

end MinorDecomp.Wram.FastNames
