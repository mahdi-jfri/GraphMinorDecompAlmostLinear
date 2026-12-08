module

public import MinorDecomp.Flow.Spec
public import MinorDecomp.Flow.Augment
public import WordRAM.Std.Stack
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# WordRAM procedures and internal specifications for disjoint paths

This file defines the WordRAM procedures implementing `k` rounds of augmenting-path search on the
split-vertex residual graph without materializing the residual graph explicitly:

* `flowBfsScanOut`: scans the incidences of `outNode u`, relaxing forward graph-edge arcs
  `outNode u → inNode v` using `enqueue` from `WordRAM/Std/Stack.lean`.
* `flowBfsRound`: performs one breadth-first search round in the residual graph using `fill`
  (`WordRAM/Std/Array.lean`) and `enqueue`/`dequeue`/`queueSize` (`WordRAM/Std/Stack.lean`).
* `flowAugRemove` and `flowAugAdd`: the two augmentation passes along the BFS parent chain,
  matching `removeBackward` and `addForward` of `MinorDecomp/Flow/Augment.lean`.
* `flowWriteOnePath` and `flowWritePaths`: write `k` extracted `A–B` paths (with vertex lists and
  edge-number lists) into the output buffer.
* `flowWriteSep`: writes the separator `cutList` into the output buffer when no augmenting path
  exists.
* `disjointPaths`: the top-level procedure meeting `disjointPathsSpec`, bundled in `flowMod`.

It also defines the list representations of `FlowState`, the BFS invariant `FlowBfsInv`, and the
bridges from `FlowBfsInv` to `AugPath` and `IsClosedNoSink`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## List representations of `FlowState` -/

/-- `used` array of length `n`: `1` if `f.used v = true`, `0` otherwise. -/
def usedList (n : ℕ) (f : FlowState) : List ℕ :=
  (List.range n).map fun v => if f.used v then 1 else 0

/-- `nextV` array of length `n`: `w` if `f.nextV v = some w`, `n` if `none`. -/
def nextVList (n : ℕ) (f : FlowState) : List ℕ :=
  (List.range n).map fun v => (f.nextV v).getD n

/-- `nextE` array of length `n`: `f.nextE v`. -/
def nextEList (n : ℕ) (f : FlowState) : List ℕ :=
  (List.range n).map f.nextE

/-- `prevV` array of length `n`: `u` if `f.prevV v = some u`, `n` if `none`. -/
def prevVList (n : ℕ) (f : FlowState) : List ℕ :=
  (List.range n).map fun v => (f.prevV v).getD n

@[sep_len] theorem length_usedList (n : ℕ) (f : FlowState) : (usedList n f).length = n := by
  simp [usedList]

@[sep_len] theorem length_nextVList (n : ℕ) (f : FlowState) : (nextVList n f).length = n := by
  simp [nextVList]

@[sep_len] theorem length_nextEList (n : ℕ) (f : FlowState) : (nextEList n f).length = n := by
  simp [nextEList]

@[sep_len] theorem length_prevVList (n : ℕ) (f : FlowState) : (prevVList n f).length = n := by
  simp [prevVList]

theorem usedList_empty (n : ℕ) : usedList n FlowState.empty = List.replicate n 0 := by
  refine List.ext_getElem (by simp [usedList]) fun i hi _ => ?_
  simp [usedList, FlowState.empty]

theorem nextVList_empty (n : ℕ) : nextVList n FlowState.empty = List.replicate n n := by
  refine List.ext_getElem (by simp [nextVList]) fun i hi _ => ?_
  simp [nextVList, FlowState.empty]

theorem nextEList_empty (n : ℕ) : nextEList n FlowState.empty = List.replicate n 0 := by
  refine List.ext_getElem (by simp [nextEList]) fun i hi _ => ?_
  simp [nextEList, FlowState.empty]

theorem prevVList_empty (n : ℕ) : prevVList n FlowState.empty = List.replicate n n := by
  refine List.ext_getElem (by simp [prevVList]) fun i hi _ => ?_
  simp [prevVList, FlowState.empty]

theorem usedList_getElem {n v : ℕ} (f : FlowState) (h : v < (usedList n f).length) :
    (usedList n f)[v]'h = if f.used v then 1 else 0 := by
  simp [usedList]

theorem nextVList_getElem {n v : ℕ} (f : FlowState) (h : v < (nextVList n f).length) :
    (nextVList n f)[v]'h = (f.nextV v).getD n := by
  simp [nextVList]

theorem nextEList_getElem {n v : ℕ} (f : FlowState) (h : v < (nextEList n f).length) :
    (nextEList n f)[v]'h = f.nextE v := by
  simp [nextEList]

theorem prevVList_getElem {n v : ℕ} (f : FlowState) (h : v < (prevVList n f).length) :
    (prevVList n f)[v]'h = (f.prevV v).getD n := by
  simp [prevVList]

theorem usedList_set (n : ℕ) (f : FlowState) (u : ℕ) (b : Bool) :
    (usedList n f).set u (if b then 1 else 0) =
      usedList n { f with used := Function.update f.used u b } := by
  refine List.ext_getElem (by simp [usedList]) fun i hi _ => ?_
  simp only [List.length_set, length_usedList] at hi
  simp only [usedList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : u = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem nextVList_set_none (n : ℕ) (f : FlowState) (u : ℕ) :
    (nextVList n f).set u n = nextVList n { f with nextV := Function.update f.nextV u none } := by
  refine List.ext_getElem (by simp [nextVList]) fun i hi _ => ?_
  simp only [List.length_set, length_nextVList] at hi
  simp only [nextVList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : u = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem nextVList_set_some (n : ℕ) (f : FlowState) (u v : ℕ) :
    (nextVList n f).set u v =
      nextVList n { f with nextV := Function.update f.nextV u (some v) } := by
  refine List.ext_getElem (by simp [nextVList]) fun i hi _ => ?_
  simp only [List.length_set, length_nextVList] at hi
  simp only [nextVList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : u = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem nextEList_set (n : ℕ) (f : FlowState) (u e : ℕ) :
    (nextEList n f).set u e = nextEList n { f with nextE := Function.update f.nextE u e } := by
  refine List.ext_getElem (by simp [nextEList]) fun i hi _ => ?_
  simp only [List.length_set, length_nextEList] at hi
  simp only [nextEList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : u = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem prevVList_set_none (n : ℕ) (f : FlowState) (v : ℕ) :
    (prevVList n f).set v n = prevVList n { f with prevV := Function.update f.prevV v none } := by
  refine List.ext_getElem (by simp [prevVList]) fun i hi _ => ?_
  simp only [List.length_set, length_prevVList] at hi
  simp only [prevVList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : v = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem prevVList_set_some (n : ℕ) (f : FlowState) (v u : ℕ) :
    (prevVList n f).set v u =
      prevVList n { f with prevV := Function.update f.prevV v (some u) } := by
  refine List.ext_getElem (by simp [prevVList]) fun i hi _ => ?_
  simp only [List.length_set, length_prevVList] at hi
  simp only [prevVList, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : v = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ## Queue and block layout helpers -/

/-- Collapse a queue assertion back into a raw block of `cap + 2` cells. -/
theorem queue_le_block (q cap hd : ℕ) (l : List ℕ) :
    Assn.queue q cap hd l ≤ Assn.block q (cap + 2) := by
  rw [Assn.queue]
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun hle => ?_
  have h0 : (q ↦ hd) ≤ Assn.block q 1 := Assn.pointsTo_le_block q hd
  have h1 : (q + 1 ↦ hd + l.length) ≤ Assn.block (q + 1) 1 := Assn.pointsTo_le_block (q + 1) _
  have h2 : Assn.list (q + 2 + hd) l ≤ Assn.block (q + 2 + hd) l.length := Assn.list_le_block rfl
  have hbuf : Assn.block (q + 2) hd * Assn.block (q + 2 + hd) l.length *
      Assn.block (q + 2 + hd + l.length) (cap - hd - l.length) = Assn.block (q + 2) cap := by
    rw [← Assn.block_add (q + 2) hd l.length,
      show q + 2 + hd + l.length = q + 2 + (hd + l.length) by wr_omega,
      ← Assn.block_add (q + 2) (hd + l.length) (cap - hd - l.length),
      show hd + l.length + (cap - hd - l.length) = cap by wr_omega]
  have htot : Assn.block q 1 * Assn.block (q + 1) 1 * Assn.block (q + 2) cap =
      Assn.block q (cap + 2) := by
    rw [← Assn.block_add q 1 1, show q + (1 + 1) = q + 2 by wr_omega, ← Assn.block_add q 2 cap,
      show 2 + cap = cap + 2 by wr_omega]
  calc (q ↦ hd) * ((q + 1 ↦ hd + l.length) * (Assn.block (q + 2) hd *
        (Assn.list (q + 2 + hd) l * Assn.block (q + 2 + hd + l.length) (cap - hd - l.length))))
      ≤ Assn.block q 1 * (Assn.block (q + 1) 1 * (Assn.block (q + 2) hd *
        (Assn.block (q + 2 + hd) l.length * Assn.block (q + 2 + hd + l.length) (cap - hd - l.length)))) := by
        gcongr
    _ = Assn.block q 1 * Assn.block (q + 1) 1 * (Assn.block (q + 2) hd *
        Assn.block (q + 2 + hd) l.length * Assn.block (q + 2 + hd + l.length) (cap - hd - l.length)) := by
        ac_rfl
    _ = Assn.block q (cap + 2) := by rw [hbuf, htot]

/-- Open the first two cells of a block of `cap + 2` cells (for resetting queue head and tail). -/
theorem block_open_two (q cap : ℕ) :
    Assn.block q (cap + 2) = ⨆ (y₀ : ℕ) (y₁ : ℕ), (q ↦ y₀) * (q + 1 ↦ y₁) * Assn.block (q + 2) cap := by
  rw [show cap + 2 = (cap + 1) + 1 by wr_omega, Assn.block_succ]
  congr 1; funext y₀
  rw [Assn.block_succ, Assn.mul_iSup]
  congr 1; funext y₁
  rw [show q + 1 + 1 = q + 2 by wr_omega, mul_assoc]

/-- Two zero cells followed by a `cap`-cell block form an empty queue of capacity `cap`. -/
theorem queue_of_zeros (q cap : ℕ) :
    (q ↦ 0) * (q + 1 ↦ 0) * Assn.block (q + 2) cap ≤ Assn.queue q cap 0 [] := by
  simp only [Assn.queue, List.length_nil, add_zero, Assn.block_zero, Assn.list_nil, mul_one,
    Nat.sub_zero, Assn.pure_of_holds (Nat.zero_le cap), one_mul]
  exact le_rfl

/-! ## BFS invariant and parent-chain bridges -/

/-- Invariant of one residual-graph BFS round after `hd` discovered split nodes have been expanded. -/
structure FlowBfsInv (G : Graph) (V A B : Set ℕ) (f : FlowState) (n hd : ℕ)
    (Qs vis par parE : List ℕ) (found : ℕ) : Prop where
  vis_len : vis.length = n + n
  par_len : par.length = n + n
  parE_len : parE.length = n
  hd_le : hd ≤ Qs.length
  nodup : Qs.Nodup
  lt : ∀ x ∈ Qs, x < n + n
  vis_iff : ∀ x < n + n, x ∈ Qs ↔ vis.getD x 0 ≠ 0
  parent_ok : ∀ i (hi : i < Qs.length),
    let x := Qs[i]'hi
    (SplitNode.ofNat n x).vertex ∈ V ∧
    ((par.getD x 0 = n + n ∧ ∃ a, a ∈ V ∧ a ∈ A ∧ x = a) ∨
     (∃ (j : ℕ) (hji : j < i),
       let p := Qs[j]'(by wr_omega)
       par.getD x 0 = p ∧
       ResStep G V A B f (SplitNode.ofNat n p) (SplitNode.ofNat n x)
         (if n ≤ p ∧ x < n ∧ p - n ≠ x then some (parE.getD x 0) else none)))
  closed : ∀ x ∈ Qs.take hd, ∀ y e?,
    ResStep G V A B f (SplitNode.ofNat n x) y e? → y.toNat n ∈ Qs
  sources : ∀ v, v ∈ V → v ∈ A → v ∈ Qs
  found_ok :
    (found = n + n ∧ ∀ b, b ∈ V → b ∈ B → b + n ∉ Qs) ∨
    (found ∈ Qs ∧ ∃ b, b ∈ V ∧ b ∈ B ∧ found = b + n)

private theorem nodup_length_le_bound {m : ℕ} {l : List ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x < m) :
    l.length ≤ m := by
  rw [← List.toFinset_card_of_nodup hl]
  calc l.toFinset.card ≤ (Finset.range m).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.mpr (h x (List.mem_toFinset.mp hx))
    _ = m := Finset.card_range m

theorem FlowBfsInv.length_le {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ} (hi : FlowBfsInv G V A B f n hd Qs vis par parE found) :
    Qs.length ≤ n + n :=
  nodup_length_le_bound hi.nodup hi.lt

theorem FlowBfsInv.length_lt {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ} (hi : FlowBfsInv G V A B f n hd Qs vis par parE found)
    {x : ℕ} (hx : x < n + n) (hvis : vis.getD x 0 = 0) : Qs.length < n + n := by
  have hnot : x ∉ Qs := fun h => (hi.vis_iff x hx).mp h hvis
  have := nodup_length_le_bound (List.nodup_cons.mpr ⟨hnot, hi.nodup⟩)
    (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz; exacts [hx, hi.lt z hz])
  simpa using this

/-- The residual-closed predicate read off from `vis`. -/
def visPred (n : ℕ) (vis : List ℕ) (z : SplitNode) : Prop :=
  z.vertex < n ∧ vis.getD (z.toNat n) 0 ≠ 0

/-- When the BFS finishes with `found = n + n`, `visPred n vis` satisfies `IsClosedNoSink`. -/
theorem FlowBfsInv.toClosedNoSink {G : Graph} {V A B : Set ℕ} {f : FlowState}
    (hf : IsUnitFlow G V A B f) {n : ℕ} (hV : ∀ v ∈ V, v < n)
    {Qs vis par parE : List ℕ} (hi : FlowBfsInv G V A B f n Qs.length Qs vis par parE (n + n)) :
    IsClosedNoSink G V A B f (visPred n vis) where
  start v hvV hvA := by
    have hv := hV v hvV
    refine ⟨hv, (hi.vis_iff v (by wr_omega)).mp (hi.sources v hvV hvA)⟩
  closed x y e? hx hstep := by
    have hxlt : x.toNat n < n + n := SplitNode.toNat_lt hx.1
    have hxQ : x.toNat n ∈ Qs := (hi.vis_iff _ hxlt).mpr hx.2
    have hstep' : ResStep G V A B f (SplitNode.ofNat n (x.toNat n)) y e? := by
      rwa [SplitNode.ofNat_toNat hx.1]
    have hyQ : y.toNat n ∈ Qs := hi.closed _ (by rw [List.take_length]; exact hxQ) y e? hstep'
    have hyV : y.vertex < n := hV _ (hstep.vertices_mem_V hf).2
    exact ⟨hyV, (hi.vis_iff _ (SplitNode.toNat_lt hyV)).mp hyQ⟩
  noSink b hbV hbB hR := by
    have hb := hV b hbV
    have hQ : b + n ∈ Qs := (hi.vis_iff (b + n) (by wr_omega)).mpr hR.2
    rcases hi.found_ok with ⟨_, hno⟩ | ⟨_, b', _, _, hcontra⟩
    · exact hno b hbV hbB hQ
    · have := hV b' ‹_›; wr_omega

/-- Reverse parent chain of arcs walked by `flowAugRemove` and `flowAugAdd`: starting at `cur`,
repeatedly step to `p = par.getD cur 0` while `p < n + n`, collecting each arc `(ofNat p, ofNat cur, e?)`. -/
def parArcsRev (n : ℕ) (par parE : List ℕ) : ℕ → ℕ → List (SplitNode × SplitNode × Option ℕ)
  | 0, _ => []
  | fuel + 1, cur =>
    let p := par.getD cur 0
    if p < n + n then
      (SplitNode.ofNat n p, SplitNode.ofNat n cur,
        if n ≤ p ∧ cur < n ∧ p - n ≠ cur then some (parE.getD cur 0) else none) ::
      parArcsRev n par parE fuel p
    else []

/-- Forward parent chain of nodes (from root to `cur`) and edges, built from a `FlowBfsInv`. -/
private theorem parChain_spec {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ} (hV : ∀ v ∈ V, v < n)
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found) :
    ∀ (fuel idx : ℕ) (hidx : idx < Qs.length), idx < fuel →
      let x := Qs[idx]'hidx
      ∃ (ns : List SplitNode) (es : List (Option ℕ)),
        ns.Nodup ∧ ∃ hlen : es.length + 1 = ns.length,
        (∀ z ∈ ns, ∃ k ≤ idx, ∃ hk : k < Qs.length, z = SplitNode.ofNat n (Qs[k]'hk)) ∧
        (∃ a, a ∈ V ∧ a ∈ A ∧ ns.head? = some (.inNode a)) ∧
        ns.getLast? = some (SplitNode.ofNat n x) ∧
        (∀ i : Fin es.length,
          ResStep G V A B f (ns[i.1]'(by wr_omega)) (ns[i.1 + 1]'(by wr_omega)) (es[i.1]'i.2)) ∧
        ((List.finRange es.length).map fun i =>
          (ns[i.1]'(by wr_omega), ns[i.1 + 1]'(by wr_omega), es[i.1]'i.2)).reverse =
          parArcsRev n par parE fuel x := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; wr_omega
  | succ fuel ih =>
    intro idx hidx hlt
    have hxV := (hi.parent_ok idx hidx).1
    have hpar := (hi.parent_ok idx hidx).2
    rcases hpar with ⟨hp_end, a, haV, haA, hxa⟩ | ⟨j, hji, hp_eq, hstep⟩
    · -- Root node `Qs[idx] = a`
      have ha_lt : a < n := hV a haV
      have hof : SplitNode.ofNat n (Qs[idx]'hidx) = .inNode a := by
        rw [hxa]; simp [SplitNode.ofNat, ha_lt]
      have hpar_not_lt : ¬ (par.getD (Qs[idx]'hidx) 0 < n + n) := by wr_omega
      refine ⟨[.inNode a], [], List.nodup_singleton _, rfl, ?_, ⟨a, haV, haA, rfl⟩, ?_,
        fun i => Fin.elim0 i, ?_⟩
      · intro z hz
        simp only [List.mem_singleton] at hz; subst hz
        exact ⟨idx, le_rfl, hidx, hof.symm⟩
      · simp only [List.getLast?_singleton, hof]
      · simp only [parArcsRev, hp_end, lt_self_iff_false, ↓reduceIte, List.length_nil,
          List.finRange_zero, List.map_nil, List.reverse_nil]
    · -- Non-root node `Qs[idx]` with parent `p = Qs[j]` (`j < idx`)
      have hj_lt : j < Qs.length := by wr_omega
      obtain ⟨ns, es, hnd, hlen, hmem, hhead, hlast, hsteps, harcs⟩ := ih j hj_lt (by wr_omega)
      wr_set x := Qs[idx]'hidx
      wr_set p := Qs[j]'hj_lt
      wr_set e? := if n ≤ p ∧ x < n ∧ p - n ≠ x then some (parE.getD x 0) else none
      have hnotmem : SplitNode.ofNat n x ∉ ns := by
        intro hxin
        obtain ⟨k, hkj, hk_lt, hkeq⟩ := hmem _ hxin
        have hx_lt : x < n + n := hi.lt x (List.getElem_mem hidx)
        have hk_val : Qs[k]'hk_lt < n + n := hi.lt _ (List.getElem_mem hk_lt)
        have hnat : x = Qs[k]'hk_lt := by
          have := congrArg (SplitNode.toNat n) hkeq
          simpa [SplitNode.toNat_ofNat] using this
        have hfin : (⟨idx, hidx⟩ : Fin Qs.length) = ⟨k, hk_lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hi.nodup) hnat
        have : idx = k := Fin.mk.inj hfin
        wr_omega
      have hns_ne : ns ≠ [] := by intro h0; rw [h0] at hlast; simp at hlast
      have hns_last : ns[es.length]'(by wr_omega) = SplitNode.ofNat n p := by
        rw [List.getLast?_eq_getElem?, show ns.length - 1 = es.length by wr_omega,
          List.getElem?_eq_getElem (by wr_omega)] at hlast
        exact Option.some.inj hlast
      refine ⟨ns ++ [SplitNode.ofNat n x], es ++ [e?], ?_, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton _, fun z hz w hw => ?_⟩
        simp only [List.mem_singleton] at hw; subst hw
        intro h; subst h; exact hnotmem hz
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨k, hkj, hk_lt, hkeq⟩ := hmem z hz
          exact ⟨k, by wr_omega, hk_lt, hkeq⟩
        · simp only [List.mem_singleton] at hz; subst hz
          exact ⟨idx, le_rfl, hidx, rfl⟩
      · obtain ⟨a, haV, haA, ha⟩ := hhead
        refine ⟨a, haV, haA, ?_⟩
        rw [List.head?_append_of_ne_nil _ hns_ne]; exact ha
      · simp
      · intro ⟨i, hi_lt⟩
        simp only [List.length_append, List.length_singleton] at hi_lt
        by_cases hil : i < es.length
        · have h1 : (ns ++ [SplitNode.ofNat n x])[i]'(by simp; wr_omega) = ns[i]'(by wr_omega) :=
            List.getElem_append_left (by wr_omega)
          have h2 : (ns ++ [SplitNode.ofNat n x])[i + 1]'(by simp; wr_omega) = ns[i + 1]'(by wr_omega) :=
            List.getElem_append_left (by wr_omega)
          have h3 : (es ++ [e?])[i]'(by simp; wr_omega) = es[i]'hil :=
            List.getElem_append_left hil
          rw [h1, h2, h3]; exact hsteps ⟨i, hil⟩
        · have hieq : i = es.length := by wr_omega
          subst hieq
          have h1 : (ns ++ [SplitNode.ofNat n x])[es.length]'(by simp; wr_omega) = ns[es.length]'(by wr_omega) :=
            List.getElem_append_left (by wr_omega)
          have h2 : (ns ++ [SplitNode.ofNat n x])[es.length + 1]'(by simp; wr_omega) = SplitNode.ofNat n x := by
            rw [List.getElem_append_right (by wr_omega)]
            simp [show es.length + 1 - ns.length = 0 by wr_omega]
          have h3 : (es ++ [e?])[es.length]'(by simp) = e? := by
            rw [List.getElem_append_right le_rfl]; simp
          rw [h1, h2, h3, hns_last]
          exact hstep
      · -- Show the reversed arcs match `parArcsRev`!
        have hp_lt : p < n + n := hi.lt p (List.getElem_mem hj_lt)
        have hpar_eq : par.getD x 0 = p := hp_eq
        have hrev_eq : ((List.finRange (es ++ [e?]).length).map fun i =>
            ((ns ++ [SplitNode.ofNat n x])[i.1]'(by have hi2 := i.2; simp only [List.length_append, List.length_singleton] at hi2 ⊢; wr_omega),
             (ns ++ [SplitNode.ofNat n x])[i.1 + 1]'(by have hi2 := i.2; simp only [List.length_append, List.length_singleton] at hi2 ⊢; wr_omega),
             (es ++ [e?])[i.1]'i.2)) =
            ((List.finRange es.length).map fun i =>
              (ns[i.1]'(by wr_omega), ns[i.1 + 1]'(by wr_omega), es[i.1]'i.2)) ++
            [(SplitNode.ofNat n p, SplitNode.ofNat n x, e?)] := by
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at h1
          simp only [List.getElem_map, List.getElem_finRange]
          by_cases hil : i < es.length
          · have hltL : i < ((List.finRange es.length).map fun i =>
                (ns[i.1]'(by wr_omega), ns[i.1 + 1]'(by wr_omega), es[i.1]'i.2)).length := by
              simp [hil]
            rw [List.getElem_append_left hltL]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
            exact Prod.ext (List.getElem_append_left (by wr_omega))
              (Prod.ext (List.getElem_append_left (by wr_omega)) (List.getElem_append_left hil))
          · have hieq : i = es.length := by wr_omega
            subst hieq
            have hge : ((List.finRange es.length).map fun i =>
                (ns[i.1]'(by wr_omega), ns[i.1 + 1]'(by wr_omega), es[i.1]'i.2)).length ≤ es.length := by
              simp
            rw [List.getElem_append_right hge]
            simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton,
              Fin.val_cast]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · dsimp only; rw [List.getElem_append_left (by wr_omega), hns_last]
            · dsimp only
              have hge2 : ns.length ≤ es.length + 1 := by wr_omega
              rw [List.getElem_append_right hge2]
              simp
            · dsimp only; rw [List.getElem_append_right le_rfl]; simp
        rw [hrev_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, harcs]
        simp only [parArcsRev, hpar_eq, hp_lt, ↓reduceIte, e?]

/-- When `FlowBfsInv` finds a sink `found < n + n`, the parent chain from `found` yields a valid
`AugPath G V A B f` whose reversed arc list equals `parArcsRev n par parE (n + n) found`. -/
theorem FlowBfsInv.toAugPath {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ} (hV : ∀ v ∈ V, v < n)
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found) (hfound : found < n + n) :
    ∃ P : AugPath G V A B f, P.arcs.reverse = parArcsRev n par parE (n + n) found := by
  have hbranch : found ∈ Qs ∧ ∃ b, b ∈ V ∧ b ∈ B ∧ found = b + n := by
    rcases hi.found_ok with ⟨heq, _⟩ | hok
    · wr_omega
    · exact hok
  obtain ⟨hmem, b, hbV, hbB, hfb⟩ := hbranch
  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
  have hle := hi.length_le
  obtain ⟨ns, es, hnd, hlen, -, hhead, hlast, hsteps, harcs⟩ :=
    parChain_spec hV hi (n + n) idx hidx (by wr_omega)
  have hb_lt : b < n := hV b hbV
  have hof : SplitNode.ofNat n (Qs[idx]'hidx) = .outNode b := by
    rw [hidx_eq, hfb]
    simp [SplitNode.ofNat, show ¬ (b + n < n) by wr_omega]
  rw [hof] at hlast
  rw [hidx_eq] at harcs
  exact ⟨⟨ns, es, hnd, hlen, hhead, ⟨b, hbV, hbB, hlast⟩, hsteps⟩, harcs⟩

/-! ## WordRAM procedures -/

/-- Scan the incidences of `outNode u` (`u < n`, `u ∉ B`), relaxing forward graph-edge arcs
`outNode u → inNode v` (`v ≠ u`, `v ∈ V \ A`, `vis[v] = 0`). -/
wram_def flowBfsScanOut (enqP : ℕ) (o, b, e, n, mA, mV, visA, parA, parEA, q, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  un := u + n
  for j in lo .. hi {
    v := mem[b + j]
    if v == u {
      skip
    } else {
      if mem[mV + v] {
        if mem[mA + v] == 0 {
          if mem[visA + v] == 0 {
            mem[visA + v] := 1
            mem[parA + v] := un
            mem[parEA + v] := mem[e + j]
            r := enqP(q, v)
          }
        }
      }
    }
  }
  return 0
}

/-- One BFS round in the split-vertex residual graph. Returns `found < 2 * n` (the discovered sink
`b + n` with `b ∈ V ∩ B`) if an augmenting path exists, or `2 * n` otherwise. -/
wram_def flowBfsRound (fillP enqP deqP qszP scanOutP : ℕ)
    (o, b, e, n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q) {
  nn := n + n
  r := fillP(visA, nn, 0)
  mem[q] := 0
  mem[q + 1] := 0
  for v in 0 .. n {
    if mem[mV + v] {
      if mem[mA + v] {
        mem[visA + v] := 1
        mem[parA + v] := nn
        r := enqP(q, v)
      }
    }
  }
  found := nn
  sz := qszP(q)
  while sz {
    x := deqP(q)
    if x < n {
      if mem[usedA + x] == 0 {
        y := x + n
        if mem[visA + y] == 0 {
          mem[visA + y] := 1
          mem[parA + y] := x
          r := enqP(q, y)
          if mem[mB + x] {
            if found == nn {
              found := y
            }
          }
        }
      } else {
        u := mem[prevVA + x]
        if u < n {
          y := u + n
          if mem[visA + y] == 0 {
            mem[visA + y] := 1
            mem[parA + y] := x
            r := enqP(q, y)
          }
        }
      }
    } else {
      u := x - n
      if mem[usedA + u] {
        if mem[visA + u] == 0 {
          mem[visA + u] := 1
          mem[parA + u] := x
          r := enqP(q, u)
        }
      }
      if mem[mB + u] == 0 {
        r := scanOutP(o, b, e, n, mA, mV, visA, parA, parEA, q, u)
      }
    }
    sz := qszP(q)
  }
  return found
}

/-- Pass 1 of augmentation: walk backward along `parA` from `found`, clearing every backward vertex
arc (`outNode u → inNode u`) and backward edge arc (`inNode v → outNode u`). -/
wram_def flowAugRemove (n, usedA, nextVA, prevVA, parA, found) {
  nn := n + n
  cur := found
  p := mem[parA + cur]
  while p < nn {
    if p < n {
      w := cur - n
      if w == p {
        skip
      } else {
        mem[nextVA + w] := n
        mem[prevVA + p] := n
      }
    } else {
      u := p - n
      if u == cur {
        mem[usedA + u] := 0
      }
    }
    cur := p
    p := mem[parA + cur]
  }
  return 0
}

/-- Pass 2 of augmentation: walk backward along `parA` from `found`, inserting every forward vertex
arc (`inNode u → outNode u`) and forward edge arc (`outNode u → inNode v` with edge `parEA[v]`). -/
wram_def flowAugAdd (n, usedA, nextVA, nextEA, prevVA, parA, parEA, found) {
  nn := n + n
  cur := found
  p := mem[parA + cur]
  while p < nn {
    if p < n {
      w := cur - n
      if w == p {
        mem[usedA + p] := 1
      }
    } else {
      u := p - n
      if u == cur {
        skip
      } else {
        mem[nextVA + u] := cur
        mem[nextEA + u] := mem[parEA + cur]
        mem[prevVA + cur] := u
      }
    }
    cur := p
    p := mem[parA + cur]
  }
  return 0
}

/-- Write the encoding `Path.encode (tracePath n f a)` starting at `pos` and return the new output
pointer `pos + (Path.encode (tracePath n f a)).length`. -/
wram_def flowWriteOnePath (n, nextVA, nextEA, a, pos) {
  len := 0
  v := a
  while v < n {
    mem[pos + 1 + len] := v
    len := len + 1
    v := mem[nextVA + v]
  }
  mem[pos] := len
  pos := pos + 1 + len
  mem[pos] := len - 1
  pos := pos + 1
  v := a
  nv := mem[nextVA + v]
  while nv < n {
    mem[pos] := mem[nextEA + v]
    pos := pos + 1
    v := nv
    nv := mem[nextVA + v]
  }
  return pos
}

/-- Write `0 :: k :: (extractPaths n A f).flatMap Path.encode` starting at `outA` and return the
new output pointer. -/
wram_def flowWritePaths (writeOneP : ℕ) (n, mA, usedA, nextVA, nextEA, outA, k) {
  mem[outA] := 0
  mem[outA + 1] := k
  pos := outA + 2
  for a in 0 .. n {
    if mem[usedA + a] {
      if mem[mA + a] {
        pos := writeOneP(n, nextVA, nextEA, a, pos)
        skip
      }
    }
  }
  return pos
}

/-- Write `1 :: encList (cutList n V (visPred n vis)) ++ encList (reachList n V (visPred n vis))`
starting at `outA` and return the new output pointer. -/
wram_def flowWriteSep (n, mV, visA, outA) {
  mem[outA] := 1
  cnt := 0
  for v in 0 .. n {
    if mem[mV + v] {
      if mem[visA + v] {
        if mem[visA + v + n] == 0 {
          mem[outA + 2 + cnt] := v
          cnt := cnt + 1
        }
      }
    }
  }
  mem[outA + 1] := cnt
  posA := outA + 2 + cnt
  cntA := 0
  for v in 0 .. n {
    if mem[mV + v] {
      if mem[visA + v] {
        mem[posA + 1 + cntA] := v
        cntA := cntA + 1
      }
    }
  }
  mem[posA] := cntA
  return posA + 1 + cntA
}

/-- Top-level disjoint-paths procedure: runs up to `k` rounds of augmentation in the split-vertex
residual graph, returning `h + flowSpace n` after writing either `k` vertex-disjoint `A–B` paths
or a minimum `A–B` separator of size `< k` together with its reachable side at `h`. -/
wram_def disjointPaths (fillP qnewP bfsP augRemP augAddP wPathsP wSepP : ℕ)
    (o, b, e, n, mA, mB, mV, k, h) {
  nn := n + n
  outEnd := h + nn + n + 3
  usedA := outEnd
  nextVA := usedA + n
  nextEA := nextVA + n
  prevVA := nextEA + n
  visA := prevVA + n
  parA := visA + nn
  parEA := parA + nn
  qA := parEA + n
  endH := qA + nn + 2
  if k == 0 {
    return endH
  }
  if n == 0 {
    mem[h] := 1
    return endH
  }
  r := fillP(nextVA, n, n)
  r := fillP(prevVA, n, n)
  r := qnewP(qA, nn)
  j := 0
  done := 0
  while done == 0 {
    found := bfsP(o, b, e, n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, qA)
    if found < nn {
      r := augRemP(n, usedA, nextVA, prevVA, parA, found)
      r := augAddP(n, usedA, nextVA, nextEA, prevVA, parA, parEA, found)
      j := j + 1
      if j == k {
        done := 1
      }
    } else {
      done := 1
    }
  }
  if j == k {
    r := wPathsP(n, mA, usedA, nextVA, nextEA, h, k)
  } else {
    r := wSepP(n, mV, visA, h)
  }
  return endH
}

/-! ## Internal procedure specifications -/

/-- Named value for `flowBfsScanOut`. -/
structure ScanOutVal where
  G : Graph
  inc : ℕ → List (ℕ × ℕ)
  markA : List ℕ
  markV : List ℕ
  B : Set ℕ
  f : FlowState
  hd : ℕ
  Qs : List ℕ
  vis : List ℕ
  par : List ℕ
  parE : List ℕ
  found : ℕ
  u : ℕ

/-- Specification of `flowBfsScanOut`: scans the incidences of `outNode u` (`u ∈ V \ B`), relaxing
every unvisited forward graph-edge neighbor `v ∈ V \ A` (`v ≠ u`), preserving `FlowBfsInv` and
ensuring every forward graph-edge neighbor of `outNode u` is in the resulting `Qs'`. -/
def flowBfsScanOutSpec : Spec ScanOutVal where
  pre x args :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mV : ℕ) (visA : ℕ) (parA : ℕ) (parEA : ℕ) (q : ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mV, visA, parA, parEA, q, x.u] ∧
        x.G.IsValid ∧ IsIncidence x.G x.inc ∧
        x.markA.length = x.G.n ∧ x.markV.length = x.G.n ∧
        x.u < x.G.n ∧ x.hd < x.Qs.length ∧ x.Qs.getD x.hd 0 = x.u + x.G.n ∧
        x.u ∈ markSet x.markV ∧ x.u ∉ x.B ∧
        FlowBfsInv x.G (markSet x.markV) (markSet x.markA) x.B x.f x.G.n x.hd x.Qs x.vis x.par x.parE x.found⌝ *
      Assn.adj o b x.G.n (incNbr x.inc) *
      Assn.list e (targets x.G.n (incEdge x.inc)) *
      Assn.list mA x.markA * Assn.list mV x.markV *
      Assn.list visA x.vis * Assn.list parA x.par * Assn.list parEA x.parE *
      Assn.queue q (x.G.n + x.G.n) (x.hd + 1) (x.Qs.drop (x.hd + 1))
  post x args v :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mV : ℕ) (visA : ℕ) (parA : ℕ) (parEA : ℕ) (q : ℕ)
      (Qs' : List ℕ) (vis' : List ℕ) (par' : List ℕ) (parE' : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mV, visA, parA, parEA, q, x.u] ∧ v = 0 ∧
        (∃ new, Qs' = x.Qs ++ new ∧ ∀ z ∈ new, z < x.G.n) ∧
        (∀ p ∈ x.inc x.u, p.1 ≠ x.u → p.1 ∈ markSet x.markV → p.1 ∉ markSet x.markA → p.1 ∈ Qs') ∧
        FlowBfsInv x.G (markSet x.markV) (markSet x.markA) x.B x.f x.G.n x.hd Qs' vis' par' parE' x.found⌝ *
      Assn.adj o b x.G.n (incNbr x.inc) *
      Assn.list e (targets x.G.n (incEdge x.inc)) *
      Assn.list mA x.markA * Assn.list mV x.markV *
      Assn.list visA vis' * Assn.list parA par' * Assn.list parEA parE' *
      Assn.queue q (x.G.n + x.G.n) (x.hd + 1) (Qs'.drop (x.hd + 1))

/-- Named value for `flowBfsRound`. -/
structure BfsRoundVal where
  G : Graph
  inc : ℕ → List (ℕ × ℕ)
  markA : List ℕ
  markB : List ℕ
  markV : List ℕ
  f : FlowState
  vis₀ : List ℕ
  par₀ : List ℕ
  parE₀ : List ℕ

/-- Specification of `flowBfsRound`: performs one complete BFS in the split-vertex residual graph
of `f`, returning `found` (`< 2 * n` if a sink was discovered, `= 2 * n` otherwise) together with
`vis`, `par`, `parE` satisfying `FlowBfsInv` at `hd = Qs.length`. -/
def flowBfsRoundSpec (w : ℕ) : Spec BfsRoundVal where
  pre x args :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ)
      (usedA : ℕ) (prevVA : ℕ) (visA : ℕ) (parA : ℕ) (parEA : ℕ) (q : ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q] ∧
        x.G.IsValid ∧ IsIncidence x.G x.inc ∧
        x.markA.length = x.G.n ∧ x.markB.length = x.G.n ∧ x.markV.length = x.G.n ∧
        IsUnitFlow x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.f ∧
        x.vis₀.length = x.G.n + x.G.n ∧ x.par₀.length = x.G.n + x.G.n ∧
        x.parE₀.length = x.G.n ∧ x.G.n + x.G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.adj o b x.G.n (incNbr x.inc) *
      Assn.list e (targets x.G.n (incEdge x.inc)) *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list usedA (usedList x.G.n x.f) * Assn.list prevVA (prevVList x.G.n x.f) *
      Assn.list visA x.vis₀ * Assn.list parA x.par₀ * Assn.list parEA x.parE₀ *
      Assn.block q (x.G.n + x.G.n + 2)
  post x args found :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ)
      (usedA : ℕ) (prevVA : ℕ) (visA : ℕ) (parA : ℕ) (parEA : ℕ) (q : ℕ)
      (Qs : List ℕ) (vis : List ℕ) (par : List ℕ) (parE : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q] ∧
        found ≤ x.G.n + x.G.n ∧
        FlowBfsInv x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.f
          x.G.n Qs.length Qs vis par parE found⌝ *
      Assn.adj o b x.G.n (incNbr x.inc) *
      Assn.list e (targets x.G.n (incEdge x.inc)) *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list usedA (usedList x.G.n x.f) * Assn.list prevVA (prevVList x.G.n x.f) *
      Assn.list visA vis * Assn.list parA par * Assn.list parEA parE *
      Assn.block q (x.G.n + x.G.n + 2)

/-- Named value for `flowAugRemove` and `flowAugAdd`. -/
structure AugVal where
  G : Graph
  V : Set ℕ
  A : Set ℕ
  B : Set ℕ
  f : FlowState
  fCur : FlowState
  Qs : List ℕ
  vis : List ℕ
  par : List ℕ
  parE : List ℕ
  found : ℕ

/-- Specification of `flowAugRemove`: Pass 1 of augmentation along `parArcsRev`. -/
def flowAugRemoveSpec (w : ℕ) : Spec AugVal where
  pre x args :=
    ⨆ (usedA : ℕ) (nextVA : ℕ) (prevVA : ℕ) (parA : ℕ),
      ⌜args = [x.G.n, usedA, nextVA, prevVA, parA, x.found] ∧
        (∀ v ∈ x.V, v < x.G.n) ∧
        FlowBfsInv x.G x.V x.A x.B x.f x.G.n x.Qs.length x.Qs x.vis x.par x.parE x.found ∧
        x.found < x.G.n + x.G.n ∧ x.found ∈ x.Qs ∧ x.G.n + x.G.n < 2 ^ w⌝ *
      Assn.list usedA (usedList x.G.n x.fCur) *
      Assn.list nextVA (nextVList x.G.n x.fCur) *
      Assn.list prevVA (prevVList x.G.n x.fCur) *
      Assn.list parA x.par
  post x args v :=
    ⨆ (usedA : ℕ) (nextVA : ℕ) (prevVA : ℕ) (parA : ℕ),
      let f' := removeBackward x.fCur (parArcsRev x.G.n x.par x.parE (x.G.n + x.G.n) x.found)
      ⌜args = [x.G.n, usedA, nextVA, prevVA, parA, x.found] ∧ v = 0⌝ *
      Assn.list usedA (usedList x.G.n f') *
      Assn.list nextVA (nextVList x.G.n f') *
      Assn.list prevVA (prevVList x.G.n f') *
      Assn.list parA x.par

/-- Specification of `flowAugAdd`: Pass 2 of augmentation along `parArcsRev`. -/
def flowAugAddSpec (w : ℕ) : Spec AugVal where
  pre x args :=
    ⨆ (usedA : ℕ) (nextVA : ℕ) (nextEA : ℕ) (prevVA : ℕ) (parA : ℕ) (parEA : ℕ),
      ⌜args = [x.G.n, usedA, nextVA, nextEA, prevVA, parA, parEA, x.found] ∧
        (∀ v ∈ x.V, v < x.G.n) ∧
        FlowBfsInv x.G x.V x.A x.B x.f x.G.n x.Qs.length x.Qs x.vis x.par x.parE x.found ∧
        x.found < x.G.n + x.G.n ∧ x.found ∈ x.Qs ∧ x.G.n + x.G.n < 2 ^ w⌝ *
      Assn.list usedA (usedList x.G.n x.fCur) *
      Assn.list nextVA (nextVList x.G.n x.fCur) *
      Assn.list nextEA (nextEList x.G.n x.fCur) *
      Assn.list prevVA (prevVList x.G.n x.fCur) *
      Assn.list parA x.par * Assn.list parEA x.parE
  post x args v :=
    ⨆ (usedA : ℕ) (nextVA : ℕ) (nextEA : ℕ) (prevVA : ℕ) (parA : ℕ) (parEA : ℕ),
      let f' := addForward x.fCur (parArcsRev x.G.n x.par x.parE (x.G.n + x.G.n) x.found)
      ⌜args = [x.G.n, usedA, nextVA, nextEA, prevVA, parA, parEA, x.found] ∧ v = 0⌝ *
      Assn.list usedA (usedList x.G.n f') *
      Assn.list nextVA (nextVList x.G.n f') *
      Assn.list nextEA (nextEList x.G.n f') *
      Assn.list prevVA (prevVList x.G.n f') *
      Assn.list parA x.par * Assn.list parEA x.parE

/-- Named value for `flowWriteOnePath`. -/
structure WriteOneVal where
  G : Graph
  V : Set ℕ
  A : Set ℕ
  B : Set ℕ
  f : FlowState
  a : ℕ
  bufLen : ℕ

/-- Specification of `flowWriteOnePath`: writes `Path.encode (tracePath G.n f a)` into `bufLen`
cells at `pos` and returns `pos + (Path.encode (tracePath G.n f a)).length`. -/
def flowWriteOnePathSpec (w : ℕ) : Spec WriteOneVal where
  pre x args :=
    ⨆ (nextVA : ℕ) (nextEA : ℕ) (pos : ℕ),
      ⌜args = [x.G.n, nextVA, nextEA, x.a, pos] ∧
        (∀ v ∈ x.V, v < x.G.n) ∧
        IsUnitFlow x.G x.V x.A x.B x.f ∧
        x.f.used x.a = true ∧ x.a ∈ x.A ∧
        (Path.encode (tracePath x.G.n x.f x.a)).length ≤ x.bufLen ∧
        pos + x.bufLen < 2 ^ w⌝ *
      Assn.list nextVA (nextVList x.G.n x.f) *
      Assn.list nextEA (nextEList x.G.n x.f) *
      Assn.block pos x.bufLen
  post x args v :=
    ⨆ (nextVA : ℕ) (nextEA : ℕ) (pos : ℕ),
      let enc := Path.encode (tracePath x.G.n x.f x.a)
      ⌜args = [x.G.n, nextVA, nextEA, x.a, pos] ∧ v = pos + enc.length⌝ *
      Assn.list nextVA (nextVList x.G.n x.f) *
      Assn.list nextEA (nextEList x.G.n x.f) *
      Assn.list pos enc * Assn.block (pos + enc.length) (x.bufLen - enc.length)

/-- Named value for `flowWritePaths`. -/
structure WritePathsVal where
  G : Graph
  markA : List ℕ
  markB : List ℕ
  markV : List ℕ
  f : FlowState
  bufLen : ℕ

/-- Specification of `flowWritePaths`: writes `0 :: k :: (extractPaths n A f).flatMap Path.encode`
into `bufLen` cells at `outA` and returns `outA + out.length`. -/
def flowWritePathsSpec (w : ℕ) : Spec WritePathsVal where
  pre x args :=
    ⨆ (mA : ℕ) (usedA : ℕ) (nextVA : ℕ) (nextEA : ℕ) (outA : ℕ),
      let k := flowVal x.G.n (markSet x.markA) x.f
      ⌜args = [x.G.n, mA, usedA, nextVA, nextEA, outA, k] ∧
        x.markA.length = x.G.n ∧ x.markB.length = x.G.n ∧ x.markV.length = x.G.n ∧
        IsUnitFlow x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.f ∧
        3 * x.G.n + 2 ≤ x.bufLen ∧ outA + x.bufLen < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list mA x.markA *
      Assn.list usedA (usedList x.G.n x.f) *
      Assn.list nextVA (nextVList x.G.n x.f) *
      Assn.list nextEA (nextEList x.G.n x.f) *
      Assn.block outA x.bufLen
  post x args v :=
    ⨆ (mA : ℕ) (usedA : ℕ) (nextVA : ℕ) (nextEA : ℕ) (outA : ℕ),
      let ps := extractPaths x.G.n (markSet x.markA) x.f
      let out := 0 :: ps.length :: ps.flatMap Path.encode
      ⌜args = [x.G.n, mA, usedA, nextVA, nextEA, outA, ps.length] ∧
        v = outA + out.length ∧ out.length ≤ 3 * x.G.n + 2⌝ *
      Assn.list mA x.markA *
      Assn.list usedA (usedList x.G.n x.f) *
      Assn.list nextVA (nextVList x.G.n x.f) *
      Assn.list nextEA (nextEList x.G.n x.f) *
      Assn.list outA out * Assn.block (outA + out.length) (x.bufLen - out.length)

/-- Named value for `flowWriteSep`. -/
structure WriteSepVal where
  n : ℕ
  markV : List ℕ
  vis : List ℕ
  bufLen : ℕ

/-- Specification of `flowWriteSep`: writes
`1 :: encList (cutList n V (visPred n vis)) ++ encList (reachList n V (visPred n vis))` into
`bufLen` cells at `outA` and returns `outA + out.length`. -/
def flowWriteSepSpec (w : ℕ) : Spec WriteSepVal where
  pre x args :=
    ⨆ (mV : ℕ) (visA : ℕ) (outA : ℕ),
      ⌜args = [x.n, mV, visA, outA] ∧
        x.markV.length = x.n ∧ x.vis.length = x.n + x.n ∧
        2 * x.n + 3 ≤ x.bufLen ∧ outA + x.bufLen < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list mV x.markV * Assn.list visA x.vis * Assn.block outA x.bufLen
  post x args v :=
    ⨆ (mV : ℕ) (visA : ℕ) (outA : ℕ),
      let S := cutList x.n (markSet x.markV) (visPred x.n x.vis)
      let A_side := reachList x.n (markSet x.markV) (visPred x.n x.vis)
      let out := 1 :: encList S ++ encList A_side
      ⌜args = [x.n, mV, visA, outA] ∧ v = outA + out.length ∧ out.length ≤ 2 * x.n + 3⌝ *
      Assn.list mV x.markV * Assn.list visA x.vis *
      Assn.list outA out * Assn.block (outA + out.length) (x.bufLen - out.length)

/-- The WordRAM module of all disjoint-paths procedures, referencing `fill` of `arrayMod` and
`queueNew`/`enqueue`/`dequeue`/`queueSize` of `stackMod`. -/
def flowMod : Module String :=
  ⟨[("flowBfsScanOut", fun idx => flowBfsScanOut (idx "enqueue")),
    ("flowBfsRound", fun idx => flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
      (idx "queueSize") (idx "flowBfsScanOut")),
    ("flowAugRemove", fun _ => flowAugRemove),
    ("flowAugAdd", fun _ => flowAugAdd),
    ("flowWriteOnePath", fun _ => flowWriteOnePath),
    ("flowWritePaths", fun idx => flowWritePaths (idx "flowWriteOnePath")),
    ("flowWriteSep", fun _ => flowWriteSep),
    ("disjointPaths", fun idx => disjointPaths (idx "fill") (idx "queueNew")
      (idx "flowBfsRound") (idx "flowAugRemove") (idx "flowAugAdd")
      (idx "flowWritePaths") (idx "flowWriteSep"))]⟩

theorem flowMod_noRand : flowMod.NoRand := by
  unfold flowMod
  wram_no_rand

end MinorDecomp.Flow
