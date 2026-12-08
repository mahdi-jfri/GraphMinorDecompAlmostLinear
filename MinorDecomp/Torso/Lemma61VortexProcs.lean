module

public import MinorDecomp.Torso.Lemma61VortexMath
public import MinorDecomp.Society.OrderedBagsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Vortex sub-procedures for the Word-RAM algorithm of Lemma 6.1

This file implements and verifies the compact local vortex builder and vortex encoder used by
`MinorDecomp/Torso/Lemma61Algo.lean` (Section 6, Lemma 6.1):

1. `vortDedupVerts`, `vortMapEdges`, `vortClearVmap`, `vortBuildLoc`: compresses a vortex cell `c`
   onto `0, …, |c.verts.toFinset| - 1` using one reusable `vmap[0..J.n-1]` array (initialized to
   `n` once and restored to `n` in `O(nLoc)` time).
2. `vortEmitCliqueFrom`, `vortEmitCliqueBag`, `vortEmitEdgesLoop`, `vortEmitBagsLoop`,
   `vortEmitOne`: lifts the output of `orderedBagsMain` (`retAll_loc`, `Ds_loc`) through `origV`,
   marks `W.verts` in `k0Mark`, emits `W.encode` into the output buffer, and returns `outPtr + W.encode.length`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Small array / list helpers -/

private lemma getD_eq_getElem_lt {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi :=
  List.getD_eq_getElem xs 0 hi

private lemma list_of_block {a n : ℕ} :
    Assn.block a n = ⨆ buf : List ℕ, ⌜buf.length = n⌝ * Assn.list a buf := rfl

private lemma block_split_v (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

private lemma set_append_cons_v {xs tail : List ℕ} {v : ℕ} (ht : tail ≠ []) :
    (xs ++ tail).set xs.length v = (xs ++ [v]) ++ tail.tail := by
  cases tail with
  | nil => exact absurd rfl ht
  | cons a t => simp

/-! ## 1. `vortDedupVerts`: first-seen deduplication of `c.verts` using `vmap` -/

/-- Scan `vPtr[0..vLen-1]`: for each unseen vertex `v` (`vmap[v] == n`), assign `vmap[v] := nLoc`,
write `origV[nLoc] := v`, and increment `nLoc`. Returns `nLoc = (dedupFirst verts).length`. -/
wram_def vortDedupVerts (vPtr, vLen, n, vmap, origV) {
  nLoc := 0
  for i in 0 .. vLen {
    v := mem[vPtr + i]
    cur := mem[vmap + v]
    if cur == n {
      mem[vmap + v] := nLoc
      mem[origV + nLoc] := v
      nLoc := nLoc + 1
    }
    v := 0
    cur := 0
  }
  return nLoc
}

/-- Specification of `vortDedupVerts`. -/
def vortDedupVertsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (verts, n) args => ⨆ (vPtr : ℕ) (vmap : ℕ) (origV : ℕ),
    ⌜args = [vPtr, verts.length, n, vmap, origV] ∧
      (∀ v ∈ verts, v < n) ∧ n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vPtr verts *
    Assn.list vmap (List.replicate n n) *
    Assn.block origV verts.length
  post := fun (verts, n) args nLoc => ⨆ (vPtr : ℕ) (vmap : ℕ) (origV : ℕ) (vm : List ℕ),
    let orig := dedupFirst verts
    ⌜args = [vPtr, verts.length, n, vmap, origV] ∧
      nLoc = orig.length ∧
      IsVmapFor n orig vm⌝ *
    Assn.list vPtr verts *
    Assn.list vmap vm *
    Assn.list origV orig *
    Assn.block (origV + orig.length) (verts.length - orig.length)

private def vortVmapPrefix (n : ℕ) (verts : List ℕ) : List ℕ :=
  (dedupFirst verts).zipIdx.foldl (fun a p => a.set p.1 p.2) (List.replicate n n)

private lemma isVmapFor_vortVmapPrefix {n : ℕ} {verts : List ℕ} (hv : ∀ v ∈ verts, v < n) :
    IsVmapFor n (dedupFirst verts) (vortVmapPrefix n verts) := by
  suffices h : ∀ (orig : List ℕ), orig.Nodup → (∀ v ∈ orig, v < n) →
      IsVmapFor n orig (orig.zipIdx.foldl (fun a p => a.set p.1 p.2) (List.replicate n n)) by
    exact h (dedupFirst verts) (dedupFirst_nodup verts)
      (fun v hmem => hv v (mem_dedupFirst.mp hmem))
  intro orig hnd hlt
  induction orig using List.reverseRecOn with
  | nil => exact isVmapFor_nil n
  | append_singleton xs v ih =>
    have hnd_xs : xs.Nodup := (List.nodup_append.mp hnd).1
    have hv_not : v ∉ xs := fun hm =>
      (List.nodup_append.mp hnd).2.2 v hm v (List.mem_singleton_self v) rfl
    have hlt_xs : ∀ x ∈ xs, x < n := fun x hx => hlt x (List.mem_append_left _ hx)
    have hv_lt : v < n := hlt v (List.mem_append_right _ (List.mem_singleton_self v))
    have hzip : (xs ++ [v]).zipIdx = xs.zipIdx ++ [(v, xs.length)] := by
      simp [List.zipIdx_append]
    rw [hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact isVmapFor_snoc (ih hnd_xs hlt_xs) hv_lt hv_not

private lemma vortVmapPrefix_take_succ {n : ℕ} {verts : List ℕ} {i : ℕ} (hi : i < verts.length) :
    vortVmapPrefix n (verts.take (i + 1)) =
      if verts[i]'hi ∈ dedupFirst (verts.take i) then vortVmapPrefix n (verts.take i)
      else (vortVmapPrefix n (verts.take i)).set (verts[i]'hi) (dedupFirst (verts.take i)).length := by
  unfold vortVmapPrefix
  rw [dedupFirst_take_succ hi]
  split_ifs with h
  · rfl
  · simp [List.zipIdx_append]

theorem vortDedupVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some vortDedupVerts) :
    Meets w p f ((vortDedupVertsSpec w).withCost fun x _ => 75 * x.1.length + 40) := by
  sep_enter ⟨verts, n⟩ with hverts hnFit hw1
  sep_apply list_of_block (a := origV) (n := verts.length)
  have hbuf0 : buf.length = verts.length := by assumption
  sep_step -- nLoc := 0
  have hnil0 : (dedupFirst (verts.take 0)).length = 0 := rfl
  have hbuf_eq0 : Assn.list origV buf =
      Assn.list origV (dedupFirst (verts.take 0) ++ buf.drop (dedupFirst (verts.take 0)).length) := by
    simp [dedupFirst, dedupFirstAux]
  sep_apply hbuf_eq0
  sep_for (fun i =>
      let orig := dedupFirst (verts.take i)
      let vm := vortVmapPrefix n (verts.take i)
      ⟨[vPtr, verts.length, n, vmap, origV, orig.length, i, 0, 0],
        i ≤ verts.length,
        60 * (verts.length - i) + 15,
        [Assn.list vPtr verts,
         Assn.list vmap vm,
         Assn.list origV (orig ++ buf.drop orig.length)]⟩)
  · wr_set orig := dedupFirst (verts.take i)
    wr_set vm := vortVmapPrefix n (verts.take i)
    have hvm : IsVmapFor n orig vm :=
      isVmapFor_vortVmapPrefix fun v hv => hverts v (List.mem_of_mem_take hv)
    have hvi_lt : verts[i]'hhi < n := hverts _ (List.getElem_mem hhi)
    have horig_le_i : orig.length ≤ i := by
      calc orig.length ≤ (verts.take i).length := dedupFirst_length_le _
        _ = i := List.length_take_of_le (by wr_omega)
    have horig_lt_buf : orig.length < buf.length := by wr_omega
    have hlen_arr : (orig ++ buf.drop orig.length).length = verts.length := by
      simp [hbuf0]; wr_omega
    have hvm_len : vm.length = n := hvm.1
    have hmem_iff := isVmapFor_mem_iff_ne hvm hvi_lt
    have hcur_el : vm[verts[i]'hhi]'(by wr_omega) = vm.getD (verts[i]'hhi) 0 :=
      (getD_eq_getElem_lt _).symm
    sep_step -- v := mem[vPtr + i]
    sep_step with hcur; subst hcur -- cur := mem[vmap + v]
    sep_step -- if cur == n
    · -- New vertex (`vm[v] = n`, so `v ∉ orig`)
      have hv_not : verts[i]'hhi ∉ orig := fun hm =>
        hmem_iff.mp hm (by rw [← hcur_el]; exact hcond)
      have horig_next : dedupFirst (verts.take (i + 1)) = orig ++ [verts[i]'hhi] := by
        rw [dedupFirst_take_succ hhi, ite_eq_right (fun h => absurd h hv_not)]
      have hvm_next : vortVmapPrefix n (verts.take (i + 1)) = vm.set (verts[i]'hhi) orig.length := by
        rw [vortVmapPrefix_take_succ hhi, ite_eq_right (fun h => absurd h hv_not)]
      have hdrop_ne : buf.drop orig.length ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; wr_omega
      have hset_orig : (orig ++ buf.drop orig.length).set orig.length (verts[i]'hhi) =
          (orig ++ [verts[i]'hhi]) ++ buf.drop (orig.length + 1) := by
        rw [set_append_cons_v hdrop_ne, List.tail_drop]
      have horig_lt_n : orig.length < n := by
        have hle := isVmapFor_length_le hvm
        by_cases heq : orig.length = n
        · exfalso
          have hsub : orig.toFinset ⊆ Finset.range n := fun x hx =>
            Finset.mem_range.mpr (hvm.2.2.1 x (List.mem_toFinset.mp hx))
          have hcard : orig.toFinset.card = (Finset.range n).card := by
            rw [List.toFinset_card_of_nodup hvm.2.1, Finset.card_range, heq]
          have hfull := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          exact hv_not (List.mem_toFinset.mp (hfull ▸ Finset.mem_range.mpr hvi_lt))
        · wr_omega
      sep_step; sep_step; sep_step; sep_step; sep_step -- 2 stores + nLoc++ + v:=0 + cur:=0
      rw [hset_orig, ← hvm_next, ← horig_next,
        show orig.length + 1 = (dedupFirst (verts.take (i + 1))).length by rw [horig_next]; simp]
      sep_run
    · -- Already seen (`vm[v] ≠ n`, so `v ∈ orig`)
      have hv_in : verts[i]'hhi ∈ orig := hmem_iff.mpr (by rw [← hcur_el]; exact hcond)
      have horig_next : dedupFirst (verts.take (i + 1)) = orig := by
        rw [dedupFirst_take_succ hhi]; dsimp only [orig] at hv_in ⊢; simp only [hv_in, ↓reduceIte]
      have hvm_next : vortVmapPrefix n (verts.take (i + 1)) = vm := by
        rw [vortVmapPrefix_take_succ hhi]; dsimp only [orig, vm] at hv_in ⊢; simp only [hv_in, ↓reduceIte]
      sep_step; sep_step -- nop + v := 0
      rw [hvm_next, horig_next]
      sep_run
  · rw [List.take_length]
    have hvm_fin : IsVmapFor n (dedupFirst verts) (vortVmapPrefix n verts) :=
      isVmapFor_vortVmapPrefix hverts
    sep_apply Assn.list_append origV (dedupFirst verts) (buf.drop (dedupFirst verts).length)
    have hdrop_len : (buf.drop (dedupFirst verts).length).length = verts.length - (dedupFirst verts).length := by
      simp [hbuf0]
    sep_apply Assn.list_le_block (a := origV + (dedupFirst verts).length) hdrop_len
    sep_run

/-! ## 2. `vortMapEdges`: map `c.edges` through `J.edges` and `vmap` -/

/-- Map each edge index `ej = ePtr[i]` of a vortex cell to `(vmap[u], vmap[v])` written at
`outEdges[2*i], outEdges[2*i + 1]`. -/
wram_def vortMapEdges (jEdgesPtr, ePtr, eLen, vmap, outEdges) {
  for i in 0 .. eLen {
    ej := mem[ePtr + i]
    u := mem[jEdgesPtr + ej + ej]
    v := mem[jEdgesPtr + ej + ej + 1]
    lu := mem[vmap + u]
    lv := mem[vmap + v]
    mem[outEdges + i + i] := lu
    mem[outEdges + i + i + 1] := lv
    ej := 0
    u := 0
    v := 0
    lu := 0
    lv := 0
  }
  return 0
}

/-- Input bundle for `vortMapEdges`. -/
structure VortMapEdgesInput where
  J : Graph
  eIdx : List ℕ
  vm : List ℕ

/-- Specification of `vortMapEdges`. -/
def vortMapEdgesSpec (w : ℕ) : Spec VortMapEdgesInput where
  pre := fun s args => ⨆ (jEdgesPtr : ℕ) (ePtr : ℕ) (vmap : ℕ) (outEdges : ℕ),
    ⌜args = [jEdgesPtr, ePtr, s.eIdx.length, vmap, outEdges] ∧
      s.vm.length = s.J.n ∧
      (∀ ej ∈ s.eIdx, ej < s.J.m ∧
        (s.J.edges.getD ej (0, 0)).1 < s.J.n ∧ (s.J.edges.getD ej (0, 0)).2 < s.J.n) ∧
      jEdgesPtr + (s.J.m + s.J.m) < 2 ^ w ∧
      outEdges + (s.eIdx.length + s.eIdx.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list jEdgesPtr (edgeCells s.J.edges) *
    Assn.list ePtr s.eIdx *
    Assn.list vmap s.vm *
    Assn.block outEdges (s.eIdx.length + s.eIdx.length)
  post := fun s args ret => ⨆ (jEdgesPtr : ℕ) (ePtr : ℕ) (vmap : ℕ) (outEdges : ℕ),
    let mapped := s.eIdx.map fun ej =>
      let e := s.J.edges.getD ej (0, 0)
      (s.vm.getD e.1 0, s.vm.getD e.2 0)
    ⌜args = [jEdgesPtr, ePtr, s.eIdx.length, vmap, outEdges] ∧ ret = 0⌝ *
    Assn.list jEdgesPtr (edgeCells s.J.edges) *
    Assn.list ePtr s.eIdx *
    Assn.list vmap s.vm *
    Assn.list outEdges (edgeCells mapped)

private lemma edgeCells_getElem_even (es : List (ℕ × ℕ)) {k : ℕ} (hk : k < es.length) :
    (edgeCells es)[k + k]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).1 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e t ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k' =>
      have hk' : k' < t.length := by simpa using hk
      have hidx : k' + 1 + (k' + 1) = k' + k' + 2 := by wr_omega
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih hk'

private lemma edgeCells_getElem_odd (es : List (ℕ × ℕ)) {k : ℕ} (hk : k < es.length) :
    (edgeCells es)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).2 := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e t ih =>
    cases k with
    | zero => simp [edgeCells]
    | succ k' =>
      have hk' : k' < t.length := by simpa using hk
      have hidx : k' + 1 + (k' + 1) + 1 = k' + k' + 1 + 2 := by wr_omega
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih hk'

private lemma edgeCells_set_pair {es : List (ℕ × ℕ)} {buf : List ℕ} {i : ℕ}
    (hi : i < es.length) (hb : i + i + 1 < buf.length) {u v : ℕ} (he : es[i]'hi = (u, v)) :
    ((edgeCells (es.take i) ++ buf.drop (i + i)).set (i + i) u).set (i + i + 1) v =
      edgeCells (es.take (i + 1)) ++ buf.drop (i + 1 + (i + 1)) := by
  have hl1 : (edgeCells (es.take i)).length = i + i := by
    rw [length_edgeCells, List.length_take_of_le (by wr_omega)]
  have hdrop1 : buf.drop (i + i) = buf[i + i]'(by wr_omega) :: buf[i + i + 1]'hb :: buf.drop (i + i + 2) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]
  simp only [hdrop1, List.set_append, hl1, lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero,
    show ¬ i + i + 1 < i + i by wr_omega, show i + i + 1 - (i + i) = 1 by wr_omega, List.set_cons_succ]
  have htake : edgeCells (es.take (i + 1)) = edgeCells (es.take i) ++ [u, v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, he]
    simp [edgeCells]
  rw [htake, List.append_assoc, show i + 1 + (i + 1) = i + i + 2 by wr_omega]
  rfl

theorem vortMapEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some vortMapEdges) :
    Meets w p f ((vortMapEdgesSpec w).withCost fun s _ => 85 * s.eIdx.length + 40) := by
  sep_enter s with hvm_len heIdx hjFit houtFit hw1
  sep_apply list_of_block (a := outEdges) (n := s.eIdx.length + s.eIdx.length)
  have hbuf0 : buf.length = s.eIdx.length + s.eIdx.length := by assumption
  wr_set mapped := s.eIdx.map fun ej =>
    let e := s.J.edges.getD ej (0, 0)
    (s.vm.getD e.1 0, s.vm.getD e.2 0)
  have hmap_len : mapped.length = s.eIdx.length := List.length_map ..
  have hbuf_eq0 : Assn.list outEdges buf =
      Assn.list outEdges (edgeCells (mapped.take 0) ++ buf.drop (0 + 0)) := by
    simp [edgeCells]
  sep_apply hbuf_eq0
  sep_for (fun i =>
      ⟨[jEdgesPtr, ePtr, s.eIdx.length, vmap, outEdges, i, 0, 0, 0, 0, 0],
        i ≤ s.eIdx.length,
        70 * (s.eIdx.length - i) + 15,
        [Assn.list jEdgesPtr (edgeCells s.J.edges),
         Assn.list ePtr s.eIdx,
         Assn.list vmap s.vm,
         Assn.list outEdges (edgeCells (mapped.take i) ++ buf.drop (i + i))]⟩)
  · obtain ⟨hej_lt, hu_lt, hv_lt⟩ := heIdx _ (List.getElem_mem hhi)
    have hje_len : (edgeCells s.J.edges).length = s.J.m + s.J.m := by
      rw [length_edgeCells]; rfl
    have hev := edgeCells_getElem_even s.J.edges hej_lt
    have hodd := edgeCells_getElem_odd s.J.edges hej_lt
    have he1_eq : (s.J.edges[s.eIdx[i]'hhi]'hej_lt).1 = (s.J.edges.getD (s.eIdx[i]'hhi) (0, 0)).1 := by
      rw [List.getD_eq_getElem _ _ hej_lt]
    have he2_eq : (s.J.edges[s.eIdx[i]'hhi]'hej_lt).2 = (s.J.edges.getD (s.eIdx[i]'hhi) (0, 0)).2 := by
      rw [List.getD_eq_getElem _ _ hej_lt]
    have hcur_len : (edgeCells (mapped.take i) ++ buf.drop (i + i)).length =
        s.eIdx.length + s.eIdx.length := by
      rw [List.length_append, length_edgeCells, List.length_take_of_le (by wr_omega),
        List.length_drop, hbuf0]; wr_omega
    sep_step with hej; subst hej -- ej := mem[ePtr + i]
    sep_step with hu; rw [hev, he1_eq] at hu; subst hu -- u := mem[jEdgesPtr + ej + ej]
    sep_step with hv; rw [hodd, he2_eq] at hv; subst hv -- v := mem[jEdgesPtr + ej + ej + 1]
    sep_step with hlu; subst hlu -- lu := mem[vmap + u]
    sep_step with hlv; subst hlv -- lv := mem[vmap + v]
    sep_step -- mem[outEdges + i + i] := lu
    sep_step -- mem[outEdges + i + i + 1] := lv
    sep_step; sep_step; sep_step; sep_step -- zero 4 temps
    have hmap_i : mapped[i]'(by wr_omega) =
        (s.vm[(s.J.edges.getD (s.eIdx[i]'hhi) (0, 0)).1]'(by wr_omega),
         s.vm[(s.J.edges.getD (s.eIdx[i]'hhi) (0, 0)).2]'(by wr_omega)) := by
      simp only [mapped, List.getElem_map]
      rw [getD_eq_getElem_lt (by wr_omega), getD_eq_getElem_lt (by wr_omega)]
    rw [edgeCells_set_pair (by wr_omega : i < mapped.length) (by wr_omega : i + i + 1 < buf.length) hmap_i]
    sep_run
  · have hdrop_nil : buf.drop (s.eIdx.length + s.eIdx.length) = [] :=
      List.drop_eq_nil_of_le (by wr_omega)
    rw [show mapped.take s.eIdx.length = mapped by rw [← hmap_len, List.take_length],
      hdrop_nil, List.append_nil]
    sep_run

/-! ## 3. `vortClearVmap`: restore `vmap` back to `List.replicate n n` in `O(nLoc)` time -/

/-- Reset `vmap[origV[i]] := n` for `i = 0..nLoc-1`, restoring `vmap` to `List.replicate n n`. -/
wram_def vortClearVmap (origV, nLoc, n, vmap) {
  for i in 0 .. nLoc {
    v := mem[origV + i]
    mem[vmap + v] := n
    v := 0
  }
  return 0
}

/-- Specification of `vortClearVmap`. -/
def vortClearVmapSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, origV, vm) args => ⨆ (oPtr : ℕ) (vmap : ℕ),
    ⌜args = [oPtr, origV.length, n, vmap] ∧ IsVmapFor n origV vm ∧ 1 < 2 ^ w⌝ *
    Assn.list oPtr origV * Assn.list vmap vm
  post := fun (n, origV, _) args ret => ⨆ (oPtr : ℕ) (vmap : ℕ),
    ⌜args = [oPtr, origV.length, n, vmap] ∧ ret = 0⌝ *
    Assn.list oPtr origV * Assn.list vmap (List.replicate n n)

theorem vortClearVmap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some vortClearVmap) :
    Meets w p f ((vortClearVmapSpec w).withCost fun x _ => 55 * x.2.1.length + 30) := by
  sep_enter ⟨n, origV, vm⟩ with hvm hw1
  sep_for (fun i =>
      ⟨[oPtr, origV.length, n, vmap, i, 0],
        i ≤ origV.length,
        40 * (origV.length - i) + 10,
        [Assn.list oPtr origV,
         Assn.list vmap ((origV.take i).foldl (fun a v => a.set v n) vm)]⟩)
  · have hlen : ((origV.take i).foldl (fun a v => a.set v n) vm).length = n :=
      (isVmapFor_clear_step hvm hhi).1
    have hv_lt : origV[i]'hhi < n := hvm.2.2.1 _ (List.getElem_mem hhi)
    have htake : origV.take (i + 1) = origV.take i ++ [origV[i]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    sep_step -- v := mem[origV + i]
    sep_step -- mem[vmap + v] := n
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    sep_step -- v := 0
  · rw [List.take_length, isVmapFor_clear_all hvm]
    sep_run

/-! ## 4. `vortBuildLoc`: build compact local society `S_loc` for a vortex cell -/

/-- Build the compact local vortex society `S_loc = mkLocalVortexSociety J c origV vm` inside
`[hLoc, hLoc + c.verts.length + 2 + 2 * c.edges.length + c.ports.length)`:
- `origV` at `hLoc` (`c.verts.length` words, prefix `origV[0..nLoc-1]`),
- `S_loc.graph.encode` at `hLoc + c.verts.length` (`2 + 2 * c.edges.length` words),
- `S_loc.sites` at `hLoc + c.verts.length + 2 + 2 * c.edges.length` (`c.ports.length` words).
Restores `vmap` to `List.replicate n n` and returns `nLoc`. -/
wram_def vortBuildLoc (dedupP mapEdgesP mapListP clearP : ℕ) (jPtr, n, cPtr, vmap, hLoc) {
  kP := mem[cPtr]
  vPtr := cPtr + 1 + kP
  vLen := mem[vPtr]
  ePtr := vPtr + 1 + vLen
  eLen := mem[ePtr]
  nLoc := dedupP(vPtr + 1, vLen, n, vmap, hLoc)
  gLoc := hLoc + vLen
  mem[gLoc] := nLoc
  mem[gLoc + 1] := eLen
  u := mapEdgesP(jPtr + 2, ePtr + 1, eLen, vmap, gLoc + 2)
  ysLoc := gLoc + 2 + eLen + eLen
  u := mapListP(cPtr + 1, kP, vmap, ysLoc)
  u := clearP(hLoc, nLoc, n, vmap)
  return nLoc
}

/-- Space used by `vortBuildLoc` for a cell `c`: `c.verts.length + 2 + 2 * c.edges.length + c.ports.length`. -/
def vortBuildLocSpace (c : Cell) : ℕ :=
  c.verts.length + (1 + 1 + (c.edges.length + c.edges.length)) + c.ports.length

lemma vortBuildLocSpace_le_encode (c : Cell) : vortBuildLocSpace c ≤ c.encode.length + c.edges.length := by
  unfold vortBuildLocSpace Cell.encode encList
  simp; wr_omega

/-- Input bundle for `vortBuildLoc`. -/
structure VortBuildLocInput where
  J : Graph
  c : Cell

/-- Specification of `vortBuildLoc`. -/
def vortBuildLocSpec (w : ℕ) : Spec VortBuildLocInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (cPtr : ℕ) (vmap : ℕ) (hLoc : ℕ),
    ⌜args = [jPtr, s.J.n, cPtr, vmap, hLoc] ∧
      (∀ v ∈ s.c.verts, v < s.J.n) ∧
      (∀ p ∈ s.c.ports, p < s.J.n) ∧
      (∀ ej ∈ s.c.edges, ej < s.J.m ∧
        (s.J.edges.getD ej (0, 0)).1 < s.J.n ∧ (s.J.edges.getD ej (0, 0)).2 < s.J.n) ∧
      s.J.n + 1 < 2 ^ w ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      cPtr + s.c.encode.length < 2 ^ w ∧
      hLoc + vortBuildLocSpace s.c < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cPtr s.c.encode *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.block hLoc (vortBuildLocSpace s.c)
  post := fun s args nLoc => ⨆ (jPtr : ℕ) (cPtr : ℕ) (vmap : ℕ) (hLoc : ℕ) (vm : List ℕ),
    let orig := dedupFirst s.c.verts
    let Sloc := mkLocalVortexSociety s.J s.c orig vm
    ⌜args = [jPtr, s.J.n, cPtr, vmap, hLoc] ∧
      nLoc = orig.length ∧
      IsVmapFor s.J.n orig vm⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list cPtr s.c.encode *
    Assn.list vmap (List.replicate s.J.n s.J.n) *
    Assn.list hLoc orig *
    Assn.block (hLoc + orig.length) (s.c.verts.length - orig.length) *
    Assn.list (hLoc + s.c.verts.length) Sloc.graph.encode *
    Assn.list (hLoc + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length))) Sloc.sites

theorem vortBuildLoc_meets {w : ℕ} {p : Program} {f dedupP mapEdgesP mapListP clearP : ℕ}
    (hp : p.procs[f]? = some (vortBuildLoc dedupP mapEdgesP mapListP clearP))
    (hded : Meets w p dedupP ((vortDedupVertsSpec w).withCost fun x _ => 75 * x.1.length + 40))
    (hme : Meets w p mapEdgesP ((vortMapEdgesSpec w).withCost fun s _ => 85 * s.eIdx.length + 40))
    (hml : Meets w p mapListP ((ordMapListSpec w).withCost fun x _ => 40 * x.1.length + 25))
    (hclr : Meets w p clearP ((vortClearVmapSpec w).withCost fun x _ => 55 * x.2.1.length + 30)) :
    Meets w p f ((vortBuildLocSpec w).withCost fun s _ =>
      140 * (s.c.verts.length + s.c.edges.length + s.c.ports.length) + 250) := by
  sep_enter s with hverts hports hedges hnFit hjFit hcFit hhFit hw1
  sep_apply cell_encode_split cPtr s.c
  sep_apply list_encode_eq jPtr s.J
  -- Split `Assn.block hLoc (vortBuildLocSpace s.c)` into 4 pieces
  unfold vortBuildLocSpace
  sep_apply block_split_v hLoc (s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length))) s.c.ports.length
  sep_apply block_split_v hLoc s.c.verts.length (1 + 1 + (s.c.edges.length + s.c.edges.length))
  sep_apply block_split_v (hLoc + s.c.verts.length) (1 + 1) (s.c.edges.length + s.c.edges.length)
  sep_apply block_split_v (hLoc + s.c.verts.length) 1 1
  sep_apply list_of_block (a := hLoc + s.c.verts.length) (n := 1)
  sep_apply list_of_block (a := hLoc + s.c.verts.length + 1) (n := 1)
  sep_apply list_of_block (a := hLoc + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length)))
    (n := s.c.ports.length)
  have hb0 : buf.length = 1 := by assumption
  have hb1 : buf_1.length = 1 := by assumption
  have hb2 : buf_2.length = s.c.ports.length := by assumption
  rcases List.length_eq_one_iff.mp hb0 with ⟨z0, rfl⟩
  rcases List.length_eq_one_iff.mp hb1 with ⟨z1, rfl⟩
  sep_apply Assn.list_singleton (hLoc + s.c.verts.length) z0
  sep_apply Assn.list_singleton (hLoc + s.c.verts.length + 1) z1
  have hjenc : s.J.encode.length = 2 + (s.J.m + s.J.m) := by
    rw [graph_encode_length]; wr_omega
  sep_step with hkP; subst hkP -- kP
  sep_step with hvPtr; subst hvPtr -- vPtr
  sep_step with hvLen; subst hvLen -- vLen
  sep_step with hePtr; subst hePtr -- ePtr
  sep_step with heLen; subst heLen -- eLen
  sep_step from (s.c.verts, s.J.n) with hvm hnLoc -- dedupP
  subst hnLoc
  have hvm_len : vm.length = s.J.n := hvm.1
  sep_step with hgLoc; subst hgLoc -- gLoc
  sep_step -- mem[gLoc] := nLoc
  sep_step -- mem[gLoc + 1] := eLen
  have haddr_e : hLoc + s.c.verts.length + 1 + 1 = hLoc + s.c.verts.length + (1 + 1) := by wr_omega
  have hj_e : jPtr + 2 = jPtr + 1 + 1 := by wr_omega
  have hje_fit : jPtr + 1 + 1 + (s.J.m + s.J.m) < 2 ^ w := by wr_omega
  have hoe_fit : hLoc + s.c.verts.length + (1 + 1) + (s.c.edges.length + s.c.edges.length) < 2 ^ w := by
    unfold vortBuildLocSpace at hhFit; wr_omega
  sep_step from ⟨s.J, s.c.edges, vm⟩ -- mapEdgesP
  sep_step with hysLoc; subst hysLoc -- ysLoc
  have hys_addr : hLoc + s.c.verts.length + 2 + s.c.edges.length + s.c.edges.length =
      hLoc + s.c.verts.length + (1 + 1 + (s.c.edges.length + s.c.edges.length)) := by wr_omega
  rw [hys_addr]
  have hports_vm : ∀ u ∈ s.c.ports, u < vm.length := fun u hu => by rw [hvm.1]; exact hports u hu
  sep_step from (s.c.ports, vm, buf_2) -- mapListP
  sep_step from (s.J.n, dedupFirst s.c.verts, vm) -- clearP
  -- Reassemble `Sloc.graph.encode`, `J.encode`, `c.encode`
  wr_set Sloc := mkLocalVortexSociety s.J s.c (dedupFirst s.c.verts) vm
  have hg_enc :
      (hLoc + s.c.verts.length ↦ (dedupFirst s.c.verts).length) *
      (hLoc + s.c.verts.length + 1 ↦ s.c.edges.length) *
      Assn.list (hLoc + s.c.verts.length + (1 + 1)) (edgeCells Sloc.graph.edges) =
      Assn.list (hLoc + s.c.verts.length) Sloc.graph.encode := by
    have h1 := (list_encode_eq (hLoc + s.c.verts.length) Sloc.graph).symm
    have hm_eq : Sloc.graph.m = s.c.edges.length := by simp [Sloc, mkLocalVortexSociety, Graph.m]
    have hn_eq : Sloc.graph.n = (dedupFirst s.c.verts).length := rfl
    rw [hm_eq, hn_eq, show hLoc + s.c.verts.length + 1 + 1 = hLoc + s.c.verts.length + (1 + 1) by wr_omega] at h1
    exact h1
  sep_apply hg_enc
  sep_apply (list_encode_eq jPtr s.J).symm
  sep_apply (cell_encode_split cPtr s.c).symm
  have hded_le : (dedupFirst s.c.verts).length ≤ s.c.verts.length := dedupFirst_length_le _
  sep_run

/-! ## 5. Clique-pair emission and vortex serialization (`vortEmitOne`) -/

/-- Emit all pairs `(u, origV[bagPtr[a + 1 + d]])` for `d = 0..dLen - (a + 1) - 1` into `outCur`. -/
wram_def vortEmitCliqueFrom (bagPtr, dLen, a, u, origV, outCur) {
  cnt := dLen - (a + 1)
  for d in 0 .. cnt {
    v := mem[origV + mem[bagPtr + a + 1 + d]]
    mem[outCur + d + d] := u
    mem[outCur + d + d + 1] := v
    v := 0
  }
  return cnt
}

/-- Input bundle for `vortEmitCliqueFrom`. -/
structure VortEmitCliqueFromInput where
  D : List ℕ
  a : ℕ
  origV : List ℕ

/-- Specification of `vortEmitCliqueFrom`. -/
def vortEmitCliqueFromSpec (w : ℕ) : Spec VortEmitCliqueFromInput where
  pre := fun s args => ⨆ (bagPtr : ℕ) (origP : ℕ) (outCur : ℕ),
    let mapped := s.D.map fun x => s.origV.getD x 0
    let cnt := s.D.length - (s.a + 1)
    ⌜args = [bagPtr, s.D.length, s.a, mapped.getD s.a 0, origP, outCur] ∧
      s.a < s.D.length ∧
      (∀ x ∈ s.D, x < s.origV.length) ∧
      outCur + (cnt + cnt) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bagPtr s.D *
    Assn.list origP s.origV *
    Assn.block outCur (cnt + cnt)
  post := fun s args ret => ⨆ (bagPtr : ℕ) (origP : ℕ) (outCur : ℕ),
    let mapped := s.D.map fun x => s.origV.getD x 0
    ⌜args = [bagPtr, s.D.length, s.a, mapped.getD s.a 0, origP, outCur] ∧
      ret = s.D.length - (s.a + 1)⌝ *
    Assn.list bagPtr s.D *
    Assn.list origP s.origV *
    Assn.list outCur (edgeCells (cliquePairsFrom mapped s.a))

theorem vortEmitCliqueFrom_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some vortEmitCliqueFrom) :
    Meets w p f ((vortEmitCliqueFromSpec w).withCost fun s _ =>
      65 * (s.D.length - (s.a + 1)) + 35) := by
  sep_enter s with ha hD_lt houtFit hw1
  wr_set mapped := s.D.map fun x => s.origV.getD x 0
  wr_set cnt := s.D.length - (s.a + 1)
  wr_set pairs := cliquePairsFrom mapped s.a
  have hmap_len : mapped.length = s.D.length := List.length_map ..
  have hpairs_len : pairs.length = cnt := by simp [pairs, length_cliquePairsFrom, hmap_len, cnt]
  sep_apply list_of_block (a := outCur) (n := cnt + cnt)
  have hbuf0 : buf.length = cnt + cnt := by assumption
  have hbuf_eq0 : Assn.list outCur buf =
      Assn.list outCur (edgeCells (pairs.take 0) ++ buf.drop (0 + 0)) := by simp [edgeCells]
  sep_apply hbuf_eq0
  sep_step with hcnt_1; rw [show s.D.length - (s.a + 1) = cnt from rfl] at hcnt_1; subst hcnt_1 -- cnt := dLen - (a + 1)
  sep_for (fun d =>
      ⟨[bagPtr, s.D.length, s.a, mapped.getD s.a 0, origP, outCur, cnt, d, 0],
        d ≤ cnt,
        50 * (cnt - d) + 10,
        [Assn.list bagPtr s.D,
         Assn.list origP s.origV,
         Assn.list outCur (edgeCells (pairs.take d) ++ buf.drop (d + d))]⟩)
  · have hidx_lt : s.a + 1 + d < s.D.length := by wr_omega
    have hD_elt_lt : s.D[s.a + 1 + d]'hidx_lt < s.origV.length := hD_lt _ (List.getElem_mem hidx_lt)
    have hcur_len : (edgeCells (pairs.take d) ++ buf.drop (d + d)).length = cnt + cnt := by
      rw [List.length_append, length_edgeCells, List.length_take_of_le (by wr_omega),
        List.length_drop, hbuf0]; wr_omega
    sep_step with hv -- v := mem[origP + mem[bagPtr + a + 1 + d]]
    have hv_eq : v = s.origV[s.D[s.a + 1 + d]'hidx_lt]'hD_elt_lt := by
      rw [hv]; congr 2; wr_omega
    subst hv_eq
    sep_step -- mem[outCur + d + d] := u
    sep_step -- mem[outCur + d + d + 1] := v
    have hp_d : pairs[d]'(by wr_omega) =
        (mapped.getD s.a 0, s.origV[s.D[s.a + 1 + d]'hidx_lt]'hD_elt_lt) := by
      simp only [pairs, cliquePairsFrom, List.getElem_map, List.getElem_range]
      congr 1
      rw [getD_eq_getElem_lt (by wr_omega : s.a + 1 + d < mapped.length)]
      simp only [mapped, List.getElem_map, getD_eq_getElem_lt hD_elt_lt]
    rw [edgeCells_set_pair (by wr_omega : d < pairs.length) (by wr_omega : d + d + 1 < buf.length) hp_d]
    sep_run
  · have hdrop_nil : buf.drop (cnt + cnt) = [] := List.drop_eq_nil_of_le (by wr_omega)
    rw [show pairs.take cnt = pairs by rw [← hpairs_len, List.take_length],
      hdrop_nil, List.append_nil]
    sep_run

/-- Emit all clique pairs of one retained bag `D` (at `bagPtr`, length `dLen`, mapped via `origV`)
into `outPtr`. Returns `cnt = (cliquePairs (D.map (origV.getD · 0))).length`. -/
wram_def vortEmitCliqueBag (fromP : ℕ) (bagPtr, dLen, origV, outPtr) {
  cnt := 0
  for a in 0 .. dLen {
    u := mem[origV + mem[bagPtr + a]]
    k := fromP(bagPtr, dLen, a, u, origV, outPtr + cnt + cnt)
    cnt := cnt + k
    u := 0
    k := 0
  }
  return cnt
}

/-- Specification of `vortEmitCliqueBag`. -/
def vortEmitCliqueBagSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (D, origV) args => ⨆ (bagPtr : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mapped := D.map fun x => origV.getD x 0
    let es := cliquePairs mapped
    ⌜args = [bagPtr, D.length, origP, outPtr] ∧
      (∀ x ∈ D, x < origV.length) ∧
      outPtr + (es.length + es.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bagPtr D *
    Assn.list origP origV *
    Assn.block outPtr (es.length + es.length)
  post := fun (D, origV) args cnt => ⨆ (bagPtr : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mapped := D.map fun x => origV.getD x 0
    let es := cliquePairs mapped
    ⌜args = [bagPtr, D.length, origP, outPtr] ∧ cnt = es.length⌝ *
    Assn.list bagPtr D *
    Assn.list origP origV *
    Assn.list outPtr (edgeCells es)

private lemma cliquePairs_prefix_le (xs : List ℕ) {a : ℕ} (ha : a ≤ xs.length) :
    ((List.range a).flatMap (cliquePairsFrom xs)).length ≤ (cliquePairs xs).length := by
  unfold cliquePairs
  have hcat : List.range xs.length = List.range a ++ (List.range (xs.length - a)).map (a + ·) := by
    have := List.range_add (n := a) (m := xs.length - a)
    rwa [Nat.add_sub_cancel' ha] at this
  rw [hcat, List.flatMap_append, List.length_append]; wr_omega

theorem vortEmitCliqueBag_meets {w : ℕ} {p : Program} {f fromP : ℕ}
    (hp : p.procs[f]? = some (vortEmitCliqueBag fromP))
    (hfrom : Meets w p fromP ((vortEmitCliqueFromSpec w).withCost fun s _ =>
      65 * (s.D.length - (s.a + 1)) + 35)) :
    Meets w p f ((vortEmitCliqueBagSpec w).withCost fun x _ =>
      70 * (x.1.length * x.1.length) + 100 * x.1.length + 40) := by
  sep_enter ⟨D, origV⟩ with hD_lt houtFit hw1
  wr_set mapped := D.map fun x => origV.getD x 0
  wr_set es := cliquePairs mapped
  have hmap_len : mapped.length = D.length := List.length_map ..
  sep_step -- cnt := 0
  have hnil0 : ((List.range 0).flatMap (cliquePairsFrom mapped)).length = 0 := rfl
  have hblk0 : Assn.block outPtr (es.length + es.length) =
      Assn.list outPtr (edgeCells ((List.range 0).flatMap (cliquePairsFrom mapped))) *
      Assn.block (outPtr + (edgeCells ((List.range 0).flatMap (cliquePairsFrom mapped))).length)
        (es.length + es.length - (edgeCells ((List.range 0).flatMap (cliquePairsFrom mapped))).length) := by
    simp [edgeCells]
  sep_apply hblk0
  sep_for (fun a =>
      let pref := (List.range a).flatMap (cliquePairsFrom mapped)
      ⟨[bagPtr, D.length, origP, outPtr, pref.length, a, 0, 0],
        a ≤ D.length,
        70 * (D.length * (D.length - a)) + 80 * (D.length - a) + 15,
        [Assn.list bagPtr D,
         Assn.list origP origV,
         Assn.list outPtr (edgeCells pref),
         Assn.block (outPtr + (edgeCells pref).length) (es.length + es.length - (edgeCells pref).length)]⟩)
  · wr_set pref := (List.range a).flatMap (cliquePairsFrom mapped)
    have hpref_le : pref.length ≤ es.length := cliquePairs_prefix_le mapped (by wr_omega)
    have hnext_eq : ((List.range (a + 1)).flatMap (cliquePairsFrom mapped)) =
        pref ++ cliquePairsFrom mapped a := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hnext_le : pref.length + (D.length - (a + 1)) ≤ es.length := by
      have h1 := cliquePairs_prefix_le mapped (a := a + 1) (by wr_omega)
      rw [hnext_eq, List.length_append, length_cliquePairsFrom, hmap_len] at h1; exact h1
    have hlen_ec : (edgeCells pref).length = pref.length + pref.length := length_edgeCells pref
    have hDa_lt : D[a]'hhi < origV.length := hD_lt _ (List.getElem_mem hhi)
    have hu_eq : origV[D[a]'hhi]'hDa_lt = mapped.getD a 0 := by
      rw [getD_eq_getElem_lt (by wr_omega : a < mapped.length)]
      simp only [mapped, List.getElem_map, getD_eq_getElem_lt hDa_lt]
    wr_set k := D.length - (a + 1)
    have hblk_split : es.length + es.length - (edgeCells pref).length =
        (k + k) + (es.length + es.length - ((pref.length + k) + (pref.length + k))) := by
      rw [hlen_ec]; wr_omega
    rw [hblk_split]
    sep_apply block_split_v (outPtr + (edgeCells pref).length) (k + k)
      (es.length + es.length - ((pref.length + k) + (pref.length + k)))
    have haddr1 : outPtr + pref.length + pref.length = outPtr + (edgeCells pref).length := by
      rw [hlen_ec]; wr_omega
    sep_step with hu; rw [hu_eq] at hu; subst hu -- u := mem[origP + mem[bagPtr + a]]
    rw [← haddr1]
    sep_step from ⟨D, a, origV⟩ with hk_eq -- fromP
    subst hk_eq
    rw [haddr1]
    sep_step with hcnt; subst hcnt -- cnt := cnt + k
    sep_step -- u := 0
    have hjoin : Assn.list outPtr (edgeCells pref) *
        Assn.list (outPtr + (edgeCells pref).length) (edgeCells (cliquePairsFrom mapped a)) =
        Assn.list outPtr (edgeCells ((List.range (a + 1)).flatMap (cliquePairsFrom mapped))) := by
      rw [hnext_eq]; unfold edgeCells; rw [List.flatMap_append, Assn.list_append]
    sep_apply hjoin
    have hlen_next : (edgeCells ((List.range (a + 1)).flatMap (cliquePairsFrom mapped))).length =
        (pref.length + k) + (pref.length + k) := by
      rw [length_edgeCells, hnext_eq, List.length_append, length_cliquePairsFrom, hmap_len]
    have hlen_pnext : ((List.range (a + 1)).flatMap (cliquePairsFrom mapped)).length = pref.length + k := by
      rw [hnext_eq, List.length_append, length_cliquePairsFrom, hmap_len]
    rw [show outPtr + (edgeCells pref).length + (k + k) =
        outPtr + (edgeCells ((List.range (a + 1)).flatMap (cliquePairsFrom mapped))).length by
        rw [hlen_ec, hlen_next]; wr_omega,
      ← hlen_next, ← hlen_pnext]
    sep_run
  · have hfull : (List.range D.length).flatMap (cliquePairsFrom mapped) = es := by
      simp [es, cliquePairs, hmap_len]
    rw [hfull]
    have hsub0 : es.length + es.length - (edgeCells es).length = 0 := by
      rw [length_edgeCells]; wr_omega
    rw [hsub0]
    sep_apply Assn.block_zero (outPtr + (edgeCells es).length)
    sep_run

/-- Emit `encPairs W.edges` for all `t` retained bags `Ds[0..t-1]` into `outPtr` (`W.edges.length`
at `outPtr`, followed by `edgeCells W.edges`). Returns `outPtr + 1 + 2 * W.edges.length`. -/
wram_def vortEmitEdgesLoop (bagP : ℕ) (bp, rl, t, origV, outPtr) {
  eCnt := 0
  cur := outPtr + 1
  for i in 0 .. t {
    p := mem[bp + i]
    dl := mem[rl + i]
    k := bagP(p, dl, origV, cur)
    eCnt := eCnt + k
    cur := cur + k + k
    p := 0
    dl := 0
    k := 0
  }
  mem[outPtr] := eCnt
  return cur
}

/-- Input bundle for `vortEmitEdgesLoop` and `vortEmitBagsLoop`. -/
structure VortEmitBagsInput where
  bagPtrs : List ℕ
  Ds : List (List ℕ)
  Ps : List (List ℕ)
  origV : List ℕ
  bound : ℕ

/-- Specification of `vortEmitEdgesLoop`. -/
def vortEmitEdgesLoopSpec (w : ℕ) : Spec VortEmitBagsInput where
  pre := fun s args => ⨆ (bp : ℕ) (rl : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
    let allE := mappedDs.flatMap cliquePairs
    ⌜args = [bp, rl, s.Ds.length, origP, outPtr] ∧
      s.bagPtrs.length = s.Ds.length ∧ s.Ds.length = s.Ps.length ∧
      (∀ D ∈ s.Ds, D.length ≤ s.bound ∧ ∀ x ∈ D, x < s.origV.length) ∧
      outPtr + 1 + (allE.length + allE.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bp s.bagPtrs *
    Assn.list rl (s.Ds.map List.length) *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list origP s.origV *
    Assn.block outPtr (1 + (allE.length + allE.length))
  post := fun s args ret => ⨆ (bp : ℕ) (rl : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
    let allE := mappedDs.flatMap cliquePairs
    ⌜args = [bp, rl, s.Ds.length, origP, outPtr] ∧
      ret = outPtr + 1 + (allE.length + allE.length)⌝ *
    Assn.list bp s.bagPtrs *
    Assn.list rl (s.Ds.map List.length) *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list origP s.origV *
    Assn.list outPtr (encPairs allE)

private lemma encPairs_eq_cons_edgeCells (es : List (ℕ × ℕ)) :
    encPairs es = es.length :: edgeCells es := rfl

set_option maxHeartbeats 600000 in
theorem vortEmitEdgesLoop_meets {w : ℕ} {p : Program} {f bagP : ℕ}
    (hp : p.procs[f]? = some (vortEmitEdgesLoop bagP))
    (hbag : Meets w p bagP ((vortEmitCliqueBagSpec w).withCost fun x _ =>
      70 * (x.1.length * x.1.length) + 100 * x.1.length + 40)) :
    Meets w p f ((vortEmitEdgesLoopSpec w).withCost fun s _ =>
      (70 * (s.bound * s.bound) + 100 * s.bound + 155) * s.Ds.length + 50) := by
  sep_enter s with hbpD hDP hD_all houtFit hw1
  wr_set mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
  wr_set allE := mappedDs.flatMap cliquePairs
  have hmDs_len : mappedDs.length = s.Ds.length := List.length_map ..
  sep_apply block_split_v outPtr 1 (allE.length + allE.length)
  sep_apply list_of_block (a := outPtr) (n := 1)
  have hb0 : buf.length = 1 := by assumption
  rcases List.length_eq_one_iff.mp hb0 with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step -- eCnt := 0
  sep_step -- cur := outPtr + 1
  have hblk0 : Assn.block (outPtr + 1) (allE.length + allE.length) =
      Assn.list (outPtr + 1) (edgeCells ((mappedDs.take 0).flatMap cliquePairs)) *
      Assn.block (outPtr + 1 + (edgeCells ((mappedDs.take 0).flatMap cliquePairs)).length)
        (allE.length + allE.length - (edgeCells ((mappedDs.take 0).flatMap cliquePairs)).length) := by
    simp [edgeCells]
  sep_apply hblk0
  wr_set stepCost := 70 * (s.bound * s.bound) + 100 * s.bound + 140
  have hstep_ent : (70 * (s.bound * s.bound) + 100 * s.bound + 155) * s.Ds.length =
      stepCost * s.Ds.length + 15 * s.Ds.length := by dsimp [stepCost]; ring
  sep_for (fun i =>
      let pref := (mappedDs.take i).flatMap cliquePairs
      ⟨[bp, rl, s.Ds.length, origP, outPtr, pref.length, outPtr + 1 + pref.length + pref.length, i, 0, 0, 0],
        i ≤ s.Ds.length,
        stepCost * (s.Ds.length - i) + 25,
        [Assn.list bp s.bagPtrs,
         Assn.list rl (s.Ds.map List.length),
         bagsAssn s.bagPtrs s.Ds s.Ps,
         Assn.list origP s.origV,
         (outPtr ↦ z0),
         Assn.list (outPtr + 1) (edgeCells pref),
         Assn.block (outPtr + 1 + (edgeCells pref).length) (allE.length + allE.length - (edgeCells pref).length)]⟩)
  · wr_set pref := (mappedDs.take i).flatMap cliquePairs
    wr_set Di := s.Ds[i]'hhi
    wr_set Pi := s.Ps[i]'(by wr_omega)
    wr_set mi := Di.map fun x => s.origV.getD x 0
    have hDi_mem : Di ∈ s.Ds := List.getElem_mem hhi
    obtain ⟨hDi_bd, hDi_lt⟩ := hD_all Di hDi_mem
    have hnext_eq : (mappedDs.take (i + 1)).flatMap cliquePairs = pref ++ cliquePairs mi := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega : i < mappedDs.length),
        Option.toList_some, List.flatMap_append, List.flatMap_singleton]
      simp [pref, mappedDs, mi, Di]
    wr_set k := (cliquePairs mi).length
    have hk_def : (cliquePairs (List.map (fun x => s.origV.getD x 0) Di)).length = k := rfl
    have hnext_le : pref.length + k ≤ allE.length := by
      have hcat : mappedDs = mappedDs.take (i + 1) ++ mappedDs.drop (i + 1) := (List.take_append_drop _ _).symm
      have hall : allE.length = ((mappedDs.take (i + 1)).flatMap cliquePairs).length +
          ((mappedDs.drop (i + 1)).flatMap cliquePairs).length := by
        dsimp only [allE]; conv_lhs => rw [hcat, List.flatMap_append, List.length_append]
      rw [hnext_eq, List.length_append] at hall; wr_omega
    have hlen_ec : (edgeCells pref).length = pref.length + pref.length := length_edgeCells pref
    have hblk_split : allE.length + allE.length - (edgeCells pref).length =
        (k + k) + (allE.length + allE.length - ((pref.length + k) + (pref.length + k))) := by
      rw [hlen_ec]; wr_omega
    rw [hblk_split]
    sep_apply block_split_v (outPtr + 1 + (edgeCells pref).length) (k + k)
      (allE.length + allE.length - ((pref.length + k) + (pref.length + k)))
    sep_apply bagsAssn_split_at hbpD hDP (by wr_omega : i < s.bagPtrs.length)
    sep_apply Assn.list_append (s.bagPtrs[i]'(by wr_omega)) Di Pi
    sep_step with hp_eq; subst hp_eq -- p := mem[bp + i]
    sep_step with hdl_eq; rw [List.getElem_map] at hdl_eq; subst hdl_eq -- dl := mem[rl + i]
    have haddr_c : outPtr + 1 + pref.length + pref.length = outPtr + 1 + (edgeCells pref).length := by
      rw [hlen_ec]; wr_omega
    rw [haddr_c]
    sep_step from (Di, s.origV) with hk_eq -- bagP
    subst hk_eq
    sep_apply (Assn.list_append (s.bagPtrs[i]'(by wr_omega)) Di Pi).symm
    sep_apply (bagsAssn_split_at hbpD hDP (by wr_omega : i < s.bagPtrs.length)).symm
    sep_step with heCnt; subst heCnt -- eCnt := eCnt + k
    sep_step with hcur; subst hcur -- cur := cur + k + k
    sep_step; sep_step -- zero 2 temps
    have hjoin : Assn.list (outPtr + 1) (edgeCells pref) *
        Assn.list (outPtr + 1 + (edgeCells pref).length) (edgeCells (cliquePairs mi)) =
        Assn.list (outPtr + 1) (edgeCells ((mappedDs.take (i + 1)).flatMap cliquePairs)) := by
      rw [hnext_eq]; unfold edgeCells; rw [List.flatMap_append, Assn.list_append]
    sep_apply hjoin
    have hlen_next : (edgeCells ((mappedDs.take (i + 1)).flatMap cliquePairs)).length =
        (pref.length + k) + (pref.length + k) := by
      rw [length_edgeCells, hnext_eq, List.length_append]
    have hlen_pnext : ((mappedDs.take (i + 1)).flatMap cliquePairs).length = pref.length + k := by
      rw [hnext_eq, List.length_append]
    rw [show outPtr + 1 + (edgeCells pref).length + (k + k) =
        outPtr + 1 + (edgeCells ((mappedDs.take (i + 1)).flatMap cliquePairs)).length by
        rw [hlen_ec, hlen_next]; wr_omega,
      ← hlen_next, ← hlen_pnext]
    sep_run
    have hsq : Di.length * Di.length ≤ s.bound * s.bound := Nat.mul_le_mul hDi_bd hDi_bd
    have hstep_cr : (stepCost : ℤ) * ((s.Ds.length : ℤ) - i) =
        (stepCost : ℤ) * ((s.Ds.length : ℤ) - (i + 1 : ℕ)) + stepCost := by push_cast; ring
    dsimp only [Di, stepCost] at hstep_cr hsq hDi_bd ⊢
    rw [hstep_cr]; wr_omega
  · have hfull : (mappedDs.take s.Ds.length).flatMap cliquePairs = allE := by
      rw [← hmDs_len, List.take_length]
    rw [hfull]
    have hsub0 : allE.length + allE.length - (edgeCells allE).length = 0 := by
      rw [length_edgeCells]; wr_omega
    rw [hsub0]
    sep_apply Assn.block_zero (outPtr + 1 + (edgeCells allE).length)
    sep_step -- mem[outPtr] := eCnt
    sep_apply (Assn.list_cons outPtr allE.length (edgeCells allE)).symm
    rw [← encPairs_eq_cons_edgeCells allE]
    sep_run
    dsimp only [allE, mappedDs]; wr_omega
  · simp only [Nat.cast_zero, sub_zero]; rw [hstep_ent]; wr_omega

/-- Emit `encLists W.bags` (`t`, then `dLen :: mappedD` for each `i = 0..t-1`) into `outPtr`.
Returns `outPtr + (encLists W.bags).length`. -/
wram_def vortEmitBagsLoop (mapListP : ℕ) (bp, rl, t, origV, outPtr) {
  mem[outPtr] := t
  cur := outPtr + 1
  for i in 0 .. t {
    p := mem[bp + i]
    dl := mem[rl + i]
    mem[cur] := dl
    u := mapListP(p, dl, origV, cur + 1)
    cur := cur + 1 + dl
    p := 0
    dl := 0
    u := 0
  }
  return cur
}

/-- Specification of `vortEmitBagsLoop`. -/
def vortEmitBagsLoopSpec (w : ℕ) : Spec VortEmitBagsInput where
  pre := fun s args => ⨆ (bp : ℕ) (rl : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
    let encB := encLists mappedDs
    ⌜args = [bp, rl, s.Ds.length, origP, outPtr] ∧
      s.bagPtrs.length = s.Ds.length ∧ s.Ds.length = s.Ps.length ∧
      (∀ D ∈ s.Ds, D.length ≤ s.bound ∧ ∀ x ∈ D, x < s.origV.length) ∧
      outPtr + encB.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bp s.bagPtrs *
    Assn.list rl (s.Ds.map List.length) *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list origP s.origV *
    Assn.block outPtr encB.length
  post := fun s args ret => ⨆ (bp : ℕ) (rl : ℕ) (origP : ℕ) (outPtr : ℕ),
    let mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
    let encB := encLists mappedDs
    ⌜args = [bp, rl, s.Ds.length, origP, outPtr] ∧
      ret = outPtr + encB.length⌝ *
    Assn.list bp s.bagPtrs *
    Assn.list rl (s.Ds.map List.length) *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list origP s.origV *
    Assn.list outPtr encB

theorem vortEmitBagsLoop_meets {w : ℕ} {p : Program} {f mapListP : ℕ}
    (hp : p.procs[f]? = some (vortEmitBagsLoop mapListP))
    (hml : Meets w p mapListP ((ordMapListSpec w).withCost fun x _ => 40 * x.1.length + 25)) :
    Meets w p f ((vortEmitBagsLoopSpec w).withCost fun s _ =>
      (40 * s.bound + 115) * s.Ds.length + 50) := by
  sep_enter s with hbpD hDP hD_all houtFit hw1
  wr_set mappedDs := s.Ds.map fun D => D.map fun x => s.origV.getD x 0
  wr_set body := mappedDs.flatMap encList
  have hmDs_len : mappedDs.length = s.Ds.length := List.length_map ..
  have henc_len : (encLists mappedDs).length = 1 + body.length := by
    simp [encLists, body]; wr_omega
  rw [henc_len]
  sep_apply block_split_v outPtr 1 body.length
  sep_apply list_of_block (a := outPtr) (n := 1)
  have hb0 : buf.length = 1 := by assumption
  rcases List.length_eq_one_iff.mp hb0 with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step -- mem[outPtr] := t
  sep_step -- cur := outPtr + 1
  have hblk0 : Assn.block (outPtr + 1) body.length =
      Assn.list (outPtr + 1) ((mappedDs.take 0).flatMap encList) *
      Assn.block (outPtr + 1 + ((mappedDs.take 0).flatMap encList).length)
        (body.length - ((mappedDs.take 0).flatMap encList).length) := by simp
  sep_apply hblk0
  wr_set stepCost := 40 * s.bound + 100
  have hstep_ent : (40 * s.bound + 115) * s.Ds.length =
      stepCost * s.Ds.length + 15 * s.Ds.length := by dsimp [stepCost]; ring
  sep_for (fun i =>
      let pref := (mappedDs.take i).flatMap encList
      ⟨[bp, rl, s.Ds.length, origP, outPtr, outPtr + 1 + pref.length, i, 0, 0, 0],
        i ≤ s.Ds.length,
        stepCost * (s.Ds.length - i) + 20,
        [Assn.list bp s.bagPtrs,
         Assn.list rl (s.Ds.map List.length),
         bagsAssn s.bagPtrs s.Ds s.Ps,
         Assn.list origP s.origV,
         (outPtr ↦ s.Ds.length),
         Assn.list (outPtr + 1) pref,
         Assn.block (outPtr + 1 + pref.length) (body.length - pref.length)]⟩)
  · wr_set pref := (mappedDs.take i).flatMap encList
    wr_set Di := s.Ds[i]'hhi
    wr_set Pi := s.Ps[i]'(by wr_omega)
    wr_set mi := Di.map fun x => s.origV.getD x 0
    have hDi_mem : Di ∈ s.Ds := List.getElem_mem hhi
    obtain ⟨hDi_bd, hDi_lt⟩ := hD_all Di hDi_mem
    have hnext_eq : (mappedDs.take (i + 1)).flatMap encList = pref ++ encList mi := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega : i < mappedDs.length),
        Option.toList_some, List.flatMap_append, List.flatMap_singleton]
      simp [pref, mappedDs, mi, Di]
    have hnext_le : pref.length + (1 + Di.length) ≤ body.length := by
      have hcat : mappedDs = mappedDs.take (i + 1) ++ mappedDs.drop (i + 1) := (List.take_append_drop _ _).symm
      have hall : body.length = ((mappedDs.take (i + 1)).flatMap encList).length +
          ((mappedDs.drop (i + 1)).flatMap encList).length := by
        dsimp only [body]; conv_lhs => rw [hcat, List.flatMap_append, List.length_append]
      rw [hnext_eq, List.length_append] at hall
      have hmi : (encList mi).length = 1 + Di.length := by simp [encList, mi]; wr_omega
      wr_omega
    have hblk_split : body.length - pref.length =
        (1 + Di.length) + (body.length - (pref.length + 1 + Di.length)) := by wr_omega
    rw [hblk_split]
    sep_apply block_split_v (outPtr + 1 + pref.length) (1 + Di.length)
      (body.length - (pref.length + 1 + Di.length))
    sep_apply block_split_v (outPtr + 1 + pref.length) 1 Di.length
    sep_apply list_of_block (a := outPtr + 1 + pref.length) (n := 1)
    sep_apply list_of_block (a := outPtr + 1 + pref.length + 1) (n := Di.length)
    have hbl1 : buf.length = 1 := by assumption
    have hbl2 : buf_1.length = Di.length := by assumption
    rcases List.length_eq_one_iff.mp hbl1 with ⟨z1, rfl⟩
    sep_apply Assn.list_singleton (outPtr + 1 + pref.length) z1
    sep_apply bagsAssn_split_at hbpD hDP (by wr_omega : i < s.bagPtrs.length)
    sep_apply Assn.list_append (s.bagPtrs[i]'(by wr_omega)) Di Pi
    sep_step with hp_eq; subst hp_eq -- p := mem[bp + i]
    sep_step with hdl_eq; rw [List.getElem_map] at hdl_eq; subst hdl_eq -- dl := mem[rl + i]
    sep_step -- mem[cur] := dl
    sep_step from (Di, s.origV, buf_1) -- mapListP
    sep_apply (Assn.list_append (s.bagPtrs[i]'(by wr_omega)) Di Pi).symm
    sep_apply (bagsAssn_split_at hbpD hDP (by wr_omega : i < s.bagPtrs.length)).symm
    sep_step with hcur; subst hcur -- cur := cur + 1 + dl
    sep_step; sep_step -- zero 2 temps
    have hmi_len : mi.length = Di.length := List.length_map ..
    have hcons : (outPtr + 1 + pref.length ↦ Di.length) *
        Assn.list (outPtr + 1 + pref.length + 1) mi =
        Assn.list (outPtr + 1 + pref.length) (encList mi) := by
      rw [encList, hmi_len, Assn.list_cons]
    sep_apply hcons
    have hjoin : Assn.list (outPtr + 1) pref * Assn.list (outPtr + 1 + pref.length) (encList mi) =
        Assn.list (outPtr + 1) ((mappedDs.take (i + 1)).flatMap encList) := by
      rw [hnext_eq, Assn.list_append]
    sep_apply hjoin
    have hlen_next : ((mappedDs.take (i + 1)).flatMap encList).length = pref.length + 1 + Di.length := by
      rw [hnext_eq, List.length_append, encList, List.length_cons, hmi_len]; wr_omega
    rw [show outPtr + 1 + pref.length + (1 + Di.length) =
        outPtr + 1 + ((mappedDs.take (i + 1)).flatMap encList).length by wr_omega,
      ← hlen_next]
    sep_run
    · dsimp only [Di] at hlen_next; wr_omega
    · dsimp only [Di] at hnext_le; wr_omega
  · have hfull : (mappedDs.take s.Ds.length).flatMap encList = body := by
      rw [← hmDs_len, List.take_length]
    rw [hfull, Nat.sub_self]
    sep_apply Assn.block_zero (outPtr + 1 + body.length)
    have hcons : (outPtr ↦ s.Ds.length) * Assn.list (outPtr + 1) body =
        Assn.list outPtr (encLists mappedDs) := by
      rw [encLists, hmDs_len, Assn.list_cons]
    sep_apply hcons
    sep_run
    rw [henc_len]; wr_omega
  · simp only [Nat.cast_zero, sub_zero]; rw [hstep_ent]; wr_omega

/-- Emit `W.encode` for one processed vortex cell `c`, marking `W.verts` in `k0Mark`.
Returns `outPtr + W.encode.length`. -/
wram_def vortEmitOne (copyP mapListP markListP emitEdgesP emitBagsP : ℕ)
    (cPtr, origV, ordH, k0Mark, outPtr) {
  t := mem[cPtr]
  vPtr := cPtr + 1 + t
  vLen := mem[vPtr]
  ePtr := vPtr + 1 + vLen
  eLen := mem[ePtr]
  f := mem[ePtr + 1 + eLen]
  u := copyP(cPtr, outPtr, t + 1)
  cur := outPtr + 1 + t
  retLen := mem[ordH]
  mem[cur] := retLen
  retOut := ordH + 1 + t + t + t
  u := mapListP(retOut, retLen, origV, cur + 1)
  u := markListP(cur + 1, retLen, k0Mark)
  cur := cur + 1 + retLen
  cur := emitEdgesP(ordH + 1, ordH + 1 + t, t, origV, cur)
  cur := emitBagsP(ordH + 1, ordH + 1 + t, t, origV, cur)
  mem[cur] := f
  return cur + 1
}

/-- Input bundle for `vortEmitOne`. -/
structure VortEmitOneInput where
  c : Cell
  origV : List ℕ
  bagPtrs : List ℕ
  Ds : List (List ℕ)
  Ps : List (List ℕ)
  retAll : List ℕ
  k0Mark : List ℕ
  bound : ℕ

/-- Specification of `vortEmitOne`. -/
def vortEmitOneSpec (w : ℕ) : Spec VortEmitOneInput where
  pre := fun s args => ⨆ (cPtr : ℕ) (origP : ℕ) (ordH : ℕ) (k0Ptr : ℕ) (outPtr : ℕ),
    let W := liftedVortex s.c s.origV s.retAll s.Ds
    let t := s.c.ports.length
    ⌜args = [cPtr, origP, ordH, k0Ptr, outPtr] ∧
      s.bagPtrs.length = t ∧ s.Ds.length = t ∧ s.Ps.length = t ∧
      (∀ x ∈ s.retAll, x < s.origV.length) ∧
      (∀ v ∈ s.origV, v < s.k0Mark.length) ∧
      (∀ D ∈ s.Ds, D.length ≤ s.bound ∧ ∀ x ∈ D, x < s.origV.length) ∧
      cPtr + s.c.encode.length < 2 ^ w ∧
      ordH + 1 + t + t + t < 2 ^ w ∧
      outPtr + W.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list cPtr s.c.encode *
    Assn.list origP s.origV *
    (ordH ↦ s.retAll.length) *
    Assn.list (ordH + 1) s.bagPtrs *
    Assn.list (ordH + 1 + t) (s.Ds.map List.length) *
    Assn.list (ordH + 1 + t + t + t) s.retAll *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list k0Ptr s.k0Mark *
    Assn.block outPtr W.encode.length
  post := fun s args ret => ⨆ (cPtr : ℕ) (origP : ℕ) (ordH : ℕ) (k0Ptr : ℕ) (outPtr : ℕ),
    let W := liftedVortex s.c s.origV s.retAll s.Ds
    let t := s.c.ports.length
    ⌜args = [cPtr, origP, ordH, k0Ptr, outPtr] ∧
      ret = outPtr + W.encode.length⌝ *
    Assn.list cPtr s.c.encode *
    Assn.list origP s.origV *
    (ordH ↦ s.retAll.length) *
    Assn.list (ordH + 1) s.bagPtrs *
    Assn.list (ordH + 1 + t) (s.Ds.map List.length) *
    Assn.list (ordH + 1 + t + t + t) s.retAll *
    bagsAssn s.bagPtrs s.Ds s.Ps *
    Assn.list k0Ptr (markListRun s.k0Mark W.verts) *
    Assn.list outPtr W.encode

theorem vortEmitOne_meets {w : ℕ} {p : Program}
    {f copyP mapListP markListP emitEdgesP emitBagsP : ℕ}
    (hp : p.procs[f]? = some (vortEmitOne copyP mapListP markListP emitEdgesP emitBagsP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hml : Meets w p mapListP ((ordMapListSpec w).withCost fun x _ => 40 * x.1.length + 25))
    (hmk : Meets w p markListP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hedg : Meets w p emitEdgesP ((vortEmitEdgesLoopSpec w).withCost fun s _ =>
      (70 * (s.bound * s.bound) + 100 * s.bound + 155) * s.Ds.length + 50))
    (hbag : Meets w p emitBagsP ((vortEmitBagsLoopSpec w).withCost fun s _ =>
      (40 * s.bound + 115) * s.Ds.length + 50)) :
    Meets w p f ((vortEmitOneSpec w).withCost fun s _ =>
      (70 * (s.bound * s.bound) + 140 * s.bound + 310) * s.c.ports.length +
        80 * s.retAll.length + 300) := by
  sep_enter s with hbpT hDsT hPsT hretLt horigK0 hD_all hcFit hordFit houtFit hw1
  wr_set t := s.c.ports.length
  wr_set W := liftedVortex s.c s.origV s.retAll s.Ds
  -- Split `W.encode.length` into the 5 fields of `Vortex.encode`
  have hW_len : W.encode.length =
      (encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length +
      (encLists W.bags).length + 1 := by
    unfold Vortex.encode; simp [List.length_append]; wr_omega
  rw [hW_len]
  sep_apply block_split_v outPtr ((encList W.sites).length + (encList W.verts).length +
    (encPairs W.edges).length + (encLists W.bags).length) 1
  sep_apply block_split_v outPtr ((encList W.sites).length + (encList W.verts).length +
    (encPairs W.edges).length) (encLists W.bags).length
  sep_apply block_split_v outPtr ((encList W.sites).length + (encList W.verts).length)
    (encPairs W.edges).length
  sep_apply block_split_v outPtr (encList W.sites).length (encList W.verts).length
  sep_apply list_of_block (a := outPtr) (n := (encList W.sites).length)
  have hWv_len : (encList W.verts).length = 1 + s.retAll.length := by
    simp [encList, W, liftedVortex]; wr_omega
  rw [hWv_len]
  sep_apply block_split_v (outPtr + (encList W.sites).length) 1 s.retAll.length
  rw [← hWv_len]
  sep_apply list_of_block (a := outPtr + (encList W.sites).length) (n := 1)
  sep_apply list_of_block (a := outPtr + (encList W.sites).length + 1) (n := s.retAll.length)
  sep_apply list_of_block (a := outPtr + ((encList W.sites).length + (encList W.verts).length +
    (encPairs W.edges).length + (encLists W.bags).length)) (n := 1)
  have hb_sites : buf.length = (encList W.sites).length := by assumption
  have hb_v0 : buf_1.length = 1 := by assumption
  have hb_v : buf_2.length = s.retAll.length := by assumption
  have hb_f : buf_3.length = 1 := by assumption
  rcases List.length_eq_one_iff.mp hb_v0 with ⟨zv0, rfl⟩
  rcases List.length_eq_one_iff.mp hb_f with ⟨zf, rfl⟩
  sep_apply Assn.list_singleton (outPtr + (encList W.sites).length) zv0
  sep_apply Assn.list_singleton (outPtr + ((encList W.sites).length + (encList W.verts).length +
    (encPairs W.edges).length + (encLists W.bags).length)) zf
  sep_apply cell_encode_split cPtr s.c
  sep_step with ht_eq; subst ht_eq -- t
  sep_step with hvPtr; subst hvPtr -- vPtr
  sep_step with hvLen; subst hvLen -- vLen
  sep_step with hePtr; subst hePtr -- ePtr
  sep_step with heLen; subst heLen -- eLen
  sep_step with hf_eq; subst hf_eq -- f
  -- Copy `encList s.c.ports` (`t + 1` words) from `cPtr` to `outPtr`
  sep_apply (Assn.list_cons cPtr t s.c.ports).symm
  have hports_enc : t :: s.c.ports = encList W.sites := rfl
  have hsites_len : (encList W.sites).length = t + 1 := by simp [encList, W, liftedVortex, t]
  rw [hports_enc]
  sep_step from (encList W.sites, buf) -- copyP
  rw [← hports_enc]
  sep_apply Assn.list_cons cPtr t s.c.ports
  sep_apply (cell_encode_split cPtr s.c).symm
  sep_step with hcur1; subst hcur1 -- cur := outPtr + 1 + t
  have hcur1_eq : outPtr + 1 + t = outPtr + (encList W.sites).length := by
    simp [encList, W, liftedVortex, t]; wr_omega
  rw [hcur1_eq]
  sep_step with hretLen; subst hretLen -- retLen := mem[ordH]
  sep_step -- mem[cur] := retLen
  sep_step with hretOut; subst hretOut -- retOut
  sep_step from (s.retAll, s.origV, buf_2) -- mapListP
  have hWverts_k0 : ∀ v ∈ W.verts, v < s.k0Mark.length := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    have hxl := hretLt x hx
    rw [getD_eq_getElem_lt hxl]
    exact horigK0 _ (List.getElem_mem hxl)
  have hWverts_len : W.verts.length = s.retAll.length := List.length_map ..
  sep_step from (W.verts, s.k0Mark) -- markListP
  sep_step with hcur2; subst hcur2 -- cur := cur + 1 + retLen
  have hcur2_eq : outPtr + (encList W.sites).length + 1 + s.retAll.length =
      outPtr + ((encList W.sites).length + (encList W.verts).length) := by
    simp [encList, W, liftedVortex]; wr_omega
  rw [hcur2_eq]
  have hWedges_len : (encPairs W.edges).length = 1 + (W.edges.length + W.edges.length) := by
    rw [encPairs_eq_cons_edgeCells, List.length_cons, length_edgeCells]; wr_omega
  rw [hWedges_len]
  wr_set vIn : VortEmitBagsInput := ⟨s.bagPtrs, s.Ds, s.Ps, s.origV, s.bound⟩
  have hvIn_bp : vIn.bagPtrs.length = vIn.Ds.length := by dsimp [vIn]; wr_omega
  have hvIn_dp : vIn.Ds.length = vIn.Ps.length := by dsimp [vIn]; wr_omega
  have hvIn_t : s.c.ports.length = vIn.Ds.length := by dsimp [vIn, t] at hDsT ⊢; wr_omega
  have hWe_eq : W.edges = (vIn.Ds.map fun D => D.map fun x => vIn.origV.getD x 0).flatMap cliquePairs := rfl
  rw [hWe_eq]
  sep_step from vIn with _ hcur3 -- emitEdgesP
  subst hcur3
  rw [← hWe_eq]
  have hcur3_eq : outPtr + ((encList W.sites).length + (encList W.verts).length) + 1 +
      (W.edges.length + W.edges.length) =
      outPtr + ((encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length) := by
    rw [hWedges_len]; wr_omega
  rw [hcur3_eq]
  have hWb_eq : W.bags = vIn.Ds.map fun D => D.map fun x => vIn.origV.getD x 0 := rfl
  rw [hWb_eq]
  sep_step from vIn with _ hcur4 -- emitBagsP
  subst hcur4
  rw [← hWb_eq]
  have hcur4_eq : outPtr + ((encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length) +
      (encLists W.bags).length =
      outPtr + ((encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length +
        (encLists W.bags).length) := by wr_omega
  rw [hcur4_eq]
  sep_step -- mem[cur] := f
  -- Reassemble `W.encode`
  have hv_cons : (outPtr + (encList W.sites).length ↦ s.retAll.length) *
      Assn.list (outPtr + (encList W.sites).length + 1) W.verts =
      Assn.list (outPtr + (encList W.sites).length) (encList W.verts) := by
    change _ = Assn.list _ (W.verts.length :: W.verts)
    rw [hWverts_len, Assn.list_cons]
  sep_apply hv_cons
  have hf_list : (outPtr + ((encList W.sites).length + (encList W.verts).length +
      (encPairs W.edges).length + (encLists W.bags).length) ↦ s.c.face) =
      Assn.list (outPtr + ((encList W.sites).length + (encList W.verts).length +
        (encPairs W.edges).length + (encLists W.bags).length)) [W.face] :=
    (Assn.list_singleton _ _).symm
  sep_apply hf_list
  have hW_reassem :
      Assn.list outPtr (encList W.sites) *
      Assn.list (outPtr + (encList W.sites).length) (encList W.verts) *
      Assn.list (outPtr + ((encList W.sites).length + (encList W.verts).length)) (encPairs W.edges) *
      Assn.list (outPtr + ((encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length))
        (encLists W.bags) *
      Assn.list (outPtr + ((encList W.sites).length + (encList W.verts).length +
        (encPairs W.edges).length + (encLists W.bags).length)) [W.face] =
      Assn.list outPtr W.encode := by
    unfold Vortex.encode
    simp only [Assn.list_append, List.length_append, Nat.add_assoc]
  sep_apply hW_reassem
  have hW_len' : (liftedVortex s.c s.origV s.retAll s.Ds).encode.length =
      (encList W.sites).length + (encList W.verts).length + (encPairs W.edges).length +
      (encLists W.bags).length + 1 := hW_len
  sep_run
  dsimp only [vIn, t] at hDsT ⊢
  rw [hWverts_len, hDsT]
  have hring : (70 * (s.bound * s.bound) + 140 * s.bound + 310) * s.c.ports.length =
      (70 * (s.bound * s.bound) + 100 * s.bound + 155) * s.c.ports.length +
      (40 * s.bound + 115) * s.c.ports.length + 40 * s.c.ports.length := by ring
  rw [hring]
  wr_omega

end MinorDecomp
