module

public import MinorDecomp.Surface.PasteMaps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the words of the paste

The paste of Lemma 10.1 (M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026)) glues the host map and the map of the
rendition to paste along their boundary cycle faces (`NodeMap.pasteWords`), and lists the cells of
both at their new faces (`SurfaceRendition.pasteCells`). Once each map is ready as tables
(`pcPrep`), the words of the result are written in one pass over each table. This file gives these
passes.

* `pcEmitA`, `pcEmitL`, `pcEmitT2`: the words of `τ₀` and `τ₁`, of the labels, and of `τ₂` at the
  flags off the boundary cycle face, in increasing order (`surfEmit`).
* `pcHostCells`: the cells of the host other than the cell of the paste, with their new faces.
* `pcChildCells`: the cells of the rendition to paste, moved into `G` (`Rendition.relabel`), with
  their new faces.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Emitting the words of the pasted map -/

/-- The words `g z` for the `z < n` with `p z`, in increasing order of `z`. -/
def surfEmit (p : ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) : List ℕ :=
  ((List.range n).filter p).map g

theorem surfEmit_succ (p : ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) :
    surfEmit p g (n + 1) = surfEmit p g n ++ if p n then [g n] else [] := by
  unfold surfEmit
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : p n <;> simp [h]

theorem surfEmit_length (p : ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) :
    (surfEmit p g n).length = surfCount p n := by
  rw [surfEmit, List.length_map, length_filter_range]

theorem surf_emit_set (acc : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) {n r : ℕ} (hp : p n = true)
    (hr : surfCount p (n + 1) ≤ r) :
    ((acc ++ surfEmit p g n) ++ List.replicate (r - surfCount p n) 0).set
      (acc.length + surfCount p n) (g n) =
      (acc ++ surfEmit p g (n + 1)) ++ List.replicate (r - surfCount p (n + 1)) 0 := by
  have h1 : surfCount p (n + 1) = surfCount p n + 1 := by rw [surfCount_succ, ite_eq_left hp]
  rw [h1] at hr ⊢
  have := surf_set_acc (acc ++ surfEmit p g n) (r := r - surfCount p n) (by wr_omega) (g n)
  rw [List.length_append, surfEmit_length] at this
  rw [this, surfEmit_succ, ite_eq_left hp, List.append_assoc acc, show r - surfCount p n - 1 =
    r - (surfCount p n + 1) by wr_omega]

theorem surf_emit_skip (p : ℕ → Bool) (g : ℕ → ℕ) {n : ℕ} (hp : ¬ p n = true) :
    surfEmit p g (n + 1) = surfEmit p g n ∧ surfCount p (n + 1) = surfCount p n := by
  rw [surfEmit_succ, surfCount_succ, ite_eq_right hp, ite_eq_right hp]
  simp

/-- For each flag `z < n` off the boundary cycle face (`mk[z] = 0`), write `off + rk[t[z]]`. -/
wram_def pcEmitA (t, mk, rk, off, n, out, k) {
  for z in 0 .. n {
    v := mem[mk + z]
    if v == 0 {
      u := mem[t + z]
      r := mem[rk + u]
      mem[out + k] := off + r
      k := k + 1
    }
  }
  return k
}

/-- `pcEmitA` appends `off + rk[t[z]]` for the `z < n` with `mk[z] = 0`. -/
def pcEmitASpec (w : ℕ) : Spec ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (tf, mkf, rkf, cap, n, off, acc, r) args => ⨆ (t : ℕ) (mk : ℕ) (rk : ℕ) (out : ℕ),
    ⌜args = [t, mk, rk, off, n, out, acc.length] ∧ n ≤ cap ∧ (∀ z, tf z ≤ cap) ∧
      (∀ z, off + rkf z < 2 ^ w) ∧ surfCount (fun z => mkf z == 0) n ≤ r ∧
      out + acc.length + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list t (tab cap tf) * Assn.list mk (tab cap mkf) * Assn.list rk (tab (cap + 1) rkf) *
    Assn.list out (acc ++ List.replicate r 0)
  post := fun (tf, mkf, rkf, cap, n, off, acc, r) args v =>
    ⨆ (t : ℕ) (mk : ℕ) (rk : ℕ) (out : ℕ),
    ⌜args = [t, mk, rk, off, n, out, acc.length] ∧
      v = acc.length + surfCount (fun z => mkf z == 0) n⌝ *
    Assn.list t (tab cap tf) * Assn.list mk (tab cap mkf) * Assn.list rk (tab (cap + 1) rkf) *
    Assn.list out ((acc ++ surfEmit (fun z => mkf z == 0) (fun z => off + rkf (tf z)) n) ++
      List.replicate (r - surfCount (fun z => mkf z == 0) n) 0)

theorem pcEmitA_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcEmitA) :
    Meets w p f ((pcEmitASpec w).withCost fun x _ => 60 * x.2.2.2.2.1 + 20) := by
  sep_enter ⟨tf, mkf, rkf, cap, n, off, acc, r⟩ with hn htf hoff hr hout hw1
  wr_set P : ℕ → Bool := fun z => mkf z == 0 with hP
  wr_set g : ℕ → ℕ := fun z => off + rkf (tf z) with hg
  sep_apply (show Assn.list out (acc ++ List.replicate r 0) = Assn.list out
      ((acc ++ surfEmit P g 0) ++ List.replicate (r - surfCount P 0) 0) by
        simp [surfEmit, surfCount])
  sep_for (fun z (st : ℕ × ℕ × ℕ) => ⟨[t, mk, rk, off, n, out, acc.length + surfCount P z, z,
      st.1, st.2.1, st.2.2], z ≤ n, 50 * (n - z) + 2,
    [Assn.list t (tab cap tf), Assn.list mk (tab cap mkf), Assn.list rk (tab (cap + 1) rkf),
      Assn.list out ((acc ++ surfEmit P g z) ++ List.replicate (r - surfCount P z) 0)]⟩)
    with ⟨v0, u0, r0⟩
  · have hmono := surfCount_mono P (show z + 1 ≤ n by wr_omega)
    sep_step
    sep_step
    · have hPz : P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      have h1 : surfCount P (z + 1) = surfCount P z + 1 := by
        rw [surfCount_succ, ite_eq_left hPz]
      have hlen : acc.length + surfCount P z <
          (acc ++ surfEmit P g z ++ List.replicate (r - surfCount P z) 0).length := by
        simp only [List.length_append, surfEmit_length, List.length_replicate]
        wr_omega
      have hset := surf_emit_set acc P g (r := r) hPz (by wr_omega)
      sep_step
      obtain rfl : u = tf z := by rw [hu]; simp
      have htz : tf z < (tab (cap + 1) rkf).length := by simp; have := htf z; wr_omega
      sep_step
      obtain rfl : r_1 = rkf (tf z) := by rw [hr_1]; simp
      sep_run
      exact hoff _
    · have hPz : ¬ P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      obtain ⟨e1, e2⟩ := surf_emit_skip P g hPz
      sep_run
      all_goals rw [e1, e2]
  · sep_run

/-- For each flag `z < n` off the boundary cycle face (`mk[z] = 0`), write its label `lb[z]`. -/
wram_def pcEmitL (lb, mk, n, out, k) {
  for z in 0 .. n {
    v := mem[mk + z]
    if v == 0 {
      u := mem[lb + z]
      mem[out + k] := u
      k := k + 1
    }
  }
  return k
}

/-- `pcEmitL` appends `lb[z]` for the `z < n` with `mk[z] = 0`. -/
def pcEmitLSpec (w : ℕ) : Spec ((ℕ → ℕ) × (ℕ → ℕ) × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (lbf, mkf, cap, n, acc, r) args => ⨆ (lb : ℕ) (mk : ℕ) (out : ℕ),
    ⌜args = [lb, mk, n, out, acc.length] ∧ n ≤ cap ∧ surfCount (fun z => mkf z == 0) n ≤ r ∧
      out + acc.length + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lb (tab cap lbf) * Assn.list mk (tab cap mkf) *
    Assn.list out (acc ++ List.replicate r 0)
  post := fun (lbf, mkf, cap, n, acc, r) args v => ⨆ (lb : ℕ) (mk : ℕ) (out : ℕ),
    ⌜args = [lb, mk, n, out, acc.length] ∧ v = acc.length + surfCount (fun z => mkf z == 0) n⌝ *
    Assn.list lb (tab cap lbf) * Assn.list mk (tab cap mkf) *
    Assn.list out ((acc ++ surfEmit (fun z => mkf z == 0) lbf n) ++
      List.replicate (r - surfCount (fun z => mkf z == 0) n) 0)

theorem pcEmitL_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcEmitL) :
    Meets w p f ((pcEmitLSpec w).withCost fun x _ => 60 * x.2.2.2.1 + 20) := by
  sep_enter ⟨lbf, mkf, cap, n, acc, r⟩ with hn hr hout hw1
  wr_set P : ℕ → Bool := fun z => mkf z == 0 with hP
  sep_apply (show Assn.list out (acc ++ List.replicate r 0) = Assn.list out
      ((acc ++ surfEmit P lbf 0) ++ List.replicate (r - surfCount P 0) 0) by
    simp [surfEmit, surfCount])
  sep_for (fun z (st : ℕ × ℕ) => ⟨[lb, mk, n, out, acc.length + surfCount P z, z, st.1, st.2],
      z ≤ n, 50 * (n - z) + 2,
    [Assn.list lb (tab cap lbf), Assn.list mk (tab cap mkf),
      Assn.list out ((acc ++ surfEmit P lbf z) ++ List.replicate (r - surfCount P z) 0)]⟩)
    with ⟨v0, u0⟩
  · have hmono := surfCount_mono P (show z + 1 ≤ n by wr_omega)
    sep_step
    sep_step
    · have hPz : P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      have h1 : surfCount P (z + 1) = surfCount P z + 1 := by
        rw [surfCount_succ, ite_eq_left hPz]
      have hlen : acc.length + surfCount P z <
          (acc ++ surfEmit P lbf z ++ List.replicate (r - surfCount P z) 0).length := by
        simp only [List.length_append, surfEmit_length, List.length_replicate]
        wr_omega
      have hset := surf_emit_set acc P lbf (r := r) hPz (by wr_omega)
      sep_step
      obtain rfl : u = lbf z := by rw [hu]; simp
      sep_run
    · have hPz : ¬ P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      obtain ⟨e1, e2⟩ := surf_emit_skip P lbf hPz
      sep_run
      all_goals rw [e1, e2]
  · sep_run

/-- The index of `pcEmitT2`: the tables `τ₂`, marks and ranks of this map and of the other map,
the sizes of their tables, the number `n` of flags, the two offsets, and the words written. -/
structure PcT2Idx where
  /-- `τ₂` of this map. -/
  t2f : ℕ → ℕ
  /-- The marks of this map. -/
  mkf : ℕ → ℕ
  /-- The ranks of this map. -/
  rkf : ℕ → ℕ
  /-- `τ₂` of the other map. -/
  t2of : ℕ → ℕ
  /-- The walk of the other map. -/
  wlof : ℕ → ℕ
  /-- The ranks of the other map. -/
  rkof : ℕ → ℕ
  /-- The size of the tables of this map. -/
  cap : ℕ
  /-- The size of the tables of the other map. -/
  capo : ℕ
  /-- The number of flags of this map. -/
  n : ℕ
  /-- The offset of the flags of this map. -/
  off : ℕ
  /-- The offset of the flags of the other map. -/
  offo : ℕ
  /-- The words written so far. -/
  acc : List ℕ
  /-- The free words after them. -/
  r : ℕ

/-- The word of `τ₂` at a flag `z` of this map: across its edge, or, when that side is on the
boundary cycle face, across the matching edge of the other map (`NodeMap.pasteT2L`). -/
def PcT2Idx.val (x : PcT2Idx) (z : ℕ) : ℕ :=
  if x.mkf (x.t2f z) = 0 then x.off + x.rkf (x.t2f z)
  else x.offo + x.rkof (x.t2of (x.wlof (x.mkf (x.t2f z) - 1)))

/-- For each flag `z < n` off the boundary cycle face, write the flag across its edge in the pasted
map (`NodeMap.pasteT2L`). -/
wram_def pcEmitT2 (t2, mk, rk, off, t2o, wlo, rko, offo, n, out, k) {
  for z in 0 .. n {
    v := mem[mk + z]
    if v == 0 {
      u := mem[t2 + z]
      a := mem[mk + u]
      if a == 0 {
        r := mem[rk + u]
        mem[out + k] := off + r
      } else {
        c := a - 1
        b := mem[wlo + c]
        d := mem[t2o + b]
        r := mem[rko + d]
        mem[out + k] := offo + r
      }
      k := k + 1
    }
  }
  return k
}

/-- `pcEmitT2` appends `PcT2Idx.val z` for the `z < n` with `mk[z] = 0`. -/
def pcEmitT2Spec (w : ℕ) : Spec PcT2Idx where
  pre := fun x args => ⨆ (t2 : ℕ) (mk : ℕ) (rk : ℕ) (t2o : ℕ) (wlo : ℕ) (rko : ℕ) (out : ℕ),
    ⌜args = [t2, mk, rk, x.off, t2o, wlo, rko, x.offo, x.n, out, x.acc.length] ∧ x.n ≤ x.cap ∧
      (∀ z, x.t2f z < x.cap) ∧ (∀ z, x.mkf z ≤ x.capo) ∧ (∀ c, x.wlof c < x.capo) ∧
      (∀ z, x.t2of z ≤ x.capo) ∧ (∀ z, x.off + x.rkf z < 2 ^ w) ∧
      (∀ z, x.offo + x.rkof z < 2 ^ w) ∧ surfCount (fun z => x.mkf z == 0) x.n ≤ x.r ∧
      out + x.acc.length + x.r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list t2 (tab x.cap x.t2f) * Assn.list mk (tab x.cap x.mkf) *
    Assn.list rk (tab (x.cap + 1) x.rkf) * Assn.list t2o (tab x.capo x.t2of) *
    Assn.list wlo (tab x.capo x.wlof) * Assn.list rko (tab (x.capo + 1) x.rkof) *
    Assn.list out (x.acc ++ List.replicate x.r 0)
  post := fun x args v => ⨆ (t2 : ℕ) (mk : ℕ) (rk : ℕ) (t2o : ℕ) (wlo : ℕ) (rko : ℕ) (out : ℕ),
    ⌜args = [t2, mk, rk, x.off, t2o, wlo, rko, x.offo, x.n, out, x.acc.length] ∧
      v = x.acc.length + surfCount (fun z => x.mkf z == 0) x.n⌝ *
    Assn.list t2 (tab x.cap x.t2f) * Assn.list mk (tab x.cap x.mkf) *
    Assn.list rk (tab (x.cap + 1) x.rkf) * Assn.list t2o (tab x.capo x.t2of) *
    Assn.list wlo (tab x.capo x.wlof) * Assn.list rko (tab (x.capo + 1) x.rkof) *
    Assn.list out ((x.acc ++ surfEmit (fun z => x.mkf z == 0) x.val x.n) ++
      List.replicate (x.r - surfCount (fun z => x.mkf z == 0) x.n) 0)

theorem pcEmitT2_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcEmitT2) :
    Meets w p f ((pcEmitT2Spec w).withCost fun x _ => 80 * x.n + 20) := by
  sep_enter x with hn ht2 hmk hwl ht2o hoff hoffo hrr hout hw1
  wr_set P : ℕ → Bool := fun z => x.mkf z == 0 with hP
  sep_apply (show Assn.list out (x.acc ++ List.replicate x.r 0) = Assn.list out
      ((x.acc ++ surfEmit P x.val 0) ++ List.replicate (x.r - surfCount P 0) 0) by
    simp [surfEmit, surfCount])
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[t2, mk, rk, x.off, t2o, wlo, rko, x.offo,
      x.n, out, x.acc.length + surfCount P z, z, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2], z ≤ x.n, 70 * (x.n - z) + 2,
    [Assn.list t2 (tab x.cap x.t2f), Assn.list mk (tab x.cap x.mkf),
      Assn.list rk (tab (x.cap + 1) x.rkf), Assn.list t2o (tab x.capo x.t2of),
      Assn.list wlo (tab x.capo x.wlof), Assn.list rko (tab (x.capo + 1) x.rkof),
      Assn.list out ((x.acc ++ surfEmit P x.val z) ++ List.replicate (x.r - surfCount P z) 0)]⟩)
    with ⟨v0, u0, a0, r0, c0, b0, d0⟩
  · have hmono := surfCount_mono P (show z + 1 ≤ x.n by wr_omega)
    sep_step
    sep_step
    · have hPz : P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      have h1 : surfCount P (z + 1) = surfCount P z + 1 := by
        rw [surfCount_succ, ite_eq_left hPz]
      have hlen : x.acc.length + surfCount P z <
          (x.acc ++ surfEmit P x.val z ++ List.replicate (x.r - surfCount P z) 0).length := by
        simp only [List.length_append, surfEmit_length, List.length_replicate]
        wr_omega
      have hset := surf_emit_set x.acc P x.val (r := x.r) hPz (by wr_omega)
      have hu1 := ht2 z
      sep_step
      obtain rfl : u = x.t2f z := by rw [hu]; simp
      sep_step
      obtain rfl : a = x.mkf (x.t2f z) := by rw [ha]; simp
      sep_step
      · sep_step
        sep_step
        obtain rfl : r = x.rkf (x.t2f z) := by rw [hr]; simp
        have hval : x.val z = x.off + x.rkf (x.t2f z) := by
          rw [PcT2Idx.val, ite_eq_left hcond_1]
        rw [hval] at hset
        sep_run
        exact hoff _
      · have hc1 := hmk (x.t2f z)
        sep_step
        sep_step
        subst hc
        sep_step
        sep_step
        obtain rfl : b = x.wlof (x.mkf (x.t2f z) - 1) := by rw [hb]; simp
        have hb1 := hwl (x.mkf (x.t2f z) - 1)
        sep_step
        sep_step
        obtain rfl : d = x.t2of (x.wlof (x.mkf (x.t2f z) - 1)) := by rw [hd]; simp
        have hd1 := ht2o (x.wlof (x.mkf (x.t2f z) - 1))
        sep_step
        sep_step
        obtain rfl : r = x.rkof (x.t2of (x.wlof (x.mkf (x.t2f z) - 1))) := by rw [hr]; simp
        have hval : x.val z = x.offo + x.rkof (x.t2of (x.wlof (x.mkf (x.t2f z) - 1))) := by
          rw [PcT2Idx.val, ite_eq_right hcond_1]
        rw [hval] at hset
        sep_run
        exact hoffo _
    · have hPz : ¬ P z = true := by
        rw [hv] at hcond
        simpa [hP] using hcond
      obtain ⟨e1, e2⟩ := surf_emit_skip P x.val hPz
      sep_run
      all_goals rw [e1, e2]
  · sep_run

/-! ## Reading a cell -/

theorem surf_getD_of_drop {W l : List ℕ} {q x : ℕ} (h : W.drop q = x :: l) : W.getD q 0 = x := by
  have : W[q]? = some x := by
    rw [show q = q + 0 from rfl, ← List.getElem?_drop, h]
    rfl
  simp [List.getD_eq_getElem?_getD, this]

theorem surf_drop_add {W l : List ℕ} {p : ℕ} (h : W.drop p = l) (k : ℕ) :
    W.drop (p + k) = l.drop k := by
  rw [← List.drop_drop, h]

theorem surf_cell_cons (c : Cell) (rest : List ℕ) :
    c.encode ++ rest = c.ports.length :: (c.ports ++ (c.verts.length :: (c.verts ++
      (c.edges.length :: (c.edges ++ (c.face :: rest)))))) := by
  simp [Cell.encode, encList]

/-- The positions in the words of a cell: its terminals, vertices and edges, each with its length
first, then its face. -/
theorem surf_cell_read {W rest : List ℕ} {p : ℕ} {c : Cell} (h : W.drop p = c.encode ++ rest) :
    W.getD p 0 = c.ports.length ∧
    W.getD (p + c.ports.length + 1) 0 = c.verts.length ∧
    W.getD (p + c.ports.length + c.verts.length + 2) 0 = c.edges.length ∧
    W.getD (p + c.ports.length + c.verts.length + c.edges.length + 3) 0 = c.face ∧
    (W.drop p).take (c.ports.length + c.verts.length + c.edges.length + 3) =
      encList c.ports ++ encList c.verts ++ encList c.edges ∧
    (W.drop (p + 1)).take c.ports.length = c.ports ∧
    (W.drop (p + c.ports.length + 2)).take c.verts.length = c.verts ∧
    (W.drop (p + c.ports.length + c.verts.length + 3)).take c.edges.length = c.edges ∧
    W.drop (p + c.ports.length + c.verts.length + c.edges.length + 4) = rest ∧
    p + c.ports.length + c.verts.length + c.edges.length + 4 ≤ W.length := by
  rw [surf_cell_cons] at h
  wr_set P := c.ports
  wr_set V := c.verts
  wr_set E := c.edges
  have d1 : W.drop (p + P.length + 1) =
      V.length :: (V ++ (E.length :: (E ++ (c.face :: rest)))) := by
    rw [Nat.add_assoc, surf_drop_add h]
    simp
  have d2 : W.drop (p + P.length + V.length + 2) = E.length :: (E ++ (c.face :: rest)) := by
    rw [show p + P.length + V.length + 2 = p + P.length + 1 + (V.length + 1) by wr_omega,
      surf_drop_add d1]
    simp
  have d3 : W.drop (p + P.length + V.length + E.length + 3) = c.face :: rest := by
    rw [show p + P.length + V.length + E.length + 3 = p + P.length + V.length + 2 + (E.length + 1)
      by wr_omega, surf_drop_add d2]
    simp
  have d4 : W.drop (p + P.length + V.length + E.length + 4) = rest := by
    rw [show p + P.length + V.length + E.length + 4 = p + P.length + V.length + E.length + 3 + 1
      by wr_omega, surf_drop_add d3]
    simp
  refine ⟨surf_getD_of_drop h, surf_getD_of_drop d1, surf_getD_of_drop d2, surf_getD_of_drop d3,
    ?_, ?_, ?_, ?_, d4, ?_⟩
  · rw [h]
    simp only [encList, List.append_assoc, List.cons_append]
    rw [show P.length + V.length + E.length + 3 =
      (P.length + (V.length + (E.length + 1) + 1)) + 1 by wr_omega, List.take_succ_cons,
      List.take_append, List.take_of_length_le (by wr_omega), Nat.add_sub_cancel_left,
      List.take_succ_cons, List.take_append, List.take_of_length_le (by wr_omega),
      Nat.add_sub_cancel_left, List.take_succ_cons, List.take_append, List.take_of_length_le le_rfl,
      Nat.sub_self, List.take_zero, List.append_nil]
  · rw [surf_drop_add h 1]
    simp
  · rw [show p + P.length + 2 = p + P.length + 1 + 1 by wr_omega, surf_drop_add d1 1]
    simp
  · rw [show p + P.length + V.length + 3 = p + P.length + V.length + 2 + 1 by wr_omega,
      surf_drop_add d2 1]
    simp
  · have := congrArg List.length d3
    simp at this
    wr_omega

/-! ## Copying a slice through a table -/

theorem surf_take_map_succ (l : List ℕ) (g : ℕ → ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).map g = (l.take i).map g ++ [g l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

theorem surf_set_acc' (acc X : List ℕ) {r i : ℕ} (hX : X.length = i) (hr : i < r) (v : ℕ) :
    ((acc ++ X) ++ List.replicate (r - i) 0).set (acc.length + i) v =
      (acc ++ (X ++ [v])) ++ List.replicate (r - (i + 1)) 0 := by
  have := surf_set_acc (acc ++ X) (r := r - i) (by wr_omega) v
  rw [List.length_append, hX] at this
  rw [this, List.append_assoc acc, show r - i - 1 = r - (i + 1) by wr_omega]

/-- Write `T[u]` for each of the `n` words `u` from `src` on. -/
wram_def pcMapCopy (src, n, tb, tlen, out, k) {
  for i in 0 .. n {
    u := mem[src + i]
    v := 0
    if u < tlen {
      v := mem[tb + u]
    }
    mem[out + k] := v
    k := k + 1
  }
  return k
}

/-- `pcMapCopy` appends `T.getD u 0` for each of the `n` words `u` of `W` from position `off`. -/
def pcMapCopySpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (W, off, n, T, acc, r) args => ⨆ (base : ℕ) (tb : ℕ) (out : ℕ),
    ⌜args = [base + off, n, tb, T.length, out, acc.length] ∧ off + n ≤ W.length ∧ n ≤ r ∧
      out + acc.length + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list base W * Assn.list tb T * Assn.list out (acc ++ List.replicate r 0)
  post := fun (W, off, n, T, acc, r) args v => ⨆ (base : ℕ) (tb : ℕ) (out : ℕ),
    ⌜args = [base + off, n, tb, T.length, out, acc.length] ∧ v = acc.length + n⌝ *
    Assn.list base W * Assn.list tb T *
    Assn.list out ((acc ++ ((W.drop off).take n).map (T.getD · 0)) ++ List.replicate (r - n) 0)

theorem pcMapCopy_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some pcMapCopy) :
    Meets w p f ((pcMapCopySpec w).withCost fun x _ => 40 * x.2.2.1 + 20) := by
  sep_enter ⟨W, off, n, T, acc, r⟩ with hoff hn hout hw1
  wr_set g : ℕ → ℕ := (T.getD · 0) with hg
  sep_apply (show Assn.list out (acc ++ List.replicate r 0) = Assn.list out
      ((acc ++ ((W.drop off).take 0).map g) ++ List.replicate (r - 0) 0) by simp)
  sep_for (fun i (st : ℕ × ℕ) => ⟨[base + off, n, tb, T.length, out, acc.length + i, i, st.1,
      st.2], i ≤ n, 30 * (n - i) + 2,
    [Assn.list base W, Assn.list tb T,
      Assn.list out ((acc ++ ((W.drop off).take i).map g) ++ List.replicate (r - i) 0)]⟩)
    with ⟨u0, v0⟩
  · have hi : i < (W.drop off).length := by simp; wr_omega
    have hstep := surf_take_map_succ (W.drop off) g hi
    have hgi : (W.drop off)[i] = W[off + i]'(by wr_omega) := by simp
    have hX : (((W.drop off).take i).map g).length = i := by simp; wr_omega
    have hset := surf_set_acc' acc (((W.drop off).take i).map g) hX (r := r) (by wr_omega)
    rw [hgi] at hstep
    sep_run
    all_goals rw [hset, hstep]
    all_goals simp only [List.append_assoc, List.append_cancel_left_eq]
    all_goals rw [hg, ← hu]
    all_goals beta_reduce
    all_goals first
      | (rw [List.getD_eq_getElem _ _ hcond])
      | (rw [List.getD_eq_default _ _ hcond])
  · sep_run

/-! ## The cells of the host -/

theorem surf_take_eraseIdx_succ {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) (i : ℕ) :
    (l.take (j + 1)).eraseIdx i = (l.take j).eraseIdx i ++ if j = i then [] else [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  have hlen : (l.take j).length = j := by simp; wr_omega
  rcases Nat.lt_or_ge i j with h | h
  · rw [List.eraseIdx_append_of_lt_length (by wr_omega), ite_eq_right (by wr_omega)]
  · have e1 : (l.take j).eraseIdx i = l.take j :=
      List.eraseIdx_of_length_le (by rw [hlen]; exact h)
    rw [List.eraseIdx_append_of_length_le (by rw [hlen]; exact h), e1, hlen]
    rcases Nat.lt_or_ge j i with h' | h'
    · rw [ite_eq_right (by wr_omega), List.eraseIdx_of_length_le (by simp; wr_omega)]
    · obtain rfl : i = j := by wr_omega
      simp

/-- A cell of the host with its face moved by `fm`. -/
def surfMoveFace (fm : ℕ → ℕ) (c : Cell) : Cell := ⟨c.ports, c.verts, c.edges, fm c.face⟩

/-- The words of the first `j` cells of the host other than `i₀`, with their faces moved. -/
def surfHostOut (cells : List Cell) (i₀ : ℕ) (fm : ℕ → ℕ) (j : ℕ) : List ℕ :=
  ((cells.take j).eraseIdx i₀).flatMap fun c => (surfMoveFace fm c).encode

theorem surfHostOut_succ (cells : List Cell) (i₀ : ℕ) (fm : ℕ → ℕ) {j : ℕ}
    (hj : j < cells.length) :
    surfHostOut cells i₀ fm (j + 1) = surfHostOut cells i₀ fm j ++
      if j = i₀ then [] else (surfMoveFace fm cells[j]).encode := by
  unfold surfHostOut
  rw [surf_take_eraseIdx_succ cells hj, List.flatMap_append]
  split_ifs <;> simp

theorem surf_drop_cells {W rest : List ℕ} {p0 : ℕ} {cells : List Cell}
    (h : W.drop p0 = cells.flatMap Cell.encode ++ rest) (j : ℕ) :
    W.drop (p0 + ((cells.take j).flatMap Cell.encode).length) =
      (cells.drop j).flatMap Cell.encode ++ rest := by
  have e : cells.flatMap Cell.encode =
      (cells.take j).flatMap Cell.encode ++ (cells.drop j).flatMap Cell.encode := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [← List.drop_drop, h, e, List.append_assoc, List.drop_left]

theorem surf_copy_acc (acc S : List ℕ) {r m : ℕ} (hm : S.length = m) :
    (acc ++ List.replicate r 0).take acc.length ++
      (S ++ (acc ++ List.replicate r 0).drop (acc.length + m)) =
      (acc ++ S) ++ List.replicate (r - m) 0 := by
  rw [List.take_left, List.drop_append, List.drop_replicate, List.append_assoc,
    List.drop_eq_nil_of_le (by wr_omega), Nat.add_sub_cancel_left, List.nil_append]

theorem surf_getElem_eq_of_getD {W : List ℕ} {q v : ℕ} (h : W.getD q 0 = v)
    (hq : q < W.length) : W[q] = v := by
  rw [← h, List.getD_eq_getElem _ _ hq]

theorem surf_copy_acc2 (acc H S : List ℕ) {r m : ℕ} (hm : S.length = m) :
    (acc ++ H ++ List.replicate (r - H.length) 0).take (acc.length + H.length) ++
      (S ++ (acc ++ H ++ List.replicate (r - H.length) 0).drop (acc.length + H.length + m)) =
      (acc ++ H ++ S) ++ List.replicate (r - (H.length + m)) 0 := by
  have := surf_copy_acc (acc ++ H) S hm (r := r - H.length)
  rw [List.length_append] at this
  rw [this, show r - H.length - m = r - (H.length + m) by wr_omega]

theorem surf_set_acc3 (acc H S : List ℕ) {r m : ℕ} (hm : S.length = m) (hr : H.length + m < r)
    (v : ℕ) :
    (acc ++ H ++ S ++ List.replicate (r - (H.length + m)) 0).set (acc.length + H.length + m) v =
      acc ++ (H ++ (S ++ [v])) ++ List.replicate (r - (H.length + (m + 1))) 0 := by
  have := surf_set_acc (acc ++ H ++ S) (r := r - (H.length + m)) (by wr_omega) v
  simp only [List.length_append, hm] at this
  rw [this, show r - (H.length + m) - 1 = r - (H.length + (m + 1)) by wr_omega]
  simp

/-- Copy the `nc` cells from position `p` on, except the cell `i0`, with each face `z` replaced
by `rk[z]` below `fF` and by `n1` from `fF` on. -/
wram_def pcHostCells (copy : ℕ) (src, p, nc, i0, rk, fF, n1, out, k) {
  for j in 0 .. nc {
    a := mem[src + p]
    b := mem[src + p + a + 1]
    c := mem[src + p + a + b + 2]
    len := a + b + c + 3
    if j == i0 {
      p := p + len + 1
    } else {
      r := copy(src, p, out, k, len)
      k := k + len
      fc := mem[src + p + len]
      x := n1
      if fc < fF {
        x := mem[rk + fc]
      }
      mem[out + k] := x
      k := k + 1
      p := p + len + 1
    }
  }
  return k
}

/-- The index of `pcHostCells`: the words `W` with the cells from position `p0` on, the cells, the
cell `i₀` to skip, the ranks with the size of their table, the number `fF` of flags, the face
map `fm`, the number `n1`, the words written, and the free words after them. -/
structure PcHostIdx where
  /-- The words. -/
  W : List ℕ
  /-- The position of the first cell. -/
  p0 : ℕ
  /-- The cells. -/
  cells : List Cell
  /-- The cell to skip. -/
  i₀ : ℕ
  /-- The ranks. -/
  rkf : ℕ → ℕ
  /-- The size of the table of ranks, less one. -/
  cap : ℕ
  /-- The number of flags. -/
  fF : ℕ
  /-- The number of flags of the host off the boundary cycle face. -/
  n1 : ℕ
  /-- The new face of each face. -/
  fm : ℕ → ℕ
  /-- The words written so far. -/
  acc : List ℕ
  /-- The free words after them. -/
  r : ℕ

/-- `pcHostCells` appends the words of the cells other than `i₀`, with their faces moved by
`fm`, where `fm z` is `rk[z]` below `fF` and `n1` from `fF` on. -/
def pcHostCellsSpec (w : ℕ) : Spec PcHostIdx where
  pre := fun x args => ⨆ (src : ℕ) (rk : ℕ) (out : ℕ) (rest : List ℕ),
    ⌜args = [src, x.p0, x.cells.length, x.i₀, rk, x.fF, x.n1, out, x.acc.length] ∧
      x.W.drop x.p0 = x.cells.flatMap Cell.encode ++ rest ∧ x.fF ≤ x.cap ∧
      (∀ z < x.fF, x.rkf z = x.fm z) ∧ (∀ z, x.fF ≤ z → x.fm z = x.n1) ∧ x.n1 < 2 ^ w ∧
      (surfHostOut x.cells x.i₀ x.fm x.cells.length).length ≤ x.r ∧ x.W.length < 2 ^ w ∧
      out + x.acc.length + x.r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src x.W * Assn.list rk (tab (x.cap + 1) x.rkf) *
    Assn.list out (x.acc ++ List.replicate x.r 0)
  post := fun x args v => ⨆ (src : ℕ) (rk : ℕ) (out : ℕ),
    ⌜args = [src, x.p0, x.cells.length, x.i₀, rk, x.fF, x.n1, out, x.acc.length] ∧
      v = x.acc.length + (surfHostOut x.cells x.i₀ x.fm x.cells.length).length⌝ *
    Assn.list src x.W * Assn.list rk (tab (x.cap + 1) x.rkf) *
    Assn.list out ((x.acc ++ surfHostOut x.cells x.i₀ x.fm x.cells.length) ++
      List.replicate (x.r - (surfHostOut x.cells x.i₀ x.fm x.cells.length).length) 0)

set_option maxHeartbeats 1000000 in
theorem pcHostCells_meets {w : ℕ} {p : Program} {f copy : ℕ}
    (hp : p.procs[f]? = some (pcHostCells copy))
    (hcopy : Meets w p copy ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((pcHostCellsSpec w).withCost fun x _ =>
      40 * (x.cells.flatMap Cell.encode).length + 70 * x.cells.length + 20) := by
  sep_enter x with hW hcap hrk hfm hn1 hr hWw hout hw1
  wr_set H := surfHostOut x.cells x.i₀ x.fm with hH
  wr_set E := fun j => ((x.cells.take j).flatMap Cell.encode).length with hE
  have hHmono : ∀ j k, j ≤ k → k ≤ x.cells.length → (H j).length ≤ (H k).length := by
    intro j k hjk hk
    induction k with
    | zero => obtain rfl : j = 0 := by wr_omega
              exact le_rfl
    | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · rw [hH, surfHostOut_succ _ _ _ (by wr_omega), List.length_append, ← hH]
        have := ih (by wr_omega) (by wr_omega)
        wr_omega
      · obtain rfl : j = k + 1 := by wr_omega
        exact le_rfl
  sep_apply (show Assn.list out (x.acc ++ List.replicate x.r 0) = Assn.list out
      ((x.acc ++ H 0) ++ List.replicate (x.r - (H 0).length) 0) by simp [hH, surfHostOut])
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[src, x.p0 + E j, x.cells.length, x.i₀,
      rk, x.fF, x.n1, out, x.acc.length + (H j).length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1,
      st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2], j ≤ x.cells.length,
    40 * ((x.cells.drop j).flatMap Cell.encode).length + 60 * (x.cells.length - j) + 2,
    [Assn.list src x.W, Assn.list rk (tab (x.cap + 1) x.rkf),
      Assn.list out ((x.acc ++ H j) ++ List.replicate (x.r - (H j).length) 0)]⟩)
    with ⟨a0, b0, c0, l0, r0, fc0, x0⟩
  · have hEj : x.W.drop (x.p0 + E j) = (x.cells.drop j).flatMap Cell.encode ++ rest :=
      surf_drop_cells hW j
    rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.append_assoc] at hEj
    obtain ⟨g1, g2, g3, g4, g5, -, -, -, g9, g10⟩ := surf_cell_read hEj
    have hE1 : E (j + 1) = E j + x.cells[j].encode.length := by
      simp only [hE, List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hHs := surfHostOut_succ x.cells x.i₀ x.fm hhi
    rw [← hH] at hHs
    have hHj := hHmono (j + 1) x.cells.length (by wr_omega) le_rfl
    have ga := surf_getElem_eq_of_getD g1 (by wr_omega)
    have gb := surf_getElem_eq_of_getD g2 (by wr_omega)
    have gc := surf_getElem_eq_of_getD g3 (by wr_omega)
    have gd := surf_getElem_eq_of_getD g4 (by wr_omega)
    have henc : x.cells[j].encode.length = x.cells[j].ports.length + x.cells[j].verts.length +
        x.cells[j].edges.length + 4 := by
      simp [Cell.encode, encList]
      wr_omega
    have hdl : ((x.cells.drop j).flatMap Cell.encode).length = x.cells[j].encode.length +
        ((x.cells.drop (j + 1)).flatMap Cell.encode).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
    sep_step
    obtain rfl : a = x.cells[j].ports.length := ha.trans ga
    sep_step
    obtain rfl : b = x.cells[j].verts.length := hb.trans gb
    sep_step
    obtain rfl : c = x.cells[j].edges.length := hc.trans gc
    sep_step
    sep_step
    · have hH1 : H (j + 1) = H j := by rw [hHs, ite_eq_left hcond, List.append_nil]
      subst hlen
      sep_run
      all_goals first | wr_omega | rw [hH1]
    · have hH1 : H (j + 1) = H j ++ (encList x.cells[j].ports ++ encList x.cells[j].verts ++
          encList x.cells[j].edges ++ [x.fm x.cells[j].face]) := by
        rw [hHs, ite_eq_right hcond]
        simp [surfMoveFace, Cell.encode]
      have hH1l := congrArg List.length hH1
      simp only [List.length_append, encList, List.length_cons, List.length_nil] at hH1l
      subst hlen
      sep_step from (x.W, x.acc ++ H j ++ List.replicate (x.r - (H j).length) 0, x.p0 + E j,
        x.acc.length + (H j).length, x.cells[j].ports.length + x.cells[j].verts.length +
          x.cells[j].edges.length + 3)
      rw [surf_copy_acc2 x.acc (H j) (List.take (x.cells[j].ports.length + x.cells[j].verts.length +
        x.cells[j].edges.length + 3) (List.drop (x.p0 + E j) x.W)) (by simp; wr_omega), g5]
      sep_step
      sep_step
      obtain rfl : fc = x.cells[j].face := hfc.trans gd
      subst hk
      have hset := surf_set_acc3 x.acc (H j) (encList x.cells[j].ports ++
        encList x.cells[j].verts ++ encList x.cells[j].edges) (m := x.cells[j].ports.length +
        x.cells[j].verts.length + x.cells[j].edges.length + 3) (r := x.r) (by simp [encList]; wr_omega)
        (by wr_omega) (x.fm x.cells[j].face)
      rw [← hH1, show (H j).length + (x.cells[j].ports.length + x.cells[j].verts.length +
        x.cells[j].edges.length + 3 + 1) = (H (j + 1)).length by wr_omega] at hset
      have hlen2 : x.acc.length + (H j).length + (x.cells[j].ports.length +
          x.cells[j].verts.length + x.cells[j].edges.length + 3) < (x.acc ++ H j ++
          (encList x.cells[j].ports ++ encList x.cells[j].verts ++ encList x.cells[j].edges) ++
          List.replicate (x.r - ((H j).length + (x.cells[j].ports.length +
            x.cells[j].verts.length + x.cells[j].edges.length + 3))) 0).length := by
        simp only [List.length_append, List.length_replicate, encList, List.length_cons]
        wr_omega
      sep_step
      sep_step
      · have hv : x.rkf x.cells[j].face = x.fm x.cells[j].face := hrk _ ‹_›
        sep_run
        all_goals first
          | wr_omega
          | (rw [‹x_1 = _›]; simp only [surf_getElem_tab]; rw [hv]; exact hset)
      · have hv : x.n1 = x.fm x.cells[j].face := (hfm _ (by wr_omega)).symm
        sep_run
        all_goals first
          | wr_omega
          | (rw [hv]; exact hset)
  · sep_run
  · simp only [List.drop_zero]
    wr_omega

/-! ## The cells of the child -/

/-- Copy a list written with its length first, each word `u` replaced by `T[u]`. -/
wram_def pcEncMap (mapcopy : ℕ) (src, tb, tlen, out, k) {
  n := mem[src]
  mem[out + k] := n
  r := mapcopy(src + 1, n, tb, tlen, out, k + 1)
  return k + 1 + n
}

/-- `pcEncMap` appends a list written with its length first (`encList`), each word `u` replaced by
`T.getD u 0`. -/
def pcEncMapSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (W, off, T, acc, r) args => ⨆ (base : ℕ) (tb : ℕ) (out : ℕ),
    ⌜args = [base + off, tb, T.length, out, acc.length] ∧ off + 1 + W.getD off 0 ≤ W.length ∧
      W.getD off 0 + 1 ≤ r ∧ base + W.length < 2 ^ w ∧ out + acc.length + r < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list base W * Assn.list tb T * Assn.list out (acc ++ List.replicate r 0)
  post := fun (W, off, T, acc, r) args v => ⨆ (base : ℕ) (tb : ℕ) (out : ℕ),
    ⌜args = [base + off, tb, T.length, out, acc.length] ∧ v = acc.length + 1 + W.getD off 0⌝ *
    Assn.list base W * Assn.list tb T *
    Assn.list out ((acc ++ encList (((W.drop (off + 1)).take (W.getD off 0)).map (T.getD · 0))) ++
      List.replicate (r - (W.getD off 0 + 1)) 0)

theorem pcEncMap_meets {w : ℕ} {p : Program} {f mapcopy : ℕ}
    (hp : p.procs[f]? = some (pcEncMap mapcopy))
    (hmc : Meets w p mapcopy ((pcMapCopySpec w).withCost fun x _ => 40 * x.2.2.1 + 20)) :
    Meets w p f ((pcEncMapSpec w).withCost fun x _ => 40 * x.1.getD x.2.1 0 + 60) := by
  sep_enter ⟨W, off, T, acc, r⟩ with hlen hr hbw hout hw1
  have hW0 : W[off]'(by wr_omega) = W.getD off 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step
  simp only [hW0]
  sep_step
  sep_step from (W, off + 1, W.getD off 0, T, acc ++ [W.getD off 0], r - 1)
  sep_run
  all_goals first
    | wr_omega
    | exact surf_set_acc acc (by wr_omega) _
    | (simp only [encList, List.append_assoc, List.cons_append, List.nil_append, Nat.sub_sub]
       rw [Nat.add_comm 1]
       congr 2
       simp only [List.length_map, List.length_take, List.length_drop]
       wr_omega)

/-- A cell of the child moved into `G` along `vE` and `eE` (`Rendition.relabel`), with its face
moved by `cm`. -/
def surfChildCell (vE eE : List ℕ) (cm : ℕ → ℕ) (c : Cell) : Cell :=
  ⟨c.ports.map (vE.getD · 0), c.verts.map (vE.getD · 0), c.edges.map (eE.getD · 0), cm c.face⟩

/-- The words of the first `j` cells of the child, moved into `G`. -/
def surfChildOut (cells : List Cell) (vE eE : List ℕ) (cm : ℕ → ℕ) (j : ℕ) : List ℕ :=
  (cells.take j).flatMap fun c => (surfChildCell vE eE cm c).encode

theorem surfChildOut_succ (cells : List Cell) (vE eE : List ℕ) (cm : ℕ → ℕ) {j : ℕ}
    (hj : j < cells.length) :
    surfChildOut cells vE eE cm (j + 1) = surfChildOut cells vE eE cm j ++
      (surfChildCell vE eE cm cells[j]).encode := by
  unfold surfChildOut
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.flatMap_append]
  simp

/-- Copy the `nc` cells of the child from position `p` on, moved into `G`, with each face `z`
replaced by `n1 + rk[z]` below `fF` and by `n1 + n2` from `fF` on. -/
wram_def pcChildCells (encmap : ℕ) (src, p, nc, vt, vlen, et, elen, rk, fF, n1, n2, out, k) {
  for j in 0 .. nc {
    a := mem[src + p]
    b := mem[src + p + a + 1]
    c := mem[src + p + a + b + 2]
    k := encmap(src + p, vt, vlen, out, k)
    k := encmap(src + p + a + 1, vt, vlen, out, k)
    k := encmap(src + p + a + b + 2, et, elen, out, k)
    fc := mem[src + p + a + b + c + 3]
    x := n2
    if fc < fF {
      x := mem[rk + fc]
    }
    mem[out + k] := n1 + x
    k := k + 1
    p := p + a + b + c + 4
  }
  return k
}

/-- The index of `pcChildCells`: the words `W` with the cells from position `p0` on, the cells,
the images `vE` and `eE` of vertices and edges, the ranks with the size of their table, the
number `fF` of flags, the numbers `n1` and `n2`, the face map `cm`, the words written, and the
free words after them. -/
structure PcChildIdx where
  /-- The words. -/
  W : List ℕ
  /-- The position of the first cell. -/
  p0 : ℕ
  /-- The cells. -/
  cells : List Cell
  /-- The vertex of `G` of each vertex. -/
  vE : List ℕ
  /-- The edge of `G` of each edge. -/
  eE : List ℕ
  /-- The ranks. -/
  rkf : ℕ → ℕ
  /-- The size of the table of ranks, less one. -/
  cap : ℕ
  /-- The number of flags. -/
  fF : ℕ
  /-- The number of flags of the host off the boundary cycle face. -/
  n1 : ℕ
  /-- The number of flags of the child off the boundary cycle face. -/
  n2 : ℕ
  /-- The new face of each face. -/
  cm : ℕ → ℕ
  /-- The words written so far. -/
  acc : List ℕ
  /-- The free words after them. -/
  r : ℕ

/-- `pcChildCells` appends the words of the cells moved into `G`, with their faces moved by `cm`,
where `cm z` is `n1 + rk[z]` below `fF` and `n1 + n2` from `fF` on. -/
def pcChildCellsSpec (w : ℕ) : Spec PcChildIdx where
  pre := fun x args => ⨆ (src : ℕ) (vt : ℕ) (et : ℕ) (rk : ℕ) (out : ℕ) (rest : List ℕ),
    ⌜args = [src, x.p0, x.cells.length, vt, x.vE.length, et, x.eE.length, rk, x.fF, x.n1, x.n2,
        out, x.acc.length] ∧
      x.W.drop x.p0 = x.cells.flatMap Cell.encode ++ rest ∧ x.fF ≤ x.cap ∧
      (∀ z < x.fF, x.n1 + x.rkf z = x.cm z) ∧ (∀ z, x.fF ≤ z → x.cm z = x.n1 + x.n2) ∧
      (∀ z, x.cm z < 2 ^ w) ∧
      (surfChildOut x.cells x.vE x.eE x.cm x.cells.length).length ≤ x.r ∧
      src + x.W.length < 2 ^ w ∧ out + x.acc.length + x.r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src x.W * Assn.list vt x.vE * Assn.list et x.eE *
    Assn.list rk (tab (x.cap + 1) x.rkf) * Assn.list out (x.acc ++ List.replicate x.r 0)
  post := fun x args v => ⨆ (src : ℕ) (vt : ℕ) (et : ℕ) (rk : ℕ) (out : ℕ),
    ⌜args = [src, x.p0, x.cells.length, vt, x.vE.length, et, x.eE.length, rk, x.fF, x.n1, x.n2,
        out, x.acc.length] ∧
      v = x.acc.length + (surfChildOut x.cells x.vE x.eE x.cm x.cells.length).length⌝ *
    Assn.list src x.W * Assn.list vt x.vE * Assn.list et x.eE *
    Assn.list rk (tab (x.cap + 1) x.rkf) *
    Assn.list out ((x.acc ++ surfChildOut x.cells x.vE x.eE x.cm x.cells.length) ++
      List.replicate (x.r - (surfChildOut x.cells x.vE x.eE x.cm x.cells.length).length) 0)

set_option maxHeartbeats 2000000 in
theorem pcChildCells_meets {w : ℕ} {p : Program} {f encmap : ℕ}
    (hp : p.procs[f]? = some (pcChildCells encmap))
    (hem : Meets w p encmap ((pcEncMapSpec w).withCost fun x _ => 40 * x.1.getD x.2.1 0 + 60)) :
    Meets w p f ((pcChildCellsSpec w).withCost fun x _ =>
      40 * (x.cells.flatMap Cell.encode).length + 300 * x.cells.length + 20) := by
  sep_enter x with hW hcap hrk hfm hcmw hr hWw hout hw1
  wr_set C := surfChildOut x.cells x.vE x.eE x.cm with hC
  wr_set E := fun j => ((x.cells.take j).flatMap Cell.encode).length with hE
  have hCmono : ∀ j k, j ≤ k → k ≤ x.cells.length → (C j).length ≤ (C k).length := by
    intro j k hjk hk
    induction k with
    | zero => obtain rfl : j = 0 := by wr_omega
              exact le_rfl
    | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · rw [hC, surfChildOut_succ _ _ _ _ (by wr_omega), List.length_append, ← hC]
        have := ih (by wr_omega) (by wr_omega)
        wr_omega
      · obtain rfl : j = k + 1 := by wr_omega
        exact le_rfl
  sep_apply (show Assn.list out (x.acc ++ List.replicate x.r 0) = Assn.list out
      ((x.acc ++ C 0) ++ List.replicate (x.r - (C 0).length) 0) by simp [hC, surfChildOut])
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[src, x.p0 + E j, x.cells.length, vt,
      x.vE.length, et, x.eE.length, rk, x.fF, x.n1, x.n2, out, x.acc.length + (C j).length, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2], j ≤ x.cells.length,
    40 * ((x.cells.drop j).flatMap Cell.encode).length + 290 * (x.cells.length - j) + 2,
    [Assn.list src x.W, Assn.list vt x.vE, Assn.list et x.eE,
      Assn.list rk (tab (x.cap + 1) x.rkf),
      Assn.list out ((x.acc ++ C j) ++ List.replicate (x.r - (C j).length) 0)]⟩)
    with ⟨a0, b0, c0, fc0, x0⟩
  · have hEj : x.W.drop (x.p0 + E j) = (x.cells.drop j).flatMap Cell.encode ++ rest :=
      surf_drop_cells hW j
    rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.append_assoc] at hEj
    obtain ⟨g1, g2, g3, g4, -, g6, g7, g8, g9, g10⟩ := surf_cell_read hEj
    have hE1 : E (j + 1) = E j + x.cells[j].encode.length := by
      simp only [hE, List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hCs := surfChildOut_succ x.cells x.vE x.eE x.cm hhi
    rw [← hC] at hCs
    have hCj := hCmono (j + 1) x.cells.length (by wr_omega) le_rfl
    have hCl := congrArg List.length hCs
    simp only [surfChildCell, Cell.encode, encList, List.length_append, List.length_cons,
      List.length_map, List.length_nil] at hCl
    have ga := surf_getElem_eq_of_getD g1 (by wr_omega)
    have gb := surf_getElem_eq_of_getD g2 (by wr_omega)
    have gc := surf_getElem_eq_of_getD g3 (by wr_omega)
    have gd := surf_getElem_eq_of_getD g4 (by wr_omega)
    have henc : x.cells[j].encode.length = x.cells[j].ports.length + x.cells[j].verts.length +
        x.cells[j].edges.length + 4 := by
      simp [Cell.encode, encList]
      wr_omega
    have hdl : ((x.cells.drop j).flatMap Cell.encode).length = x.cells[j].encode.length +
        ((x.cells.drop (j + 1)).flatMap Cell.encode).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
    have hR : 0 < x.r - (C j).length - (x.cells[j].ports.length + 1) -
        (x.cells[j].verts.length + 1) - (x.cells[j].edges.length + 1) := by wr_omega
    sep_step
    obtain rfl : a = x.cells[j].ports.length := ha.trans ga
    sep_step
    obtain rfl : b = x.cells[j].verts.length := hb.trans gb
    sep_step
    obtain rfl : c = x.cells[j].edges.length := hc.trans gc
    sep_step from (x.W, x.p0 + E j, x.vE, x.acc ++ C j, x.r - (C j).length)
    obtain rfl : src = base := by wr_omega
    subst hk
    simp only [g1, g6]
    sep_step from (x.W, x.p0 + E j + x.cells[j].ports.length + 1, x.vE, x.acc ++ C j ++
      encList (x.cells[j].ports.map (x.vE.getD · 0)),
      x.r - (C j).length - (x.cells[j].ports.length + 1))
    obtain rfl : src = base := by wr_omega
    subst hk
    simp only [g2, show x.p0 + E j + x.cells[j].ports.length + 1 + 1 =
      x.p0 + E j + x.cells[j].ports.length + 2 by wr_omega, g7]
    sep_step from (x.W, x.p0 + E j + x.cells[j].ports.length + x.cells[j].verts.length + 2, x.eE,
      x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
        encList (x.cells[j].verts.map (x.vE.getD · 0)),
      x.r - (C j).length - (x.cells[j].ports.length + 1) - (x.cells[j].verts.length + 1))
    obtain rfl : src = base := by wr_omega
    subst hk
    simp only [g3, show x.p0 + E j + x.cells[j].ports.length + x.cells[j].verts.length + 2 + 1 =
      x.p0 + E j + x.cells[j].ports.length + x.cells[j].verts.length + 3 by wr_omega, g8]
    have hk3 : (x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
        encList (x.cells[j].verts.map (x.vE.getD · 0))).length + 1 + x.cells[j].edges.length =
        (x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
        encList (x.cells[j].verts.map (x.vE.getD · 0)) ++
        encList (x.cells[j].edges.map (x.eE.getD · 0))).length := by
      simp [encList]
      wr_omega
    simp only [hk3]
    have hset : ∀ v, v = x.cm x.cells[j].face →
        (x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
          encList (x.cells[j].verts.map (x.vE.getD · 0)) ++
          encList (x.cells[j].edges.map (x.eE.getD · 0)) ++
          List.replicate (x.r - (C j).length - (x.cells[j].ports.length + 1) -
            (x.cells[j].verts.length + 1) - (x.cells[j].edges.length + 1)) 0).set
          (x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
            encList (x.cells[j].verts.map (x.vE.getD · 0)) ++
            encList (x.cells[j].edges.map (x.eE.getD · 0))).length v =
        x.acc ++ C (j + 1) ++ List.replicate (x.r - (C (j + 1)).length) 0 := by
      rintro v rfl
      rw [surf_set_acc _ hR, show x.r - (C j).length - (x.cells[j].ports.length + 1) -
        (x.cells[j].verts.length + 1) - (x.cells[j].edges.length + 1) - 1 =
        x.r - (C (j + 1)).length by wr_omega]
      congr 1
      rw [hCs]
      simp only [surfChildCell, Cell.encode, List.append_assoc]
    have hkf : (x.acc ++ C j ++ encList (x.cells[j].ports.map (x.vE.getD · 0)) ++
        encList (x.cells[j].verts.map (x.vE.getD · 0)) ++
        encList (x.cells[j].edges.map (x.eE.getD · 0))).length + 1 =
        x.acc.length + (C (j + 1)).length := by
      simp only [List.length_append, encList, List.length_cons, List.length_map]
      wr_omega
    sep_step
    obtain rfl : fc = x.cells[j].face := hfc.trans gd
    sep_step
    sep_step
    · sep_step
      sep_run
      · rw [hx_1, surf_getElem_tab, hrk _ hcond]
        exact hcmw _
      · rw [hx_1, surf_getElem_tab, hrk _ hcond]
        exact hset _ rfl
    · sep_step
      sep_run
      · rw [← hfm _ hcond]
        exact hcmw _
      · exact hset _ (hfm _ hcond).symm
    all_goals (try simp only [List.length_append, encList, List.length_cons, List.length_map])
    all_goals wr_omega
  · sep_run
  · simp only [List.drop_zero]
    wr_omega

end MinorDecomp
