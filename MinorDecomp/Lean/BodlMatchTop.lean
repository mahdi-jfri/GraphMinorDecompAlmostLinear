module

public import MinorDecomp.Lean.BodlMatchMark
public import MinorDecomp.Lean.BodlMatchGreedy
public import MinorDecomp.Lean.SparsifierWram
public import MinorDecomp.Lean.BodlLiftLoad
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.8 as a program

* `mosOut` writes the set `I` (`mosI`): the free vertices of degree at most `4k` with no mark.
* `mosStar` is the second case: it builds `G★` (`gsBuild`), its incidence arrays, its
  `4k²`-sparsifier `G★★` (Lemma 3.7), the incidence arrays of `G★★`, runs the marking pass
  (`mkPass`) and writes `I` (`mosOut`).
* `mos` builds the incidence arrays of `G`, a maximal matching (`mmGreedy`), and runs `mosStar`
  when the matching has fewer than `n / (64 k³)` vertices.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Writing `I` -/

/-- The vertices of `I` below `v`. -/
def mosIP (G : Graph) (vl : List ℕ) (k : ℕ) (mk : List ℕ) (v : ℕ) : List ℕ :=
  (List.range v).filter fun w => gsLow G vl k w ∧ mk.getD w 0 = 0

lemma mosIP_succ (G : Graph) (vl : List ℕ) (k : ℕ) (mk : List ℕ) (v : ℕ) :
    mosIP G vl k mk (v + 1) = mosIP G vl k mk v ++
      if gsLow G vl k v ∧ mk.getD v 0 = 0 then [v] else [] := by
  simp only [mosIP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 <;> simp_all

lemma length_mosIP_le (G : Graph) (vl : List ℕ) (k : ℕ) (mk : List ℕ) (v : ℕ) :
    (mosIP G vl k mk v).length ≤ v :=
  (List.length_filter_le _ _).trans (List.length_range).le

/-- The argument of `mosOut`. -/
structure MosOutArg where
  G : Graph
  vl : List ℕ
  k : ℕ
  marks : List ℕ
  nb : ℕ

/-- Write the vertices `v` that are free (`mt[v] = 0`), have degree at most `4k`, and have no
mark. -/
wram_def mosOut (o, mt, mk, n, k, out) {
  c := 0
  for v in 0 .. n {
    if mem[mt + v] == 0 {
      if mem[o + v + 1] - mem[o + v] < 4 * k + 1 {
        if mem[mk + v] == 0 {
          mem[out + c] := v
          c := c + 1
        }
      }
    }
  }
  return c
}

/-- The spec of `mosOut`. -/
def mosOutSpec (w : ℕ) : Spec MosOutArg where
  pre := fun x args => ⨆ (o : ℕ) (mt : ℕ) (mk : ℕ) (out : ℕ),
    ⌜args = [o, mt, mk, x.G.n, x.k, out] ∧ x.marks.length = x.G.n ∧ 4 * x.k + 4 < 2 ^ w⌝ *
    Assn.adj o x.nb x.G.n (incNbrList x.G) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list mk x.marks * Assn.list out (List.replicate x.G.n 0)
  post := fun x args r => ⨆ (o : ℕ) (mt : ℕ) (mk : ℕ) (out : ℕ),
    ⌜args = [o, mt, mk, x.G.n, x.k, out] ∧ r = (mosI x.G x.vl x.k x.marks).length⌝ *
    Assn.adj o x.nb x.G.n (incNbrList x.G) * Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list mk x.marks * Assn.list out (mosI x.G x.vl x.k x.marks ++
        List.replicate (x.G.n - (mosI x.G x.vl x.k x.marks).length) 0)

set_option maxHeartbeats 4000000 in
theorem mosOut_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some mosOut) :
    Meets w p f ((mosOutSpec w).withCost fun x _ => 70 * x.G.n + 30) := by
  sep_enter x with hmk hkw
  sep_apply (adj_eq o x.nb x.G.n (incNbrList x.G)).symm
  have hlo := length_offsets x.G.n (incNbrList x.G)
  have hml := length_mmIdx x.G.n x.vl
  sep_apply (show Assn.list out (List.replicate x.G.n 0) =
    Assn.list out (mosIP x.G x.vl x.k x.marks 0 ++
      List.replicate (x.G.n - (mosIP x.G x.vl x.k x.marks 0).length) 0) by simp [mosIP])
  sep_step
  sep_for fun v => ⟨[o, mt, mk, x.G.n, x.k, out, (mosIP x.G x.vl x.k x.marks v).length, v],
    v ≤ x.G.n, 50 * (x.G.n - v) + 5,
    [Assn.list o (offsets x.G.n (incNbrList x.G)), Assn.list x.nb (targets x.G.n (incNbrList x.G)),
      Assn.list mt (mmIdx x.G.n x.vl), Assn.list mk x.marks,
      Assn.list out (mosIP x.G x.vl x.k x.marks v ++
        List.replicate (x.G.n - (mosIP x.G x.vl x.k x.marks v).length) 0)]⟩
  · have hle := length_mosIP_le x.G x.vl x.k x.marks v
    have hmtv : (mmIdx x.G.n x.vl)[v]'(by wr_omega) = if v ∈ x.vl then x.vl.idxOf v + 1 else 0 :=
      mmIdx_getElem _
    have hO0 : (offsets x.G.n (incNbrList x.G))[v]'(by wr_omega) = start (incNbrList x.G) v := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets x.G.n (incNbrList x.G))[v + 1]'(by wr_omega) =
        start (incNbrList x.G) v + (incNbrList x.G v).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    rw [mosIP_succ]
    sep_step
    · have hv : v ∉ x.vl := by
        intro h; rw [hmtv, ite_eq_left h] at hcond; wr_omega
      sep_step
      · rw [hO0, hO1, Nat.add_sub_cancel_left] at hcond_1
        sep_step
        · have hc : gsLow x.G x.vl x.k v ∧ x.marks.getD v 0 = 0 :=
            ⟨⟨hv, by wr_omega⟩, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_2⟩
          rw [ite_eq_left hc, List.length_append, List.length_singleton,
            show x.G.n - ((mosIP x.G x.vl x.k x.marks v).length + 1) =
              x.G.n - (mosIP x.G x.vl x.k x.marks v).length - 1 by wr_omega]
          sep_step
          sep_step
          rw [gs_wf_write _ _ rfl (by wr_omega)]
        · have hc : ¬ (gsLow x.G x.vl x.k v ∧ x.marks.getD v 0 = 0) := fun h => hcond_2 (by
            rw [← List.getD_eq_getElem _ 0]; exact h.2)
          rw [ite_eq_right hc, List.append_nil]
          sep_run
      · rw [hO0, hO1, Nat.add_sub_cancel_left] at hcond_1
        have hc : ¬ (gsLow x.G x.vl x.k v ∧ x.marks.getD v 0 = 0) := fun h => by
          have := h.1.2; wr_omega
        rw [ite_eq_right hc, List.append_nil]
        sep_run
    · have hv : v ∈ x.vl := by
        by_contra h; rw [hmtv, ite_eq_right h] at hcond; exact hcond rfl
      have hc : ¬ (gsLow x.G x.vl x.k v ∧ x.marks.getD v 0 = 0) := fun h => h.1.1 hv
      rw [ite_eq_right hc, List.append_nil]
      sep_run
  · rw [show mosIP x.G x.vl x.k x.marks x.G.n = mosI x.G x.vl x.k x.marks from rfl]
    sep_apply adj_eq o x.nb x.G.n (incNbrList x.G)
    sep_run
  all_goals first | wr_omega | (simp [mosIP]) | skip

/-! ## The second case -/

instance Affine.msBlock {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

instance Affine.msAdj {o b n : ℕ} {T : ℕ → List ℕ} : Affine (Assn.adj o b n T) :=
  ⟨by unfold Assn.adj; exact (Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)⟩

lemma length_gsTriP_le {G : Graph} (vl : List ℕ) (k : ℕ) (v : ℕ) :
    (gsTriP G vl k v).length ≤ 4 * k * start (incNbrList G) v := by
  induction v with
  | zero => simp [gsTriP]
  | succ v ih =>
    rw [gsTriP_succ, List.length_append, length_gsTriW, start_succ, Nat.mul_add]
    split_ifs with h
    · have := Nat.mul_le_mul_right (incNbrList G v).length h.2
      wr_omega
    · wr_omega

/-- At most `8 k |E(G)|` triples, since each vertex of a triple has degree at most `4k`. -/
lemma length_gsTri_le {G : Graph} (hG : G.IsValid) (vl : List ℕ) (k : ℕ) :
    (gsTri G vl k).length ≤ 8 * k * G.m := by
  have h := length_gsTriP_le (G := G) vl k G.n
  rw [gsTriP_n, start_incNbrList_eq hG] at h
  calc (gsTri G vl k).length ≤ 4 * k * (G.m + G.m) := h
    _ = 8 * k * G.m := by ring

lemma niSparsifierTank_mono {n m n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    niSparsifierTank n m ≤ niSparsifierTank n' m' := by
  unfold niSparsifierTank; wr_omega

/-- The room of the tank of `mosStar`: two incidence arrays, the sparsifier, and two lists. -/
def mosY (n m k : ℕ) : ℕ :=
  2 * (n + 1 + 4 * (8 * k * m + m)) + niSparsifierTank n (8 * k * m + m) + n + n

/-- The work area of `mosStar`: the output, `G★`, the free vertices of the triples, the tank. -/
def mosZ (n m k : ℕ) : ℕ :=
  n + (8 * k * m + 8 * k * m + (m + m) + 2) + 8 * k * m + mosY n m k

lemma ms_split2 (Z a b : ℕ) :
    Assn.list Z (List.replicate (a + b) 0) =
      Assn.list Z (List.replicate a 0) * Assn.list (Z + a) (List.replicate b 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

lemma ms_split4 (Z a b c d : ℕ) :
    Assn.list Z (List.replicate (a + b + c + d) 0) =
      Assn.list Z (List.replicate a 0) * Assn.list (Z + a) (List.replicate b 0) *
        Assn.list (Z + a + b) (List.replicate c 0) *
        Assn.list (Z + a + b + c) (List.replicate d 0) := by
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate,
    ← Nat.add_assoc, mul_assoc]

/-- The argument of `mosStar` and `mos`. -/
structure MosArg where
  G : Graph
  vl : List ℕ
  k : ℕ

/-- The second case of Lemma 5.8: `G★`, its `4k²`-sparsifier `G★★`, the marks, and `I`. -/
wram_def mosStar (gsb inc spar mark outp : ℕ) (ge, o, nb, mt, c, k, Z) {
  n := mem[ge]
  m := mem[ge + 1]
  l := 8 * k * m
  gh := Z + n
  wf := gh + 2 + (l + l + (m + m))
  T := gsb(ge, o, nb, mt, c, k, gh, wf)
  q := wf + l
  mm := mem[gh + 1]
  t := inc(gh, q)
  s := spar(gh, 4 * k * k, t)
  u := inc(t, s)
  z := mark(s, s + c + 1, q, q + c + 1, q + c + 1 + (mm + mm), u, u + c, wf, T, k, c)
  r := outp(o, mt, u + c, n, k, Z)
  return r
}

/-- The spec of `mosStar`. The rest of the work area is left as garbage. -/
def mosStarSpec (w : ℕ) : Spec MosArg where
  pre := fun x args => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (mt : ℕ) (Z : ℕ),
    ⌜args = [ge, o, nb, mt, x.vl.length, x.k, Z] ∧ x.G.IsValid ∧
      (∀ e ∈ x.G.edges, e.1 ∈ x.vl ∨ e.2 ∈ x.vl) ∧ x.vl.length ≤ x.G.n ∧
      Z + mosZ x.G.n x.G.m x.k < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ 8 * x.k + 4 * x.k * x.k + 9 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) *
      Assn.list mt (mmIdx x.G.n x.vl) * Assn.list Z (List.replicate (mosZ x.G.n x.G.m x.k) 0)
  post := fun x args r => ⨆ (ge : ℕ) (o : ℕ) (nb : ℕ) (mt : ℕ) (Z : ℕ) (Gss : Graph),
    ⌜args = [ge, o, nb, mt, x.vl.length, x.k, Z] ∧ Gss.IsSimple ∧
      (gsGraph x.G x.vl x.k).IsSparsifier (4 * x.k * x.k) Gss ∧
      Gss.m ≤ 4 * x.k * x.k * x.vl.length ∧
      r = (mosI x.G x.vl x.k (mosMarks x.G Gss x.vl x.k)).length⌝ *
    Assn.list ge x.G.encode * Assn.adj o nb x.G.n (incNbrList x.G) *
      Assn.list mt (mmIdx x.G.n x.vl) *
      Assn.list Z (mosI x.G x.vl x.k (mosMarks x.G Gss x.vl x.k) ++
        List.replicate (x.G.n - (mosI x.G x.vl x.k (mosMarks x.G Gss x.vl x.k)).length) 0) *
      Assn.gc

/-- The cost of `mosStar`. -/
def mosStarCost (G : Graph) (vl : List ℕ) (k : ℕ) : ℕ :=
  gsBuildCost G vl k + 2 * incBuildCost vl.length (gsGraph G vl k).m +
    niSparsifierCost vl.length (gsGraph G vl k).m + 300 * (gsGraph G vl k).m +
    190 * vl.length + 70 * G.n + mosY G.n G.m k + 300

set_option maxHeartbeats 8000000 in
theorem mosStar_meets {w : ℕ} {p : Program} {f gsb inc spar mark outp : ℕ}
    (hp : p.procs[f]? = some (mosStar gsb inc spar mark outp))
    (hgsb : Meets w p gsb ((gsBuildSpec w).withCost fun x _ => gsBuildCost x.G x.vl x.k))
    (hinc : Meets w p inc ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hspar : Meets w p spar ((niSparsifierSpec w).withCost fun x _ =>
      niSparsifierCost x.1.n x.1.m))
    (hmark : Meets w p mark ((mkPassSpec w).withCost fun x _ => mkPassCost x.Ns x.Inc x.K))
    (hout : Meets w p outp ((mosOutSpec w).withCost fun x _ => 70 * x.G.n + 30)) :
    Meets w p f ((mosStarSpec w).withCost fun x _ => mosStarCost x.G x.vl x.k) := by
  sep_enter x with hG hcov hvn hZw hgew hkw
  have hT := length_gsTri_le hG x.vl x.k
  have hO := length_gsOldP_le x.G x.vl x.G.m
  rw [gsOldP_m] at hO
  have hGsv := gsGraph_valid (k := x.k) hcov
  have hGsn : (gsGraph x.G x.vl x.k).n = x.vl.length := rfl
  have hGsm : (gsGraph x.G x.vl x.k).m = (gsTri x.G x.vl x.k).length + (gsOld x.G x.vl).length := by
    simp [gsGraph, Graph.m]
  have hNi := niSparsifierTank_mono (n := (gsGraph x.G x.vl x.k).n)
    (m := (gsGraph x.G x.vl x.k).m) (n' := x.G.n) (m' := 8 * x.k * x.G.m + x.G.m)
    (by rw [hGsn]; exact hvn) (by wr_omega)
  have hNT0 : 6 ≤ niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) := by
    unfold niSparsifierTank; wr_omega
  unfold mosZ at hZw ⊢
  unfold mosY at hZw ⊢
  sep_apply ms_split4 Z x.G.n (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) + 2)
    (8 * x.k * x.G.m) (2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) +
      niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n)
  sep_apply list_encode_two ge x.G
  sep_step
  subst n
  sep_step
  subst m
  sep_apply (list_encode_two ge x.G).symm
  sep_step
  sep_step
  sep_step
  subst l gh wf
  sep_step from (⟨x.G, x.vl, x.k, 8 * x.k * x.G.m,
    8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)⟩ : GsBuildArg)
  all_goals try wr_omega
  sep_step
  subst q
  sep_apply gs_encode_list x.G x.vl x.k (Z + x.G.n) (List.replicate
    (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) - 2 * (gsTri x.G x.vl x.k).length -
      2 * (gsOld x.G x.vl).length) 0)
  sep_step
  subst mm
  refine MinorDecomp.SE.tl_tank_at 1 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (show Assn.tank (Z + x.G.n + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) + 2) + 8 * x.k * x.G.m) (2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) =
      Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m) ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)))) by
    congr 1 <;> wr_omega)
  sep_apply (gs_encode_list x.G x.vl x.k (Z + x.G.n) (List.replicate
    (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) - 2 * (gsTri x.G x.vl x.k).length - 2 * (gsOld x.G x.vl).length) 0)).symm
  sep_apply Assn.list_append (Z + x.G.n) (gsGraph x.G x.vl x.k).encode
  sep_step from (((gsGraph x.G x.vl x.k), (2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m))) : Graph × ℕ)
  all_goals try wr_omega
  subst t
  sep_apply (show Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m))) ((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m))) =
      Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m))
        (niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + ((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m)) by
    congr 1 <;> wr_omega)
  sep_step from (((gsGraph x.G x.vl x.k), 4 * x.k * x.k, (2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) : Graph × ℕ × ℕ)
  all_goals try wr_omega
  subst s
  simp only [niSparsifierAssn]
  sep_norm
  have hGssS := h
  have hGssP := h_1
  have hGssm := h_2
  -- expose edge bound in terms of `x.vl.length`
  have hGssm_vl : G'.m ≤ 4 * x.k * x.k * x.vl.length := hGssm
  have hGssm' := h_3
  clear h h_1 h_2 h_3
  have hGssn : G'.n = (gsGraph x.G x.vl x.k).n := hGssP.1.1
  have hGssv : G'.IsValid := hGssS.1
  sep_apply (show Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) ((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) =
      Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + (((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)))) by
    congr 1; wr_omega)
  sep_step from ((G', ((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) : Graph × ℕ)
  all_goals try wr_omega
  subst u
  sep_apply (show Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) (((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) =
      Assn.tank (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) (x.vl.length + (x.G.n + ((((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) - x.vl.length - x.G.n))) by
    congr 1 <;> wr_omega)
  sep_apply Assn.tank_take (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) x.vl.length (x.G.n + ((((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) - x.vl.length - x.G.n))
  sep_apply Assn.tank_take (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + x.vl.length) x.G.n ((((2 * (x.G.n + 1 + 4 * (8 * x.k * x.G.m + x.G.m)) + niSparsifierTank x.G.n (8 * x.k * x.G.m + x.G.m) + x.G.n + x.G.n) - ((gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) - niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) - (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) - x.vl.length - x.G.n)
  sep_apply incAssn_eq (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m) (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1) (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m)) (gsGraph x.G x.vl x.k)
  sep_apply incAssn_eq (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m) (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + G'.n + 1) (Z + x.G.n + 2 + (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m)) + 8 * x.k * x.G.m + (gsGraph x.G x.vl x.k).n + 1 + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + ((gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m) + niSparsifierTank (gsGraph x.G x.vl x.k).n (gsGraph x.G x.vl x.k).m + G'.n + 1 + (G'.m + G'.m)) G'
  have hGsm' : (gsGraph x.G x.vl x.k).m = (List.map Prod.fst (gsTri x.G x.vl x.k) ++ gsOld x.G x.vl).length := rfl
  have hIF : incNbrList (gsGraph x.G x.vl x.k) = mkIncF (incidences (gsGraph x.G x.vl x.k)) := rfl
  have hIE : incEidList (gsGraph x.G x.vl x.k) = mkIncE (incidences (gsGraph x.G x.vl x.k)) := rfl
  rw [hGssn, hGsn, hIF, hIE]
  rw [hGsn] at hNi
  have hWl : ((gsTri x.G x.vl x.k).map Prod.snd ++
      List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0).length = 8 * x.k * x.G.m := by
    simp only [List.length_append, List.length_map, List.length_replicate]; wr_omega
  have hWg : ∀ j < (gsTri x.G x.vl x.k).length, ((gsTri x.G x.vl x.k).map Prod.snd ++
      List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0).getD j 0 =
      ((gsTri x.G x.vl x.k).map Prod.snd).getD j 0 := fun j hj => by
    rw [List.getD_append _ _ _ _ (by simpa using hj)]
  have hNs' : ∀ u < x.vl.length, ∀ v ∈ incNbrList G' u, v < x.vl.length := fun u _ v hv => by
    have := incNbrList_lt hGssv hv; wr_omega
  have hInc' : ∀ u < x.vl.length, ∀ vj ∈ incidences (gsGraph x.G x.vl x.k) u, vj.1 < x.vl.length :=
    fun u _ vj hvj => by
      have := incNbrList_lt hGsv (List.mem_map_of_mem (f := Prod.fst) hvj); wr_omega
  have hW' : ∀ j < (gsTri x.G x.vl x.k).length, j < ((gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0).length ∧ ((gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0).getD j 0 < x.G.n :=
    fun j hj => by
      refine ⟨by wr_omega, ?_⟩
      rw [hWg j hj, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      exact (mem_gsTri (List.getElem_mem _)).1
  sep_step from (⟨incNbrList G', incidences (gsGraph x.G x.vl x.k), x.vl.length, (gsTri x.G x.vl x.k).length, x.k,
    (gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0,
    x.G.n⟩ : MkPassArg)
  all_goals try wr_omega
  all_goals try exact hNs'
  all_goals try exact hInc'
  all_goals try exact hW'
  have hmk := (length_mkRun (incNbrList G') (incidences (gsGraph x.G x.vl x.k)) (gsTri x.G x.vl x.k).length x.k
    ((gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0) x.vl.length x.G.n x.vl.length).2
  sep_step from (⟨x.G, x.vl, x.k, (mkRun (incNbrList G') (incidences (gsGraph x.G x.vl x.k)) (gsTri x.G x.vl x.k).length x.k ((gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0) x.vl.length x.G.n x.vl.length).2, nb⟩ : MosOutArg)
  all_goals try wr_omega
  have hmm : (mkRun (incNbrList G') (incidences (gsGraph x.G x.vl x.k)) (gsTri x.G x.vl x.k).length x.k ((gsTri x.G x.vl x.k).map Prod.snd ++ List.replicate (8 * x.k * x.G.m - (gsTri x.G x.vl x.k).length) 0) x.vl.length x.G.n x.vl.length).2 = mosMarks x.G G' x.vl x.k := by
    unfold mosMarks; rw [mkRun_congr hWg]
  have hS1 : start (incNbrList G') x.vl.length = G'.m + G'.m := by
    have := start_incNbrList_eq hGssv; rwa [hGssn, hGsn] at this
  have hS2 : start (mkIncF (incidences (gsGraph x.G x.vl x.k))) x.vl.length = (gsGraph x.G x.vl x.k).m + (gsGraph x.G x.vl x.k).m := by
    have := start_incNbrList_eq hGsv; rw [hGsn] at this; exact this
  rw [hmm]
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals try (simp only [mosStarCost, mosY, mkPassCost, incBuildCost, hS1, hS2]; push_cast; wr_omega)

/-! ## Lemma 5.8 -/

/-- The two outcomes of Lemma 5.8, for the set `I` that `mos` writes: `I` is empty and the
matching is large, or `I` is a large independent set of `I_k`-simplicial vertices of degree at
most `4k`. -/
def MosCase (G : Graph) (k : ℕ) (I : List ℕ) : Prop :=
  (I = [] ∧ G.n ≤ 64 * k ^ 3 * (mmVerts (mmRun G.edges)).length) ∨
  (0 < I.length ∧ I.Nodup ∧ G.IsIndepSet I.toFinset ∧
    (∀ w ∈ I, G.IsIkSimplicial k w ∧ (G.nbrFinset w).card ≤ 4 * k) ∧ G.n ≤ 4 * I.length)

/-- The work area of `mos`: the incidence arrays of `G`, the two lists of the matching, and the
work area of `mosStar`. -/
def mosWork (n m k : ℕ) : ℕ := (n + 1 + (m + m) + (m + m)) + n + n + mosZ n m k

/-- Lemma 5.8: the incidence arrays of `G`, a maximal matching, and the second case when the
matching has fewer than `n / (64 k³)` vertices. It returns the size of `I` in the second case,
and `n + 1` plus the number of matched vertices in the first case. -/
wram_def mos (inc mm star : ℕ) (ge, k, W) {
  n := mem[ge]
  m := mem[ge + 1]
  t := inc(ge, W)
  c := mm(ge + 2, m, t, t + n)
  r := n + 1 + c
  if 64 * k * k * k * c < n {
    r := star(ge, W, W + n + 1, t, c, k, t + n + n)
  }
  return r
}

/-- The spec of `mos`. The matching `mmRun G.edges` is written as its list of ends (two cells
for each edge) after the incidence arrays, and `I` after it. -/
def mosSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, k) args => ⨆ (ge : ℕ) (W : ℕ),
    ⌜args = [ge, k, W] ∧ G.IsSimple ∧ 1 ≤ k ∧ G.m ≤ k * G.n ∧
      W + mosWork G.n G.m k < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ 8 * k + 4 * k * k + 9 < 2 ^ w ∧
      64 * k * k * k * (G.n + 1) < 2 ^ w⌝ *
    Assn.list ge G.encode * Assn.list W (List.replicate (mosWork G.n G.m k) 0)
  post := fun (G, k) args r => ⨆ (ge : ℕ) (W : ℕ) (I : List ℕ),
    ⌜args = [ge, k, W] ∧
      r = (if I = [] then G.n + 1 + (mmVerts (mmRun G.edges)).length else I.length) ∧
      G.IsMatching (mmRun G.edges).toFinset ∧ MosCase G k I⌝ *
    Assn.list ge G.encode * incAssn W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G *
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (mmIdx G.n (mmVerts (mmRun G.edges))) *
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n)
        (mmVerts (mmRun G.edges) ++ List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0) *
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n)
        (I ++ List.replicate (G.n - I.length) 0) * Assn.gc

/-- The cost of `mos`. -/
def mosCost (G : Graph) (k : ℕ) : ℕ :=
  incBuildCost G.n G.m + 110 * G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
    mosStarCost G (mmVerts (mmRun G.edges)) k + 100

set_option maxHeartbeats 8000000 in
theorem mos_meets {w : ℕ} {p : Program} {f inc mm star : ℕ}
    (hp : p.procs[f]? = some (mos inc mm star))
    (hinc : Meets w p inc ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hmm : Meets w p mm ((mmGreedySpec w).withCost fun G _ => 110 * G.m + 30))
    (hstar : Meets w p star ((mosStarSpec w).withCost fun x _ => mosStarCost x.G x.vl x.k)) :
    Meets w p f ((mosSpec w).withCost fun x _ => mosCost x.1 x.2) := by
  sep_enter ⟨G, k⟩ with hG hk hm hWw hgew hkw h64
  have hE : ∀ e ∈ G.edges, e.1 ≠ e.2 := hG.2.1
  obtain ⟨hMG, hnd, hcov⟩ := mmRun_spec hE
  have hM : G.IsMatching (mmRun G.edges).toFinset :=
    isMatching_of_mmVerts hMG (fun e he => hE e (hMG e he)) hnd
  have hvlt := mmVerts_lt hG.1 hMG
  have hvn := length_le_of_nodup hnd hvlt
  have hkk : 1 ≤ k * k * (G.n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk1 : 1 ≤ k * (G.n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb1 : 64 * k ≤ 64 * k * k * k * (G.n + 1) := by
    calc 64 * k = 64 * k * 1 := by ring
      _ ≤ 64 * k * (k * k * (G.n + 1)) := Nat.mul_le_mul_left _ hkk
      _ = _ := by ring
  have hb2 : 64 * k * k ≤ 64 * k * k * k * (G.n + 1) := by
    calc 64 * k * k = 64 * k * k * 1 := by ring
      _ ≤ 64 * k * k * (k * (G.n + 1)) := Nat.mul_le_mul_left _ hk1
      _ = _ := by ring
  have hb3 : 64 * k * k * k * (mmVerts (mmRun G.edges)).length ≤ 64 * k * k * k * (G.n + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hb4 : 64 * k * k * k ≤ 64 * k * k * k * (G.n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hb5 : 2 * (G.n + 1) ≤ 64 * k * k * k * (G.n + 1) := by
    have hkkk : 1 ≤ k * k * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact Nat.mul_le_mul_right _ (by
      have : 64 * k * k * k = 64 * (k * k * k) := by ring
      wr_omega)
  unfold mosWork at hWw ⊢
  sep_apply ms_split4 W (G.n + 1 + (G.m + G.m) + (G.m + G.m)) G.n G.n (mosZ G.n G.m k)
  refine MinorDecomp.SE.tl_tank_at 1 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_apply (show Assn.tank W (G.n + 1 + (G.m + G.m) + (G.m + G.m)) =
    Assn.tank W (G.n + 1 + (G.m + G.m) + (G.m + G.m) + 0) from rfl)
  sep_apply list_encode_two ge G
  sep_step
  sep_step
  sep_apply (list_encode_two ge G).symm
  sep_step from ((G, 0) : Graph × ℕ)
  all_goals try wr_omega
  sep_apply tl_tank_zero (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
  subst t
  sep_apply list_encode_two ge G
  sep_apply (show Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (List.replicate G.n 0) =
    Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m)) (List.replicate G.n 0) by
      rw [show W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) =
        W + G.n + 1 + (G.m + G.m) + (G.m + G.m) by wr_omega])
  sep_apply (show Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n)
      (List.replicate G.n 0) =
    Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n) (List.replicate G.n 0) by
      rw [show W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) =
        W + G.n + 1 + (G.m + G.m) + (G.m + G.m) by wr_omega])
  sep_step from G
  all_goals try wr_omega
  subst c
  sep_step
  sep_step
  · sep_apply (list_encode_two ge G).symm
    sep_apply incAssn_eq W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G
    sep_apply (show Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n)
        (List.replicate (mosZ G.n G.m k) 0) =
      Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n)
        (List.replicate (mosZ G.n G.m k) 0) by
      rw [show W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) =
        W + G.n + 1 + (G.m + G.m) + (G.m + G.m) by wr_omega])
    sep_step from (⟨G, mmVerts (mmRun G.edges), k⟩ : MosArg)
    all_goals try wr_omega
    all_goals try exact hG.1
    all_goals try exact hcov
    have hsmall : 64 * k ^ 3 * (mmVerts (mmRun G.edges)).length < G.n := by
      have : 64 * k ^ 3 * (mmVerts (mmRun G.edges)).length = 64 * k * k * k * (mmVerts (mmRun G.edges)).length := by ring
      wr_omega
    have h4 : 4 * k * k = 4 * k ^ 2 := by ring
    rw [h4] at h_1 h_2
    obtain ⟨hI1, hI2, hI3, hI4⟩ := mos_simplicial hG hk hm hnd hvlt hcov hsmall h_1 h.1 h_2
    have hcase : MosCase G k (mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k)) :=
      Or.inr ⟨by wr_omega, hI1, hI2, hI3, hI4⟩
    have hIne : mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k) ≠ [] :=
      List.ne_nil_of_length_pos (by wr_omega)
    sep_apply (show Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n)
        (mmVerts (mmRun G.edges) ++ List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0) =
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n) (mmVerts (mmRun G.edges) ++ List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0) by
      rw [show W + G.n + 1 + (G.m + G.m) + (G.m + G.m) = W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) by wr_omega])
    sep_apply (show Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n + G.n)
        (mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k) ++ List.replicate
          (G.n - (mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k)).length) 0) =
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n)
        (mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k) ++ List.replicate
          (G.n - (mosI G (mmVerts (mmRun G.edges)) k (mosMarks G Gss (mmVerts (mmRun G.edges)) k)).length) 0) by
      rw [show W + G.n + 1 + (G.m + G.m) + (G.m + G.m) = W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) by wr_omega])
    sep_apply (incAssn_eq W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G).symm
    sep_apply (show Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m)) (mmIdx G.n (mmVerts (mmRun G.edges))) =
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (mmIdx G.n (mmVerts (mmRun G.edges))) by
      rw [show W + G.n + 1 + (G.m + G.m) + (G.m + G.m) = W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) by wr_omega])
    sep_run
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals try (simp only [mosCost]; push_cast; wr_omega)
    all_goals try (rw [if_neg hIne])
    done
  · have hcase : MosCase G k [] := Or.inl ⟨rfl, by
      have : 64 * k ^ 3 * (mmVerts (mmRun G.edges)).length = 64 * k * k * k * (mmVerts (mmRun G.edges)).length := by ring
      wr_omega⟩
    sep_apply (list_encode_two ge G).symm
    sep_apply (show Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n) (List.replicate (mosZ G.n G.m k) 0) =
        Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n) ([] ++ List.replicate (G.n - ([] : List ℕ).length) 0) *
        Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n + G.n + G.n) (List.replicate (mosZ G.n G.m k - G.n) 0) by
      rw [List.nil_append, List.length_nil, Nat.sub_zero, ← ms_split2,
        show G.n + (mosZ G.n G.m k - G.n) = mosZ G.n G.m k by unfold mosZ; wr_omega])
    sep_apply (show Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m) + G.n)
        (mmVerts (mmRun G.edges) ++ List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0) =
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) + G.n) (mmVerts (mmRun G.edges) ++ List.replicate (G.n - (mmVerts (mmRun G.edges)).length) 0) by
      rw [show W + G.n + 1 + (G.m + G.m) + (G.m + G.m) = W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) by wr_omega])
    sep_apply (show Assn.list (W + G.n + 1 + (G.m + G.m) + (G.m + G.m)) (mmIdx G.n (mmVerts (mmRun G.edges))) =
      Assn.list (W + (G.n + 1 + (G.m + G.m) + (G.m + G.m))) (mmIdx G.n (mmVerts (mmRun G.edges))) by
      rw [show W + G.n + 1 + (G.m + G.m) + (G.m + G.m) = W + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) by wr_omega])
    sep_run
    sep_exists ge, W, ([] : List ℕ)
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals try (simp only [mosCost]; push_cast; wr_omega)
    done
  all_goals first | wr_omega | exact hG.1

end MinorDecomp
