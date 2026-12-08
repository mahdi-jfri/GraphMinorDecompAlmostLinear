module

public import MinorDecomp.Lean.SmallLeanLoop
public import MinorDecomp.Lean.UnbrLeanSolveEdge
public import MinorDecomp.Lean.UnbrLeanSolveRoot
public import MinorDecomp.Lean.UnbrLeanSolveAdj
import MinorDecomp.Wram.FastArithHook

/-!
# One graph through Lemma 15.13, written out as lists

Main Lemma 4.9 runs Lemma 15.13 on small graphs: on `G` itself when `G` is small, and otherwise
on the graph of each leaf of the star of Lemma 15.12. `mlRun` does one such run. The graph `H` is
given by its words `H.encode`. The procedure

* lays out the work arrays of `slLean` in one area of zeros at `W`,
* builds two copies of the incidence lists of `H` (`Wram.incBuild`); the first serves as the
  adjacency lists, which is right since `H` is simple (`isAdjList_incNbrList`),
* runs `slLean`, which gives a `k`-lean tree decomposition `D` of `H`,
* writes the bags of `D`, mapped by `φ`, at `ob` (`mlBagsOut`), the tree edges of `D`, moved by
  `o`, at `oe` (`mlEdgesOut`), and finds a node whose bag holds the marked set `A`
  (`mlRootOf`),
* writes the number of nodes, the two lengths and the node to `rv`, and clears the work area.

The written decomposition is `TreeDecomp.sorted D H.n`, which is lean
(`TreeDecomp.sorted_isLean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Making a tank from free cells -/

/-- Repack the heap atom list `Hs` into `Hs'` in O(1) via an explicit product equality,
avoiding quadratic `sep_apply` atom-matching searches. -/
private theorem SE.ml_repack {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs Hs' : List Assn} (heq : Hs.prod = Hs'.prod)
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l c Hs' s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢; rwa [heq]

/-- Turn the clear cells `list a (replicate n 0)`, the atom at place `i`, into a tank, paying `n`
credits. (The atom is given by its place, since a search through many atoms is slow.) -/
theorem SE.ml_tank_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} (i a n : ℕ) (hi : Hs[i]? = some (Assn.list a (List.replicate n 0)))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs.set i (Assn.tank a n)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  unfold SE at h ⊢
  have h1 : Hs = Hs.take i ++ Assn.list a (List.replicate n 0) :: Hs.drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h2 : Hs.set i (Assn.tank a n) = Hs.take i ++ Assn.tank a n :: Hs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs.set i (Assn.tank a n)).prod) := by
    funext ρ
    rw [h2]
    conv_lhs => rw [h1]
    rw [List.prod_append, List.prod_cons, List.prod_append, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-- A tank can be dropped to clear cells, giving up its credits. -/
lemma ml_tank_le_free_gc (a n : ℕ) :
    Assn.tank a n ≤ Assn.list a (List.replicate n 0) * Assn.gc := by
  rw [Assn.tank, Assn.free]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg n))

/-- The incidence lists of a valid graph as one list of cells. -/
lemma ml_incAssn_join (o : ℕ) {G : Graph} (hG : G.IsValid) :
    incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G =
      Assn.list o (offsets G.n (incNbrList G) ++ targets G.n (incNbrList G) ++
        targets G.n (incEidList G)) := by
  rw [incAssn_eq_lists, Assn.list_append, Assn.list_append, List.length_append, length_offsets,
    length_targets_incNbrList hG, Nat.add_assoc o G.n 1, Nat.add_assoc o (G.n + 1)]

lemma ml_length_inc {G : Graph} (hG : G.IsValid) :
    (offsets G.n (incNbrList G) ++ targets G.n (incNbrList G) ++
      targets G.n (incEidList G)).length = G.n + 1 + (G.m + G.m) + (G.m + G.m) := by
  rw [List.length_append, List.length_append, length_offsets, length_targets_incNbrList hG,
    length_targets_incEidList hG]

/-- A list of four cells. -/
lemma ml_list_four {l : List ℕ} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-! ## The work area -/

/-- The size of one copy of the incidence lists. -/
def mlI (n m : ℕ) : ℕ := n + 1 + (m + m) + (m + m)

/-- The size of the work area of `mlRun`, in the order of its arrays. (A sum to the left, since
`omega` is slow on long sums to the right.) -/
def mlZ (n m P s k : ℕ) : ℕ :=
  P * n + P * P + n + n + s + n + s + n + n + n + 2 * k + n + n + n + n + n + 2 + n + n + n +
    P + P + P + P * n + P * P + mlI n m + mlI n m + slMinSpace n m P

lemma mlZ_eq (n m P s k : ℕ) : mlZ n m P s k =
    P * n + (P * P + (n + (n + (s + (n + (s + (n + (n + (n + (2 * k + (n + (n + (n + (n +
    (n + (2 + (n + (n + (n + (P + (P + (P + (P * n + (P * P + (mlI n m + (mlI n m +
    slMinSpace n m P)))))))))))))))))))))))))) := by
  unfold mlZ; ring

/-- Split a zero-initialized `Assn.list` at `b = a + n1`. -/
private lemma ml_rep_split {a n1 n2 b : ℕ} (hb : b = a + n1) :
    Assn.list a (List.replicate (n1 + n2) 0) =
      Assn.list a (List.replicate n1 0) * Assn.list b (List.replicate n2 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate, hb]

/-- The 11 middle work arrays (`xm .. mB`) in exact memory & `slLeanSpec` order. -/
private def mlMid11 (xm st dP nm obP vl l1 l2 dg mA mB n s k : ℕ) : Assn :=
  Assn.list xm (wsMarks n ∅) * (Assn.list st (wsMarks n ∅) *
  (Assn.list dP (List.replicate s 0) * (Assn.list nm (wsMarks n ∅) *
  (Assn.list obP (List.replicate s 0) * (Assn.list vl (List.replicate n 0) *
  (Assn.list l1 (List.replicate n 0) * (Assn.list l2 (List.replicate n 0) *
  (Assn.list dg (List.replicate (2 * k) 0) * (Assn.list mA (wsMarks n ∅) *
   Assn.list mB (wsMarks n ∅))))))))))

/-- Contiguous prefix block `W .. mB` (13 arrays = `W, dm, mlMid11`), matching memory layout. -/
private def mlBlk1 (W dm xm st dP nm obP vl l1 l2 dg mA mB n P s k : ℕ) : Assn :=
  Assn.list W (List.replicate (P * n) 0) * (Assn.list dm (List.replicate (P * P) 0) *
  mlMid11 xm st dP nm obP vl l1 l2 dg mA mB n s k)

/-- The 7 untouched middle arrays (`xm, st, nm, mA, mB, mR, mS`) after `slLean`. -/
private def mlMidIdle (xm st nm mA mB mR mS n : ℕ) : Assn :=
  Assn.list xm (wsMarks n ∅) * (Assn.list st (wsMarks n ∅) * (Assn.list nm (wsMarks n ∅) *
  (Assn.list mA (wsMarks n ∅) * (Assn.list mB (wsMarks n ∅) * (Assn.list mR (wsMarks n ∅) *
   Assn.list mS (wsMarks n ∅))))))

/-- Small 13-atom split of `mlMid11 * mV * mR * mS * aRest` into the 7 cleared arrays + `mlMidIdle`. -/
private lemma ml_mid_to_idle (axm ast adP anm aobP avl al1 al2 adg amA amB amV amR amS aRest : Assn) :
    axm * (ast * (adP * (anm * (aobP * (avl * (al1 * (al2 * (adg * (amA * (amB * (amV * (amR * (amS * aRest))))))))))))) =
      adP * (aobP * (avl * (al1 * (al2 * (adg * (amV *
      (axm * (ast * (anm * (amA * (amB * (amR * (amS * aRest))))))))))))) := by
  ac_rfl

/-- Contiguous suffix block `wa .. M` (8 arrays, untouched outside `slLean`). -/
private def mlTail8 (wa out m2 kp od ps B M n P : ℕ) : Assn :=
  Assn.list wa (List.replicate n 0) * (Assn.list out (List.replicate n 0) *
  (Assn.list m2 (wsMarks n ∅) * (Assn.list kp (List.replicate P 0) *
  (Assn.list od (List.replicate P 0) * (Assn.list ps (List.replicate P 0) *
  (Assn.list B (List.replicate (P * n) 0) * Assn.list M (List.replicate (P * P) 0)))))))

/-- Contiguous block `mR .. M` (11 arrays = `mR, mS, res, mlTail8`), matching memory layout. -/
private def mlBlk2 (mR mS res wa out m2 kp od ps B M n P : ℕ) : Assn :=
  Assn.list mR (wsMarks n ∅) * (Assn.list mS (wsMarks n ∅) *
  (Assn.list res (List.replicate 2 0) * mlTail8 wa out m2 kp od ps B M n P))

/-- The 5 caller arrays (`ph, am, ob, oe, rv`), packed during `slLean` and `fill`. -/
private def mlCallerOut (ph am ob oe rv : ℕ) (φ : List ℕ) (n : ℕ) (A : Finset ℕ) (Lb Le : ℕ)
    (r0 r1 r2 r3 : ℕ) : Assn :=
  Assn.list ph φ * (Assn.list am (wsMarks n A) * (Assn.list ob (List.replicate Lb 0) *
  (Assn.list oe (List.replicate Le 0) * Assn.list rv [r0, r1, r2, r3])))

/-- Opaque wrapper hiding untouched atoms during `bo`/`eo`/`ro`/`fl` so `Hs` stays ≤ 13 atoms. -/
@[irreducible] private def mlHold (A : Assn) : Assn := A

private lemma mlHold_eq (A : Assn) : mlHold A = A := by unfold mlHold; rfl

/-- Small permutation moving `ia`, `ic`, `h`, `ge` into `slLeanSpec.pre` order (~2 ms kernel). -/
private lemma ml_order_sll_pre (aW adm aMid amV amR amS ares aTail8 aAdj aEid aInc ah age aOut : Assn) :
    (aW * (adm * aMid)) * ((amR * (amS * (ares * aTail8))) * (ah * (aOut * (aAdj * (aEid * (age * (aInc * amV))))))) =
      aW * (adm * (aAdj * (aMid * (amV * (amR * (amS * (aInc * (ah * (ares * (age * (aTail8 * (aEid * aOut)))))))))))) := by
  ac_rfl

/-- Small permutation folding post-`slLean` untouched blocks (~2 ms kernel). -/
private lemma ml_order_sll_post (aW aW2 adm adm2 aAdj aMid amV amR amS aInc ah ares age aTail8 aEid aOut : Assn) :
    aEid * (aOut * (aW * (aW2 * (adm * (adm2 * (aAdj * (aMid * (amV * (amR * (amS * (aInc * (ah * (ares * (age * aTail8)))))))))))))) =
      aW * (adm * (aOut * (aMid * (amV * (amR * (amS * (ares * (aAdj * (aEid * (aInc * (aW2 * (adm2 * (ah * (age * aTail8)))))))))))))) := by
  ac_rfl

/-- Unpack `mlCallerOut` around `W` and `dm` for `bo`/`eo`/`ro`/4 stores (~1 ms kernel). -/
private lemma ml_out_unpack (aW adm aph aam aob aoe arv a7 aIdle aRest : Assn) :
    aW * (adm * ((aph * (aam * (aob * (aoe * arv)))) * (a7 * (aIdle * aRest)))) =
      aW * (aph * (aob * (adm * (aoe * (aam * (arv * (a7 * (aIdle * aRest)))))))) := by
  ac_rfl

/-- Repack after `bo`/`eo`/`ro`/4 stores for the 12 `fill` calls (~1 ms kernel). -/
private lemma ml_out_to_fill (aW aph aob adm aoe aam arv a7 ares aia aic aIdle aW2 adm2 ah age aTail8 : Assn) :
    arv * (a7 * (aIdle * (ares * (aia * (aic * (aW2 * (adm2 * (ah * (age * (aTail8 * (aph * (aob * (adm * (aoe * (aW * aam))))))))))))))) =
      aW * (adm * (a7 * (ares * (aia * (aic * (aIdle * (aW2 * (adm2 * (ah * (aTail8 * (age * (aph * (aam * (aob * (aoe * arv))))))))))))))) := by
  ac_rfl

/-- Repack after the 12 `fill` calls into `ml_mid_to_idle` shape (~1 ms kernel). -/
private lemma ml_fill_to_mid (aW adm a7 ares aia aic aIdle aW2 adm2 ah aTail8 aCaller : Assn) :
    aIdle * (aW2 * (adm2 * (ah * (aTail8 * (aCaller * (aW * (adm * (a7 * (ares * (aia * aic)))))))))) =
      ah * ((aW * aW2) * ((adm * adm2) * (a7 * (aIdle * (ares * (aia * (aic * (aTail8 * aCaller)))))))) := by
  ac_rfl

/-- Small 12-atom reassembly back to `mlZ_split_blocks` order (~1 ms kernel). -/
private lemma ml_order_rejoin (aW adm aMid amV amR amS ares aTail8 aia aic ah aRest : Assn) :
    ah * (aW * (adm * (aMid * (amV * (amR * (amS * (ares * (aia * (aic * (aTail8 * aRest)))))))))) =
      (aW * (adm * aMid)) * (amV * ((amR * (amS * (ares * aTail8))) * (aia * (aic * ah)))) * aRest := by
  ac_rfl

private lemma ml_init_fold (aW age aph aam aob aoe arv : Assn) :
    aW * (age * (aph * (aam * (aob * (aoe * arv))))) =
      aW * (age * mlHold (aph * (aam * (aob * (aoe * arv))))) := by
  rw [mlHold_eq]

/-- The running pointer chain reaches `W + mlZ n m P s k` (linear `Nat.add_assoc` chain). -/
private lemma mlZ_chain_end {W n m P s k dm xm st dP nm obP vl l1 l2 dg mA mB mV mR mS
    res wa out m2 kp od ps B M ia I ic h : ℕ}
    (hdm : dm = W + P * n) (hxm : xm = dm + P * P) (hst : st = xm + n) (hdP : dP = st + n)
    (hnm : nm = dP + s) (hobP : obP = nm + n) (hvl : vl = obP + s) (hl1 : l1 = vl + n)
    (hl2 : l2 = l1 + n) (hdg : dg = l2 + n) (hmA : mA = dg + 2 * k) (hmB : mB = mA + n)
    (hmV : mV = mB + n) (hmR : mR = mV + n) (hmS : mS = mR + n) (hres : res = mS + n)
    (hwa : wa = res + 2) (hout : out = wa + n) (hm2 : m2 = out + n) (hkp : kp = m2 + n)
    (hod : od = kp + P) (hps : ps = od + P) (hB : B = ps + P) (hM : M = B + P * n)
    (hia : ia = M + P * P) (hI : I = n + 1 + (m + m) + (m + m))
    (hic : ic = ia + I) (hh : h = ic + I) :
    h + slMinSpace n m P = W + mlZ n m P s k := by
  have ha : ∀ a b c : ℕ, (a + b) + c = a + (b + c) := Nat.add_assoc
  subst_vars; unfold mlZ mlI
  repeat rw [← Nat.add_assoc]

/-- Split `Assn.list W (List.replicate (mlZ n m P s k) 0)` into 6 contiguous blocks with ZERO `ac_rfl`! -/
private lemma mlZ_split_blocks {W n m P s k dm xm st dP nm obP vl l1 l2 dg mA mB mV mR mS
    res wa out m2 kp od ps B M ia I ic h : ℕ}
    (hdm : dm = W + P * n) (hxm : xm = dm + P * P) (hst : st = xm + n) (hdP : dP = st + n)
    (hnm : nm = dP + s) (hobP : obP = nm + n) (hvl : vl = obP + s) (hl1 : l1 = vl + n)
    (hl2 : l2 = l1 + n) (hdg : dg = l2 + n) (hmA : mA = dg + 2 * k) (hmB : mB = mA + n)
    (hmV : mV = mB + n) (hmR : mR = mV + n) (hmS : mS = mR + n) (hres : res = mS + n)
    (hwa : wa = res + 2) (hout : out = wa + n) (hm2 : m2 = out + n) (hkp : kp = m2 + n)
    (hod : od = kp + P) (hps : ps = od + P) (hB : B = ps + P) (hM : M = B + P * n)
    (hia : ia = M + P * P) (hI : I = n + 1 + (m + m) + (m + m))
    (hic : ic = ia + I) (hh : h = ic + I) :
    Assn.list W (List.replicate (mlZ n m P s k) 0) =
      mlBlk1 W dm xm st dP nm obP vl l1 l2 dg mA mB n P s k *
      (Assn.list mV (List.replicate n 0) *
      (mlBlk2 mR mS res wa out m2 kp od ps B M n P *
      (Assn.list ia (List.replicate I 0) *
      (Assn.list ic (List.replicate I 0) *
       Assn.list h (List.replicate (slMinSpace n m P) 0))))) := by
  have hI' : mlI n m = I := hI.symm
  rw [mlZ_eq, hI',
    ml_rep_split hdm, ml_rep_split hxm, ml_rep_split hst, ml_rep_split hdP,
    ml_rep_split hnm, ml_rep_split hobP, ml_rep_split hvl, ml_rep_split hl1,
    ml_rep_split hl2, ml_rep_split hdg, ml_rep_split hmA, ml_rep_split hmB,
    ml_rep_split hmV, ml_rep_split hmR, ml_rep_split hmS, ml_rep_split hres,
    ml_rep_split hwa, ml_rep_split hout, ml_rep_split hm2, ml_rep_split hkp,
    ml_rep_split hod, ml_rep_split hps, ml_rep_split hB, ml_rep_split hM,
    ml_rep_split hia, ml_rep_split hic, ml_rep_split hh]
  unfold mlBlk1 mlMid11 mlBlk2 mlTail8
  rw [wsMarks_empty]
  simp only [mul_assoc]

/-! ## The program -/

/-- One graph through Lemma 15.13, written out as lists (see the header). -/
wram_def mlRun (ibd fl sll bo eo ro : ℕ) (ge, n, m, s, k, P, W, ph, am, ob, oe, o, rv) {
  bm := W
  dm := bm + P * n
  xm := dm + P * P
  st := xm + n
  dP := st + n
  nm := dP + s
  obP := nm + n
  vl := obP + s
  l1 := vl + n
  l2 := l1 + n
  dg := l2 + n
  mA := dg + 2 * k
  mB := mA + n
  mV := mB + n
  mR := mV + n
  mS := mR + n
  res := mS + n
  wa := res + 2
  out := wa + n
  m2 := out + n
  kp := m2 + n
  od := kp + P
  ps := od + P
  B := ps + P
  M := B + P * n
  ia := M + P * P
  I := n + 1 + (m + m) + (m + m)
  ic := ia + I
  h := ic + I
  z := ibd(ge, ia)
  z := ibd(ge, ic)
  z := fl(mV, n, 1)
  nb := ia + n + 1
  ib := ic + n + 1
  ie := ib + (m + m)
  K := sll(bm, dm, n, m, s, k, ia, nb, xm, st, dP, nm, obP, vl, l1, l2, dg, mA, mB, mV, mR, mS,
    ic, ib, ie, h, res, ge, wa, out, m2, kp, od, ps, B, M)
  c := bo(bm, n, K, ph, ob)
  e := eo(dm, K, o, oe)
  r := ro(bm, n, K, am)
  mem[rv] := K
  mem[rv + 1] := c
  mem[rv + 2] := e
  mem[rv + 3] := r
  z := fl(bm, K * n, 0)
  z := fl(dm, K * K, 0)
  z := fl(dP, s, 0)
  z := fl(obP, s, 0)
  z := fl(vl, n, 0)
  z := fl(l1, n, 0)
  z := fl(l2, n, 0)
  z := fl(dg, 2 * k, 0)
  z := fl(mV, n, 0)
  z := fl(res, 2, 0)
  z := fl(ia, I, 0)
  z := fl(ic, I, 0)
  return K
}

/-- The word facts that `mlRun` needs besides the ends of its areas. -/
def MlWords (w n P s k : ℕ) : Prop :=
  SlFits w P n ∧ 4 * P + 4 < 2 ^ w ∧ k + k < 2 ^ w ∧ s + s + 2 < 2 ^ w ∧ 15 < 2 ^ w

/-- The argument of `mlRun`: the graph `H`, the numbers `s`, `k` and `P` (the room for nodes), the
map `φ` of the vertices, the marked set `A`, the shift `o` of the nodes, the sizes of the two
output areas, and the four cells `rv`. -/
structure MlRunArg where
  H : Graph
  s : ℕ
  k : ℕ
  P : ℕ
  φ : List ℕ
  A : Finset ℕ
  o : ℕ
  Lb : ℕ
  Le : ℕ
  rv0 : List ℕ

/-- The spec of `mlRun`. -/
def mlRunSpec (w : ℕ) : Spec MlRunArg where
  pre := fun x args => ⨆ (ge : ℕ) (ph : ℕ) (am : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (W : ℕ),
    ⌜args = [ge, x.H.n, x.H.m, x.s, x.k, x.P, W, ph, am, ob, oe, x.o, rv] ∧
      x.H.IsSimple ∧ x.H.IsUnbreakable x.s x.k ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.H.n) + 1 ≤ x.P ∧ x.φ.length = x.H.n ∧ x.rv0.length = 4 ∧
      x.P * (x.H.n + 1) ≤ x.Lb ∧ 2 * (x.P * x.P) ≤ x.Le ∧
      W + mlZ x.H.n x.H.m x.P x.s x.k < 2 ^ w ∧ MlWords w x.H.n x.P x.s x.k ∧
      ge + 2 < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧ oe + x.Le < 2 ^ w ∧ x.o + x.P < 2 ^ w ∧
      rv + 4 < 2 ^ w⌝ *
    Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0) * Assn.list ge x.H.encode *
      Assn.list ph x.φ * Assn.list am (wsMarks x.H.n x.A) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0) *
      Assn.list rv x.rv0
  post := fun x args r => ⨆ (ge : ℕ) (ph : ℕ) (am : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (W : ℕ)
      (D : TreeDecomp),
    ⌜args = [ge, x.H.n, x.H.m, x.s, x.k, x.P, W, ph, am, ob, oe, x.o, rv] ∧
      D.IsLean x.H x.k ∧ r = D.k ∧ D.k ≤ bagPot x.k (Finset.range x.H.n)⌝ *
    Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0) * Assn.list ge x.H.encode *
      Assn.list ph x.φ * Assn.list am (wsMarks x.H.n x.A) *
      Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
        List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
      Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
        List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
      Assn.list rv [D.k, (mlBagsPre D x.H.n x.φ D.k).length, (mlEdgesPre D D.k).length,
        mlLastGood D x.A x.H.n D.k]

/-- The cost of `mlRun`: Lemma 15.13, the two copies of the incidence lists with their cells, the
writing out, and the clearing. With `P ≥ |V(T)|` all of it is `s^{O(k)} ‖H‖^{O(1)}`. -/
def mlRunCost (n m P s k : ℕ) : ℕ :=
  slLeanCost n m s k + 2 * incBuildCost n m + 30 * mlI n m + slMinSpace n m P +
    P * (40 * n + 70) + P * (70 * P + 60) + P * (40 * n + 60) + 14 * (P * n) + 14 * (P * P) +
    28 * s + 28 * k + 70 * n + 1000

local macro "ml_ptr " hdef:ident ", " hlt:ident ", " hreg:ident ", " v:ident : tactic =>
  `(tactic| (
    have htmp := Eq.subst (motive := fun x => x < 2 ^ _) $hdef $hlt
    sep_step
    rw [← $hdef:term] at $hreg:ident
    subst $v
    clear htmp $hlt))

set_option maxHeartbeats 800000 in
/-- **One run of Lemma 15.13 for Main Lemma 4.9.** `mlRun` writes out a `k`-lean tree
decomposition `D` of the simple `(s, k)`-unbreakable graph `H`, and leaves the work area clear. -/
theorem mlRun_meets {w : ℕ} {p : Program} {f ibd fl sll bo eo ro : ℕ}
    (hp : p.procs[f]? = some (mlRun ibd fl sll bo eo ro))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hsl : Meets w p sll ((slLeanSpec w).withCost fun x _ => slLeanCost x.G.n x.G.m x.s x.k))
    (hbo : Meets w p bo ((mlBagsOutSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 70) + 30))
    (heo : Meets w p eo ((mlEdgesOutSpec w).withCost fun x _ => x.1.k * (70 * x.1.k + 60) + 30))
    (hro : Meets w p ro ((mlRootOfSpec w).withCost fun x _ => x.1.k * (40 * x.2.1 + 60) + 30)) :
    Meets w p f ((mlRunSpec w).withCost fun x _ => mlRunCost x.H.n x.H.m x.P x.s x.k) := by
  sep_enter x with hS hunbr hk hks hP hφ hrv hLb hLe hW hMW hge hob hoe hoo hrvw
  obtain ⟨r0, r1, r2, r3, hr4⟩ := ml_list_four hrv
  sep_apply (show Assn.list rv x.rv0 = Assn.list rv [r0, r1, r2, r3] by rw [hr4])
  -- Fold the 5 caller output arrays into ONE opaque `mlHold` atom during all 29 pointer steps + `ibd`/`fl`!
  apply SE.ml_repack (Hs' :=
    [Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0), Assn.list ge x.H.encode,
     mlHold (mlCallerOut ph am ob oe rv x.φ x.H.n x.A x.Lb x.Le r0 r1 r2 r3)])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; exact ml_init_fold _ _ _ _ _ _ _)
  have hV : x.H.IsValid := hS.1
  have hw1 : 1 < 2 ^ w := by wr_omega
  obtain ⟨hfits, h4P, hkk, hss, h15⟩ := hMW
  have hfits' : x.P * (x.H.n + x.P + 2) < 2 ^ w := hfits
  have hPn : x.P * x.H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfits'
  have hPP : x.P * x.P < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by wr_omega)) hfits'
  clear hfits'
  have hk2 : 2 * x.k < 2 ^ w := by wr_omega
  have hge2 : ge + 1 + 1 < 2 ^ w := by wr_omega
  have hrv1 : rv + 1 < 2 ^ w := by wr_omega
  have hrv2 : rv + 2 < 2 ^ w := by wr_omega
  have hrv3 : rv + 3 < 2 ^ w := by wr_omega
  -- Pre-bind the 28 running pointer variables so we NEVER expand 28-term sums!
  wr_set I0 := x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) with hI0
  wr_set dm0 := W + x.P * x.H.n with hdm0; wr_set xm0 := dm0 + x.P * x.P with hxm0
  wr_set st0 := xm0 + x.H.n with hst0; wr_set dP0 := st0 + x.H.n with hdP0
  wr_set nm0 := dP0 + x.s with hnm0; wr_set obP0 := nm0 + x.H.n with hobP0
  wr_set vl0 := obP0 + x.s with hvl0; wr_set l10 := vl0 + x.H.n with hl10
  wr_set l20 := l10 + x.H.n with hl20; wr_set dg0 := l20 + x.H.n with hdg0
  wr_set mA0 := dg0 + 2 * x.k with hmA0; wr_set mB0 := mA0 + x.H.n with hmB0
  wr_set mV0 := mB0 + x.H.n with hmV0; wr_set mR0 := mV0 + x.H.n with hmR0
  wr_set mS0 := mR0 + x.H.n with hmS0; wr_set res0 := mS0 + x.H.n with hres0
  wr_set wa0 := res0 + 2 with hwa0; wr_set out0 := wa0 + x.H.n with hout0
  wr_set m20 := out0 + x.H.n with hm20; wr_set kp0 := m20 + x.H.n with hkp0
  wr_set od0 := kp0 + x.P with hod0; wr_set ps0 := od0 + x.P with hps0
  wr_set B0 := ps0 + x.P with hB0; wr_set M0 := B0 + x.P * x.H.n with hM0
  wr_set ia0 := M0 + x.P * x.P with hia0; wr_set ic0 := ia0 + I0 with hic0
  wr_set h0 := ic0 + I0 with hh0
  have hEndEq : h0 + slMinSpace x.H.n x.H.m x.P = W + mlZ x.H.n x.H.m x.P x.s x.k :=
    mlZ_chain_end hdm0 hxm0 hst0 hdP0 hnm0 hobP0 hvl0 hl10 hl20 hdg0 hmA0 hmB0 hmV0 hmR0 hmS0
      hres0 hwa0 hout0 hm20 hkp0 hod0 hps0 hB0 hM0 hia0 hI0 hic0 hh0
  have hSplit := mlZ_split_blocks hdm0 hxm0 hst0 hdP0 hnm0 hobP0 hvl0 hl10 hl20 hdg0 hmA0 hmB0
    hmV0 hmR0 hmS0 hres0 hwa0 hout0 hm20 hkp0 hod0 hps0 hB0 hM0 hia0 hI0 hic0 hh0
  have h_end : h0 + slMinSpace x.H.n x.H.m x.P < 2 ^ w := hEndEq.symm ▸ hW
  have h_h : h0 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h_end
  have h_ic : ic0 < 2 ^ w := Nat.lt_of_le_of_lt (hh0 ▸ Nat.le_add_right _ _) h_h
  have h_ia : ia0 < 2 ^ w := Nat.lt_of_le_of_lt (hic0 ▸ Nat.le_add_right _ _) h_ic
  have h_M : M0 < 2 ^ w := Nat.lt_of_le_of_lt (hia0 ▸ Nat.le_add_right _ _) h_ia
  have h_B : B0 < 2 ^ w := Nat.lt_of_le_of_lt (hM0 ▸ Nat.le_add_right _ _) h_M
  have h_ps : ps0 < 2 ^ w := Nat.lt_of_le_of_lt (hB0 ▸ Nat.le_add_right _ _) h_B
  have h_od : od0 < 2 ^ w := Nat.lt_of_le_of_lt (hps0 ▸ Nat.le_add_right _ _) h_ps
  have h_kp : kp0 < 2 ^ w := Nat.lt_of_le_of_lt (hod0 ▸ Nat.le_add_right _ _) h_od
  have h_m2 : m20 < 2 ^ w := Nat.lt_of_le_of_lt (hkp0 ▸ Nat.le_add_right _ _) h_kp
  have h_out : out0 < 2 ^ w := Nat.lt_of_le_of_lt (hm20 ▸ Nat.le_add_right _ _) h_m2
  have h_wa : wa0 < 2 ^ w := Nat.lt_of_le_of_lt (hout0 ▸ Nat.le_add_right _ _) h_out
  have h_res : res0 < 2 ^ w := Nat.lt_of_le_of_lt (hwa0 ▸ Nat.le_add_right _ _) h_wa
  have h_mS : mS0 < 2 ^ w := Nat.lt_of_le_of_lt (hres0 ▸ Nat.le_add_right _ _) h_res
  have h_mR : mR0 < 2 ^ w := Nat.lt_of_le_of_lt (hmS0 ▸ Nat.le_add_right _ _) h_mS
  have h_mV : mV0 < 2 ^ w := Nat.lt_of_le_of_lt (hmR0 ▸ Nat.le_add_right _ _) h_mR
  have h_mB : mB0 < 2 ^ w := Nat.lt_of_le_of_lt (hmV0 ▸ Nat.le_add_right _ _) h_mV
  have h_mA : mA0 < 2 ^ w := Nat.lt_of_le_of_lt (hmB0 ▸ Nat.le_add_right _ _) h_mB
  have h_dg : dg0 < 2 ^ w := Nat.lt_of_le_of_lt (hmA0 ▸ Nat.le_add_right _ _) h_mA
  have h_l2 : l20 < 2 ^ w := Nat.lt_of_le_of_lt (hdg0 ▸ Nat.le_add_right _ _) h_dg
  have h_l1 : l10 < 2 ^ w := Nat.lt_of_le_of_lt (hl20 ▸ Nat.le_add_right _ _) h_l2
  have h_vl : vl0 < 2 ^ w := Nat.lt_of_le_of_lt (hl10 ▸ Nat.le_add_right _ _) h_l1
  have h_obP : obP0 < 2 ^ w := Nat.lt_of_le_of_lt (hvl0 ▸ Nat.le_add_right _ _) h_vl
  have h_nm : nm0 < 2 ^ w := Nat.lt_of_le_of_lt (hobP0 ▸ Nat.le_add_right _ _) h_obP
  have h_dP : dP0 < 2 ^ w := Nat.lt_of_le_of_lt (hnm0 ▸ Nat.le_add_right _ _) h_nm
  have h_st : st0 < 2 ^ w := Nat.lt_of_le_of_lt (hdP0 ▸ Nat.le_add_right _ _) h_dP
  have h_xm : xm0 < 2 ^ w := Nat.lt_of_le_of_lt (hst0 ▸ Nat.le_add_right _ _) h_st
  have h_dm : dm0 < 2 ^ w := Nat.lt_of_le_of_lt (hxm0 ▸ Nat.le_add_right _ _) h_xm
  have hI4 : I0 < 2 ^ w := Nat.lt_of_le_of_lt (hh0 ▸ Nat.le_add_left _ _) h_h
  have hI3 : x.H.n + 1 + (x.H.m + x.H.m) < 2 ^ w := by clear * - hI0 hI4; wr_omega
  have hI2 : x.H.m + x.H.m < 2 ^ w := by clear * - hI0 hI4; wr_omega
  have hI1 : x.H.n + 1 < 2 ^ w := by clear * - hI0 hI4; wr_omega
  have hnw : x.H.n < 2 ^ w := by clear * - hI1; wr_omega
  have hc1 : ia0 + x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) < 2 ^ w := by
    clear * - hI0 hic0 h_ic; wr_omega
  have hc2 : ic0 + x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) < 2 ^ w := by
    clear * - hI0 hh0 h_h; wr_omega
  have hnb1 : ia0 + x.H.n < 2 ^ w := by clear * - hc1; wr_omega
  have hnb2 : ia0 + x.H.n + 1 < 2 ^ w := by clear * - hc1; wr_omega
  have hib1 : ic0 + x.H.n < 2 ^ w := by clear * - hc2; wr_omega
  have hib2 : ic0 + x.H.n + 1 < 2 ^ w := by clear * - hc2; wr_omega
  have hbie : ic0 + x.H.n + 1 + (x.H.m + x.H.m) < 2 ^ w := by clear * - hc2; wr_omega
  have hfs : Flow.flowSpace x.H.n ≤ slMinSpace x.H.n x.H.m x.P := by
    unfold Flow.flowSpace slMinSpace; wr_omega
  have hSW : SlWords w x.H.n x.P x.s x.k h0 :=
    ⟨hfits, by clear * - h_end hfs; wr_omega, hkk, hss, h15⟩
  clear_value I0 dm0 xm0 st0 dP0 nm0 obP0 vl0 l10 l20 dg0 mA0 mB0 mV0 mR0 mS0 res0 wa0 out0 m20
    kp0 od0 ps0 B0 M0 ia0 ic0 h0
  clear hEndEq hW hfs
  have h0w : 0 < 2 ^ w := by clear * - hw1; wr_omega
  have h2w : 2 < 2 ^ w := by clear * - h15; wr_omega
  -- Execute the 29 pointer assignments with ONLY 3 atoms in `Hs`!
  sep_step
  ml_ptr hdm0, h_dm, hdm, dm; ml_ptr hxm0, h_xm, hxm, xm; ml_ptr hst0, h_st, hst, st
  ml_ptr hdP0, h_dP, hdP, dP; ml_ptr hnm0, h_nm, hnm, nm; ml_ptr hobP0, h_obP, hobP, obP
  ml_ptr hvl0, h_vl, hvl, vl; ml_ptr hl10, h_l1, hl1, l1; ml_ptr hl20, h_l2, hl2, l2
  ml_ptr hdg0, h_dg, hdg, dg; ml_ptr hmA0, h_mA, hmA, mA; ml_ptr hmB0, h_mB, hmB, mB
  ml_ptr hmV0, h_mV, hmV, mV; ml_ptr hmR0, h_mR, hmR, mR; ml_ptr hmS0, h_mS, hmS, mS
  ml_ptr hres0, h_res, hres, res
  have u_wa : res0 + 2 < 2 ^ w := hwa0.symm ▸ h_wa; sep_step; rw [← hwa0]; clear u_wa h_wa
  ml_ptr hout0, h_out, hout, out; ml_ptr hm20, h_m2, hm2, m2; ml_ptr hkp0, h_kp, hkp, kp
  ml_ptr hod0, h_od, hod, od; ml_ptr hps0, h_ps, hps, ps; ml_ptr hB0, h_B, hB, B
  have u_M : B0 + x.P * x.H.n < 2 ^ w := hM0.symm ▸ h_M; sep_step; rw [← hM0] at hM; subst M
  ml_ptr hia0, h_ia, hia, ia
  have u_I : x.H.n + 1 + (x.H.m + x.H.m) + (x.H.m + x.H.m) < 2 ^ w := hI0.symm ▸ hI4
  sep_step; rw [← hI0] at hI; subst I; clear u_I
  have u_ic : ia0 + I0 < 2 ^ w := hic0.symm ▸ h_ic; sep_step; rw [← hic0]; clear u_ic h_ic
  have u_h : ic0 + I0 < 2 ^ w := hh0.symm ▸ h_h; sep_step; rw [← hh0]; clear u_h h_h h_M
  clear hdm0 hxm0 hst0 hdP0 hnm0 hobP0 hvl0 hl10 hl20 hdg0 hmA0 hmB0 hmV0 hmR0 hmS0 hres0 hwa0
    hout0 hm20 hkp0 hod0 hps0 hB0 hM0 hia0 hic0 hh0
  -- Split into 6 contiguous blocks (`mlBlk1`, `mV`, `mlBlk2`, `ia`, `ic`, `h`) — ZERO `ac_rfl`!
  sep_apply hSplit
  apply SE.ml_tank_at 5 _ _ rfl
  apply SE.ml_tank_at 4 _ _ rfl
  apply SE.ml_tank_at 3 _ _ rfl
  simp only [List.set_cons_succ, List.set_cons_zero]
  rw [hI0]
  -- Two copies of incidence lists + fill `mV` (only 8 atoms in `Hs`!)
  sep_step from ((x.H, 0) : Graph × ℕ)
  sep_step from ((x.H, 0) : Graph × ℕ)
  sep_step
  simp only [List.length_replicate]
  sep_step; subst hnb; sep_step; subst hib; sep_step; subst hie
  sep_apply Wram.incAssn_eq ia0 (ia0 + x.H.n + 1) (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) x.H
  have hadj : x.H.IsAdjList (incNbrList x.H) := isAdjList_incNbrList hS
  have hq : SlScratch.Fits ⟨List.replicate x.s 0, List.replicate x.s 0, List.replicate x.H.n 0,
      List.replicate x.H.n 0, List.replicate x.H.n 0, List.replicate (2 * x.k) 0⟩ x.H.n x.s x.k
      x.H.n := by simp [SlScratch.Fits, two_mul]
  have hrs2 : (List.replicate 2 0).length = 2 := rfl
  have hRW : RfWords w x.H.n x.P := ⟨hfits, h4P⟩
  -- Put `Hs` into `slLeanSpec.pre` exact order — ZERO inline `ac_rfl`!
  apply SE.ml_repack (Hs' :=
    [Assn.list W (List.replicate (x.P * x.H.n) 0), Assn.list dm0 (List.replicate (x.P * x.P) 0),
     Assn.adj ia0 (ia0 + x.H.n + 1) x.H.n (incNbrList x.H),
     Assn.list xm0 (wsMarks x.H.n ∅), Assn.list st0 (wsMarks x.H.n ∅),
     Assn.list dP0 (List.replicate x.s 0), Assn.list nm0 (wsMarks x.H.n ∅),
     Assn.list obP0 (List.replicate x.s 0), Assn.list vl0 (List.replicate x.H.n 0),
     Assn.list l10 (List.replicate x.H.n 0), Assn.list l20 (List.replicate x.H.n 0),
     Assn.list dg0 (List.replicate (2 * x.k) 0), Assn.list mA0 (wsMarks x.H.n ∅),
     Assn.list mB0 (wsMarks x.H.n ∅), Assn.list mV0 (List.replicate x.H.n 1),
     Assn.list mR0 (wsMarks x.H.n ∅), Assn.list mS0 (wsMarks x.H.n ∅),
     Wram.incAssn ic0 (ic0 + x.H.n + 1) (ic0 + x.H.n + 1 + (x.H.m + x.H.m)) x.H,
     Assn.tank h0 (slMinSpace x.H.n x.H.m x.P), Assn.list res0 (List.replicate 2 0),
     Assn.list ge x.H.encode, Assn.list wa0 (List.replicate x.H.n 0),
     Assn.list out0 (List.replicate x.H.n 0), Assn.list m20 (wsMarks x.H.n ∅),
     Assn.list kp0 (List.replicate x.P 0), Assn.list od0 (List.replicate x.P 0),
     Assn.list ps0 (List.replicate x.P 0), Assn.list B0 (List.replicate (x.P * x.H.n) 0),
     Assn.list M0 (List.replicate (x.P * x.P) 0),
     Assn.list (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) (targets x.H.n (incEidList x.H)),
     mlHold (mlCallerOut ph am ob oe rv x.φ x.H.n x.A x.Lb x.Le r0 r1 r2 r3)])
    (by
      simp only [List.prod_cons, List.prod_nil, mul_one, one_mul,
        show ∀ a, Assn.tank a 0 = 1 from fun a => by simp [Assn.tank, Assn.free]]
      have h1 := ml_order_sll_pre
        (Assn.list W (List.replicate (x.P * x.H.n) 0)) (Assn.list dm0 (List.replicate (x.P * x.P) 0))
        (mlMid11 xm0 st0 dP0 nm0 obP0 vl0 l10 l20 dg0 mA0 mB0 x.H.n x.s x.k)
        (Assn.list mV0 (List.replicate x.H.n 1))
        (Assn.list mR0 (wsMarks x.H.n ∅)) (Assn.list mS0 (wsMarks x.H.n ∅))
        (Assn.list res0 (List.replicate 2 0)) (mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P)
        (Assn.adj ia0 (ia0 + x.H.n + 1) x.H.n (incNbrList x.H))
        (Assn.list (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) (targets x.H.n (incEidList x.H)))
        (Wram.incAssn ic0 (ic0 + x.H.n + 1) (ic0 + x.H.n + 1 + (x.H.m + x.H.m)) x.H)
        (Assn.tank h0 (slMinSpace x.H.n x.H.m x.P)) (Assn.list ge x.H.encode)
        (mlHold (mlCallerOut ph am ob oe rv x.φ x.H.n x.A x.Lb x.Le r0 r1 r2 r3))
      simp only [mlBlk1, mlBlk2, mlMid11, mlTail8, mul_assoc] at h1 ⊢
      exact h1)
  sep_step from (⟨x.H, incNbrList x.H, x.s, x.k, x.H.n, ⟨List.replicate x.s 0,
    List.replicate x.s 0, List.replicate x.H.n 0, List.replicate x.H.n 0, List.replicate x.H.n 0,
    List.replicate (2 * x.k) 0⟩, List.replicate 2 0, x.P⟩ : SlLeanArg)
  -- Fold ALL 24 non-output arrays into ONE opaque `mlHold` atom — ZERO inline `ac_rfl`!
  apply SE.ml_repack (Hs' :=
    [Assn.list W (D.slBM x.H.n), Assn.list ph x.φ, Assn.list ob (List.replicate x.Lb 0),
     Assn.list dm0 D.slDM, Assn.list oe (List.replicate x.Le 0),
     Assn.list am (wsMarks x.H.n x.A), Assn.list rv [r0, r1, r2, r3],
     mlHold (
       (Assn.list dP0 buf * (Assn.list obP0 ob_1 * (Assn.list vl0 vb *
        (Assn.list l10 Z₁ * (Assn.list l20 Z₂ * (Assn.list dg0 Zd *
         Assn.list mV0 (List.replicate x.H.n 1))))))) *
       (mlMidIdle xm0 st0 nm0 mA0 mB0 mR0 mS0 x.H.n *
       (Assn.list res0 rs *
       (Assn.adj ia0 (ia0 + x.H.n + 1) x.H.n (incNbrList x.H) *
       (Assn.list (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) (targets x.H.n (incEidList x.H)) *
       (Wram.incAssn ic0 (ic0 + x.H.n + 1) (ic0 + x.H.n + 1 + (x.H.m + x.H.m)) x.H *
       (Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0) *
       (Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0) *
       (Assn.tank h0 (slMinSpace x.H.n x.H.m x.P) *
       (Assn.list ge x.H.encode * mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P))))))))))])
    (by
      let aTail := mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P
      let aInc := Wram.incAssn ic0 (ic0 + x.H.n + 1) (ic0 + x.H.n + 1 + (x.H.m + x.H.m)) x.H
      let aAdj := Assn.adj ia0 (ia0 + x.H.n + 1) x.H.n (incNbrList x.H)
      let aEid := Assn.list (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) (targets x.H.n (incEidList x.H))
      let aOut := mlCallerOut ph am ob oe rv x.φ x.H.n x.A x.Lb x.Le r0 r1 r2 r3
      let aW2 := Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0)
      let adm2 := Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0)
      let ah := Assn.tank h0 (slMinSpace x.H.n x.H.m x.P)
      let a7 := Assn.list dP0 buf * (Assn.list obP0 ob_1 * (Assn.list vl0 vb *
        (Assn.list l10 Z₁ * (Assn.list l20 Z₂ * (Assn.list dg0 Zd *
         Assn.list mV0 (List.replicate x.H.n 1))))))
      let aRest := Assn.list res0 rs * (aAdj * (aEid * (aInc * (aW2 * (adm2 * (ah * (Assn.list ge x.H.encode * aTail)))))))
      have hpost := ml_order_sll_post (Assn.list W (D.slBM x.H.n)) aW2 (Assn.list dm0 D.slDM) adm2
        aAdj (Assn.list xm0 (wsMarks x.H.n ∅) * (Assn.list st0 (wsMarks x.H.n ∅) *
          (Assn.list dP0 buf * (Assn.list nm0 (wsMarks x.H.n ∅) * (Assn.list obP0 ob_1 *
          (Assn.list vl0 vb * (Assn.list l10 Z₁ * (Assn.list l20 Z₂ * (Assn.list dg0 Zd *
          (Assn.list mA0 (wsMarks x.H.n ∅) * Assn.list mB0 (wsMarks x.H.n ∅)))))))))))
        (Assn.list mV0 (List.replicate x.H.n 1)) (Assn.list mR0 (wsMarks x.H.n ∅))
        (Assn.list mS0 (wsMarks x.H.n ∅)) aInc ah (Assn.list res0 rs) (Assn.list ge x.H.encode)
        aTail aEid aOut
      have hmid := ml_mid_to_idle (Assn.list xm0 (wsMarks x.H.n ∅)) (Assn.list st0 (wsMarks x.H.n ∅))
        (Assn.list dP0 buf) (Assn.list nm0 (wsMarks x.H.n ∅)) (Assn.list obP0 ob_1)
        (Assn.list vl0 vb) (Assn.list l10 Z₁) (Assn.list l20 Z₂) (Assn.list dg0 Zd)
        (Assn.list mA0 (wsMarks x.H.n ∅)) (Assn.list mB0 (wsMarks x.H.n ∅))
        (Assn.list mV0 (List.replicate x.H.n 1)) (Assn.list mR0 (wsMarks x.H.n ∅))
        (Assn.list mS0 (wsMarks x.H.n ∅)) aRest
      have hunp := ml_out_unpack (Assn.list W (D.slBM x.H.n)) (Assn.list dm0 D.slDM)
        (Assn.list ph x.φ) (Assn.list am (wsMarks x.H.n x.A))
        (Assn.list ob (List.replicate x.Lb 0)) (Assn.list oe (List.replicate x.Le 0))
        (Assn.list rv [r0, r1, r2, r3]) a7 (mlMidIdle xm0 st0 nm0 mA0 mB0 mR0 mS0 x.H.n) aRest
      simp only [List.prod_cons, List.prod_nil, mul_one, mlHold_eq]
      dsimp only [aTail, aInc, aAdj, aEid, aOut, aW2, adm2, ah, a7, aRest] at hpost hmid hunp
      simp only [mlTail8, mlMidIdle, mlCallerOut, mul_assoc] at hpost hmid hunp ⊢
      rw [hpost, hmid, hunp])
  clear hc1 hc2 hbie hib1 hib2 hnb1 hnb2 hI1 hI2 hI3 hSW hRW hq hadj hrs2 hS hunbr hk hks
    hge hge2 hfits h4P hkk hss h15 h_end u_M
  have hFits : SlScratch.Fits ⟨buf, ob_1, vb, Z₁, Z₂, Zd⟩ x.H.n x.s x.k x.H.n := by assumption
  have hrsLen : rs.length = 2 := by assumption
  have hDLean : D.IsLean x.H x.k := by assumption
  have hDPot : D.k ≤ bagPot x.k (Finset.range x.H.n) := by assumption
  simp only [SlScratch.Fits] at hFits
  obtain ⟨hbl, hobl, hvbl, hz1, hz2, hzd⟩ := hFits
  have hzd' : Zd.length = 2 * x.k := by clear * - hzd; wr_omega
  have hKP : D.k ≤ x.P := by clear * - hP hDPot; wr_omega
  have hKn : D.k * x.H.n ≤ x.P * x.H.n := Nat.mul_le_mul_right _ hKP
  have hKK : D.k * D.k ≤ x.P * x.P := Nat.mul_le_mul hKP hKP
  have hKnw : D.k * x.H.n < 2 ^ w := Nat.lt_of_le_of_lt hKn hPn
  have hKKw : D.k * D.k < 2 ^ w := Nat.lt_of_le_of_lt hKK hPP
  have hKw : D.k < 2 ^ w := by clear * - hDPot hP hKP hoo; wr_omega
  have hKL : D.k * (x.H.n + 1) ≤ x.Lb := le_trans (Nat.mul_le_mul_right _ hKP) hLb
  have hKLe : 2 * (D.k * D.k) ≤ x.Le := by clear * - hKK hLe; wr_omega
  have hoK : x.o + D.k < 2 ^ w := by clear * - hKP hoo; wr_omega
  -- Writing out (`bo`, `eo`, `ro`, 4 stores) with ONLY 8 atoms in `Hs`!
  sep_step from ((D, x.H.n, x.φ, x.Lb) : TreeDecomp × ℕ × List ℕ × ℕ)
  sep_step from ((D, x.o, x.Le) : TreeDecomp × ℕ × ℕ)
  sep_step from ((D, x.H.n, x.A) : TreeDecomp × ℕ × Finset ℕ)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list rv (((([r0, r1, r2, r3].set 0 D.k).set 1 c).set 2 e).set 3 r) =
    Assn.list rv [D.k, c, e, r] from rfl)
  -- Put the 12 `fill` targets at the FRONT of `Hs` — ZERO inline `ac_rfl`!
  apply SE.ml_repack (Hs' :=
    [Assn.list W (D.slBM x.H.n), Assn.list dm0 D.slDM,
     Assn.list dP0 buf, Assn.list obP0 ob_1, Assn.list vl0 vb,
     Assn.list l10 Z₁, Assn.list l20 Z₂, Assn.list dg0 Zd,
     Assn.list mV0 (List.replicate x.H.n 1), Assn.list res0 rs,
     Assn.list ia0 (offsets x.H.n (incNbrList x.H) ++ targets x.H.n (incNbrList x.H) ++
       targets x.H.n (incEidList x.H)),
     Assn.list ic0 (offsets x.H.n (incNbrList x.H) ++ targets x.H.n (incNbrList x.H) ++
       targets x.H.n (incEidList x.H)),
     mlHold (
       mlMidIdle xm0 st0 nm0 mA0 mB0 mR0 mS0 x.H.n *
       (Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0) *
       (Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0) *
       (Assn.tank h0 (slMinSpace x.H.n x.H.m x.P) *
       (mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P *
       (Assn.list ge x.H.encode * (Assn.list ph x.φ * (Assn.list am (wsMarks x.H.n x.A) *
       (Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
          List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
       (Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
          List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
        Assn.list rv [D.k, c, e, r]))))))))))])
    (by
      have hiaJ : Assn.adj ia0 (ia0 + x.H.n + 1) x.H.n (incNbrList x.H) *
          Assn.list (ia0 + x.H.n + 1 + (x.H.m + x.H.m)) (targets x.H.n (incEidList x.H)) =
          Assn.list ia0 (offsets x.H.n (incNbrList x.H) ++ targets x.H.n (incNbrList x.H) ++
            targets x.H.n (incEidList x.H)) := by
        rw [← Wram.incAssn_eq, ml_incAssn_join ia0 hV]
      have hicJ := ml_incAssn_join ic0 hV
      have hof := ml_out_to_fill (Assn.list W (D.slBM x.H.n)) (Assn.list ph x.φ)
        (Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++ List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0))
        (Assn.list dm0 D.slDM)
        (Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++ List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0))
        (Assn.list am (wsMarks x.H.n x.A)) (Assn.list rv [D.k, c, e, r])
        (Assn.list dP0 buf * (Assn.list obP0 ob_1 * (Assn.list vl0 vb *
          (Assn.list l10 Z₁ * (Assn.list l20 Z₂ * (Assn.list dg0 Zd *
           Assn.list mV0 (List.replicate x.H.n 1)))))))
        (Assn.list res0 rs)
        (Assn.list ia0 (offsets x.H.n (incNbrList x.H) ++ targets x.H.n (incNbrList x.H) ++
          targets x.H.n (incEidList x.H)))
        (Assn.list ic0 (offsets x.H.n (incNbrList x.H) ++ targets x.H.n (incNbrList x.H) ++
          targets x.H.n (incEidList x.H)))
        (mlMidIdle xm0 st0 nm0 mA0 mB0 mR0 mS0 x.H.n)
        (Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0))
        (Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0))
        (Assn.tank h0 (slMinSpace x.H.n x.H.m x.P)) (Assn.list ge x.H.encode)
        (mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P)
      simp only [List.prod_cons, List.prod_nil, mul_one, mlHold_eq]
      rw [← hiaJ, ← hicJ]
      simp only [mul_assoc] at hof ⊢
      rw [← hiaJ, ← hicJ] at hof
      simpa only [mul_assoc] using hof)
  have hli := ml_length_inc hV
  have hlen_bm : (D.slBM x.H.n).length = D.k * x.H.n := TreeDecomp.length_slBM D x.H.n
  have hlen_dm : D.slDM.length = D.k * D.k := TreeDecomp.length_slDM D
  have hlen_mV : (List.replicate x.H.n 1).length = x.H.n := List.length_replicate
  clear hφ hrv hr4 hLb hLe hob hoe hoo hrvw hrv1 hrv2 hrv3 hKL hKLe hoK hKw
  iterate 12 sep_step
  simp only [TreeDecomp.length_slBM, TreeDecomp.length_slDM, List.length_replicate, hbl, hobl,
    hvbl, hz1, hz2, hzd', hrsLen, hli]
  rw [← hI0]
  -- Reassemble directly into `Assn.list W (List.replicate (mlZ ...) 0)` — ZERO inline `ac_rfl`!
  have hWjoin : Assn.list W (List.replicate (D.k * x.H.n) 0) *
      Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0) =
      Assn.list W (List.replicate (x.P * x.H.n) 0) :=
    assn_list_replicate_join W (D.k * x.H.n) ((x.P - D.k) * x.H.n) (x.P * x.H.n) 0
      (by rw [← Nat.add_mul, Nat.add_sub_cancel' hKP])
  have hdmjoin : Assn.list dm0 (List.replicate (D.k * D.k) 0) *
      Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0) =
      Assn.list dm0 (List.replicate (x.P * x.P) 0) :=
    assn_list_replicate_join dm0 (D.k * D.k) (x.P * x.P - D.k * D.k)
      (x.P * x.P) 0 (by clear * - hKK; wr_omega)
  apply SE.ml_repack (Hs' :=
    [Assn.tank h0 (slMinSpace x.H.n x.H.m x.P),
     Assn.list W (List.replicate (x.P * x.H.n) 0), Assn.list dm0 (List.replicate (x.P * x.P) 0),
     mlMid11 xm0 st0 dP0 nm0 obP0 vl0 l10 l20 dg0 mA0 mB0 x.H.n x.s x.k,
     Assn.list mV0 (List.replicate x.H.n 0),
     Assn.list mR0 (wsMarks x.H.n ∅), Assn.list mS0 (wsMarks x.H.n ∅),
     Assn.list res0 (List.replicate 2 0),
     Assn.list ia0 (List.replicate I0 0), Assn.list ic0 (List.replicate I0 0),
     mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P,
     mlHold (
       Assn.list ge x.H.encode * (Assn.list ph x.φ * (Assn.list am (wsMarks x.H.n x.A) *
       (Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
          List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
       (Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
          List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
        Assn.list rv [D.k, c, e, r])))))])
    (by
      let aCaller := Assn.list ge x.H.encode * (Assn.list ph x.φ * (Assn.list am (wsMarks x.H.n x.A) *
        (Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
           List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
        (Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
           List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
         Assn.list rv [D.k, c, e, r]))))
      let aTail := mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P
      let aRest := Assn.list res0 (List.replicate 2 0) * (Assn.list ia0 (List.replicate I0 0) *
        (Assn.list ic0 (List.replicate I0 0) * (aTail * aCaller)))
      have hfm := ml_fill_to_mid (Assn.list W (List.replicate (D.k * x.H.n) 0))
        (Assn.list dm0 (List.replicate (D.k * D.k) 0))
        (Assn.list dP0 (List.replicate x.s 0) * (Assn.list obP0 (List.replicate x.s 0) *
          (Assn.list vl0 (List.replicate x.H.n 0) * (Assn.list l10 (List.replicate x.H.n 0) *
          (Assn.list l20 (List.replicate x.H.n 0) * (Assn.list dg0 (List.replicate (2 * x.k) 0) *
           Assn.list mV0 (List.replicate x.H.n 0)))))))
        (Assn.list res0 (List.replicate 2 0))
        (Assn.list ia0 (List.replicate I0 0)) (Assn.list ic0 (List.replicate I0 0))
        (mlMidIdle xm0 st0 nm0 mA0 mB0 mR0 mS0 x.H.n)
        (Assn.list (W + D.k * x.H.n) (List.replicate ((x.P - D.k) * x.H.n) 0))
        (Assn.list (dm0 + D.k * D.k) (List.replicate (x.P * x.P - D.k * D.k) 0))
        (Assn.tank h0 (slMinSpace x.H.n x.H.m x.P)) aTail aCaller
      have hmid := (ml_mid_to_idle (Assn.list xm0 (wsMarks x.H.n ∅)) (Assn.list st0 (wsMarks x.H.n ∅))
        (Assn.list dP0 (List.replicate x.s 0)) (Assn.list nm0 (wsMarks x.H.n ∅))
        (Assn.list obP0 (List.replicate x.s 0)) (Assn.list vl0 (List.replicate x.H.n 0))
        (Assn.list l10 (List.replicate x.H.n 0)) (Assn.list l20 (List.replicate x.H.n 0))
        (Assn.list dg0 (List.replicate (2 * x.k) 0)) (Assn.list mA0 (wsMarks x.H.n ∅))
        (Assn.list mB0 (wsMarks x.H.n ∅)) (Assn.list mV0 (List.replicate x.H.n 0))
        (Assn.list mR0 (wsMarks x.H.n ∅)) (Assn.list mS0 (wsMarks x.H.n ∅)) aRest).symm
      simp only [List.prod_cons, List.prod_nil, mul_one, mlHold_eq]
      dsimp only [aCaller, aTail, aRest] at hfm hmid
      rw [hWjoin, hdmjoin] at hfm
      simp only [mlMid11, mlMidIdle, mul_assoc] at hfm hmid ⊢
      rw [hfm, hmid])
  sep_apply ml_tank_le_free_gc h0 (slMinSpace x.H.n x.H.m x.P)
  apply SE.ml_repack (Hs' :=
    [Assn.list W (List.replicate (mlZ x.H.n x.H.m x.P x.s x.k) 0),
     Assn.list ge x.H.encode, Assn.list ph x.φ, Assn.list am (wsMarks x.H.n x.A),
     Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
       List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0),
     Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
       List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0),
     Assn.list rv [D.k, c, e, r]])
    (by
      let aCaller := Assn.list ge x.H.encode * (Assn.list ph x.φ * (Assn.list am (wsMarks x.H.n x.A) *
        (Assn.list ob (mlBagsPre D x.H.n x.φ D.k ++
           List.replicate (x.Lb - (mlBagsPre D x.H.n x.φ D.k).length) 0) *
        (Assn.list oe (mlEdgeCells x.o (mlEdgesPre D D.k) ++
           List.replicate (x.Le - 2 * (mlEdgesPre D D.k).length) 0) *
         Assn.list rv [D.k, c, e, r]))))
      have hre := ml_order_rejoin
        (Assn.list W (List.replicate (x.P * x.H.n) 0)) (Assn.list dm0 (List.replicate (x.P * x.P) 0))
        (mlMid11 xm0 st0 dP0 nm0 obP0 vl0 l10 l20 dg0 mA0 mB0 x.H.n x.s x.k)
        (Assn.list mV0 (List.replicate x.H.n 0))
        (Assn.list mR0 (wsMarks x.H.n ∅)) (Assn.list mS0 (wsMarks x.H.n ∅))
        (Assn.list res0 (List.replicate 2 0)) (mlTail8 wa0 out0 m20 kp0 od0 ps0 B0 M0 x.H.n x.P)
        (Assn.list ia0 (List.replicate I0 0)) (Assn.list ic0 (List.replicate I0 0))
        (Assn.list h0 (List.replicate (slMinSpace x.H.n x.H.m x.P) 0)) aCaller
      simp only [List.prod_cons, List.prod_nil, mul_one, mlHold_eq]
      dsimp only [aCaller] at hre
      rw [hSplit]; unfold mlBlk1 mlBlk2
      simpa only [mul_assoc] using hre)
  have hc1 : D.k * (40 * x.H.n + 70) ≤ x.P * (40 * x.H.n + 70) := Nat.mul_le_mul_right _ hKP
  have hc2 : D.k * (70 * D.k + 60) ≤ x.P * (70 * x.P + 60) :=
    Nat.mul_le_mul hKP (by clear * - hKP; wr_omega)
  have hc3 : D.k * (40 * x.H.n + 60) ≤ x.P * (40 * x.H.n + 60) := Nat.mul_le_mul_right _ hKP
  subst hc he hr
  sep_step
  unfold mlRunCost mlI
  zify at hc1 hc2 hc3 hKn hKK
  push_cast
  wr_linarith

end MinorDecomp
