module

public import MinorDecomp.Lean.ML48Math
public import MinorDecomp.Lean.BodlTree
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.8 as a stage

The wrapper `ml48Wrap` meets the stage spec `ml48Spec` of `MainLemmaSpecs.lean`. It cuts the
scratch area into parts, writes the second forms of the records (`ml48Conv`, `ML48Conv.lean`),
runs `combineMain`, and writes the output as `D.encode` (`ml48Out`,
`ML48Out.lean`).

The scratch area of `R` words at `sc` is cut as follows. The last `4000 (capN + 1)` words are
not used: their credits pay for the steps of the stage that do not depend on the input sizes.
Of the rest, the first half holds the output. The second half holds, in order: the table of the
descriptors and the three work arrays of `combineMain` (`5 capN` words), the second forms of the
records, and what is left, cut into four quarters: the three output arrays of `combineMain` and
its tank.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-! ## Cutting the scratch area -/

lemma ml48_rep_split (p : ℕ) {a q : ℕ} (h : a ≤ q) :
    Assn.list p (List.replicate q 0) =
      Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate (q - a) 0) := by
  rw [show Assn.list p (List.replicate q 0) = Assn.free p q from rfl,
    show q = a + (q - a) by wr_omega, Assn.free_add', Nat.add_sub_cancel_left]
  rfl

lemma ml48_tank_pay (p : ℕ) {X R : ℕ} (h : X ≤ R) :
    Assn.tank p R ≤ $ (X : ℤ) * Assn.tank p (R - X) * Assn.gc := by
  have := Assn.tank_pay p X (R - X)
  rwa [show X + (R - X) = R by wr_omega] at this

lemma ml48_tank_take (p : ℕ) {n m : ℕ} (h : n ≤ m) :
    Assn.tank p m ≤ Assn.list p (List.replicate n 0) * Assn.tank (p + n) (m - n) * Assn.gc := by
  have := Assn.tank_take p n (m - n)
  rwa [show n + (m - n) = m by wr_omega] at this

/-! ## The addresses of the second forms -/

lemma ml48TD_addrsOk {w : ℕ} (T : TorsoLean) (h : ℕ) (hvl : T.vMap.length = T.Pt.n)
    (hE : ∀ e ∈ T.D.treeEdges, e.1 < T.D.bags.length ∧ e.2 < T.D.bags.length)
    (hfit : h + ml48Area T < 2 ^ w) : (ml48TD T h).AddrsOk w := by
  have hsym : ∀ x ∈ ml48Sym T.D.treeEdges, x.1 < T.D.bags.length := by
    intro x hx
    simp only [ml48Sym, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (hE x hx).1
    · exact (hE y hy).2
  have hst := start_adjOf_eq hsym
  have hsl := ml48_sym_length T.D.treeEdges
  unfold ml48Area at hfit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ml48TD, TreeDecomp.k, hst, hsl, hvl] <;> wr_omega

/-- The second form of an internal node `t < nodeNext` lies below the end of all of them. -/
lemma ml48_area_end (S : SBDState) (tds : ℕ → TorsoLean) {t m : ℕ} (htm : t < m)
    (hint : S.IsIntNode t) : ml48Sum S tds t + ml48Area (tds t) ≤ ml48Sum S tds m := by
  have h1 : ml48Sum S tds (t + 1) = ml48Sum S tds t + ml48Area (tds t) := by
    rw [ml48Sum, ite_eq_left hint]
  have := ml48Sum_mono S tds (show t + 1 ≤ m by wr_omega)
  wr_omega

/-- The address bounds of `combineMain` on the store, from those of the stage. -/
lemma ml48_sbdAddrs {L : SBDLayout} {S : SBDState} {w : ℕ} (h : L.AddrsOk S w) :
    CombineSBDAddrs L S w :=
  ⟨h.descP, h.hdrP, h.nActiveP, h.nIsLeafP, h.nEdgeHeadP, h.teActiveP, h.teAdhHeadP, h.hNodeP,
    h.hOppP, h.hEdgeP, h.hNextP, h.aVertP, h.aNextP, h.gMarkP⟩

/-! ## What is left at the end holds no debt -/

instance Affine.ml48Adj {o b n : ℕ} {G : ℕ → List ℕ} : Affine (Assn.adj o b n G) := by
  unfold Assn.adj; infer_instance

instance Affine.ml48TorsoTD {T : TorsoTDData} : Affine (torsoTDAssn T) := by
  unfold torsoTDAssn; infer_instance

theorem ml48_affine_prefix (S : SBDState) (tds : ℕ → TorsoTDData) :
    ∀ m, Affine (torsoTDPrefixAssn S tds m)
  | 0 => ⟨Assn.noDebt_one⟩
  | m + 1 => by
    have := ml48_affine_prefix S tds m
    unfold torsoTDPrefixAssn
    split_ifs <;> infer_instance

instance Affine.ml48Prefix {S : SBDState} {tds : ℕ → TorsoTDData} {m : ℕ} :
    Affine (torsoTDPrefixAssn S tds m) := ml48_affine_prefix S tds m

/-! ## The program -/

/-- **The stage of Main Lemma 4.8.** It reads the store's addresses from its descriptor, cuts the
scratch area, writes the second forms of the records (`convP`), runs `combineMain` (`combP`)
and writes its output as `D.encode` at `sc` (`outP`). The result is the length of `D.encode`. -/
wram_def ml48Wrap (convP combP outP : ℕ) (descP, k, capN, tP, sc, R) {
  hdrP := mem[descP]
  nActP := mem[descP + 2]
  nLeafP := mem[descP + 3]
  nn := mem[hdrP]
  X := 4000 * capN + 4000
  hR := (R - X) / 2
  tdP := sc + hR
  hp0 := tdP + 5 * capN
  hp := convP(nActP, nLeafP, nn, tP, tdP, hp0)
  q := (((sc + R) - X) - hp) / 4
  K := combP(descP, tdP, tdP + capN, tdP + 2 * capN, tdP + 3 * capN, hp + 3 * q, hp, hp + q,
    hp + 2 * q)
  r := outP(hp, hp + q, K, hp + 2 * q, sc)
  return r
}

set_option maxHeartbeats 2000000 in
/-- **Main Lemma 4.8 as a stage**, with the constant `5000`. -/
theorem ml48Wrap_meets {w : ℕ} {p : Program} {f convP combP outP : ℕ}
    (hp : p.procs[f]? = some (ml48Wrap convP combP outP))
    (hconv : Meets w p convP ((ml48ConvSpec w).withCost fun x _ =>
      300 * ml48Sum x.S x.tds x.S.nodeNext + 120 * x.S.nodeNext + 40))
    (hcomb : Meets w p combP ((combineMainSpec w).withCost fun x _ =>
      combineMainCost x.S x.tds))
    (hout : Meets w p outP ((ml48OutSpec w).withCost fun x _ =>
      80 * x.1.bags.length + 30 * start (cliqBags x.1) x.1.bags.length +
        50 * x.1.treeEdges.length + 100)) :
    Meets w p f ((ml48Spec w 5000).withCost fun x _ => ml48Bound 5000 x) := by
  sep_enter ⟨G, PG, L, k, S, tds, R⟩ with hk h3 hpre hAd hU hTAd htP hBR hsc
  obtain ⟨hN, hPGv, hn0, hverts, hadjG, hcapVG, hVA, hSm, hT⟩ := id hpre
  have hV := hVA.1
  have hcs : S.capSum = 6 * S.capN := hU.capSum_eq
  obtain ⟨hU1, hU2, hU3, hU4, hU5⟩ := hU
  have hnn := hV.nodeNext_le
  have hte1 := hV.teNext_pos
  have hteN := hV.teNext_le
  have hw : 1 < 2 ^ w := by have := hAd.descP; wr_omega
  have hTn : tlSum S tds S.nodeNext ≤ tlSum S tds S.capN := tlSum_mono _ _ hnn
  have hSum : ml48Sum S tds S.nodeNext ≤ 4 * tlSum S tds S.capN :=
    (ml48Sum_le S tds S.nodeNext).trans (by wr_omega)
  have hB : ml48Bound 5000 ⟨G, PG, L, k, S, tds, R⟩ =
      5000 * ((k + G.rank + 1) * (G.size + 1) + tlSum S tds S.capN) := rfl
  -- The addresses of the store, from its descriptor and header.
  have hdl : L.descList.length = 23 := rfl
  have hd0 : L.descList[0] = L.hdrP := rfl
  have hd2 : L.descList[2] = L.nActiveP := rfl
  have hd3 : L.descList[3] = L.nIsLeafP := rfl
  sep_apply (sbdAssn_unfold L S)
  iterate 8 sep_step
  obtain rfl : hdrP = L.hdrP := hhdrP.trans hd0
  obtain rfl : nActP = L.nActiveP := hnActP.trans hd2
  obtain rfl : nLeafP = L.nIsLeafP := hnLeafP.trans hd3
  obtain rfl : nn = S.nodeNext := hnn_1
  sep_apply (sbdAssn_unfold L S).symm
  -- The sizes, in terms of `T = tlSum S tds capN`, `capN` and `(k + rank + 1) (‖G‖ + 1)`.
  have hpre48 := ml48_combinePre hp0 hk h3 hpre
  have hcost := combineMainCost_le hpre48
  have htd : combineIntSum S (fun t => (ml48TDs S tds hp0 t).tdSize) S.nodeNext ≤
      tlSum S tds S.capN :=
    (ml48_intSum_le S tds hp0 TorsoTDData.tdSize 1 ml48_tdSize_le _).trans (by wr_omega)
  have hneed : combineCliqTankNeed S (ml48TDs S tds hp0) S.nodeNext ≤
      2 * tlSum S tds S.capN :=
    (ml48_intSum_le S tds hp0 TorsoTDData.cliqNeed 2 ml48_cliqNeed_le _).trans (by wr_omega)
  have hoff : combineOffAt S (ml48TDs S tds hp0) S.nodeNext ≤ tlSum S tds S.capN :=
    (ml48_intSum_le S tds hp0 (fun T => T.Dt.k) 1 ml48_k_le _).trans (by wr_omega)
  have hbw : combineTorsoBagWords S (ml48TDs S tds hp0) S.nodeNext ≤ tlSum S tds S.capN :=
    (ml48_intSum_le S tds hp0 (fun T => start (cliqBags T.Dt) T.Dt.k) 1 ml48_bw_le _).trans
      (by wr_omega)
  have hec : combineTorsoEdgeCount S (ml48TDs S tds hp0) S.nodeNext ≤ tlSum S tds S.capN :=
    (ml48_intSum_le S tds hp0 (fun T => T.Dt.treeEdges.length) 1 ml48_te_le _).trans (by wr_omega)
  have hiTE := ml48_intTE_le S S.teNext
  have hadh := ml48_adh_le_cost S (ml48TDs S tds hp0)
  have hON : combineOutNodes S (ml48TDs S tds hp0) ≤ tlSum S tds S.capN + S.capN := by
    unfold combineOutNodes; wr_omega
  have hOB : combineOutBagWords S (ml48TDs S tds hp0) ≤
      tlSum S tds S.capN + combineAdhBagWords S S.teNext := by
    unfold combineOutBagWords; wr_omega
  have hOE : combineOutEdgeCount S (ml48TDs S tds hp0) ≤ tlSum S tds S.capN + 2 * S.capN := by
    unfold combineOutEdgeCount; wr_omega
  -- Cut the scratch area.
  have hXR : X ≤ R := by wr_omega
  sep_apply (ml48_tank_pay sc hXR)
  sep_apply (ml48_tank_take sc (n := hR) (m := R - X) (by wr_omega))
  sep_apply (ml48_tank_take (sc + hR) (n := S.capN) (m := R - X - hR) (by wr_omega))
  sep_apply (ml48_tank_take (sc + hR + S.capN) (n := S.capN) (m := R - X - hR - S.capN)
    (by wr_omega))
  sep_apply (ml48_tank_take (sc + hR + S.capN + S.capN) (n := S.capN)
    (m := R - X - hR - S.capN - S.capN) (by wr_omega))
  sep_apply (ml48_tank_take (sc + hR + S.capN + S.capN + S.capN) (n := 2 * S.capN)
    (m := R - X - hR - S.capN - S.capN - S.capN) (by wr_omega))
  sep_apply (ml48_rep_split (sc + hR) hnn)
  have hrec := ml48_recOk hpre hTAd
  have hm1 : 5 * S.capN + ml48Sum S tds S.nodeNext ≤ R - X - hR := by wr_omega
  sep_apply (show Assn.tank (sc + hR + S.capN + S.capN + S.capN + 2 * S.capN)
      (R - X - hR - S.capN - S.capN - S.capN - 2 * S.capN) =
    Assn.tank hp0 (ml48Sum S tds S.nodeNext +
      (R - X - hR - 5 * S.capN - ml48Sum S tds S.nodeNext)) by congr 1 <;> wr_omega)
  have hlA := hV.len_nActive
  have hlL := hV.len_nIsLeaf
  have hA1 := hAd.nActiveP
  have hA2 := hAd.nIsLeafP
  sep_step from (⟨L, S, tds, R - X - hR - 5 * S.capN - ml48Sum S tds S.nodeNext⟩ : ML48ConvIn)
  sep_step
  -- Cut the rest into four quarters: the three output arrays of `combineMain`, and its tank.
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 = R - X - hR - 5 * S.capN - ml48Sum S tds S.nodeNext := ⟨_, rfl⟩
  sep_apply (show Assn.tank (hp0 + ml48Sum S tds S.nodeNext)
      (R - X - hR - 5 * S.capN - ml48Sum S tds S.nodeNext) = Assn.tank hp_1 r1 by
    rw [hhp_1, hr1])
  have hq1 : 4 * q ≤ r1 := by wr_omega
  have hq2 : r1 < 4 * q + 4 := by wr_omega
  have hqON : combineOutNodes S (ml48TDs S tds hp0) + 1 ≤ q := by wr_omega
  have hqOB : combineOutBagWords S (ml48TDs S tds hp0) ≤ q := by wr_omega
  have hqOE : 2 * combineOutEdgeCount S (ml48TDs S tds hp0) ≤ q := by wr_omega
  have hqN : combineCliqTankNeed S (ml48TDs S tds hp0) S.nodeNext ≤ r1 - 3 * q := by wr_omega
  sep_apply (ml48_tank_take hp_1 (n := q) (m := r1) (by wr_omega))
  sep_apply (ml48_tank_take (hp_1 + q) (n := q) (m := r1 - q) (by wr_omega))
  sep_apply (ml48_tank_take (hp_1 + q + q) (n := q) (m := r1 - q - q) (by wr_omega))
  sep_apply (show Assn.tank (hp_1 + q + q + q) (r1 - q - q - q) =
    Assn.tank (hp_1 + 3 * q) (combineCliqTankNeed S (ml48TDs S tds hp0) S.nodeNext +
      (r1 - 3 * q - combineCliqTankNeed S (ml48TDs S tds hp0) S.nodeNext)) by
    congr 1 <;> wr_omega)
  sep_apply (ml48_rep_split hp_1 hqON)
  sep_apply (ml48_rep_split (hp_1 + q) hqOB)
  sep_apply (ml48_rep_split (hp_1 + q + q) hqOE)
  -- The facts of the pre of `combineMain`.
  have hgm := hV.gMark_zero
  have hTDok : ∀ t < S.nodeNext, combineIsInt S t = true → (ml48TDs S tds hp0 t).AddrsOk w := by
    intro t ht hi
    rw [ml48_isInt] at hi
    rw [ml48TDs, ite_eq_left hi]
    obtain ⟨hvl, hE, -⟩ := hrec t ht hi
    apply ml48TD_addrsOk _ _ hvl hE
    have := ml48_area_end S tds ht hi
    wr_omega
  have hadhL : ∀ te, S.isActiveTE te →
      S.teAdhLen.getD te 0 ≤ (List.replicate S.capN 0).length := by
    intro te hte
    have := ml48_teAdhLen_le hV hte
    simp only [List.length_replicate]; wr_omega
  have hsA := ml48_sbdAddrs hAd
  have hONw : combineOutNodes S (ml48TDs S tds hp0) < 2 ^ w := by wr_omega
  have hOEw : hp_1 + 2 * q +
      (List.replicate (2 * combineOutEdgeCount S (ml48TDs S tds hp0)) 0).length < 2 ^ w := by
    simp only [List.length_replicate]; wr_omega
  sep_step from (⟨G, PG, k, L, S, ml48TDs S tds hp0, List.replicate S.capN 0,
    List.replicate S.capN 0, List.replicate (2 * S.capN) 0,
    r1 - 3 * q - combineCliqTankNeed S (ml48TDs S tds hp0) S.nodeNext,
    List.replicate (combineOutNodes S (ml48TDs S tds hp0) + 1) 0,
    List.replicate (combineOutBagWords S (ml48TDs S tds hp0)) 0,
    List.replicate (2 * combineOutEdgeCount S (ml48TDs S tds hp0)) 0⟩ : CombineMainIn)
  -- Write the output as `D'.encode` at `sc`.
  have hDk : D'.k = D'.bags.length := rfl
  have h6' : D'.bags.length = combineOutNodes S (ml48TDs S tds hp0) := h_6
  have h8' : start (cliqBags D') D'.bags.length = combineOutBagWords S (ml48TDs S tds hp0) := h_8
  have hte' : D'.treeEdges.length + 1 = D'.bags.length := TreeDecomp.treeEdges_length_succ h_1.1
  have henc := ml48_encode_length D'
  have hencR : D'.encode.length ≤ (List.replicate hR 0).length := by
    rw [List.length_replicate]; wr_omega
  have hYw : sc + (List.replicate hR 0).length < 2 ^ w := by
    rw [List.length_replicate]; wr_omega
  sep_step from ((D', List.replicate hR 0) : TreeDecomp × List ℕ)
  sep_apply (Assn.list_append sc D'.encode (List.drop D'.encode.length (List.replicate hR 0)))
  have hDR : D'.encode.length ≤ R := by wr_omega
  sep_run

end MinorDecomp
