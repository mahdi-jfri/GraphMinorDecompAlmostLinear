module

public import MinorDecomp.Wall.FlatTransAlgoSelectPair
public import MinorDecomp.Wram.ComponentsOff
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Computing components and selecting their attachment pair

The disjoint extension search in GSW Lemma 7.1 computes the
components outside the barrier. Their boundary rows feed the verified
attachment selector. The four tables reserve one slot per graph vertex,
while the selector uses only the prefix indexed by actual components.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-- Compute the barrier components and select independent boundary terminals. -/
wram_def flatComponentSelect (compP selectP : ℕ)
    (o, nb, n, mx, labels, blocked, cols, h, lp, hp, lv, hv, pair, cp) {
  count := compP(o, nb, n, mx, h)
  mem[cp] := count
  found := selectP(h + n, h + n + n + 1, labels, blocked,
    lp, hp, lv, hv, count, cols, pair)
  return found
}

/-- The native component certificate and attachment extrema refer to the same
boundary rows. The count is stored separately from the selected-component
return value. Unused table suffixes remain owned. -/
def flatComponentSelectSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, barrier, labels, columns) args =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ),
    ⌜args = [o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp] ∧
      G.IsValid ∧ barrier.length = G.n ∧ labels.length = G.n ∧ 0 < columns.length ∧
      columns.length + 1 < 2 ^ w ∧ (∀ v < G.n, labels.getD v 0 ≤ columns.length) ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o nb G.n (incNbrList G) * Assn.list mx barrier *
    Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.tank h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) *
    Assn.block lp G.n * Assn.block hp G.n * Assn.block lv G.n * Assn.block hv G.n *
    Assn.block pair 2 * Assn.block cp 1
  post := fun (G, barrier, labels, columns) args found =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (labelPtr : ℕ) (blockPtr : ℕ) (h : ℕ)
      (lp : ℕ) (hp : ℕ) (lv : ℕ) (hv : ℕ) (pair : ℕ) (cp : ℕ)
      (count : ℕ) (componentLabels : List ℕ) (rows : ℕ → List ℕ)
      (low : List ℕ) (high : List ℕ) (lowSite : List ℕ) (highSite : List ℕ),
    ⌜args = [o, nb, G.n, mx, labelPtr, blockPtr, columns.length, h, lp, hp, lv, hv, pair, cp] ∧
      IsCompOff G (markSet barrier) count componentLabels rows ∧ start rows count ≤ G.m + G.m ∧
      FlatExtremaRep count columns.length (flatAllAttachmentTrace labels columns rows count)
        low high lowSite highSite ∧ found ≤ count ∧
      (found < count → low.getD found 0 + 1 < high.getD found 0) ∧
      (∀ j < found, high.getD j 0 ≤ low.getD j 0 + 1)⌝ *
    Assn.adj o nb G.n (incNbrList G) * Assn.list mx barrier *
    Assn.list labelPtr labels * Assn.list blockPtr columns *
    Assn.list h componentLabels *
    Assn.adj (h + G.n) (h + G.n + G.n + 1) count rows *
    Assn.block (h + G.n + (count + 1)) (G.n - count) *
    Assn.block (h + G.n + G.n + 1 + start rows count) (G.m + G.m - start rows count) *
    Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
    Assn.list lp low * Assn.block (lp + count) (G.n - count) *
    Assn.list hp high * Assn.block (hp + count) (G.n - count) *
    Assn.list lv lowSite * Assn.block (lv + count) (G.n - count) *
    Assn.list hv highSite * Assn.block (hv + count) (G.n - count) *
    Assn.list pair [if found < count then lowSite.getD found 0 else 0,
      if found < count then highSite.getD found 0 else 0] * (cp ↦ count)

/-- Component construction and attachment selection together have linear cost. -/
theorem flatComponentSelect_meets {w : ℕ} {p : Program} {f compP selectP : ℕ}
    (hproc : p.procs[f]? = some (flatComponentSelect compP selectP))
    (hcomp : Meets w p compP ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m))
    (hselect : Meets w p selectP ((flatSelectAttachmentPairSpec w).withCost fun x _ =>
      180 * start x.2.2.1 x.2.2.2.1 + 260 * x.2.2.2.1 + 550)) :
    Meets w p f ((flatComponentSelectSpec w).withCost fun x _ =>
      600 * x.1.n + 600 * x.1.m + 1000) := by
  sep_enter ⟨G, barrier, labels, columns⟩ with hG hbar hlabels hcols hfit hcap hspace hw
  sep_step from (G, barrier, 0)
  simp only [compOffAssn]
  sep_apply Assn.block_succ cp 0
  simp only [Assn.block_zero]
  sep_step
  have hc : count ≤ G.n := h_1.2.1
  have hsplit (base : ℕ) : Assn.block base G.n =
      Assn.block base count * Assn.block (base + count) (G.n - count) := by
    simpa only [Nat.add_sub_of_le hc] using Assn.block_add base count (G.n - count)
  sep_apply hsplit lp
  sep_apply hsplit hp
  sep_apply hsplit lv
  sep_apply hsplit hv
  have hrows : ∀ c < count, ∀ v ∈ N c, v < labels.length ∧
      labels.getD v 0 ≤ columns.length := by
    intro c hc v hv
    have hvn := ((h_1.2.2.2.2.2.2.2 c hc).2 v).mp hv
    exact ⟨hlabels.symm ▸ hvn.1, hcap v hvn.1⟩
  have hnb : h + G.n + G.n + 1 + start N count < 2 ^ w := by wr_omega
  sep_step from (labels, columns, N, count, columns.length)
  dsimp only [compOffCost]
  sep_run

/-- One module computes native barrier components and selects their attachments. -/
def flatComponentSelectMod : Module String :=
  ⟨[("flat_component_select", fun idx => flatComponentSelect
      (idx "compOff") (idx "flat_select_attachment_pair"))] ++
    compOffMod.procs ++ flatSelectPairMod.procs⟩

/-- Every placing program implements component construction and selection in
`600n + 600m + 1000` steps. -/
theorem flatComponentSelectMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : flatComponentSelectMod.Placed p idx) :
    Meets w p (idx "flat_component_select")
      ((flatComponentSelectSpec w).withCost fun x _ =>
        600 * x.1.n + 600 * x.1.m + 1000) := by
  have hc : compOffMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hs : flatSelectPairMod.Placed p idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  apply flatComponentSelect_meets
  · exact hp.get (n := "flat_component_select")
      (b := fun idx => flatComponentSelect (idx "compOff") (idx "flat_select_attachment_pair"))
      (by first | mem_step | simp [flatComponentSelectMod])
  · apply compOff_meets hw
    · exact hc.get (n := "compOff") (b := fun idx => compOff (idx "compOffLoop"))
        (by first | mem_step | simp [compOffMod])
    · apply compOffLoop_meets hw
      · exact hc.get (n := "compOffLoop") (b := fun idx => compOffLoop (idx "compOffBfs"))
          (by first | mem_step | simp [compOffMod])
      · apply compOffBfs_meets hw
        · exact hc.get (n := "compOffBfs") (b := fun idx => compOffBfs (idx "compOffScan"))
            (by first | mem_step | simp [compOffMod])
        · exact compOffScan_meets hw (hc.get (n := "compOffScan")
            (b := fun _ => compOffScan) (by first | mem_step | simp [compOffMod]))
  · exact flatSelectPairMod_meets hs

/-- Component selection has no random instructions and has distinct procedure names. -/
theorem flatComponentSelectMod_deterministic :
    flatComponentSelectMod.NoRand ∧ flatComponentSelectMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hs
    · rcases List.mem_append.mp hl with hm | hc
      · simp only [List.mem_singleton] at hm
        subst pair
        simp [flatComponentSelect, Stmt.NoRand]
      · exact compOffMod_noRand pair hc idx
    · exact flatSelectPairMod_deterministic.1 pair hs idx
  · decide

end

end MinorDecomp.Wall
