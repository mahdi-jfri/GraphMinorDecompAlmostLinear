module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInit
public import MinorDecomp.Lean.TangleUnbrAlgoStarValid
import MinorDecomp.Wram.FastArithHook

/-!
# Semantic program contract for the initial star of Lemma 11.4

The entry forwards the source, empty destination, original label arrays,
and buffers to the composed initializer. Its input labels describe the
original hypergraph. The proved output semantics turn the initializer's
exact array postcondition into a stored decomposition with accurate
adhesions. The extra call takes constant time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipStarBuild (initP : ℕ)
    (srcDescP, descP, edgeP, m, labelP, n, singleP, vP, bP, mapP, hdr) {
  z := initP(srcDescP, descP, edgeP, m, labelP, n, singleP, vP, bP, mapP, hdr)
  return 0
}

/-- The fresh arrays and actual incidence labels ensure that the returned
store represents the original hypergraph, with accurate adhesions. -/
def connChipStarBuildSpec (w : ℕ) : Spec (HGraph ℕ ℕ × ConnChipStarInitIn) where
  pre := fun (G,x) args => ⌜connChipStarSemanticData G x⌝ * (connChipStarInitSpec w).pre x args
  post := fun (G,x) args result => ⨆ (edgeP : ℕ) (labelP : ℕ) (singleP : ℕ) (vP : ℕ) (bP : ℕ)
      (mapP : ℕ) (hdr : ℕ) (q : ConnChipStarLoopState),
    let y := x.loop
    ⌜args = [y.srcL.descP,y.L.descP,edgeP,y.m,labelP,x.vertexLabels.length,singleP,vP,bP,mapP,hdr] ∧
      result = 0 ∧ ConnChipStarLoopInv x.prepared q ∧ q.i = y.m ∧
      (x.result q).StructValid ∧ (x.result q).ValidAdh G⌝ *
    hgAssn y.srcL y.src * sbdAssn y.L (x.result q) *
    Assn.list edgeP x.edgeLabels * Assn.list labelP x.vertexLabels *
    Assn.list singleP [q.singleton] * Assn.list vP q.vertices * Assn.list bP q.boundary *
    Assn.list mapP q.mapped * (hdr ↦ q.vLen) * (hdr+1 ↦ q.bLen)

/-- The initial star is built with accurate stored semantics in linear time,
using the verified composed initializer and its actual incidence-label data. -/
theorem connChipStarBuild_meets {w : ℕ} {prog : Program} {f initP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarBuild initP))
    (hinit : Meets w prog initP ((connChipStarInitSpec w).withCost fun x _ =>
      2000 * x.loop.src.toHGraph.size + 550 * x.loop.m + 60 * x.vertexLabels.length + 2300)) :
    Meets w prog f ((connChipStarBuildSpec w).withCost fun x _ =>
      2000 * x.2.loop.src.toHGraph.size + 550 * x.2.loop.m + 60 * x.2.vertexLabels.length + 2400) := by
  sep_enter ⟨G,x⟩
  have hd : connChipStarSemanticData G x := by assumption
  sep_step from x
  have hInv : ConnChipStarLoopInv x.prepared q := by assumption
  have hqi : q.i = x.loop.m := by assumption
  have hfinal : (x.result q).StructValid := by assumption
  have hsemantic := x.result_validAdh_of_data hd hInv hqi hfinal
  refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
  sep_exists edgeP, labelP, singleP, vP, bP, mapP, hdr, q
  simp only [Expr.size]
  wr_omega

end MinorDecomp
