module

public import MinorDecomp.Lean.TangleUnbrAlgoStarLoopDefs
import MinorDecomp.Lean.SBDContractHelpers
import Mathlib.Tactic.ClearExcept
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Computing and installing all initial-star boundaries

The arena loop for Lemma 11.4 visits each source hyperedge once. It computes
its singleton boundary and installs that boundary both as a local arena edge
and as an adhesion in original vertex labels. The loop invariant records all
processed edges and adhesions. Credits count source incidences, giving linear
total cost rather than a rank times edge-count bound.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipStarLoop (boundaryP installP : ℕ)
    (srcDescP, dstDescP, ahP, alP, avP, anP, globP, m, singleP, vP, bP, mapP, hdr) {
  i := 0
  adh := 1
  len := 0
  while i < m {
    len := boundaryP(srcDescP, i, singleP, vP, bP, hdr)
    adh := installP(dstDescP, ahP, alP, avP, anP, globP, bP, mapP, adh, len)
    i := i + 1
  }
  return adh
}

set_option maxHeartbeats 600000 in
/-- The complete arena loop for the initial star of Lemma 11.4 has cost
linear in the source incidence work. -/
theorem connChipStarLoop_meets {w : ℕ} {prog : Program} {f boundaryP installP : ℕ}
    (hp : prog.procs[f]? = some (connChipStarLoop boundaryP installP))
    (hboundary : Meets w prog boundaryP ((connChipStarBoundarySpec w).withCost
      fun x _ => 220 * (x.2.1.toHGraph.inc x.2.2.1).card + 700))
    (hinstall : Meets w prog installP ((connChipStarInstallSpec w).withCost
      fun x _ => 400 * x.len + 400)) :
    Meets w prog f ((connChipStarLoopSpec w).withCost
      fun x _ => 2000 * x.src.toHGraph.size + 300) := by
  sep_enter x with hsrc hsrcE hS hA hE hnum hedges htot hadh hcapE hcapTE hcapV
    hcapI hcapA hw hbuf hd hvd hvm heh hiv hin hsp hvp hbp hmp hhdr
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hworkEq := connChipStarPrefixWork_eq_size x.src.toHGraph hsrcE
  sep_step
  sep_step
  sep_step
  sep_while (fun (q : ConnChipStarLoopState) =>
    (⟨[x.srcL.descP,x.L.hgL.descP,x.L.teAdhHeadP,x.L.teAdhLenP,x.L.aVertP,x.L.aNextP,
        x.L.vGlobP,x.m,singleP,vP,bP,mapP,hdr,q.i,q.S.adhNext,q.len],
      ConnChipStarLoopInv x q,
      2000 * (connChipStarPrefixWork x.src.toHGraph x.m -
        connChipStarPrefixWork x.src.toHGraph q.i) + 100,
      [hgAssn x.srcL x.src,hgAssn x.L.hgL q.S.hg,
       Assn.list x.L.teAdhHeadP q.S.teAdhHead,Assn.list x.L.teAdhLenP q.S.teAdhLen,
       Assn.list x.L.aVertP q.S.aVert,Assn.list x.L.aNextP q.S.aNext,
       Assn.list x.L.vGlobP q.S.vGlob,Assn.list singleP [q.singleton],
       Assn.list vP q.vertices,Assn.list bP q.boundary,Assn.list mapP q.mapped,
       hdr ↦ q.vLen,(hdr+1) ↦ q.bLen]⟩ : SInv))
    (fun q => x.m-q.i)
    from ⟨x.S,0,0,x.vertices,x.boundary,x.mapped,scratch,a0,a1⟩
    with ⟨qS,qi,qlen,qvo,qbo,qmo,qsg,qvl,qbl⟩
  · dsimp only [ConnChipStarLoopInv] at hinv
    rcases hinv with ⟨hi,hI,hcN,hcTE,hcA,hcVG,hcV,hcE,hcI,hvg,hlvo,hlbo,hlmo,hframe⟩
    have hlt : qi < x.m := hcond
    have hsrcMem : qi ∈ x.src.toHGraph.edges := by rw [hsrcE]; exact Finset.mem_range.mpr hlt
    rcases hbuf qi hlt with ⟨hbV,hbB,hbM⟩
    have hnextSum := connChipStarAdhSum_mono x.src.toHGraph (Nat.succ_le_of_lt hlt)
    rw [connChipStarAdhSum_succ] at hnextSum
    have hworkMono := connChipStarPrefixWork_mono x.src.toHGraph (Nat.succ_le_of_lt hlt)
    have hworkNext := connChipStarPrefixWork_succ x.src.toHGraph qi
    have hlam := Finset.card_le_card (x.src.toHGraph.bd_singleton_subset qi)
    have haddr : x.L.AddrsOk qS w := hA.of_same_caps hcN hcTE hcA hcVG hcV hcE hcI
    have hqSV := hI.structural
    have hqNum := hI.numEdges
    have hqE := hI.edgeNext
    have hqInc := hI.incNext
    have hqTotal := hI.totalInc
    have hqCursor := hI.cursor
    sep_step from (x.srcL,x.src,qi,qvo,qbo)
    have hlen : len = x.src.toHGraph.lam {qi} := by assumption
    have hbd : (bs.take len).toFinset = x.src.toHGraph.bd {qi} := by rwa [hlen]
    have hbslen : bs.length = qbo.length := by assumption
    have hvlen : vs.length = qvo.length := by assumption
    have hlocal : ∀ v ∈ bs.take len, v < qS.hg.capV := by
      intro v hv
      have hvbd : v ∈ x.src.toHGraph.bd {qi} := hbd ▸ List.mem_toFinset.mpr hv
      have hvinc := x.src.toHGraph.bd_singleton_subset qi hvbd
      obtain ⟨he_lt,ha⟩ := hsrc.mem_edges_iff.mp hsrcMem
      change v ∈ ((x.src.eSlots qi).map fun s => x.src.incV.getD s 0).toFinset at hvinc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvinc)
      have hvlt := (((hsrc.eSLL qi (lt_of_lt_of_le he_lt hsrc.edgeNext_le)).1 ha).2.2.2 s hs).2
      wr_omega
    have hdeg : ∀ v < qS.hg.capV, qS.hg.vDeg.getD v 0 + 1 < 2 ^ w := by
      intro v hv
      rw [hqSV.hg_valid.vDeg_eq_card_incEdges hv]
      have hcard : (qS.hg.toHGraph.incEdges v).card ≤ qi := by
        have hfilter := Finset.card_filter_le qS.hg.toHGraph.edges (fun e => v ∈ qS.hg.toHGraph.inc e)
        calc (qS.hg.toHGraph.incEdges v).card ≤ qS.hg.toHGraph.edges.card := hfilter
             _ = qi := by rw [hI.edges,Finset.card_range]
      wr_omega
    have hlenFit : len+1 < 2 ^ w := by wr_omega
    have hmapRoom : len ≤ qmo.length := by
      rw [hlen,hlmo]
      exact le_trans hlam hbM
    sep_step from (⟨x.L,qS,bs,qmo,len⟩ : ConnChipStarInstallIn)
    have hstate : (connChipStarInstalled qS hg aV aN slots len).StructValid := by assumption
    have hstep := connChipStarArenaInv_step hI hstate
      (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) hbd hlen (by assumption) (by assumption) (by assumption)
      (by assumption) (by rw [hqSV.len_teAdhHead,hcTE]; wr_omega)
      (by rw [hqSV.len_teAdhLen,hcTE]; wr_omega)
    have hnewV : hg.capV = qS.hg.capV := by assumption
    have hnewE : hg.capE = qS.hg.capE := by assumption
    have hnewI : hg.capI = qS.hg.capI := by assumption
    have hnewM : mapped.length = qmo.length := by assumption
    have hframe' :
        connChipStarInstalled qS hg aV aN slots len =
          connChipStarArenaUpdated x.S hg
            (qS.teAdhHead.set (qS.hg.edgeNext+1) (slots.headD 0))
            (qS.teAdhLen.set (qS.hg.edgeNext+1) len) aV aN (qS.adhNext+len) := by
      conv_lhs => rw [hframe]
      rfl
    have hnext : ConnChipStarLoopInv x
        ⟨connChipStarInstalled qS hg aV aN slots len,qi+1,len,vs,bs,mapped,qi,vLen,len⟩ := by
      dsimp only [ConnChipStarLoopInv]
      exact ⟨by wr_omega,hstep,hcN,hcTE,hcA,hcVG,hnewV.trans hcV,hnewE.trans hcE,
        hnewI.trans hcI,hvg,hvlen.trans hlvo,hbslen.trans hlbo,hnewM.trans hlmo,hframe'⟩
    have hresult : adh = qS.adhNext + len := by assumption
    have hadh_eq : adh = (connChipStarInstalled qS hg aV aN slots len).adhNext := hresult
    change x.src.toHGraph.lam {qi} ≤ (x.src.toHGraph.inc qi).card at hlam
    clear * - hnext hworkMono hworkNext hlam hlen hresult hadh_eq hlt hw hcapE
    sep_step
    sep_exists ⟨connChipStarInstalled qS hg aV aN slots len,qi+1,len,vs,bs,mapped,qi,vLen,len⟩
  · have hi : qi ≤ x.m := hinv.1
    have heq : qi = x.m := by wr_omega
    clear * - hinv heq
    refine SE.ret (EvalsTo.reg 14) rfl rfl ?_
    sep_exists singleP, vP, bP, mapP, hdr, ⟨qS,qi,qlen,qvo,qbo,qmo,qsg,qvl,qbl⟩
    simp [heq,Expr.size]
  · exact ⟨Nat.zero_le _,connChipStarArenaInv_initial hS hE hnum hedges htot hadh,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end MinorDecomp
