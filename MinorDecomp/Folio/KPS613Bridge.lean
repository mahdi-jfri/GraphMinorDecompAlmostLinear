/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.RowsOrCliqueDefs
import MinorDecomp.Folio.Preserver
import MinorDecomp.Wram.FastArithHook

/-!
# Bridge from `[KPS, Lemma 6.13]` (`kps_lemma_6_13`) to `KPSLemma613Statement`

Packages `kps_lemma_6_13` and `computable_folioPreserverBound` (`MinorDecomp/Folio/Preserver.lean`)
into `KPSLemma613Statement` (`MinorDecomp/Folio/RowsOrCliqueDefs.lean`), discharging the
bounded-order folio-preserving replacement hypothesis of the rows-or-clique step of Lemma 14.1
(`RowsOrClique.lean` and its Word-RAM assembly).
-/

namespace MinorDecomp

/-- **`[KPS, Lemma 6.13]` (Bounded-order folio-preserving replacement, `KPSLemma613Statement`)**,
proved from `kps_lemma_6_13` and `computable_folioPreserverBound`
(`MinorDecomp/Folio/Preserver.lean`). -/
public theorem kpsLemma613Statement : KPSLemma613Statement := by
  refine ⟨fun x => folioPreserverBound x.1 x.2, computable_folioPreserverBound, ?_⟩
  intro G X hnd d hG hX
  obtain ⟨H, hS, hge, hle, _, _, hfol⟩ := kps_lemma_6_13 hG hnd hX d
  exact ⟨H, hS.1, hge, hle, hfol⟩

end MinorDecomp
