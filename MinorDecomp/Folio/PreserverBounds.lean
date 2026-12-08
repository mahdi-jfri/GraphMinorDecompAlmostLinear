module

public import MinorDecomp.Folio.PreserverShrink
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Order and clique-minor bounds for minimal folio preservers (Parts A & B of `[KPS, Lemma 6.13]`)
-/

namespace MinorDecomp

@[expose] public section

/-! ## Section 3: Part A — Bounded treewidth implies bounded order (`[KPS, Claims 6.14–6.15]`) -/

/-- Explicit computable upper bound on the number of `(bag size, named adjacency, detail-δ folio)`
signatures for bags of size `≤ w' + 1`. -/
def sigBound (w' δ : ℕ) : ℕ :=
  let M := w' + 1 + δ
  let R := (M + 1) ^ (w' + 2) * 2 ^ (M * M)
  (w' + 2) * 2 ^ ((w' + 1) * (w' + 1)) * 2 ^ R

/-- Explicit computable order bound for a vertex-minimal simple `(Finset.range k, δ)`-folio
preserver of treewidth at most `w`. -/
def twPreserverBound (k w δ : ℕ) : ℕ :=
  (w + k + 1) * 2 ^ sigBound (w + k) δ

theorem primrec_sigBound : Primrec₂ sigBound := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := by
    have h1 : Primrec (Nat.unpaired (· ^ ·)) := Primrec.nat_iff.mpr Nat.Primrec.pow
    exact (h1.comp Primrec.encode).of_eq fun ⟨a, b⟩ => by
      simp [Nat.unpaired, Encodable.encode, Encodable.encodeSigma]
  have hM : Primrec₂ (fun w' δ : ℕ => w' + 1 + δ) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd
  have hR : Primrec₂ (fun w' δ : ℕ =>
      (w' + 1 + δ + 1) ^ (w' + 2) * 2 ^ ((w' + 1 + δ) * (w' + 1 + δ))) :=
    Primrec.nat_mul.comp
      (hpow.comp (Primrec.nat_add.comp hM (Primrec.const 1))
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
      (hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp hM hM))
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
      (hpow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
          (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))))
    (hpow.comp (Primrec.const 2) hR)

theorem primrec_twPreserverBound :
    Primrec fun x : ℕ × ℕ × ℕ => twPreserverBound x.1 x.2.1 x.2.2 := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := by
    have h1 : Primrec (Nat.unpaired (· ^ ·)) := Primrec.nat_iff.mpr Nat.Primrec.pow
    exact (h1.comp Primrec.encode).of_eq fun ⟨a, b⟩ => by
      simp [Nat.unpaired, Encodable.encode, Encodable.encodeSigma]
  have hwk : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 + x.1 :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have hsig : Primrec fun x : ℕ × ℕ × ℕ => sigBound (x.2.1 + x.1) x.2.2 :=
    primrec_sigBound.comp hwk (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_mul.comp
    (Primrec.nat_add.comp hwk (Primrec.const 1))
    (hpow.comp (Primrec.const 2) hsig)

/-- Concrete finite signature type for a bag of size `≤ w' + 1`:
`m ≤ w' + 1`, `adj : Fin (w' + 1) → Fin (w' + 1) → Bool`, and a boolean predicate over all
concrete `(n ≤ M, adj on Fin M, owner : Fin (w' + 1) → Fin (M + 1))` row codes. -/
abbrev BagSig (w' δ : ℕ) : Type :=
  Fin (w' + 2) ×
  (Fin (w' + 1) → Fin (w' + 1) → Bool) ×
  ((Fin (w' + 1 + δ + 1) × (Fin (w' + 1 + δ) → Fin (w' + 1 + δ) → Bool) ×
    (Fin (w' + 1) → Fin (w' + 1 + δ + 1))) → Bool)

private lemma card_bagSig (w' δ : ℕ) : Fintype.card (BagSig w' δ) = sigBound w' δ := by
  unfold BagSig sigBound
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have h1 : (2 ^ (w' + 1)) ^ (w' + 1) = 2 ^ ((w' + 1) * (w' + 1)) := by
    rw [← pow_mul]
  have h2 : (2 ^ (w' + 1 + δ)) ^ (w' + 1 + δ) = 2 ^ ((w' + 1 + δ) * (w' + 1 + δ)) := by
    rw [← pow_mul]
  have h3 : (w' + 1 + δ + 1) * (2 ^ ((w' + 1 + δ) * (w' + 1 + δ)) * (w' + 1 + δ + 1) ^ (w' + 1)) =
      (w' + 1 + δ + 1) ^ (w' + 2) * 2 ^ ((w' + 1 + δ) * (w' + 1 + δ)) := by
    rw [show w' + 2 = (w' + 1) + 1 by omega, pow_succ]; ring
  rw [h1, h2, h3, mul_assoc]

/-- Decode a concrete row code on `Finset.range m` (`m ≤ w' + 1`) into a `Row (Finset.range m)`. -/
private def decodeCodeRow {w' δ m : ℕ} (hm : m ≤ w' + 1)
    (code : Fin (w' + 1 + δ + 1) × (Fin (w' + 1 + δ) → Fin (w' + 1 + δ) → Bool) ×
      (Fin (w' + 1) → Fin (w' + 1 + δ + 1))) : Row (Finset.range m) :=
  let n := code.1.1
  let efn := code.2.1
  let own := code.2.2
  { n := n
    graph :=
      { Adj := fun u v => u ≠ v ∧ (efn ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ || efn ⟨v.1, by omega⟩ ⟨u.1, by omega⟩) = true
        symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, by rwa [Bool.or_comm]⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    label := fun u => (Finset.range m).filter fun i =>
      if hi : i < w' + 1 then (own ⟨i, hi⟩).1 = u.1 else false
    label_subset := fun _ => Finset.filter_subset _ _
    label_disjoint := fun u v huv => by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
      have hi : i < w' + 1 := by omega
      simp only [hi, ↓reduceDIte] at hi1 hi2
      exact huv (Fin.ext (hi1.2.symm.trans hi2.2)) }

/-- Every `R : Row (Finset.range m)` of detail `≤ δ` (`m ≤ w' + 1`) is isomorphic fixing names to
`decodeCodeRow hm code` for some `code`. -/
private lemma exists_code_rowEquiv {w' δ m : ℕ} (hm : m ≤ w' + 1)
    (R : Row (Finset.range m)) (hdet : R.detail ≤ δ) :
    ∃ code, RowEquiv R (decodeCodeRow (δ := δ) hm code) := by
  classical
  have hRn : R.n ≤ w' + 1 + δ := by
    have := R.card_le_of_detail_le hdet; rw [Finset.card_range] at this; omega
  let efn : Fin (w' + 1 + δ) → Fin (w' + 1 + δ) → Bool := fun a b =>
    if ha : a.1 < R.n then if hb : b.1 < R.n then decide (R.graph.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) else false else false
  let own : Fin (w' + 1) → Fin (w' + 1 + δ + 1) := fun i =>
    if h : ∃ u : Fin R.n, i.1 ∈ R.label u then ⟨h.choose.1, by have := h.choose.2; omega⟩
    else ⟨R.n, by omega⟩
  let code : Fin (w' + 1 + δ + 1) × (Fin (w' + 1 + δ) → Fin (w' + 1 + δ) → Bool) ×
      (Fin (w' + 1) → Fin (w' + 1 + δ + 1)) := (⟨R.n, by omega⟩, efn, own)
  let iso : R.graph ≃g (decodeCodeRow (δ := δ) hm code).graph :=
    { toEquiv := Equiv.refl (Fin R.n)
      map_rel_iff' := fun {u v} => by
        change (u ≠ v ∧ (efn ⟨u.1, _⟩ ⟨v.1, _⟩ || efn ⟨v.1, _⟩ ⟨u.1, _⟩) = true) ↔ R.graph.Adj u v
        simp only [efn, u.2, v.2, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, h | h⟩
          · exact h
          · exact h.symm
        · intro h; exact ⟨h.ne, Or.inl h⟩ }
  refine ⟨code, ⟨{
    toGraphIso := iso
    map_label := fun u => by
      ext i
      simp only [decodeCodeRow, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨him, hcond⟩
        have hiw : i < w' + 1 := by omega
        simp only [hiw, ↓reduceDIte] at hcond
        have hcond' : (own ⟨i, hiw⟩).1 = u.1 := hcond
        dsimp only [own] at hcond'
        split_ifs at hcond' with hex
        · have hu_eq : hex.choose = u := Fin.ext hcond'
          exact hu_eq ▸ hex.choose_spec
        · exfalso; change R.n = u.1 at hcond'; have := u.2; omega
      · intro hi
        have him : i < m := Finset.mem_range.mp (R.label_subset u hi)
        have hiw : i < w' + 1 := by omega
        refine ⟨him, ?_⟩
        simp only [hiw, ↓reduceDIte]
        change (own ⟨i, hiw⟩).1 = u.1
        have hex : ∃ v : Fin R.n, i ∈ R.label v := ⟨u, hi⟩
        dsimp only [own]
        simp only [hex, ↓reduceDIte]
        have hchoose : hex.choose = u := by
          by_contra hne
          exact Finset.disjoint_left.mp (R.label_disjoint _ _ hne) hex.choose_spec hi
        exact congrArg Fin.val hchoose }⟩⟩

/-- Signature of `(H, B, S)` where `S ⊆ B` and `S.card ≤ w' + 1`. -/
private noncomputable def bagSigOf (H : Graph) {B S : Finset ℕ} (hSB : S ⊆ B)
    {w' δ : ℕ} (hm : S.card ≤ w' + 1) : BagSig w' δ := by
  classical
  let LS := S.sort (· ≤ ·)
  let LB := B.sort (· ≤ ·)
  let P := induceSorted H B
  have hLS_len : LS.length = S.card := S.length_sort (· ≤ ·)
  have hLS_nd : LS.Nodup := S.sort_nodup (· ≤ ·)
  have hLB_getD : ∀ v ∈ B, LB.getD (LB.idxOf v) 0 = v := fun v hv => by
    have hmB := (B.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LB 0 (List.idxOf_lt_length_of_mem hmB)]; exact List.getElem_idxOf _
  have hinj : Set.InjOn (fun i => LB.idxOf (LS.getD i 0)) (Finset.range S.card : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have ha' : a < S.card := Finset.mem_range.mp ha
    have hb' : b < S.card := Finset.mem_range.mp hb
    have haL : a < LS.length := hLS_len.symm ▸ ha'
    have hbL : b < LS.length := hLS_len.symm ▸ hb'
    have hua : LS.getD a 0 ∈ B := hSB (by rw [List.getD_eq_getElem LS 0 haL]; exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem haL))
    have hub : LS.getD b 0 ∈ B := hSB (by rw [List.getD_eq_getElem LS 0 hbL]; exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hbL))
    have heq' : LS.getD a 0 = LS.getD b 0 := by
      have h := congrArg (fun idx => LB.getD idx 0) heq
      rwa [hLB_getD _ hua, hLB_getD _ hub] at h
    rw [List.getD_eq_getElem LS 0 haL, List.getD_eq_getElem LS 0 hbL] at heq'
    exact (List.Nodup.getElem_inj_iff hLS_nd).mp heq'
  exact
    (⟨S.card, by omega⟩,
     fun a b => decide (a.1 < S.card ∧ b.1 < S.card ∧ H.adj.Adj (LS.getD a.1 0) (LS.getD b.1 0)),
     fun code =>
       let R := decodeCodeRow (δ := δ) hm code
       decide (R.detail ≤ δ ∧ (R.map (fun i => LB.idxOf (LS.getD i 0)) hinj).HasModel P))

/-- Two nodes with equal `bagSigOf` have equal bag sizes, matching named adjacencies, and matching
detail-`δ` folios, so if one has strictly fewer vertices than the other, `minimalPreserver_separation_le`
contradicts vertex-minimality! -/
private lemma bagSigOf_eq_implies_card_le {G₀ H : Graph} {k δ w' : ℕ}
    (hmin : IsMinimalPreserver G₀ k δ H)
    {A₁ B₁ S₁ B₂ S₂ : Finset ℕ}
    (hsep₁ : H.IsSeparation A₁ B₁) (hS₁ : S₁ = A₁ ∩ B₁) (hkA₁ : Finset.range k ⊆ A₁)
    (hSB₁ : S₁ ⊆ B₁) (hSB₂ : S₂ ⊆ B₂)
    (hm₁ : S₁.card ≤ w' + 1) (hm₂ : S₂.card ≤ w' + 1)
    (hsig : bagSigOf (δ := δ) H hSB₁ hm₁ = bagSigOf (δ := δ) H hSB₂ hm₂) :
    B₁.card ≤ B₂.card := by
  classical
  have hcard_eq : S₁.card = S₂.card := by
    have := congrArg (fun x => x.1.1) hsig
    simpa [bagSigOf] using this
  have hadj_eq : ∀ i < S₁.card, ∀ j < S₁.card,
      H.adj.Adj ((S₁.sort (· ≤ ·)).getD i 0) ((S₁.sort (· ≤ ·)).getD j 0) ↔
      H.adj.Adj ((S₂.sort (· ≤ ·)).getD i 0) ((S₂.sort (· ≤ ·)).getD j 0) := by
    intro i hi j hj
    have hi2 : i < S₂.card := hcard_eq ▸ hi
    have hj2 : j < S₂.card := hcard_eq ▸ hj
    have h := congrFun (congrFun (congrArg (fun x => x.2.1) hsig) ⟨i, by omega⟩) ⟨j, by omega⟩
    dsimp only [bagSigOf] at h
    simp only [hi, hj, hi2, hj2, true_and, decide_eq_decide] at h
    exact h
  -- Relabel `induceSorted H B₂` so `S₂` sits at `0 .. S₂.card - 1` (in sorted order of `S₂`)!
  let P₂_raw := induceSorted H B₂
  let LB₂ := B₂.sort (· ≤ ·)
  let LS₂ := S₂.sort (· ≤ ·)
  let X₂ : List ℕ := (List.range S₂.card).map fun i => LB₂.idxOf (LS₂.getD i 0)
  have hLB₂_len : LB₂.length = B₂.card := B₂.length_sort (· ≤ ·)
  have hLS₂_len : LS₂.length = S₂.card := S₂.length_sort (· ≤ ·)
  have hLB₂_getD : ∀ v ∈ B₂, LB₂.getD (LB₂.idxOf v) 0 = v := fun v hv => by
    have hm := (B₂.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LB₂ 0 (List.idxOf_lt_length_of_mem hm)]; exact List.getElem_idxOf _
  have hLS₂_mem : ∀ i < S₂.card, LS₂.getD i 0 ∈ S₂ := fun i hi => by
    have hiL : i < LS₂.length := hLS₂_len.symm ▸ hi
    rw [List.getD_eq_getElem LS₂ 0 hiL]; exact (S₂.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL)
  have hX₂_nd : X₂.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [X₂, List.length_map, List.length_range] at hi hj
    simp only [X₂, List.getElem_map, List.getElem_range] at heq
    have h1 := hLB₂_getD _ (hSB₂ (hLS₂_mem i hi))
    have h2 := hLB₂_getD _ (hSB₂ (hLS₂_mem j hj))
    have heq' : LS₂.getD i 0 = LS₂.getD j 0 := by rw [← h1, ← h2, heq]
    have hiL : i < LS₂.length := hLS₂_len.symm ▸ hi
    have hjL : j < LS₂.length := hLS₂_len.symm ▸ hj
    rw [List.getD_eq_getElem LS₂ 0 hiL, List.getD_eq_getElem LS₂ 0 hjL] at heq'
    exact Fin.ext ((List.Nodup.getElem_inj_iff (S₂.sort_nodup (· ≤ ·))).mp heq')
  have hX₂_lt : ∀ v ∈ X₂, v < P₂_raw.n := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
    rw [induceSorted_n, ← hLB₂_len]
    exact List.idxOf_lt_length_of_mem ((B₂.mem_sort (· ≤ ·)).mpr (hSB₂ (hLS₂_mem i (List.mem_range.mp hi))))
  have hnorm := normalizeForNames_spec (induceSorted_isSimple H B₂).1 hX₂_nd hX₂_lt δ
  let P' := normalizeForNames P₂_raw X₂
  have hP'_n : P'.n = B₂.card := hnorm.2.1.trans (induceSorted_n H B₂)
  have hX₂_len : X₂.length = S₂.card := by simp [X₂]
  have hX₂_getD : ∀ i < S₂.card, X₂.getD i 0 = LB₂.idxOf (LS₂.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem X₂ 0 (by omega)]; simp [X₂]
  have hP'_adj : ∀ i < (A₁ ∩ B₁).card, ∀ j < (A₁ ∩ B₁).card,
      P'.adj.Adj i j ↔
        H.adj.Adj (((A₁ ∩ B₁).sort (· ≤ ·)).getD i 0) (((A₁ ∩ B₁).sort (· ≤ ·)).getD j 0) := by
    intro i hi j hj
    have hi1 : i < S₁.card := hS₁ ▸ hi
    have hj1 : j < S₁.card := hS₁ ▸ hj
    have hi2 : i < X₂.length := by omega
    have hj2 : j < X₂.length := by omega
    rw [hnorm.2.2.2.1 i hi2 j hj2, hX₂_getD i (by omega), hX₂_getD j (by omega), induceSorted_adj]
    have hli : LB₂.idxOf (LS₂.getD i 0) < B₂.card := by
      rw [← hLB₂_len]; exact List.idxOf_lt_length_of_mem ((B₂.mem_sort (· ≤ ·)).mpr (hSB₂ (hLS₂_mem i (by omega))))
    have hlj : LB₂.idxOf (LS₂.getD j 0) < B₂.card := by
      rw [← hLB₂_len]; exact List.idxOf_lt_length_of_mem ((B₂.mem_sort (· ≤ ·)).mpr (hSB₂ (hLS₂_mem j (by omega))))
    rw [hLB₂_getD _ (hSB₂ (hLS₂_mem i (by omega))), hLB₂_getD _ (hSB₂ (hLS₂_mem j (by omega)))]
    simp only [hli, hlj, true_and]
    rw [← hadj_eq i hi1 j hj1, hS₁]
  -- Match detail-`δ` folio of `P'` on `A₁ ∩ B₁` with `induceSorted H B₁` on `A₁ ∩ B₁`!
  have hLB₁_getD_self : ∀ v ∈ B₁, (B₁.sort (· ≤ ·)).getD ((B₁.sort (· ≤ ·)).idxOf v) 0 = v :=
    fun v hv => by
      have hm := (B₁.mem_sort (· ≤ ·)).mpr hv
      rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_of_mem hm)]; exact List.getElem_idxOf _
  let LS₁ := S₁.sort (· ≤ ·)
  have hLS₁_len : LS₁.length = S₁.card := S₁.length_sort (· ≤ ·)
  have hLS₁_nd : LS₁.Nodup := S₁.sort_nodup (· ≤ ·)
  have hLS₁_getD : ∀ v ∈ S₁, LS₁.getD (LS₁.idxOf v) 0 = v := fun v hv => by
    have hm := (S₁.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LS₁ 0 (List.idxOf_lt_length_of_mem hm)]; exact List.getElem_idxOf _
  have hinj_idx : Set.InjOn (fun v => LS₁.idxOf v) (S₁ : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have h := congrArg (fun idx => LS₁.getD idx 0) heq
    rwa [hLS₁_getD a ha, hLS₁_getD b hb] at h
  have hinj_B1_S1 : Set.InjOn (fun v => (B₁.sort (· ≤ ·)).idxOf v) (S₁ : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have h := congrArg (fun idx => (B₁.sort (· ≤ ·)).getD idx 0) heq
    rwa [hLB₁_getD_self a (hSB₁ ha), hLB₁_getD_self b (hSB₁ hb)] at h
  have hP'_folio_S₁ :
      folioVia P' S₁ (fun v => LS₁.idxOf v) hinj_idx δ =
      folioVia (induceSorted H B₁) S₁ (fun v => (B₁.sort (· ≤ ·)).idxOf v) hinj_B1_S1 δ := by
    rw [folioVia_eq_iff]
    intro R hdet
    have himg_idx : S₁.image (fun v => LS₁.idxOf v) = Finset.range S₁.card := by
      ext i; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [← hLS₁_len]; exact List.idxOf_lt_length_of_mem ((S₁.mem_sort (· ≤ ·)).mpr hv)
      · intro hi
        have hiL : i < LS₁.length := hLS₁_len.symm ▸ hi
        have hv : LS₁.getD i 0 ∈ S₁ := by
          rw [List.getD_eq_getElem LS₁ 0 hiL]; exact (S₁.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL)
        exact ⟨LS₁.getD i 0, hv, by rw [List.getD_eq_getElem LS₁ 0 hiL]; exact List.Nodup.idxOf_getElem hLS₁_nd i hiL⟩
    let R_rng : Row (Finset.range S₁.card) :=
      { n := R.n
        graph := R.graph
        label := fun u => (R.label u).image fun v => LS₁.idxOf v
        label_subset := fun u => by rw [← himg_idx]; exact Finset.image_subset_image (R.label_subset u)
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨b, hb, heq⟩
          have hab := hinj_idx (R.label_subset v hb) (R.label_subset u ha) heq
          subst hab; exact Finset.disjoint_left.mp (R.label_disjoint u v huv) ha hb }
    have hR_rng_det : R_rng.detail ≤ δ := by
      have : R_rng.detail = R.detail := by unfold Row.detail; congr 1; ext u; simp [R_rng]
      omega
    obtain ⟨code, hcode⟩ := exists_code_rowEquiv (δ := δ) hm₁ R_rng hR_rng_det
    -- Use `bagSigOf` equality at `code`!
    have hcode_eq := congrFun (congrArg (fun x => x.2.2) hsig) code
    dsimp only [bagSigOf] at hcode_eq
    have hcode_det : (decodeCodeRow (δ := δ) hm₁ code).detail ≤ δ := by
      have : (decodeCodeRow (δ := δ) hm₁ code).detail = R_rng.detail := by
        rcases hcode with ⟨e⟩; exact e.detail_eq.symm
      omega
    have hcode_det₂ : (decodeCodeRow (δ := δ) hm₂ code).detail ≤ δ := by
      have hsame : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ w' + 1) (h2 : m₂ ≤ w' + 1), m₁ = m₂ →
          (decodeCodeRow (δ := δ) h1 code).detail = (decodeCodeRow (δ := δ) h2 code).detail := by
        rintro m _ _ _ rfl; rfl
      rw [← hsame _ _ hm₁ hm₂ hcard_eq]; exact hcode_det
    have hinj_LB₂_S₂ : Set.InjOn (fun i => LB₂.idxOf (LS₂.getD i 0)) (Finset.range S₂.card : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have h := congrArg (fun idx => LB₂.getD idx 0) heq
      rw [hLB₂_getD _ (hSB₂ (hLS₂_mem a ha')), hLB₂_getD _ (hSB₂ (hLS₂_mem b hb'))] at h
      have haL : a < LS₂.length := hLS₂_len.symm ▸ ha'
      have hbL : b < LS₂.length := hLS₂_len.symm ▸ hb'
      rw [List.getD_eq_getElem LS₂ 0 haL, List.getD_eq_getElem LS₂ 0 hbL] at h
      exact (List.Nodup.getElem_inj_iff (S₂.sort_nodup (· ≤ ·))).mp h
    have hinj_LB₁_S₁ : Set.InjOn (fun i => (B₁.sort (· ≤ ·)).idxOf (LS₁.getD i 0)) (Finset.range S₁.card : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have haL : a < LS₁.length := hLS₁_len.symm ▸ ha'
      have hbL : b < LS₁.length := hLS₁_len.symm ▸ hb'
      have hua : LS₁.getD a 0 ∈ B₁ := hSB₁ (by rw [List.getD_eq_getElem LS₁ 0 haL]; exact (S₁.mem_sort (· ≤ ·)).mp (List.getElem_mem haL))
      have hub : LS₁.getD b 0 ∈ B₁ := hSB₁ (by rw [List.getD_eq_getElem LS₁ 0 hbL]; exact (S₁.mem_sort (· ≤ ·)).mp (List.getElem_mem hbL))
      have h := congrArg (fun idx => (B₁.sort (· ≤ ·)).getD idx 0) heq
      rw [hLB₁_getD_self _ hua, hLB₁_getD_self _ hub] at h
      rw [List.getD_eq_getElem LS₁ 0 haL, List.getD_eq_getElem LS₁ 0 hbL] at h
      exact (List.Nodup.getElem_inj_iff hLS₁_nd).mp h
    -- Connect `(R.map LS₁.idxOf _).HasModel P'` to `decodeCodeRow hm₂ code` in `P₂_raw`,
    -- and `(R.map LB₁.idxOf _).HasModel (induceSorted H B₁)` to `decodeCodeRow hm₁ code` in `induceSorted H B₁`!
    have hleft : (R.map (fun v => LS₁.idxOf v) hinj_idx).HasModel P' ↔
        ((decodeCodeRow (δ := δ) hm₂ code).map (fun i => LB₂.idxOf (LS₂.getD i 0)) hinj_LB₂_S₂).HasModel P₂_raw := by
      have hR_rng_eq : (R.map (fun v => LS₁.idxOf v) hinj_idx).HasModel P' ↔ R_rng.HasModel P' := by
        constructor
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg_idx.symm).trans (M.branch_inter_names u))
            (fun u v huv => M.exists_adj_join huv)⟩
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg_idx).trans (M.branch_inter_names u))
            (fun u v huv => M.exists_adj_join huv)⟩
      rw [hR_rng_eq]
      have hiso_mod : R_rng.HasModel P' ↔ (decodeCodeRow (δ := δ) hm₁ code).HasModel P' :=
        let ⟨e⟩ := hcode; e.hasModel_iff
      rw [hiso_mod]
      have hcast : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ w' + 1) (h2 : m₂ ≤ w' + 1) (heq : m₁ = m₂),
          (decodeCodeRow (δ := δ) h1 code).HasModel P' ↔
          (decodeCodeRow (δ := δ) h2 code).HasModel P' := by rintro _ _ _ _ rfl; exact Iff.rfl
      rw [hcast _ _ hm₁ hm₂ hcard_eq]
      have hcast_X : ∀ (m₁ : ℕ) (heq : m₁ = X₂.length) (R' : Row (Finset.range m₁)),
          R'.detail ≤ δ →
          (R'.HasModel P' ↔
            ((R'.map (fun i => X₂.getD i 0) (by
              intro a ha b hb h
              dsimp only at h
              rw [heq] at ha hb
              have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
              rw [List.getD_eq_getElem X₂ 0 ha', List.getD_eq_getElem X₂ 0 hb'] at h
              exact (List.Nodup.getElem_inj_iff hX₂_nd).mp h)).HasModel P₂_raw)) := by
        rintro _ rfl R' hR'
        have hfv := hnorm.2.2.2.2
        rw [← folioVia_id, folioVia_eq_iff] at hfv
        have h1 := hfv R' hR'
        rwa [Row.map_id_hasModel_iff] at h1
      rw [hcast_X S₂.card hX₂_len.symm (decodeCodeRow (δ := δ) hm₂ code) hcode_det₂]
      have hinj_X₂_S₂ : Set.InjOn (fun i => X₂.getD i 0) (Finset.range S₂.card : Set ℕ) := by
        intro a ha b hb h
        dsimp only at h
        have ha' : a < X₂.length := hX₂_len.symm ▸ Finset.mem_range.mp ha
        have hb' : b < X₂.length := hX₂_len.symm ▸ Finset.mem_range.mp hb
        rw [List.getD_eq_getElem X₂ 0 ha', List.getD_eq_getElem X₂ 0 hb'] at h
        exact (List.Nodup.getElem_inj_iff hX₂_nd).mp h
      have hmap_eq : ∀ u, ((decodeCodeRow (δ := δ) hm₂ code).map (fun i => X₂.getD i 0) hinj_X₂_S₂).label u =
          ((decodeCodeRow (δ := δ) hm₂ code).map (fun i => LB₂.idxOf (LS₂.getD i 0)) hinj_LB₂_S₂).label u := by
        intro u; ext z; simp only [Row.map, Finset.mem_image]
        constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨i, hi, ?_⟩
        · exact (hX₂_getD i (Finset.mem_range.mp ((decodeCodeRow (δ := δ) hm₂ code).label_subset u hi))).symm
        · exact hX₂_getD i (Finset.mem_range.mp ((decodeCodeRow (δ := δ) hm₂ code).label_subset u hi))
      have himg_eq : (Finset.range S₂.card).image (fun i => X₂.getD i 0) =
          (Finset.range S₂.card).image (fun i => LB₂.idxOf (LS₂.getD i 0)) := by
        ext z; simp only [Finset.mem_image, Finset.mem_range]
        constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨i, hi, ?_⟩
        · exact (hX₂_getD i hi).symm
        · exact hX₂_getD i hi
      constructor
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg_eq.symm).trans ((M.branch_inter_names u).trans (hmap_eq u)))
          (fun u v huv => M.exists_adj_join huv)⟩
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg_eq).trans ((M.branch_inter_names u).trans (hmap_eq u).symm))
          (fun u v huv => M.exists_adj_join huv)⟩
    have hright : (R.map (fun v => (B₁.sort (· ≤ ·)).idxOf v) hinj_B1_S1).HasModel (induceSorted H B₁) ↔
        ((decodeCodeRow (δ := δ) hm₁ code).map (fun i => (B₁.sort (· ≤ ·)).idxOf (LS₁.getD i 0)) hinj_LB₁_S₁).HasModel (induceSorted H B₁) := by
      have hR1 : (R.map (fun v => (B₁.sort (· ≤ ·)).idxOf v) hinj_B1_S1).HasModel (induceSorted H B₁) ↔
          (R_rng.map (fun i => (B₁.sort (· ≤ ·)).idxOf (LS₁.getD i 0)) hinj_LB₁_S₁).HasModel (induceSorted H B₁) := by
        have hlab_eq : ∀ u, (R.map (fun v => (B₁.sort (· ≤ ·)).idxOf v) hinj_B1_S1).label u =
            (R_rng.map (fun i => (B₁.sort (· ≤ ·)).idxOf (LS₁.getD i 0)) hinj_LB₁_S₁).label u := by
          intro u; ext z; simp only [Row.map, R_rng, Finset.mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨LS₁.idxOf v, ⟨v, hv, rfl⟩, by rw [hLS₁_getD v (R.label_subset u hv)]⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact ⟨v, hv, by rw [hLS₁_getD v (R.label_subset u hv)]⟩
        have himg_eq : S₁.image (fun v => (B₁.sort (· ≤ ·)).idxOf v) =
            (Finset.range S₁.card).image (fun i => (B₁.sort (· ≤ ·)).idxOf (LS₁.getD i 0)) := by
          ext z; simp only [Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨LS₁.idxOf v, by rw [← hLS₁_len]; exact List.idxOf_lt_length_of_mem ((S₁.mem_sort (· ≤ ·)).mpr hv),
              by rw [hLS₁_getD v hv]⟩
          · rintro ⟨i, hi, rfl⟩
            have hiL : i < LS₁.length := hLS₁_len.symm ▸ hi
            have hv : LS₁.getD i 0 ∈ S₁ := by
              rw [List.getD_eq_getElem LS₁ 0 hiL]; exact (S₁.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL)
            exact ⟨LS₁.getD i 0, hv, rfl⟩
        constructor
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg_eq.symm).trans ((M.branch_inter_names u).trans (hlab_eq u)))
            (fun u v huv => M.exists_adj_join huv)⟩
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg_eq).trans ((M.branch_inter_names u).trans (hlab_eq u).symm))
            (fun u v huv => M.exists_adj_join huv)⟩
      rw [hR1]
      rcases hcode with ⟨e⟩
      exact RowIso.hasModel_iff
        { toGraphIso := e.toGraphIso
          map_label := fun u => congrArg (Finset.image _) (e.map_label u) }
    rw [hleft, hright]
    simp only [hcode_det, hcode_det₂, true_and, decide_eq_decide] at hcode_eq
    exact hcode_eq.symm
  have hS1_le_P' : (A₁ ∩ B₁).card ≤ P'.n := by
    rw [← hS₁, hcard_eq, hP'_n]; exact Finset.card_le_card hSB₂
  have hP'_folio :
      folioVia P' (A₁ ∩ B₁) (fun v => ((A₁ ∩ B₁).sort (· ≤ ·)).idxOf v) (by
        intro a ha b hb heq; rw [← hS₁] at ha hb
        exact hinj_idx ha hb (by dsimp only [LS₁] at heq ⊢; rwa [hS₁])) δ =
      folioVia (induceSorted H B₁) (A₁ ∩ B₁) (fun v => (B₁.sort (· ≤ ·)).idxOf v) (by
        intro a ha b hb heq; rw [← hS₁] at ha hb; exact hinj_B1_S1 ha hb heq) δ := by
    subst hS₁; exact hP'_folio_S₁
  have hres := minimalPreserver_separation_le hmin hsep₁ hkA₁ hnorm.1.1 hS1_le_P' hP'_adj hP'_folio
  rw [hP'_n] at hres; exact hres

/-- Rooted binary tree of bags for Part A. -/
private inductive BinTD
  | leaf (bag : Finset ℕ)
  | node1 (bag : Finset ℕ) (c : BinTD)
  | node2 (bag : Finset ℕ) (l r : BinTD)

namespace BinTD

private def bag : BinTD → Finset ℕ
  | leaf b => b
  | node1 b _ => b
  | node2 b _ _ => b

private def verts : BinTD → Finset ℕ
  | leaf b => b
  | node1 b c => b ∪ c.verts
  | node2 b l r => b ∪ l.verts ∪ r.verts

private def height : BinTD → ℕ
  | leaf _ => 0
  | node1 _ c => c.height + 1
  | node2 _ l r => max l.height r.height + 1

private def ValidFor (H : Graph) (k w' : ℕ) : BinTD → Prop
  | leaf b =>
      b.card ≤ w' + 1 ∧ Finset.range k ⊆ b ∧
      H.IsSeparation ((Finset.range H.n \ b) ∪ b) b
  | node1 b c =>
      b.card ≤ w' + 1 ∧ Finset.range k ⊆ b ∧
      H.IsSeparation ((Finset.range H.n \ (b ∪ c.verts)) ∪ b) (b ∪ c.verts) ∧
      c.ValidFor H k w'
  | node2 b l r =>
      b.card ≤ w' + 1 ∧ Finset.range k ⊆ b ∧
      H.IsSeparation ((Finset.range H.n \ (b ∪ l.verts ∪ r.verts)) ∪ b) (b ∪ l.verts ∪ r.verts) ∧
      l.ValidFor H k w' ∧ r.ValidFor H k w'

private def StrictDrop : BinTD → Prop
  | leaf _ => True
  | node1 b c => c.verts.card < (b ∪ c.verts).card ∧ c.StrictDrop
  | node2 b l r =>
      l.verts.card < (b ∪ l.verts ∪ r.verts).card ∧
      r.verts.card < (b ∪ l.verts ∪ r.verts).card ∧
      l.StrictDrop ∧ r.StrictDrop

private lemma bag_sub_verts : ∀ T : BinTD, T.bag ⊆ T.verts
  | leaf _ => Finset.Subset.rfl
  | node1 _ _ => Finset.subset_union_left
  | node2 _ _ _ => Finset.subset_union_left.trans Finset.subset_union_left

private lemma valid_self {H : Graph} {k w' : ℕ} :
    ∀ {T : BinTD}, T.ValidFor H k w' →
      T.bag.card ≤ w' + 1 ∧ Finset.range k ⊆ T.bag ∧
      H.IsSeparation ((Finset.range H.n \ T.verts) ∪ T.bag) T.verts
  | leaf _, h => h
  | node1 _ _, h => ⟨h.1, h.2.1, h.2.2.1⟩
  | node2 _ _ _, h => ⟨h.1, h.2.1, h.2.2.1⟩

private def prune : BinTD → BinTD
  | leaf b => leaf b
  | node1 b c =>
    let c' := c.prune
    if b ⊆ c'.verts then c' else node1 b c'
  | node2 b l r =>
    let l' := l.prune
    let r' := r.prune
    if b ∪ r'.verts ⊆ l'.verts then l'
    else if b ∪ l'.verts ⊆ r'.verts then r'
    else node2 b l' r'

private lemma prune_verts : ∀ T : BinTD, T.prune.verts = T.verts
  | leaf _ => rfl
  | node1 b c => by
    dsimp only [prune]
    have hpc := prune_verts c
    split_ifs with h
    · rw [verts, ← hpc]; exact (Finset.union_eq_right.mpr h).symm
    · simp [verts, hpc]
  | node2 b l r => by
    dsimp only [prune]
    have hpl := prune_verts l
    have hpr := prune_verts r
    split_ifs with h1 h2
    · rw [verts, ← hpl, ← hpr]
      ext x; simp only [Finset.mem_union]
      constructor
      · intro hx; exact Or.inl (Or.inr hx)
      · rintro ((hx | hx) | hx)
        · exact h1 (Finset.mem_union_left _ hx)
        · exact hx
        · exact h1 (Finset.mem_union_right _ hx)
    · rw [verts, ← hpl, ← hpr]
      ext x; simp only [Finset.mem_union]
      constructor
      · intro hx; exact Or.inr hx
      · rintro ((hx | hx) | hx)
        · exact h2 (Finset.mem_union_left _ hx)
        · exact h2 (Finset.mem_union_right _ hx)
        · exact hx
    · simp [verts, hpl, hpr]

private lemma prune_valid {H : Graph} {k w' : ℕ} :
    ∀ {T : BinTD}, T.ValidFor H k w' → T.prune.ValidFor H k w'
  | leaf _, h => h
  | node1 b c, h => by
    dsimp only [prune]
    split_ifs with hsub
    · exact prune_valid h.2.2.2
    · refine ⟨h.1, h.2.1, ?_, prune_valid h.2.2.2⟩
      rw [prune_verts c]; exact h.2.2.1
  | node2 b l r, h => by
    dsimp only [prune]
    split_ifs with h1 h2
    · exact prune_valid h.2.2.2.1
    · exact prune_valid h.2.2.2.2
    · refine ⟨h.1, h.2.1, ?_, prune_valid h.2.2.2.1, prune_valid h.2.2.2.2⟩
      rw [prune_verts l, prune_verts r]; exact h.2.2.1

private lemma prune_strictDrop : ∀ T : BinTD, T.prune.StrictDrop
  | leaf _ => trivial
  | node1 b c => by
    dsimp only [prune]
    split_ifs with h
    · exact prune_strictDrop c
    · refine ⟨Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun heq => h ?_⟩),
        prune_strictDrop c⟩
      rw [heq]; exact Finset.subset_union_left
  | node2 b l r => by
    dsimp only [prune]
    split_ifs with h1 h2
    · exact prune_strictDrop l
    · exact prune_strictDrop r
    · refine ⟨Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right.trans Finset.subset_union_left, fun heq => h1 ?_⟩),
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right, fun heq => h2 ?_⟩),
        prune_strictDrop l, prune_strictDrop r⟩
      · intro x hx; rw [heq]; rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
      · intro x hx; rw [heq]; exact Finset.mem_union_left _ hx

/-- Clean inductive bound `T.verts.card + (w' + 1) ≤ (w' + 1) * 2 ^ (T.height + 1)`. -/
private lemma verts_card_le_pow {H : Graph} {k w' : ℕ} :
    ∀ {T : BinTD}, T.ValidFor H k w' → T.verts.card + (w' + 1) ≤ (w' + 1) * 2 ^ (T.height + 1)
  | leaf b, h => by
    simp only [verts, height, Nat.zero_add, pow_one]
    have := h.1; omega
  | node1 b c, h => by
    have ih := verts_card_le_pow h.2.2.2
    have h1 : (b ∪ c.verts).card ≤ b.card + c.verts.card := Finset.card_union_le _ _
    have h2 : (w' + 1) * 2 ^ (c.height + 1 + 1) = 2 * ((w' + 1) * 2 ^ (c.height + 1)) := by
      rw [pow_succ]; ring
    have h3 : w' + 1 ≤ (w' + 1) * 2 ^ (c.height + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    have := h.1
    simp only [verts, height]; omega
  | node2 b l r, h => by
    have ihl := verts_card_le_pow h.2.2.2.1
    have ihr := verts_card_le_pow h.2.2.2.2
    have h1 : (b ∪ l.verts ∪ r.verts).card ≤ b.card + l.verts.card + r.verts.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hml : (w' + 1) * 2 ^ (l.height + 1) ≤ (w' + 1) * 2 ^ (max l.height r.height + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (le_max_left _ _) 1))
    have hmr : (w' + 1) * 2 ^ (r.height + 1) ≤ (w' + 1) * 2 ^ (max l.height r.height + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (le_max_right _ _) 1))
    have h2 : (w' + 1) * 2 ^ (max l.height r.height + 1 + 1) =
        (w' + 1) * 2 ^ (max l.height r.height + 1) + (w' + 1) * 2 ^ (max l.height r.height + 1) := by
      rw [pow_succ]; ring
    simp only [verts, height]; have := h.1; omega

/-- Every `T : BinTD` has a descending path of length `T.height + 1` starting at `ch 0 = T`. -/
private lemma exists_chain {H : Graph} {k w' : ℕ} :
    ∀ (T : BinTD), T.ValidFor H k w' → T.StrictDrop →
      ∃ ch : Fin (T.height + 1) → BinTD,
        ch ⟨0, Nat.zero_lt_succ _⟩ = T ∧
        (∀ i, (ch i).ValidFor H k w') ∧
        (∀ i j : Fin (T.height + 1), i < j → (ch j).verts.card < (ch i).verts.card)
  | leaf b, h, _ => ⟨fun _ => leaf b, rfl, fun _ => h, fun i j hij => by
      have : i.1 < j.1 := hij; have := i.2; have := j.2; simp [height] at *; omega⟩
  | node1 b c, h, hs => by
    obtain ⟨ch, hch0, hchV, hchLt⟩ := exists_chain c h.2.2.2 hs.2
    refine ⟨fun i => if hi : i.1 = 0 then node1 b c else ch ⟨i.1 - 1, by have := i.2; simp [height] at this; omega⟩,
      by simp, fun i => by dsimp only; split_ifs with hi; exact h; exact hchV _, fun i j hij => ?_⟩
    have hij' : i.1 < j.1 := hij
    dsimp only
    split_ifs with hj hi hi
    · omega
    · omega
    · have hcard_le : (ch ⟨j.1 - 1, by have := j.2; simp [height] at this; omega⟩).verts.card ≤ c.verts.card := by
        by_cases hj1 : j.1 - 1 = 0
        · have heq : (⟨j.1 - 1, by have := j.2; simp [height] at this; omega⟩ : Fin (c.height + 1)) =
              ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj1
          rw [heq, hch0]
        · have hlt := hchLt ⟨0, Nat.zero_lt_succ _⟩ ⟨j.1 - 1, by have := j.2; simp [height] at this; omega⟩
            (by change 0 < j.1 - 1; omega)
          rw [hch0] at hlt; omega
      have hdrop : c.verts.card < (node1 b c).verts.card := hs.1
      exact lt_of_le_of_lt hcard_le hdrop
    · exact hchLt _ _ (by change i.1 - 1 < j.1 - 1; omega)
  | node2 b l r, h, hs => by
    by_cases hlr : r.height ≤ l.height
    · have hmax : max l.height r.height = l.height := max_eq_left hlr
      obtain ⟨ch, hch0, hchV, hchLt⟩ := exists_chain l h.2.2.2.1 hs.2.2.1
      refine ⟨fun i => if hi : i.1 = 0 then node2 b l r else ch ⟨i.1 - 1, by have := i.2; simp [height, hmax] at this; omega⟩,
        by simp, fun i => by dsimp only; split_ifs with hi; exact h; exact hchV _, fun i j hij => ?_⟩
      have hij' : i.1 < j.1 := hij
      dsimp only
      split_ifs with hj hi hi
      · omega
      · omega
      · have hcard_le : (ch ⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩).verts.card ≤ l.verts.card := by
          by_cases hj1 : j.1 - 1 = 0
          · have heq : (⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩ : Fin (l.height + 1)) =
                ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj1
            rw [heq, hch0]
          · have hlt := hchLt ⟨0, Nat.zero_lt_succ _⟩ ⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩
              (by change 0 < j.1 - 1; omega)
            rw [hch0] at hlt; omega
        have hdrop : l.verts.card < (node2 b l r).verts.card := hs.1
        exact lt_of_le_of_lt hcard_le hdrop
      · exact hchLt _ _ (by change i.1 - 1 < j.1 - 1; omega)
    · have hmax : max l.height r.height = r.height := max_eq_right (by omega)
      obtain ⟨ch, hch0, hchV, hchLt⟩ := exists_chain r h.2.2.2.2 hs.2.2.2
      refine ⟨fun i => if hi : i.1 = 0 then node2 b l r else ch ⟨i.1 - 1, by have := i.2; simp [height, hmax] at this; omega⟩,
        by simp, fun i => by dsimp only; split_ifs with hi; exact h; exact hchV _, fun i j hij => ?_⟩
      have hij' : i.1 < j.1 := hij
      dsimp only
      split_ifs with hj hi hi
      · omega
      · omega
      · have hcard_le : (ch ⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩).verts.card ≤ r.verts.card := by
          by_cases hj1 : j.1 - 1 = 0
          · have heq : (⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩ : Fin (r.height + 1)) =
                ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj1
            rw [heq, hch0]
          · have hlt := hchLt ⟨0, Nat.zero_lt_succ _⟩ ⟨j.1 - 1, by have := j.2; simp [height, hmax] at this; omega⟩
              (by change 0 < j.1 - 1; omega)
            rw [hch0] at hlt; omega
        have hdrop : r.verts.card < (node2 b l r).verts.card := hs.2.1
        exact lt_of_le_of_lt hcard_le hdrop
      · exact hchLt _ _ (by change i.1 - 1 < j.1 - 1; omega)

end BinTD

/-- Build a `BinTD` from any tree decomposition `D` of `H` of width `≤ w`, adding `Finset.range k`
to every bag so every bag has size `≤ w + k + 1` and contains `Finset.range k`. -/
private theorem exists_binTD_of_treeDecomp {H : Graph} {k w : ℕ} (hk : k ≤ H.n)
    {D : TreeDecomp} (hD : D.IsTreeDecomposition H) (hW : D.WidthAtMost w) :
    ∃ T : BinTD, T.ValidFor H k (w + k) ∧ T.verts = Finset.range H.n := by
  classical
  have htree := hD.2.2.1
  rcases htree.nonempty with ⟨root⟩
  -- For any `u : Fin D.k`, define its bag augmented with `Finset.range k`.
  let bagOf (u : Fin D.k) : Finset ℕ := D.bag u ∪ Finset.range k
  have hbag_card : ∀ u, (bagOf u).card ≤ w + k + 1 := fun u => by
    have h1 := Finset.card_union_le (D.bag u) (Finset.range k)
    have h2 : (D.bag u).card ≤ w + 1 := hW u
    rw [Finset.card_range] at h1
    change (D.bag u ∪ Finset.range k).card ≤ w + k + 1
    omega
  have hbag_sub_H : ∀ u, bagOf u ⊆ Finset.range H.n := fun u v hv => by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_range.mpr (hD.2.2.2.2.1 u v hv)
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hv; omega)
  -- For any vertex `u : Fin D.k` and optional parent `p : Option (Fin D.k)` (such that `u` is
  -- reachable from `root` without going backwards past `p`), let `subNodes u p` be the nodes in the
  -- component of `u` in `D.tree` when deleting edge `{u, p}` (all nodes if `p = none`).
  let reachesAvoid (u : Fin D.k) (avoid : Finset (Fin D.k)) (x : Fin D.k) : Prop :=
    ∃ q : D.tree.Walk u x, ∀ z ∈ q.support, z ∉ avoid
  let subNodes (u : Fin D.k) (avoid : Finset (Fin D.k)) : Finset (Fin D.k) :=
    Finset.univ.filter fun x => reachesAvoid u avoid x
  -- Recursive construction of `BinTD` on `(u, avoid)` where `u ∉ avoid`, decreasing on `(subNodes u avoid).card`.
  have hbuild : ∀ (n : ℕ) (u : Fin D.k) (avoid : Finset (Fin D.k)),
      u ∉ avoid → (subNodes u avoid).card ≤ n →
      -- Every edge between `subNodes u avoid` and `avoid` is incident to `u`!
      (∀ x ∈ subNodes u avoid, ∀ y ∈ avoid, D.tree.Adj x y → x = u) →
      ∃ T : BinTD, T.ValidFor H k (w + k) ∧
        T.verts = (subNodes u avoid).biUnion bagOf := by
    intro n
    induction n with
    | zero =>
      intro u avoid hu hcard _
      have hu_mem : u ∈ subNodes u avoid := by
        simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
        exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; rwa [hz]⟩
      have hpos : 0 < (subNodes u avoid).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
      omega
    | succ n ih =>
      intro u avoid hu hcard hbdry
      -- Children of `u` are neighbors `c` of `u` in `D.tree` outside `avoid`.
      let chList : List (Fin D.k) :=
        (Finset.univ.filter fun c : Fin D.k => D.tree.Adj u c ∧ c ∉ avoid).toList
      have hch_mem : ∀ c, c ∈ chList ↔ D.tree.Adj u c ∧ c ∉ avoid := fun c => by
        simp [chList]
      have hch_nd : chList.Nodup := Finset.nodup_toList _
      -- Any node `x ∈ subNodes u avoid` with `x ≠ u` lies in `subNodes c (insert u avoid)` for a unique child `c ∈ chList`.
      have hsub_part : ∀ c ∈ chList,
          c ∉ insert u avoid ∧
          subNodes c (insert u avoid) ⊆ (subNodes u avoid).erase u ∧
          (∀ x ∈ subNodes c (insert u avoid), ∀ y ∈ insert u avoid, D.tree.Adj x y → x = c) := by
        intro c hc
        obtain ⟨hadj_uc, hc_not⟩ := (hch_mem c).mp hc
        have hc_ne_u : c ≠ u := (D.tree.ne_of_adj hadj_uc).symm
        refine ⟨by simp [hc_ne_u, hc_not], ?_, ?_⟩
        · intro x hx
          simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid] at hx
          rcases hx with ⟨q, hq⟩
          have hx_ne_u : x ≠ u := fun h => hq u (h ▸ q.end_mem_support) (Finset.mem_insert_self u avoid)
          refine Finset.mem_erase.mpr ⟨hx_ne_u, ?_⟩
          simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
          refine ⟨SimpleGraph.Walk.cons hadj_uc q, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hu
          · exact fun hza => hq z hz' (Finset.mem_insert_of_mem hza)
        · intro x hx y hy hxy
          simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid] at hx
          rcases hx with ⟨q, hq⟩
          by_contra hx_ne_c
          -- If `y = u`, then `u → c → ... → x → u` forms a cycle in `D.tree`!
          -- If `y ∈ avoid`, then `x ∈ subNodes u avoid` and `D.tree.Adj x y`, so `x = u` by `hbdry`, contradicting `x ∉ insert u avoid`!
          rcases Finset.mem_insert.mp hy with hyu | hy_av
          · rw [hyu] at hxy
            let p := q.toPath
            have hp_supp : ∀ z ∈ p.1.support, z ∉ insert u avoid :=
              fun z hz => hq z (q.support_toPath_subset_support hz)
            have hp_not_u : u ∉ p.1.support := fun hm => hp_supp u hm (Finset.mem_insert_self u avoid)
            have hp2 : (SimpleGraph.Walk.cons hadj_uc.symm (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, hc_ne_u, Ne.symm hx_ne_c,
                (D.tree.ne_of_adj hxy).symm]
            have heq : p.1 = SimpleGraph.Walk.cons hadj_uc.symm (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil) :=
              (htree.existsUnique_path c x).unique p.2 hp2
            have hu_in : u ∈ p.1.support := by
              rw [heq]; simp [SimpleGraph.Walk.support_cons]
            exact hp_not_u hu_in
          · have hx_sub : x ∈ subNodes u avoid := by
              simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
              refine ⟨SimpleGraph.Walk.cons hadj_uc q, fun z hz => ?_⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hu
              · exact fun hza => hq z hz' (Finset.mem_insert_of_mem hza)
            have hxu := hbdry x hx_sub y hy_av hxy
            exact hq x q.end_mem_support (hxu ▸ Finset.mem_insert_self u avoid)
      -- Recursively build a `BinTD` for each child `c ∈ chList`.
      have hch_td : ∀ c ∈ chList, ∃ Tc : BinTD, Tc.ValidFor H k (w + k) ∧
          Tc.verts = (subNodes c (insert u avoid)).biUnion bagOf := by
        intro c hc
        obtain ⟨hc_not, hsub_c, hbdry_c⟩ := hsub_part c hc
        have hu_mem : u ∈ subNodes u avoid := by
          simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
          exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; rwa [hz]⟩
        have hcard_c : (subNodes c (insert u avoid)).card ≤ n := by
          have h1 := Finset.card_le_card hsub_c
          rw [Finset.card_erase_of_mem hu_mem] at h1; omega
        exact ih c (insert u avoid) hc_not hcard_c hbdry_c
      -- Helper: for ANY subset `subL ⊆ chList`, the union `bagOf u ∪ ⋃_{c ∈ subL} subNodes c (insert u avoid)`
      -- induces a valid separation of `H` with separator `bagOf u`!
      have hsep_of_subset : ∀ (subL : List (Fin D.k)), (∀ c ∈ subL, c ∈ chList) →
          let Vsub := bagOf u ∪ (subL.toFinset.biUnion fun c => (subNodes c (insert u avoid)).biUnion bagOf)
          H.IsSeparation ((Finset.range H.n \ Vsub) ∪ bagOf u) Vsub := by
        intro subL hsubL Vsub
        have hVsub_range : Vsub ⊆ Finset.range H.n := by
          intro v hv
          rcases Finset.mem_union.mp hv with hv | hv
          · exact hbag_sub_H u hv
          · rcases Finset.mem_biUnion.mp hv with ⟨c, _, hv2⟩
            rcases Finset.mem_biUnion.mp hv2 with ⟨x, _, hv3⟩
            exact hbag_sub_H x hv3
        refine ⟨?_, ?_⟩
        · ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ((⟨hv, _⟩ | hv) | hv)
            · exact hv
            · exact hbag_sub_H u hv
            · exact hVsub_range hv
          · intro hv
            by_cases h : v ∈ Vsub
            · exact Or.inr h
            · exact Or.inl (Or.inl ⟨hv, h⟩)
        · intro a ha b hb hadj
          -- `a ∈ (range H.n \ Vsub) \ Vsub` (so `a ∉ Vsub`), `b ∈ Vsub \ bagOf u` (so `b ∉ bagOf u`).
          have ha_not : a ∉ Vsub := by
            obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
            exact ha2
          have hb_in : b ∈ Vsub := (Finset.mem_sdiff.mp hb).1
          have hb_not_u : b ∉ bagOf u := fun hbu =>
            (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ hbu)
          -- `b` lies in `bagOf x` for some `x ∈ subNodes c (insert u avoid)` (`c ∈ subL`).
          rcases Finset.mem_union.mp hb_in with hbu | hb_sub
          · exact hb_not_u hbu
          · rcases Finset.mem_biUnion.mp hb_sub with ⟨c, hc_mem, hb_c⟩
            rcases Finset.mem_biUnion.mp hb_c with ⟨x, hx_sub, hbx⟩
            have hc_ch : c ∈ chList := hsubL c (List.mem_toFinset.mp hc_mem)
            have hb_in_D : b ∈ D.bag x := by
              rcases Finset.mem_union.mp hbx with h | h
              · exact h
              · exact absurd (Finset.mem_union_right _ h) hb_not_u
            -- Edge `a ~ b` in `H` lies in some bag `D.bag t`!
            rcases hadj with ⟨_, e, he, hj⟩
            obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e he
            have hat : a ∈ D.bag t := by
              rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ht1; exact ht2
            have hbt : b ∈ D.bag t := by
              rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ht2; exact ht1
            -- Since `b ∈ D.bag x` and `b ∈ D.bag t`, running intersection gives a path in `D.tree` from `x` to `t`
            -- whose vertices all contain `b` (hence NEVER hit `u` because `b ∉ bagOf u`!).
            have hb_lt : b < H.n := Finset.mem_range.mp (hVsub_range hb_in)
            obtain ⟨pw⟩ := (hD.2.2.2.2.2.2.2 b hb_lt).preconnected ⟨x, hb_in_D⟩ ⟨t, hbt⟩
            -- Along `pw`, every vertex stays in `subNodes c (insert u avoid)` because any exit from `subNodes c (insert u avoid)`
            -- to `insert u avoid` must enter `u` (or `avoid`, which by `hbdry_c` only connects to `c` and then `u`)!
            have ht_in_c : t ∈ subNodes c (insert u avoid) := by
              suffices ∀ {y z : {v : Fin D.k | b ∈ D.bag v}}
                  (_ : (D.tree.induce {v : Fin D.k | b ∈ D.bag v}).Walk y z),
                  y.1 ∈ subNodes c (insert u avoid) → z.1 ∈ subNodes c (insert u avoid) from
                this pw hx_sub
              intro y z w
              induction w with
              | nil => exact id
              | @cons y₁ y₂ y₃ hy12 _ ihw =>
                intro hy1
                apply ihw
                by_cases hy2_av : y₂.1 ∈ insert u avoid
                · exfalso
                  rcases Finset.mem_insert.mp hy2_av with hy2u | hy2av
                  · exact hb_not_u (Finset.mem_union_left _ (hy2u ▸ y₂.2))
                  · -- `y₁ ∈ subNodes c (insert u avoid) ⊆ (subNodes u avoid).erase u` and `D.tree.Adj y₁ y₂` with `y₂ ∈ avoid`!
                    have hy1_u := (hsub_part c hc_ch).2.1 hy1
                    have hy1_eq_u := hbdry y₁.1 (Finset.mem_of_mem_erase hy1_u) y₂.1 hy2av hy12
                    exact (Finset.mem_erase.mp hy1_u).1 hy1_eq_u
                · simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid] at hy1 ⊢
                  rcases hy1 with ⟨q, hq⟩
                  refine ⟨q.concat hy12, fun z hz => ?_⟩
                  have hz' : z ∈ q.support ++ [y₂.1] := (SimpleGraph.Walk.support_concat q hy12) ▸ hz
                  rw [List.mem_append, List.mem_singleton] at hz'
                  rcases hz' with hz' | rfl
                  · exact hq z hz'
                  · exact hy2_av
            -- Thus `a ∈ bagOf t ⊆ Vsub`, contradicting `ha_not`!
            exact ha_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc_mem,
              Finset.mem_biUnion.mpr ⟨t, ht_in_c, Finset.mem_union_left _ hat⟩⟩))
      -- Fan `chList` into a binary tree rooted at `bagOf u`!
      have hfan : ∀ (L : List (Fin D.k)), (∀ c ∈ L, c ∈ chList) →
          ∃ T : BinTD, T.ValidFor H k (w + k) ∧
            T.verts = bagOf u ∪ (L.toFinset.biUnion fun c => (subNodes c (insert u avoid)).biUnion bagOf) := by
        intro L
        induction L with
        | nil =>
          intro _
          refine ⟨BinTD.leaf (bagOf u), ⟨hbag_card u, Finset.subset_union_right, ?_⟩, by simp [BinTD.verts]⟩
          simpa using hsep_of_subset [] (fun _ h => by simp at h)
        | cons c rest ihL =>
          intro hL
          have hc_ch : c ∈ chList := hL c List.mem_cons_self
          obtain ⟨Tc, hTcV, hTcVerts⟩ := hch_td c hc_ch
          cases rest with
          | nil =>
            refine ⟨BinTD.node1 (bagOf u) Tc, ⟨hbag_card u, Finset.subset_union_right, ?_, hTcV⟩, ?_⟩
            · have hs := hsep_of_subset [c] hL
              simpa [hTcVerts] using hs
            · simp [BinTD.verts, hTcVerts]
          | cons c₂ rest₂ =>
            obtain ⟨Tr, hTrV, hTrVerts⟩ := ihL (fun x hx => hL x (List.mem_cons_of_mem c hx))
            have hverts_eq : bagOf u ∪ Tc.verts ∪ Tr.verts =
                bagOf u ∪ ((c :: c₂ :: rest₂).toFinset.biUnion fun d => (subNodes d (insert u avoid)).biUnion bagOf) := by
              rw [hTcVerts, hTrVerts]
              ext v; simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_cons]
              constructor
              · rintro ((hv | ⟨x, hx, hv⟩) | (hv | ⟨d, hd, x, hx, hv⟩))
                · exact Or.inl hv
                · exact Or.inr ⟨c, Or.inl rfl, x, hx, hv⟩
                · exact Or.inl hv
                · exact Or.inr ⟨d, Or.inr hd, x, hx, hv⟩
              · rintro (hv | ⟨d, rfl | hd, x, hx, hv⟩)
                · exact Or.inl (Or.inl hv)
                · exact Or.inl (Or.inr ⟨x, hx, hv⟩)
                · exact Or.inr (Or.inr ⟨d, hd, x, hx, hv⟩)
            refine ⟨BinTD.node2 (bagOf u) Tc Tr, ⟨hbag_card u, Finset.subset_union_right, ?_, hTcV, hTrV⟩, hverts_eq⟩
            rw [hverts_eq]; exact hsep_of_subset (c :: c₂ :: rest₂) hL
      obtain ⟨T, hTV, hTverts⟩ := hfan chList (fun _ h => h)
      refine ⟨T, hTV, ?_⟩
      rw [hTverts]
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro (hv | ⟨c, hc, x, hx, hv⟩)
        · exact ⟨u, by
            simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
            exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; rwa [hz]⟩, hv⟩
        · exact ⟨x, Finset.mem_of_mem_erase ((hsub_part c hc).2.1 hx), hv⟩
      · rintro ⟨x, hx, hv⟩
        by_cases hxu : x = u
        · exact Or.inl (hxu ▸ hv)
        · right
          simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid] at hx
          rcases hx with ⟨q, hq⟩
          let p := q.toPath
          have hp_av : ∀ z ∈ p.1.support, z ∉ avoid := fun z hz => hq z (q.support_toPath_subset_support hz)
          cases hp_cases : p.1 with
          | nil => exact absurd rfl hxu
          | @cons _ c _ hadj_uc rest =>
            have hc_not_av : c ∉ avoid := hp_av c (by rw [hp_cases]; simp)
            have hc_ch : c ∈ chList := (hch_mem c).mpr ⟨hadj_uc, hc_not_av⟩
            have hrest_not_u : u ∉ rest.support := by
              have hnd := p.2.support_nodup
              rw [hp_cases, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            have hx_sub : x ∈ subNodes c (insert u avoid) := by
              simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
              refine ⟨rest, fun z hz hza => ?_⟩
              rcases Finset.mem_insert.mp hza with rfl | hza'
              · exact hrest_not_u hz
              · exact hp_av z (by rw [hp_cases]; exact List.mem_cons_of_mem u hz) hza'
            exact ⟨c, hc_ch, x, hx_sub, hv⟩
  -- Invoke `hbuild` at `u = root`, `avoid = ∅`!
  obtain ⟨T, hTV, hTverts⟩ := hbuild (subNodes root ∅).card root ∅ (by simp) le_rfl (fun _ _ _ hy => by simp at hy)
  refine ⟨T, hTV, ?_⟩
  rw [hTverts]
  ext v; simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨x, _, hv⟩; exact Finset.mem_range.mp (hbag_sub_H x hv)
  · intro hv
    obtain ⟨t, hvt⟩ := hD.2.2.2.2.2.1 v hv
    have ht_sub : t ∈ subNodes root ∅ := by
      simp only [subNodes, Finset.mem_filter, Finset.mem_univ, true_and, reachesAvoid]
      obtain ⟨q⟩ := htree.connected.preconnected root t
      exact ⟨q, fun _ _ => by simp⟩
    exact ⟨t, ht_sub, Finset.mem_union_left _ hvt⟩

/-- **Part A (`[KPS, Claims 6.14–6.15]`):** Any vertex-minimal simple `(Finset.range k, δ)`-folio
preserver `H` admitting a tree decomposition of width at most `w` has `H.n ≤ twPreserverBound k w δ`. -/
theorem minimalPreserver_card_le_of_treeDecomp {G₀ H : Graph} {k w δ : ℕ}
    (hmin : IsMinimalPreserver G₀ k δ H)
    {D : TreeDecomp} (hD : D.IsTreeDecomposition H) (hW : D.WidthAtMost w) :
    H.n ≤ twPreserverBound k w δ := by
  classical
  obtain ⟨T₀, hT₀V, hT₀verts⟩ := exists_binTD_of_treeDecomp hmin.1.2.1 hD hW
  let T := T₀.prune
  have hTV : T.ValidFor H k (w + k) := T₀.prune_valid hT₀V
  have hTS : T.StrictDrop := T₀.prune_strictDrop
  have hTverts : T.verts = Finset.range H.n := (T₀.prune_verts).trans hT₀verts
  -- By pigeonhole, `T.height + 1 ≤ sigBound (w + k) δ`, else two chain nodes have equal `bagSigOf`!
  have hheight : T.height + 1 ≤ sigBound (w + k) δ := by
    by_contra hgt
    obtain ⟨ch, _, hchV, hchLt⟩ := BinTD.exists_chain T hTV hTS
    let f : Fin (T.height + 1) → BagSig (w + k) δ := fun i =>
      bagSigOf (δ := δ) H (ch i).bag_sub_verts (BinTD.valid_self (hchV i)).1
    have hcard_lt : Fintype.card (BagSig (w + k) δ) < Fintype.card (Fin (T.height + 1)) := by
      rw [card_bagSig, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    -- Without loss of generality `i < j`, so `(ch j).verts.card < (ch i).verts.card`!
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hVi := BinTD.valid_self (hchV i)
    have hS_eq : (ch i).bag = ((Finset.range H.n \ (ch i).verts) ∪ (ch i).bag) ∩ (ch i).verts := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx; exact ⟨Or.inr hx, (ch i).bag_sub_verts hx⟩
      · rintro ⟨⟨_, hx2⟩ | hx, hx3⟩
        · exact absurd hx3 hx2
        · exact hx
    have hle := bagSigOf_eq_implies_card_le hmin hVi.2.2 hS_eq
      (hVi.2.1.trans Finset.subset_union_right) (ch i).bag_sub_verts (ch j).bag_sub_verts
      hVi.1 (BinTD.valid_self (hchV j)).1 hfeq
    have hdrop := hchLt i j hlt
    omega
  have hpow := BinTD.verts_card_le_pow hTV
  rw [hTverts, Finset.card_range] at hpow
  have hmono : (w + k + 1) * 2 ^ (T.height + 1) ≤ (w + k + 1) * 2 ^ sigBound (w + k) δ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hheight)
  unfold twPreserverBound; omega

/-! ## Section 4: Part B — `K_h`-exclusion via `genericRealizer` and `kps_lemma_8_1` -/

/-- Explicit simple graph of order `2 * k + δ` realizing the exact named adjacencies of `G₀` on
`Finset.range k` together with the **generic** detail-`δ` folio on `Finset.range k`:
vertices `0, …, k - 1` keep `G₀`'s induced adjacencies, and vertices `k, …, 2 * k + δ - 1` form a
`(k + δ)`-clique completely joined to `0, …, k - 1`. -/
noncomputable def genericRealizer (G₀ : Graph) (k δ : ℕ) : Graph :=
  letI := Classical.decRel G₀.adj.Adj
  { n := 2 * k + δ
    edges := (List.range (2 * k + δ)).flatMap fun u =>
      (List.range (2 * k + δ)).filterMap fun v =>
        if u < v ∧ (k ≤ v ∨ G₀.adj.Adj u v) then some (u, v) else none }

private lemma mem_genericRealizer_edges {G₀ : Graph} {k δ : ℕ} {e : ℕ × ℕ} :
    e ∈ (genericRealizer G₀ k δ).edges ↔
      e.1 < e.2 ∧ e.2 < 2 * k + δ ∧ (k ≤ e.2 ∨ G₀.adj.Adj e.1 e.2) := by
  classical
  simp only [genericRealizer, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨u, _, v, hv, h⟩; split_ifs at h with huv; cases h; exact ⟨huv.1, hv, huv.2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.1, by omega, e.2, h2, by simp only [h1, h3, and_self, ↓reduceIte]⟩

theorem genericRealizer_isSimple (G₀ : Graph) (k δ : ℕ) : (genericRealizer G₀ k δ).IsSimple := by
  refine ⟨fun e he => by
      rcases mem_genericRealizer_edges.mp he with ⟨h1, h2, _⟩
      change e.1 < 2 * k + δ ∧ e.2 < 2 * k + δ
      exact ⟨by omega, h2⟩,
    fun e he => by rcases mem_genericRealizer_edges.mp he with ⟨h1, _, _⟩; omega, ?_⟩
  classical
  unfold genericRealizer; simp only [List.map_flatMap]; rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro u _
    have hnd_fm : ((List.range (2 * k + δ)).filterMap fun v =>
        if u < v ∧ (k ≤ v ∨ G₀.adj.Adj u v) then some (u, v) else none).Nodup := by
      refine List.nodup_range.filterMap fun v₁ v₂ e h1 h2 => ?_
      split_ifs at h1 h2
      · simp only [Option.mem_def, Option.some.injEq] at h1 h2
        exact (Prod.mk.inj (h1.trans h2.symm)).2
      · exact absurd h2 (Option.not_mem_none e)
      · exact absurd h1 (Option.not_mem_none e)
      · exact absurd h1 (Option.not_mem_none e)
    refine List.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq => ?_) hnd_fm
    simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
    rcases he₁ with ⟨v₁, _, h1⟩; rcases he₂ with ⟨v₂, _, h2⟩
    split_ifs at h1 h2; cases h1; cases h2
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨h3, h4⟩; rfl; omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_range] at hi hj
    simp only [List.getElem_range]
    intro e he1 he2
    simp only [List.mem_map, List.mem_filterMap, List.mem_range] at he1 he2
    rcases he1 with ⟨e1, ⟨v1, _, h1⟩, rfl⟩; rcases he2 with ⟨e2, ⟨v2, _, h2⟩, heq⟩
    split_ifs at h1 h2; cases h1; cases h2
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨h3, _⟩ | ⟨h3, h4⟩ <;> omega

theorem genericRealizer_adj {G₀ : Graph} {k δ u v : ℕ} :
    (genericRealizer G₀ k δ).adj.Adj u v ↔
      u ≠ v ∧ u < 2 * k + δ ∧ v < 2 * k + δ ∧ (k ≤ u ∨ k ≤ v ∨ G₀.adj.Adj u v) := by
  constructor
  · rintro ⟨hne, e, he, hj⟩
    rcases mem_genericRealizer_edges.mp he with ⟨h1, h2, h3⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hne, by omega, h2, ?_⟩
      rcases h3 with h3 | h3; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h3)
    · refine ⟨hne, h2, by omega, ?_⟩
      rcases h3 with h3 | h3; exact Or.inl h3; exact Or.inr (Or.inr h3.symm)
  · rintro ⟨hne, hu, hv, h3⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨hne, (u, v), mem_genericRealizer_edges.mpr ⟨h, hv, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
      rcases h3 with h3 | h3 | h3; exact Or.inl (by omega); exact Or.inl h3; exact Or.inr h3
    · refine ⟨hne, (v, u), mem_genericRealizer_edges.mpr ⟨h, hu, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
      rcases h3 with h3 | h3 | h3; exact Or.inl h3; exact Or.inl (by omega); exact Or.inr h3.symm

theorem genericRealizer_isGenericFolio (G₀ : Graph) (k δ : ℕ) :
    IsGenericFolio (genericRealizer G₀ k δ) (Finset.range k) δ := by
  intro R hdet
  have hRn : R.n ≤ k + δ := by
    have := R.card_le_of_detail_le hdet; rwa [Finset.card_range] at this
  refine ⟨RowModel.mkOfAdj (fun u => insert (k + u.1) (R.label u)) ?_ ?_ ?_ ?_ ?_⟩
  · intro u v hv
    change v < 2 * k + δ
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · have := u.2; omega
    · have := Finset.mem_range.mp (R.label_subset u hv'); omega
  · intro u
    let c := k + u.1
    let S : Finset ℕ := insert c (R.label u)
    have hc_mem : c ∈ S := Finset.mem_insert_self _ _
    have : Nonempty (S : Set ℕ) := ⟨⟨c, hc_mem⟩⟩
    have hreach_c : ∀ x : (S : Set ℕ),
        ((genericRealizer G₀ k δ).adj.induce (S : Set ℕ)).Reachable x ⟨c, hc_mem⟩ := by
      intro x
      by_cases hxc : x.1 = c
      · have hx_eq : x = ⟨c, hc_mem⟩ := Subtype.ext hxc
        rw [hx_eq]
      · have hx_lab : x.1 ∈ R.label u := (Finset.mem_insert.mp x.2).resolve_left hxc
        have hx_k : x.1 < k := Finset.mem_range.mp (R.label_subset u hx_lab)
        have hadj : ((genericRealizer G₀ k δ).adj.induce (S : Set ℕ)).Adj x ⟨c, hc_mem⟩ := by
          change (genericRealizer G₀ k δ).adj.Adj x.1 c
          exact genericRealizer_adj.mpr ⟨hxc, by omega, by have := u.2; omega, Or.inr (Or.inl (by omega))⟩
        exact hadj.reachable
    exact ⟨fun a b => (hreach_c a).trans (hreach_c b).symm⟩
  · intro u v huv
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1 <;> rcases Finset.mem_insert.mp hx2 with heq | hx2
    · exact huv (Fin.ext (by omega))
    · have := Finset.mem_range.mp (R.label_subset v hx2); omega
    · have := Finset.mem_range.mp (R.label_subset u hx1); omega
    · exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hx1 hx2
  · intro u
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨rfl | hx, hxk⟩
      · omega
      · exact hx
    · intro hx; exact ⟨Or.inr hx, Finset.mem_range.mp (R.label_subset u hx)⟩
  · intro u v huv
    refine ⟨k + u.1, Finset.mem_insert_self _ _, k + v.1, Finset.mem_insert_self _ _,
      genericRealizer_adj.mpr ⟨fun h => huv.ne (Fin.ext (by omega)), by have := u.2; omega,
        by have := v.2; omega, Or.inl (by omega)⟩⟩

/-- **Part B (`K_h`-exclusion):** Suppose every valid graph `G'` and nodup vertex list `Y` with
`Y.length < k` admits a valid `(Y, δ)`-folio preserver of order at most `B_prev`. Let
`h = max (B_prev + 1) (3 * k + δ)`. Then any vertex-minimal simple `(Finset.range k, δ)`-folio
preserver `H` with `2 * k + δ < H.n` excludes `K_h` as a minor. -/
theorem minimalPreserver_not_hasMinor_completeGraph {G₀ H : Graph} {k δ B_prev : ℕ}
    (hmin : IsMinimalPreserver G₀ k δ H)
    (hprev : ∀ (G' : Graph) (Y : List ℕ), G'.IsValid → Y.Nodup → (∀ v ∈ Y, v < G'.n) →
      Y.length < k →
      ∃ P' : Graph, P'.IsValid ∧ Y.length ≤ P'.n ∧ P'.n ≤ B_prev ∧
        (∀ i < Y.length, ∀ j < Y.length, P'.adj.Adj i j ↔ G'.adj.Adj (Y.getD i 0) (Y.getD j 0)) ∧
        folioVia P' Y.toFinset (fun v => Y.idxOf v) (by
          intro a ha b hb heq
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hb))
          rw [← h1, ← h2]; simp [heq]) δ = folio G' Y.toFinset δ)
    (hbig : 2 * k + δ < H.n) :
    ¬ (completeGraph (max (B_prev + 1) (3 * k + δ))).HasMinor H := by
  classical
  set h := max (B_prev + 1) (3 * k + δ)
  rintro ⟨M, hMod⟩
  have hwell : IsWellLinkedClique H (Finset.range k) h M := by
    refine ⟨hMod, fun i hi A B hsep hord hkA hdisj => ?_⟩
    -- Since `M.branchSet i` is nonempty and disjoint from `A`, it lies inside `B \ A`.
    have hi_ne : ∃ v, v ∈ M.branchSet i := by
      rcases (hMod.2.2.2.1 i hi).nonempty with ⟨⟨v, hv⟩⟩; exact ⟨v, hv⟩
    -- Every branch `j < h` meets `B`: for `j = i` directly, for `j ≠ i` via the clique edge `(i, j)`!
    have hmeetB : ∀ j : Fin h, ∃ v ∈ B, v ∈ M.branchSet j.1 := by
      intro j
      by_cases hji : j.1 = i
      · rcases hi_ne with ⟨v, hv⟩
        have hv_lt : v < H.n := hMod.2.2.1 i hi v hv
        have hv_notA : v ∉ A := Set.disjoint_left.mp hdisj hv
        have hv_B : v ∈ B := (Finset.mem_union.mp (hsep.1 ▸ Finset.mem_range.mpr hv_lt)).resolve_left hv_notA
        exact ⟨v, hv_B, hji ▸ hv⟩
      · have hmin_lt : min i j.1 < max i j.1 := by omega
        have hmax_lt : max i j.1 < h := by omega
        have he_mem : (min i j.1, max i j.1) ∈ (completeGraph h).edges :=
          mem_completeGraph_edges_iff.mpr ⟨hmin_lt, hmax_lt⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he_mem
        obtain ⟨hm, u, hu, v, hv, hjoin⟩ := hMod.2.2.2.2.2 ⟨idx, hidx⟩
        have hedge : (completeGraph h).edge ⟨idx, hidx⟩ = (min i j.1, max i j.1) := hget
        rw [hedge] at hu hv
        have hadj_uv : H.adj.Adj u v := by
          have hne : u ≠ v := fun heq => by
            subst heq
            exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (lt_trans hmin_lt hmax_lt) _ hmax_lt (Nat.ne_of_lt hmin_lt)) hu hv
          exact ⟨hne, H.edge ⟨_, hm⟩, List.getElem_mem hm, hjoin⟩
        by_cases hle : i ≤ j.1
        · rw [min_eq_left hle, max_eq_right hle] at hu hv
          have hu_notA : u ∉ A := Set.disjoint_left.mp hdisj hu
          have hu_B : u ∈ B := (Finset.mem_union.mp (hsep.1 ▸ Finset.mem_range.mpr (hMod.2.2.1 i hi u hu))).resolve_left hu_notA
          have hv_B : v ∈ B := by
            by_contra hv_notB
            have hv_A : v ∈ A := (Finset.mem_union.mp (hsep.1 ▸ Finset.mem_range.mpr (hMod.2.2.1 j.1 j.2 v hv))).resolve_right hv_notB
            exact hsep.2 v (Finset.mem_sdiff.mpr ⟨hv_A, hv_notB⟩) u (Finset.mem_sdiff.mpr ⟨hu_B, hu_notA⟩) hadj_uv.symm
          exact ⟨v, hv_B, hv⟩
        · rw [min_eq_right (by omega), max_eq_left (by omega)] at hu hv
          have hv_notA : v ∉ A := Set.disjoint_left.mp hdisj hv
          have hv_B : v ∈ B := (Finset.mem_union.mp (hsep.1 ▸ Finset.mem_range.mpr (hMod.2.2.1 i hi v hv))).resolve_left hv_notA
          have hu_B : u ∈ B := by
            by_contra hu_notB
            have hu_A : u ∈ A := (Finset.mem_union.mp (hsep.1 ▸ Finset.mem_range.mpr (hMod.2.2.1 j.1 j.2 u hu))).resolve_right hu_notB
            exact hsep.2 u (Finset.mem_sdiff.mpr ⟨hu_A, hu_notB⟩) v (Finset.mem_sdiff.mpr ⟨hv_B, hv_notA⟩) hadj_uv
          exact ⟨u, hu_B, hu⟩
    choose f hfB hfbr using hmeetB
    have hf_inj : Function.Injective (fun j : Fin h => (⟨f j, hfB j⟩ : B)) := by
      intro a b hab
      by_contra hne
      have hfeq : f a = f b := congrArg Subtype.val hab
      exact Set.disjoint_left.mp (hMod.2.2.2.2.1 a.1 a.2 b.1 b.2 (Fin.val_ne_of_ne hne)) (hfbr a) (hfeq ▸ hfbr b)
    have hh_le_B : h ≤ B.card := by
      simpa using Fintype.card_le_of_injective _ hf_inj
    -- Now apply `hprev` to `induceSorted H B` with `Y` = indices of `S = A ∩ B` in `B.sort (· ≤ ·)`!
    set S := A ∩ B
    set LS := S.sort (· ≤ ·)
    set LB := B.sort (· ≤ ·)
    have hLS_len : LS.length = S.card := S.length_sort (· ≤ ·)
    have hLB_len : LB.length = B.card := B.length_sort (· ≤ ·)
    have hLS_mem : ∀ r < S.card, LS.getD r 0 ∈ S := fun r hr => by
      have hrL : r < LS.length := hLS_len.symm ▸ hr
      rw [List.getD_eq_getElem LS 0 hrL]; exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hrL)
    have hLS_getD : ∀ v ∈ S, LS.getD (LS.idxOf v) 0 = v := fun v hv => by
      have hm := (S.mem_sort (· ≤ ·)).mpr hv
      rw [List.getD_eq_getElem LS 0 (List.idxOf_lt_length_of_mem hm)]; exact List.getElem_idxOf _
    have hLB_getD : ∀ v ∈ B, LB.getD (LB.idxOf v) 0 = v := fun v hv => by
      have hm := (B.mem_sort (· ≤ ·)).mpr hv
      rw [List.getD_eq_getElem LB 0 (List.idxOf_lt_length_of_mem hm)]; exact List.getElem_idxOf _
    let Y : List ℕ := LS.map fun v => LB.idxOf v
    have hY_len : Y.length = S.card := by simp [Y, hLS_len]
    have hY_nd : Y.Nodup := by
      refine List.Nodup.map_on (fun a ha b hb heq => ?_) (S.sort_nodup (· ≤ ·))
      have haB := Finset.mem_of_mem_inter_right ((S.mem_sort (· ≤ ·)).mp ha)
      have hbB := Finset.mem_of_mem_inter_right ((S.mem_sort (· ≤ ·)).mp hb)
      rw [← hLB_getD a haB, ← hLB_getD b hbB, heq]
    have hY_lt : ∀ x ∈ Y, x < (induceSorted H B).n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      rw [induceSorted_n, ← hLB_len]
      exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_inter_right ((S.mem_sort (· ≤ ·)).mp hv)))
    have hS_lt_k : Y.length < k := by rw [hY_len]; rw [Finset.card_range] at hord; exact hord
    obtain ⟨P', hP'v, hP'ge, hP'le, hP'adj, hP'folio⟩ :=
      hprev (induceSorted H B) Y (induceSorted_isSimple H B).1 hY_nd hY_lt hS_lt_k
    have hY_getD : ∀ r < S.card, Y.getD r 0 = LB.idxOf (LS.getD r 0) := fun r hr => by
      have hrY : r < Y.length := hY_len.symm ▸ hr
      have hrL : r < LS.length := hLS_len.symm ▸ hr
      rw [List.getD_eq_getElem Y 0 hrY, List.getD_eq_getElem LS 0 hrL]; simp [Y]
    have hY_idx : ∀ v ∈ S, Y.idxOf (LB.idxOf v) = LS.idxOf v := fun v hv => by
      have hlt : LS.idxOf v < S.card := by
        rw [← hLS_len]; exact List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hv)
      have hltY : LS.idxOf v < Y.length := hY_len.symm ▸ hlt
      have hget : Y[LS.idxOf v]'hltY = LB.idxOf v := by
        simp only [Y, List.getElem_map]
        rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hv))]
      rw [← hget]; exact List.Nodup.idxOf_getElem hY_nd (LS.idxOf v) hltY
    have hP'adj_S : ∀ i < S.card, ∀ j < S.card,
        P'.adj.Adj i j ↔ H.adj.Adj (LS.getD i 0) (LS.getD j 0) := by
      intro i hi j hj
      rw [hP'adj i (by omega) j (by omega), hY_getD i hi, hY_getD j hj, induceSorted_adj]
      have hli : LB.idxOf (LS.getD i 0) < B.card := by
        rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_inter_right (hLS_mem i hi)))
      have hlj : LB.idxOf (LS.getD j 0) < B.card := by
        rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_inter_right (hLS_mem j hj)))
      rw [hLB_getD _ (Finset.mem_of_mem_inter_right (hLS_mem i hi)),
          hLB_getD _ (Finset.mem_of_mem_inter_right (hLS_mem j hj))]
      simp only [hli, hlj, true_and]
    have hinj_LS : Set.InjOn (fun v => LS.idxOf v) (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have h := congrArg (fun idx => LS.getD idx 0) heq
      rwa [hLS_getD a ha, hLS_getD b hb] at h
    have hinj_LB : Set.InjOn (fun v => LB.idxOf v) (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have h := congrArg (fun idx => LB.getD idx 0) heq
      rwa [hLB_getD a (Finset.mem_of_mem_inter_right ha),
           hLB_getD b (Finset.mem_of_mem_inter_right hb)] at h
    have hP'folio_S :
        folioVia P' S (fun v => LS.idxOf v) hinj_LS δ =
        folioVia (induceSorted H B) S (fun v => LB.idxOf v) hinj_LB δ := by
      rw [folioVia_eq_iff]
      intro R hdet
      have hY_toFinset : Y.toFinset = S.image (fun v => LB.idxOf v) := by
        ext x; simp only [Y, List.mem_toFinset, List.mem_map, Finset.mem_image, LS, Finset.mem_sort]
      let R_Y : Row Y.toFinset :=
        { n := R.n
          graph := R.graph
          label := fun u => (R.label u).image fun v => LB.idxOf v
          label_subset := fun u => by rw [hY_toFinset]; exact Finset.image_subset_image (R.label_subset u)
          label_disjoint := fun u v huv => by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hz2 with ⟨b, hb, heq⟩
            have hab := hinj_LB (R.label_subset v hb) (R.label_subset u ha) heq
            subst hab; exact Finset.disjoint_left.mp (R.label_disjoint u v huv) ha hb }
      have hRY_det : R_Y.detail ≤ δ := by
        have : R_Y.detail = R.detail := by unfold Row.detail; congr 1; ext u; simp [R_Y]
        omega
      have hinj_Y : Set.InjOn (fun v => Y.idxOf v) (Y.toFinset : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha))
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hb))
        have h := congrArg (fun idx => Y.getD idx 0) heq
        rw [List.getD_eq_getElem Y 0 (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha)),
            List.getD_eq_getElem Y 0 (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hb)), h1, h2] at h
        exact h
      have hiff : (R_Y.map (fun v => Y.idxOf v) hinj_Y).HasModel P' ↔ R_Y.HasModel (induceSorted H B) := by
        have hfv := hP'folio
        rw [← folioVia_id, folioVia_eq_iff] at hfv
        have h := hfv R_Y hRY_det
        rwa [Row.map_id_hasModel_iff] at h
      have h1 : (R.map (fun v => LS.idxOf v) hinj_LS).HasModel P' ↔
          (R_Y.map (fun v => Y.idxOf v) hinj_Y).HasModel P' := by
        have hlab : ∀ u, (R.map (fun v => LS.idxOf v) hinj_LS).label u =
            (R_Y.map (fun v => Y.idxOf v) hinj_Y).label u := by
          intro u; ext z; simp only [Row.map, R_Y, Finset.mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨LB.idxOf v, ⟨v, hv, rfl⟩, hY_idx v (R.label_subset u hv)⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact ⟨v, hv, (hY_idx v (R.label_subset u hv)).symm⟩
        have himg : S.image (fun v => LS.idxOf v) = Y.toFinset.image (fun v => Y.idxOf v) := by
          ext z; simp only [hY_toFinset, Finset.mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact ⟨LB.idxOf v, ⟨v, hv, rfl⟩, hY_idx v hv⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (hY_idx v hv).symm⟩
        constructor
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg.symm).trans ((M.branch_inter_names u).trans (hlab u)))
            (fun u v huv => M.exists_adj_join huv)⟩
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) himg).trans ((M.branch_inter_names u).trans (hlab u).symm))
            (fun u v huv => M.exists_adj_join huv)⟩
      have h2 : (R.map (fun v => LB.idxOf v) hinj_LB).HasModel (induceSorted H B) ↔
          R_Y.HasModel (induceSorted H B) := by
        constructor
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) hY_toFinset).trans (M.branch_inter_names u))
            (fun u v huv => M.exists_adj_join huv)⟩
        · rintro ⟨M⟩
          exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
            (fun u => (congrArg (M.branch u ∩ ·) hY_toFinset.symm).trans (M.branch_inter_names u))
            (fun u v huv => M.exists_adj_join huv)⟩
      rw [h1, h2]; exact hiff
    have hS_le_P' : (A ∩ B).card ≤ P'.n := by rw [← hY_len]; exact hP'ge
    have hB_le : B.card ≤ P'.n :=
      minimalPreserver_separation_le hmin hsep hkA hP'v hS_le_P' hP'adj_S hP'folio_S
    omega
  -- By `kps_lemma_8_1`, `H` has generic `(Finset.range k, δ)`-folio!
  have hgen : IsGenericFolio H (Finset.range k) δ :=
    (kps_lemma_8_1 hmin.1.1.1 (Finset.range_mono hmin.1.2.1) (by rw [Finset.card_range]; omega) hwell).2.1
  -- Hence `genericRealizer G₀ k δ` satisfies `PreservesRange G₀ k δ`!
  have hreal_pres : PreservesRange G₀ k δ (genericRealizer G₀ k δ) := by
    refine ⟨genericRealizer_isSimple G₀ k δ, by simp [genericRealizer]; omega, ?_, ?_⟩
    · intro i hi j hj
      rw [genericRealizer_adj]
      have hlt : i < 2 * k + δ ∧ j < 2 * k + δ := ⟨by omega, by omega⟩
      have hnot : ¬ k ≤ i ∧ ¬ k ≤ j := ⟨by omega, by omega⟩
      constructor
      · rintro ⟨_, _, _, h | h | h⟩; exact absurd h hnot.1; exact absurd h hnot.2; exact h
      · intro hadj; exact ⟨G₀.adj.ne_of_adj hadj, hlt.1, hlt.2, Or.inr (Or.inr hadj)⟩
    · rw [← hmin.1.2.2.2, folio_eq_iff]
      intro R hdet
      exact ⟨fun _ => hgen R hdet, fun _ => genericRealizer_isGenericFolio G₀ k δ R hdet⟩
  have hle := hmin.2 (genericRealizer G₀ k δ) hreal_pres
  change H.n ≤ 2 * k + δ at hle
  omega

end

end MinorDecomp

