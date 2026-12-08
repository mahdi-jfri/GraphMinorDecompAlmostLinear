module

public import MinorDecomp.Lean.UnbrLeanEnumTest
import MinorDecomp.Wram.FastArithHook

/-!
# The test of a candidate pair (Korhonen, Lemma 15.17)

The proof of Lemma 15.17 (`lem:compwelstrucleanwit`) tests each candidate
pair `(D, R)`: with `C = D \ R` and `A = N[C]`, it checks whether `(A, V(G) \ C, t, t)` is a
well-structured non-`k`-lean-witness. By `isWellStructured_of_wsAccept` this is the test
`WSAccept`. The program `wsTest` decides it from the adjacency arrays and, when it passes,
writes `C` into an output array. It takes `O(s²)` steps.

`WSAcceptL` is `WSAccept` with the neighbourhoods read from the lists `N u`, and
`wsAcceptL_iff` shows that the two agree.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The test `WSAccept` with `N(C)` read from the lists `N u`: with `C = D \ R` and
`K = (⋃_{u ∈ C} N u) \ C`, the set `C` is not empty, each vertex of `R` has a neighbour in `C`,
`|C| + |K| < s`, `|K| < k` and `|K| < |X ∩ C| + |X ∩ K|`. -/
def WSAcceptL (N : ℕ → List ℕ) (s k : ℕ) (X D R : Finset ℕ) : Prop :=
  (D \ R).Nonempty ∧ (∀ x ∈ R, ∃ y ∈ N x, y ∈ D \ R) ∧
    (D \ R).card + (wsNB N (D \ R) \ (D \ R)).card < s ∧ (wsNB N (D \ R) \ (D \ R)).card < k ∧
    (wsNB N (D \ R) \ (D \ R)).card < (X ∩ (D \ R)).card + (X ∩ (wsNB N (D \ R) \ (D \ R))).card

/-- The two forms of the test agree. -/
theorem wsAcceptL_iff {G : Graph} {N : ℕ → List ℕ} (hN : G.IsAdjList N) (hG : G.IsValid)
    {s k : ℕ} {X D R : Finset ℕ} (hD : D ⊆ Finset.range G.n) (hRD : R ⊆ D) :
    WSAcceptL N s k X D R ↔ WSAccept G s k X D R := by
  have hC : D \ R ⊆ Finset.range G.n := Finset.sdiff_subset.trans hD
  unfold WSAcceptL WSAccept
  rw [← setNbr_eq_wsNB hN hG hC]
  have hR : (∀ x ∈ R, ∃ y ∈ N x, y ∈ D \ R) ↔ R ⊆ G.setNbr (D \ R) := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, hyC⟩ := h x hx
      have hx' : x < G.n := Finset.mem_range.mp (hD (hRD hx))
      rw [Graph.mem_setNbr hG]
      exact ⟨fun h' => (Finset.mem_sdiff.mp h').2 hx, y, hyC, ((hN x hx').2 y).mp hy |>.symm⟩
    · intro h x hx
      obtain ⟨_, u, hu, hux⟩ := (Graph.mem_setNbr hG).mp (h hx)
      have hx' : x < G.n := Finset.mem_range.mp (hD (hRD hx))
      exact ⟨u, ((hN x hx').2 u).mpr hux.symm, hu⟩
  rw [hR]

/-- `|D \ R| = |D| - |R|` for `D` given by a list without repeats. -/
lemma card_sdiff_of_nodup {Dl : List ℕ} (hnd : Dl.Nodup) {R : Finset ℕ} (hRD : R ⊆ Dl.toFinset) :
    (Dl.toFinset \ R).card = Dl.length - R.card := by
  rw [Finset.card_sdiff_of_subset hRD, List.toFinset_card_of_nodup hnd]

lemma wsRok_eq_one_iff {N : ℕ → List ℕ} {Dl : List ℕ} {R : Finset ℕ} (hRD : R ⊆ Dl.toFinset) :
    wsRok N Dl.toFinset R Dl = 1 ↔ ∀ x ∈ R, ∃ y ∈ N x, y ∈ Dl.toFinset \ R := by
  unfold wsRok
  split_ifs with h
  · simp only [true_iff]
    exact fun x hx => h x (List.mem_toFinset.mp (hRD hx)) hx
  · simp only [false_iff]
    exact fun H => h fun x _ hx => H x hx

lemma length_filter_notMem {Dl : List ℕ} (hnd : Dl.Nodup) (R : Finset ℕ) :
    (Dl.filter (fun x => x ∉ R)).length = (Dl.toFinset \ R).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext x
  simp

lemma take_wsOut (L : List ℕ) (R : Finset ℕ) (ob : List ℕ) :
    (wsOut L R ob).take (L.filter (fun x => x ∉ R)).length = L.filter (fun x => x ∉ R) := by
  simp [wsOut]

/-- Decide the test of the pair given by the first `a` entries at `dP` and the states at `st`
(`b = |R|`), and, when it passes, write `C` at `ob` and return `|C|`; else return `0`. -/
wram_def wsTest (mk cl rc cx wr : ℕ) (o, nb, s, k, xm, st, dP, nm, ob, a, b) {
  if b < a {
    nc := mk(o, nb, st, nm, dP, a)
    xn := cl(o, nb, st, xm, nm, dP, a)
    ok := rc(o, nb, st, dP, a)
    xc := cx(st, xm, dP, a)
    if ok == 1 {
      if nc < s - (a - b) {
        if nc < k {
          if nc - xn < xc {
            r := wr(st, dP, ob, a)
            return r
          }
        }
      }
    }
  }
  return 0
}

/-- `wsTest` for the pair `(D, R)`, `D` given by the list `Dl` without repeats, a prefix of
`buf`, with `|D| < s` and the vertices of `D` of degree `< s`. The marks of `X` are at `xm`,
and the scratch array at `nm` is zero before and after. If the test `WSAcceptL` passes, the
result is `|C| ≠ 0` and `C` is the list of the first `|C|` cells of the output array; else the
result is `0`. -/
def wsTestSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ × Finset ℕ × List ℕ × List ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, N, s, k, X, Dl, buf, R, ob) args =>
    ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ),
    ⌜args = [o, nb, s, k, xm, st, dP, nm, obP, Dl.length, R.card] ∧
      (∀ x < n, ∀ y ∈ N x, y < n) ∧ (∀ u ∈ Dl, u < n) ∧ (∀ u ∈ Dl, (N u).length < s) ∧
      Dl <+: buf ∧ Dl.Nodup ∧ R ⊆ Dl.toFinset ∧ Dl.length < s ∧ Dl.length ≤ ob.length ∧
      2 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n X) * Assn.list st (wsSt n Dl.toFinset R) *
      Assn.list dP buf * Assn.list nm (wsMarks n ∅) * Assn.list obP ob
  post := fun (n, N, s, k, X, Dl, buf, R, ob) args r =>
    ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (st : ℕ) (dP : ℕ) (nm : ℕ) (obP : ℕ) (ob' : List ℕ),
    ⌜args = [o, nb, s, k, xm, st, dP, nm, obP, Dl.length, R.card] ∧ ob'.length = ob.length ∧
      (r ≠ 0 → WSAcceptL N s k X Dl.toFinset R ∧ r = (Dl.toFinset \ R).card ∧
        ob'.take r = Dl.filter (fun x => x ∉ R)) ∧
      (r = 0 → ¬ WSAcceptL N s k X Dl.toFinset R)⌝ *
    Assn.adj o nb n N * Assn.list xm (wsMarks n X) * Assn.list st (wsSt n Dl.toFinset R) *
      Assn.list dP buf * Assn.list nm (wsMarks n ∅) * Assn.list obP ob'

theorem wsTest_meets {w : ℕ} {p : Program} {f mk cl rc cx wr : ℕ}
    (hp : p.procs[f]? = some (wsTest mk cl rc cx wr))
    (hmk : Meets w p mk ((wsMarkAllSpec w).withCost fun x _ =>
      x.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20))
    (hcl : Meets w p cl ((wsClearAllSpec w).withCost fun x _ =>
      x.2.2.2.2.1.length * (45 * x.2.2.1 + 60) + 20))
    (hrc : Meets w p rc ((wsRchkSpec w).withCost fun x _ =>
      x.2.2.2.1.length * (25 * x.2.2.1 + 50) + 20))
    (hcx : Meets w p cx ((wsCxSpec w).withCost fun x _ => 30 * x.2.2.1.length + 20))
    (hwr : Meets w p wr ((wsWriteSpec w).withCost fun x _ => 35 * x.2.1.length + 20)) :
    Meets w p f ((wsTestSpec w).withCost fun x _ =>
      x.2.2.2.2.2.1.length * (115 * x.2.2.1 + 240) + 200) := by
  sep_enter ⟨n, N, s, k, X, Dl, buf, R, ob⟩ with hNn hDn hDs hpre hnd hRD hDls hob hw
  have hCc := card_sdiff_of_nodup hnd hRD
  have hRc : R.card ≤ Dl.length := by
    have := Finset.card_le_card hRD
    rwa [List.toFinset_card_of_nodup hnd] at this
  sep_step
  · sep_step
    sep_step from (n, N, s, Dl, buf, R)
    sep_step
    sep_step from (n, N, s, X, Dl, buf, R)
    sep_step
    sep_step from (n, N, s, Dl, buf, R)
    sep_step
    sep_step from (n, X, Dl, buf, R)
    subst hnc hxn hok hxc
    wr_set C := Dl.toFinset \ R with hC
    wr_set K := wsNB N C \ C with hK
    have hXK : (X ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
    have hacc : WSAcceptL N s k X Dl.toFinset R ↔ (R.card < Dl.length ∧
        wsRok N Dl.toFinset R Dl = 1 ∧ K.card < s - (Dl.length - R.card) ∧ K.card < k ∧
        K.card - (X ∩ K).card < (X ∩ C).card) := by
      rw [wsRok_eq_one_iff hRD]
      unfold WSAcceptL
      rw [← hC, ← hK, Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, hCc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by wr_omega, h2, by wr_omega, h4, by wr_omega⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨by wr_omega, h2, by wr_omega, h4, by wr_omega⟩
    sep_step
    · sep_step
      · sep_step
        · sep_step
          · have hyes : WSAcceptL N s k X Dl.toFinset R := hacc.mpr ⟨hcond, hcond_1, hcond_2,
              hcond_3, hcond_4⟩
            have hlen : (Dl.filter (fun x => x ∉ R)).length = C.card := length_filter_notMem hnd R
            have hpos : 0 < C.card := by wr_omega
            have hwl := length_wsOut (L := Dl) (R := R) (ob := ob) (by wr_omega)
            have htk := take_wsOut Dl R ob
            sep_step
            sep_step from (n, Dl, buf, R, ob)
            sep_step
            intro _
            rw [← hC, hr]
            exact ⟨hyes, hlen, htk⟩
          · have hno : ¬ WSAcceptL N s k X Dl.toFinset R := fun h => by have := (hacc.mp h).2.2.2.2; wr_omega
            sep_run
            exact fun _ => hno
        · have hno : ¬ WSAcceptL N s k X Dl.toFinset R := fun h => by have := (hacc.mp h).2.2.2.1; wr_omega
          sep_run
          exact fun _ => hno
      · have hno : ¬ WSAcceptL N s k X Dl.toFinset R := fun h => by have := (hacc.mp h).2.2.1; wr_omega
        sep_run
        exact fun _ => hno
    · have hno : ¬ WSAcceptL N s k X Dl.toFinset R := fun h => hcond_1 (hacc.mp h).2.1
      sep_run
  · have hno : ¬ WSAcceptL N s k X Dl.toFinset R := by
      intro h
      have := Finset.card_pos.mpr h.1
      wr_omega
    sep_run

end MinorDecomp
