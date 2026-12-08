module

public import MinorDecomp.Nest.Lemma108In107Top
public import MinorDecomp.Nest.Lemma108Choice
public import MinorDecomp.Nest.L108CylRaysMath
public import MinorDecomp.Drivers.SmallSocietyBounds
import MinorDecomp.Wram.FastArithHook

/-!
# Length bounds for the split step

The time and memory of `splitEntry` must be linear in `s = |S| + |state|` at fixed `p, B, x`. The
words that the split builds are bounded here by `s`.

* `l108Sub_encode_le`: a transaction of `k` chosen paths of `Q` has at most `1 + k (|Q| + 2)`
  words, where `|Q|` is the number of words of `Q`.
* `SplitInput.Q_encode_le`: `|Q| ≤ 4n + 1`, since the paths of `Q` are disjoint.
* `SplitInput.rotCyl_le`: the rotated cylinder has at most as many words as the state.
* `L108In107Idx.words_le_room`, `PlanarChoice.room_le`: the input of Lemma 10.7 fits in its room,
  and the room is at most `l108RoomB`.
* `lemma108M_div`: the split reads `max (D p, p)` from `t = m x`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Transactions of chosen paths -/

/-- The bound on the words of a transaction of `k` paths, each a path of a transaction with
`Qe` words or empty. -/
def l108TxB (k Qe : ℕ) : ℕ := 1 + k * (Qe + 2)

/-- A path of `Ps`, or the empty path, has at most `|Ps| + 2` words. -/
theorem l108_getD_encode_le (Ps : List Path) (a : ℕ) :
    (Ps.getD a ⟨[], []⟩).encode.length ≤ (Transaction.mk Ps).encode.length + 2 := by
  by_cases ha : a < Ps.length
  · rw [List.getD_eq_getElem _ _ ha]
    have hsub : (Ps[a]).encode.length ≤ (Ps.flatMap Path.encode).length := by
      rw [List.length_flatMap]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨Ps[a], List.getElem_mem ha, rfl⟩)
    simp only [Transaction.encode, List.length_cons]
    wr_omega
  · rw [List.getD_eq_default _ _ (by wr_omega)]
    simp [Path.encode, encList]

/-- **A transaction of chosen paths of `Ps`** has at most `1 + k (|Ps| + 2)` words. -/
theorem l108Sub_encode_le (Ps : List Path) (idx : List ℕ) :
    (Transaction.mk (l108Sub Ps idx)).encode.length ≤
      l108TxB idx.length (Transaction.mk Ps).encode.length := by
  unfold l108TxB l108Sub
  simp only [Transaction.encode, List.length_cons, List.length_flatMap, List.map_map]
  have : ((idx.map ((fun P => P.encode.length) ∘ fun a => Ps.getD a ⟨[], []⟩))).sum ≤
      idx.length * ((Transaction.mk Ps).encode.length + 2) := by
    induction idx with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp]
      have := l108_getD_encode_le Ps a
      simp only [Transaction.encode, List.length_cons] at this ih ⊢
      wr_nlinarith
  simp only [Transaction.encode, List.length_cons, List.length_flatMap] at this ⊢
  wr_omega

/-! ## The split input -/

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-- The matching of the split input, in the form of `l108PiSpec`. -/
theorem hit_matching : IsHitMatching I.cyl x I.Q I.π :=
  ⟨by have := I.t_ge; have := I.u_def; simp only [SplitInput.t] at *; wr_omega, I.hpairs⟩

/-- **The words of `Q`**: at most `4n + 1`, since its paths are disjoint. -/
theorem Q_encode_le : I.Q.encode.length ≤ 4 * I.S.graph.n + 1 := by
  have h := Transaction.tagged_encode_length_le (n := I.S.graph.n) I.hQ (fun v hv => hv)
  simp only [List.length_cons] at h
  wr_omega

/-- **The rotated cylinder** has at most as many words as the state. -/
theorem rotCyl_le (a : ℕ) :
    (encodeCylinder I.cyl.T I.cyl.hR I.cyl.arcChoice I.cyl.hN (I.rotRay a)).length ≤
      (encodeBankedCylinder I.cyl).length :=
  l108Cyl_encode_length_le_of_inj I.cyl.T I.cyl.hR I.cyl.arcChoice I.cyl.hN I.cyl.allRadials
    (I.rotBack_injective a)

/-- The state has at least `11 + 5t` words. -/
theorem state_length_ge : 11 + 5 * I.t ≤ (encodeBankedCylinder I.cyl).length := by
  show 11 + 5 * I.t ≤ (encParts I.cyl.l108Parts).length
  rw [encParts_length, I.cyl.l108Parts_length]
  simp only [SplitInput.t]
  wr_omega

end SplitInput

/-! ## The input of Lemma 10.7 -/

namespace L108In107Idx

variable (J : L108In107Idx)

/-- The input of Lemma 10.7 fits in the room of `l108In107W`. -/
theorem words_le_room : J.words.length ≤ J.room := by
  have h5 := l108GapList_length_le J.t (l108GapLo J.πw J.sw J.t J.sw.length 0)
    (l108GapHi J.πw J.sw J.t J.sw.length 0) 0 0 0 []
  have hg0 : (J.gap 0).length ≤ J.t := le_trans (List.length_filter_le _ _) (by simp)
  have hg1 : (J.gap 1).length ≤ J.t := le_trans (List.length_filter_le _ _) (by simp)
  have hgp : J.gp.length = 2 * J.gw.length := by
    simp only [L108In107Idx.gp, l108GPairW, List.length_flatMap, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  have hblk : (l108BlkW J.πw J.sw J.t J.sw.length).length = 2 * J.sw.length := by
    simp [l108BlkW]
  rw [words, parts, l108_encParts7]
  simp only [List.length_append, List.length_cons, List.length_nil]
  unfold room
  wr_omega

end L108In107Idx

/-- The bound on the room of the input of Lemma 10.7: `S0` words of the state, `Qe` words of `Q`,
`r` paths in the group and `t` radial paths. -/
def l108RoomB (S0 Qe r t : ℕ) : ℕ :=
  9 + (S0 + (l108TxB r Qe + (l108TxB 4 Qe + (8 + (2 * r + (t + t))))))

namespace SplitInput.PlanarChoice

variable {p B x M : ℕ} {I : SplitInput p B x M} {r : ℕ} (pc : I.PlanarChoice r)

/-- At most four guards. -/
theorem guards_length_le : pc.guards.length ≤ 4 := by
  rcases pc.guards_spec with ⟨m, h, -⟩ | ⟨a, b, c, d, h, -⟩ <;> rw [h] <;> simp

/-- **The room of the input of Lemma 10.7** is at most `l108RoomB`. -/
theorem room_le : pc.in107Idx.room ≤
    l108RoomB (encodeBankedCylinder I.cyl).length I.Q.encode.length r I.t := by
  have hc := I.rotCyl_le pc.shift
  have hL := l108Sub_encode_le I.Q.paths pc.sw
  have hG := l108Sub_encode_le I.Q.paths pc.gw
  have hg := pc.guards_length_le
  have hsw : pc.sw.length = r := by simp
  have hgw : pc.gw.length ≤ 4 := by simpa using hg
  have hG4 : l108TxB pc.gw.length (Transaction.mk I.Q.paths).encode.length ≤
      l108TxB 4 (Transaction.mk I.Q.paths).encode.length := by
    unfold l108TxB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hgw) _
  rw [hsw] at hL
  unfold L108In107Idx.room l108RoomB
  simp only [in107Idx, L108In107Idx.txL, L108In107Idx.txG]
  have : (Transaction.mk I.Q.paths) = I.Q := rfl
  rw [this] at hL hG hG4
  wr_omega

end SplitInput.PlanarChoice

/-! ## The width of the group from `t` -/

/-- **The split reads `max (D p, p)` from `t = m x`**: `t / (512 x) - k² - B` with `k = 2B - 1`. -/
theorem lemma108M_div (D : ℕ → ℕ) (p B x : ℕ) (hx : 0 < x) :
    lemma108M D p B * x / (512 * x) - (B + B - 1) * (B + B - 1) - B = max (D p) p := by
  unfold lemma108M
  rw [show 512 * (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) * x =
      (max (D p) p + (2 * B - 1) * (2 * B - 1) + B) * (512 * x) by ring,
    Nat.mul_div_cancel _ (by wr_omega), show B + B - 1 = 2 * B - 1 by wr_omega]
  wr_omega

end

end MinorDecomp
