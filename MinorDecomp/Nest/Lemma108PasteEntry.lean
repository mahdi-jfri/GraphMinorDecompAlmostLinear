module

public import MinorDecomp.Nest.Lemma108PasteProg
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The entry `pasteEntry` of the program of Lemma 10.8

`l108PasteE` pastes the answers of the two children into the disk of the split, as in the proof of
Lemma 10.2. The glue is in the format `l108GlueRep`: the
deleted vertices `Zl` of the split, the words of the glue rendition `l108GlueRend`, and the lists
that give the two embeddings. The entry

1. writes the deleted vertices of the parent after the header: `Zl`, then the images of those of
   the two children (`l108PZ`);
2. pastes the answer of child 1 into the cell on hole 1 of the glue rendition, and then the answer
   of child 2 into the cell on hole 2 of the result, with the paste into a cell of Lemma 10.1
   (`"pc:paste"`, `cellPasteMod_meetsW`);
3. writes the answer of the parent: the deleted vertices, then the words of the result read as a
   disk rendition (`l108Conv`).

By `l108_paste_nodeAnswer` this is an answer of the parent. `l108PasteE_meets`: the entry meets
`pasteEntrySpec` for the glue format `l108GlueRep`, in time and memory
`lemma108Tpaste (p, B) s = 10¹⁰ (s + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The time and memory of `pasteEntry`. -/
def lemma108Tpaste (_pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  10000000000 * (s + 1)

theorem lemma108Tpaste_linear : LinearCost lemma108Tpaste :=
  ⟨fun _ => 10000000000, Computable.const _, fun _ _ => le_rfl⟩

/-! ## Layouts -/

/-- The glue, split into its header and its six parts. -/
theorem l108_glue_split (gP : ℕ) (a b c d e f : List ℕ) :
    Assn.list gP (encParts [a, b, c, d, e, f]) =
      Assn.list gP [6, 8, 8 + a.length, 8 + a.length + b.length,
        8 + a.length + b.length + c.length, 8 + a.length + b.length + c.length + d.length,
        8 + a.length + b.length + c.length + d.length + e.length,
        8 + a.length + b.length + c.length + d.length + e.length + f.length] *
      Assn.list (gP + 8) a * Assn.list (gP + (8 + a.length)) b *
      Assn.list (gP + (8 + a.length + b.length)) c *
      Assn.list (gP + (8 + a.length + b.length + c.length)) d *
      Assn.list (gP + (8 + a.length + b.length + c.length + d.length)) e *
      Assn.list (gP + (8 + a.length + b.length + c.length + d.length + e.length)) f := by
  have h8 : ([6, 8, 8 + a.length, 8 + a.length + b.length,
      8 + a.length + b.length + c.length, 8 + a.length + b.length + c.length + d.length,
      8 + a.length + b.length + c.length + d.length + e.length,
      8 + a.length + b.length + c.length + d.length + e.length + f.length] : List ℕ).length =
      8 := rfl
  rw [l108_encParts6]
  simp only [Assn.list_append]
  rw [h8]
  simp only [Nat.add_assoc, mul_assoc]

/-- The answer of a child, split into the number of deleted vertices, the deleted vertices and
the rendition. -/
theorem l108_out_split (o : ℕ) (Z B : List ℕ) :
    Assn.list o (encList Z ++ B) =
      (o ↦ Z.length) * Assn.list (o + 1) Z * Assn.list (o + 1 + Z.length) B := by
  simp only [encList, List.cons_append, Assn.list_cons, Assn.list_append, mul_assoc]

/-- The deleted vertices of the parent, split into the three lists. -/
theorem l108_zall_split (zA : ℕ) (Zl Z₁ Z₂ : List ℕ) (g₁ g₂ : ℕ → ℕ) :
    Assn.list zA (Zl ++ Z₁.map g₁ ++ Z₂.map g₂) =
      Assn.list zA Zl * Assn.list (zA + Zl.length) (Z₁.map g₁) *
        Assn.list (zA + Zl.length + Z₁.length) (Z₂.map g₂) := by
  simp only [Assn.list_append, List.length_map, List.length_append, Nat.add_assoc]

/-- The answer of the parent, joined. -/
theorem l108_answer_join (v : ℕ) (Z D : List ℕ) :
    (v ↦ Z.length) * Assn.list (v + 1) Z * Assn.list (v + 1 + Z.length) D =
      Assn.list v (encList Z ++ D) :=
  (l108_out_split v Z D).symm

/-- The free words of the entry: the header, the deleted vertices, and the rest. -/
theorem l108_paste_free (hp K X : ℕ) (hX : 2 + K ≤ X) :
    Assn.free hp X = (hp ↦ 0) * (hp + 1 ↦ 0) * Assn.free (hp + 2) K *
      Assn.free (hp + 2 + K) (X - (2 + K)) := by
  have e : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by simp [Assn.free]
  rw [show X = 1 + 1 + K + (X - (2 + K)) by wr_omega, Assn.free_add', Assn.free_add',
    Assn.free_add', e, e, show 1 + 1 + K + (X - (2 + K)) - (2 + K) = X - (2 + K) by wr_omega]
  simp only [show hp + (1 + 1) = hp + 2 by wr_omega, show hp + (1 + 1 + K) = hp + 2 + K by wr_omega,
    mul_assoc]

/-- The free words after the second paste: the answer of the parent, the free words of the
caller, and the rest. -/
theorem l108_out_free (v K L rem X : ℕ) (hX : 1 + K + L + rem ≤ X) :
    Assn.free v X = (v ↦ 0) * Assn.free (v + 1) K * Assn.free (v + 1 + K) L *
      Assn.free (v + 1 + K + L) rem * Assn.free (v + 1 + K + L + rem) (X - (1 + K + L + rem)) := by
  have e : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by simp [Assn.free]
  rw [show X = 1 + K + L + rem + (X - (1 + K + L + rem)) by wr_omega, Assn.free_add',
    Assn.free_add', Assn.free_add', Assn.free_add', e,
    show 1 + K + L + rem + (X - (1 + K + L + rem)) - (1 + K + L + rem) =
      X - (1 + K + L + rem) by wr_omega]
  simp only [show v + (1 + K + L + rem) = v + 1 + K + L + rem by wr_omega,
    show v + (1 + K + L) = v + 1 + K + L by wr_omega, show v + (1 + K) = v + 1 + K by wr_omega,
    mul_assoc]

/-- Two blocks, one after the other, make one block. -/
theorem l108_blocks_join {P Q : Assn} {a n b k : ℕ} (hP : P ≤ Assn.block a n)
    (hQ : Q ≤ Assn.block b k) (hb : b = a + n) : P * Q ≤ Assn.block a (n + k) :=
  le_trans (Assn.mul_le_mul_of_le le_rfl hQ) (surf_block_after hP hb)

/-- The area from the deleted vertices to the end of the second paste is one block. -/
theorem l108_final_block {zA h1 v1 v2 r1P r2P x1 y1 x2 y2 : ℕ} {Z W1 W2 : List ℕ}
    (hh1 : h1 = zA + Z.length) (a1 : h1 + 2 ≤ r1P) (b1 : r1P + W1.length ≤ v1)
    (a2 : v1 + 2 ≤ r2P) (b2 : r2P + W2.length ≤ v2) :
    Assn.list zA Z * ((h1 ↦ x1) * (h1 + 1 ↦ y1) * Assn.block (h1 + 2) (r1P - (h1 + 2)) *
      Assn.list r1P W1 * Assn.block (r1P + W1.length) (v1 - (r1P + W1.length))) *
    ((v1 ↦ x2) * (v1 + 1 ↦ y2) * Assn.block (v1 + 2) (r2P - (v1 + 2)) *
      Assn.list r2P W2 * Assn.block (r2P + W2.length) (v2 - (r2P + W2.length))) ≤
    Assn.block zA (v2 - zA) := by
  rw [show v2 - zA = Z.length + (v1 - h1) + (v2 - v1) by wr_omega]
  exact l108_blocks_join (l108_blocks_join (Assn.list_le_block rfl) (l108_region_block a1 b1) hh1)
    (l108_region_block a2 b2) (by wr_omega)

/-! ## The sizes of the pastes -/

/-- The entries of the list of the images of the vertices are vertices of `G`. -/
theorem SocietyEmbed.lt_of_mem_vl {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {emb : SocietyEmbed S_c G V E Ω} {vl el : List ℕ} (h : emb.IsListedBy vl el) {v : ℕ}
    (hv : v ∈ vl) : v < G.n := by
  obtain ⟨u, hu, rfl⟩ := (emb.hv_img v).mp ((SocietyEmbed.mem_vl_iff h v).mp hv)
  exact emb.hv_lt u hu

/-- The table of labels of a paste is at most the number of vertices of `G`, when the vertices
that `R` draws and the entries of `vEmb` are vertices of `G`. -/
theorem l108_labBound_le {idx : CellPasteIdx} (hpre : CellPastePre idx)
    (hV : ∀ v ∈ idx.V, v < idx.G.n) (hv : ∀ v ∈ idx.vEmb, v < idx.G.n) :
    idx.labBound ≤ idx.G.n :=
  CellPasteIdx.labBound_le (fun x v hx => hV v (hpre.1.2.1 v ⟨x, hx⟩)) hv

/-- The output of a paste is shorter than its cost. -/
theorem l108_out_le {h oP v c : ℕ} {out : List ℕ} (h1 : h + 2 ≤ oP) (h2 : oP + out.length ≤ v)
    (h3 : v ≤ h + c) : out.length ≤ c := by wr_omega

/-- The words of the disk rendition are at most those of the surface rendition. -/
theorem l108DiskW_le (M : NodeMap) (Ω : List ℕ) (f : ℕ) (rest : List Cell) :
    (l108DiskW M f rest).length ≤ (l108SurfW M Ω f rest).length := by
  rw [l108SurfW_eq, l108DiskW_eq]
  simp only [List.length_append, List.length_cons, List.length_nil]
  wr_omega

/-! ## The entry -/

/-- **`pasteEntry` of the program of Lemma 10.8.** The glue at `gP` has the header `[6, 8, …]`
and the six parts `Zl`, the words of the glue rendition, `vl₁`, `el₁`, `vl₂`, `el₂`. The answers
of the children are at `o1P` and `o2P`. The header of the output is at `hp`, the deleted vertices
of the parent at `hp + 2`, then the area of the first paste at `h1`, of the second at `v1`, and
the answer at `v2`. -/
wram_def l108PasteE (pasteP zP convP copyP : ℕ) (p, B, gP, gl, o1P, o1l, o2P, o2l, hp) {
  rs := mem[gP + 2]
  v1s := mem[gP + 3]
  e1s := mem[gP + 4]
  v2s := mem[gP + 5]
  e2s := mem[gP + 6]
  ee := mem[gP + 7]
  k1 := mem[o1P]
  k2 := mem[o2P]
  zl := rs - 8
  rl := v1s - rs
  v1l := e1s - v1s
  e1l := v2s - e1s
  v2l := e2s - v2s
  e2l := ee - e2s
  b1l := o1l - (1 + k1)
  b2l := o2l - (1 + k2)
  K := zP(gP + 8, zl, o1P, gP + v1s, v1l, o2P, gP + v2s, v2l, hp + 2)
  h1 := hp + 2 + K
  v1 := pasteP(gP + rs, rl, 2, hp + 2 + zl, k1, o1P + 1 + k1, b1l, gP + v1s, v1l, gP + e1s, e1l,
    h1)
  r1P := mem[h1]
  r1l := mem[h1 + 1]
  v2 := pasteP(r1P, r1l, 1, hp + 2 + zl + k1, k2, o2P + 1 + k2, b2l, gP + v2s, v2l, gP + e2s,
    e2l, v1)
  r2P := mem[v1]
  r2l := mem[v1 + 1]
  mem[v2] := K
  c := copyP(hp + 2, 0, v2 + 1, 0, K)
  ln := convP(r2P, r2l, v2 + 1 + K)
  mem[hp] := v2
  mem[hp + 1] := 1 + K + ln
  return v2 + 1 + K + ln
}

set_option maxHeartbeats 2000000 in
/-- **`pasteEntry` of the program of Lemma 10.8** meets `pasteEntrySpec` for the glue format
`l108GlueRep`, in time and memory `lemma108Tpaste`. -/
theorem l108PasteE_meets {w : ℕ} {prog : Program} {f pasteP zP convP copyP : ℕ}
    (hproc : prog.procs[f]? = some (l108PasteE pasteP zP convP copyP))
    (hpaste : Meets w prog pasteP (l108CellSpec w 10000))
    (hz : Meets w prog zP ((l108PZSpec w).withCost fun x _ =>
      21 * x.1.length + 40 * (x.2.1.length + x.2.2.2.2.1.length) + 100))
    (hconv : Meets w prog convP ((l108ConvSpec w).withCost fun x _ =>
      21 * (l108SurfW x.1 x.2.1 x.2.2.1 x.2.2.2).length + 100))
    (hcopy : Meets w prog copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w prog f (pasteEntrySpec w lemma108Tpaste l108GlueRep) := by
  sep_enter ⟨p, B, del1, del2, br1, br2, dep, S, S₁, S₂, Z_del, V₁, E₁, V₂, E₂, Ω₁, Ω₂, emb₁,
    emb₂, D, glueEnc, out1Enc, out2Enc, rem⟩ with hS₁ hS₂ hZd hglue hans1 hans2 hgw ho1w ho2w hfit
  obtain ⟨hS, Zl, vl₁, el₁, vl₂, el₂, hZnd, hZeq, h₁, h₂, hge⟩ := hglue
  subst hge hZeq
  obtain ⟨Z₁, R₁, ho1, hZ1, hZ1c, hZ1ok, hR₁, hb₁, hd₁, hdisj₁⟩ := hans1
  obtain ⟨Z₂, R₂, ho2, hZ2, hZ2c, hZ2ok, hR₂, hb₂, hd₂, hdisj₂⟩ := hans2
  subst ho1 ho2
  generalize hRW : (l108GlueRend D vl₁ el₁ vl₂ el₂).words = RW at hgw hfit ⊢
  have hglen : (encParts [Zl, RW, vl₁, el₁, vl₂, el₂]).length =
      8 + Zl.length + RW.length + vl₁.length + el₁.length +
        vl₂.length + el₂.length := by
    rw [l108_encParts6]; simp only [List.length_append, List.length_cons, List.length_nil]; wr_omega
  have ho1len : (encodeDeletedRendition Z₁ R₁).length = 1 + Z₁.length + R₁.encode.length := by
    simp [encodeDeletedRendition, encList]; wr_omega
  have ho2len : (encodeDeletedRendition Z₂ R₂).length = 1 + Z₂.length + R₂.encode.length := by
    simp [encodeDeletedRendition, encList]; wr_omega
  obtain ⟨T, hT⟩ : ∃ T, lemma108Tpaste (p, B)
      (S.size + (encParts [Zl, RW, vl₁, el₁, vl₂, el₂]).length +
        (encodeDeletedRendition Z₁ R₁).length + (encodeDeletedRendition Z₂ R₂).length) = T :=
    ⟨_, rfl⟩
  have hTv : T = 10000000000 * (S.size + (8 + Zl.length +
      RW.length + vl₁.length + el₁.length + vl₂.length +
      el₂.length) + (1 + Z₁.length + R₁.encode.length) + (1 + Z₂.length + R₂.encode.length) +
      1) := by
    rw [← hT, lemma108Tpaste, hglen, ho1len, ho2len]
  rw [hT] at hfit
  rw [hT, l108_glue_split, show Assn.list out1Ptr (encodeDeletedRendition Z₁ R₁) =
      Assn.list out1Ptr (encList Z₁ ++ R₁.encode) from rfl,
    show Assn.list out2Ptr (encodeDeletedRendition Z₂ R₂) =
      Assn.list out2Ptr (encList Z₂ ++ R₂.encode) from rfl,
    l108_paste_free hp (Zl.length + Z₁.length + Z₂.length) (T + rem) (by wr_omega)]
  have hl1 : 0 < (encList Z₁ ++ R₁.encode).length := by simp [encList]
  have hl2 : 0 < (encList Z₂ ++ R₂.encode).length := by simp [encList]
  -- unfolded length bounds for the two child outputs
  have ho1w' : out1Ptr + (encList Z₁ ++ R₁.encode).length < 2 ^ w := ho1w
  have ho2w' : out2Ptr + (encList Z₂ ++ R₂.encode).length < 2 ^ w := ho2w
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : rs = 8 + Zl.length := hrs
  obtain rfl : v1s = 8 + Zl.length + RW.length := hv1s
  obtain rfl : e1s = 8 + Zl.length + RW.length +
    vl₁.length := he1s
  obtain rfl : v2s = 8 + Zl.length + RW.length +
    vl₁.length + el₁.length := hv2s
  obtain rfl : e2s = 8 + Zl.length + RW.length +
    vl₁.length + el₁.length + vl₂.length := he2s
  obtain rfl : ee = 8 + Zl.length + RW.length +
    vl₁.length + el₁.length + vl₂.length + el₂.length := hee
  obtain rfl : k1 = Z₁.length := by rw [hk1]; simp [encList]
  obtain rfl : k2 = Z₂.length := by rw [hk2]; simp [encList]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : zl = Zl.length := by wr_omega
  obtain rfl : rl = RW.length := by wr_omega
  obtain rfl : v1l = vl₁.length := by wr_omega
  obtain rfl : e1l = el₁.length := by wr_omega
  obtain rfl : v2l = vl₂.length := by wr_omega
  obtain rfl : e2l = el₂.length := by wr_omega
  obtain rfl : b1l = R₁.encode.length := by wr_omega
  obtain rfl : b2l = R₂.encode.length := by wr_omega
  sep_step from (Zl, Z₁, R₁.encode, vl₁, Z₂, R₂.encode, vl₂)
  subst hK
  clear hzl hrl hv1l he1l hv2l he2l hb1l hb2l hk1 hk2
  have hgA : gluePtr + (8 + Zl.length + RW.length +
      vl₁.length + el₁.length + vl₂.length + el₂.length) < 2 ^ w := by
    rw [hglen] at hgw; wr_omega
  have ho1A : out1Ptr + 1 + Z₁.length + R₁.encode.length < 2 ^ w := by
    rw [ho1len] at ho1w; wr_omega
  have ho2A : out2Ptr + 1 + Z₂.length + R₂.encode.length < 2 ^ w := by
    rw [ho2len] at ho2w; wr_omega
  clear hgw ho1w ho2w hl1 hl2 hglen ho1len ho2len
  sep_step
  rw [← hh1]
  -- the first paste
  have hsize : S.size = S.graph.n + S.graph.m := rfl
  have hlab1 : (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ 0).labBound ≤ S.graph.n :=
    l108_labBound_le (l108_pre1 hS hS₁ hS₂ D h₁ h₂ hZ1ok hR₁ hd₁ hdisj₁ 0)
      (fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1)
      (fun v hv => SocietyEmbed.lt_of_mem_vl h₁ hv)
  obtain ⟨c₁, hc₁0⟩ : ∃ c, (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ 0).cost 10000 = c := ⟨_, rfl⟩
  have hc₁ : ∀ r, (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r).cost 10000 = c₁ := fun _ => hc₁0
  have hc₁le : c₁ ≤ 10000 * (RW.length + Z₁.length +
      R₁.encode.length + vl₁.length + el₁.length + S.graph.n + 1) := by
    rw [← hc₁ 0, CellPasteIdx.cost]
    apply Nat.mul_le_mul_left
    simp only [l108Idx1, List.length_map, hRW] at hlab1 ⊢
    wr_omega
  have hbud : ∀ x, x ≤ 10000 * (c₁ + Z₂.length + R₂.encode.length + vl₂.length + el₂.length +
      S.graph.n + 1) → c₁ + 22 * x + 100 * (Zl.length + Z₁.length + Z₂.length) + 1000 ≤ T := by
    intro x hx; wr_omega
  have hbud0 := hbud 0 (Nat.zero_le _)
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = T + rem - (2 + (Zl.length + Z₁.length + Z₂.length)) - c₁ :=
    ⟨_, rfl⟩
  have hc1r := hc₁ r₁
  clear hTv hc₁le hlab1 hc₁0 hc₁ hsize
  rw [show T + rem - (2 + (Zl.length + Z₁.length + Z₂.length)) =
      (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).cost 10000 + (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).rem by
    rw [hc1r]; show _ = c₁ + r₁; wr_omega]
  rw [l108_out_split out1Ptr Z₁ R₁.encode, l108_out_split out2Ptr Z₂ R₂.encode, l108_zall_split]
  have hpre1 := l108_pre1 hS hS₁ hS₂ D h₁ h₂ hZ1ok hR₁ hd₁ hdisj₁ r₁
  have hw1 : gluePtr + (8 + Zl.length) +
      (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words.length < 2 ^ w := by
    rw [show (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words = RW from hRW]; wr_omega
  have hw2 : hp + 2 + Zl.length + (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).Z.length < 2 ^ w := by
    simp only [l108Idx1, List.length_map]; wr_omega
  have hw3 : out1Ptr + 1 + Z₁.length +
      (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).B.encode.length < 2 ^ w := by
    show _ + R₁.encode.length < _; wr_omega
  have hw4 : gluePtr + (8 + Zl.length + RW.length) +
      (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).vEmb.length < 2 ^ w := by
    show _ + vl₁.length < _; wr_omega
  have hw5 : gluePtr + (8 + Zl.length + RW.length +
      vl₁.length) + (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).eEmb.length < 2 ^ w := by
    show _ + el₁.length < _; wr_omega
  have hw6 : h1 + (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).cost 10000 +
      (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).rem < 2 ^ w := by
    rw [hc1r]; show _ + r₁ < _; wr_omega
  have hZ1l : Z₁.length = (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).Z.length := by
    simp [l108Idx1]
  have hRWl : RW.length = (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words.length := by
    rw [show (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words = RW from hRW]
  sep_apply (show Assn.list (gluePtr + (8 + Zl.length)) RW = Assn.list (gluePtr + (8 + Zl.length))
    (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words by
      rw [show (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).R.words = RW from hRW])
  sep_step from (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁) with _ _ _ _ _ _ ha1 hb1 hc1 hwd1
  rw [hc1r] at hc1 ⊢
  simp only [l108Idx1, hRW]
  obtain ⟨R1, rfl, hT1⟩ := isCellPasteAnswerT_of_words hpre1 hwd1
  clear hwd1 hw1 hw2 hw3 hw4 hw5 hw6 hZ1l hRWl
  have hR1le : R1.words.length ≤ c₁ := l108_out_le ha1 hb1 hc1
  sep_step
  sep_step
  subst hr1l
  clear h_1 h_2 h_4 h_6 h_8 h_10
  -- the second paste
  have hlab2 : (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ 0).labBound ≤ S.graph.n :=
    l108_labBound_le (l108_pre2 hS₂ D h₂ hZ2ok hR₂ hd₂ hdisj₂ hT1 0)
      (fun v hv => Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1)
      (fun v hv => SocietyEmbed.lt_of_mem_vl h₂ hv)
  obtain ⟨c₂, hc₂0⟩ : ∃ c, (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ 0).cost 10000 = c :=
    ⟨_, rfl⟩
  have hc₂ : ∀ r, (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r).cost 10000 = c₂ :=
    fun _ => hc₂0
  have hc₂le : c₂ ≤ 10000 * (R1.words.length + Z₂.length + R₂.encode.length + vl₂.length +
      el₂.length + S.graph.n + 1) := by
    rw [← hc₂ 0, CellPasteIdx.cost]
    apply Nat.mul_le_mul_left
    simp only [l108Idx2, List.length_map] at hlab2 ⊢
    wr_omega
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = r₁ - c₂ := ⟨_, rfl⟩
  have hc2r := hc₂ r₂
  have hbig := hbud c₂ (by wr_omega)
  clear hbud hbud0 hc₂le hc₂0 hc₂ hlab2 hpre1
  sep_apply (show Assn.free v1 r₁ = Assn.free v1
      ((l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).cost 10000 +
        (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).rem) by
    rw [hc2r]; show _ = Assn.free v1 (c₂ + r₂); congr 1; wr_omega)
  have hpre2 := l108_pre2 hS₂ D h₂ hZ2ok hR₂ hd₂ hdisj₂ hT1 r₂
  have hw1 : outPtr + (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).R.words.length <
      2 ^ w := by
    show _ + R1.words.length < _; wr_omega
  have hw2 : hp + 2 + Zl.length + Z₁.length +
      (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).Z.length < 2 ^ w := by
    simp only [l108Idx2, List.length_map]; wr_omega
  have hw3 : out2Ptr + 1 + Z₂.length +
      (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).B.encode.length < 2 ^ w := by
    show _ + R₂.encode.length < _; wr_omega
  have hw4 : gluePtr + (8 + Zl.length + RW.length +
      vl₁.length + el₁.length) +
      (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).vEmb.length < 2 ^ w := by
    show _ + vl₂.length < _; wr_omega
  have hw5 : gluePtr + (8 + Zl.length + RW.length +
      vl₁.length + el₁.length + vl₂.length) +
      (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).eEmb.length < 2 ^ w := by
    show _ + el₂.length < _; wr_omega
  have hw6 : v1 + (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).cost 10000 +
      (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).rem < 2 ^ w := by
    rw [hc2r]; show _ + r₂ < _; wr_omega
  have hZ2l : Z₂.length = (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).Z.length := by
    simp [l108Idx2]
  sep_step from (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂) with _ _ _ _ _ _ ha2 hb2 hc2
    hwd2
  rw [hc2r] at hc2 ⊢
  simp only [l108Idx2]
  obtain ⟨R2, rfl, hT2⟩ := isCellPasteAnswerT_of_words hpre2 hwd2
  clear hwd2 hw1 hw2 hw3 hw4 hw5 hw6 hZ2l
  have hR2le : R2.words.length ≤ c₂ := l108_out_le ha2 hb2 hc2
  clear h_1 h_2 h_4 h_6 h_8 h_10
  -- the answer of the parent
  obtain ⟨⟨f0, rest, hcells⟩, hans⟩ := l108_paste_nodeAnswer hS hS₁ hS₂ D hZnd hZd h₁ h₂ hZ1 hZ1c
    hZ1ok hR₁ hb₁ hd₁ hdisj₁ hZ2 hZ2c hZ2ok hR₂ hb₂ hd₂ hdisj₂ hT1 hT2
  have hR2w : R2.words = l108SurfW R2.map S.sites f0 rest := by rw [l108SurfW, ← hcells]
  have hdisk : R2.toDisk.encode = l108DiskW R2.map f0 rest := by
    rw [SurfaceRendition.toDisk, hcells]; rfl
  have hDle := l108DiskW_le R2.map S.sites f0 rest
  rw [hR2w] at hb2 hR2le ⊢
  sep_step
  sep_step
  subst hr2l
  sep_apply (l108_out_free v2 (Zl.length + Z₁.length + Z₂.length)
    (l108DiskW R2.map f0 rest).length rem r₂ (by wr_omega))
  sep_step
  sep_apply (l108_zall_split (hp + 2) Zl Z₁ Z₂ (fun x => vl₁.getD x 0) (fun x => vl₂.getD x 0)).symm
  sep_apply (show Assn.free (v2 + 1) (Zl.length + Z₁.length + Z₂.length) =
      Assn.list (v2 + 1) (List.replicate (Zl.length + Z₁.length + Z₂.length) 0) from rfl)
  have hZall : (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
      List.map (fun x ↦ vl₂.getD x 0) Z₂).length = Zl.length + Z₁.length + Z₂.length := by
    simp; wr_omega
  sep_step from (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++ List.map (fun x ↦ vl₂.getD x 0) Z₂,
    List.replicate (Zl.length + Z₁.length + Z₂.length) 0, 0, 0, Zl.length + Z₁.length + Z₂.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le hZall.le]
  sep_step from (R2.map, S.sites, f0, rest)
  sep_apply (show (v2 ↦ Zl.length + Z₁.length + Z₂.length) *
      Assn.list (v2 + 1) (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
        List.map (fun x ↦ vl₂.getD x 0) Z₂) *
      Assn.list (v2 + 1 + (Zl.length + Z₁.length + Z₂.length)) (l108DiskW R2.map f0 rest) =
      Assn.list v2 (encodeDeletedRendition (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
        List.map (fun x ↦ vl₂.getD x 0) Z₂) R2.toDisk) by
    rw [encodeDeletedRendition, hdisk, ← l108_answer_join, hZall])
  sep_apply (l108_final_block (show h1 = hp + 2 + (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
    List.map (fun x ↦ vl₂.getD x 0) Z₂).length by rw [hZall]; exact hh1) ha1 hb1 ha2 hb2)
  sep_apply (l108_glue_split gluePtr Zl RW vl₁ el₁ vl₂ el₂).symm
  sep_apply (l108_out_split out1Ptr Z₁ R₁.encode).symm
  sep_apply (l108_out_split out2Ptr Z₂ R₂.encode).symm
  sep_apply (show Assn.list out1Ptr (encList Z₁ ++ R₁.encode) =
    Assn.list out1Ptr (encodeDeletedRendition Z₁ R₁) from rfl)
  sep_apply (show Assn.list out2Ptr (encList Z₂ ++ R₂.encode) =
    Assn.list out2Ptr (encodeDeletedRendition Z₂ R₂) from rfl)
  have hlen : (encodeDeletedRendition (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
      List.map (fun x ↦ vl₂.getD x 0) Z₂) R2.toDisk).length =
      1 + (Zl.length + Z₁.length + Z₂.length) + (l108DiskW R2.map f0 rest).length := by
    rw [encodeDeletedRendition, hdisk, List.length_append, encList, List.length_cons, hZall]
    wr_omega
  sep_step
  sep_step
  sep_step
  rw [show v2 + 1 + (Zl.length + Z₁.length + Z₂.length) + ln -
      (v2 + (encodeDeletedRendition (Zl ++ List.map (fun x ↦ vl₁.getD x 0) Z₁ ++
        List.map (fun x ↦ vl₂.getD x 0) Z₂) R2.toDisk).length) = 0 by wr_omega, Assn.block_zero]
  sep_entail

end

end MinorDecomp
