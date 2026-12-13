import GWMemoir.NTCentre
import GWMemoir.P1NCSDisc
import GWMemoir.P1NCSLin
import GWMemoir.P1NCWBlk

/-!
# Height cut-offs at the nodal points of a tree of spheres

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), (4.2) (p. 102), for a
domain which is a tree of round spheres (`SphTree`): the cut-offs at the nodal points used for
the transfer of the section near the nodes, one for each end `(v, b)` of a node (the point
`±e₂` of the component `v`, `e₂` for `b = true`).

* `ntHt b z`: the height measured from `ntSignPt b`, `z₂` at `e₂` and `-z₂` at `-e₂`; at `-e₂`
  it is the height `(ρ z)₂` after the half-turn `ρ = ntFlip` (`ntHt_false_eq_flip`).
* `ntCut T a c vb`: on the component `vb.1` the smooth transition in `ntHt vb.2` from `0` below
  `a` to `1` above `c`, `0` on the other components.  `ntChi3`, `ntChi4`, `ntChiW`: the heights
  `(19/25, 39/50)`, `(21/25, 43/50)`, `(19/20, 24/25)` of `p1ncsChi3`, `p1ncsChi4`, `p1ncwChi`.
* `ntCap T a vb`: the cap `{ntHt vb.2 ≥ a}` of the component `vb.1`, closed.
* Facts: **`contMDiff_ntCut`**; `ntCut_nonneg`, `ntCut_le_one`; **`ntCut_eventually_one`**
  (`= 1` near the nodal point), `ntCut_endPt`; **`tsupport_ntCut`** (supported in the cap);
  **`ntCut_neck`** (`= 1` on the necks of an atlas with the standard neck charts and `s₀ ≥ 1`,
  for `c ≤ 9/10`, `nt_neck_ht`); `ntChi3_eq_one` (`χ₃ = 1` where `χ₄ ≠ 0`).
* **`ntCap_disjoint`**: caps of distinct ends are disjoint as soon as the sum of their heights
  is positive; on one component the caps at `e₂` and at `-e₂` are `{z₂ ≥ a}` and
  `{z₂ ≤ -a'}` (`ntChi4_disjoint`: heights `≥ 21/25` and `≤ -21/25`);
  `ntCut_mul_eq_zero`.
* Marked points: `ntCap_not_marked` (marked points with `|z₂| < a` are off every cap);
  `chain3_not_mem_ntCap`, `sphTree2_not_mem_ntCap` (`z₂ = 0` for all marked points).
* `sphTree2`: `ntCut_sphTree2_inl` (the cut-off at `e₂` of the first sphere is `p1ncsCut` there),
  `ntCut_sphTree2_inr` (both are `1` above the height `c` of the second sphere).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The height from `±e₂` and the cut-off on `S²` -/

/-- The height from `ntSignPt b`: `z₂` for `b = true`, `-z₂` for `b = false`. -/
def ntHt (b : Bool) (z : S2) : ℝ := bif b then (z : E3) 2 else -(z : E3) 2

@[simp] lemma ntHt_true (z : S2) : ntHt true z = (z : E3) 2 := rfl

@[simp] lemma ntHt_false (z : S2) : ntHt false z = -(z : E3) 2 := rfl

/-- At `-e₂` the height is that after the half-turn `ntFlip`. -/
theorem ntHt_false_eq_flip (z : S2) : ntHt false z = ((rotS ntFlip z : S2) : E3) 2 := by
  rw [rotS_coe, ntFlip_apply]; simp

theorem ntHt_signPt (b : Bool) : ntHt b (ntSignPt b) = 1 := by
  cases b <;> simp [ntSignPt_coe2]

theorem contMDiff_ntHt (b : Bool) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntHt b) := by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ fun z : S2 => (z : E3) 2 :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contMDiff).comp
      (contMDiff_coe_sphere (n := 2))
  cases b
  · exact h.neg
  · exact h

/-- The transition in the height from `ntSignPt b`: `0` below `a`, `1` above `c`. -/
def ntCutS (a c : ℝ) (b : Bool) (z : S2) : ℝ :=
  Real.smoothTransition ((ntHt b z - a) / (c - a))

theorem contMDiff_ntCutS (a c : ℝ) (b : Bool) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntCutS a c b) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a) / (c - a)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact h.contMDiff.comp (contMDiff_ntHt b)

lemma ntCutS_one {a c : ℝ} (hac : a < c) {b : Bool} {z : S2} (hz : c ≤ ntHt b z) :
    ntCutS a c b z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma ntCutS_pos {a c : ℝ} (hac : a < c) {b : Bool} {z : S2} (hz : ntCutS a c b z ≠ 0) :
    a < ntHt b z := by
  by_contra h
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

/-! ## 2. The cut-offs on the tree -/

variable {m : ℕ} (T : SphTree m)

/-- **The cut-off at the end `vb`**: the transition in the height from `±e₂` on the component
`vb.1`, `0` on the other components. -/
def ntCut (a c : ℝ) (vb : Fin (T.k + 1) × Bool) : T.X.S → ℝ := fun y =>
  if (NTSph.proj T.k y).1 = vb.1 then ntCutS a c vb.2 (NTSph.proj T.k y).2 else 0

/-- `χ₃` at the end `vb` (the heights of `p1ncsChi3`). -/
def ntChi3 (vb : Fin (T.k + 1) × Bool) : T.X.S → ℝ := ntCut T (19 / 25) (39 / 50) vb

/-- `χ₄` at the end `vb` (the heights of `p1ncsChi4`). -/
def ntChi4 (vb : Fin (T.k + 1) × Bool) : T.X.S → ℝ := ntCut T (21 / 25) (43 / 50) vb

/-- The cut-off of `p1ncwChi` at the end `vb`. -/
def ntChiW (vb : Fin (T.k + 1) × Bool) : T.X.S → ℝ := ntCut T (19 / 20) (24 / 25) vb

/-- **The cap** `{ntHt vb.2 ≥ a}` of the component `vb.1`. -/
def ntCap (a : ℝ) (vb : Fin (T.k + 1) × Bool) : Set T.X.S :=
  NTSph.comp T.k vb.1 '' {z | a ≤ ntHt vb.2 z}

variable {T} {a c : ℝ} {vb : Fin (T.k + 1) × Bool}

lemma ntCut_comp (v : Fin (T.k + 1)) (z : S2) :
    ntCut T a c vb (NTSph.comp T.k v z) = if v = vb.1 then ntCutS a c vb.2 z else 0 := by
  simp only [ntCut, NTSph.proj_comp]

lemma ntCut_comp_self (z : S2) : ntCut T a c vb (NTSph.comp T.k vb.1 z) = ntCutS a c vb.2 z := by
  rw [ntCut_comp, if_pos rfl]

lemma ntCut_comp_ne {v : Fin (T.k + 1)} (hv : v ≠ vb.1) (z : S2) :
    ntCut T a c vb (NTSph.comp T.k v z) = 0 := by
  rw [ntCut_comp, if_neg hv]

/-- **The cut-offs are smooth.** -/
theorem contMDiff_ntCut (a c : ℝ) (vb : Fin (T.k + 1) × Bool) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntCut T a c vb) := by
  intro y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [NTSph.contMDiffAt_comp_iff]
  by_cases hv : v = vb.1
  · subst hv
    have e : ntCut T a c vb ∘ NTSph.comp T.k vb.1 = ntCutS a c vb.2 :=
      funext fun z => ntCut_comp_self z
    rw [e]
    exact contMDiff_ntCutS a c vb.2 z
  · have e : ntCut T a c vb ∘ NTSph.comp T.k v = fun _ => 0 :=
      funext fun z => ntCut_comp_ne hv z
    rw [e]
    exact contMDiffAt_const

theorem ntCut_nonneg (y : T.X.S) : 0 ≤ ntCut T a c vb y := by
  unfold ntCut; split_ifs
  exacts [Real.smoothTransition.nonneg _, le_rfl]

theorem ntCut_le_one (y : T.X.S) : ntCut T a c vb y ≤ 1 := by
  unfold ntCut; split_ifs
  exacts [Real.smoothTransition.le_one _, zero_le_one]

/-- `= 1` above the height `c` of the component `vb.1`. -/
lemma ntCut_eq_one (hac : a < c) {z : S2} (hz : c ≤ ntHt vb.2 z) :
    ntCut T a c vb (NTSph.comp T.k vb.1 z) = 1 := by
  rw [ntCut_comp_self, ntCutS_one hac hz]

/-- **`= 1` near the nodal point** `endPt vb`. -/
theorem ntCut_eventually_one (hac : a < c) (hc : c < 1) :
    ∀ᶠ y in 𝓝 (T.endPt vb), ntCut T a c vb y = 1 := by
  have hU : IsOpen (NTSph.comp T.k vb.1 '' {z | c < ntHt vb.2 z}) :=
    (NTSph.isOpenEmbedding_comp T.k vb.1).isOpenMap _
      (isOpen_lt continuous_const (contMDiff_ntHt vb.2).continuous)
  have hmem : T.endPt vb ∈ NTSph.comp T.k vb.1 '' {z | c < ntHt vb.2 z} :=
    ⟨ntSignPt vb.2, by simp only [mem_ofPred_eq, ntHt_signPt]; exact hc, rfl⟩
  filter_upwards [hU.mem_nhds hmem]
  rintro _ ⟨z, hz, rfl⟩
  exact ntCut_eq_one hac (le_of_lt hz)

theorem ntCut_endPt (hac : a < c) (hc : c ≤ 1) : ntCut T a c vb (T.endPt vb) = 1 :=
  ntCut_eq_one hac (by rw [ntHt_signPt]; exact hc)

lemma mem_ntCap_comp {v : Fin (T.k + 1)} {z : S2} :
    NTSph.comp T.k v z ∈ ntCap T a vb ↔ v = vb.1 ∧ a ≤ ntHt vb.2 z := by
  constructor
  · rintro ⟨z', hz', he⟩
    obtain ⟨h1, rfl⟩ := NTSph.comp_inj.1 he
    exact ⟨h1.symm, hz'⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨z, hz, rfl⟩

theorem isClosed_ntCap (a : ℝ) (vb : Fin (T.k + 1) × Bool) : IsClosed (ntCap T a vb) :=
  ((isClosed_le continuous_const (contMDiff_ntHt vb.2).continuous).isCompact.image
    (NTSph.continuous_comp T.k vb.1)).isClosed

lemma ntCut_ne_zero (hac : a < c) {y : T.X.S} (hy : ntCut T a c vb y ≠ 0) : y ∈ ntCap T a vb := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [ntCut_comp] at hy
  split_ifs at hy with hv
  · exact mem_ntCap_comp.2 ⟨hv, (ntCutS_pos hac hy).le⟩
  · exact absurd rfl hy

/-- **The cut-off is supported in the cap.** -/
theorem tsupport_ntCut (hac : a < c) : tsupport (ntCut T a c vb) ⊆ ntCap T a vb :=
  closure_minimal (fun _ hy => ntCut_ne_zero hac hy) (isClosed_ntCap a vb)

/-! ## 3. Disjointness of the caps -/

/-- **Caps at distinct ends are disjoint** when the sum of the heights is positive: on distinct
components trivially, on one component the caps at `e₂` and `-e₂` are `{z₂ ≥ a}` and
`{z₂ ≤ -a'}`. -/
theorem ntCap_disjoint {a' : ℝ} (hpos : 0 < a + a') {vb vb' : Fin (T.k + 1) × Bool}
    (h : vb ≠ vb') : Disjoint (ntCap T a vb) (ntCap T a' vb') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hz'
  obtain ⟨hv, hz'⟩ := mem_ntCap_comp.1 hz'
  obtain ⟨v, b⟩ := vb
  obtain ⟨v', b'⟩ := vb'
  simp only at hv hz hz'
  subst hv
  simp only [mem_ofPred_eq] at hz
  cases b <;> cases b' <;> simp_all <;> linarith

/-- **The supports of the cut-offs at distinct ends are disjoint.** -/
theorem tsupport_ntCut_disjoint {a' c' : ℝ} (hac : a < c) (hac' : a' < c') (hpos : 0 < a + a')
    {vb vb' : Fin (T.k + 1) × Bool} (h : vb ≠ vb') :
    Disjoint (tsupport (ntCut T a c vb)) (tsupport (ntCut T a' c' vb')) :=
  (ntCap_disjoint hpos h).mono (tsupport_ntCut hac) (tsupport_ntCut hac')

theorem ntCut_mul_eq_zero {a' c' : ℝ} (hac : a < c) (hac' : a' < c') (hpos : 0 < a + a')
    {vb vb' : Fin (T.k + 1) × Bool} (h : vb ≠ vb') (y : T.X.S) :
    ntCut T a c vb y * ntCut T a' c' vb' y = 0 := by
  by_contra hy
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
  exact Set.disjoint_left.1 (ntCap_disjoint hpos h) (ntCut_ne_zero hac h1) (ntCut_ne_zero hac' h2)

/-- **`χ₄` at distinct ends have disjoint supports**: on one component the heights are
`≥ 21/25` at `e₂` and `≤ -21/25` at `-e₂`. -/
theorem ntChi4_disjoint {vb vb' : Fin (T.k + 1) × Bool} (h : vb ≠ vb') :
    Disjoint (tsupport (ntChi4 T vb)) (tsupport (ntChi4 T vb')) :=
  tsupport_ntCut_disjoint (by norm_num) (by norm_num) (by norm_num) h

theorem ntChi3_disjoint {vb vb' : Fin (T.k + 1) × Bool} (h : vb ≠ vb') :
    Disjoint (tsupport (ntChi3 T vb)) (tsupport (ntChi3 T vb')) :=
  tsupport_ntCut_disjoint (by norm_num) (by norm_num) (by norm_num) h

/-- `χ₃ = 1` where `χ₄ ≠ 0`. -/
theorem ntChi3_eq_one {y : T.X.S} (h : ntChi4 T vb y ≠ 0) : ntChi3 T vb y = 1 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  unfold ntChi4 at h
  rw [ntCut_comp] at h
  split_ifs at h with hv
  · subst hv
    exact ntCut_eq_one (by norm_num) (le_trans (by norm_num) (ntCutS_pos (by norm_num) h).le)
  · exact absurd rfl h

/-! ## 4. The necks -/

/-- The height from `ntSignPt b` of the point `w` of the chart `ntSgnHol b`. -/
theorem ntHt_sgnHol_symm (b : Bool) (w : ℂ) :
    ntHt b ((ntSgnHol b).symm w) = (1 - Complex.normSq w) / (Complex.normSq w + 1) := by
  cases b
  · change -(stereoCInv 1 w 2) = _
    rw [(stereoCInv_apply 1 w).2.2]; ring
  · change stereoCInv (-1) w 2 = _
    rw [(stereoCInv_apply (-1) w).2.2]; ring

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)}

/-- **The necks lie above the height `9/10`** from their nodal point, when `s₀ ≥ 1`. -/
theorem nt_neck_ht (hA : T.IsStdNeck A) (hs0 : ∀ j, 1 ≤ A.s0 j) (j : Fin A.nn)
    (hj : A.node j = T.endPt vb) (p : ℝ × ℝ) (hp : A.s0 j ≤ p.1) :
    ∃ z, T.X.polar (A.hol j) p = NTSph.comp T.k vb.1 z ∧ 9 / 10 ≤ ntHt vb.2 z := by
  refine ⟨(ntSgnHol vb.2).symm (expPolar p), ?_, ?_⟩
  · rw [NodalSurface.polar_eq, hA j, hj, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
    rfl
  · rw [ntHt_sgnHol_symm]
    have hn : Complex.normSq (expPolar p) = Real.exp (-4 * Real.pi * p.1) := by
      rw [Complex.normSq_eq_norm_sq, norm_expPolar_sq]
    rw [hn]
    have h1 := hs0 j
    have ht : Real.exp (-4 * Real.pi * p.1) ≤ Real.exp (-12) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    have h6 := Real.add_one_le_exp (6 : ℝ)
    have e12 : Real.exp (-12) * (Real.exp 6 * Real.exp 6) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hpos := Real.exp_pos (-12)
    have h19 : Real.exp (-12) ≤ 1 / 19 := by nlinarith
    have ht0 := Real.exp_pos (-4 * Real.pi * p.1)
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- **The cut-off at the end of a neck is `1` on the neck**, for `c ≤ 9/10` and `s₀ ≥ 1`. -/
theorem ntCut_neck (hac : a < c) (hc : c ≤ 9 / 10) (hA : T.IsStdNeck A)
    (hs0 : ∀ j, 1 ≤ A.s0 j) (j : Fin A.nn) (hj : A.node j = T.endPt vb) (p : ℝ × ℝ)
    (hp : A.s0 j ≤ p.1) : ntCut T a c vb (T.X.polar (A.hol j) p) = 1 := by
  obtain ⟨z, hz, hh⟩ := nt_neck_ht hA hs0 j hj p hp
  rw [hz]
  exact ntCut_eq_one hac (hc.trans hh)

/-- The nodal point of each neck is an end. -/
theorem nt_node_endPt (j : Fin A.nn) : ∃ vb, A.node j = T.endPt vb := by
  obtain ⟨q', hq, hj⟩ := A.node_nodal j
  exact T.exists_endPt_of_nodal ⟨q', hq, hj⟩

end Neck

/-! ## 5. Marked points off the caps -/

/-- **Marked points with `|z₂| < a` lie off every cap of height `a`.** -/
theorem ntCap_not_marked (h : ∀ i, ∃ v z, T.marked i = NTSph.comp T.k v z ∧ |(z : E3) 2| < a)
    (i : Fin m) (vb : Fin (T.k + 1) × Bool) : T.X.marked i ∉ ntCap T a vb := by
  obtain ⟨v, z, he, hz⟩ := h i
  change T.marked i ∉ _
  rw [he, mem_ntCap_comp]
  rintro ⟨-, hz'⟩
  obtain ⟨v, b⟩ := vb
  cases b
  · simp only [ntHt_false] at hz'
    linarith [neg_abs_le ((z : E3) 2)]
  · simp only [ntHt_true] at hz'
    linarith [le_abs_self ((z : E3) 2)]

/-- The marked points of `chain3` lie off every cap of positive height. -/
theorem chain3_not_mem_ntCap (ha : 0 < a) (i : Fin 5) (vb : Fin 3 × Bool) :
    chain3.X.marked i ∉ ntCap chain3 a vb :=
  ntCap_not_marked (T := chain3) (fun i => ⟨chain3V i, pt (chain3Z i), rfl, by
    rw [nt_pt_coe2 (chain3Z_ne i), abs_zero]; exact ha⟩) i vb

/-- The marked points of `sphTree2` lie off every cap of positive height. -/
theorem sphTree2_not_mem_ntCap (ha : 0 < a) (i : Fin 4) (vb : Fin 2 × Bool) :
    sphTree2.X.marked i ∉ ntCap sphTree2 a vb := by
  refine ntCap_not_marked (T := sphTree2) (fun i => ?_) i vb
  have h0 : |((pt 0 : S2) : E3) 2| < a := by rw [nt_pt_coe2 (by decide), abs_zero]; exact ha
  have h1 : |((pt 1 : S2) : E3) 2| < a := by rw [nt_pt_coe2 (by decide), abs_zero]; exact ha
  fin_cases i
  exacts [⟨0, pt 0, rfl, h0⟩, ⟨0, pt 1, rfl, h1⟩, ⟨1, pt 0, rfl, h0⟩, ⟨1, pt 1, rfl, h1⟩]

/-! ## 6. `sphTree2` -/

/-- **On the first sphere of `sphTree2` the cut-off at `e₂` is `p1ncsCut`.** -/
theorem ntCut_sphTree2_inl (a c : ℝ) (y : S2) :
    ntCut sphTree2 a c (0, true) (Sum.inl y) = p1ncsCut a c (Sum.inl y) :=
  ntCut_comp_self (T := sphTree2) (vb := (0, true)) y

/-- On the second sphere of `sphTree2`, above the height `c`, both cut-offs are `1`. -/
theorem ntCut_sphTree2_inr {a c : ℝ} (hac : a < c) (hc : c ≤ 1) {y : S2} (hy : c ≤ (y : E3) 2) :
    ntCut sphTree2 a c (1, true) (Sum.inr y) = p1ncsCut a c (Sum.inr y) :=
  (ntCut_eq_one (T := sphTree2) (vb := (1, true)) hac hy).trans (p1ncsCut_inr hac hc y).symm

theorem ntChi3_sphTree2_inl (y : S2) :
    ntChi3 sphTree2 (0, true) (Sum.inl y) = p1ncsChi3 (Sum.inl y) :=
  ntCut_sphTree2_inl _ _ y

theorem ntChi4_sphTree2_inl (y : S2) :
    ntChi4 sphTree2 (0, true) (Sum.inl y) = p1ncsChi4 (Sum.inl y) :=
  ntCut_sphTree2_inl _ _ y

theorem ntChiW_sphTree2_inl (y : S2) :
    ntChiW sphTree2 (0, true) (Sum.inl y) = p1ncwChi (Sum.inl y) :=
  ntCut_sphTree2_inl _ _ y

end GWMemoir
