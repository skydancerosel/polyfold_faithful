import GWMemoir.General.ContractionFormCoefficients
import GWMemoir.General.CoreParametrixOperator
import GWMemoir.General.FilledCRSectionDiscs

/-!
# The coefficients of the Cauchy–Riemann section in a chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, pp. 113–117.  In a chart `ψ` of `Q` the
Cauchy–Riemann section at `(a, w)` has the coefficients `Φ₁ = crFst`, `Φ₂ = crSnd`, functions of the pair (point, vector).

* `leadMat J L ψ w`: the matrix `M(w) = 2 Φ₁(w)(0, ·) = Tψ Γ⁻¹ D₂exp Tψ⁻¹`; `crSnd_inr_eq`: `2 Φ₂(w)(0, ·) = J_ψ M(w)`.
* `crStr J L ψ w = M(w)⁻¹ J_ψ M(w)`: the complex structure of the part of first order.
* `ChartCoeff J L ψ K`: smooth functions on the whole space which agree with these near a compact set `K`;
  **`exists_chartCoeff`**: they exist if `M` is invertible on `K` and `𝒥` is close to `J_ψ` there.
* `ChartCoeff.node`: the coefficients at a node, for a point of `K`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Matrices

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)

/-- **The matrix `M(w)`** of the part of first order in the chart `ψ`. -/
def leadMat (w : E × E) : E →L[ℝ] E := (2 : ℝ) • (crFst J L ψ w).comp (ContinuousLinearMap.inr ℝ E E)

/-- **The complex structure `𝒥(w) = M(w)⁻¹ J_ψ M(w)`** of the part of first order. -/
def crStr (w : E × E) : E →L[ℝ] E :=
  (Ring.inverse (leadMat J L ψ w)).comp ((readJ J ψ w.1).comp (leadMat J L ψ w))

variable {J L ψ}

lemma crFst_inr_eq (w : E × E) (v : E) : crFst J L ψ w (0, v) = (1 / 2 : ℝ) • leadMat J L ψ w v := by
  rw [leadMat, smul_apply, smul_smul]; norm_num

variable (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

include hψ

lemma crSnd_inr_eq {w : E × E} (hw : w ∈ crDom J L ψ) (v : E) :
    crSnd J L ψ w (0, v) = (1 / 2 : ℝ) • readJ J ψ w.1 (leadMat J L ψ w v) := by
  set q := ψ.symm w.1
  have hq : q ∈ ψ.source := ψ.map_target hw.1
  set b := dexAt L ψ w (0, v)
  set Γ := Ring.inverse (trAt J L ψ w)
  have h1 : crSnd J L ψ w (0, v) = (1 / 2 : ℝ) • rd ψ q (Γ (J.J (L.ex (tvec ψ w)) b)) := rfl
  have h2 : leadMat J L ψ w v = rd ψ q (Γ b) := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • rd ψ q (Γ b)) = _
    rw [smul_smul]; norm_num
  have h3 : J.J q (Γ b) = Γ (J.J (L.ex (tvec ψ w)) b) := transport_inverse_comp J L q _ b
  have h4 : dchartSymm ψ w.1 (rd ψ q (Γ b)) = Γ b := by
    have := dchartSymm_dchart hψ hq (Γ b)
    rwa [ψ.right_inv hw.1] at this
  rw [h1, h2, ← h3, readJ]
  change _ = (1 / 2 : ℝ) • rd ψ q (J.J q (dchartSymm ψ w.1 (rd ψ q (Γ b))))
  rw [h4]

lemma readJ_readJ_target {a : E} (ha : a ∈ ψ.target) (v : E) : readJ J ψ a (readJ J ψ a v) = -v := by
  have hq := ψ.map_target ha
  have h1 : ∀ b, dchartSymm ψ a (dchart ψ (ψ.symm a) b) = b := fun b => by
    have := dchartSymm_dchart hψ hq b
    rwa [ψ.right_inv ha] at this
  have h2 := congrArg (fun A : E →L[ℝ] E => A (dchartSymm ψ a v)) (J.sq (ψ.symm a))
  simp only [ContinuousLinearMap.comp_apply] at h2
  simp only [readJ, ContinuousLinearMap.comp_apply]
  rw [h1, h2]
  simp [dchart_dchartSymm hψ ha]

/-- For the vector `0` the matrix is the identity. -/
lemma leadMat_zero {a : E} (ha : a ∈ ψ.target) : leadMat J L ψ (a, 0) = 1 := by
  set q := ψ.symm a
  have hq : q ∈ ψ.source := ψ.map_target ha
  have hqa : ψ q = a := ψ.right_inv ha
  ext v
  have hO : (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O := L.zero_mem q
  have h1 := dexAt_inr (L := L) hψ hq hO (rdInv ψ q v)
  have h0 : rd ψ q (0 : E) = 0 := map_zero _
  rw [rd_rdInv hψ hq v, hqa] at h1
  erw [h0] at h1
  have h2 : L.dex q (0 : E) = ContinuousLinearMap.id ℝ E := L.deriv_zero q
  have h3 : trAt J L ψ (a, 0) = 1 := by
    change L.transport J q (dchartSymm ψ a 0) = 1
    rw [map_zero]; exact L.transport_zero J q
  change (2 : ℝ) • ((1 / 2 : ℝ) • rd ψ q (Ring.inverse (trAt J L ψ (a, 0)) (dexAt L ψ (a, 0) (0, v)))) = v
  rw [h3, Ring.inverse_one, h1, smul_smul]
  erw [h2]
  change (2 * (1 / 2) : ℝ) • rd ψ q (rdInv ψ q v) = v
  rw [rd_rdInv hψ hq v]; norm_num

lemma contDiffOn_leadMat : ContDiffOn ℝ ∞ (leadMat J L ψ) (crDom J L ψ) :=
  ((contDiffOn_crFst hψ).clm_comp contDiffOn_const).const_smul _

variable (J L ψ) in
omit hψ in
/-- The pairs at which `M` is invertible. -/
def leadDom : Set (E × E) := {w | w ∈ crDom J L ψ ∧ IsUnit (leadMat J L ψ w)}

lemma isOpen_leadDom : IsOpen (leadDom J L ψ) :=
  (contDiffOn_leadMat hψ).continuousOn.isOpen_inter_preimage (isOpen_crDom hψ) Units.isOpen

lemma contDiffOn_leadInv : ContDiffOn ℝ ∞ (fun w => Ring.inverse (leadMat J L ψ w)) (leadDom J L ψ) :=
  fun w hw => by
    obtain ⟨T, hT⟩ := hw.2
    exact ContDiffAt.comp_contDiffWithinAt w (by rw [← hT]; exact contDiffAt_ringInverse ℝ T)
      ((contDiffOn_leadMat hψ).mono (fun _ h => h.1) w hw)

lemma contDiffOn_crStr : ContDiffOn ℝ ∞ (crStr J L ψ) (leadDom J L ψ) := by
  refine (contDiffOn_leadInv hψ).clm_comp (ContDiffOn.clm_comp (fun w hw => ?_)
    ((contDiffOn_leadMat hψ).mono fun _ h => h.1))
  exact ((contDiffAt_readJ J hψ hw.1.1).comp w contDiffAt_fst).contDiffWithinAt

end Matrices

/-! ## 2. The functions on the whole space -/

section Chart

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E)

/-- **The coefficients in the chart `ψ` near `K`**, extended to smooth functions on the whole space. -/
structure ChartCoeff (K : Set (E × E)) where
  /-- The size of the neighbourhood. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The coefficient of `∂_s`. -/
  Φ₁ : E × E → E × E →L[ℝ] E
  /-- The coefficient of `∂_t`. -/
  Φ₂ : E × E → E × E →L[ℝ] E
  /-- The matrix `M`. -/
  M : E × E → E →L[ℝ] E
  /-- The matrix `M⁻¹`. -/
  M' : E × E → E →L[ℝ] E
  /-- The complex structure `𝒥`. -/
  G : E × E → E →L[ℝ] E
  smooth₁ : ContDiff ℝ ∞ Φ₁
  smooth₂ : ContDiff ℝ ∞ Φ₂
  smooth_M : ContDiff ℝ ∞ M
  smooth_M' : ContDiff ℝ ∞ M'
  smooth_G : ContDiff ℝ ∞ G
  dom : thickening ε K ⊆ leadDom J L ψ
  eq₁ : EqOn Φ₁ (crFst J L ψ) (thickening ε K)
  eq₂ : EqOn Φ₂ (crSnd J L ψ) (thickening ε K)
  eq_M : EqOn M (leadMat J L ψ) (thickening ε K)
  eq_M' : EqOn M' (fun w => Ring.inverse (leadMat J L ψ w)) (thickening ε K)
  eq_G : EqOn G (crStr J L ψ) (thickening ε K)
  close : ∀ z ∈ K, ∀ w ∈ ball z ε, ‖(G w - readJ J ψ z.1).comp (readJ J ψ z.1)‖ ≤ 1

variable {J L ψ}

/-- **The coefficients exist** near a compact set on which `M` is invertible and `𝒥` is close to `J_ψ`. -/
theorem exists_chartCoeff (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {K : Set (E × E)} (hK : IsCompact K)
    (hD : K ⊆ leadDom J L ψ)
    (hc : ∀ w ∈ K, ‖(crStr J L ψ w - readJ J ψ w.1).comp (readJ J ψ w.1)‖ < 1) :
    Nonempty (ChartCoeff J L ψ K) := by
  have ho := isOpen_leadDom (J := J) (L := L) hψ
  have hsub : leadDom J L ψ ⊆ crDom J L ψ := fun _ h => h.1
  obtain ⟨Φ₁, h1, N₁, o1, k1, -, e1⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK hD ((contDiffOn_crFst (J := J) (L := L) hψ).mono hsub)
  obtain ⟨Φ₂, h2, N₂, o2, k2, -, e2⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK hD ((contDiffOn_crSnd (J := J) (L := L) hψ).mono hsub)
  obtain ⟨M, h3, N₃, o3, k3, -, e3⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK hD ((contDiffOn_leadMat (J := J) (L := L) hψ).mono hsub)
  obtain ⟨M', h4, N₄, o4, k4, -, e4⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK hD (contDiffOn_leadInv (J := J) (L := L) hψ)
  obtain ⟨G, h5, N₅, o5, k5, s5, e5⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK hD (contDiffOn_crStr (J := J) (L := L) hψ)
  obtain ⟨ε₁, hε₁, t1⟩ := hK.exists_thickening_subset_open
    ((((o1.inter o2).inter o3).inter o4).inter o5) (subset_inter (subset_inter (subset_inter
      (subset_inter k1 k2) k3) k4) k5)
  have key : ∀ᶠ y : E × E in 𝓝 0, ∀ z ∈ K,
      ‖(G (z + y) - readJ J ψ z.1).comp (readJ J ψ z.1)‖ < 1 := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have a1 : ContinuousAt (fun q : (E × E) × (E × E) => readJ J ψ q.2.1) (0, z) :=
      ContinuousAt.comp (g := readJ J ψ) (f := fun q : (E × E) × (E × E) => q.2.1) (x := (0, z))
        (contDiffAt_readJ J hψ (hD hz).1.1).continuousAt (by fun_prop)
    have a2 : ContinuousAt (fun q : (E × E) × (E × E) => G (q.2 + q.1)) (0, z) :=
      (h5.continuous.comp (continuous_snd.add continuous_fst)).continuousAt
    refine ((a2.sub a1).clm_comp a1).norm.eventually_lt continuousAt_const ?_
    change ‖(G (z + 0) - readJ J ψ z.1).comp (readJ J ψ z.1)‖ < 1
    rw [add_zero, e5 (k5 hz)]; exact hc z hz
  obtain ⟨ε₂, hε₂, t2⟩ := Metric.eventually_nhds_iff.1 key
  have hs : thickening (min ε₁ ε₂) K ⊆ thickening ε₁ K := thickening_mono (min_le_left _ _) _
  exact ⟨{
    ε := min ε₁ ε₂
    ε_pos := lt_min hε₁ hε₂
    Φ₁, Φ₂, M, M', G
    smooth₁ := h1
    smooth₂ := h2
    smooth_M := h3
    smooth_M' := h4
    smooth_G := h5
    dom := fun w hw => s5 (t1 (hs hw)).2
    eq₁ := fun w hw => e1 (t1 (hs hw)).1.1.1.1
    eq₂ := fun w hw => e2 (t1 (hs hw)).1.1.1.2
    eq_M := fun w hw => e3 (t1 (hs hw)).1.1.2
    eq_M' := fun w hw => e4 (t1 (hs hw)).1.2
    eq_G := fun w hw => e5 (t1 (hs hw)).2
    close := fun z hz w hw => by
      have := t2 (y := w - z) (by
        rw [dist_zero_right, ← dist_eq_norm]; exact lt_of_lt_of_le hw (min_le_right _ _)) z hz
      rw [add_sub_cancel] at this; exact this.le }⟩

namespace ChartCoeff

variable {K : Set (E × E)} (C : ChartCoeff J L ψ K) {z w : E × E}

lemma ball_sub (hz : z ∈ K) (hw : w ∈ ball z C.ε) : w ∈ thickening C.ε K :=
  mem_thickening_iff.2 ⟨z, hz, hw⟩

lemma M_M' (hw : w ∈ thickening C.ε K) (v : E) : C.M w (C.M' w v) = v := by
  rw [C.eq_M hw, C.eq_M' hw]
  exact congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ (C.dom hw).2)

lemma M'_M (hw : w ∈ thickening C.ε K) (v : E) : C.M' w (C.M w v) = v := by
  rw [C.eq_M hw, C.eq_M' hw]
  exact congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ (C.dom hw).2)

lemma G_eq (hw : w ∈ thickening C.ε K) (v : E) : C.G w v = C.M' w (readJ J ψ w.1 (C.M w v)) := by
  rw [C.eq_G hw, C.eq_M hw, C.eq_M' hw]; rfl

variable (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

lemma M_zero {a : E} (hw : ((a, 0) : E × E) ∈ thickening C.ε K)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) : C.M (a, 0) = 1 := by
  rw [C.eq_M hw]; exact leadMat_zero hψ (C.dom hw).1.1

/-- **The coefficients at a node** with the pair `z ∈ K` of the nodal values. -/
def node (hz : z ∈ K) : NodeCoeff E where
  z := z
  ε := C.ε
  J₀ := readJ J ψ z.1
  J₀_sq := readJ_readJ_target hψ (C.dom (self_subset_thickening C.ε_pos K hz)).1.1
  Φ₁ := C.Φ₁
  Φ₂ := C.Φ₂
  smooth₁ := C.smooth₁
  smooth₂ := C.smooth₂
  M := C.M
  M' := C.M'
  G := C.G
  smooth_M := C.smooth_M
  smooth_M' := C.smooth_M'
  smooth_G := C.smooth_G
  M_M' w hw := C.M_M' (C.ball_sub hz hw)
  M'_M w hw := C.M'_M (C.ball_sub hz hw)
  fst_eq w hw v := by
    rw [C.eq₁ (C.ball_sub hz hw), C.eq_M (C.ball_sub hz hw), crFst_inr_eq]
  snd_eq w hw v := by
    have h := C.ball_sub hz hw
    rw [C.eq₂ h, crSnd_inr_eq hψ (C.dom h).1, C.G_eq h, C.M_M' h, C.eq_M h]
  G_sq w hw v := by
    have h := C.ball_sub hz hw
    rw [C.G_eq h, C.G_eq h, C.M_M' h, readJ_readJ_target hψ (C.dom h).1.1, map_neg, C.M'_M h]
  close w hw := C.close z hz w hw

end ChartCoeff

end Chart

end GWMemoir.General
