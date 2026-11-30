import GWMemoir.S2QRegAtlas
import GWMemoir.S2DegRegConf

/-!
# The first-order coefficients of `f_u` at a centre `u : S² → Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.7 (p. 102), on `sphere3`, for a finite-dimensional target `Q` with an almost complex
structure `J` and a local addition `L`, at a smooth centre `u : S² → Q`.  The domain structure is
read in the chart at `z` as `b R` (`b = s2ChSgn z = ±1`); the target structure in the chart at
`u(z)` as the field `J̃`, `J̃² = -1` on the chart target.  So the first-order coefficients of the
block `(·, 0)` are, with `C̃ = Γ̃⁻¹ D₂ qE` at `(U x, c)`,

  `2 e_a*(Q (x, c)(B_{0l}) e₀) = C̃_{al}`,  `2 e_a*(Q (x, c)(B_{1l}) e₀) = b (J̃(U x) C̃)_{al}`

(`q_crd_Qm`).

* `qD2_zero`, `qQm_zero`: at `c = 0` the transport and `D₂ qE` are the identity;
* `qCtT`, `contDiffOn_qCtT`, `qCtT_zero`, `qRegSetT`, `exists_qRegSetT`;
* `qQm_comp_CT`, `qQm_zero_e0`, `qCt`, **`qQm_Bm_e0`**, **`q_crd_Qm`**;
* `qRegSet`, **`exists_q_regEps`**, `qRegEps`: one size `ε₁ ≤ ε₀` with `‖C̃ − 1‖ < 1/2` on all
  discs.

For `Q = S²` this is `GWMemoir.S2DegLin.S2J.S2JConf` and the first part of
`GWMemoir.S2DegLin.S2J.S2JCoef`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

open S2DegLin (s2ChSgn s2ChSgn_sq s2J_eq_chSgn)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. At the zero section -/

/-- `D₂ qE (x, 0) = 1`. -/
theorem qD2_zero (L : LocalAddition E Q) (w : Q) {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qD2 L w (x, 0) = ContinuousLinearMap.id ℝ E := by
  rw [qD2_eq L w (zero_mem_qDom L w hx)]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, map_zero]
  have h0 : L.dex ((extChartAt 𝓘(ℝ, E) w).symm x) (0 : E) = ContinuousLinearMap.id ℝ E :=
    L.deriv_zero _
  rw [h0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, qEx_zero L w hx]
  exact q_tcc_inv' w _ (q_symm_mem_source w hx) v

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

/-- `Q(x, 0)(T) = ½ (T + J̃(U x) T j̃)`. -/
theorem qQm_zero (u : sphere3.S → Q) (z : S2) {x : E2} (hx : x ∈ qUDom (E := E) u z)
    (T : E2 →L[ℝ] E) :
    qQm J L u z (x, 0) T = (1 / 2 : ℝ) • (T + qJ J (u z) (qU (E := E) u z x) ∘L T ∘L
      s2J jStd z x) := by
  have ht := qU_mem_target (E := E) hx
  have hY : qY (E := E) u z (x, 0) = (qU (E := E) u z x, 0) := rfl
  simp only [qQm, hY, qGam_zero J L (u z) ht, qD2_zero L (u z) ht, qE_zero L (u z) ht,
    ← ContinuousLinearMap.one_def, Ring.inverse_one]
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-! ## 2. The target chart -/

section Target

variable (w : Q)

/-- `C̃ = Γ̃⁻¹ D₂ qE` in the chart at `w`. -/
def qCtT (xc : E × E) : E →L[ℝ] E := Ring.inverse (qGam J L w xc) ∘L qD2 L w xc

lemma contDiffOn_qCtT : ContDiffOn ℝ ∞ (qCtT J L w) (qGood J L w) :=
  (contDiffOn_qGamInv J L w).clm_comp ((contDiffOn_qD2 L w).mono (qGood_sub J L w))

lemma qCtT_zero {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    qCtT J L w (x, 0) = ContinuousLinearMap.id ℝ E := by
  simp only [qCtT, qGam_zero J L w hx, qD2_zero L w hx, ← ContinuousLinearMap.one_def,
    Ring.inverse_one]
  rfl

/-- Where `C̃` is defined and `‖C̃ − 1‖ < 1/2`. -/
def qRegSetT : Set (E × E) :=
  qGood J L w ∩ (fun xc => ‖qCtT J L w xc - ContinuousLinearMap.id ℝ E‖) ⁻¹' Iio (1 / 2)

lemma isOpen_qRegSetT : IsOpen (qRegSetT J L w) :=
  (((contDiffOn_qCtT J L w).continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage
    (isOpen_qGood J L w) isOpen_Iio

lemma zero_mem_qRegSetT {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) w).target) :
    (x, (0 : E)) ∈ qRegSetT J L w := by
  refine ⟨⟨zero_mem_qDom L w hx, ?_⟩, ?_⟩
  · change IsUnit (qGam J L w (x, 0))
    rw [qGam_zero J L w hx, ← ContinuousLinearMap.one_def]
    exact isUnit_one
  · rw [mem_preimage, qCtT_zero J L w hx, sub_self, norm_zero]
    norm_num

lemma exists_qRegSetT {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) w).target) :
    ∃ e > 0, ∀ x ∈ K, ∀ c : E, ‖c‖ ≤ e → (x, c) ∈ qRegSetT J L w := by
  have hKW : K ×ˢ ({0} : Set E) ⊆ qRegSetT J L w := by
    rintro ⟨x, c⟩ ⟨hx, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact zero_mem_qRegSetT J L w (hKt hx)
  obtain ⟨e, he, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open
    (isOpen_qRegSetT J L w) hKW
  refine ⟨e, he, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) e _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le he.le hc

end Target

/-! ## 3. The first-order coefficients -/

section Coef

variable {u : sphere3.S → Q}

/-- **`Q(x, c)(T) = Q(x, 0)(Γ̃⁻¹ D₂ ∘ T)`** where the transport is invertible. -/
theorem qQm_comp_CT (z : S2) {x : E2} {c : E} (h : (x, c) ∈ qGoodU J L u z) (T : E2 →L[ℝ] E) :
    qQm J L u z (x, 0) ((Ring.inverse (qGam J L (u z) (qY (E := E) u z (x, c))) ∘L
      qD2 L (u z) (qY (E := E) u z (x, c))) ∘L T) = qQm J L u z (x, c) T := by
  have hx : x ∈ qUDom (E := E) u z := h.1.1
  have hg : qY (E := E) u z (x, c) ∈ qGood J L (u z) := h.2
  have h0 : qJ J (u z) (qU (E := E) u z x) ∘L qJ J (u z) (qU (E := E) u z x) =
      -ContinuousLinearMap.id ℝ E := qJ_sq J (u z) (qU_mem_target (E := E) hx)
  have h1 : qJ J (u z) (qE L (u z) (qY (E := E) u z (x, c))) ∘L
      qJ J (u z) (qE L (u z) (qY (E := E) u z (x, c))) = -ContinuousLinearMap.id ℝ E :=
    qJ_sq J (u z) (qE_mem_target L (u z) (qGood_sub J L (u z) hg))
  have hc0 := complexPart_comp (T := qD2 L (u z) (qY (E := E) u z (x, c))) h0 h1
  set Γ := qGam J L (u z) (qY (E := E) u z (x, c)) with hΓ
  set Jx := qJ J (u z) (qU (E := E) u z x)
  set JE := qJ J (u z) (qE L (u z) (qY (E := E) u z (x, c)))
  have hU : IsUnit Γ := hg.2
  have hc : Γ ∘L Jx = JE ∘L Γ := hc0
  have hc' : Ring.inverse Γ ∘L JE = Jx ∘L Ring.inverse Γ := by
    have e1 : Ring.inverse Γ * Γ = 1 := Ring.inverse_mul_cancel Γ hU
    have e2 : Γ * Ring.inverse Γ = 1 := Ring.mul_inverse_cancel Γ hU
    change Ring.inverse Γ * JE = Jx * Ring.inverse Γ
    have hc2 : Γ * Jx = JE * Γ := hc
    calc Ring.inverse Γ * JE = Ring.inverse Γ * JE * (Γ * Ring.inverse Γ) := by rw [e2, mul_one]
      _ = Ring.inverse Γ * (JE * Γ) * Ring.inverse Γ := by simp only [mul_assoc]
      _ = Ring.inverse Γ * (Γ * Jx) * Ring.inverse Γ := by rw [hc2]
      _ = Jx * Ring.inverse Γ := by rw [← mul_assoc, e1, one_mul]
  rw [qQm_zero J L u z hx]
  refine ContinuousLinearMap.ext fun w => ?_
  have e3 := congrArg (fun S : E →L[ℝ] E =>
    S (qD2 L (u z) (qY (E := E) u z (x, c)) (T (s2J jStd z x w)))) hc'
  simp only [ContinuousLinearMap.comp_apply] at e3
  simp only [qQm, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply, map_add,
    map_smul]
  rw [e3]

/-- **The coefficient at `c = 0` on `e₀`**: `½ (T e₀ + b J̃(U x) T e₁)`. -/
theorem qQm_zero_e0 (z : S2) {x : E2} (hx : x ∈ qUDom (E := E) u z) (T : E2 →L[ℝ] E) :
    qQm J L u z (x, 0) T (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (T (EuclideanSpace.single 0 1) +
        s2ChSgn z • qJ J (u z) (qU (E := E) u z x) (T (EuclideanSpace.single 1 1))) := by
  rw [qQm_zero J L u z hx, s2J_eq_chSgn z]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_smul, s2Rot_e0]

variable (u) in
/-- `C̃ = Γ̃⁻¹ D₂ qE`, read at `(U x, c)` in the chart at `u(z)`. -/
def qCt (z : S2) (xc : E2 × E) : E →L[ℝ] E := qCtT J L (u z) (qY (E := E) u z xc)

lemma qBm_single (d' d : Fin 2) (l : Fin (Module.finrank ℝ E)) :
    qBm d' l (EuclideanSpace.single d 1) = if d' = d then Module.finBasis ℝ E l else 0 := by
  simp only [qBm, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply]
  by_cases h : d' = d
  · subst h; simp
  · simp [h]

/-- **The coefficients of `ε⁻¹ β ∂_{d'} c_l` in the block `(·, 0)`**: `½ C̃ b_l` for `d' = 0`
and `½ b J̃(U x) C̃ b_l` for `d' = 1`. -/
theorem qQm_Bm_e0 (z : S2) {x : E2} {c : E} (h : (x, c) ∈ qGoodU J L u z) (d' : Fin 2)
    (l : Fin (Module.finrank ℝ E)) :
    qQm J L u z (x, c) (qBm d' l) (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (if d' = 0 then qCt J L u z (x, c) (Module.finBasis ℝ E l)
        else s2ChSgn z • qJ J (u z) (qU (E := E) u z x)
          (qCt J L u z (x, c) (Module.finBasis ℝ E l))) := by
  rw [← qQm_comp_CT J L z h, qQm_zero_e0 J L z (qGoodU_fst h)]
  simp only [ContinuousLinearMap.comp_apply, qBm_single]
  fin_cases d' <;> simp [qCt, qCtT]

/-- The same in coordinates: `2 e_a*(…) = C̃_{al}` for `d' = 0` and `∑_j b J̃_{aj} C̃_{jl}` for
`d' = 1`. -/
theorem q_crd_Qm (z : S2) {x : E2} {c : E} (h : (x, c) ∈ qGoodU J L u z) (d' : Fin 2)
    (a l : Fin (Module.finrank ℝ E)) :
    2 * crd a (qQm J L u z (x, c) (qBm d' l) (EuclideanSpace.single 0 1)) =
      if d' = 0 then Jc (qCt J L u z (x, c)) a l
        else ∑ j, s2ChSgn z * Jc (qJ J (u z) (qU (E := E) u z x)) a j *
          Jc (qCt J L u z (x, c)) j l := by
  rw [qQm_Bm_e0 J L z h, map_smul, smul_eq_mul, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  split_ifs
  · rfl
  · rw [map_smul, smul_eq_mul]
    change s2ChSgn z * Jc (qJ J (u z) (qU (E := E) u z x) ∘L qCt J L u z (x, c)) a l = _
    rw [NcJData.ncJ_Jc_comp, Finset.mul_sum]
    simp only [mul_assoc]

end Coef

/-! ## 4. One size for the discs -/

section Size

variable {u : sphere3.S → Q} (z : S2)

variable (u) in
/-- Where `C̃` is defined and `‖C̃ − 1‖ < 1/2`, read through `U`. -/
def qRegSet : Set (E2 × E) :=
  (qUDom (E := E) u z ×ˢ univ) ∩ qY (E := E) u z ⁻¹' qRegSetT J L (u z)

variable {J L z}

lemma qRegSet_good {xc : E2 × E} (h : xc ∈ qRegSet J L u z) : xc ∈ qGoodU J L u z :=
  ⟨h.1, h.2.1⟩

lemma qRegSet_norm {xc : E2 × E} (h : xc ∈ qRegSet J L u z) :
    ‖qCt J L u z xc - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := h.2.2

lemma contDiffOn_qCt (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) :
    ContDiffOn ℝ ∞ (qCt J L u z) (qGoodU J L u z) :=
  (contDiffOn_qCtT J L (u z)).comp ((contDiffOn_qY hu z).mono fun _ h => h.1)
    fun _ h => qGoodU_Y h

variable {A : SectionAtlas (E := E) sphere3 u}

variable (J L) in
/-- **One size `ε₁ ≤ ε₀` for all discs** with `‖C̃ − 1‖ < 1/2`. -/
theorem exists_q_regEps (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : DiscsInCharts A) :
    ∃ e > 0, e ≤ qBlkEps J L hu hA ∧ ∀ i, ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ e →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ qRegSet J L u (A.center i) := by
  have hK : ∀ i, IsCompact
      (qU (E := E) u (A.center i) '' (sphere3.place (A.center i) (A.ε i) '' KP)) :=
    fun i => (isCompact_KP.image (continuous_place (A.center i) (A.ε i))).image_of_continuousOn
      ((contDiffOn_qU hu (A.center i)).continuousOn.mono (by
        rintro _ ⟨p, hp, rfl⟩; exact place_mem_qUDom hA i hp))
  have hKt : ∀ i, qU (E := E) u (A.center i) '' (sphere3.place (A.center i) (A.ε i) '' KP) ⊆
      (extChartAt 𝓘(ℝ, E) (u (A.center i))).target := by
    rintro i _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact qU_mem_target (E := E) (place_mem_qUDom hA i hp)
  choose e he h using fun i => exists_qRegSetT J L (u (A.center i)) (hK i) (hKt i)
  have hb := qBlkEps_pos J L hu hA
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨qBlkEps J L hu hA, hb, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨min (e i₀) (qBlkEps J L hu hA), lt_min (he i₀) hb, min_le_right _ _,
      fun i p hp c hc => ⟨⟨place_mem_qUDom hA i hp, trivial⟩,
        h i _ (mem_image_of_mem _ (mem_image_of_mem _ hp)) c
          ((hc.trans (min_le_left _ _)).trans (hi₀ i))⟩⟩

variable (J L) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : DiscsInCharts A)

/-- The size `ε₁` of `exists_q_regEps`. -/
def qRegEps : ℝ := (exists_q_regEps J L hu hA).choose

lemma qRegEps_pos : 0 < qRegEps J L hu hA := (exists_q_regEps J L hu hA).choose_spec.1

lemma qRegEps_le : qRegEps J L hu hA ≤ qBlkEps J L hu hA :=
  (exists_q_regEps J L hu hA).choose_spec.2.1

lemma qRegEps_spec (i : Fin A.nd) : ∀ p ∈ KP, ∀ c : E, ‖c‖ ≤ qRegEps J L hu hA →
    (sphere3.place (A.center i) (A.ε i) p, c) ∈ qRegSet J L u (A.center i) :=
  (exists_q_regEps J L hu hA).choose_spec.2.2 i

end Size

end S2Q

end GWMemoir
