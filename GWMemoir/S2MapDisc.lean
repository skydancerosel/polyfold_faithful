import GWMemoir.S2MapForm

/-!
# The section `f_u` at `u = id` in the disc coordinates of a section atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and (4.2)
(p. 102).  For a section atlas `A` of `sphere3` at `u = id` and a disc `i` with centre `z` and
size `ε ≠ 0`, the disc point of `p` is `ψ⁻¹(x)`, `x = place z ε p`, and the disc coordinate
`c_{i,k}(p)` of a section `η` (`GWMemoir.cU`) is the coordinate `k` of `c̃(x) = s2C z η x`.

* `cU_eq_s2C`: `c_{i,k}(p) = e_k*(c̃(place p))`;
* **`s2C_hasFDerivAt`**: if every `c_{i,k}` is differentiable at `p`, then `c̃` is
  differentiable at `x` and `Dc̃(x) e_d = ε⁻¹ ∑_k ∂_d c_{i,k}(p) b_k` (`b` the basis of `ℝ²`);
* **`s2_formDiscRep_eq`**: the disc representative of `f_u(η)` at `(i, d, k)` is
  `β(p) e_k*(s2Gam (x, c̃ x)⁻¹ ½ (D + J̃(W x) D j̃(x)) e_d)`,
  `D = D₁ s2E (x, c̃ x) + D₂ s2E (x, c̃ x) ∘ Dc̃(x)`, wherever `(x, c̃ x) ∈ s2Dom z` and the
  coordinates are differentiable at `p`;
* `isUnit_transport_of_s2Gam`, **`exists_s2_eps`**: there is `ε₀ > 0` such that on every disc
  `(place p, c) ∈ s2Dom` and the transport is invertible for `p ∈ K = {r² ≤ 3/16}`, `‖c‖ ≤ ε₀`;
* **`s2Fu_isAntiOff_small`**: if `‖c̃_i(place p)‖ ≤ ε₀` on every disc, then `f_u(η)` is
  anti-linear at every point, i.e. it lies pointwise in the fibre at `u = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2) (A : SectionAtlas (E := E2) sphere3 ncMU)

lemma cU_eq_s2C (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 sphere3)
    (p : ℝ × ℝ) :
    cU A i k η p = crd k (s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) := rfl

/-- `c̃` is rebuilt from the disc coordinates: `c̃(x) = ∑_k c_{i,k}(placeInv x) b_k`. -/
lemma s2C_eq_sum (i : Fin A.nd) (η : Section E2 sphere3) (hε : A.ε i ≠ 0) (x : E2) :
    s2C (A.center i) η x =
      ∑ k, cU A i k η (placeInv (X := sphere3) (A.center i) (A.ε i) x) •
        Module.finBasis ℝ E2 k := by
  simp only [cU_eq_s2C, place_placeInv _ hε]
  conv_lhs => rw [← (Module.finBasis ℝ E2).sum_repr (s2C (A.center i) η x)]
  rfl

/-- **The derivative of `c̃` from the disc coordinates.** -/
theorem s2C_hasFDerivAt (i : Fin A.nd) (η : Section E2 sphere3) (hε : A.ε i ≠ 0)
    {p : ℝ × ℝ} (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    DifferentiableAt ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (s2C (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
          (A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) • Module.finBasis ℝ E2 k := by
  set z := A.center i
  set ε := A.ε i
  set x := sphere3.place z ε p
  set g : ℝ × ℝ → E2 := fun p' => ∑ k, cU A i k η p' • Module.finBasis ℝ E2 k
  have hpx : placeInv (X := sphere3) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : s2C z η = g ∘ placeInv (X := sphere3) z ε := funext (s2C_eq_sum A i η hε)
  have hpi : DifferentiableAt ℝ (placeInv (X := sphere3) z ε) x :=
    (contDiff_placeInv (X := sphere3) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ (s2C z η) x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  -- `c̃ ∘ place = g`
  have hcp : s2C z η ∘ sphere3.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (s2C z η ∘ sphere3.place z ε) p (dir2 d) =
      ε • fderiv ℝ (s2C z η) x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) •
      Module.finBasis ℝ E2 k := by
    have : HasFDerivAt g (∑ k, (fderiv ℝ (cU A i k η) p).smulRight (Module.finBasis ℝ E2 k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

/-- **The disc representative of `f_u(η)` at `u = id`.** -/
theorem s2_formDiscRep_eq (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 sphere3) (hε : A.ε i ≠ 0) {p : ℝ × ℝ}
    (hdom : (sphere3.place (A.center i) (A.ε i) p,
      s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)) ∈ s2Dom (A.center i))
    (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    formDiscRep A i d k (s2Fu J ncMU η) p = discCut p * crd k
      ((Ring.inverse (s2Gam J (A.center i) (sphere3.place (A.center i) (A.ε i) p,
          s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) ∘L
        ((1 / 2 : ℝ) • (fderiv ℝ (s2W (A.center i) η) (sphere3.place (A.center i) (A.ε i) p) +
          (s2J J (A.center i) (s2W (A.center i) η (sphere3.place (A.center i) (A.ε i) p))) ∘L
            (fderiv ℝ (s2W (A.center i) η) (sphere3.place (A.center i) (A.ε i) p)) ∘L
              s2J jStd (A.center i) (sphere3.place (A.center i) (A.ε i) p))))
        (EuclideanSpace.single d 1)) := by
  have h := s2_formAt_eq J (A.center i) η hdom (s2C_hasFDerivAt A i η hε hd).1
  simp only [formDiscRep]
  rw [← h]
  rfl

/-! ## Invertibility of the transport for small sections -/

/-- If the transport in the chart is invertible, so is the transport at `ψ⁻¹ x`. -/
theorem isUnit_transport_of_s2Gam (z : S2) (η : Section E2 sphere3) {x : E2}
    (hdom : (x, s2C z η x) ∈ s2Dom z) (h : IsUnit (s2Gam J z (x, s2C z η x))) :
    IsUnit (ncM_localAddition.transport J ((extChartAt 𝓘(ℝ, E2) z).symm x)
      (η ((extChartAt 𝓘(ℝ, E2) z).symm x))) := by
  set q := (extChartAt 𝓘(ℝ, E2) z).symm x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have he : s2Ex z (x, s2C z η x) = ncM_localAddition.ex ⟨q, η q⟩ := s2Ex_s2C z η x
  have hes : ncM_localAddition.ex ⟨q, η q⟩ ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [← he]; exact hdom
  set UB := s2TccUnit z (ncM_localAddition.ex ⟨q, η q⟩) hes
  set UT := s2TccUnit z q hq
  have hG : s2Gam J z (x, s2C z η x) =
      (UB : E2 →L[ℝ] E2) * ncM_localAddition.transport J q (η q) * ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ)) := by
    rw [s2Gam_eq J z hdom]
    change _ = (tangentCoordChange 𝓘(ℝ, E2) (ncM_localAddition.ex ⟨q, η q⟩) z
      (ncM_localAddition.ex ⟨q, η q⟩)).comp ((ncM_localAddition.transport J q (η q)).comp
        (tangentCoordChange 𝓘(ℝ, E2) z q q))
    simp only [s2C_tcc, he]
    rfl
  have e : ncM_localAddition.transport J q (η q) =
      ↑UB⁻¹ * s2Gam J z (x, s2C z η x) * (UT : E2 →L[ℝ] E2) := by
    rw [hG, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul,
      mul_one]
  rw [e]
  exact (UB⁻¹.isUnit.mul h).mul UT.isUnit

/-- **A uniform size bound on the discs**: there is `ε₀ > 0` such that for every disc `i`,
`p ∈ K = {r² ≤ 3/16}` and `‖c‖ ≤ ε₀`, `(place p, c) ∈ s2Dom` and the transport in the chart is
invertible. -/
theorem exists_s2_eps :
    ∃ ε₀ > 0, ∀ i, ∀ p ∈ KP, ∀ c : E2, ‖c‖ ≤ ε₀ →
      (sphere3.place (A.center i) (A.ε i) p, c) ∈ s2Dom (A.center i) ∧
        IsUnit (s2Gam J (A.center i) (sphere3.place (A.center i) (A.ε i) p, c)) := by
  have hK : ∀ i, IsCompact (sphere3.place (A.center i) (A.ε i) '' KP) := fun i =>
    isCompact_KP.image (continuous_place (A.center i) (A.ε i))
  choose e he h using fun i => exists_s2Gam_isUnit J (A.center i) (hK i)
  rcases isEmpty_or_nonempty (Fin A.nd) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    refine ⟨e i₀, he i₀, fun i p hp c hc => h i _ (mem_image_of_mem _ hp) c
      (hc.trans (hi₀ i))⟩

/-- **`f_u(η)` is anti-linear for small `η`**: with `ε₀` from `exists_s2_eps`, if
`‖c̃_i(place p)‖ ≤ ε₀` on every disc `i` and `p ∈ K`, then `f_u(η)` lies pointwise in the fibre at
`u = id`. -/
theorem s2Fu_isAntiOff_small :
    ∃ ε₀ > 0, ∀ η : Section E2 sphere3,
      (∀ i, ∀ p ∈ KP, ‖s2C (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ ε₀) →
      IsAntiOff J sphere3 ncMU (s2Fu J ncMU η) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_s2_eps J A
  refine ⟨ε₀, hε₀, fun η hη => s2Fu_isAntiOff J ncMU η fun y => ?_⟩
  rcases A.cover y with ⟨i, p, hp, rfl⟩ | ⟨j, -⟩
  · have hpK : p ∈ KP := discD_sub_KP (mem_discD_of_core hp)
    obtain ⟨hdom, hu⟩ := h i p hpK _ (hη i p hpK)
    exact isUnit_transport_of_s2Gam J (A.center i) η hdom hu
  · have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
    exact isEmptyElim j

end GWMemoir
