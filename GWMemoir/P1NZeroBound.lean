import GWMemoir.P1NodeGlue
import GWMemoir.P1SmArea
import GWMemoir.SaGoodRep

/-!
# Bounds for the sections of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and its semi-norms).  A point `v` of the block space of an atlas of semi-norms
`A` of a map `u : S → Q` represents a continuous section `η` along `u` (`IsRep η v`).  This file
bounds `η` and its first derivatives by `‖v‖` and reads its Sobolev class, in the charts of the
atlas.  The statements of §§1–2 hold for every noded surface whose charts are onto `ℝ²`, every
smooth `u` and every atlas whose discs lie in the charts of `Q`; §3 is the case of the sections
`η_x` of the points `x` of `E_{u₀}` (`p1NEta`, `GWMemoir.P1NodeGlue`).

## The readings

* `p1nzRd u z η x = Γ_{u(y) → u(z)} η(y)`, `y = φ_z⁻¹(x)`: the section read in the chart of `S`
  at `z` and in the chart of `Q` at `u(z)`;
* in the neck `j` the section is read as `(s, t) ↦ Γ_{u(y) → u(x_j)} η(y)`, `y = σ_j(s, t)`
  (`secAt u (A.node j) η ∘ σ_j`).

## The discs

On the core `r² ≤ 1/16` of the disc `i`, with `c̃_i = p1nzRd u z_i η`:

* `p1nz_cU_bound`: the coordinates `c_{i,k}` are differentiable, `|c_{i,k}| ≤ 3 ‖v‖` and
  `|∂_d c_{i,k}| ≤ K ‖v‖`;
* **`p1nz_disc_bound`**: `c̃_i` is differentiable, `‖c̃_i‖ ≤ K ‖v‖` and `‖Dc̃_i‖ ≤ K ‖v‖`
  (`H³ ⊂ C¹`);
* **`p1nz_disc_sobInvAt`**: `c̃_i` is of class `SobInvAt 3`;
* `p1nz_disc_contDiffAt`: `c̃_i` is `C¹`.

## The necks

On `s ≥ s₀ + 1` of the neck `j`, with `ζ_j = secAt u (A.node j) η ∘ σ_j`:

* **`p1nz_neck_bound`**: `‖η(x_j)‖ ≤ K ‖v‖` and `‖ζ_j(s, t) - η(x_j)‖ ≤ K ‖v‖`;
* **`p1nz_neck_memH`**: `β(s - s₀) ℓ(ζ_j - η(x_j)) ∈ H^{3,δ₀}` for every linear `ℓ` (the class
  `(3, δ₀)` of Definition 1.1 at the nodal point, read in the neck chart);
* **`p1nz_neck_sobInvAt`**: `ζ_j` is of class `SobInvAt 3` in the coordinates `(s, t)`.

## The sections of `E_{u₀}`

**`p1NEta_bound`**: there is `K ≥ 0` such that for every `x ∈ E_{u₀}` the section `η_x` satisfies
the bounds above with `‖x‖`: `C¹` on the disc cores, `C⁰` on the necks and at the nodal points.
`p1NEta_sob`: its Sobolev class.  The disc cores, the necks `s ≥ s₀ + 1` and the nodal points
cover the surface (`SectionAtlas.cover`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The discs -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The section read in the chart of `S` at `z` and the chart of `Q` at `u(z)`**:
`x ↦ Γ_{u(y) → u(z)} η(y)`, `y = φ_z⁻¹(x)`. -/
def p1nzRd (u : X.S → Q) (z : X.S) (η : Section E X) (x : E2) : E :=
  secAt u z η ((extChartAt 𝓘(ℝ, E2) z).symm x)

lemma cU_eq_p1nzRd (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    cU A i k η p = crd k (p1nzRd u (A.center i) η (X.place (A.center i) (A.ε i) p)) := rfl

/-- The reading is rebuilt from the disc coordinates. -/
lemma p1nzRd_eq_sum (i : Fin A.nd) (η : Section E X) (hε : A.ε i ≠ 0) (x : E2) :
    p1nzRd u (A.center i) η x =
      ∑ k, cU A i k η (placeInv (X := X) (A.center i) (A.ε i) x) • Module.finBasis ℝ E k := by
  simp only [cU_eq_p1nzRd, place_placeInv _ hε]
  exact (crd_basis_sum _).symm

/-- The derivative of the reading from the disc coordinates. -/
lemma p1nzRd_hasFDerivAt (i : Fin A.nd) (η : Section E X) (hε : A.ε i ≠ 0) {p : ℝ × ℝ}
    (hd : ∀ k, DifferentiableAt ℝ (cU A i k η) p) :
    DifferentiableAt ℝ (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p) ∧
      ∀ d : Fin 2, fderiv ℝ (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) =
          (A.ε i)⁻¹ • ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) • Module.finBasis ℝ E k := by
  set z := A.center i
  set ε := A.ε i
  set x := X.place z ε p
  set g : ℝ × ℝ → E := fun p' => ∑ k, cU A i k η p' • Module.finBasis ℝ E k
  have hpx : placeInv (X := X) z ε x = p := placeInv_place z hε p
  have hgd : DifferentiableAt ℝ g p :=
    DifferentiableAt.fun_sum fun k _ => (hd k).smul_const _
  have he : p1nzRd u z η = g ∘ placeInv (X := X) z ε := funext (p1nzRd_eq_sum i η hε)
  have hpi : DifferentiableAt ℝ (placeInv (X := X) z ε) x :=
    (contDiff_placeInv (X := X) z ε).differentiable (by simp) x
  have hdiff : DifferentiableAt ℝ (p1nzRd u z η) x := by
    rw [he]; exact (hpx ▸ hgd).comp x hpi
  refine ⟨hdiff, fun d => ?_⟩
  have hcp : p1nzRd u z η ∘ X.place z ε = g := by
    funext p'; simp only [Function.comp_apply, he, placeInv_place z hε p']
  have h1 : fderiv ℝ (p1nzRd u z η ∘ X.place z ε) p (dir2 d) =
      ε • fderiv ℝ (p1nzRd u z η) x (EuclideanSpace.single d 1) := by
    rw [fderiv_comp p hdiff (hasFDerivAt_place z ε p).differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_place_dir, map_smul]
  have h2 : fderiv ℝ g p (dir2 d) = ∑ k, fderiv ℝ (cU A i k η) p (dir2 d) •
      Module.finBasis ℝ E k := by
    have : HasFDerivAt g (∑ k, (fderiv ℝ (cU A i k η) p).smulRight (Module.finBasis ℝ E k)) p :=
      HasFDerivAt.fun_sum fun k _ => (hd k).hasFDerivAt.smul_const _
    rw [this.fderiv, _root_.sum_apply]
    rfl
  rw [hcp, h2] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hε, one_smul]

include hT hu hA in
/-- **The disc coordinates and their derivatives on the core**: `|c_{i,k}| ≤ 3 ‖v‖` and
`|∂_d c_{i,k}| ≤ K ‖v‖` on `r² ≤ 1/16`, with `K` independent of the section. -/
theorem p1nz_cU_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
    IsContSection u η → IsRep η v → ∀ i k,
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        |cU A i k η p| ≤ 3 * ‖v‖ ∧ DifferentiableAt ℝ (cU A i k η) p ∧
          ∀ d, |fderiv ℝ (cU A i k η) p (dir2 d)| ≤ K * ‖v‖ := by
  obtain ⟨B, hB0, hB⟩ := p1sa_exists_dCut_bound
  set N := ‖dH δ h0 hmono 0‖ + ‖dH δ h0 hmono 1‖
  have hN : 0 ≤ N := by positivity
  refine ⟨3 * N + 3 * B, by positivity, fun η v hc hr i k p hp => ?_⟩
  have hpD : p ∈ discD := mem_discD_of_core hp
  have hvb : ‖discBlock v i k‖ ≤ ‖v‖ := (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
  have hcU : |cU A i k η p| ≤ 3 * ‖v‖ := by
    have h1 := abs_le_of_ae_eq_three (discBlock v i k) isOpen_discD discD_sub
      (continuousOn_discRep A hu.continuous hc i k) (hr.1 i k) p hpD
    have e : discRep A i k η p = cU A i k η p := by
      rw [discRep_eq_cU]
      show discCut p * cU A i k η p = _
      rw [discCut_eq_one hp, one_mul]
    rw [e] at h1
    exact h1.trans (by gcongr)
  have D := (exists_discC1U hT hu hA δ h0 hmono hc hr i k).some
  obtain ⟨hdiff, hder⟩ := D.cU_deriv hpD
  refine ⟨hcU, hdiff, fun d => ?_⟩
  have e := hder d
  rw [discCut_eq_one hp, one_mul] at e
  have hgd : |D.gd d p| ≤ 3 * ‖dH δ h0 hmono d (v.1 (i, k))‖ :=
    abs_le_of_ae_eq _ isOpen_openStrip subset_rfl (D.cont_gd d).continuousOn (D.ae_gd d) p
      (discD_sub hpD)
  have hdH : ‖dH δ h0 hmono d (v.1 (i, k))‖ ≤ N * ‖v‖ := by
    refine ((dH δ h0 hmono d).le_opNorm _).trans ?_
    have : ‖dH δ h0 hmono d‖ ≤ N := by
      fin_cases d
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    exact mul_le_mul this hvb (norm_nonneg _) hN
  have hBd : |dCut d p| ≤ B := hB d p (p1sa_core_sub hp)
  have e' : fderiv ℝ (cU A i k η) p (dir2 d) = D.gd d p - dCut d p * cU A i k η p := by
    linarith
  rw [e']
  calc |D.gd d p - dCut d p * cU A i k η p| ≤ |D.gd d p| + |dCut d p| * |cU A i k η p| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 3 * (N * ‖v‖) + B * (3 * ‖v‖) := by
        gcongr
        · exact hgd.trans (by gcongr)
    _ = (3 * N + 3 * B) * ‖v‖ := by ring

include hT hu hA in
/-- **The `C¹` bound on the disc cores**: there is `K` such that for every continuous section
`η` represented by `v`, on every disc core, the reading `c̃_i = p1nzRd u z_i η` is differentiable
with `‖c̃_i‖ ≤ K ‖v‖` and `‖Dc̃_i‖ ≤ K ‖v‖`. -/
theorem p1nz_disc_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0),
    IsContSection u η → IsRep η v → ∀ i,
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        DifferentiableAt ℝ (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p) ∧
        ‖p1nzRd u (A.center i) η (X.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ ∧
        ‖fderiv ℝ (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p)‖ ≤ K * ‖v‖ := by
  obtain ⟨K₀, hK₀, hK⟩ := p1nz_cU_bound hT hu hA δ h0 hmono
  set Kb := ∑ k, ‖Module.finBasis ℝ E k‖ with hKb
  set Ke := ∑ i, (A.ε i)⁻¹ with hKe
  have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKe0 : 0 ≤ Ke := Finset.sum_nonneg fun i _ => (inv_pos.2 (A.ε_pos i)).le
  refine ⟨3 * Kb + 2 * (Ke * (K₀ * Kb)), by positivity, fun η v hc hr i p hp => ?_⟩
  have hε := (A.ε_pos i).ne'
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  obtain ⟨hdiff, hder⟩ := p1nzRd_hasFDerivAt i η hε (fun k => (hK η v hc hr i k p hp).2.1)
  have hval : p1nzRd u (A.center i) η (X.place (A.center i) (A.ε i) p) =
      ∑ k, cU A i k η p • Module.finBasis ℝ E k := by
    rw [p1nzRd_eq_sum i η hε, placeInv_place _ hε]
  have hsum : ‖∑ k, cU A i k η p • Module.finBasis ℝ E k‖ ≤ 3 * ‖v‖ * Kb := by
    refine (norm_sum_le _ _).trans ?_
    rw [hKb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK η v hc hr i k p hp).1 (norm_nonneg _)
  have hεi : (A.ε i)⁻¹ ≤ Ke := Finset.single_le_sum (f := fun i => (A.ε i)⁻¹)
    (fun j _ => (inv_pos.2 (A.ε_pos j)).le) (Finset.mem_univ i)
  have hd : ∀ d : Fin 2, ‖fderiv ℝ (p1nzRd u (A.center i) η)
      (X.place (A.center i) (A.ε i) p) (EuclideanSpace.single d 1)‖ ≤
        Ke * (K₀ * ‖v‖ * Kb) := by
    intro d
    rw [hder d, norm_smul, Real.norm_of_nonneg (inv_pos.2 (A.ε_pos i)).le]
    refine mul_le_mul hεi ?_ (norm_nonneg _) hKe0
    refine (norm_sum_le _ _).trans ?_
    rw [hKb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hK η v hc hr i k p hp).2.2 d) (norm_nonneg _)
  refine ⟨hdiff, ?_, ?_⟩
  · rw [hval]
    refine hsum.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hKe0 (mul_nonneg hK₀ hKb0)) hv0]
  · refine (p1sa_norm_clm_le _).trans ?_
    have h0' := hd 0
    have h1' := hd 1
    nlinarith [mul_nonneg hKb0 hv0]

include hT hu hA in
/-- The reading is continuous at the points of the discs `r² ≤ 3/16`. -/
lemma p1nzRd_continuousAt {η : Section E X} (hc : IsContSection u η) (i : Fin A.nd)
    {p : ℝ × ℝ} (hp : p ∈ KP) :
    ContinuousAt (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p) := by
  have h1 : ContinuousAt (secAt u (A.center i) η) (X.discPt (A.center i) (A.ε i) p) :=
    continuousAt_secAt hu.continuous hc (hA i p hp)
  have h2 : ContinuousAt (extChartAt 𝓘(ℝ, E2) (A.center i)).symm
      (X.place (A.center i) (A.ε i) p) :=
    continuousAt_extChartAt_symm'' (by rw [hT]; exact mem_univ _)
  exact ContinuousAt.comp (g := secAt u (A.center i) η) h1 h2

include hT hu hA in
/-- **The reading is of class `SobInvAt 3` on the disc cores.** -/
theorem p1nz_disc_sobInvAt {η : Section E X} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection u η) (hr : IsRep η v) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvAt sobInv_LE2 3 (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p₁) := by
  set c := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set g : E2 → E := p1nzRd u c η
  set z := e c
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hk : ∀ k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      sobInv_cut sobInv_LE2 g (crdL k) z ε := fun k =>
    (hr.1 i k).trans (Eventually.of_forall fun p => by
      simp only [discRep_eq_cU, cU_eq_p1nzRd, sobInv_cut, crdL_apply, sobInv_place_eq]
      rfl)
  have hℓ : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ z ε) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
      (fun k => discBlock v i k) hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  set w₁ := sobInv_pl sobInv_LE2 z ε p₁
  have hre : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood 3 (sobInv_cut sobInv_LE2 g ℓ w₁ (ε * (1 / 16))) :=
    fun ℓ => saG_recentre (hℓ ℓ) hp₁
  have hw₁ : w₁ = X.place c ε p₁ := (sobInv_place_eq X c ε p₁).symm
  have hcont : ContinuousAt g w₁ := by
    rw [hw₁]
    exact p1nzRd_continuousAt hT hu hA hc i (discD_sub_KP (mem_discD_of_core hp₁))
  have hAt : SobInvAt sobInv_LE2 3 g w₁ :=
    saG_sobInvAt_of_cut hcont (mul_pos (A.ε_pos i) (by norm_num)) hre
  rw [← hw₁]
  exact hAt

include hT hu hA in
/-- **The reading is `C¹` on the disc cores.** -/
theorem p1nz_disc_contDiffAt {η : Section E X} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection u η) (hr : IsRep η v) (i : Fin A.nd) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    ContDiffAt ℝ 1 (p1nzRd u (A.center i) η) (X.place (A.center i) (A.ε i) p₁) := by
  have hpD : p₁ ∈ discD := mem_discD_of_core hp₁
  set O : Set E2 := X.place (A.center i) (A.ε i) '' discD with hO
  have hOn : O ∈ 𝓝 (X.place (A.center i) (A.ε i) p₁) := by
    have hpre : placeInv (X := X) (A.center i) (A.ε i) ⁻¹' discD ⊆ O := fun x hx =>
      ⟨_, hx, place_placeInv _ (A.ε_pos i).ne' x⟩
    refine mem_of_superset (((isOpen_discD.preimage
      (continuous_placeInv (X := X) (A.center i) (A.ε i))).mem_nhds ?_)) hpre
    change placeInv (X := X) (A.center i) (A.ε i) (X.place (A.center i) (A.ε i) p₁) ∈ discD
    rw [placeInv_place _ (A.ε_pos i).ne']
    exact hpD
  have hcO : ContinuousOn (p1nzRd u (A.center i) η) O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (p1nzRd_continuousAt hT hu hA hc i (discD_sub_KP hp)).continuousWithinAt
  exact areaH_contDiffAt_of_sobInvAt sobInv_LE2 le_rfl hOn hcO
    (p1nz_disc_sobInvAt hT hu hA δ h0 hmono hc hr i hp₁)

end Disc

/-! ## 2. The necks -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  (hu : Continuous u) {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {η : Section E X} {v : (blocks A δ h0 hmono) 0}

/-- The neck representative on `s ≥ s₀`, in the reading `secAt u (A.node j) η ∘ σ_j`. -/
lemma p1nz_neckRep_eq (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) : neckRep A j k η p = Real.smoothTransition p.1 *
      (crd k (secAt u (A.node j) η (X.polar (A.hol j) (p.1 + A.s0 j, p.2))) -
        crd k (η (A.node j))) := rfl

lemma p1nz_secAt_node (j : Fin A.nn) (η : Section E X) :
    secAt u (A.node j) η (A.node j) = η (A.node j) :=
  tangentCoordChange_self (mem_extChartAt_source _)

lemma p1nz_norm_le_sum (w : E) :
    ‖w‖ ≤ ∑ k, |crd k w| * ‖Module.finBasis ℝ E k‖ := by
  conv_lhs => rw [← crd_basis_sum w]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

include hu in
/-- **The sup bound on the necks**: for a continuous section `η` represented by `v`,
`‖η(x_j)‖ ≤ K ‖v‖` and `‖Γ η(σ_j(s, t)) - η(x_j)‖ ≤ K ‖v‖` for `s ≥ s₀ + 1`, with
`K = 3 ∑_k ‖e_k‖`. -/
theorem p1nz_neck_bound (hc : IsContSection u η) (hr : IsRep η v) (j : Fin A.nn) :
    ‖η (A.node j)‖ ≤ (3 * ∑ k, ‖Module.finBasis ℝ E k‖) * ‖v‖ ∧
      ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
        ‖secAt u (A.node j) η (X.polar (A.hol j) p) - η (A.node j)‖ ≤
          (3 * ∑ k, ‖Module.finBasis ℝ E k‖) * ‖v‖ := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hnb : ∀ k, ‖neckBlock v j k‖ ≤ ‖v‖ := fun k =>
    (norm_le_pi_norm (v.2) (j, k)).trans (norm_snd_le v)
  have hsum : ∀ (a : Fin (Module.finrank ℝ E) → ℝ), (∀ k, |a k| ≤ 3 * ‖v‖) →
      ∑ k, |a k| * ‖Module.finBasis ℝ E k‖ ≤
        (3 * ∑ k, ‖Module.finBasis ℝ E k‖) * ‖v‖ := fun a ha => by
    rw [mul_assoc, mul_comm (∑ k, ‖Module.finBasis ℝ E k‖), ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
  refine ⟨?_, fun p hp => ?_⟩
  · refine (p1nz_norm_le_sum _).trans (hsum _ fun k => ?_)
    have h1 : crd k (η (A.node j)) = (neckBlock v j k).1 := (hr.2 j k).1.symm
    rw [h1]
    have h2 : |(neckBlock v j k).1| ≤ ‖neckBlock v j k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    linarith [hnb k]
  · refine (p1nz_norm_le_sum _).trans (hsum _ fun k => ?_)
    have hq : (0 : ℝ) < (p.1 - A.s0 j, p.2).1 := by change 0 < p.1 - A.s0 j; linarith
    have h1 := abs_le_of_ae_eq_half (hδ := hd) (neckBlock v j k).2
      (continuousOn_neckRep A hu hc j k) (fun s t => neckRep_add_one A j k η s t)
      (hr.2 j k).2 (p := (p.1 - A.s0 j, p.2)) hq
    rw [p1nz_neckRep_eq] at h1
    have e1 : Real.smoothTransition (p.1 - A.s0 j, p.2).1 = 1 :=
      Real.smoothTransition.one_of_one_le (by change 1 ≤ p.1 - A.s0 j; linarith)
    have e2 : ((p.1 - A.s0 j, p.2) : ℝ × ℝ).1 + A.s0 j = p.1 := by
      change p.1 - A.s0 j + A.s0 j = p.1; ring
    rw [e1, one_mul, e2] at h1
    rw [map_sub]
    have h2 : ‖(neckBlock v j k).2‖ ≤ ‖neckBlock v j k‖ := norm_snd_le _
    exact h1.trans (by nlinarith [hnb k])

/-- The shifted neck block of coordinate `k` is `β(s - s₀) e_k*(Γ η(σ_j(s, t)) - η(x_j))`. -/
lemma p1nz_shH_neck (hr : IsRep η v) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition (p.1 - A.s0 j) *
        (crd k (secAt u (A.node j) η (X.polar (A.hol j) p)) - crd k (η (A.node j))) := by
  have h1 : (H.val (Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (H.val (neckBlock v j k).2 : ℝ × ℝ → ℝ) (Neck.shT (A.s0 j) 0 x) :=
    Neck.val_shH _ _ _
  have h2 := (Neck.measurePreserving_shT (A.s0 j) 0).quasiMeasurePreserving.ae_eq_comp
    (hr.2 j k).2
  refine h1.trans (h2.trans (Eventually.of_forall fun p => ?_))
  obtain ⟨n, hn⟩ := Neck.rot_int 0 p.2
  simp only [Function.comp, Neck.shT, p1nz_neckRep_eq]
  rw [hn, polar_add_int, sub_zero, sub_add_cancel]

/-- **The class `(3, δ₀)` at the nodal points, read in the neck chart**: for `v` representing
`η` and every linear `ℓ`, `β(s - s₀) ℓ(Γ η(σ_j(s, t)) - η(x_j)) ∈ H^{3,δ₀}`. -/
theorem p1nz_neck_memH (hr : IsRep η v) (j : Fin A.nn) (ℓ : E →L[ℝ] ℝ) :
    MemH 3 (δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - A.s0 j) *
      ℓ (secAt u (A.node j) η (X.polar (A.hol j) p) - η (A.node j)) := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  have hs := saG_val_sum hd Finset.univ (fun k => ℓ (Module.finBasis ℝ E k))
    (fun k => Neck.shH (A.s0 j) 0 (neckBlock v j k).2) (p1nz_shH_neck hr j)
  have hm : MemH 3 (δ 0) (H.val (∑ k, ℓ (Module.finBasis ℝ E k) •
      Neck.shH (A.s0 j) 0 (neckBlock v j k).2) : ℝ × ℝ → ℝ) := (H.toSub _).2
  refine saG_memH_congr hm (hs.trans (Eventually.of_forall fun p => ?_))
  beta_reduce
  rw [saG_clm_expand ℓ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub]
  ring

include hu in
/-- **The neck reading is of class `SobInvAt 3`** in the coordinates `(s, t)`, at every point
with `s ≥ s₀ + 1`. -/
theorem p1nz_neck_sobInvAt (hc : IsContSection u η) (hr : IsRep η v) (j : Fin A.nn)
    {p₀ : ℝ × ℝ} (hp₀ : A.s0 j + 1 ≤ p₀.1) :
    SobInvAt saGL 3 (fun p => secAt u (A.node j) η (X.polar (A.hol j) p)) p₀ := by
  have hd : 0 ≤ δ 0 := Neck.δ_nonneg δ h0 hmono 0
  set f : ℝ × ℝ → E := fun p => secAt u (A.node j) η (X.polar (A.hol j) p)
  have hper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := fun s t n => by
    simp only [f, polar_add_int]
  have hcont : ContinuousAt f p₀ := by
    have hU : {p : ℝ × ℝ | A.s0 j ≤ p.1} ∈ 𝓝 p₀ :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show A.s0 j < p₀.1 by linarith)) fun p (hp : A.s0 j < p.1) =>
        (le_of_lt hp : A.s0 j ≤ p.1)
    have h1 : ContinuousAt (secAt u (A.node j) η) (X.polar (A.hol j) p₀) :=
      continuousAt_secAt hu hc (A.neck_chart j p₀ (by linarith)).2
    exact ContinuousAt.comp (g := secAt u (A.node j) η) h1
      ((A.continuousOn_polar j).continuousAt hU)
  have hk : ∀ k, (H.val (neckBlock v j k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 * (crd k (f (p.1 + A.s0 j, p.2)) - crd k (η (A.node j))) :=
    fun k => (hr.2 j k).2.trans (Eventually.of_forall fun p => p1nz_neckRep_eq j k η p)
  exact saG_neck_sobInvAt hp₀ hper hcont hd (fun k => (neckBlock v j k).2) hk

end Neck

/-! ## 3. The sections of the points of `E_{u₀}` -/

section Eta

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- The discs of the atlas at `u₀` lie in the charts of `S²`. -/
lemma p1NAtlas_discsInCharts : DiscsInCharts (p1NAtlas A hA) := fun _ _ _ =>
  p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ _)

/-- **The bounds for the sections `η_x`**, `x ∈ E_{u₀}`: there is `K ≥ 0` such that for every
`x`,

* on the core `r² ≤ 1/16` of every disc the reading `c̃_i` of `η_x` is differentiable with
  `‖c̃_i‖ ≤ K ‖x‖` and `‖Dc̃_i‖ ≤ K ‖x‖`;
* at every nodal point `‖η_x(x_j)‖ ≤ K ‖x‖`, and on `s ≥ s₀ + 1` of its neck
  `‖Γ η_x(σ_j(s, t)) - η_x(x_j)‖ ≤ K ‖x‖`. -/
theorem p1NEta_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : (p1NEuSc hA δ h0 hmono hD) 0,
    (∀ i : Fin A.nd, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      DifferentiableAt ℝ (p1nzRd p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x))
        (twoSpheres.place (A.center i) (A.ε i) p) ∧
      ‖p1nzRd p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x)
        (twoSpheres.place (A.center i) (A.ε i) p)‖ ≤ K * ‖x‖ ∧
      ‖fderiv ℝ (p1nzRd p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x))
        (twoSpheres.place (A.center i) (A.ε i) p)‖ ≤ K * ‖x‖) ∧
    ∀ j : Fin A.nn, ‖p1NEta hA δ h0 hmono hD x (A.node j)‖ ≤ K * ‖x‖ ∧
      ∀ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 →
        ‖secAt p1NFold (A.node j) (p1NEta hA δ h0 hmono hD x) (twoSpheres.polar (A.hol j) p) -
          p1NEta hA δ h0 hmono hD x (A.node j)‖ ≤ K * ‖x‖ := by
  obtain ⟨K₁, hK₁, hd⟩ := p1nz_disc_bound (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  set K₂ : ℝ := 3 * ∑ k, ‖Module.finBasis ℝ E2 k‖ with hK₂
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨max K₁ K₂, le_max_of_le_left hK₁, fun x => ?_⟩
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have l1 : K₁ * ‖x‖ ≤ max K₁ K₂ * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
  have l2 : K₂ * ‖x‖ ≤ max K₁ K₂ * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0
  refine ⟨fun i p hp => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hd _ x.1 hc hr i p hp
    exact ⟨h1, le_trans h2 l1, le_trans h3 l1⟩
  · obtain ⟨h1, h2⟩ := p1nz_neck_bound (A := p1NAtlas A hA) contMDiff_p1NFold.continuous hc hr j
    exact ⟨le_trans h1 l2, fun p hp => le_trans (h2 p hp) l2⟩

/-- **The Sobolev class of the sections `η_x`**, `x ∈ E_{u₀}`: of class `SobInvAt 3` and `C¹`
in the readings on the disc cores, of class `SobInvAt 3` in the neck readings on `s ≥ s₀ + 1`,
and of class `(3, δ₀)` at the nodal points in the neck charts. -/
theorem p1NEta_sob (x : (p1NEuSc hA δ h0 hmono hD) 0) :
    (∀ i : Fin A.nd, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      SobInvAt sobInv_LE2 3 (p1nzRd p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x))
        (twoSpheres.place (A.center i) (A.ε i) p) ∧
      ContDiffAt ℝ 1 (p1nzRd p1NFold (A.center i) (p1NEta hA δ h0 hmono hD x))
        (twoSpheres.place (A.center i) (A.ε i) p)) ∧
    ∀ j : Fin A.nn,
      (∀ p₀ : ℝ × ℝ, A.s0 j + 1 ≤ p₀.1 → SobInvAt saGL 3 (fun p =>
        secAt p1NFold (A.node j) (p1NEta hA δ h0 hmono hD x) (twoSpheres.polar (A.hol j) p))
          p₀) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - A.s0 j) *
        ℓ (secAt p1NFold (A.node j) (p1NEta hA δ h0 hmono hD x)
          (twoSpheres.polar (A.hol j) p) - p1NEta hA δ h0 hmono hD x (A.node j)) := by
  obtain ⟨hc, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  have hu := contMDiff_p1NFold
  refine ⟨fun i p hp => ⟨?_, ?_⟩, fun j => ⟨fun p₀ hp₀ => ?_, fun ℓ => ?_⟩⟩
  · exact p1nz_disc_sobInvAt (A := p1NAtlas A hA) twoSpheres_target hu
      (p1NAtlas_discsInCharts hA) δ h0 hmono hc hr i hp
  · exact p1nz_disc_contDiffAt (A := p1NAtlas A hA) twoSpheres_target hu
      (p1NAtlas_discsInCharts hA) δ h0 hmono hc hr i hp
  · exact p1nz_neck_sobInvAt (A := p1NAtlas A hA) hu.continuous hc hr j hp₀
  · exact p1nz_neck_memH (A := p1NAtlas A hA) hr j ℓ

end Eta

end GWMemoir
