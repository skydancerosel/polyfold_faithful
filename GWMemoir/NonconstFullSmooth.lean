import GWMemoir.NonconstFullDense

/-!
# The section at a nonconstant complex structure is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
the sc-smoothness part, in the instance of `GWMemoir.NonconstSection` (`sphere3`, `Q = ℝ⁴`,
`J = jR4`, `u ≡ 0`, `ex = +`), for the block representative `ncBlock_F` of
`f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` (`GWMemoir.NonconstBlock`).

The level map `ncBlock_FL n` is built from bounded linear maps, the continuous bilinear product
`H^{3+n} × H^{2+n} → H^{2+n}`, and the compositions `u ↦ g ∘ u` on `H^{3+n,δ_n}`, which are
`C^∞` (`SobAlg.CompC1.contDiff_compH`).  So every level map is `C^∞`, and Proposition 1.2.4 of the
book (`IsScSmooth.of_contDiffOn_levels`) gives sc-smoothness.

* `ncFull_contDiff_of_isometry`: a map into a Banach space `Z` is `C^n` when its composite with a
  linear isometry `Z → Y` is (by induction on `n`, through the isometry
  `L(X, Z) → L(X, Y)` of postcomposition).  It is used for the levels of the fibre, closed
  subspaces of the fibre blocks.
* **`ncFull_contDiff_FL`**: every level map `H^{3+n,δ_n} → H^{2+n,δ_n}` of the blocks is `C^∞`;
  `ncFull_contDiff_Fn`: so is the map between the levels of the sc-subspaces.
* **`ncFull_isScSmooth`**: `ncBlock_F` is sc-smooth on `H^{3,δ₀}_c(S², u*TQ)`.
* `ncFull_hasFDerivAt_Fn`, `ncFull_fderiv_Fn`, **`ncFull_continuous_DLn`**: on every level the
  derivative is `ncBlock_DLn n`, continuous in the operator norm.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Maps into a closed subspace -/

section Embed

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A linear isometry onto its range. -/
def ncFull_isoRange {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (ι : Z →ₗᵢ[ℝ] Y) : Z ≃ₗᵢ[ℝ] LinearMap.range ι.toLinearMap :=
  { LinearEquiv.ofInjective ι.toLinearMap ι.injective with
    norm_map' := fun z => by
      change ‖((LinearEquiv.ofInjective ι.toLinearMap ι.injective z : _) : Y)‖ = ‖z‖
      rw [LinearEquiv.ofInjective_apply]
      exact ι.norm_map z }

lemma ncFull_isoRange_symm {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : Z →ₗᵢ[ℝ] Y)
    (w : LinearMap.range ι.toLinearMap) : ι ((ncFull_isoRange ι).symm w) = w := by
  have h := (ncFull_isoRange ι).apply_symm_apply w
  have h2 := congrArg Subtype.val h
  change ((LinearEquiv.ofInjective ι.toLinearMap ι.injective ((ncFull_isoRange ι).symm w) : _) :
    Y) = w at h2
  rwa [LinearEquiv.ofInjective_apply] at h2

/-- The derivative of `ι ∘ φ` takes values in the range of `ι`. -/
lemma ncFull_mem_range {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (ι : Z →ₗᵢ[ℝ] Y) {φ : X → Z}
    {D : X →L[ℝ] Y} {x : X} (h : HasFDerivAt (fun y => ι (φ y)) D x) (t : X) :
    D t ∈ LinearMap.range ι.toLinearMap := by
  have hC : IsClosed (LinearMap.range ι.toLinearMap : Set Y) := by
    have : (LinearMap.range ι.toLinearMap : Set Y) = range ι := LinearMap.coe_range _
    rw [this]
    exact ι.isometry.isClosedEmbedding.isClosed_range
  have hl : HasDerivAt (fun s : ℝ => x + s • t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add x
  have h' : HasFDerivAt (fun y => ι (φ y)) D (x + (0 : ℝ) • t) := by simpa using h
  have hg := h'.comp_hasDerivAt (0 : ℝ) hl
  refine hC.mem_of_tendsto hg.tendsto_slope_zero (Eventually.of_forall fun s => ?_)
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨φ _, rfl⟩ ⟨φ _, rfl⟩)

/-- The lift of a derivative of `ι ∘ φ` to `Z`. -/
def ncFull_lift {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : Z →ₗᵢ[ℝ] Y) (D : X →L[ℝ] Y)
    (hD : ∀ t, D t ∈ LinearMap.range ι.toLinearMap) : X →L[ℝ] Z :=
  (ncFull_isoRange ι).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (D.codRestrict _ hD)

lemma ncFull_postcomp_lift {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : Z →ₗᵢ[ℝ] Y) (D : X →L[ℝ] Y)
    (hD : ∀ t, D t ∈ LinearMap.range ι.toLinearMap) :
    ι.postcomp (ncFull_lift ι D hD) = D := by
  ext t
  exact ncFull_isoRange_symm ι ⟨D t, hD t⟩

lemma ncFull_hasFDerivAt_of_isometry {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ι : Z →ₗᵢ[ℝ] Y) {φ : X → Z} {L : X →L[ℝ] Z}
    {x : X} (h : HasFDerivAt (fun y => ι (φ y)) (ι.postcomp L) x) : HasFDerivAt φ L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  rw [← Asymptotics.isLittleO_norm_left] at h ⊢
  refine h.congr_left fun t => ?_
  change ‖ι (φ (x + t)) - ι (φ x) - ι (L t)‖ = _
  rw [← map_sub, ← map_sub, ι.norm_map]

/-- **A map into a Banach space is `C^n` when its composite with a linear isometry is.** -/
theorem ncFull_contDiff_of_isometry : ∀ (n : ℕ) {Y Z : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : Z →ₗᵢ[ℝ] Y) {φ : X → Z}, ContDiff ℝ n (fun x => ι (φ x)) → ContDiff ℝ n φ
  | 0, Y, Z, _, _, _, _, _, ι, φ, h => by
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero] at h ⊢
    exact ι.isometry.isEmbedding.continuous_iff.2 h
  | n + 1, Y, Z, _, _, _, _, _, ι, φ, h => by
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨D, hD, hDer⟩ := contDiff_succ_iff_hasFDerivAt.1 h
    have hmem : ∀ x t, D x t ∈ LinearMap.range ι.toLinearMap := fun x t =>
      ncFull_mem_range ι (hDer x) t
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => ncFull_lift ι (D x) (hmem x), ?_, fun x => ?_⟩
    · refine ncFull_contDiff_of_isometry n (ι.postcomp (E := X) (σ₁₂ := RingHom.id ℝ)) ?_
      simp only [ncFull_postcomp_lift]
      exact hD
    · refine ncFull_hasFDerivAt_of_isometry ι ?_
      rw [ncFull_postcomp_lift]
      exact hDer x

theorem ncFull_contDiff_infty_of_isometry {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (ι : Z →ₗᵢ[ℝ] Y) {φ : X → Z}
    (h : ContDiff ℝ ∞ (fun x => ι (φ x))) : ContDiff ℝ ∞ φ :=
  contDiff_infty.2 fun n => ncFull_contDiff_of_isometry n ι (contDiff_infty.1 h n)

end Embed

/-! ## 2. The multiplication by `M(T v)` is `C^∞` -/

section MulForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) (hM0 : M 0 = 0) (lam : E →L[ℝ] ℝ)

/-- **`v ↦ M(T v) (r v)` is `C^∞`** on every level, for a bounded operator `r`. -/
theorem ncFull_contDiff_mulForm (n : ℕ)
    (r : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n) :
    ContDiff ℝ ∞ fun v => ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v (r v) := by
  have hc : ∀ i k k', ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v i k k' := fun i k k' =>
    (SobAlg.CompC1.contDiff_compH (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_ncBlock_g hM k k') (ncBlock_g_zero hM0 k k')).comp
      (ncBlock_evalL hT G δ h0 hmono n lam i).contDiff
  have hb : ∀ o : Ix A, ContDiff ℝ ∞ fun v : (blocks A δ h0 hmono) n =>
      ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r v) := by
    intro o
    have e : (fun v => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r v)) = fun v =>
        ∑ k', ncBlock_mulL δ h0 hmono n (ncBlock_coefH hT G δ h0 hmono hM hM0 lam n v o.1 o.2.2 k')
          ((r v).1 (o.1, o.2.1, k')) := by
      funext v
      rw [ncBlock_mulBlock, _root_.sum_apply]
      rfl
    rw [e]
    exact ContDiff.sum fun k' _ => ((ncBlock_mulL δ h0 hmono n).contDiff.comp
      (hc o.1 o.2.2 k')).clm_apply ((((ContinuousLinearMap.proj (o.1, o.2.1, k')).comp
        (ContinuousLinearMap.fst ℝ _ _)).comp r).contDiff)
  have e : (fun v => ncBlock_mulFormL hT G δ h0 hmono hM hM0 lam n v (r v)) = fun v =>
      ((fun o : Ix A => ncBlock_mulBlock hT G δ h0 hmono hM hM0 lam n v o (r v)),
        (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono) n)) := by
    funext v
    exact Prod.ext (funext fun o => rfl) rfl
  rw [e]
  exact (contDiff_pi.2 hb).prodMk contDiff_const

end MulForm

/-! ## 3. The level maps of the section are `C^∞`; sc-smoothness -/

section Section

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Every level map of the section is `C^∞`**: `H^{3+n,δ_n}` section blocks to `H^{2+n,δ_n}`
fibre blocks. -/
theorem ncFull_contDiff_FL (n : ℕ) : ContDiff ℝ ∞ (ncBlock_FL G δ h0 hmono n) := by
  have h1 := ncFull_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M1
    ncBlock_M1_zero (pr4 2) n (ncBlock_R G δ h0 hmono n)
  have h2 := ncFull_contDiff_mulForm sphere3_chartsOnto G δ h0 hmono contDiff_ncBlock_M2
    ncBlock_M2_zero (pr4 2) n (ncBlock_PR G δ h0 hmono n)
  exact (linOpL sphere3_chartsOnto G δ h0 hmono n (jR4.J 0)).contDiff.add
    ((h1.add h2).const_smul (1 / 2 : ℝ))

/-- **The map between the levels of the sc-subspaces is `C^∞`.** -/
theorem ncFull_contDiff_Fn (n : ℕ) : ContDiff ℝ ∞ (ncBlock_Fn G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace jR4 A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (ncFull_contDiff_FL G δ h0 hmono n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **The section `f = Γ(η, 0)⁻¹ ∂̄_J(η)` at the nonconstant `J = jR4` is sc-smooth** on
`H^{3,δ₀}_c(S², u*TQ)` (the sc-smoothness part of Memoir Proposition 4.7, p. 102), by
Proposition 1.2.4 of the book. -/
theorem ncFull_isScSmooth : IsScSmooth univ (ncBlock_F G δ h0 hmono) := by
  refine IsScSmooth.of_contDiffOn_levels (relOpen_of_isOpen isOpen_univ).isScDomain
    (fun m x _ => ncBlock_mapsTo_level G δ h0 hmono m x) fun m => ?_
  rw [funext (ncBlock_levelMap_eq G δ h0 hmono m)]
  exact (ncFull_contDiff_Fn G δ h0 hmono m).contDiffOn

/-- The derivative of the level map between the sc-subspaces. -/
theorem ncFull_hasFDerivAt_Fn (n : ℕ) (y : (secSc A δ h0 hmono) n) :
    HasFDerivAt (ncBlock_Fn G δ h0 hmono n) (ncBlock_DLn G δ h0 hmono n y) y := by
  apply ncBlock_hasFDerivAt_subtype
    (C := (fibreBlocks A δ h0 hmono).levelSub (fibreSpace jR4 A δ h0 hmono) n)
  have h := (ncBlock_hasFDerivAt_FL G δ h0 hmono n y.1).comp y
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.hasFDerivAt
  refine h.congr_fderiv ?_
  ext z : 1
  rfl

theorem ncFull_fderiv_Fn (n : ℕ) :
    fderiv ℝ (ncBlock_Fn G δ h0 hmono n) = ncBlock_DLn G δ h0 hmono n :=
  funext fun y => (ncFull_hasFDerivAt_Fn G δ h0 hmono n y).fderiv

/-- **On every level the derivative is continuous in the operator norm.** -/
theorem ncFull_continuous_DLn (n : ℕ) : Continuous (ncBlock_DLn G δ h0 hmono n) := by
  rw [← ncFull_fderiv_Fn]
  exact (ncFull_contDiff_Fn G δ h0 hmono n).continuous_fderiv (by simp)

end Section

end GWMemoir
