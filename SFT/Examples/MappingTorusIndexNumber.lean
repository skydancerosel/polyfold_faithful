import SFT.Examples.MappingTorusIndex
import SFT.Examples.MappingTorusRegular
import SFT.SectionIndex.ContactFrame

/-!
# The index formula in the mapping torus of a hyperbolic matrix

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7, Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `Q` be the mapping torus of a hyperbolic matrix `A ∈ SL(2, ℤ)` with the stable Hamiltonian structure `(dt, dx ∧ dy)`. The eigenvectors `e^{μt} e_U`, `e^{-μt} e_S` are a global frame of `ξ = ker dt`; relative to it all periodic orbits have the index `0`
and all first Chern numbers are `0`.

* `QuotientMfd.contMDiff_of_comp_proj`: a map of a quotient manifold is smooth, if its lift is.
* `EigenBasis.isContactFrame`: the global frame.
* **`EigenBasis.hasIndexNumber`**: the number of the index formula is `-(E - #Γ₊ - #Γ₋) + 2 r`, for every building, with several floors, nodes and components of arbitrary genus; so for a connected domain of genus `g` with `s` punctures and without marked points it is `2 g - 2 + s`.
* **`EigenBasis.isInGeneralPositionAt_threePunctures`**: a holomorphic sphere with one floor, three punctures and area different from `0` has the number `1` and is in general position for `∂̄_J̃` without a perturbation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open MulAction QuotientMfd E3 NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle
open SFT.Fredholm (Ambient tanMap)

local notation "S¹" => AddCircle (1 : ℝ)

/-- **A map of a quotient manifold is smooth, if its lift is.** -/
theorem QuotientMfd.contMDiff_of_comp_proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Γ : Type*} [Group Γ] [MulAction Γ E] [ProperlyDiscontinuousSMul Γ E] [ContinuousConstSMul Γ E] [IsCancelSMul Γ E]
    [IsSmoothAction Γ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Quot Γ E → V} (hF : ContDiff ℝ ∞ fun z => F (proj Γ z)) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ F := fun q => by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E q) q := contMDiffAt_extChartAt
  refine (hF.contMDiff.contMDiffAt.comp q h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E q).open_source.mem_nhds (mem_chart_source E q)] with p hp
  exact (congrArg F (proj_chart hp)).symm

variable {A : SL(2, ℤ)} (e : EigenBasis A)

namespace EigenBasis

/-- **The eigenvectors are a global frame of `ξ`.** -/
theorem isContactFrame {ι : Type} [Fintype ι] {Φ : MappingTorus A → ι → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ι → ℝ) ∞ Φ) : IsContactFrame (n := 2) e.mappingTorusJ Φ e.frame where
  mem q v := (mem_xi_mappingTorusSH A).2 (e.t_fr _ v)
  inj q := (injective_iff_map_eq_zero _).2 fun _ h => e.fr_injective _ h
  surj q η hη := by
    set r := t (lift q)
    have h1 := e.eq_of_t_eq_zero ((mem_xi_mappingTorusSH A).1 hη)
    refine ⟨WithLp.toLp 2 fun i => if i = i0 then Real.exp (-(e.μ * r)) * e.U η else Real.exp (e.μ * r) * e.S η, ?_⟩
    refine (e.fr_apply r _).trans (Eq.trans ?_ h1.symm)
    have h2 : Real.exp (e.μ * r) * Real.exp (-(e.μ * r)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : i1 ≠ i0 := by decide
    simp only [if_true, h3, if_false, ← mul_assoc, h2, mul_comm (Real.exp (-(e.μ * r))) (Real.exp (e.μ * r)), one_mul]
  cplx q v := e.JE_fr (lift q) v
  smooth := by
    refine contMDiff_of_comp_proj ?_
    have h1 : ContDiff ℝ ∞ fun z : E3 => Φ (proj (DeckGroup A) z) := (hΦ.comp MappingTorus.contMDiff_proj).contDiff
    have h2 : ContDiff ℝ ∞ fun z : E3 => t z := (coordL 1 none).contDiff
    have h5 := (h1.fderiv_right (m := ∞) (by simp)).clm_comp (e.contDiff_fr.comp h2)
    refine (congrArg (ContDiff ℝ ∞) (funext fun z => ContinuousLinearMap.ext fun v => ?_)).mpr h5
    obtain ⟨g, a1, a2⟩ := MappingTorus.exists_hasMFDerivAt_proj (A := A) z
    have h3 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ι → ℝ) (fun z : E3 => Φ (proj (DeckGroup A) z)) z ((tanMap E3 Φ (proj (DeckGroup A) z)).comp (mapL (A ^ g.k))) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, E3)) z ((hΦ _).mdifferentiableAt (by simp)).hasMFDerivAt a2
    have h4 := fderiv_eq_of_hasMFDerivAt h3
    change tanMap E3 Φ (proj (DeckGroup A) z) (e.fr (t (lift (proj (DeckGroup A) z))) v) = fderiv ℝ (fun z : E3 => Φ (proj (DeckGroup A) z)) z (e.fr (t z) v)
    rw [h4, a1]
    exact congrArg (tanMap E3 Φ (proj (DeckGroup A) z)) (e.map_fr g.k (t z) v).symm

variable {δ : WeightSequence e.mappingTorusJ} {α : Building (mappingTorusSH A) 3 (δ.δ 0).δ}

/-- **The number of the index formula in the mapping torus** is `-(E - #Γ₊ - #Γ₋) + 2 r`, for every building of all classes. -/
theorem hasIndexNumber [Nonempty α.dom.S] (hl : ∀ m, α.IsLevel δ m) :
    α.HasIndexNumber hl (-(α.dom.nodalEuler univ - α.data.pos.ncard - α.data.neg.ncard) + 2 * α.data.mark.ncard) := by
  have h := Building.hasIndexNumber_of_contactFrame (J := e.mappingTorusJ) (f := e.frame) (fun N Φ hΦ => e.isContactFrame hΦ) (fun P => by
    obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
    obtain ⟨φ, h1, h2⟩ := e.exists_isFrameCoord P.2 hγ
    exact ⟨γ, φ, hγ, h1, h2.frame, fun hP hF hn => h2.orbitIndex_eq_zero hP hF hn⟩) hl
  convert h using 1
  push_cast; ring

/-- **Spheres with three punctures have the number `1`.** -/
theorem hasIndexNumber_one (h3 : α.IsThreePointSphere) (hm : α.data.mark = ∅) (hl : ∀ m, α.IsLevel δ m) : α.HasIndexNumber hl 1 := by
  have := h3.conn.toNonempty
  have h := e.hasIndexNumber hl
  have h1 := h3.count
  rw [hm, ncard_empty, add_zero] at h1
  convert h using 1
  rw [h3.euler, hm, ncard_empty]
  push_cast; omega

variable [HasProperEmbedding E3 (MappingTorus A)] {R : CRRep δ}

/-- **Holomorphic spheres with three punctures and area different from `0` are in general position.** -/
theorem isInGeneralPositionAt_threePunctures (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h3 : α.IsThreePointSphere) (hm : α.data.mark = ∅) (htop : α.data.top = 0) (hl : ∀ m, α.IsLevel δ m) (hh : α.IsHolomorphic)
    {x₀ : α.dom.S} (harea : α.data.area x₀ ≠ 0) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) :
    IsInGeneralPositionAt R.F (zeroMultisection R.S.A) (R.S.A.X.PObj.levelVal 1 x) :=
  e.isInGeneralPositionAt hR h3 htop hl hh (e.hasIndexNumber_one h3 hm hl) (by
    have h1 := h3.count
    rw [hm, ncard_empty, add_zero] at h1
    rcases (by omega : α.data.neg.ncard ≠ 0 ∨ α.data.pos.ncard ≠ 0) with h | h
    · obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero h
      exact ⟨z, Or.inr (Or.inl hz)⟩
    · obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero h
      exact ⟨z, Or.inl (Or.inl hz)⟩) harea hx

end EigenBasis

end SFT
