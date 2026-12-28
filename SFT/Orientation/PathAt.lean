import SFT.Orientation.PathFloors
import SFT.Orientation.PathPoint
import SFT.Orientation.PathSmall
import SFT.Orientation.PathFactor
import SFT.Orientation.RotatedOperator

/-!
# The sections and forms of the floor at a point near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`p` is a point near the centre, `κ = ρ_{-turn p}^* j(v_p)`, `T` is the linearized operator of the map of the centre for the structure `κ`, on the sections and forms for the structure `j` (`Shifted.op`), with the orientation given by the orbits. `R s = N(u₀, u₀ ρ) s ∘ ρ` and `R'` are the rotations of the sections and forms, `N`, `M`
the multiplications of `CentreSetup.exists_mulSecs` and `exists_mulForms`.

* `exists_near_model`: change of a gluing map by an operator which is equal up to a compact operator.
* `shiftDiff_shiftJ`: the derivative in the rotation of the forms.
* **`CentreSetup.exists_sections`**: there is an isomorphism `D` from the sections along the centre to the sections along the map at `p`, with the values `D F(arg_p(y)) s(y)`, such that `D N R` and `Γ_p M R'` carry `T` to the linearized operator at `p` up to a compact operator, and the orientation of `T` to `mapOr` at `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

namespace Orientation

section Model

variable {E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]

/-- **Change of the model**: `T'` is equal to `U` up to a compact operator, `T₁` is `T'` in other coordinates `I`, `I'`. A gluing map from `U` to `T₃` gives one from `T₁` to `T₃`, with the same values on the orientations. -/
theorem exists_near_model {T' U : FredholmOp E₂ F₂} (c : Cpt T' U) (I : E₁ ≃L[ℝ] E₂) (I' : F₁ ≃L[ℝ] F₂) {T₃ : FredholmOp E₃ F₃} {A : E₂ ≃L[ℝ] E₃} {G : F₂ ≃L[ℝ] F₃} (hN : Orientation.Near A G U T₃) {P : E₁ ≃L[ℝ] E₃} {G' : F₁ ≃L[ℝ] F₃}
    (hP : ∀ v, P v = A (I v)) (hG : ∀ w, G' w = G (I' w)) (r : Or U) :
    ∃ hm : Orientation.Near P G' (conjOp I.symm I'.symm T') T₃, Orientation.glue hm (conjOr I.symm I'.symm (conjOp_spec _ _ _) (tr c.symm r)) = Orientation.glue hN r := by
  have n₁ : Orientation.Near (ContinuousLinearEquiv.refl ℝ E₂) (ContinuousLinearEquiv.refl ℝ F₂) U T' := near_refl c.symm
  have n₂ : Orientation.Near I.symm I'.symm T' (conjOp I.symm I'.symm T') := near_of_eq (conjOp_spec _ _ _)
  have n₁₂ := n₁.trans n₂
  have hm : Orientation.Near P G' (conjOp I.symm I'.symm T') T₃ := near_values (n₁₂.symm.trans hN) (fun v => (hP v).symm) fun w => (hG w).symm
  refine ⟨hm, ?_⟩
  have e₁ : conjOr I.symm I'.symm (conjOp_spec _ _ _) (tr c.symm r) = Orientation.glue n₁₂ r := by
    rw [← glue_glue n₁ n₂ n₁₂, tr_eq_glue c.symm n₁, glue_eq_conjOr n₂ (conjOp_spec _ _ _)]
  rw [e₁, glue_glue n₁₂ hm (n₁₂.trans hm)]
  refine glue_congr _ hN (fun v => ?_) (fun w => ?_) r
  · change P (I.symm v) = A v
    rw [hP, I.apply_symm_apply]
  · change G' (I'.symm w) = G w
    rw [hG, I'.apply_symm_apply]

end Model

section Shift

variable {X : NodedSurface} {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {B' : (W.withJ κ).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : (X.withJ κ).S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ}
  {E₃ F₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]

/-- **The operator for `κ` on the sections and forms for `j`** as a model. -/
theorem exists_near_op (s : Shifted κ N B B' A A') (hB : B.IsMatched) (hB' : B'.IsMatched) (hℓ : 2 ≤ ℓ) {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
    {U : FredholmOp ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ((B'.sp ℓ hℓ) m)} (c : Cpt (crF m hB' hℓ hA' hE') U) {T₃ : FredholmOp E₃ F₃} {P₀ : (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] E₃} {G : (B'.sp ℓ hℓ) m ≃L[ℝ] F₃}
    (hN : Orientation.Near P₀ G U T₃) {P : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] E₃} {G' : (B.sp ℓ hℓ) m ≃L[ℝ] F₃} (hP : ∀ v, P v = P₀ (s.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m v)) (hG : ∀ w, G' w = G (s.formI hℓ m w)) (r : Or U) :
    ∃ hm : Orientation.Near P G' (s.op hB hB' hℓ hA' hE') T₃, Orientation.glue hm (conjOr (s.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m).symm (s.formI hℓ m).symm (conjOp_spec _ _ _) (tr c.symm r)) = Orientation.glue hN r :=
  exists_near_model c (s.secI hB hB' (hℓ.trans (Nat.le_succ ℓ)) m) (s.formI hℓ m) hN hP hG r

end Shift

section Diff

variable {X : NodedSurface} {W : EndSystem X} (T : TwistDisks W) [Fintype W.Γ]

/-- **The derivative in the rotation of the forms.** For `κ = ρ^* j_t` the maps `D_t` of the rotation of the forms and `χ_t = ½ (1 - j j_t)` satisfy `D_t χ_t = χ_κ Dρ`. -/
theorem shiftDiff_shiftJ (ϑ : ℝ → W.Γ → ℝ) (j : ℝ → AlmostComplexStructure E2 X.S) {t : ℝ} {y : X.S} (hi : Injective (shiftJ X.j (j t) y)) (v : E2) :
    shiftDiff X (fun t => T.ρ (-ϑ t)) j t y (shiftJ X.j (j t) y v) = shiftJ X.j (T.rotJ (j t) (ϑ t)) (T.ρ (-ϑ t) y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ (-ϑ t)) y v : E2) := by
  have h1 : shiftInv X.j (j t) y (shiftJ X.j (j t) y v) = v := DFunLike.congr_fun (shiftInv_comp_shiftJ hi) v
  have h2 : (T.rotJ (j t) (ϑ t)).J (T.ρ (-ϑ t) y) (surfD (fun t => T.ρ (-ϑ t)) t y v) = surfD (fun t => T.ρ (-ϑ t)) t y ((j t).J y v) := by
    obtain ⟨L, k1, k2⟩ := T.intertwines_rotJ (j t) (ϑ t) (T.ρ (-ϑ t) y)
    have k3 : T.ρ (ϑ t) (T.ρ (-ϑ t) y) = y := by have := (T.ρD (ϑ t)).apply_symm_apply y; exact this
    have k4 : L ∘L surfD (fun t => T.ρ (-ϑ t)) t y = ContinuousLinearMap.id ℝ E2 := by
      have d1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ (-ϑ t)) y (surfD (fun t => T.ρ (-ϑ t)) t y) := ((T.contMDiff_ρ_right (-ϑ t)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have d2 := k1.comp y d1
      have d3 : T.ρ (ϑ t) ∘ T.ρ (-ϑ t) = id := funext fun z => by have := (T.ρD (ϑ t)).apply_symm_apply z; exact this
      rw [d3] at d2
      exact hasMFDerivAt_unique d2 (hasMFDerivAt_id y)
    have k5 : ∀ w : E2, L (surfD (fun t => T.ρ (-ϑ t)) t y w) = w := fun w => DFunLike.congr_fun k4 w
    have hL : Injective L := (LinearMap.injective_iff_surjective (f := (L : E2 →ₗ[ℝ] E2))).2 fun w => ⟨_, k5 w⟩
    refine hL ?_
    have k6 := k2 (surfD (fun t => T.ρ (-ϑ t)) t y v)
    rw [k5, k3] at k6
    exact k6.trans (k5 _).symm
  rw [shiftDiff_apply, h1, ← h2]
  rfl

end Diff

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The sections along the centre. -/
abbrev Sec₀ : Type := (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0

/-- The forms along the centre. -/
abbrev Frm₀ : Type := ((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0

/-- The values of the sections along the centre. -/
abbrev ev₀ (y : S.T.i.X.Srf.S) : S.Sec₀ →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ) := sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y

/-- **The factors of the isomorphisms at a point `p`**: the rotations `R`, `R'` and the multiplications `N`, `M`, given by their values. -/
structure IsFactors (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (uₚ : S.T.i.X.Srf.S → Q) (R N : S.Sec₀ ≃L[ℝ] S.Sec₀) (R' M : S.Frm₀ ≃L[ℝ] S.Frm₀) (De : S.T.i.X.Srf.S → E2 →L[ℝ] E2) : Prop where
  R : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.ev₀ y (R ζ) = cxNear S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (S.ev₀ (S.rotAt p y) ζ)
  N : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.ev₀ y (N ζ) = secCoef S.𝒜 S.C.S.F (S.arg p y, emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (S.ev₀ y ζ)
  R' : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (R' ζ) v = cxNear S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (evM S.𝒜 S.h (S.rotAt p y) ζ (De y v))
  M : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ∀ v, evM S.𝒜 S.h y (M ζ) v = cxMid S.𝒜 (emC S.T.i.X.L (uₚ y), emC S.T.i.X.L (S.T.i.X.B.u y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (evM S.𝒜 S.h y ζ v)
  De : ∀ y v, De y (chP S.T.i.X (S.pt p) y v) = shiftJ S.T.i.X.Srf.j (S.jAt p) (S.rotAt p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S.T.i.X.chartTwist.ρ (S.ang p)) y v : E2)

variable {S}

section Values

variable {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (hu : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, emC S.T.i.X.L (uAt hp y) = (coreW S.C p y).2) (hb : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.IsSmallAt p y)

theorem rotAt_notMem {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) : S.rotAt p y ∉ (endSystem δ S.T.i.X.hB).pts := fun h => hy ((TwistDisks.ρ_mem_pts S.T.i.X.chartTwist (S.ang p) y).1 h)

include hu hb in
theorem near_ptRot : IsNearMap S.𝒜 (S.T.i.X.ptEnds (S.pt p).2) (fun y => S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)) (uAt hp) := fun y hy => by
  have h := (hb y hy).ptRot
  rw [← hu y hy] at h; exact h

include hb in
theorem near_rot : IsNearMap S.𝒜 (endSystem δ S.T.i.X.hB) (fun y => S.T.i.X.B.u (S.rotAt p y)) S.T.i.X.B.u := fun y hy => (hb y hy).rot

include hu hb in
theorem near_pt : IsNearMap S.𝒜 (endSystem δ S.T.i.X.hB) S.T.i.X.B.u (uAt hp) := fun y hy => by
  have h := (hb y hy).pt
  rw [← hu y hy] at h; exact h

variable {d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l} {R N : S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : S.Frm₀ ≃L[ℝ] S.Frm₀} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : S.IsFactors p (uAt hp) R N R' M De)

include hu hb hf in
/-- The isomorphism `Γ_p M R'` of the forms, by its values. -/
theorem factors_forms (hpV : S.pt p ∈ S.Fc.𝒱) (hpF : ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η)
    {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ) {w : S.Frm₀} {η : ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0}
    (hη : ∀ y v, (mapBundle S.𝒜 d.h).ev (le_refl 2) 0 y η v = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y)))
      (evM S.𝒜 S.h (S.rotAt p y) w (shiftJ S.T.i.X.Srf.j (S.jAt p) (S.rotAt p y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S.T.i.X.chartTwist.ρ (S.ang p)) y v : E2)))) :
    Γ (M (R' w)) = η := BunMap.ev_ext fun y hy v => by
  refine (fibre_factor hpV hpF d hΓ (fun y hy => rotAt_notMem hy) (near_rot hb) (near_pt hu hb) (R' := R') (M := M) hf.R' hf.M w hy v).trans ?_
  exact (congrArg (fun z => cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (evM S.𝒜 S.h (S.rotAt p y) w z)) (hf.De y v)).trans (hη y v).symm

include hu hb hf in
/-- The isomorphism of the sections, by its values. -/
theorem factors_sections (ξ : S.Sec₀) {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts) :
    addD S.C.S.F (S.arg p y) (S.ev₀ y (N (R ξ))) = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (S.ev₀ (S.rotAt p y) ξ) := by
  rw [hf.N (R ξ) y hy, hf.R ξ y hy]
  obtain ⟨ρ, hρ, hρ'⟩ := (hb y hy).ball
  exact addD_secCoef S.𝒜 S.C.S.F (c := S.C.S.χ y) (q₀ := S.T.i.X.B.u y) (q₁ := uAt hp y) (q₂ := S.T.i.X.B.u (S.rotAt p y)) (w := (S.arg p y).2.2) (hb y hy).full ((S.coreW_arg p y).symm.trans (hu y hy).symm) (hb y hy).rot (near_ptRot hu hb y hy) hρ hρ' (v := S.ev₀ (S.rotAt p y) ξ)
    ((sev_mem (isMatched_mapBundle S.𝒜 S.h) ξ).2 _ (rotAt_notMem hy))

include hu hb hf in
/-- The values of an isomorphism of the sections which is given on the sections `N (R ξ)`. -/
theorem sections_value {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : S.Sec₀ ≃L[ℝ] F} {f : F → ℝ × (Fin S.T.i.X.N → ℝ)} {y : S.T.i.X.Srf.S} (hy : y ∉ (endSystem δ S.T.i.X.hB).pts)
    (hD : ∀ ξ, f (D (N (R ξ))) = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y))) (S.ev₀ (S.rotAt p y) ξ)) (ζ : S.Sec₀) : f (D ζ) = addD S.C.S.F (S.arg p y) (S.ev₀ y ζ) := by
  obtain ⟨ξ, rfl⟩ := (R.trans N).surjective ζ
  exact (hD ξ).trans (factors_sections hu hb hf ξ hy).symm

end Values

set_option maxHeartbeats 1000000 in
/-- The isomorphism of the sections, for given isomorphisms `A`, `G` from the sections and forms for the structure `κ`. -/
theorem exists_sections_of {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (hu : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, emC S.T.i.X.L (uAt hp y) = (coreW S.C p y).2) (hb : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.IsSmallAt p y)
    (hpV : S.pt p ∈ S.Fc.𝒱) (hpF : ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ)
    {N' : Set S.T.i.X.Srf.S} (hNo : IsOpen N') (hW : (endSystem δ S.T.i.X.hB).pts ⊆ N') (hκ : ∀ y ∈ N', (S.jAt p).J y = S.T.i.X.Srf.j.J y) {h' : ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).IsSmoothCylMap J.Jtilde S.T.i.X.B.a S.T.i.X.B.u}
    (s : Shifted (S.jAt p) N' (mapBundle S.𝒜 S.h) (mapBundle S.𝒜 h') (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u) (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)))
    {hA' : (mapBundle S.𝒜 h').IsZeroOrder (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u))}
    {hE' : ∀ x ∈ ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle S.𝒜 h') (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) U}
    (hc : Cpt (crF 0 (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE') (floorSec S.𝒜 h' (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0))
    {R N : S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : S.Frm₀ ≃L[ℝ] S.Frm₀} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : S.IsFactors p (uAt hp) R N R' M De)
    {A : (sec (isMatched_mapBundle S.𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0} {G : ((mapBundle S.𝒜 h').sp 2 (le_refl 2)) 0 ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 (le_refl 2)) 0}
    (hN : Orientation.Near A G (floorSec S.𝒜 h' (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0) (floorSec S.𝒜 d.h d.𝒪.hasOrbitEnds (le_refl 2) 0))
    (v₁ : ∀ v y, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (A v) = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)))
      (sev (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (S.T.i.X.chartTwist.ρ (S.ang p) y) v))
    (v₂ : ∀ ξ y w, (mapBundle S.𝒜 d.h).ev (le_refl 2) 0 y (G ξ) w = cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.T.i.X.chartTwist.ρ (S.ang p) y)))
      ((mapBundle S.𝒜 h').ev (le_refl 2) 0 (S.T.i.X.chartTwist.ρ (S.ang p) y) ξ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (S.T.i.X.chartTwist.ρ (S.ang p)) y w : E2)))
    (r : Or (floorSec S.𝒜 h' (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0)) :
    ∃ (D : S.Sec₀ ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0)
      (hm : Orientation.Near ((R.trans N).trans D) ((R'.trans M).trans Γ) (s.op (m := 0) (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE') (floorSec S.𝒜 d.h d.𝒪.hasOrbitEnds (le_refl 2) 0)),
      Orientation.glue hm (conjOr (s.secI (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0).symm (s.formI (le_refl 2) 0).symm (conjOp_spec _ _ _)
        (tr hc.symm r)) = Orientation.glue hN r ∧
      ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (D ζ) = addD S.C.S.F (S.arg p y) (S.ev₀ y ζ) := by
  let I := s.secI (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0
  let I' := s.formI (le_refl 2) 0
  let D : S.Sec₀ ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 := (R.trans N).symm.trans (I.trans A)
  have hP : ∀ v, ((R.trans N).trans D) v = A (I v) := fun v => congrArg (fun z => A (I z)) ((R.trans N).symm_apply_apply v)
  have hG : ∀ w, ((R'.trans M).trans Γ) w = G (I' w) := fun w => factors_forms hu hb hf hpV hpF hΓ fun y v =>
    (v₂ (I' w) y v).trans (congrArg _ (s.formI_apply (le_refl 2) w (S.rotAt p y) _))
  obtain ⟨hm, e⟩ := exists_near_op s (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') (le_refl 2) hc hN hP hG r
  refine ⟨D, hm, e, fun ζ y hy => sections_value hu hb hf (f := sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y) hy (fun ξ => ?_) ζ⟩
  have e₁ := congrArg (fun z => sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y z) (hP ξ)
  have e₂ := v₁ (I ξ) y
  refine e₁.trans (e₂.trans ?_)
  exact congrArg (cxNear S.𝒜 (emC S.T.i.X.L (uAt hp y), emC S.T.i.X.L (S.T.i.X.B.u (S.rotAt p y)))) (s.secI_apply (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) ξ (S.rotAt p y))

/-- **The isomorphism of the sections**, and the orientation of the operator at `p`. -/
theorem exists_sections {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (hu : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, emC S.T.i.X.L (uAt hp y) = (coreW S.C p y).2) (hb : ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, S.IsSmallAt p y)
    (hpV : S.pt p ∈ S.Fc.𝒱) (hpF : ∀ η : ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0, S.Fc.B (S.pt p) η ∈ S.T.i.D.model.fib ⟨S.pt p, hp⟩ ∧ S.Fc.A (S.pt p) (S.Fc.B (S.pt p) η) = η)
    (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} (hΓ : IsFibrePt d Γ)
    {N' : Set S.T.i.X.Srf.S} (hNo : IsOpen N') (hW : (endSystem δ S.T.i.X.hB).pts ⊆ N') (hκ : ∀ y ∈ N', (S.jAt p).J y = S.T.i.X.Srf.j.J y) {h' : ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).IsSmoothCylMap J.Jtilde S.T.i.X.B.a S.T.i.X.B.u}
    (s : Shifted (S.jAt p) N' (mapBundle S.𝒜 S.h) (mapBundle S.𝒜 h') (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u) (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)))
    {hA' : (mapBundle S.𝒜 h').IsZeroOrder (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u))}
    {hE' : ∀ x ∈ ((endSystem δ S.T.i.X.hB).withJ (S.jAt p)).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle S.𝒜 h') (Shifted.pullTerm S.T.i.X.Srf (S.jAt p) (mapTerm S.𝒜 S.T.i.X.B.a S.T.i.X.B.u)) U}
    (hc : Cpt (crF 0 (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE') (floorSec S.𝒜 h' (S.𝒪.withJ hNo hW hκ).hasOrbitEnds (le_refl 2) 0))
    {R N : S.Sec₀ ≃L[ℝ] S.Sec₀} {R' M : S.Frm₀ ≃L[ℝ] S.Frm₀} {De : S.T.i.X.Srf.S → E2 →L[ℝ] E2} (hf : S.IsFactors p (uAt hp) R N R' M De) :
    ∃ (D : S.Sec₀ ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0)
      (hm : Orientation.Near ((R.trans N).trans D) ((R'.trans M).trans Γ) (s.op (m := 0) (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') (le_refl 2) hA' hE') (floorSec S.𝒜 d.h d.𝒪.hasOrbitEnds (le_refl 2) 0)),
      Orientation.glue hm (conjOr (s.secI (isMatched_mapBundle S.𝒜 S.h) (isMatched_mapBundle S.𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0).symm (s.formI (le_refl 2) 0).symm (conjOp_spec _ _ _)
        (tr hc.symm (mapOr (W := (endSystem δ S.T.i.X.hB).withJ (S.jAt p)) S.𝒜 h' (le_refl 2) (S.uses.withJ hNo hW hκ) (l := S.l) S.nodup S.all))) =
          mapOr (W := S.T.i.X.ptEnds (S.pt p).2) S.𝒜 d.h (le_refl 2) d.uses (l := S.l) S.nodup S.all ∧
      ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (D ζ) = addD S.C.S.F (S.arg p y) (S.ev₀ y ζ) := by
  have h₁ := S.exists_mapOr_pt d h' hNo hW hκ (near_ptRot hu hb)
  have h₂ := h₁.choose_spec
  have h₃ := h₂.choose_spec
  have h₄ := h₃.choose_spec
  have h₅ := exists_sections_of hu hb hpV hpF d hΓ hNo hW hκ s hc hf h₃.choose h₄.1 h₄.2.1 (mapOr (W := (endSystem δ S.T.i.X.hB).withJ (S.jAt p)) S.𝒜 h' (le_refl 2) (S.uses.withJ hNo hW hκ) (l := S.l) S.nodup S.all)
  exact ⟨h₅.choose, h₅.choose_spec.choose, h₅.choose_spec.choose_spec.1.trans h₄.2.2, h₅.choose_spec.choose_spec.2⟩

end CentreSetup

end SFT
