import SFT.Invariance.FacePathSection
import SFT.Invariance.FormsExtend

/-!
# Forms with given restrictions to the parts and given values on the trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* **`FaceSetup.exists_form`**: along the germ of a system of charts, for forms `ξ_b` over the parts `g_b(u)` and a form `ω` over `g(u)` there is a form `η` over `g(u)` with the restrictions `ξ_b` and with the values `Λ_z ω` on the trivial cylinders. It is `Γ(ω + Σ_b ext_b(ξ_b - n_b ω))`, with the extensions by `0` and the projection `Γ` onto the fibre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)}

/-- The extension by `0` of the forms over the part `b`. -/
abbrev extb (F : FaceSetup a x 𝒥) (b : 𝒥) : ScOperator (F.Xb b).Fm F.X.Fm := (F.𝔮 b).hR.extForm (F.𝔓.hC b) F.hB F.N

theorem resb_extb (b : 𝒥) (ξ : (F.Xb b).Fm 0) : F.resb b 0 (F.extb b 0 ξ) = ξ := (F.𝔮 b).hR.resF_extForm (F.𝔓.hC b) F.hB 0 ξ

theorem resb_extb_of_ne [Finite 𝒥] {b b' : 𝒥} (h : b' ≠ b) (ξ : (F.Xb b).Fm 0) : F.resb b' 0 (F.extb b 0 ξ) = 0 :=
  (F.𝔮 b).hR.resF_extForm_of_disjoint (F.𝔓.hC b) F.hB (F.𝔮 b').hR (F.𝔓.hC b') (F.𝔓.disjoint_range h) 0 ξ

/-- The extension is `0` on the trivial cylinders. -/
theorem evF_extb (b : 𝒥) (ξ : (F.Xb b).Fm 0) {y : (NodedSurface.sigma F.Y).S} (hy : F.B.IsTrivialCyl y) : evF 0 y (F.extb b 0 ξ) = 0 :=
  (F.𝔮 b).hR.ev_extForm_off (F.𝔓.hC b) F.hB 0 ξ fun ⟨_, h⟩ => (F.𝔮 b).not_cyl _ (h ▸ hy)

/-- **A form with given restrictions to the parts and given values on the trivial cylinders.** -/
theorem exists_form [Finite 𝒥] (G : F.GermDom U) {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (hΛ : F.VanishCond Λ) {u : F.X.Var 0} (hu : u ∈ U)
    (ξ : ∀ b, (F.Xb b).Fm 0) (hξ : ∀ b, ξ b ∈ (F.K' b).model.fib ⟨F.gb b u, G.gb_mem hu b⟩) (w : F.X.Fm 0) (hw : w ∈ F.K.model.fib ⟨F.X.var u, G.var_mem hu⟩) :
    ∃ η ∈ F.K.model.fib ⟨F.X.var u, G.var_mem hu⟩, (∀ b, F.resb b 0 η = ξ b) ∧ ∀ z, Λ z η = Λ z w := by
  classical
  have := Fintype.ofFinite 𝒥
  let ζ : F.X.Fm 0 := ∑ b, F.extb b 0 (ξ b - F.resb b 0 w)
  have h1 : ∀ b, F.resb b 0 ζ = ξ b - F.resb b 0 w := fun b => by
    refine (map_sum (F.resb b 0) _ _).trans ((Finset.sum_eq_single b (fun b' _ h => resb_extb_of_ne h.symm _) fun h => absurd (Finset.mem_univ b) h).trans (resb_extb b _))
  have h2 : ∀ y, F.B.IsTrivialCyl y → evF 0 y ζ = 0 := fun y hy => (map_sum (evF 0 y) _ _).trans (Finset.sum_eq_zero fun b _ => evF_extb b _ hy)
  refine ⟨F.T.proj F.isCxProj (F.X.var u) (w + ζ), F.T.proj_mem_fib F.isCxProj (G.var_mem hu) _, fun b => ?_, fun z => ?_⟩
  · have h3 : F.resb b 0 (w + ζ) = ξ b := by rw [map_add, h1 b, add_sub_cancel]
    exact (resb_proj G b hu _).trans ((congrArg _ h3).trans ((F.Tb b).proj_of_mem (F.isCxProj_b b) (G.gb_mem hu b) (hξ b)))
  · rw [map_add, map_add, val_proj G hΛ hu (fun y _ hy => h2 y hy) z, add_zero, F.T.proj_of_mem F.isCxProj (G.var_mem hu) hw]

end FaceSetup

end SFT
