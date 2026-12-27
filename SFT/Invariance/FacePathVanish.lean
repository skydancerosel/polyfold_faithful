import SFT.Invariance.FacePathSection
import SFT.Invariance.FacePathGerm

/-!
# The section `S_0` vanishes on the trivial cylinders along the germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* **`FaceSetup.PathSections.eventually_vanishes_at`**: near the point `γ(q) = g(u₀)` of the path the form of the section `S_q` over `g(u)` is `0` on the trivial cylinders.
* **`FaceSetup.PathSections.eventually_vanishes`**: the case `q = 0`, near the centre.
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

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} {G : F.GermDom U} {γ : F.X.OpenPath U} {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}

variable (G Λ) in
/-- A vector over `g(u)` whose form is `0` at the trivial cylinders, before gluing, vanishes on the trivial cylinders. -/
theorem vanishes_of_evF {u : F.X.Var 0} (hu : u ∈ U) (w : a.S.A.P ⁻¹' {(F.germ G Λ).pt u}) (h : ∀ y ∉ (endSystem δ F.X.hB).pts, F.B.IsTrivialCyl y → evF 0 y (F.T.chart w.1).2 = 0) : VanishesOnCyl (Forms.up _ (F.T.form _ w)) := by
  have key : ∀ q : F.X.O, (∀ m, q.1.1.1 m = 0) → SameAreas (F.D.𝓕.agrees_parO q.1) H F.B.u (F.X.glued q.1 q.2).data.u →
      ∀ ξ : F.X.Fm.levelSub (F.K.model.fib q) 0, (∀ y ∉ (endSystem δ F.X.hB).pts, F.B.IsTrivialCyl y → evF 0 y ξ.1 = 0) → ∀ z, (F.X.glued q.1 q.2).data.IsTrivialCyl z → (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0 := fun q hr ha ξ h z hz => by
    obtain ⟨y, hy, rfl⟩ := F.X.exists_pr q.1 z
    have ht : F.B.IsTrivialCyl y := trivial_of_pr q.2 ha hy hz
    by_cases hyp : y ∈ (endSystem δ F.X.hB).pts
    · exact (F.K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).2.1.zero _ ((pr_mem_pts_cyl F.K.toFormData q.2 hr ht).2 hyp)
    · exact F.K.toFormData.fibre_eq_zero q.2 hr ht ξ (h y hyp ht)
  exact F.t.vanishes_of (P := fun ξ => ∀ y ∉ (endSystem δ F.X.hB).pts, F.B.IsTrivialCyl y → evF 0 y ξ = 0) (key _ (pt_r G Λ hu) (areas_germ G Λ hu)) (pt_mem G Λ hu) w h

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

namespace PathSections

variable (s : PathSections G γ Λ)
include s

/-- **Near `γ(q)` the section `S_q` vanishes on the trivial cylinders**, along the germ. -/
theorem eventually_vanishes_at (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (h0 : F.CylHol) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) {u₀ : F.X.Var 0} (e : γ.u (q 0) = u₀) :
    ∀ᶠ u in 𝓝 u₀, ∀ w : a.S.A.P ⁻¹' {(F.germ G Λ).pt u}, w.1 = Polyfold.pullbackSlice s.S q ((F.germ G Λ).pt u) → VanishesOnCyl (Forms.up _ (F.T.form _ w)) := by
  subst e
  filter_upwards [s.eventually_principal hq] with u h1 w hw
  refine vanishes_of_evF G Λ h1.1 w fun y hy ht => ?_
  have h2 : ((F.T.chart w.1).2 : F.X.Fm 0) = -(F.T.proj F.isCxProj (F.X.var u) (F.T.chart.principal a.F (F.X.var (γ.u (q 0))))) := (congrArg (fun v => (F.T.chart v).2) hw).trans h1.2
  have h3 : (F.T.chart.principal a.F (F.X.var (γ.u (q 0))) : F.X.Fm 0) = F.K.s (F.X.var (γ.u (q 0))) := F.T.principal_chart ha hF (G.var_mem (γ.u_mem (q 0))) (G.mem _ (γ.u_mem (q 0)) _)
  have h4 : evF 0 y (F.T.chart.principal a.F (F.X.var (γ.u (q 0))) : F.X.Fm 0) = 0 := (congrArg (evF 0 y) h3).trans (evF_path G γ h0 (q 0) ht)
  have h5 := (F.T.i.D.toFormData.withPr F.K.Pr F.isCxProj).evF_gam_eq_zero (G.var_mem h1.1) (F.X.var_r u) hy ht h4
  exact (congrArg (evF 0 y) h2).trans ((map_neg _ _).trans (neg_eq_zero.2 h5))

/-- **Near the centre the section `S_0` vanishes on the trivial cylinders**, along the germ. -/
theorem eventually_vanishes (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (h0 : F.CylHol) :
    ∀ᶠ u in 𝓝 (0 : F.X.Var 0), ∀ w : a.S.A.P ⁻¹' {(F.germ G Λ).pt u}, w.1 = Polyfold.pullbackSlice s.S 0 ((F.germ G Λ).pt u) → VanishesOnCyl (Forms.up _ (F.T.form _ w)) :=
  s.eventually_vanishes_at ha hF h0 (q := 0) ⟨le_refl _, fun _ => zero_le_one⟩ (γ.u_zero (le_refl (0 : ℝ)))

end PathSections

end FaceSetup

end SFT
