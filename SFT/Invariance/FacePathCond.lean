import SFT.Invariance.FacePathGerm
import SFT.Invariance.FaceGood

/-!
# The parts of the tangent vectors along a path in a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 1.1.13 and Section 6.6.

In a system of compatible charts the part `b` of a point `w` of the chart is `ψ_b(w)`, the restriction to the part, retracted into its chart (`FaceSetup.psi`). So the derivative of the variations of the part at a point `γ(q)` of the path is `Dψ_b(γ(q)) ∘ Dg`, and `Dψ_b(γ(q)) v` depends continuously on `q` for each vector `v`.

* **`FaceSetup.deriv_gb_eq`**: `Dg_b w = Dψ_b(γ(q)) (Dg w)`, for the variations at `γ(q)`.
* **`FaceSetup.continuous_dpsi`**: the strong continuity.
* `FaceSetup.condAt`: the conditions `(π_u ∘ Dψ_u, π_v ∘ Dψ_v, -r)` at `γ(q)`; `continuous_condAt`.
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

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} (F : FaceSetup a x 𝒥)

/-- **The part `b` of a point of the chart**, in the chart at the part. -/
def psi (b : 𝒥) (w : F.X.Sp 0) : (F.Xb b).Sp 0 := (F.Xb b).retr ((F.𝔮 b).res w)

/-- Its domain. -/
def psiDom (b : 𝒥) : Set (F.X.Sp 0) := (F.𝔮 b).res ⁻¹' (F.Xb b).retr.U

theorem isOpen_psiDom (b : 𝒥) : IsOpen (F.psiDom b) := ((F.𝔮 b).isOpen_retr_U (F.S' b)).preimage (continuousOn_univ.1 (F.𝔮 b).isScSmooth_res.isSc1.isSc0.continuousOn_base)

theorem isScSmooth_psi (b : 𝒥) : IsScSmooth (E := F.X.Sp) (F := (F.Xb b).Sp) (F.psiDom b) (F.psi b) :=
  IsScSmooth.comp (relOpen_univ' (F.isOpen_psiDom b)).isScDomain (F.Xb b).retr.isScDomain (F.Xb b).retr.isScSmooth ((F.𝔮 b).isScSmooth_res.of_subset (relOpen_univ' (F.isOpen_psiDom b)).isScDomain (subset_univ _)) fun _ h => h

theorem gb_eq (b : 𝒥) (u : F.X.Var 0) : F.gb b u = F.psi b (F.X.var u) := rfl

variable {F} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U)

include G in
theorem var_mem_psiDom (b : 𝒥) {u : F.X.Var 0} (hu : u ∈ U) : F.X.var u ∈ F.psiDom b := (G.varb b hu).2

/-- The path in the chart. -/
def chPath (_ : F.GermDom U) (γ : F.X.OpenPath U) (q : Fin 1 → ℝ) : F.X.Sp 0 := F.X.var (γ.u (q 0))

theorem isScSmooth_chPath : IsScSmooth (E := rnSc 1) (F := F.X.Sp) univ (chPath G γ) :=
  IsScSmooth.comp (isScDomain_univ _) (relOpen_univ' G.isOpen).isScDomain G.smooth_g (γ.isScSmooth_u F.smooth_v₀) fun q _ => γ.u_mem (q 0)

/-- The path in the chart, on the level `1`. -/
def liftPath (q : Fin 1 → ℝ) : F.X.Sp 1 := levelMap (E := rnSc 1) (F := F.X.Sp) (chPath G γ) 1 q

theorem toBase_liftPath (q : Fin 1 → ℝ) : F.X.Sp.toBase 1 (liftPath G γ q) = F.X.var (γ.u (q 0)) := (isScSmooth_chPath G γ).isSc1.isSc0.toBase_levelMap (m := 1) (x := q) (mem_univ _)

theorem continuous_liftPath : Continuous (liftPath G γ) := continuousOn_univ.1 (((isScSmooth_chPath G γ).isSc1.isSc0.continuousOn 1).mono fun _ _ => mem_univ _)

/-- **`Dψ_b(γ(q))`.** -/
def dpsi (b : 𝒥) (q : Fin 1 → ℝ) : F.X.Sp 0 →L[ℝ] (F.Xb b).Sp 0 := scDeriv (E := F.X.Sp) (F := (F.Xb b).Sp) (F.psiDom b) (F.psi b) (liftPath G γ q)

theorem liftPath_mem (b : 𝒥) (q : Fin 1 → ℝ) : liftPath G γ q ∈ F.X.Sp.lvlSet (F.psiDom b) 1 := by
  rw [ScBanach.mem_lvlSet, toBase_liftPath]; exact var_mem_psiDom G b (γ.u_mem _)

/-- **`Dψ_b(γ(q)) v` is continuous in `q`.** -/
theorem continuous_dpsi (b : 𝒥) (v : F.X.Sp 0) : Continuous fun q => dpsi G γ b q v :=
  continuousOn_univ.1 ((continuousOn_scDeriv_apply (F.isScSmooth_psi b).isSc1 v).comp (continuous_liftPath G γ).continuousOn fun q _ => liftPath_mem G γ b q)

/-- **The derivative of the variations of the part `b` at `γ(q)`** is `Dψ_b(γ(q)) ∘ Dg`. -/
theorem deriv_gb_eq (b : 𝒥) (q : Fin 1 → ℝ) (w : F.X.Var 0) : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) {u | γ.u (q 0) + u ∈ U} (fun u => F.gb b (γ.u (q 0) + u)) 0 w = dpsi G γ b q (scDeriv (E := F.X.Var) (F := F.X.Sp) {u | γ.u (q 0) + u ∈ U} (fun u => F.X.var (γ.u (q 0) + u)) 0 w) := by
  let U' : Set (F.X.Var 0) := {u | γ.u (q 0) + u ∈ U}
  have hU' : IsOpen U' := G.isOpen.preimage (continuous_const.add continuous_id)
  have hg : IsScSmooth (E := F.X.Var) (F := F.X.Sp) U' (fun u => F.X.var (γ.u (q 0) + u)) := IsScSmooth.comp (E := F.X.Var) (F := F.X.Var) (G := F.X.Sp) (V := U) (g := F.X.var) (f := fun u => γ.u (q 0) + u) (relOpen_univ' hU').isScDomain (relOpen_univ' G.isOpen).isScDomain G.smooth_g (isScSmooth_const_add hU' (γ.u_smooth F.smooth_v₀ _)) fun _ h => h
  have e0 : F.X.Var.toBase 1 0 = 0 := map_zero _
  have hz : (0 : F.X.Var 0) ∈ U' := (congrArg (· ∈ U) (add_zero (γ.u (q 0)))).mpr (γ.u_mem _)
  have h0 : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U' 1 := by rw [ScBanach.mem_lvlSet, e0]; exact hz
  have h1 := scDeriv_comp_apply' (F := F.X.Var) (V := F.X.Sp) (G := (F.Xb b).Sp) (relOpen_univ' hU') (relOpen_univ' (F.isOpen_psiDom b)) hg.isSc1 (F.isScSmooth_psi b).isSc1 (fun u hu => var_mem_psiDom G b hu) h0 w
  have h2 : levelMap (E := F.X.Var) (F := F.X.Sp) (fun u => F.X.var (γ.u (q 0) + u)) 1 (0 : F.X.Var 1) = liftPath G γ q :=
    levelMap_eq_of_toBase_eq ((toBase_liftPath G γ q).trans ((congrArg F.X.var (add_zero (γ.u (q 0)))).symm.trans (congrArg (fun u => F.X.var (γ.u (q 0) + u)) e0.symm)))
  rw [h2] at h1
  exact h1.symm

/-! ## The conditions along the path -/

variable {Ku Kv : Type*} [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv]

/-- **The conditions `(π_u ∘ Dψ_u, π_v ∘ Dψ_v, -r)`** at the point `γ(q)`. -/
def condAt (bu bv : 𝒥) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) (q : Fin 1 → ℝ) : F.X.Sp 0 →L[ℝ] (Ku × Kv) × ℝ := ((πu ∘L dpsi G γ bu q).prod (πv ∘L dpsi G γ bv q)).prod F.outL

theorem condAt_apply (bu bv : 𝒥) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) (q : Fin 1 → ℝ) (v : F.X.Sp 0) : condAt G γ bu bv πu πv q v = ((πu (dpsi G γ bu q v), πv (dpsi G γ bv q v)), F.outL v) := rfl

theorem continuous_condAt (bu bv : 𝒥) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) (v : F.X.Sp 0) : Continuous fun q => condAt G γ bu bv πu πv q v :=
  ((πu.continuous.comp (continuous_dpsi G γ bu v)).prodMk (πv.continuous.comp (continuous_dpsi G γ bv v))).prodMk continuous_const

end FaceSetup

end SFT
