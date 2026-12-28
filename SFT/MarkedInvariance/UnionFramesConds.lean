import SFT.MarkedInvariance.UnionFrameValues
import SFT.Invariance.UnionNearForms
import SFT.Invariance.UnionShift
import SFT.Orientation.UnionPairs

/-!
# Linear conditions along the variations of a building and of its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

The restriction of a tangent vector to a part depends on the object, since the charts are retracts. For linear maps `λ` on the space of the chart of the common part and `μ_1`, `μ_0` on those of the parts, the conditions at the object `g(u)` are `λ` and `μ_k` of the restrictions.

* `UnionSetup.frameCondb`, `UnionSetup.frameCond`: the conditions at a part and at the building.
* `UnionSetup.continuous_frameCondb`, `UnionSetup.continuous_frameCond`: they are continuous in `u` for each vector.
* **`UnionSetup.condsFit_shift`**, `UnionSetup.condsFit_centre`: they fit together at each object of the germ.
* `UnionSetup.exists_variation_shift`: every tangent vector at `g(u₀)` is the derivative of a variation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1}

namespace UnionSetup

variable {F : UnionSetup a x (Fin 3)} {σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar} {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-! ## 1. The restrictions in the charts -/

variable (F) in
/-- The domain of the restriction to the part `k`. -/
def resDom (k : Fin 3) : Set (F.X.Sp 0) := (F.𝔮 k).res ⁻¹' (F.Xb k).retr.U

theorem isOpen_resDom (k : Fin 3) : IsOpen (F.resDom k) := ((F.𝔮 k).isOpen_retr_U (F.S' k)).preimage (F.𝔮 k).continuous_res

theorem isScSmooth_rhob_resDom (k : Fin 3) : IsScSmooth (E := F.X.Sp) (F := (F.Xb k).Sp) (F.resDom k) (F.rhob k) := by
  have hVD := (relOpen_univ' (F.isOpen_resDom k)).isScDomain
  exact IsScSmooth.comp (F := (F.Xb k).Sp) (f := (F.𝔮 k).res) (g := (F.Xb k).retr) hVD (F.Xb k).retr.isScDomain (F.Xb k).retr.isScSmooth ((F.𝔮 k).isScSmooth_res.of_subset hVD (subset_univ _)) fun p hp => hp

variable (σ) in
/-- The variations whose restrictions to the parts extend to variations in `U`. -/
def restDom (_ : F.GermDom U) : Set (F.X.Var 0) := {u | u ∈ U ∧ ∀ k, F.sig σ k (F.gb k u) ∈ U}

theorem restDom_subset : restDom σ G ⊆ U := fun _ h => h.1

theorem isOpen_restDom : IsOpen (restDom σ G) := by
  have h1 : ∀ k, IsOpen (U ∩ F.gb k ⁻¹' domb G σ k) := fun k => (G.smooth_gb k).isSc1.isSc0.continuousOn_base.isOpen_inter_preimage G.isOpen (isOpen_domb G k)
  have h : restDom σ G = ⋂ k, (U ∩ F.gb k ⁻¹' domb G σ k) := Set.ext fun u => ⟨fun h => mem_iInter.2 fun k => ⟨h.1, h.2 k⟩, fun h => ⟨(mem_iInter.1 h 0).1, fun k => (mem_iInter.1 h k).2⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite h1

theorem zero_mem_restDom : (0 : F.X.Var 0) ∈ restDom σ G := by
  refine ⟨G.zero_mem, fun k => ?_⟩
  have h1 : F.gb k 0 = (F.Xb k).center := (F.𝔮 k).varb_zero F.S (F.S' k)
  have h2 : F.sig σ k (F.gb k 0) = 0 := by rw [h1, sig, sub_self, map_zero]
  exact (congrArg (· ∈ U) h2).mpr G.zero_mem

set_option maxHeartbeats 1600000 in
-- the types of the charts are large
theorem isScSmooth_gb_sig (k : Fin 3) : IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb 2).Sp) (domb G σ k) (F.gb 2 ∘ F.sig σ k) :=
  IsScSmooth.comp (F := F.X.Var) (f := F.sig σ k) (g := F.gb 2) (relOpen_univ' (isOpen_domb G k)).isScDomain (relOpen_univ' G.isOpen).isScDomain (G.smooth_gb 2) ((isScSmooth_sig k).of_subset (relOpen_univ' (isOpen_domb G k)).isScDomain (subset_univ _)) fun _ hy => hy

/-! ## 2. The conditions -/

variable {m q p r : ℕ}

variable (σ) in
/-- **The conditions at the part `k`** at the object `g(y)`: `λ` of the restriction to the common part, and `μ`. -/
def frameCondb (G : F.GermDom U) (l : (F.Xb 2).Sp 0 →L[ℝ] (Fin m → ℝ)) (k : Fin 3) (μ : (F.Xb k).Sp 0 →L[ℝ] (Fin r → ℝ)) (y : F.X.Var 1) : (F.Xb k).Sp 0 →L[ℝ] (Fin m → ℝ) × (Fin r → ℝ) :=
  (l.comp (scDeriv (E := (F.Xb k).Sp) (F := (F.Xb 2).Sp) (domb G σ k) (F.gb 2 ∘ F.sig σ k) (levelMap (E := F.X.Var) (F := (F.Xb k).Sp) (F.gb k) 1 y))).prod μ

/-- **The conditions at the building** at the object `g(y)`. -/
def frameCond (_ : F.GermDom U) (l : (F.Xb 2).Sp 0 →L[ℝ] (Fin m → ℝ)) (μ₁ : (F.Xb 1).Sp 0 →L[ℝ] (Fin q → ℝ)) (μ₀ : (F.Xb 0).Sp 0 →L[ℝ] (Fin p → ℝ)) (y : F.X.Var 1) : F.X.Sp 0 →L[ℝ] (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ) :=
  (l.comp (scDeriv (E := F.X.Sp) (F := (F.Xb 2).Sp) (F.resDom 2) (F.rhob 2) (levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 y))).prod
    ((μ₁.comp (scDeriv (E := F.X.Sp) (F := (F.Xb 1).Sp) (F.resDom 1) (F.rhob 1) (levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 y))).prod
      (μ₀.comp (scDeriv (E := F.X.Sp) (F := (F.Xb 0).Sp) (F.resDom 0) (F.rhob 0) (levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 y))))

section Cont

variable {T : Type} [TopologicalSpace T] {y : T → F.X.Var 1} (hy : Continuous y)

include G hy in
theorem continuous_scDeriv_rhob (h : ∀ t, F.X.Var.toBase 1 (y t) ∈ U) (k : Fin 3) (v : F.X.Sp 0) : Continuous fun t => scDeriv (E := F.X.Sp) (F := (F.Xb k).Sp) (F.resDom k) (F.rhob k) (levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 (y t)) v := by
  have h1 : Continuous fun t => levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 (y t) := continuousOn_univ.1 ((G.smooth_g.isSc1.isSc0.continuousOn 1).comp hy.continuousOn fun t _ => h t)
  refine continuousOn_univ.1 ((continuousOn_scDeriv_apply (isScSmooth_rhob_resDom k).isSc1 v).comp h1.continuousOn fun t _ => ?_)
  rw [ScBanach.mem_lvlSet, G.smooth_g.isSc1.isSc0.toBase_levelMap (m := 1) (x := y t) (h t)]
  exact (G.varb k (h t)).2

include hy in
theorem continuous_frameCond (h : ∀ t, F.X.Var.toBase 1 (y t) ∈ U) (l : (F.Xb 2).Sp 0 →L[ℝ] (Fin m → ℝ)) (μ₁ : (F.Xb 1).Sp 0 →L[ℝ] (Fin q → ℝ)) (μ₀ : (F.Xb 0).Sp 0 →L[ℝ] (Fin p → ℝ)) (v : F.X.Sp 0) : Continuous fun t => frameCond G l μ₁ μ₀ (y t) v :=
  (l.continuous.comp (continuous_scDeriv_rhob G hy h 2 v)).prodMk ((μ₁.continuous.comp (continuous_scDeriv_rhob G hy h 1 v)).prodMk (μ₀.continuous.comp (continuous_scDeriv_rhob G hy h 0 v)))

include hy in
theorem continuous_frameCondb (h : ∀ t, F.X.Var.toBase 1 (y t) ∈ restDom σ G) (l : (F.Xb 2).Sp 0 →L[ℝ] (Fin m → ℝ)) (k : Fin 3) (μ : (F.Xb k).Sp 0 →L[ℝ] (Fin r → ℝ)) (v : (F.Xb k).Sp 0) : Continuous fun t => frameCondb σ G l k μ (y t) v := by
  have h1 : Continuous fun t => levelMap (E := F.X.Var) (F := (F.Xb k).Sp) (F.gb k) 1 (y t) := continuousOn_univ.1 (((G.smooth_gb k).isSc1.isSc0.continuousOn 1).comp hy.continuousOn fun t _ => (h t).1)
  refine (l.continuous.comp (continuousOn_univ.1 ((continuousOn_scDeriv_apply (isScSmooth_gb_sig G k).isSc1 v).comp h1.continuousOn fun t _ => ?_))).prodMk continuous_const
  rw [ScBanach.mem_lvlSet, (G.smooth_gb k).isSc1.isSc0.toBase_levelMap (m := 1) (x := y t) (h t).1]
  exact (h t).2 k

end Cont

/-! ## 3. They fit together -/

section Fit

variable (hσ : ∀ k w, (F.𝔮 k).lam (σ k w) = w) (h2 : range (F.e 2) = range (F.e 0) ∩ range (F.e 1)) {Ω : Set (F.X.Var 0)} (hΩ : IsOpen Ω) (h0 : (0 : F.X.Var 0) ∈ Ω) {s : F.X.Var 0 → F.X.Var 0} (hs : IsScSmooth (E := F.X.Var) (F := F.X.Var) Ω s) (hm : MapsTo s Ω U) {y : F.X.Var 1} (hy : F.X.Var.toBase 1 y = s 0)

include G hΩ h0 hs hm hy in
/-- The derivative of the restriction maps the derivative of the building to the one of the part. -/
theorem scDeriv_rhob_eq (k : Fin 3) (w : F.X.Var 0) :
    scDeriv (E := F.X.Sp) (F := (F.Xb k).Sp) (F.resDom k) (F.rhob k) (levelMap (E := F.X.Var) (F := F.X.Sp) F.X.var 1 y) (scDeriv (E := F.X.Var) (F := F.X.Sp) Ω (fun u => F.X.var (s u)) 0 w) = scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) Ω (fun u => F.gb k (s u)) 0 w := by
  have hD := (relOpen_univ' hΩ).isScDomain
  have hU := (relOpen_univ' G.isOpen).isScDomain
  have e : F.X.Var.toBase 1 y ∈ U := hy.symm ▸ hm h0
  exact scDeriv_of_factor (F := (F.Xb k).Sp) hΩ Subset.rfl h0 (relOpen_univ' (F.isOpen_resDom k)) (isScSmooth_rhob_resDom k) (IsScSmooth.comp (g := F.X.var) hD hU G.smooth_g hs hm) (IsScSmooth.comp (g := F.gb k) hD hU (G.smooth_gb k) hs hm) (fun u hu => (G.varb k (hm hu)).2) (fun _ _ => rfl)
    ((G.smooth_g.isSc1.isSc0.toBase_levelMap (m := 1) (x := y) e).trans (congrArg F.X.var hy)) w

include hσ h2 hΩ h0 hs hm hy in
/-- The restriction to the common part, read at the part `k`. -/
theorem scDeriv_gb_sig_eq (hy' : F.X.Var.toBase 1 y ∈ restDom σ G) (k : Fin 3) (w : F.X.Var 0) :
    scDeriv (E := (F.Xb k).Sp) (F := (F.Xb 2).Sp) (domb G σ k) (F.gb 2 ∘ F.sig σ k) (levelMap (E := F.X.Var) (F := (F.Xb k).Sp) (F.gb k) 1 y) (scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) Ω (fun u => F.gb k (s u)) 0 w) = scDeriv (E := F.X.Var) (F := (F.Xb 2).Sp) Ω (fun u => F.gb 2 (s u)) 0 w := by
  have hD := (relOpen_univ' hΩ).isScDomain
  have hU := (relOpen_univ' G.isOpen).isScDomain
  have h' : IsOpen (Ω ∩ s ⁻¹' restDom σ G) := hs.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage hΩ (isOpen_restDom G)
  exact scDeriv_of_factor (E := (F.Xb k).Sp) (F := (F.Xb 2).Sp) h' inter_subset_left ⟨h0, (congrArg (· ∈ restDom σ G) hy).mp hy'⟩ (relOpen_univ' (isOpen_domb G k)) (isScSmooth_gb_sig G k) (IsScSmooth.comp (g := F.gb k) hD hU (G.smooth_gb k) hs hm) (IsScSmooth.comp (g := F.gb 2) hD hU (G.smooth_gb 2) hs hm) (fun u hu => hu.2.2 k) (fun u hu => gb_sig hσ h2 G k hu.2.1 (hu.2.2 k))
    (((G.smooth_gb k).isSc1.isSc0.toBase_levelMap (m := 1) (x := y) hy'.1).trans (congrArg (F.gb k) hy)) w

end Fit

variable (hσ : ∀ k w, (F.𝔮 k).lam (σ k w) = w) (h2 : range (F.e 2) = range (F.e 0) ∩ range (F.e 1)) (l : (F.Xb 2).Sp 0 →L[ℝ] (Fin m → ℝ)) (μ₁ : (F.Xb 1).Sp 0 →L[ℝ] (Fin q → ℝ)) (μ₀ : (F.Xb 0).Sp 0 →L[ℝ] (Fin p → ℝ))

include hσ h2 in
set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- **The conditions fit together at the object `x' = g(u₀)`.** -/
theorem condsFit_shift (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    {y : F.X.Var 1} (hy : F.X.Var.toBase 1 y = u₀) (hy' : u₀ ∈ restDom σ G) :
    CondsFit (partShift G hu hx hxb ha hF h₀).toVarGerm ((frameCond G l μ₁ μ₀ y : F.X.Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ)) ∘ₗ fiberCoord (partShift G hu hx hxb ha hF h₀).c.isChart (partShift G hu hx hxb ha hF h₀).mem) ((frameCondb σ G l 0 μ₀ y : (F.Xb 0).Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin p → ℝ)) ∘ₗ fiberCoord ((partShift G hu hx hxb ha hF h₀).cb 0).isChart ((partShift G hu hx hxb ha hF h₀).memb 0))
      ((frameCondb σ G l 1 μ₁ y : (F.Xb 1).Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ)) ∘ₗ fiberCoord ((partShift G hu hx hxb ha hF h₀).cb 1).isChart ((partShift G hu hx hxb ha hF h₀).memb 1)) ((l : (F.Xb 2).Sp 0 →ₗ[ℝ] (Fin m → ℝ)) ∘ₗ fiberCoord ((partShift G hu hx hxb ha hF h₀).cb 2).isChart ((partShift G hu hx hxb ha hF h₀).memb 2)) := by
  rintro α β ⟨w, e, eb⟩
  have hΩ : IsOpen {u : F.X.Var 0 | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hD := (relOpen_univ' hΩ).isScDomain
  have h0 : (0 : F.X.Var 0) ∈ {u : F.X.Var 0 | u₀ + u ∈ U} := (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have hs : IsScSmooth (E := F.X.Var) (F := F.X.Var) {u : F.X.Var 0 | u₀ + u ∈ U} (fun u => u₀ + u) := IsScSmooth.add hD (isScSmooth_const_of_mem_smooth hD h₀) (isScSmooth_id hD)
  have hz : F.X.Var.toBase 1 y = u₀ + 0 := hy.trans (add_zero u₀).symm
  have r := fun k => (congrArg _ e).trans ((scDeriv_rhob_eq G hΩ h0 hs (fun _ hu => hu) hz k w).trans (eb k).symm)
  have c := fun k => (congrArg _ (eb k)).trans ((scDeriv_gb_sig_eq G hσ h2 hΩ h0 hs (fun _ hu => hu) hz (hy.symm ▸ hy') k w).trans (eb 2).symm)
  exact ⟨congrArg l (c 0), congrArg l (c 1), Prod.ext (congrArg l (r 2)) (Prod.ext (congrArg μ₁ (r 1)) (congrArg μ₀ (r 0)))⟩

include hσ h2 in
set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- **The conditions fit together at the centre.** -/
theorem condsFit_centre : CondsFit (F.germ G) ((frameCond G l μ₁ μ₀ 0 : F.X.Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ) × (Fin p → ℝ)) ∘ₗ fiberCoord (F.germ G).c.isChart (F.germ G).mem) ((frameCondb σ G l 0 μ₀ 0 : (F.Xb 0).Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin p → ℝ)) ∘ₗ fiberCoord ((F.germ G).cb 0).isChart ((F.germ G).memb 0))
      ((frameCondb σ G l 1 μ₁ 0 : (F.Xb 1).Sp 0 →ₗ[ℝ] (Fin m → ℝ) × (Fin q → ℝ)) ∘ₗ fiberCoord ((F.germ G).cb 1).isChart ((F.germ G).memb 1)) ((l : (F.Xb 2).Sp 0 →ₗ[ℝ] (Fin m → ℝ)) ∘ₗ fiberCoord ((F.germ G).cb 2).isChart ((F.germ G).memb 2)) := by
  rintro α β ⟨w, e, eb⟩
  have hs : IsScSmooth (E := F.X.Var) (F := F.X.Var) U (fun u => u) := isScSmooth_id (relOpen_univ' G.isOpen).isScDomain
  have hz : F.X.Var.toBase 1 0 = (0 : F.X.Var 0) := map_zero _
  have r := fun k => (congrArg _ e).trans ((scDeriv_rhob_eq G G.isOpen G.zero_mem hs (fun _ hu => hu) hz k w).trans (eb k).symm)
  have c := fun k => (congrArg _ (eb k)).trans ((scDeriv_gb_sig_eq G hσ h2 G.isOpen G.zero_mem hs (fun _ hu => hu) hz (hz.symm ▸ zero_mem_restDom G) k w).trans (eb 2).symm)
  exact ⟨congrArg l (c 0), congrArg l (c 1), Prod.ext (congrArg l (r 2)) (Prod.ext (congrArg μ₁ (r 1)) (congrArg μ₀ (r 0)))⟩

/-! ## 4. The variations at another object -/

set_option maxHeartbeats 1600000 in
-- the coordinates of the germ are those of the chart
/-- **Every tangent vector at `x' = g(u₀)` is the derivative of a variation.** -/
theorem exists_variation_shift (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → a.S.A.X.PObj.Level 1} (hxb : ∀ k, a.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (α : a.S.A.X.PObj.tangentFiber x') : ∃ w, fiberCoord (partShift G hu hx hxb ha hF h₀).c.isChart (partShift G hu hx hxb ha hF h₀).mem α = scDeriv (partShift G hu hx hxb ha hF h₀).U (partShift G hu hx hxb ha hF h₀).g 0 w := by
  have hm := (partShift G hu hx hxb ha hF h₀).mem
  obtain ⟨ζ, hζ⟩ := mem_range_scDeriv_of_model F.T.chart F.X.retr (fun p hp => (F.T.mem_chart_O.1 hp).choose) hm α
  refine ⟨(ζ.1.2, ζ.2), ?_⟩
  have hΩ : IsOpen {u : F.X.Var 0 | u₀ + u ∈ U} := G.isOpen.preimage (continuous_const.add continuous_id)
  have hD := (relOpen_univ' hΩ).isScDomain
  have h0 : (0 : F.X.Var 0) ∈ {u : F.X.Var 0 | u₀ + u ∈ U} := (congrArg (· ∈ U) (add_zero u₀)).mpr hu
  have hs : IsScSmooth (E := F.X.Var) (F := F.X.Var) {u : F.X.Var 0 | u₀ + u ∈ U} (fun u => u₀ + u) := IsScSmooth.add hD (isScSmooth_const_of_mem_smooth hD h₀) (isScSmooth_id hD)
  have hc : F.X.center + F.X.ins 0 u₀ ∈ F.X.Sp.smooth := hO ▸ G.smooth_g.mem_smooth hu h₀
  have k1 := scDeriv_add_const (V := F.X.Var) (F := F.X.Sp) hΩ h0 hc (F.X.ins.isScSmooth hD) (ζ.1.2, ζ.2)
  have e1 : ∀ u, F.X.ins 0 u + (F.X.center + F.X.ins 0 u₀) = F.X.center + F.X.ins 0 (u₀ + u) := fun u => by rw [map_add]; abel
  have hz : F.X.Sp.toBase 1 (levelLift F.T.chart.φ 1 (a.S.A.X.PObj.levelVal 1 x')) = F.X.ins 0 (0 : F.X.Var 0) + (F.X.center + F.X.ins 0 u₀) := by
    refine (a.S.A.X.PObj.toBase_levelLift F.T.chart.isChart hm (levelVal_mem x')).trans ?_
    rw [map_zero, zero_add, ← hO, hx]
    exact F.T.chart.φ.apply_symm_apply ((F.germ G).maps_g hu)
  have key := scDeriv_of_factor (F := F.X.Sp) (h := fun u => F.X.var (u₀ + u)) hΩ Subset.rfl h0 F.X.retr.relOpen F.X.retr.isScSmooth k1.1 (IsScSmooth.comp (g := F.X.var) hD (relOpen_univ' G.isOpen).isScDomain G.smooth_g hs fun _ hu => hu)
    (fun u hu => (congrArg (· ∈ F.X.retr.U) (e1 u)).mpr (G.var hu)) (fun u _ => congrArg F.X.retr (e1 u)) hz (ζ.1.2, ζ.2)
  have k2 : F.X.ins 0 (ζ.1.2, ζ.2) = ζ := Prod.ext (Prod.ext (funext fun m => (F.r_zero ζ m).symm) rfl) rfl
  rw [k1.2, F.X.ins.scDeriv_eq hD (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0), k2] at key
  exact hζ.symm.trans key

end UnionSetup

end SFT
