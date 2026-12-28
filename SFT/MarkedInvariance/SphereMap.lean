import SFT.MarkedInvariance.SphereChartPoints
import SFT.MarkedInvariance.ChartMap

/-!
# The coordinate map (value of the sphere, rest) on the parameters of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4 and 9.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `coordMap`: the map `p ↦ (g(value), (p with the map 0 on the sphere, level of the sphere))`, and `backMap`, a map in the other direction.
* **`backMap_coordMap`**: on the parameters with one value on the sphere the second map is the inverse of the first.
* `valMap`: the parameter with a given value on the sphere, as an affine function of the second part; `rep_eq_valMap`, `hasFDerivAt_rep`.
* `eventually_rep_val`: the replacement of the value by a near value leads to near points of the chart.
* `ChartTriv.g_symm`, `ChartTriv.exists_open_model`: the points of a chart of the representative.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 EpGroupoid

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) {k : ℕ}

/-- The second part of the coordinates: the parameter with the map `0` on the sphere, and the level of the sphere. -/
def restCLM : X.Sp 0 →L[ℝ] X.Sp 0 × ℝ := (hX.zeroOp 0).prod hX.levCLM

/-- The second part of the coordinates, as a function. -/
def rest (p : X.Sp 0) : X.Sp 0 × ℝ := hX.restCLM p

/-- **The coordinates of a parameter**: the coordinates of the value of the sphere, and the rest. -/
def coordMap (z : (NodedSurface.sigma X.Y).S) (g : RN X.N → Par k) (p : X.Sp 0) : Par k × (X.Sp 0 × ℝ) := (g (evCLM X z p).2, hX.rest p)

/-- The parameter with given coordinates. -/
def backMap (G : Par k → RN X.N) (x : Par k × (X.Sp 0 × ℝ)) : X.Sp 0 := x.2.1 + hX.constL (x.2.2, G x.1)

/-- **The parameter with the value `q` on the sphere** and a given second part. -/
def valMap (q : Q) (x : X.Sp 0 × ℝ) : X.Sp 0 := x.1 + hX.constL (x.2, X.L.emb q)

/-- The linear part of `valMap`. -/
def valLin : (X.Sp 0 × ℝ) →L[ℝ] X.Sp 0 := ContinuousLinearMap.fst ℝ _ _ + hX.constL.comp ((ContinuousLinearMap.snd ℝ _ _).prod 0)

/-- The linear part of `valMap`, as a function. -/
def lin (v : X.Sp 0 × ℝ) : X.Sp 0 := hX.valLin v

theorem rep_eq_valMap (q : Q) (p : X.Sp 0) : hX.rep q p = hX.valMap q (hX.rest p) := hX.rep_eq_glueVal p q

theorem hasFDerivAt_valMap (q : Q) (x : X.Sp 0 × ℝ) : HasFDerivAt (hX.valMap q) hX.valLin x := by
  have h1 : hX.valMap q = fun x => hX.valLin x + hX.constL (0, X.L.emb q) := funext fun x => by
    change x.1 + hX.constL (x.2, X.L.emb q) = x.1 + hX.constL (x.2, 0) + hX.constL (0, X.L.emb q)
    rw [add_assoc, ← map_add]
    refine congrArg (fun w => x.1 + hX.constL w) (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [h1]
  exact hX.valLin.hasFDerivAt.add_const _

theorem continuous_valMap (q : Q) : Continuous (hX.valMap q) := continuous_iff_continuousAt.2 fun x => (hX.hasFDerivAt_valMap q x).continuousAt

/-- The derivative of the replacement of the value. -/
def repDeriv : X.Sp 0 →L[ℝ] X.Sp 0 := hX.valLin.comp hX.restCLM

theorem repDeriv_apply (v : X.Sp 0) : hX.repDeriv v = hX.lin (hX.rest v) := rfl

theorem hasFDerivAt_rep (q : Q) (p : X.Sp 0) : HasFDerivAt (hX.rep q) hX.repDeriv p := by
  rw [show hX.rep q = hX.valMap q ∘ hX.restCLM from funext fun p => hX.rep_eq_valMap q p]
  exact (hX.hasFDerivAt_valMap q _).comp p hX.restCLM.hasFDerivAt

theorem contDiff_coordMap (z : (NodedSurface.sigma X.Y).S) {g : RN X.N → Par k} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (hX.coordMap z g) :=
  (hg.comp ((ContinuousLinearMap.snd ℝ ℝ (RN X.N)).comp (evCLM X z)).contDiff).prodMk hX.restCLM.contDiff

theorem fderiv_coordMap_snd (z : (NodedSurface.sigma X.Y).S) {g : RN X.N → Par k} (hg : ContDiff ℝ ∞ g) (p v : X.Sp 0) : (fderiv ℝ (hX.coordMap z g) p v).2 = hX.rest v := by
  have h1 : HasFDerivAt (fun p => (hX.coordMap z g p).2) ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ (hX.coordMap z g) p)) p := (((hX.contDiff_coordMap z hg).differentiable (by simp)) p).hasFDerivAt.snd
  exact DFunLike.congr_fun (h1.unique (hX.restCLM.hasFDerivAt (x := p))) v

/-- **On the parameters with one value on the sphere** the coordinates determine the parameter. -/
theorem backMap_coordMap {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.sph) {g : RN X.N → Par k} {G : Par k → RN X.N} {q : Q} (hG : G (g (X.L.emb q)) = X.L.emb q) {p : X.Sp 0} (h : ∀ y ∈ X.sph, evCLM X y p = (hX.levCLM p, X.L.emb q)) :
    hX.backMap G (hX.coordMap z g p) = p := by
  change hX.zeroOp 0 p + hX.constL (hX.levCLM p, G (g (evCLM X z p).2)) = p
  rw [h z hz, hG]
  exact hX.glueVal_eq_self h

theorem differentiableAt_backMap {G : Par k → RN X.N} {x : Par k × (X.Sp 0 × ℝ)} (hG : DifferentiableAt ℝ G x.1) : DifferentiableAt ℝ (hX.backMap G) x :=
  (differentiableAt_fst.comp x differentiableAt_snd).add (hX.constL.differentiableAt.comp x ((differentiableAt_snd.comp x differentiableAt_snd).prodMk (hG.comp x differentiableAt_fst)))

/-- The coordinates after the replacement of the value. -/
theorem coordMap_rep {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.sph) (g : RN X.N → Par k) (q : Q) (p : X.Sp 0) : hX.coordMap z g (hX.rep q p) = (g (X.L.emb q), hX.rest p) := by
  classical
  rw [hX.rep_eq_glueVal]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change g (evCLM X z (hX.glueVal p _)).2 = _
    rw [hX.ev_glueVal, if_pos hz]
  · exact hX.zeroOp_glueVal p _
  · exact hX.levCLM_glueVal p _

/-- A parameter with the value `q` does not change if the value is replaced by `q`. -/
theorem rep_eq_self {q : Q} {p : X.Sp 0} (h : ∀ y ∈ X.sph, evCLM X y p = (hX.levCLM p, X.L.emb q)) : hX.rep q p = p := (hX.rep_eq_glueVal p q).trans (hX.glueVal_eq_self h)

/-- **The replacement of the value by a near value** leads to near points of the chart. -/
theorem eventually_rep_val {q : Q} (h₀ : hX.rep q X.center = X.center) {S : Type*} [TopologicalSpace S] {f : S → Q} {t₀ : S} (hf : ContinuousAt f t₀) (hq : f t₀ = q) {A : Set (X.Sp 0)} (hA : A ∈ 𝓝 X.center) :
    ∃ B ∈ 𝓝 t₀, ∃ N ∈ 𝓝 X.center, ∀ t ∈ B, ∀ p ∈ N, hX.rep (f t) p ∈ A ∧ (p ∈ X.O → hX.rep (f t) p ∈ X.O) := by
  have h1 : Tendsto (fun x : S × X.Sp 0 => (f x.1, x.2)) (𝓝 (t₀, X.center)) (𝓝 (q, X.center)) := by
    rw [← hq]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (t₀, X.center)) hf continuousAt_fst).prodMk_nhds continuousAt_snd
  have h2 : ∀ᶠ x : Q × X.Sp 0 in 𝓝 (q, X.center), hX.rep x.1 x.2 ∈ A := hX.continuous_rep₂.continuousAt.eventually (by
    change A ∈ 𝓝 (hX.rep q X.center)
    rw [h₀]; exact hA)
  obtain ⟨B, hB, N, hN, h3⟩ := mem_nhds_prod_iff.1 (h1.eventually (h2.and (hX.eventually_rep_mem_val h₀)))
  exact ⟨B, hB, N, hN, fun t ht p hp => h3 (mk_mem_prod ht hp)⟩

end ChartData.IsSphereChart

/-! ## The points of a chart of the representative -/

namespace ChartTriv

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x)

/-- The class of the building over an object of the chart. -/
theorem g_eq {y : R.S.A.Obj} (hy : y ∈ T.V) : R.g y = buildingClass δ (glued (T.pt y).1 (T.pt y).2) := (buildingClass_bld T hy).symm

/-- The class of the building over the object with the parameter `p`. -/
theorem g_symm {p : T.i.X.Sp 0} (hp : p ∈ T.i.X.O) (h : (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V') : R.g (T.chart.φ.symm p) = buildingClass δ (glued p hp) := by
  refine (T.g_eq (T.chart_symm_mem hp h)).trans ?_
  have h1 : T.pt (T.chart.φ.symm p) = ⟨p, hp⟩ := congrArg ULift.down (T.pt_chart_symm hp h)
  rw [h1]

/-- The points of the chart form an open set of the parameters. -/
theorem exists_open_model : ∃ W : Set (T.i.X.Sp 0), IsOpen W ∧ (T.pt x).1 ∈ W ∧ ∀ p (hp : p ∈ T.i.X.O), p ∈ W → (ULift.up ⟨p, hp⟩ : T.i.X.Space) ∈ T.V' := by
  have h3 : IsInducing fun y : T.i.X.Space => y.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨W, hW, h1⟩ := h3.isOpen_iff.1 T.iso.base.isScSmoothOn_inv.isOpen
  refine ⟨W, hW, ?_, fun p hp h => h1.subset (show (ULift.up ⟨p, hp⟩ : T.i.X.Space).down.1 ∈ W from h)⟩
  exact h1.superset (T.iso.base.mapsTo T.mem)

end ChartTriv

end SFT
