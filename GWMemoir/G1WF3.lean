import GWMemoir.G1WE3
import GWMemoir.G1WF1
import GWMemoir.G1WF2
import GWMemoir.Torus4ZI1

/-!
# The perturbed solution set over `T²` as a sheet parametrized by the torus

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.3.5 (p. 426), Theorem 9.5.4
(p. 438), Definition 9.5.6 (p. 439) and Theorem 16.2.6 (p. 721), for the section functor `g1wFM`
over `M = T² = ℝ²/ℤ²` and the sc⁺-multisection `g1wLamW`.

* `continuous_g1wCoef`: the coefficient `e ↦ α_{π e}(b₁, b₂)` of a smooth form on a torus is
  continuous on `E`.
* `g1wObjT e = ((1, z = 1, w = 0), π e)`, `g1wFrT b e`: the sheet `{(1, 1, 0)} × T²` and its frame,
  the image of the standard frame of `T²` at `π e`.
* **`latticeSheet_g1wLamW`**: `Θ = Λ ∘ f` is the sheet with weight `2/24` and isotropy of order `2`.
* `g1wPr`: **the projection `Z → T²`** as an sc-smooth map of polyfolds, `|((i, z, w), m)| ↦ m`.
* `ev_g1wPr`: `(pr^*α)(frame at e) = α_{π e}(b₁, b₂)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.MPolyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization

/-! ### The coefficient of a form on a torus -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [Fact L.Cocompact]

/-- The tangent coordinate changes of the torus are the identity. -/
theorem g1wT_chartChangeDeriv {x y z : TorusQ L} (hx : z ∈ (torusChart L x).source)
    (hy : z ∈ (torusChart L y).source) :
    chartChangeDeriv 𝓘(ℝ, E) (torusChart L x) (torusChart L y) z =
      ContinuousLinearMap.id ℝ _ := by
  rw [chartChangeDeriv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  exact (hasFDerivAt_g1wTCh L (m := x) (m' := y) hx hy).fderiv

/-- **In the charts of the torus a form reads as its lift to `E`**:
`α_χ(e)(v) = α_{π e}(v)`. -/
theorem g1wT_chartForm {n : ℕ} (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) n) {m y : TorusQ L}
    (hy : y ∈ (torusChart L m).source) (v : Fin n → E) :
    ManifoldForm.chartForm 𝓘(ℝ, E) (torusChart L m) α (g1wTCo L m y) v = α y v := by
  have hs : ((torusChart L m).extend 𝓘(ℝ, E)).symm (g1wTCo L m y) = y :=
    (torusChart L m).left_inv hy
  have key : ∀ y', y' = y → α y' (fun i => chartChangeDeriv 𝓘(ℝ, E) (torusChart L m)
      (torusChart L y') y' (v i)) = α y v := by
    rintro _ rfl
    rw [g1wT_chartChangeDeriv L hy (mem_g1wTCh L _)]
    rfl
  rw [ManifoldForm.chartForm_apply]
  exact key _ hs

/-- **The coefficient `e ↦ α_{π e}(b₁, …, bₙ)` of a smooth form is continuous.** -/
theorem continuous_g1wCoef {n : ℕ} {α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) n}
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) (v : Fin n → E) :
    Continuous fun e => α (torusPi L e) v := by
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  have hm := mem_g1wTCh L (torusPi L e₀)
  have hT : (torusChart L (torusPi L e₀)).extend 𝓘(ℝ, E) (torusPi L e₀) ∈
      ((torusChart L (torusPi L e₀)).extend 𝓘(ℝ, E)).target :=
    ((torusChart L (torusPi L e₀)).extend 𝓘(ℝ, E)).map_source (by
      rw [OpenPartialHomeomorph.extend_source]; exact hm)
  have h1 : ContinuousAt (ManifoldForm.chartForm 𝓘(ℝ, E) (torusChart L (torusPi L e₀)) α)
      (g1wTCo L (torusPi L e₀) (torusPi L e₀)) :=
    (hα (torusPi L e₀)).continuousOn.continuousAt
      ((isOpen_g1wTCh_O L (torusPi L e₀)).mem_nhds hT)
  have h2 : ContinuousAt (fun e => g1wTCo L (torusPi L e₀) (torusPi L e)) e₀ := by
    refine ContinuousAt.congr (f := fun e => e + (torusLift L (torusPi L e₀) - e₀))
      (by fun_prop) ?_
    filter_upwards [Metric.ball_mem_nhds e₀ (by norm_num : (0 : ℝ) < 1 / 4)] with e he
    rw [Metric.mem_ball, dist_eq_norm] at he
    exact (g1wTCh_pi_near L he).2.symm
  have h3 : ContinuousAt (fun e => ManifoldForm.chartForm 𝓘(ℝ, E) (torusChart L (torusPi L e₀)) α
      (g1wTCo L (torusPi L e₀) (torusPi L e)) v) e₀ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun e => g1wTCo L (torusPi L e₀) (torusPi L e)) h1 h2)
  refine h3.congr ?_
  filter_upwards [Metric.ball_mem_nhds e₀ (by norm_num : (0 : ℝ) < 1 / 4)] with e he
  rw [Metric.mem_ball, dist_eq_norm] at he
  exact g1wT_chartForm L α (g1wTCh_pi_near L he).1 v

end Coef

/-! ### The sheet -/

/-- The inclusion `m ↦ ((1, z = 1, w = 0), m)` is sc-smooth. -/
theorem isScSmoothMap_g1wIn {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] (PM : MPolyfold M) :
    PM.IsScSmoothMap (g1wPObj.prod PM) fun m => (g1wOne, m) :=
  (isScSmoothMap_const_of_mem_smoothSet' (by rw [smoothSet_g1wPObj]; exact mem_univ _)).prodMk
    isScSmoothMap_id

local notation "Λ₁" => stdLattice 1
local notation "𝓧" => g1wXM g1wPT2

/-- The point `((1, z = 1, w = 0), π e)` of the sheet. -/
def g1wObjT (e : StdE 1) : G1wObj × G1wT2 := (g1wOne, torusPi Λ₁ e)

/-- **The frame of the sheet at `g1wObjT e`**: the image of the frame `b` of `T_{π e}T²`. -/
def g1wFrT (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e : StdE 1) :
    Fin 2 → (𝓧).PObj.TangentSpace := fun j =>
  tangentMap (isScSmoothMap_g1wIn g1wPT2) (g1wTVec Λ₁ (torusPi Λ₁ e) (b j))

/-- `π e = π e'` iff `e - e' ∈ ℤ²`. -/
theorem g1wT_pi_eq_iff {e e' : StdE 1} : torusPi Λ₁ e = torusPi Λ₁ e' ↔ e - e' ∈ (Λ₁).Λ := by
  rw [← torus_pi_eq_zero_iff, map_sub, sub_eq_zero]

/-- The `z ≠ 1` with `z³ = 1` form a closed set. -/
theorem isClosed_g1wRoots : IsClosed ({z : ℂ | z ^ 3 = 1} \ {1}) := by
  refine Set.Finite.isClosed (Set.Finite.subset
    (Polynomial.nthRoots 3 (1 : ℂ)).toFinset.finite_toSet fun z hz => ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
  exact hz.1

/-- **Near the sheet, `Θ = (2/24) · 1_{sheet}`.** -/
theorem g1w_weight_near (e₀ : StdE 1) : ∃ W : Set (G1wObj × G1wT2), IsOpen W ∧ g1wObjT e₀ ∈ W ∧
    ∀ y ∈ W, (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ) =
      (range g1wObjT).indicator (fun _ => (2 / 24 : ℚ)) y := by
  refine ⟨g1wOn 1 ({z : ℂ | z ^ 3 = 1} \ {1})ᶜ ×ˢ univ,
    (isOpen_g1wOn 1 isClosed_g1wRoots.isOpen_compl).prod isOpen_univ,
    ⟨⟨rfl, fun h => h.2 rfl⟩, mem_univ _⟩, ?_⟩
  rintro ⟨p, m⟩ ⟨⟨hp1, hpz⟩, -⟩
  by_cases h : (p, m) ∈ range g1wObjT
  · rw [indicator_of_mem h]
    obtain ⟨e, he⟩ := h
    rw [← he, show g1wLamW g1wPT2 (g1wFM g1wPT2 (g1wObjT e)) = 2 / 24 from g1wLamW_g1wFM_one _]
    norm_num
  · rw [indicator_of_notMem h]
    by_contra hne
    have hpos : 0 < g1wLamW g1wPT2 (g1wFM g1wPT2 (p, m)) :=
      pos_iff_ne_zero.2 fun h0 => hne (by rw [h0]; rfl)
    obtain ⟨hw, hz⟩ := (g1wLamW_g1wFM_pos_iff (PM := g1wPT2) (p, m)).1 hpos
    refine h ?_
    obtain ⟨e, rfl⟩ := torus_pi_surjective Λ₁ m
    have hz1 : g1wZ p = 1 := by
      by_contra hz1
      refine hpz ⟨?_, hz1⟩
      change g1wZ p ^ g1wbExp p.1 = 1 at hz
      rw [hp1] at hz
      exact hz
    refine ⟨e, Prod.ext ?_ rfl⟩
    change g1wO 1 1 0 = p
    rw [← g1wO_eta p, hp1, hz1, show g1wW p = 0 from hw]

/-- **A graph chart of a piece of the sheet** near `g1wObjT e₀`, with coordinates which are an
isometry of `ℝ²` read on `E`, and with the frame `g1wFrT b`. -/
theorem g1w_exists_graphChart (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e₀ : StdE 1)
    {V : Set G1wT2} (hV : IsOpen V) (hVm : V ⊆ (g1wTCh Λ₁ (torusPi Λ₁ e₀)).source)
    {N : Set (G1wObj × G1wT2)} (hN : N = (fun m => (g1wOne, m)) '' V) :
    ∃ (c : (𝓧).PObj.GraphChart 2 N) (ψ : StdE 1 ≃ₜ EuclideanSpace ℝ (Fin 2)),
      MeasurePreserving ψ volume volume ∧
      (∀ e ∈ Metric.ball e₀ (1 / 4), torusPi Λ₁ e ∈ V → c.coord (g1wObjT e) = ψ e) ∧
      ∀ e, torusPi Λ₁ e ∈ V → c.tvec (g1wObjT e) = g1wFrT b e := by
  subst hN
  obtain ⟨χ, hχ, hq⟩ := g1wPObj.exists_isChart_mem_source g1wOne
  let ψ₀ : StdE 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr.toContinuousLinearEquiv
  let c₀ := g1wTGraph Λ₁ ψ₀ hV (torusPi Λ₁ e₀) hVm
  have hVs := isSmoothSubmanifold_g1wTP Λ₁ hV
  let k : StdE 1 := torusLift Λ₁ (torusPi Λ₁ e₀) - e₀
  refine ⟨GraphChart.prodMk (isScSmoothMap_g1wIn g1wPT2) c₀ hVs hχ hq,
    (Homeomorph.addRight k).trans b.repr.toHomeomorph, ?_, fun e he heV => ?_, fun e heV => ?_⟩
  · exact b.measurePreserving_repr.comp (measurePreserving_add_right volume k)
  · rw [Metric.mem_ball, dist_eq_norm] at he
    change ψ₀ (g1wTCo Λ₁ (torusPi Λ₁ e₀) (torusPi Λ₁ e)) = b.repr (e + k)
    rw [(g1wTCh_pi_near Λ₁ he).2]
    rfl
  · funext j
    refine (GraphChart.prodMk_tvec (isScSmoothMap_g1wIn g1wPT2) c₀ hVs hχ hq heV j).trans ?_
    change MPolyfold.tangentMap _ (c₀.tvec (torusPi Λ₁ e) j) = MPolyfold.tangentMap _ _
    rw [g1wTGraph_tvec Λ₁ ψ₀ hV _ hVm heV j]
    congr 2
    exact b.repr_symm_single j

/-- **The perturbed solution set over `T²` is the sheet `{(1, z = 1, w = 0)} × T²`** with weight
`2/24` and isotropy groups of order `2`. -/
theorem latticeSheet_g1wLamW (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) :
    G1WLat.LatticeSheet (X := 𝓧) Λ₁
      (fun y => (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ)) 2 (2 / 24) 2 g1wObjT (g1wFrT b) where
  continuous_obj := continuous_const.prodMk (torus_continuous_pi Λ₁)
  obj_eq e e' h := Prod.ext rfl (g1wT_pi_eq_iff.2 h)
  mem_of_π_eq e e' h := g1wT_pi_eq_iff.1 (injective_g1w_π_one (PM := g1wPT2) h)
  exists_π_eq y hy := by
    have h : (0 : ℚ) < (g1wLamW g1wPT2 (g1wFM g1wPT2 y) : ℚ) := hy
    obtain ⟨m, hm⟩ := g1w_exists_π_eq (PM := g1wPT2) (x := y) (by exact_mod_cast h)
    obtain ⟨e, rfl⟩ := torus_pi_surjective Λ₁ m
    exact ⟨e, hm⟩
  card_isotropy e := card_isotropy_g1wXM_one _
  pos := by norm_num
  weight := g1w_weight_near
  chart e₀ := by
    refine ⟨1 / 4, by norm_num, by norm_num,
      univ ×ˢ (torusPi Λ₁ '' Metric.ball e₀ (1 / 4)),
      isOpen_univ.prod (torus_isOpenMap_pi Λ₁ _ Metric.isOpen_ball),
      ⟨mem_univ _, mem_image_of_mem _ (Metric.mem_ball_self (by norm_num))⟩, ?_, ?_⟩
    · rintro _ ⟨⟨e', rfl⟩, -, e, he, hee⟩
      exact ⟨e, he, Prod.ext rfl hee⟩
    · intro U hU hxU hUW
      have hVo : IsOpen {m : G1wT2 | ((g1wOne, m) : G1wObj × G1wT2) ∈ U} :=
        hU.preimage (continuous_const.prodMk continuous_id)
      have hVm : {m : G1wT2 | ((g1wOne, m) : G1wObj × G1wT2) ∈ U} ⊆
          (g1wTCh Λ₁ (torusPi Λ₁ e₀)).source := by
        intro m hm
        obtain ⟨e, he, rfl⟩ := (hUW hm).2
        rw [Metric.mem_ball, dist_eq_norm] at he
        exact (g1wTCh_pi_near Λ₁ he).1
      obtain ⟨c, ψ, h1, h2, h3⟩ := g1w_exists_graphChart b e₀ hVo hVm
        (N := range g1wObjT ∩ U) (by
          ext y
          constructor
          · rintro ⟨⟨e, rfl⟩, hy⟩; exact ⟨_, hy, rfl⟩
          · rintro ⟨m, hm, rfl⟩
            obtain ⟨e, rfl⟩ := torus_pi_surjective Λ₁ m
            exact ⟨⟨e, rfl⟩, hm⟩)
      exact ⟨c, ψ, h1, h2, fun e _ he => h3 e he⟩

/-! ### The projection to `T²` -/

section Proj

variable {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [SecondCountableTopology M] (PM : MPolyfold M)

/-- The projection `|((i, z, w), m)| ↦ m` of the orbit space. -/
def g1wPrFun : (g1wAM PM).X.OrbitSpace → M :=
  Quotient.lift (fun x : G1wObj × M => x.2) fun x y h =>
    (g1wXM_π_eq_iff (PM := PM) (p := x.1) (p' := y.1)).1 (Quotient.sound h) |>.2

theorem g1wPrFun_π (x : G1wObj × M) : g1wPrFun PM ((g1wXM PM).π x) = x.2 := rfl

/-- **The projection `pr : Z → M`**, `|((i, z, w), m)| ↦ m`, as an sc-smooth map from the polyfold
of `g1wBundle PM` to the polyfold of `M` (Definition 16.1.8). -/
def g1wPr : ScMap (g1wBundle PM).polyfold (⟦trivialStructure PM⟧ : PolyfoldClass M) :=
  toTrivialScMap (g1wStructure PM).toPolyfoldStructure PM (f := fun x : G1wObj × M => x.2)
    (isScSmoothMap_snd g1wPObj PM) (fun _ => rfl) (F := g1wPrFun PM) (fun _ => rfl)
    (toPolyfoldStructure_mem rfl)

/-- The continuous map of `g1wPr` is `|((i, z, w), m)| ↦ m`. -/
theorem toFun_g1wPr (x : G1wObj × M) : (g1wPr PM).toFun ((g1wXM PM).π x) = x.2 := rfl

end Proj

/-- **The form `pr^*α` on `Z`**, for a smooth `k`-form `α` on `T²` (Theorem 16.2.6). -/
def g1wPrForm {k : ℕ} (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 k)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) : ScForm (g1wBundle g1wPT2).polyfold k :=
  ScMap.pullback (g1wPr g1wPT2) k
    (toScForm 𝓘(ℝ, StdE 1) G1wT2 (Homeomorph.refl G1wT2) α hα)

/-- `pr^*α`, read on the model, as a family of forms. -/
def g1wPrRep {k : ℕ} (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 k)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    (g1wStructure g1wPT2).toPolyfoldStructure.X.epFormsInfty k :=
  ScForm.toStructure (g1wStructure g1wPT2).toPolyfoldStructure (toPolyfoldStructure_mem rfl)
    (g1wPrForm α hα)

theorem g1wPrForm_eq_mk {k : ℕ} (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 k)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    g1wPrForm α hα = ScForm.mk (c := (g1wBundle g1wPT2).polyfold)
      (g1wStructure g1wPT2).toPolyfoldStructure
      (toPolyfoldStructure_mem rfl) (g1wPrRep α hα) :=
  (ScForm.mk_toStructure _ _ _).symm

/-- The vectors of the frame are tangent to the sheet. -/
theorem g1wFrT_mem (b : OrthonormalBasis (Fin 2) ℝ (StdE 1)) (e : StdE 1) (j : Fin 2) :
    g1wFrT b e j ∈ (𝓧).PObj.submanifoldTangent ((fun m : G1wT2 => (g1wOne, m)) '' univ)
      (g1wObjT e) := by
  have hs := isSmoothSubmanifold_g1wTP Λ₁ isOpen_univ
  have h := submanifoldTangent_image_prodMk (isScSmoothMap_g1wIn g1wPT2) hs
    (mem_univ (torusPi Λ₁ e))
  have h' : g1wFrT b e j ∈ (g1wPObj.prod g1wPT2).submanifoldTangent
      ((fun m : G1wT2 => (g1wOne, m)) '' univ) (g1wOne, torusPi Λ₁ e) := by
    rw [h]
    refine mem_image_of_mem _ ?_
    have hT := chartTangent_g1wTP Λ₁ isOpen_univ (mem_univ (torusPi Λ₁ e)) (mem_g1wTCh Λ₁ _)
    obtain ⟨β, hβ, hβv⟩ := hT.symm ▸ mem_univ (b j)
    have : β = g1wTVec Λ₁ (torusPi Λ₁ e) (b j) :=
      chartVec_injOn (isChart_g1wTCh Λ₁ _) (mem_g1wTCh Λ₁ _) (levelVal_tangentProj_of_mem hβ)
        (levelVal_g1wTVec Λ₁ _ _) (hβv.trans (chartVec_g1wTVec Λ₁ (mem_g1wTCh Λ₁ _) _).symm)
    exact this ▸ hβ
  exact h'

/-- **`(pr^*α)(frame at e) = α_{π e}(b₁, b₂)`.** -/
theorem ev_g1wPr (b : OrthonormalBasis (Fin 2) ℝ (StdE 1))
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) (e : StdE 1) :
    ((g1wStructure g1wPT2).toPolyfoldStructure.X.epFormsInftyEval 2).ev (g1wPrRep α hα)
      (g1wFrT b e) = α (torusPi Λ₁ e) fun j => b j := by
  have hN := (isSmoothSubmanifold_g1wTP Λ₁ isOpen_univ).image_prodMk (isScSmoothMap_g1wIn g1wPT2)
  have h1 := t4zi_ev_pullback_toScForm (h := Homeomorph.refl G1wT2)
    (g1wStructure g1wPT2).toPolyfoldStructure (f := fun x : G1wObj × G1wT2 => x.2)
    (isScSmoothMap_snd g1wPObj g1wPT2) (fun _ => rfl) (G := g1wPrFun g1wPT2) (fun _ => rfl)
    (toPolyfoldStructure_mem rfl) α hα hN (y := g1wObjT e) ⟨_, mem_univ _, rfl⟩
    (α := g1wFrT b e) (g1wFrT_mem b e)
  refine h1.trans ?_
  have hb : ∀ j, (g1wPObj.prod g1wPT2).levelVal 1
      ((g1wPObj.prod g1wPT2).tangentProj (g1wFrT b e j)) = (g1wOne, torusPi Λ₁ e) := fun j =>
    (levelVal_tangentProj_tangentMap (isScSmoothMap_g1wIn g1wPT2) _).trans
      (congrArg (fun m : G1wT2 => (g1wOne, m)) (levelVal_g1wTVec Λ₁ _ _))
  refine t4zl_evalFamily_pullback (h := Homeomorph.refl G1wT2) (P := g1wPObj.prod g1wPT2)
    (f := fun x : G1wObj × G1wT2 => x.2) (isScSmoothMap_snd g1wPObj g1wPT2) α (by norm_num)
    (y := (g1wOne, torusPi Λ₁ e)) hb fun j y' hy' => ?_
  have h2 : tangentMap (isScSmoothMap_snd g1wPObj g1wPT2) (g1wFrT b e j) =
      g1wTVec Λ₁ (torusPi Λ₁ e) (b j) :=
    tangentMap_tangentMap_of_leftInverse (isScSmoothMap_g1wIn g1wPT2)
      (isScSmoothMap_snd g1wPObj g1wPT2) (fun _ => rfl) _
  rw [h2]
  have hy2 : (g1wPT2).levelVal 1 y' = torusPi Λ₁ e := hy'
  refine chartVec_g1wTVec Λ₁ (m := (g1wPT2).levelVal 1 y') ?_ (b j)
  rw [← hy2]
  exact mem_g1wTCh Λ₁ _

end GWMemoir
