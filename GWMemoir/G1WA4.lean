import GWMemoir.G1WA3
import Polyfold.Chapter17.SigmaStrongBundle
import Polyfold.Chapter18.FredholmSectionFunctors

/-!
# The ep-groupoid of `P(4,6)`: the strong bundle with fibre `ℂ²` of weight `-1`

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 8.3.1,
8.3.4 and 3.6.4.

The total space is `G1wTot = Σ (_ : Fin 2), ℝ⁴ × ℝ⁴`; a point `(i, x, v)` lies over `(i, x)`, and
`v = (v₁, v₂) ∈ ℂ²` in the coordinates `g1wFst`, `g1wSnd`.  A morphism `(p, j, λ)` acts by
`conj λ` on both components of `v`.

## What is formalized (namespace `GWMemoir`)

* `isStrongBundleMap_prodVarMap`: `(x, v) ↦ (g(x), A(x) v)` is a strong bundle map of trivial
  bundles over `ℝⁿ`, for smooth `g` and a smooth family `A(x)` of linear maps;
* `g1w_exists_global_sheet`: near a morphism, `λ` is the restriction of a globally defined smooth
  function of the source;
* `g1wB`, `g1wE`, `g1wA`: the strong bundle over the object space, the strong bundle over the
  ep-groupoid `g1wX`, and the object of `SEP`;
* `g1wF`: the section `f(i, z, w) = (0, w)`; `isScFredholmSectionFunctor_g1wF`,
  `isScFredholmSectionTame_g1wF`, `isZeroAt_g1wF_iff`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle

/-! ### Strong bundle maps with a varying fibre map -/

section Var

variable {n n' k k' : ℕ}

/-- The map `(x, v) ↦ (g(x), A(x, v))` of trivial bundles. -/
def prodVarMap (g : (Fin n → ℝ) → (Fin n' → ℝ))
    (A : (Fin n → ℝ) × (Fin k → ℝ) → (Fin k' → ℝ))
    (w : (Fin n → ℝ) × (Fin k → ℝ)) : (Fin n' → ℝ) × (Fin k' → ℝ) := (g w.1, A w)

theorem isScSmoothMap_zero_prodVarMap {g : (Fin n → ℝ) → (Fin n' → ℝ)} (hg : ContDiff ℝ ∞ g)
    {A : (Fin n → ℝ) × (Fin k → ℝ) → (Fin k' → ℝ)} (hA : ContDiff ℝ ∞ A) :
    (bundle n k).toMPolyfold0.IsScSmoothMap (bundle n' k').toMPolyfold0 (prodVarMap g A) := by
  refine MPolyfold.isScSmoothMap_of_local fun w => ⟨(chart 0).toMChart continuous_fst,
    (chart 0).toMChart continuous_fst, univ, (bundle n k).isChart_toMChart (mem_range_self 0),
    (bundle n' k').isChart_toMChart (mem_range_self 0), isOpen_univ, mem_univ w,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _, ?_⟩
  have himg : ((chart (k := k) (0 : Fin n → ℝ)).toMChart continuous_fst) '' univ = univ :=
    image_univ_of_surjective (Equiv.surjective _)
  rw [himg]
  refine (isScSmoothRetractMap_of_bijective_toBase bijective_toBase_model bijective_toBase_model
    relOpen_model ?_
    (g := fun p : (Fin n → ℝ) × (Fin k → ℝ) => (g (p.1 + 0) - 0, A (p.1 + 0, p.2)))
    (((hg.comp (contDiff_fst.add contDiff_const)).sub contDiff_const).prodMk
      (hA.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)))).congr fun p _ => ?_
  · exact fun u _ => ⟨_, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  · rfl

theorem mapsTo_oneSet_prodVarMap (g : (Fin n → ℝ) → (Fin n' → ℝ))
    (A : (Fin n → ℝ) × (Fin k → ℝ) → (Fin k' → ℝ)) :
    MapsTo (prodVarMap g A) (bundle n k).oneSet (bundle n' k').oneSet := by
  rintro y - _ ⟨a, rfl⟩ -
  exact (bijective_toBase_const _ 1).2 _

theorem isScSmoothMap_one_prodVarMap {g : (Fin n → ℝ) → (Fin n' → ℝ)} (hg : ContDiff ℝ ∞ g)
    {A : (Fin n → ℝ) × (Fin k → ℝ) → (Fin k' → ℝ)} (hA : ContDiff ℝ ∞ A) :
    (bundle n k).toMPolyfold1.IsScSmoothMap (bundle n' k').toMPolyfold1
      (oneRestrict (bundle n k) (bundle n' k') (prodVarMap g A)
        (mapsTo_oneSet_prodVarMap g A)) := by
  refine MPolyfold.isScSmoothMap_of_local fun y => ⟨oneChart (mem_range_self 0) y,
    oneChart (mem_range_self 0) (oneRestrict (bundle n k) (bundle n' k') (prodVarMap g A)
        (mapsTo_oneSet_prodVarMap g A) y), univ,
    (bundle n k).isChart_oneChart (mem_range_self 0) y,
    (bundle n' k').isChart_oneChart (mem_range_self 0) _, isOpen_univ, mem_univ y,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _, ?_⟩
  have hK : ∀ (m j : ℕ) (z : ((rnSc m).prod (rnSc j).shift) 0),
      z ∈ strongShiftOne (chart (k := j) (0 : Fin m → ℝ)).K :=
    fun m j z => ⟨_, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  have himg : (oneChart (mem_range_self 0) y) '' univ = univ :=
    eq_univ_of_forall fun z => ⟨(oneChart (mem_range_self 0) y).symm z, mem_univ _,
      (oneChart (mem_range_self 0) y).toPartialEquiv.right_inv (hK n k z)⟩
  rw [himg]
  have hb : ∀ (m j : ℕ) (i : ℕ), Bijective (((rnSc m).prod (rnSc j).shift).toBase i) :=
    fun m j => bijective_toBase_prod (bijective_toBase_const _)
      (bijective_toBase_shift (bijective_toBase_const _))
  refine (isScSmoothRetractMap_of_bijective_toBase (hb n k) (hb n' k')
    relOpen_model (fun u _ => hK n' k' _)
    (g := fun p : (Fin n → ℝ) × (Fin k → ℝ) => (g (p.1 + 0) - 0, A (p.1 + 0, p.2)))
    (((hg.comp (contDiff_fst.add contDiff_const)).sub contDiff_const).prodMk
      (hA.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)))).congr fun p _ => ?_
  have e : ∀ v : Fin k' → ℝ, invFun ((rnSc k').toBase 1) v = v := fun v => by
    conv_lhs => rw [← ScBanach.const_toBase (Fin k' → ℝ) 1 v]
    exact leftInverse_invFun ((rnSc k').toBase_injective 1) v
  have hc0 : chart (k := k) (0 : Fin n → ℝ) ∈ (bundle n k).atlas.charts := mem_range_self 0
  have hp := oneChart_symm_apply (B := bundle n k) hc0 y (hK n k p)
  change _ = (chart 0).liftOne (prodVarMap g A ((bundle n k).oneVal
    ((oneChart hc0 y).symm p)))
  rw [hp]
  unfold StrongBundleChart.liftOne
  refine Prod.ext rfl ?_
  change A (p.1 + 0, p.2) = invFun ((rnSc k').toBase 1) (A (p.1 + 0, (rnSc k).toBase 1 p.2))
  rw [e, ScBanach.const_toBase]

/-- **`(x, v) ↦ (g(x), A(x) v)` is a strong bundle map** of the trivial bundles covering `g`, for
a `C^∞` map `g` and a `C^∞` family of linear maps `A(x)`. -/
theorem isStrongBundleMap_prodVarMap {g : (Fin n → ℝ) → (Fin n' → ℝ)} (hg : ContDiff ℝ ∞ g)
    {A : (Fin n → ℝ) × (Fin k → ℝ) → (Fin k' → ℝ)} (hA : ContDiff ℝ ∞ A)
    (hlin : ∀ x, IsLinearMap ℝ fun v => A (x, v)) :
    (bundle n k).IsStrongBundleMap (bundle n' k') g (prodVarMap g A) where
  covers _ := rfl
  fiber_linear x := by
    let e := (fibEquiv (n := n) (k := k) x).linearEquiv ℝ
    let e' := (fibEquiv (n := n') (k := k') (g x)).linearEquiv ℝ
    have h : fiberRestrict (proj n k) (proj n' k') g (prodVarMap g A) (fun _ => rfl) x =
        e'.symm.toLinearMap.comp ((hlin x).mk'.comp e.toLinearMap) := by
      funext v
      apply Subtype.ext
      change (g (v : (Fin n → ℝ) × (Fin k → ℝ)).1, A (v : (Fin n → ℝ) × (Fin k → ℝ))) =
        (g x, A (x, (v : (Fin n → ℝ) × (Fin k → ℝ)).2))
      have hv : (v : (Fin n → ℝ) × (Fin k → ℝ)).1 = x := v.2
      exact Prod.ext (congrArg g hv) (congrArg A (Prod.ext hv rfl))
    rw [h]; exact LinearMap.isLinear _
  isScSmoothMap := isScSmoothMap_zero_prodVarMap hg hA
  mapsTo_oneSet := mapsTo_oneSet_prodVarMap g A
  isScSmoothMap_one := isScSmoothMap_one_prodVarMap hg hA

end Var

/-! ### Global smooth extensions of `λ` -/

/-- **Near a morphism, `λ` is a globally defined smooth function of the source.** -/
theorem g1w_exists_global_sheet (q₀ : G1wMor) :
    ∃ (U : Set G1wMor) (r : G1wObj → ℂ), IsOpen U ∧ q₀ ∈ U ∧
      (∀ i, ContDiff ℝ ∞ fun x : Fin 4 → ℝ => r ⟨i, x⟩) ∧
      ∀ q ∈ U, g1wJ q = g1wJ q₀ ∧ g1wL q = r (g1wSrc q) := by
  classical
  obtain ⟨W, S, r, hWo, hSo, hW, hS, -, -, huniq, -, hrs⟩ := g1w_exists_sheet q₀
  obtain ⟨⟨i₀, x₀⟩, hp₀⟩ : ∃ p, g1wSrc q₀ = p := ⟨_, rfl⟩
  rw [hp₀] at hW
  set W₀ : Set (Fin 4 → ℝ) := (fun x : Fin 4 → ℝ => (⟨i₀, x⟩ : G1wObj)) ⁻¹' W with hW₀
  have hW₀o : IsOpen W₀ := hWo.preimage (continuous_sigmaMk (σ := fun _ : Fin 2 => Fin 4 → ℝ))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW₀o x₀ hW
  let β : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsub : tsupport β ⊆ W₀ := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  let r' : G1wObj → ℂ := fun p => if p.1 = i₀ then (β p.2 : ℝ) • r p else 0
  refine ⟨{q | g1wSrc q ∈ W ∧ g1wJ q = g1wJ q₀ ∧ g1wL q ∈ S} ∩
    g1wSrc ⁻¹' (Sigma.mk i₀ '' Metric.ball x₀ (ε / 4)), r', ?_, ⟨⟨?_, rfl, hS⟩, ?_⟩, fun i => ?_,
    ?_⟩
  · refine ((hWo.preimage continuous_g1wSrc).inter (((isOpen_discrete {g1wJ q₀}).preimage
      continuous_g1wJ).inter (hSo.preimage continuous_g1wL))).inter
      (IsOpen.preimage continuous_g1wSrc ?_)
    exact IsOpenEmbedding.sigmaMk.isOpenMap _ Metric.isOpen_ball
  · rw [hp₀]; exact hW
  · rw [mem_preimage, hp₀]
    exact ⟨x₀, Metric.mem_ball_self (by positivity), rfl⟩
  · by_cases hi : i = i₀
    · subst hi
      have h1 : (fun x : Fin 4 → ℝ => r' ⟨i, x⟩) = fun x => (β x : ℝ) • r ⟨i, x⟩ :=
        funext fun x => if_pos rfl
      rw [h1, contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ tsupport β
      · exact β.contDiff.contDiffAt.smul ((hrs i).contDiffAt (hW₀o.mem_nhds (hsub hx)))
      · have h2 : (fun x => (β x : ℝ) • r ⟨i, x⟩) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
          rw [hy, Pi.zero_apply, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq h2
    · have h1 : (fun x : Fin 4 → ℝ => r' ⟨i, x⟩) = fun _ => 0 := funext fun x => if_neg hi
      rw [h1]
      exact contDiff_const
  · rintro q ⟨⟨h1, h2, h3⟩, ⟨x, hx, hxq⟩⟩
    refine ⟨h2, ?_⟩
    rw [huniq q h1 h2 h3, ← hxq]
    change r ⟨i₀, x⟩ = if i₀ = i₀ then (β x : ℝ) • r ⟨i₀, x⟩ else 0
    rw [if_pos rfl, β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]

/-! ### The strong bundle over the object space -/

/-- The total space: `(i, x, v)`. -/
abbrev G1wTot : Type := Σ _ : Fin 2, ((Fin 4 → ℝ) × (Fin 4 → ℝ))

/-- The projection `(i, x, v) ↦ (i, x)`. -/
abbrev g1wP : G1wTot → G1wObj := sigmaBundleProj fun _ : Fin 2 => proj 4 4

/-- The strong bundle over the object space. -/
abbrev g1wB : StrongBundle g1wPObj g1wP := StrongBundle.sigma fun _ : Fin 2 => bundle 4 4

/-- The point `v` of the fibre over `p`. -/
abbrev g1wTM (p : G1wObj) (v : Fin 4 → ℝ) : G1wTot := ⟨p.1, (p.2, v)⟩

@[simp] theorem g1wP_TM (p : G1wObj) (v : Fin 4 → ℝ) : g1wP (g1wTM p v) = p := rfl

/-- The fibre coordinate of a point of the total space. -/
abbrev g1wV (e : G1wTot) : Fin 4 → ℝ := e.2.2

/-- `e = (P e, v)`. -/
theorem g1wTM_eta (e : G1wTot) : g1wTM (g1wP e) (g1wV e) = e := rfl

theorem g1wTot_ext {e e' : G1wTot} (h1 : g1wP e = g1wP e') (h2 : g1wV e = g1wV e') : e = e' := by
  rw [← g1wTM_eta e, ← g1wTM_eta e', h1, h2]

/-- `λ · (p, v) = (λ · p, conj λ · v)`, with `λ · p` on the slice `j`. -/
def g1wBAct (e : G1wTot) (j : Fin 2) (l : ℂ) : G1wTot :=
  g1wTM (g1wAct (g1wP e) j l) (g1wDg (conj l) (conj l) (g1wV e))

@[simp] theorem g1wP_BAct (e : G1wTot) (j : Fin 2) (l : ℂ) :
    g1wP (g1wBAct e j l) = g1wAct (g1wP e) j l := rfl

@[simp] theorem g1wV_BAct (e : G1wTot) (j : Fin 2) (l : ℂ) :
    g1wV (g1wBAct e j l) = g1wDg (conj l) (conj l) (g1wV e) := rfl

/-- For a smooth function `r`, `(p, v) ↦ r(p) · (p, v)` is a strong bundle map. -/
theorem isStrongBundleMap_g1wBAct (j : Fin 2) {r : G1wObj → ℂ}
    (hr : ∀ i, ContDiff ℝ ∞ fun x : Fin 4 → ℝ => r ⟨i, x⟩) :
    g1wB.IsStrongBundleMap g1wB (fun p => g1wAct p j (r p)) fun e => g1wBAct e j (r (g1wP e)) := by
  refine (isStrongBundleMap_sigma_iff _ _).2 fun i => ?_
  have hg : ContDiff ℝ ∞ fun x : Fin 4 → ℝ =>
      g1wMk (r ⟨i, x⟩ ^ g1wd (1 - j) * g1wSl ⟨i, x⟩ (1 - j)) (conj (r ⟨i, x⟩) * g1wSnd x) :=
    contDiff_g1wMk.comp ((((hr i).pow _).mul (contDiff_g1wSl i _)).prodMk
      ((Complex.conjCLE.contDiff.comp (hr i)).mul contDiff_g1wSnd))
  have hA : ContDiff ℝ ∞ fun e : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      g1wDg (conj (r ⟨i, e.1⟩)) (conj (r ⟨i, e.1⟩)) e.2 := by
    have h1 : ContDiff ℝ ∞ fun e : (Fin 4 → ℝ) × (Fin 4 → ℝ) => conj (r ⟨i, e.1⟩) :=
      Complex.conjCLE.contDiff.comp ((hr i).comp contDiff_fst)
    exact contDiff_g1wMk.comp ((h1.mul (contDiff_g1wFst.comp contDiff_snd)).prodMk
      (h1.mul (contDiff_g1wSnd.comp contDiff_snd)))
  exact (isStrongBundleMap_sigmaMk_comp_iff (fun _ : Fin 2 => bundle 4 4) (bundle 4 4)
    (j := j)).2 (isStrongBundleMap_prodVarMap hg hA fun x =>
      (g1wDg (conj (r ⟨i, x⟩)) (conj (r ⟨i, x⟩))).toLinearMap.isLinear)

/-! ### The strong bundle over the ep-groupoid -/

instance : ParacompactSpace (pullbackSpace g1wP g1wX.src) :=
  g1wB.paracompactSpace_pullback g1wX.PMor _

/-- `μ(q, e) = λ(q) · e`. -/
def g1wMu (q : pullbackSpace g1wP g1wX.src) : G1wTot :=
  g1wBAct (q : G1wMor × G1wTot).2 (g1wJ (q : G1wMor × G1wTot).1) (g1wL (q : G1wMor × G1wTot).1)

theorem g1wP_mu (q : pullbackSpace g1wP g1wX.src) :
    g1wP (g1wMu q) = g1wTgt (q : G1wMor × G1wTot).1 := by
  have h : g1wP (q : G1wMor × G1wTot).2 = g1wSrc (q : G1wMor × G1wTot).1 := q.2
  change g1wAct _ _ _ = g1wAct _ _ _
  rw [h]
  rfl

theorem isStrongBundleMap_g1wMu :
    (g1wB.pullback g1wX.isScSmoothMap_src).IsStrongBundleMap g1wB g1wX.tgt g1wMu := by
  refine StrongBundle.isStrongBundleMap_of_locally_eqOn g1wP_mu fun q₀ => ?_
  obtain ⟨U, r, hU, hq₀, hr, hUr⟩ := g1w_exists_global_sheet q₀
  refine ⟨U, hU, hq₀, _, _, (isStrongBundleMap_g1wBAct (g1wJ q₀) hr).comp
    (g1wB.isStrongBundleMap_pullbackProj' g1wX.isScSmoothMap_src), fun q hq => ?_⟩
  have h : g1wP (q : G1wMor × G1wTot).2 = g1wSrc (q : G1wMor × G1wTot).1 := q.2
  obtain ⟨h1, h2⟩ := hUr (q : G1wMor × G1wTot).1 hq
  change g1wBAct _ _ _ = g1wBAct (q : G1wMor × G1wTot).2 _ (r (g1wP (q : G1wMor × G1wTot).2))
  rw [h1, h2, h]

theorem g1wMu_unit (e : G1wTot) (h : g1wP e = g1wX.src (g1wUnit (g1wP e))) :
    g1wMu ⟨(g1wUnit (g1wP e), e), h⟩ = e := by
  refine g1wTot_ext ((g1wP_mu _).trans (g1wTgt_unit _)) ?_
  change g1wDg (conj 1) (conj 1) _ = _
  rw [map_one, g1wDg_one]

theorem g1wMu_comp (ψ γ : G1wMor) (e : G1wTot) (h₁ : g1wP e = g1wX.src γ)
    (h₂ : g1wX.src ψ = g1wX.tgt γ) (h₃ : g1wP e = g1wX.src (g1wX.comp ψ γ))
    (h₄ : g1wP (g1wMu ⟨(γ, e), h₁⟩) = g1wX.src ψ) :
    g1wMu ⟨(g1wX.comp ψ γ, e), h₃⟩ = g1wMu ⟨(ψ, g1wMu ⟨(γ, e), h₁⟩), h₄⟩ := by
  refine g1wTot_ext ?_ ?_
  · rw [g1wP_mu, g1wP_mu]
    exact g1wTgt_comp h₂
  · change g1wDg (conj (g1wL (g1wComp ψ γ))) (conj (g1wL (g1wComp ψ γ))) (g1wV e) =
      g1wDg (conj (g1wL ψ)) (conj (g1wL ψ)) (g1wDg (conj (g1wL γ)) (conj (g1wL γ)) (g1wV e))
    rw [g1wComp_L h₂, map_mul, g1wDg_mul]

/-- The involution `(q, e) ↦ (q⁻¹, λ(q) · e)` of the pull-back. -/
def g1wNu (q : pullbackSpace g1wP g1wX.src) : pullbackSpace g1wP g1wX.src :=
  ⟨(g1wInv (q : G1wMor × G1wTot).1, g1wMu q), g1wP_mu q⟩

theorem g1wNu_nu (q : pullbackSpace g1wP g1wX.src) : g1wNu (g1wNu q) = q := by
  have h : g1wP (q : G1wMor × G1wTot).2 = g1wSrc (q : G1wMor × G1wTot).1 := q.2
  refine Subtype.ext (Prod.ext (g1wInv_g1wInv _) (g1wTot_ext ?_ ?_))
  · refine (g1wP_mu _).trans ((g1wTgt_inv _).trans h.symm)
  · change g1wDg (conj (g1wL (q : G1wMor × G1wTot).1)⁻¹) (conj (g1wL (q : G1wMor × G1wTot).1)⁻¹)
      (g1wDg (conj (g1wL (q : G1wMor × G1wTot).1)) (conj (g1wL (q : G1wMor × G1wTot).1)) _) = _
    rw [← g1wDg_mul, ← map_mul, inv_mul_cancel₀ (g1wL_ne_zero _), map_one, g1wDg_one]

theorem isScSmoothMap_g1wNu :
    (g1wB.pullback g1wX.isScSmoothMap_src).toMPolyfold0.IsScSmoothMap
      (g1wB.pullback g1wX.isScSmoothMap_src).toMPolyfold0 g1wNu :=
  g1wB.isScSmoothMap_to_pullback g1wX.isScSmoothMap_src
    (g1wX.isScSmoothMap_inv.comp (g1wB.isScSmoothMap_pullbackProj g1wX.isScSmoothMap_src))
    isStrongBundleMap_g1wMu.isScSmoothMap

theorem isLocalScDiffeo_g1wMu :
    (g1wB.pullback g1wX.isScSmoothMap_src).toMPolyfold0.IsLocalScDiffeo g1wB.toMPolyfold0
      g1wMu := by
  have h1 : (g1wB.pullback g1wX.isScSmoothMap_src).toMPolyfold0.IsLocalScDiffeo
      (g1wB.pullback g1wX.isScSmoothMap_src).toMPolyfold0 g1wNu := fun q =>
    ⟨univ, univ, g1wNu, mem_univ q, isScSmoothMap_g1wNu, isScSmoothMap_g1wNu, mapsTo_univ _ _,
      mapsTo_univ _ _, fun q _ => g1wNu_nu q, fun q _ => g1wNu_nu q⟩
  exact (g1wB.isLocalScDiffeo_pullbackProj' g1wX.isScSmoothMap_src g1wX.isLocalScDiffeo_src).comp
    h1

/-- **The strong bundle with fibre `ℂ²` over `g1wX`** (Definition 8.3.1): `λ` acts on the fibre
by `conj λ`. -/
def g1wE : EpStrongBundle g1wX g1wB where
  μ := g1wMu
  isStrongBundleMap := isStrongBundleMap_g1wMu
  surjective e := ⟨⟨(g1wUnit (g1wP e), e), rfl⟩, g1wMu_unit e rfl⟩
  isLocalScDiffeo := isLocalScDiffeo_g1wMu
  μ_unit e := g1wMu_unit e rfl
  μ_comp ψ γ e h₁ h₂ := g1wMu_comp ψ γ e h₁ h₂ _ _

/-- The structure map on a pair `(q, e)`. -/
theorem g1wE_μ (q : pullbackSpace g1wP g1wX.src) :
    g1wE.μ q = g1wBAct (q : G1wMor × G1wTot).2 (g1wJ (q : G1wMor × G1wTot).1)
      (g1wL (q : G1wMor × G1wTot).1) := rfl

/-- **The object of `SEP`.** -/
abbrev g1wA : SEP.{0} := ⟨_, _, g1wX, _, g1wP, g1wB, g1wE⟩

/-! ### The section `f(i, z, w) = (0, w)` -/

/-- `(z, w) ↦ (0, w)`. -/
def g1wPhi : (Fin 4 → ℝ) → (Fin 4 → ℝ) := g1wDg 0 1

theorem contDiff_g1wPhi : ContDiff ℝ ∞ g1wPhi := (g1wDg 0 1).contDiff

theorem g1wPhi_apply (x : Fin 4 → ℝ) : g1wPhi x = g1wMk 0 (g1wSnd x) := by
  change g1wMk (0 * g1wFst x) (1 * g1wSnd x) = _
  rw [zero_mul, one_mul]

/-- **The section `f(i, z, w) = (0, w)`.** -/
def g1wF : G1wObj → G1wTot := StrongBundle.sigmaSection fun _ : Fin 2 => graphSection g1wPhi

theorem g1wF_apply (p : G1wObj) : g1wF p = g1wTM p (g1wMk 0 (g1wW p)) := by
  change (⟨p.1, (p.2, g1wPhi p.2)⟩ : G1wTot) = _
  rw [g1wPhi_apply]

/-- `f(λ · p) = λ · f(p)`. -/
theorem g1wF_act (p : G1wObj) (j : Fin 2) (l : ℂ) :
    g1wF (g1wAct p j l) = g1wBAct (g1wF p) j l := by
  rw [g1wF_apply, g1wF_apply]
  refine g1wTot_ext rfl (g1w_ext4 ?_ ?_)
  · change (0 : ℂ) = conj l * 0
    rw [mul_zero]
  · rfl

/-- `f` is a tame sc-Fredholm section (Definition 3.6.5). -/
theorem isScFredholmSectionTame_g1wF : g1wB.IsScFredholmSectionTame g1wF :=
  (isScFredholmSectionTame_sigma_iff _ _).2 fun _ =>
    isScFredholmSectionTame_graphSection contDiff_g1wPhi

/-- **`f` is an sc-Fredholm section functor** (Definition 8.3.4). -/
theorem isScFredholmSectionFunctor_g1wF : g1wE.IsScFredholmSectionFunctor g1wF := by
  have h := isScFredholmSectionTame_g1wF.toIsScFredholmSection
  exact ⟨⟨h.isScSmooth, fun q => g1wF_act _ _ _⟩, h⟩

/-- **`f(p) = 0` iff `w = 0`.** -/
theorem isZeroAt_g1wF_iff {p : G1wObj} : IsZeroAt g1wP g1wF p ↔ g1wW p = 0 := by
  obtain ⟨i, x⟩ := p
  have h1 : IsZeroAt g1wP g1wF ⟨i, x⟩ ↔ IsZeroAt (proj 4 4) (graphSection g1wPhi) x := by
    constructor
    · intro h
      have h' : (⟨i, graphSection g1wPhi x⟩ : G1wTot) = ⟨i, fiberZero (proj 4 4) x⟩ := h
      exact congrArg (fun e : G1wTot => e.2) h'
    · intro h
      exact congrArg (fun e : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (⟨i, e⟩ : G1wTot)) h
  rw [h1, isZeroAt_graphSection_iff, g1wPhi_apply]
  constructor
  · intro h; exact congrArg g1wSnd h
  · intro h
    have h' : g1wSnd x = 0 := h
    rw [h']
    exact g1w_ext4 rfl rfl

end GWMemoir
