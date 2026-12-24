import GWMemoir.General.ContractionFormGoodData
import GWMemoir.General.CoreJoinAbstract
import GWMemoir.General.CoreJoinFamily

/-!
# Proposition 4.23 for the filled section, from uniform parametrices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 and 4.25, pp. 119–122.

Let `T_{(a, v)} = D₃ f̂(a, v, k₀)` be the family of the derivatives of the filled section in the directions of the sections, for a
fixed smooth section `k₀`.  If it has uniform parametrices on every level near `(a₀, v₀)`, for all smooth points `(a₀, v₀, k₀)` of
an open set `N`, the statements of Proposition 4.23 hold on `N`: the linearizations are sc-Fredholm of the same index, and the
compactness property holds.

* `GoodData.HasParametrices`: the uniform parametrices at the smooth points of `N`.
* `GoodData.isScFredholm_derivOpAt`: **the linearizations at the smooth points are sc-Fredholm**, with the index of `T`.
* `GoodData.fredholmIndex_linOp_eq`: **the index is the same at all smooth points of a ball**.
* `GoodData.exists_subseq_fill`: **the compactness property**.
* **`GoodData.filledEstimates_of_parametrices`**: the structure `FilledEstimates` near every point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-- An sc-operator between two sc-subspaces which is the inclusion on the level `0` preserves the norms of all levels. -/
lemma norm_op_ofSubspace {B : ScBanach} {S S' : Submodule ℝ (B 0)} (hS : B.IsScSubspace S) (hS' : B.IsScSubspace S')
    (T : ScOperator (B.ofSubspace hS) (B.ofSubspace hS')) (h : ∀ w, (T 0 w).1 = w.1) (n : ℕ)
    (w : (B.ofSubspace hS) n) : ‖T n w‖ = ‖w‖ := by
  have h2 : (T n w).1 = w.1 := by
    refine B.toBase_injective n ?_
    exact (ScBanach.ofSubspaceScale_coe_toBase B hS'.isClosed n (T n w)).symm.trans
      ((congrArg Subtype.val (T.toBase_comm n w)).trans ((h _).trans
        (ScBanach.ofSubspaceScale_coe_toBase B hS.isClosed n w)))
  exact congrArg norm h2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {J : AlmostComplexStructure E Q}

/-! ## 1. The space of the parameters -/

variable (D) in
/-- The parameters `(a, v)`. -/
def finPart (n : ℕ) : D.ParSp n →L[ℝ] (α.dom.nodes → ℂ) × D.family.𝔡.E :=
  (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)).prod
    ((ContinuousLinearMap.fst ℝ D.family.𝔡.E (D.Eu n)).comp
      (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)))

variable (D) in
/-- The inclusion `(a, v) ↦ (a, v, 0)`. -/
def finInc : (α.dom.nodes → ℂ) × D.family.𝔡.E →L[ℝ] D.ParSp 0 :=
  (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) D.family.𝔡.E).prod
    ((ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) D.family.𝔡.E).prod (0 : _ →L[ℝ] D.Eu 0))

lemma finPart_toBase (n : ℕ) (p : D.ParSp n) : D.finPart 0 (D.ParSp.toBase n p) = D.finPart n p :=
  Prod.ext (toBase_fst n p) (toBase_snd_fst n p)

/-- A triple is on the level `n` if its section is. -/
lemma mem_range_toBase {n : ℕ} {p : D.ParSp 0} (h : p.2.2 ∈ range (D.Eu.toBase n)) : p ∈ range (D.ParSp.toBase n) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨((p.1, (p.2.1, w)) : D.ParSp n), Prod.ext (toBase_fst n _) (Prod.ext (toBase_snd_fst n _) ?_)⟩
  rw [toBase_snd_snd]; exact hw

lemma finInc_smooth (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) : D.finInc b ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun n => mem_range_toBase (p := D.finInc b) ?_
  exact ⟨(0 : D.Eu n), (D.Eu.toBase n).map_zero⟩

/-- The norm of a section with the conditions on `Σ` is that of the section, on every level. -/
lemma norm_incOp (n : ℕ) (w : D.Eu n) : ‖D.incOp n w‖ = ‖w‖ :=
  norm_op_ofSubspace D.constr_dense (HolAtlas.sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le
    D.centre.mono) D.incOp (fun w => by rw [incOp_zero]; rfl) n w

lemma isFredholm_incE : D.incE.IsFredholm := by
  have := isFredholm_comp_of_finite_codim D.incE_injective D.isClosed_range_incE D.finite_quotient_incE
    (isFredholm_id (D.centre.sections 0))
  rwa [ContinuousLinearMap.id_comp] at this

/-- The map `(a, v, η) ↦ η` to the sections along `u` is a Fredholm operator. -/
lemma isFredholm_secPart : (D.secPart 0).IsFredholm := by
  have hr : range D.etaInc = (D.finPart 0) ⁻¹' {0} := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩; exact Prod.ext rfl rfl
    · intro hp
      have hp' : D.finPart 0 p = 0 := hp
      exact ⟨p.2.2, Prod.ext (congrArg Prod.fst hp').symm (Prod.ext (congrArg Prod.snd hp').symm rfl)⟩
  refine isFredholm_of_comp_finite_codim (i := D.etaInc) (fun v w h => congrArg (fun p => p.2.2) h) ?_ ?_ ?_
  · rw [hr]; exact isClosed_singleton.preimage (D.finPart 0).continuous
  · refine Module.Finite.of_surjective ((Submodule.mkQ D.etaInc.range).comp (D.finInc.toLinearMap)) ?_
    intro q
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨D.finPart 0 p, (Submodule.Quotient.eq _).2 ?_⟩
    refine ⟨-p.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (sub_self p.1).symm
    · exact (sub_self p.2.1).symm
    · exact (zero_sub p.2.2).symm
  · have : (D.secPart 0).comp D.etaInc = D.incE := by
      ext1 w; change D.incOp 0 w = _; rw [incOp_zero]
    rw [this]; exact isFredholm_incE

/-! ## 2. The uniform parametrices -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom)

section Jet

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {O : D.A.ι → Set (D.family.𝔡.E × ℂ × V₁)}
  {Λ : D.A.ι → D.family.𝔡.E × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E} {r : E × E →L[ℝ] V₁}
  {Φ₁ Φ₂ : nodalPts α.dom → V₂ → V₂ →L[ℝ] E} {P₁ P₂ : nodalPts α.dom → V₂ →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] V₂}
  (H : (D.fillData hβ hU (D.secMem hp₀)).IsJet (fun p _ => (D.fillData hβ hU (D.secMem hp₀)).base p)
    O Λ r Φ₁ Φ₂ P₁ P₂ R)

/-- **The family `(a, v) ↦ D₃ f̂(a, v, k₀)`** for a fixed section `k₀`, as a family of sc-operators. -/
def frozenOp (k₀ : D.centre.sections 0) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    ScOperator D.centre.sections (D.centre.forms (D.fillData hβ hU (D.secMem hp₀)).JJ) :=
  H.linOp ((D.fillData hβ hU (D.secMem hp₀)).frozen k₀ b)

/-- **The uniform parametrices** of the families `(a, v) ↦ D₃ f̂(a, v, k₀)` on all levels near `(a₀, v₀)`, for all smooth points
`(a₀, v₀, k₀)` of `N`. -/
def HasParametrices (N : Set (D.ParSp 0)) : Prop :=
  ∀ p ∈ N, p ∈ D.ParSp.smooth → ∀ n,
    Nonempty (LeftParametrixAt (frozenOp hβ hU hp₀ H (D.secPart 0 p)) (D.finPart 0 p) n) ∧
      Nonempty (RightParametrixAt (frozenOp hβ hU hp₀ H (D.secPart 0 p)) (D.finPart 0 p) n)

variable {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNs : N ⊆ D.fillNear hβ hU hp₀)
  (hP : HasParametrices hβ hU hp₀ H N)

lemma frozen_eq (p : D.ParSp 0) :
    (D.fillData hβ hU (D.secMem hp₀)).frozen (D.secPart 0 p) (D.finPart 0 p) = D.parInc 0 p := rfl

/-- The point `(a, v, k)` on the level `n`. -/
def frozenLvl (n : ℕ) (k : D.centre.sections n) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    (D.fillData hβ hU (D.secMem hp₀)).par n := (b.1, (b.2, k))

lemma toBase_frozenLvl (n : ℕ) (k : D.centre.sections n) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    (D.fillData hβ hU (D.secMem hp₀)).par.toBase n (frozenLvl hβ hU hp₀ n k b) =
      (D.fillData hβ hU (D.secMem hp₀)).frozen (D.centre.sections.toBase n k) b := by
  change (D.fillData hβ hU (D.secMem hp₀)).par.toBase n
    (((b.1, (b.2, k)) : (D.fillData hβ hU (D.secMem hp₀)).par n)) = _
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase]
  exact Prod.ext (ScBanach.const_toBase _ n _) (Prod.ext (ScBanach.const_toBase _ n _) rfl)

lemma continuous_frozenLvl (n : ℕ) (k : D.centre.sections n) : Continuous (frozenLvl hβ hU hp₀ n k) :=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

/-- The points `(a, v, k₀)` are smooth if `k₀` is. -/
lemma frozen_smooth {k : D.centre.sections 0} (hk : k ∈ D.centre.sections.smooth)
    (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    (D.fillData hβ hU (D.secMem hp₀)).frozen k b ∈ (D.fillData hβ hU (D.secMem hp₀)).par.smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun n => ?_
  obtain ⟨w, hw⟩ := D.centre.sections.mem_smooth_iff.1 hk n
  exact ⟨frozenLvl hβ hU hp₀ n w b, by rw [toBase_frozenLvl, hw]⟩

lemma secPart_smooth {p : D.ParSp 0} (hp : p ∈ D.ParSp.smooth) : D.secPart 0 p ∈ D.centre.sections.smooth := by
  refine D.centre.sections.mem_smooth_iff.2 fun n => ?_
  obtain ⟨w, rfl⟩ := D.ParSp.mem_smooth_iff.1 hp n
  exact ⟨D.secPart n w, toBase_secPart n w⟩

/-- The points `(a, v, k₀)` near a point of the domain are in the domain. -/
lemma eventually_frozen {k : D.centre.sections 0} {b₀ : (α.dom.nodes → ℂ) × D.family.𝔡.E}
    (hb : (D.fillData hβ hU (D.secMem hp₀)).frozen k b₀ ∈ (D.fillData hβ hU (D.secMem hp₀)).dom) :
    ∀ᶠ b in 𝓝 b₀, (D.fillData hβ hU (D.secMem hp₀)).frozen k b ∈ (D.fillData hβ hU (D.secMem hp₀)).dom :=
  (FillData.continuous_frozen k).continuousAt.preimage_mem_nhds (FillData.isOpen_dom.mem_nhds hb)

/-- **The families are strongly continuous on every level.** -/
theorem stronglyContAt_frozenOp {k : D.centre.sections 0} (hk : k ∈ D.centre.sections.smooth)
    {b₀ : (α.dom.nodes → ℂ) × D.family.𝔡.E}
    (hb : (D.fillData hβ hU (D.secMem hp₀)).frozen k b₀ ∈ (D.fillData hβ hU (D.secMem hp₀)).dom) (n : ℕ) :
    StronglyContAt (fun b => frozenOp hβ hU hp₀ H k b n) b₀ := by
  obtain ⟨w, rfl⟩ := D.centre.sections.mem_smooth_iff.1 hk n
  exact H.stronglyContAt_linOp (q := frozenLvl hβ hU hp₀ n w) (toBase_frozenLvl hβ hU hp₀ n w)
    (continuous_frozenLvl hβ hU hp₀ n w).continuousAt (eventually_frozen hβ hU hp₀ hb) (frozen_smooth hβ hU hp₀ hk)

include hP in
/-- **The operators `D₃ f̂(p)` at the smooth points are sc-Fredholm.** -/
theorem isScFredholm_linOp {p : D.ParSp 0} (hp : p ∈ N) (hs : p ∈ D.ParSp.smooth) :
    IsScFredholm (H.linOp (D.parInc 0 p)) :=
  (isScFredholm_of_parametrixAt (T := frozenOp hβ hU hp₀ H (D.secPart 0 p)) (fun n => (hP p hp hs n).1.some)
    (hP p hp hs 0).2.some).1

/-! ## 3. The linearization -/

variable (hf : IsScSmooth N (fill (J := J) hβ hU))

include hN hNs hP in
/-- **The linearization of the filled section at a smooth point is sc-Fredholm**, and its index is that of `D₃ f̂` up to a
constant. -/
theorem isScFredholm_derivOpAt {x : D.ParSp 1} (hx : x ∈ D.ParSp.lvlSet N 1) (hs : x ∈ D.ParSp.smoothLvl 1) :
    IsScFredholm (derivOpAt hf hx hs) ∧ fredholmIndex (derivOpAt hf hx hs 0) =
      fredholmIndex (D.secPart 0) + fredholmIndex (H.linOp (D.parInc 0 (D.ParSp.toBase 1 x)) 0) := by
  have hsm : D.ParSp.toBase 1 x ∈ D.ParSp.smooth := D.ParSp.mem_smooth_iff.2 ((D.ParSp.mem_smoothLvl_iff).1 hs)
  refine isScFredholm_of_part (T := H.linOp (D.parInc 0 (D.ParSp.toBase 1 x))) (i := D.secPart 0)
    (j := D.finInc.comp (D.finPart 0)) (isScFredholm_linOp hβ hU hp₀ H hP hx hsm) (fun y => ?_) isFredholm_secPart
    ((isCompactOperator_of_finiteDimensional_domain D.finInc).comp_clm _) (fun y => finInc_smooth _) fun n y hy => ?_
  · have hk : ((0, (0, y.2.2)) : D.ParSp 0) ∈ D.etaSub := ⟨rfl, rfl, trivial⟩
    have e : y = (0, (0, y.2.2)) + D.finInc.comp (D.finPart 0) y :=
      Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (add_zero _).symm)
    have h1 := scDeriv_fill_eq hβ hU hp₀ H hN hNs hf hx hk
    have h2 := H.linOp_level (n := 0) (q := D.parInc 0 (D.ParSp.toBase 1 x))
      (parInc_mem_dom hβ hU hp₀ (hNs hx)) (frozen_smooth hβ hU hp₀ (secPart_smooth hsm) (D.finPart 0 (D.ParSp.toBase 1 x)))
    rw [derivOpAt_zero]
    refine (congrArg (scDeriv N (fill hβ hU) x) e).trans ((ContinuousLinearMap.map_add _ _ _).trans ?_)
    rw [h1, ← h2]
    rfl
  · refine mem_range_toBase (D.mem_level_of_incE (w := y.2.2) ?_)
    have : D.secPart 0 y = D.incE y.2.2 := by change D.incOp 0 _ = _; rw [incOp_zero]; rfl
    rwa [this] at hy

/-! ## 4. The index -/

/-- A triple is smooth if its section is that of a smooth triple. -/
lemma smooth_of_snd {p q : D.ParSp 0} (hp : p ∈ D.ParSp.smooth) (h : q.2.2 = p.2.2) : q ∈ D.ParSp.smooth := by
  refine D.ParSp.mem_smooth_iff.2 fun n => mem_range_toBase ?_
  obtain ⟨z, rfl⟩ := D.ParSp.mem_smooth_iff.1 hp n
  exact ⟨z.2.2, (toBase_snd_snd n z).symm.trans h.symm⟩

include hNs hP in
/-- The index is locally constant in `(a, v)`. -/
lemma index_eventually_fin {p : D.ParSp 0} (hp : p ∈ N) (hs : p ∈ D.ParSp.smooth) :
    ∀ᶠ b in 𝓝 (D.finPart 0 p), fredholmIndex (frozenOp hβ hU hp₀ H (D.secPart 0 p) b 0) =
      fredholmIndex (frozenOp hβ hU hp₀ H (D.secPart 0 p) (D.finPart 0 p) 0) := by
  have h1 := hP p hp hs
  obtain ⟨s⟩ := (isScFredholm_of_parametrixAt (fun n => (h1 n).1.some) (h1 0).2.some).1
  exact (fredholmIndex_eventually_eq s (h1 0).1.some (h1 0).2.some
    (stronglyContAt_frozenOp hβ hU hp₀ H (secPart_smooth hs) (b₀ := D.finPart 0 p) (parInc_mem_dom hβ hU hp₀ (hNs hp)) 0)).mono
      fun _ h => h.2

include hNs in
lemma linOp_eq_levelOp {p : D.ParSp 0} (hp : p ∈ N) (hs : p ∈ D.ParSp.smooth) :
    H.linOp (D.parInc 0 p) 0 = H.levelOp 0 (D.parInc 0 p) :=
  H.linOp_level (n := 0) (q := D.parInc 0 p) (parInc_mem_dom hβ hU hp₀ (hNs hp))
    (frozen_smooth hβ hU hp₀ (secPart_smooth hs) (D.finPart 0 p))

include hNs hP in
/-- The index is constant along the segments in the direction of the smooth sections. -/
lemma index_eventually_sec {p : D.ParSp 0} (hp : p ∈ N) (hs : p ∈ D.ParSp.smooth) (w : D.Eu 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p + t • D.etaInc w ∈ N → p + t • D.etaInc w ∈ D.ParSp.smooth →
      fredholmIndex (H.linOp (D.parInc 0 (p + t • D.etaInc w)) 0) = fredholmIndex (H.linOp (D.parInc 0 p) 0) := by
  obtain ⟨C, hC, r', hr, -, hlip⟩ := H.exists_levelOp_lipschitz (n := 0) (parInc_mem_dom hβ hU hp₀ (hNs hp))
  have hF := (isScFredholm_iff.1 (isScFredholm_linOp hβ hU hp₀ H hP hp hs)).1
  have hc : Tendsto (fun s : ℝ => s • D.incOp 0 w) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • D.incOp 0 w := by fun_prop
    simpa using this.tendsto 0
  have e1 : ∀ s : ℝ, D.parInc 0 (p + s • D.etaInc w) = D.parInc 0 p +
      (D.fillData hβ hU (D.secMem hp₀)).secInc 0 (s • D.incOp 0 w) := fun s => by
    have h3 : D.parInc 0 (D.etaInc w) = (D.fillData hβ hU (D.secMem hp₀)).secInc 0 (D.incOp 0 w) := rfl
    rw [map_add, map_smul, map_smul, h3]
  have hT : Tendsto (fun s : ℝ => H.levelOp 0 (D.parInc 0 (p + s • D.etaInc w))) (𝓝 0)
      (𝓝 (H.levelOp 0 (D.parInc 0 p))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hn : Tendsto (fun s : ℝ => C * ‖s • D.incOp 0 w‖) (𝓝 0) (𝓝 0) := by
      simpa using hc.norm.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hn
    have hr' : ∀ᶠ s : ℝ in 𝓝 0, ‖s • D.incOp 0 w‖ < r' := by
      have := hc.norm; rw [norm_zero] at this; exact this.eventually_lt_const hr
    filter_upwards [hr'] with s hs
    rw [e1 s]
    exact (hlip _ (Metric.mem_ball_self hr) _ hs).2
  rw [linOp_eq_levelOp hβ hU hp₀ H hNs hp hs] at hF ⊢
  filter_upwards [hT.eventually (eventually_fredholmIndex_eq hF)] with s hs1 hs2 hs3
  rw [linOp_eq_levelOp hβ hU hp₀ H hNs hs2 hs3]; exact hs1

lemma mem_ball_iff_parts {e : D.ParSp 0} {ρ : ℝ} (q : D.ParSp 0) : q ∈ Metric.ball e ρ ↔
    D.finPart 0 q ∈ Metric.ball (D.finPart 0 e) ρ ∧ q.2.2 ∈ Metric.ball e.2.2 ρ := by
  change dist q e < ρ ↔ dist (D.finPart 0 q) (D.finPart 0 e) < ρ ∧ dist q.2.2 e.2.2 < ρ
  have h1 : dist q e = max (dist q.1 e.1) (max (dist q.2.1 e.2.1) (dist q.2.2 e.2.2)) := rfl
  have h2 : dist (D.finPart 0 q) (D.finPart 0 e) = max (dist q.1 e.1) (dist q.2.1 e.2.1) := rfl
  rw [h1, h2, max_lt_iff, max_lt_iff, max_lt_iff, and_assoc]

private lemma seg_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c x y : V} {ρ : ℝ} (hx : x ∈ Metric.ball c ρ)
    (hy : y ∈ Metric.ball c ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ Metric.ball c ρ :=
  (convex_ball _ ρ).add_smul_sub_mem hx hy ht

/-- The triple with the given parameters `(a, v)` and the section of `p`. -/
private def withFin (p : D.ParSp 0) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) : D.ParSp 0 := (b.1, (b.2, p.2.2))

private lemma withFin_smooth {p : D.ParSp 0} (hp : p ∈ D.ParSp.smooth) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    withFin p b ∈ D.ParSp.smooth := smooth_of_snd hp rfl

private lemma frozenOp_withFin (p : D.ParSp 0) (b : (α.dom.nodes → ℂ) × D.family.𝔡.E) :
    frozenOp hβ hU hp₀ H (D.secPart 0 p) b = H.linOp (D.parInc 0 (withFin p b)) := rfl

private lemma frozenOp_finPart (p : D.ParSp 0) :
    frozenOp hβ hU hp₀ H (D.secPart 0 p) (D.finPart 0 p) = H.linOp (D.parInc 0 p) := rfl

include hNs hP in
private lemma index_fin {e : D.ParSp 0} {ρ : ℝ} (hb : N = Metric.ball e ρ) {p : D.ParSp 0} (hp : p ∈ N)
    (hs : p ∈ D.ParSp.smooth) {b : (α.dom.nodes → ℂ) × D.family.𝔡.E} (hb' : b ∈ Metric.ball (D.finPart 0 e) ρ) :
    fredholmIndex (frozenOp hβ hU hp₀ H (D.secPart 0 p) (D.finPart 0 p) 0) =
      fredholmIndex (frozenOp hβ hU hp₀ H (D.secPart 0 p) b 0) := by
  have hp' := (mem_ball_iff_parts p).1 (hb ▸ hp)
  have key := eq_of_locallyConst_segment (f := fun t => fredholmIndex (frozenOp hβ hU hp₀ H (D.secPart 0 p)
      (D.finPart 0 p + t • (b - D.finPart 0 p)) 0)) fun t ht => by
    have hq : withFin p (D.finPart 0 p + t • (b - D.finPart 0 p)) ∈ N := by
      rw [hb]; exact (mem_ball_iff_parts _).2 ⟨seg_mem hp'.1 hb' ht, hp'.2⟩
    have h1 := index_eventually_fin hβ hU hp₀ H hNs hP hq (withFin_smooth hs _)
    have hc : Continuous fun t : ℝ => D.finPart 0 p + t • (b - D.finPart 0 p) := by fun_prop
    exact (hc.continuousAt.eventually h1).mono fun s hs _ => hs
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel] using key

include hNs hP in
private lemma index_sec {e : D.ParSp 0} {ρ : ℝ} (hb : N = Metric.ball e ρ) {p q : D.ParSp 0} (hp : p ∈ N)
    (hs : p ∈ D.ParSp.smooth) (hq : q ∈ N) (hs' : q ∈ D.ParSp.smooth) (hfin : D.finPart 0 p = D.finPart 0 q) :
    fredholmIndex (H.linOp (D.parInc 0 p) 0) = fredholmIndex (H.linOp (D.parInc 0 q) 0) := by
  have e0 : q - p = D.etaInc (q.2.2 - p.2.2) :=
    Prod.ext (sub_eq_zero.2 (congrArg Prod.fst hfin).symm) (Prod.ext (sub_eq_zero.2 (congrArg Prod.snd hfin).symm) rfl)
  have key := eq_of_locallyConst_segment (f := fun t => fredholmIndex (H.linOp (D.parInc 0 (p + t • (q - p))) 0))
    fun t ht => by
      have hN' : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (q - p) ∈ N := fun t ht => by
        rw [hb] at hp hq ⊢; exact seg_mem hp hq ht
      have hS : ∀ t : ℝ, p + t • (q - p) ∈ D.ParSp.smooth := fun t =>
        D.ParSp.smooth.add_mem hs (D.ParSp.smooth.smul_mem t (D.ParSp.smooth.sub_mem hs' hs))
      have h1 := index_eventually_sec hβ hU hp₀ H hNs hP (hN' t ht) (hS t) (q.2.2 - p.2.2)
      have hc : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
        have : Continuous fun s : ℝ => s - t := by fun_prop
        simpa using this.tendsto t
      filter_upwards [hc.eventually h1] with s h2 hs1
      have e1 : p + t • (q - p) + (s - t) • D.etaInc (q.2.2 - p.2.2) = p + s • (q - p) := by
        rw [← e0]; module
      rw [e1] at h2
      exact h2 (hN' s hs1) (hS s)
  simpa only [zero_smul, add_zero, one_smul, add_sub_cancel] using key

include hNs hP in
/-- **The index of `D₃ f̂` is the same at all smooth points of a ball.** -/
theorem fredholmIndex_linOp_eq {e : D.ParSp 0} {ρ : ℝ} (hb : N = Metric.ball e ρ) {p p' : D.ParSp 0} (hp : p ∈ N)
    (hs : p ∈ D.ParSp.smooth) (hp' : p' ∈ N) (hs' : p' ∈ D.ParSp.smooth) :
    fredholmIndex (H.linOp (D.parInc 0 p) 0) = fredholmIndex (H.linOp (D.parInc 0 p') 0) := by
  have h1 := (mem_ball_iff_parts p).1 (hb ▸ hp)
  have h2 := (mem_ball_iff_parts p').1 (hb ▸ hp')
  have hq : withFin p (D.finPart 0 p') ∈ N := by rw [hb]; exact (mem_ball_iff_parts _).2 ⟨h2.1, h1.2⟩
  have h3 := index_fin hβ hU hp₀ H hNs hP hb hp hs h2.1
  rw [frozenOp_finPart, frozenOp_withFin] at h3
  exact h3.trans (index_sec hβ hU hp₀ H hNs hP hb hq (withFin_smooth hs _) hp' hs' rfl)

/-! ## 5. The compactness property -/

lemma finSub_le_smooth : D.finSub ≤ D.ParSp.smooth := fun p hp => by
  have h : p = D.finInc (D.finPart 0 p) := Prod.ext rfl (Prod.ext rfl hp.2.2)
  rw [h]; exact finInc_smooth _

private lemma eq_add_of_sub {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T T' : V →L[ℝ] W} {x : V} {y z : W} (h : y + z = T x) : T' x = y - (T - T') x + z := by
  rw [sub_apply, ← h]; abel

/-- Elements `(0, 0, η)` converge on the level `n` if the sections do. -/
lemma tendsto_of_secPart {n : ℕ} {w : ℕ → D.ParSp n} (hw : ∀ j, w j ∈ D.ParSp.levelSub D.etaSub n)
    {k : D.centre.sections n} (h : Tendsto (fun j => D.secPart n (w j)) atTop (𝓝 k)) :
    ∃ w₀, Tendsto w atTop (𝓝 w₀) := by
  have hd : ∀ i j, dist (w i).2.2 (w j).2.2 = dist (D.secPart n (w i)) (D.secPart n (w j)) := fun i j => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (norm_incOp n _).symm
  have hc : CauchySeq fun j => (w j).2.2 := by
    have h1 := h.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    simpa only [hd] using h1
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨((0, (0, v)) : D.ParSp n), ?_⟩
  have e : ∀ j, w j = ((0, (0, (w j).2.2)) : D.ParSp n) := fun j => by
    have h1 : (D.ParSp.toBase n (w j)).1 = 0 := (hw j).1
    have h2 : (D.ParSp.toBase n (w j)).2.1 = 0 := (hw j).2.1
    rw [toBase_fst] at h1
    rw [toBase_snd_fst] at h2
    exact Prod.ext h1 (Prod.ext h2 rfl)
  have h3 : Tendsto (fun j => ((0, (0, (w j).2.2)) : D.ParSp n)) atTop (𝓝 ((0, (0, v)) : D.ParSp n)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hv)
  exact h3.congr fun j => (e j).symm

/-- A point is the point with the section of `p₀` and the difference of the sections. -/
lemma parInc_eq_add (n : ℕ) (q p₁ : D.ParSp n) :
    D.parInc n q = frozenLvl hβ hU hp₀ n (D.secPart n p₁) (D.finPart n q) +
      (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n q - D.secPart n p₁) :=
  Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm)

/-- The operator of the family with the fixed section on the level `n`. -/
lemma frozenOp_level {n : ℕ} {k : D.centre.sections n} (hk : D.centre.sections.toBase n k ∈ D.centre.sections.smooth)
    {b : (α.dom.nodes → ℂ) × D.family.𝔡.E}
    (hb : (D.fillData hβ hU (D.secMem hp₀)).frozen (D.centre.sections.toBase n k) b ∈
      (D.fillData hβ hU (D.secMem hp₀)).dom) :
    frozenOp hβ hU hp₀ H (D.centre.sections.toBase n k) b n = H.levelOp n (frozenLvl hβ hU hp₀ n k b) := by
  have h1 := H.linOp_level (n := n) (q := frozenLvl hβ hU hp₀ n k b)
    (by rw [ScBanach.mem_lvlSet, toBase_frozenLvl]; exact hb)
    (by rw [toBase_frozenLvl]; exact frozen_smooth hβ hU hp₀ hk b)
  rwa [toBase_frozenLvl] at h1

include hN hNs hP hf in
/-- **The compactness property of Proposition 4.23.** -/
theorem exists_subseq_fill (K : Submodule ℝ (D.ParSp 0)) (hK : FiniteDimensional ℝ K) (hKs : K ≤ D.ParSp.smooth)
    (n : ℕ) (p : ℕ → D.ParSp (n + 1)) (p₁ : D.ParSp n) (w : ℕ → D.ParSp n) (y : ℕ → D.Fu J n) (z : ℕ → D.Fu J (n + 1))
    (hp : ∀ j, D.ParSp.toBase (n + 1) (p j) ∈ D.finSub ⊔ K ∧ p j ∈ D.ParSp.lvlSet N (n + 1))
    (hp₁ : D.ParSp.toBase n p₁ ∈ N) (hlim : Tendsto (fun j => D.ParSp.incl n (p j)) atTop (𝓝 p₁))
    (hw : ∀ j, w j ∈ D.ParSp.levelSub D.etaSub n) (hwb : ∃ M : ℝ, ∀ j, ‖w j‖ ≤ M)
    (hT : ∀ j, levelDeriv (scDeriv N (fill (J := J) hβ hU)) n (p j) (w j) = y j + (D.Fu J).incl n (z j))
    (hy : Tendsto y atTop (𝓝 0)) (hzb : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) :
    ∃ (w₀ : D.ParSp n) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 w₀) := by
  obtain ⟨M, hM⟩ := hwb
  obtain ⟨M', hM'⟩ := hzb
  -- the limit is a smooth point
  have hfin : FiniteDimensional ℝ (D.finSub ⊔ K : Submodule ℝ (D.ParSp 0)) := inferInstance
  have hmem : D.ParSp.toBase n p₁ ∈ D.finSub ⊔ K := by
    refine (Submodule.closed_of_finiteDimensional (D.finSub ⊔ K)).mem_of_tendsto
      (((D.ParSp.toBase n).continuous.tendsto p₁).comp hlim) (Eventually.of_forall fun j => ?_)
    exact (hp j).1
  have hs : D.ParSp.toBase n p₁ ∈ D.ParSp.smooth := (sup_le finSub_le_smooth hKs) hmem
  obtain ⟨L⟩ := (hP _ hp₁ hs n).1
  set k := D.secPart n p₁ with hk
  have ek : D.secPart 0 (D.ParSp.toBase n p₁) = D.centre.sections.toBase n k := (toBase_secPart n p₁).symm
  have hks : D.centre.sections.toBase n k ∈ D.centre.sections.smooth := ek ▸ secPart_smooth hs
  rw [finPart_toBase, ek] at L
  -- the parameters
  have hb : Tendsto (fun j => D.finPart n (D.ParSp.incl n (p j))) atTop (𝓝 (D.finPart n p₁)) :=
    ((D.finPart n).continuous.tendsto p₁).comp hlim
  have hη : Tendsto (fun j => D.secPart n (D.ParSp.incl n (p j)) - k) atTop (𝓝 0) := by
    have := (((D.secPart n).continuous.tendsto p₁).comp hlim).sub_const k
    rwa [hk, sub_self] at this
  have hd0 : D.parInc n p₁ ∈ (D.fillData hβ hU (D.secMem hp₀)).par.lvlSet (D.fillData hβ hU (D.secMem hp₀)).dom n :=
    parInc_mem_lvl hβ hU hp₀ hNs hp₁
  obtain ⟨C, hC, r', hr, hball, hlip⟩ := H.exists_levelOp_lipschitz hd0
  have hfr : Tendsto (fun j => frozenLvl hβ hU hp₀ n k (D.finPart n (D.ParSp.incl n (p j)))) atTop
      (𝓝 (D.parInc n p₁)) := ((continuous_frozenLvl hβ hU hp₀ n k).tendsto (D.finPart n p₁)).comp hb
  have ev : ∀ᶠ j in atTop, frozenLvl hβ hU hp₀ n k (D.finPart n (D.ParSp.incl n (p j))) ∈
      Metric.ball (D.parInc n p₁) r' ∧ ‖D.secPart n (D.ParSp.incl n (p j)) - k‖ < r' := by
    refine (hfr.eventually (Metric.ball_mem_nhds _ hr)).and ?_
    have := hη.norm; rw [norm_zero] at this; exact this.eventually_lt_const hr
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ev
  -- the operators for the fixed section
  let y₁ : ℕ → D.centre.forms (D.fillData hβ hU (D.secMem hp₀)).JJ n := y
  have hy₁ : Tendsto y₁ atTop (𝓝 0) := hy
  let y' : ℕ → D.centre.forms (D.fillData hβ hU (D.secMem hp₀)).JJ n := fun j => y₁ j - (H.levelOp n (D.parInc n (D.ParSp.incl n (p j))) -
    H.levelOp n (frozenLvl hβ hU hp₀ n k (D.finPart n (D.ParSp.incl n (p j))))) (D.secPart n (w j))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsec : ∀ j, ‖D.secPart n (w j)‖ ≤ ‖D.secPart n‖ * M := fun j =>
    ((D.secPart n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))
  have hy' : Tendsto (fun j => y' (j + j₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => (H.levelOp n (D.parInc n (D.ParSp.incl n (p (j + j₀)))) -
        H.levelOp n (frozenLvl hβ hU hp₀ n k (D.finPart n (D.ParSp.incl n (p (j + j₀))))))
          (D.secPart n (w (j + j₀)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => C * ‖D.secPart n (D.ParSp.incl n (p (j + j₀))) - k‖ *
        (‖D.secPart n‖ * M)) (fun j => ?_) ?_
      · obtain ⟨g1, g2⟩ := hj₀ (j + j₀) (by omega)
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (hsec _) (norm_nonneg _) (by positivity))
        rw [parInc_eq_add hβ hU hp₀ n (D.ParSp.incl n (p (j + j₀))) p₁]
        exact (hlip _ g1 _ g2).2
      · have := ((hη.norm.comp (tendsto_add_atTop_nat j₀)).const_mul C).mul_const (‖D.secPart n‖ * M)
        simpa using this
    have h2 := (hy₁.comp (tendsto_add_atTop_nat j₀)).sub h1
    rw [sub_zero] at h2
    exact h2
  obtain ⟨φ, hφ, x₀, hx₀⟩ := L.exists_subseq (p := fun j => D.finPart n (D.ParSp.incl n (p (j + j₀))))
    (hb.comp (tendsto_add_atTop_nat j₀)) (h := fun j => D.secPart n (w (j + j₀))) (B := max (‖D.secPart n‖ * M) M')
    (fun j => (hsec _).trans (le_max_left _ _)) hy' (z := fun j => z (j + j₀))
    (fun j => (hM' _).trans (le_max_right _ _)) fun j => by
      obtain ⟨g1, g2⟩ := hj₀ (j + j₀) (by omega)
      have g3 := hball g1
      rw [ScBanach.mem_lvlSet, toBase_frozenLvl] at g3
      have g4 := levelDeriv_fill hβ hU hp₀ H hN hNs hf (hp (j + j₀)).2 (hw (j + j₀))
      rw [hT] at g4
      rw [frozenOp_level hβ hU hp₀ H hks g3]
      exact eq_add_of_sub g4
  obtain ⟨w₀, hw₀⟩ := tendsto_of_secPart (w := fun j => w (φ j + j₀)) (fun j => hw _) hx₀
  exact ⟨w₀, fun j => φ j + j₀, fun a b hab => by simpa using hφ hab, hw₀⟩

end Jet

/-! ## 6. The structure `FilledEstimates` -/

variable {o : NodeOrder α.dom}

/-- **Propositions 4.23 and 4.25 at a point of the domain**, from the uniform parametrices near this point: for all sets of
coefficients `H` of the filled section and all balls in a neighbourhood of `e₀` of points where the parametrices exist. -/
theorem filledEstimates_of_parametrices {e₀ : D.ParSp 0} (he₀ : e₀ ∈ D.fillOpen J o hβ) (hd : e₀ ∈ D.fillDom)
    {N₁ : Set (D.ParSp 0)} (hN₁ : IsOpen N₁) (he₁ : e₀ ∈ N₁)
    (hP : ∀ (O : D.A.ι → Set (D.family.𝔡.E × ℂ × E)) (Λ : D.A.ι → D.family.𝔡.E × ℂ × E → ℝ × E × E →L[ℝ] E)
      (r : E × E →L[ℝ] E) (Φ₁ Φ₂ : nodalPts α.dom → E × E → E × E →L[ℝ] E) (P₁ P₂ : nodalPts α.dom → E × E →L[ℝ] E)
      (R : (E × E) × (E × E) →L[ℝ] E × E)
      (H : (D.fillData hβ hU (D.secMem hd)).IsJet (fun p _ => (D.fillData hβ hU (D.secMem hd)).base p)
        O Λ r Φ₁ Φ₂ P₁ P₂ R), HasParametrices hβ hU hd H (N₁ ∩ D.fillNear hβ hU hd)) :
    ∃ N : Set (D.ParSp 0), IsOpen N ∧ e₀ ∈ N ∧ N ⊆ N₁ ∩ D.fillOpen J o hβ ∧
      ∃ hf : IsScSmooth N (fill (J := J) hβ hU), ∀ (e : D.ParSp 0) (he : e ∈ D.ParSp.smooth), e ∈ N →
        FilledEstimates N (fill (J := J) hβ hU) D.finSub D.etaSub he hf := by
  obtain ⟨N₀, h1, h2, h3, h4⟩ := exists_nhds_fill (J := J) hβ hU he₀
  have hopen : IsOpen (N₁ ∩ N₀ ∩ D.fillNear hβ hU hd) := (hN₁.inter h1).inter (isOpen_fillNear hβ hU hd)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen e₀ ⟨⟨he₁, h2⟩, mem_fillNear hβ hU hd⟩
  set N := Metric.ball e₀ ρ with hNdef
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNs : N ⊆ D.fillNear hβ hU hd := fun p hp => (hball hp).2
  have hf : IsScSmooth N (fill (J := J) hβ hU) :=
    (isScSmooth_fill hβ hU).of_subset (relOpen_of_isOpen hNo).isScDomain fun p hp => (hNs hp).1
  obtain ⟨Φ₁, Φ₂, -, H⟩ := (D.fillData hβ hU (D.secMem hd)).exists_isJet
  have hP' : HasParametrices hβ hU hd H N := fun p hp hs n =>
    hP _ _ _ _ _ _ _ _ H p ⟨(hball hp).1.1, hNs hp⟩ hs n
  refine ⟨N, hNo, Metric.mem_ball_self hρ, fun p hp => ⟨(hball hp).1.1, h3 (hball hp).1.2⟩, hf, fun e he heN => ?_⟩
  obtain ⟨k1, k2⟩ := h4 N hNo (fun p hp => (hball hp).1.2) hf e he heN
  have hsm : ∀ {x : D.ParSp 1}, x ∈ D.ParSp.smoothLvl 1 → D.ParSp.toBase 1 x ∈ D.ParSp.smooth := fun hs =>
    D.ParSp.mem_smooth_iff.2 (D.ParSp.mem_smoothLvl_iff.1 hs)
  refine ⟨fun x hx hs => (isScFredholm_derivOpAt hβ hU hd H hNo hNs hP' hf hx hs).1, fun x hx hs x' hx' hs' => ?_, k1, ?_, k2⟩
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, (isScFredholm_derivOpAt hβ hU hd H hNo hNs hP' hf hx hs).2,
      (isScFredholm_derivOpAt hβ hU hd H hNo hNs hP' hf hx' hs').2,
      fredholmIndex_linOp_eq hβ hU hd H hNs hP' hNdef hx (hsm hs) hx' (hsm hs')]
  · intro K hK _ hKs n p p₁ w y z hp hp₁ hlim hw hwb hT hy hzb
    exact exists_subseq_fill hβ hU hd H hNo hNs hP' hf K hK hKs n p p₁ w y z hp hp₁ hlim hw hwb hT hy hzb

end GoodData

end GWMemoir.General
