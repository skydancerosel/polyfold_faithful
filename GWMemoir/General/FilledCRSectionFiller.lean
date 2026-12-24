import GWMemoir.General.FilledCRSection

/-!
# The filled section fills the Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2, Proposition 4.12, and HWZ,
*Polyfold and Fredholm Theory*, Definitions 3.1.4 and 3.1.11.

On the splicing core `{π_a η = η}` the filled section `f̂` of `GWMemoir.General.FilledCRSection` is the
principal part `f` of the section, and `ρ_a f̂ = f̂`.  Conversely, if `ρ_a f̂(a, v, η) = f̂(a, v, η)`, then the
anti-glued parts `⊖_a η` solve `(∂_s + J(u(x)) ∂_t) ⊖_a η = 0` on the cylinders `ℝ × S¹`; being bounded, they are
constant, and since their asymptotic constants are opposite, they vanish; so `π_a η = η`.  At `a = 0` both
`π_a` and `ρ_a` are the identity.

* `eq_of_dbar_eq_zero`: bounded solutions of `∂_s w + J₀ ∂_t w = 0` on the plane are constant;
* **`HolAtlas.antiGlue_eq_zero`**: if `(∂_s + J(u(x)) ∂_t) ⊖_a η = 0`, then `⊖_a η = 0`;
* **`HolAtlas.projSec_of_projForm_filledCR`**: `ρ_a f̂ = f̂` implies `π_a η = η`;
  `HolAtlas.projForm_filledCR`: the converse;
* `GoodData.fillBase`, `GoodData.fillRetr`: the strong bundle retraction `(a, v, η, ξ) ↦ (a, v, π_a η, ρ_a ξ)` over an
  open set `GoodData.fillOpen` of `(a, v, η)` on which `f̂` is defined;
  `GoodData.image_fillRetr`: its image is `K̂`;
* **`GoodData.isFilledVersion_fill`**: `f̂` is a filled version of the section `f`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa glLength glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Bounded solutions on the plane -/

/-- **Bounded solutions of `∂_s w + J₀ ∂_t w = 0` on the plane are constant.** -/
theorem eq_of_dbar_eq_zero {w : ℝ × ℝ → E} {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v)
    (hd : ∀ p, DifferentiableAt ℝ w p)
    (hw : ∀ p, fderiv ℝ w p (1, 0) + J₀ (fderiv ℝ w p (0, 1)) = 0) {C : ℝ} (hC : ∀ p, ‖w p‖ ≤ C)
    (p q : ℝ × ℝ) : w p = w q := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro ℓ
  -- the complex valued function `ℓ(w) - i ℓ(J₀ w)`
  let Λ : E →L[ℝ] ℂ := Complex.ofRealCLM.comp ℓ - Complex.I • Complex.ofRealCLM.comp (ℓ.comp J₀)
  have hΛ : ∀ v, Λ v = (ℓ v : ℂ) - Complex.I * (ℓ (J₀ v) : ℂ) := fun v => rfl
  let e : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let g : ℂ → ℂ := fun z => Λ (w (e z))
  have hg : ∀ z, HasFDerivAt g ((Λ.comp (fderiv ℝ w (e z))).comp e) z := fun z =>
    (Λ.hasFDerivAt.comp (e z) (hd (e z)).hasFDerivAt).comp z e.hasFDerivAt
  have hgd : Differentiable ℂ g := fun z => by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨(hg z).differentiableAt, ?_⟩
    rw [(hg z).fderiv]
    have e1 : e 1 = (1, 0) := Prod.ext Complex.one_re Complex.one_im
    have eI : e Complex.I = (0, 1) := Prod.ext Complex.I_re Complex.I_im
    change Λ (fderiv ℝ w (e z) (e Complex.I)) = Complex.I • Λ (fderiv ℝ w (e z) (e 1))
    rw [e1, eI]
    have h1 : fderiv ℝ w (e z) (1, 0) = -J₀ (fderiv ℝ w (e z) (0, 1)) :=
      eq_neg_of_add_eq_zero_left (hw _)
    rw [h1, hΛ, hΛ, map_neg J₀, hJ, neg_neg, map_neg ℓ, smul_eq_mul, Complex.ofReal_neg, mul_sub,
      ← mul_assoc, Complex.I_mul_I]
    ring
  have hb : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨‖Λ‖ * C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have h2 := congrArg Complex.re (hgd.apply_eq_apply_of_bounded hb ⟨p.1, p.2⟩ ⟨q.1, q.2⟩)
  have h3 : ∀ z, (g z).re = ℓ (w (e z)) := fun z => by
    change (Λ _).re = _; rw [hΛ]; simp
  rw [h3, h3] at h2
  exact h2

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `J(q)` read in a chart is a complex structure on `E`. -/
lemma readJ_readJ (J : AlmostComplexStructure E Q) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) (v : E) :
    readJ J ψ (ψ q) (readJ J ψ (ψ q) v) = -v := by
  rw [readJ_apply hq, readJ_apply hq, HolAtlas.rdInv_rd hψ hq]
  refine (congrArg (HolAtlas.rd ψ q) (DFunLike.congr_fun (J.sq q) (HolAtlas.rdInv ψ q v))).trans ?_
  exact (map_neg _ _).trans (congrArg Neg.neg (HolAtlas.rd_rdInv hψ hq v))

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {σ : ℝ} {β : ℝ → ℝ} {a : X.nodes → ℂ} {j' : AlmostComplexStructure E2 X.S} {η : Section E X}

/-! ## 2. The anti-glued part -/

/-- The reading of a continuous section on the disc at a nodal point is bounded. -/
lemma exists_norm_nv_le (hu : Continuous u) (hη : IsContSection u η) (x : nodalPts X) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖A.nv η x p‖ ≤ C := by
  have hc : ContinuousOn (fun z => rd (A.neckQ x) (u z) (η z)) (A.deep x 0) := fun z hz =>
    (hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x z hz.1)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_deep (A := A) (x := x) le_rfl).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun p hp =>
    (hC _ ((neckPt_mem_deep hp).2 hp)).trans (le_max_left _ _)⟩

/-- The reading of a continuous section on the disc at a nodal point converges to the value at the
point. -/
lemma tendsto_nv (hu : Continuous u) (hη : IsContSection u η) (x : nodalPts X) :
    Tendsto (fun s : ℝ => A.nv η x (s, 0)) atTop (𝓝 (rd (A.neckQ x) (u x.1) (η x.1))) := by
  have hc := hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x x.1 (A.neck_mem x))
  have h1 : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_expPolar]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  have h2 : ContinuousAt (A.neck x).symm 0 :=
    (A.neck x).continuousAt_symm (A.neck_target x (mem_closedBall_self zero_le_one))
  have h3 : (A.neck x).symm 0 = x.1 := by
    rw [← A.neck_zero x, (A.neck x).left_inv (A.neck_mem x)]
  have ht : Tendsto (fun s : ℝ => A.neckPt x (s, 0)) atTop (𝓝 x.1) := by
    rw [← h3]; exact h2.tendsto.comp h1
  exact hc.tendsto.comp ht

/-- The anti-glued part of a continuous section is bounded. -/
lemma exists_norm_antiGlue_le (hu : Continuous u) (hη : IsContSection u η) (hβ : IsCutoff β)
    (ha : ∀ n, ‖a n‖ < 1 / 2) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    ∃ C, ∀ p, ‖A.antiGlue β a η x p‖ ≤ C := by
  have hR := four_lt_lenAt ha hx
  obtain ⟨C, hC0, hC⟩ := exists_norm_nv_le (A := A) hu hη x
  obtain ⟨C', hC0', hC'⟩ := exists_norm_nv_le (A := A) hu hη (partner x)
  set M := A.meanAt a η x
  refine ⟨(C' + ‖M‖) + (C + ‖M‖), fun p => ?_⟩
  have hb : βa β (lenAt a x) p.1 ∈ Icc (0 : ℝ) 1 := hβ.mem _
  have hM := norm_nonneg M
  have e : A.antiGlue β a η x p = βa β (lenAt a x) p.1 •
      (A.nv η (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) - M) -
      (1 - βa β (lenAt a x) p.1) • (A.nv η x p - M) := rfl
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rcases le_or_gt p.1 (lenAt a x) with h | h
    · rw [norm_smul, Real.norm_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans
        ((norm_sub_le _ _).trans (add_le_add_left (hC' _ (sub_nonneg.2 h)) _))
    · rw [Neck.βa_zero hβ (by linarith), zero_smul, norm_zero]; positivity
  · rcases le_or_gt 0 p.1 with h | h
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hb.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb.1])).trans
        ((norm_sub_le _ _).trans (add_le_add_left (hC _ h) _))
    · rw [Neck.βa_one hβ (by linarith), sub_self, zero_smul, norm_zero]; positivity

section Anti

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β)

include hu hd hd' hη hS hβ in
/-- `⊖_a η` is `C¹` on the whole cylinder. -/
lemma contDiffAt_antiGlue_all (ha : ∀ n, ‖a n‖ < 1 / 2) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) : ContDiffAt ℝ 1 (A.antiGlue β a η x) p := by
  rcases lt_or_ge 0 p.1 with h | h
  · exact contDiffAt_antiGlue hu hd hd' hη hS hβ ha hx h
  · have hR := four_lt_lenAt ha hx
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    have e : A.antiGlue β a η x = fun q : ℝ × ℝ => -A.antiGlue β a η (partner x)
        (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2) := funext fun q => by
      rw [antiGlue_partner hβ η x q, neg_neg]
    rw [e]
    exact (ContDiffAt.comp p (f := fun q : ℝ × ℝ => (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2))
      (contDiffAt_antiGlue hu hd hd' hη hS hβ ha hx' (by simp only; linarith))
      ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))).neg

/-- The limit of `⊖_a η` at the end `s → ∞`. -/
lemma tendsto_antiGlue (huc : Continuous u) (hη' : IsContSection u η) (hβ : IsCutoff β)
    (x : nodalPts X) : Tendsto (fun s : ℝ => A.antiGlue β a η x (s, 0)) atTop
      (𝓝 (-(rd (A.neckQ x) (u x.1) (η x.1) - A.meanAt a η x))) := by
  refine (((tendsto_nv huc hη' x).sub_const _).neg).congr' ?_
  filter_upwards [eventually_gt_atTop (lenAt a x / 2 + 1)] with s hs
  exact (antiVal_eventuallyEq (p := (s, 0)) hβ hs).self_of_nhds.symm

include hu hm hd hd' hη hS hβ in
/-- **If `(∂_s + J(u(x)) ∂_t) ⊖_a η = 0` on the cylinder of `x`, then `⊖_a η = 0`**: a bounded solution is
constant, and the asymptotic constants of `⊖_a η` are opposite. -/
theorem antiGlue_eq_zero (hc : IsContSection u η) (hmη : IsMatchingSection X η)
    (ha : ∀ n, ‖a n‖ < 1 / 2) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0)
    (h0 : ∀ p, A.antiCR J β a η x p = 0) (p : ℝ × ℝ) : A.antiGlue β a η x p = 0 := by
  obtain ⟨C, hC⟩ := exists_norm_antiGlue_le (A := A) hu.continuous hc hβ ha hx
  have hconst := eq_of_dbar_eq_zero (w := A.antiGlue β a η x)
    (readJ_readJ J (A.neckQ_mem x) (A.neck_image x x.1 (A.neck_mem x)))
    (fun p => (contDiffAt_antiGlue_all hu hd hd' hη hS hβ ha hx p).differentiableAt (by simp)) h0 hC
  have h1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst p (s, 0))
    (tendsto_antiGlue (a := a) hu.continuous hc hβ x)
  have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
      show -A.antiGlue β a η x p = A.antiGlue β a η (partner x) (s, 0) by
        have := antiGlue_partner (A := A) (a := a) hβ η x
          (lenAt a x - s, glTwist (a (nodeOf x)) - 0)
        simp only [sub_sub_cancel] at this
        rw [this, hconst p])
    (tendsto_antiGlue (a := a) hu.continuous hc hβ (partner x))
  have h3 : rd (A.neckQ (partner x)) (u (partner x).1) (η (partner x).1) =
      rd (A.neckQ x) (u x.1) (η x.1) := by
    rw [(neckQ_partner (A := A) hm x).1, (neckQ_partner (A := A) hm x).2,
      hmη _ _ (pair_mem x)]
  rw [h3, meanAt_partner, ← h1] at h2
  have h4 : (2 : ℝ) • A.antiGlue β a η x p = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

variable {T : Set X.S}

include hu hm hd hd' hη hS hA hβ in
/-- **On the splicing core `ρ_a f̂ = f̂`.** -/
theorem projForm_filledCR (hc : IsContSection u η) (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.CRAdmissible J L β a j' η) (hp : projSec A β a η = η) :
    A.projForm (ComplexAlong.of J hu) β a (A.filledCR J L β a (ComplexAlong.of J hu) j' η) =
      A.filledCR J L β a (ComplexAlong.of J hu) j' η := by
  have h0 := (projSec_eq_self_iff_antiGlue hβ hD hs hu.continuous hc).1 hp
  rw [filledCR_eq_localCR h0]
  exact (projForm_eq_self_iff_antiGlue hA hβ hD hs
    (isForm_localCR hu hm hd hd' hη hS hA hβ hβ.smooth (fun n => (hs n).1) h)).2 fun x hx p =>
      hatAntiGlue_localCR hu hm hd hd' hη hS hA hβ hβ.smooth hD hs h hx p

include hu hm hd hd' hη hS hA hβ in
/-- **Proposition 4.12, the filling property**: `ρ_a f̂(a, v, η) = f̂(a, v, η)` implies `π_a η = η`. -/
theorem projSec_of_projForm_filledCR (hc : IsContSection u η) (hmη : IsMatchingSection X η)
    (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (h : A.CRAdmissible J L β a j' η)
    (hp : A.projForm (ComplexAlong.of J hu) β a
      (A.filledCR J L β a (ComplexAlong.of J hu) j' η) =
        A.filledCR J L β a (ComplexAlong.of J hu) j' η) : projSec A β a η = η := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have h1 := (projForm_eq_self_iff_antiGlue hA hβ hD hs
    (isForm_filledCR hu hm hd hd' hη hS hA hβ ha h)).1 hp
  refine (projSec_eq_self_iff_antiGlue hβ hD hs hu.continuous hc).2 fun x hx p => ?_
  refine antiGlue_eq_zero (J := J) hu hm hd hd' hη hS hβ hc hmη ha hx (fun q => ?_) p
  rw [← hatAntiGlue_filledCR hu hm hd hd' hη hS hA hβ hβ.smooth hD hs h hx q]
  exact h1 x hx q

end Anti

end HolAtlas

/-! ## 3. The strong bundle retraction -/

section Retraction

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The base retraction restricted to a neighbourhood of its image. -/
def _root_.GWMemoir.P1BgBase.restrict {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
    (B : P1BgBase O Φ) {U : Set ((parDom V W) 0)} (hU : IsOpen U) (hO : O ⊆ U) : P1BgBase O Φ where
  r :=
    { U := B.r.U ∩ U
      toFun := B.r
      relOpen := (congrArg (fun C => IsRelOpenInQuadrant (parDom V W) C (B.r.U ∩ U))
        univ_prod_univ).mpr (relOpen_of_isOpen (B.isOpen.inter hU))
      mapsTo := fun x hx => ⟨B.r.mapsTo hx.1, hO (p1bg_r_mem_O B hx.1)⟩
      isScSmooth := B.r.isScSmooth.of_subset (relOpen_of_isOpen (B.isOpen.inter hU)).isScDomain
        inter_subset_left
      idem := fun x hx => B.r.idem x hx.1 }
  retract_eq := by
    ext x
    rw [ScRetraction.mem_retract_iff]
    constructor
    · rintro ⟨hx, hfix⟩
      have h : B.r x = x := hfix
      rw [← h]; exact p1bg_r_mem_O B hx.1
    · exact fun hx => ⟨⟨p1bg_mem_O_U B hx, hO hx⟩, p1bg_r_eq_self B hx⟩
  isOpen := B.isOpen.inter hU
  fst x hx := B.fst x hx.1
  rad x hx := B.rad x hx.1

/-- An sc¹-map which is the identity near `0` on `V ⊕ 0` and on `0 ⊕ W` has the linearization `1` at `0`. -/
theorem scDeriv_zero_eq_id {W : ScBanach} {U : Set ((parDom V W) 0)} (hU : IsOpen U) (h0 : 0 ∈ U)
    {r : (parDom V W) 0 → (parDom V W) 0} (hr : IsSc1 U r)
    (h1 : ∀ a : V, ((a, 0) : (parDom V W) 0) ∈ U → r (a, 0) = (a, 0))
    (h2 : ∀ w : W 0, ((0, w) : (parDom V W) 0) ∈ U → r (0, w) = (0, w)) :
    scDeriv U r 0 = ContinuousLinearMap.id ℝ ((parDom V W) 0) := by
  have hx : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hfd := p1ncd_hasFDerivAt hU hr hx
  have key : ∀ k : (parDom V W) 1, (∀ t : ℝ, (parDom V W).toBase 1 (t • k) ∈ U →
      r ((parDom V W).toBase 1 (t • k)) = (parDom V W).toBase 1 (t • k)) →
      scDeriv U r 0 ((parDom V W).toBase 1 k) = (parDom V W).toBase 1 k := fun k hk => by
    have h3 := hasDerivAt_line hfd k
    have hc : Continuous fun t : ℝ => (parDom V W).toBase 1 (0 + t • k) :=
      ((parDom V W).toBase 1).continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))
    have hev : (fun t : ℝ => t • (parDom V W).toBase 1 k) =ᶠ[𝓝 0]
        fun t => (r ∘ (parDom V W).toBase 1) (0 + t • k) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (by rw [zero_smul, add_zero, map_zero]; exact hU.mem_nhds h0)] with t ht
      rw [mem_preimage, zero_add] at ht
      rw [Function.comp_apply, zero_add, hk t ht, map_smul]
    have h4 : HasDerivAt (fun t : ℝ => t • (parDom V W).toBase 1 k) ((parDom V W).toBase 1 k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((parDom V W).toBase 1 k)
    exact (h3.congr_of_eventuallyEq hev).unique h4
  have hd : DenseRange ((parDom V W).toBase 1) := (parDom V W).denseRange_inclK 0 1
  refine ContinuousLinearMap.ext fun v => ?_
  refine congrFun (hd.equalizer (scDeriv U r 0).continuous continuous_id (funext fun k => ?_)) v
  obtain ⟨a, w⟩ := k
  have e : ((a, w) : (parDom V W) 1) = ((a, 0) : (parDom V W) 1) + ((0, w) : (parDom V W) 1) :=
    Prod.ext (add_zero a).symm (zero_add w).symm
  have ea : ∀ t : ℝ, (parDom V W).toBase 1 (t • ((a, 0) : (parDom V W) 1)) =
      ((t • a, 0) : (parDom V W) 0) := fun t => by
    rw [parDom_toBase]
    refine Prod.ext rfl ?_
    change W.toBase 1 (t • (0 : W 1)) = 0
    rw [smul_zero, map_zero]
  have ew : ∀ t : ℝ, (parDom V W).toBase 1 (t • ((0, w) : (parDom V W) 1)) =
      ((0, W.toBase 1 (t • w)) : (parDom V W) 0) := fun t => by
    rw [parDom_toBase]; exact Prod.ext (smul_zero t) rfl
  change scDeriv U r 0 ((parDom V W).toBase 1 (a, w)) = (parDom V W).toBase 1 (a, w)
  rw [e, map_add, map_add, key _ fun t ht => ?_, key _ fun t ht => ?_]
  · rw [ew] at ht ⊢; exact h2 _ ht
  · rw [ea] at ht ⊢; exact h1 _ ht

end Retraction

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}
  {D : GoodData α} {J : AlmostComplexStructure E Q}

/-! ## 4. The filled version -/

section Filler

variable (D J) in
/-- The splicing `ρ_a` of the forms, as a family of projections. -/
def hatFam (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β) : P1FibFam (α.dom.nodes → ℂ) :=
  p1btFam (X := D.Fu J) (HolAtlas.formSplicing (D.JJ J) o hβ D.centre.smooth
      (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl)
    (HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep) (HolAtlas.neckRadius_pos D.σ)
    (HolAtlas.formSplicing_proj_zero D.deep D.centre.smooth _ D.centre.sep)

variable (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (D J) in
/-- The projection `ρ_a` of `F`. -/
def hatRho (a : α.dom.nodes → ℂ) : D.Fu J 0 →L[ℝ] D.Fu J 0 := (D.hatFam J o hβ).P a 0

variable (D J) in
/-- The splicing `π_a` of `E ⊕ E_u`. -/
def parSplicing : ScSplicing (ScBanach.const (α.dom.nodes → ℂ)) (D.Vsp.prod D.Eu) univ :=
  HolAtlas.coreSplicing o hβ D.centre.pos α.continuous α.matching D.constr_dense D.deep
    D.constr_pt_mem D.Vsp

lemma params_subset_fillDom : D.params o hβ ⊆ D.fillDom :=
  fun _ hp => ((D.mem_params_iff_fillDom o hβ).1 hp).1

variable (D J) in
/-- **The retraction `(a, v, η) ↦ (a, v, π_a η)`** onto `O`, on the set of the `(a, v, η)` in the domain of `f̂` for
which `(a, v, π_a η)` is in it. -/
def fillBase : P1BgBase (D.params o hβ) (D.hatFam J o hβ) :=
  (coreBase (D.parSplicing o hβ) D.isOpen_parOpen (D.hatFam J o hβ) fun a ha =>
    (HolAtlas.mem_coreSplicing_V α.continuous α.matching D.constr_dense D.deep D.constr_pt_mem a).1
      ha).restrict D.isOpen_fillDom (params_subset_fillDom o hβ)

variable (D J) in
/-- The domain of the retraction. -/
def fillOpen : Set (D.ParSp 0) := (D.fillBase J o hβ).r.U

lemma fillOpen_subset : D.fillOpen J o hβ ⊆ D.fillDom := inter_subset_right

lemma fillOpen_relOpen : IsRelOpenInQuadrant D.ParSp (univ ×ˢ univ) (D.fillOpen J o hβ) :=
  (D.fillBase J o hβ).r.relOpen

variable (D J) in
/-- **The strong bundle retraction `(a, v, η, ξ) ↦ (a, v, π_a η, ρ_a ξ)`.** -/
def fillRetr : D.ParSp 0 × D.Fu J 0 → D.ParSp 0 × D.Fu J 0 := p1bgR (D.fillBase J o hβ)

theorem fillRetr_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := D.ParSp) (F := D.Fu J) (D.fillOpen J o hβ) (D.fillRetr J o hβ) :=
  p1bgR_isStrongBundleRetraction _

/-- The image of the base retraction is `O`. -/
lemma image_fillRetr_base :
    StrongRetr.r (E := D.ParSp) (F := D.Fu J) (D.fillRetr J o hβ) '' D.fillOpen J o hβ =
      D.params o hβ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact p1bg_r_mem_O _ hy
  · exact fun hx => ⟨x, p1bg_mem_O_U _ hx, p1bg_r_eq_self (D.fillBase J o hβ) hx⟩

/-- **The image of the strong bundle retraction is `K̂`.** -/
theorem image_fillRetr :
    D.fillRetr J o hβ '' (D.fillOpen J o hβ ×ˢ univ) = D.hatTotal J o hβ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨p1bg_r_mem_O _ hy.1, ?_⟩
    change (D.hatFam J o hβ).P ((D.fillBase J o hβ).r y.1).1 0 ((D.hatFam J o hβ).P y.1.1 0 y.2) = _
    rw [(D.fillBase J o hβ).fst _ hy.1]
    exact (D.hatFam J o hβ).idem _ ((D.fillBase J o hβ).rad _ hy.1) _
  · rintro ⟨h1, h2⟩
    exact ⟨x, ⟨p1bg_mem_O_U _ h1, mem_univ _⟩, Prod.ext (p1bg_r_eq_self (D.fillBase J o hβ) h1) h2⟩

/-- `ρ_a ξ = ξ` for the elements of `F` and for the forms. -/
lemma hatFam_eq_iff {a : α.dom.nodes → ℂ} (ha : ‖a‖ < HolAtlas.neckRadius D.σ) (w : D.Fu J 0) :
    D.hatRho J o hβ a w = w ↔
      D.A.projForm (D.JJ J) β a (D.formOf J w) = D.formOf J w := by
  rw [← D.hatProj_eq_iff (o := o) (hβ := hβ) ha w]
  have e1 := p1btFam_apply (X := D.Fu J) (HolAtlas.formSplicing (D.JJ J) o hβ D.centre.smooth
      (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl)
    (HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep) (HolAtlas.neckRadius_pos D.σ)
    (HolAtlas.formSplicing_proj_zero D.deep D.centre.smooth _ D.centre.sep)
    ((HolAtlas.mem_formSplicing_V D.deep D.centre.smooth _ D.centre.sep a).2 ha) w
  have e2 := HolAtlas.formSplicing_proj_val (JJ := D.JJ J) (o := o) (hβ := hβ) D.centre.smooth
    (HolAtlas.formsDense D.centre.smooth D.centre.sep (D.JJ J)) D.centre.sep D.deep le_rfl ha w
  exact ⟨fun h => e2.symm.trans (congrArg Subtype.val (e1.symm.trans h)),
    fun h => e1.trans (Subtype.ext (e2.trans h))⟩

variable {o hβ} (hU : D.IsShort J)

/-- **`f̂ = f` on `O`**, where `f` is the principal part of the section. -/
theorem formOf_fill_of_mem {p : D.ParSp 0} (hp : p ∈ D.params o hβ) :
    D.formOf J (fill hβ hU p) =
      D.A.localCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p) := by
  obtain ⟨h1, h2⟩ := (D.mem_params_iff_fillDom o hβ).1 hp
  rw [formOf_fill hβ hU h1]
  exact HolAtlas.filledCR_eq_localCR ((HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep
    (HolAtlas.smallFor_of_lt h1.2) α.continuous (D.isContSection_sec _)).1 h2)

/-- **`f̂` takes values in `K̂` over `O`.** -/
theorem fill_mem_hatTotal {p : D.ParSp 0} (hp : p ∈ D.params o hβ) :
    (p, fill hβ hU p) ∈ D.hatTotal J o hβ := by
  obtain ⟨h1, h2⟩ := (D.mem_params_iff_fillDom o hβ).1 hp
  refine D.mem_hatTotal_iff.2 ⟨hp, ?_⟩
  change D.A.projForm (D.JJ J) β p.1 (D.formOf J (fill hβ hU p)) = D.formOf J (fill hβ hU p)
  rw [formOf_fill hβ hU h1]
  exact HolAtlas.projForm_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0)
    (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ
    (D.isContSection_sec _) D.deep (crAdmissible hβ hU h1).1 (crAdmissible hβ hU h1).2 h2

/-- **The filling property**: a point of the domain at which `ρ_a f̂ = f̂` lies in `O`. -/
theorem mem_params_of_fixed {p : D.ParSp 0} (hp : p ∈ D.fillDom)
    (h : D.hatRho J o hβ p.1 (fill hβ hU p) = fill hβ hU p) : p ∈ D.params o hβ := by
  refine (D.mem_params_iff_fillDom o hβ).2 ⟨hp, ?_⟩
  have h1 := (hatFam_eq_iff o hβ hp.2 _).1 h
  rw [formOf_fill hβ hU hp] at h1
  exact HolAtlas.projSec_of_projForm_filledCR D.centre.smooth D.centre.matching (D.centre.nonneg 0)
    (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ
    (D.isContSection_sec _) (D.isMatching_sec _) D.deep (crAdmissible hβ hU hp).1
    (crAdmissible hβ hU hp).2 h1

variable (o hβ)

lemma parSplicing_proj_zero (w : (D.Vsp.prod D.Eu) 0) : (D.parSplicing o hβ).proj 0 w = w := by
  have h := HolAtlas.mem_coreSet_iff (o := o) (hβ := hβ) (hδ := D.centre.pos) α.continuous
    α.matching D.constr_dense D.deep D.constr_pt_mem (V := D.Vsp) (U := univ)
    (p := ((0, w) : D.ParSp 0))
  refine (h.2 ⟨⟨?_, ?_⟩, mem_univ _⟩).1.2
  · change ‖(0 : α.dom.nodes → ℂ)‖ < _
    rw [norm_zero]; exact HolAtlas.neckRadius_pos _
  · exact (D.A.sectionInsertion δ D.centre.pos.le D.centre.mono o hβ D.centre.pos).proj_zero' _

variable (J) in
lemma zero_mem_fillOpen : (0 : D.ParSp 0) ∈ D.fillOpen J o hβ :=
  p1bg_mem_O_U _ (D.zero_mem_params o hβ)

/-- The base retraction. -/
lemma fillBase_apply (p : D.ParSp 0) :
    (D.fillBase J o hβ).r p = (p.1, (D.parSplicing o hβ).proj p.1 p.2) := rfl

/-- **The linearization of the base retraction at `(0, 0, 0)` is the identity.** -/
theorem scDeriv_fillBase : scDeriv (D.fillOpen J o hβ) (D.fillBase J o hβ).r 0 =
    ContinuousLinearMap.id ℝ (D.ParSp 0) := by
  refine scDeriv_zero_eq_id (D.fillBase J o hβ).isOpen (zero_mem_fillOpen J o hβ)
    (D.fillBase J o hβ).r.isScSmooth.isSc1 (fun a _ => ?_) fun w _ => ?_
  · rw [fillBase_apply]; exact Prod.ext rfl (map_zero _)
  · rw [fillBase_apply]; exact Prod.ext rfl (parSplicing_proj_zero o hβ w)

/-- `[1 - ρ_a] f̂` is sc-smooth. -/
theorem isScSmooth_fill_sub : IsScSmooth (D.fillOpen J o hβ) fun p : D.ParSp 0 =>
    fill hβ hU p - D.hatRho J o hβ p.1 (fill hβ hU p) := by
  have hD := (D.fillBase J o hβ).r.isScDomain
  have hf : IsScSmooth (D.fillOpen J o hβ) (fill hβ hU) :=
    (isScSmooth_fill hβ hU).of_subset hD (fillOpen_subset o hβ)
  have hW : IsScDomain (parDom (α.dom.nodes → ℂ) (D.hatFam J o hβ).X)
    (parU _ (D.hatFam J o hβ).X (D.hatFam J o hβ).r) := isScDomain_parU
  have h2 := IsScSmooth.comp hD hW (D.hatFam J o hβ).smooth
    ((((ScBanach.const (α.dom.nodes → ℂ)).prodFstOp (D.Vsp.prod D.Eu)).isScSmooth hD).scPair hD hf)
    fun p hp => (D.fillBase J o hβ).rad p hp
  exact (hf.sub hD h2).congr hD fun _ _ => rfl

/-- **`f̂` is a filled version of the Cauchy–Riemann section** near `(0, 0, 0)`, Definitions 3.1.4 and 3.1.11
of the book, for every section `f` of `K̂ → O` with the form of (4.4). -/
theorem isFilledVersion_fill {f : D.ParSp 0 → D.Fu J 0}
    (hf : ∀ p ∈ D.params o hβ, D.formOf J (f p) =
      D.A.localCR J D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p)) :
    IsFilledVersion (fillOpen_relOpen o hβ) (fillRetr_isStrongBundleRetraction o hβ)
      (zero_mem_fillOpen J o hβ) f (fill hβ hU) where
  isScSmooth := (isScSmooth_fill hβ hU).of_subset (D.fillBase J o hβ).r.isScDomain
    (fillOpen_subset o hβ)
  filler :=
    { eq_on := Eventually.of_forall fun x hx => by
        have hx' : x ∈ D.params o hβ := by rw [← image_fillRetr_base (J := J)]; exact hx
        exact D.centre.form_injective ((hf x hx').trans (formOf_fill_of_mem hU hx').symm)
      mem_of_fixed := Eventually.of_forall fun y hy h => by
        change y ∈ StrongRetr.r (E := D.ParSp) (F := D.Fu J) (D.fillRetr J o hβ) '' _
        rw [image_fillRetr_base]
        exact mem_params_of_fixed hU (fillOpen_subset o hβ hy) h.symm
      isSc1 := (isScSmooth_fill_sub o hβ hU).isSc1
      linearization := TrivialBundle.exists_kerEquiv_of_injective _ _ _
        (fun v hv => by
          have e : scDeriv (D.fillOpen J o hβ) (StrongRetr.r (E := D.ParSp) (F := D.Fu J)
              (D.fillRetr J o hβ)) 0 = ContinuousLinearMap.id ℝ (D.ParSp 0) := scDeriv_fillBase o hβ
          rwa [e, ContinuousLinearMap.id_apply] at hv)
        fun v hv => by
          have e : D.hatRho J o hβ 0 v = v := (D.hatFam J o hβ).zero v
          exact e.symm.trans hv }

end Filler

end GoodData

end GWMemoir.General
