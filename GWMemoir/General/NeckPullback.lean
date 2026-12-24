import GWMemoir.General.NeckComposition
import GWMemoir.General.NeckLimits

/-!
# The one-sided pull-backs under a sequence of embeddings of necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 2.59 (p. 58) and
Appendix 5.1, the maps (M3) and (M4).

Let `F_k : {0 < Re z < R_k} → ℂ` be lifts of holomorphic embeddings of necks converging near the
boundary circle (`BoundaryConv`), `R_k → ∞`, `R'_k` with `|R_k - R'_k|` bounded, and `K` a cut-off
from `1` to `0`.  On the side `σ = ±1` put `f_k(z) = σ F_k(σ z)`.  For `V_k → V`, `W_k → W` in
`H^{k,δ}(ℝ × S¹)` consider, on the half-neck `0 < σ s < R_k/2 + 1`,

  `K(Re F_k - R'_k/2) · V_k(f_k) + (1 - K(Re F_k - R'_k/2)) · W_k(f_k - σ τ_k)`, `Re τ_k = R'_k`.

## Main results

* `StepFn K`: the cut-offs; `StepFn.bddSmooth`.
* `det_of_holo`: the Jacobian of a holomorphic map is `|f'|²`.
* `halfComp_of_holo`: the data `HalfComp` of a holomorphic embedding.
* **`neck_pullback_tendsto`**: these functions are restrictions of elements `u_k ∈ H^{k,δ}(ℝ × S¹)`
  converging to an element which represents `V ∘ g`, `g(z) = σ G(σ z)`, `G = lim F_k`, on
  `{σ s > 0}`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51 (c51_w)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Cut-offs -/

/-- A smooth function on `ℝ` with values in `[0, 1]`, equal to `1` for `s ≤ -1` and to `0` for
`s ≥ 1`. -/
structure StepFn (K : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  mem : ∀ s, K s ∈ Icc (0 : ℝ) 1
  one : ∀ s ≤ -1, K s = 1
  zero : ∀ s, 1 ≤ s → K s = 0

lemma pD_comp_fst {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) :
    ∀ a b : ℕ, pD a b (fun y : ℝ × ℝ => K y.1) =
      fun y => if b = 0 then deriv^[a] K y.1 else 0 := by
  have hs : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → Ds (fun y : ℝ × ℝ => f y.1) = fun y => deriv f y.1 :=
    fun {f} hf => by
      funext y
      have h1 : HasFDerivAt (fun y : ℝ × ℝ => f y.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f y.1)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
        ((hf y.1).hasDerivAt.hasFDerivAt).comp y hasFDerivAt_fst
      simp only [Ds]; rw [h1.fderiv]; simp
  have ht : ∀ {f : ℝ → ℝ}, Differentiable ℝ f → Dt (fun y : ℝ × ℝ => f y.1) = fun _ => 0 :=
    fun {f} hf => by
      funext y
      have h1 : HasFDerivAt (fun y : ℝ × ℝ => f y.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f y.1)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) y :=
        ((hf y.1).hasDerivAt.hasFDerivAt).comp y hasFDerivAt_fst
      simp only [Dt]; rw [h1.fderiv]; simp
  have hd : ∀ a, Differentiable ℝ (deriv^[a] K) := fun a => by
    rw [← iteratedDeriv_eq_iterate]
    exact hK.differentiable_iteratedDeriv a (by exact_mod_cast WithTop.coe_lt_top _)
  have h0 : ∀ b, pD 0 b (fun y : ℝ × ℝ => K y.1) = fun y => if b = 0 then K y.1 else 0 := by
    intro b
    induction b with
    | zero => funext y; simp [pD]
    | succ b ih =>
      rw [pD_zero_succ, ih]
      by_cases hb : b = 0
      · subst hb
        simpa using ht (hd 0)
      · simp only [hb, if_false]; funext y; simp [Dt]
  intro a b
  induction a with
  | zero => rw [h0]; rfl
  | succ a ih =>
    rw [pD_succ_left, ih]
    by_cases hb : b = 0
    · subst hb
      simp only [if_true]
      rw [hs (hd a)]
      funext y; rw [Function.iterate_succ_apply']
    · simp only [hb, if_false]; funext y; simp [Ds]

namespace StepFn

variable {K : ℝ → ℝ}

lemma bddSmooth (h : StepFn K) : BddSmooth fun y => K y.1 := by
  refine ⟨h.smooth.comp contDiff_fst, fun a b => ?_⟩
  have hc : ∃ C, 0 ≤ C ∧ ∀ s, |deriv^[a] K s| ≤ C := by
    cases a with
    | zero => exact ⟨1, zero_le_one, fun s => by
        have h1 := h.mem s
        rw [Function.iterate_zero, id, abs_of_nonneg h1.1]; exact h1.2⟩
    | succ a =>
      have hout : ∀ s : ℝ, 1 < |s| → deriv^[a + 1] K s = 0 := by
        have hz : ∀ (a : ℕ) (s : ℝ), 1 < |s| → deriv^[a + 1] K s = 0 := by
          intro a
          induction a with
          | zero =>
            intro s hs
            rw [Function.iterate_one]
            rcases lt_abs.1 hs with h1 | h1
            · have : K =ᶠ[𝓝 s] fun _ => 0 := by
                filter_upwards [lt_mem_nhds h1] with x hx using h.zero x hx.le
              rw [this.deriv_eq, deriv_const]
            · have : K =ᶠ[𝓝 s] fun _ => 1 := by
                filter_upwards [gt_mem_nhds (show s < -1 by linarith)] with x hx using h.one x hx.le
              rw [this.deriv_eq, deriv_const]
          | succ a ih =>
            intro s hs
            rw [Function.iterate_succ_apply']
            have : deriv^[a + 1] K =ᶠ[𝓝 s] fun _ => 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with x hx
                using ih x hx
            rw [this.deriv_eq, deriv_const]
        exact hz a
      have hcont : Continuous (deriv^[a + 1] K) := by
        rw [← iteratedDeriv_eq_iterate]
        exact h.smooth.continuous_iteratedDeriv _ (by exact_mod_cast le_top)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨|C|, abs_nonneg _, fun s => ?_⟩
      by_cases hs : |s| ≤ 1
      · exact (hC s (abs_le.1 hs)).trans (le_abs_self C)
      · rw [hout s (not_le.1 hs), abs_zero]; exact abs_nonneg _
  obtain ⟨C, hC0, hC⟩ := hc
  refine ⟨C, fun y => ?_⟩
  rw [pD_comp_fst h.smooth]
  simp only
  split_ifs
  · exact hC _
  · rw [abs_zero]; exact hC0

/-- `s ↦ 1 - K(-s)` is again such a cut-off. -/
lemma reflect (h : StepFn K) : StepFn fun s => 1 - K (-s) where
  smooth := contDiff_const.sub (h.smooth.comp contDiff_neg)
  mem s := by have := h.mem (-s); exact ⟨by linarith [this.2], by linarith [this.1]⟩
  one s hs := by rw [h.zero (-s) (by linarith), sub_zero]
  zero s hs := by rw [h.one (-s) (by linarith), sub_self]

end StepFn

lemma BddSmooth.one_sub {V : ℝ × ℝ → ℝ} (h : BddSmooth V) : BddSmooth fun y => 1 - V y := by
  refine ⟨contDiff_const.sub h.smooth, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.bdd a b
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have e : ∀ a b, ∀ y, pD a b (fun y => 1 - V y) y = (if a = 0 ∧ b = 0 then 1 else 0) - pD a b V y := by
    have e0 : ∀ b, ∀ y, pD 0 b (fun y => 1 - V y) y = (if b = 0 then 1 else 0) - pD 0 b V y := by
      intro b
      induction b with
      | zero => intro y; simp [pD]
      | succ b ih =>
        intro y
        rw [pD_zero_succ, pD_zero_succ, funext ih]
        simp only [Dt]
        rw [fderiv_const_sub]; simp
    intro a
    induction a with
    | zero => intro b y; rw [e0]; simp
    | succ a ih =>
      intro b y
      rw [pD_succ_left, pD_succ_left, funext (ih b)]
      simp only [Ds]
      rw [fderiv_const_sub]; simp
  refine ⟨1 + C, fun y => ?_⟩
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ (hC y))
  split_ifs <;> simp

/-- Translates in `s`. -/
lemma jetSum_translate : ∀ (n : ℕ) (V : ℝ × ℝ → ℝ) (c y : ℝ × ℝ),
    jetSum n (fun y => V (y + c)) y = jetSum n V (y + c)
  | 0, _, _, _ => rfl
  | n + 1, V, c, y => by
    have e1 : Ds (fun y => V (y + c)) = fun y => Ds V (y + c) := by
      have := GWMemoir.Neck.pD_add V c 1 0; simpa [pD] using this
    have e2 : Dt (fun y => V (y + c)) = fun y => Dt V (y + c) := by
      have := GWMemoir.Neck.pD_add V c 0 1; simpa [pD] using this
    simp only [jetSum]
    rw [e1, e2, jetSum_translate n (Ds V) c y, jetSum_translate n (Dt V) c y]

/-! ## 2. The data of a holomorphic embedding -/

/-- The Jacobian of a holomorphic map, in the coordinates `(s, t)`. -/
lemma det_of_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (p q : ℝ)
    {x : ℝ × ℝ} (hx : toC x ∈ Ω) :
    (fderiv ℝ (fun x => ((f (toC x)).re - p, (f (toC x)).im - q)) x).det = ‖deriv f (toC x)‖ ^ 2 := by
  have h1 : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv f (toC x))).restrictScalars ℝ) (toC x) :=
    (((hf.differentiableAt (hΩ.mem_nhds hx)).hasDerivAt).hasFDerivAt).restrictScalars ℝ
  have h2 := h1.comp x (hasFDerivAt_toC x)
  have h3 := ((Complex.reCLM.hasFDerivAt.comp x h2).sub_const p).prodMk
    ((Complex.imCLM.hasFDerivAt.comp x h2).sub_const q)
  have e : (fun x => ((f (toC x)).re - p, (f (toC x)).im - q)) = fun x =>
      ((⇑Complex.reCLM ∘ f ∘ toC) x - p, (⇑Complex.imCLM ∘ f ∘ toC) x - q) := rfl
  rw [e, h3.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- **The data `HalfComp` of a holomorphic embedding `f`**, defined on the open part `Ω` of the
half-plane `{σ Re z > 0}`, followed by the translation by `-(p, q)`. -/
theorem halfComp_of_holo {σ : ℝ} (hσ : σ ≠ 0) {k : ℕ} {c B A M : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hA : 0 ≤ A) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩσ : ∀ z ∈ Ω, 0 < σ * z.re)
    (hΩp : ∀ z, z + Complex.I ∈ Ω ↔ z ∈ Ω) {D' : Set (ℝ × ℝ)} (hD' : IsOpen D')
    (hcov : ∀ x ∈ halfCyl σ, toC x ∈ Ω ∨ x ∈ D') {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hper : ∀ z ∈ Ω, f (z + Complex.I) = f z + Complex.I) (hinj : InjModI Ω f)
    (hlow : ∀ z ∈ Ω, c ≤ ‖deriv f z‖) (hbd : ∀ j ≤ k, ∀ z ∈ Ω, ‖deriv^[j + 1] f z‖ ≤ B)
    (p q : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (halfCyl σ))
    (hgp : ∀ s t, 0 < σ * s → g (s, t + 1) = g (s, t))
    (hgA : JetDom (halfCyl σ) k (fun _ => A) g) (hg0 : ∀ x ∈ D', g x = 0)
    (hdisp : ∀ x, toC x ∈ Ω → g x ≠ 0 → |x.1| ≤ |(f (toC x)).re - p| + M) :
    HalfComp σ k (c ^ 2) B A M (toC ⁻¹' Ω) D' (fun x => (f (toC x)).re - p)
      (fun x => (f (toC x)).im - q) g := by
  have hU : IsOpen (toC ⁻¹' Ω) := hΩ.preimage continuous_toC
  have hI : ∀ s t : ℝ, toC (s, t + 1) = toC (s, t) + Complex.I := fun s t => by
    simp only [toC]; push_cast; ring
  -- the two components as real parts
  have hfp : DifferentiableOn ℂ (fun z => f z - (p + q * Complex.I)) Ω := hf.sub_const _
  have e1 : (fun x => (f (toC x)).re - p) = reOf 1 (fun z => f z - (p + q * Complex.I)) := by
    funext x; simp [reOf]
  have e2 : (fun x => (f (toC x)).im - q) =
      reOf (-Complex.I) (fun z => f z - (p + q * Complex.I)) := by
    funext x; simp [reOf]
  have hd1 : EqOn (deriv fun z => f z - (p + q * Complex.I)) (deriv f) Ω := fun z _ => by
    rw [deriv_sub_const]
  have hj : ∀ c : ℂ, ‖c‖ ≤ 1 → JetDom (toC ⁻¹' Ω) k (fun _ => B)
      (reOf c (deriv fun z => f z - (p + q * Complex.I))) := fun c hc => by
    refine jetDom_reOf hΩ (hfp.deriv hΩ) hc fun j hj z hz => ?_
    rw [iterate_deriv_congr hΩ hd1 j hz, ← Function.iterate_succ_apply]
    exact hbd j hj z hz
  refine
    { hσ := hσ
      c_pos := by positivity
      B_nonneg := hB
      A_nonneg := hA
      isOpen_D := hU
      isOpen_D' := hD'
      sub := fun x hx => by have := hΩσ _ hx; rwa [toC_re] at this
      cover := fun x hx => hcov x hx
      per_D := fun s t => by rw [mem_preimage, hI, hΩp]; rfl
      smooth₁ := by rw [e1]; exact contDiffOn_reOf hΩ hfp 1
      smooth₂ := by rw [e2]; exact contDiffOn_reOf hΩ hfp _
      smooth_h := hg
      per₁ := fun s t h => by simp only [hI]; rw [hper _ h]; simp
      per₂ := fun s t h => by simp only [hI]; rw [hper _ h]; simp; ring
      per_h := hgp
      inj := fun x hx y hy m h1 h2 => ?_
      det := fun x hx => ?_
      jet := ⟨?_, ?_, ?_, ?_⟩
      jet_h := hgA
      h_zero := hg0
      disp := fun x hx h => hdisp x hx h }
  · obtain ⟨m', hm'⟩ := hinj _ hx _ hy m (by
      apply Complex.ext
      · simp; linarith
      · simp; linarith)
    refine ⟨m', Prod.ext ?_ ?_⟩
    · have := congrArg Complex.re hm'; simpa using this
    · have := congrArg Complex.im hm'; simpa using this
  · rw [det_of_holo hΩ hf p q hx, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hc.le (hlow _ hx) 2
  · rw [e1]; exact (hj 1 (by simp)).congr hU (Ds_reOf hΩ hfp 1).symm
  · rw [e2]; exact (hj _ (by simp)).congr hU (Ds_reOf hΩ hfp _).symm
  · rw [e1]; exact (hj (1 * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hfp 1).symm
  · rw [e2]; exact (hj (-Complex.I * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hfp _).symm

/-- Convergence of the components, from the convergence of the complex derivatives. -/
lemma jetConv_of_holo {Ω : Set ℂ} (hΩ : IsOpen Ω) {k : ℕ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) Ω) (hg : DifferentiableOn ℂ g Ω)
    (hc : ∀ i ≤ k, TendstoUniformlyOn (fun j => deriv^[i] (f j)) (deriv^[i] g) atTop Ω)
    {c : ℂ} (hc1 : ‖c‖ ≤ 1) :
    JetConv (toC ⁻¹' Ω) k (fun j => reOf c (f j)) (reOf c g) := fun ε hε => by
  have h1 : ∀ᶠ j in atTop, ∀ i ≤ k, ∀ z ∈ Ω, ‖deriv^[i] (f j) z - deriv^[i] g z‖ ≤ ε := by
    have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (k + 1), ∀ z ∈ Ω,
        ‖deriv^[i] (f j) z - deriv^[i] g z‖ ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro i hi
      filter_upwards [Metric.tendstoUniformlyOn_iff.1
        (hc i (by have := Finset.mem_range.1 hi; omega)) ε hε] with j hj z hz
      rw [← dist_eq_norm, dist_comm]; exact (hj z hz).le
    exact h2.mono fun j hj i hi => hj i (Finset.mem_range.2 (by omega))
  filter_upwards [hf, h1] with j hfj hj
  have h3 := jetDom_reOf (C := ε) (c := c) hΩ (hfj.sub hg) hc1 fun i hi z hz => by
    change ‖deriv^[i] (fun z => f j z - g z) z‖ ≤ ε
    rw [iterate_deriv_sub hΩ hfj hg i hz]; exact hj i hi z hz
  exact h3.congr (hΩ.preimage continuous_toC) fun x _ => by
    simp only [reOf]; rw [← Complex.sub_re]; congr 1
    simp only [Pi.sub_apply]; ring

/-! ## 3. The two sides of the neck -/

/-- `z ↦ σ F(σ z)`: for `σ = -1` the map read from the other end. -/
def sideMap (σ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := σ * F (σ * z)

/-- The part `0 < σ Re z < L` of the half-plane of the side `σ`. -/
def sideStrip (σ L : ℝ) : Set ℂ := {z | 0 < σ * z.re ∧ σ * z.re < L}

/-- The half-plane of the side `σ`. -/
def sideHalf (σ : ℝ) : Set ℂ := {z | 0 < σ * z.re}

lemma isOpen_sideHalf (σ : ℝ) : IsOpen (sideHalf σ) :=
  isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)

lemma isOpen_sideStrip (σ L : ℝ) : IsOpen (sideStrip σ L) :=
  (isOpen_sideHalf σ).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)

lemma re_ofReal_mul (σ : ℝ) (z : ℂ) : ((σ : ℂ) * z).re = σ * z.re := by simp

section Side

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {F : ℂ → ℂ}

include hσ

lemma sq_side : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num

lemma norm_side : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp

lemma sideMap_re (z : ℂ) : (F (σ * z)).re = σ * (sideMap σ F z).re := by
  rw [sideMap, re_ofReal_mul, ← mul_assoc, sq_side hσ, one_mul]

/-- The iterated derivatives of `sideMap`. -/
lemma iterate_deriv_sideMap {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω) :
    ∀ (j : ℕ) (z : ℂ), (σ : ℂ) * z ∈ Ω →
      deriv^[j] (sideMap σ F) z = (σ : ℂ) ^ (j + 1) * deriv^[j] F (σ * z) := by
  intro j
  induction j with
  | zero => intro z _; simp [sideMap]
  | succ j ih =>
    intro z hz
    have hU : IsOpen {z : ℂ | (σ : ℂ) * z ∈ Ω} := hΩ.preimage (continuous_const.mul continuous_id)
    have he : deriv^[j] (sideMap σ F) =ᶠ[𝓝 z] fun w => (σ : ℂ) ^ (j + 1) * deriv^[j] F (σ * w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => ih w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he.deriv_eq]
    have h1 : HasDerivAt (deriv^[j] F) (deriv (deriv^[j] F) (σ * z)) (σ * z) :=
      ((differentiableOn_iterate_deriv hΩ hF j).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (σ : ℂ) * w) σ z := by
      simpa using (hasDerivAt_id z).const_mul (σ : ℂ)
    have h3 := (h1.scomp z h2).const_mul ((σ : ℂ) ^ (j + 1))
    have h4 : deriv (fun w => (σ : ℂ) ^ (j + 1) * deriv^[j] F (σ * w)) z = _ := h3.deriv
    rw [h4, smul_eq_mul]; ring

lemma norm_iterate_deriv_sideMap {Ω : Set ℂ} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    (j : ℕ) {z : ℂ} (hz : (σ : ℂ) * z ∈ Ω) :
    ‖deriv^[j] (sideMap σ F) z‖ = ‖deriv^[j] F (σ * z)‖ := by
  rw [iterate_deriv_sideMap hσ hΩ hF j z hz, norm_mul, norm_pow, norm_side hσ, one_pow, one_mul]

lemma mem_sideStrip_iff {L : ℝ} {z : ℂ} : z ∈ sideStrip σ L ↔ (σ : ℂ) * z ∈ neckStrip L := by
  simp only [sideStrip, neckStrip, mem_ofPred_eq, re_ofReal_mul]

lemma mem_sideHalf_iff {z : ℂ} : z ∈ sideHalf σ ↔ (σ : ℂ) * z ∈ halfPlane := by
  simp only [sideHalf, halfPlane, mem_ofPred_eq, re_ofReal_mul]

lemma add_I_side (z : ℂ) : (z + Complex.I ∈ sideHalf σ ↔ z ∈ sideHalf σ) := by
  simp [sideHalf]

/-- Periodicity on the side `σ`. -/
lemma sideMap_per {Ω : Set ℂ} (hΩ : ∀ z, z + Complex.I ∈ Ω ↔ z ∈ Ω)
    (hp : ∀ z ∈ Ω, F (z + Complex.I) = F z + Complex.I) {z : ℂ} (hz : (σ : ℂ) * z ∈ Ω) :
    sideMap σ F (z + Complex.I) = sideMap σ F z + Complex.I := by
  rcases hσ with rfl | rfl
  · simp only [sideMap, Complex.ofReal_one, one_mul] at hz ⊢; exact hp z hz
  · simp only [sideMap, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hz ⊢
    have h1 : -(z + Complex.I) + Complex.I = -z := by ring
    have h2 : -(z + Complex.I) ∈ Ω := by rw [← hΩ, h1]; exact hz
    have h3 := hp _ h2
    rw [h1] at h3
    rw [h3]; ring

lemma sideMap_inj {Ω Ω' : Set ℂ} (hi : InjModI Ω F) (hΩ : ∀ z ∈ Ω', (σ : ℂ) * z ∈ Ω) :
    InjModI Ω' (sideMap σ F) := by
  intro x hx y hy m hxy
  rcases hσ with rfl | rfl
  · simp only [sideMap, Complex.ofReal_one, one_mul] at hxy
    have h1 := hΩ x hx; have h2 := hΩ y hy
    simp only [Complex.ofReal_one, one_mul] at h1 h2
    exact hi x h1 y h2 m hxy
  · have h1 := hΩ x hx; have h2 := hΩ y hy
    simp only [sideMap, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hxy h1 h2
    obtain ⟨m', hm'⟩ := hi _ h1 _ h2 (-m) (by push_cast; linear_combination -hxy)
    exact ⟨-m', by push_cast; linear_combination -hm'⟩

lemma sideMap_differentiableOn {Ω Ω' : Set ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hΩ : ∀ z ∈ Ω', (σ : ℂ) * z ∈ Ω) : DifferentiableOn ℂ (sideMap σ F) Ω' :=
  (hF.comp ((differentiable_id.const_mul (σ : ℂ)).differentiableOn) hΩ).const_mul _

end Side

/-! ## 4. Coefficients -/

lemma jetDom_of_jetSum : ∀ {n : ℕ} {V : ℝ × ℝ → ℝ} {C : ℝ} (U : Set (ℝ × ℝ)),
    (∀ y, jetSum n V y ≤ C) → JetDom U n (fun _ => C) V
  | 0, _, _, _, h => fun x _ => h x
  | n + 1, V, C, U, h => by
    have h1 : ∀ y, |V y| + jetSum n (Ds V) y + jetSum n (Dt V) y ≤ C := h
    refine ⟨fun x _ => (abs_le_jetSum (n + 1) V x).trans (h x),
      jetDom_of_jetSum U fun y => ?_, jetDom_of_jetSum U fun y => ?_⟩
    · linarith [h1 y, abs_nonneg (V y), jetSum_nonneg n (Dt V) y]
    · linarith [h1 y, abs_nonneg (V y), jetSum_nonneg n (Ds V) y]

/-- Uniform bounds of the coefficients `V₁(x + c₁) V₂(f(x) + c₂)`, independent of the
translations. -/
lemma exists_coef_bound (k : ℕ) {B : ℝ} (hB : 0 ≤ B) {V₁ V₂ : ℝ × ℝ → ℝ} (h1 : BddSmooth V₁)
    (h2 : BddSmooth V₂) : ∃ A, 0 ≤ A ∧ ∀ {Ω : Set ℂ} {f : ℂ → ℂ}, IsOpen Ω →
      DifferentiableOn ℂ f Ω → (∀ j ≤ k, ∀ z ∈ Ω, ‖deriv^[j + 1] f z‖ ≤ B) → ∀ c₁ c₂ : ℝ × ℝ,
        JetDom (toC ⁻¹' Ω) k (fun _ => A)
          fun x => V₁ (x + c₁) * V₂ (((f (toC x)).re, (f (toC x)).im) + c₂) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h1.jetSum_bdd k
  obtain ⟨C₂, hC₂0, hC₂⟩ := h2.jetSum_bdd k
  have hK := compConst_nonneg hB k
  refine ⟨compConst B k * (C₁ * C₂), by positivity, fun {Ω f} hΩ hf hbd c₁ c₂ => ?_⟩
  have hU : IsOpen (toC ⁻¹' Ω) := hΩ.preimage continuous_toC
  have e1 : (fun x => (f (toC x)).re) = reOf 1 f := by funext x; simp [reOf]
  have e2 : (fun x => (f (toC x)).im) = reOf (-Complex.I) f := by funext x; simp [reOf]
  have hj : ∀ c : ℂ, ‖c‖ ≤ 1 → JetDom (toC ⁻¹' Ω) k (fun _ => B) (reOf c (deriv f)) :=
    fun c hc => jetDom_reOf hΩ (hf.deriv hΩ) hc fun j hj z hz => by
      rw [← Function.iterate_succ_apply]; exact hbd j hj z hz
  have hψ : MapJet (toC ⁻¹' Ω) k B (fun x => (f (toC x)).re) (fun x => (f (toC x)).im) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact (hj 1 (by simp)).congr hU (Ds_reOf hΩ hf 1).symm
    · rw [e2]; exact (hj _ (by simp)).congr hU (Ds_reOf hΩ hf _).symm
    · rw [e1]; exact (hj (1 * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hf 1).symm
    · rw [e2]; exact (hj (-Complex.I * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hf _).symm
  have h3 := JetDom.comp hU hB (n := k) (ψ₁ := fun x => (f (toC x)).re)
    (ψ₂ := fun x => (f (toC x)).im) (M := fun _ => C₁) (h := fun x => V₁ (x + c₁))
    (V := fun y => V₂ (y + c₂)) (by rw [e1]; exact contDiffOn_reOf hΩ hf 1)
    (by rw [e2]; exact contDiffOn_reOf hΩ hf _) hψ (fun _ _ => hC₁0)
    (h1.smooth.comp (contDiff_id.add contDiff_const)).contDiffOn
    (h2.smooth.comp (contDiff_id.add contDiff_const))
    (jetDom_of_jetSum _ fun y => by rw [jetSum_translate]; exact hC₁ _)
  refine h3.mono fun x _ => ?_
  rw [jetSum_translate]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₂ _) hC₁0) hK

/-- Local convergence of `V ∘ f_j`, from the convergence of the complex derivatives. -/
lemma jetDom_comp_sub {Ω : Set ℂ} (hΩ : IsOpen Ω) {k : ℕ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) Ω) (hg : DifferentiableOn ℂ g Ω)
    (hc : ∀ i ≤ k, TendstoUniformlyOn (fun j => deriv^[i] (f j)) (deriv^[i] g) atTop Ω)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ j ≤ k, ∀ z ∈ Ω, ‖deriv^[j + 1] g z‖ ≤ B)
    {V : ℝ × ℝ → ℝ} (hV : BddSmooth V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, JetDom (toC ⁻¹' Ω) k (fun _ => ε) fun x =>
      V ((f j (toC x)).re, (f j (toC x)).im) - V ((g (toC x)).re, (g (toC x)).im) := by
  classical
  have hU : IsOpen (toC ⁻¹' Ω) := hΩ.preimage continuous_toC
  -- replace the finitely many functions which are not holomorphic on `Ω`
  set f' : ℕ → ℂ → ℂ := fun j => if DifferentiableOn ℂ (f j) Ω then f j else g with hf'
  have hf'd : ∀ j, DifferentiableOn ℂ (f' j) Ω := fun j => by
    simp only [hf']; split_ifs with h
    · exact h
    · exact hg
  have hff' : ∀ᶠ j in atTop, f' j = f j := hf.mono fun j hj => by simp only [hf', if_pos hj]
  have hc' : ∀ i ≤ k, TendstoUniformlyOn (fun j => deriv^[i] (f' j)) (deriv^[i] g) atTop Ω :=
    fun i hi => (hc i hi).congr (hff'.mono fun j hj z _ => by simp only [hj])
  have e1 : ∀ f : ℂ → ℂ, (fun x => (f (toC x)).re) = reOf 1 f := fun f => by
    funext x; simp [reOf]
  have e2 : ∀ f : ℂ → ℂ, (fun x => (f (toC x)).im) = reOf (-Complex.I) f := fun f => by
    funext x; simp [reOf]
  have hj : ∀ c : ℂ, ‖c‖ ≤ 1 → JetDom (toC ⁻¹' Ω) k (fun _ => B) (reOf c (deriv g)) :=
    fun c hc => jetDom_reOf hΩ (hg.deriv hΩ) hc fun j hj z hz => by
      rw [← Function.iterate_succ_apply]; exact hbd j hj z hz
  have hψ : MapJet (toC ⁻¹' Ω) k B (reOf 1 g) (reOf (-Complex.I) g) :=
    ⟨(hj 1 (by simp)).congr hU (Ds_reOf hΩ hg 1).symm,
      (hj _ (by simp)).congr hU (Ds_reOf hΩ hg _).symm,
      (hj (1 * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hg 1).symm,
      (hj (-Complex.I * Complex.I) (by simp)).congr hU (Dt_reOf hΩ hg _).symm⟩
  have h1 := JetConv.comp hU (fun j => contDiffOn_reOf hΩ (hf'd j) 1)
    (fun j => contDiffOn_reOf hΩ (hf'd j) (-Complex.I)) (contDiffOn_reOf hΩ hg 1)
    (contDiffOn_reOf hΩ hg (-Complex.I)) hB hψ
    (jetConv_of_holo hΩ (Eventually.of_forall hf'd) hg hc' (by simp))
    (jetConv_of_holo hΩ (Eventually.of_forall hf'd) hg hc' (by simp)) hV
  filter_upwards [h1 ε hε, hff'] with j j1 j2
  rw [j2] at j1
  simpa only [← e1, ← e2] using j1

/-! ## 5. The pull-backs and their limit -/

/-- The bounds of `neck_uniform_bounds` pass to the limit. -/
lemma limit_bounds {R : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hR : Tendsto R atTop atTop)
    (hGc : ∀ (S : ℝ) (j : ℕ),
      TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G) atTop (neckStrip S))
    {c M S B : ℝ} {n : ℕ} (h : ∀ᶠ k in atTop, ∀ z : ℂ, 0 < z.re → z.re ≤ R k - S →
      c ≤ ‖deriv (F k) z‖ ∧ (∀ j ≤ n, ‖deriv^[j + 1] (F k) z‖ ≤ B) ∧ |(F k z).re - z.re| ≤ M) :
    ∀ z ∈ halfPlane, c ≤ ‖deriv G z‖ ∧ (∀ j ≤ n, ‖deriv^[j + 1] G z‖ ≤ B) ∧
      |(G z).re - z.re| ≤ M := by
  intro z hz
  have hzS : z ∈ neckStrip (z.re + 1) := ⟨hz, by linarith⟩
  have h1 : ∀ᶠ k in atTop, c ≤ ‖deriv (F k) z‖ ∧ (∀ j ≤ n, ‖deriv^[j + 1] (F k) z‖ ≤ B) ∧
      |(F k z).re - z.re| ≤ M := by
    filter_upwards [h, hR.eventually_ge_atTop (z.re + S)] with k k1 k2
    exact k1 z hz (by linarith)
  have hlim : ∀ j, Tendsto (fun k => deriv^[j] (F k) z) atTop (𝓝 (deriv^[j] G z)) := fun j =>
    (hGc _ j).tendsto_at hzS
  refine ⟨ge_of_tendsto (hlim 1).norm (h1.mono fun k hk => hk.1),
    fun j hj => le_of_tendsto (hlim (j + 1)).norm (h1.mono fun k hk => hk.2.1 j hj), ?_⟩
  refine le_of_tendsto (((Complex.continuous_re.tendsto _).comp (hlim 0)).sub_const _).abs
    (h1.mono fun k hk => hk.2.2)

/-- A property which holds almost everywhere on the cylinder holds almost everywhere after
composition with `ψ̄`. -/
lemma ae_on_of_ae {σ : ℝ} {k : ℕ} {c B A M : ℝ} {D D' : Set (ℝ × ℝ)} {ψ₁ ψ₂ h : ℝ × ℝ → ℝ}
    (X : HalfComp σ k c B A M D D' ψ₁ ψ₂ h) {P : ℝ × ℝ → Prop} (hP : ∀ᵐ y ∂cyl, P y) :
    ∀ᵐ x ∂cyl, x ∈ D → P (c51_w (ψ₁ x, ψ₂ x)) :=
  (ae_restrict_iff' X.isOpen_D.measurableSet).1
    (ae_of_ae_map X.aemeasurable_bar (X.map_ac.ae_le hP))

/-- **The one-sided pull-backs converge** (the sum of the maps (M3) and (M4) of Appendix 5.1). -/
theorem neck_pullback_tendsto {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {K : ℝ → ℝ} (hK : StepFn K) {R R' : ℕ → ℝ} (hR : Tendsto R atTop atTop) {M' : ℝ}
    (hRR' : ∀ᶠ j in atTop, |R j - R' j| ≤ M') {F : ℕ → ℂ → ℂ} {G₀ G : ℂ → ℂ} {ρ : ℝ}
    (hF : ∀ j, NeckEmbedding (R j) (F j)) (hB : BoundaryConv ρ F G₀) (hG : HalfEmbedding G)
    (hGc : ∀ (S : ℝ) (j : ℕ),
      TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G) atTop (neckStrip S))
    {τ : ℕ → ℂ} (hτ : ∀ j, (τ j).re = R' j) {V W : ℕ → H k hδ} {V₀ W₀ : H k hδ}
    (hV : Tendsto V atTop (𝓝 V₀)) (hW : Tendsto W atTop (𝓝 W₀)) :
    ∃ v : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ v x =
        valCLM k hδ V₀ (c51_w ((sideMap σ G (toC x)).re, (sideMap σ G (toC x)).im))) ∧
      (∀ P : ℝ × ℝ → Prop, (∀ᵐ y ∂cyl, P y) → ∀ᵐ x ∂cyl, 0 < σ * x.1 →
        P (c51_w ((sideMap σ G (toC x)).re, (sideMap σ G (toC x)).im))) ∧
      (∀ᶠ j in atTop, ∀ P : ℝ × ℝ → Prop, (∀ᵐ y ∂cyl, P y) →
        ∀ᵐ x ∂cyl, 0 < σ * x.1 → σ * x.1 < R j / 2 + 1 →
          P (c51_w ((sideMap σ (F j) (toC x)).re, (sideMap σ (F j) (toC x)).im))) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∃ u : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 → σ * x.1 < R j / 2 + 1 →
        valCLM k hδ u x = K (σ * (sideMap σ (F j) (toC x)).re - R' j / 2) *
            valCLM k hδ (V j) (c51_w ((sideMap σ (F j) (toC x)).re, (sideMap σ (F j) (toC x)).im)) +
          (1 - K (σ * (sideMap σ (F j) (toC x)).re - R' j / 2)) *
            valCLM k hδ (W j) (c51_w ((sideMap σ (F j) (toC x)).re - σ * (τ j).re,
              (sideMap σ (F j) (toC x)).im - σ * (τ j).im))) ∧ ‖u - v‖ ≤ ε := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ := sq_side hσ
  have habs : ∀ s : ℝ, 0 < σ * s → |s| = σ * s := fun s hs => by
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  obtain ⟨c, hc, M, S, hM0, hS0, hbds⟩ := neck_uniform_bounds hR hF hB
  obtain ⟨B, hB0, hbd⟩ := hbds k
  have hGb := limit_bounds hR hGc hbd
  -- the cut-offs as functions on the plane
  set V₁ : ℝ × ℝ → ℝ := fun y => K (σ * y.1) with hV₁
  have hV₁s : BddSmooth V₁ := by
    rcases hσ with h | h
    · have e : V₁ = fun y => K y.1 := by funext y; simp [hV₁, h]
      rw [e]; exact hK.bddSmooth
    · have e : V₁ = fun y => 1 - (fun s => 1 - K (-s)) y.1 := by funext y; simp [hV₁, h]
      rw [e]; exact hK.reflect.bddSmooth.one_sub
  obtain ⟨A₁, hA₁0, hA₁⟩ := exists_coef_bound k hB0 hV₁s hV₁s
  obtain ⟨A₂, hA₂0, hA₂⟩ := exists_coef_bound k hB0 hV₁s hV₁s.one_sub
  set A := A₁ + A₂ + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  set M₂ := M + |M'| + 6 with hM₂
  -- the maps on the side `σ`
  set f : ℕ → ℂ → ℂ := fun j => sideMap σ (F j) with hf
  set g : ℂ → ℂ := sideMap σ G with hg
  set χ : ℕ → ℝ × ℝ → ℝ := fun j x => K (σ * x.1 - (R j / 2 + 2)) with hχ
  set κ : ℕ → ℝ × ℝ → ℝ := fun j x => K (σ * (f j (toC x)).re - R' j / 2) with hκ
  have hχV : ∀ j x, χ j x = V₁ (x + (-(σ * (R j / 2 + 2)), 0)) := fun j x => by
    simp only [hχ, hV₁, Prod.fst_add]
    congr 1
    have : σ * (x.1 + -(σ * (R j / 2 + 2))) = σ * x.1 - (σ * σ) * (R j / 2 + 2) := by ring
    rw [this, hσσ, one_mul]
  have hκV : ∀ j x, κ j x = V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)) :=
    fun j x => by
      simp only [hκ, hV₁, Prod.fst_add]
      congr 1
      have : σ * ((f j (toC x)).re + -(σ * (R' j / 2))) =
        σ * (f j (toC x)).re - (σ * σ) * (R' j / 2) := by ring
      rw [this, hσσ, one_mul]
  have hχ0 : ∀ j x, R j / 2 + 3 ≤ σ * x.1 → χ j x = 0 := fun j x h => hK.zero _ (by linarith)
  have hχ1 : ∀ j x, σ * x.1 ≤ R j / 2 + 1 → χ j x = 1 := fun j x h => hK.one _ (by linarith)
  set D' : ℕ → Set (ℝ × ℝ) := fun j => {x | R j / 2 + 3 < σ * x.1} with hD'
  have hD'o : ∀ j, IsOpen (D' j) := fun j =>
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  set Ω : ℕ → Set ℂ := fun j => sideStrip σ (R j - S) with hΩ
  -- the properties of `f j` on its domain, for large `j`
  have hgood : ∀ᶠ j in atTop, R j / 2 + 3 < R j - S ∧ (∀ z ∈ Ω j, (σ : ℂ) * z ∈ neckStrip (R j)) ∧
      (∀ z ∈ Ω j, c ≤ ‖deriv (f j) z‖) ∧ (∀ i ≤ k, ∀ z ∈ Ω j, ‖deriv^[i + 1] (f j) z‖ ≤ B) ∧
      (∀ z ∈ Ω j, |σ * (f j z).re - σ * z.re| ≤ M) := by
    filter_upwards [hbd, hR.eventually_gt_atTop (2 * S + 6)] with j j1 j2
    have hin : ∀ z ∈ Ω j, (σ : ℂ) * z ∈ neckStrip (R j) := fun z hz => by
      rw [← mem_sideStrip_iff hσ]
      exact ⟨hz.1, by linarith [hz.2]⟩
    have hb : ∀ z ∈ Ω j, _ := fun z hz => j1 (σ * z) (by rw [re_ofReal_mul]; exact hz.1)
      (by rw [re_ofReal_mul]; exact hz.2.le)
    refine ⟨by linarith, hin, fun z hz => ?_, fun i hi z hz => ?_, fun z hz => ?_⟩
    · have := norm_iterate_deriv_sideMap hσ (isOpen_neckStrip _) (hF j).holo 1 (hin z hz)
      simp only [Function.iterate_one] at this
      rw [hf, this]; exact (hb z hz).1
    · rw [hf, norm_iterate_deriv_sideMap hσ (isOpen_neckStrip _) (hF j).holo _ (hin z hz)]
      exact (hb z hz).2.1 i hi
    · have := (hb z hz).2.2
      rwa [sideMap_re hσ, re_ofReal_mul] at this
  have hfd : ∀ j, (∀ z ∈ Ω j, (σ : ℂ) * z ∈ neckStrip (R j)) → DifferentiableOn ℂ (f j) (Ω j) :=
    fun j hj => sideMap_differentiableOn hσ (hF j).holo hj
  have hstripI : ∀ L z, z + Complex.I ∈ neckStrip L ↔ z ∈ neckStrip L := fun L z => by
    simp [neckStrip]
  have hΩI : ∀ j z, z + Complex.I ∈ Ω j ↔ z ∈ Ω j := fun j z => by simp [hΩ, sideStrip]
  have hΩσ : ∀ j, ∀ z ∈ Ω j, 0 < σ * z.re := fun j z hz => hz.1
  have hcov : ∀ j, R j / 2 + 3 < R j - S → ∀ x ∈ halfCyl σ, toC x ∈ Ω j ∨ x ∈ D' j := by
    intro j hj x hx
    by_cases h : σ * x.1 < R j - S
    · exact Or.inl ⟨by rw [toC_re]; exact hx, by rw [toC_re]; exact h⟩
    · exact Or.inr (show R j / 2 + 3 < σ * x.1 by linarith)
  have htoC : ∀ s t : ℝ, toC (s, t + 1) = toC (s, t) + Complex.I := fun s t => by
    simp only [toC]; push_cast; ring
  -- the general form of the data
  have hdata : ∀ᶠ j in atTop, ∀ (V₂ : ℝ × ℝ → ℝ), BddSmooth V₂ →
      (∀ y y' : ℝ × ℝ, y.1 = y'.1 → V₂ y = V₂ y') → ∀ (A' : ℝ), A' ≤ A →
      (∀ {Ω : Set ℂ} {f : ℂ → ℂ}, IsOpen Ω →
        DifferentiableOn ℂ f Ω → (∀ j ≤ k, ∀ z ∈ Ω, ‖deriv^[j + 1] f z‖ ≤ B) → ∀ c₁ c₂ : ℝ × ℝ,
          JetDom (toC ⁻¹' Ω) k (fun _ => A')
            fun x => V₁ (x + c₁) * V₂ (((f (toC x)).re, (f (toC x)).im) + c₂)) →
      ∀ (p q : ℝ), (∀ x, toC x ∈ Ω j → χ j x ≠ 0 →
          V₂ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)) ≠ 0 →
          |x.1| ≤ |(f j (toC x)).re - p| + M₂) →
        HalfComp σ k (c ^ 2) B A M₂ (toC ⁻¹' (Ω j)) (D' j) (fun x => (f j (toC x)).re - p)
          (fun x => (f j (toC x)).im - q) (fun x => χ j x *
            V₂ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0))) := by
    filter_upwards [hgood] with j ⟨j1, j2, j3, j4, j5⟩ V₂ hV₂ hV₂1 A' hA' hjet p q hdisp
    have hΩo : IsOpen (Ω j) := isOpen_sideStrip _ _
    have hU : IsOpen (toC ⁻¹' (Ω j)) := hΩo.preimage continuous_toC
    have hfj := hfd j j2
    have hper : ∀ z ∈ Ω j, f j (z + Complex.I) = f j z + Complex.I := fun z hz =>
      sideMap_per hσ (hstripI _) (hF j).per (j2 z hz)
    have hz0 : ∀ x ∈ D' j, χ j x * V₂ (((f j (toC x)).re, (f j (toC x)).im) +
        (-(σ * (R' j / 2)), 0)) = 0 := fun x hx => by
      rw [hχ0 j x (show R j / 2 + 3 < σ * x.1 from hx).le, zero_mul]
    have hχs : ContDiff ℝ ∞ (χ j) := by
      have : χ j = fun x => V₁ (x + (-(σ * (R j / 2 + 2)), 0)) := funext (hχV j)
      rw [this]; exact hV₁s.smooth.comp (contDiff_id.add contDiff_const)
    have hfs : ContDiffOn ℝ ∞ (fun x => (((f j (toC x)).re, (f j (toC x)).im) : ℝ × ℝ))
        (toC ⁻¹' (Ω j)) := by
      have e1 : (fun x => (f j (toC x)).re) = reOf 1 (f j) := by funext x; simp [reOf]
      have e2 : (fun x => (f j (toC x)).im) = reOf (-Complex.I) (f j) := by funext x; simp [reOf]
      refine ContDiffOn.prodMk ?_ ?_
      · rw [e1]; exact contDiffOn_reOf hΩo hfj 1
      · rw [e2]; exact contDiffOn_reOf hΩo hfj _
    refine halfComp_of_holo hσ0 hc hB0 hA0 hΩo (hΩσ j) (hΩI j) (hD'o j) (hcov j j1) hfj hper
      (sideMap_inj hσ (hF j).inj j2) j3 j4 p q ?_ ?_ ?_ hz0 ?_
    · intro x hx
      rcases hcov j j1 x hx with h | h
      · have h1 : ContDiffOn ℝ ∞ (fun x => χ j x * V₂ (((f j (toC x)).re, (f j (toC x)).im) +
            (-(σ * (R' j / 2)), 0))) (toC ⁻¹' (Ω j)) :=
          hχs.contDiffOn.mul ((hV₂.smooth.comp (contDiff_id.add contDiff_const)).comp_contDiffOn hfs)
        exact (h1.contDiffAt (hU.mem_nhds h)).contDiffWithinAt
      · refine ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [(hD'o j).mem_nhds h] with y hy using hz0 y hy
    · intro s t hs
      by_cases h : σ * s < R j - S
      · have hz : toC (s, t) ∈ Ω j := ⟨by rw [toC_re]; exact hs, by rw [toC_re]; exact h⟩
        have h3 : (f j (toC (s, t + 1))).re = (f j (toC (s, t))).re := by
          rw [htoC, hper _ hz]; simp
        have h4 : χ j (s, t + 1) = χ j (s, t) := rfl
        rw [h4]
        congr 1
        exact hV₂1 _ _ (by simp only [Prod.fst_add]; rw [h3])
      · rw [hz0 _ (show R j / 2 + 3 < σ * s by linarith),
          hz0 _ (show R j / 2 + 3 < σ * s by linarith)]
    · have h1 := (hjet hΩo hfj j4 (-(σ * (R j / 2 + 2)), 0) (-(σ * (R' j / 2)), 0)).mono
        (N := fun _ => A) fun _ _ => hA'
      have h2 : JetDom (toC ⁻¹' (Ω j)) k (fun _ => A) fun x => χ j x *
          V₂ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)) :=
        h1.congr hU fun x _ => by simp only [hχV]
      have h3 : JetDom (D' j) k (fun _ => A) fun x => χ j x *
          V₂ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)) :=
        JetDom.of_zero (hD'o j) (fun _ _ => hA0) hz0
      exact (h2.union h3).subset fun x hx => hcov j j1 x hx
    · intro x hx h
      exact hdisp x hx (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  -- the data near the boundary, and the far data
  have hnear : ∀ᶠ j in atTop, HalfComp σ k (c ^ 2) B A M₂ (toC ⁻¹' (Ω j)) (D' j)
      (fun x => (f j (toC x)).re - 0) (fun x => (f j (toC x)).im - 0) (fun x => χ j x *
        V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0))) := by
    filter_upwards [hdata, hgood] with j j1 j2
    refine j1 V₁ hV₁s (fun y y' h => by simp only [hV₁, h]) A₁ (by linarith) hA₁ 0 0
      fun x hx _ _ => ?_
    have h1 := abs_le.1 (j2.2.2.2.2 _ hx)
    rw [toC_re] at h1
    have h2 : |x.1| = σ * x.1 := habs _ (by have := hx.1; rwa [toC_re] at this)
    have h3 : σ * (f j (toC x)).re ≤ |(f j (toC x)).re| := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul]; rcases hσ with h | h <;> simp [h]
    rw [h2, sub_zero]
    linarith [abs_nonneg M', h1.1]
  have hfar : ∀ᶠ j in atTop, HalfComp σ k (c ^ 2) B A M₂ (toC ⁻¹' (Ω j)) (D' j)
      (fun x => (f j (toC x)).re - σ * (τ j).re) (fun x => (f j (toC x)).im - σ * (τ j).im)
      (fun x => χ j x *
        (1 - V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)))) := by
    filter_upwards [hdata, hgood, hRR'] with j j1 j2 j3
    refine j1 (fun y => 1 - V₁ y) hV₁s.one_sub (fun y y' h => by simp only [hV₁, h]) A₂
      (by linarith) hA₂ _ _ fun x hx hχx _ => ?_
    have h1 := abs_le.1 (j2.2.2.2.2 _ hx)
    rw [toC_re] at h1
    have h2 : |x.1| = σ * x.1 := habs _ (by have := hx.1; rwa [toC_re] at this)
    have h3 : σ * x.1 < R j / 2 + 3 := by
      by_contra h; exact hχx (hχ0 j x (not_lt.1 h))
    have h4 : R' j - σ * (f j (toC x)).re ≤ |(f j (toC x)).re - σ * (τ j).re| := by
      have e : R' j - σ * (f j (toC x)).re = -(σ * ((f j (toC x)).re - σ * (τ j).re)) := by
        have : σ * ((f j (toC x)).re - σ * (τ j).re) =
          σ * (f j (toC x)).re - (σ * σ) * (τ j).re := by ring
        rw [this, hσσ, hτ]; ring
      rw [e]
      refine (neg_le_abs _).trans (le_of_eq ?_)
      rw [abs_mul]; rcases hσ with h | h <;> simp [h]
    have h5 := (abs_le.1 j3).2
    rw [h2]
    linarith [le_abs_self M', h1.2]
  -- the limit data
  have hgd : DifferentiableOn ℂ g (sideHalf σ) :=
    sideMap_differentiableOn hσ hG.holo fun z hz => (mem_sideHalf_iff hσ).1 hz
  have hgnorm : ∀ i, ∀ z ∈ sideHalf σ, ‖deriv^[i] g z‖ = ‖deriv^[i] G (σ * z)‖ := fun i z hz =>
    norm_iterate_deriv_sideMap hσ isOpen_halfPlane hG.holo i ((mem_sideHalf_iff hσ).1 hz)
  have hgB : ∀ i ≤ k, ∀ z ∈ sideHalf σ, ‖deriv^[i + 1] g z‖ ≤ B := fun i hi z hz => by
    rw [hgnorm _ z hz]; exact (hGb _ ((mem_sideHalf_iff hσ).1 hz)).2.1 i hi
  have hlimdata : ∀ a : ℝ, |a| ≤ 1 → HalfComp σ k (c ^ 2) B A M₂ (toC ⁻¹' (sideHalf σ)) ∅
      (fun x => (g (toC x)).re - 0) (fun x => (g (toC x)).im - 0) (fun _ => a) := by
    intro a ha
    refine halfComp_of_holo hσ0 hc hB0 hA0 (isOpen_sideHalf σ) (fun z hz => hz) (add_I_side hσ)
      isOpen_empty (fun x hx => Or.inl (by change 0 < σ * (toC x).re; rw [toC_re]; exact hx)) hgd
      (fun z hz => sideMap_per hσ (fun z => by simp [halfPlane]) hG.per
        ((mem_sideHalf_iff hσ).1 hz))
      (sideMap_inj hσ hG.inj fun z hz => (mem_sideHalf_iff hσ).1 hz) (fun z hz => ?_) hgB 0 0
      contDiffOn_const (fun _ _ _ => rfl) ?_ (fun x hx => absurd hx (notMem_empty x))
      fun x hx _ => ?_
    · have := hgnorm 1 z hz
      simp only [Function.iterate_one] at this
      rw [this]; exact (hGb _ ((mem_sideHalf_iff hσ).1 hz)).1
    · have hb : ∀ n, JetDom (halfCyl σ) n (fun _ => A) fun _ => a := fun n => by
        have h1 : ∀ x ∈ halfCyl σ, |a| ≤ A := fun _ _ => by linarith
        cases n with
        | zero => exact h1
        | succ n =>
          exact ⟨h1, JetDom.of_zero (isOpen_halfCyl σ) (fun _ _ => hA0) fun x _ => by simp [Ds],
            JetDom.of_zero (isOpen_halfCyl σ) (fun _ _ => hA0) fun x _ => by simp [Dt]⟩
      exact hb k
    · have h1 := (hGb _ ((mem_sideHalf_iff hσ).1 hx)).2.2
      rw [sideMap_re hσ, re_ofReal_mul, toC_re] at h1
      have h2 : |x.1| = σ * x.1 := habs _ (by have : 0 < σ * (toC x).re := hx; rwa [toC_re] at this)
      have h3 : σ * (sideMap σ G (toC x)).re ≤ |(sideMap σ G (toC x)).re| := by
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [abs_mul]; rcases hσ with h | h <;> simp [h]
      rw [h2, sub_zero]
      linarith [abs_nonneg M', (abs_le.1 h1).1]
  have hY₁ := hlimdata 1 (by simp)
  have hY₀ := hlimdata 0 (by simp)
  -- the coefficients on bounded parts
  have hcoef : ∀ S' : ℝ, ∀ᶠ j in atTop, ∀ x ∈ halfCyl σ ∩ {x : ℝ × ℝ | |x.1| < S'},
      toC x ∈ Ω j ∧ χ j x = 1 ∧
        V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)) = 1 := by
    intro S'
    filter_upwards [hgood, hRR', hR.eventually_ge_atTop (2 * |S'| + S + 2 * M + |M'| + 2)]
      with j j1 j2 j3 x hx
    have hx1 : 0 < σ * x.1 := hx.1
    have hx2 : σ * x.1 < S' := by rw [← habs _ hx1]; exact hx.2
    have h1 := le_abs_self S'
    have h2 := abs_nonneg M'
    have h3 := abs_nonneg S'
    have hz : toC x ∈ Ω j := ⟨by rw [toC_re]; exact hx1, by rw [toC_re]; linarith⟩
    refine ⟨hz, hχ1 j x (by linarith), ?_⟩
    rw [← hκV]
    have h4 := (abs_le.1 (j1.2.2.2.2 _ hz)).2
    rw [toC_re] at h4
    have h5 := (abs_le.1 j2).2
    exact hK.one _ (by linarith [le_abs_self M'])
  have hUeq : ∀ S' : ℝ, halfCyl σ ∩ {x : ℝ × ℝ | |x.1| < S'} = toC ⁻¹' (sideStrip σ S') := by
    intro S'
    ext x
    simp only [mem_inter_iff, mem_preimage, sideStrip, mem_ofPred_eq, toC_re, halfCyl]
    refine and_congr_right fun h => ?_
    rw [habs _ h]
  have hloc₁ : ∀ T : ℝ × ℝ → ℝ, IsTest T → ∀ S', ∀ ε > 0, ∀ᶠ j in atTop,
      JetDom (halfCyl σ ∩ {x | |x.1| < S'}) k (fun _ => ε) fun x =>
        compFn (toC ⁻¹' (Ω j)) (fun x => (f j (toC x)).re - 0) (fun x => (f j (toC x)).im - 0)
          (fun x => χ j x * V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0))) T x -
        compFn (toC ⁻¹' (sideHalf σ)) (fun x => (g (toC x)).re - 0) (fun x => (g (toC x)).im - 0)
          (fun _ => 1) T x := by
    intro T hT S' ε hε
    have hsub : sideStrip σ S' ⊆ sideHalf σ := fun z hz => hz.1
    have h1 := jetDom_comp_sub (isOpen_sideStrip σ S') (k := k) (f := f) (g := g)
      (by
        filter_upwards [hgood, hR.eventually_ge_atTop (S' + S)] with j j1 j2
        exact (hfd j j1.2.1).mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩)
      (hgd.mono hsub) (fun i _ => by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε' hε'
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hGc S' i) ε' hε',
          hR.eventually_ge_atTop S'] with j j1 j2 z hz
        have hz1 : (σ : ℂ) * z ∈ neckStrip S' := (mem_sideStrip_iff hσ).1 hz
        rw [hg, hf, iterate_deriv_sideMap hσ isOpen_halfPlane hG.holo i z hz1.1,
          iterate_deriv_sideMap hσ (isOpen_neckStrip _) (hF j).holo i z (neckStrip_mono j2 hz1),
          dist_eq_norm, ← mul_sub, norm_mul, norm_pow, norm_side hσ, one_pow, one_mul,
          ← dist_eq_norm]
        exact j1 _ hz1) hB0 (fun i hi z hz => hgB i hi z (hsub hz)) (BddSmooth.of_test hT) hε
    filter_upwards [h1, hcoef S'] with j j1 j2
    rw [hUeq]
    rw [hUeq] at j2
    refine j1.congr ((isOpen_sideStrip σ S').preimage continuous_toC) fun x hx => ?_
    obtain ⟨k1, k2, k3⟩ := j2 x hx
    rw [HalfComp.compFn_eq hT.periodic k1, HalfComp.compFn_eq hT.periodic (hsub hx), k2, k3]
    simp only [sub_zero, one_mul]
  have hloc₀ : ∀ T : ℝ × ℝ → ℝ, IsTest T → ∀ S', ∀ ε > 0, ∀ᶠ j in atTop,
      JetDom (halfCyl σ ∩ {x | |x.1| < S'}) k (fun _ => ε) fun x =>
        compFn (toC ⁻¹' (Ω j)) (fun x => (f j (toC x)).re - σ * (τ j).re)
          (fun x => (f j (toC x)).im - σ * (τ j).im) (fun x => χ j x *
            (1 - V₁ (((f j (toC x)).re, (f j (toC x)).im) + (-(σ * (R' j / 2)), 0)))) T x -
        compFn (toC ⁻¹' (sideHalf σ)) (fun x => (g (toC x)).re - 0) (fun x => (g (toC x)).im - 0)
          (fun _ => 0) T x := by
    intro T hT S' ε hε
    filter_upwards [hcoef S'] with j j2
    refine JetDom.of_zero ((isOpen_halfCyl σ).inter
      (isOpen_lt continuous_fst.abs continuous_const)) (fun _ _ => hε.le) fun x hx => ?_
    obtain ⟨k1, k2, k3⟩ := j2 x hx
    have hx' : toC x ∈ sideHalf σ := by
      change 0 < σ * (toC x).re; rw [toC_re]; exact hx.1
    rw [HalfComp.compFn_eq hT.periodic k1, HalfComp.compFn_eq hT.periodic hx', k3]
    ring
  obtain ⟨v, hv, -⟩ := hY₁.exists_comp hδ V₀ one_pos
  have hside : ∀ x : ℝ × ℝ, 0 < σ * x.1 → toC x ∈ sideHalf σ := fun x hx => by
    change 0 < σ * (toC x).re; rw [toC_re]; exact hx
  refine ⟨v, ?_, fun P hP => ?_, ?_, fun ε hε => ?_⟩
  · filter_upwards [hv] with x hx hxs
    rw [hx hxs, compFn, indicator_of_mem (show x ∈ toC ⁻¹' (sideHalf σ) from hside x hxs)]
    simp only [sub_zero, one_mul]
  · filter_upwards [ae_on_of_ae hY₁ hP] with x hx hxs
    simpa only [sub_zero] using hx (hside x hxs)
  · filter_upwards [hnear, hgood] with j j1 j2 P hP
    filter_upwards [ae_on_of_ae j1 hP] with x hx hx1 hx2
    have hz : x ∈ toC ⁻¹' (Ω j) := ⟨by rw [toC_re]; exact hx1, by rw [toC_re]; linarith [j2.1]⟩
    simpa only [sub_zero] using hx hz
  · filter_upwards [exists_comp_tendsto hnear hY₁ hδ hloc₁ hV (half_pos hε),
      exists_comp_tendsto hfar hY₀ hδ hloc₀ hW (half_pos hε), hgood] with j j1 j2 j3
    obtain ⟨u₁, hu₁, hn₁⟩ := j1
    obtain ⟨u₂, hu₂, hn₂⟩ := j2
    refine ⟨v + u₁ + u₂, ?_, ?_⟩
    · rw [map_add, map_add]
      filter_upwards [hv, hu₁, hu₂, Lp.coeFn_add (valCLM k hδ v + valCLM k hδ u₁) (valCLM k hδ u₂),
        Lp.coeFn_add (valCLM k hδ v) (valCLM k hδ u₁)] with x h1 h2 h3 h4 h5 hx hxR
      have hz : x ∈ toC ⁻¹' (Ω j) := ⟨by rw [toC_re]; exact hx, by rw [toC_re]; linarith [j3.1]⟩
      have hz' : x ∈ toC ⁻¹' (sideHalf σ) := hside x hx
      rw [h4, Pi.add_apply, h5, Pi.add_apply, h1 hx, h2 hx, h3 hx]
      simp only [compFn, indicator_of_mem hz, indicator_of_mem hz']
      rw [← hκV, hχ1 j x hxR.le]
      simp only [hκ, hf, sub_zero]
      ring
    · have e : v + u₁ + u₂ - v = u₁ + u₂ := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)

end GWMemoir.General
