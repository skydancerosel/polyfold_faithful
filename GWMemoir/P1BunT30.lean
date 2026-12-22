import GWMemoir.P1BunT21
import GWMemoir.P1BunT29

/-!
# The coefficients of the fibre map of the node chart: matrices and smoothness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4 (pp. 101–121): the fibre map `NA` of `GWMemoir.P1BunT20` from the chart with one
node to the smooth chart, written with coefficients which depend on the parameters `λ`, on the
point `y` and on the value `c` of the section `ξ` of the smooth chart.

Let `λ ↦ (a(λ), N_λ)` be parameters (`P1BvPar`).  At a point `y = φ_i⁻¹(x)` of a disc and a value
`c` in its chart put `z = Θ_a(y)`, `e = ex(y, c)`, `w = N_λ⁻¹(e)`: when `N_λ ∘ G ∘ Θ_a = ex(ξ)`
this is `w = G(z)`.  Maps between tangent spaces of `S²` are written as maps of `ℝ³`.

* `p1bvAmb`, `p1bvAmb_smooth`, **`p1bvAmb_incD`**: the derivative of a family of maps of `S²`;
* `p1bvMm c x x' = dσ_c⁻¹ ∘ dσ_c : ℝ³ → ℝ³`, **`p1bvMm_incD`**: `T_{c → x'} T_{x → c}`;
* **`p1bvMP`**, **`p1bvPi`**: the factors `Γ⁻¹ dN` and `dN⁻¹ Γ`;
* **`p1bvG1`**, **`p1bvG2`**, **`p1bvH1`**, **`p1bvH2`**: the four coefficient matrices, and
  `p1bvG1_smooth`, …: each is smooth at the points where `P1BvGood` holds;
* **`p1bv_good_nhds`**: `P1BvGood` is an open condition.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Derivatives of families of maps of `S²` -/

section Amb

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The derivative of `w ↦ Φ(λ, w)` as a map of `ℝ³`.** -/
def p1bvAmb (Φ : P × S2 → S2) (r : P × E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ (fun v : E3 => (Φ (r.1, retr v) : E3)) r.2

theorem p1bvAmb_smooth {Φ : P × S2 → S2} {l : P} {w : S2}
    (h : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ (l, w)) :
    ContDiffAt ℝ ∞ (p1bvAmb Φ) (l, (w : E3)) := by
  have hr : ContMDiffAt 𝓘(ℝ, (P × E3) × E3) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
      (fun r : (P × E3) × E3 => ((r.1.1, retr r.2) : P × S2)) ((l, (w : E3)), (w : E3)) := by
    refine ContMDiffAt.prodMk ?_ ?_
    · exact (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt
    · have hs : ContMDiffAt 𝓘(ℝ, (P × E3) × E3) 𝓘(ℝ, E3) ∞ (fun r : (P × E3) × E3 => r.2)
          ((l, (w : E3)), (w : E3)) := contDiff_snd.contMDiff.contMDiffAt
      exact ContMDiffAt.comp (g := retr) ((l, (w : E3)), (w : E3)) (contMDiffAt_retr w) hs
  have h' : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ (l, retr (w : E3)) := by
    rwa [retr_coe]
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (r : P × E3) (v : E3) =>
      ((Φ (r.1, retr v) : S2) : E3)) ((l, (w : E3)), (w : E3)) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    exact (contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp _
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) _ h' hr)
  exact ContDiffAt.fderiv (m := ∞) h1 contDiffAt_snd (by simp)

/-- **`p1bvAmb Φ (l, w) (Tι v) = Tι (dΦ_l(w) v)`.** -/
theorem p1bvAmb_incD {Φ : P × S2 → S2} {l : P} {w : S2}
    (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (l, w)) w) (v : E2) :
    p1bvAmb Φ (l, (w : E3)) (incD w v) =
      incD (Φ (l, w)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (l, w)) w v) := by
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (w : E3) :=
    (contMDiffAt_retr w).mdifferentiableAt (by simp)
  have h' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (l, w)) (retr (w : E3)) := by
    rwa [retr_coe]
  have hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ (l, retr (w : E3))) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  have e : p1bvAmb Φ (l, (w : E3)) =
      (incD (Φ (l, retr (w : E3)))).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (l, w))
        (retr (w : E3))).comp (retrD w)) := by
    have h1 := mfderiv_comp (w : E3) hv (h'.comp (w : E3) hr)
    have h2 := mfderiv_comp (w : E3) h' hr
    refine (mfderiv_eq_fderiv (f := fun v : E3 => (Φ (l, retr v) : E3))).symm.trans ?_
    refine h1.trans ?_
    exact congrArg (fun T : E3 →L[ℝ] E2 => (incD (Φ (l, retr (w : E3)))).comp T) h2
  rw [e]
  change incD (Φ (l, retr (w : E3))) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w => Φ (l, w))
    (retr (w : E3)) (retrD w (incD w v))) = _
  rw [retrD_incD, retr_coe]

end Amb

/-! ## 2. Changes of charts as maps of `ℝ³` -/

/-- **`dσ_c⁻¹(σ_c x') ∘ dσ_c(x)`.** -/
def p1bvMm (c x x' : E3) : E3 →L[ℝ] E3 :=
  (fderiv ℝ (p1lSinv c) (p1lS c x')).comp (fderiv ℝ (p1lS c) x)

theorem p1bvMm_smooth {q : E3 × E3 × E3} (h : 1 + inner ℝ q.1 q.2.1 ≠ 0)
    (h' : 1 + inner ℝ q.1 q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2) q := by
  have hS : ∀ {x : E3}, 1 + inner ℝ q.1 x ≠ 0 →
      ContDiffAt ℝ ∞ (Function.uncurry fun (q : E3 × E3 × E3) (y : E3) => p1lS q.1 y) (q, x) :=
    fun {x} hx => ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun r : (E3 × E3 × E3) × E3 => (r.1.1, r.2)) (q, x)
      (contDiffAt_p1lS (q := (q.1, x)) hx)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have h2 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => fderiv ℝ (p1lS q.1) q.2.1) q :=
    ContDiffAt.fderiv (m := ∞) (hS h) (contDiffAt_fst.comp _ contDiffAt_snd) (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1lS q.1 q.2.2) q :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : E3 × E3 × E3 => (q.1, q.2.2)) q (contDiffAt_p1lS (q := (q.1, q.2.2)) h')
      (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  have h4 : ContDiffAt ℝ ∞ (Function.uncurry fun (q : E3 × E3 × E3) (y : E3) => p1lSinv q.1 y)
      (q, p1lS q.1 q.2.2) :=
    (contDiff_p1lSinv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  exact (ContDiffAt.fderiv (m := ∞) h4 h3 (by simp)).clm_comp h2

/-- **`p1bvMm c x x' (Tι v) = Tι (T_{c → x'} T_{x → c} v)`.** -/
theorem p1bvMm_incD {c x x' : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) c).source)
    (hx' : x' ∈ (extChartAt 𝓘(ℝ, E2) c).source) (v : E2) :
    p1bvMm c x x' (incD x v) = incD x' (tangentCoordChange 𝓘(ℝ, E2) c x' x'
      (tangentCoordChange 𝓘(ℝ, E2) x c x v)) := by
  set u := tangentCoordChange 𝓘(ℝ, E2) x c x v
  have h1 : fderiv ℝ (p1lS (c : E3)) x (incD x v) = chartV c u := p1lT_eq_chartV c hx v
  have h2 : p1lS (c : E3) x' = chartV c (extChartAt 𝓘(ℝ, E2) c x') := (chartV_extChartAt c hx').symm
  have h3 : s2Inc c = p1lSinv (c : E3) ∘ chartV c := funext fun w => p1lSinv_chartV c w
  have h4 : fderiv ℝ (s2Inc c) (extChartAt 𝓘(ℝ, E2) c x') u =
      fderiv ℝ (p1lSinv (c : E3)) (chartV c (extChartAt 𝓘(ℝ, E2) c x')) (chartV c u) := by
    rw [h3, fderiv_comp _ (differentiable_p1lSinv _ _) (chartV c).differentiableAt,
      ContinuousLinearMap.fderiv]
    rfl
  change fderiv ℝ (p1lSinv (c : E3)) (p1lS c x') (fderiv ℝ (p1lS (c : E3)) x (incD x v)) = _
  rw [h1, h2, ← h4, fderiv_s2Inc, (extChartAt 𝓘(ℝ, E2) c).left_inv hx']
  rfl

/-- The chart at `c` contains `x` when `1 + ⟨c, x⟩ ≠ 0`. -/
lemma p1bv_source_iff {c x : S2} :
    x ∈ (extChartAt 𝓘(ℝ, E2) c).source ↔ 1 + inner ℝ (c : E3) (x : E3) ≠ 0 := by
  constructor
  · intro hx
    have h := p1lSinv_chartV c (extChartAt 𝓘(ℝ, E2) c x)
    rw [(extChartAt 𝓘(ℝ, E2) c).left_inv hx] at h
    rw [h]
    exact p1lSinv_ne (norm_eq_of_mem_sphere c) (inner_chartV_centre c _)
  · intro h
    refine p1ns_mem_source fun hx => h ?_
    have e : (x : E3) = -(c : E3) := congrArg (Subtype.val : S2 → E3) hx
    rw [e, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c]
    norm_num

/-! ## 3. The parameters and the maps `z`, `e`, `w` -/

/-- **Parameters** `λ ↦ (a(λ), N_λ)`. -/
structure P1BvPar (d : ℕ) where
  a : (Fin d → ℝ) → ℂ
  N : (Fin d → ℝ) → HolAutS2

/-- The parameters are smooth at `λ`, with `0 < |a(λ)| < 1/2`. -/
structure P1BvPar.SmAt {d : ℕ} (π : P1BvPar d) (l : Fin d → ℝ) : Prop where
  ha : π.a l ∈ t4kΛ
  sa : ContDiffAt ℝ ∞ π.a l
  sφ : ∀ w : S2, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (l, w)
  sψ : ∀ w : S2, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (l, w)

section Maps

variable {d : ℕ} (π : P1BvPar d) (s : Fin 3) (zi : S2) (ε : ℝ)

/-- The point of the chart and the value of the section. -/
def p1bvXc (q : P1BvArg d) : E2 × E2 := (sphere3.place zi ε q.1, q.2.2)

/-- `z = Θ_a(y)`, `y = φ_i⁻¹(x)`. -/
def p1bvZ (q : P1BvArg d) : S2 :=
  p1nsThf s (π.a q.2.1, (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1))

/-- `e = ex(y, c)`. -/
def p1bvE (q : P1BvArg d) : S2 := s2Ex zi (p1bvXc zi ε q)

/-- `w = N_λ⁻¹(e)`. -/
def p1bvW (q : P1BvArg d) : S2 := (π.N q.2.1).ψ (p1bvE zi ε q)

/-- **The domain of the coefficients.** -/
structure P1BvGood (q : P1BvArg d) : Prop where
  par : π.SmAt q.2.1
  xc : p1bvXc zi ε q ∈ s2Good jStd zi
  src : p1bvW π zi ε q ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen (p1bvZ π s zi ε q))).source
  top : p1bvW π zi ε q ∈ (φp).source ∨ p1nsHt (p1bvZ π s zi ε q) < 21 / 25

variable {π s zi ε} {q : P1BvArg d}

lemma contDiff_p1bvXc : ContDiff ℝ ∞ (p1bvXc (d := d) zi ε) :=
  ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)

lemma p1bvLam_smooth : ContDiffAt ℝ ∞ (fun q : P1BvArg d => q.2.1) q :=
  (contDiff_fst.comp contDiff_snd).contDiffAt

lemma p1bvZ_smooth (h : π.SmAt q.2.1) : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
    (p1bvZ π s zi ε) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, ℂ) ∞ (fun q : P1BvArg d => π.a q.2.1) q :=
    (ContDiffAt.comp q h.sa p1bvLam_smooth).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _)
      ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) q
    (contMDiffAt_p1nsThf s h.ha _) (h1.prodMk h2)

lemma p1bvE_smooth : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (p1bvE (d := d) zi ε) q :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, E2 × E2)) q (contMDiff_s2Ex zi _)
    contDiff_p1bvXc.contMDiff.contMDiffAt

lemma p1bvW_smooth (h : π.SmAt q.2.1) : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
    (p1bvW π zi ε) q :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) q (h.sψ _)
    (p1bvLam_smooth.contMDiffAt.prodMk p1bvE_smooth)

/-- The coordinates in `ℝ³` of a smooth map into `S²`. -/
lemma p1bv_coe {f : P1BvArg d → S2} (h : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ f q) :
    ContDiffAt ℝ ∞ (fun q => (f q : E3)) q :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp q h)

/-- **`P1BvGood` is an open condition.** -/
theorem p1bv_good_nhds (hsm : ∀ᶠ l in 𝓝 q.2.1, π.SmAt l) (h : P1BvGood π s zi ε q) :
    ∀ᶠ q' in 𝓝 q, P1BvGood π s zi ε q' := by
  have hz := (p1bvZ_smooth (s := s) (zi := zi) (ε := ε) h.par).continuousAt
  have hw := (p1bvW_smooth (zi := zi) (ε := ε) h.par).continuousAt
  have h1 : ∀ᶠ q' : P1BvArg d in 𝓝 q, π.SmAt q'.2.1 :=
    (p1bvLam_smooth (q := q)).continuousAt.eventually hsm
  have h2 : ∀ᶠ q' in 𝓝 q, p1bvXc zi ε q' ∈ s2Good jStd zi :=
    contDiff_p1bvXc.continuous.continuousAt.eventually (isOpen_s2Good.mem_nhds h.xc)
  have hcz : ContinuousAt (fun q' => p1lCen (p1bvZ π s zi ε q' : E3)) q :=
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen _).continuousAt
      (continuous_subtype_val.continuousAt.comp hz)
  have h3 : ∀ᶠ q' in 𝓝 q, 1 + inner ℝ (p1lCen (p1bvZ π s zi ε q' : E3))
      (p1bvW π zi ε q' : E3) ≠ 0 :=
    (continuousAt_const.add (hcz.inner (continuous_subtype_val.continuousAt.comp hw))).eventually_ne
      (p1bv_source_iff.1 h.src)
  have h4 : ∀ᶠ q' in 𝓝 q, p1bvW π zi ε q' ∈ (φp).source ∨
      p1nsHt (p1bvZ π s zi ε q') < 21 / 25 := by
    rcases h.top with ht | ht
    · exact (hw.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)).mem_nhds
        ht)).mono fun _ => Or.inl
    · exact ((contMDiff_p1nsHt.continuous.continuousAt.comp hz).eventually_lt_const ht).mono
        fun _ => Or.inr
  filter_upwards [h1, h2, h3, h4] with q' a1 a2 a3 a4
  exact ⟨a1, a2, p1bv_source_iff.2 a3, a4⟩

/-! ## 4. The four coefficient matrices -/

variable (π s zi ε)

/-- **`Γ⁻¹ ∘ dN(w)`**, on `ℝ³`, read at the end in the chart at `z_i`. -/
def p1bvMP (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  (p1btaGm jStd zi (p1bvXc zi ε q)).comp
    (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2) (q.2.1, (p1bvW π zi ε q : E3)))

/-- **`dN⁻¹(e) ∘ Γ`**, with values in `ℝ³`, read at the beginning in the chart at `z_i`. -/
def p1bvPi (q : P1BvArg d) : E2 →L[ℝ] E3 :=
  (p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2) (q.2.1, (p1bvE zi ε q : E3))).comp
    ((fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε q))).comp (s2Gam jStd zi (p1bvXc zi ε q)))

/-- `(1 + χ(z)) Γ⁻¹ dN M`. -/
def p1bvG1 (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  (1 + p1bu1Chi (p1bvZ π s zi ε q)) • (p1bvMP π zi ε q).comp
    (p1bvMm (p1lCen (p1bvZ π s zi ε q)) (p1bvZ π s zi ε q) (p1bvW π zi ε q))

/-- `χ(z) Γ⁻¹ dN K`. -/
def p1bvG2 (q : P1BvArg d) : E2 →L[ℝ] E2 :=
  p1bu1Chi (p1bvZ π s zi ε q) • (p1bvMP π zi ε q).comp
    (fderiv ℝ (s2Inc (pt 2)) (p1bt9fR (pt 2) (p1bvW π zi ε q)))

/-- `(1 - χ(z)²) M⁻¹ dN⁻¹ Γ`. -/
def p1bvH1 (q : P1BvArg d) : E2 →L[ℝ] E3 :=
  (1 - p1bu1Chi (p1bvZ π s zi ε q) ^ 2) •
    (p1bvMm (p1lCen (p1bvZ π s zi ε q)) (p1bvW π zi ε q) (p1bvZ π s zi ε q)).comp (p1bvPi π zi ε q)

/-- `(1 - (1 - χ(z)²)²) K⁻¹ dN⁻¹ Γ`. -/
def p1bvH2 (q : P1BvArg d) : E2 →L[ℝ] E2 :=
  (1 - (1 - p1bu1Chi (p1bvZ π s zi ε q) ^ 2) ^ 2) •
    (fderiv ℝ (p1bt9fR (pt 2)) (p1bvW π zi ε q : E3)).comp (p1bvPi π zi ε q)

variable {π s zi ε}

lemma p1bvChi_smooth (h : π.SmAt q.2.1) :
    ContDiffAt ℝ ∞ (fun q => p1bu1Chi (p1bvZ π s zi ε q)) q :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2))
    (g := p1nsCut (21 / 25) (43 / 50)) (f := p1bvZ π s zi ε) q (contMDiff_p1nsCut (21 / 25) (43 / 50) _) (p1bvZ_smooth h))

/-- Below the height `21/25` the cut-off is locally zero. -/
lemma p1bvChi_zero (h : π.SmAt q.2.1) (ht : p1nsHt (p1bvZ π s zi ε q) < 21 / 25) :
    ∀ᶠ q' in 𝓝 q, p1bu1Chi (p1bvZ π s zi ε q') = 0 := by
  have hz := (p1bvZ_smooth (s := s) (zi := zi) (ε := ε) h).continuousAt
  filter_upwards [(contMDiff_p1nsHt.continuous.continuousAt.comp hz).eventually_lt_const ht]
    with q' hq'
  by_contra hc
  exact absurd (p1bu1Chi_ht hc) (not_lt.2 (le_of_lt hq'))

lemma p1bvP_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvMP π zi ε) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => p1btaGm jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp q ((p1bta_contDiffOn_Gm jStd zi).contDiffAt (isOpen_s2Good.mem_nhds h.xc))
      contDiff_p1bvXc.contDiffAt
  refine h1.clm_comp ?_
  exact ContDiffAt.comp (g := p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).φ q.2))
    (f := fun q : P1BvArg d => (q.2.1, (p1bvW π zi ε q : E3))) q
    (p1bvAmb_smooth (h.par.sφ _)) (p1bvLam_smooth.prodMk (p1bv_coe (p1bvW_smooth h.par)))

lemma p1bvPi_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvPi π zi ε) q := by
  have hdom : p1bvXc zi ε q ∈ s2Dom zi := s2Good_sub jStd zi h.xc
  have hx := (contDiff_p1bvXc (d := d) (zi := zi) (ε := ε)).contDiffAt (x := q)
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2Gam jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2Gam jStd zi) (f := p1bvXc (d := d) zi ε) q ((contDiffOn_s2Gam jStd zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds hdom)) hx
  have h2 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2E zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2E zi) (f := p1bvXc (d := d) zi ε) q ((contDiffOn_s2E zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds hdom)) hx
  have h3 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε q))) q :=
    ContDiffAt.comp q ((contDiff_s2Inc zi).fderiv_right (m := ∞) (by simp)).contDiffAt h2
  refine ContDiffAt.clm_comp ?_ (h3.clm_comp h1)
  exact ContDiffAt.comp (g := p1bvAmb (fun q : (Fin d → ℝ) × S2 => (π.N q.1).ψ q.2))
    (f := fun q : P1BvArg d => (q.2.1, (p1bvE zi ε q : E3))) q
    (p1bvAmb_smooth (h.par.sψ _)) (p1bvLam_smooth.prodMk (p1bv_coe p1bvE_smooth))

lemma p1bvCenZ_smooth (h : π.SmAt q.2.1) :
    ContDiffAt ℝ ∞ (fun q => p1lCen (p1bvZ π s zi ε q : E3)) q :=
  ContDiffAt.comp (g := p1lCen) (f := fun q => (p1bvZ π s zi ε q : E3)) q (contDiffAt_p1lCen _) (p1bv_coe (p1bvZ_smooth h))

lemma p1bvMm_smooth_zw (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (fun q =>
    p1bvMm (p1lCen (p1bvZ π s zi ε q)) (p1bvZ π s zi ε q) (p1bvW π zi ε q)) q :=
  ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2)
    (f := fun q => (p1lCen (p1bvZ π s zi ε q), (p1bvZ π s zi ε q : E3), (p1bvW π zi ε q : E3))) q
    (p1bvMm_smooth (p1lCen_ne _) (p1bv_source_iff.1 h.src))
    ((p1bvCenZ_smooth h.par).prodMk ((p1bv_coe (p1bvZ_smooth h.par)).prodMk
      (p1bv_coe (p1bvW_smooth h.par))))

lemma p1bvMm_smooth_wz (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (fun q =>
    p1bvMm (p1lCen (p1bvZ π s zi ε q)) (p1bvW π zi ε q) (p1bvZ π s zi ε q)) q :=
  ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2)
    (f := fun q => (p1lCen (p1bvZ π s zi ε q), (p1bvW π zi ε q : E3), (p1bvZ π s zi ε q : E3))) q
    (p1bvMm_smooth (p1bv_source_iff.1 h.src) (p1lCen_ne _))
    ((p1bvCenZ_smooth h.par).prodMk ((p1bv_coe (p1bvW_smooth h.par)).prodMk
      (p1bv_coe (p1bvZ_smooth h.par))))

theorem p1bvG1_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvG1 π s zi ε) q :=
  (contDiffAt_const.add (p1bvChi_smooth h.par)).smul
    ((p1bvP_smooth h).clm_comp (p1bvMm_smooth_zw h))

theorem p1bvH1_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvH1 π s zi ε) q :=
  (contDiffAt_const.sub ((p1bvChi_smooth h.par).pow 2)).smul
    ((p1bvMm_smooth_wz h).clm_comp (p1bvPi_smooth h))

theorem p1bvG2_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvG2 π s zi ε) q := by
  rcases h.top with ht | ht
  · have h1 : ContDiffAt ℝ ∞ (fun q => p1bt9fR (pt 2) (p1bvW π zi ε q : E3)) q :=
      ContDiffAt.comp (g := p1bt9fR (pt 2)) (f := fun q => (p1bvW π zi ε q : E3)) q
        (p1bt9_contDiffAt_fR (pt 2) _ ht) (p1bv_coe (p1bvW_smooth h.par))
    have h2 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (s2Inc (pt 2))
        (p1bt9fR (pt 2) (p1bvW π zi ε q : E3))) q :=
      ContDiffAt.comp q ((contDiff_s2Inc (pt 2)).fderiv_right (m := ∞) (by simp)).contDiffAt h1
    exact (p1bvChi_smooth h.par).smul ((p1bvP_smooth h).clm_comp h2)
  · refine (contDiffAt_const (c := (0 : E2 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    filter_upwards [p1bvChi_zero h.par ht] with q' hq'
    rw [p1bvG2, hq', zero_smul]

theorem p1bvH2_smooth (h : P1BvGood π s zi ε q) : ContDiffAt ℝ ∞ (p1bvH2 π s zi ε) q := by
  rcases h.top with ht | ht
  · have h2 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (p1bt9fR (pt 2)) (p1bvW π zi ε q : E3)) q :=
      ContDiffAt.comp q ((p1bt9_contDiffAt_fR (pt 2) _ ht).fderiv_right (m := ∞) (by simp))
        (p1bv_coe (p1bvW_smooth h.par))
    exact (contDiffAt_const.sub ((contDiffAt_const.sub ((p1bvChi_smooth h.par).pow 2)).pow 2)).smul
      (h2.clm_comp (p1bvPi_smooth h))
  · refine (contDiffAt_const (c := (0 : E2 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    filter_upwards [p1bvChi_zero h.par ht] with q' hq'
    rw [p1bvH2, hq']
    norm_num

end Maps

end GWMemoir
