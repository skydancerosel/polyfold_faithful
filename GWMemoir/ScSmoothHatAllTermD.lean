import GWMemoir.ScSmoothHatAllTerm

/-!
# The term families are closed under derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.50,
p. 52.

The derivative in the parameter `p` of a term `g(p) · L ∘ S(c(π p)) ∘ J ∘ R` (`termFam`) is a sum of
five terms of the same kind, one level down (`termDer`):
* `dg(p)p' · L ∘ S ∘ J ∘ R ∘ incl`;
* `-g(p) (α e)ᵢ · L ∘ ∂ᵢ ∘ S ∘ J ∘ R'` and `-g(p) (γ e)ᵢ · L ∘ S ∘ J ∘ ∂ᵢ ∘ R''`, `i = s, t`,
  with `e = (dR, dϑ)(π p)(π p')`;
this is the derivative `∂_c S(c) w = -(∂_{α e} S(c) w + S(c) ∂_{γ e} w)` of `hasFDerivAt_stH`
together with the chain rule.  At `π p = 0` the derivative is `0`, by `termFam_bound`.

`isScFam_termFam`: for a coefficient in `Coef n`, the term family is in the class `IsScFam n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The coefficients `φ(dR, dϑ)` -/

section CoefD

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma clm_pair_eq (φ : ℝ × ℝ →L[ℝ] ℝ) (e : ℝ × ℝ) :
    φ e = φ (1, 0) * e.1 + φ (0, 1) * e.2 := by
  have : e = e.1 • ((1 : ℝ), (0 : ℝ)) + e.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- `q ↦ φ(dR(π q₁)(π q₂), dϑ(π q₁)(π q₂))` is in the coefficient class. -/
theorem coef_glD_lin (n : ℕ) (π : P →L[ℝ] ℂ) (φ : ℝ × ℝ →L[ℝ] ℝ) :
    Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P))
      (fun q => φ (glD (π q.1) (π q.2))) :=
  (((coef_glLengthD n π).smul (φ (1, 0))).add ((coef_glTwistD n π).smul (φ (0, 1)))).congr
    fun q _ => (clm_pair_eq φ (glD (π q.1) (π q.2))).symm

end CoefD

/-! ## 2. The derivative terms -/

section DerTerms

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} {hβ : IsCutoff β} {X Y : ScBanach}

/-- `L ∘ S ∘ J ∘ R ∘ incl`. -/
def TermD.t0 (t : TermD δ h0 hmono hβ X Y) : TermD δ h0 hmono hβ X.shift Y :=
  ⟨t.s, t.hdec, t.hper, t.k, t.L, t.R.comp (inclSc X)⟩

/-- `L ∘ ∂_s ∘ S ∘ J ∘ R'`. -/
def TermD.tS (t : TermD δ h0 hmono hβ X Y) : TermD δ h0 hmono hβ X.shift Y :=
  ⟨t.s, t.hdec, t.hper, t.k + 1, t.L.comp (dsZ δ h0 hmono t.k),
    (cstSc δ h0 hmono t.k).comp ((jSc δ h0 hmono t.k).comp t.R).shift⟩

/-- `L ∘ ∂_t ∘ S ∘ J ∘ R'`. -/
def TermD.tT (t : TermD δ h0 hmono hβ X Y) : TermD δ h0 hmono hβ X.shift Y :=
  ⟨t.s, t.hdec, t.hper, t.k + 1, t.L.comp (dtZ δ h0 hmono t.k),
    (cstSc δ h0 hmono t.k).comp ((jSc δ h0 hmono t.k).comp t.R).shift⟩

/-- `L ∘ S ∘ J ∘ ∂_s ∘ R''`. -/
def TermD.uS (t : TermD δ h0 hmono hβ X Y) : TermD δ h0 hmono hβ X.shift Y :=
  ⟨t.s, t.hdec, t.hper, t.k, t.L, (dsW δ h0 hmono t.k).comp ((jSc δ h0 hmono t.k).comp t.R).shift⟩

/-- `L ∘ S ∘ J ∘ ∂_t ∘ R''`. -/
def TermD.uT (t : TermD δ h0 hmono hβ X Y) : TermD δ h0 hmono hβ X.shift Y :=
  ⟨t.s, t.hdec, t.hper, t.k, t.L, (dtW δ h0 hmono t.k).comp ((jSc δ h0 hmono t.k).comp t.R).shift⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coefficient `-g(q₁) φ(dR, dϑ)`. -/
def cfD (π : P →L[ℝ] ℂ) (g : P → ℝ) (φ : ℝ × ℝ →L[ℝ] ℝ) (q : P × P) : ℝ :=
  -(g q.1 * φ (glD (π q.1) (π q.2)))

/-- **The derivative family** of a term family: five terms one level down. -/
def termDer (π : P →L[ℝ] ℂ) (g : P → ℝ) (t : TermD δ h0 hmono hβ X Y) (q : P × P) :
    ScOperator X.shift Y :=
  let π' := π.comp (ContinuousLinearMap.fst ℝ P P)
  termFam π' (fun q => fderiv ℝ g q.1 q.2) t.t0 q +
    termFam π' (cfD π g ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.α)) t.tS q +
    termFam π' (cfD π g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.α)) t.tT q +
    termFam π' (cfD π g ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.γ)) t.uS q +
    termFam π' (cfD π g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.γ)) t.uT q

end DerTerms

/-! ## 3. Identities between the levels -/

section Ident

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} (hβ : IsCutoff β) (s : StD)

local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma dsZ_stH (k m : ℕ) (c : ℝ × ℝ) (z : H (k + 1 + m) (hdm m))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ z = valCLM _ _ W) :
    dsZ δ h0 hmono k m (stH hβ s.hF s.α s.γ (k + 1 + m) (hdm m) c z) =
      dsH (k + m) (hdm m) (stH hβ s.hF s.α s.γ (k + m + 1) (hdm m) c W) :=
  valCLM_injective (val_dsH_eq (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl
    (stH hβ s.hF s.α s.γ (k + 1 + m) (hdm m) c z)) _
      (val_stH_eq hβ s.hF s.α s.γ c z W h))

lemma dtZ_stH (k m : ℕ) (c : ℝ × ℝ) (z : H (k + 1 + m) (hdm m))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ z = valCLM _ _ W) :
    dtZ δ h0 hmono k m (stH hβ s.hF s.α s.γ (k + 1 + m) (hdm m) c z) =
      dtH (k + m) (hdm m) (stH hβ s.hF s.α s.γ (k + m + 1) (hdm m) c W) :=
  valCLM_injective (val_dtH_eq (inclH (hdm m) (hdm m) (le_of_eq (by omega)) le_rfl
    (stH hβ s.hF s.α s.γ (k + 1 + m) (hdm m) c z)) _
      (val_stH_eq hβ s.hF s.α s.γ c z W h))

lemma dStH_apply {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ × ℝ) (W : H (n + 1) hd) (e : ℝ × ℝ) :
    dStH hβ s.hF s.α s.γ c W e =
      -((s.α e).1 • dsH n hd (stH hβ s.hF s.α s.γ (n + 1) hd c W) +
          (s.α e).2 • dtH n hd (stH hβ s.hF s.α s.γ (n + 1) hd c W) +
        ((s.γ e).1 • stH hβ s.hF s.α s.γ n hd c (dsH n hd W) +
          (s.γ e).2 • stH hβ s.hF s.α s.γ n hd c (dtH n hd W))) := by
  simp only [dStH, neg_apply, add_apply, ContinuousLinearMap.comp_apply, dirCLM_apply, map_add,
    map_smul]

lemma jSc_dsW (k m : ℕ) (Y : H (k + (m + 1)) (hdm (m + 1)))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ Y = valCLM _ _ W) :
    jSc δ h0 hmono k m (dsW δ h0 hmono k m Y) = dsH (k + m) (hdm m) W :=
  valCLM_injective (val_dsH_eq Y W h)

lemma jSc_dtW (k m : ℕ) (Y : H (k + (m + 1)) (hdm (m + 1)))
    (W : H (k + m + 1) (hdm m)) (h : valCLM _ _ Y = valCLM _ _ W) :
    jSc δ h0 hmono k m (dtW δ h0 hmono k m Y) = dtH (k + m) (hdm m) W :=
  valCLM_injective (val_dtH_eq Y W h)

end Ident

/-! ## 4. The derivative of a term family -/

section Deriv

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} {hβ : IsCutoff β}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {π : P →L[ℝ] ℂ} {g : P → ℝ}
  {X Y : ScBanach} (t : TermD δ h0 hmono hβ X Y)

local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma termDer_of_not {q : P × P} (hq : q.1 ∉ omg π) (m : ℕ) (x : X.shift m) :
    termDer π g t q m x = 0 := by
  have hq' : q ∉ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hq
  simp only [termDer, ScOperator.add_apply, termFam_of_not _ hq', add_zero]

/-- At `π p = 0` the derivative is `0`. -/
lemma termFam_hasFDerivAt_zero (hg : CoefB π g) {p : P} (hp0 : π p = 0) (m : ℕ)
    (x : X m) : HasFDerivAt (fun p' => termFam π g t p' m x) (0 : P →L[ℝ] Y m) p := by
  obtain ⟨C, N, hC, hb⟩ := termFam_bound t hg m
  have hp : p ∉ omg π := fun h => h.1 hp0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [termFam_of_not t hp, sub_zero, zero_apply]
  refine IsBigO.trans_isLittleO (g := fun h : P => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (C * (2 + ‖p‖) ^ N * ‖π‖ ^ 2 * ‖x‖) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have e : π (p + h) = π h := by rw [map_add, hp0, zero_add]
  refine (hb (p + h) x).trans ?_
  rw [e, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + ‖p + h‖) ^ N ≤ (2 + ‖p‖) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_add_le p h]) N
  have h2 : ‖π h‖ ^ 2 ≤ ‖π‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm h) 2
  calc C * (1 + ‖p + h‖) ^ N * ‖π h‖ ^ 2 * ‖x‖ ≤ C * (2 + ‖p‖) ^ N * (‖π‖ ^ 2 * ‖h‖ ^ 2) * ‖x‖ := by
        gcongr
    _ = _ := by ring

/-- The value of `termDer` at `(p, b)`, `p ∈ Ω`. -/
lemma termDer_apply {p : P} (hp : p ∈ omg π) (b : P) (m : ℕ) (ξ : X (m + 1)) :
    termDer π g t (p, b) m ξ =
      fderiv ℝ g p b • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m) (cc (π p))
        (jSc δ h0 hmono t.k m (t.R m (X.incl m ξ)))) +
      cfD π g ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.α) (p, b) • t.L m
        (dsZ δ h0 hmono t.k m (stH hβ t.s.hF t.s.α t.s.γ (t.k + 1 + m) (hdm m) (cc (π p))
          (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
            (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)))))) +
      cfD π g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.α) (p, b) • t.L m
        (dtZ δ h0 hmono t.k m (stH hβ t.s.hF t.s.α t.s.γ (t.k + 1 + m) (hdm m) (cc (π p))
          (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
            (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)))))) +
      cfD π g ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp t.s.γ) (p, b) • t.L m
        (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m) (cc (π p)) (jSc δ h0 hmono t.k m
          (dsW δ h0 hmono t.k m (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ))))) +
      cfD π g ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp t.s.γ) (p, b) • t.L m
        (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m) (cc (π p)) (jSc δ h0 hmono t.k m
          (dtW δ h0 hmono t.k m (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ))))) := by
  have hq : ((p, b) : P × P) ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hp
  simp only [termDer, ScOperator.add_apply, termFam_of_mem _ hq]
  rfl

/-- **The derivative of a term family** is `termDer`. -/
theorem termFam_famD (hg : CoefB π g) (hgd : ∀ p ∈ omg π, DifferentiableAt ℝ g p) :
    FamD (ballπ π) (termFam π g t) (termDer π g t) := by
  intro m ξ p hp
  by_cases hΩ : p ∈ omg π
  swap
  · refine ⟨0, termFam_hasFDerivAt_zero t hg (eq_zero_of_not_omg hp hΩ) m _, fun b => ?_⟩
    rw [termDer_of_not t (q := (p, b)) hΩ]; rfl
  have ha : π p ≠ 0 := hΩ.1
  obtain ⟨θ₀, hθk₀, hθ₀⟩ := exists_twist_lift_deriv ha
  obtain ⟨j, hj⟩ := hθk₀ (π p) ha
  set θ : ℂ → ℝ := fun z => θ₀ z + j with hθdef
  have hθk : ∀ z : ℂ, z ≠ 0 → ∃ k : ℤ, glTwist z = θ z + k := fun z hz => by
    obtain ⟨k, hk⟩ := hθk₀ z hz
    exact ⟨k - j, by rw [hk, hθdef]; push_cast; ring⟩
  have hθ : ∀ᶠ z in 𝓝 (π p), HasFDerivAt θ (glTwistD z) z := by
    filter_upwards [hθ₀] with z hz using hz.add_const _
  set ĉ : ℝ × ℝ := (glLength (π p), θ (π p))
  set Wv : H (t.k + m + 1) (hdm m) := inclH (hdm m) (hdm (m + 1)) le_rfl
    (hmono.monotone (Nat.le_succ m)) (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ))
  have hJ : jSc δ h0 hmono t.k m (t.R m (X.incl m ξ)) =
      inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv := by
    apply valCLM_injective
    change valCLM _ _ (t.R m (X.incl m ξ)) = valCLM _ _ (t.R (m + 1) ξ)
    rw [← t.R.incl_comm]; rfl
  have hev := termFam_eventually_lift t hΩ hθk (g := g) m
  have hev' : (fun p' => termFam π g t p' m (X.incl m ξ)) =ᶠ[𝓝 p]
      fun p' => g p' • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m) (glLength (π p'), θ (π p'))
        (inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv)) := by
    filter_upwards [hev] with p' hp'
    rw [hp', hJ]
  have hcD : HasFDerivAt (fun p' => (glLength (π p'), θ (π p'))) ((glD (π p)).comp π) p :=
    ((hasFDerivAt_glLength ha).prodMk hθ.self_of_nhds).comp p π.hasFDerivAt
  have hV := (hasFDerivAt_stH hβ t.s.hF t.s.α t.s.γ Wv ĉ).comp p hcD
  have hG := (hgd p hΩ).hasFDerivAt.smul ((t.L m).hasFDerivAt.comp p hV)
  refine ⟨_, hG.congr_of_eventuallyEq hev', fun b => ?_⟩
  -- the five terms at `(p, b)`
  have hq : ((p, b) : P × P) ∈ omg (π.comp (ContinuousLinearMap.fst ℝ P P)) := hΩ
  have hcc : cc (π p) = ĉ := Prod.ext rfl hj
  rw [termDer_apply t hΩ b m ξ, hcc]
  rw [dsZ_stH hβ t.s t.k m ĉ (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
      (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)))) Wv rfl,
    dtZ_stH hβ t.s t.k m ĉ (jSc δ h0 hmono (t.k + 1) m (cstSc δ h0 hmono t.k m
      (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)))) Wv rfl,
    jSc_dsW t.k m (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)) Wv rfl,
    jSc_dtW t.k m (jSc δ h0 hmono t.k (m + 1) (t.R (m + 1) ξ)) Wv rfl, hJ]
  refine Eq.trans (b := g p • t.L m (dStH hβ t.s.hF t.s.α t.s.γ ĉ Wv (glD (π p) (π b))) +
    fderiv ℝ g p b • t.L m (stH hβ t.s.hF t.s.α t.s.γ (t.k + m) (hdm m) ĉ
      (inclH (hdm m) (hdm m) (Nat.le_succ (t.k + m)) le_rfl Wv))) rfl ?_
  rw [dStH_apply]
  erw [map_neg (t.L m), map_add (t.L m), map_add (t.L m), map_add (t.L m), map_smul (t.L m),
    map_smul (t.L m), map_smul (t.L m), map_smul (t.L m)]
  simp only [cfD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  module

end Deriv

/-! ## 5. The induction -/

section Ind

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable {β : ℝ → ℝ} {hβ : IsCutoff β} {Y : ScBanach}

/-- **The term families are in the class `IsScFam n`** when the coefficient is in `Coef n`. -/
theorem isScFam_termFam (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (π : P →L[ℝ] ℂ) {X : ScBanach} (t : TermD δ h0 hmono hβ X Y) {g : P → ℝ},
    Coef n P π g → IsScFam n P X Y (ballπ π) (termFam π g t) := by
  induction n with
  | zero => intro P _ _ π X t g hg; exact termFam_famC t hg
  | succ n ih =>
    intro P _ _ π X t g hg
    refine ⟨termFam_famC t hg.coefB, termDer π g t, termFam_famD t hg.coefB hg.2.1, ?_⟩
    rw [← ballπ_fst]
    have hg1 : Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (fun q => g q.1) :=
      hg.of_succ.comp_clm (ContinuousLinearMap.fst ℝ P P) rfl
    have hc : ∀ φ : ℝ × ℝ →L[ℝ] ℝ,
        Coef n (P × P) (π.comp (ContinuousLinearMap.fst ℝ P P)) (cfD π g φ) := fun φ =>
      (hg1.mul (coef_glD_lin n π φ)).neg
    exact ((((ih _ t.t0 hg.2.2).add (ih _ t.tS (hc _))).add (ih _ t.tT (hc _))).add
      (ih _ t.uS (hc _))).add (ih _ t.uT (hc _))

end Ind

end GWMemoir.Neck
