import GWMemoir.P1NN90

/-!
# Two ghost-bubble charts of one stratum: the domain map of the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17
(the transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over a gluing parameter `a′ ≠ 0` the change of domain `D = M_{p(κ)}` of `GWMemoir.P1NN90`, read
on the ghost sphere through the gluing identifications `χ ↦ c(a′)/χ` and `χ ↦ c/χ`, is
`om ↦ L (om + q)/(1 + r om)` with `L = exp(2π Δ₋)`, `q = K₂ c(a′)`, `r = K₁`, the coefficients of
the inverse neck map.  These are `C^∞` across `a′ = 0`, where `L = 1`, `q = r = 0`: the ghost
domain map is a smooth family of Möbius maps, equal to the identity over `a′ = 0`.

* `p1ng1GhAut`, `p1ng1GhT L q r`: the Möbius map `om ↦ L (om + q)/(1 + r om)` and its triple;
  **`p1ng1_mob_ghT`**, **`contMDiffAt_p1ng1GhT`**;
* `p1ng1Cg h Z`: the family of triples; `p1ng1LamG`: the open set of the parameters;
  **`p1ng1_cg_hcg`**: the family is `C^∞` there; `p1ng1_cg_zero`: the identity over `a′ = 0`;
* **`p1ng1_ghost_conj`**: `D(I_{c(a′)} y) = I_c(D^gh y)` for all `y ∈ S²`, `I_c(χ⁻¹z) = χ⁻¹(c/z)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open GWMemoir.Neck GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. Maps of `S²` agreeing off finitely many points -/

/-- **Two continuous maps `S² → S²` agreeing at `χ⁻¹ om` for `om` off a finite set are equal.** -/
theorem p1ng1_eq_of_chi {f g : S2 → S2} (hf : Continuous f) (hg : Continuous g) {F : Set ℂ}
    (hF : F.Finite) (h : ∀ om ∉ F, f (nodeU_chart.symm om) = g (nodeU_chart.symm om)) (y : S2) :
    f y = g y := by
  by_contra hne
  have ho : IsOpen {y : S2 | f y ≠ g y} := isOpen_ne_fun hf hg
  have hfin : {y : S2 | f y ≠ g y}.Finite := by
    refine ((hF.image nodeU_chart.symm).insert (-pt 2)).subset fun y hy => ?_
    by_cases hy2 : y = -pt 2
    · exact Or.inl hy2
    · refine Or.inr ⟨nodeU_chart y, ?_, nodeSa_chi_symm_chi hy2⟩
      by_contra hn
      have := h _ hn
      rw [nodeSa_chi_symm_chi hy2] at this
      exact hy this
  have hinf : (nodeU_chart.symm ⁻¹' {y : S2 | f y ≠ g y}).Finite :=
    hfin.preimage fun a _ b _ e => by
      have := congrArg nodeU_chart e
      rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this
  have ho' : IsOpen (nodeU_chart.symm ⁻¹' {y : S2 | f y ≠ g y}) :=
    ho.preimage contMDiff_p1nf4_chiSymm.continuous
  have hem : nodeU_chart.symm ⁻¹' {y : S2 | f y ≠ g y} = ∅ := by
    by_contra hE
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hE
    exact (infinite_of_mem_nhds z (ho'.mem_nhds hz)) hinf
  -- `f = g` on the chart, hence at `-e₂`
  have hall : ∀ om, f (nodeU_chart.symm om) = g (nodeU_chart.symm om) := fun om => by
    by_contra hn
    have : om ∈ nodeU_chart.symm ⁻¹' {y : S2 | f y ≠ g y} := hn
    rw [hem] at this; exact this
  have hy2 : y = -pt 2 := by
    by_contra hy2
    have := hall (nodeU_chart y)
    rw [nodeSa_chi_symm_chi hy2] at this
    exact hne this
  have hs : {y : S2 | f y ≠ g y} = {-pt 2} := by
    ext y'
    refine ⟨fun hy' => ?_, fun hy' => by rw [mem_singleton_iff.1 hy', ← hy2]; exact hne⟩
    by_contra hn
    have := hall (nodeU_chart y')
    rw [nodeSa_chi_symm_chi hn] at this
    exact hy' this
  have hI : ({-pt 2} : Set S2) ∈ 𝓝 (-pt 2) := by rw [← hs]; exact ho.mem_nhds (by rw [← hy2]; exact hne)
  have hJ : ContinuousAt (nodeSaMfd_mob 0 1 1 0) (pt 2) :=
    (nodeSaMfd_mob_smooth p1ts_J_ok.1 p1ts_J_ok.2 (pt 2)).1.continuousAt
  have hJ2 : nodeSaMfd_mob 0 1 1 0 (pt 2) = -pt 2 := by
    refine nodeSaMfd_mob_pole nodeSa_pt2_ne_neg ?_
    rw [p1cf_chi_pt2]; simp
  have h3 : ∀ᶠ y' in 𝓝 (pt 2), nodeSaMfd_mob 0 1 1 0 y' = -pt 2 := by
    have := hJ.preimage_mem_nhds (by rw [hJ2]; exact hI)
    exact this
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm z) = -pt 2 := by
    have hc : ContinuousAt nodeU_chart.symm (0 : ℂ) := contMDiff_p1nf4_chiSymm.continuous.continuousAt
    exact hc.eventually (by rw [nodeSa_chi_symm_zero]; exact h3)
  obtain ⟨z, hz, hz0⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne z) (by
    rw [nodeSa_chi_chi_symm]; simpa using hz0)] at hz
  exact nodeSa_chi_symm_ne _ hz

/-! ## 2. The Möbius map `om ↦ L (om + q)/(1 + r om)` -/

section Gh

variable {L q r : ℂ}

lemma p1ng1_gh_det (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) : L * q * r - L * 1 ≠ 0 := by
  have : L * q * r - L * 1 = -(L * (1 - q * r)) := by ring
  rw [this]; exact neg_ne_zero.2 (mul_ne_zero hL hd)

/-- **`om ↦ L (om + q)/(1 + r om)`** as a holomorphic automorphism, for `L ≠ 0`, `1 - q r ≠ 0`. -/
def p1ng1GhAut (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) : HolAutS2 :=
  p1MAutComp (p1tsMobAut p1ts_J_ok.1 p1ts_J_ok.2)
    (p1tsMobAut (p := L * q) (q := L) (r := 1) (t := r) one_ne_zero (p1ng1_gh_det hL hd))

/-- `Φ(χ⁻¹ om) = χ⁻¹(L (om + q)/(1 + r om))` for `1 + r om ≠ 0`. -/
lemma p1ng1_ghAut_chi (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) {om : ℂ} (hom : 1 + r * om ≠ 0) :
    (p1ng1GhAut hL hd).φ (nodeU_chart.symm om) =
      nodeU_chart.symm (L * ((om + q) / (1 + r * om))) := by
  change nodeSaMfd_mob (L * q) L 1 r (nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm om)) = _
  by_cases h0 : om = 0
  · subst h0
    rw [nodeSaMfd_mob_pole (nodeSa_chi_symm_ne 0) (by rw [nodeSa_chi_chi_symm]; simp),
      nodeSaMfd_mob_neg]
    congr 1; simp
  · rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne om) (by rw [nodeSa_chi_chi_symm]; simpa using h0),
      nodeSa_chi_chi_symm]
    have e1 : nodeSaMfd_F 0 1 1 0 om = om⁻¹ := by simp [nodeSaMfd_F]
    have h2 : om⁻¹ + r ≠ 0 := fun e => hom (by
      have : 1 + r * om = om * (om⁻¹ + r) := by field_simp
      rw [this, e, mul_zero])
    rw [e1, nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm, div_one]
      exact fun e => h2 (by rw [e]; ring)), nodeSa_chi_chi_symm]
    congr 1
    have e3 : (1 : ℂ) * om⁻¹ + r ≠ 0 := by rwa [one_mul]
    have hom' : 1 + om * r ≠ 0 := by rwa [mul_comm om r]
    rw [nodeSaMfd_F, div_eq_iff e3]
    field_simp
    ring

/-- **The triple of `om ↦ L (om + q)/(1 + r om)`** for `L ≠ 0`, `1 - q r ≠ 0`; the standard triple
otherwise. -/
def p1ng1GhT (L q r : ℂ) : p1Conf3 :=
  open Classical in
  if h : L ≠ 0 ∧ 1 - q * r ≠ 0 then p1nf4TrOf (p1ng1GhAut h.1 h.2) else p1Std

/-- **`M_{p1ng1GhT L q r}(χ⁻¹ om) = χ⁻¹(L (om + q)/(1 + r om))`** for `1 + r om ≠ 0`. -/
theorem p1ng1_mob_ghT (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) {om : ℂ} (hom : 1 + r * om ≠ 0) :
    p1Mob (p1ng1GhT L q r) (nodeU_chart.symm om) =
      nodeU_chart.symm (L * ((om + q) / (1 + r * om))) := by
  rw [p1ng1GhT, dif_pos ⟨hL, hd⟩, p1nf4_mob_trOf, p1ng1_ghAut_chi hL hd hom]

/-- **`(L, q, r) ↦ p1ng1GhT L q r` is `C^∞`** along smooth coefficients, where `L ≠ 0`,
`1 - q r ≠ 0`, `1 + r ≠ 0` and `1 + r i ≠ 0` (so that no `eᵢ` is sent to `-e₂`). -/
theorem contMDiffAt_p1ng1GhT {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
    {Lf qf rf : Pa → ℂ} {κ : Pa} (hLf : ContDiffAt ℝ ∞ Lf κ) (hqf : ContDiffAt ℝ ∞ qf κ)
    (hrf : ContDiffAt ℝ ∞ rf κ) (hL : Lf κ ≠ 0) (hd : 1 - qf κ * rf κ ≠ 0) (h1 : 1 + rf κ ≠ 0)
    (hI : 1 + rf κ * Complex.I ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1ng1GhT (Lf κ) (qf κ) (rf κ)) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have h1' : 1 + rf κ * 1 ≠ 0 := by rwa [mul_one]
  have h0' : 1 + rf κ * 0 ≠ 0 := by rw [mul_zero, add_zero]; exact one_ne_zero
  have hc : ∀ om : ℂ, 1 + rf κ * om ≠ 0 → ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞
      (fun κ => nodeU_chart.symm (Lf κ * ((om + qf κ) / (1 + rf κ * om)))) κ := fun om hom => by
    have hF : ContDiffAt ℝ ∞ (fun κ => Lf κ * ((om + qf κ) / (1 + rf κ * om))) κ := by
      simp only [div_eq_mul_inv]
      exact hLf.mul ((contDiffAt_const.add hqf).mul
        ((contDiffAt_const.add (hrf.mul contDiffAt_const)).inv hom))
    exact contMDiff_p1nf4_chiSymm.contMDiffAt.comp κ hF.contMDiffAt
  refine ((hc 1 h1').prodMk ((hc Complex.I hI).prodMk (hc 0 h0'))).congr_of_eventuallyEq ?_
  filter_upwards [hLf.continuousAt.eventually_ne hL,
    (continuousAt_const.sub (hqf.continuousAt.mul hrf.continuousAt)).eventually_ne hd,
    (continuousAt_const.add (hrf.continuousAt.mul continuousAt_const)).eventually_ne h1',
    (continuousAt_const.add (hrf.continuousAt.mul continuousAt_const)).eventually_ne hI] with
    κ' a1 a2 a3 a4
  have a0 : 1 + rf κ' * 0 ≠ 0 := by rw [mul_zero, add_zero]; exact one_ne_zero
  have e : ∀ i, p1Pt (p1ng1GhT (Lf κ') (qf κ') (rf κ')) i =
      p1Mob (p1ng1GhT (Lf κ') (qf κ') (rf κ')) (pt i) := fun i => (p1Mob_eval _ i).symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine (e 0).trans ?_
    rw [← nodeSa_chi_symm_one, p1ng1_mob_ghT a1 a2 a3]
  · refine (e 1).trans ?_
    rw [← nodeSa_chi_symm_I, p1ng1_mob_ghT a1 a2 a4]
  · refine (e 2).trans ?_
    rw [← nodeSa_chi_symm_zero, p1ng1_mob_ghT a1 a2 a0]

end Gh

/-! ## 3. The family of the ghost domain maps -/

section Fam

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (h : ℂ × ℂ → ℂ) (Z : W → ℂ)

/-- The point `(c(a′), Z v)` at `κ = (a′, v)`. -/
abbrev p1ng1X (κ : ℂ × W) : ℂ × ℂ := (sdnl_cZ κ.1, Z κ.2)

/-- `L(κ) = exp(2π Δ₋)`. -/
def p1ng1L (κ : ℂ × W) : ℂ := Complex.exp (2 * Real.pi * p1nexSm h (p1ng1X Z κ))

/-- `q(κ) = K₂ c(a′)`. -/
def p1ng1q (κ : ℂ × W) : ℂ := p1nexK2 h (p1ng1X Z κ) * sdnl_cZ κ.1

/-- `r(κ) = K₁`. -/
def p1ng1r (κ : ℂ × W) : ℂ := p1nexK1 h (p1ng1X Z κ)

/-- **The triple of the ghost domain map** at `κ = (a′, v)`. -/
def p1ng1Cg (κ : ℂ × W) : p1Conf3 := p1ng1GhT (p1ng1L h Z κ) (p1ng1q h Z κ) (p1ng1r h Z κ)

/-- **The set of parameters** where `|(c(a′), Z v) - (0, z₀)| < ρ`, `1 + K₁ ≠ 0`,
`1 + K₁ i ≠ 0`. -/
def p1ng1LamG (z₀ : ℂ) (ρ : ℝ) : Set (ℂ × W) :=
  {κ | dist (p1ng1X Z κ) ((0 : ℂ), z₀) < ρ ∧ 1 + p1ng1r h Z κ ≠ 0 ∧
    1 + p1ng1r h Z κ * Complex.I ≠ 0}

variable {h Z} {z₀ : ℂ} {ρ : ℝ}

/-- `L = Q₋⁻¹`. -/
lemma p1ng1L_eq (hIB : p1nexIB z₀ h ρ) {κ : ℂ × W}
    (hκ : dist (p1ng1X Z κ) ((0 : ℂ), z₀) < ρ) :
    p1ng1L h Z κ = (p1ncLfQm (p1nexP h (p1ng1X Z κ)))⁻¹ := by
  obtain ⟨⟨-, -, -, -, -, hQm, -⟩, -⟩ := hIB _ hκ
  rw [p1ng1L, p1nexSm, mul_neg, Complex.exp_neg, p1nc_lf_exp_Sm hQm]

lemma p1ng1_L_ne (κ : ℂ × W) : p1ng1L h Z κ ≠ 0 := Complex.exp_ne_zero _

/-- `1 - q r = 1 - K₁K₂c ≠ 0`. -/
lemma p1ng1_det (hIB : p1nexIB z₀ h ρ) {κ : ℂ × W}
    (hκ : dist (p1ng1X Z κ) ((0 : ℂ), z₀) < ρ) : 1 - p1ng1q h Z κ * p1ng1r h Z κ ≠ 0 := by
  obtain ⟨⟨hc, -, -, -, hQp, hQm, hQ, -, hdet, -⟩, -⟩ := hIB _ hκ
  have e : p1ng1q h Z κ * p1ng1r h Z κ =
      p1ncLfK1 (p1nexP h (p1ng1X Z κ)) * p1ncLfK2 (p1nexP h (p1ng1X Z κ)) * h (p1ng1X Z κ) := by
    have hc' : sdnl_cZ κ.1 = h (p1ng1X Z κ) * (p1ncLfQp (p1nexP h (p1ng1X Z κ)) *
        p1ncLfQm (p1nexP h (p1ng1X Z κ))) := by rw [hQ]; exact hc.symm
    rw [p1ng1q, p1ng1r, p1nexK1, p1nexK2, hc']
    field_simp
  rw [e]; exact hdet

/-- **The hypotheses of `p1ng1_ghost`** for the ghost domain maps: `p1ng1LamG` is open and the
family is `C^∞` there. -/
theorem p1ng1_cg_hcg (hIB : p1nexIB z₀ h ρ) (hZ : ContDiff ℝ ∞ Z) :
    IsOpen (p1ng1LamG h Z z₀ ρ) ∧
      ∀ κ ∈ p1ng1LamG h Z z₀ ρ, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ (p1ng1Cg h Z) κ := by
  have hX : ContDiff ℝ ∞ (fun κ : ℂ × W => p1ng1X Z κ) :=
    (sdnl_contDiff_cZ.comp contDiff_fst).prodMk (hZ.comp contDiff_snd)
  have hk : ∀ f : ℂ × ℂ → ℂ, ∀ κ : ℂ × W, AnalyticAt ℂ f (p1ng1X Z κ) →
      ContDiffAt ℝ ∞ (fun κ => f (p1ng1X Z κ)) κ := fun f κ hf =>
    ContDiffAt.comp (g := f) κ (hf.contDiffAt.restrict_scalars ℝ) hX.contDiffAt
  have hr : ∀ κ : ℂ × W, dist (p1ng1X Z κ) ((0 : ℂ), z₀) < ρ →
      ContDiffAt ℝ ∞ (p1ng1r h Z) κ := fun κ hκ => by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, hK1, -⟩, -⟩ := hIB _ hκ
    exact hk _ κ hK1
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro κ hκ
    have hrc := (hr κ hκ.1).continuousAt
    filter_upwards [(isOpen_lt (hX.continuous.dist continuous_const) continuous_const).mem_nhds
      hκ.1, (continuousAt_const.add hrc).eventually_ne hκ.2.1,
      (continuousAt_const.add (hrc.mul continuousAt_const)).eventually_ne hκ.2.2] with κ' a1 a2 a3
    exact ⟨a1, a2, a3⟩
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, hK1, hK2, -, hSm, -⟩, -⟩ := hIB _ hκ.1
    refine contMDiffAt_p1ng1GhT ?_ ?_ (hr κ hκ.1) (p1ng1_L_ne κ) (p1ng1_det hIB hκ.1) hκ.2.1
      hκ.2.2
    · exact ContDiffAt.cexp (contDiffAt_const.mul (hk _ κ hSm))
    · exact (hk _ κ hK2).mul (sdnl_contDiff_cZ.comp contDiff_fst).contDiffAt

/-- **The ghost domain map is the identity over `a′ = 0`**, and `κ = (0, v)` lies in
`p1ng1LamG` for `|Z v - z₀| < ρ`. -/
theorem p1ng1_cg_zero (hIB : p1nexIB z₀ h ρ) {v : W} (hv : dist ((0 : ℂ), Z v) ((0 : ℂ), z₀) < ρ) :
    ((0 : ℂ), v) ∈ p1ng1LamG h Z z₀ ρ ∧ ∀ y, p1Mob (p1ng1Cg h Z ((0 : ℂ), v)) y = y := by
  have hX : p1ng1X Z ((0 : ℂ), v) = ((0 : ℂ), Z v) := by
    change (sdnl_cZ 0, Z v) = _
    rw [sdnl_cZ_zero]
  have hv' : dist (p1ng1X Z ((0 : ℂ), v)) ((0 : ℂ), z₀) < ρ := by rw [hX]; exact hv
  obtain ⟨-, hz⟩ := hIB _ hv'
  obtain ⟨-, hK1, hSm⟩ := hz (by rw [hX])
  have er : p1ng1r h Z ((0 : ℂ), v) = 0 := hK1
  have eq : p1ng1q h Z ((0 : ℂ), v) = 0 := by
    change _ * sdnl_cZ 0 = 0
    rw [sdnl_cZ_zero, mul_zero]
  have eL : p1ng1L h Z ((0 : ℂ), v) = 1 := by rw [p1ng1L, hSm, mul_zero, Complex.exp_zero]
  refine ⟨⟨hv', by rw [er, add_zero]; exact one_ne_zero,
    by rw [er, zero_mul, add_zero]; exact one_ne_zero⟩, fun y => ?_⟩
  refine p1ng1_eq_of_chi (contMDiff_p1Mob_left _).continuous continuous_id finite_empty
    (fun om _ => ?_) y
  rw [p1ng1Cg, p1ng1_mob_ghT (p1ng1_L_ne _) (p1ng1_det hIB hv')
    (by rw [er, zero_mul, add_zero]; exact one_ne_zero), er, eq, eL]
  simp

/-- **The ghost domain map is the change of domain read through the gluing identifications**:
for `κ = (a′, v)` with `a′ ≠ 0` in the parameter set, `D(I_{c(a′)} y) = I_c(D^gh y)` for every
`y ∈ S²`, where `I_c(χ⁻¹ z) = χ⁻¹(c/z)` and `c = h(c(a′), Z v)`. -/
theorem p1ng1_ghost_conj (hIB : p1nexIB z₀ h ρ) {κ : ℂ × W}
    (hκ : κ ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)) (ha : κ.1 ≠ 0) (y : S2) :
    p1Mob (p1nf4Cf h Z κ) (nodeSaMfd_mob 0 (sdnl_cZ κ.1) 1 0 y) =
      nodeSaMfd_mob 0 (h (p1ng1X Z κ)) 1 0 (p1Mob (p1ng1Cg h Z κ) y) := by
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  obtain ⟨⟨hc, -, hN, hDn, hQp, hQm, hQ, hCt, hdet, -⟩, -⟩ := hIB _ hO
  obtain ⟨hP0, hP2, hPn⟩ := p1nf4_P_ne (κ := κ) hl0 hDen
  have hdet' := p1ng1_det (Z := Z) hIB hO
  have eL := p1ng1L_eq (Z := Z) hIB hO
  have hc'0 : sdnl_cZ κ.1 ≠ 0 := by rw [sdnl_cZ_eq ha]; exact nodeSa_c_ne_zero _
  set x : ℂ × ℂ := p1ng1X Z κ with hx
  set c := h x with hcd
  set c' := sdnl_cZ κ.1 with hc'd
  have hcc : c * p1ncLfCt c (Z κ.2) = c' := hc
  have hc0 : c ≠ 0 := fun e => hc'0 (by rw [← hcc, e, zero_mul])
  have hCp : p1ncLfCp c (Z κ.2) = c' := by rw [p1ncLfCp, mul_comm]; exact hcc
  have hQ' : c' = c * (p1ncLfQp (p1nexP h x) * p1ncLfQm (p1nexP h x)) := by
    rw [hQ]; exact hcc.symm
  set l := p1ncLfLam c (Z κ.2) with hld
  set q := p1ng1q h Z κ with hqd
  set r := p1ng1r h Z κ with hrd
  set L := p1ng1L h Z κ with hLd
  have hL0 : L ≠ 0 := p1ng1_L_ne κ
  have hlam : p1nnLam (nodeU_chart (p1nf4P h Z κ)) = l := by
    rw [p1nf4P, nodeSa_chi_chi_symm, p1ncLfPi]
    exact p1nc_lam_m_I hDen
  have hI1 : ∀ b : ℂ, b ≠ 0 → Continuous (nodeSaMfd_mob 0 b 1 0) := fun b hb =>
    (nodeSaMfd_mobD (p := 0) (q := b) (r := 1) (t := 0) one_ne_zero (by simpa using hb)).continuous
  have hF : (({0} : Set ℂ) ∪ {om | r * om = -1} ∪ {-q} ∪ {om | (c * r - Complex.I * L) * om =
      Complex.I * L * q - c} ∪ {c' / Complex.I}).Finite := by
    have hlin : ∀ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) → {om : ℂ | A * om = B}.Finite := fun A B hAB => by
      by_cases hA : A = 0
      · have hB : B ≠ 0 := hAB.resolve_left (not_not.2 hA)
        refine finite_empty.subset fun om hom => ?_
        exact absurd (by rw [← hom, hA, zero_mul] : B = 0) hB
      · refine (finite_singleton (B / A)).subset fun om hom => ?_
        rw [mem_singleton_iff, eq_div_iff hA, mul_comm]; exact hom
    refine ((((finite_singleton _).union (hlin _ _ (Or.inr (by norm_num)))).union
      (finite_singleton _)).union (hlin _ _ ?_)).union (finite_singleton _)
    by_contra hcon
    push_neg at hcon
    obtain ⟨e1, e2⟩ := hcon
    have e3 : c * (1 - q * r) = 0 := by linear_combination -q * e1 - e2
    exact (mul_ne_zero hc0 hdet') e3
  refine p1ng1_eq_of_chi (f := fun y => p1Mob (p1nf4Cf h Z κ) (nodeSaMfd_mob 0 c' 1 0 y))
    (g := fun y => nodeSaMfd_mob 0 c 1 0 (p1Mob (p1ng1Cg h Z κ) y))
    ((contMDiff_p1Mob_left _).continuous.comp (hI1 _ hc'0))
    ((hI1 _ hc0).comp (contMDiff_p1Mob_left _).continuous) hF (fun om hom => ?_) y
  simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or] at hom
  obtain ⟨⟨⟨⟨hom0, hom1⟩, hom2⟩, hom3⟩, hom4⟩ := hom
  have hr1 : 1 + r * om ≠ 0 := fun e => hom1 (by linear_combination e)
  have hq1 : om + q ≠ 0 := fun e => hom2 (by linear_combination e)
  have hI : ∀ b z : ℂ, z ≠ 0 → nodeSaMfd_mob 0 b 1 0 (nodeU_chart.symm z) =
      nodeU_chart.symm (b / z) := fun b z hz => by
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne z) (by rw [nodeSa_chi_chi_symm]; simpa using hz),
      nodeSa_chi_chi_symm]
    congr 1; simp [nodeSaMfd_F]
  have hm0 : L * ((om + q) / (1 + r * om)) ≠ 0 := mul_ne_zero hL0 (div_ne_zero hq1 hr1)
  change p1Mob (p1nf4Cf h Z κ) (nodeSaMfd_mob 0 c' 1 0 (nodeU_chart.symm om)) =
    nodeSaMfd_mob 0 c 1 0 (p1Mob (p1ng1Cg h Z κ) (nodeU_chart.symm om))
  rw [hI _ _ hom0, p1ng1Cg, p1ng1_mob_ghT hL0 hdet' hr1, hI _ _ hm0]
  -- the point `w` on the old main sphere
  set w := c / (L * ((om + q) / (1 + r * om))) with hw
  set ζ := c' / om with hζ
  have hζ0 : ζ ≠ 0 := div_ne_zero hc'0 hom0
  have hK2 : 1 + p1nexK2 h x * ζ ≠ 0 := fun e => hq1 (by
    have e2 : om + q = om * (1 + p1nexK2 h x * ζ) := by
      rw [hqd, p1ng1q, hζ]; field_simp; rfl
    rw [e2, e, mul_zero])
  have hw' : (p1ncLfQp (p1nexP h x))⁻¹ * ((ζ + p1nexK1 h x * x.1) / (1 + p1nexK2 h x * ζ)) = w := by
    have e1 : ζ + p1nexK1 h x * x.1 = c' * (1 + r * om) / om := by
      change c' / om + r * c' = _
      field_simp
    have e2 : 1 + p1nexK2 h x * ζ = (om + q) / om := by
      rw [hqd, p1ng1q, hζ]; field_simp; rfl
    have hQp' : p1ncLfQp (p1nexP h x) ≠ 0 := hQp
    have hQm' : p1ncLfQm (p1nexP h x) ≠ 0 := hQm
    rw [e1, e2, hw, eL, hQ']
    field_simp
  have hinv := p1nex_mob_inv h (x := x) hc hQp hQm hQ hdet hK2
  rw [hw'] at hinv
  have hK2w : 1 + p1ncLfK2 (p1nexP h x) * w ≠ 0 := fun e => hζ0 (by rw [← hinv, e, div_zero])
  have hTw : p1ncLfT c c' l w = ζ := by
    have := p1nc_lf_mob_T (x := p1nexP h x) hN hDn w
    change _ = p1ncLfT c (p1ncLfCp c (Z κ.2)) l w at this
    rw [hCp] at this
    rw [← this, ← hinv]
    ring
  have hTD : p1ncLfTD c c' l w ≠ 0 := fun e => hζ0 (by rw [← hTw, p1ncLfT, e, div_zero])
  have hwI : w ≠ Complex.I := fun e => hom3 (by
    rw [hw, div_eq_iff hm0] at e
    have e2 : c * (1 + r * om) = Complex.I * (L * (om + q)) := by
      have hr1' : 1 + om * r ≠ 0 := by rwa [mul_comm om r]
      rw [e]; field_simp
    linear_combination e2)
  have hc1 : c ≠ 1 := p1tco_ne_one hn2
  have hc'1 : c' ≠ 1 := p1tco_ne_one hn1
  have hc'I : c' ≠ Complex.I := p1tco_ne_I hn1
  have hden : 1 + (l - 1) * nodeSa_M c w ≠ 0 := fun e => by
    rw [p1nc_lf_one_add_M hc1 hwI, div_eq_zero_iff] at e
    have hz : p1ncLfDm c l w = 0 := e.resolve_right
      (mul_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (sub_ne_zero.2 hwI))
    have h2 := p1nc_lf_TN_subI (ζ := w) hc1 hc'1 hc'I hl0
    rw [hz, zero_div] at h2
    have h3 : p1ncLfT c c' l w = Complex.I := by
      rw [p1ncLfT, div_eq_iff hTD]; exact sub_eq_zero.1 h2
    refine hom4 ?_
    rw [eq_div_iff Complex.I_ne_zero, ← h3, hTw, hζ]
    field_simp
  have key := p1nc_lf_T_sphere (p := p1nf4P h Z κ) (hp0 := hP0) (hp2 := hP2) (c := c) (c' := c')
    (ζ := w) hPn hc1 hc'1 hc'I (by rw [hlam]; exact hl0) hwI (by rw [hlam]; exact hden)
    (by rw [hlam]; exact hTD)
  rw [hlam, hTw] at key
  rw [← key, p1nf4Cf, p1nf4_mob_dom hn1 hn2 hP0 hP2, nodeSa_mob_mobInv hc'1 hc'I, p1nnMu,
    p1MobInv_p1Mob, nodeSa_mobInv_mob hc1 (p1tco_ne_I hn2)]

end Fam

/-! ## 4. Witness -/

/-- **Witness**: for `z₀ = i` the inverse data of `p1nex_inv_ball` exist, and with `Z = i`
constant the parameters `(0, v)` lie in the parameter set, which is open. -/
theorem p1ng1_cg_witness :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧
      ∀ v : E2, ((0 : ℂ), v) ∈ p1ng1LamG h (fun _ : E2 => Complex.I) Complex.I ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := p1nc_lf_G_witness
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball h1 h2 h3 h4
  exact ⟨h, ρ, hρ, hIB, fun v => (p1ng1_cg_zero hIB (by rw [dist_self]; exact hρ)).1⟩

end GWMemoir
