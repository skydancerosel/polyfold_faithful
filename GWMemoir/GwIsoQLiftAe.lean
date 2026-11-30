import GWMemoir.GwIsoQLift

/-!
# The shear family applied to the reading agrees with the glued lift on the band

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 43–47),
Appendix 5.1, Theorem 5.1 (p. 137), and Theorem 3.13 (pp. 69–70), at the self-node of
`sphereNode`, for the locally uniform bound behind Theorem 3.13 (`GwIsoMixU_PreBound`).

The preimages of the glued maps factor as `v ↦ Out (Sh_b (In v))`.  This file identifies the
middle value `Sh_b (In v)` on the band with the lift of `⊕_b η_v ∘ φ_b⁻¹`
(`GWMemoir.GwIsoQLift`).  Write `L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, `p(b) = (R(b) + 2, θ(b))`.

Almost everywhere, the `k`-th coordinate of `Sh_{p(b)} (In v)` is

  `F_k(x) = Σ_{n ∈ {-1, 0, 1}} b_{n,p(b)}(x) · ρ_{S₁}(ψ_{n,p(b)}(x)₁) e_k*(Ĥ_v(ψ_{n,p(b)}(x)))`

(`gwIsoQ_liftF`).  The map `ψ̄` of Theorem 5.1 reads `t` modulo `1`; the reading `Ĥ_v` is
`i`-periodic, so `ψ̄` may be replaced by `ψ`.  The function `F_k` is continuous and
`1`-periodic in `t`.  On the band `|s| ≤ S_b` it is `e_k*` of the glued lift when

* the saturation radius `S` of the shear and the radius of the cut-off `ρ` are at least `S_b`
  (then `ψ_{n,p(b)} = C_b + nλ̃_b` and `ρ = 1` there),
* `S_b < L₀` (the strip of `gwIsoQ_lift_strip`), and
* `R(b)/2 + 2 ≤ S₁`.  The coefficient `γ_L(Re ξ + nL)` vanishes unless
  `|Re ξ + nL| < L/2 + 1`, so the reading is evaluated where `ρ_{S₁} = 1`.

The last condition holds uniformly for `b` near any `a ∈ W`, with `S₁ = R(a)/2 + 3`.

* `gwIsoQ_rho_hasCompactSupport`: the cut-off `ρ_{S₁}` has compact support.
* `gwIsoQ_InF_bar`: the reading is unchanged by `ψ ↦ ψ̄`.
* `gwIsoQ_liftF`, `gwIsoQ_liftF_continuous`, `gwIsoQ_liftF_per`.
* **`gwIsoQ_ShIn_ae`**: `Sh_p (In v)_k = F_k` almost everywhere on the cylinder.
* **`gwIsoQ_liftF_band`**: `F_k = e_k*` of the glued lift on the band.
* **`gwIsoQ_ShIn_rep`**, **`gwIsoQ_ShIn_ae_band`**: for `b` near `a ∈ W`, with the radii
  `S = R(a₀)/2 + 4`, `ρ = ρ_S`, `S₁ = R(a)/2 + 3`; `gwIsoQ_ShIn_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cut-off has compact support -/

/-- **`ρ_{S₁}` has compact support** (it vanishes off `[-(S₁ + 1), S₁ + 1]`). -/
lemma gwIsoQ_rho_hasCompactSupport (S₁ : ℝ) : HasCompactSupport (gwIsoQ_rho S₁) :=
  HasCompactSupport.intro (isCompact_Icc (a := -(S₁ + 1)) (b := S₁ + 1))
    fun _ hs => gwIsoQ_rho_zero_of_notMem hs

/-! ## 2. The continuous representative `F` -/

section F

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nE" => Module.finrank ℝ E

/-- The reading is `1`-periodic in `t`. -/
lemma gwIsoQ_InF_add_int (S₁ : ℝ) (η : S2 → E) (k : Fin nE) (y : ℝ × ℝ) (m : ℤ) :
    gwIsoQ_InF S₁ η k (y.1, y.2 + m) = gwIsoQ_InF S₁ η k y := by
  simp only [gwIsoQ_InF]
  rw [show (⟨y.1, y.2 + m⟩ : ℂ) = ⟨y.1, y.2⟩ + (m : ℂ) * Complex.I from
    Complex.ext (by simp) (by simp), gwIsoQ_Hhat_add_intI]

/-- **The reading is unchanged by `ψ ↦ ψ̄`**, which reads `t` modulo `1`. -/
lemma gwIsoQ_InF_bar (S₁ : ℝ) (η : S2 → E) (k : Fin nE) (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    gwIsoQ_InF S₁ η k (c51_bar ψ x) = gwIsoQ_InF S₁ η k (ψ x) := by
  obtain ⟨m, hm⟩ := rot_int 0 (ψ x).2
  change gwIsoQ_InF S₁ η k ((ψ x).1, rot 0 (ψ x).2) = _
  rw [hm, sub_zero, gwIsoQ_InF_add_int]

/-- **The representative** `F_k(x) = Σ_n b_{n,p}(x) · ρ_{S₁} e_k*(Ĥ_η)(ψ_{n,p}(x))`. -/
def gwIsoQ_liftF (L₀ ϑ₀ S : ℝ) (β ρ : ℝ → ℝ) (S₁ : ℝ) (η : S2 → E) (p : ℝ × ℝ) (k : Fin nE)
    (x : ℝ × ℝ) : ℝ :=
  ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
    gwIsoQ_coefN L₀ β ρ n p x * gwIsoQ_InF S₁ η k (gwIsoQ_Psi L₀ ϑ₀ S n p x)

/-- `F_k` is continuous. -/
lemma gwIsoQ_liftF_continuous (L₀ ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (S₁ : ℝ) {η : S2 → E}
    (p : ℝ × ℝ) (k : Fin nE) (hβ : Continuous β) (hρ : Continuous ρ) (hη : Continuous η) :
    Continuous (gwIsoQ_liftF L₀ ϑ₀ S β ρ S₁ η p k) := by
  have hT := (gwIsoQ_contDiff_sat S).continuous
  refine continuous_finsetSum _ fun n _ => ?_
  refine Continuous.mul ?_ ((gwIsoQ_InF_cont S₁ hη k).comp ?_)
  · unfold gwIsoQ_coefN gwIsoQ_gam
    fun_prop
  · unfold gwIsoQ_Psi
    fun_prop

/-- `F_k` is `1`-periodic in `t`. -/
lemma gwIsoQ_liftF_per (L₀ ϑ₀ S : ℝ) (β ρ : ℝ → ℝ) (S₁ : ℝ) (η : S2 → E) (p : ℝ × ℝ)
    (k : Fin nE) (s t : ℝ) :
    gwIsoQ_liftF L₀ ϑ₀ S β ρ S₁ η p k (s, t + 1) = gwIsoQ_liftF L₀ ϑ₀ S β ρ S₁ η p k (s, t) := by
  unfold gwIsoQ_liftF
  refine Finset.sum_congr rfl fun n _ => ?_
  have h2 : gwIsoQ_Psi L₀ ϑ₀ S n p (s, t + 1) =
      ((gwIsoQ_Psi L₀ ϑ₀ S n p (s, t)).1, (gwIsoQ_Psi L₀ ϑ₀ S n p (s, t)).2 + ((1 : ℤ) : ℝ)) := by
    simp only [gwIsoQ_Psi, Int.cast_one]
    ext
    · rfl
    · simp only; ring
  rw [h2, gwIsoQ_InF_add_int]
  rfl

end F

/-! ## 3. `Sh_p (In v)` almost everywhere -/

section Ae

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

/-- **Almost everywhere, the `k`-th coordinate of `Sh_p (In v)` is `F_k`.** -/
theorem gwIsoQ_ShIn_ae {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (S₁ : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hL₀ : 0 < L₀) (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {p : ℝ × ℝ} (hp : p ∈ gwIsoQ_B) (v : SE 0) (k : Fin nE) :
    (valCLM 3 hd (gwIsoQ_Sh L₀ ϑ₀ S β ρ 3 hd (Fin nE) p (gwIsoQ_In hD hS S₁ hd v) k) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQ_liftF L₀ ϑ₀ S β ρ S₁ (gwIsoU_eta hD v) p k := by
  rw [gwIsoQ_Sh_apply]
  have hN : ∀ n : ℤ, ∀ᵐ x ∂cyl,
      valCLM 3 hd (gwIsoQ_In hD hS S₁ hd v k) (c51_bar (gwIsoQ_Psi L₀ ϑ₀ S n p) x) =
        gwIsoQ_InF S₁ (gwIsoU_eta hD v) k (c51_bar (gwIsoQ_Psi L₀ ϑ₀ S n p) x) := by
    intro n
    obtain ⟨c, M, hc⟩ := ((gwIsoQ_c51Hyp ϑ₀ S hL₀ hβ hρ hρc n).ok hp).1
    exact c51_comp_ae hc (gwIsoQ_In_ae hD hS S₁ hd v k)
  filter_upwards [gwIsoQ_Sh1_ae ϑ₀ S 3 hd hL₀ hβ hρ hρc hp (gwIsoQ_In hD hS S₁ hd v k),
    ae_all_iff.2 hN] with x hx hn
  rw [hx]
  unfold gwIsoQ_liftF
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hn n]
  exact congrArg _ (gwIsoQ_InF_bar S₁ _ k _ x)

end Ae

/-! ## 4. `F` on the band -/

section Band

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

local notation "nE" => Module.finrank ℝ E

include hβ ha0 ha in
/-- **On the band `|s| ≤ S_b`, `F_k` is `e_k*` of the lift of `⊕_b η ∘ φ_b⁻¹`**, for
`L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, `p = p(b)`, when `S_b ≤ S`, `S_b < L₀`, `ρ = 1` on
`|s| ≤ S_b` and `R(b)/2 + 2 ≤ S₁`. -/
theorem gwIsoQ_liftF_band {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) {ρ : ℝ → ℝ} {S Sb S₁ : ℝ}
    (hSb : Sb ≤ S) (hSbL : Sb < glLength a₀ + 2) (hρ1 : ∀ s, |s| ≤ Sb → ρ s = 1)
    (hS₁ : (glLength b + 2) / 2 + 1 ≤ S₁) (η : S2 → E) (k : Fin nE) {x : ℝ × ℝ}
    (hx : |x.1| ≤ Sb) :
    gwIsoQ_liftF (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 S β ρ S₁ η (gwIsoQ_pb a₀ b) k x =
      crd k (gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η)
        ⟨x.1, x.2⟩) := by
  have hR0 := four_lt_glLength ha0 ha
  have hRb := four_lt_glLength (gwIsoPa_W_ne hW) hW.2.1
  have hL₀ := gwIsoQ_pb_self_pos ha0 ha
  have hab := abs_le.1 hx
  have hxS : |x.1| ≤ S := hx.trans hSb
  rw [gwIsoQ_lift_strip hβ ha0 ha hW η (ζ := ⟨x.1, x.2⟩) (by change _ ≤ x.1; linarith)
    (by change x.1 < _; linarith), gwIsoQ_liftSum, map_sum, gwIsoQ_liftF]
  set ξ := gwIsoMixA_xi a₀ b ⟨x.1, x.2⟩ with hξ
  have hxi := gwIsoQ_Psi_xi ha0 ha hW S (ζ := ⟨x.1, x.2⟩) hxS
  have hband := gwIsoQ_Psi_band (gwIsoQ_pb a₀ a₀).2 S hL₀.ne' 0 (gwIsoQ_pb a₀ b) hxS
  have hre : ξ.re = x.1 * (gwIsoQ_pb a₀ b).1 / (gwIsoQ_pb a₀ a₀).1 := by
    have := congrArg Prod.fst (hxi.symm.trans hband)
    simpa using this
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, smul_eq_mul]
  have hPsi : gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 S n (gwIsoQ_pb a₀ b) x =
      ((ξ + n * gwIsoMixA_lam a₀ b).re, (ξ + n * gwIsoMixA_lam a₀ b).im) := by
    rw [gwIsoQ_Psi_n]
    have hxi' : gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 S 0 (gwIsoQ_pb a₀ b) x =
        (ξ.re, ξ.im) := hxi
    rw [hxi']
    ext <;> simp [gwIsoMixA_lam, gwIsoQ_pb]
  have hreL : (ξ + n * gwIsoMixA_lam a₀ b).re = ξ.re + n * (glLength b + 2) := by
    simp [gwIsoMixA_lam]
  rw [gwIsoQ_coefN, hρ1 _ hx, one_mul, hPsi, ← hre]
  change gwIsoQ_gam β (glLength b + 2) (ξ.re + n * (glLength b + 2)) * _ = _
  by_cases hg : gwIsoQ_gam β (glLength b + 2) (ξ.re + n * (glLength b + 2)) = 0
  · rw [hg, zero_mul, zero_mul]
  · have hlt : |ξ.re + n * (glLength b + 2)| < (glLength b + 2) / 2 + 1 := by
      by_contra h
      exact hg (gwIsoQ_gam_zero hβ (by linarith) (not_lt.1 h))
    rw [gwIsoQ_InF_of_le η k (by rw [hreL]; linarith)]

include hβ ha0 ha in
/-- `R(b)/2 + 2 ≤ R(a)/2 + 3` for `b` near `a ∈ W`, and `W` is open. -/
lemma gwIsoQ_eventually_S₁ {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) :
    ∀ᶠ b in 𝓝 a, b ∈ gwIsoPa_W a₀ ∧ (glLength b + 2) / 2 + 1 ≤ glLength a / 2 + 3 := by
  have h1 := (gwIsoPa_isOpen_W a₀).mem_nhds haW
  have h2 : ∀ᶠ b in 𝓝 a, glLength b < glLength a + 2 :=
    (gwIsoPa_contDiffAt_len (gwIsoPa_W_ne haW)).continuousAt.eventually
      (eventually_lt_nhds (by linarith : glLength a < glLength a + 2))
  filter_upwards [h1, h2] with b hb hb2
  exact ⟨hb, by linarith⟩

end Band

/-! ## 5. The choice of the radii, uniformly near every `a ∈ W` -/

section Choice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E
local notation "Sb" => glLength a₀ / 2 + 4

include hβ ha0 ha in
/-- **For `b` near `a ∈ W`, `Sh_{p(b)} (In v)` has, coordinatewise, a continuous `1`-periodic
representative which is `e_k*` of the lift of `⊕_b η_v ∘ φ_b⁻¹` on `|s| ≤ R(a₀)/2 + 4`.**
The radii: `L₀ = R(a₀) + 2`, `ϑ₀ = θ(a₀)`, saturation `S = R(a₀)/2 + 4`, cut-off
`ρ = ρ_{R(a₀)/2 + 4}`, reading radius `S₁ = R(a)/2 + 3`; none depends on `b` or `v`. -/
theorem gwIsoQ_ShIn_rep {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ b in 𝓝 a, ∃ hW : b ∈ gwIsoPa_W a₀, ∀ v : SE 0, ∃ F : Fin nE → ℝ × ℝ → ℝ,
      (∀ k, Continuous (F k)) ∧ (∀ k s t, F k (s, t + 1) = F k (s, t)) ∧
      (∀ k, (valCLM 3 hd (gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 Sb β
          (gwIsoQ_rho Sb) 3 hd (Fin nE) (gwIsoQ_pb a₀ b)
          (gwIsoQ_In hD hS (glLength a / 2 + 3) hd v) k) : ℝ × ℝ → ℝ) =ᵐ[cyl] F k) ∧
      ∀ k (x : ℝ × ℝ), |x.1| ≤ Sb → F k x =
        crd k (gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1
          (gwIsoU_eta hD v)) ⟨x.1, x.2⟩) := by
  have hR0 := four_lt_glLength ha0 ha
  filter_upwards [gwIsoQ_eventually_S₁ hβ ha0 ha haW] with b ⟨hW, hS₁⟩
  refine ⟨hW, fun v => ⟨fun k => gwIsoQ_liftF (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 Sb β
    (gwIsoQ_rho Sb) (glLength a / 2 + 3) (gwIsoU_eta hD v) (gwIsoQ_pb a₀ b) k,
    fun k => ?_, fun k s t => ?_, fun k => ?_, fun k x hx => ?_⟩⟩
  · exact gwIsoQ_liftF_continuous _ _ _ _ _ _ hβ.smooth.continuous
      (gwIsoQ_rho_contDiff _).continuous (gwIsoG_sec_eta hD hS v).1
  · exact gwIsoQ_liftF_per _ _ _ _ _ _ _ _ k s t
  · exact gwIsoQ_ShIn_ae hD hS _ _ _ hd (gwIsoQ_pb_self_pos ha0 ha) hβ.smooth
      (gwIsoQ_rho_contDiff _) (gwIsoQ_rho_hasCompactSupport _) (gwIsoQ_pb_mem_B hW) v k
  · exact gwIsoQ_liftF_band hβ ha0 ha hW le_rfl (by linarith) (fun s hs => gwIsoQ_rho_one hs)
      hS₁ _ k hx

include hβ ha0 ha in
/-- **The a.e. identity on the band**: for `b` near `a ∈ W`, the `k`-th coordinate of
`Sh_{p(b)} (In v)` agrees almost everywhere on the band `|s| ≤ R(a₀)/2 + 3` with `e_k*` of
the lift of `⊕_b η_v ∘ φ_b⁻¹`, with the radii of `gwIsoQ_ShIn_rep`. -/
theorem gwIsoQ_ShIn_ae_band {a : ℂ} (haW : a ∈ gwIsoPa_W a₀) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ b in 𝓝 a, ∃ hW : b ∈ gwIsoPa_W a₀, ∀ (v : SE 0) (k : Fin nE),
      (valCLM 3 hd (gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 Sb β
          (gwIsoQ_rho Sb) 3 hd (Fin nE) (gwIsoQ_pb a₀ b)
          (gwIsoQ_In hD hS (glLength a / 2 + 3) hd v) k) : ℝ × ℝ → ℝ)
        =ᵐ[cyl.restrict {x : ℝ × ℝ | |x.1| ≤ glLength a₀ / 2 + 3}]
        fun x => crd k (gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW)
          hW.2.1 (gwIsoU_eta hD v)) ⟨x.1, x.2⟩) := by
  have hmeas : MeasurableSet {x : ℝ × ℝ | |x.1| ≤ glLength a₀ / 2 + 3} :=
    measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const
  filter_upwards [gwIsoQ_ShIn_rep hD hS hβ ha0 ha haW hd] with b ⟨hW, hb⟩
  refine ⟨hW, fun v k => ?_⟩
  obtain ⟨F, -, -, hae, hband⟩ := hb v
  filter_upwards [ae_restrict_of_ae (hae k), ae_restrict_mem hmeas] with x h1 h2
  rw [h1, hband k x (by have : |x.1| ≤ glLength a₀ / 2 + 3 := h2; linarith)]

end Choice

/-! ## 6. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas, weights, involution and `a₀` of
`gwIsoMix_witness`, the cut-off `stdCutoff` and `a = a₀ ∈ W`, the a.e. identity on the band
holds for all `b` near `a₀`. -/
theorem gwIsoQ_ShIn_witness :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A) (a₀ : ℂ) (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2),
      a₀ ∈ gwIsoPa_W a₀ ∧
      ∀ᶠ b in 𝓝 a₀, ∃ hW : b ∈ gwIsoPa_W a₀,
        ∀ (v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD 0)
          (k : Fin (Module.finrank ℝ E)),
          (valCLM 3 (le_refl (0 : ℝ)) (gwIsoQ_Sh (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2
              (glLength a₀ / 2 + 4) stdCutoff (gwIsoQ_rho (glLength a₀ / 2 + 4)) 3
              (le_refl (0 : ℝ)) (Fin (Module.finrank ℝ E)) (gwIsoQ_pb a₀ b)
              (gwIsoQ_In hD hS (glLength a₀ / 2 + 3) (le_refl (0 : ℝ)) v) k) :
              ℝ × ℝ → ℝ)
            =ᵐ[cyl.restrict {x : ℝ × ℝ | |x.1| ≤ glLength a₀ / 2 + 3}]
            fun x => crd k (gwIsoIS_W ha0 ha (gwIsoMix_pull (β := stdCutoff) ha0 ha
              (gwIsoPa_W_ne hW) hW.2.1 (gwIsoU_eta hD v)) ⟨x.1, x.2⟩) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, -⟩ := gwIsoMix_witness (E := E)
  have ha := gwIsoKP_a1_half hF ha1
  exact ⟨A, hD, hS, a₀, ha0, ha, gwIsoPa_mem_W ha0 ha,
    gwIsoQ_ShIn_ae_band hD hS isCutoff_stdCutoff ha0 ha (gwIsoPa_mem_W ha0 ha) _⟩

end Witness

end GWMemoir
