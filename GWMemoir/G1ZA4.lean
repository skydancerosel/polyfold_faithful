import GWMemoir.G1ZA3
import GWMemoir.GwIsoQRSc
import GWMemoir.G1YA4

/-!
# The transition on the fibres of the forms near `a₀ ≠ 0`, and the change of the reference value

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, at the self-node of
`sphereNode` along `u ≡ 0` into `Q = E`; `X` is the fibre of the forms (levels `H^{2+m,δ_m}`),
`L_a x` the lift to `ℂ` of the glued coefficient `⊕̂_a f(x)` (`g1za_L`), `C_b` the real-linear map
of `gwIsoMixA_xi`, which reads the diffeomorphism `S_{a₀} → S_b` on the lifts.

* `g1za_Sh`, **`g1za_Sh_isScFam`**: the shear family of `GWMemoir.GwIsoQSc` on the scale
  `H^{2+m,δ'_m}(ℝ × S¹)`.
* `g1za_Fw b : X → X`; **`g1za_Fw_f`**: for `b ∈ W` its reading is `m_{a₀}(Re ζ) (L_b x)(C_b ζ)`;
  **`g1za_Fw_spec`**: `Fw_b x` lies in the hat core over `a₀` and `L_{a₀}(Fw_b x) = L_b x ∘ C_b`.
* `g1za_ShR`, `g1za_Rv b : X → X`; **`g1za_Rv_spec`**: `Rv_b x` lies in the hat core over `b` and
  `L_b(Rv_b x) = L_{a₀} x ∘ C_b⁻¹`.
* **`g1za_Fw_isScFam`**, **`g1za_Rv_isScFam`**: both families are in the class `IsScFam n` on `W`
  for every `n`.
* **`g1za_Rv_Fw`**, **`g1za_Fw_Rv`**: on the hat cores they are inverse to each other.
* `g1za_ch`, **`g1za_ch_spec`**, `g1za_ch_ch`: for `a, c ≠ 0` the sc-operator `X → X` with
  `L_c(ch x) = L_a x ∘ C`, onto the hat core over `c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The two shear families on `H^{2+m,δ'_m}` -/

section Sh

variable (δs : ℕ → ℝ) (h0' : 0 ≤ δs 0) (hmono' : StrictMono δs)

local notation "ZZ" => Zs δs h0' hmono' 2

/-- **The shear family on the scale `H^{2+m,δ'_m}`**, with the parameters of `gwIsoQ_pb`. -/
def g1za_Sh (β : ℝ → ℝ) (a₀ b : ℂ) : ScOperator ZZ ZZ :=
  let co := fun n : ℤ => c51_core 2 δs h0' hmono'
    (fun q => gwIsoQ_coefN (gwIsoQ_pb a₀ a₀).1 β (gwIsoQ_rho (glLength a₀ / 2 + 4)) n q.1 q.2)
    (fun q => gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) n q.1 q.2)
    (gwIsoQ_pb a₀ b)
  co (-1) + co 0 + co 1

/-- On level `0` it is the shear operator of `GWMemoir.GwIsoQShear` on `H²`. -/
lemma g1za_Sh_zero (β : ℝ → ℝ) (a₀ b : ℂ) (u : (ZZ) 0) :
    g1za_Sh δs h0' hmono' β a₀ b 0 u =
      gwIsoQ_Sh1 (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) β
        (gwIsoQ_rho (glLength a₀ / 2 + 4)) 2 (δ_nonneg δs h0' hmono' 0) (gwIsoQ_pb a₀ b) u := rfl

/-- **The shear family is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem g1za_Sh_isScFam {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0)
    (ha : ‖a₀‖ < 1 / 2) (n : ℕ) :
    IsScFam n ℂ ZZ ZZ (gwIsoPa_W a₀) (g1za_Sh δs h0' hmono' β a₀) := by
  have hy := fun k : ℤ => c51_isScFam 2 δs h0' hmono' n
    (gwIsoQ_c51Hyp (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) (gwIsoQ_pb_self_pos ha0 ha) hβ.smooth
      (gwIsoQ_rho_contDiff (glLength a₀ / 2 + 4)) (gwIsoQ_rho_hasCompactSupport _) k)
  exact gwIsoQ_isScFam_comp_contDiffOn (((hy (-1)).add (hy 0)).add (hy 1))
    (gwIsoPa_isOpen_W a₀) (gwIsoQ_pb_contDiffOn a₀) fun _ hb => gwIsoQ_pb_mem_B hb

/-- The length `K = R(a₀)/2 + 3`. -/
abbrev g1za_K (a₀ : ℂ) : ℝ := glLength a₀ / 2 + 3

/-- **The reverse shear family on the scale `H^{2+m,δ'_m}`**, with the parameters of
`gwIsoQR_pp`. -/
def g1za_ShR (β : ℝ → ℝ) (a₀ b : ℂ) : ScOperator ZZ ZZ :=
  c51_core 2 δs h0' hmono'
    (fun q => gwIsoQR_coef (gwIsoT_P a₀).L ((gwIsoT_P a₀).L / 4) (g1za_K a₀) β q.1 q.2)
    (fun q => gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 q.1 q.2) (gwIsoQR_pp a₀ b)

lemma g1za_ShR_zero (β : ℝ → ℝ) (a₀ b : ℂ) (u : (ZZ) 0) :
    g1za_ShR δs h0' hmono' β a₀ b 0 u =
      gwIsoQR_ShH (gwIsoT_P a₀).L ((gwIsoT_P a₀).L / 4) (g1za_K a₀) (g1za_K a₀) β 2
        (δ_nonneg δs h0' hmono' 0) (gwIsoQR_pp a₀ b) u := rfl

/-- **The reverse shear family is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem g1za_ShR_isScFam {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0)
    (ha : ‖a₀‖ < 1 / 2) (n : ℕ) :
    IsScFam n ℂ ZZ ZZ (gwIsoPa_W a₀) (g1za_ShR δs h0' hmono' β a₀) :=
  gwIsoQ_isScFam_comp_contDiffOn (c51_isScFam 2 δs h0' hmono' n
    (gwIsoQR_c51Hyp (K := g1za_K a₀) (g1za_K a₀) (gwIsoT_L_pos _)
      (by have := gwIsoT_L_pos (gwIsoT_P a₀); linarith) hβ))
    (gwIsoPa_isOpen_W a₀) (gwIsoQRS_pp_contDiffOn ha0 ha) fun b _ => gwIsoQR_pp_mem_B a₀ b

end Sh

/-! ## 2. Lattices -/

section Lat

/-- `C` is additive. -/
lemma g1za_C_map_add (P P' : GwIsoTP) (ζ d : ℂ) :
    gwIsoO_C P P' (ζ + d) = gwIsoO_C P P' ζ + gwIsoO_C P P' d := by
  simp only [gwIsoO_C, Complex.add_re, Complex.ofReal_add]; ring

/-- `C_{P' → P''} ∘ C_{P → P'} = C_{P → P''}`. -/
lemma g1za_C_trans (P P' P'' : GwIsoTP) (ζ : ℂ) :
    gwIsoO_C P' P'' (gwIsoO_C P P' ζ) = gwIsoO_C P P'' ζ := by
  have h := gwIsoT_L_ne P
  have h' := gwIsoT_L_ne P'
  apply Complex.ext
  · rw [gwIsoO_C_re, gwIsoO_C_re, gwIsoO_C_re]; field_simp
  · rw [gwIsoO_C_im, gwIsoO_C_im, gwIsoO_C_re, gwIsoO_C_im]; field_simp; ring

/-- A function invariant under the lattice of `P'`, composed with `C : P → P'`, is invariant under
the lattice of `P`. -/
lemma g1za_inv_comp {E : Type*} (P P' : GwIsoTP) {H : ℂ → E}
    (hH : ∀ ζ d, gwIsoT_pi P' d = 0 → H (ζ + d) = H ζ) (ζ d : ℂ) (hd : gwIsoT_pi P d = 0) :
    H (gwIsoO_C P P' (ζ + d)) = H (gwIsoO_C P P' ζ) := by
  rw [g1za_C_map_add]
  exact hH _ _ ((gwIsoO_pi_C P P' d).trans hd)

/-- The torus `P_τ`, `τ = τ₀ + s(b)`, and the torus of `S_b` have the same lattice. -/
lemma g1za_lat {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) {b : ℂ} (hb : b ∈ gwIsoPa_W a₀)
    (d : ℂ) : gwIsoT_pi (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) d = 0 ↔
      gwIsoT_pi (gwIsoT_P b) d = 0 := by
  have hL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = (gwIsoT_P b).L := by
    rw [gwIsoO_P_L ha0 ha hb.2.2, gwIsoPa_shape_re, gwIsoT_P_L (gwIsoPa_W_ne hb) hb.2.1]; ring
  obtain ⟨m, hm⟩ := g1ya_tau_eq ha0 ha (gwIsoPa_W_ne hb) hb.2.1
  have hϑ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ = (gwIsoT_P b).ϑ + m := by
    have := congrArg Complex.im hm
    have h2 : (gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ b).im = (gwIsoT_P b).ϑ + m := by
      simpa [g1ya_tau, g1ya_shape] using this
    exact h2
  have e : (⟨(gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L, (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ⟩ : ℂ) =
      ⟨(gwIsoT_P b).L, (gwIsoT_P b).ϑ⟩ + m * Complex.I := by
    rw [hL, hϑ]; exact Complex.ext (by simp) (by simp)
  rw [gwIsoT_pi_eq_zero_iff, gwIsoT_pi_eq_zero_iff, e]
  constructor
  · rintro ⟨p, q, rfl⟩
    exact ⟨p + q * m, q, by push_cast; ring⟩
  · rintro ⟨p, q, rfl⟩
    exact ⟨p - q * m, q, by push_cast; ring⟩

end Lat

/-! ## 3. The forward family -/

section Fw

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

local notation "nE" => Module.finrank ℝ E
local notation "XX" => G1zaX J δ h0 hmono hS hF
local notation "ZZ" => Zs δ h0 hmono 2
local notation "RD" => g1za_per_read J F hS hF (δ := δ) (h0 := h0) (hmono := hmono)

/-- `ρ_{S₁} e_k*(G y)` is continuous. -/
lemma g1za_InF_continuous {Y : ScBanach} {G : Y 0 →ₗ[ℝ] (ℂ → E)} (hG : G1zaPer G) (S₁ : ℝ)
    (k : Fin nE) (y : Y 0) : Continuous (g1za_InF S₁ (G y) k) := by
  have h : Continuous fun q : ℝ × ℝ => G y ⟨q.1, q.2⟩ :=
    continuous_iff_continuousAt.2 fun z =>
      (g1za_toCyl (r := 2) (fun ζ => by have := hG.lvl 0 y ζ; exact this) z).1
  exact ((gwIsoQ_rho_contDiff S₁).continuous.comp continuous_fst).mul
    ((crdL k).continuous.comp h)

lemma g1za_m_contDiff (hβ : IsCutoff β) (R : ℝ) : ContDiff ℝ ∞ (gwIsoIS_m β R) :=
  (gwIsoQR_contDiff_m hβ).comp (contDiff_const.prodMk contDiff_id)

lemma g1za_len_nonneg (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) : 0 ≤ glLength a₀ := by
  linarith [four_lt_glLength ha0 ha]

/-- **The forward family** `Fw_b = ∑_k Ins_k ∘ Sh_b ∘ In_k`. -/
def g1za_Fw (b : ℂ) : ScOperator XX XX :=
  g1za_fam J F hS hF δ h0 hmono (RD) (glLength a₀ / 2 + 3) (g1za_m_contDiff hβ (glLength a₀))
    (fun _ hx => gwIsoQR_m_zero hβ (g1za_len_nonneg ha0 ha) hx) (g1za_Sh δ h0 hmono β a₀) b

/-- **The forward family is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem g1za_Fw_isScFam (n : ℕ) :
    IsScFam n ℂ XX XX (gwIsoPa_W a₀) (g1za_Fw J F hS hF hβ ha0 ha) :=
  g1za_fam_isScFam J F hS hF δ h0 hmono (RD) _ _ _ (g1za_Sh_isScFam δ h0 hmono hβ ha0 ha n)

include hβ ha0 ha in
/-- Almost everywhere `Sh_b (In_k x)` is the three-term sum `gwIsoQ_liftF` of the reading. -/
lemma g1za_ShIn_ae {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) (k : Fin nE) (x : (XX) 0) :
    (valCLM 2 (δ_nonneg δ h0 hmono 0) (g1za_Sh δ h0 hmono β a₀ b 0
      (g1za_In δ h0 hmono (RD) (glLength a₀ / 2 + 3) k 0 x)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_liftF (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) β
        (gwIsoQ_rho (glLength a₀ / 2 + 4)) (glLength a₀ / 2 + 3) (g1za_f J F hS hF x)
        (gwIsoQ_pb a₀ b) k := by
  have hL₀ := gwIsoQ_pb_self_pos ha0 ha
  have hρ := gwIsoQ_rho_contDiff (glLength a₀ / 2 + 4)
  have hρc := gwIsoQ_rho_hasCompactSupport (glLength a₀ / 2 + 4)
  have hp := gwIsoQ_pb_mem_B hb
  rw [g1za_Sh_zero]
  have hN : ∀ n : ℤ, ∀ᵐ y ∂cyl,
      valCLM 2 (δ_nonneg δ h0 hmono 0) (g1za_In δ h0 hmono (RD) (glLength a₀ / 2 + 3) k 0 x)
        (c51_bar (gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) n
          (gwIsoQ_pb a₀ b)) y) =
      gwIsoQ_InF (glLength a₀ / 2 + 3) (g1za_f J F hS hF x) k
        (c51_bar (gwIsoQ_Psi (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) n
          (gwIsoQ_pb a₀ b)) y) := by
    intro n
    obtain ⟨c, M, hc⟩ := ((gwIsoQ_c51Hyp (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) hL₀ hβ.smooth
      hρ hρc n).ok hp).1
    exact c51_comp_ae hc (g1za_In_ae δ h0 hmono (RD) (glLength a₀ / 2 + 3) k x)
  filter_upwards [gwIsoQ_Sh1_ae (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) 2
    (δ_nonneg δ h0 hmono 0) hL₀ hβ.smooth hρ hρc hp
    (g1za_In δ h0 hmono (RD) (glLength a₀ / 2 + 3) k 0 x), ae_all_iff.2 hN] with y hy hn
  refine hy.trans ?_
  unfold gwIsoQ_liftF
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hn n]
  exact congrArg _ (gwIsoQ_InF_bar _ _ k _ y)

include hβ in
lemma g1za_liftF_continuous (b : ℂ) (k : Fin nE) (x : (XX) 0) :
    Continuous (gwIsoQ_liftF (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) β
        (gwIsoQ_rho (glLength a₀ / 2 + 4)) (glLength a₀ / 2 + 3) (g1za_f J F hS hF x)
        (gwIsoQ_pb a₀ b) k) := by
  have hβc := hβ.smooth.continuous
  have hρ := (gwIsoQ_rho_contDiff (glLength a₀ / 2 + 4)).continuous
  have hT := (gwIsoQ_contDiff_sat (glLength a₀ / 2 + 4)).continuous
  have hIn : Continuous (gwIsoQ_InF (glLength a₀ / 2 + 3) (g1za_f J F hS hF x) k) :=
    g1za_InF_continuous (RD) (glLength a₀ / 2 + 3) k x
  refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ (hIn.comp ?_)
  · unfold gwIsoQ_coefN gwIsoQ_gam
    fun_prop
  · unfold gwIsoQ_Psi
    fun_prop

/-- On `W` the lengths differ by less than `1/4`. -/
lemma g1za_len_W {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) : |glLength b - glLength a₀| < 1 / 4 := by
  rw [← gwIsoPa_shape_re]
  exact (Complex.abs_re_le_norm _).trans_lt hb.2.2

/-- **The reading of `Fw_b x`** is `m_{a₀}(Re ζ) (L_b x)(C_b ζ)`, for `b ∈ W`. -/
theorem g1za_Fw_f {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) (x : (XX) 0) :
    g1za_f J F hS hF ((g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) =
      g1za_spl (g1za_cut (gwIsoIS_m β (glLength a₀)) fun ζ =>
        g1za_L J F hS hF β (gwIsoPa_W_ne hb) hb.2.1 x (gwIsoMixA_xi a₀ b ζ)) := by
  have h4 := four_lt_glLength ha0 ha
  have hlen := abs_lt.1 (g1za_len_W hb)
  refine (g1za_fam_read J F hS hF δ h0 hmono (RD) _ _ _
    (fun k => g1za_liftF_continuous J F hS hF hβ b k x) 
    (fun k s t => gwIsoQ_liftF_per _ _ _ _ _ _ _ _ k s t)
    (fun k => g1za_ShIn_ae J F hS hF hβ ha0 ha hb k x)).trans ?_
  congr 1
  funext ζ
  simp only [g1za_cut]
  by_cases hz : |ζ.re| < glLength a₀ / 2 + 2
  · congr 1
    have hband := fun k => gwIsoQ_liftF_band hβ ha0 ha hb (S := glLength a₀ / 2 + 4)
      (Sb := glLength a₀ / 2 + 4) (S₁ := glLength a₀ / 2 + 3) le_rfl (by linarith)
      (fun s hs => gwIsoQ_rho_one hs) (by linarith) (g1za_f J F hS hF x) k (x := (ζ.re, ζ.im))
      (by change |ζ.re| ≤ _; linarith)
    simp only [hband]
    rw [gwIsoQ_sum_crd]
    exact gwIsoMix_lift_pull ha0 ha (gwIsoPa_W_ne hb) hb.2.1 _ ζ
  · rw [gwIsoQR_m_zero hβ (by linarith) (not_lt.1 hz), zero_smul, zero_smul]

/-- **`Fw_b x` lies in the hat core over `a₀`, and `L_{a₀}(Fw_b x) = L_b x ∘ C_b`.** -/
theorem g1za_Fw_spec {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) (x : (XX) 0) :
    G1zaCore J F hS hF β a₀ ((g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) ∧
      g1za_L J F hS hF β ha0 ha ((g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) =
        fun ζ => g1za_L J F hS hF β (gwIsoPa_W_ne hb) hb.2.1 x (gwIsoMixA_xi a₀ b ζ) :=
  g1za_spl_lift J F hS hF hβ ha0 ha
    (g1za_inv_comp _ _ fun ζ d hd => g1za_L_inv J F hS hF _ _ x ζ d ((g1za_lat ha0 ha hb d).1 hd))
    (g1za_Fw_f J F hS hF hβ ha0 ha hb x)

/-! ## 4. The reverse family -/

local notation "LF" => g1za_per_lift J F hS hF hβ ha0 ha (δ := δ) (h0 := h0) (hmono := hmono)

/-- **The reverse family** `Rv_b = ∑_k Ins'_k ∘ Sh'_b ∘ In'_k`. -/
def g1za_Rv (b : ℂ) : ScOperator XX XX :=
  g1za_fam J F hS hF δ h0 hmono (LF) (gwIsoT_P a₀).L (gwIsoQ_rho_contDiff (g1za_K a₀ + 1))
    (R := g1za_K a₀ + 1 + 1) (fun _ hx => gwIsoQ_rho_zero hx) (g1za_ShR δ h0 hmono β a₀) b

/-- **The reverse family is in the class `IsScFam n` on `W`**, for every `n`. -/
theorem g1za_Rv_isScFam (n : ℕ) :
    IsScFam n ℂ XX XX (gwIsoPa_W a₀) (g1za_Rv J F hS hF hβ ha0 ha) :=
  g1za_fam_isScFam J F hS hF δ h0 hmono (LF) _ _ _ (g1za_ShR_isScFam δ h0 hmono hβ ha0 ha n)

/-- The representative of `Sh'_b (In'_k x)`. -/
def g1za_RvF (b : ℂ) (x : (XX) 0) (k : Fin nE) (y : ℝ × ℝ) : ℝ :=
  gwIsoQR_coef (gwIsoT_P a₀).L ((gwIsoT_P a₀).L / 4) (g1za_K a₀) β (gwIsoQR_pp a₀ b) y *
    g1za_InF (gwIsoT_P a₀).L (g1za_L J F hS hF β ha0 ha x) k
      (gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) y)

lemma g1za_RvF_ae (b : ℂ) (k : Fin nE) (x : (XX) 0) :
    (valCLM 2 (δ_nonneg δ h0 hmono 0) (g1za_ShR δ h0 hmono β a₀ b 0
      (g1za_In δ h0 hmono (LF) (gwIsoT_P a₀).L k 0 x)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      g1za_RvF J F hS hF (β := β) ha0 ha b x k := by
  have hL := gwIsoT_L_pos (gwIsoT_P a₀)
  have hε : 0 < (gwIsoT_P a₀).L / 4 := by linarith
  have hp := gwIsoQR_pp_mem_B a₀ b
  rw [g1za_ShR_zero]
  filter_upwards [gwIsoQR_ShH_ae (g1za_K a₀) (g1za_K a₀) 2 (δ_nonneg δ h0 hmono 0) hL hε hβ hp
      (g1za_In δ h0 hmono (LF) (gwIsoT_P a₀).L k 0 x),
    gwIsoQR_comp_ae (g1za_K a₀) hL hε hβ hp
      (g1za_In_ae δ h0 hmono (LF) (gwIsoT_P a₀).L k x)] with y h1 h2
  refine h1.trans ?_
  rw [g1za_RvF]
  congr 1
  refine h2.trans ?_
  set ψ := gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) y
  obtain ⟨n, hn⟩ := rot_int 0 ψ.2
  change g1za_InF _ _ k (ψ.1, rot 0 ψ.2) = _
  rw [hn, sub_zero]
  simp only [g1za_InF]
  have e : (⟨ψ.1, ψ.2 + n⟩ : ℂ) = ⟨ψ.1, ψ.2⟩ + n * Complex.I := Complex.ext (by simp) (by simp)
  rw [e, (LF).per]

include hβ in
lemma g1za_RvF_continuous (b : ℂ) (k : Fin nE) (x : (XX) 0) :
    Continuous (g1za_RvF J F hS hF (β := β) ha0 ha b x k) := by
  have hL := gwIsoT_L_pos (gwIsoT_P a₀)
  have hε : 0 < (gwIsoT_P a₀).L / 4 := by linarith
  have hψ : Continuous fun y => gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) y :=
    (gwIsoQR_c51Hyp (K := g1za_K a₀) (β := β) (g1za_K a₀) hL hε hβ).smooth_Ψ.continuous.comp
      (continuous_const.prodMk continuous_id)
  exact ((gwIsoQR_coef_contDiff hε hβ).continuous.comp
    (continuous_const.prodMk continuous_id)).mul
      ((g1za_InF_continuous (LF) (gwIsoT_P a₀).L k x).comp hψ)

include hβ in
lemma g1za_RvF_per (b : ℂ) (k : Fin nE) (x : (XX) 0) (s t : ℝ) :
    g1za_RvF J F hS hF (β := β) ha0 ha b x k (s, t + 1) =
      g1za_RvF J F hS hF (β := β) ha0 ha b x k (s, t) := by
  have e : gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) (s, t + 1) =
      ((gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) (s, t)).1,
        (gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) (s, t)).2 +
          ((1 : ℤ) : ℝ)) := by
    simp only [gwIsoQ_Psi, Int.cast_one]
    ext
    · rfl
    · simp only; ring
  rw [g1za_RvF, g1za_RvF, e]
  congr 1
  simp only [g1za_InF]
  set ψ := gwIsoQ_Psi (gwIsoT_P a₀).L 0 (g1za_K a₀) 0 (gwIsoQR_pp a₀ b) (s, t)
  have e2 : (⟨ψ.1, ψ.2 + ((1 : ℤ) : ℝ)⟩ : ℂ) = ⟨ψ.1, ψ.2⟩ + ((1 : ℤ) : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [e2, (g1za_per_lift J F hS hF hβ ha0 ha (δ := δ) (h0 := h0) (hmono := hmono)).per]

/-- `C_b⁻¹`, on the lifts. -/
abbrev g1za_xiR (a₀ b ζ : ℂ) : ℂ :=
  gwIsoO_C (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)) (gwIsoT_P a₀) ζ

/-- **The reading of `Rv_b x`** is `m_b(Re ζ) (L_{a₀} x)(C_b⁻¹ ζ)`, for `b ∈ W`. -/
theorem g1za_Rv_f {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) (x : (XX) 0) :
    g1za_f J F hS hF ((g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) =
      g1za_spl (g1za_cut (gwIsoIS_m β (glLength b)) fun ζ =>
        g1za_L J F hS hF β ha0 ha x (g1za_xiR a₀ b ζ)) := by
  have h4 := four_lt_glLength ha0 ha
  have h4b := four_lt_glLength (gwIsoPa_W_ne hb) hb.2.1
  have hlen := abs_lt.1 (g1za_len_W hb)
  have hPL : (gwIsoT_P a₀).L = glLength a₀ + 2 := gwIsoT_P_L ha0 ha
  have hQL : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 ha hb.2.2, gwIsoPa_shape_re]; ring
  have hP0 := gwIsoT_L_pos (gwIsoT_P a₀)
  have hQ0 := gwIsoT_L_pos (gwIsoO_P a₀ (gwIsoPa_shape a₀ b))
  have hε : 0 < (gwIsoT_P a₀).L / 4 := by linarith
  have hbb : 2 * ((gwIsoT_P a₀).L / 4) ≤ (gwIsoQR_pp a₀ b).1 := by
    change _ ≤ (gwIsoT_P a₀).L ^ 2 / (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L
    rw [le_div_iff₀ hQ0, hQL, hPL]
    nlinarith
  refine (g1za_fam_read J F hS hF δ h0 hmono (LF) _ _ _
    (fun k => g1za_RvF_continuous J F hS hF hβ ha0 ha b k x)
    (fun k s t => g1za_RvF_per J F hS hF hβ ha0 ha b k x s t)
    (fun k => g1za_RvF_ae J F hS hF hβ ha0 ha b k x)).trans ?_
  congr 1
  funext ζ
  simp only [g1za_cut, g1za_RvF, gwIsoQR_coef, gwIsoQR_len_pp hε hbb, hQL]
  rw [show glLength b + 2 - 2 = glLength b by ring]
  by_cases hz : |ζ.re| < glLength b / 2 + 2
  · have hzK : |ζ.re| ≤ g1za_K a₀ := by
      change _ ≤ glLength a₀ / 2 + 3; linarith
    have hC : |(g1za_xiR a₀ b ζ).re| ≤ (gwIsoT_P a₀).L := by
      rw [gwIsoO_C_re, abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hQ0, div_le_iff₀ hQ0]
      have : |ζ.re| ≤ (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L := by rw [hQL]; linarith
      nlinarith
    simp only [g1za_InF, gwIsoQR_Psi_band a₀ b _ hzK, gwIsoQ_rho_one hzK, gwIsoQ_rho_one hC,
      gwIsoQ_rho_one (show |ζ.re| ≤ g1za_K a₀ + 1 by linarith), one_mul, one_smul, Complex.eta,
      mul_smul]
    rw [← Finset.smul_sum, gwIsoQ_sum_crd]
  · simp only [gwIsoQR_m_zero hβ (by linarith) (not_lt.1 hz), mul_zero, zero_mul, zero_smul,
      Finset.sum_const_zero, smul_zero]

/-- **`Rv_b x` lies in the hat core over `b`, and `L_b(Rv_b x) = L_{a₀} x ∘ C_b⁻¹`.** -/
theorem g1za_Rv_spec {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) (x : (XX) 0) :
    G1zaCore J F hS hF β b ((g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) ∧
      g1za_L J F hS hF β (gwIsoPa_W_ne hb) hb.2.1
          ((g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) =
        fun ζ => g1za_L J F hS hF β ha0 ha x (g1za_xiR a₀ b ζ) :=
  g1za_spl_lift J F hS hF hβ (gwIsoPa_W_ne hb) hb.2.1
    (fun ζ d hd => g1za_inv_comp _ _ (fun ζ d hd => g1za_L_inv J F hS hF ha0 ha x ζ d hd) ζ d
      ((g1za_lat ha0 ha hb d).2 hd))
    (g1za_Rv_f J F hS hF hβ ha0 ha hb x)

/-- **`Rv_b (Fw_b x) = x`** on the hat core over `b ∈ W`. -/
theorem g1za_Rv_Fw {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) {x : (XX) 0} (hx : G1zaCore J F hS hF β b x) :
    (g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0
      ((g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) = x := by
  obtain ⟨h1, h2⟩ := g1za_Rv_spec J F hS hF hβ ha0 ha hb
    ((g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x)
  refine g1za_core_ext J F hS hF hβ (gwIsoPa_W_ne hb) hb.2.1 h1 hx (h2.trans (funext fun ζ => ?_))
  rw [(g1za_Fw_spec J F hS hF hβ ha0 ha hb x).2]
  exact congrArg _ (gwIsoO_C_C _ _ ζ)

/-- **`Fw_b (Rv_b x) = x`** on the hat core over `a₀`, for `b ∈ W`. -/
theorem g1za_Fw_Rv {b : ℂ} (hb : b ∈ gwIsoPa_W a₀) {x : (XX) 0} (hx : G1zaCore J F hS hF β a₀ x) :
    (g1za_Fw J F hS hF hβ ha0 ha b : ScOperator XX XX) 0
      ((g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x) = x := by
  obtain ⟨h1, h2⟩ := g1za_Fw_spec J F hS hF hβ ha0 ha hb
    ((g1za_Rv J F hS hF hβ ha0 ha b : ScOperator XX XX) 0 x)
  refine g1za_core_ext J F hS hF hβ ha0 ha h1 hx (h2.trans (funext fun ζ => ?_))
  rw [(g1za_Rv_spec J F hS hF hβ ha0 ha hb x).2]
  exact congrArg _ (gwIsoO_C_C _ _ ζ)

/-! ## 5. The change of the reference value -/

variable {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 2)

/-- **The change from `a₀` to `c`**: the vector with the reading `m_c(Re ζ) (L_{a₀} x)(C ζ)`,
`C : P_c → P_{a₀}`. -/
def g1za_ch : ScOperator XX XX :=
  g1za_Out J F hS hF ((LF).comp (gwIsoT_P c) (gwIsoT_P a₀)) (g1za_m_contDiff hβ (glLength c))
    (fun _ hx => gwIsoQR_m_zero hβ (g1za_len_nonneg hc0 hc) hx)

/-- **`ch x` lies in the hat core over `c`, and `L_c(ch x) = L_{a₀} x ∘ C`.** -/
theorem g1za_ch_spec (x : (XX) 0) :
    G1zaCore J F hS hF β c ((g1za_ch J F hS hF hβ ha0 ha hc0 hc : ScOperator XX XX) 0 x) ∧
      g1za_L J F hS hF β hc0 hc
          ((g1za_ch J F hS hF hβ ha0 ha hc0 hc : ScOperator XX XX) 0 x) =
        fun ζ => g1za_L J F hS hF β ha0 ha x (gwIsoO_C (gwIsoT_P c) (gwIsoT_P a₀) ζ) :=
  g1za_spl_lift J F hS hF hβ hc0 hc
    (g1za_inv_comp _ _ fun ζ d hd => g1za_L_inv J F hS hF ha0 ha x ζ d hd)
    (g1za_Out_f J F hS hF ((LF).comp (gwIsoT_P c) (gwIsoT_P a₀)) _ _ x)

/-- **The changes `a₀ → c` and `c → a₀` are inverse to each other on the hat cores.** -/
theorem g1za_ch_ch {x : (XX) 0} (hx : G1zaCore J F hS hF β a₀ x) :
    (g1za_ch J F hS hF hβ hc0 hc ha0 ha : ScOperator XX XX) 0
      ((g1za_ch J F hS hF hβ ha0 ha hc0 hc : ScOperator XX XX) 0 x) = x := by
  obtain ⟨h1, h2⟩ := g1za_ch_spec J F hS hF hβ hc0 hc ha0 ha
    ((g1za_ch J F hS hF hβ ha0 ha hc0 hc : ScOperator XX XX) 0 x)
  refine g1za_core_ext J F hS hF hβ ha0 ha h1 hx (h2.trans (funext fun ζ => ?_))
  rw [(g1za_ch_spec J F hS hF hβ ha0 ha hc0 hc x).2]
  exact congrArg _ (gwIsoO_C_C _ _ ζ)

end Fw

end GWMemoir
