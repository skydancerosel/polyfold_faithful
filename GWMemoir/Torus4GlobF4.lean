import GWMemoir.Torus4GlobF3

/-!
# The family form of Theorem 2.55 near the nodes, IV: the forward direction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55,
p. 56) and §3.3.

For `v` representing a continuous section `η` of the two spheres, the glued section
`nodeSec_G a η ∘ M_{c(a)}⁻¹` is, with `z = M_{c(a)}⁻¹ y`, `D_a = (z ↦ 1/z) ∘ (z ↦ 1/(λ_a z))`,
`λ_a = e^{π(R(a) - R₀)}` and `g₀ = b_{R₀} ∘ χ` (`t4k_glue_fwd`, `t4kG_scale`),
`g₀(D_a z) ζ₁(z) + (1 - g₀(D_a z)) ζ₂(I_a z)`.  So
`F(a) = P ∘ (T(a) ∘ m_{g₀} ∘ U₁(a) ∘ H₁ + T(a) ∘ m_{1-g₀} ∘ U₂(a) ∘ H₂)`, with the Möbius
families `T(a) = (· ∘ D_a ∘ M⁻¹)`, `U₁(a) = (· ∘ D_a⁻¹)`, `U₂(a) = (· ∘ I_a ∘ D_a⁻¹)` of
`t4r4_exists_blockFam`, the multipliers of `t4k_exists_mul`, the projection of
`t4r4_exists_proj`, and two constant sc-operators `H_i` from the blocks of the nodal atlas to
the blocks of the sphere atlas, which read `ζ_i = φ η_i + (1 - φ) η_i(e₂)` (`T4kTransOut`).

* `t4kLam`, `t4kJ`, `t4kK`: the scaling.
* **`t4k_fwdFam_core`**: `T4nFwdFam` in the form of `GWMemoir.Torus4GlobN2`, from
  `T4kTransOut`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The scaling family -/

section Scale

/-- `R(a)` is smooth away from `0`. -/
lemma t4k_glLength_contDiffAt {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ glLength a := by
  unfold glLength expProfile
  exact (Real.contDiff_exp.contDiffAt.comp a
    ((contDiffAt_norm ℝ ha).inv (norm_ne_zero_iff.2 ha))).sub contDiffAt_const

/-- `λ(a) = e^{π(ψ(a) R(a) - R₀)}`. -/
def t4kLam (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : ℂ :=
  ((Real.exp (Real.pi * (ψ κ * glLength κ - R₀)) : ℝ) : ℂ)

lemma t4kLam_ne (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : t4kLam ψ R₀ κ ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'

lemma t4kLam_contDiff {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : (0 : ℂ) ∉ tsupport ψ) (R₀ : ℝ) :
    ContDiff ℝ ∞ (t4kLam ψ R₀) := by
  have hL : ContDiff ℝ ∞ fun κ => ψ κ * glLength κ := by
    refine t4r4_contDiff_of_open_cover (isOpen_ne (x := (0 : ℂ))) (isClosed_tsupport ψ).isOpen_compl
      (fun κ => ?_) (fun κ (hκ : κ ≠ 0) => ?_) (fun κ (hκ : κ ∈ (tsupport ψ)ᶜ) => ?_)
    · by_cases h : κ = 0
      · exact Or.inr (by rw [h]; exact h0)
      · exact Or.inl h
    · exact (hψ.contDiffAt.mul (t4k_glLength_contDiffAt hκ)).contDiffWithinAt
    · rw [image_eq_zero_of_notMem_tsupport hκ, zero_mul]
  exact Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul (hL.sub contDiff_const)))

/-- `z ↦ 1/z`. -/
def t4kJ : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  t4kN (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0)

/-- `z ↦ 1/(λ(a) z)`. -/
def t4kK (ψ : ℂ → ℝ) (R₀ : ℝ) : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  t4kN (fun _ => 0) (fun _ => 1) (t4kLam ψ R₀) (fun _ => 0)

lemma t4kJ_ok : T4kOk 0 1 1 0 := ⟨one_ne_zero, by norm_num⟩

lemma t4kK_ok (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : T4kOk 0 1 (t4kLam ψ R₀ κ) 0 :=
  ⟨t4kLam_ne ψ R₀ κ, by simpa using t4kLam_ne ψ R₀ κ⟩

lemma t4kJ_apply (κ : ℂ) (y : S2) : t4kJ κ y = nodeSaMfd_mob 0 1 1 0 y :=
  t4kN_apply (P := fun _ => 0) (Q := fun _ => 1) (R := fun _ => 1) (T := fun _ => 0) t4kJ_ok y

lemma t4kK_apply (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) (y : S2) :
    t4kK ψ R₀ κ y = nodeSaMfd_mob 0 1 (t4kLam ψ R₀ κ) 0 y :=
  t4kN_apply (P := fun _ => 0) (Q := fun _ => 1) (T := fun _ => 0) (t4kK_ok ψ R₀ κ) y

lemma t4kM_symm_apply {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) :
    (t4kM κ).symm y =
      nodeSaMfd_mob (t4kMT κ) (-t4kMQ κ) (-t4kMR κ) (t4kMP κ) y :=
  t4kN_symm_apply (t4kM_ok hκ) y

/-- The joint map of `z ↦ 1/z`. -/
def t4kJf (q : ℂ × S2) : S2 := nodeSaMfd_mob 0 1 1 0 q.2

/-- The joint map of `z ↦ 1/(λ z)`. -/
def t4kKf (ψ : ℂ → ℝ) (R₀ : ℝ) (q : ℂ × S2) : S2 := nodeSaMfd_mob 0 1 (t4kLam ψ R₀ q.1) 0 q.2

/-- The joint map of `M_{c(a)}⁻¹`. -/
def t4kMif (q : ℂ × S2) : S2 :=
  nodeSaMfd_mob (t4kMT q.1) (-t4kMQ q.1) (-t4kMR q.1) (t4kMP q.1) q.2

lemma t4kJf_contMDiffAt (κ : ℂ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4kJf (κ, y) :=
  t4k_mob_contMDiffAt (P := fun _ => 0) (Q := fun _ => 1) (R := fun _ => 1) (T := fun _ => 0)
    contDiff_const contDiff_const contDiff_const contDiff_const t4kJ_ok y

lemma t4kKf_contMDiffAt {ψ : ℂ → ℝ} {R₀ : ℝ} (hL : ContDiff ℝ ∞ (t4kLam ψ R₀)) (κ : ℂ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (t4kKf ψ R₀) (κ, y) :=
  t4k_mob_contMDiffAt (P := fun _ => 0) (Q := fun _ => 1) (T := fun _ => 0)
    contDiff_const contDiff_const hL contDiff_const (t4kK_ok ψ R₀ κ) y

lemma t4kMif_contMDiffAt {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4kMif (κ, y) :=
  t4k_mob_contMDiffAt (P := t4kMT) (Q := fun κ => -t4kMQ κ) (R := fun κ => -t4kMR κ)
    (T := t4kMP) t4kM_contDiff.2.2.2 t4kM_contDiff.2.1.neg t4kM_contDiff.2.2.1.neg
    t4kM_contDiff.1 (t4kM_ok hκ).symm y

end Scale

/-! ## 2. The forward family -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
variable {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The constant transfer from the nodal atlas to the sphere atlas**: for a smooth `φ` on
`S²` vanishing near `e₂`, sc-operators `H₁, H₂` from the blocks of `A` to the blocks of `As`
mapping the representatives of a continuous `η` to those of `φ η_i + (1 - φ) η_i(e₂)`, `η_i` the
restriction of `η` to the sphere `i`. -/
def T4kTransOut : Prop :=
  ∀ φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, (∀ᶠ y in 𝓝 (pt 2), φ y = 0) →
    ∃ H₁ H₂ : ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
      ∀ (η : Section E twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) η v →
        Continuous η →
        IsRep (A := As) (fun y => φ y • η (Sum.inl y : S22) +
          (1 - φ y) • η (Sum.inl (pt 2) : S22)) (H₁ 0 v) ∧
        IsRep (A := As) (fun y => φ y • η (Sum.inr y : S22) +
          (1 - φ y) • η (Sum.inr (pt 2) : S22)) (H₂ 0 v)

/-- `1 - b_{R} ∘ χ` as a smooth map. -/
def t4kGs' (R : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - t4kG R y, contMDiff_const.sub (t4kG_contMDiff R)⟩

local notation "E₀" => secSc As δs h0s hmonos
local notation "hd" => sphere3_sectionsDense q' As δs h0s hmonos

/-- **The family form of Theorem 2.55 in the forward direction, from the constant transfer**:
near every `a₀` with `0 < |a₀| < a₁`, an open `B ∋ a₀` in `{0 < |a| < a₁}` and a family `F(a)`
from the blocks of `A` to `E₀`, in the class `IsScFam n` for every `n`, such that the section of
`F(a) v` is `nodeSec_G a η ∘ M_{c(a)}⁻¹` whenever `v` represents a continuous `η`. -/
theorem t4k_fwdFam_core (hT2 : T4kTransOut As δs h0s hmonos A δ h0 hmono) {a₁ : ℝ}
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha₁ : ‖a₀‖ < a₁) (ha₁' : a₁ ≤ 1 / 2) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < a₁) ∧
      ∃ F : ℂ → ScOperator (blocks A δ h0 hmono) (E₀),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (E₀) B F) ∧
        ∀ a ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          Continuous η → IsMatchingSection twoSpheres η →
            torusEta (F a 0 v) =
              fun y => nodeSec_G stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y) := by
  set R₀ := glLength a₀ + 5 with hR₀
  have hn0 : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀
  -- the bump and the scaling
  let ψ : ContDiffBump a₀ := ⟨‖a₀‖ / 4, ‖a₀‖ / 2, by positivity, by linarith⟩
  have h0ψ : (0 : ℂ) ∉ tsupport (ψ : ℂ → ℝ) := by
    rw [ψ.tsupport_eq, Metric.mem_closedBall, dist_comm, dist_zero_right]
    change ¬ ‖a₀‖ ≤ ‖a₀‖ / 2
    linarith
  have hL := t4kLam_contDiff ψ.contDiff h0ψ R₀
  have hLeq : ∀ κ ∈ Metric.ball a₀ (‖a₀‖ / 4),
      t4kLam ψ R₀ κ = ((Real.exp (Real.pi * (glLength κ - R₀)) : ℝ) : ℂ) := fun κ hκ => by
    rw [t4kLam, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ), one_mul]
  set Λ := t4kΛR a₁ (glLength a₀ + 1) ∩ Metric.ball a₀ (‖a₀‖ / 4)
  have hΛo : IsOpen Λ := (isOpen_t4kΛR _ _).inter Metric.isOpen_ball
  have ha₀Λ : a₀ ∈ Λ :=
    ⟨⟨⟨ha₀, ha₁.trans_le ha₁'⟩, ha₁, by linarith⟩, Metric.mem_ball_self (by positivity)⟩
  -- the constant operators
  obtain ⟨H₁, H₂, hH⟩ := hT2 (t4kGs R₀) (t4kG_eventually_zero R₀)
  obtain ⟨m₁, hm₁⟩ := t4k_exists_mul (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) As δs
    h0s hmonos (t4kGs R₀)
  obtain ⟨m₂, hm₂⟩ := t4k_exists_mul (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) As δs
    h0s hmonos (t4kGs' R₀)
  obtain ⟨P, hPm, hPf⟩ := t4r4_exists_proj (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl)
    As δs h0s hmonos
  set P' := t4r4_codRestrict hd P hPm
  -- the three Möbius families
  obtain ⟨B₀, hB₀o, ha₀B₀, hB₀Λ, T, hT, hrT⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kJf (q.1, t4kKf ψ R₀ (q.1, t4kMif q)))
    (N := fun κ => ((t4kM κ).symm.trans (t4kK ψ R₀ κ)).trans (t4kJ κ))
    (fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kMif_contMDiffAt hκ.1.1 y) (t4kKf_contMDiffAt hL _ _))
      (t4kJf_contMDiffAt _ _))
    (fun κ hκ y => (congrArg (t4kJ κ) ((congrArg (t4kK ψ R₀ κ)
      (t4kM_symm_apply hκ.1.1 y)).trans (t4kK_apply ψ R₀ κ _))).trans (t4kJ_apply κ _))
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, U₁, hU₁, hrU₁⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kKf ψ R₀ (q.1, t4kJf q))
    (N := fun κ => (t4kJ κ).trans (t4kK ψ R₀ κ))
    (fun κ _ y => t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
    (fun κ _ y => (congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans (t4kK_apply ψ R₀ κ _))
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₂, hB₂o, ha₀B₂, hB₂Λ, U₂, hU₂, hrU₂⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kIf (q.1, t4kKf ψ R₀ (q.1, t4kJf q)))
    (N := fun κ => ((t4kJ κ).trans (t4kK ψ R₀ κ)).trans (t4kI κ))
    (fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
      (t4kIf_contMDiffAt hκ.1.1 _))
    (fun κ hκ y => (congrArg (t4kI κ) ((congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans
      (t4kK_apply ψ R₀ κ _))).trans (t4kI_apply_f hκ.1.1 _))
    As δs h0s hmonos ha₀Λ
  set B := B₀ ∩ B₁ ∩ B₂
  have hBo : IsOpen B := (hB₀o.inter hB₁o).inter hB₂o
  set Y : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos) := fun a =>
    (T a).comp (m₁.comp ((U₁ a).comp H₁)) + (T a).comp (m₂.comp ((U₂ a).comp H₂))
  have hY : ∀ n, IsScFam n ℂ _ _ B Y := fun n =>
    (IsScFam.comp hBo ((hT n).mono fun _ h => h.1.1) (((hU₁ n).sandwich m₁ H₁).mono
      fun _ h => h.1.2)).add
    (IsScFam.comp hBo ((hT n).mono fun _ h => h.1.1) (((hU₂ n).sandwich m₂ H₂).mono
      fun _ h => h.2))
  refine ⟨B, hBo, ⟨⟨ha₀B₀, ha₀B₁⟩, ha₀B₂⟩, fun a ha => ⟨(hB₀Λ ha.1.1).1.1.1,
    (hB₀Λ ha.1.1).1.2.1⟩, fun a => P'.comp ((Y a).comp (ScOperator.id _)),
    fun n => (hY n).sandwich P' (ScOperator.id _), fun a ha v η hr hc _ => ?_⟩
  have haΛ : a ∈ Λ := hB₀Λ ha.1.1
  have haΛ' : a ∈ t4kΛ := haΛ.1.1
  have hR : glLength a + 4 ≤ R₀ := by have := haΛ.1.2.2; linarith
  -- the sections `ζ_i` and their images
  set ζ₁ := t4kZeta R₀ Sum.inl η
  set ζ₂ := t4kZeta R₀ Sum.inr η
  have hζ : IsRep (A := As) ζ₁ (H₁ 0 v) ∧ IsRep (A := As) ζ₂ (H₂ 0 v) := hH η v hr hc
  have hφ : Continuous (t4kG R₀) := (t4kG_contMDiff R₀).continuous
  have hζ₁c : Continuous ζ₁ :=
    (hφ.smul (hc.comp continuous_inl)).add ((continuous_const.sub hφ).smul continuous_const)
  have hζ₂c : Continuous ζ₂ :=
    (hφ.smul (hc.comp continuous_inr)).add ((continuous_const.sub hφ).smul continuous_const)
  set Tm := ((t4kM a).symm.trans (t4kK ψ R₀ a)).trans (t4kJ a)
  set V₁ := (t4kJ a).trans (t4kK ψ R₀ a)
  set V₂ := ((t4kJ a).trans (t4kK ψ R₀ a)).trans (t4kI a)
  have h1 := hrT a ha.1.1 _ _ (hm₁ _ _ (hrU₁ a ha.1.2 _ _ hζ.1))
  have h2 := hrT a ha.1.1 _ _ (hm₂ _ _ (hrU₂ a ha.2 _ _ hζ.2))
  set ξ : S2 → E := (fun y => t4kGs R₀ y • (ζ₁ ∘ V₁) y) ∘ Tm +
    (fun y => t4kGs' R₀ y • (ζ₂ ∘ V₂) y) ∘ Tm with hξdef
  have hξr : IsRep (A := As) ξ (Y a 0 v) := h1.add h2
  -- the identity
  have hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ) :=
    hLeq a haΛ.2
  have hKK : ∀ z, t4kK ψ R₀ a (t4kK ψ R₀ a z) = z := fun z => by
    rw [t4kK_apply, t4kK_apply]; exact t4k_inv_invol one_ne_zero (t4kLam_ne ψ R₀ a) z
  have hJJ : ∀ z, t4kJ a (t4kJ a z) = z := fun z => by
    rw [t4kJ_apply, t4kJ_apply]; exact t4k_inv_invol one_ne_zero one_ne_zero z
  have hξ : ξ = fun y => nodeSec_G stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y) := by
    funext y
    set z := (t4kM a).symm y
    have hz : z = nodeSa_mobInv (nodeSa_c a) y := t4kM_symm_eq haΛ' y
    have hTm : Tm y = t4kJ a (t4kK ψ R₀ a z) := rfl
    have hV : V₁ (Tm y) = z := by
      change t4kK ψ R₀ a (t4kJ a (Tm y)) = z
      rw [hTm, hJJ, hKK]
    have hV₂ : V₂ (Tm y) = t4kI a z := by
      change t4kI a (V₁ (Tm y)) = _
      rw [hV]
    have hg : t4kG R₀ (Tm y) = t4kG (glLength a) z := by
      rw [hTm, t4kJ_apply, t4kK_apply, hlam]
      exact t4kG_scale _ _ z
    rw [← hz, t4k_glue_fwd haΛ' hR η z]
    simp only [hξdef, Pi.add_apply, Function.comp_apply]
    change t4kG R₀ (Tm y) • ζ₁ (V₁ (Tm y)) + (1 - t4kG R₀ (Tm y)) • ζ₂ (V₂ (Tm y)) = _
    rw [hV, hV₂, hg]
  -- the projection is the identity on `Y a v`
  have hξc : Continuous ξ :=
    (((t4kGs R₀).contMDiff.continuous.smul (hζ₁c.comp V₁.continuous)).comp Tm.continuous).add
      (((t4kGs' R₀).contMDiff.continuous.smul (hζ₂c.comp V₂.continuous)).comp Tm.continuous)
  have hmem : Y a 0 v ∈ sectionSpace As δs h0s hmonos :=
    Submodule.le_topologicalClosure _ ⟨ξ, isContSection_of_const (fun _ => rfl) hξc,
      fun x y hxy => absurd hxy (notMem_empty _), hξr⟩
  have hval : (P'.comp ((Y a).comp (ScOperator.id _)) 0 v).1 = Y a 0 v := by
    change P 0 (Y a 0 v) = Y a 0 v
    exact hPf _ hmem
  set x := P'.comp ((Y a).comp (ScOperator.id _)) 0 v
  have hxr : IsRep (A := As) ξ x.1 := by rw [hval]; exact hξr
  rw [← hξ]
  exact eq_of_isRep (X := sphere3) rfl (fun _ => rfl) (torusEta_spec x).1
    (isContSection_of_const (fun _ => rfl) hξc) (torusEta_spec x).2.1 hxr

end Fam

end GWMemoir
