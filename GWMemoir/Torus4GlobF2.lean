import GWMemoir.Torus4GlobF1

/-!
# The family form of Theorem 2.55 near the nodes, II: the inverse direction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55,
p. 56) and §3.3.

For `x ∈ E₀ = H^{3,δ₀}(S², E)` with section `ξ`, the section
`η = (φ · ξ ∘ M_{c(a)}) ⊔ (φ · ξ ∘ M_{c(a)} ∘ I_a)` of the two spheres, `φ = b_{R₀+5} ∘ χ` and
`I_a(z) = c(a)/z`, has glued map `nodeSec_G a η = ξ ∘ M_{c(a)}` for `|a|` near `a₀`
(`t4k_glue_inv`). The family `Γ(a) = G₁ ∘ F₁(a) + G₂ ∘ F₂(a)` composes the Möbius families
`F_i(a)` of `t4r4_exists_blockFam` with two constant sc-operators `G_i` from the blocks of the
sphere atlas to the blocks of the nodal atlas, which put `φ · ξ` on the sphere `i` and `0` on
the other (`T4kTransIn`).

* `t4k_cut_one`, `t4k_cut_one'`: where `b_R ≠ 0` (resp. `b_R ≠ 1` at `w`), `b_{R'} = 1`
  (resp. at `c/w`), `R + 4 ≤ R'`.
* `t4k_glue_inv`: the pointwise identity.
* **`t4k_invFam`**: `T4nInvFam` from `T4kTransIn`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs -/

section Cut

/-- Where `b_R(w) ≠ 0`, `b_{R'}(w) = 1` (`R + 4 ≤ R'`). -/
lemma t4k_cut_one {R R' : ℝ} (hR : R + 4 ≤ R') {w : ℂ} (hb : nodeSec_b stdCutoff R w ≠ 0) :
    nodeSec_b stdCutoff R' w = 1 := by
  have hw : Real.exp (-2 * Real.pi * (R / 2 + 2)) < ‖w‖ := by
    by_contra h
    exact hb (nodeSec_b_eq_zero isCutoff_stdCutoff (not_lt.1 h))
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hw)
  refine nodeSec_b_eq_one isCutoff_stdCutoff hw0 (le_of_lt (lt_of_le_of_lt ?_ hw))
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- Where `b_R(w) ≠ 1`, `b_{R'}(c/w) = 1` for `|c| = e^{-2π(R+2)}` (`R + 4 ≤ R'`). -/
lemma t4k_cut_one' {R R' : ℝ} (hR : R + 4 ≤ R') {c w : ℂ}
    (hc : ‖c‖ = Real.exp (-2 * Real.pi * (R + 2))) (hw0 : w ≠ 0)
    (hb : nodeSec_b stdCutoff R w ≠ 1) : nodeSec_b stdCutoff R' (c / w) = 1 := by
  have hw : ‖w‖ < Real.exp (-Real.pi * R) := by
    by_contra h
    exact hb (nodeSec_b_eq_one isCutoff_stdCutoff hw0 (not_lt.1 h))
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact (Real.exp_pos _).ne' hc.symm
  refine nodeSec_b_eq_one isCutoff_stdCutoff (div_ne_zero hc0 hw0) ?_
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [norm_div, le_div_iff₀ hwp, hc]
  calc Real.exp (-Real.pi * R') * ‖w‖ ≤ Real.exp (-Real.pi * R') * Real.exp (-Real.pi * R) :=
        mul_le_mul_of_nonneg_left hw.le (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * R' + -Real.pi * R) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-2 * Real.pi * (R + 2)) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

end Cut

/-! ## 2. The pointwise identity -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two-sphere section of `ξ` for the inverse direction. -/
def t4kEtaInv (R₀ : ℝ) (a : ℂ) (ξ : S2 → E) : twoSpheres.S → E :=
  (Sum.elim (fun y => t4kG R₀ y • ξ (t4kM a y)) 0 : S22 → E) +
    (Sum.elim 0 (fun y => t4kG R₀ y • ξ (t4kM a (t4kI a y))) : S22 → E)

lemma t4k_smul_key {b φ φ' : ℝ} (h1 : b * φ = b) (h2 : (1 - b) * φ' = 1 - b) (v : E) :
    b • (φ • v) + (1 - b) • (φ' • v) = v := by
  rw [smul_smul, smul_smul, h1, h2, ← add_smul, add_sub_cancel, one_smul]

/-- **The glued map of the inverse section**: `nodeSec_G a η = ξ ∘ M_{c(a)}`, for
`R(a) + 4 ≤ R₀`. -/
theorem t4k_glue_inv {a : ℂ} (ha : a ∈ t4kΛ) {R₀ : ℝ} (hR : glLength a + 4 ≤ R₀)
    (ξ : S2 → E) (z : S2) :
    nodeSec_G stdCutoff a (t4kEtaInv R₀ a ξ) z = ξ (t4kM a z) := by
  unfold nodeSec_G
  split_ifs with h1 h2
  · subst h1
    simp [t4kEtaInv, t4kG_neg]
  · have hz : z = pt 2 := (nodeSa_chi_eq_zero_iff h1).1 h2
    subst hz
    simp [t4kEtaInv, t4kG_neg, t4kI_neg ha]
  · have hw : nodeU_chart.symm (nodeSa_c a / nodeU_chart z) = t4kI a z := (t4kI_of ha h1 h2).symm
    simp only [t4kEtaInv, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero,
      zero_add, hw, t4kI_invol ha]
    refine t4k_smul_key ?_ ?_ _
    · by_cases hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart z) = 0
      · rw [hb, zero_mul]
      · rw [t4kG_of h1, t4k_cut_one hR hb, mul_one]
    · by_cases hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart z) = 1
      · rw [hb, sub_self, zero_mul]
      · rw [← hw, t4kG_of (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm,
          t4k_cut_one' hR (nodeSa_norm_c a) h2 hb, mul_one]

end Glue

/-! ## 3. The remaining constant operators and the family -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
variable {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The constant transfer from the sphere atlas to the nodal atlas**: for a smooth `φ` on `S²`
vanishing near `e₂`, sc-operators `G₁, G₂` from the blocks of `As` to the blocks of `A` mapping
the representatives of a continuous `ξ` to those of `φ ξ` on the first (resp. second) sphere
and `0` on the other. -/
def T4kTransIn : Prop :=
  ∀ φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, (∀ᶠ y in 𝓝 (pt 2), φ y = 0) →
    ∃ G₁ G₂ : ScOperator (blocks As δs h0s hmonos) (blocks A δ h0 hmono),
      ∀ (ξ : S2 → E) (x : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ x → Continuous ξ →
        IsRep (A := A) ((Sum.elim (fun y => φ y • ξ y) 0 : S22 → E)) (G₁ 0 x) ∧
        IsRep (A := A) ((Sum.elim 0 (fun y => φ y • ξ y) : S22 → E)) (G₂ 0 x)

/-- The region of the inverse family near `a₀`. -/
def t4kΛR (a₁ R₁ : ℝ) : Set ℂ := {a | a ∈ t4kΛ ∧ ‖a‖ < a₁ ∧ glLength a < R₁}

lemma isOpen_t4kΛR (a₁ R₁ : ℝ) : IsOpen (t4kΛR a₁ R₁) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  filter_upwards [isOpen_t4kΛ.mem_nhds ha.1,
    (isOpen_lt continuous_norm continuous_const).mem_nhds ha.2.1,
    (continuousAt_glLength ha.1.1).eventually (Iio_mem_nhds ha.2.2)] with b h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The joint map of `M_{c(a)}`. -/
def t4kMf (q : ℂ × S2) : S2 := nodeSaMfd_mob (t4kMP q.1) (t4kMQ q.1) (t4kMR q.1) (t4kMT q.1) q.2

/-- The joint map of `I_a`. -/
def t4kIf (q : ℂ × S2) : S2 := nodeSaMfd_mob (t4kIP q.1) (t4kIQ q.1) (t4kIR q.1) (t4kIT q.1) q.2

lemma t4kMf_contMDiffAt {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4kMf (κ, y) :=
  t4k_mob_contMDiffAt t4kM_contDiff.1 t4kM_contDiff.2.1 t4kM_contDiff.2.2.1 t4kM_contDiff.2.2.2
    (t4kM_ok hκ) y

lemma t4kIf_contMDiffAt {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ t4kIf (κ, y) :=
  t4k_mob_contMDiffAt t4kI_contDiff.1 t4kI_contDiff.2.1 t4kI_contDiff.2.2.1 t4kI_contDiff.2.2.2
    (t4kI_ok hκ) y

lemma t4kM_apply_f {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) : t4kM κ y = t4kMf (κ, y) :=
  t4kN_apply (t4kM_ok hκ) y

lemma t4kI_apply_f {κ : ℂ} (hκ : κ ∈ t4kΛ) (y : S2) : t4kI κ y = t4kIf (κ, y) :=
  t4kN_apply (t4kI_ok hκ) y

local notation "E₀" => secSc As δs h0s hmonos
local notation "hd" => sphere3_sectionsDense q' As δs h0s hmonos

/-- **The family form of Theorem 2.55 in the inverse direction, from the constant transfer**:
near every `a₀` with `0 < |a₀| < a₁`, an open `B ∋ a₀` in `{0 < |a| < a₁}` and a family `Γ(a)`
from `E₀` to the blocks of `A`, in the class `IsScFam n` for every `n`, with `Γ(a) x` the
representative of a continuous section with matching nodal values whose glued map is
`ξ_x ∘ M_{c(a)}`. -/
theorem t4k_invFam_core (hT1 : T4kTransIn As δs h0s hmonos A δ h0 hmono) {a₁ : ℝ}
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha₁ : ‖a₀‖ < a₁) (ha₁' : a₁ ≤ 1 / 2) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < a₁) ∧
      ∃ Γ : ℂ → ScOperator (E₀) (blocks A δ h0 hmono),
        (∀ n, IsScFam n ℂ (E₀) (blocks A δ h0 hmono) B Γ) ∧
        ∀ a ∈ B, ∀ x : (E₀) 0, ∃ η : Section E twoSpheres, IsRep η (Γ a 0 x) ∧ Continuous η ∧
          IsMatchingSection twoSpheres η ∧
            (fun y => nodeSec_G stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) = torusEta x := by
  set R₀ := glLength a₀ + 5
  set Λ := t4kΛR a₁ (glLength a₀ + 1)
  have hΛo : IsOpen Λ := isOpen_t4kΛR _ _
  have ha₀Λ : a₀ ∈ Λ := ⟨⟨ha₀, ha₁.trans_le ha₁'⟩, ha₁, by linarith⟩
  obtain ⟨G₁, G₂, hG⟩ := hT1 (t4kGs R₀) (t4kG_eventually_zero R₀)
  -- the two Möbius families on the blocks of `As`
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, F₁, hF₁, hr₁⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo (Nf := t4kMf) (N := t4kM)
    (fun κ hκ y => t4kMf_contMDiffAt hκ.1 y) (fun κ hκ y => t4kM_apply_f hκ.1 y)
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₂, hB₂o, ha₀B₂, hB₂Λ, F₂, hF₂, hr₂⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo (Nf := fun q => t4kMf (q.1, t4kIf q))
    (N := fun κ => (t4kI κ).trans (t4kM κ))
    (fun κ hκ y => t4k_comp_contMDiffAt (t4kIf_contMDiffAt hκ.1 y)
      (t4kMf_contMDiffAt hκ.1 _))
    (fun κ hκ y => (congrArg (t4kM κ) (t4kI_apply_f hκ.1 y)).trans (t4kM_apply_f hκ.1 _))
    As δs h0s hmonos ha₀Λ
  refine ⟨B₁ ∩ B₂, hB₁o.inter hB₂o, ⟨ha₀B₁, ha₀B₂⟩, fun a ha => ⟨(hB₁Λ ha.1).1.1,
    (hB₁Λ ha.1).2.1⟩, fun a => G₁.comp ((F₁ a).comp (hd).inclOp) +
      G₂.comp ((F₂ a).comp (hd).inclOp), fun n => ?_, fun a ha x => ?_⟩
  · exact ((((hF₁ n).sandwich G₁ (hd).inclOp).mono inter_subset_left).add
      (((hF₂ n).sandwich G₂ (hd).inclOp).mono inter_subset_right))
  have haΛ : a ∈ Λ := hB₁Λ ha.1
  have hR : glLength a + 4 ≤ R₀ := by have := haΛ.2.2; linarith
  set ξ := torusEta x
  have hξc : Continuous ξ := torusEta_continuous x
  have hξr : IsRep (A := As) ξ x.1 := (torusEta_spec x).2.1
  have h1 := hr₁ a ha.1 ξ x.1 hξr
  have h2 := hr₂ a ha.2 ξ x.1 hξr
  have hc1 : Continuous (ξ ∘ t4kM a) := hξc.comp (t4kM a).continuous
  have hc2 : Continuous (ξ ∘ ((t4kI a).trans (t4kM a))) :=
    hξc.comp ((t4kI a).trans (t4kM a)).continuous
  obtain ⟨hg1, -⟩ := hG _ _ h1 hc1
  obtain ⟨-, hg2⟩ := hG _ _ h2 hc2
  refine ⟨t4kEtaInv R₀ a ξ, hg1.add hg2, ?_, ?_, ?_⟩
  · have hφ : Continuous (t4kG R₀) := (t4kG_contMDiff R₀).continuous
    refine Continuous.add ?_ ?_
    · exact (hφ.smul hc1).sumElim continuous_const
    · exact continuous_const.sumElim (hφ.smul hc2)
  · refine isMatchingSection_twoSpheres ?_
    simp [t4kEtaInv, t4kG_pt2]
  · funext y
    have e := t4k_glue_inv haΛ.1 hR ξ (nodeSa_mobInv (nodeSa_c a) y)
    rw [← t4kM_symm_eq haΛ.1 y, Diffeomorph.apply_symm_apply, t4kM_symm_eq haΛ.1 y] at e
    exact e

end Fam

end GWMemoir
