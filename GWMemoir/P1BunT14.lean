import GWMemoir.P1BunT13
import GWMemoir.P1NSmInv13
import GWMemoir.P1Cls4

/-!
# The hat gluing of forms with values in a constant space, and its inverse on the image of `π̂_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, `⊖̂_a`, Theorem 2.50, pp. 49–52), Theorem 2.55 (p. 56) and Lemma 3.17 (pp. 72–74), for the
fibre part of the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The base map reads sections on the glued sphere through `Θ_a = M_{c(a)}⁻¹ ∘ M_{W(a)}` (`p1nsTh`).
On the forms on `twoSpheres` with values in a constant space `E`:

* `p1bu1Hat s a ν = M_{W(a)}^* (⊕̂_a ν)`, the hat gluing read on the smooth chart, and
  `p1bu1Spl s a φ = π̂_a`-splitting of `(M_{W(a)}⁻¹)^* φ` (`zyPi`): on the first sphere
  `F₃(b_a) (Θ_a⁻¹)^* φ`, on the second `I_a^*(F₄(b_a) (Θ_a⁻¹)^* φ)`;
* **`p1bu1Hat_Spl`**: `Hat (Spl φ) = φ`, **`p1bu1Spl_Hat`**: `Spl (Hat ν) = ν - (1 - π̂_a) ν`;
* `p1bu1Hat_isAntiOff`, `p1bu1Spl_isAntiOff`: both preserve the forms anti-linear off the nodes,
  for a constant complex structure `J₀`; `p1bu1Hat_clm`, `p1bu1Spl_clm`: both commute with a
  constant linear map of `E`;
* **`p1bu1_exists_hatFam`**: near every `0 < |a₀| < 1/2`, a family from the fibre blocks of an
  atlas of `twoSpheres` to those of an atlas of `sphere3`, in the class `IsScFam n` for every `n`,
  mapping the representatives of an anti-linear `ν` to those of `Hat ν`;
* **`p1bu1_exists_splFam`**: a family in the other direction for `Spl`, on all forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

/-! ## 1. The two maps on forms -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {s : Fin 3}

/-- **The hat gluing `⊕̂_a ν` read on the smooth chart**, `M_{W(a)}^* (⊕̂_a ν)`. -/
def p1bu1Hat (s : Fin 3) (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwPull (p1nsMW s a) (zwHat a ν)

/-- **The splitting of a form on the smooth chart** by the projection `π̂_a`. -/
def p1bu1Spl (s : Fin 3) (a : ℂ) (φ : Form E sphere3) : Form E twoSpheres :=
  zyPi a (zwPull (p1nsMW s a).symm φ)

/-- The hat gluing through `Θ_a`: `Θ_a^*(b_a ν₁ + (1 - b_a) I_a^* ν₂)`. -/
lemma p1bu1Hat_eq_th (ν : Form E twoSpheres) :
    p1bu1Hat s a ν = zwPull (p1nsTh s a)
      (zwM (zyB a) (zyP ν) + zwM (fun z => 1 - zyB a z) (zyQ a ν)) := by
  rw [p1bu1Hat, zwHat, ← zwPull_trans]
  rfl

lemma p1bu1_pull_symm_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ : Form E sphere3) :
    zwPull N.symm (zwPull N ξ) = ξ := by
  rw [← zwPull_trans, Diffeomorph.symm_trans_self, zwPull_refl]

lemma p1bu1_pull_pull_symm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ : Form E sphere3) :
    zwPull N (zwPull N.symm ξ) = ξ := by
  rw [← zwPull_trans, Diffeomorph.self_trans_symm, zwPull_refl]

/-- `b F₃(b) + (1 - b) F₄(b) = 1`. -/
lemma p1bu1_F_glue (b : ℝ) : b * Neck.F3 b + (1 - b) * Neck.F4 b = 1 := by
  have hγ := (gam_pos' b).ne'
  simp only [Neck.F3, Neck.F4]
  field_simp

/-- **`⊕̂_a π̂_a`-splitting is the identity**: `Hat (Spl φ) = φ`. -/
theorem p1bu1Hat_Spl (ha : a ∈ t4kΛ) (φ : Form E sphere3) :
    p1bu1Hat s a (p1bu1Spl s a φ) = φ := by
  rw [p1bu1Hat, p1bu1Spl, zyPi, zwHat_zyMk ha]
  set χ := zwPull (t4kM a) (zwPull (p1nsMW s a).symm φ)
  have e : zwM (zyB a) (zwM (fun z => Neck.F3 (zyB a z)) χ) +
      zwM (fun z => 1 - zyB a z) (zwM (fun z => Neck.F4 (zyB a z)) χ) = χ := by
    funext y
    change zyB a y • Neck.F3 (zyB a y) • χ y + (1 - zyB a y) • Neck.F4 (zyB a y) • χ y = χ y
    rw [smul_smul, smul_smul, ← add_smul, p1bu1_F_glue, one_smul]
  rw [e, p1bu1_pull_symm_pull, p1bu1_pull_pull_symm]

/-- **`Spl (Hat ν) = ν - (1 - π̂_a) ν`.** -/
theorem p1bu1Spl_Hat (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) :
    p1bu1Spl s a (p1bu1Hat s a ν) = ν - zyTheta a ν := by
  rw [p1bu1Spl, p1bu1Hat, p1bu1_pull_symm_pull, zy_sub_theta ha]

/-- `L ∘ ν` for a constant linear map `L`. -/
def p1bu1Clm {m : ℕ} {X : NodalSurface m} {E' : Type} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (L : E →L[ℝ] E') (ν : Form E X) : Form E' X := fun y => L.comp (ν y)

lemma p1bu1_pull_clm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (L : E →L[ℝ] E)
    (ξ : Form E sphere3) : zwPull N (p1bu1Clm L ξ) = p1bu1Clm L (zwPull N ξ) := rfl

lemma p1bu1_zwM_clm (g : S2 → ℝ) (L : E →L[ℝ] E) (ξ : Form E sphere3) :
    zwM g (p1bu1Clm L ξ) = p1bu1Clm L (zwM g ξ) := by
  funext y
  change g y • L.comp (ξ y) = L.comp (g y • ξ y)
  rw [ContinuousLinearMap.comp_smul]

lemma p1bu1_clm_add (L : E →L[ℝ] E) (ξ η : Form E sphere3) :
    p1bu1Clm L (ξ + η) = p1bu1Clm L ξ + p1bu1Clm L η :=
  funext fun y => ContinuousLinearMap.comp_add L (ξ y) (η y)

/-- **`Hat` commutes with a constant linear map.** -/
theorem p1bu1Hat_clm (L : E →L[ℝ] E) (ν : Form E twoSpheres) :
    p1bu1Hat s a (p1bu1Clm L ν) = p1bu1Clm L (p1bu1Hat s a ν) := by
  have h1 : zwSide Sum.inl (p1bu1Clm L ν) = p1bu1Clm L (zwSide Sum.inl ν) := rfl
  have h2 : zwSide Sum.inr (p1bu1Clm L ν) = p1bu1Clm L (zwSide Sum.inr ν) := rfl
  rw [p1bu1Hat, zwHat, h1, h2, p1bu1_pull_clm, p1bu1_zwM_clm, p1bu1_zwM_clm, ← p1bu1_clm_add,
    p1bu1_pull_clm, p1bu1_pull_clm]
  rfl

/-- **`Spl` commutes with a constant linear map.** -/
theorem p1bu1Spl_clm (L : E →L[ℝ] E) (φ : Form E sphere3) :
    p1bu1Spl s a (p1bu1Clm L φ) = p1bu1Clm L (p1bu1Spl s a φ) := by
  rw [p1bu1Spl, zyPi, p1bu1_pull_clm, p1bu1_pull_clm, p1bu1_zwM_clm, p1bu1_zwM_clm]
  funext x
  rcases x with z | w <;> rfl

end Maps

/-! ## 2. Anti-linearity -/

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
variable {a : ℂ} {s : Fin 3} {c0 c0' : E}

lemma p1bu1_holo_MW (s : Fin 3) (a : ℂ) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) x).comp (sphere3.j.J x) =
      (sphere3.j.J (p1nsMW s a x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsMW s a) x) :=
  ContinuousLinearMap.ext fun v => ((p1MobAut (p1nsW s a)).holo x v).symm

lemma p1bu1_holo_M (a : ℂ) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) x).comp (sphere3.j.J x) =
      (sphere3.j.J (t4kM a x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) x) :=
  zr_t4kN_holo _ _ _ _ a x

local notation "JJ" => torus4NodeJ J₀ hsq

/-- **`⊕̂_a ν` read on the smooth chart is anti-linear** for `ν` anti-linear off the nodes. -/
theorem p1bu1Hat_isAntiOff (ha : a ∈ t4kΛ) {ν : Form E twoSpheres}
    (hν : IsAntiOff (JJ) twoSpheres (fun _ => c0) ν) :
    IsAntiOff (JJ) sphere3 (fun _ => c0') (p1bu1Hat s a ν) := by
  intro x _
  rw [p1bu1Hat_eq_th]
  have hh : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) x).comp (sphere3.j.J x) =
      (sphere3.j.J (p1nsTh s a x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1nsTh s a) x) :=
    zw_holo_trans (X := sphere3) (p1bu1_holo_MW s a)
      (zr_holo_symm (X := sphere3) (p1bu1_holo_M a))
  refine zy_anti_pull (JJ) c0' (p1nsTh s a) hh ?_
  set z := p1nsTh s a x
  refine Submodule.add_mem _ ?_ ?_
  · by_cases hz : z = pt 2
    · change zyB a z • zyP ν z ∈ _
      rw [hz, zyB, t4kG_pt2, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (zy_anti_P (JJ) c0 hν hz)
  · by_cases hz : z = -pt 2
    · change (1 - zyB a z) • zyQ a ν z ∈ _
      rw [hz, zyB, t4kG_neg, sub_self, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (zy_anti_Q (JJ) c0 hν fun h => hz ?_)
      rw [← t4kI_invol ha z, h, t4kI_pt2 ha]

/-- **`Spl φ` is anti-linear off the nodes** for `φ` anti-linear. -/
theorem p1bu1Spl_isAntiOff {φ : Form E sphere3}
    (hφ : IsAntiOff (JJ) sphere3 (fun _ => c0') φ) :
    IsAntiOff (JJ) twoSpheres (fun _ => c0) (p1bu1Spl s a φ) := by
  have h1 : ∀ z, zwPull (t4kM a) (zwPull (p1nsMW s a).symm φ) z ∈
      sphere3.antiLinearForms (JJ) c0 z := fun z => by
    refine zy_anti_pull (JJ) c0 (t4kM a) (p1bu1_holo_M a) ?_
    refine zy_anti_pull (JJ) c0 (p1nsMW s a).symm
      (zr_holo_symm (X := sphere3) (p1bu1_holo_MW s a)) ?_
    exact hφ _ fun p hp => absurd hp (Set.notMem_empty p)
  intro x _
  rcases x with z | w
  · refine (zy_anti_side (JJ) c0 true z _).2 ?_
    exact Submodule.smul_mem _ _ (h1 z)
  · refine (zy_anti_side (JJ) c0 false w _).2 ?_
    refine zy_anti_pull (JJ) c0 (t4kI a) (fun x => zr_t4kN_holo _ _ _ _ a x) ?_
    exact Submodule.smul_mem _ _ (h1 _)

end Anti

/-! ## 3. The families -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "FS" => fibreBlocks As δs h0s hmonos
local notation "FN" => fibreBlocks A δ h0 hmono

/-- The parameters near `a₀` used in the families: a bump `ψ`, `R₀ = R(a₀) + 5`, and an open
`Λ ∋ a₀` on which `λ_a = e^{π(R(a) - R₀)}` and `R(a) + 4 ≤ R₀`. -/
lemma p1bu1_exists_par {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ (ψ : ℂ → ℝ) (R₀ : ℝ) (Λ : Set ℂ), IsOpen Λ ∧ a₀ ∈ Λ ∧ Λ ⊆ t4kΛ ∧
      ContDiff ℝ ∞ (t4kLam ψ R₀) ∧ ∀ a ∈ Λ, glLength a + 4 ≤ R₀ ∧
        t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ) := by
  set R₀ := glLength a₀ + 5 with hR₀
  have hn0 : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀.1
  let ψ : ContDiffBump a₀ := ⟨‖a₀‖ / 4, ‖a₀‖ / 2, by positivity, by linarith⟩
  have h0ψ : (0 : ℂ) ∉ tsupport (ψ : ℂ → ℝ) := by
    rw [ψ.tsupport_eq, Metric.mem_closedBall, dist_comm, dist_zero_right]
    change ¬ ‖a₀‖ ≤ ‖a₀‖ / 2
    linarith
  refine ⟨ψ, R₀, t4kΛR (1 / 2) (glLength a₀ + 1) ∩ Metric.ball a₀ (‖a₀‖ / 4),
    (isOpen_t4kΛR _ _).inter Metric.isOpen_ball,
    ⟨⟨ha₀, ha₀.2, by linarith⟩, Metric.mem_ball_self (by positivity)⟩, fun a ha => ha.1.1,
    t4kLam_contDiff ψ.contDiff h0ψ R₀, fun a ha => ⟨?_, ?_⟩⟩
  · have := ha.1.2.2; linarith
  · rw [t4kLam, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall ha.2), one_mul]

/-- **The family of the hat gluing on the fibre blocks**: near every `0 < |a₀| < 1/2`, a family
`F(a)` from the fibre blocks of an atlas of `twoSpheres` (standard necks, glueing charts) to those
of an atlas of `sphere3`, in the class `IsScFam n` for every `n`, mapping the representatives of a
form `ν` anti-linear off the nodes to those of `Hat ν`. -/
theorem p1bu1_exists_hatFam (JE : AlmostComplexStructure E E) (s : Fin 3) (hA : IsStdNeck A)
    (hG : GlueCharts A) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧ ∃ F : ℂ → ScOperator (FN) (FS),
      (∀ n, IsScFam n ℂ (FN) (FS) B F) ∧
      ∀ a ∈ B, ∀ (ν : Form E twoSpheres) (v : (FN) 0),
        IsAntiOff JE twoSpheres (fun _ => c0) ν → IsFormRep (A := A) ν v →
          IsFormRep (A := As) (p1bu1Hat s a ν) (F a 0 v) := by
  obtain ⟨ψ, R₀, Λ, hΛo, ha₀Λ, hΛ, hL, hR⟩ := p1bu1_exists_par ha₀
  obtain ⟨H₁, hH₁⟩ := zx_transOut_side As δs h0s hmonos A δ h0 hmono JE hA hG true (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  obtain ⟨H₂, hH₂⟩ := zx_transOut_side As δs h0s hmonos A δ h0 hmono JE hA hG false (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  have hTf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => t4kJf (q.1, t4kKf ψ R₀ (q.1, t4kMif q))) (κ, y) :=
    fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kMif_contMDiffAt (hΛ hκ) y) (t4kKf_contMDiffAt hL _ _))
      (t4kJf_contMDiffAt _ _)
  have hTe : ∀ κ ∈ Λ, ∀ y, zwTm ψ R₀ κ y = t4kJf (κ, t4kKf ψ R₀ (κ, t4kMif (κ, y))) :=
    fun κ hκ y => (congrArg (t4kJ κ) ((congrArg (t4kK ψ R₀ κ)
      (t4kM_symm_apply (hΛ hκ) y)).trans (t4kK_apply ψ R₀ κ _))).trans (t4kJ_apply κ _)
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, P₁, hP₁, hrP₁⟩ := zw_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo hTf hTe As δs h0s hmonos
    (t4kGs R₀) ha₀Λ
  obtain ⟨B₂, hB₂o, ha₀B₂, -, P₂, hP₂, hrP₂⟩ := zw_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo hTf hTe As δs h0s hmonos
    (t4kGs' R₀) ha₀Λ
  obtain ⟨B₃, hB₃o, ha₀B₃, -, U₁, hU₁, hrU₁⟩ := zq_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kKf ψ R₀ (q.1, t4kJf q)) (N := zwV₁ ψ R₀)
    (fun κ _ y => t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
    (fun κ _ y => (congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans (t4kK_apply ψ R₀ κ _))
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₄, hB₄o, ha₀B₄, -, U₂, hU₂, hrU₂⟩ := zq_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kIf (q.1, t4kKf ψ R₀ (q.1, t4kJf q))) (N := zwV₂ ψ R₀)
    (fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
      (t4kIf_contMDiffAt (hΛ hκ) _))
    (fun κ hκ y => (congrArg (t4kI κ) ((congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans
      (t4kK_apply ψ R₀ κ _))).trans (t4kI_apply_f (hΛ hκ) _))
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₅, hB₅o, ha₀B₅, -, W, hW, hrW⟩ := zq_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := fun q : ℂ × S2 => p1Mob (p1nsW s q.1) q.2) (N := p1nsMW s)
    (fun _ hκ y => contMDiffAt_p1nsMob s hκ y) (fun _ _ _ => rfl) As δs h0s hmonos ha₀
  set B := B₁ ∩ B₂ ∩ B₃ ∩ B₄ ∩ B₅ with hBdef
  have hBo : IsOpen B := (((hB₁o.inter hB₂o).inter hB₃o).inter hB₄o).inter hB₅o
  refine ⟨B, hBo, ⟨⟨⟨⟨ha₀B₁, ha₀B₂⟩, ha₀B₃⟩, ha₀B₄⟩, ha₀B₅⟩,
    fun a ha => hΛ (hB₁Λ ha.1.1.1.1),
    fun a => (W a).comp ((P₁ a).comp ((U₁ a).comp H₁) + (P₂ a).comp ((U₂ a).comp H₂)),
    fun n => ?_, fun a ha ν v hν hr => ?_⟩
  · exact IsScFam.comp hBo ((hW n).mono fun _ h => h.2)
      ((IsScFam.comp hBo ((hP₁ n).mono fun _ h => h.1.1.1.1)
        (IsScFam.comp hBo ((hU₁ n).mono fun _ h => h.1.1.2) (isScFam_const n B H₁))).add
      (IsScFam.comp hBo ((hP₂ n).mono fun _ h => h.1.1.1.2)
        (IsScFam.comp hBo ((hU₂ n).mono fun _ h => h.1.2) (isScFam_const n B H₂))))
  · have haΛ : a ∈ Λ := hB₁Λ ha.1.1.1.1
    have r₁ := hrP₁ a ha.1.1.1.1 _ _ (hrU₁ a ha.1.1.2 _ _ (hH₁ ν v hν hr))
    have r₂ := hrP₂ a ha.1.1.1.2 _ _ (hrU₂ a ha.1.2 _ _ (hH₂ ν v hν hr))
    have e := zw_hat_eq (ψ := ψ) (hΛ haΛ) (hR a haΛ).1 (hR a haΛ).2 ν
    have r : IsFormRep (A := As) (zwHat a ν)
        (((P₁ a).comp ((U₁ a).comp H₁) + (P₂ a).comp ((U₂ a).comp H₂)) 0 v) := by
      rw [← e]
      exact r₁.add r₂
    exact hrW a ha.2 _ _ r

/-! ### The splitting family -/

/-- `D_a = J ∘ K_a`, the inverse of `V₁`. -/
def p1bu1D (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (t4kK ψ R₀ κ).trans (t4kJ κ)

/-- `V₁ ∘ D_a = id`. -/
lemma p1bu1_D_V₁ (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) :
    (p1bu1D ψ R₀ κ).trans (zwV₁ ψ R₀ κ) = Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ := by
  have hKK : ∀ z, t4kK ψ R₀ κ (t4kK ψ R₀ κ z) = z := fun z => by
    rw [t4kK_apply, t4kK_apply]; exact t4k_inv_invol one_ne_zero (t4kLam_ne ψ R₀ κ) z
  have hJJ : ∀ z, t4kJ κ (t4kJ κ z) = z := fun z => by
    rw [t4kJ_apply, t4kJ_apply]; exact t4k_inv_invol one_ne_zero one_ne_zero z
  refine Diffeomorph.ext fun y => ?_
  change t4kK ψ R₀ κ (t4kJ κ (t4kJ κ (t4kK ψ R₀ κ y))) = y
  rw [hJJ, hKK]

/-- `g₀ ∘ D_a = b_a`. -/
lemma p1bu1_G_D {ψ : ℂ → ℝ} {R₀ : ℝ} {a : ℂ}
    (hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ)) (y : S2) :
    t4kG R₀ (p1bu1D ψ R₀ a y) = zyB a y := by
  change t4kG R₀ (t4kJ a (t4kK ψ R₀ a y)) = _
  rw [t4kJ_apply, t4kK_apply, hlam]
  exact t4kG_scale _ _ _

/-- The smooth functions `F₃ ∘ g₀`, `F₄ ∘ g₀` on `S²`. -/
def p1bu1Fs (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (R₀ : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => F (t4kG R₀ y), hF.contMDiff.comp (t4kG_contMDiff R₀)⟩

/-- The side of `Spl φ` on the first sphere through the Möbius families. -/
lemma p1bu1_spl_inl {ψ : ℂ → ℝ} {R₀ : ℝ} {a : ℂ} (hR : glLength a + 4 ≤ R₀)
    (hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ))
    (χ : Form E sphere3) :
    zwM (t4kG R₀) (zwPull (p1bu1D ψ R₀ a) (zwM (fun y => Neck.F3 (t4kG R₀ y))
      (zwPull (zwV₁ ψ R₀ a) χ))) = zwM (fun z => Neck.F3 (zyB a z)) χ := by
  rw [zwPull_zwMul, ← zwPull_trans, p1bu1_D_V₁, zwPull_refl, zwMul_zwMul]
  congr 1
  funext y
  change t4kG R₀ y * Neck.F3 (t4kG R₀ (p1bu1D ψ R₀ a y)) = _
  rw [p1bu1_G_D hlam]
  by_cases hb : zyB a y = 0
  · rw [hb]; simp [Neck.F3]
  · rw [zw_cut₁ hR hb, one_mul]

/-- The side of `Spl φ` on the second sphere through the Möbius families. -/
lemma p1bu1_spl_inr {ψ : ℂ → ℝ} {R₀ : ℝ} {a : ℂ} (ha : a ∈ t4kΛ) (hR : glLength a + 4 ≤ R₀)
    (hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ))
    (χ : Form E sphere3) :
    zwM (t4kG R₀) (zwPull ((t4kI a).trans (p1bu1D ψ R₀ a)) (zwM (fun y => Neck.F4 (t4kG R₀ y))
      (zwPull (zwV₁ ψ R₀ a) χ))) =
      zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z)) χ) := by
  rw [zwPull_trans, zwPull_zwMul (p1bu1D ψ R₀ a), ← zwPull_trans (p1bu1D ψ R₀ a), p1bu1_D_V₁,
    zwPull_refl, zwPull_zwMul, zwPull_zwMul, zwMul_zwMul]
  congr 1
  funext y
  change t4kG R₀ y * Neck.F4 (t4kG R₀ (p1bu1D ψ R₀ a (t4kI a y))) = Neck.F4 (zyB a (t4kI a y))
  rw [p1bu1_G_D hlam]
  by_cases hb : zyB a (t4kI a y) = 1
  · rw [hb]; simp [Neck.F4]
  · have h := zw_cut₂ ha hR hb
    rw [t4kI_invol ha] at h
    rw [h, one_mul]

/-- `Spl φ` as the sum of its two sides. -/
lemma p1bu1Spl_eq_ext (s : Fin 3) (a : ℂ) (φ : Form E sphere3) :
    p1bu1Spl s a φ =
      p1bu1Ext true (zwM (fun z => Neck.F3 (zyB a z)) (zwPull (p1nseThi s a) φ)) +
        p1bu1Ext false (zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z))
          (zwPull (p1nseThi s a) φ))) := by
  have e : zwPull (t4kM a) (zwPull (p1nsMW s a).symm φ) = zwPull (p1nseThi s a) φ := by
    rw [← zwPull_trans]; rfl
  rw [p1bu1Spl, zyPi, e]
  funext x
  rcases x with z | w
  · exact (add_zero _).symm
  · exact (zero_add _).symm

/-- **The family of the splitting on the fibre blocks**: near every `0 < |a₀| < 1/2`, a family
`R(a)` from the fibre blocks of an atlas of `sphere3` to those of an atlas of `twoSpheres` with the
standard necks, in the class `IsScFam n` for every `n`, mapping the representatives of `φ` to those
of `Spl φ`. -/
theorem p1bu1_exists_splFam (s : Fin 3) (hA : IsStdNeck A) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧ ∃ R : ℂ → ScOperator (FS) (FN),
      (∀ n, IsScFam n ℂ (FS) (FN) B R) ∧
      ∀ a ∈ B, ∀ (φ : Form E sphere3) (x : (FS) 0), IsFormRep (A := As) φ x →
        IsFormRep (A := A) (p1bu1Spl s a φ) (R a 0 x) := by
  obtain ⟨ψ, R₀, Λ, hΛo, ha₀Λ, hΛ, hL, hR⟩ := p1bu1_exists_par ha₀
  obtain ⟨H₁, hH₁⟩ := p1bu1_transIn_side As δs h0s hmonos A δ h0 hmono hA true (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  obtain ⟨H₂, hH₂⟩ := p1bu1_transIn_side As δs h0s hmonos A δ h0 hmono hA false (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  have hDf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => t4kJf (q.1, t4kKf ψ R₀ q)) (κ, y) := fun κ _ y =>
    t4k_comp_contMDiffAt (t4kKf_contMDiffAt hL κ y) (t4kJf_contMDiffAt _ _)
  have hDe : ∀ κ ∈ Λ, ∀ y, p1bu1D ψ R₀ κ y = t4kJf (κ, t4kKf ψ R₀ (κ, y)) := fun κ _ y =>
    (congrArg (t4kJ κ) (t4kK_apply ψ R₀ κ y)).trans (t4kJ_apply κ _)
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, P₁, hP₁, hrP₁⟩ := zw_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo hDf hDe As δs h0s hmonos
    (p1bu1Fs Neck.F3 Neck.contDiff_F3 R₀) ha₀Λ
  obtain ⟨B₂, hB₂o, ha₀B₂, -, P₂, hP₂, hrP₂⟩ := zw_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kJf (q.1, t4kKf ψ R₀ (q.1, t4kIf q)))
    (N := fun κ => (t4kI κ).trans (p1bu1D ψ R₀ κ))
    (fun κ hκ y => t4k_comp_contMDiffAt (g := t4kIf)
      (f := fun q : ℂ × S2 => t4kJf (q.1, t4kKf ψ R₀ q)) (t4kIf_contMDiffAt (hΛ hκ) y)
      (hDf κ hκ _))
    (fun κ hκ y => (hDe κ hκ _).trans (congrArg (fun w : S2 => t4kJf (κ, t4kKf ψ R₀ (κ, w)))
      (t4kI_apply_f (hΛ hκ) y))) As δs h0s hmonos
    (p1bu1Fs Neck.F4 Neck.contDiff_F4 R₀) ha₀Λ
  obtain ⟨B₃, hB₃o, ha₀B₃, -, U, hU, hrU⟩ := zq_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kKf ψ R₀ (q.1, t4kJf q)) (N := zwV₁ ψ R₀)
    (fun κ _ y => t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
    (fun κ _ y => (congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans (t4kK_apply ψ R₀ κ _))
    As δs h0s hmonos ha₀Λ
  obtain ⟨B₅, hB₅o, ha₀B₅, -, W, hW, hrW⟩ := zq_exists_formFam
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1nseThif s) (N := p1nseThi s)
    (fun _ hκ y => contMDiffAt_p1nseThif s hκ y) (fun _ hκ y => p1nseThi_eq_f s hκ y) As δs h0s
    hmonos ha₀
  set B := B₁ ∩ B₂ ∩ B₃ ∩ B₅ with hBdef
  have hBo : IsOpen B := ((hB₁o.inter hB₂o).inter hB₃o).inter hB₅o
  refine ⟨B, hBo, ⟨⟨⟨ha₀B₁, ha₀B₂⟩, ha₀B₃⟩, ha₀B₅⟩, fun a ha => hΛ (hB₁Λ ha.1.1.1),
    fun a => H₁.comp ((P₁ a).comp ((U a).comp (W a))) +
      H₂.comp ((P₂ a).comp ((U a).comp (W a))), fun n => ?_, fun a ha φ x hr => ?_⟩
  · have hUW := IsScFam.comp hBo ((hU n).mono fun _ h => h.1.2) ((hW n).mono fun _ h => h.2)
    exact (IsScFam.comp hBo (isScFam_const n B H₁)
      (IsScFam.comp hBo ((hP₁ n).mono fun _ h => h.1.1.1) hUW)).add
      (IsScFam.comp hBo (isScFam_const n B H₂)
        (IsScFam.comp hBo ((hP₂ n).mono fun _ h => h.1.1.2) hUW))
  · have haΛ : a ∈ Λ := hB₁Λ ha.1.1.1
    have r0 := hrU a ha.1.2 _ _ (hrW a ha.2 φ x hr)
    have r₁ := hH₁ _ _ (hrP₁ a ha.1.1.1 _ _ r0)
    have r₂ := hH₂ _ _ (hrP₂ a ha.1.1.2 _ _ r0)
    have e₁ := p1bu1_spl_inl (ψ := ψ) (hR a haΛ).1 (hR a haΛ).2 (zwPull (p1nseThi s a) φ)
    have e₂ := p1bu1_spl_inr (ψ := ψ) (hΛ haΛ) (hR a haΛ).1 (hR a haΛ).2
      (zwPull (p1nseThi s a) φ)
    rw [p1bu1Spl_eq_ext, ← e₁, ← e₂]
    exact r₁.add r₂

end Fam

end GWMemoir
