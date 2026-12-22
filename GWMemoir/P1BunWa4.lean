import GWMemoir.P1BunT54
import GWMemoir.P1BunX9

/-!
# The gluing of forms at the second node as a map between the fibres of two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (p. 66: the level norms do not depend on the choices) and Lemma 3.17 (pp. 72–74).
Over `a₂ ≠ 0` the forms on the chain `A ∪ B ∪ C` are carried by the gluing at `B ∼ C`
(`GWMemoir.p1bvcDn`) to forms on the two spheres of a tree chart at `D₁₂₃`, and back by the
splitting (`GWMemoir.p1bvcUp`).

* **`p1bwt_exists_transfer`**: the change of atlas for anti-linear forms on two spheres with the
  standard necks, as an sc-operator;
* `p1bwt_exists_ext2`, `p1bwt_exists_out2`: the extension of a form from `S²` to the second sphere,
  and the restriction to it, away from the node;
* `p1bwtDn2`, `p1bwt_dec`: the decomposition `ν = U (φ Γ ν) + ((1 - χ²) T retr ι (1 - χ) ν₁, 0)`;
* `p1bwt_dn_split`, `p1bwt_up_split`: the gluing and the splitting at `B ∼ C` through one-node
  operators.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The change of atlas on two spheres -/

section Transfer

/-- The representative on a disc depends on the values on the closed disc only. -/
lemma p1bwt_sD_congr {z : S2} {ε : ℝ} (d : Fin 2) (k : NN) {ζ ζ' : Form E2 sphere3}
    (h : ∀ p ∈ closedDisc, ζ (p1nsDp z ε p) = ζ' (p1nsDp z ε p)) (p : ℝ × ℝ) :
    p1bvsD z ε d k ζ p = p1bvsD z ε d k ζ' p := by
  by_cases hp : p ∈ closedDisc
  · rw [p1bvsD, p1bvsD, h p hp]
  · have h0 : discCut p = 0 := by
      by_contra h
      have := discD_of_discCut_ne h
      simp only [discD, closedDisc, mem_ofPred_eq] at this hp
      linarith
    rw [p1bvsD, p1bvsD, h0, zero_mul, zero_mul]

variable {A A' : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hA' : IsStdNeck A') (hG' : GlueCharts A') (hs : ∀ j, A.s0 j = 1)
  (hs' : ∀ j, A'.s0 j = 1) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA hA' hs hs' in
/-- The necks of two atlases with the standard neck charts give the same representatives. -/
lemma p1bwt_neck_id (j : Fin A'.nn) : P1BvNeck A A' (fun ν => ν) j := by
  rcases A'.node_cases j with hj | hj
  · obtain ⟨t, ht⟩ := A.exists_node_inl
    refine Or.inr ⟨t, fun ξ k p => ?_⟩
    rw [p1bv_neckS_inl A' hA' hj, p1bv_neckS_inl A hA ht, hs, hs']
  · obtain ⟨t, ht⟩ := A.exists_node_inr
    refine Or.inr ⟨t, fun ξ k p => ?_⟩
    rw [p1bv_neckS_inr A' hA' hj, p1bv_neckS_inr A hA ht, hs, hs']

/-- The cut-off `1 - cut` vanishes near `e₂`. -/
lemma p1bwt_cut_near {lo hi : ℝ} (h : lo < hi) (h1 : hi < 1) :
    ∀ᶠ y in 𝓝 (pt 2 : S2), p1nsCutS' lo hi y = 0 := by
  have : ∀ᶠ y in 𝓝 (pt 2 : S2), hi < p1nsHt y :=
    (isOpen_lt continuous_const contMDiff_p1nsHt.continuous).mem_nhds (by
      change hi < p1nsHt (pt 2); rw [p1nsHt_pt2]; exact h1)
  filter_upwards [this] with y hy
  change 1 - p1nsCut lo hi y = 0
  rw [p1nsCut_eq_one h hy.le, sub_self]

lemma p1bwt_cut_low {lo hi : ℝ} (h : lo < hi) {y : S2} (hy : p1nsHt y ≤ lo) :
    p1nsCutS' lo hi y = 1 := by
  change 1 - p1nsCut lo hi y = 1
  rw [p1nsCut_eq_zero h hy, sub_zero]

variable (As : SectionAtlas (E := E2) sphere3 ncMU) in
include As hA hG hA' hG' hs hs' in
/-- **The change of atlas for anti-linear forms on two spheres**, with the necks at the node kept,
as an sc-operator between the fibre blocks. -/
theorem p1bwt_exists_transfer :
    ∃ T : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono),
      ∀ (ν : Form E2 twoSpheres) (x : (fibreBlocks A δ h0 hmono) 0),
        IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν → IsFormRep (A := A) ν x →
          IsFormRep (A := A') ν (T 0 x) := by
  obtain ⟨S, -, hS⟩ := p1bx9_exists_S A' hG' 0
  have h1 := p1nnHs_lt_one S
  have hlh : p1nnHs S < (1 + p1nnHs S) / 2 := by linarith
  set φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' (p1nnHs S) ((1 + p1nnHs S) / 2) with hφ
  have hφ0 : ∀ᶠ y in 𝓝 (pt 2 : S2), φ y = 0 := p1bwt_cut_near hlh (by linarith)
  have hφ1 : ∀ y : S2, p1nsHt y < p1nnHs S → φ y = 1 := fun y hy => p1bwt_cut_low hlh hy.le
  obtain ⟨O₁, hO₁⟩ := zx_transOut_side (p1nsCst E2 As) δ h0 hmono A δ h0 hmono p1bvJ0 hA hG true φ hφ0
  obtain ⟨O₂, hO₂⟩ := zx_transOut_side (p1nsCst E2 As) δ h0 hmono A δ h0 hmono p1bvJ0 hA hG false φ
    hφ0
  obtain ⟨I₁, hI₁⟩ := p1bu1_transIn_side (p1nsCst E2 As) δ h0 hmono A' δ h0 hmono hA' true φ hφ0
  obtain ⟨I₂, hI₂⟩ := p1bu1_transIn_side (p1nsCst E2 As) δ h0 hmono A' δ h0 hmono hA' false φ hφ0
  let P : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono) :=
    I₁.comp O₁ + I₂.comp O₂
  have hP : ∀ (ν : Form E2 twoSpheres) (x : (fibreBlocks A δ h0 hmono) 0),
      IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν → IsFormRep (A := A) ν x →
        IsFormRep (A := A') (p1bu1Ext true (zwMul φ (zwMul φ (zwSide (t4kkι true) ν))) +
          p1bu1Ext false (zwMul φ (zwMul φ (zwSide (t4kkι false) ν)))) (P 0 x) :=
    fun ν x ha hr => (hI₁ _ _ (hO₁ ν x ha hr)).add (hI₂ _ _ (hO₂ ν x ha hr))
  choose S₁ hS₁ hSr using fun j => p1bv_tr_neck (A := A) (A' := A') δ h0 hmono
    (p1bwt_neck_id hA hA' hs hs' j)
  let T' : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A' δ h0 hmono) n := fun n =>
    ((ContinuousLinearMap.fst ℝ _ _).comp (P n)).prod
      (ContinuousLinearMap.pi fun o : Fin A'.nn × Fin (Module.finrank ℝ E2) => S₁ o.1 n o.2)
  have hop : IsScOperator (T' 0) := fun n => ⟨T' n, fun v => by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (val_fibre_toBase n _ o).trans ?_
      have h : (P n v).1 = ((T' n v).1) := rfl
      have h2 : (fibreBlocks A' δ h0 hmono).toBase n (P n v) =
          P 0 ((fibreBlocks A δ h0 hmono).toBase n v) := P.toBase_comm n v
      have h3 := val_fibre_toBase n (P n v) o
      rw [h2] at h3
      exact h3.symm
    · refine (p1bv_neck_toBase δ h0 hmono n _ jk).trans ?_
      exact hS₁ jk.1 n jk.2 v⟩
  obtain ⟨G, hG0⟩ : ∃ G : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono),
      ∀ v, G 0 v = T' 0 v :=
    ⟨hop.toScOperator, fun v => by rw [IsScOperator.toScOperator_zero]⟩
  refine ⟨G, fun ν x ha hr => ⟨fun i d k => ?_, fun j k => ?_⟩⟩
  · rw [hG0 x]
    have h := (hP ν x ha hr).1 i d k
    have e : ∀ p, formDiscRep A' i d k (p1bu1Ext true (zwMul φ (zwMul φ (zwSide (t4kkι true) ν))) +
        p1bu1Ext false (zwMul φ (zwMul φ (zwSide (t4kkι false) ν)))) p =
        formDiscRep A' i d k ν p := fun p => by
      rcases hc : A'.center i with z | z
      · rw [p1bv_discRep_inl A' hc, p1bv_discRep_inl A' hc]
        refine p1bwt_sD_congr d k (fun p hp => ?_) p
        have h1 := hφ1 _ ((hS i p hp).1 z hc)
        change (φ _ • φ _ • ν (Sum.inl _) : E2 →L[ℝ] E2) + 0 = ν (Sum.inl _)
        rw [h1, one_smul, one_smul, add_zero]
      · rw [p1bv_discRep_inr A' hc, p1bv_discRep_inr A' hc]
        refine p1bwt_sD_congr d k (fun p hp => ?_) p
        have h1 := hφ1 _ ((hS i p hp).2 z hc)
        change (0 : E2 →L[ℝ] E2) + φ _ • φ _ • ν (Sum.inr _) = ν (Sum.inr _)
        rw [h1, one_smul, one_smul, zero_add]
    exact h.trans (Eventually.of_forall e)
  · rw [hG0 x]; exact hSr j ν x hr k

end Transfer

/-! ## 2. The second sphere away from the node -/

section Side

variable (As : SectionAtlas (E := E2) sphere3 ncMU)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "F2" => fibreBlocks (p1nsCst E2 As) δ h0 hmono

/-- The cut-off of the height `≤ 1/2`, `1` for heights `≤ 0`. -/
def p1bwtKap : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' 0 (1 / 2)

lemma p1bwtKap_low {y : S2} (h : p1nsHt y ≤ 0) : p1bwtKap y = 1 :=
  p1bwt_cut_low (by norm_num) h

lemma p1bwtKap_high {y : S2} (h : 1 / 2 ≤ p1nsHt y) : p1bwtKap y = 0 := by
  change 1 - p1nsCut _ _ y = 0
  rw [p1nsCut_eq_one (by norm_num) h, sub_self]

lemma p1bwtKap_near : ∀ᶠ y in 𝓝 (pt 2 : S2), p1bwtKap y = 0 :=
  p1bwt_cut_near (by norm_num) (by norm_num)

/-- The half-turn as an sc-operator. -/
theorem p1bwt_exists_rot : ∃ T : ScOperator (F2) (F2), ∀ (ξ : Form E2 sphere3) (x : (F2) 0),
    IsFormRep (A := p1nsCst E2 As) ξ x → IsFormRep (A := p1nsCst E2 As) (p1byRot ξ) (T 0 x) := by
  obtain ⟨B, -, h, F, -, hF⟩ := p1bv_pullFam (ContinuousLinearMap.id ℝ ℂ) (p1nsCst E2 As) δ h0
    hmono isOpen_univ (Nf := fun q => gwIso_R q.2) (N := fun _ => gwIso_R)
    (fun _ _ _ => (gwIso_R.contMDiff.contMDiffAt).comp _ contMDiffAt_snd) (fun _ _ _ => rfl)
    (v₀ := 0) (mem_univ _)
  exact ⟨F 0, fun ξ x hr => hF 0 h ξ x hr⟩

include hA in
/-- `ψ ↦ (0, κ r^* ψ)`. -/
theorem p1bwt_exists_ext2 : ∃ T : ScOperator (F2) (fibreBlocks A δ h0 hmono),
    ∀ (ψ : Form E2 sphere3) (x : (F2) 0), IsFormRep (A := p1nsCst E2 As) ψ x →
      IsFormRep (A := A) (p1byTwo 0 (zwM p1bwtKap (p1byRot ψ))) (T 0 x) := by
  obtain ⟨R, hR⟩ := p1bwt_exists_rot As δ h0 hmono
  obtain ⟨I, hI⟩ := p1bu1_transIn_side (p1nsCst E2 As) δ h0 hmono A δ h0 hmono hA false
    p1bwtKap p1bwtKap_near
  refine ⟨I.comp R, fun ψ x hr => ?_⟩
  have h := hI _ _ (hR ψ x hr)
  have e : p1bu1Ext false (zwMul p1bwtKap (p1byRot ψ)) =
      p1byTwo 0 (zwM p1bwtKap (p1byRot ψ)) := by
    funext x; rcases x with z | w <;> rfl
  rw [e] at h
  exact h

include hA in
/-- `μ ↦ r^*(κ μ₂)`, for anti-linear `μ`. -/
theorem p1bwt_exists_out2 (hG : GlueCharts A) : ∃ T : ScOperator (fibreBlocks A δ h0 hmono) (F2),
    ∀ (μ : Form E2 twoSpheres) (x : (fibreBlocks A δ h0 hmono) 0),
      IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) μ → IsFormRep (A := A) μ x →
        IsFormRep (A := p1nsCst E2 As) (p1byRot (zwM p1bwtKap (p1byR μ))) (T 0 x) := by
  obtain ⟨R, hR⟩ := p1bwt_exists_rot As δ h0 hmono
  obtain ⟨O, hO⟩ := zx_transOut_side (p1nsCst E2 As) δ h0 hmono A δ h0 hmono p1bvJ0 hA hG false
    p1bwtKap p1bwtKap_near
  exact ⟨R.comp O, fun μ x ha hr => hR _ _ (hO μ x ha hr)⟩

end Side

/-! ## 3. The gluing and the splitting at the second node -/

section Split

variable {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ)

include ha₂

/-- **The gluing at `B ∼ C`** as the part of `B` near `A ∼ B` and a one-node gluing. -/
theorem p1bwt_dn_split (G : Form E2 chain3.X) :
    p1byTwo (p1byCmp 0 G) (p1byRot (p1bu1Glu a₂ (p1byPull1 G))) =
      p1bvR1 G + p1byTwo 0 (zwM p1bwtKap (p1byRot (p1bu1Glu a₂ (p1bvR2 G)))) := by
  funext x
  rcases x with z | w
  · exact (add_zero (p1byCmp 0 G z)).symm
  · change p1byRot (p1bu1Glu a₂ (p1byPull1 G)) w = zwM p1csTh1 (p1byCmp 1 G) w +
      p1bwtKap w • p1byRot (p1bu1Glu a₂ (p1bvR2 G)) w
    rw [p1bv_glu2 ha₂]
    change _ + p1byRot (p1bu1Glu a₂ (p1bvR2 G)) w = _
    by_cases h : p1nsHt w ≤ 0
    · rw [p1bwtKap_low h, one_smul]
    · have h1 : p1bu1Glu a₂ (p1bvR2 G) (gwIso_R w) = 0 := by
        have hR : p1nsHt (gwIso_R w) = -p1nsHt w := p1bv_ht_R w
        rw [p1bv_glu_apply, p1bv_b_far' ha₂ (by rw [hR]; linarith), sub_self, zero_smul, add_zero,
          one_smul]
        change p1byRot (zwM p1bvKap (p1byCmp 1 G)) (gwIso_R w) = 0
        rw [p1bv_rot_mul]
        change p1bvKap (gwIso_R (gwIso_R w)) • _ = _
        rw [p1bvKap_of_ge (by rw [p1bv_ht_R, hR]; linarith), zero_smul]
      have h2 : p1byRot (p1bu1Glu a₂ (p1bvR2 G)) w = 0 := by
        change (p1bu1Glu a₂ (p1bvR2 G) (gwIso_R w)).comp _ = 0
        rw [h1]; exact ContinuousLinearMap.zero_comp _
      rw [h2, smul_zero]

/-- The splitting at `B ∼ C` sees the form on `B` near the node only through `κ`. -/
lemma p1bwt_up_cut (μ : Form E2 twoSpheres) (F : ℝ → ℝ) (hF : F 1 = 0) :
    zwM (fun z => F (zyB a₂ z)) (p1byRot (zwM p1bwtKap (p1byR μ))) =
      zwM (fun z => F (zyB a₂ z)) (p1byRot (p1byR μ)) := by
  refine funext fun z : S2 => ?_
  change F (zyB a₂ z) • p1byRot (zwM p1bwtKap (p1byR μ)) z = F (zyB a₂ z) • p1byRot (p1byR μ) z
  by_cases h : p1nsHt z ≤ 9 / 10
  · rw [p1bv_b_far' ha₂ h, hF, zero_smul, zero_smul]
  · congr 1
    rw [p1bv_rot_mul]
    change p1bwtKap (gwIso_R z) • p1byRot (p1byR μ) z = _
    rw [p1bwtKap_low (by rw [p1bv_ht_R]; linarith), one_smul]

/-- **The splitting at `B ∼ C`** as the part of the second sphere near `A ∼ B` and a one-node
splitting. -/
theorem p1bwt_up_split (μ : Form E2 twoSpheres) : p1bvcUp a₂ μ =
    p1bvS1 μ + p1bvS2 (p1bu1Cut a₂ (p1byRot (zwM p1bwtKap (p1byR μ)))) := by
  refine p1by_ext3 ?_ ?_ ?_
  · exact funext fun z : S2 => (add_zero (p1byL μ z)).symm
  · refine funext fun w : S2 => ?_
    change p1byRot (p1byL (p1bu1Cut a₂ (p1byRot (p1byR μ)))) w = p1csTh1 w • p1byR μ w +
      p1bvKap w • p1byRot (p1byL (p1bu1Cut a₂ (p1byRot (zwM p1bwtKap (p1byR μ))))) w
    have e : ∀ ζ : Form E2 sphere3, p1byRot (p1byL (p1bu1Cut a₂ (p1byRot ζ))) w =
        Neck.F3 (zyB a₂ (gwIso_R w)) • ζ w := fun ζ => by
      have h1 : p1byL (p1bu1Cut a₂ (p1byRot ζ)) =
          zwM (fun z => Neck.F3 (zyB a₂ z)) (p1byRot ζ) :=
        funext fun z => p1bu1Cut_inl a₂ (p1byRot ζ) z
      rw [h1, p1bv_rot_mul, p1byRot_rot]; rfl
    rw [e, e]
    change _ = _ + p1bvKap w • Neck.F3 (zyB a₂ (gwIso_R w)) • p1bwtKap w • p1byR μ w
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have hR : p1nsHt (gwIso_R w) = -p1nsHt w := p1bv_ht_R w
    by_cases h : -1 / 2 ≤ p1nsHt w
    · rw [p1bvKap_of_ge h, p1csTh1_one h, p1bv_b_far' ha₂ (by rw [hR]; linarith)]
      norm_num [Neck.F3]
    · rw [p1bwtKap_low (by linarith), mul_one]
      by_cases h' : p1nsHt w ≤ -9 / 10
      · rw [p1bvKap_of_le h', p1csTh1_zero h', zero_add, one_mul]
      · rw [p1bv_b_far' ha₂ (by rw [hR]; linarith), p1bvKap]
        have : Neck.F3 1 = 1 := by norm_num [Neck.F3]
        rw [this]; ring
  · refine funext fun w : S2 => ?_
    change p1bu1Cut a₂ (p1byRot (p1byR μ)) (Sum.inr w) = (0 : E2 →L[ℝ] E2) +
      p1bu1Cut a₂ (p1byRot (zwM p1bwtKap (p1byR μ))) (Sum.inr w)
    rw [zero_add, p1bu1Cut_inr, p1bu1Cut_inr, p1bwt_up_cut ha₂ μ Neck.F4 Neck.F4_one]

end Split

/-! ## 4. The decomposition of a form near and away from the node -/

section Dec

/-- `χ + χ² - χ³`. -/
def p1bwtPh {X : Type} (χ : X → ℝ) : X → ℝ := fun x => χ x + χ x ^ 2 - χ x ^ 3

lemma p1bwtPh_zero {X : Type} {χ : X → ℝ} {x : X} (h : χ x = 0) : p1bwtPh χ x = 0 := by
  rw [p1bwtPh, h]; norm_num

lemma p1bwtPh_one {X : Type} {χ : X → ℝ} {x : X} (h : χ x = 1) : p1bwtPh χ x = 1 := by
  rw [p1bwtPh, h]; norm_num

/-- The cut-off `χ + χ² - χ³` is adapted to the same necks as `χ`. -/
theorem p1bwtPh_for {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {χ : T.X.S → ℝ}
    {S : Fin C.A.nn → Prop} [DecidablePred S] (h : NTCutFor C χ S) : NTCutFor C (p1bwtPh χ) S := by
  have key : ∀ {x : T.X.S} {P : Prop} [Decidable P], χ x = (if P then 1 else 0) →
      p1bwtPh χ x = if P then 1 else 0 := fun {x P _} hx => by
    by_cases hP : P
    · rw [if_pos hP] at hx ⊢; exact p1bwtPh_one hx
    · rw [if_neg hP] at hx ⊢; exact p1bwtPh_zero hx
  refine ⟨?_, fun x hx => h.supp x ?_, fun j => key (h.node j), fun j p hp => key (h.neck j p hp),
    fun x y hxy => ?_⟩
  · have hp : ContDiff ℝ ∞ fun t : ℝ => t + t ^ 2 - t ^ 3 := by fun_prop
    exact hp.contMDiff.comp h.smooth
  · refine closure_mono (fun y hy => ?_) hx
    exact fun h0 => hy (p1bwtPh_zero h0)
  · rw [p1bwtPh, p1bwtPh, h.matching x y hxy]

/-- `φ Γ ν` on two spheres, a form along a constant map. -/
def p1bwtDn2 (ν : Form E2 twoSpheres) : Form E2 twoSpheres :=
  (ntDownF ntCentre2 (p1bwtPh (p1bvCut (21 / 25) (43 / 50))) ν : Form E2 sphTree2.X)

/-- `φ Γ F` on the chain, a form along a constant map. -/
def p1bwtDn3 (F : Form E2 chain3.X) : Form E2 chain3.X :=
  ntDownF ntCentre3 (p1bwtPh (p1bvcCut (21 / 25) (43 / 50))) F

lemma p1bwtDn2_inl (ν : Form E2 twoSpheres) (z : S2) : p1bwtDn2 ν (Sum.inl z) =
    p1bwtPh p1bu1Chi z •
      (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (ν (Sum.inl z)) := by
  change p1bwtPh p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) (ntCentre2.fold (Sum.inl z)) (pt 2 : S2)
    (ntCentre2.fold (Sum.inl z))).comp (ν (Sum.inl z)) = _
  rw [ntg4_fold_inl]

lemma p1bwtDn2_inr (ν : Form E2 twoSpheres) (w : S2) : p1bwtDn2 ν (Sum.inr w) = ν (Sum.inr w) := by
  change p1bwtPh (p1bvCut (21 / 25) (43 / 50)) (Sum.inr w) • (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre2.fold (Sum.inr w)) (pt 2 : S2) (ntCentre2.fold (Sum.inr w))).comp
      (ν (Sum.inr w)) = _
  have h1 : p1bwtPh (p1bvCut (21 / 25) (43 / 50)) (Sum.inr w : S2 ⊕ S2) = 1 := p1bwtPh_one rfl
  rw [ntg4_fold_inr]
  refine (congrArg (· • _) h1).trans ((one_smul ℝ _).trans ?_)
  exact ContinuousLinearMap.ext fun v => tangentCoordChange_self (I := 𝓘(ℝ, E2))
    (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)

lemma p1bwtDn3_0 (F : Form E2 chain3.X) (z : S2) : p1byCmp 0 (p1bwtDn3 F) z =
    p1bwtPh p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (p1byCmp 0 F z) := by
  change p1bwtPh p1bu1Chi z • (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre3.fold (NTSph.comp chain3.k 0 z)) (pt 2 : S2)
      (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp (p1byCmp 0 F z) = _
  rw [p1cs_fold_A]

lemma p1bwtDn3_gh {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (F : Form E2 chain3.X) :
    p1byCmp v (p1bwtDn3 F) = p1byCmp v F := by
  refine funext fun z : S2 => ?_
  change p1bwtPh (p1bvcCut _ _) (NTSph.comp chain3.k v z) • (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre3.fold (NTSph.comp chain3.k v z)) (pt 2 : S2)
      (ntCentre3.fold (NTSph.comp chain3.k v z))).comp (p1byCmp v F z) = _
  rw [p1bwtPh_one (p1bvcCut_comp hv _), p1cec_fold_ghost hv, one_smul]
  exact ContinuousLinearMap.ext fun w => tangentCoordChange_self (I := 𝓘(ℝ, E2))
    (x := (pt 2 : S2)) (z := (pt 2 : S2)) (mem_extChartAt_source _)

/-- **`φ Γ (Dn F)` is the gluing at the second node of `φ Γ F`.** -/
theorem p1bwt_Dn2_dn (a₂ : ℂ) (F : Form E2 chain3.X) : p1bwtDn2 (p1bvcDn a₂ F) =
    p1byTwo (p1byCmp 0 (p1bwtDn3 F)) (p1byRot (p1bu1Glu a₂ (p1byPull1 (p1bwtDn3 F)))) := by
  funext x
  rcases x with z | w
  · exact (p1bwtDn2_inl _ z).trans (p1bwtDn3_0 F z).symm
  · refine (p1bwtDn2_inr _ w).trans ?_
    change p1byRot (p1bu1Glu a₂ (p1byPull1 F)) w =
      p1byRot (p1bu1Glu a₂ (p1byPull1 (p1bwtDn3 F))) w
    rw [p1byPull1, p1byPull1, p1bwtDn3_gh (v := 1) (by decide), p1bwtDn3_gh (v := 2) (by decide)]

/-- **The decomposition** `ν = U (φ Γ ν) + ((1 - χ²) T retr ι (1 - χ) ν₁, 0)`. -/
theorem p1bwt_dec (ν : Form E2 twoSpheres) : p1bvUf (p1bwtDn2 ν) + p1bvEf (p1bvIf ν) = ν := by
  funext x
  rcases x with z | w
  · refine ContinuousLinearMap.ext fun v => ?_
    have hI : p1bvEf (p1bvIf ν) (Sum.inl z) v =
        (1 - p1bu1Chi z ^ 2) • retrD z (incD z ((1 - p1bu1Chi z) • ν (Sum.inl z) v)) := rfl
    have hU : p1bvUf (p1bwtDn2 ν) (Sum.inl z) v = p1bu1Chi3 z •
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z (p1bwtDn2 ν (Sum.inl z) v) := rfl
    change p1bvUf (p1bwtDn2 ν) (Sum.inl z) v + p1bvEf (p1bvIf ν) (Sum.inl z) v = _
    rw [hI, hU, retrD_incD, p1bwtDn2_inl, smul_smul]
    change p1bu1Chi3 z • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z (p1bwtPh p1bu1Chi z •
      tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z (ν (Sum.inl z) v)) + _ = _
    by_cases h : p1bu1Chi z = 0
    · rw [p1bwtPh_zero h, zero_smul, map_zero, smul_zero, zero_add, h]
      norm_num
    · have hz : 21 / 25 < p1nsHt z := by
        by_contra hc
        exact h (p1nsCut_eq_zero (by norm_num) (not_lt.1 hc))
      have h3 : p1bu1Chi3 z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
      have hs : z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := p1ns_mem_source_pt2 (by linarith)
      rw [h3, one_smul, map_smul, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hs⟩,
        mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _), ← add_smul]
      have : p1bwtPh p1bu1Chi z + (1 - p1bu1Chi z ^ 2) * (1 - p1bu1Chi z) = 1 := by
        rw [p1bwtPh]; ring
      rw [this, one_smul]
  · change p1bwtDn2 ν (Sum.inr w) + (0 : E2 →L[ℝ] E2) = _
    rw [add_zero]; exact p1bwtDn2_inr ν w

/-- `φ Γ ν` is anti-linear. -/
lemma p1bwtDn2_anti {ν : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X)) :
    IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) (p1bwtDn2 ν) := by
  rw [← p1bv_cst_anti]
  exact ntDownF_anti (p1bwtPh_for p1mob8CN (p1bvCut4_for p1mob8CN)).supp h

/-- `φ Γ F` is anti-linear. -/
lemma p1bwtDn3_anti (C : NTChart chain3 ntCentre3) {F : Form E2 chain3.X}
    (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd chain3.X (fun _ => (pt 2 : S2)) (p1bwtDn3 F) :=
  ntDownF_anti (p1bwtPh_for C (p1bvcCut_for C (by norm_num) (by norm_num) (by norm_num))).supp h

/-- `T retr ι (1 - χ) ν₁` is anti-linear. -/
lemma p1bwtIf_anti {ν : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (ν : Form E2 sphTree2.X)) :
    IsAntiOff jStd sphere3 ncMU (p1bvMl retrD (p1bvIf ν)) := by
  intro z _
  change S2 at z
  have e : p1bvMl retrD (p1bvIf ν) z = (1 - p1bu1Chi z) • p1byL ν z :=
    ContinuousLinearMap.ext fun v => retrD_incD z _
  rw [e]
  by_cases hz : z = pt 2
  · have : p1bu1Chi z = 1 := p1nsCut_eq_one (by norm_num) (by rw [hz, p1nsHt_pt2]; norm_num)
    rw [this, sub_self, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ ((p1bvc_anti2.1 h).1 z hz)

end Dec

end GWMemoir
