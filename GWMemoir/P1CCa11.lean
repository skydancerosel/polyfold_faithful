import GWMemoir.P1CCa10
import GWMemoir.P1MXa9

/-!
# The corner charts near two nodes: the three spheres of the chain away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56) and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

Sc-operators between the blocks of a corner chart and those of a constant atlas of `S²` with
values in `ℝ²`, and the composition with a family of Möbius maps and with a smooth `G : ℝ² → ℝ²`.

* `p1ccHi`: the cut-off `1 − cut(lo, hi)` of the height;
* **`p1cc_exists_rot`**: `ξ ↦ ξ ∘ R` on `S²`; `p1cc_exists_mul`: the multiplication by a smooth
  function which vanishes near `e₂`;
* **`p1cc_exists_inB`**, **`p1cc_exists_inC`**: the section of the chain on `B`, on `C`, as a
  section on `S²`, with cut-offs near the nodes;
* **`p1cc_exists_outB`**, **`p1cc_exists_outC`**: from `S²` to `B`, to `C`;
* **`p1cc_moved`**: `ξ ↦ G ∘ ξ ∘ M_{c(κ)}` along `s ↦ (κ(s), σ(s))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. Cut-offs -/

/-- **The cut-off `1 − cut(lo, hi)`** of the height. -/
def p1ccHi (lo hi : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - p1nsCut lo hi y, contMDiff_const.sub (contMDiff_p1nsCut lo hi)⟩

lemma p1ccHi_apply (lo hi : ℝ) (y : S2) : p1ccHi lo hi y = 1 - p1nsCut lo hi y := rfl

lemma p1ccHi_one {lo hi : ℝ} (h : lo < hi) {y : S2} (hy : p1nsHt y ≤ lo) : p1ccHi lo hi y = 1 := by
  rw [p1ccHi_apply, p1nsCut_eq_zero h hy, sub_zero]

lemma p1ccHi_zero {lo hi : ℝ} (h : lo < hi) {y : S2} (hy : hi ≤ p1nsHt y) :
    p1ccHi lo hi y = 0 := by
  rw [p1ccHi_apply, p1nsCut_eq_one h hy, sub_self]

lemma p1ccHi_near {lo hi : ℝ} (h : lo < hi) (h1 : hi < 1) :
    ∀ᶠ y in 𝓝 (pt 2), p1ccHi lo hi y = 0 := by
  filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
    (lt_mem_nhds (by rw [p1nsHt_pt2]; exact h1 : hi < p1nsHt (pt 2)))] with y hy
  exact p1ccHi_zero h (le_of_lt hy)

lemma p1ccHi_ht {lo hi : ℝ} (h : lo < hi) {y : S2} (hy : p1ccHi lo hi y ≠ 0) : p1nsHt y ≤ hi :=
  le_of_not_ge fun h' => hy (p1ccHi_zero h h')

/-- `χ̃` as a smooth function. -/
def p1ccChi : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := ⟨p1nsChit, contMDiff_p1nsCut _ _⟩

/-- `1 − χ̃ ∘ R` as a smooth function. -/
def p1ccChi' : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => 1 - p1nsChit (gwIso_R y),
    contMDiff_const.sub ((contMDiff_p1nsCut _ _).comp gwIso_R.contMDiff)⟩

/-! ## 2. Operators on the sphere -/

section Sph

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The composition with `R : χ ↦ 1/χ`** on the blocks of a constant atlas of `S²`. -/
theorem p1cc_exists_rot :
    ∃ F : ScOperator (blocks (p1nsCst E2 As) δ h0 hmono) (blocks (p1nsCst E2 As) δ h0 hmono),
      ∀ (ξ : S2 → E2) (v : (blocks (p1nsCst E2 As) δ h0 hmono) 0),
        IsRep (A := p1nsCst E2 As) ξ v →
        IsRep (A := p1nsCst E2 As) (fun y => ξ (gwIso_R y)) (F 0 v) := by
  obtain ⟨B, -, hB, -, F, -, hF⟩ := p1nf4_exists_blockFam (Pa := ℝ) (X := sphere3) rfl
    sphere3_chartsOnto (u := fun _ => (0 : E2)) (fun _ => rfl) (Λ := univ) isOpen_univ
    (Nf := fun q : ℝ × S2 => gwIso_R q.2) (N := fun _ => gwIso_R)
    (fun _ _ _ => (gwIso_R.contMDiff.comp contMDiff_snd).contMDiffAt) (fun _ _ _ => rfl)
    (p1nsCst E2 As) δ h0 hmono (mem_univ (0 : ℝ))
  exact ⟨F 0, fun ξ v hv => hF 0 hB ξ v hv⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A)

include hA hG in
/-- **The multiplication by `φ`**, `φ` smooth and `0` near `e₂`. -/
theorem p1cc_exists_mul (φ φ' : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0)
    (hφ' : ∀ᶠ y in 𝓝 (pt 2), φ' y = 0) (hφφ : ∀ y, φ y ≠ 0 → φ' y = 1) :
    ∃ F : ScOperator (blocks (p1nsCst E2 As) δ h0 hmono) (blocks (p1nsCst E2 As) δ h0 hmono),
      ∀ (ξ : S2 → E2) (v : (blocks (p1nsCst E2 As) δ h0 hmono) 0),
        IsRep (A := p1nsCst E2 As) ξ v →
        IsRep (A := p1nsCst E2 As) (fun y => φ y • ξ y) (F 0 v) := by
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) false φ hφ
  obtain ⟨T', hT'⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) false φ' hφ'
  refine ⟨T'.comp T, fun ξ v hv => ?_⟩
  refine p1ns_isRep_congr ?_ (hT' _ _ (hT ξ v hv))
  funext (y : S2)
  rw [t4kkExt_same, t4kkExt_same, hφ.self_of_nhds, zero_smul, smul_zero, add_zero]
  by_cases h : φ y = 0
  · rw [h, zero_smul, smul_zero]
  · rw [hφφ y h, one_smul]

end Sph

/-! ## 3. From the chain to the sphere and back -/

section Ch

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)

/-- **The section on `C`**, with a cut-off near the node. -/
theorem p1cc_exists_inC {lo hi : ℝ} (h : lo < hi) (h1 : hi < 1) :
    ∃ X : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono),
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → ∃ ξ : S2 → E2, IsRep (A := p1nsCst E2 As) ξ (X 0 v) ∧
          ∀ y, p1nsHt y ≤ lo → ξ y = η (NTSph.comp chain3.k 2 y) := by
  obtain ⟨T, hT⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA2E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA2_isStdNeck C)) (p1nsCst_glueCharts (p1csA2_glueCharts C))
    false (p1ccHi lo hi) (p1ccHi_near h h1)
  refine ⟨T.comp (p1csOp2 C), fun η v hv => ⟨_, hT _ _ (p1csOp2_isRep hv), fun y hy => ?_⟩⟩
  rw [p1ccHi_one h hy, one_smul, sub_self, zero_smul, add_zero]
  rfl

/-- **The section on `B`**, with cut-offs near both nodes. -/
theorem p1cc_exists_inB {lo hi : ℝ} (h : lo < hi) (h1 : hi < 1) :
    ∃ X : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono) (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono),
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → ∃ ξ : S2 → E2, IsRep (A := p1nsCst E2 As) ξ (X 0 v) ∧
          ∀ y, p1nsHt y ≤ lo → -lo ≤ p1nsHt y → ξ y = η (NTSph.comp chain3.k 1 y) := by
  obtain ⟨hi', h2, h3⟩ := exists_between h1
  have g1 := p1nsCst_isStdNeck (E' := E2) (p1csA1_isStdNeck C)
  have g2 := p1nsCst_isStdNeck (E' := E2) (p1csA2_isStdNeck C)
  obtain ⟨T1, hT1⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono g1 (p1nsCst_glueCharts (p1csA1_glueCharts C)) false (p1ccHi hi hi') (p1ccHi_near h2 h3)
  obtain ⟨T2, hT2⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA2E C) C.δ C.h0
    C.hmono g2 (p1nsCst_glueCharts (p1csA2_glueCharts C)) true (p1ccHi hi hi') (p1ccHi_near h2 h3)
  have hz : ∀ f : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, ∀ᶠ y in 𝓝 (pt 2), (p1ccHi lo hi * f) y = 0 := by
    intro f
    filter_upwards [p1ccHi_near h h1] with y hy
    change p1ccHi lo hi y * f y = 0
    rw [hy, zero_mul]
  have hz' : ∀ f : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, ∀ y, (p1ccHi lo hi * f) y ≠ 0 →
      p1ccHi hi hi' y = 1 := fun f y hy =>
    p1ccHi_one h2 (p1ccHi_ht h fun e => hy (by
      change p1ccHi lo hi y * f y = 0
      rw [e, zero_mul]))
  obtain ⟨M1, hM1⟩ := p1cc_exists_mul As C.δ C.h0 C.hmono (p1csA1_isStdNeck C)
    (p1csA1_glueCharts C) (p1ccHi lo hi * p1ccChi) (p1ccHi hi hi') (hz _) (p1ccHi_near h2 h3)
    (hz' _)
  obtain ⟨M2, hM2⟩ := p1cc_exists_mul As C.δ C.h0 C.hmono (p1csA1_isStdNeck C)
    (p1csA1_glueCharts C) (p1ccHi lo hi * p1ccChi') (p1ccHi hi hi') (hz _) (p1ccHi_near h2 h3)
    (hz' _)
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  refine ⟨M1.comp (T1.comp (p1csOp1 C)) + R.comp (M2.comp (T2.comp (p1csOp2 C))),
    fun η v hv => ⟨_, (hM1 _ _ (hT1 _ _ (p1csOp1_isRep hv))).add
      (hR _ _ (hM2 _ _ (hT2 _ _ (p1csOp2_isRep hv)))), fun y hy hy' => ?_⟩⟩
  have hyR : p1nsHt (gwIso_R y) ≤ lo := by rw [p1nsHt_R]; linarith
  change (p1ccHi lo hi y * p1nsChit y) •
      (p1ccHi hi hi' y • (p1csTh1 y • η (NTSph.comp chain3.k 1 y)) +
        (1 - p1ccHi hi hi' y) • _) +
    (p1ccHi lo hi (gwIso_R y) * (1 - p1nsChit (gwIso_R (gwIso_R y)))) •
      (p1ccHi hi hi' (gwIso_R y) • (p1csTh1 (gwIso_R y) •
        η (NTSph.comp chain3.k 1 (gwIso_R (gwIso_R y)))) + (1 - p1ccHi hi hi' (gwIso_R y)) • _) = _
  rw [p1ccHi_one h hy, p1ccHi_one h hyR, p1ccHi_one h2 (hy.trans h.le),
    p1ccHi_one h2 (hyR.trans h.le), gwIso_R_R]
  simp only [one_mul, one_smul, sub_self, zero_smul, add_zero]
  have e1 : p1nsChit y • p1csTh1 y • η (NTSph.comp chain3.k 1 y) =
      p1nsChit y • η (NTSph.comp chain3.k 1 y) := by
    by_cases h5 : p1nsHt y ≤ -1 / 2
    · rw [p1nsChit_zero h5, zero_smul, zero_smul]
    · rw [p1csTh1_one (not_le.1 h5).le, one_smul]
  have e2 : (1 - p1nsChit y) • p1csTh1 (gwIso_R y) • η (NTSph.comp chain3.k 1 y) =
      (1 - p1nsChit y) • η (NTSph.comp chain3.k 1 y) := by
    by_cases h5 : 0 ≤ p1nsHt y
    · rw [p1nsChit_one h5, sub_self, zero_smul, zero_smul]
    · rw [p1csTh1_one (by rw [p1nsHt_R]; linarith [not_le.1 h5]), one_smul]
  rw [e1, e2, ← add_smul, add_sub_cancel, one_smul]

variable {C} (hs1 : ∀ j, C.A.s0 j = 1) (χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
  (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0)

include hχ in
/-- **From the sphere to `C`.** -/
theorem p1cc_exists_outC :
    ∃ Y : ScOperator (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) (blocks C.ntAtlas C.δ C.h0 C.hmono),
      ∀ (ξ : S2 → E2) (v : (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) 0),
        IsRep (A := p1nsCst E2 As) ξ v →
        IsRep (A := C.ntAtlas) (p1ciMk 0 0 fun y => χ y • ξ y) (Y 0 v) := by
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1ciA2 C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA2_isStdNeck C)) false χ hχ
  refine ⟨(p1ciTr2 C).comp T, fun ξ v hv => ?_⟩
  refine p1ns_isRep_congr ?_ (p1ciTr2_isRep (hT ξ v hv))
  change p1ciMk 0 (fun y => (1 - p1nsChit y) • (0 : E2)) (fun y => χ y • ξ y) = _
  congr 1
  funext y
  exact smul_zero _

include hs1 hχ in
/-- **From the sphere to `B`**, with the coefficient `χ̃ χ + (1 − χ̃) χ ∘ R`. -/
theorem p1cc_exists_outB :
    ∃ Y : ScOperator (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) (blocks C.ntAtlas C.δ C.h0 C.hmono),
      ∀ (ξ : S2 → E2) (v : (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) 0),
        IsRep (A := p1nsCst E2 As) ξ v →
        IsRep (A := C.ntAtlas) (p1ciMk 0 (fun y => (p1nsChit y * χ y +
          (1 - p1nsChit y) * χ (gwIso_R y)) • ξ y) 0) (Y 0 v) := by
  obtain ⟨T1, hT1⟩ := t4kk_transIn_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) false χ hχ
  obtain ⟨T2, hT2⟩ := t4kk_transIn_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1ciA2 C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA2_isStdNeck C)) true χ hχ
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  have hθ : ∀ y : S2, p1nsHt y ≤ -1 / 2 → p1ccTh y = 0 := fun _ h => p1ccTh_zero (by linarith)
  refine ⟨(p1ciTr1 C).comp ((p1nseMt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
    (contMDiff_p1nsCut _ _) hθ).comp T1) + (p1ciTr2 C).comp (T2.comp R), fun ξ v hv => ?_⟩
  have a := p1ciTr1_isRep (p1nseMt_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
    (contMDiff_p1nsCut _ _) hθ (p1cc_s0A1 hs1) (fun _ h => p1ccTh_one h) (hT1 ξ v hv))
  have b := p1ciTr2_isRep (hT2 _ _ (hR ξ v hv))
  refine p1ns_isRep_congr ?_ (a.add b)
  funext x
  obtain ⟨v, y, rfl⟩ := NTSph.exists_comp x
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · change p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (0 : E2) + 0 = 0
    rw [map_zero, smul_zero, add_zero]
  · change p1nsChit y • (χ y • ξ y) + (1 - p1nsChit y) • (χ (gwIso_R y) •
      ξ (gwIso_R (gwIso_R y))) = _
    rw [gwIso_R_R, smul_smul, smul_smul, ← add_smul]
    rfl
  · change (0 : E2) + 0 = 0
    rw [add_zero]

end Ch

/-! ## 4. The composition with a family of Möbius maps -/

section Moved

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) {Λ : Set Pa} (hΛ : IsOpen Λ) {cg : Pa → p1Conf3}
  (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)

set_option maxHeartbeats 1600000 in
-- the composition of the sc-operators along the parameters is large
include hΛ hcg in
/-- **`ξ ↦ G ∘ ξ ∘ M_{c(κ)}` along `s ↦ (κ(s), σ(s))`**, between two sc-operators. -/
theorem p1cc_moved {S E₀ Z : ScBanach} (X : ScOperator E₀ (blocks (p1nsCst E2 As) δ h0 hmono))
    (Y : ScOperator (blocks (p1nsCst E2 As) δ h0 hmono) Z) {Gf : E2 → E2} (hGf : ContDiff ℝ ∞ Gf)
    {U : Set (S 0)} (hUo : IsOpen U) {κf : S 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {σ : S 0 → E₀ 0} (hσs : IsScSmooth U σ)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) (hκ₀ : κf s₀ ∈ Λ) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ W : S 0 → Z 0, IsScSmooth V W ∧
      ∀ s ∈ V, κf s ∈ Λ ∧ ∃ ρ : (blocks (p1nsCst E2 As) δ h0 hmono) 0, W s = Y 0 ρ ∧
        ∀ ξ : S2 → E2, IsRep (A := p1nsCst E2 As) ξ (X 0 (σ s)) →
          IsRep (A := p1nsCst E2 As) (fun y => Gf (ξ (p1nf4Mu cg (κf s) y))) ρ := by
  obtain ⟨B, hBo, hB₀, hBΛ, Uf, hUf, hUr⟩ := p1nf4_exists_muFam hΛ hcg (p1nsCst E3 As) δ h0
    hmono hκ₀
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  set F : Pa → ScOperator E₀ (blocks (p1nsCst E3 As) δ h0 hmono) := fun κ =>
    (Uf κ).comp ((p1nsJ δ h0 hmono).comp X)
  have hFs : IsScSmooth (famDom E₀ B) (famMap F) := fun n =>
    (Neck.IsScFam.comp hBo (hUf n) (isScFam_const n B _)).isSck hBo
  set V : Set (S 0) := {s | s ∈ U ∧ κf s ∈ B} with hV
  have hVo : IsOpen V := hκc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  set ι : S 0 → ((ScBanach.const Pa).prod E₀) 0 := scPair κf σ with hι
  have hιs : IsScSmooth V ι := IsScSmooth.scPair hVd
    (IsScSmooth.of_subset hVd (fun x hx => hx.1) hκs)
    (IsScSmooth.of_subset hVd (fun x hx => hx.1) hσs)
  have hVs : IsScSmooth V fun s => famMap F (ι s) :=
    IsScSmooth.comp hVd (isScDomain_famDom hBo) hFs hιs fun x hx => hx.2
  let In : S 0 → (p1nsX 1 As δ h0 hmono) 0 :=
    fun s => ((1 : Fin 1 → ℝ), (famMap F (ι s), (0, 0)))
  have hIn : IsScSmooth (F := p1nsX 1 As δ h0 hmono) V In := by
    have e1 : IsScSmooth (F := ScBanach.const (Fin 1 → ℝ)) V fun _ => (1 : Fin 1 → ℝ) :=
      isScSmooth_const_of_mem_smooth hVd
        ((ScScale.mem_smooth_iff _).2 fun m => ⟨1, ScBanach.const_toBase _ m 1⟩)
    have e3 : IsScSmooth (F := (blocks (p1nsCst E3 As) δ h0 hmono).prod
        (blocks (p1nsCst E3 As) δ h0 hmono)) V fun _ => 0 :=
      isScSmooth_const_of_mem_smooth hVd (Submodule.zero_mem _)
    exact e1.scPair hVd (IsScSmooth.scPair hVd hVs e3)
  have hsb := IsScSmooth.comp hVd (isScDomain_univ _)
    (isScSmooth_p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) isOpen_univ) hIn (mapsTo_univ _ _)
  refine ⟨V, hVo, ⟨hs₀, hB₀⟩, fun s hs => hs.1,
    fun s => Y 0 (p1nsSB GB δ h0 hmono (p1nnGhCoef hGf As) 0 (In s)),
    IsScSmooth.comp hVd (isScDomain_univ _) (Y.isScSmooth (isScDomain_univ _)) hsb
      (mapsTo_univ _ _), fun s hs => ⟨hBΛ hs.2, _, rfl, fun ξ hξ => ?_⟩⟩
  have hr1 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (ξ (p1nf4Mu cg (κf s) y))) (In s).2.1 :=
    hUr (κf s) hs.2 _ _ (p1nsJ_isRep hξ)
  exact p1nn_ghSB_isRep GB δ h0 hmono hGf (ξ := fun y => ξ (p1nf4Mu cg (κf s) y))
    (X := In s) rfl hr1

end Moved

end GWMemoir
