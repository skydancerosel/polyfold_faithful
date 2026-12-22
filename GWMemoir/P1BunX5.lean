import GWMemoir.P1BunX4
import GWMemoir.P1GlGl15

/-!
# The glued map at a fixed gluing parameter as a section along the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 (pp. 69–75), Proposition 4.12 and Theorem 5.7 (pp. 107, 164–169), for genus `0`.

Fix `a` with `0 < |a| < 1/2`.  For a point `x` of the section space of a chart over `S² ∪ S²` with
section `η`, the glued map `G_a(η) : S² → S²` is `N(K)`, `K = p1nsKE a y A(y) Z(y)`
(`GWMemoir.p1ns_gl_eq_retr`).  Where `⟪y, G_a(η)(y)⟫ > 0` for all `y` it is `ex(y, ξ(y))` for the
section `ξ = ex_y⁻¹(G_a(η)(y))` of `TS²` along the identity.  This file shows that `x ↦ ξ` is
sc-smooth in the blocks of an atlas of `sphere3`.  No normalization of the domain is used; the
parameter `a` stays fixed.

* `p1bx5Coef a m`: the coefficients of the composition operator of `GWMemoir.P1NSmTo5`;
* `p1bx5_exists_inputs`: the inputs `A`, `Z` as an sc-operator;
* **`p1bx5_exists_xi`**: an sc-smooth map `m` into the blocks such that `m(x)` represents `ξ_x` for
  every `x` with `⟪y, G_a(η_x)(y)⟫ ≥ 2m₀` for all `y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients -/

section Coef

variable (a : ℂ) (z : S2) (ε m : ℝ)

/-- The point `y = ψ_z⁻¹(place(p))` at the strip point of a point of the coefficients. -/
def p1bx5Y (P : P1nsPS) : S2 := (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε (p1nsPtOf P))

/-- The blended point `K = p1nsKE a y A Z` at a point of the coefficients. -/
def p1bx5K (P : P1nsPS) : E3 := p1nsKE stdCutoff a (p1bx5Y z ε P) (p1nsAOf P) (p1nsZOf P)

/-- The glued point `N(K)`. -/
def p1bx5T (P : P1nsPS) : S2 := retr (p1bx5K a z ε P)

/-- The inner product `⟪y, N(K)⟫`. -/
def p1bx5In (P : P1nsPS) : ℝ :=
  inner ℝ (s2Inc z (p1nsPl z ε (p1nsPtOf P))) ((p1bx5T a z ε P : S2) : E3)

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1bx5G (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * (p1nsRK (‖p1bx5K a z ε P‖ ^ 2) * (p1nsSig m (p1bx5In a z ε P) *
    crd k (p1g6T z (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3)))))

lemma p1bx5G_zero (k : Fin (Module.finrank ℝ E2)) : p1bx5G a z ε m k 0 = 0 := by
  rw [p1bx5G, map_zero, chiP_zero, zero_mul]

lemma contMDiff_p1bx5Y : ContMDiff 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (p1bx5Y z ε) :=
  (contMDiff_s2_symm z).comp ((contDiff_p1nsPl z ε).comp p1nsPtOf.contDiff).contMDiff

variable {a z ε m}

lemma contMDiffAt_p1bx5K (ha : a ≠ 0) (P : P1nsPS) :
    ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E3) ∞ (p1bx5K a z ε) P := by
  have hin : ContMDiffAt 𝓘(ℝ, P1nsPS) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun P : P1nsPS => ((a, p1bx5Y z ε P, p1nsAOf P, p1nsZOf P) : ℂ × S2 × E3 × E2)) P :=
    contMDiffAt_const.prodMk ((contMDiff_p1bx5Y z ε P).prodMk
      (p1nsAOf.contDiff.contMDiff.contMDiffAt.prodMk p1nsZOf.contDiff.contMDiff.contMDiffAt))
  have h := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2)
    (f := fun P : P1nsPS => ((a, p1bx5Y z ε P, p1nsAOf P, p1nsZOf P) : ℂ × S2 × E3 × E2)) P
    (contMDiffAt_p1nsKE isCutoff_stdCutoff ha (p1bx5Y z ε P) (p1nsAOf P) (p1nsZOf P)) hin
  exact h

/-- **The coefficient is `C^∞`** for `a ≠ 0`, `m > 0`. -/
theorem contDiff_p1bx5G (ha : a ≠ 0) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1bx5G a z ε m k) := by
  refine contDiff_iff_contDiffAt.2 fun P => ?_
  refine (contDiff_chiP.comp p1nsPtOf.contDiff).contDiffAt.mul ?_
  have hK := contMDiffAt_p1bx5K (z := z) (ε := ε) ha P
  have hKc : ContinuousAt (fun P => ‖p1bx5K a z ε P‖ ^ 2) P := (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1bx5K a z ε P‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero hKc h2 (fun P => p1nsSig m (p1bx5In a z ε P) *
      crd k (p1g6T z (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3))))
  have hK0 : p1bx5K a z ε P ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hT : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E2) ∞ (p1bx5T a z ε) P :=
    ContMDiffAt.comp P (ncM_contMDiffAt_retr hK0) hK
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1bx5T a z ε P : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P hT).contDiffAt
  have hX : ContDiffAt ℝ ∞ (fun P : P1nsPS => p1nsPl z ε (p1nsPtOf P)) P :=
    ((contDiff_p1nsPl z ε).comp p1nsPtOf.contDiff).contDiffAt
  have hIn : ContDiffAt ℝ ∞ (p1bx5In a z ε) P :=
    ((contDiff_s2Inc z).contDiffAt.comp P hX).inner ℝ hTc
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1bx5K a z ε P‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P ((contMDiffAt_iff_contDiffAt.1 hK).norm_sq ℝ)
  refine hKP.mul ?_
  by_cases h3 : p1bx5In a z ε P ∈ tsupport (p1nsSig m)
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T z (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3))))
  have hI0 : p1bx5In a z ε P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T z) (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3)) :=
    contDiffAt_p1g6T z hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T z (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1nsPl z ε (p1nsPtOf P), ((p1bx5T a z ε P : S2) : E3))) P
      (hX.prodMk hTc)
  exact ((contDiff_p1nsSig m).contDiffAt.comp P hIn).mul ((crdL k).contDiff.contDiffAt.comp P hO)

/-- **The coefficients of all discs.** -/
def p1bx5Coef (As : SectionAtlas (E := E2) sphere3 ncMU) (ha : a ≠ 0) (hm : 0 < m) :
    P1nsCoef As 8 where
  g i k := p1bx5G a (As.center i) (As.ε i) m k
  cd _ k := contDiff_p1bx5G ha hm k
  g0 i k := p1bx5G_zero a (As.center i) (As.ε i) m k

lemma p1bx5Coef_g (As : SectionAtlas (E := E2) sphere3 ncMU) (ha : a ≠ 0) (hm : 0 < m)
    (i : Fin As.nd) (k : Fin (Module.finrank ℝ E2)) :
    (p1bx5Coef As ha hm).g i k = p1bx5G a (As.center i) (As.ε i) m k := rfl

end Coef

/-! ## 2. The output blocks -/

section Rep

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {a : ℂ} (ha : a ∈ t4kΛ)

/-- The section `A = ψ ι η` of the first sphere and `Z = nodeSec_G a ζ`, `ζ = p1nsZeta χ̃ η`. -/
def p1bx5Z (a : ℂ) (η : Section E2 twoSpheres) (y : S2) : E2 :=
  nodeSec_G stdCutoff a (p1nsZeta p1nsChit η) y

include ha in
/-- The glued map is `N(K)`. -/
lemma p1bx5_gl (η : Section E2 twoSpheres) (y : S2) :
    p1bu1G a η y = retr (p1nsKE stdCutoff a y (p1nsAf η y) (p1bx5Z a η y)) :=
  p1ns_gl_eq_retr isCutoff_stdCutoff ha η (fun _ hy => p1nsZeta_neck _ hy) (fun _ => rfl) y
    (p1nsAf_far _)

include ha in
/-- The value of the coefficient at the readings of `A`, `Z`. -/
lemma p1bx5_val {m : ℝ} (hm : 0 < m) {η : Section E2 twoSpheres} {z : S2} {ε : ℝ} {p : ℝ × ℝ}
    {P : P1nsPS} (k : Fin (Module.finrank ℝ E2)) (hpt : p1nsPtOf P = p) (hchi : chiP p = 1)
    (hAv : p1nsAOf P = p1nsAf η (p1nsDp z ε p)) (hZv : p1nsZOf P = p1bx5Z a η (p1nsDp z ε p))
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a η y : S2) : E3)) :
    p1bx5G a z ε m k P = crd k (tangentCoordChange 𝓘(ℝ, E2) (p1nsDp z ε p) z (p1nsDp z ε p)
      (ncM_exInv (p1nsDp z ε p) (p1bu1G a η (p1nsDp z ε p)))) := by
  set y : S2 := p1nsDp z ε p with hydef
  have hY : p1bx5Y z ε P = y := by
    unfold p1bx5Y; rw [hpt]; rfl
  have hKe : p1bx5K a z ε P = p1nsKE stdCutoff a y (p1nsAf η y) (p1bx5Z a η y) := by
    unfold p1bx5K; rw [hY, hAv, hZv]
  have hKn : ‖p1bx5K a z ε P‖ ^ 2 = 1 := by
    rw [hKe]
    have := norm_p1nsKE isCutoff_stdCutoff ha η (fun y hy => p1nsZeta_neck (y := y) η hy)
      (fun _ => rfl) y (p1nsAf_far (y := y) η)
    change ‖p1nsKE stdCutoff a y (p1nsAf η y)
      (nodeSec_G stdCutoff a (p1nsZeta p1nsChit η) y)‖ ^ 2 = 1
    rw [this, one_pow]
  have hT : p1bx5T a z ε P = p1bu1G a η y := by
    unfold p1bx5T; rw [hKe, p1bx5_gl ha]
  have hsrc : y ∈ (extChartAt 𝓘(ℝ, E2) z).source := p1nsDp_mem_source z ε p
  have hpl : p1nsPl z ε p = extChartAt 𝓘(ℝ, E2) z y := by
    have ht : (extChartAt 𝓘(ℝ, E2) z).target = univ := sphere3_chartsOnto z
    rw [hydef, p1nsDp_eq, (extChartAt 𝓘(ℝ, E2) z).right_inv (by rw [ht]; exact mem_univ _)]
  have hIn : p1bx5In a z ε P = inner ℝ ((y : S2) : E3) ((p1bu1G a η y : S2) : E3) := by
    unfold p1bx5In; rw [hpt, hpl, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : p1bu1G a η y ∈ ncM_hemi y := by
    change 0 < inner ℝ ((y : S2) : E3) ((p1bu1G a η y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1bx5In a z ε P := by rw [hIn]; exact hmar y
  unfold p1bx5G
  rw [hpt, hchi, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hpl, hT,
    ← p1g6T_eq hsrc hhemi]
  ring

include ha in
/-- **The output blocks represent `ex_y⁻¹(G_a(η)(y))`.** -/
theorem p1bx5_SB_isRep (GB : GlueData (p1nsCst E3 As)) {m : ℝ} (hm : 0 < m)
    {η : Section E2 twoSpheres} {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hX1 : IsRep (A := p1nsCst E3 As) (p1nsAf η) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1bx5Z a η y)) X.2.2.1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a η y : S2) : E3)) :
    IsRep (A := As) (p1g6Eta ncMU (p1bu1G a η))
      (p1nsSB GB δs h0s hmonos (p1bx5Coef As ha.1 hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1bx5Coef As ha.1 hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  rw [p1bx5Coef_g]
  change _ = discCut p * crd k
    (tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU z) (ncMU y) (ncM_exInv (ncMU y) (p1bu1G a η y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = p1nsAf η y := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hZv : p1nsZOf P = p1bx5Z a η y := by
    refine p1nsZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hv := p1bx5_val ha hm (z := z) (ε := ε) (P := P) k hpt hchi hAv hZv hmar
  exact congrArg (fun r : ℝ => discCut p * r) hv

end Rep

/-! ## 3. The section as an sc-smooth map -/

section Xi

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

include hG h1 in
/-- **The inputs `A`, `Z` as sc-operators** at a fixed `a` with `0 < |a| < 1/2`. -/
theorem p1bx5_exists_inputs {a : ℂ} (ha : a ∈ t4kΛ) :
    ∃ F₁ F₂ : ScOperator EU (blocks (p1nsCst E3 As) δs h0s hmonos), ∀ x : EU 0,
      IsRep (A := p1nsCst E3 As) (p1nsAf (ηe x)) (F₁ 0 x) ∧
      IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1bx5Z a (ηe x) y)) (F₂ 0 x) := by
  obtain ⟨Ac, hAcr⟩ := t4kk_transOut_side (p1nsCst E3 As) δs h0s hmonos (p1nsCst E3 A) δ h0 hmono
    (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) true p1nsPhi p1nsPhi_near
  obtain ⟨B₂, -, haB, -, Zc, -, hZcr⟩ := p1ns_exists_zFam (p1nsCst E2 As) δs h0s
    hmonos (p1nsCst E2 A) δ h0 hmono 0 (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG)
    (le_refl (1 / 2 : ℝ)) ha.1 ha.2
  obtain ⟨B₃, -, haB₃, -, U, -, hU⟩ := t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto
    (fun _ => rfl) isOpen_t4kΛ (Nf := p1nseThif 0) (N := p1nseThi 0)
    (fun _ hκ y => contMDiffAt_p1nseThif 0 hκ y) (fun _ hκ y => p1nseThi_eq_f 0 hκ y)
    (p1nsCst E3 As) δs h0s hmonos ha
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsPsi := (p1nsCutS' (4 / 5) (9 / 10)).contMDiff
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  set M1 := p1nsMul1 hA δ h0 hmono hψ
  set M2 := p1nsMul2 hA δ h0 hmono hχ hχ0
  refine ⟨Ac.comp (M1.comp iEU), (U a).comp ((p1nsJ δs h0s hmonos).comp ((Zc a).comp
    (M2.comp iEU))), fun x => ⟨?_, ?_⟩⟩
  · have hv := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
    have h1r := p1ns_mul1_isRep hA δ h0 hmono hψ h1 p1nsPsi_node hv
    exact p1ns_isRep_congr (p1ns_aFam_eq (fun y => y) _) (hAcr _ _ h1r)
  · have hsp := p1NEta_spec hA δ h0 hmono hD x
    have h1r := p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
      (fun y hy => p1nsChit_eq_one (by linarith)) hsp.2.2.1
    have hzc := p1ns_zeta_continuous hχ.continuous hχ0 hsp.1
    have hzm := p1ns_zeta_matching (χt := p1nsChit)
      (p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num)) hsp.2.1
    have h2 := hU a haB₃ _ _ (p1nsJ_isRep (hZcr a haB _ _ h1r hzc hzm))
    refine p1ns_isRep_congr (funext fun y : S2 => ?_) h2
    change p1nsI23 (nodeSec_G stdCutoff a _ (p1nsTh 0 a (p1nseThi 0 a y))) = _
    rw [p1nsTh_p1nseThi]
    rfl

/-- The glued map is continuous. -/
lemma p1bx5_continuous_G {a : ℂ} (ha : a ∈ t4kΛ) (x : EU 0) : Continuous (p1bu1G a (ηe x)) := by
  have hA1 : Continuous (p1nsAf (ηe x)) :=
    (p1nsCutS' (4 / 5) (9 / 10)).contMDiff.continuous.smul
      (p1ns_continuous_incD (p1NEta_spec hA δ h0 hmono hD x).1)
  have hz := p1ns_zeta_continuous (contMDiff_p1nsCut (-1 / 2) 0).continuous
    (fun y hy => p1nsChit_eq_zero hy) (p1NEta_spec hA δ h0 hmono hD x).1
  have hZ1 : Continuous (p1bx5Z a (ηe x)) :=
    p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2 (hz.comp continuous_inl)
      (hz.comp continuous_inr)
  have e : p1bu1G a (ηe x) = fun y => retr (p1nsKE stdCutoff a y (p1nsAf (ηe x) y)
      (p1bx5Z a (ηe x) y)) := funext fun y => p1bx5_gl ha _ y
  rw [e]
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hf : Continuous fun y : S2 => ((a, y, p1nsAf (ηe x) y, p1bx5Z a (ηe x) y) :
      ℂ × S2 × E3 × E2) := continuous_const.prodMk (continuous_id.prodMk (hA1.prodMk hZ1))
  have hK : ContinuousAt (fun y : S2 => p1nsKE stdCutoff a y (p1nsAf (ηe x) y)
      (p1bx5Z a (ηe x) y)) y :=
    ContinuousAt.comp (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE stdCutoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun y : S2 => ((a, y, p1nsAf (ηe x) y, p1bx5Z a (ηe x) y) : ℂ × S2 × E3 × E2))
      (contMDiffAt_p1nsKE isCutoff_stdCutoff ha.1 y _ _).continuousAt hf.continuousAt
  have h1 : ‖p1nsKE stdCutoff a y (p1nsAf (ηe x) y) (p1bx5Z a (ηe x) y)‖ = 1 :=
    norm_p1nsKE isCutoff_stdCutoff ha _ (fun y hy => p1nsZeta_neck (y := y) _ hy)
      (fun _ => rfl) y (p1nsAf_far (y := y) _)
  have h0' : p1nsKE stdCutoff a y (p1nsAf (ηe x) y) (p1bx5Z a (ηe x) y) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  exact ContinuousAt.comp (g := retr) (ncM_contMDiffAt_retr h0').continuousAt hK

include hG h1 hAs in
/-- **The section of the glued map as an sc-smooth map**, at a fixed `a` with `0 < |a| < 1/2` and
for a margin `m₀ > 0`: `m(x)` represents `ex_y⁻¹(G_a(η_x)(y))`, a continuous section with
`ex(y, ξ(y)) = G_a(η_x)(y)`, for every `x` with `⟪y, G_a(η_x)(y)⟫ ≥ 2 m₀` for all `y`. -/
theorem p1bx5_exists_xi (GB : GlueData (p1nsCst E3 As)) {a : ℂ} (ha : a ∈ t4kΛ) {m₀ : ℝ}
    (hm : 0 < m₀) :
    ∃ m : EU 0 → (blocks As δs h0s hmonos) 0,
      IsScSmooth (E := EU) (F := blocks As δs h0s hmonos) univ m ∧
      ∀ x : EU 0, (∀ y : S2, 2 * m₀ ≤
          inner ℝ ((y : S2) : E3) ((p1bu1G a (ηe x) y : S2) : E3)) →
        IsContSection ncMU (p1g6Eta ncMU (p1bu1G a (ηe x))) ∧
        IsRep (A := As) (p1g6Eta ncMU (p1bu1G a (ηe x))) (m x) ∧
        ∀ y : S2, ncM_localAddition.ex ⟨ncMU y, p1g6Eta ncMU (p1bu1G a (ηe x)) y⟩ =
          p1bu1G a (ηe x) y := by
  obtain ⟨F₁, F₂, hF⟩ := p1bx5_exists_inputs hA δ h0 hmono hD hG h1 (As := As) δs h0s hmonos ha
  set g := p1bx5Coef (m := m₀) As ha.1 hm with hg
  have hd := isScDomain_univ EU
  set X : EU 0 → (p1nsX 8 As δs h0s hmonos) 0 := fun x => ((0 : Fin 8 → ℝ), F₁ 0 x, F₂ 0 x, 0)
    with hX
  have hs0 := (ScOperator.zeroOp EU (ScBanach.const (Fin 8 → ℝ))).isScSmooth hd
  have hs3 := (ScOperator.zeroOp EU (blocks (p1nsCst E3 As) δs h0s hmonos)).isScSmooth hd
  have hXs : IsScSmooth (E := EU) (F := p1nsX 8 As δs h0s hmonos) univ X :=
    hs0.scPair hd ((F₁.isScSmooth hd).scPair hd ((F₂.isScSmooth hd).scPair hd hs3))
  have hFt : IsScSmooth univ (fun x => p1nsF hAs GB δs h0s hmonos g (X x)) :=
    (p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hF2 : IsScSmooth (E := EU) (F := blocks As δs h0s hmonos) univ
      (fun x => (p1nsF hAs GB δs h0s hmonos g (X x)).1) :=
    ((p1ncbIncl (ncM_sectionsDense δs h0s hmonos As hAs)).isScSmooth (isScDomain_univ _)).comp
      hd (isScDomain_univ _) hFt (mapsTo_univ _ _)
  refine ⟨_, hF2, fun x hmar => ?_⟩
  have hhemi : ∀ y, p1bu1G a (ηe x) y ∈ ncM_hemi (ncMU y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hr := p1bx5_SB_isRep (hmonos := hmonos) ha GB hm (X := X x) (hF x).1 (hF x).2 hmar
  have hc := p1g6_isContSection (u := ncMU) contMDiff_ncMU.continuous
    (p1bx5_continuous_G hA δ h0 hmono hD ha x) hhemi
  have hmem : p1nsSB GB δs h0s hmonos g 0 (X x) ∈ sectionSpace As δs h0s hmonos :=
    Submodule.le_topologicalClosure _ ⟨_, hc, fun _ _ hxy => absurd hxy (notMem_empty _), hr⟩
  refine ⟨hc, ?_, fun y => p1g6_ex_eta hhemi y⟩
  rw [p1nsF_coe_of_mem hAs GB δs h0s hmonos g hmem]
  exact hr

end Xi

end GWMemoir
