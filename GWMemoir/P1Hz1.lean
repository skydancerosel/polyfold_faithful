import GWMemoir.P1Ht6
import GWMemoir.P1BunU5
import GWMemoir.P1BunT53
import GWMemoir.P1Hh1

/-!
# The twist term on the chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164) and §4.3 (pp. 83–84), for genus `0`, `Q = ℙ¹ = S²`.

Let `C` be a tree chart over `u₀ = (id, e₂, e₂)` on the chain `A – B – C` and `A` a smooth family of
Möbius maps on the chain, constant near the nodes.  The term `s_A(η) = Γ(u₀, η)⁻¹ z_A(·, ex(u₀, η))`
is the sum of five terms, each of order zero:
`(1 - χ²) s_A` on the main sphere, from the section cut off near the node; `χ² s_A` on the main
sphere and `χ̃ s_A` on the middle sphere, from the sections at the first node;
`(1 - χ̃) s_A` on the middle sphere and `s_A` on the last sphere, from the sections at the second
node, where the middle sphere is turned by the half-turn `r`.  No bound on `η` is needed.

* `p1hzS_cmp`: `s_A` on a component; `p1hzS_rot`: `s_{c ∘ r}(η ∘ r) = r^* s_c(η)`;
* `p1hz_S1`, `p1hz_S2`: from the forms at the first and at the second node to the chain;
* **`p1hz_exists_flat`**: the term on one sphere of an atlas of two spheres, read in `T_{e₂}S²`;
* **`p1hz_exists_A1`**, **`p1hz_exists_A2`**, **`p1hz_exists_B1`**, **`p1hz_exists_B2`**,
  **`p1hz_exists_C`**: the parts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "e2" => (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)

/-! ## 1. The term on the components -/

section Point

/-- **`z_A` on the component `v`.** -/
lemma p1hzZ_cmp (c : chain3.X.S → p1Conf3) (v : Fin (chain3.k + 1)) (y q : S2) :
    p1htZ chain3.X c (NTSph.comp chain3.k v y) q =
      p1htZ sphere3 (c ∘ NTSph.comp chain3.k v) y q := by
  have hj : chain3.X.j.J (NTSph.comp chain3.k v y) = sphere3.j.J y := NTSph.ntJ_comp chain3.k v y
  have hD : p1htD (X := chain3.X) c (NTSph.comp chain3.k v y) q =
      p1htD (X := sphere3) (c ∘ NTSph.comp chain3.k v) y q :=
    NTSph.mfderiv_comp_eq chain3.k v _ y
  change (1 / 2 : ℝ) • (p1htD (X := chain3.X) c (NTSph.comp chain3.k v y) q + (jStd.J q).comp
    ((p1htD (X := chain3.X) c (NTSph.comp chain3.k v y) q).comp
      (chain3.X.j.J (NTSph.comp chain3.k v y)))) = _
  rw [hD, hj]
  rfl

/-- **`s_A` on the component `v`.** -/
theorem p1hzS_cmp (L : LocalAddition E2 S2) (c : chain3.X.S → p1Conf3) (u : chain3.X.S → S2)
    (η : Section E2 chain3.X) (v : Fin (chain3.k + 1)) (y : S2) :
    p1htS (X := chain3.X) L c u η (NTSph.comp chain3.k v y) =
      p1htS (X := sphere3) L (c ∘ NTSph.comp chain3.k v) (u ∘ NTSph.comp chain3.k v)
        (η ∘ NTSph.comp chain3.k v) y :=
  congrArg (fun T : E2 →L[ℝ] E2 => (Ring.inverse (L.transport jStd (u (NTSph.comp chain3.k v y))
    (η (NTSph.comp chain3.k v y)))).comp T)
    (p1hzZ_cmp c v y (L.ex ⟨u (NTSph.comp chain3.k v y), η (NTSph.comp chain3.k v y)⟩))

/-- **`r^* s_{c ∘ r}(η ∘ r) = s_c(η)`** along a constant map. -/
theorem p1hzS_rot (L : LocalAddition E2 S2) {c : S2 → p1Conf3}
    (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (q₀ : S2) (η : Section E2 sphere3) :
    p1byRot (p1htS (X := sphere3) L (c ∘ gwIso_R) (fun _ => q₀) (fun y : S2 => η (gwIso_R y))) =
      p1htS (X := sphere3) L c (fun _ => q₀) η := by
  refine funext fun y : S2 => ?_
  have hd : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z := fun z =>
    gwIso_R.contMDiff.mdifferentiableAt (by simp)
  have h := p1htZ_comp (X := sphere3) (Y := sphere3) (Θ := (gwIso_R : S2 → S2))
    (y := gwIso_R y) (hc (gwIso_R (gwIso_R y))) (hd _) (gwIso_R_holo _) (L.ex ⟨q₀, η y⟩)
  refine ContinuousLinearMap.ext fun v => ?_
  change Ring.inverse (L.transport jStd q₀ (η (gwIso_R (gwIso_R y))))
    (p1htZ sphere3 (c ∘ gwIso_R) (gwIso_R y) (L.ex ⟨q₀, η (gwIso_R (gwIso_R y))⟩)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y v)) = Ring.inverse (L.transport jStd q₀ (η y))
    (p1htZ sphere3 c y (L.ex ⟨q₀, η y⟩) v)
  rw [gwIso_R_R]
  refine congrArg (Ring.inverse (L.transport jStd q₀ (η y)) : E2 →L[ℝ] E2) ?_
  refine (congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y v)) h).trans ?_
  change p1htZ sphere3 c (gwIso_R (gwIso_R y)) (L.ex ⟨q₀, η y⟩)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y v)) = _
  rw [p1by_dR_dR, gwIso_R_R]

end Point

/-! ## 2. From the forms at the nodes to the chain -/

section FormOps

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

/-- The cut-off `1 - χ̃ ∘ r` of the turned middle sphere. -/
def p1hzK2 (y : S2) : ℝ := 1 - p1nsChit (gwIso_R y)

lemma p1hzK2_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1hzK2 :=
  contMDiff_const.sub ((contMDiff_p1nsCut _ _).comp gwIso_R.contMDiff)

lemma p1hzK2_one {y : S2} (h : 1 / 2 ≤ p1nsHt y) : p1hzK2 y = 1 := by
  rw [p1hzK2, p1nsChit_zero (by rw [p1nsHt_R]; linarith), sub_zero]

lemma p1hzK2_zero {y : S2} (h : p1nsHt y ≤ 0) : p1hzK2 y = 0 := by
  rw [p1hzK2, p1nsChit_one (by rw [p1nsHt_R]; linarith), sub_self]

/-- `μ ↦ (μ₁, χ̃ μ₂, 0)`. -/
def p1hzO1 (μ : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk (p1byL μ) (zwM p1nsChit (p1byR μ)) 0

/-- `μ ↦ (0, r^*((1 - χ̃ ∘ r) μ₁), μ₂)`. -/
def p1hzO2 (μ : Form E2 twoSpheres) : Form E2 chain3.X :=
  p1byMk 0 (p1byRot (zwM p1hzK2 (p1byL μ))) (p1byR μ)

/-- **From the forms at the first node to the chain.** -/
theorem p1hz_S1 : ∃ T : ScOperator (fibreBlocks (p1bucC1 C h1).ntAtlas C.δ C.h0 C.hmono)
      (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono),
    ∀ (μ : Form E2 twoSpheres) (x : (fibreBlocks (p1bucC1 C h1).ntAtlas C.δ C.h0 C.hmono) 0),
      IsFormRep (A := (p1bucC1 C h1).ntAtlas) (μ : Form E2 sphTree2.X) x →
      IsFormRep (A := C.ntAtlas) (p1hzO1 μ) (T 0 x) := by
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := (p1bucC1 C h1).ntAtlas) (A' := C.ntAtlas)
    (Ψ := fun μ : Form E2 sphTree2.X => p1hzO1 (μ : Form E2 twoSpheres)) (fun i => ?_)
    (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · refine p1bvDisc_id (A := (p1bucC1 C h1).ntAtlas) (Fin.succ i : Fin (C.A.nd + 1))
        (G := fun _ => 1) contDiff_const fun F d k p => ?_
      rw [one_mul]
      exact (p1buc4_d10 C h1 hc d k F (p1hzO1 F) rfl p).symm
    · refine p1bvDisc_id (A := (p1bucC1 C h1).ntAtlas) (Fin.succ i : Fin (C.A.nd + 1))
        (p1bv_cd_dp (contMDiff_p1nsCut (-1 / 2) 0) z (C.A.ε i)) fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [show formDiscRep (p1bucC1 C h1).ntAtlas (Fin.succ i : Fin (C.A.nd + 1)) d k F p = _ from
        p1buc4_d11 C h1 hc d k F p]
      exact p1bvsD_mul z _ d k p1nsChit _ p
    · exact Or.inl fun F d k p => (p1buc4_dgh C (by decide) hc d k _ p).trans
        (p1bvsD_zero z _ d k p)
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨(0 : Fin 2), fun F k q => (p1buc4_n10 C h1 k F (p1hzO1 F) rfl q).symm⟩
    · refine Or.inr ⟨(1 : Fin 2), fun F k q => (p1buc4_nB C k _ q).trans ?_⟩
      refine Eq.trans ?_ (p1buc4_n11 C h1 k F q).symm
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1nsChit_one (by linarith)
    · refine Or.inl fun F k q => (p1buc4_nB' C k _ q).trans ?_
      change p1bvsN _ k (p1byRot (zwM p1nsChit (p1byR F))) q = _
      rw [p1bv_rot_mul]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1nsChit_zero (by rw [p1bv_ht_R]; linarith)
    · exact Or.inl fun F k q => (p1buc4_nC C k _ q).trans (p1bvsN_zero _ k q)

/-- **From the forms at the second node to the chain.** -/
theorem p1hz_S2 : ∃ T : ScOperator (fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono)
      (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono),
    ∀ (μ : Form E2 twoSpheres) (x : (fibreBlocks (p1csA2E C) C.δ C.h0 C.hmono) 0),
      IsFormRep (A := p1csA2E C) μ x → IsFormRep (A := C.ntAtlas) (p1hzO2 μ) (T 0 x) := by
  have hrr : ∀ μ : Form E2 twoSpheres, p1byCmp 1 (p1hzO2 μ) =
      zwM (p1hzK2 ∘ gwIso_R) (p1byRot (p1byL μ)) := fun μ => p1bv_rot_mul _ _
  refine p1bv_exists_formTr C.δ C.h0 C.hmono (A := p1csA2E C) (A' := C.ntAtlas)
    (fun i => ?_) (fun j => ?_)
  · obtain ⟨v, z, hc⟩ := NTSph.exists_comp (C.A.center i)
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · exact Or.inl fun F d k p => p1buc5_dA0 C hc d k rfl p
    · refine p1bvDisc_rot (A := p1csA2E C) (Fin.succ i : Fin (C.A.nd + 1)) z
        (p1bv_cd_dp (p1hzK2_smooth.comp gwIso_R.contMDiff) z (C.A.ε i)) fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [hrr]
      refine (p1bvsD_mul z _ d k (p1hzK2 ∘ gwIso_R) _ p).trans ?_
      rw [p1bvsD_rot]
      exact congrArg _ (Finset.sum_congr rfl fun e _ =>
        congrArg _ (p1bvA2_rep_inl C hc e k F _).symm)
    · refine p1bvDisc_id (A := p1csA2E C) (Fin.succ i : Fin (C.A.nd + 1)) (G := fun _ => 1)
        contDiff_const fun F d k p => ?_
      refine (p1buc4_dgh C (by decide) hc d k _ p).trans ?_
      rw [one_mul]
      exact (p1bvA2_rep_inr C hc d k F p).symm
  · rcases p1bv_neck_cases C j with rfl | rfl | rfl | rfl
    · exact Or.inl fun F k q => p1buc5_nA0 C k rfl q
    · refine Or.inl fun F k q => (p1buc4_nB C k _ q).trans ?_
      rw [hrr]
      refine (p1bvsN_mul (C.hs0 _) k (c := 0) (fun y hy => ?_) _ q).trans (zero_mul _)
      exact p1hzK2_zero (by rw [p1bv_ht_R]; linarith)
    · refine Or.inr ⟨(0 : Fin 2), fun F k q => (p1buc4_nB' C k _ q).trans ?_⟩
      refine Eq.trans ?_ (p1bvA2_neck0 C k F q).symm
      rw [show p1byRot (p1byCmp 1 (p1hzO2 F)) = zwM p1hzK2 (p1byL F) from p1byRot_rot _]
      refine (p1bvsN_mul (C.hs0 _) k (c := 1) (fun y hy => ?_) _ q).trans (one_mul _)
      exact p1hzK2_one (by linarith)
    · exact Or.inr ⟨(1 : Fin 2), fun F k q => (p1buc4_nC C k _ q).trans
        (p1bvA2_neck1 C k F q).symm⟩

end FormOps

/-! ## 3. The term on one sphere of an atlas of two spheres -/

section Flat

/-- **A cut-off vanishing near `e₂` and equal to `1` where the family is not constant.** -/
theorem p1hz_exists_cut {c : S2 → p1Conf3} (hc : ∃ c₀, ∀ᶠ y in 𝓝 e2, c y = c₀) :
    ∃ φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, (∀ᶠ y in 𝓝 e2, φ y = 0) ∧
      ∀ y : S2, φ y ≠ 1 → ∃ c₀, ∀ᶠ y' in 𝓝 y, c y' = c₀ := by
  obtain ⟨c₀, h⟩ := hc
  obtain ⟨V, hV, hVo, hV2⟩ := eventually_nhds_iff.1 h
  obtain ⟨φ, h0, h1', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2) (n := ⊤)
    (isClosed_singleton (x := e2)) hVo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hV2))
  refine ⟨φ, by rwa [nhdsSet_singleton] at h0, fun y hy => ⟨c₀, ?_⟩⟩
  have hyV : y ∈ V := by
    by_contra hc
    exact hy (h1'.self_of_nhdsSet y hc)
  filter_upwards [hVo.mem_nhds hyV] with y' hy'
  exact hV y' hy'

/-- `κ Γ s_c(Γ⁻¹ ζ)` at `y` depends on `ζ(y)` only. -/
lemma p1hzG_congr (κ : S2 → ℝ) (c : S2 → p1Conf3) (u : S2 → S2) {ζ ζ' : Section E2 sphere3} {y : S2}
    (h : ζ y = ζ' y) : p1htG κ c u ζ y = p1htG κ c u ζ' y := by
  refine congrArg (fun T : E2 →L[ℝ] E2 => κ y • (tangentCoordChange 𝓘(ℝ, E2) (u y) e2 (u y)).comp T)
    (p1htS_congr _ _ _ ?_)
  change tangentCoordChange 𝓘(ℝ, E2) e2 (u y) (u y) (ζ y) = _
  rw [h]

lemma p1hzG_of_const (κ : S2 → ℝ) {c : S2 → p1Conf3} (u : S2 → S2) (ζ : Section E2 sphere3) {y : S2}
    {c₀ : p1Conf3} (h : ∀ᶠ y' in 𝓝 y, c y' = c₀) : p1htG κ c u ζ y = 0 := by
  have h0 := p1htS_of_const (X := sphere3) p1NLoc u
    (fun y' : S2 => tangentCoordChange 𝓘(ℝ, E2) e2 (u y') (u y') (ζ y')) h
  refine (congrArg (fun T : E2 →L[ℝ] E2 => κ y •
    (tangentCoordChange 𝓘(ℝ, E2) (u y) e2 (u y)).comp T) h0).trans ?_
  rw [ContinuousLinearMap.comp_zero, smul_zero]

/-- **The term on the sphere `b` of an atlas of two spheres**, read in `T_{e₂}S²`, is of order
zero, for a family which is constant near `e₂`. -/
theorem p1hz_exists_flat {A : SectionAtlas (E := E2) twoSpheres (fun _ => (0 : E2))}
    (hA : IsStdNeck A) (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (b : Bool) {κ : S2 → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ κ)
    {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hs : ∀ y ∈ tsupport κ, u y ∈ (extChartAt 𝓘(ℝ, E2) e2).source)
    {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (hc0 : ∃ c₀, ∀ᶠ y in 𝓝 e2, c y = c₀)
    (As : SectionAtlas (E := E2) sphere3 (fun _ => e2)) :
    ∃ s : (blocks A δ h0 hmono) 0 → (fibreBlocks A δ h0 hmono) 0,
      P1hoLvl (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono) univ s ∧
      ∀ (ζ : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0), IsRep (A := A) ζ v →
        IsFormRep (A := A) (p1bu1Ext b (p1htG κ c u (ζ ∘ t4kkι b))) (s v) := by
  obtain ⟨φ, hφ0, hφ1⟩ := p1hz_exists_cut hc0
  obtain ⟨T, hT⟩ := t4kk_transOut_side (As := As) (δs := δ) (h0s := h0) (hmonos := hmono)
    (A := A) (δ := δ) (h0 := h0) (hmono := hmono) hA hG b φ hφ0
  obtain ⟨s, h1, h2⟩ := p1ht_exists_flat hκ hu hs hc As δ h0 hmono
  obtain ⟨R, hR⟩ := p1bu1_transIn_side (As := p1nsCst E2 As) (δs := δ) (h0s := h0)
    (hmonos := hmono) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) hA b φ hφ0
  refine ⟨fun v => R 0 (s (T 0 v)), h1.comp_op T R, fun ζ v hr => ?_⟩
  have h4 := hR _ _ (h2 _ _ (hT _ _ hr))
  refine Eq.mp (congrArg (fun ξ : Form E2 twoSpheres => IsFormRep (A := A) (δ := δ) (h0 := h0)
    (hmono := hmono) ξ (R 0 (s (T 0 v)))) (congrArg (p1bu1Ext b) (funext fun y : S2 => ?_))) h4
  change φ y • p1htG κ c u (fun y : S2 => φ y • ζ (t4kkι b y) + (1 - φ y) • ζ (t4kkι b e2)) y = _
  by_cases hφ : φ y = 1
  · rw [hφ, one_smul]
    refine p1hzG_congr _ _ _ ?_
    change φ y • ζ (t4kkι b y) + (1 - φ y) • ζ (t4kkι b e2) = ζ (t4kkι b y)
    rw [hφ, one_smul, sub_self, zero_smul, add_zero]
  · obtain ⟨c₀, hc₀⟩ := hφ1 y hφ
    refine (congrArg (fun T : E2 →L[ℝ] E2 => φ y • T) (p1hzG_of_const κ u _ hc₀)).trans ?_
    exact (smul_zero _).trans (p1hzG_of_const κ u _ hc₀).symm

/-- Along the constant map `e₂` the reading is the term itself. -/
lemma p1hzG_cst (c : S2 → p1Conf3) (ζ : Section E2 sphere3) :
    p1htG (fun _ => 1) c (fun _ => e2) ζ = p1htS (X := sphere3) p1NLoc c (fun _ => e2) ζ := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  have h : ∀ w : E2, tangentCoordChange 𝓘(ℝ, E2) e2 e2 e2 w = w := fun w =>
    tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _)
  change (1 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) e2 e2 e2 (_ : E2) = _
  rw [one_smul]
  refine (h _).trans (congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1htS_congr _ _ _ ?_))
  exact h (ζ y)

end Flat

/-! ## 4. The parts of the term on the chain -/

section Parts

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (A : P1hdTw chain3.X)

/-- The term on the main sphere. -/
def p1hzSA (η : Section E2 chain3.X) : Form E2 sphere3 :=
  p1htS (X := sphere3) p1NLoc (p1hhCmp A 0) (fun y => y) (fun y : S2 => η (NTSph.comp chain3.k 0 y))

/-- The term on the component `v`, along the constant map `e₂`. -/
def p1hzSG (v : Fin (chain3.k + 1)) (η : Section E2 chain3.X) : Form E2 sphere3 :=
  p1htS (X := sphere3) p1NLoc (p1hhCmp A v) (fun _ => e2)
    (fun y : S2 => η (NTSph.comp chain3.k v y))

lemma p1hz_node0A : ∃ c₀, ∀ᶠ y in 𝓝 e2, p1hhCmp A 0 y = c₀ := by
  obtain ⟨c₀, h, -⟩ := p1hh_node0 A
  exact ⟨c₀, h⟩

lemma p1hz_node0B : ∃ c₀, ∀ᶠ y in 𝓝 e2, p1hhCmp A 1 y = c₀ := by
  obtain ⟨c₀, -, h⟩ := p1hh_node0 A
  exact ⟨c₀, h⟩

lemma p1hz_node1B : ∃ c₀, ∀ᶠ y in 𝓝 e2, (p1hhCmp A 1 ∘ gwIso_R) y = c₀ := by
  obtain ⟨c₀, h, -⟩ := p1hh_node1 A
  refine ⟨c₀, h.mono fun y hy => ?_⟩
  change p1hhCmp A 1 (gwIso_R y) = c₀
  rw [p1cg_R_eq_flip]
  exact hy

lemma p1hz_node1C : ∃ c₀, ∀ᶠ y in 𝓝 e2, p1hhCmp A 2 y = c₀ := by
  obtain ⟨c₀, -, h⟩ := p1hh_node1 A
  exact ⟨c₀, h⟩

/-- **The part `(1 - χ²) s_A` on the main sphere is of order zero.** -/
theorem p1hz_exists_A1 :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1byMk (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1hzSA A η)) 0 0) (s v) := by
  obtain ⟨s, h1, h2⟩ := p1ht_exists_side (ntCentre3.contMDiff_u 0)
    (ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0
      (ntPart_discsInCharts C)) C.δ C.h0 C.hmono (p1hhCmp_smooth A 0)
  set R := ntFiRB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono
    (ntFiMul_smooth 0)
  set Q := ntRFB (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono
  refine ⟨fun v => Q 0 (s (R 0 v)), h1.comp_op R Q, fun η v hr => ?_⟩
  have h3 := ntFiRB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono
    (ntFiMul_smooth 0) (fun _ hb _ hp => ntFiMul_disc hb hp) hr
  have h4 := ntRFB_rep (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 0 C.δ C.h0 C.hmono
    (h2 _ _ h3)
  have e : p1byMk (zwM (fun z => 1 - p1bu1Chi z ^ 2) (p1hzSA A η)) 0 0 =
      ntExtForm chain3 0 (ntCompMulSq chain3 0)
        (p1htS (X := sphere3) p1NLoc (p1hhCmp A 0) (ntCentre3.u 0)
          (ntFiSec chain3 0 (ntFiMul chain3 0) η)) := by
    rw [p1bvc_extForm]
    refine congrArg (fun α => p1byMk α 0 0) (funext fun z : S2 => ?_)
    change (1 - p1bu1Chi z ^ 2) • (_ : E2 →L[ℝ] E2) = (1 - p1bu1Chi z ^ 2) • (_ : E2 →L[ℝ] E2)
    by_cases h0 : ntCompMulSq chain3 0 (NTSph.comp chain3.k 0 z) = 0
    · have h0' : 1 - p1bu1Chi z ^ 2 = 0 := by
        have h := congrArg (fun f : Form E2 chain3.X => f (NTSph.comp chain3.k 0 z))
          (p1bvc_extForm (fun _ => ContinuousLinearMap.id ℝ E2))
        have h' := (ntExtForm_comp (T := chain3) 0 (ntCompMulSq chain3 0)
          (fun _ => ContinuousLinearMap.id ℝ E2) z).symm.trans h
        rw [h0, zero_smul] at h'
        have h'' : (0 : E2) = (1 - p1bu1Chi z ^ 2) • EuclideanSpace.single 0 1 :=
          congrArg (fun T : E2 →L[ℝ] E2 => T (EuclideanSpace.single 0 1)) h'
        have h5 := congrArg (fun x : E2 => x 0) h''
        simpa using h5.symm
      rw [h0', zero_smul, zero_smul]
    · refine congrArg (fun T : E2 →L[ℝ] E2 => (1 - p1bu1Chi z ^ 2) • T) ?_
      rw [p1bvc_u0]
      refine p1htS_congr _ _ _ ?_
      have h5 : ntFiMul chain3 0 (NTSph.comp chain3.k 0 z) = 1 :=
        (ntFiMul_comp 0 z).trans (ntFiMul_eventually_one h0).self_of_nhds
      change η (NTSph.comp chain3.k 0 z) =
        ntFiMul chain3 0 (NTSph.comp chain3.k 0 z) • η (NTSph.comp chain3.k 0 z)
      rw [h5, one_smul]
  rw [e]
  exact h4

/-- `U` maps the readings on the first sphere back. -/
lemma p1hz_up_inl (ν : Form E2 sphere3) : p1hzO1 (p1bvUf (p1bu1Ext true ν)) =
    p1byMk (fun z : S2 => p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) e2 z z).comp (ν z)) 0 0 := by
  refine p1by_ext3 rfl ?_ rfl
  exact funext fun z : S2 => smul_zero (p1nsChit z)

lemma p1hz_up_inr (ν : Form E2 sphere3) : p1hzO1 (p1bvUf (p1bu1Ext false ν)) =
    p1byMk 0 (zwM p1nsChit ν) 0 := by
  refine p1by_ext3 ?_ rfl rfl
  refine funext fun z : S2 => ?_
  change p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) e2 z z).comp (0 : E2 →L[ℝ] E2) = 0
  rw [ContinuousLinearMap.comp_zero, smul_zero]

include h1 in
/-- **From a term at the first node to the chain.** -/
theorem p1hz_exists_node0 (b : Bool) {κ : S2 → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ κ)
    {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hs : ∀ y ∈ tsupport κ, u y ∈ (extChartAt 𝓘(ℝ, E2) e2).source)
    {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (hc0 : ∃ c₀, ∀ᶠ y in 𝓝 e2, c y = c₀) :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1hzO1 (p1bvUf (p1bu1Ext b (p1htG κ c u (p1csZ1 η ∘ t4kkι b))))) (s v) := by
  obtain ⟨s, hs1, hs2⟩ := p1hz_exists_flat (p1nsCst_isStdNeck (p1csA1_isStdNeck C))
    (p1nsCst_glueCharts (p1csA1_glueCharts C)) C.δ C.h0 C.hmono b hκ hu hs hc hc0
    (ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 1)
  obtain ⟨T, hT⟩ := p1hz_S1 C h1
  let U : ScOperator (fibreBlocks (p1csA1E C) C.δ C.h0 C.hmono)
      (fibreBlocks (p1bucC1 C h1).ntAtlas C.δ C.h0 C.hmono) :=
    (ntUpFB (p1bucC1 C h1) (p1bvCut3_for (p1bucC1 C h1)) :)
  refine ⟨fun v => (T.comp U) 0 (s (p1csOp1 C 0 v)), hs1.comp_op (p1csOp1 C) (T.comp U),
    fun η v hr => hT _ _ ?_⟩
  have h4 := hs2 _ _ (p1csOp1_isRep hr)
  have h5 := ntUpF_isFormRep (p1bucC1 C h1) (p1bvCut3_for (p1bucC1 C h1))
    ((p1bv_cst_rep (p1bucC1 C h1)).2 h4)
  rw [← ntUpFB_zero] at h5
  rw [p1bvUf_up]
  exact h5

/-- **From a term at the second node to the chain.** -/
theorem p1hz_exists_node1 (b : Bool) {κ : S2 → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ κ)
    {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hs : ∀ y ∈ tsupport κ, u y ∈ (extChartAt 𝓘(ℝ, E2) e2).source)
    {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c) (hc0 : ∃ c₀, ∀ᶠ y in 𝓝 e2, c y = c₀) :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1hzO2 (p1bu1Ext b (p1htG κ c u (p1csZ2 η ∘ t4kkι b)))) (s v) := by
  obtain ⟨s, hs1, hs2⟩ := p1hz_exists_flat (p1nsCst_isStdNeck (p1csA2_isStdNeck C))
    (p1nsCst_glueCharts (p1csA2_glueCharts C)) C.δ C.h0 C.hmono b hκ hu hs hc hc0
    (ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) ntNodeDiscs_centre3 1)
  obtain ⟨T, hT⟩ := p1hz_S2 C
  exact ⟨fun v => T 0 (s (p1csOp2 C 0 v)), hs1.comp_op (p1csOp2 C) T,
    fun η v hr => hT _ _ (hs2 _ _ (p1csOp2_isRep hr))⟩

include h1 in
/-- **The part `χ² s_A` on the main sphere is of order zero.** -/
theorem p1hz_exists_A2 :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1byMk (zwM (fun z => p1bu1Chi z ^ 2) (p1hzSA A η)) 0 0) (s v) := by
  obtain ⟨s, h2, h3⟩ := p1hz_exists_node0 C h1 true (p1htK_smooth true) (u := fun y => y)
    contMDiff_id (p1htK_supp true) (p1hhCmp_smooth A 0) (p1hz_node0A A)
  refine ⟨s, h2, fun η v hr => ?_⟩
  have h := h3 η v hr
  rw [p1hz_up_inl] at h
  refine Eq.mp (congrArg (fun α => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1byMk α 0 0) (s v)) (funext fun z : S2 => ?_)) h
  change p1bu1Chi3 z • (tangentCoordChange 𝓘(ℝ, E2) e2 z z).comp (p1bu1Chi z ^ 2 •
    (tangentCoordChange 𝓘(ℝ, E2) z e2 z).comp _) = p1bu1Chi z ^ 2 • (_ : E2 →L[ℝ] E2)
  by_cases h0 : p1bu1Chi z = 0
  · rw [h0, zero_pow two_ne_zero, zero_smul, zero_smul, ContinuousLinearMap.comp_zero, smul_zero]
  have hsz : z ∈ (extChartAt 𝓘(ℝ, E2) e2).source := p1htK_supp true z (subset_tsupport _ (by
    change p1bu1Chi z ^ 2 ≠ 0
    exact pow_ne_zero 2 h0))
  rw [p1bu1Chi3_eq h0, one_smul, ContinuousLinearMap.comp_smul]
  refine congrArg (fun T : E2 →L[ℝ] E2 => p1bu1Chi z ^ 2 • T) (ContinuousLinearMap.ext fun w => ?_)
  refine (s2_tcc_inv e2 z hsz _).trans (congrArg (fun T : E2 →L[ℝ] E2 => T w)
    (p1htS_congr _ _ _ ?_))
  change tangentCoordChange 𝓘(ℝ, E2) e2 z z (p1nsChit z • tangentCoordChange 𝓘(ℝ, E2) z e2 z
    (η (NTSph.comp chain3.k 0 z))) = η (NTSph.comp chain3.k 0 z)
  rw [p1nsChit_one (by linarith [p1bu1Chi_ht h0]), one_smul]
  exact s2_tcc_inv e2 z hsz _

include h1 in
/-- **The part `χ̃ s_A` on the middle sphere is of order zero.** -/
theorem p1hz_exists_B1 :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1byMk 0 (zwM p1nsChit (p1hzSG A 1 η)) 0) (s v) := by
  obtain ⟨s, h2, h3⟩ := p1hz_exists_node0 C h1 false (κ := fun _ => 1) contMDiff_const
    (u := fun _ => e2) contMDiff_const (fun _ _ => mem_extChartAt_source _)
    (p1hhCmp_smooth A 1) (p1hz_node0B A)
  refine ⟨s, h2, fun η v hr => ?_⟩
  have h := h3 η v hr
  rw [p1hz_up_inr, p1hzG_cst] at h
  refine Eq.mp (congrArg (fun α => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1byMk 0 α 0) (s v)) (funext fun z : S2 => ?_)) h
  change p1nsChit z • (_ : E2 →L[ℝ] E2) = p1nsChit z • (_ : E2 →L[ℝ] E2)
  by_cases h0 : p1nsHt z ≤ -1 / 2
  · rw [p1nsChit_zero h0, zero_smul, zero_smul]
  refine congrArg (fun T : E2 →L[ℝ] E2 => p1nsChit z • T) (p1htS_congr _ _ _ ?_)
  change p1csTh1 z • η (NTSph.comp chain3.k 1 z) = η (NTSph.comp chain3.k 1 z)
  rw [p1csTh1_one (not_le.1 h0).le, one_smul]

/-- A form at the second node, on the turned middle sphere. -/
lemma p1hzO2_inl (ν : Form E2 sphere3) :
    p1hzO2 (p1bu1Ext true ν) = p1byMk 0 (p1byRot (zwM p1hzK2 ν)) 0 := by
  refine p1by_ext3 rfl ?_ rfl
  rfl

/-- The term of the turned middle sphere depends on `η_B ∘ r` only where `1 - χ̃ ∘ r ≠ 0`. -/
lemma p1hz_B2_cut (c : S2 → p1Conf3) (η : Section E2 chain3.X) :
    zwM p1hzK2 (p1htS (X := sphere3) p1NLoc c (fun _ => e2) (p1csZ2 η ∘ t4kkι true)) =
      zwM p1hzK2 (p1htS (X := sphere3) p1NLoc c (fun _ => e2)
        (fun y : S2 => η (NTSph.comp chain3.k 1 (gwIso_R y)))) := by
  refine funext fun z : S2 => ?_
  change p1hzK2 z • (_ : E2 →L[ℝ] E2) = p1hzK2 z • (_ : E2 →L[ℝ] E2)
  by_cases h0 : p1nsHt z ≤ 0
  · rw [p1hzK2_zero h0, zero_smul, zero_smul]
  refine congrArg (fun T : E2 →L[ℝ] E2 => p1hzK2 z • T) (p1htS_congr _ _ _ ?_)
  change p1csTh1 z • η (NTSph.comp chain3.k 1 (gwIso_R z)) = _
  rw [p1csTh1_one (by linarith [not_le.1 h0]), one_smul]

lemma p1hz_B2_form (η : Section E2 chain3.X) :
    p1byRot (zwM p1hzK2 (p1htS (X := sphere3) p1NLoc (p1hhCmp A 1 ∘ gwIso_R) (fun _ => e2)
      (p1csZ2 η ∘ t4kkι true))) = zwM (fun z => 1 - p1nsChit z) (p1hzSG A 1 η) := by
  have h : p1hzK2 ∘ gwIso_R = fun z => 1 - p1nsChit z := funext fun z => by
    change 1 - p1nsChit (gwIso_R (gwIso_R z)) = _
    rw [gwIso_R_R]
  have h' := p1hzS_rot p1NLoc (p1hhCmp_smooth A 1) e2
    (fun y : S2 => η (NTSph.comp chain3.k 1 y))
  refine (congrArg p1byRot (p1hz_B2_cut _ η)).trans ((p1bv_rot_mul _ _).trans ?_)
  rw [h]
  exact congrArg (zwM fun z => 1 - p1nsChit z) h'

/-- **The part `(1 - χ̃) s_A` on the middle sphere is of order zero.** -/
theorem p1hz_exists_B2 :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1byMk 0 (zwM (fun z => 1 - p1nsChit z) (p1hzSG A 1 η)) 0) (s v) := by
  obtain ⟨s, h2, h3⟩ := p1hz_exists_node1 C true (κ := fun _ => 1) contMDiff_const
    (u := fun _ => e2) contMDiff_const (fun _ _ => mem_extChartAt_source _)
    (ContMDiff.comp (g := p1hhCmp A 1) (p1hhCmp_smooth A 1) gwIso_R.contMDiff) (p1hz_node1B A)
  refine ⟨s, h2, fun η v hr => ?_⟩
  have h := h3 η v hr
  rw [p1hzG_cst, p1hzO2_inl] at h
  exact Eq.mp (congrArg (fun α => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) (p1byMk 0 α 0) (s v)) (p1hz_B2_form A η)) h

/-- **The part `s_A` on the last sphere is of order zero.** -/
theorem p1hz_exists_C :
    ∃ s : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 → (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
      P1hoLvl (E := blocks C.ntAtlas C.δ C.h0 C.hmono)
        (F := fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) univ s ∧
      ∀ (η : Section E2 chain3.X) (v : (blocks C.ntAtlas C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) η v → IsFormRep (A := C.ntAtlas)
          (p1byMk 0 0 (p1hzSG A 2 η)) (s v) := by
  obtain ⟨s, h2, h3⟩ := p1hz_exists_node1 C false (κ := fun _ => 1) contMDiff_const
    (u := fun _ => e2) contMDiff_const (fun _ _ => mem_extChartAt_source _)
    (p1hhCmp_smooth A 2) (p1hz_node1C A)
  refine ⟨s, h2, fun η v hr => ?_⟩
  have h := h3 η v hr
  rw [p1hzG_cst] at h
  refine Eq.mp (congrArg (fun F => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) F (s v)) ?_) h
  refine p1by_ext3 rfl ?_ rfl
  change p1byRot (zwM p1hzK2 (0 : Form E2 sphere3)) = 0
  have e : zwM p1hzK2 (0 : Form E2 sphere3) = 0 := funext fun z : S2 => smul_zero (p1hzK2 z)
  rw [e]
  exact funext fun z : S2 => ContinuousLinearMap.zero_comp _

end Parts

end GWMemoir
