import GWMemoir.NcNodeDerProps
import GWMemoir.NcNodeDerCompact

/-!
# Propositions 4.23 and 4.8 for the filled section near a nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Proposition 4.8 (p. 104), on two spheres joined at a node, for the filled section
`f̃(a, η) = T_a η + Ñ(η)` of `GWMemoir.NcNodeFilled`, with `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`,
when the cut-off `χ` of the core vanishes near the polar regions of the necks and near the nodal
points.

## Bullet (3) of Proposition 4.23

Let `p_j = (a_j, k_j) → p₀ = (a₀, k₀)` on level `m` with `k_j` in a finite-dimensional space of
smooth points, and `D₂f̃(p_j) h_j = y_j + z_j`.  Then `k₀` is smooth, and

  `D₂f̃(p_j) h_j = T_{a_j} h_j + DÑ(k_j) h_j = ncFrFam_{k₀}(a_j) h_j + (DÑ(k_j) − DÑ(k₀)) h_j`,

with `ncFrFam_{k₀}(a) = T_a + D(M_c ·) + K_Z` the operators built from the coefficients of `k₀`
(`ncDer_fam_eq`, on every level).  The last term tends to `0` on level `m` (`Ñ` is `C¹` on
level `m`), and the compactness of `ncFrFam_{k₀}` (`ncDer_ncFrFam_compact`) gives a convergent
subsequence of `h_j`.

## Proposition 4.8

Through memoir Proposition 4.26 (the book's Theorem 3.7.1), from bullets (1) and (3) of
Proposition 4.23 and Proposition 4.25 (`memoir_proposition_4_25_ncNode`), with `B = ℂ × ker L₀`
and `X = 0 × X₀`, `L₀ = ncFrFam_0(0)` the linearization at `0` on the section directions and `X₀`
its sc-complement: `Df̃(0)(b, h) = L₀ h`, since `f̃(b, 0) = Ñ(0)` does not depend on `b`.
Proposition 4.7 is not used.

## Main results

* `ncDer_fam_eq`: on every level, `D₂f̃` at a point over a smooth `k` is `ncFrFam_k(a)`.
* **`memoir_proposition_4_23_ncNode`**: Proposition 4.23 for `f̃` in memoir form.
* **`memoir_proposition_4_8_ncNode`**: Proposition 4.8 for `f̃` in memoir form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The derivative of `Ñ` on every level -/

/-- The level-`m` derivative of `Ñ` lies over the level-`0` derivative. -/
lemma ncDer_toBase_fderiv_nSn (m : ℕ) (k h : SE m) :
    (SF).toBase m (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) k h) =
      fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) ((SE).toBase m k) ((SE).toBase m h) := by
  have hdm := (((N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).differentiable (by simp))
    k).hasFDerivAt
  have hd0 := (((N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG 0).differentiable (by simp))
    ((SE).toBase m k)).hasFDerivAt
  have h1 := ((SF).toBase m).hasFDerivAt.comp k hdm
  have h2 := hd0.comp k ((SE).toBase m).hasFDerivAt
  have e : ((SF).toBase m ∘ N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) =
      N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0 ∘ (SE).toBase m :=
    funext fun x => (N.toBase_nSn hsm G δ h0 hmono hA hδ hδ0 hG m x).trans (Subtype.ext rfl)
  rw [e] at h1
  exact congrArg (fun L => L h) (h1.unique h2)

/-! ## 2. The linearization over a smooth point, on every level -/

variable (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hχ in
/-- **Over a smooth `k`, `T_a + DÑ(k) = ncFrFam_k(a)`** on every level, for the coefficients of a
smooth section equal to `k` near the support of `χ`. -/
theorem ncDer_fam_eq {z : SE 0} (hz : z ∈ (SE).smooth) :
    ∃ (Zt : Section E twoSpheres) (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt),
      ∀ (a : ℂ) (m : ℕ) (k h : SE m), (SE).toBase m k = z →
        N.ncDerFam hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt a m h =
          glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG a m h +
            fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m) k h := by
  obtain ⟨Zt, hZt, hD⟩ := N.ncDer_exists_coef hsm G δ h0 hmono hA hδ hδ0 hG hχ hz
  refine ⟨Zt, hZt, fun a m k h hk => ?_⟩
  have h0' : ∀ h' : SE 0, N.ncDerFam hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt a 0 h' =
      glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG a 0 h' +
        fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) z h' := fun h' => by
    apply Subtype.ext
    rw [ncFrFam_zero_val]
    change _ = (glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG a 0 h').1 +
      (fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG 0) z h').1
    rw [hD h']
    rfl
  apply (SF).toBase_injective m
  rw [ScOperator.toBase_comm, h0', map_add, ScOperator.toBase_comm,
    N.ncDer_toBase_fderiv_nSn hsm G δ h0 hmono hA hδ hδ0 hG, hk]

/-! ## 3. Proposition 4.23 -/

lemma ncDer_linFamA_le_smooth : linFamA SE ≤ (linFamDom SE).smooth := by
  intro x hx
  have e : x = ((x.1, 0) : (linFamDom SE) 0) :=
    Prod.ext rfl ((Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hx).2)
  rw [e]
  exact mem_smooth_fst x.1

lemma ncDer_smooth_snd_of {x : (linFamDom SE) 0} (hx : x ∈ (linFamDom SE).smooth) :
    x.2 ∈ (SE).smooth := by
  rw [ScScale.mem_smooth_iff] at hx ⊢
  intro n
  obtain ⟨y, hy⟩ := hx n
  refine ⟨y.2, ?_⟩
  rw [linFamDom_toBase] at hy
  exact congrArg Prod.snd hy

include hχ in
/-- **Bullet (3) of Proposition 4.23 for `f̃`**: the compactness property of `D₂f̃` along
`A ⊕ K`, for every finite-dimensional space `K ⊆ H` of smooth points. -/
theorem memoir_proposition_4_23_3_ncNode :
    ∀ (K : Submodule ℝ ((linFamDom SE) 0)), FiniteDimensional ℝ K → K ≤ linFamH SE →
      K ≤ (linFamDom SE).smooth →
    ∀ (m : ℕ) (p : ℕ → (linFamDom SE) (m + 1)) (p₀ : (linFamDom SE) m) (h : ℕ → (linFamDom SE) m)
      (y : ℕ → (SF) m) (z : ℕ → (SF) (m + 1)),
      (∀ j, (linFamDom SE).toBase (m + 1) (p j) ∈ linFamA SE ⊔ K ∧
        p j ∈ (linFamDom SE).lvlSet UU (m + 1)) →
      (linFamDom SE).toBase m p₀ ∈ UU →
      Tendsto (fun j => (linFamDom SE).incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ (linFamDom SE).levelSub (linFamH SE) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG)) m (p j) (h j) =
        y j + (SF).incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : (linFamDom SE) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K hKf _ hKs m p p₀ h y z hp hp₀ hpt hh hhb hD hy hz
  have hp₀' : ‖p₀.1‖ < glA0 hG := by
    have := hp₀; rw [linFamDom_toBase] at this; exact this
  have hat : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hpt
  set k : ℕ → (SE) m := fun j => ((linFamDom SE).incl m (p j)).2
  have hk : Tendsto k atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hpt
  -- `k₀` is smooth
  have hS : IsClosed ((linFamA SE ⊔ K : Submodule ℝ ((linFamDom SE) 0)) :
      Set ((linFamDom SE) 0)) :=
    Submodule.closed_of_finiteDimensional (linFamA SE ⊔ K)
  have hpS : (linFamDom SE).toBase m p₀ ∈ linFamA SE ⊔ K :=
    hS.mem_of_tendsto ((((linFamDom SE).toBase m).continuous.tendsto p₀).comp hpt)
      (Eventually.of_forall fun j => (hp j).1)
  have hps : (linFamDom SE).toBase m p₀ ∈ (linFamDom SE).smooth :=
    sup_le (N.ncDer_linFamA_le_smooth hsm G δ h0 hmono hA hδ hδ0 hG) hKs hpS
  have hz₀ : (SE).toBase m p₀.2 ∈ (SE).smooth := by
    have := N.ncDer_smooth_snd_of hsm G δ h0 hmono hA hδ hδ0 hG hps
    rwa [linFamDom_toBase] at this
  obtain ⟨Zt, hZt, hfam⟩ := N.ncDer_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ hz₀
  -- the remainder
  set D := fderiv ℝ (N.nSn hsm G δ h0 hmono hA hδ hδ0 hG m)
  set y' : ℕ → (SF) m := fun j => y j - (D (k j) (h j).2 - D p₀.2 (h j).2)
  obtain ⟨M, hM⟩ := hhb
  have hy' : Tendsto y' atTop (𝓝 0) := by
    have hc : Continuous D :=
      (N.contDiff_nSn hsm G δ h0 hmono hA hδ hδ0 hG m).continuous_fderiv (by simp)
    have hDk : Tendsto (fun j => D (k j) - D p₀.2) atTop (𝓝 0) := by
      have := ((hc.tendsto p₀.2).comp hk).sub_const (D p₀.2)
      rwa [sub_self] at this
    have he : Tendsto (fun j => D (k j) (h j).2 - D p₀.2 (h j).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun j => ‖D (k j) - D p₀.2‖ * M) (fun j => ?_) ?_
      · rw [← _root_.sub_apply]
        exact ((D (k j) - D p₀.2).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_snd_le (h j)).trans (hM j)) (norm_nonneg _))
      · simpa using hDk.norm.mul_const M
    simpa using hy.sub he
  have hD' : ∀ j, N.ncDerFam hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt (p j).1 m (h j).2 =
      y' j + (SF).incl m (z j) := fun j => by
    have e1 : levelDeriv (scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)) m (p j)
        ((0 : ℂ), (h j).2) = glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (p j).1 m (h j).2 :=
      levelDeriv_linFam_snd (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG)
        (hp j).2 (h j).2
    rw [← eq_of_mem_H (hh j)] at e1
    have e2 := hD j
    rw [N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG (hp j).2, e1] at e2
    rw [hfam (p j).1 m p₀.2 (h j).2 rfl]
    change _ + D p₀.2 (h j).2 = y j - (D (k j) (h j).2 - D p₀.2 (h j).2) + _
    change _ + D (k j) (h j).2 = _ at e2
    rw [sub_add_eq_add_sub, ← e2]
    abel
  obtain ⟨h₀, φ, hφ, hlim⟩ := ncDer_ncFrFam_compact N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (N.ncDerC_core hZt hχ) (N.ncDerC'_core hZt hχ) (N.ncDerC_inv Zt) (N.ncDerC_inv' Zt)
    (N.ncDerZ_core hZt hχ) (N.ncDerZ_anti hZt) p₀.1 hp₀' m (fun j => (p j).1)
    (fun j => (h j).2) y' z (fun j => mem_lvlSet_linFamU.1 (hp j).2) hat
    ⟨M, fun j => (norm_snd_le (h j)).trans (hM j)⟩ hD' hy' hz
  refine ⟨((0 : ℂ), h₀), φ, hφ, ?_⟩
  have e : h ∘ φ = fun j => (((0 : ℂ), (h (φ j)).2) : (linFamDom SE) m) :=
    funext fun j => eq_of_mem_H (hh (φ j))
  rw [e]
  exact (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hlim

include hχ in
/-- **Memoir Proposition 4.23, p. 118, for the filled section near the nonconstant nodal map**,
with `A = ℂ × 0` and `H = 0 × H^{3,δ₀}_c`: at smooth points the linearization is sc-Fredholm of
index `dim E + 2`; for `a` small, `η ↦ f̃(a + η)` is `C¹` on every level; and `D₂f̃` has the
compactness property along `A ⊕ K`. -/
theorem memoir_proposition_4_23_ncNode :
    Prop_4_23 UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) (linFamA SE) (linFamH SE)
      (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG) := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩,
    N.memoir_proposition_4_23_2_ncNode hsm G δ h0 hmono hA hδ hδ0 hG,
    N.memoir_proposition_4_23_3_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ⟩
  · exact (N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs).1
  · rw [(N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs).2,
      (N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx' hs').2]

/-! ## 4. Proposition 4.8 -/

include hχ in
/-- **Memoir Proposition 4.8, p. 104, for the filled section near the nonconstant nodal map**, in
the coordinates `(a, η)`: `f̃` is sc-smooth on `{|a| < a₀}` and `f̃ − f̃(0)` is conjugated near
`0` to a basic germ. -/
theorem memoir_proposition_4_8_ncNode :
    Prop_4_8 UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) := by
  have hf := N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG
  have hr : 0 < glA0 hG := glA0_pos hG
  have h0U : (0 : (linFamDom SE) 0) ∈ UU := by simpa [glueU, linFamU] using hr
  have h01 : (0 : (linFamDom SE) 1) ∈ (linFamDom SE).lvlSet UU 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  obtain ⟨Zt, hZt, hfam⟩ := N.ncDer_fam_eq hsm G δ h0 hmono hA hδ hδ0 hG hχ
    (z := 0) (Submodule.zero_mem _)
  obtain ⟨hF, -⟩ := ncFrFam_isScFredholm N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
    (N.ncDerC_core hZt hχ) (N.ncDerC'_core hZt hχ) (N.ncDerC_inv Zt) (N.ncDerC_inv' Zt)
    (N.ncDerZ_core hZt hχ) (N.ncDerZ_anti hZt) 0
  obtain ⟨s⟩ := hF
  have := s.finite_K
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ ℂ).prod s.K) := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : s.K)), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ ℂ).prod s.K →ₗ[ℝ] ℂ × s.K)
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : (SE) 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have h423 := N.memoir_proposition_4_23_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ
  have hBX : (linFamDom SE).IsScSplitting ((⊤ : Submodule ℝ ℂ).prod s.K)
      ((⊥ : Submodule ℝ ℂ).prod s.X) :=
    IsScSplitting.prod (ScBanach.const ℂ).isScSplitting_bot_top.symm s.splitE
  have hker : LinearMap.ker (scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) 0 :
      (linFamDom SE) 0 →ₗ[ℝ] (SF) 0) ≤ (⊤ : Submodule ℝ ℂ).prod s.K := by
    intro p hp
    have hp' : scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) 0 p = 0 := hp
    rw [← levelDeriv_zero (scDeriv UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG)) 0,
      N.levelDeriv_fN hsm G δ h0 hmono hA hδ hδ0 hG h01, levelDeriv_zero] at hp'
    have g1 : scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) 0 p =
        glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (0 : (linFamDom SE) 1).1 0 p.2 +
          scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) 0 (p.1, 0) :=
      scDeriv_linFam_apply (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) h01 p
    have g2 : scDeriv UU (fGlue N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) 0 (p.1, 0) = 0 :=
      scDeriv_linFam_fst_zero (isScSmooth_fGlue_std N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) h01
        rfl p.1
    rw [g1, g2, add_zero] at hp'
    have e : ((linFamDom SE).incl 0 (0 : (linFamDom SE) 1)).2 = 0 := by rw [map_zero]; rfl
    rw [e] at hp'
    have hfam0 := hfam 0 0 0 p.2 (map_zero _)
    refine ⟨Submodule.mem_top, ?_⟩
    rw [s.ker_eq]
    change N.ncDerFam hsm G δ h0 hmono hA hδ hδ0 hG hχ hZt 0 0 p.2 = 0
    rw [hfam0]
    exact hp'
  exact ⟨hf, memoir_proposition_4_26 isOpen_linFamU h0U hf h423.1.1 h423.1.2 hBX hker
    (compactnessCondition371_of_prop_4_23 hf isScSplitting_linFam hBX
      (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) h423)
    (derivCondition371_of_prop_4_25 isOpen_linFamU h0U isScSplitting_linFam hBX
      (Submodule.prod_mono le_rfl le_top)
      (N.memoir_proposition_4_25_ncNode hsm G δ h0 hmono hA hδ hδ0 hG))⟩

end NcNodeData

end GWMemoir
