import GWMemoir.P1NN100
import GWMemoir.P1NN90
import GWMemoir.P1NFamAdm
import GWMemoir.P1NSmTo3
import GWMemoir.P1CornerGlueOne

/-!
# The relation at `a = 0` as a limit, and the value of the domain map at `e₁`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Lemmas 3.14–3.17
(transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

* `p1ng1_continuous_pre`, `p1ng1_continuous_gl`: `exp_{u₀}(η)` and the glued maps are continuous;
* `p1ng1_tendsto_eta`: `x ↦ η_x(y)` is continuous on `E_{u₀}`;
* **`p1ng1_rel_zero`**: if `⊕_{a′ᵢ} exp(η(x′ᵢ)) = g ∘ ⊕_{aᵢ} exp(η(xᵢ)) ∘ Dᵢ` for parameters
  `aᵢ, a′ᵢ → 0`, `xᵢ → x`, `x′ᵢ → x′` and the domain maps converge pointwise, `Dᵢ → D₀` on the
  main sphere and `Cᵢ → C₀` on the ghost sphere, then `exp(η(x′)) = g ∘ exp(η(x)) ∘ (D₀ ⊔ C₀)` on
  both spheres;
* **`p1ng1_dom_pt1`**: the domain map `M_{p(κ)}` sends `e₁` to `χ⁻¹(Z v)`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Continuity of the glued maps -/

section Cont

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- `exp_{u₀}(η)` is continuous for a continuous section (`p1NLoc` is defined on `TS²`). -/
lemma p1ng1_continuous_pre {η : Section E2 twoSpheres} (hη : IsContSection p1NFold η) :
    Continuous (p1NPre p1NLoc η) := by
  have h1 : Continuous fun y : twoSpheres.S =>
      (⟨p1NFold y, η y⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
    continuous_iff_continuousAt.2 fun x => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨contMDiff_p1NFold.continuous.continuousAt, hη x⟩
  exact contMDiff_p1NLocEx.continuous.comp h1

/-- **The glued map is continuous.** -/
lemma p1ng1_continuous_gl {η : Section E2 twoSpheres} (hη : IsContSection p1NFold η)
    {ζ : twoSpheres.S → E2} {d : ℝ} (hN : P1NGluNeck 1 d η ζ) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : Continuous (p1NGl β a (p1NPre p1NLoc η)) := by
  have hR := two_le_glLength ha0 ha
  have h12 : Real.exp (-Real.pi * glLength a) < 1 / 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])) Real.exp_neg_one_lt_half
  have hne : ∀ {q : S2}, q ∈ (φp).source → q ≠ -pt 2 := fun {q} hq e => by
    rw [p1ng_source, e] at hq; exact hq rfl
  refine p1cg_continuous_gl hβ a (p1ng1_continuous_pre hη) (r := 1 / 2) h12 (fun y hy hy2 => ?_)
    fun z => hne (p1ng_pre_inr p1NLoc_affine hN z).1
  exact hne (p1ng_pre_inl p1NLoc_affine hN hy (by rw [p1ng_norm_phi hy]; linarith)).1

/-- **`x ↦ η_x(y)` is continuous** on `E_{u₀}`. -/
lemma p1ng1_tendsto_eta {ι : Type} {l : Filter ι} {X : ι → EU 0} {x : EU 0}
    (hX : Tendsto X l (𝓝 x)) (y : twoSpheres.S) :
    Tendsto (fun i => p1NPre p1NLoc (ηe (X i)) y) l (𝓝 (p1NPre p1NLoc (ηe x) y)) := by
  have hi : Continuous fun v : E2 => (⟨p1NFold y, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
    FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ, E2)) (p1NFold y)
  exact ((contMDiff_p1NLocEx.continuous.comp hi).tendsto _).comp
    (((p1nstEvAt hA δ h0 hmono hD y).continuous.tendsto x).comp hX)

end Cont

/-! ## 2. The relation at `a = 0` -/

/-- `R(aᵢ) → ∞` as `aᵢ → 0`. -/
lemma p1ng1_glLength_atTop {ι : Type} {l : Filter ι} {a : ι → ℂ} (ha0 : ∀ n, a n ≠ 0)
    (ha : Tendsto a l (𝓝 0)) : Tendsto (fun n => glLength (a n)) l atTop := by
  have h1 : Tendsto (fun n => ‖a n‖) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => norm_pos_iff.2 (ha0 n)⟩
    have := ha.norm
    rwa [norm_zero] at this
  exact tendsto_atTop_add_const_right _ (-Real.exp 1)
    (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1))

/-- `ht(y(s, 0)) → 1`. -/
lemma p1ng1_exists_ht {q : S2} (hq : p1nsHt q < 1) : ∃ b : ℝ, p1nsHt q < p1nsHt (p1ng1Pt b 0) := by
  by_cases h2 : q = -pt 2
  · exact ⟨0, h2 ▸ p1ng1_ht_neg_lt 0⟩
  have hne : nodeU_chart q ≠ 0 := fun h => by
    have : q = pt 2 := by rw [← nodeSa_chi_symm_chi h2, h, nodeSa_chi_symm_zero]
    rw [this, p1nsHt_pt2] at hq; exact lt_irrefl _ hq
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hne
  refine ⟨p.1, (p1ng1_ht_lt_iff h2 _).2 ?_⟩
  rw [← hp, norm_expPolar]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma p1ng1_ht_lt_one {q : S2} (hq : q ≠ pt 2) : p1nsHt q < 1 := by
  by_cases h2 : q = -pt 2
  · rw [h2, p1nsHt_neg_two]; norm_num
  have hne : nodeU_chart q ≠ 0 := fun h =>
    hq (by rw [← nodeSa_chi_symm_chi h2, h, nodeSa_chi_symm_zero])
  have hpos : 0 < ‖nodeU_chart q‖ := norm_pos_iff.2 hne
  rw [← nodeSa_chi_symm_chi h2, p1nsHt_symm, div_lt_one (by positivity)]
  nlinarith

section Zero

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation at `a = 0` as the limit of the relations at `a ≠ 0`.** -/
theorem p1ng1_rel_zero {β : ℝ → ℝ} (hβ : IsCutoff β) {l : Filter ℕ} [l.NeBot]
    {x' : EU 0} {X' : ℕ → EU 0} (hX' : Tendsto X' l (𝓝 x')) {x : EU 0} {a a' : ℕ → ℂ}
    (ha0 : ∀ i, a i ≠ 0) (ha0' : ∀ i, a' i ≠ 0) (ha : Tendsto a l (𝓝 0))
    (ha' : Tendsto a' l (𝓝 0)) {ζ : twoSpheres.S → E2} {ζ' : ℕ → twoSpheres.S → E2} {d d' : ℝ}
    (hN : P1NGluNeck 1 d (ηe x) ζ) (hN' : ∀ i, P1NGluNeck 1 d' (ηe (X' i)) (ζ' i))
    {g D₀ C₀ : S2 → S2} {D C : ℕ → S2 → S2} (hg : Continuous g) (hDc : Continuous D₀)
    (hD₀ : ∀ y, Tendsto (fun i => D i y) l (𝓝 (D₀ y)))
    (hC₀ : ∀ y, Tendsto (fun i => C i y) l (𝓝 (C₀ y))) (hCc : Continuous C₀)
    (hD2 : ∀ y, D₀ y = pt 2 → y = pt 2) (hC2 : ∀ y, C₀ y = pt 2 → y = pt 2)
    (hDC : ∀ i z, D i (p1ng1Inv (nodeSa_c (a' i)) z) = p1ng1Inv (nodeSa_c (a i)) (C i z))
    (hrel : ∀ i y, p1NGl β (a' i) (p1NPre p1NLoc (ηe (X' i))) y =
      g (p1NGl β (a i) (p1NPre p1NLoc (ηe x)) (D i y))) (y : S2) :
    p1NPre p1NLoc (ηe x') (Sum.inl y) = g (p1NPre p1NLoc (ηe x) (Sum.inl (D₀ y))) ∧
      p1NPre p1NLoc (ηe x') (Sum.inr y) = g (p1NPre p1NLoc (ηe x) (Sum.inr (C₀ y))) := by
  have hLen : ∀ {a : ℕ → ℂ}, (∀ i, a i ≠ 0) → Tendsto a l (𝓝 0) → ∀ b : ℝ,
      ∀ᶠ i in l, ‖a i‖ < 1 / 2 ∧ b + 1 ≤ glLength (a i) / 2 := fun {a} hne ht b => by
    have e1 : ∀ᶠ i in l, ‖a i‖ < 1 / 2 := by
      have := ht.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [e1, (p1ng1_glLength_atTop hne ht).eventually_ge_atTop (2 * (b + 1))]
      with i f1 f2
    exact ⟨f1, by linarith⟩
  have hcx := p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1
  have hcx' := p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x').1
  have hht : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hdense : Dense ({pt 2}ᶜ : Set S2) := by
    haveI : Nontrivial S2 := ⟨⟨pt 0, pt 2, by simpa using pt_injective.ne (by decide)⟩⟩
    exact dense_compl_singleton _
  have key1 : ∀ y, y ≠ pt 2 → p1NPre p1NLoc (ηe x') (Sum.inl y) =
      g (p1NPre p1NLoc (ηe x) (Sum.inl (D₀ y))) := fun y hy => by
    obtain ⟨b₁, hb₁⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one hy)
    obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one fun h => hy (hD2 y h))
    have t1 := p1ng1_tendsto_eta hA δ h0 hmono hD hX' (Sum.inl y)
    have t2 : Tendsto (fun i => g (p1NPre p1NLoc (ηe x) (Sum.inl (D i y)))) l
        (𝓝 (g (p1NPre p1NLoc (ηe x) (Sum.inl (D₀ y))))) :=
      ((hg.comp (hcx.comp continuous_inl)).tendsto _).comp (hD₀ y)
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [hLen ha0 ha b₂, hLen ha0' ha' b₁,
      ((hht.tendsto _).comp (hD₀ y)).eventually (gt_mem_nhds hb₂)] with i e1 e2 e3
    have := hrel i y
    rwa [p1ng1_gl_low hβ _ e2.2 hb₁, p1ng1_gl_low hβ _ e1.2 e3] at this
  have key2 : ∀ y, y ≠ pt 2 → p1NPre p1NLoc (ηe x') (Sum.inr y) =
      g (p1NPre p1NLoc (ηe x) (Sum.inr (C₀ y))) := fun y hy => by
    obtain ⟨b₁, hb₁⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one hy)
    obtain ⟨b₂, hb₂⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one fun h => hy (hC2 y h))
    have t1 := p1ng1_tendsto_eta hA δ h0 hmono hD hX' (Sum.inr y)
    have t2 : Tendsto (fun i => g (p1NPre p1NLoc (ηe x) (Sum.inr (C i y)))) l
        (𝓝 (g (p1NPre p1NLoc (ηe x) (Sum.inr (C₀ y))))) :=
      ((hg.comp (hcx.comp continuous_inr)).tendsto _).comp (hC₀ y)
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [hLen ha0 ha b₂, hLen ha0' ha' b₁,
      ((hht.tendsto _).comp (hC₀ y)).eventually (gt_mem_nhds hb₂)] with i e1 e2 e3
    have := hrel i (p1ng1Inv (nodeSa_c (a' i)) y)
    rwa [p1ng1_gl_ghost hβ p1NLoc_affine (hN' i) (ha0' i) e2.1 e2.2 hb₁, hDC,
      p1ng1_gl_ghost hβ p1NLoc_affine hN (ha0 i) e1.1 e1.2 e3] at this
  constructor
  · exact congrFun (Continuous.ext_on hdense (hcx'.comp continuous_inl)
      (hg.comp (hcx.comp (continuous_inl.comp hDc))) key1) y
  · exact congrFun (Continuous.ext_on hdense (hcx'.comp continuous_inr)
      (hg.comp (hcx.comp (continuous_inr.comp hCc))) key2) y

end Zero

/-! ## 3. The domain map at `e₁` -/

section Pt1

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : ℂ × ℂ → ℂ} {Z : W → ℂ} {O : Set (ℂ × ℂ)}

/-- **`M_{p(κ)}(e₁) = χ⁻¹(Z v)`** for `κ = (a′, v)` in `p1nf4LamC h Z O`. -/
theorem p1ng1_dom_pt1 {κ : ℂ × W} (hκ : κ ∈ p1nf4LamC h Z O) :
    p1Mob (p1nf4Cf h Z κ) (pt 1) = nodeU_chart.symm (Z κ.2) := by
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  obtain ⟨hP0, hP2, hPn⟩ := p1nf4_P_ne (κ := κ) hl0 hDen
  set c := h (sdnl_cZ κ.1, Z κ.2) with hc
  set z := Z κ.2 with hz
  have hc1 := p1tco_ne_one hn2
  have hcI := p1tco_ne_I hn2
  have hDen' : 1 + (p1ncLfLam c z - 1) * Complex.I ≠ 0 := hDen
  have key : p1Mob (p1nnConf (p1nf4P h Z κ) hP0 hP2) (nodeSa_mob c (nodeU_chart.symm z)) =
      -pt 2 := by
    change p1nnMu (p1nf4P h Z κ) hP0 hP2 _ = _
    by_cases hzI : z = Complex.I
    · have hl1 : p1ncLfLam c z = 1 := by simp [p1ncLfLam, hzI]
      have hPe : p1nf4P h Z κ = pt 1 := by
        have : p1nf4P h Z κ = nodeU_chart.symm (p1ncLfPi c z) := rfl
        rw [this, p1ncLfPi, hl1, ← nodeSa_chi_symm_I]
        congr 1
        simp [p1nnM]
      have hmu : ∀ (P : S2) (h0 : P ≠ pt 0) (h2 : P ≠ pt 2), P = pt 1 → ∀ y,
          p1nnMu P h0 h2 y = y := by
        rintro P h0 h2 rfl y
        rw [p1nnMu_one]
      rw [hmu _ hP0 hP2 hPe, hzI, nodeSa_chi_symm_I, nodeSa_mob_pt1]
    · have hlam : p1nnLam (nodeU_chart (p1nf4P h Z κ)) = p1ncLfLam c z := by
        have : p1nf4P h Z κ = nodeU_chart.symm (p1ncLfPi c z) := rfl
        rw [this, nodeSa_chi_chi_symm, p1ncLfPi]
        exact p1nc_lam_m_I hDen'
      have hinv := p1nc_inv_M hc1 hzI hzc
      have hlM : p1ncLfLam c z - 1 = -(nodeSa_M c z)⁻¹ := by rw [hinv, p1ncLfLam]; ring
      have hM0 : (nodeSa_M c z)⁻¹ ≠ 0 := by
        rw [hinv]
        exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm hc1)) (sub_ne_zero.2 hzI))
          (mul_ne_zero nodeSa_one_sub_I_ne (sub_ne_zero.2 hzc))
      have hP1 : p1nf4P h Z κ ≠ pt 1 := fun e => by
        have e1 : p1nnLam (nodeU_chart (pt 1 : S2)) = p1ncLfLam c z := by rw [← e, hlam]
        have e2 : p1nnLam (nodeU_chart (pt 1 : S2)) = 1 := by
            rw [← nodeSa_chi_symm_I, nodeSa_chi_chi_symm, p1nnLam]
            exact div_self (mul_ne_zero Complex.I_ne_zero nodeSa_one_sub_I_ne)
        rw [← e1, e2, sub_self] at hlM
        exact hM0 (neg_eq_zero.1 hlM.symm)
      have hz1 : nodeU_chart.symm z ≠ pt 1 := fun e => hzI (by
        have := congrArg nodeU_chart (e.trans nodeSa_chi_symm_I.symm)
        rwa [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this)
      rw [p1nn_mu_eq hPn hP1, hlam, nodeSa_mob, if_neg (nodeSa_chi_symm_ne _), if_neg hz1,
        nodeSa_chi_chi_symm]
      refine nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) ?_
      rw [nodeSa_chi_chi_symm, hlM, neg_div_neg_eq, one_div, inv_inv]
  rw [p1nf4Cf, p1nf4_mob_dom hn1 hn2 hP0 hP2, nodeSa_mob_pt1, ← key, p1MobInv_p1Mob,
    nodeSa_mobInv_mob hc1 hcI]

end Pt1

end GWMemoir
