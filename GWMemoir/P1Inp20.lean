import GWMemoir.P1NP312Inj
import GWMemoir.Torus4GlobM5c
import GWMemoir.P1CptEtaT
import GWMemoir.P1NSmTo4

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

/-!
# The splicing projection keeps the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.3 (the splicing
`π_a` of the charts at a node, Proposition 2.3.1) and §3.1, for Theorem 1.12 (three marked
points, degree 1: compactness).

In the chart at a ghost bubble (sections `η_v` along `u₀ = (id, e₂)` of the two spheres,
`v ∈ E_u`, atlas with necks starting at `s₀ = 1`), for `0 < |a| < a₁`:

* `p1inw_isRep_iff`: the representatives in the atlas at the constant `e₂` of `S²` and in the
  same atlas at the constant `0` of `E2` (`p1nsCst`) agree;
* `p1inw_down_proj`: the multiplier `Θ⁻` (`p1ndThDown`, the blocks of `χ Γ⁻¹ η`) intertwines
  the projection `p1NProj a` with the projection `t4mP a` of the constant vector-valued theory;
* **`p1inw_G_proj`**: `⊕_a (χ Γ⁻¹ η_{π_a v}) = ⊕_a (χ Γ⁻¹ η_v)`, from `t4m5_inv_eq` (`π_a` is
  the inverse of `⊕_a` on the core) and the uniqueness of continuous representatives;
* **`p1inw_gl_proj`**: the glued maps agree pointwise on `S²`:
  `⊕_a exp_{u₀}(η_{π_a v}) = ⊕_a exp_{u₀}(η_v)`, given readings of `η_v`, `η_{π_a v}` near the
  node (`P1NGluNeck` with `ρ = 1`).  Off the discs of the atlas the two sections agree
  (`p1ce_eta_proj_disc`), so their difference is `Γ⁻¹` of a section with vanishing glued
  section; the neck formula `p1NGl_eq_neck` and the far formula `p1NGl_of_far` give the claim.
-/

noncomputable section

namespace GWMemoir

open Neck

section Cst

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1inw_tcc (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) v = v :=
  tangentCoordChange_self (mem_extChartAt_source _)

lemma p1inw_tcc0 (v : E2) : tangentCoordChange 𝓘(ℝ, E2) (0 : E2) (0 : E2) (0 : E2) v = v :=
  tangentCoordChange_self (mem_extChartAt_source _)

lemma p1inw_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) :
    discRep (p1nsCst E2 A) i k η = discRep A i k η := by
  funext p
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) 0 0 _) =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) _)
  rw [p1inw_tcc, p1inw_tcc0]

lemma p1inw_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) :
    neckRep (p1nsCst E2 A) j k η = neckRep A j k η := by
  funext p
  change Real.smoothTransition p.1 *
      (crd k (tangentCoordChange 𝓘(ℝ, E2) (0 : E2) 0 0 _) - _) =
    Real.smoothTransition p.1 *
      (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) _) - _)
  rw [p1inw_tcc, p1inw_tcc0]
  rfl

lemma p1inw_isRep_iff (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0) :
    IsRep (A := p1nsCst E2 A) η v ↔ IsRep (A := A) η v := by
  unfold IsRep
  simp only [p1inw_discRep, p1inw_neckRep]
  rfl

/-- The node pairs of a block vector depend only on its neck blocks. -/
lemma p1inw_pair_congr {v w : (blocks A δ h0 hmono) 0} (h : v.2 = w.2)
    (k : Fin (Module.finrank ℝ E2)) :
    nodePairE (A := A) δ h0 hmono 0 k v = nodePairE (A := A) δ h0 hmono 0 k w := by
  have e : ∀ x : (blocks A δ h0 hmono) 0, nodePairE (A := A) δ h0 hmono 0 k x =
      ((x.2 (glNodeX A, k)).1, (qPo 3 δ h0 hmono 0 (x.2 (glNodeX A, k)).2,
        qNo 3 δ h0 hmono 0 (reflH 0 0 (x.2 (glNodeY A, k)).2))) := fun x => rfl
  rw [e, e, h]

lemma p1inw_isContSection {η : Section E2 twoSpheres} (hc : Continuous η) :
    IsContSection (fun _ : twoSpheres.S => (pt 2 : S2)) η := fun x => by
  simp only [p1inw_tcc]
  exact hc.continuousAt

end Cst

section Down

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ) (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- The multiplier `Θ⁻` is the identity on the reinsertions `L_k` (no disc blocks). -/
lemma p1inw_down_ins (k : Fin (Module.finrank ℝ E2)) (z : (Neck.scPair δ h0 hmono) 0) :
    p1ndThDown hχ δ h0 hmono hχs 0 (saIns A δ h0 hmono (saSig_nonneg hG) 0 k z) =
      saIns A δ h0 hmono (saSig_nonneg hG) 0 k z := by
  refine Prod.ext (funext fun ik => H_ext_ae ?_) rfl
  have h := coeFn_mOp (δ := δ) (h0 := h0) (hmono := hmono) (contDiff_p1ndCoefDown hχ hχs)
    (tsupport_p1ndCoefDown (A := A) (χ := χ)) (saIns A δ h0 hmono (saSig_nonneg hG) 0 k z)
    ik.1 ik.2
  have e : ∀ l, (saIns A δ h0 hmono (saSig_nonneg hG) 0 k z).1 (ik.1, l) = 0 := fun l => by
    rw [saIns_fst]; rfl
  simp only [e] at h
  have e2 : (saIns A δ h0 hmono (saSig_nonneg hG) 0 k z).1 ik = 0 := by rw [saIns_fst]; rfl
  rw [e2]
  filter_upwards [h, (val_zero_ae : (H.val ((0 : (Neck.scCyl δ h0 hmono).lvl 0)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] 0)] with x hx hz
  refine hx.trans ?_
  erw [hz]
  refine Finset.sum_eq_zero fun l _ => ?_
  erw [hz]
  simp

lemma p1inw_piOp (a : ℂ) (x : (Neck.scPair δ h0 hmono) 0) :
    Glue249.piOp δ h0 hmono hβ a 0 x = Neck.spl249_proj δ h0 hmono hβ a x := by
  simp only [Glue249.piOp, Neck.spl249_proj]

/-- **`Θ⁻` intertwines the splicing projections**: `Θ⁻(π_a v) = π_a(Θ⁻ v)`, `π_a` on the right
the projection of the constant map with the discs and necks of `A`. -/
lemma p1inw_down_proj (a : ℂ) (v : EU 0) :
    p1ndThDown hχ δ h0 hmono hχs 0 (p1NProj hA δ h0 hmono hD hG hσ hβ a v).1 =
      t4mP (A := p1nsCst E2 A) δ h0 hmono hβ (p1nsCst_glueCharts (E' := E2) hG) a 0
        (p1ndThDown hχ δ h0 hmono hχs 0 v.1) := by
  refine Eq.trans ?_ (t4mP_apply (A := p1nsCst E2 A) δ h0 hmono hβ
    (p1nsCst_glueCharts (E' := E2) hG) a 0
    (p1ndThDown hχ δ h0 hmono hχs 0 v.1)).symm
  rw [p1NProj_val, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p1inw_down_ins]
  have e1 : t4mPair (A := p1nsCst E2 A) δ h0 hmono 0 k (p1ndThDown hχ δ h0 hmono hχs 0 v.1) =
      p1NPairOp hA δ h0 hmono hD k 0 v :=
    p1inw_pair_congr (mOp_snd (δ := δ) (h0 := h0) (hmono := hmono) _ _ 0 v.1) k
  rw [e1, p1inw_piOp]
  rfl

include hχ in
/-- `χ Γ⁻¹ η` has matching values at the node when `η` does. -/
lemma p1inw_down_matching {η : Section E2 twoSpheres} (hm : IsMatchingSection twoSpheres η) :
    IsMatchingSection twoSpheres (p1ndDown χ η) := by
  intro x y hxy
  rw [p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_right x y⟩]
  exact hm x y hxy

include hχ hχs in
/-- **The splicing projection keeps the glued section of `χ Γ⁻¹ η`**: for `0 < |a| < a₁` and
`s₀ = 1`, `⊕_a (χ Γ⁻¹ η_{π_a v}) = ⊕_a (χ Γ⁻¹ η_v)` on `S²`. -/
theorem p1inw_G_proj (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (haA : ‖a‖ < saA1 hG)
    (v : EU 0) :
    nodeSec_G β a (p1ndDown χ (p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v))) =
      nodeSec_G β a (p1ndDown χ (p1NEta hA δ h0 hmono hD v)) := by
  set v' := p1NProj hA δ h0 hmono hD hG hσ hβ a v
  obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD v
  obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD v'
  set θ := p1ndDown χ (p1NEta hA δ h0 hmono hD v)
  set θ' := p1ndDown χ (p1NEta hA δ h0 hmono hD v')
  have hθc : Continuous θ := p1ndDown_cont hχs.continuous hχ hc
  have hθc' : Continuous θ' := p1ndDown_cont hχs.continuous hχ hc'
  have hθm : IsMatchingSection twoSpheres θ := p1inw_down_matching hχ hm
  have hθr : IsRep (A := p1nsCst E2 A) θ (p1ndThDown hχ δ h0 hmono hχs 0 v.1) :=
    (p1inw_isRep_iff _ _).2 (p1ndDown_isRep hχ hA δ h0 hmono hχs hr)
  have hθr' : IsRep (A := A) θ' (p1ndThDown hχ δ h0 hmono hχs 0 v'.1) :=
    p1ndDown_isRep hχ hA δ h0 hmono hχs hr'
  have hP := t4m5_inv_eq (A := p1nsCst E2 A) hβ ha0 (p1nsCst_isStdNeck (E' := E2) hA) h1
    (p1nsCst_glueCharts (E' := E2) hG) haA hθc hθm hθr
  rw [← p1inw_down_proj hA δ h0 hmono hD hG hσ hβ hχ hχs a v] at hP
  obtain ⟨-, -, hc₂, -, hr₂, hg₂⟩ := t4mBlk_spec (A := p1nsCst E2 A) (δ := δ) (h0 := h0)
    (hmono := hmono) hβ ha0 (saA1_half (p1nsCst_glueCharts (E' := E2) hG) haA)
    (p1nsCst_isStdNeck (E' := E2) hA) h1
    (nodeSec_G β a θ) (t4m5_G_hloc hβ ha0 (p1nsCst_isStdNeck (E' := E2) hA)
      (ha := saA1_half (p1nsCst_glueCharts (E' := E2) hG) haA) hθc hθr)
  rw [← hP] at hr₂
  have hr₃ : IsRep (A := A) (t4mEta β a (nodeSec_G β a θ)) (p1ndThDown hχ δ h0 hmono hχs 0 v'.1) :=
    (p1inw_isRep_iff _ _).1 hr₂
  have he : θ' = t4mEta β a (nodeSec_G β a θ) :=
    p1n_rep_unique δ h0 hmono continuous_const A (p1inw_isContSection hθc') hθr'
      (p1inw_isContSection hc₂) hr₃
  rw [he, hg₂]

end Down

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {β : ℝ → ℝ}

/-- `⊕_a` of a difference. -/
lemma p1inw_G_sub (a : ℂ) (f g : twoSpheres.S → E) (y : S2) :
    nodeSec_G β a (f - g) y = nodeSec_G β a f y - nodeSec_G β a g y := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · change _ • (f _ - g _) + _ • (f _ - g _) = _
    rw [smul_sub, smul_sub]
    abel

/-- Away from `-e₂`, `⊕_a f` at `y` reads `f` at `y` on the main sphere and on the ghost
sphere only. -/
lemma p1inw_G_congr (a : ℂ) {f g : twoSpheres.S → E} {y : S2} (hy : y ≠ -pt 2)
    (hl : f (Sum.inl y) = g (Sum.inl y)) (hr : ∀ p, f (Sum.inr p) = g (Sum.inr p)) :
    nodeSec_G β a f y = nodeSec_G β a g y := by
  unfold nodeSec_G
  rw [if_neg hy, if_neg hy]
  split_ifs
  · exact hr _
  · rw [hl, hr]

end Glue

section Sq

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- The square of a cut-off is a cut-off. -/
lemma p1inw_cut_sq {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ) :
    IsP1NDCut A (fun x => χ x ^ 2) where
  node j := by simp [hχ.node j]
  neck j p hp := by simp [hχ.neck j p hp]
  supp x hx := by
    refine hχ.supp x (closure_mono (fun z hz => ?_) hx)
    intro h
    apply hz
    simp [h]
  disc x hx := by
    refine hχ.disc x (closure_mono (fun z hz => ?_) hx)
    intro h
    apply hz
    have h' : χ z ^ 2 = 1 := by linarith [show 1 - χ z ^ 2 = 0 from h]
    simp [h']

end Sq

section Gl

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- The change of the tangent charts of `S²` from `y` to `e₂` is injective at `y` in the chart
at `e₂`. -/
lemma p1inw_tcc_inj {y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source) {w : E2}
    (h : tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y w = 0) : w = 0 := by
  have e := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := (pt 2 : S2)) (y := y)
    (z := y) (v := w) ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩
  rw [h, map_zero, tangentCoordChange_self (mem_extChartAt_source _)] at e
  exact e.symm

include hβ in
/-- **The splicing projection keeps the glued map** (`0 < |a| < a₁`, necks with `s₀ = 1`): for
`v ∈ E_u` with readings `ζ`, `ζ'` of `η_v`, `η_{π_a v}` near the node,
`⊕_a exp_{u₀}(η_{π_a v}) = ⊕_a exp_{u₀}(η_v)` pointwise on `S²`. -/
theorem p1inw_gl_proj (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0) (haA : ‖a‖ < saA1 hG)
    (v : EU 0) {d : ℝ} {ζ ζ' : twoSpheres.S → E2}
    (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD v) ζ)
    (hN' : P1NGluNeck 1 d
      (p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v)) ζ') (y : S2) :
    p1NGl β a (p1NPre p1NLoc
        (p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v))) y =
      p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD v)) y := by
  obtain ⟨χ₀, hχs₀, hχ₀⟩ := p1nd_exists_cut hA
  set χ : twoSpheres.S → ℝ := fun x => χ₀ x ^ 2 with hχdef
  have hχ : IsP1NDCut A χ := p1inw_cut_sq hχ₀
  have hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ := hχs₀.pow 2
  have hG2 := p1inw_G_proj hA δ h0 hmono hD hG hσ hβ hχ hχs h1 ha0 haA v
  set η := p1NEta hA δ h0 hmono hD v
  set η' := p1NEta hA δ h0 hmono hD (p1NProj hA δ h0 hmono hD hG hσ hβ a v)
  set Γ : twoSpheres.S → E2 →L[ℝ] E2 := fun x =>
    tangentCoordChange 𝓘(ℝ, E2) (p1NFold x) (pt 2 : S2) (p1NFold x) with hΓ
  have hone : ∀ x, η' x ≠ η x → χ x = 1 := by
    intro x hx
    by_contra hne
    have hsq : 1 - χ x ^ 2 ≠ 0 := by
      intro h
      have hnn : 0 ≤ χ x := sq_nonneg _
      have hm : (χ x - 1) * (χ x + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 hm with h' | h'
      · exact hne (by linarith)
      · linarith
    obtain ⟨i, hi⟩ := hχ.disc x (subset_tsupport _ hsq)
    exact hx (p1ce_eta_proj_disc hA δ h0 hmono hD hG hσ hβ a v i hi)
  have hsrc : ∀ x, η' x ≠ η x → p1NFold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
    intro x hx
    refine hχ.supp x (subset_tsupport _ ?_)
    rw [Function.mem_support, hone x hx]
    exact one_ne_zero
  have hdiff : ∀ x, p1ndDown χ η' x - p1ndDown χ η x = Γ x (η' x - η x) := by
    intro x
    by_cases hx : η' x = η x
    · rw [hx, sub_self, map_zero]
      simp only [p1ndDown, hx, sub_self]
    · simp only [p1ndDown, hone x hx, one_smul, hΓ, map_sub]
  have hGD : ∀ y, nodeSec_G β a (fun x => Γ x (η' x - η x)) y = 0 := by
    intro y
    have e : (fun x => Γ x (η' x - η x)) = p1ndDown χ η' - p1ndDown χ η :=
      funext fun x => (hdiff x).symm
    rw [e, p1inw_G_sub, hG2, sub_self]
  have hinj : ∀ x, Γ x (η' x - η x) = 0 → η' x = η x := by
    intro x h
    by_contra hx
    exact hx (sub_eq_zero.1 (p1inw_tcc_inj (hsrc x hx) h))
  have hR4 := four_lt_glLength ha0 (saA1_half hG haA)
  have hpi := Real.pi_pos
  have hhalf := p1np_exp_lt_half
  have hexp : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith)
  by_cases hfar : y = -pt 2 ∨
      2 * Real.exp (-Real.pi * glLength a) < ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖
  · rw [p1NGl_of_far hβ a _ hfar, p1NGl_of_far hβ a _ hfar]
    have hD0 : η' (Sum.inl y) = η (Sum.inl y) := by
      refine hinj _ ?_
      have e := hGD y
      by_cases hy : y = -pt 2
      · rw [nodeSec_G, if_pos hy] at e
        rw [hy]
        exact e
      · have h' := hfar.resolve_left hy
        rw [p1ng_norm_phi hy] at h'
        have hpos : 0 < ‖nodeU_chart y‖ := lt_of_le_of_lt (Real.exp_pos _).le (by linarith)
        have hb := nodeSec_b_eq_one hβ (norm_pos_iff.1 hpos) (by linarith)
        rw [nodeSec_G, if_neg hy, if_neg (norm_pos_iff.1 hpos), hb, one_smul, sub_self,
          zero_smul, add_zero] at e
        exact e
    change p1NLoc.ex ⟨p1NFold (Sum.inl y), η' (Sum.inl y)⟩ =
      p1NLoc.ex ⟨p1NFold (Sum.inl y), η (Sum.inl y)⟩
    rw [hD0]
  · push Not at hfar
    obtain ⟨hy, hle⟩ := hfar
    have hρ : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ < 1 := by linarith
    rw [p1NGl_eq_neck p1NLoc_affine hN' β a hy hρ, p1NGl_eq_neck p1NLoc_affine hN β a hy hρ]
    have e : nodeSec_G β a (ζ' - ζ) y = nodeSec_G β a (fun x => Γ x (η' x - η x)) y := by
      refine p1inw_G_congr a hy ?_ (fun p => ?_)
      · change ζ' _ - ζ _ = _
        rw [hN'.main y hy hρ, hN.main y hy hρ, ← map_sub]
        rfl
      · change ζ' _ - ζ _ = _
        rw [hN'.ghost, hN.ghost]
        exact (tangentCoordChange_self (mem_extChartAt_source _)).symm
    rw [hGD, p1inw_G_sub, sub_eq_zero] at e
    rw [e]

end Gl

end GWMemoir
