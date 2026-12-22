import GWMemoir.P1TCa7
import GWMemoir.P1CCa12
import GWMemoir.P1CSmInv9

/-!
# The gluing at the node between the two ghost spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a`) and
Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a point with `a₂ ≠ 0`.

Over `a₂ ≠ 0` the ghost spheres `B`, `C` of the chain `A – B – C` form one ghost sphere, in the
coordinate of `B`.  The maps `u_A` and `⊕_{a₂}(u_B, u_C)` form a map of the nodal sphere with one
node, given by the section `p1tcGs a₂ η`; as both spheres are ghosts it depends linearly on `η`.

* `p1tc1_G_low`, `p1tc1_G_congr`: the values of the glued section;
* `p1tcGs`: the section `(η_A, nodeSec_G a ζ₂ ∘ R)`;
* **`p1tc1_exists_glue`**: near every `a⁰` with `0 < |a⁰| < 1/2`, an sc-smooth map
  `G : (a, ξ) ↦ E₁` with section `p1tcGs a η_ξ`, so that `exp(G(a, ξ))` is the glued map of type
  `01` of `exp(η_ξ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The values of the glued section -/

section Val

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma p1tc1_one_le_chi {z : S2} (hz : z ≠ -pt 2) (h : p1nsHt z ≤ 0) : 1 ≤ ‖nodeU_chart z‖ := by
  have e := p1nsHt_symm (nodeU_chart z)
  rw [nodeSa_chi_symm_chi hz] at e
  rw [e] at h
  by_contra hc
  have hn := norm_nonneg (nodeU_chart z)
  have : 0 < (1 - ‖nodeU_chart z‖ ^ 2) / (1 + ‖nodeU_chart z‖ ^ 2) := by
    apply div_pos <;> nlinarith [not_le.1 hc]
  linarith

/-- **At height `≤ 0` the glued section is that of the first sphere.** -/
lemma p1tc1_G_low {a : ℂ} (ha : a ∈ t4kΛ) (ζ : twoSpheres.S → E) {z : S2} (h : p1nsHt z ≤ 0) :
    nodeSec_G stdCutoff a ζ z = ζ (Sum.inl z) := by
  by_cases hz : z = -pt 2
  · rw [nodeSec_G, if_pos hz, hz]
  · have h1 := p1tc1_one_le_chi hz h
    have h0 : nodeU_chart z ≠ 0 := fun e => by rw [e, norm_zero] at h1; norm_num at h1
    rw [nodeSec_G, if_neg hz, if_neg h0,
      nodeSec_b_eq_one isCutoff_stdCutoff h0 ((p1ci_exp_le_one ha).trans h1), one_smul, sub_self,
      zero_smul, add_zero]

/-- The glued section at `z` reads the first sphere at `z` only. -/
lemma p1tc1_G_congr (a : ℂ) {ζ ζ' : twoSpheres.S → E} {z : S2}
    (h1 : ζ (Sum.inl z) = ζ' (Sum.inl z)) (h2 : ∀ x, ζ (Sum.inr x) = ζ' (Sum.inr x)) :
    nodeSec_G stdCutoff a ζ z = nodeSec_G stdCutoff a ζ' z := by
  unfold nodeSec_G
  by_cases hz : z = -pt 2
  · rw [if_pos hz, if_pos hz, ← hz, h1]
  · rw [if_neg hz, if_neg hz, h1, h2, h2]

end Val

/-! ## 2. The family of the glued section on the sphere -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- Near every `a⁰` with `0 < |a⁰| < 1/2`, a family in the class `IsScFam n` for every `n` mapping
the representatives of a continuous matching `ζ` to those of `y ↦ nodeSec_G a ζ y`. -/
theorem p1tc1_exists_gFam (hA : IsStdNeck A) (hG : GlueCharts A) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ Z : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ a ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff a ζ y) (Z a 0 v) := by
  obtain ⟨B₁, hB₁o, ha₁B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₀.1 ha₀.2
      (le_refl (1 / 2 : ℝ))
  obtain ⟨B₂, hB₂o, ha₂B₂, hB₂Λ, U, hU, hUr⟩ :=
    t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
      (Nf := t4kMf) (N := t4kM) (fun _ ha y => t4kMf_contMDiffAt ha y)
      (fun _ ha y => t4kM_apply_f ha y) As δs h0s hmonos ha₀
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  refine ⟨B₁ ∩ B₂, hB₁o.inter hB₂o, ⟨ha₁B₁, ha₂B₂⟩, fun q hq => hB₂Λ hq.2,
    fun a => (U a).comp (hd.inclOp.comp ((F a).comp (ScOperator.id _))),
    fun n => IsScFam.comp (hB₁o.inter hB₂o) ((hU n).mono inter_subset_right)
      (((hF n).sandwich hd.inclOp (ScOperator.id _)).mono inter_subset_left),
    fun a hq v ζ hr hc hm => ?_⟩
  have hx := (torusEta_spec (F a 0 v)).2.1
  rw [hFr a hq.1 v ζ hr hc hm] at hx
  have hy := hUr a hq.2 _ _ hx
  have hΛ : a ∈ t4kΛ := hB₂Λ hq.2
  have e : ∀ y : S2, nodeSec_G stdCutoff a ζ (nodeSa_mobInv (nodeSa_c a) (t4kM a y)) =
      nodeSec_G stdCutoff a ζ y := fun y => by
    rw [t4kM_eq hΛ, nodeSa_mobInv_mob (nodeSa_c_ne_one hΛ.1 hΛ.2) (nodeSa_c_ne_I hΛ.1 hΛ.2)]
  exact p1ns_isRep_congr (funext e) hy

end Fam

/-! ## 3. The section of the glued map -/

section Gs

/-- **The section of the glued map of type `01`**: `η_A` on the main sphere, `nodeSec_G a ζ₂ ∘ R`
on the ghost sphere, `ζ₂ = (η_B ∘ R, η_C)`. -/
def p1tcGs (a : ℂ) (η : Section E2 chain3.X) : Section E2 twoSpheres :=
  Sum.elim (fun y => η (NTSph.comp chain3.k 0 y))
    fun y => nodeSec_G stdCutoff a (p1cgZeta2 η) (gwIso_R y)

variable {a : ℂ} {η : Section E2 chain3.X}

lemma p1tcGs_inl (y : S2) : p1tcGs a η (Sum.inl y) = η (NTSph.comp chain3.k 0 y) := rfl

lemma p1tcGs_inr (y : S2) : p1tcGs a η (Sum.inr y) =
    nodeSec_G stdCutoff a (p1cgZeta2 η) (gwIso_R y) := rfl

/-- At height `≥ 0` the ghost part is `η_B`. -/
lemma p1tcGs_high (ha : a ∈ t4kΛ) {y : S2} (hy : 0 ≤ p1nsHt y) :
    p1tcGs a η (Sum.inr y) = η (NTSph.comp chain3.k 1 y) := by
  rw [p1tcGs_inr, p1tc1_G_low ha _ (by rw [p1nsHt_R]; linarith)]
  change η (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R y))) = _
  rw [← p1cs_R_eq_rot, gwIso_R_R]

/-- At height `≤ 1/2` the ghost part may be read from `p1csZ2 η`. -/
lemma p1tcGs_Z2 {y : S2} (hy : p1nsHt y ≤ 1 / 2) :
    p1tcGs a η (Sum.inr y) = nodeSec_G stdCutoff a (p1csZ2 η) (gwIso_R y) := by
  rw [p1tcGs_inr]
  exact p1tc1_G_congr a (p1csZ2_agree_inl η (by rw [p1nsHt_R]; linarith)).symm fun x => rfl

theorem p1tcGs_cont (ha : a ∈ t4kΛ) (hc : IsContSection ntCentre3.fold η) :
    IsContSection p1NFold (p1tcGs a η) := by
  have hA := p1ccZA_cont hc
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    have h := (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hA (Sum.inl y₀))
    exact h
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    have hG : Continuous fun y : S2 => nodeSec_G stdCutoff a (p1csZ2 η) (gwIso_R y) :=
      (p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2
        ((p1csZ2_continuous hc).comp continuous_inl)
        ((p1csZ2_continuous hc).comp continuous_inr)).comp gwIso_R.continuous
    have hB : Continuous fun y : S2 => η (NTSph.comp chain3.k 1 y) :=
      p1cs_continuous_ghost hc (v := 1) (by decide)
    have key : ContinuousAt (fun y : S2 => p1tcGs a η (Sum.inr y)) y₀ := by
      by_cases hy : p1nsHt y₀ < 1 / 2
      · refine hG.continuousAt.congr ?_
        filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
          (gt_mem_nhds hy)] with y hy'
        exact (p1tcGs_Z2 (le_of_lt hy')).symm
      · refine hB.continuousAt.congr ?_
        filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
          (lt_mem_nhds (by linarith [not_lt.1 hy] : 0 < p1nsHt y₀))] with y hy'
        exact (p1tcGs_high ha (le_of_lt hy')).symm
    refine key.congr (Eventually.of_forall fun y => ?_)
    change _ = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
      (p1tcGs a η (Sum.inr y))
    rw [tangentCoordChange_self (mem_extChartAt_source _)]

theorem p1tcGs_matching (ha : a ∈ t4kΛ) (hm : IsMatchingSection chain3.X η) :
    IsMatchingSection twoSpheres (p1tcGs a η) := by
  have e : p1tcGs a η (Sum.inl (pt 2)) = p1tcGs a η (Sum.inr (pt 2)) := by
    rw [p1tcGs_high ha (by rw [p1nsHt_pt2]; norm_num)]
    have := p1ccZA_matching hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) (mem_singleton _)
    rw [p1ccZA_inr_pt2] at this
    exact this
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [e, e.symm]

end Gs

/-! ## 4. The gluing as an sc-smooth map -/

section Glue

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)

lemma p1tc1_isRep_sub {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q]
    [IsManifold 𝓘(ℝ, E2) ∞ Q] {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
    {A : SectionAtlas (E := E2) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {F G : Section E2 X} {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := A) F v) (hw : IsRep (A := A) G w) : IsRep (A := A) (F - G) (v - w) := by
  have h := IsRep.add hv (IsRep.smul hw (-1))
  have e1 : v - w = v + (-1 : ℝ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : F - G = F + (-1 : ℝ) • G := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e1, e2]; exact h

/-- The transfer from `S²` to the ghost sphere of the nodal sphere, with a cut-off `φ`. -/
theorem p1tc1_exists_inr (As : SectionAtlas (E := E2) sphere3 ncMU) (h1 : ∀ j, C.A.s0 j = 1)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) :
    ∃ T : ScOperator (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono)
        (blocks (p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C)) C.δ C.h0 C.hmono),
      ∀ (ξ : S2 → E2) (v : (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono) 0),
        IsRep (A := p1nsCst E2 As) ξ v →
        IsRep (A := p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C))
          (Sum.elim (fun _ => (0 : E2)) fun y => φ y • ξ y : Section E2 twoSpheres) (T 0 v) := by
  obtain ⟨T, hT⟩ := t4kk_transIn_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) false φ hφ
  refine ⟨(p1nseMt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh) (contMDiff_p1nsCut _ _)
    fun _ h => p1ccTh_zero (by linarith)).comp T, fun ξ v hv => ?_⟩
  refine p1ns_isRep_congr ?_ (p1nseMt_isRep (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (θ := p1ccTh)
    (contMDiff_p1nsCut _ _) (fun _ h => p1ccTh_zero (by linarith)) (p1cc_s0A1 h1)
    (fun _ h => p1ccTh_one h) (hT ξ v hv))
  funext x
  rcases x with y | y
  · change p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (0 : E2) = 0
    rw [map_zero, smul_zero]
  · rfl

/-- The blocks of the atlas of the first node. -/
abbrev p1tcBl : ScBanach :=
  blocks (p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C)) C.δ C.h0 C.hmono

include hσ h1 in
/-- **The gluing at the node of the two ghost spheres is sc-smooth.** -/
theorem p1tc1_exists_glue {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ G : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 → (p1ccE1 C) 0,
        IsScSmooth (famDom (ntEuSc C) B) G ∧
        ∀ q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0, q.1 ∈ B →
          p1ccEt1 C (G q) = p1tcGs q.1 (ntocEta C q.2) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  have n1 := p1ccHi_near (lo := 0) (hi := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := p1tc1_exists_inr C As h1 (p1ccHi 0 (1 / 4)) n1
  obtain ⟨W, hW⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA1E C) C.δ C.h0
    C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) (p1nsCst_glueCharts (p1csA1_glueCharts C))
    false (p1ccHi (1 / 4) (1 / 2)) (p1ccHi_near (by norm_num) (by norm_num))
  obtain ⟨R, hR⟩ := p1cc_exists_rot As C.δ C.h0 C.hmono
  obtain ⟨B, hBo, haB, hBΛ, Z, hZ, hZr⟩ := p1tc1_exists_gFam (p1nsCst E2 As) C.δ C.h0 C.hmono
    (p1csA2E C) C.δ C.h0 C.hmono (p1nsCst_isStdNeck (p1csA2_isStdNeck C))
    (p1nsCst_glueCharts (p1csA2_glueCharts C)) ha₀
  have hopen : IsOpen (famDom (ntEuSc C) B) := hBo.preimage continuous_fst
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  set F₁ : ℂ → ScOperator (ntEuSc C) (p1tcBl C) := fun a =>
    (T.comp R).comp ((Z a).comp ((p1csOp2 C).comp (p1ccIn C))) with hF₁
  set F₂ : ScOperator (ntEuSc C) (p1tcBl C) := T.comp (W.comp ((p1csOp1 C).comp (p1ccIn C)))
  set F₀ : ScOperator (ntEuSc C) (p1tcBl C) := (p1ccTrA C).comp (p1ccIn C)
  have s1 : IsScSmooth (famDom (ntEuSc C) B) (famMap F₁) := fun n =>
    ((hZ n).sandwich (T.comp R) _).isSck hBo
  have hsn := ScBanach.sndOp (ScBanach.const ℂ) (ntEuSc C)
  have s0 : IsScSmooth (famDom (ntEuSc C) B)
      (fun q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 => F₀ 0 q.2) :=
    (F₀.comp (ScBanach.sndOp (ScBanach.const ℂ) (ntEuSc C))).isScSmooth hd
  have s2 : IsScSmooth (famDom (ntEuSc C) B)
      (fun q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 => F₂ 0 q.2) :=
    (F₂.comp (ScBanach.sndOp (ScBanach.const ℂ) (ntEuSc C))).isScSmooth hd
  set f : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 → (p1tcBl C) 0 := fun q =>
    F₀ 0 q.2 + (famMap F₁ q - F₂ 0 q.2) with hf
  have hfs : IsScSmooth (famDom (ntEuSc C) B) f := s0.add hd (s1.sub hd s2)
  have hfr : ∀ q ∈ famDom (ntEuSc C) B,
      IsRep (A := p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C)) (p1tcGs q.1 (ntocEta C q.2)) (f q) := by
    intro q hq
    have ha : (q.1 : ℂ) ∈ t4kΛ := hBΛ hq
    have hs := ntocEta_spec C q.2
    set η := ntocEta C q.2
    have r0 : IsRep (A := p1NAtlas (p1csA1 C) (p1csA1_isStdNeck C)) (p1ccZA η) (F₀ 0 q.2) :=
      p1ccTrA_isRep hs.2.2.1
    have k1 := hZr q.1 hq (((p1csOp2 C).comp (p1ccIn C)) 0 q.2) (p1csZ2 η)
      (p1csOp2_isRep hs.2.2.1) (p1csZ2_continuous hs.1) (p1csZ2_matching hs.2.1)
    have r1 := hT _ _ (hR _ _ k1)
    have k2 := hW (p1csZ1 η) (((p1csOp1 C).comp (p1ccIn C)) 0 q.2) (p1csOp1_isRep hs.2.2.1)
    have r2 := hT _ _ k2
    have e1 : famMap F₁ q = T 0 (R 0 (Z q.1 0 (((p1csOp2 C).comp (p1ccIn C)) 0 q.2))) := rfl
    have e2 : F₂ 0 q.2 = T 0 (W 0 (((p1csOp1 C).comp (p1ccIn C)) 0 q.2)) := rfl
    simp only [hf]
    rw [e1, e2]
    refine p1ns_isRep_congr ?_ (r0.add (p1tc1_isRep_sub r1 r2))
    funext x
    rcases x with y | y
    · change p1ccZA η (Sum.inl y) + ((0 : E2) - 0) = _
      rw [sub_zero, add_zero]; rfl
    · change p1csTh1 y • η (NTSph.comp chain3.k 1 y) +
        (p1ccHi 0 (1 / 4) y • nodeSec_G stdCutoff q.1 (p1csZ2 η) (gwIso_R y) -
          p1ccHi 0 (1 / 4) y • (p1ccHi (1 / 4) (1 / 2) y • (p1csTh1 y •
            η (NTSph.comp chain3.k 1 y)) + (1 - p1ccHi (1 / 4) (1 / 2) y) • _)) =
        p1tcGs q.1 η (Sum.inr y)
      by_cases h4 : 1 / 4 ≤ p1nsHt y
      · rw [p1ccHi_zero (by norm_num) h4, zero_smul, zero_smul, sub_zero, add_zero,
          p1tcGs_high ha (by linarith), p1csTh1_one (by linarith), one_smul]
      · have h4' := not_le.1 h4
        rw [p1ccHi_one (lo := 1 / 4) (by norm_num) h4'.le, one_smul, sub_self, zero_smul, add_zero,
          ← p1tcGs_Z2 (by linarith)]
        by_cases h5 : p1nsHt y ≤ 0
        · rw [p1ccHi_one (by norm_num) h5, one_smul, one_smul]; abel
        · rw [p1tcGs_high ha (not_le.1 h5).le, p1csTh1_one (by linarith [not_le.1 h5]), one_smul,
            sub_self, add_zero]
  have hE : ∀ q ∈ famDom (ntEuSc C) B,
      f q ∈ p1NEu (p1csA1_isStdNeck C) C.δ C.h0 C.hmono := fun q hq => by
    have hs := ntocEta_spec C q.2
    exact (mem_p1NEu_iff _ _ _ _).2 ⟨_, p1tcGs_cont (hBΛ hq) hs.1, p1tcGs_matching (hBΛ hq) hs.2.1,
      hfr q hq, (p1cc_eta_sig hσ q.2).2⟩
  refine ⟨B, hBo, haB, hBΛ,
    scCod (p1n_isScSubspace_Eu (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)) f,
    isScSmooth_scCod _ hopen hfs hE, fun q hq => ?_⟩
  refine p1NEta_eq _ _ _ _ _ (p1tcGs_cont (hBΛ hq) (ntocEta_spec C q.2).1) ?_
  rw [scCod_val _ (hE q hq)]
  exact hfr q hq

/-- **The maps of the glued section**: `u_A` on the main sphere, `⊕_{a}(u_B, u_C)` on the ghost. -/
theorem p1tc1_pre_Gs (a : ℂ) (x : (ntEuSc C) 0) (p : twoSpheres.S) :
    p1NPre p1NLoc (p1tcGs a (ntocEta C x)) p = p1cgGl01 (p1ccUx x) stdCutoff a p := by
  rcases p with y | y
  · exact (p1ccUx_A x y).symm
  · change p1NLoc.ex ⟨pt 2, p1tcGs a (ntocEta C x) (Sum.inr y)⟩ = _
    rw [p1cc_ex_pt2, p1tcGs_inr]
    exact (p1cg01_neck (p1cgRead_loc _) stdCutoff a y).symm

end Glue

end GWMemoir
