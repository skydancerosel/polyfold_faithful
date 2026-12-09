import GWMemoir.Torus4ZV2
import GWMemoir.NcNeckZeroRep

/-!
# The hat gluing of single forms on `12 | 34`, VI: `K_a` represents `κ`; (4.18) on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (pp. 84, 116).

* `zv_kap_rep`: the commutator term `K_a v` (`glKL`) of a representative `v` of a matching
  section `η` represents the form `κ` of `GWMemoir.Torus4ZV2`, with `c = η(pt₂)` and `c'` the
  constant of the trace term (`zvC`);
* `zv_mdiff_side`: a continuous section with a representative is differentiable off the nodes and
  the seams `t ∈ ℤ` of the neck charts;
* `zv_push_null`, `zv_isFormRep_congr`: smooth images of null sets are null in the disc charts of
  the sphere atlas, and forms equal off such sets have the same representatives;
* `zv_G_eq`: the glued section is `G = b_a η₁ + (1 - b_a) η₂ ∘ I_a` on all of `S²`;
* **`zv_hat_pt`**: where `η` is differentiable on both sides, the hat gluing of `π^{0,1} dη + κ`
  is `π^{0,1} d(e + G ∘ M_{c(a)}⁻¹)`, the product rule for `G` and `zv_kap_glue`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Neck (isCutoff_stdCutoff kG1 kG2 kG4 kG6 shH reflH)

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "st" => Real.smoothTransition

/-- The constant `c'` of the trace term of `K_a η`, as a vector. -/
def zvC (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (a : ℂ) (v : (blocks A δ h0 hmono) 0) : E :=
  (Module.finBasis ℝ E).equivFun.symm fun k =>
    glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v

lemma crd_zvC (v : (blocks A δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E)) :
    crd k (zvC A δ h0 hmono a v) =
      glC δ h0 hmono (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k v := by
  change (Module.finBasis ℝ E).equivFun ((Module.finBasis ℝ E).equivFun.symm _) k = _
  rw [LinearEquiv.apply_symm_apply]

lemma zv_neckRep_x (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (k : Fin (Module.finrank ℝ E))
    (η : Section E twoSpheres) :
    neckRep A (glNodeX A) k η = fun p => st p.1 *
      (crd k (η (Sum.inl (zyPS (p.1 + 1, p.2)))) - crd k (η (Sum.inl (pt 2)))) := by
  funext p
  simp only [neckRep, neckConst, h1, hA (glNodeX A), saU_node_x, tcc_const]
  rfl

lemma zv_neckRep_y (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (k : Fin (Module.finrank ℝ E))
    (η : Section E twoSpheres) :
    neckRep A (glNodeY A) k η = fun p => st p.1 *
      (crd k (η (Sum.inr (zyPS (p.1 + 1, p.2)))) - crd k (η (Sum.inr (pt 2)))) := by
  funext p
  simp only [neckRep, neckConst, h1, hA (glNodeY A), saU_node_y, tcc_const]
  rfl

/-- The neck reading `β⁺(s) e_k^*(η(ι σ(s + 1, t)) - c)`. -/
def zvRN (ι : S2 → S22) (k : Fin (Module.finrank ℝ E)) (η : Section E twoSpheres) (c : E)
    (x : ℝ × ℝ) : ℝ :=
  st x.1 * (crd k (η (ι (zyPS (x.1 + 1, x.2)))) - crd k c)

lemma zvRN_per (ι : S2 → S22) (k : Fin (Module.finrank ℝ E)) (η : Section E twoSpheres) (c : E)
    (s t : ℝ) (n : ℤ) : zvRN ι k η c (s, t + n) = zvRN ι k η c (s, t) := by
  simp only [zvRN, zyPS_add_int]

lemma zv_dβa_mid {R u : ℝ} (h : dβa stdCutoff R u ≠ 0) : R / 2 - 2 ≤ u ∧ u ≤ R / 2 + 2 := by
  by_contra hc
  exact h (dβa_eq_zero isCutoff_stdCutoff fun hm => hc hm)

/-- **`K_a v` represents `κ`** when `v` represents a matching section `η`, on an atlas with the
standard neck charts, the shifts `s₀ = 1` and the gluing charts, for `R/2 ≥ σ + 3`. -/
theorem zv_kap_rep (ha : a ∈ t4kΛ) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2) {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    (J₀ : E →L[ℝ] E) :
    IsFormRep (zvKap J₀ a η (η (Sum.inl (pt 2))) (zvC A δ h0 hmono a v))
      ((fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 v)) := by
  have hR4 : 4 ≤ glLength a / 2 := by linarith [saSig_one hG]
  have hst : ∀ x : ℝ, 1 ≤ x → st x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  set X := glKL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 v
  set κ := zvKap J₀ a η (η (Sum.inl (pt 2))) (zvC A δ h0 hmono a v)
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (Fin.pos k)
    have e1 := val_fibre_toBase 1 X (i, d, k)
    change (H.val (((fibreBlocks A δ h0 hmono).toBase 1 X).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e1, glKL_fst]
    filter_upwards [val_zero_ae (k := 2 + (0 + 1)) (hd := Neck.δ_nonneg δ h0 hmono (0 + 1))]
      with p hp
    change (H.val (0 : H (2 + (0 + 1)) (Neck.δ_nonneg δ h0 hmono (0 + 1))) : ℝ × ℝ → ℝ) p = _
    rw [hp]
    simp only [formDiscRep, Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · have hκ := zv_kap_disc ha hA h1 hG hR J₀ η (η (Sum.inl (pt 2))) (zvC A δ h0 hmono a v) i
        (zv_mem_zvD_of_discCut hc)
      rw [zv_formAt_zero hκ]; simp
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  have hxy := glNodeX_ne_glNodeY A
  set c := η (Sum.inl (pt 2)) with hcdef
  have hcy : η (Sum.inr (pt 2)) = c := (hm _ _ (Set.mem_singleton _)).symm
  set C := glC δ h0 hmono R ϑ (glNodeX A) (glNodeY A) 0 k v with hCdef
  set fP := zvRN Sum.inl k η c with hfP
  set fN := zvRN Sum.inr k η c with hfN
  have hFx : (H.val (v.2 (glNodeX A, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fP := by
    have := (hr.2 (glNodeX A) k).2
    rw [zv_neckRep_x hA h1] at this
    exact this
  have hFy : (H.val (v.2 (glNodeY A, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fN := by
    have := (hr.2 (glNodeY A) k).2
    rw [zv_neckRep_y hA h1, hcy] at this
    exact this
  have hWN : (valCLM _ _ (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => fN (R - x.1, ϑ - x.2) :=
    zy_val_reflH hFy (zvRN_per _ _ _ _) R ϑ
  have hper : ∀ (F G K : ℝ → ℝ), ∀ s t (n : ℤ),
      (fun x : ℝ × ℝ => kq stdCutoff R F x.1 * fP x + kq stdCutoff R G x.1 * fN (R - x.1, ϑ - x.2) +
        C * kq stdCutoff R K x.1) (s, t + n) =
      (fun x : ℝ × ℝ => kq stdCutoff R F x.1 * fP x + kq stdCutoff R G x.1 * fN (R - x.1, ϑ - x.2) +
        C * kq stdCutoff R K x.1) (s, t) := fun F G K s t n => by
    have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [e, hfP, hfN, zvRN_per]
  have hK : ∀ (F G K : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG' : ContDiff ℝ ∞ G)
      (hK : ContDiff ℝ ∞ K),
      (valCLM _ _ (glMulW δ h0 hmono isCutoff_stdCutoff R 0 F hF
          (glWP δ h0 hmono (glNodeX A) 0 k v) +
        glMulW δ h0 hmono isCutoff_stdCutoff R 0 G hG' (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) +
        C • glTestW δ h0 hmono isCutoff_stdCutoff R 0 K hK) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x : ℝ × ℝ => kq stdCutoff R F x.1 * fP x + kq stdCutoff R G x.1 * fN (R - x.1, ϑ - x.2) +
        C * kq stdCutoff R K x.1 := fun F G K hF hG' hK => by
    filter_upwards [val_glMulW_add (hβ := isCutoff_stdCutoff) (R := R) F G K hF hG' hK
      (glWP δ h0 hmono (glNodeX A) 0 k v) (glWN δ h0 hmono R ϑ (glNodeY A) 0 k v) C, hFx, hWN]
      with x e1 e2 e3
    have e2' : (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (glWP δ h0 hmono (glNodeX A) 0 k v) :
        ℝ × ℝ → ℝ) x = fP x := e2
    rw [e1, e2', e3]
  rcases sa_neck_cases hG j with rfl | rfl
  · have hKP := hK kG1 kG2 F4 Neck.contDiff_kG1 Neck.contDiff_kG2 Neck.contDiff_F4
    rw [← glKP_apply] at hKP
    have hsh := zy_val_shH (u := glCast δ h0 hmono 0
      (glKP δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k v)) hKP
      (hper kG1 kG2 F4) 1 0
    have e1 := val_fibreNeck_toBase δ h0 hmono 1 X (glNodeX A, k)
    change (H.val (((fibreBlocks A δ h0 hmono).toBase 1 X).2 (glNodeX A, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e1, glKL_x, h1, zy_neckRep_x hA h1 saU_node_x]
    refine hsh.trans (Eventually.of_forall fun p => ?_)
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [zyR, add_sub_cancel_right, sub_zero]
    rw [zv_kap_read_inl]
    simp only [zvW1, zvP, zvQ, map_add, map_smul, map_sub, smul_eq_mul, crd_zvC, hfP, hfN, zvRN,
      add_sub_cancel_right]
    rw [zyB_PS, zyI_PS ha]
    rw [← hRdef, ← hϑdef, ← hcdef, ← hCdef]
    have e2 : R + 2 - (u + 1, t).1 = R - u + 1 := by simp only; ring
    rw [e2]
    simp only [kq]
    by_cases hd : dβa stdCutoff R u = 0
    · rw [hd]; ring
    · obtain ⟨hl, hu⟩ := zv_dβa_mid hd
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring
  · have hKN := hK kG4 kG1 kG6 Neck.contDiff_kG4 Neck.contDiff_kG1 Neck.contDiff_kG6
    rw [← glKN_apply] at hKN
    have hrf := zy_val_neg (zy_val_reflH (u := glCast δ h0 hmono 0
      (glKN δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k v)) hKN
      (hper kG4 kG1 kG6) (R + 1) ϑ)
    have e1 := val_fibreNeck_toBase δ h0 hmono 1 X (glNodeY A, k)
    change (H.val (((fibreBlocks A δ h0 hmono).toBase 1 X).2 (glNodeY A, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e1, glKL_y hxy, h1, zy_neckRep_y hA h1 saU_node_y]
    refine hrf.trans (Eventually.of_forall fun p => ?_)
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [zyR, add_sub_cancel_right]
    rw [zv_kap_read_inr ha]
    simp only [zvW2, zvP, zvQ, map_add, map_smul, map_sub, map_neg, smul_eq_mul, crd_zvC, hfP,
      hfN, zvRN]
    rw [← hRdef, ← hϑdef, ← hcdef, ← hCdef]
    have e2 : R + 2 - (u + 1) = R - u + 1 := by ring
    have e3 : R + 1 - (u + 1) = R - u := by ring
    have e4 : R - (R - u) = u := by ring
    have e5 : ϑ - (ϑ - t) = t := by ring
    rw [e2, e3, e4, e5, zyB_PS, zyI_PS ha, ← hRdef, ← hϑdef]
    have e6 : R + 2 - (R - u + 1) = u + 1 := by ring
    rw [e6, e5]
    simp only [kq]
    by_cases hd : dβa stdCutoff R (R - u) = 0
    · rw [hd]; ring
    · obtain ⟨hl, hu⟩ := zv_dβa_mid hd
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring

end Rep



section Side

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The seam `t ∈ ℤ` of the polar coordinates. -/
def zvSeam : Set (ℝ × ℝ) := {p | p.2 = 0}

lemma zvSeam_null : volume zvSeam = 0 := by
  have : zvSeam = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext p; simp [zvSeam]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- **A continuous section with a representative is differentiable off the nodes and the
seams** of the neck charts. -/
theorem zv_mdiff_side (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hG : GlueCharts A)
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0} (hc : Continuous η)
    (hr : IsRep η v) (x : S22) (hx2 : zvSide x ≠ pt 2) (hxs : zvSide x ∉ zyPS '' zvSeam) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η x := by
  have hcs : IsContSection (fun _ => q) η := (nodeQ_isContSection_const (q := q) η).2 hc
  rcases A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, hj⟩
  · exact ncNeckZero_mdiff_disc hcs hr i (show p ∈ discD by
      simp only [discD, mem_ofPred_eq]; linarith)
  have hnode : ∀ j', A.node j' = Sum.inl (pt 2) ∨ A.node j' = Sum.inr (pt 2) := fun j' => by
    rcases sa_neck_cases hG j' with rfl | rfl
    · exact Or.inl saU_node_x
    · exact Or.inr saU_node_y
  rcases hj with rfl | ⟨p, hp, rfl⟩
  · exfalso
    rcases hnode j with h | h <;> rw [h] at hx2 <;> exact hx2 rfl
  · set n := ⌊p.2⌋ with hn
    set t := p.2 - n with ht
    have hp2 : p.2 = t + (n : ℝ) := by rw [ht]; ring
    have ht0 : 0 ≤ t := by rw [ht]; exact sub_nonneg.2 (Int.floor_le _)
    have ht1 : t < 1 := by rw [ht]; linarith [Int.lt_floor_add_one p.2]
    have hpol : twoSpheres.polar (A.hol j) p = twoSpheres.polar (A.hol j) (p.1, t) := by
      rw [hA j]
      rcases hnode j with h | h <;> rw [h]
      · rw [zy_polar_inl, zy_polar_inl, show p = (p.1, t + (n : ℝ)) from Prod.ext rfl hp2,
          zyPS_add_int]
      · rw [zy_polar_inr, zy_polar_inr, show p = (p.1, t + (n : ℝ)) from Prod.ext rfl hp2,
          zyPS_add_int]
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hxs
        refine ⟨(p.1, 0), rfl, ?_⟩
        rw [hpol, hA j, h]
        rcases hnode j with e | e <;> rw [e]
        · rfl
        · rfl
    rw [hpol]
    refine ncNeckZero_mdiff_neck hcs hr j ⟨?_, ?_, ?_⟩
    · simp only [h1] at hp ⊢; linarith
    · simpa using htpos
    · simpa using ht1

end Side

section Push

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **Smooth images of null sets are null in the disc charts of `As`.** -/
theorem zv_push_null (g : ℝ × ℝ → S2) (hg : ∀ w, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) g w)
    {W : Set (ℝ × ℝ)} (hW : volume W = 0) (i : Fin As.nd) :
    volume {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈ g '' W} = 0 := by
  have key : ∀ (c : S2) (ε : ℝ), ε ≠ 0 →
      {q | q ∈ zvD ∧ sphere3.discPt c ε q ∈ g '' W} ⊆
        (fun w => placeInv (X := sphere3) c ε (extChartAt 𝓘(ℝ, E2) c (g w))) ''
          (W ∩ {w | g w ∈ (extChartAt 𝓘(ℝ, E2) c).source}) := by
    intro c ε hε q hq
    obtain ⟨hqD, w, hw, hgw⟩ := hq
    have hsrc : g w ∈ (extChartAt 𝓘(ℝ, E2) c).source := by
      rw [hgw]
      exact (extChartAt 𝓘(ℝ, E2) c).map_target (by rw [S2_target]; trivial)
    refine ⟨w, ⟨hw, hsrc⟩, ?_⟩
    beta_reduce
    rw [hgw]
    have e : extChartAt 𝓘(ℝ, E2) c (sphere3.discPt c ε q) = sphere3.place c ε q :=
      PartialEquiv.right_inv _ (by rw [S2_target]; trivial)
    rw [e]
    exact placeInv_place (X := sphere3) c hε q
  have hdiff : ∀ (c : S2) (ε : ℝ) w, g w ∈ (extChartAt 𝓘(ℝ, E2) c).source →
      DifferentiableAt ℝ (fun w => placeInv (X := sphere3) c ε (extChartAt 𝓘(ℝ, E2) c (g w)))
        w := by
    intro c ε w hsrc
    have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) c) (g w) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, E2))])
    have hm := h4.comp w (hg w)
    rw [mdifferentiableAt_iff_differentiableAt] at hm
    exact ((contDiff_placeInv (X := sphere3) c ε).differentiable (by simp) _).comp w hm
  refine measure_mono_null (key (As.center i) (As.ε i) (As.ε_pos i).ne')
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun w hw => (hdiff _ _ w hw.2).differentiableWithinAt)
      (measure_mono_null inter_subset_left hW))

/-- **Forms equal off a set null in the disc charts of `As` have the same representatives.** -/
theorem zv_isFormRep_congr {ξ ξ' : Form E sphere3} (Z : Set S2)
    (hZ : ∀ i, volume {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈ Z} = 0)
    (h : ∀ y, y ∉ Z → ξ y = ξ' y) {w : (fibreBlocks As δs h0s hmonos) 0}
    (hw : IsFormRep (A := As) ξ w) : IsFormRep (A := As) ξ' w := by
  refine ⟨fun i d k => (hw.1 i d k).trans ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  have hnull : ∀ᵐ p ∂cyl, p ∉ {q | q ∈ zvD ∧ sphere3.discPt (As.center i) (As.ε i) q ∈ Z} := by
    rw [cyl_eq_vol_restrict]
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hZ i))
  filter_upwards [hnull] with p hp
  simp only [formDiscRep]
  by_cases hc : discCut p = 0
  · rw [hc, zero_mul, zero_mul]
  · have hpD := zv_mem_zvD_of_discCut hc
    have e : ξ (sphere3.discPt (As.center i) (As.ε i) p) =
        ξ' (sphere3.discPt (As.center i) (As.ε i) p) := h _ fun hZ' => hp ⟨hpD, hZ'⟩
    simp only [formAt, e]

end Push

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- **The product rule** for a function and a section on `S²`. -/
theorem zv_hasMFDerivAt_smul {f : S2 → ℝ} {g : S2 → E} {z : S2} {f' : E2 →L[ℝ] ℝ}
    {g' : E2 →L[ℝ] E} (hf : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ) f z f')
    (hg : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) g z g') :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => f y • g y) z (f z • g' + f'.smulRight (g z)) :=
  ⟨hf.1.smul hg.1, by
    have h := hf.2.smul hg.2
    simp only [mfld_simps, chartAt_self_eq] at h ⊢
    exact h⟩

/-- **The glued section on `S²`**: `b_a η₁ + (1 - b_a) η₂ ∘ I_a`. -/
lemma zv_G_eq (ha : a ∈ t4kΛ) (η : Section E twoSpheres) :
    nodeSec_G stdCutoff a η = fun y =>
      zyB a y • η (Sum.inl y) + (1 - zyB a y) • η (Sum.inr (t4kI a y)) := by
  funext y
  rw [nodeSec_G]
  split_ifs with h1 h2
  · subst h1
    rw [zyB, t4kG_neg]; simp
  · have hy : y = pt 2 := (nodeSa_chi_eq_zero_iff h1).1 h2
    subst hy
    rw [zyB, t4kG_pt2, t4kI_pt2 ha]; simp
  · have hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart y) = zyB a y := (t4kG_of h1).symm
    have hI : nodeU_chart.symm (nodeSa_c a / nodeU_chart y) = t4kI a y := (t4kI_of ha h1 h2).symm
    rw [hb, hI]

lemma zv_projF_congr {J₀ : E →L[ℝ] E} {ξ ξ' : Form E sphere3} {z : S2} (h : ξ z = ξ' z) :
    projF J₀ ξ z = projF J₀ ξ' z := by
  change (1 / 2 : ℝ) • (ξ z + J₀.comp ((ξ z).comp (sphere3.j.J z))) =
    (1 / 2 : ℝ) • (ξ' z + J₀.comp ((ξ' z).comp (sphere3.j.J z)))
  rw [h]

/-- The hat gluing of a form on the two spheres before `M_{c(a)}⁻¹`:
`b_a ν₁ + (1 - b_a) I_a^* ν₂`. -/
def zvPhi (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwM (zyB a) (zwSide Sum.inl ν) + zwM (fun z => 1 - zyB a z) (zwPull (t4kI a) (zwSide Sum.inr ν))

lemma zwHat_phi (ν : Form E twoSpheres) : zwHat a ν = zwPull (t4kM a).symm (zvPhi a ν) := rfl

/-- **(4.18) on `S²`, pointwise**: where `η` is differentiable on both sides, the hat gluing of
`π^{0,1} dη + κ` is `π^{0,1} d(b_a η₁ + (1 - b_a) η₂ ∘ I_a)`. -/
theorem zv_phi_pt (ha : a ∈ t4kΛ) (J₀ : E →L[ℝ] E) (η : Section E twoSpheres) (c c' : E)
    (z : S2) (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl z))
    (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (t4kI a z))) :
    zvPhi a (projF J₀ (dForm η) + zvKap J₀ a η c c') z =
      projF J₀ (dForm (X := sphere3) (nodeSec_G stdCutoff a η)) z := by
  have hP : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvP η) z := h1.comp z (zv_mdiff_inl z)
  have hR : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun w => η (Sum.inr w)) (t4kI a z) :=
    h2.comp _ (zv_mdiff_inr _)
  have hI : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z :=
    (t4kI a).contMDiff.mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvQ a η) z := hR.comp z hI
  have hb : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) z :=
    (t4kG_contMDiff _).mdifferentiableAt (by simp)
  set dP : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvP η) z with hdP
  set dQ : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvQ a η) z with hdQ
  set db : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) z with hdb
  have hb1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ) (fun y => 1 - zyB a y) z (-db) := by
    have h : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ) (fun y => 1 - zyB a y) z ((0 : E2 →L[ℝ] ℝ) - db) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ)) (1 : ℝ) z).sub hb.hasMFDerivAt
    exact h.congr_mfderiv (zero_sub db)
  have hG : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (nodeSec_G stdCutoff a η) z
      (zyB a z • dP + db.smulRight (zvP η z) +
        ((1 - zyB a z) • dQ + (-db).smulRight (zvQ a η z))) := by
    rw [zv_G_eq ha]
    exact (zv_hasMFDerivAt_smul hb.hasMFDerivAt hP.hasMFDerivAt).add
      (zv_hasMFDerivAt_smul hb1 hQ.hasMFDerivAt)
  have eG : dForm (X := sphere3) (nodeSec_G stdCutoff a η) z =
      zyB a z • dP + db.smulRight (zvP η z) +
        ((1 - zyB a z) • dQ + (-db).smulRight (zvQ a η z)) := hG.mfderiv
  have eQ : (projF J₀ (dForm (X := sphere3) fun w => η (Sum.inr w)) (t4kI a z)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z) = projF J₀ (dForm (X := sphere3) (zvQ a η)) z := by
    have e1 := congrFun (zqPull_projF (X := sphere3) (N := t4kI a)
      (zr_t4kN_holo _ _ _ _ a) J₀ (dForm fun w => η (Sum.inr w))) z
    have e2 : zqPull (t4kI a) (dForm (X := sphere3) fun w => η (Sum.inr w)) z =
        dForm (X := sphere3) (zvQ a η) z := (mfderiv_comp z hR hI).symm
    change zqPull (t4kI a) (projF J₀ (dForm (X := sphere3) fun w => η (Sum.inr w))) z = _
    rw [e1]
    exact zv_projF_congr e2
  set K1 : Form E sphere3 := projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW1 a η c c')) with hK1
  set K2 : Form E sphere3 := projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW2 a η c c')) with hK2
  set D2 : Form E twoSpheres := projF J₀ (dForm η) with hD2
  have eK : (zwPull (t4kI a) K2 (t4kI a z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z) = K2 z :=
    congrFun (zwPull_I_I ha _) z
  have hglue : zyB a z • K1 z + (1 - zyB a z) • K2 z =
      projF J₀ (zvTen (zyB a) fun y => zvP η y - zvQ a η y) z := zv_kap_glue (a := a) J₀ η c c' z
  refine ContinuousLinearMap.ext fun v => ?_
  set dIv : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z v with hdIv
  set jv : E2 := sphere3.j.J z v with hjv
  have hD1 : D2 (Sum.inl z) v = projF J₀ (dForm (X := sphere3) (zvP η)) z v :=
    congrArg (fun F : E2 →L[ℝ] E => F v) (projF_dForm_inl (J₀ := J₀) η z)
  have hD2 : D2 (Sum.inr (t4kI a z)) dIv = projF J₀ (dForm (X := sphere3) (zvQ a η)) z v := by
    have e := congrArg (fun F : E2 →L[ℝ] E => F dIv) (projF_dForm_inr (J₀ := J₀) η (t4kI a z))
    refine e.trans ?_
    exact congrArg (fun F : E2 →L[ℝ] E => F v) eQ
  have hK : zwPull (t4kI a) K2 (t4kI a z) dIv = K2 z v :=
    congrArg (fun F : E2 →L[ℝ] E => F v) eK
  have hgl : zyB a z • K1 z v + (1 - zyB a z) • K2 z v =
      projF J₀ (zvTen (zyB a) fun y => zvP η y - zvQ a η y) z v :=
    congrArg (fun F : E2 →L[ℝ] E => F v) hglue
  have hR' : projF J₀ (dForm (X := sphere3) (nodeSec_G stdCutoff a η)) z v =
      (1 / 2 : ℝ) • ((zyB a z • dP + db.smulRight (zvP η z) +
        ((1 - zyB a z) • dQ + (-db).smulRight (zvQ a η z))) v +
      J₀ ((zyB a z • dP + db.smulRight (zvP η z) +
        ((1 - zyB a z) • dQ + (-db).smulRight (zvQ a η z))) jv)) :=
    by
      change (1 / 2 : ℝ) • (dForm (X := sphere3) (nodeSec_G stdCutoff a η) z v +
        J₀ (dForm (X := sphere3) (nodeSec_G stdCutoff a η) z jv)) = _
      rw [eG]
  change zyB a z • (D2 (Sum.inl z) v + K1 z v) +
    (1 - zyB a z) • (D2 (Sum.inr (t4kI a z)) dIv + zwPull (t4kI a) K2 (t4kI a z) dIv) = _
  rw [hD1, hD2, hK, hR', smul_add, smul_add, add_add_add_comm, hgl]
  change zyB a z • ((1 / 2 : ℝ) • (dP v + J₀ (dP jv))) +
      (1 - zyB a z) • ((1 / 2 : ℝ) • (dQ v + J₀ (dQ jv))) +
      (1 / 2 : ℝ) • (db v • (zvP η z - zvQ a η z) + J₀ (db jv • (zvP η z - zvQ a η z))) = _
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, map_add, map_smul,
    map_sub, neg_smul, map_neg]
  module

/-- Where `η` is differentiable on both sides, the glued section is differentiable. -/
lemma zv_G_mdiff (ha : a ∈ t4kΛ) (η : Section E twoSpheres) (z : S2)
    (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl z))
    (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (t4kI a z))) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (nodeSec_G stdCutoff a η) z := by
  have hP : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvP η) z := h1.comp z (zv_mdiff_inl z)
  have hI : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z :=
    (t4kI a).contMDiff.mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (zvQ a η) z :=
    (h2.comp _ (zv_mdiff_inr _)).comp z hI
  have hb : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) z :=
    (t4kG_contMDiff _).mdifferentiableAt (by simp)
  set db : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) z with hdb
  have hb1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ) (fun y => 1 - zyB a y) z ((0 : E2 →L[ℝ] ℝ) - db) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ)) (1 : ℝ) z).sub hb.hasMFDerivAt
  rw [zv_G_eq ha]
  exact ((zv_hasMFDerivAt_smul hb.hasMFDerivAt hP.hasMFDerivAt).add
    (zv_hasMFDerivAt_smul hb1 hQ.hasMFDerivAt)).mdifferentiableAt

/-- **(4.18) for single forms, pointwise on `S²`**: where `η` is differentiable on both sides
over `M_{c(a)}⁻¹ y`, the hat gluing of `π^{0,1} dη + κ` at `y` is `π^{0,1} d(e + G ∘ M⁻¹)` at `y`,
`G = b_a η₁ + (1 - b_a) η₂ ∘ I_a` the glued section. -/
theorem zv_hat_pt (ha : a ∈ t4kΛ) (J₀ : E →L[ℝ] E) (η : Section E twoSpheres) (c c' e : E)
    (y : S2) (h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inl ((t4kM a).symm y)))
    (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (Sum.inr (t4kI a ((t4kM a).symm y)))) :
    zwHat a (projF J₀ (dForm η) + zvKap J₀ a η c c') y =
      projF J₀ (dForm (X := sphere3) fun y => e + nodeSec_G stdCutoff a η ((t4kM a).symm y)) y := by
  set z := (t4kM a).symm y with hz
  have hGd := zv_G_mdiff ha η z h1 h2
  have hM : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm y :=
    (t4kM a).symm.contMDiff.mdifferentiableAt (by simp)
  have hf : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
      (fun y => e + nodeSec_G stdCutoff a η ((t4kM a).symm y)) y
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (nodeSec_G stdCutoff a η) z).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm y)) := by
    have h := (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) e y).add
      (hGd.hasMFDerivAt.comp y hM.hasMFDerivAt)
    exact h.congr_mfderiv (zero_add _)
  have edf : dForm (X := sphere3) (fun y => e + nodeSec_G stdCutoff a η ((t4kM a).symm y)) y =
      zqPull (t4kM a).symm (dForm (X := sphere3) (nodeSec_G stdCutoff a η)) y := hf.mfderiv
  have hhol := zr_holo_symm (X := sphere3) (N := t4kM a) (zr_t4kN_holo _ _ _ _ a)
  rw [zwHat_phi]
  change (zvPhi a (projF J₀ (dForm η) + zvKap J₀ a η c c') z).comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a).symm y) = _
  rw [zv_phi_pt ha J₀ η c c' z h1 h2]
  change zqPull (t4kM a).symm (projF J₀ (dForm (X := sphere3) (nodeSec_G stdCutoff a η))) y = _
  have e2 := congrFun (zqPull_projF (X := sphere3) hhol J₀
    (dForm (X := sphere3) (nodeSec_G stdCutoff a η))) y
  exact e2.trans (zv_projF_congr edf.symm)

end Glue

end GWMemoir
