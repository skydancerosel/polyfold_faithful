import GWMemoir.GwIsoScOp

/-!
# A smooth section of `sphereNode` moved by the involution in `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 (smooth sections lie
in `H^{3,δ₀}_c(S, u*TQ)` for `δ₀ < 2π`), and Definition 3.11 (the action of the automorphism
group on the sections), for the sphere with one nodal pair `{e₂, -e₂}` and `R : z ↦ 1/z`.

* `gwIso2_exists_atlas`: the `R`-symmetric atlas of `GWMemoir.GwIsoScAtlas`, recording that its
  neck charts are the stereographic charts `σ_s` with `s₀ = 0` (`gwIso2_IsStd`);
* `gwIso2_neckRep_eq`, `gwIso2_memH_neckRep`: at a nodal point the neck representative of a
  smooth section is `χ(s) ℓ(f(e^{-2π(s+it)}) - f(0))`, `f = ξ ∘ σ_s⁻¹`, which lies in `H^{k,δ}`
  for every `δ < 2π` (the analogue of `memH_neckRep` at the self-node);
* `gwIso2_smoothBlocks`, `gwIso2_isRep_smoothBlocks`, **`gwIso2_smoothBlocks_mem`**: the local
  representatives of a smooth section with matching values lie in `H^{3,δ₀}_c` for `δ₀ < 2π`;
* **`gwIso2_witness_moved`**: for `ξ(y) = y₁ e`, `e ≠ 0`, the representatives `v ≠ 0` of `ξ`
  satisfy `T v = -v ≠ v`, `T` the action of `R` (`gwIso_Tlvl`): the action of `ℤ/2` on
  `H^{3,δ₀}_c` is not trivial.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The symmetric atlas with stereographic neck charts -/

lemma gwIso2_hol_std (j : Fin 2) : ∃ s : ℝ, ∃ hs : s ^ 2 = 1, gwIso_hol j = holChart s hs := by
  fin_cases j
  · exact ⟨-1, by norm_num, rfl⟩
  · exact ⟨1, by norm_num, rfl⟩

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E}

/-- The neck charts of `A` are stereographic charts `σ_s` of `S²`, with `s₀ = 0`. -/
def gwIso2_IsStd (A : SectionAtlas (E := E) sphereNode u) : Prop :=
  ∀ j, (∃ s : ℝ, ∃ hs : s ^ 2 = 1, A.hol j = holChart s hs) ∧ A.s0 j = 0

variable (u) in
/-- **Witness**: the atlas of `gwIso_exists_atlas`, with its neck charts recorded. -/
theorem gwIso2_exists_atlas : ∃ A : SectionAtlas (E := E) sphereNode u,
    A.nn = 2 ∧ Nonempty (gwIso_Sym A) ∧ gwIso2_IsStd A := by
  obtain ⟨n, c, ε, hε, hav, hcov⟩ := gwIso_exists_discs
  have hcover : ∀ y : S2, (∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = sphereNode.discPt (Fin.append c (fun a => gwIso_R (c a)) i) (Fin.append ε ε i) p) ∨
      ∃ j : Fin 2, y = gwIso_node j ∨ ∃ p : ℝ × ℝ, (0 : ℝ) + 1 ≤ p.1 ∧
        y = sphereNode.polar (gwIso_hol j) p := by
    intro y
    by_cases hyK : y ∈ ⋃ j, gwIso_Ox j
    · right
      obtain ⟨j, hyO⟩ := mem_iUnion.1 hyK
      refine ⟨j, ?_⟩
      obtain ⟨hys, hyb⟩ := hyO
      have hyb' : ‖gwIso_hol j y‖ < Real.exp (-2 * Real.pi * (0 + 1)) := mem_ball_zero_iff.1 hyb
      rcases sphereNode.eq_or_polar_of_small (gwIso_isHol j) _ hys hyb' with h | ⟨p, hp, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp.le, h⟩
    · left
      obtain ⟨i, p, hp, h⟩ := hcov y hyK
      have e1 : Fin.append c (fun a => gwIso_R (c a)) (Fin.castAdd n i) = c i :=
        Fin.append_left _ _ _
      have e2 : Fin.append ε ε (Fin.castAdd n i) = ε i := Fin.append_left _ _ _
      exact ⟨Fin.castAdd n i, p, hp,
        h.trans (congrArg₂ (fun (z : S2) (r : ℝ) => sphereNode.discPt z r p) e1.symm e2.symm)⟩
  let A : SectionAtlas (E := E) sphereNode u := {
    nd := n + n
    center := Fin.append c (fun a => gwIso_R (c a))
    ε := Fin.append ε ε
    ε_pos := gwIso_append_pos hε
    disc_chart := fun i p _ => ⟨Set.eq_univ_iff_forall.1 (S2_target _) _, gwIso_src _ _⟩
    disc_avoid := fun i p hp q hq hmem => gwIso_append_avoid hav i p hp ⟨q, hq, hmem⟩
    nn := 2
    node := gwIso_node
    hol := gwIso_hol
    s0 := fun _ => 0
    isHol := gwIso_isHol
    neck_chart := fun j p _ => ⟨by fin_cases j <;> exact mem_univ _, gwIso_src _ _⟩
    node_nodal := fun j => ⟨s(pt 2, -pt 2), rfl, by
      fin_cases j
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _⟩
    nodal_node := fun q hq x hx => by
      rw [show q = s(pt 2, -pt 2) from hq] at hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    cover := hcover }
  refine ⟨A, rfl, ⟨{
    πd := Fin.append (Fin.natAdd n) (Fin.castAdd n)
    πd_πd := gwIso_append_inv
    center_π := gwIso_append_R c
    ε_π := gwIso_append_same ε
    πn := Fin.rev
    πn_πn := Fin.rev_rev
    node_π := gwIso_node_rev
    s0_π := fun _ => rfl
    polar_π := fun j p _ => gwIso_polar_rev j p }⟩, fun j => ⟨gwIso2_hol_std j, rfl⟩⟩

end Atlas

/-! ## 2. The representatives of a smooth section -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (hA : gwIso2_IsStd A)
variable {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)

omit [FiniteDimensional ℝ E] in
lemma gwIso2_hol_symm_zero (j : Fin A.nn) : (A.hol j).symm 0 = A.node j := by
  obtain ⟨hs, h0, -⟩ := A.isHol j
  rw [← h0]; exact (A.hol j).left_inv hs

variable (A ξ) in
/-- The function on `ℂ` whose composition with the polar coordinates is the neck representative:
`w ↦ χ(-log|w|/2π) ℓ(ξ(σ⁻¹ w) - ξ(σ⁻¹ 0))`. -/
def gwIso2_neckH (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) : ℂ → ℝ :=
  nodeSec_neckH (ξ ∘ (A.hol j).symm) (crdL k)

include hA in
/-- **The neck representative at the self-node** is `H ∘ ePol 0`. -/
lemma gwIso2_neckRep_eq (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    neckRep A j k ξ = gwIso2_neckH A ξ j k ∘ ePol 0 := by
  funext p
  simp only [neckRep, neckConst, gwIso_tcc, comp_apply, gwIso2_neckH, nodeSec_neckH, ePol,
    (hA j).2]
  rw [nodeSec_rho_expPolar, crdL_apply, map_sub]
  change _ = Real.smoothTransition (p.1 + 0) * (crd k (ξ ((A.hol j).symm
    (expPolar (p.1 + 0, p.2)))) - crd k (ξ ((A.hol j).symm 0)))
  rw [gwIso2_hol_symm_zero, add_zero]
  rfl

include hA hξ in
lemma gwIso2_neckCls (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    NeckCls (Real.exp (-2 * Real.pi * 0)) (gwIso2_neckH A ξ j k) := by
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hA j
  rw [mul_zero, Real.exp_zero]
  have e : ξ ∘ (A.hol j).symm = ξ ∘ (holChart s hs).symm :=
    congrArg (fun φ : OpenPartialHomeomorph S2 ℂ => ξ ∘ φ.symm) hh
  have hf : ContDiff ℝ ∞ (ξ ∘ (A.hol j).symm) := e ▸ nodeSec_contDiff_chart hξ s hs
  exact nodeSec_neckCls hf (crdL k)

include hA hξ in
/-- **Decay at the self-node**: the neck representative of a smooth section lies in `H^{k,δ}` for
every `δ < 2π` (the analogue of `memH_neckRep`). -/
theorem gwIso2_memH_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (k' : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) : MemH k' δ (neckRep A j k ξ) := by
  rw [gwIso2_neckRep_eq hA]; exact memH_comp_ePol (gwIso2_neckCls hA hξ j k) k' hδ

include hA hξ in
theorem gwIso2_memLp_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    MemLp (neckRep A j k ξ) 2 cyl := by
  rw [gwIso2_neckRep_eq hA]; exact memLp_comp_ePol (gwIso2_neckCls hA hξ j k)

include hA hξ in
lemma gwIso2_continuous_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    Continuous (neckRep A j k ξ) := by
  rw [gwIso2_neckRep_eq hA]
  exact (gwIso2_neckCls hA hξ j k).smooth.continuous.comp (contDiff_ePol 0).continuous

variable (A ξ) in
/-- The disc representative `β · e_k*(ξ ∘ discPt)` of a section of `sphereNode`. -/
def gwIso2_secDisc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  discCut p * crd k (ξ (sphereNode.discPt (A.center i) (A.ε i) p))

include hξ in
lemma gwIso2_contDiff_secDisc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (gwIso2_secDisc A ξ i k) :=
  contDiff_discCut.mul ((crdL k).contDiff.comp (contMDiff_iff_contDiff.1
    (hξ.comp (contMDiff_discPt (X := sphereNode) S2_target _ _))))

lemma gwIso2_tsupport_secDisc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    tsupport (gwIso2_secDisc A ξ i k) ⊆ closedDisc :=
  (tsupport_mul_subset_left).trans tsupport_discCut

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : δ 0 < 2 * Real.pi)

/-- The neck block `β (v - c) ∈ H^{3,δ₀}` of a smooth section, for `δ₀ < 2π`. -/
def gwIso2_neckHv (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    H 3 (Neck.δ_nonneg δ h0 hmono 0) :=
  (⟨(gwIso2_memLp_neckRep hA hξ j k).toLp _,
    mem_Hsub_toLp _ (gwIso2_memLp_neckRep hA hξ j k) (gwIso2_memH_neckRep hA hξ j k 3 hδ)⟩ :
      Hsub 3 _)

/-- The level-`0` blocks of a smooth section of `sphereNode`, for `δ₀ < 2π`. -/
def gwIso2_smoothBlocks : (blocks A δ h0 hmono) 0 :=
  (fun ik => toHdisc (gwIso2_contDiff_secDisc hξ ik.1 ik.2) (gwIso2_tsupport_secDisc ik.1 ik.2)
      (3 + 0) (Neck.δ_nonneg δ h0 hmono 0),
    fun jk => (crd jk.2 (ξ (A.node jk.1)), gwIso2_neckHv hA hξ δ h0 hmono hδ jk.1 jk.2))

theorem gwIso2_isRep_smoothBlocks :
    IsRep (A := A) ξ (gwIso2_smoothBlocks hA hξ δ h0 hmono hδ) := by
  refine ⟨fun i k => ?_, fun j k => ⟨rfl, ?_⟩⟩
  · refine (val_toHdisc (gwIso2_contDiff_secDisc hξ i k) (gwIso2_tsupport_secDisc i k) _ _).trans
      (Eventually.of_forall fun p => ?_)
    simp only [gwIso2_secDisc, discRep, gwIso_tcc]
  · exact (gwIso2_memLp_neckRep hA hξ j k).coeFn_toLp

omit [FiniteDimensional ℝ E] in
lemma gwIso2_isMatching {η : S2 → E} (hm : η (pt 2) = η (-pt 2)) :
    IsMatchingSection sphereNode η := fun x y hxy => by
  rcases Sym2.eq_iff.1 (show s(x, y) = s(pt 2, -pt 2) from hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hm
  · exact hm.symm

/-- **Smooth sections with matching values lie in `H^{3,δ₀}_c` at the self-node**, `δ₀ < 2π`
(Memoir p. 66). -/
theorem gwIso2_smoothBlocks_mem (hm : ξ (pt 2) = ξ (-pt 2)) :
    gwIso2_smoothBlocks hA hξ δ h0 hmono hδ ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ ⟨ξ, fun x => by
    simp only [gwIso_tcc]; exact hξ.continuous.continuousAt, gwIso2_isMatching hm,
    gwIso2_isRep_smoothBlocks hA hξ δ h0 hmono hδ⟩

end Smooth

/-! ## 3. A vector moved by the action -/

section Moved

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gwIso2_eta_R_apply (e : E) (y : S2) :
    gwIso_eta e (gwIso_R y) = (-1 : ℝ) • gwIso_eta e y := by
  change ((gwIso_R y : S2) : E3) 1 • e = (-1 : ℝ) • ((y : E3) 1 • e)
  rw [gwIso_R_coe, gwIso_L_apply, (gwIso_Lfun_apply _).2.1, smul_smul, neg_one_mul]

lemma gwIso2_eta_R (e : E) : gwIso_pull (gwIso_eta e) = (-1 : ℝ) • gwIso_eta e :=
  funext fun y => gwIso2_eta_R_apply e y

lemma gwIso2_expPolar_im : (expPolar ((1 : ℝ) + 0, 1 / 4)).im ≠ 0 := by
  have hz : (-2 * Real.pi * ((((1 : ℝ) + 0 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I)).im =
      -(Real.pi / 2) := by
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.add_re]
    norm_num; ring
  rw [expPolar, Complex.exp_im]
  change Real.exp _ * Real.sin (-2 * Real.pi * ((((1 : ℝ) + 0 : ℝ) : ℂ) +
    ((1 / 4 : ℝ) : ℂ) * Complex.I)).im ≠ 0
  rw [hz, Real.sin_neg, Real.sin_pi_div_two]
  exact mul_ne_zero (Real.exp_pos _).ne' (by norm_num)

lemma gwIso2_eta_node {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (e : E)
    (j : Fin A.nn) : gwIso_eta e (A.node j) = 0 := by
  obtain ⟨q, hq, hx⟩ := A.node_nodal j
  rw [show q = s(pt 2, -pt 2) from hq] at hx
  rcases Sym2.mem_iff.1 hx with h | h
  · rw [h]; simp [gwIso_eta, pt]
  · rw [h]; simp [gwIso_eta, pt]

/-- **Witness: the action of `ℤ/2` on `H^{3,δ₀}_c` at the self-node is not trivial.** For
`ξ(y) = y₁ e`, `e ≠ 0` (smooth, with matching values `0` at `±e₂`, and `ξ ∘ R = -ξ`), the
representatives `v ≠ 0` of `ξ` in `H^{3,δ₀}_c`, `δ₀ < 2π`, satisfy `T v = -v ≠ v`. -/
theorem gwIso2_witness_moved (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), δ 0 < 2 * Real.pi →
        ∃ v ∈ sectionSpace A δ h0 hmono, v ≠ 0 ∧ gwIso_Tlvl A S δ h0 hmono 0 v = -v ∧
          gwIso_Tlvl A S δ h0 hmono 0 v ≠ v := by
  obtain ⟨A, hnn, ⟨S⟩, hA⟩ := gwIso2_exists_atlas (E := E) u
  obtain ⟨hξ, hm⟩ := gwIso_mem_sec_iff.1 (gwIso_eta_mem e)
  refine ⟨A, S, fun δ h0 hmono hδ => ?_⟩
  have hrep := gwIso2_isRep_smoothBlocks hA hξ δ h0 hmono hδ
  set v := gwIso2_smoothBlocks hA hξ δ h0 hmono hδ
  have hT : gwIso_Tlvl A S δ h0 hmono 0 v = -v := by
    have h1 := gwIso_isRep_pull (S := S) hrep
    rw [gwIso2_eta_R] at h1
    rw [gwIso_isRep_unique h1 (hrep.smul (-1)), neg_one_smul]
  have hv0 : v ≠ 0 := by
    intro h0v
    obtain ⟨k, hk⟩ : ∃ k, crd k e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine he ((Module.finBasis ℝ E).ext_elem fun k => ?_)
      simp only [map_zero]
      exact hcon k
    have j : Fin A.nn := hnn ▸ (0 : Fin 2)
    have h1 : neckRep A j k (gwIso_eta e) =ᵐ[cyl] 0 := by
      refine (hrep.2 j k).2.symm.trans ?_
      rw [h0v]
      exact val_zero_ae
    have hle : (volume : Measure (ℝ × ℝ)).restrict openStrip ≤ cyl := by
      rw [cyl_eq_vol_restrict]; exact Measure.restrict_mono openStrip_sub le_rfl
    have h2 := h1.filter_mono (ae_mono hle)
    have h3 := Measure.eqOn_open_of_ae_eq h2 (isOpen_univ.prod isOpen_Ioo)
      (gwIso2_continuous_neckRep hA hξ j k).continuousOn continuousOn_const
    have h4 := h3 (show ((1 : ℝ), (1 / 4 : ℝ)) ∈ openStrip from
      ⟨mem_univ _, by norm_num, by norm_num⟩)
    rw [gwIso2_neckRep_eq hA] at h4
    obtain ⟨⟨s, hs, hh⟩, -⟩ := hA j
    set w : ℂ := expPolar ((1 : ℝ) + 0, 1 / 4) with hw
    set y0 : S2 := (A.hol j).symm w with hy0def
    have hy : (y0 : E3) 1 = -2 * s * w.im / (Complex.normSq w + 1) :=
      (congrArg (fun φ : OpenPartialHomeomorph S2 ℂ => ((φ.symm w : S2) : E3) 1) hh).trans
        (stereoCInv_apply s _).2.1
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hn : Complex.normSq w + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos).ne'
    have hy0 : (y0 : E3) 1 ≠ 0 := by
      rw [hy]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) gwIso2_expPolar_im) hn
    change nodeSec_rho w * crdL k (gwIso_eta e y0 - gwIso_eta e ((A.hol j).symm 0)) = 0 at h4
    rw [hw, nodeSec_rho_expPolar, gwIso2_hol_symm_zero, gwIso2_eta_node,
      Real.smoothTransition.one_of_one_le (by norm_num), one_mul, sub_zero, crdL_apply] at h4
    change crd k ((y0 : E3) 1 • e) = 0 at h4
    rw [map_smul, smul_eq_mul] at h4
    exact mul_ne_zero hy0 hk h4
  refine ⟨v, gwIso2_smoothBlocks_mem hA hξ δ h0 hmono hδ hm, hv0, hT, fun h => hv0 ?_⟩
  have h2 : -v = v := hT.symm.trans h
  have h3 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel v
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

end Moved

end GWMemoir
