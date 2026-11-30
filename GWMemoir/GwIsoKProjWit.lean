import GWMemoir.GwIsoKProj

/-!
# Witnesses for the splicing projection at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for the
sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`) and `R(z) = 1/z`.

* `gwIsoKW_exists_discs`: finitely many disc charts whose **closed** discs `r² ≤ 1/8` avoid the
  nodal points (scale `ε/2` inside the balls of radius `ε` that avoid them), covering the
  complement of the small discs about `±e₂`;
* **`gwIsoKW_exists_atlas`**: for every `u : S² → E` an atlas of semi-norms on `sphereNode` with
  an `R`-symmetry, the stereographic neck charts at `±e₂` (`gwIso2_IsStd`), and the conditions
  `gwIsoKI_Far` under which `π_a` is defined on all of `H^{3,δ₀}_c`;
* **`gwIsoKW_witness`**: on such an atlas, for every `e ≠ 0`, `δ₀ < 2π` and cut-off, the
  representatives `v ≠ 0` of `ξ(y) = ρ(y₂) y₁ e` (`gwIsoK_xi`) satisfy `T v = -v ≠ v` and
  `π_a v = v`, `π_a(T v) = T v` for every `|a| < a₁`: the image of `π_a` contains points moved by
  the action.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff reflH Phi Van van_of_ae van_reflH)

/-! ## 1. Disc charts with closed discs away from the nodal points -/

lemma gwIsoKW_place_ball (z : S2) {ε : ℝ} (p : ℝ × ℝ) (hε : 0 < ε)
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) :
    sphereNode.place z (ε / 2) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε := by
  rw [gwIso_place, gwIso_extChartAt_self, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hn : ‖sobInv_LE2 (p - (0, 1 / 2))‖ ≤ 1 := by
    have := gwIso_rad_eq p
    nlinarith [norm_nonneg (sobInv_LE2 (p - (0, 1 / 2)))]
  nlinarith

/-- Finitely many disc charts whose closed discs avoid the nodal points, covering the complement
of the small discs about them. -/
lemma gwIsoKW_exists_discs : ∃ (n : ℕ) (c : Fin n → S2) (ε : Fin n → ℝ), (∀ i, 0 < ε i) ∧
    (∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 →
      sphereNode.discPt (c i) (ε i) p ∉ sphereNode.nodalPts) ∧
    ∀ y : S2, y ∉ ⋃ j, gwIso_Ox j → ∃ i, ∃ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 ∧
      y = sphereNode.discPt (c i) (ε i) p := by
  have hOo : ∀ j, IsOpen (gwIso_Ox j) := fun j =>
    (gwIso_hol j).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ j, gwIso_node j ∈ gwIso_Ox j := fun j =>
    ⟨(gwIso_isHol j).1, by
      have h0 : gwIso_hol j (gwIso_node j) = 0 := (gwIso_isHol j).2.1
      rw [mem_preimage, h0]; exact Metric.mem_ball_self (Real.exp_pos _)⟩
  have hK : IsCompact (⋃ j, gwIso_Ox j)ᶜ := (isOpen_iUnion hOo).isClosed_compl.isCompact
  have hKN : ∀ z ∈ (⋃ j, gwIso_Ox j)ᶜ, z ∉ sphereNode.nodalPts := fun z hz hzN => by
    rcases gwIso_mem_nodalPts.1 hzN with h | h
    · exact hz (mem_iUnion.2 ⟨0, h ▸ hxO 0⟩)
    · exact hz (mem_iUnion.2 ⟨1, h ▸ hxO 1⟩)
  have hNc : IsClosed sphereNode.nodalPts := sphereNode.finite_nodalPts.isClosed
  have hW : ∀ z : S2, z ∉ sphereNode.nodalPts → ∃ ε > 0,
      ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
        (extChartAt 𝓘(ℝ, E2) z).symm w ∉ sphereNode.nodalPts := by
    intro z hz
    have hsc : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) z z) :=
      continuousAt_extChartAt_symm z
    have h3 : (extChartAt 𝓘(ℝ, E2) z).symm ⁻¹' sphereNode.nodalPtsᶜ ∈
        𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      refine hsc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hNc.isOpen_compl.mem_nhds hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h3
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose! ε hε hball using hW
  have hUz : ∀ z ∈ (⋃ j, gwIso_Ox j)ᶜ, z ∈ gwIso_ball (ε z / 8) z := fun z hz => by
    have h1 : 0 < ε z / 8 := by have := hε z (hKN z hz); positivity
    rw [gwIso_ball]
    exact mem_inter (mem_extChartAt_source (I := 𝓘(ℝ, E2)) z)
      (mem_preimage.2 (Metric.mem_ball_self h1))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : ((⋃ j, gwIso_Ox j)ᶜ : Set S2) => gwIso_ball (ε z / 8) z)
    (fun z => gwIso_isOpen_ball _ z) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hUz y hy⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1.1, fun i => ε (t.equivFin.symm i).1.1 / 2,
    fun i => by have := hε _ (hKN _ (t.equivFin.symm i).1.2); positivity,
    fun i p hp => hball _ (hKN _ (t.equivFin.symm i).1.2) _
      (gwIsoKW_place_ball _ p (hε _ (hKN _ (t.equivFin.symm i).1.2)) hp), fun y hyK => ?_⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht hyK)
  rw [gwIso_ball] at hyz
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hεz := hε z.1 (hKN z.1 z.2)
  have hεz2 : 0 < ε z.1 / 2 := by positivity
  set w : E2 := (ε z.1 / 2)⁻¹ • (extChartAt 𝓘(ℝ, E2) z.1 y - extChartAt 𝓘(ℝ, E2) z.1 z.1)
    with hw
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz2.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz2]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphereNode.place z.1 (ε z.1 / 2) (w 0, w 1 + 1 / 2) =
        extChartAt 𝓘(ℝ, E2) z.1 y := by
      have e1 : sobInv_LE2 ((w 0, w 1 + 1 / 2) - (0, 1 / 2)) = w := by
        rw [sobInv_LE2_apply]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero,
          add_sub_cancel_right]; exact single_add_single_eq w
      rw [gwIso_place, e1, hw, smul_smul, mul_inv_cancel₀ hεz2.ne', one_smul,
        gwIso_extChartAt_self, sub_zero]
    change y = (extChartAt 𝓘(ℝ, E2) z.1).symm
      (sphereNode.place z.1 (ε z.1 / 2) (w 0, w 1 + 1 / 2))
    rw [hpl, (extChartAt 𝓘(ℝ, E2) z.1).left_inv hys]

lemma gwIsoKW_append_avoid {n : ℕ} {c : Fin n → S2} {ε : Fin n → ℝ}
    (h : ∀ i (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 →
      sphereNode.discPt (c i) (ε i) p ∉ sphereNode.nodalPts) (i : Fin (n + n)) (p : ℝ × ℝ)
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) :
    sphereNode.discPt (Fin.append c (fun a => gwIso_R (c a)) i) (Fin.append ε ε i) p ∉
      sphereNode.nodalPts := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left]
    have e : Fin.append c (fun a => gwIso_R (c a)) (Fin.castAdd n a) = c a := Fin.append_left _ _ _
    exact (congrArg (fun z : S2 => sphereNode.discPt z (ε a) p ∉ sphereNode.nodalPts) e).mpr
      (h a p hp)
  · simp only [Fin.append_right]
    have e : Fin.append c (fun a => gwIso_R (c a)) (Fin.natAdd n a) = gwIso_R (c a) :=
      Fin.append_right _ _ _
    refine (congrArg (fun z : S2 => sphereNode.discPt z (ε a) p ∉ sphereNode.nodalPts) e).mpr ?_
    refine (congrArg (fun y : S2 => y ∉ sphereNode.nodalPts) (gwIso_discPt_R (c a) (ε a) p)).mpr ?_
    intro hN
    exact h a _ (by rw [gwIso_ψ_rad]; exact hp) (gwIso_R_nodalPts hN)

/-! ## 2. The atlas -/

lemma gwIsoKW_target (j : Fin 2) : (gwIso_hol j).target = univ := by
  fin_cases j <;> rfl

lemma gwIsoKW_node_mem (j : Fin 2) : gwIso_node j ∈ sphereNode.nodalPts := by
  rw [gwIso_mem_nodalPts]
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma gwIsoKW_apart (j j' : Fin 2) (h : j' ≠ j) : gwIso_node j' ∉ (gwIso_hol j).source := by
  fin_cases j <;> fin_cases j'
  · exact absurd rfl h
  · change ¬ ((-1 : ℝ) * ((-pt 2 : S2) : E3) 2 ≠ 1)
    simp [pt]
  · change ¬ ((1 : ℝ) * ((pt 2 : S2) : E3) 2 ≠ 1)
    simp [pt]
  · exact absurd rfl h

section Atlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (u : S2 → E) in
/-- **Witness**: an atlas of semi-norms on `sphereNode` along any `u` with an `R`-symmetry, the
stereographic neck charts at `±e₂` with `s₀ = 0`, and the conditions `gwIsoKI_Far`. -/
theorem gwIsoKW_exists_atlas : ∃ A : SectionAtlas (E := E) sphereNode u,
    A.nn = 2 ∧ Nonempty (gwIso_Sym A) ∧ gwIso2_IsStd A ∧ gwIsoKI_Far A := by
  obtain ⟨n, c, ε, hε, hav, hcov⟩ := gwIsoKW_exists_discs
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
    disc_avoid := fun i p hp q hq hmem =>
      gwIsoKW_append_avoid hav i p hp.le ⟨q, hq, hmem⟩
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
    polar_π := fun j p _ => gwIso_polar_rev j p }⟩, fun j => ⟨gwIso2_hol_std j, rfl⟩,
    ⟨gwIsoKW_target, fun i p hp j h => gwIsoKW_append_avoid hav i p hp
      (h ▸ gwIsoKW_node_mem j), gwIsoKW_apart⟩⟩

end Atlas

/-! ## 3. A point of the image of `π_a` moved by the action -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness for the splicing projection at the self-node.** For every `u` and `e ≠ 0` there is
an atlas with an `R`-symmetry and the conditions `gwIsoKI_Far`, and a neck `j`, such that for
every `δ₀ < 2π` and every cut-off the representatives `v` of `ξ(y) = ρ(y₂) y₁ e` lie in
`H^{3,δ₀}_c`, `v ≠ 0`, `T v = -v ≠ v`, and `π_a v = v`, `π_a(T v) = T v` for every `|a| < a₁`. -/
theorem gwIsoKW_witness (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∃ hF : gwIsoKI_Far A,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), δ 0 < 2 * Real.pi →
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ v, v ∈ sectionSpace A δ h0 hmono ∧ v ≠ 0 ∧
        gwIso_Tlvl A S δ h0 hmono 0 v = -v ∧ gwIso_Tlvl A S δ h0 hmono 0 v ≠ v ∧
        ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF → gwIsoKP_proj S j hβ hF a v = v ∧
          gwIsoKP_proj S j hβ hF a (gwIso_Tlvl A S δ h0 hmono 0 v) =
            gwIso_Tlvl A S δ h0 hmono 0 v := by
  obtain ⟨A, -, ⟨S⟩, hA, hF⟩ := gwIsoKW_exists_atlas (E := E) u
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  obtain ⟨hξ, hm⟩ := gwIso_mem_sec_iff.1 (gwIsoK_xi_mem e)
  refine ⟨A, S, j, hF, fun δ h0 hmono hδ β hβ => ?_⟩
  have hrep := gwIso2_isRep_smoothBlocks hA hξ δ h0 hmono hδ
  set v := gwIso2_smoothBlocks hA hξ δ h0 hmono hδ
  have hv : v ∈ sectionSpace A δ h0 hmono := gwIso2_smoothBlocks_mem hA hξ δ h0 hmono hδ hm
  have hT : gwIso_Tlvl A S δ h0 hmono 0 v = -v := by
    have h1 := gwIso_isRep_pull (S := S) hrep
    rw [gwIsoK_xi_R] at h1
    rw [gwIso_isRep_unique h1 (hrep.smul (-1)), neg_one_smul]
  have hv0 : v ≠ 0 := by
    intro h0v
    obtain ⟨k, hk⟩ : ∃ k, crd k e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine he ((Module.finBasis ℝ E).ext_elem fun k => ?_)
      simp only [map_zero]
      exact hcon k
    have h1 : neckRep A j k (gwIsoK_xi e) =ᵐ[cyl] 0 := by
      refine (hrep.2 j k).2.symm.trans ?_
      rw [h0v]
      exact val_zero_ae
    have hle : (volume : Measure (ℝ × ℝ)).restrict openStrip ≤ cyl := by
      rw [cyl_eq_vol_restrict]; exact Measure.restrict_mono openStrip_sub le_rfl
    have h3 := Measure.eqOn_open_of_ae_eq (h1.filter_mono (ae_mono hle))
      (isOpen_univ.prod isOpen_Ioo) (gwIso2_continuous_neckRep hA hξ j k).continuousOn
      continuousOn_const
    exact gwIsoK_neckRep_xi_ne hA e j hk (h3 (show ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ openStrip from
      ⟨mem_univ _, by norm_num, by norm_num⟩))
  have hne : gwIso_Tlvl A S δ h0 hmono 0 v ≠ v := fun h => hv0 (by
    have h2 : -v = v := hT.symm.trans h
    have h3 : (2 : ℝ) • v = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero)
  have hfar : ∀ j' k, Van (Ioi 1) (valCLM _ _ (v.2 (j', k)).2) := fun j' k =>
    van_of_ae (hrep.2 j' k).2 fun x hx => gwIsoK_neckRep_xi_far hA e j' k (le_of_lt hx)
  refine ⟨v, hv, hv0, hT, hne, fun a ha => ?_⟩
  have hK : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
    by_cases ha0 : a = 0
    · subst ha0; exact (gwIsoK_K_zero S j hβ v).2 hv
    refine (gwIsoK_K_iff_anti S j hβ ha0 (gwIsoKP_a1_half hF ha) v).2 ⟨hv, fun k => ?_⟩
    rw [gwIsoK_pair_apply]
    exact gwIsoK_anti_far hβ _ (Neck.four_lt_glLength ha0 (gwIsoKP_a1_half hF ha)).le _ _
      (hfar j k) (van_reflH (hfar (S.πn j) k) 0 0 fun s hs => by
        simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)
  exact ⟨((gwIsoKP_K_iff S j hβ hF ha v).1 hK).2,
    ((gwIsoKP_K_iff S j hβ hF ha _).1 (gwIsoK_K_T S j hβ hK)).2⟩

end Witness

end GWMemoir
