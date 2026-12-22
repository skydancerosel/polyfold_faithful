import GWMemoir.P1BunR11
import GWMemoir.P1BunX27

/-!
# The forms of the charts `N_{s,j}` in the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), (4.18) (p. 116) and Theorem 1.12, for the charts `N_{s,j}` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.
The map on the two spheres is `W = exp(η)` along `(id, e₂)`.

* **`p1brc12_N_out`**: a form represented by `v` is `dM_c` of the glued form of `Γ F`, with `F`
  anti-linear, represented by `v`;
* **`p1brc12_N_int`**: the converse, for the vector `ρ_a V`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "repN" => IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0)
  (hmono := NF.C.hmono)

/-- `𝓛 F = dM_c (Γ F)`. -/
lemma p1brc12_LZ {C : NTChart sphTree2 ntCentre2} (hL : C.L = p1NLoc) (c : p1Conf3)
    (η : Section E2 twoSpheres) (F : Form E2 twoSpheres) (y : S2 ⊕ S2) :
    (p1bx23LZ C c η y).comp (F y) = ((p1MobAut c).d (p1bxPre η y)).comp (p1bucOm η F y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rcases y with z | w
  · exact p1bx23_LZ_inl hL c η z (F (Sum.inl z) v)
  · exact p1bx23_LZ_inr hL c η w (F (Sum.inr w) v)

/-- `M_a^* ζ = dM_c ∘ h` when `Pl ζ = h`. -/
lemma p1brc12_Pl {a : ℂ} (η : Section E2 twoSpheres) (N : HolAutS2) (ζ : Form E2 sphere3)
    (y : S2) : zwPull (t4kM a) ζ y = (N.d (p1bu1G a η y)).comp (p1bz12Pl η N a ζ y) := by
  have h := p1bz12_D_Di (a := a) η N (t4kM a y)
  have e : p1bz12D η N a (t4kM a y) = N.d (p1bu1G a η y) := by
    rw [p1bz12D, (t4kM a).symm_apply_apply]
  rw [e] at h
  refine ContinuousLinearMap.ext fun v => ?_
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L (ζ (t4kM a y)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM a) y v))) h).symm

variable {s : Fin 3} {j : Fin nN} {x : (p1gbΨ D In h322 (.N s j)).O}

/-- The model over `a = 0`. -/
lemma p1brc12_iso0 : ∃ (hz : P1NMarkAdm fun i => p1ncZ (p1ncLN s i))
    (N : (p1NDomM _ hz).Iso (p1byOb0 In h322 s j x).dom),
      (∀ y : S22, N.φ y = y) ∧ ∀ ζ₀ : Form E2 twoSpheres, N.pullbackForm ζ₀ = ζ₀ := by
  have hz := p1ncZ_adm (p1ncLN_surj s)
  refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, fun i => p1ncLN_lab s i, ?_⟩, fun y => rfl, fun ζ₀ => ?_⟩
  · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
  · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
  · exact NodalSurface.Iso.pullbackForm_of_eq_id (NodalSurface.Iso.refl (p1NDomM _ hz))
      (fun _ => rfl) ζ₀

/-- The model over `a ≠ 0`. -/
lemma p1brc12_iso1 (ha0 : x.down.1.1 ≠ 0) (ha : x.down.1.1 ∈ t4kΛ) :
    ∃ (hQ : Injective fun i => p1ncQ x.down.1.1 (p1ncLN s i))
      (N : (p1nmSph _ hQ).Iso (p1bvObN In h322 s j x ha0).dom),
      (∀ y : S2, N.φ y = t4kM x.down.1.1 y) ∧
        ∀ ζ₀ : Form E2 sphere3, (N.pullbackForm ζ₀ : Form E2 sphere3) =
          zwPull (t4kM x.down.1.1) ζ₀ := by
  set a := x.down.1.1 with hadef
  have hs := ha.2
  have hc1 := nodeSa_c_ne_one ha0 hs
  have hcI := nodeSa_c_ne_I ha0 hs
  set b := nodeSa_c a with hb
  have hm : ∀ i, t4kM a (p1ncQ a (p1ncLN s i)) =
      (p1NDomSa s a ha0 hs).marked i := fun i => by
    obtain ⟨p1, p2⟩ := p1cc_V_eq (c := b)
    have hlt : ‖b‖ < 1 / 4 := nodeSa_norm_c_lt ha0 hs
    have hbm : b ≠ -1 := fun e => by rw [e, norm_neg, norm_one] at hlt; norm_num at hlt
    have hbi : -Complex.I * b ≠ Complex.I := fun e =>
      hbm (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -e))
    have hM : ∀ z : ℂ, z ≠ Complex.I →
        nodeSa_mob b (nodeU_chart.symm z) = nodeU_chart.symm (nodeSa_M b z) := fun z hz => by
      rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) (fun e => hz (by
        rw [← nodeSa_chi_chi_symm z, e, nodeU_chart_pt1])), nodeSa_chi_chi_symm]
    have hZ : ∀ j : Fin 3, nodeSa_mob b (p1ncQ a j) =
        (![pt 2, nodeU_chart.symm (nodeSa_kappa b), pt 0] : Fin 3 → S2) j := fun j => by
      fin_cases j
      · change nodeSa_mob b (p1ng1Inv b (pt 0)) = pt 2
        rw [← p1, hM _ hcI, nodeSa_M_self hc1, nodeSa_chi_symm_zero]
      · change nodeSa_mob b (p1ng1Inv b (pt 1)) = nodeU_chart.symm (nodeSa_kappa b)
        rw [← p2, hM _ hbi, nodeSa_M_neg_I_mul hc1 hbm]
      · change nodeSa_mob b (pt 0) = pt 0
        rw [← nodeSa_chi_symm_one, hM _ (fun e => by simpa using congrArg Complex.im e),
          nodeSa_M_one hc1]
    rw [t4kM_eq ha, hZ]
    change _ = nodeSa_marked a (p1NLab s i)
    fin_cases s <;> fin_cases i <;> rfl
  have hQ : Injective fun i => p1ncQ a (p1ncLN s i) := fun i j e =>
    (p1NDomSa s a ha0 hs).marked.injective (by rw [← hm, ← hm]; exact congrArg _ e)
  let f := p1tdSphIso (hu := hQ) (hv := (p1NDomSa s a ha0 hs).marked.injective)
    (t4kM a) (p1bu1_holo_M a) hm
  exact ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => rfl, fun ζ₀ => rfl⟩

variable (hrN : D.rN s j ≤ p1bzRadF NF)

lemma p1brc12_eta : p1bvEtaN In h322 s j x = ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) :=
  p1bz_kEta NF _

lemma p1brc12_u0 (c : p1Conf3) (y : S2 ⊕ S2) :
    p1nnU0 (hA := D.hA) (hD := D.hDN) c x.down.1.2 y = p1Mob c (p1bxPre (p1bvEtaN In h322 s j x) y) := rfl

set_option maxHeartbeats 800000 in
/-- **The forms of `N_{s,j}`** in the one-node normal form. -/
theorem p1brc12_N_out {v : (p1gb10B NF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.N s j) x).dom} (hv : (p1bz12N NF In h322 s j hrN x).Rep v ζ) :
    (∀ y, ζ y ∈ (p1bz7Ob D (.N s j) x).dom.antiLinearForms jStd
      ((p1bz7Ob D (.N s j) x).u y) y) ∧
    ∃ F : Form E2 sphTree2.X, IsAntiOff jStd sphTree2.X ntCentre2.fold F ∧
      repN F (v.1.down : (ntFib NF.C) 0).1 ∧
      P1brcOut (D.cN s j) x.down.1.1 (p1bxPre (p1bvEtaN In h322 s j x)) (p1ncLN s) (p1bz7Ob D (.N s j) x)
        (p1bucOm (p1bvEtaN In h322 s j x) F) ζ := by
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.N s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases ha : x.down.1.1 = 0
  · rw [p1bz12N, dif_pos ha] at hv
    obtain ⟨P, e, hP, hPr⟩ := p1by_rep_zero NF In h322 s j x ha
      (by
        have h := ((p1gb10_mem_iff NF (D.rN s j) x.down.1).1 x.down.2).2
        have h' : ‖(p1gb10L NF x.down.1).2‖ < D.rN s j := h
        have e : ‖(p1gb10L NF x.down.1).2‖ = ‖x.down.1.2‖ := p1bz_norm NF _
        rw [← e]
        exact h'.trans_le hrN)
    rw [hP] at hv
    obtain ⟨f₀, ζ₀, h, e₁⟩ := p1bv_cast_out (p1bz_obj_zero In h322 s j x ha) e P hv
      (StableMap.Iso.refl (p1bz7Ob D (.N s j) x))
    have e' := hrefl.symm.trans e₁
    obtain ⟨hz, hR⟩ := (hPr v ζ₀).1 h
    have hpt : ∀ z : S2 ⊕ S2, (p1MobAut (D.cN s j)).φ (NF.C.L.ex ⟨ntCentre2.fold z,
        ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) z⟩) =
          p1nnU0 (hA := D.hA) (hD := D.hDN) (D.cN s j) x.down.1.2 z := fun z => by
      rw [p1brc12_u0, p1brc12_eta NF In h322]
      exact p1bwt_ex NF.hL _ _ z
    obtain ⟨F, hF, hFa, hFr⟩ := p1bwt_atZ_nu (U := (v.1.down : (ntFib NF.C) 0)) NF.hL
      (c := D.cN s j) (η := ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) (ζ := ζ₀)
      fun z => (congrArg (fun q : S2 => ζ₀ z ∈ sphTree2.X.antiLinearForms jStd q z) (hpt z)).mpr
        (hz z)
    refine ⟨?_, F, hFa, hFr hR, ?_⟩
    · rw [e']
      exact p1brc11_anti f₀.symm hz
    · obtain ⟨hz₀, N, hN, hNp⟩ := p1brc12_iso0 In h322 (s := s) (j := j) (x := x)
      refine p1brc11_out_two ha N (fun y => ?_) f₀ e' fun y => ?_
      · exact congrArg (p1byOb0 In h322 s j x).u (hN y)
      · refine (congrFun (hNp ζ₀) y).trans ((hF y).trans ?_)
        rw [p1brc12_eta NF In h322]
        exact p1brc12_LZ NF.hL _ _ F y
  · have hΛ := p1bvg_mem_N In h322 ha
    rw [p1bz12N, dif_neg ha] at hv
    obtain ⟨f₀, ζ₀, h, e₁⟩ := p1bv_cast_out (p1bv_ob_N In h322 s j x ha)
      (by rw [p1bv_ob_N In h322 s j x ha]) _ hv (StableMap.Iso.refl (p1bz7Ob D (.N s j) x))
    have h' := (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x hΛ)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x hΛ)) _ v ζ₀).1 h
    obtain ⟨hz, hr⟩ := h'
    have e' := hrefl.symm.trans e₁
    refine ⟨?_, _, p1bx_B_anti hΛ _ _ (p1bx_Pl_anti _ _ hz), hr, ?_⟩
    · rw [e']
      refine p1brc11_anti f₀.symm fun y => ?_
      exact (congrArg (fun U : S2 → S2 => ζ₀ y ∈ sphere3.antiLinearForms jStd (U y) y)
        (p1bv_hu_N In h322 s j x hΛ)).mp (hz y)
    · obtain ⟨hQ, N, hN, hNp⟩ := p1brc12_iso1 In h322 (s := s) (j := j) (x := x) ha hΛ
      refine p1brc11_out_one ha N (fun y => ?_) f₀ e' fun y => ?_
      · refine (congrArg (p1bvObN In h322 s j x ha).u (hN y)).trans ?_
        refine (congrFun (p1bv_hu_N In h322 s j x hΛ) _).symm.trans ?_
        rw [p1bz12U, (t4kM x.down.1.1).symm_apply_apply]
        rfl
      · refine (congrFun (hNp ζ₀) y).trans ((p1brc12_Pl (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) ζ₀ y).trans ?_)
        refine congrArg (fun T : E2 →L[ℝ] E2 => ((p1MobAut (D.cN s j)).d
          (p1bu1G x.down.1.1 (p1bvEtaN In h322 s j x) y)).comp T) ?_
        rw [← p1buc6_WP hΛ.2, p1bxWP, dif_pos hΛ, P1Bu1Tr.HB _ hΛ]

set_option maxHeartbeats 800000 in
/-- **The converse**, for the vector `ρ_a V`. -/
theorem p1brc12_N_int {v : (p1gb10B NF In h322 s j).rep.L x}
    {ζ : Form E2 (p1bz7Ob D (.N s j) x).dom} {V : (ntFib NF.C) 0} {F : Form E2 sphTree2.X}
    (hv : (v.1.down : (ntFib NF.C) 0) = p1b3Rho NF.C (fun _ => x.down.1.1) 0 V)
    (hr : repN F V.1)
    (hz : ∀ y, ζ y ∈ (p1bz7Ob D (.N s j) x).dom.antiLinearForms jStd
      ((p1bz7Ob D (.N s j) x).u y) y)
    (hI : P1brcInt (D.cN s j) x.down.1.1 (p1bxPre (p1bvEtaN In h322 s j x)) (p1ncLN s) (p1bz7Ob D (.N s j) x)
      (p1bucOm (p1bvEtaN In h322 s j x) F) ζ) :
    (p1bz12N NF In h322 s j hrN x).Rep v ζ := by
  have hrefl : (StableMap.Iso.refl (p1bz7Ob D (.N s j) x)).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
  by_cases ha : x.down.1.1 = 0
  · rw [p1bz12N, dif_pos ha]
    obtain ⟨P, e, hP, hPr⟩ := p1by_rep_zero NF In h322 s j x ha
      (by
        have h := ((p1gb10_mem_iff NF (D.rN s j) x.down.1).1 x.down.2).2
        have h' : ‖(p1gb10L NF x.down.1).2‖ < D.rN s j := h
        have e : ‖(p1gb10L NF x.down.1).2‖ = ‖x.down.1.2‖ := p1bz_norm NF _
        rw [← e]
        exact h'.trans_le hrN)
    rw [hP]
    refine (congrArg _ hrefl).mp (p1bv_cast_into (p1bz_obj_zero In h322 s j x ha) e P
      (fun f₀ => ?_) (StableMap.Iso.refl (p1bz7Ob D (.N s j) x)))
    obtain ⟨hz₀, N, hN, hNp⟩ := p1brc12_iso0 In h322 (s := s) (j := j) (x := x)
    have hA := p1brc11_int_two ha N
      (fun y => congrArg (p1byOb0 In h322 s j x).u (hN y)) f₀ hI
    have hv' : (v.1.down : (ntFib NF.C) 0) = V := by
      rw [hv, ha]; exact p1b3Rho_zero NF.C V
    refine (hPr v _).2 ⟨p1brc11_anti f₀.symm hz, ?_⟩
    rw [hv']
    refine p1bwt_repZ_of (c := D.cN s j) (η := ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) NF.hL
      (ν := F) (fun z => ?_) hr
    have h2 := p1brc12_LZ NF.hL (D.cN s j) (ntKEta NF.C (p1gb10ι NF 0 x.down.1.2)) F z
    rw [← p1brc12_eta NF In h322] at h2 ⊢
    exact (congrFun (hNp (f₀.symm.φ.pullbackForm ζ)) z).symm.trans ((hA z).trans h2.symm)
  · have hΛ := p1bvg_mem_N In h322 ha
    have hy : x.down.1 ∈ p1gb10O D s j := x.down.2
    have hs : ‖x.down.1.1‖ < ntSpA1 NF.C :=
      (norm_le_pi_norm (p1gb10L NF x.down.1).1 p1nbJ).trans_lt (p1bv_data_N NF s j hrN hy).2.1
    rw [p1bz12N, dif_neg ha]
    refine (congrArg _ hrefl).mp (p1bv_cast_into (p1bv_ob_N In h322 s j x ha)
      (by rw [p1bv_ob_N In h322 s j x ha]) _ (fun f₀ => ?_)
      (StableMap.Iso.refl (p1bz7Ob D (.N s j) x)))
    obtain ⟨hQ, N, hN, hNp⟩ := p1brc12_iso1 In h322 (s := s) (j := j) (x := x) ha hΛ
    have hA := p1brc11_int_one ha N (fun y => by
      refine (congrArg (p1bvObN In h322 s j x ha).u (hN y)).trans ?_
      refine (congrFun (p1bv_hu_N In h322 s j x hΛ) _).symm.trans ?_
      rw [p1bz12U, (t4kM x.down.1.1).symm_apply_apply]
      rfl) f₀ hI
    have hz' : ∀ y : S2, (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (p1bz12U x.down.1.1 (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) y) y := fun y =>
      (congrArg (fun U : S2 → S2 => (f₀.symm.φ.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (U y) y) (p1bv_hu_N In h322 s j x hΛ)).mpr
          (p1brc11_anti f₀.symm hz y)
    refine (p1bv_cast_map (X := sphere3) (p1bv_hu_N In h322 s j x hΛ)
      (congrArg (P1Bz10At _ _ _ sphere3) (p1bv_hu_N In h322 s j x hΛ)) _ v _).2 ⟨hz', ?_⟩
    have e : p1bz12Pl (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) x.down.1.1 (f₀.symm.φ.pullbackForm ζ) =
        (p1bu1TrN hΛ (p1bvEtaN In h322 s j x) (p1bu1_hU _)).H F := by
      refine funext fun y : S2 => ContinuousLinearMap.ext fun w => ?_
      have h1 := (p1brc12_Pl (p1bvEtaN In h322 s j x) (p1MobAut (D.cN s j)) (f₀.symm.φ.pullbackForm ζ) y).symm.trans
        ((congrFun (hNp _) y).symm.trans (hA y))
      have h0 : (p1bu1TrN hΛ (p1bvEtaN In h322 s j x) (p1bu1_hU _)).H F =
          p1bucPf x.down.1.1 (p1bxPre (p1bvEtaN In h322 s j x))
            (p1bucOm (p1bvEtaN In h322 s j x) F) :=
        (dif_pos hΛ : p1bxWP x.down.1.1 (p1bvEtaN In h322 s j x) F = _).symm.trans
          (p1buc6_WP hΛ.2 _ _)
      have h2 := congrArg (fun T : E2 →L[ℝ] E2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1MobAut (D.cN s j)).ψ ((p1MobAut (D.cN s j)).φ (p1bu1G x.down.1.1 (p1bvEtaN In h322 s j x) y)) :
          E2 →L[ℝ] E2) (T w)) h1
      exact ((p1MobAut (D.cN s j)).dψ_d _ _).symm.trans (h2.trans
        (((p1MobAut (D.cN s j)).dψ_d _ _).trans
          (congrArg (fun T : Form E2 sphere3 => T y w) h0.symm)))
    have h3 := p1bz11_BH_rep hΛ (p1bvEtaN In h322 s j x) (p1bu1_hU _) NF.C NF.hs0 hs (F := F) hr
    rw [← e, ← hv] at h3
    exact h3

end GWMemoir
