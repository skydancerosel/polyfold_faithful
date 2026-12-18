import GWMemoir.P1MobCompNOp

/-!
# Target composition on a tree chart: the reassembly on representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for a
chart `C : NTChart T c` on a tree of spheres, continuing `GWMemoir.P1MobCompNOp`.

* `McPcRep C ζ y`: `y` holds the pieces of the section `ζ` (radially cut on the discs, cut by
  `m(s)` on the necks, with the constants `ζ(xⱼ)`).
* **`mcT_isRep`**: then `mcT C 0 y` holds the blocks of `ζ` in `C.ntAtlas`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The disc piece `μ · e_l*(Γᵢ ζ ∘ discPtᵢ)`. -/
def mcPcD (ζ : Section E2 T.X) (i : Fin C.A.nd) (l : Fin (Module.finrank ℝ E2)) (q : ℝ × ℝ) :
    ℝ :=
  mcMu C q * crd l (secAt c.fold (C.A.center i) ζ (T.X.discPt (C.A.center i) (C.A.ε i) q))

/-- The neck piece `m(s) (e_l*(Γⱼ ζ ∘ σⱼ(s + s₀, t)) − e_l*(ζ(xⱼ)))`. -/
def mcPcN (ζ : Section E2 T.X) (j : Fin C.A.nn) (l : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ℝ :=
  mcM x.1 * (crd l (secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2))) -
    crd l (ζ (C.A.node j)))

/-- **`y` holds the pieces of `ζ`.** -/
def McPcRep (ζ : Section E2 T.X) (y : (mcB C) 0) : Prop :=
  (∀ i l, (H.val (mcPD C 0 (i, l) y) : ℝ × ℝ → ℝ) =ᵐ[cyl] mcPcD C ζ i l) ∧
    ∀ j l, mcPC C 0 (j, l) y = crd l (ζ (C.A.node j)) ∧
      (H.val (mcPN C 0 (j, l) y) : ℝ × ℝ → ℝ) =ᵐ[cyl] mcPcN C ζ j l

/-! ## 1. The pieces moved into a disc -/

section Disc

variable (ζ : Section E2 T.X)

/-- The disc `i` moved into the disc `k`. -/
lemma mc_discDisc (k i : Fin C.A.nd) (l : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ l', mcCDD C k i l l' x * mcPcD C ζ i l' ((mcD C k i).ψ x) =
      discCut x * mcRho C i (T.X.discPt (C.A.center k) (C.A.ε k) x) *
        crd l (secAt c.fold (C.A.center k) ζ (T.X.discPt (C.A.center k) (C.A.ε k) x)) := by
  by_cases hp : x ∈ pieceK (mcRho C i) (C.A.center k) (C.A.ε k)
  · have hpD := pieceK_sub (mcRho_supp C i) hp
    have hy := discPt_trans (C.A.ε_pos i).ne' (pieceDom_sub hpD).1
    have hψ := mcD_ψ C k i (p := x) (by rw [mcD_K]; exact hp)
    have hμ : mcMu C (dtrans (C.A.center k) (C.A.ε k) (C.A.center i) (C.A.ε i) x) = 1 :=
      mcMu_one C (i := i) (by rw [hy]; exact hp.2)
    have hi := mc_fold_disc C (mcRho_supp C i hp.2)
    have hk := mc_fold_closedDisc C k hp.1
    simp only [mcPcD, hψ, hμ, one_mul, hy, mcCDD, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mcMat_sum,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hi⟩, hk⟩]
  · simp only [mcCDD, mcCDD_zero C k i hp, zero_mul, Finset.sum_const_zero]

/-- `σⱼ(s + s₀', rot θ t) = σⱼ(s + s₀', t − θ)`. -/
lemma mc_polar_rot (j : Fin C.A.nn) (s θ : ℝ) (y : ℝ × ℝ) :
    T.X.polar (C.A.hol j) (y.1 + s, Neck.rot θ y.2) = polarSh C.A j s (-θ) y := by
  obtain ⟨n, hn⟩ := Neck.rot_int θ y.2
  rw [hn, polarSh, show y.2 - θ + n = (y.2 + -θ) + n by ring, polar_add_int]

/-- One term of the neck `j` moved into the disc `k`. -/
lemma mc_neckDisc_term (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2)
    (l l' : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    mcCDN C k j a l l' x * mcPcN C ζ j l' (Neck.shT 0 (thetaN a) ((mcDn C k j a).ψ x)) =
      mcGN C k j a x * mcMat c (C.A.center k) (C.A.node j)
        (T.X.discPt (C.A.center k) (C.A.ε k)) l l' x *
        (crd l' (secAt c.fold (C.A.node j) ζ (T.X.discPt (C.A.center k) (C.A.ε k) x)) -
          crd l' (ζ (C.A.node j))) := by
  by_cases h : mcGN C k j a x = 0
  · simp [mcCDN, h]
  have hK := mem_KDn_of_mcGN C h
  have hU := NTGlue.KDn_sub_UDn C.hG T.chartsOnto k j a hK
  have h2 : cSgn a * wN C.A k j x ∈ Complex.slitPlane := hU.2
  have hw : wN C.A k j x ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  have hpol := NTGlue.polarSh_fDn C.hG a hU.1 hw
  rw [mcDn_ψ C k j a (by rw [mcDn_K]; exact hK)]
  set p := fDn C.A k j a x
  have e1 : T.X.polar (C.A.hol j) ((Neck.shT 0 (thetaN a) p).1 + C.A.s0 j,
      (Neck.shT 0 (thetaN a) p).2) = T.X.discPt (C.A.center k) (C.A.ε k) x := by
    simp only [Neck.shT, sub_zero]
    rw [mc_polar_rot C j (C.A.s0 j) (thetaN a) p, hpol]
  have hchi : chiSN (C.A.hol j) (C.A.s0 j) (T.X.discPt (C.A.center k) (C.A.ε k) x) ≠ 0 := by
    intro h0; apply h; simp [mcGN, h0]
  have e2 : mcM (Neck.shT 0 (thetaN a) p).1 = 1 := by
    refine mcM_of_chiN (s₀ := C.A.s0 j) fun h0 => hchi ?_
    rw [← e1, chiSN_polar (C.hG.target j)]; exact h0
  simp only [mcPcN, e1, e2, one_mul, mcCDN]

/-- The neck `j` moved into the disc `k`, with its constant. -/
lemma mc_neckDisc (k : Fin C.A.nd) (j : Fin C.A.nn) (l : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ a : Fin 2, ∑ l', mcCDN C k j a l l' x *
        mcPcN C ζ j l' (Neck.shT 0 (thetaN a) ((mcDn C k j a).ψ x)) +
      ∑ l', crd l' (ζ (C.A.node j)) * mcCDN0 C k j l l' x =
      discCut x * chiSN (C.A.hol j) (C.A.s0 j) (T.X.discPt (C.A.center k) (C.A.ε k) x) *
        crd l (secAt c.fold (C.A.center k) ζ (T.X.discPt (C.A.center k) (C.A.ε k) x)) := by
  set y := T.X.discPt (C.A.center k) (C.A.ε k) x
  set M : Fin (Module.finrank ℝ E2) → ℝ := fun l' =>
    mcMat c (C.A.center k) (C.A.node j) (T.X.discPt (C.A.center k) (C.A.ε k)) l l' x
  set G : Fin (Module.finrank ℝ E2) → ℝ := fun l' => crd l' (secAt c.fold (C.A.node j) ζ y)
  set c' : Fin (Module.finrank ℝ E2) → ℝ := fun l' => crd l' (ζ (C.A.node j))
  have A1 : ∑ a : Fin 2, ∑ l', mcCDN C k j a l l' x *
      mcPcN C ζ j l' (Neck.shT 0 (thetaN a) ((mcDn C k j a).ψ x)) =
      mcGN0 C k j x * ∑ l', M l' * (G l' - c' l') := by
    simp only [mc_neckDisc_term]
    have e : ∀ a : Fin 2, ∑ l', mcGN C k j a x * M l' * (G l' - c' l') =
        tauAng a (wN C.A k j x) * (mcGN0 C k j x * ∑ l', M l' * (G l' - c' l')) := fun a => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      simp only [mcGN, mcGN0]; ring
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, sum_tauW, one_mul]
  have A2 : ∑ l', crd l' (ζ (C.A.node j)) * mcCDN0 C k j l l' x =
      mcGN0 C k j x * ∑ l', M l' * c' l' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [mcCDN0, M, c']; ring
  rw [A1, A2, ← mul_add, ← Finset.sum_add_distrib]
  have e3 : ∑ l', (M l' * (G l' - c' l') + M l' * c' l') = ∑ l', M l' * G l' :=
    Finset.sum_congr rfl fun l' _ => by ring
  rw [e3]
  by_cases h0 : mcGN0 C k j x = 0
  · rw [h0, zero_mul]; simp only [mcGN0] at h0; rw [h0, zero_mul]
  have hd : discCut x ≠ 0 := fun h => h0 (by simp [mcGN0, h])
  have hc : chiSN (C.A.hol j) (C.A.s0 j) y ≠ 0 := fun h => h0 (by simp [mcGN0, y, h])
  have hn := mc_fold_chiSN C (subset_tsupport _ hc)
  have hk := mc_fold_closedDisc C k (discD_sub_closedDisc (discD_of_discCut_ne hd))
  simp only [M, G]
  rw [mcMat_sum, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hn⟩, hk⟩]
  rfl

end Disc

/-! ## 2. The pieces moved into a neck -/

section Neck

variable (ζ : Section E2 T.X)

/-- The disc `i`, piece `a`, moved into the neck `j`. -/
lemma mc_discNeck (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) (l : Fin (Module.finrank ℝ E2))
    (x' : ℝ × ℝ) :
    ∑ l', mcCND C j i a l l' (Neck.shT 0 (thetaN a) x') *
        mcPcD C ζ i l' ((mcDd C j i a).ψ (Neck.shT 0 (thetaN a) x')) =
      mcGD C j i a (Neck.shT 0 (thetaN a) x') *
        crd l (secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) x')) := by
  set y := Neck.shT 0 (thetaN a) x'
  by_cases h : mcGD C j i a y = 0
  · simp [mcCND, h]
  have hK := mem_KDd_of_mcGD C h
  have hU := NTGlue.KDd_sub_UDd C.hG T.chartsOnto a (mcRho_supp C i) hK
  have hψ := mcDd_ψ C j i a (y := y) (by rw [mcDd_K]; exact hK)
  have hdp := NTGlue.discPt_fDd C.hG a hU.2
  have hps : polarSh C.A j 0 (thetaN a) y = T.X.polar (C.A.hol j) x' :=
    NTGlue.polarSh_shT C.hG j a x'
  have hμ : mcMu C (fDd C.A j i a y) = 1 :=
    mcMu_one C (i := i) (by rw [hdp]; exact hK.2)
  have hi := mc_fold_disc C (mcRho_supp C i hK.2)
  have hn : c.fold (polarSh C.A j 0 (thetaN a) y) ∈
      (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.node j))).source := by
    rw [C.fold_node j]
    exact C.fold_polar j _ (by simp only [add_zero]; exact hK.1.1.1)
  simp only [mcPcD, hψ, hμ, one_mul, hdp, mcCND, mul_assoc]
  rw [← Finset.mul_sum, mcMat_sum, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hi⟩, hn⟩,
    hps]

/-- The discs moved into the neck `j`, summed. -/
lemma mc_discNeck_sum (j : Fin C.A.nn) (l : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ i, ∑ a : Fin 2, mcGD C j i a (Neck.shT 0 (thetaN a) (x.1 + C.A.s0 j, x.2)) *
        crd l (secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2))) =
      Real.smoothTransition x.1 * (1 - chiN (C.A.s0 j) (x.1 + C.A.s0 j)) *
        crd l (secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2))) := by
  set x' : ℝ × ℝ := (x.1 + C.A.s0 j, x.2)
  have e : ∀ i, ∑ a : Fin 2, mcGD C j i a (Neck.shT 0 (thetaN a) x') =
      Real.smoothTransition x.1 * mcRho C i (T.X.polar (C.A.hol j) x') := fun i => by
    have e1 : ∀ a : Fin 2, mcGD C j i a (Neck.shT 0 (thetaN a) x') =
        cutT (Neck.rot (thetaN a) x.2) * tauT a (Neck.rot (thetaN a) x.2 + thetaN a) *
          (Real.smoothTransition x.1 * mcRho C i (T.X.polar (C.A.hol j) x')) := fun a => by
      simp only [mcGD, NTGlue.polarSh_shT C.hG j a x']
      simp only [Neck.shT, sub_zero, x', add_sub_cancel_right]
      ring
    rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.sum_mul, sum_cutT_tauT, one_mul]
  simp only [← Finset.sum_mul, Finset.sum_comm (γ := Fin 2)]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  rcases le_or_gt 0 x.1 with h | h
  · rw [mcRho_sum_polar C j (by simp only [x']; linarith)]
  · rw [Real.smoothTransition.zero_of_nonpos h.le]; ring

end Neck

/-! ## 3. The reassembly on representatives -/

section Rep

variable {ζ : Section E2 T.X} {y : (mcB C) 0}

lemma mc_comp_shT_ae {f f' : ℝ × ℝ → ℝ} (h : f =ᵐ[cyl] f') (R θ : ℝ) :
    (fun x => f (Neck.shT R θ x)) =ᵐ[cyl] fun x => f' (Neck.shT R θ x) :=
  (Neck.measurePreserving_shT R θ).quasiMeasurePreserving.ae_eq_comp h

/-- **The disc blocks of the reassembly.** -/
theorem mcT_disc_rep (hy : McPcRep C ζ y) (k : Fin C.A.nd) (l : Fin (Module.finrank ℝ E2)) :
    (H.val ((mcT C 0 y).1 (k, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep C.ntAtlas k l ζ := by
  have h1 : ∀ᵐ x ∂cyl, ∀ i l', mcCDD C k i l l' x *
      H.val (mcPD C 0 (i, l') y) ((mcD C k i).ψ x) =
        mcCDD C k i l l' x * mcPcD C ζ i l' ((mcD C k i).ψ x) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun l' =>
      ChartChange.comp_congr (tsupport_mcCDD C k i l l') (hy.1 i l')
  have h2 : ∀ᵐ x ∂cyl, ∀ j a l', mcCDN C k j a l l' x *
      H.val (mcPN C 0 (j, l') y) (Neck.shT 0 (thetaN a) ((mcDn C k j a).ψ x)) =
      mcCDN C k j a l l' x * mcPcN C ζ j l' (Neck.shT 0 (thetaN a) ((mcDn C k j a).ψ x)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => ae_all_iff.2 fun l' =>
      (mcDn C k j a).comp_congr (tsupport_mcCDN C k j a l l')
        (f := fun z => H.val (mcPN C 0 (j, l') y) (Neck.shT 0 (thetaN a) z))
        (f' := fun z => mcPcN C ζ j l' (Neck.shT 0 (thetaN a) z))
        (mc_comp_shT_ae ((hy.2 j l').2) 0 (thetaN a))
  filter_upwards [coeFn_mcT_disc C 0 y (k, l), h1, h2] with x e0 e1 e2
  refine e0.trans ?_
  simp only [e1, e2, (hy.2 _ _).1]
  simp only [mc_discDisc]
  rw [← Finset.sum_add_distrib]
  simp only [mc_neckDisc]
  change _ = discCut x *
    crd l (secAt c.fold (C.A.center k) ζ (T.X.discPt (C.A.center k) (C.A.ε k) x))
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← add_mul,
    ← mul_add, mcRho_sum, mul_one]

/-- **The neck blocks of the reassembly.** -/
theorem mcT_neck_rep (hy : McPcRep C ζ y) (j : Fin C.A.nn) (l : Fin (Module.finrank ℝ E2)) :
    (H.val ((mcT C 0 y).2 (j, l) : ℝ × H (3 + 0) (mc_hδ C 0)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
      neckRep C.ntAtlas j l ζ := by
  have h1 : ∀ᵐ x ∂cyl, ∀ i (a : Fin 2) l',
      (fun z => mcCND C j i a l l' z * H.val (mcPD C 0 (i, l') y) ((mcDd C j i a).ψ z))
        (Neck.shT 0 (thetaN a) (Neck.shT (-C.A.s0 j) 0 x)) =
      (fun z => mcCND C j i a l l' z * mcPcD C ζ i l' ((mcDd C j i a).ψ z))
        (Neck.shT 0 (thetaN a) (Neck.shT (-C.A.s0 j) 0 x)) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun l' =>
      mc_comp_shT_ae (mc_comp_shT_ae ((mcDd C j i a).comp_congr (tsupport_mcCND C j i a l l')
        (hy.1 i l')) 0 (thetaN a)) (-C.A.s0 j) 0
  filter_upwards [coeFn_mcT_neck C 0 y (j, l), h1, (hy.2 j l).2, Neck.ae_snd_mem]
    with x e0 e1 e2 e3
  refine e0.trans ?_
  simp only [e1, e2, (hy.2 j l).1]
  have hx : Neck.shT (-C.A.s0 j) 0 x = (x.1 + C.A.s0 j, x.2) := by
    simp only [Neck.shT, sub_neg_eq_add, Neck.rot_of_mem e3]
  simp only [hx, mc_discNeck]
  rw [mc_discNeck_sum]
  simp only [mcPcN, mcBX, mcCst, neckRep, neckConst]
  change _ = Real.smoothTransition x.1 *
    (crd l (secAt c.fold (C.A.node j) ζ (T.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2))) -
      crd l (ζ (C.A.node j)))
  by_cases hc : chiN (C.A.s0 j) (x.1 + C.A.s0 j) = 0
  · rw [hc]; ring
  · rw [mcM_of_chiN hc]; ring

/-- **The reassembly maps the pieces of `ζ` to the blocks of `ζ`.** -/
theorem mcT_isRep (hy : McPcRep C ζ y) : IsRep (A := C.ntAtlas) ζ (mcT C 0 y) :=
  ⟨fun i k => mcT_disc_rep C hy i k, fun j k =>
    ⟨(mcT_const C 0 y (j, k)).trans ((hy.2 j k).1), mcT_neck_rep C hy j k⟩⟩

end Rep

end GWMemoir
