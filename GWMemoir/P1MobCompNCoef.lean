import GWMemoir.P1MobCompNData

/-!
# Target composition on a tree chart: the coefficients of the transfers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68), for a
chart `C : NTChart T c` on a tree of spheres, continuing `GWMemoir.P1MobCompNData`.

A piece `ρᵢ ζ` read in the disc `i`, or `χⱼ ζ` read on the neck `j`, is moved to the blocks of
`C.ntAtlas` by the changes of charts of `GWMemoir.P1MobCompNData` with smooth coefficients: the
cut-off of the target block, the partition function, an angular cut-off on the necks, and the
matrix of the change of the charts of `S²` along `c.fold` (`mcMat`, smooth where the point lies
in both charts, `contDiffOn_mcMat`).

* `mcCDD C k i l l'` (disc `i` → disc `k`), `mcCDN C k j a l l'` and `mcCDN0 C k j l l'` (neck
  `j` → disc `k`, the remainder and the constant), `mcCND C j i a l l'` (disc `i` → neck `j`);
  each smooth with support in the compact set of its change of charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The matrix of the change of charts of `S²` along `c.fold` -/

section Mat

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- The entry `(l, l')` of `Γ = T(φ_{c(z)} ∘ φ_{c(z')}⁻¹)` at `c(f p)`. -/
def mcMat (z z' : T.X.S) (f : ℝ × ℝ → T.X.S) (l l' : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  crd l (tangentCoordChange 𝓘(ℝ, E2) (c.fold z') (c.fold z) (c.fold (f p))
    (Module.finBasis ℝ E2 l'))

/-- Where `c(f p)` lies in the charts at `c(z)` and `c(z')`. -/
def mcDom (z z' : T.X.S) (f : ℝ × ℝ → T.X.S) : Set (ℝ × ℝ) :=
  {p | c.fold (f p) ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source ∩
    (extChartAt 𝓘(ℝ, E2) (c.fold z')).source}

variable {f : ℝ × ℝ → T.X.S} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ f)
include hf

lemma isOpen_mcDom (z z' : T.X.S) : IsOpen (mcDom c z z' f) :=
  ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
    (c.contMDiff_fold.continuous.comp hf.continuous)

/-- **The matrix is smooth where `c(f p)` lies in both charts.** -/
theorem contDiffOn_mcMat (z z' : T.X.S) (l l' : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (mcMat c z z' f l l') (mcDom c z z' f) := by
  set g : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) (c.fold z') (c.fold (f p))
  have hg : ContDiffOn ℝ ∞ g (mcDom c z z' f) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun p => c.fold (f p)) :=
      c.contMDiff_fold.comp hf
    have h2 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := c.fold z')
    refine contMDiffOn_iff_contDiffOn.1 (h2.comp h1.contMDiffOn fun p hp => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp.2
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 (c.fold z'), chart_mem_atlas E2 (c.fold z')⟩
    ⟨chartAt E2 (c.fold z), chart_mem_atlas E2 (c.fold z)⟩
  have hmaps : MapsTo g (mcDom c z z' f)
      (((chartAt E2 (c.fold z')).extend 𝓘(ℝ, E2)).symm ≫
        (chartAt E2 (c.fold z)).extend 𝓘(ℝ, E2)).source := by
    intro p hp
    refine ⟨(extChartAt 𝓘(ℝ, E2) (c.fold z')).map_source hp.2, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) (c.fold z')).symm (g p) ∈
      (extChartAt 𝓘(ℝ, E2) (c.fold z)).source
    rw [(extChartAt 𝓘(ℝ, E2) (c.fold z')).left_inv hp.2]; exact hp.1
  have hc := (hF.comp hg hmaps).clm_apply (contDiffOn_const (c := Module.finBasis ℝ E2 l'))
  refine ((contDiff_crd l).comp_contDiffOn hc).congr fun p _ => ?_
  simp only [mcMat, tangentCoordChange_def]
  rfl

omit hf in
lemma mcMat_sum (z z' : T.X.S) (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) (w : E2) :
    ∑ l', mcMat c z z' f l l' p * crd l' w =
      crd l (tangentCoordChange 𝓘(ℝ, E2) (c.fold z') (c.fold z) (c.fold (f p)) w) :=
  sum_crd_basis _ l w

end Mat

/-! ## 2. Points in the charts -/

section Charts

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- A point of the disc `i` is mapped into the chart at `c(zᵢ)`. -/
lemma mc_fold_disc {i : Fin C.A.nd} {y : T.X.S} (hy : y ∈ discSet (C.A.center i) (C.A.ε i)) :
    c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source := by
  obtain ⟨q, hq, rfl⟩ := nt_discSet_eq (C.A.ε_pos i).ne' hy
  exact C.hdisc i q (by have := hq; simp only [discD, mem_ofPred_eq] at this; linarith)

lemma mc_fold_closedDisc (k : Fin C.A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    c.fold (T.X.discPt (C.A.center k) (C.A.ε k) p) ∈
      (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center k))).source :=
  C.hdisc k p (by simp only [closedDisc, mem_ofPred_eq] at hp; linarith)

/-- **The cap of the neck `j` is mapped into the chart at `e₂ = c(x_j)`.** -/
lemma mc_fold_cap {j : Fin C.A.nn} {y : T.X.S} (hy : y ∈ ntGlueCap C.A j) :
    c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.node j))).source := by
  rw [C.fold_node j]
  obtain ⟨hs, hn⟩ := hy
  by_cases h0 : C.A.hol j y = 0
  · obtain ⟨hns, hn0, -⟩ := C.A.isHol j
    have : y = C.A.node j := (C.A.hol j).injOn hs hns (h0.trans hn0.symm)
    rw [this, C.fold_node j]; exact mem_extChartAt_source _
  · set p := logE (C.A.hol j y)
    have hp : T.X.polar (C.A.hol j) p = y := by
      rw [NodalSurface.polar_eq, expPolar_logE h0, (C.A.hol j).left_inv hs]
    have h1 : C.A.s0 j ≤ p.1 := by
      have hπ := Real.pi_pos
      have hl : Real.log ‖C.A.hol j y‖ ≤ -2 * Real.pi * C.A.s0 j := by
        have := Real.log_le_log (norm_pos_iff.2 h0) hn
        rwa [Real.log_exp] at this
      simp only [p, logE, Complex.log_re]
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [← hp]
    exact C.fold_polar j p h1

lemma mc_fold_chiSN {j : Fin C.A.nn} {y : T.X.S}
    (hy : y ∈ tsupport (chiSN (C.A.hol j) (C.A.s0 j))) :
    c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.node j))).source :=
  mc_fold_cap C (NTGlue.zSet_sub_ntCap C.hG j
    (tsupport_chiSN_sub (C.hG.smooth_symm j).continuous hy))

end Charts

/-! ## 3. The coefficients -/

section Coef

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "dP" k => T.X.discPt (C.A.center k) (C.A.ε k)

/-- **Disc `i` → disc `k`**: `β_k · ρᵢ(z_p) · Γ`. -/
def mcCDD (k i : Fin C.A.nd) (l l' : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  discCut p * mcRho C i (T.X.discPt (C.A.center k) (C.A.ε k) p) *
    mcMat c (C.A.center k) (C.A.center i) (T.X.discPt (C.A.center k) (C.A.ε k)) l l' p

lemma mcCDD_zero (k i : Fin C.A.nd) {p : ℝ × ℝ}
    (hp : p ∉ pieceK (mcRho C i) (C.A.center k) (C.A.ε k)) :
    discCut p * mcRho C i (T.X.discPt (C.A.center k) (C.A.ε k) p) = 0 := by
  by_cases h : p ∈ closedDisc
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hp ⟨h, h'⟩, mul_zero]
  · rw [discCut_eq_zero h, zero_mul]

lemma pieceK_sub_mcDom (k i : Fin C.A.nd) :
    pieceK (mcRho C i) (C.A.center k) (C.A.ε k) ⊆
      mcDom c (C.A.center k) (C.A.center i) (T.X.discPt (C.A.center k) (C.A.ε k)) :=
  fun p hp => ⟨mc_fold_closedDisc C k hp.1, mc_fold_disc C (mcRho_supp C i hp.2)⟩

theorem contDiff_mcCDD (k i : Fin C.A.nd) (l l' : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (mcCDD C k i l l') :=
  contDiff_mul_of_compact (contDiff_discCut.mul (contDiff_comp_discPt T.chartsOnto _ _ _))
    (fun p hp => mcCDD_zero C k i hp) (isCompact_pieceK T.chartsOnto _ _ _).isClosed
    (isOpen_mcDom c (contMDiff_discPt T.chartsOnto _ _) _ _) (pieceK_sub_mcDom C k i)
    (contDiffOn_mcMat c (contMDiff_discPt T.chartsOnto _ _) _ _ l l')

theorem tsupport_mcCDD (k i : Fin C.A.nd) (l l' : Fin (Module.finrank ℝ E2)) :
    tsupport (mcCDD C k i l l') ⊆ (mcD C k i).K := by
  rw [mcD_K]
  refine closure_minimal (fun p hp => by_contra fun h => hp ?_)
    (isCompact_pieceK T.chartsOnto _ _ _).isClosed
  simp only [mcCDD, mcCDD_zero C k i h, zero_mul]

/-- The factor `β_k · χⱼ(z_p) · τ_a(wⱼ(p))` of the coefficients neck `j` → disc `k`. -/
def mcGN (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) (p : ℝ × ℝ) : ℝ :=
  discCut p * chiSN (C.A.hol j) (C.A.s0 j) (T.X.discPt (C.A.center k) (C.A.ε k) p) *
    tauAng a (wN C.A k j p)

lemma mem_KDn_of_mcGN {k : Fin C.A.nd} {j : Fin C.A.nn} {a : Fin 2} {p : ℝ × ℝ}
    (h : mcGN C k j a p ≠ 0) : p ∈ KDn C.A k j a := by
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  exact ⟨discD_sub_closedDisc (discD_of_discCut_ne h1), subset_tsupport _ h2,
    mem_secT_of_tauW_ne h3⟩

lemma contDiff_mcGN (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) :
    ContDiff ℝ ∞ (mcGN C k j a) := by
  have H := C.hG
  have hT := T.chartsOnto
  set y := T.X.discPt (C.A.center k) (C.A.ε k)
  set V : Set (ℝ × ℝ) := y ⁻¹' ((C.A.hol j).source ∩ C.A.hol j ⁻¹' {ζ | ζ ≠ 0})
  have hVo : IsOpen V := ((C.A.hol j).isOpen_inter_preimage isOpen_ne).preimage
    (continuous_discPt hT _ _)
  set W : Set (ℝ × ℝ) := (tsupport discCut ∩ y ⁻¹' tsupport (chiSN (C.A.hol j) (C.A.s0 j)))ᶜ
  have hWo : IsOpen W := ((isClosed_tsupport _).inter
    ((isClosed_tsupport _).preimage (continuous_discPt hT _ _))).isOpen_compl
  refine contDiff_of_open_cover hVo hWo (fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ W
    · exact Or.inr hp
    · left
      rw [mem_compl_iff, not_not] at hp
      have hsrc := NTGlue.mem_source_of_tsupport H hT hp.2
      exact ⟨hsrc, NTGlue.wN_ne_zero H hT (tsupport_discCut hp.1) hsrc⟩
  · intro p hp
    have hw := NTGlue.contDiffAt_wN H hT k j hp.1
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiff_discCut.contDiffAt.mul (NTGlue.contDiff_chiSN_discPt H hT k j).contDiffAt).mul
      ((contDiffAt_tauW a (ζ := wN C.A k j p) hp.2).comp p hw)
  · intro p hp
    rw [mem_compl_iff, mem_inter_iff, not_and_or] at hp
    rcases hp with hp | hp
    · simp [mcGN, image_eq_zero_of_notMem_tsupport hp]
    · simp [mcGN, y, image_eq_zero_of_notMem_tsupport hp]

lemma KDn_sub_mcDom (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) :
    KDn C.A k j a ⊆ mcDom c (C.A.center k) (C.A.node j) (T.X.discPt (C.A.center k) (C.A.ε k)) :=
  fun _ hp => ⟨mc_fold_closedDisc C k hp.1, mc_fold_chiSN C hp.2.1⟩

/-- **Neck `j`, piece `a` → disc `k`**: `β_k · χⱼ(z_p) · τ_a · Γ`. -/
def mcCDN (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2) (l l' : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  mcGN C k j a p *
    mcMat c (C.A.center k) (C.A.node j) (T.X.discPt (C.A.center k) (C.A.ε k)) l l' p

theorem contDiff_mcCDN (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2)
    (l l' : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (mcCDN C k j a l l') :=
  contDiff_mul_of_compact (contDiff_mcGN C k j a)
    (fun p hp => by_contra fun h => hp (mem_KDn_of_mcGN C h))
    (NTGlue.isCompact_KDn C.hG T.chartsOnto k j a).isClosed
    (isOpen_mcDom c (contMDiff_discPt T.chartsOnto _ _) _ _) (KDn_sub_mcDom C k j a)
    (contDiffOn_mcMat c (contMDiff_discPt T.chartsOnto _ _) _ _ l l')

theorem tsupport_mcCDN (k : Fin C.A.nd) (j : Fin C.A.nn) (a : Fin 2)
    (l l' : Fin (Module.finrank ℝ E2)) : tsupport (mcCDN C k j a l l') ⊆ (mcDn C k j a).K := by
  rw [mcDn_K]
  refine closure_minimal (fun p hp => mem_KDn_of_mcGN C fun h => hp ?_)
    (NTGlue.isCompact_KDn C.hG T.chartsOnto k j a).isClosed
  simp only [mcCDN, h, zero_mul]

/-- The factor `β_k · χⱼ(z_p)`. -/
def mcGN0 (k : Fin C.A.nd) (j : Fin C.A.nn) (p : ℝ × ℝ) : ℝ :=
  discCut p * chiSN (C.A.hol j) (C.A.s0 j) (T.X.discPt (C.A.center k) (C.A.ε k) p)

/-- **The constant of the neck `j` → disc `k`**: `β_k · χⱼ(z_p) · Γ`. -/
def mcCDN0 (k : Fin C.A.nd) (j : Fin C.A.nn) (l l' : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  mcGN0 C k j p *
    mcMat c (C.A.center k) (C.A.node j) (T.X.discPt (C.A.center k) (C.A.ε k)) l l' p

lemma mcGN0_zero {k : Fin C.A.nd} {j : Fin C.A.nn} {p : ℝ × ℝ}
    (hp : p ∉ tsupport discCut ∩ T.X.discPt (C.A.center k) (C.A.ε k) ⁻¹'
      tsupport (chiSN (C.A.hol j) (C.A.s0 j))) : mcGN0 C k j p = 0 := by
  rw [mem_inter_iff, not_and_or] at hp
  rcases hp with hp | hp
  · simp [mcGN0, image_eq_zero_of_notMem_tsupport hp]
  · simp [mcGN0, image_eq_zero_of_notMem_tsupport hp]

theorem contDiff_mcCDN0 (k : Fin C.A.nd) (j : Fin C.A.nn) (l l' : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (mcCDN0 C k j l l') :=
  contDiff_mul_of_compact
    (contDiff_discCut.mul (NTGlue.contDiff_chiSN_discPt C.hG T.chartsOnto k j))
    (fun p hp => mcGN0_zero C hp)
    ((isClosed_tsupport _).inter ((isClosed_tsupport _).preimage
      (continuous_discPt T.chartsOnto _ _)))
    (isOpen_mcDom c (contMDiff_discPt T.chartsOnto _ _) _ _)
    (fun p hp => ⟨mc_fold_closedDisc C k (tsupport_discCut hp.1), mc_fold_chiSN C hp.2⟩)
    (contDiffOn_mcMat c (contMDiff_discPt T.chartsOnto _ _) _ _ l l')

theorem tsupport_mcCDN0 (k : Fin C.A.nd) (j : Fin C.A.nn) (l l' : Fin (Module.finrank ℝ E2)) :
    tsupport (mcCDN0 C k j l l') ⊆ KP := by
  refine (closure_mono fun p hp => ?_).trans tsupport_discCut_KP
  by_contra h
  have h0 : discCut p = 0 := by simpa using h
  exact hp (by simp [mcCDN0, mcGN0, h0])

/-- The factor `cut(t) τ_a(t + θ_a) β(s − s₀) ρᵢ(σⱼ(s, t + θ_a))` of the coefficients disc `i`
→ neck `j`. -/
def mcGD (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) (y : ℝ × ℝ) : ℝ :=
  cutT y.2 * tauT a (y.2 + thetaN a) * Real.smoothTransition (y.1 - C.A.s0 j) *
    mcRho C i (polarSh C.A j 0 (thetaN a) y)

lemma mem_KDd_of_mcGD {j : Fin C.A.nn} {i : Fin C.A.nd} {a : Fin 2} {y : ℝ × ℝ}
    (h : mcGD C j i a y ≠ 0) : y ∈ KDd C.A j a (mcRho C i) := by
  obtain ⟨h123, h4⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h123
  obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 h12
  refine ⟨⟨⟨?_, ?_⟩, mem_of_cutT_ne h1⟩, subset_tsupport _ h4⟩
  · by_contra hc
    exact h3 (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hc]))
  · by_contra hc
    apply h4
    have e : polarSh C.A j 0 (thetaN a) y = T.X.polar (C.A.hol j) (y.1 + 0, y.2 + thetaN a) := rfl
    rw [e]
    exact mcRho_polar C i j (by simp; linarith [not_le.1 hc])

lemma contDiff_mcGD (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) :
    ContDiff ℝ ∞ (mcGD C j i a) := by
  have hρc : ContDiff ℝ ∞ fun y => mcRho C i (polarSh C.A j 0 (thetaN a) y) :=
    contMDiff_iff_contDiff.1 ((mcRho C i).contMDiff.comp (NTGlue.contMDiff_polarSh C.hG j 0 _))
  exact (((contDiff_cutT.comp contDiff_snd).mul
    ((contDiff_tauT a).comp (contDiff_snd.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))).mul hρc

lemma KDd_sub_mcDom (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) :
    KDd C.A j a (mcRho C i) ⊆
      mcDom c (C.A.node j) (C.A.center i) (polarSh C.A j 0 (thetaN a)) := by
  rintro y ⟨⟨⟨h1, -⟩, -⟩, h3⟩
  refine ⟨?_, mc_fold_disc C (mcRho_supp C i h3)⟩
  rw [C.fold_node j]
  exact C.fold_polar j _ (by simp; linarith)

/-- **Disc `i` → neck `j`, piece `a`**: `cut · τ_a · β(s − s₀) · ρᵢ · Γ`. -/
def mcCND (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2) (l l' : Fin (Module.finrank ℝ E2))
    (y : ℝ × ℝ) : ℝ :=
  mcGD C j i a y * mcMat c (C.A.node j) (C.A.center i) (polarSh C.A j 0 (thetaN a)) l l' y

theorem contDiff_mcCND (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2)
    (l l' : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (mcCND C j i a l l') :=
  contDiff_mul_of_compact (contDiff_mcGD C j i a)
    (fun y hy => by_contra fun h => hy (mem_KDd_of_mcGD C h))
    (NTGlue.isCompact_KDd C.hG T.chartsOnto j a _).isClosed
    (isOpen_mcDom c (NTGlue.contMDiff_polarSh C.hG j 0 _) _ _) (KDd_sub_mcDom C j i a)
    (contDiffOn_mcMat c (NTGlue.contMDiff_polarSh C.hG j 0 _) _ _ l l')

theorem tsupport_mcCND (j : Fin C.A.nn) (i : Fin C.A.nd) (a : Fin 2)
    (l l' : Fin (Module.finrank ℝ E2)) : tsupport (mcCND C j i a l l') ⊆ (mcDd C j i a).K := by
  rw [mcDd_K]
  refine closure_minimal (fun y hy => mem_KDd_of_mcGD C fun h => hy ?_)
    (NTGlue.isCompact_KDd C.hG T.chartsOnto j a _).isClosed
  simp only [mcCND, h, zero_mul]

end Coef

end GWMemoir
