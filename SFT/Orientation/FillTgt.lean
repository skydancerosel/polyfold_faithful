import SFT.Orientation.FillSec
import SFT.Orientation.NeckOpLim
import SFT.Filler.SectionGaugeOp

/-!
# The change of the target at a building, read on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Applications of Polyfold Theory I*, §4.3–4.5.

The filled section has its values in the fibres of the glued bundle; the operators on the necks have them in the image of the splicing. The change of the target `Θ(p) = 1 + ∑_j T_j D_{a_j(p)} R_j` goes from one to the other.

* `aK_kcen_add`: the gluing parameter `a_j(kcen + v)` as a function of the parameters `(r, c^x, c^y)`, `a` of `v`, if the twists of `v` are zero.
* **`tgt_frI`**: `Θ(p)` is the operator `1 + ∑_j η'_j (κ̂ - ρ) ρ'_j` in the trivializations of the necks, near the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Orientation

open SFT.Filler

/-- `κ̂_a - ρ_a` depends only on the values for `s ≥ R/2 - 3`. -/
theorem difOp_congr {ι : Type} [Fintype ι] {ℓ m : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) (hk : 2 ≤ ℓ + m) {a : ℂ} (hL : a ≠ 0 → 6 ≤ glLength a)
    {x y : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf0 : a ≠ 0 → ∀ b (y : ℝ × ℝ), 0 < y.1 → glLength a / 2 - 3 ≤ y.1 → f b y = 0) (ha' : ‖a‖ < 1 / 4) (hf : IsRep hk (x - y) f) :
    difOp h0 hmono hβ a m x = difOp h0 hmono hβ a m y := by
  by_cases ha : a = 0
  · rw [ha, difOp_apply, difOp_apply, SFT.gluCut_zero, SFT.gluCut_zero, rhoOp_zero, rhoOp_zero, sub_self, sub_self]
  · rw [← sub_eq_zero, ← map_sub]
    exact difOp_eq_zero hβ hk ha ha' (hL ha) hf (hf0 ha)

end SFT.Orientation

namespace SFT.NeckSystem

open EndSystem EndSystem.EndBundle SFT.Filler SFT.Orientation

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (n : 𝒩) (M : NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))

/-- **A form is the extension of its reading**, if both are zero for `s ≤ S`. -/
theorem eq_of_formReads {S : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) {ζ : (B.sp ℓ hℓ) 0} {d : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0} (hr : 𝒮.FormReads n S ζ d)
    (hd : ∀ (hk : 2 ≤ ℓ + 0) g, IsRep hk d g → ∀ b (y : ℝ × ℝ), 0 < y.1 → y.1 ≤ S → g b y = 0)
    (h0 : ∀ b (y : ℝ × ℝ), 0 < y.1 → y.1 ≤ S → B.ev hℓ 0 (X.polar ((𝒮.𝓔 n).φ b) y) ζ = 0) (h1 : ∀ y ∉ W.pts, (𝒮.𝓔 n).Off y → B.ev hℓ 0 y ζ = 0) : M.η' 0 d = ζ := by
  have hk : 2 ≤ ℓ + 0 := hℓ
  obtain ⟨g, hg⟩ := exists_isRep_one hk d
  obtain ⟨a1, a2⟩ := M.η'_spec 0 hk d g hg
  refine 𝒮.form_ext n (fun b p hp => (a1 b p hp).trans ?_) fun y hy hO => (a2 y hy hO).trans (h1 y hy hO).symm
  rcases le_or_gt p.1 S with h | h
  · rw [hd hk g hg b p hp h, map_zero, smul_zero, h0 b p hp h, _root_.zero_apply]
  have hs := (𝒮.𝒯 n).le_s₀ b
  have hy : X.polar ((𝒮.𝓔 n).φ b) p ∉ W.pts := ((𝒮.𝓔 n).disk b).polar_notMem hp.le
  rw [← hr hk g hg b p h, (𝒮.𝒯 n).κ_one (by linarith), mul_one, map_smul, smul_smul, sgn_mul_sgn, one_smul, ((𝒮.𝒯 n).T b).L'_L p (hs.trans_lt (by linarith)), (B.ev_mem_forms ζ).1.proj hy]

/-- The restriction of a form and its reading agree for `s > S`. -/
theorem sub_of_formReads {S : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) {ζ : (B.sp ℓ hℓ) 0} {d : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0} (hr : 𝒮.FormReads n S ζ d) :
    ∃ (hk : 2 ≤ ℓ + 0) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι), IsRep hk (M.ρ' 0 ζ - d) f ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 → S < y.1 → f b y = 0 := by
  have hk : 2 ≤ ℓ + 0 := hℓ
  obtain ⟨g, hg⟩ := exists_isRep_one hk d
  obtain ⟨u, h1, h2⟩ := M.ρ'_spec 0 hk ζ
  refine ⟨hk, _, sub_eq_neg_add (M.ρ' 0 ζ) d ▸ neg_one_smul ℝ d ▸ hg.lin h1 (-1), fun b y hy hy' => ?_⟩
  rw [h2 b y hy, (𝒮.𝒯 n).κ_one (by linarith), mul_one, hr hk g hg b y hy']
  module

end SFT.NeckSystem

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- **The gluing parameters** of the point `kcen + v`, if the twists of `v` are zero. -/
theorem aK_kcen_add (C : SecCoord X 𝒜 h) (v : (KSrc X 𝒜 h) 0) (hv : ∀ z, twL X 𝒜 h v z = 0) (j : Pr X.B) : aK C j (kcen X 𝒜 h + v) = glP X j (evN X (pvL X 𝒜 h v) j) := by
  cases j with
  | inr e => exact zero_add (v.1.2.1 e)
  | inl z =>
    have h1 : kerIncl X 𝒜 h 0 (kcen X 𝒜 h + v).1.2.2 = SecSp.cen 𝒜 h X.v₀ + kerIncl X 𝒜 h 0 v.1.2.2 := by rw [← kerIncl_kcen_add C v, add_sub_cancel]
    have h2 : (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (kcen X 𝒜 h + v)).1 = (ZSp.par X.v₀).1 z + (kerIncl X 𝒜 h 0 v.1.2.2).1.1 z :=
      (C.T.rd_par z (kerIncl X 𝒜 h 0 (kcen X 𝒜 h + v).1.2.2)).trans (congrArg (fun ξ : (SecSp 𝒜 h) 0 => ξ.1.1 z) h1)
    have h3 : (kcen X 𝒜 h + v).1.1 (ifaceIdx X.hB z) = v.1.1 (ifaceIdx X.hB z) := zero_add _
    change parGl (perOf X.B z.1.1) ((kcen X 𝒜 h + v).1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) (kcen X 𝒜 h + v)).1) = _
    rw [h2, h3]
    have h4 : ((kerIncl X 𝒜 h 0 v.1.2.2).1.1 z).2.2.2 = 0 := hv z
    change orbitGluing _ _ (((ZSp.par X.v₀).1 z).2.1 + _ - (((ZSp.par X.v₀).1 z).1 + _)) (((ZSp.par X.v₀).1 z).2.2.2 + ((kerIncl X 𝒜 h 0 v.1.2.2).1.1 z).2.2.2) =
      orbitGluing _ _ (((ZSp.par X.v₀).1 z).2.1 + _ - (((ZSp.par X.v₀).1 z).1 + _)) (((ZSp.par X.v₀).1 z).2.2.2 + 0)
    rw [h4]
    rfl

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} (G : GaugeOps Fc)

theorem evM_frI (η : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (y : (NodedSurface.sigma X.Y).S) : evM 𝒜 h y (frI 𝒜 h η) = (mapBundle 𝒜 h.free).ev le_rfl 0 y η := (mapBundle 𝒜 h).formsFree_ev le_rfl 0 η y

/-- The insertion of `D_a x` at the pair `j` is the extension on the neck. -/
theorem insert_eq {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (hM : ∀ j, Matched C j (𝒯 j))
    (M : ∀ i, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 i) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 i) ((pairSystem (h := h) 𝒯).hmono i)) (j : Pr X.B) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ p, GaugeDom C S p → ∀ x : (pairY X j) 0, frI 𝒜 h ((M j).η' 0 (GaugeOps.dif (C := C) p j 0 x)) = G.T j 0 (GaugeOps.dif (C := C) p j 0 x) := by
  obtain ⟨S₁, h1⟩ := formReads_of_readsPair C hM j (Fc.s₀ + 2)
  refine ⟨max S₁ (((pairSystem (h := h) 𝒯).𝒯 j).s₀ + 2), fun S hS p hp x => ?_⟩
  have hk : 2 ≤ 2 + 0 := le_rfl
  set d := GaugeOps.dif (C := C) p j 0 x with hd
  obtain ⟨g, hg⟩ := exists_isRep_one hk d
  have hv : ∀ (hk : 2 ≤ 2 + 0) g, IsRep hk d g → ∀ b (y : ℝ × ℝ), 0 < y.1 → y.1 ≤ S → g b y = 0 := fun hk g hg b y hy hy' => GaugeOps.dif_values hp j hg b hy (by linarith)
  have e0 : frI 𝒜 h ((frI 𝒜 h).symm (G.T j 0 d)) = G.T j 0 d := (frI 𝒜 h).apply_symm_apply _
  have hr : ReadsPair C j (Fc.s₀ + 2) (frI 𝒜 h ((frI 𝒜 h).symm (G.T j 0 d))) d := fun hk g hg b s t hst => by
    rw [e0]; exact (G.T_rep j hk d g hg).1 b (s, t) hst
  have h2 := h1 S ((le_max_left _ _).trans hS) _ d hr
  have hev : ∀ y, (mapBundle 𝒜 h.free).ev le_rfl 0 y ((frI 𝒜 h).symm (G.T j 0 d)) = evM 𝒜 h y (G.T j 0 d) := fun y => by rw [← evM_frI, e0]
  have hpts : ∀ y, y ∉ (endSystem δ X.hB).free.pts → y ∉ (endSystem δ X.hB).pts := fun y hy => by rwa [EndSystem.free_pts] at hy
  refine (congrArg (frI 𝒜 h) ((pairSystem (h := h) 𝒯).eq_of_formReads j (M j) ((le_max_right _ _).trans hS) h2 hv (fun b y hy hy' => ?_) fun y hy hO => ?_)).trans e0
  · refine (hev _).trans ((G.T_rep j hk d g hg).2 _ (hpts _ (((pairEnds X j).disk b).polar_notMem hy.le)) fun b' z' hz' e => ?_)
    have e' : (NodedSurface.sigma X.Y).polar ((pairEnds X j).φ b) y = (NodedSurface.sigma X.Y).polar ((pairEnds X j).φ (!b')) z' := by
      refine e.trans ?_
      change _ = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, !(!b')))) z'
      rw [Bool.not_not]
    have h3 := (pairEnds X j).polar_eq hy.le hz'.le e'
    exact hv hk g hg _ _ hz' (by linarith)
  · refine (hev _).trans ((G.T_rep j hk d g hg).2 _ (hpts _ hy) fun b' z' hz' e => absurd ?_ (hO (!b') z' hz'))
    refine e.trans ?_
    change _ = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart (pairPt (j, !(!b')))) z'
    rw [Bool.not_not]

/-- **The change of the target, read on the necks.** -/
theorem tgt_frI [DecidableEq (Pr X.B)] {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (hM : ∀ j, Matched C j (𝒯 j))
    (M : ∀ i, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 i) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 i) ((pairSystem (h := h) 𝒯).hmono i)) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∀ p, GaugeDom C S p → ∀ x, G.tgt p 0 (frI 𝒜 h x) = frI 𝒜 h (tgtS (𝒮 := pairSystem (h := h) 𝒯) (m := 0) M X.hβ (fun j => aK C j p) x) := by
  choose S₁ h1 using fun j => insert_eq G hM M j
  choose S₂ h2 using fun j => formReads_of_readsPair C hM j (Fc.s₀ + 3)
  obtain ⟨S₃, h3⟩ := Finite.exists_le S₁
  obtain ⟨S₄, h4⟩ := Finite.exists_le S₂
  obtain ⟨S₅, h5⟩ := Finite.exists_le fun j => (𝒯 j).s₀ + 2
  refine ⟨max (max S₃ 0) (max S₄ S₅ + 1), fun S hS p hp x => ?_⟩
  have s1 : S₃ ≤ S := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have s2 : 0 ≤ S := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have s3 : max S₄ S₅ ≤ S - 1 := by linarith [(le_max_right (max S₃ 0) (max S₄ S₅ + 1)).trans hS]
  have hk : 2 ≤ 2 + 0 := le_rfl
  rw [GaugeOps.tgt, patchFam_apply, patchSum_apply]
  refine Eq.trans ?_ ((congrArg (frI 𝒜 h) (tgtS_apply (𝒮 := pairSystem (h := h) 𝒯) (m := 0) M X.hβ (fun j => aK C j p) x)).trans ((map_add (frI 𝒜 h) _ _).trans (congrArg (frI 𝒜 h x + ·) (map_sum (frI 𝒜 h) _ _)))).symm
  refine congrArg (frI 𝒜 h x + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← h1 j S ((h3 j).trans s1) p hp]
  refine congrArg (fun y => frI 𝒜 h ((M j).η' 0 y)) ?_
  -- the two restrictions
  have hr : ReadsPair C j (Fc.s₀ + 3) (frI 𝒜 h x) (G.R j 0 (frI 𝒜 h x)) := fun hk g hg b s t hst => by
    have hs0 := Fc.one_le
    rw [G.R_rep j hk _ g hg b (s, t) (by change 0 < s; linarith), cutAt_one (by change _ ≤ s; linarith), one_smul]
  have hF := h2 j (S - 1) (((h4 j).trans (le_max_left _ _)).trans s3) x _ hr
  obtain ⟨hk2, f, a1, a2⟩ := (pairSystem (h := h) 𝒯).sub_of_formReads j (M j) (((h5 j).trans (le_max_right _ _)).trans s3) hF
  have e : ∀ y, GaugeOps.dif (C := C) p j 0 y = difOp (ℓ := 2) (wtP_pos X j).le (wtP_mono X j) X.hβ (aK C j p) 0 y := fun y => by
    rw [difOp_apply, sub_eq_add_neg, ← neg_one_smul ℝ]; rfl
  rw [e]
  change _ = difOp (ℓ := 2) (wtP_pos X j).le (wtP_mono X j) X.hβ (aK C j p) 0 ((M j).ρ' 0 x)
  exact (difOp_congr X.hβ hk2 (fun ha => by linarith [hp.2 j ha]) (fun ha b y hy hy' => a2 b y hy (by linarith [hp.2 j ha])) (norm_glE (hp.1.2 j)) a1).symm

end SFT.Filler
