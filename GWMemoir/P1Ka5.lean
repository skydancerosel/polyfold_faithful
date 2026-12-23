import GWMemoir.P1Ka4
import GWMemoir.P1Kb3

/-!
# The untwisted chart with one node and the parameters of a twisted one

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55, Lemma 3.17 and
Proposition 3.39 (p. 98).

* `P1kaRd`: the bound of the radius for the comparison of the bundles, a condition on the space of
  sections at the untwisted centre; `p1ka_exists_rd`: it holds for all small radii;
* `p1ka5CT`: a tree chart at the triple point with given weights;
* `p1ka5D`: the family whose charts with one node are untwisted, with the atlas, the weights and the
  radius of a given twisted chart;
* `p1ka5_In`, `p1ka5_h322`, `p1ka5_NF`, `p1ka5_hemi`: it satisfies the conditions of the comparison
  of its bundle with the forms at a smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The bound of the radius -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The bound of the radius for the comparison of the bundles**: the one of the transitions, the
one of the fibre maps at the node, a bound of the values at the marked points, and the maps stay in
the hemispheres of `u₀`. -/
structure P1kaRd (r : ℝ) : Prop where
  tr : P1hkRad hA δ h0 hmono hD r
  fib : P1kaRad hA δ h0 hmono hD r
  ev : P1esNRad hA δ h0 hmono hD p1Std r (1 / 4)
  hemi : ∀ u : (p1NEuSc hA δ h0 hmono hD) 0, ‖u‖ < r →
    P1bvgClose (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD u))

variable {hA δ h0 hmono hD} in
lemma P1kaRd.mono {r r' : ℝ} (h : P1kaRd hA δ h0 hmono hD r) (hr : r' ≤ r) :
    P1kaRd hA δ h0 hmono hD r' :=
  ⟨h.tr.mono hr, h.fib.mono hr, h.ev.mono hr, fun u hu => h.hemi u (hu.trans_le hr)⟩

/-- **The bound holds for all small radii.** -/
theorem p1ka_exists_rd (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1) :
    ∃ r > 0, P1kaRd hA δ h0 hmono hD r := by
  obtain ⟨r₁, p₁, k₁⟩ := p1hk_exists_rad hA δ h0 hmono hD h1
  obtain ⟨r₂, p₂, k₂⟩ := p1ka_exists_rad hA δ h0 hmono hD hG h1
  obtain ⟨r₃, p₃, k₃⟩ := p1es_exists_nRad hA δ h0 hmono hD (fun j => by rw [h1 j]; norm_num) p1Std
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨r₄, p₄, k₄⟩ := p1bvg_exists_rad hA δ h0 hmono hD fun j => (h1 j).ge
  exact ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min p₁ p₂) (lt_min p₃ p₄),
    k₁.mono ((min_le_left _ _).trans (min_le_left _ _)),
    k₂.mono ((min_le_left _ _).trans (min_le_right _ _)),
    k₃.mono ((min_le_right _ _).trans (min_le_left _ _)),
    fun u hu => k₄ u (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩

end Rad

/-! ## 2. A tree chart at the triple point with given weights -/

section CT

variable {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)

/-- **The tree chart at the triple point** with the weights `δ`. -/
def p1ka5CT : NTChart sphTree2 ntCentre2 :=
  { p1nb_D123.choose with δ := δ, hδ0 := hδ0, hmono := hmono, hδ := hδ }

lemma p1ka5_h1 : ∀ j, (ntA2 (p1ka5CT hδ0 hmono hδ)).s0 j = 1 := p1nb_D123.choose_spec.1

lemma p1ka5_sig : ∃ e : (p1ka5CT hδ0 hmono hδ).s = 2,
    (p1ka5CT hδ0 hmono hδ).σ = p1trcSig ∘ Fin.cast e :=
  p1nb_D123.choose_spec.2.2.2.2.2.1

lemma p1ka5_sig1 : ∃ l, (p1ka5CT hδ0 hmono hδ).σ l = Sum.inl (pt 1) := by
  obtain ⟨e, h⟩ := p1ka5_sig hδ0 hmono hδ
  exact ⟨Fin.cast e.symm 1, by rw [h]; rfl⟩

lemma p1ka5_sig0 : ∃ l, (p1ka5CT hδ0 hmono hδ).σ l = Sum.inl (pt 0) := by
  obtain ⟨e, h⟩ := p1ka5_sig hδ0 hmono hδ
  exact ⟨Fin.cast e.symm 0, by rw [h]; rfl⟩

lemma p1ka5_sig_or (l) : (p1ka5CT hδ0 hmono hδ).σ l = Sum.inl (pt 1) ∨
    (p1ka5CT hδ0 hmono hδ).σ l = Sum.inl (pt 0) := by
  obtain ⟨e, h⟩ := p1ka5_sig hδ0 hmono hδ
  have key : ∀ m : Fin 2, p1trcSig m = Sum.inl (pt 1) ∨ p1trcSig m = Sum.inl (pt 0) := fun m => by
    fin_cases m
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [h]
  exact key _

lemma p1ka5_hle : P1NBLe (p1ka5CT hδ0 hmono hδ) := by
  obtain ⟨l, hl⟩ := p1ka5_sig1 hδ0 hmono hδ
  exact p1nb_le_of_sig _ hl

lemma p1ka5_hE : P1TripObjE0 (p1ka5CT hδ0 hmono hδ) := fun _ hv =>
  ((p1nb_mem_ntEu_iff_pt _ (p1ka5_sig1 hδ0 hmono hδ) (p1ka5_sig_or hδ0 hmono hδ)
    (p1ka5_sig0 hδ0 hmono hδ)).1 hv).2

lemma p1ka5_hEc : P1TripEc (p1ka5CT hδ0 hmono hδ) := fun _ hv hη =>
  (p1nb_mem_ntEu_iff_pt _ (p1ka5_sig1 hδ0 hmono hδ) (p1ka5_sig_or hδ0 hmono hδ)
    (p1ka5_sig0 hδ0 hmono hδ)).2 ⟨hv, hη⟩

end CT

/-! ## 3. The family with untwisted charts -/

section Data

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (h1 : ∀ j, A.s0 j = 1) {D : P1hfDat} (hO : P1hfOK hA δ h0 hmono hD D)
  (hR : P1kaRd hA δ h0 hmono hD D.r)

/-- **The charts without twist** with one node, with the parameters of `D`, as the only nodal charts
of a family. -/
def p1ka5D : P1GData2 1 0 0 :=
  let D₀ := (p1gb14_exists_fit 0 0 0).choose
  { As := D₀.As, hAs := D₀.hAs, hcov := D₀.hcov, GS := D₀.GS, δs := D₀.δs, h0s := D₀.h0s,
    hmonos := D₀.hmonos, hδs := D₀.hδs, CT := p1ka5CT hδ0 hmono hδ, hle := p1ka5_hle hδ0 hmono hδ,
    hE := p1ka5_hE hδ0 hmono hδ, hEc := p1ka5_hEc hδ0 hmono hδ, hT1 := p1ka5_h1 hδ0 hmono hδ,
    A := A, hA := hA, hDN := hD, hG := hG, hσ := hσ, h1 := h1, cN := fun _ _ => p1Std,
    rN := fun _ _ => D.r, hRN := fun _ _ => by obtain ⟨_, _, _, H⟩ := hO; exact H.rad,
    hSN := fun _ _ => hR.tr.sig, lT := fun j => j.elim0, ΛT := fun j => j.elim0,
    hΛT := fun j => j.elim0, κT := fun j => j.elim0, cT := fun j => j.elim0, rT := fun j => j.elim0,
    ρT := fun j => j.elim0, hRT := fun j => j.elim0, hST := fun j => j.elim0,
    hΛo := fun j => j.elim0, hκT := fun j => j.elim0, hρT := fun j => j.elim0,
    CC₀ := D₀.CC₀, hC1 := D₀.hC1, hL := D₀.hL, κC := fun _ j => j.elim0, rC := fun _ j => j.elim0,
    hRC := fun _ j => j.elim0, hDC := fun _ j => j.elim0, εN := 1 / 4, εT := 1 / 4,
    hEN := fun _ _ => hR.ev, hET := fun j => j.elim0, hdNN := fun _ _ => p1es_std_sep,
    hdNT := fun _ _ => p1es_std_sep }

local notation "D₁" => p1ka5D hG hσ hδ0 hδ h1 hO hR

/-- The transition data of the family. -/
theorem p1ka5_In : P1G2TransIn (D₁) := p1g2_transIn_of_le _ le_rfl (Nat.zero_le _)

lemma p1ka5_std_mid : (1 / 4 : ℝ) < dist (p1Pt p1Std 1) (p1Pt p1Std 0) := by
  have h : (1 : ℝ) ≤ dist (pt 1 : S2) (pt 0) := by
    rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
    simp [pt, Fin.sum_univ_three]
  exact lt_of_lt_of_le (by norm_num) h

/-- Theorem 3.22 for the family. -/
theorem p1ka5_h322 : Theorem_3_22 (p1g2UC (D₁)) (p1g2TD (D₁) (p1ka5_In hG hσ hδ0 hδ h1 hO hR)) := by
  have hmid : ∀ s j, (D₁).εN < dist (p1Pt ((D₁).cN s j) 1) (p1Pt ((D₁).cN s j) 0) :=
    fun _ _ => p1ka5_std_mid
  refine p1g2_theorem_3_22 _ _ (p1g2fin_proper _ hmid (fun i hi o _ => ?_) fun i i' hii _ _ => ?_)
  · cases i with
    | sm => exact absurd rfl hi
    | N s j => exact p1prop9_smAt_N _ s j hmid o
    | T j => exact j.elim0
    | C s j => exact j.elim0
  · cases i with
    | sm => cases i' <;> exact absurd hii (by simp [P1gMeet2])
    | T j => exact j.elim0
    | C s j => exact j.elim0
    | N s j =>
      cases i' with
      | sm => exact absurd hii (by simp [P1gMeet2])
      | T j => exact j.elim0
      | C s j => exact j.elim0
      | N s' j' => exact absurd hii (by simp [P1gMeet2, Subsingleton.elim j j'])

/-- The fit of the tree chart. -/
def p1ka5_NF (F : P1htFit (A := A) δ D.r) : P1GBNFit (D₁) where
  C := F.C
  hA := F.hAe
  hδ := F.hδe
  hs0 := F.hs0
  hL := F.hL
  hE := F.hE
  hrR _ _ := F.hrR
  hmain := F.hmain

/-- The sections of the charts stay in the hemispheres. -/
theorem p1ka5_hemi : P1bvgHemi (D₁) where
  N _ _ u hu := hR.hemi u hu
  T j := j.elim0
  C _ j := j.elim0

end Data

end GWMemoir
