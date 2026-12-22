import GWMemoir.P1NN96
import GWMemoir.P1NN80
import GWMemoir.P1NN12
import GWMemoir.P1Inp20

/-!
# The section with replaced necks, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Theorem 2.57
and Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

For `η′ = η(p1ng1Pre σ h bg T n)` (`GWMemoir.P1NN96`) and an atlas whose necks at the node start at
`s₀ = 1`, write `y(s, t) = χ⁻¹(e^{−2π(s + 1 + it)})`:

* `p1ng1_neck_ext`: two continuous sections whose neck functions agree a.e. on `0 < s < b` agree at
  the points `y(s, t)`, `1 ≤ s < b`, of the necks;
* **`p1ng1_pre_low`**: if the neck part `n_k` and `T` agree on the overlap `σ < s < σ + 1` of the
  two parts, then `η′ = η_T` at the points of both spheres of height `< ht(y(σ + 1, 0))`;
* **`p1ng1_pre_neck`**: beyond the cut, `s > σ + 1`, the neck functions of `η′` are those of `n_k`:
  the hypotheses `hc`, `hX`, `hY` of `GWMemoir.p1nf2_neck_chart` with `S = σ + 1 − h`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-- The point `χ⁻¹(e^{−2π(s + 1 + it)})` of the neck. -/
def p1ng1Pt (s t : ℝ) : S2 := nodeU_chart.symm (expPolar (s + 1, t))

/-- The height of `y(s, t)` is strictly increasing in `s`. -/
lemma p1ng1_ht_pt_lt {s s' : ℝ} (t t' : ℝ) :
    p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt s' t') ↔ s < s' := by
  rw [p1ng1Pt, p1ng1Pt, p1nsHt_symm, p1nsHt_symm, norm_expPolar, norm_expPolar]
  set r := Real.exp (-2 * Real.pi * (s + 1, t).1) with hr
  set r' := Real.exp (-2 * Real.pi * (s' + 1, t').1) with hr'
  have h0 : 0 < r := Real.exp_pos _
  have h0' : 0 < r' := Real.exp_pos _
  have e : r' < r ↔ s < s' := by
    rw [hr, hr', Real.exp_lt_exp]
    simp only
    constructor
    · intro h; nlinarith [Real.pi_pos]
    · intro h; nlinarith [Real.pi_pos]
  rw [← e, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

section Ext

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

lemma p1ng1_crd_inj {v w : E2} (h : ∀ k : Fin p1mcN, crd k v = crd k w) : v = w :=
  (Module.finBasis ℝ E2).ext_elem h

lemma p1ng1_pt_ne (s t : ℝ) : p1ng1Pt s t ≠ -pt 2 := nodeSa_chi_symm_ne _

/-- **Sections with the same neck functions.**  If `β c + w` for `η` and `η′` agree a.e. on
`0 < s < b` in the neck `j` (`j` the node of the main sphere or of the ghost sphere), then
`η = η′` at the points `y(s, t)`, `1 ≤ s < b`, of that neck. -/
theorem p1ng1_neck_ext_X (hs0 : A.s0 (glNodeX A) = 1) {η η' : Section E2 twoSpheres}
    (hη : IsContSection p1NFold η) (hη' : IsContSection p1NFold η') {b : ℝ}
    (h : ∀ k, ∀ᵐ y ∂cyl, y.1 < b →
      Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k η' +
          neckRep (p1NAtlas A hA) (glNodeX A) k η' y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k η +
          neckRep (p1NAtlas A hA) (glNodeX A) k η y) {s : ℝ} (hs : 1 ≤ s) (hsb : s < b) (t : ℝ) :
    η' (Sum.inl (p1ng1Pt s t)) = η (Sum.inl (p1ng1Pt s t)) := by
  have hc : ∀ ζ : Section E2 twoSpheres, IsContSection p1NFold ζ → ∀ k, ContinuousOn
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeX A) k ζ y) (Ioo 0 b ×ˢ univ) := fun ζ hζ k =>
    ((Real.smoothTransition.continuous.comp continuous_fst).mul
      continuous_const).continuousOn.add ((continuousOn_neckRep (p1NAtlas A hA)
        contMDiff_p1NFold.continuous hζ (glNodeX A) k).mono (prod_mono (fun s hs => hs.1) le_rfl))
  have hp : ∀ ζ : Section E2 twoSpheres, ∀ k s t,
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeX A) k ζ y) (s, t + 1) =
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeX A) k ζ y) (s, t) := fun ζ k s t => by
    have e := neckRep_add_one (p1NAtlas A hA) (glNodeX A) k ζ s t
    simp only
    rw [e]
  have hv : tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
      (η' (Sum.inl (p1ng1Pt s t))) = tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2)
      (p1ng1Pt s t) (η (Sum.inl (p1ng1Pt s t))) := by
    refine p1ng1_crd_inj fun k => ?_
    have e := p1nez_eq_of_ae (hc η' hη' k) (hc η hη k) (hp η' k) (hp η k)
      (by filter_upwards [h k] with y hy hy2 using hy hy2.2) (s, t) ⟨by linarith, hsb⟩
    have e1 := p1nez_rep_X hA hs0 η' k hs t
    have e2 := p1nez_rep_X hA hs0 η k hs t
    simp only [e1, e2, Real.smoothTransition.one_of_one_le hs] at e
    change crd k (tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm (expPolar (s + 1, t))) _ _ _) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (nodeU_chart.symm (expPolar (s + 1, t))) _ _ _)
    rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel] at e
    exact e
  have h0 : tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
      ((η' (Sum.inl (p1ng1Pt s t)) : E2) - η (Sum.inl (p1ng1Pt s t))) = 0 := by
    rw [map_sub, hv, sub_self]
  exact sub_eq_zero.1 (p1inw_tcc_inj (p1ns_mem_source (p1ng1_pt_ne s t)) h0)

/-- The statement of `p1ng1_neck_ext_X` in the neck of the ghost sphere. -/
theorem p1ng1_neck_ext_Y (hs0 : A.s0 (glNodeY A) = 1) {η η' : Section E2 twoSpheres}
    (hη : IsContSection p1NFold η) (hη' : IsContSection p1NFold η') {b : ℝ}
    (h : ∀ k, ∀ᵐ y ∂cyl, y.1 < b →
      Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k η' +
          neckRep (p1NAtlas A hA) (glNodeY A) k η' y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k η +
          neckRep (p1NAtlas A hA) (glNodeY A) k η y) {s : ℝ} (hs : 1 ≤ s) (hsb : s < b) (t : ℝ) :
    η' (Sum.inr (p1ng1Pt s t)) = η (Sum.inr (p1ng1Pt s t)) := by
  have hc : ∀ ζ : Section E2 twoSpheres, IsContSection p1NFold ζ → ∀ k, ContinuousOn
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeY A) k ζ y) (Ioo 0 b ×ˢ univ) := fun ζ hζ k =>
    ((Real.smoothTransition.continuous.comp continuous_fst).mul
      continuous_const).continuousOn.add ((continuousOn_neckRep (p1NAtlas A hA)
        contMDiff_p1NFold.continuous hζ (glNodeY A) k).mono (prod_mono (fun s hs => hs.1) le_rfl))
  have hp : ∀ ζ : Section E2 twoSpheres, ∀ k s t,
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeY A) k ζ y) (s, t + 1) =
      (fun y : ℝ × ℝ => Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k ζ +
        neckRep (p1NAtlas A hA) (glNodeY A) k ζ y) (s, t) := fun ζ k s t => by
    have e := neckRep_add_one (p1NAtlas A hA) (glNodeY A) k ζ s t
    simp only
    rw [e]
  refine p1ng1_crd_inj fun k => ?_
  have e := p1nez_eq_of_ae (hc η' hη' k) (hc η hη k) (hp η' k) (hp η k)
    (by filter_upwards [h k] with y hy hy2 using hy hy2.2) (s, t) ⟨by linarith, hsb⟩
  have e1 := p1nez_rep_Y hA hs0 η' k hs t
  have e2 := p1nez_rep_Y hA hs0 η k hs t
  simp only [e1, e2, Real.smoothTransition.one_of_one_le hs] at e
  change crd k (η' (Sum.inr (nodeU_chart.symm (expPolar (s + 1, t))))) =
    crd k (η (Sum.inr (nodeU_chart.symm (expPolar (s + 1, t)))))
  rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel] at e
  exact e

/-- The disc points of the core of a disc lie in the disc. -/
lemma p1ng1_discPt_mem {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    twoSpheres.discPt (A.center i) (A.ε i) p ∈ discSet (A.center i) (A.ε i) := by
  refine ⟨discPt_mem_source twoSpheres_chartsOnto _ _ p, ?_⟩
  change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
  rw [extChartAt_discPt twoSpheres_chartsOnto, placeInv_place _ (A.ε_pos i).ne']
  exact mem_discD_of_core hp

include hA in
/-- **The points of the two spheres below the height of `y(b, 0)`** lie in the discs of the atlas or
are points `y(s, t)`, `1 ≤ s < b`, of the necks. -/
theorem p1ng1_low_cases (hG : GlueCharts A) (hs0X : A.s0 (glNodeX A) = 1)
    (hs0Y : A.s0 (glNodeY A) = 1) {b : ℝ} {g : S2} (hg : p1nsHt g < p1nsHt (p1ng1Pt b 0))
    {y : twoSpheres.S} (hy : y = Sum.inl g ∨ y = Sum.inr g) :
    (∃ i, y ∈ discSet (A.center i) (A.ε i)) ∨ ∃ s t, 1 ≤ s ∧ s < b ∧
      (y = Sum.inl (p1ng1Pt s t) ∨ y = Sum.inr (p1ng1Pt s t)) := by
  have hlt : p1nsHt g < 1 := by
    refine lt_of_lt_of_le hg ?_
    rw [p1ng1Pt, p1nsHt_symm, div_le_one (by positivity)]
    nlinarith [sq_nonneg ‖expPolar (b + 1, 0)‖]
  have hne : g ≠ pt 2 := fun h => by rw [h, p1nsHt_pt2] at hlt; exact lt_irrefl _ hlt
  rcases A.cover y with ⟨i, p, hp, hyp⟩ | ⟨j, hj | ⟨p, hp, hyp⟩⟩
  · exact Or.inl ⟨i, by rw [hyp]; exact p1ng1_discPt_mem i hp⟩
  · exfalso
    rcases sa_neck_cases hG j with rfl | rfl
    · rw [p1nez_node_X] at hj
      rcases hy with h | h <;> rw [h] at hj
      · exact hne (Sum.inl_injective hj)
      · exact Sum.inr_ne_inl hj
    · rw [p1nez_node_Y] at hj
      rcases hy with h | h <;> rw [h] at hj
      · exact Sum.inl_ne_inr hj
      · exact hne (Sum.inr_injective hj)
  · refine Or.inr ⟨p.1 - 1, p.2, ?_⟩
    have ep : expPolar (p.1 - 1 + 1, p.2) = expPolar p := by rw [sub_add_cancel]
    rcases sa_neck_cases hG j with rfl | rfl
    · have e : y = Sum.inl (p1ng1Pt (p.1 - 1) p.2) := by
        rw [hyp, p1nez_hol_X hA, p1ng1Pt, ep]
        exact p1nn_polar_inl _
      have hgp : g = p1ng1Pt (p.1 - 1) p.2 := by
        rcases hy with h | h
        · exact Sum.inl_injective (h.symm.trans e)
        · exact absurd (h.symm.trans e) Sum.inr_ne_inl
      rw [hs0X] at hp
      exact ⟨by linarith, (p1ng1_ht_pt_lt _ _).1 (hgp ▸ hg), Or.inl e⟩
    · have e : y = Sum.inr (p1ng1Pt (p.1 - 1) p.2) := by
        rw [hyp, p1nez_hol_Y hA, p1ng1Pt, ep]
        change holChartInr.symm _ = _
        exact nodeSec_holChartInr_symm _
      have hgp : g = p1ng1Pt (p.1 - 1) p.2 := by
        rcases hy with h | h
        · exact absurd (h.symm.trans e) Sum.inl_ne_inr
        · exact Sum.inr_injective (h.symm.trans e)
      rw [hs0Y] at hp
      exact ⟨by linarith, (p1ng1_ht_pt_lt _ _).1 (hgp ▸ hg), Or.inr e⟩

end Ext

/-! ## The section `η′` below and beyond the cut -/

section Pre

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσD : P1NSigDisc A)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **Below the cut the section is that of `T`.**  If on the overlap `σ < s < σ + 1` the neck
values of `n_k` (read in the longer neck, minus the background) are those of `T`, then
`η′ = η_T` at all points of both spheres of height `< ht(y(σ + 1, 0))`. -/
theorem p1ng1_pre_low (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h) (hσh : h + 1 ≤ σ)
    {bg : Fin p1mcN → (scPair δ h0 hmono) 0} (x : EU 0) {n : Fin p1mcN → (scPair δ h0 hmono) 0}
    {u v wb : Fin p1mcN → H0} (hu : ∀ k, qP δ h0 hmono 0 (u k) = (n k).2.1)
    (hv : ∀ k, qN δ h0 hmono 0 (v k) = (n k).2.2) (hb0 : ∀ k, (bg k).1 = 0)
    (hb : ∀ k, qP δ h0 hmono 0 (wb k) = (bg k).2.1) (hbN : ∀ k, (bg k).2.2 = 0)
    (hX : ∀ k, ∀ᵐ y ∂cyl, y.1 ∈ Ioo σ (σ + 1) → (n k).1 + (vl (u k)) (y.1 - h, y.2) =
      neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) +
        neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD x) y + (vl (wb k)) y)
    (hY : ∀ k, ∀ᵐ y ∂cyl, y.1 ∈ Ioo σ (σ + 1) → (n k).1 + (vl (v k)) (rfT h 0 y) =
      neckConst (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) +
        neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD x) y)
    {g : S2} (hg : p1nsHt g < p1nsHt (p1ng1Pt (σ + 1) 0)) {y : twoSpheres.S}
    (hy : y = Sum.inl g ∨ y = Sum.inr g) :
    p1NEta hA δ h0 hmono hD (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n) y =
      p1NEta hA δ h0 hmono hD x y := by
  set xp := p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n with hxp
  have hc := (p1NEta_spec hA δ h0 hmono hD x).1
  have hc' := (p1NEta_spec hA δ h0 hmono hD xp).1
  rcases p1ng1_low_cases hA hG hs0X hs0Y hg hy with ⟨i, hi⟩ | ⟨s, t, hs, hsb, rfl | rfl⟩
  · exact p1ng1_pre_disc hA δ h0 hmono hD hG hσD hσs hh bg x n i hi
  · refine p1ng1_neck_ext_X hA hs0X hc hc' (b := σ + 1) (fun k => ?_) hs hsb t
    obtain ⟨e1, e2⟩ := p1ng1_pre_X hA hD hG hσD hσs hh hσh bg x n k (hu k) (hb0 k) (hb k)
    rw [e1]
    filter_upwards [e2, hX k] with y e3 e4 hy1
    rw [e3]
    by_cases hs1 : y.1 ≤ σ
    · rw [reinsCut_zero hs1, zero_mul, add_zero]
    · rw [e4 ⟨not_le.1 hs1, hy1⟩, sub_self, mul_zero, add_zero]
  · refine p1ng1_neck_ext_Y hA hs0Y hc hc' (b := σ + 1) (fun k => ?_) hs hsb t
    obtain ⟨e1, e2⟩ := p1ng1_pre_Y hA hD hG hσD hσs hh hσh bg x n k (hv k) (hb0 k) (hbN k)
    rw [e1]
    filter_upwards [e2, hY k] with y e3 e4 hy1
    rw [e3]
    by_cases hs1 : y.1 ≤ σ
    · rw [reinsCut_zero hs1, zero_mul, add_zero]
    · rw [e4 ⟨not_le.1 hs1, hy1⟩, sub_self, mul_zero, add_zero]

/-- **Beyond the cut the neck functions are those of the node pair**: the nodal value of `η′` is
`n_k.1`; `u(s, t) = w_x(s + h, t) + w_b(s + h, t)` a.e. on `s > σ + 1 − h` and
`v(s, t) = w_y(h − s, −t)` a.e. on `s < −(σ + 1 − h)`. -/
theorem p1ng1_pre_neck {σ : ℝ} (hσs : saSig hG ≤ σ) {h : ℝ} (hh : 0 ≤ h) (hσh : h + 1 ≤ σ)
    {bg : Fin p1mcN → (scPair δ h0 hmono) 0} (x : EU 0) {n : Fin p1mcN → (scPair δ h0 hmono) 0}
    (k : Fin p1mcN) {u v wb : H0} (hu : qP δ h0 hmono 0 u = (n k).2.1)
    (hv : qN δ h0 hmono 0 v = (n k).2.2) (hb0 : (bg k).1 = 0)
    (hb : qP δ h0 hmono 0 wb = (bg k).2.1) (hbN : (bg k).2.2 = 0) {Bg : ℝ × ℝ → ℝ}
    (hBg : ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = Bg y) :
    neckConst (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD
        (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) = (n k).1 ∧
      (∀ᵐ y ∂cyl, σ + 1 - h < y.1 → (vl u) y =
        neckRep (p1NAtlas A hA) (glNodeX A) k (p1NEta hA δ h0 hmono hD
          (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) (y.1 + h, y.2) +
            Bg (y.1 + h, y.2)) ∧
      ∀ᵐ y ∂cyl, y.1 < -(σ + 1 - h) → (vl v) y =
        neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD
          (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) (h - y.1, -y.2) := by
  obtain ⟨e1, e2⟩ := p1ng1_pre_X hA hD hG hσD hσs hh hσh bg x n k hu hb0 hb
  obtain ⟨-, e4⟩ := p1ng1_pre_Y hA hD hG hσD hσs hh hσh bg x n k hv hb0 hbN
  refine ⟨e1, ?_, ?_⟩
  · have hq := (measurePreserving_shT (-h) 0).quasiMeasurePreserving
    filter_upwards [hq.ae e2, hq.ae hBg, ae_snd_mem] with y f1 f2 f3 hy
    have hsh : Neck.shT (-h) 0 y = (y.1 + h, y.2) := by
      simp only [Neck.shT, rot_of_mem f3, sub_neg_eq_add]
    rw [hsh] at f1 f2
    have f2' := f2 (by simp only; linarith)
    simp only [add_sub_cancel_right] at f1
    rw [reinsCut_one (by linarith : σ + 1 ≤ y.1 + h),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y.1 + h)] at f1
    rw [← f2']
    linarith
  · have hq := (measurePreserving_rfT h 0).quasiMeasurePreserving
    filter_upwards [hq.ae e4, ae_snd_mem] with y f1 f3 hy
    rw [rfT_rfT f3] at f1
    have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
    rw [hr1, reinsCut_one (by linarith : σ + 1 ≤ h - y.1),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ h - y.1)] at f1
    have f4 : (vl v) y = neckRep (p1NAtlas A hA) (glNodeY A) k (p1NEta hA δ h0 hmono hD
        (p1ng1Pre hA δ h0 hmono hD hG hσD hσs hh bg x n)) (rfT h 0 y) := by linarith
    rw [f4]
    obtain ⟨m, hm⟩ := rot_int y.2 0
    simp only [rfT]
    rw [hm, zero_sub]
    exact p1nez_per_int (neckRep_add_one _ _ _ _) _ _ _

end Pre

end GWMemoir
