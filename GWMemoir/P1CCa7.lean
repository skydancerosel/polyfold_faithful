import GWMemoir.P1CCa6
import GWMemoir.P1NN81
import GWMemoir.P1NN103
import GWMemoir.NodeQHSphere
import GWMemoir.P1CptEtaObj

/-!
# The corner charts near two nodes: the collapsing section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and
Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

At the second node of the chain `A – B – C` both spheres are ghosts.  On `twoSpheres` with the
map `u₀ = (id, e₂)` such a section is `ζ + ξ_c`, with a small `ζ` and a fixed section `ξ_c` for
which `exp_{u₀}(ξ_c)` is constant near the node.  Here the cut-off of `ξ_c` lies close to the node,
so that the readings are at most `1/4`:

* `p1ccCc = cut(199/200, 399/400)`, `p1ccCf = -c Γ⁻¹ φ`, `p1ccCe = p1ncExt p1ccCf`;
* **`p1ccCe_neck`**: its reading at the node, `(-c φ, 0)`, of norm `≤ 1/8`;
* **`p1cc_neck_add`**: the readings of two sections add up;
* **`p1cc_neck_near`**: for small `x`, the section `η_x + ξ_c` has a reading of norm `≤ 1/4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The field -/

/-- The cut-off near the node. -/
def p1ccCc : S2 → ℝ := p1nsCut (199 / 200) (399 / 400)

lemma p1ccCc_zero {y : S2} (h : p1nsHt y ≤ 199 / 200) : p1ccCc y = 0 :=
  p1nsCut_eq_zero (by norm_num) h

lemma p1ccCc_one {y : S2} (h : 399 / 400 ≤ p1nsHt y) : p1ccCc y = 1 :=
  p1nsCut_eq_one (by norm_num) h

lemma p1ccCc_mem (y : S2) : 0 ≤ p1ccCc y ∧ p1ccCc y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma p1ccCc_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ p1ccCc := contMDiff_p1nsCut _ _

/-- **The collapsing field with the cut-off near the node.** -/
def p1ccCf (y : S2) : E2 := p1ccCc y • p1nf3Fld y

lemma p1ccCf_zero {y : S2} (h : p1nsHt y ≤ 199 / 200) : p1ccCf y = 0 := by
  rw [p1ccCf, p1ccCc_zero h, zero_smul]

lemma p1ccCf_pt2 : p1ccCf (pt 2) = 0 := by rw [p1ccCf, p1nf3_fld_pt2, smul_zero]

/-- **The reading of the field**: `Γ_{y → e₂} ξ_c(y) = -c(y) φ(y)`. -/
lemma p1ccCf_read {y : S2} (hy : y ≠ -pt 2) :
    tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (p1ccCf y) = -(p1ccCc y • φp y) := by
  rw [p1ccCf, map_smul, p1nf3_fld_read hy]
  by_cases h : p1nsHt y ≤ 199 / 200
  · rw [p1ccCc_zero h]; simp
  · rw [p1nf3_cut_one (by linarith [not_le.1 h]), one_smul, smul_neg]

theorem p1ccCf_sm : P1NCSm p1ccCf := by
  intro x
  refine ((p1ccCc_smooth.contMDiffOn (s := (extChartAt 𝓘(ℝ, E2) x).source)).smul
    (p1nf3_fld_sm x)).congr fun y _ => ?_
  rw [p1ccCf, map_smul]; rfl

/-- **The collapsing section** along `u₀`. -/
abbrev p1ccCe : Section E2 twoSpheres := p1ncExt p1ccCf

lemma p1ccCe_inr (y : S2) : p1ccCe (Sum.inr y) = 0 := p1ccCf_pt2

/-! ## 2. Its reading at the node -/

/-- Above the height `199/200` the chart at `e₂` has norm `≤ 1/8`. -/
lemma p1cc_norm_phi {y : S2} (hy : 199 / 200 ≤ p1nsHt y) : ‖φp y‖ ≤ 1 / 8 := by
  have hne : y ≠ -pt 2 := by
    intro h; rw [h, p1nsHt_neg_two] at hy; norm_num at hy
  rw [p1ng_norm_phi hne]
  have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hne
  have e := p1nsHt_symm (nodeU_chart y)
  rw [nodeU_chart.left_inv hsrc] at e
  rw [e, le_div_iff₀ (by positivity)] at hy
  have hr := norm_nonneg (nodeU_chart y)
  nlinarith

/-- The reading `(-c φ, 0)`. -/
def p1ccCz : twoSpheres.S → E2 := Sum.elim (fun y => -(p1ccCc y • φp y)) fun _ => 0

lemma p1ccCz_norm (z : twoSpheres.S) : ‖p1ccCz z‖ ≤ 1 / 8 := by
  rcases z with y | y
  · change ‖-(p1ccCc y • φp y)‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (p1ccCc_mem y).1]
    by_cases h : p1nsHt y ≤ 199 / 200
    · rw [p1ccCc_zero h, zero_mul]; norm_num
    · have h1 := p1cc_norm_phi (not_le.1 h).le
      nlinarith [(p1ccCc_mem y).1, (p1ccCc_mem y).2, norm_nonneg (φp y)]
  · change ‖(0 : E2)‖ ≤ _
    rw [norm_zero]; norm_num

lemma p1ccCz_smooth : NodeSecSmooth p1ccCz := by
  refine ⟨fun y => ?_, contMDiff_const⟩
  change ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => -(p1ccCc y • φp y)) y
  by_cases hy : y = -pt 2
  · have ho : IsOpen {y : S2 | p1nsHt y < 199 / 200} :=
      isOpen_lt contMDiff_p1nsHt.continuous continuous_const
    have hy' : p1nsHt y < 199 / 200 := by rw [hy, p1nsHt_neg_two]; norm_num
    refine (contMDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hy'] with z hz
    rw [p1ccCc_zero (le_of_lt hz), zero_smul, neg_zero]
  · exact (p1ccCc_smooth.contMDiffAt.smul (contMDiffAt_extChartAt' (by
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact p1ns_mem_source hy))).neg

/-- **The reading of the collapsing section at the node.** -/
theorem p1ccCe_neck {d : ℝ} (hd : d < 2 * Real.pi) : P1NGluNeck 1 d p1ccCe p1ccCz where
  sob := sobInvSec_of_smooth p1ccCz_smooth hd
  small z := (p1ccCz_norm z).trans_lt (by norm_num)
  main y hy _ := (p1ccCf_read hy).symm
  ghost y := (p1ccCe_inr y).symm

/-! ## 3. Sums of readings -/

section Add

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1cc_hloc_add {ζ₁ ζ₂ : twoSpheres.S → E2} {x : twoSpheres.S}
    (h₁ : SobInvHloc 3 ζ₁ x) (h₂ : SobInvHloc 3 ζ₂ x) : SobInvHloc 3 (ζ₁ + ζ₂) x :=
  SobInvAt.add h₁ h₂

lemma p1cc_sob_hloc {d : ℝ} {ζ : twoSpheres.S → E2} (h : SobInvSec 3 d ζ) {x : twoSpheres.S}
    (hx : ∀ p ∈ twoSpheres.nodes, x ∉ p) : SobInvHloc 3 ζ x := by
  have hn : s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  rcases x with y | y
  · refine (sobInvHloc_inl_iff ζ y).2 (h.hloc_inl fun e => hx _ hn ?_)
    rw [e]; exact Sym2.mem_mk_left _ _
  · refine (sobInvHloc_inr_iff ζ y).2 (h.hloc_inr fun e => hx _ hn ?_)
    rw [e]; exact Sym2.mem_mk_right _ _

include hA in
/-- A reading agrees with `p1nfZeta` on the necks. -/
lemma p1cc_neck_polar (hs0 : ∀ j, 1 ≤ A.s0 j) {η : Section E2 twoSpheres}
    {ζ : twoSpheres.S → E2} (hma : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ < 1 →
      ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
    (hgh : ∀ y : S2, ζ (Sum.inr y) = η (Sum.inr y)) (j : Fin A.nn) :
    (∀ p : ℝ × ℝ, A.s0 j ≤ p.1 → ζ (twoSpheres.polar (A.hol j) p) =
      p1nfZeta η (twoSpheres.polar (A.hol j) p)) ∧ ζ (A.node j) = p1nfZeta η (A.node j) := by
  have hl : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ < 1 → ζ (Sum.inl y) = p1nfZeta η (Sum.inl y) :=
    fun y hy hy' => (hma y hy hy').trans (p1nfZeta_inl η hy hy').symm
  have hr : ∀ y : S2, ζ (Sum.inr y) = p1nfZeta η (Sum.inr y) := fun y =>
    (hgh y).trans (p1nfZeta_inr η y).symm
  rcases A.node_cases j with hn | hn
  · refine ⟨fun p hp => ?_, ?_⟩
    · have hh : A.hol j = holChartInl := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p = (Sum.inl (p1ng1Pt (p.1 - 1) p.2) : S22) := by
        rw [hh, p1ng1Pt, sub_add_cancel]; exact nodeSec_holChartInl_symm (expPolar p)
      rw [e3]
      refine hl _ (p1ng1_pt_ne _ _) ?_
      by_cases h2 : 2 ≤ p.1
      · exact lt_of_le_of_lt (p1ng1_norm_phi_pt (s := p.1 - 1) (by linarith) p.2) (by norm_num)
      · refine p1nf3_norm_phi_lt (lt_of_lt_of_le (by norm_num : (3 : ℝ) / 5 < 4 / 5) ?_)
        have := p1nf3_ht_neck (s := p.1 - 1) (by linarith [hs0 j]) p.2
        exact this
    · rw [hn]
      exact hl _ (pt_ne_neg 2) (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)
  · refine ⟨fun p hp => ?_, ?_⟩
    · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
      rw [e3]; exact hr _
    · rw [hn]; exact hr _

include hA in
/-- **The readings of two sections add up**, for a sum which is represented by blocks. -/
theorem p1cc_neck_add (hs0 : ∀ j, 1 ≤ A.s0 j) {η₁ η₂ : Section E2 twoSpheres}
    {ζ₁ ζ₂ : twoSpheres.S → E2} (h₁ : P1NGluNeck 1 (δ 0) η₁ ζ₁) (h₂ : P1NGluNeck 1 (δ 0) η₂ ζ₂)
    {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (η₁ + η₂) v)
    (hs : ∀ z, ‖ζ₁ z + ζ₂ z‖ < 1) : P1NGluNeck 1 (δ 0) (η₁ + η₂) (ζ₁ + ζ₂) := by
  have hmain : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ < 1 → (ζ₁ + ζ₂) (Sum.inl y) =
      tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y ((η₁ + η₂) (Sum.inl y)) := fun y hy h => by
    refine (congrArg₂ (· + ·) (h₁.main y hy h) (h₂.main y hy h)).trans ?_
    exact (map_add _ _ _).symm
  have hgh : ∀ y : S2, (ζ₁ + ζ₂) (Sum.inr y) = (η₁ + η₂) (Sum.inr y) := fun y =>
    congrArg₂ (· + ·) (h₁.ghost y) (h₂.ghost y)
  have hpol : ∀ j : Fin A.nn, (∀ p : ℝ × ℝ, A.s0 j ≤ p.1 →
      (ζ₁ + ζ₂) (twoSpheres.polar (A.hol j) p) =
        p1nfZeta (η₁ + η₂) (twoSpheres.polar (A.hol j) p)) ∧
      (ζ₁ + ζ₂) (A.node j) = p1nfZeta (η₁ + η₂) (A.node j) := p1cc_neck_polar hA hs0 hmain hgh
  refine ⟨⟨h₁.sob.1.add h₂.sob.1, fun q hq x hx => ?_, fun x hx => ?_⟩, hs, hmain, hgh⟩
  · obtain ⟨j, rfl⟩ := A.nodal_node q hq x hx
    refine ⟨A.hol j, A.isHol j, A.s0 j, fun p hp => ⟨(A.neck_chart j p hp).1, by
      rw [extChartAt_model_space_eq_id]; exact mem_univ _⟩, fun ℓ => ?_⟩
    have hm := p1nz_neck_memH (A := p1NAtlas A hA) hr j ℓ
    refine (congrArg (MemH 3 (δ 0)) (funext fun p => ?_)).mp hm
    by_cases hp : p.1 ≤ A.s0 j
    · have e : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      change Real.smoothTransition (p.1 - A.s0 j) * _ = Real.smoothTransition (p.1 - A.s0 j) * _
      rw [e, zero_mul, zero_mul]
    · have e1 := p1nfZeta_polar hA (η₁ + η₂) j (hs0 j) (not_le.1 hp).le
      have e2 := p1nfZeta_node (η₁ + η₂) j
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      change _ = Real.smoothTransition (p.1 - A.s0 j) *
        ℓ ((ζ₁ + ζ₂) (twoSpheres.polar (A.hol j) p) - (ζ₁ + ζ₂) (A.node j))
      rw [(hpol j).1 p (not_le.1 hp).le, (hpol j).2, e1, e2]
      rfl
  · refine p1sr_isHlocNear_of twoSpheres twoSpheres_target
      (h₁.sob.1.add h₂.sob.1).continuousAt ?_
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
      p1cc_hloc_add (p1cc_sob_hloc h₁.sob hx) (p1cc_sob_hloc h₂.sob hx)

/-- **For small `x` the section `η_x + ξ_c` has a reading of norm at most `1/4`.** -/
theorem p1cc_neck_near (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j)
    (hδ : δ 0 < 2 * Real.pi) {b : (p1NEuSc hA δ h0 hmono hD) 0}
    (hb : p1NEta hA δ h0 hmono hD b = p1ccCe) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r → ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD (x + b)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4 := by
  obtain ⟨r, hr, h⟩ := p1ng1_exists_neck hA δ h0 hmono hD hs0
  refine ⟨r / 2, by positivity, fun x hx => ?_⟩
  obtain ⟨ζ, hN, hζ⟩ := h (x + x) (lt_of_le_of_lt (norm_add_le _ _) (by linarith))
  have e : p1NEta hA δ h0 hmono hD (x + x) = (2 : ℝ) • p1NEta hA δ h0 hmono hD x := by
    rw [p1ce_eta_add, two_smul]
  have hN' : P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) fun z => (1 / 2 : ℝ) • ζ z := by
    refine ⟨nodeQH_sobInvSec_smul hN.sob _, fun z => ?_, fun y hy hy' => ?_, fun y => ?_⟩
    · have := hζ z
      rw [norm_smul]; norm_num; linarith
    · rw [hN.main y hy hy', e]
      change (1 / 2 : ℝ) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y
        ((2 : ℝ) • (p1NEta hA δ h0 hmono hD x (Sum.inl y) : E2)) = _
      rw [map_smul, smul_smul]; norm_num
    · rw [hN.ghost y, e]
      change (1 / 2 : ℝ) • ((2 : ℝ) • (p1NEta hA δ h0 hmono hD x (Sum.inr y) : E2)) = _
      rw [smul_smul]; norm_num
  have hs : ∀ z, ‖(1 / 2 : ℝ) • ζ z + p1ccCz z‖ ≤ 1 / 4 := fun z => by
    have h1 := hζ z
    have h2 := p1ccCz_norm z
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]; norm_num; linarith
  have hrep := (p1NEta_spec hA δ h0 hmono hD (x + b)).2.2.1
  rw [p1ce_eta_add, hb] at hrep
  refine ⟨_, ?_, hs⟩
  rw [p1ce_eta_add, hb]
  exact p1cc_neck_add hA hs0 hN' (p1ccCe_neck hδ) hrep fun z => (hs z).trans_lt (by norm_num)

end Add

end GWMemoir
