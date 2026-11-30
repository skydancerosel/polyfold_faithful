import GWMemoir.GwIsoKIns

/-!
# The reinsertion at the self-node lies in `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the space
`H^{3,δ₀}_c(S, u*TQ)`, p. 66, and the splicing core, p. 68), for the sphere with one nodal pair
`{e₂, -e₂}` (`sphereNode`).

The reinsertion `L_k` of `GWMemoir.GwIsoKIns` has no disc blocks.  Its tuples are representatives
of sections only when the far part of each neck misses the closed discs and the other neck; we
record this on the atlas (`gwIsoKI_Far`):

* the neck charts are onto `ℂ`;
* the closed discs `r² ≤ 1/8` avoid the nodal points;
* the nodal point of one neck is not in the source of the chart of another neck.

From this (by compactness):

* `gwIsoKI_exists_far`: a far bound `σ₁` such that the points with `-log|φ_j(y)|/2π > σ₁` lie
  neither on a closed disc nor on the part `s ≥ s₀` of another neck;
* `gwIsoKI_sec j F e`: the section `F(log φ_j(y) - s₀)` near the nodal point of the neck `j`, `e`
  at the nodal point (for `F` a plateau function, `SaPlFn`), continuous
  (`gwIsoKI_continuous_sec`);
* **`gwIsoKI_ins_mem`**: for `σ = gwIsoKI_sig` the reinsertion lies in `H^{3,δ₀}_c`.  For test
  functions `u^±` the tuple `L_k(c, [u⁺], [u⁻])` represents the continuous section
  `χ(s)(c + u⁺) e_k` near `e₂`, `χ(s)(c + u⁻(-s, -t)) e_k` near `-e₂`, `0` elsewhere, with
  value `c e_k` at both nodal points; these tuples are dense and `L_k` is continuous.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (reflH mulHL)

/-! ## 1. The far bound -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E}

/-- **The conditions on the atlas at the self-node**: the neck charts are onto `ℂ`, the closed
discs avoid the nodal points, and the nodal point of a neck is not in the source of the chart of
another neck. -/
structure gwIsoKI_Far (A : SectionAtlas (E := E) sphereNode u) : Prop where
  target : ∀ j, (A.hol j).target = univ
  avoid : ∀ i, ∀ p ∈ closedDisc, ∀ j, sphereNode.discPt (A.center i) (A.ε i) p ≠ A.node j
  apart : ∀ j j', j' ≠ j → A.node j' ∉ (A.hol j).source

variable {A : SectionAtlas (E := E) sphereNode u} (hF : gwIsoKI_Far A)

include hF in
lemma gwIsoKI_Far.inj : Injective A.node := fun j j' h => by
  by_contra hne
  exact hF.apart j j' (Ne.symm hne) (h ▸ (A.isHol j).1)

include hF in
lemma gwIsoKI_continuous_symm (j : Fin A.nn) : Continuous (A.hol j).symm :=
  continuousOn_univ.1 (hF.target j ▸ (A.hol j).continuousOn_symm)

include hF in
lemma gwIsoKI_symm_mem (j : Fin A.nn) (w : ℂ) : (A.hol j).symm w ∈ (A.hol j).source :=
  (A.hol j).map_target (by rw [hF.target j]; trivial)

variable (A) in
/-- The closed discs and the parts `s ≥ s₀` of the necks other than `j`. -/
def gwIsoKI_KF (j : Fin A.nn) : Set sphereNode.S :=
  (⋃ i, sphereNode.discPt (A.center i) (A.ε i) '' closedDisc) ∪
    ⋃ j' : {j' : Fin A.nn // j' ≠ j},
      (A.hol j'.1).symm '' Metric.closedBall 0 (Real.exp (-2 * Real.pi * A.s0 j'.1))

include hF in
lemma gwIsoKI_isCompact_KF (j : Fin A.nn) : IsCompact (gwIsoKI_KF A j) :=
  (isCompact_iUnion fun _ => isCompact_closedDisc.image
    (continuous_discPt (X := sphereNode) S2_target _ _)).union
    (isCompact_iUnion fun j' => (isCompact_closedBall _ _).image
      (gwIsoKI_continuous_symm hF j'.1))

include hF in
lemma gwIsoKI_node_not_mem_KF (j : Fin A.nn) : A.node j ∉ gwIsoKI_KF A j := by
  rintro (h | h)
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact hF.avoid i p hp j he
  · obtain ⟨⟨j', hj'⟩, w, -, he⟩ := mem_iUnion.1 h
    exact hF.apart j' j (Ne.symm hj') (he ▸ gwIsoKI_symm_mem hF j' w)

include hF in
/-- Near the nodal point of the neck `j` there are no points of the closed discs and of the
parts `s ≥ s₀` of the other necks. -/
lemma gwIsoKI_exists_r (j : Fin A.nn) : ∃ r > 0, ∀ y ∈ (A.hol j).source,
    ‖A.hol j y‖ < r → y ∉ gwIsoKI_KF A j := by
  have hC : IsClosed ((A.hol j).symm ⁻¹' gwIsoKI_KF A j) :=
    (gwIsoKI_isCompact_KF hF j).isClosed.preimage (gwIsoKI_continuous_symm hF j)
  have h0 : (0 : ℂ) ∉ (A.hol j).symm ⁻¹' gwIsoKI_KF A j := fun h => by
    have h' : (A.hol j).symm 0 ∈ gwIsoKI_KF A j := h
    rw [gwIso2_hol_symm_zero] at h'
    exact gwIsoKI_node_not_mem_KF hF j h'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl 0 h0
  refine ⟨r, hr, fun y hy hlt hK => hball (mem_ball_zero_iff.2 hlt) ?_⟩
  change (A.hol j).symm (A.hol j y) ∈ gwIsoKI_KF A j
  rw [(A.hol j).left_inv hy]; exact hK

include hF in
/-- **The far bound.** -/
theorem gwIsoKI_exists_far : ∃ σ₁ : ℝ, ∀ j, ∀ y ∈ (A.hol j).source,
    ‖A.hol j y‖ < Real.exp (-2 * Real.pi * σ₁) → y ∉ gwIsoKI_KF A j := by
  choose r hr hK using gwIsoKI_exists_r hF
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨(∑ j, |Real.log (r j)|) / (2 * Real.pi), fun j y hy hlt => hK j y hy (hlt.trans_le ?_)⟩
  have h1 : |Real.log (r j)| ≤ ∑ j, |Real.log (r j)| :=
    Finset.single_le_sum (f := fun j => |Real.log (r j)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  have h2 : -2 * Real.pi * ((∑ j, |Real.log (r j)|) / (2 * Real.pi)) = -∑ j, |Real.log (r j)| := by
    field_simp
  rw [h2, ← Real.exp_log (hr j)]
  exact Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log (r j))])

variable (A) in
/-- The far bound `σ₁`. -/
def gwIsoKI_sig1 : ℝ := (gwIsoKI_exists_far hF).choose

lemma gwIsoKI_sig1_spec (j : Fin A.nn) (y : sphereNode.S) (hy : y ∈ (A.hol j).source)
    (hlt : ‖A.hol j y‖ < Real.exp (-2 * Real.pi * gwIsoKI_sig1 A hF)) :
    y ∉ gwIsoKI_KF A j :=
  (gwIsoKI_exists_far hF).choose_spec j y hy hlt

variable (A) in
/-- **The reinsertion cut** `σ = |σ₁| + ∑_j |s₀(j)| + 1`. -/
def gwIsoKI_sig : ℝ := |gwIsoKI_sig1 A hF| + ∑ j, |A.s0 j| + 1

lemma gwIsoKI_sig_one : 1 ≤ gwIsoKI_sig A hF := by
  have : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [gwIsoKI_sig]; linarith [abs_nonneg (gwIsoKI_sig1 A hF)]

lemma gwIsoKI_sig_nonneg : 0 ≤ gwIsoKI_sig A hF := by linarith [gwIsoKI_sig_one hF]

lemma gwIsoKI_sig_far (j : Fin A.nn) : gwIsoKI_sig1 A hF ≤ gwIsoKI_sig A hF + A.s0 j := by
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  simp only [gwIsoKI_sig]
  linarith [le_abs_self (gwIsoKI_sig1 A hF), neg_abs_le (A.s0 j)]

end Far

/-! ## 2. The sections near a nodal point -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u}

variable (A) in
open Classical in
/-- **The section of `F` at the neck `j`**: `F(log φ_j(y) - s₀)` on the source of `φ_j` off the
nodal point, `e` at the nodal point, `0` off the source. -/
def gwIsoKI_sec (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) : Section E sphereNode := fun y =>
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then F (logE (A.hol j y) + (-A.s0 j, 0))
  else if y ∈ (A.hol j).source then e else 0

lemma gwIsoKI_sec_of_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : sphereNode.S}
    (hy : y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) :
    gwIsoKI_sec A j F e y = F (logE (A.hol j y) + (-A.s0 j, 0)) := by
  simp only [gwIsoKI_sec]; rw [if_pos hy]

lemma gwIsoKI_sec_of_zero {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : sphereNode.S}
    (hs : y ∈ (A.hol j).source) (h0 : A.hol j y = 0) : gwIsoKI_sec A j F e y = e := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => h.2 h0
  simp only [gwIsoKI_sec]; rw [if_neg this, if_pos hs]

lemma gwIsoKI_sec_of_not_mem {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} {y : sphereNode.S}
    (hs : y ∉ (A.hol j).source) : gwIsoKI_sec A j F e y = 0 := by
  have : ¬ (y ∈ (A.hol j).source ∧ A.hol j y ≠ 0) := fun h => hs h.1
  simp only [gwIsoKI_sec]; rw [if_neg this, if_neg hs]

lemma gwIsoKI_sec_node (j : Fin A.nn) (F : ℝ × ℝ → E) (e : E) :
    gwIsoKI_sec A j F e (A.node j) = e :=
  gwIsoKI_sec_of_zero (A.isHol j).1 (A.isHol j).2.1

lemma gwIsoKI_norm_lt {w : ℂ} (hw : w ≠ 0) {a : ℝ} (h : a < -Real.log ‖w‖ / (2 * Real.pi)) :
    ‖w‖ < Real.exp (-2 * Real.pi * a) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h2 : Real.log ‖w‖ < -2 * Real.pi * a := by
    have := (lt_div_iff₀ hπ).1 h; linarith
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).1 h2

/-- Where the section is not `0`, the point is the nodal point or lies on `s > σ`. -/
lemma gwIsoKI_sec_ne_zero {σ S : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) {y : sphereNode.S} (hy : gwIsoKI_sec A j F e y ≠ 0) :
    y ∈ (A.hol j).source ∧ (A.hol j y = 0 ∨
      (A.hol j y ≠ 0 ∧ ‖A.hol j y‖ < Real.exp (-2 * Real.pi * (σ + A.s0 j)))) := by
  by_cases hs : y ∈ (A.hol j).source
  · refine ⟨hs, ?_⟩
    by_cases h0 : A.hol j y = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, gwIsoKI_norm_lt h0 ?_⟩
      rw [gwIsoKI_sec_of_mem ⟨hs, h0⟩] at hy
      by_contra hle
      refine hy (hF.near _ _ ?_)
      simp only [logE_fst]
      linarith [not_lt.1 hle]
  · exact absurd (gwIsoKI_sec_of_not_mem hs) hy

variable (hFa : gwIsoKI_Far A)

include hFa in
/-- **In the polar coordinates of its neck the section reads `F`.** -/
lemma gwIsoKI_sec_polar {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    (p : ℝ × ℝ) : gwIsoKI_sec A j F e (sphereNode.polar (A.hol j) (p.1 + A.s0 j, p.2)) = F p := by
  have ht : expPolar (p.1 + A.s0 j, p.2) ∈ (A.hol j).target := by rw [hFa.target j]; trivial
  have hw : A.hol j (sphereNode.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      expPolar (p.1 + A.s0 j, p.2) := (A.hol j).right_inv ht
  rw [gwIsoKI_sec_of_mem ⟨sphereNode.polar_mem_source ht, by rw [hw]; exact expPolar_ne_zero _⟩,
    hw]
  have hper : ∀ s t, (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t + 1) =
      (fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) (s, t) := fun s t => by
    simp only [Prod.mk_add_mk, add_zero]
    exact hF.periodic _ _
  have := comp_logE_expPolar (F := fun x : ℝ × ℝ => F (x + (-A.s0 j, 0))) hper
    (p.1 + A.s0 j, p.2)
  rw [this]
  congr 1
  ext <;> simp

include hFa in
/-- **The section is continuous.** -/
theorem gwIsoKI_continuous_sec {σ S : ℝ} (j : Fin A.nn) {F : ℝ × ℝ → E} {e : E}
    (hF : SaPlFn σ S e F) : Continuous (gwIsoKI_sec A j F e) := by
  set U : Set sphereNode.S := (A.hol j).source with hU
  have hUo : IsOpen U := (A.hol j).open_source
  set G : ℝ × ℝ → E := fun x => F (x + (-A.s0 j, 0)) with hGdef
  have hGs : ContDiff ℝ ∞ G := hF.smooth.comp (contDiff_id.add contDiff_const)
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) := fun s t => by
    simp only [hGdef, Prod.mk_add_mk, add_zero]; exact hF.periodic _ _
  have hcont : ContinuousOn (gwIsoKI_sec A j F e) U := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw : A.hol j y = 0
    · set r₀ := Real.exp (-2 * Real.pi * (S + A.s0 j)) with hr₀
      have hr₀p : 0 < r₀ := Real.exp_pos _
      have hN : (A.hol j).source ∩ A.hol j ⁻¹' Metric.ball 0 r₀ ∈ 𝓝 y :=
        ((A.hol j).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
          ⟨hy, by simp [hw, hr₀p]⟩
      refine (continuousAt_const (y := e)).congr ?_
      filter_upwards [hN] with z hz
      by_cases hz0 : A.hol j z = 0
      · exact (gwIsoKI_sec_of_zero hz.1 hz0).symm
      · rw [gwIsoKI_sec_of_mem ⟨hz.1, hz0⟩]
        symm
        refine hF.far _ _ ?_
        have hπ : 0 < 2 * Real.pi := by positivity
        have hpos : 0 < ‖A.hol j z‖ := norm_pos_iff.2 hz0
        have hlt : ‖A.hol j z‖ < r₀ := by simpa using hz.2
        have h2 : Real.log ‖A.hol j z‖ < -2 * Real.pi * (S + A.s0 j) :=
          (Real.log_lt_iff_lt_exp hpos).2 hlt
        have h3 : S + A.s0 j < -Real.log ‖A.hol j z‖ / (2 * Real.pi) := by
          rw [lt_div_iff₀ hπ]; linarith
        simp only [logE_fst]
        linarith
    · have h1 : ContinuousAt (fun y => G (logE (A.hol j y))) y :=
        (contDiffAt_comp_logE hGs hGp hw).continuousAt.comp ((A.hol j).continuousAt hy)
      have hUo' : IsOpen ((A.hol j).source ∩ A.hol j ⁻¹' {0}ᶜ) :=
        (A.hol j).isOpen_inter_preimage isOpen_compl_singleton
      refine h1.congr ?_
      filter_upwards [hUo'.mem_nhds ⟨hy, hw⟩] with z hz
      rw [gwIsoKI_sec_of_mem ⟨hz.1, hz.2⟩]
  set r₂ := Real.exp (-2 * Real.pi * (σ + A.s0 j))
  set K : Set sphereNode.S := (A.hol j).symm '' Metric.closedBall 0 r₂
  have hK : IsCompact K := (isCompact_closedBall 0 r₂).image (gwIsoKI_continuous_symm hFa j)
  have hsupp : support (gwIsoKI_sec A j F e) ⊆ K := by
    intro y hy
    obtain ⟨hs, hw⟩ := gwIsoKI_sec_ne_zero hF hy
    refine ⟨A.hol j y, ?_, (A.hol j).left_inv hs⟩
    rcases hw with hw | ⟨-, hlt⟩
    · simp only [hw, Metric.mem_closedBall, dist_self]; exact (Real.exp_pos _).le
    · simp only [Metric.mem_closedBall, dist_zero_right]; exact hlt.le
  have hKU : K ⊆ U := by
    rintro _ ⟨w, -, rfl⟩
    exact gwIsoKI_symm_mem hFa j w
  exact hcont.continuous_of_tsupport_subset hUo
    ((closure_minimal hsupp hK.isClosed).trans hKU)

include hFa in
/-- **The section vanishes on the closed discs and on the parts `s ≥ s₀` of the other necks**,
for `σ + s₀ ≥ σ₁`. -/
lemma gwIsoKI_sec_KF {σ S : ℝ} {j : Fin A.nn} {F : ℝ × ℝ → E} {e : E} (hF : SaPlFn σ S e F)
    (hσ : gwIsoKI_sig1 A hFa ≤ σ + A.s0 j) {y : sphereNode.S} (hy : y ∈ gwIsoKI_KF A j) :
    gwIsoKI_sec A j F e y = 0 := by
  by_contra hne
  obtain ⟨hs, hw | ⟨-, hlt⟩⟩ := gwIsoKI_sec_ne_zero hF hne
  · have : y = A.node j := by
      rw [← (A.hol j).left_inv hs, hw, gwIso2_hol_symm_zero]
    exact gwIsoKI_node_not_mem_KF hFa j (this ▸ hy)
  · refine gwIsoKI_sig1_spec hFa j y hs (hlt.trans_le ?_) hy
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma gwIsoKI_disc_mem_KF (j : Fin A.nn) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    sphereNode.discPt (A.center i) (A.ε i) p ∈ gwIsoKI_KF A j :=
  Or.inl (mem_iUnion.2 ⟨i, p, hp, rfl⟩)

lemma gwIsoKI_polar_mem_KF {j j' : Fin A.nn} (h : j' ≠ j) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    sphereNode.polar (A.hol j') (p.1 + A.s0 j', p.2) ∈ gwIsoKI_KF A j := by
  refine Or.inr (mem_iUnion.2 ⟨⟨j', h⟩, expPolar (p.1 + A.s0 j', p.2), ?_, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right, norm_expPolar]
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

include hFa in
lemma gwIsoKI_sec_node_other {j j' : Fin A.nn} (h : j' ≠ j) (F : ℝ × ℝ → E) (e : E) :
    gwIsoKI_sec A j F e (A.node j') = 0 :=
  gwIsoKI_sec_of_not_mem (hFa.apart j j' h)

end Sec

/-! ## 3. The representatives of the reinsertion of test functions -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

lemma gwIsoKI_crd_b (k k' : Fin (Module.finrank ℝ E)) (r : ℝ) :
    crd k' (r • Module.finBasis ℝ E k) = if k' = k then r else 0 := by
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

/-- The plateau function `χ(s)(c + g(s, t)) e_k`. -/
def gwIsoKI_F (σ c : ℝ) (g : ℝ × ℝ → ℝ) (k : Fin (Module.finrank ℝ E)) : ℝ × ℝ → E :=
  fun p => (reinsCut σ p.1 * (c + g p)) • Module.finBasis ℝ E k

lemma gwIsoKI_saPlFn {σ : ℝ} (c : ℝ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ s t, g (s, t + 1) = g (s, t)) {R : ℝ} (hgR : ∀ s t, R < |s| → g (s, t) = 0)
    (k : Fin (Module.finrank ℝ E)) :
    SaPlFn σ (|R| + |σ| + 1) (c • Module.finBasis ℝ E k) (gwIsoKI_F σ c g k) := by
  refine ⟨?_, fun s t => ?_, fun s t hs => ?_, fun s t hs => ?_⟩
  · refine ContDiff.smul ?_ contDiff_const
    exact ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_fst.sub contDiff_const)).mul (contDiff_const.add hg)
  · simp only [gwIsoKI_F, hgp]
  · simp only [gwIsoKI_F, reinsCut_zero hs, zero_mul, zero_smul]
  · have h1 : σ + 1 ≤ s := by linarith [le_abs_self σ, abs_nonneg R]
    have h2 : R < |s| := by
      rw [lt_abs]; left; linarith [le_abs_self R, abs_nonneg σ]
    simp only [gwIsoKI_F, reinsCut_one h1, hgR s t h2, add_zero, one_mul]

/-- The reflected test function `ψ(-s, -t)`. -/
def gwIsoKI_rf (ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => ψ (-p.1, -p.2)

lemma gwIsoKI_rf_props {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) :
    ContDiff ℝ ∞ (gwIsoKI_rf ψ) ∧ (∀ s t, gwIsoKI_rf ψ (s, t + 1) = gwIsoKI_rf ψ (s, t)) ∧
      ∃ R, ∀ s t, R < |s| → gwIsoKI_rf ψ (s, t) = 0 := by
  obtain ⟨R, hR⟩ := hψ.bddSupp
  refine ⟨hψ.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd.neg), fun s t => ?_,
    R, fun s t hs => hR _ _ (by rwa [abs_neg])⟩
  change ψ (-s, -(t + 1)) = ψ (-s, -t)
  have h := hψ.periodic (-s) (-(t + 1))
  rw [show -(t + 1) + 1 = -t by ring] at h
  exact h.symm

/-- **The block of the reinsertion against the plateau function**: for `σ ≥ 1`,
`χ g - c (β - χ) = β (χ (c + g) - c)` a.e. -/
lemma gwIsoKI_val_blk {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : 1 ≤ σ) (c : ℝ) {w : H0} {g : ℝ × ℝ → ℝ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] g) :
    (H.val (mulHL _ (mult_reinsCut σ (3 + 0)) w - c • saEP δ h0 hmono hσ 0) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => Real.smoothTransition p.1 * (reinsCut σ p.1 * (c + g p) - c) := by
  filter_upwards [val_add_ae (mulHL _ (mult_reinsCut σ (3 + 0)) w) (-(c • saEP δ h0 hmono hσ 0)),
    Lp.coeFn_neg (H.val (c • saEP δ h0 hmono hσ 0)), val_smul_ae c (saEP δ h0 hmono hσ 0),
    Neck.val_mulHL _ (mult_reinsCut σ (3 + 0)) w, hw,
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ)]
    with p h1 h2 h3 h4 h5 h6
  rw [sub_eq_add_neg, h1]
  have e6 : H.val (saEP δ h0 hmono hσ 0) p = saEPsi σ p.1 := h6
  have eN : H.val (-(c • saEP δ h0 hmono hσ 0)) p = -(c * saEPsi σ p.1) := by
    have := h2
    change H.val (-(c • saEP δ h0 hmono hσ 0)) p = -(H.val (c • saEP δ h0 hmono hσ 0) p) at this
    rw [this, h3]; simp only [smul_eq_mul, e6]
  have eM : H.val (mulHL _ (mult_reinsCut σ (3 + 0)) w) p = reinsCut σ p.1 * g p := by
    rw [show H.val (mulHL _ (mult_reinsCut σ (3 + 0)) w) p = _ from h4]
    change reinsCut σ p.1 * H.val w p = _
    rw [h5]
  rw [eN, eM, saEPsi]
  by_cases hp : 1 ≤ p.1
  · rw [Real.smoothTransition.one_of_one_le hp]; ring
  · rw [reinsCut_zero (by linarith [not_le.1 hp])]; ring

variable (σ c : ℝ) (φ ψ : ℝ × ℝ → ℝ) (k : Fin (Module.finrank ℝ E))

variable (A) in
/-- **The section represented by the reinsertion of `(c, [φ], [ψ])`**: `χ(s)(c + φ) e_k` near the
nodal point of `j`, `χ(s)(c + ψ(-s, -t)) e_k` near that of `πj`, `c e_k` at both. -/
def gwIsoKI_eta : Section E sphereNode :=
  gwIsoKI_sec A j (gwIsoKI_F σ c φ k) (c • Module.finBasis ℝ E k) +
    gwIsoKI_sec A (S.πn j) (gwIsoKI_F σ c (gwIsoKI_rf ψ) k) (c • Module.finBasis ℝ E k)

variable {σ c φ ψ k} (hFa : gwIsoKI_Far A) (hφ : IsTest φ) (hψ : IsTest ψ)
  (hσf : ∀ j, gwIsoKI_sig1 A hFa ≤ σ + A.s0 j)

include hφ in
lemma gwIsoKI_plFn_φ : ∃ S', SaPlFn σ S' (c • Module.finBasis ℝ E k) (gwIsoKI_F σ c φ k) :=
  let ⟨_, hR⟩ := hφ.bddSupp
  ⟨_, gwIsoKI_saPlFn c hφ.smooth hφ.periodic hR k⟩

include hψ in
lemma gwIsoKI_plFn_ψ :
    ∃ S', SaPlFn σ S' (c • Module.finBasis ℝ E k) (gwIsoKI_F σ c (gwIsoKI_rf ψ) k) :=
  let ⟨h1, h2, _, hR⟩ := gwIsoKI_rf_props hψ
  ⟨_, gwIsoKI_saPlFn c h1 h2 hR k⟩

include hFa in
lemma gwIsoKI_eta_node (j' : Fin A.nn) :
    gwIsoKI_eta A S j σ c φ ψ k (A.node j') = c • Module.finBasis ℝ E k := by
  have hne := gwIsoKI_πn_ne S j
  rcases gwIsoKI_neck_cases S hFa.inj j j' with rfl | rfl
  · simp only [gwIsoKI_eta, Pi.add_apply, gwIsoKI_sec_node,
      gwIsoKI_sec_node_other hFa hne.symm, add_zero]
  · simp only [gwIsoKI_eta, Pi.add_apply, gwIsoKI_sec_node, gwIsoKI_sec_node_other hFa hne,
      zero_add]

include hFa hφ hψ hσf in
lemma gwIsoKI_eta_disc (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    gwIsoKI_eta A S j σ c φ ψ k (sphereNode.discPt (A.center i) (A.ε i) p) = 0 := by
  obtain ⟨_, h1⟩ := gwIsoKI_plFn_φ (σ := σ) (c := c) (k := k) hφ
  obtain ⟨_, h2⟩ := gwIsoKI_plFn_ψ (σ := σ) (c := c) (k := k) hψ
  simp only [gwIsoKI_eta, Pi.add_apply]
  rw [gwIsoKI_sec_KF hFa h1 (hσf j) (gwIsoKI_disc_mem_KF j i hp),
    gwIsoKI_sec_KF hFa h2 (hσf _) (gwIsoKI_disc_mem_KF _ i hp), add_zero]

include hFa hφ hψ hσf in
lemma gwIsoKI_eta_polar_j {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    gwIsoKI_eta A S j σ c φ ψ k (sphereNode.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
      gwIsoKI_F σ c φ k p := by
  obtain ⟨_, h1⟩ := gwIsoKI_plFn_φ (σ := σ) (c := c) (k := k) hφ
  obtain ⟨_, h2⟩ := gwIsoKI_plFn_ψ (σ := σ) (c := c) (k := k) hψ
  simp only [gwIsoKI_eta, Pi.add_apply]
  rw [gwIsoKI_sec_polar hFa j h1, gwIsoKI_sec_KF hFa h2 (hσf _)
    (gwIsoKI_polar_mem_KF (gwIsoKI_πn_ne S j).symm hp), add_zero]

include hFa hφ hψ hσf in
lemma gwIsoKI_eta_polar_πj {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    gwIsoKI_eta A S j σ c φ ψ k
      (sphereNode.polar (A.hol (S.πn j)) (p.1 + A.s0 (S.πn j), p.2)) =
      gwIsoKI_F σ c (gwIsoKI_rf ψ) k p := by
  obtain ⟨_, h1⟩ := gwIsoKI_plFn_φ (σ := σ) (c := c) (k := k) hφ
  obtain ⟨_, h2⟩ := gwIsoKI_plFn_ψ (σ := σ) (c := c) (k := k) hψ
  simp only [gwIsoKI_eta, Pi.add_apply]
  rw [gwIsoKI_sec_polar hFa _ h2, gwIsoKI_sec_KF hFa h1 (hσf _)
    (gwIsoKI_polar_mem_KF (gwIsoKI_πn_ne S j) hp), zero_add]

include hFa hφ hψ in
lemma gwIsoKI_continuous_eta : Continuous (gwIsoKI_eta A S j σ c φ ψ k) := by
  obtain ⟨_, h1⟩ := gwIsoKI_plFn_φ (σ := σ) (c := c) (k := k) hφ
  obtain ⟨_, h2⟩ := gwIsoKI_plFn_ψ (σ := σ) (c := c) (k := k) hψ
  exact (gwIsoKI_continuous_sec hFa j h1).add (gwIsoKI_continuous_sec hFa _ h2)

/-- The neck representative of a section reading `χ(s)(c + g) e_k` in the polar coordinates of
the neck `jj`, with value `c e_k` at its nodal point. -/
lemma gwIsoKI_neckRep {η : Section E sphereNode} {jj : Fin A.nn} {g : ℝ × ℝ → ℝ}
    (hpol : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      η (sphereNode.polar (A.hol jj) (p.1 + A.s0 jj, p.2)) = gwIsoKI_F σ c g k p)
    (hnode : η (A.node jj) = c • Module.finBasis ℝ E k) (k' : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) : neckRep A jj k' η p = if k' = k then
      Real.smoothTransition p.1 * (reinsCut σ p.1 * (c + g p) - c) else 0 := by
  simp only [neckRep, neckConst, gwIso_tcc]
  by_cases hp : 0 ≤ p.1
  · rw [hpol p hp, hnode, gwIsoKI_F, gwIsoKI_crd_b, gwIsoKI_crd_b]
    split_ifs <;> ring
  · rw [Real.smoothTransition.zero_of_nonpos (le_of_lt (not_le.1 hp)), zero_mul]
    split_ifs <;> ring

lemma gwIsoKI_val_reflH :
    (H.val (reflH 0 0 (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hψ)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] gwIsoKI_rf ψ := by
  filter_upwards [Neck.val_reflH (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0
      (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hψ),
    (Neck.measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp
      (val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) hψ)] with p h1 h2
  refine h1.trans (h2.trans ?_)
  obtain ⟨n, hn⟩ := Neck.rot_int' 0 p.2
  change ψ (0 - p.1, Neck.rot p.2 0) = ψ (-p.1, -p.2)
  rw [hn, zero_sub, zero_sub]
  exact periodic_intT hψ.periodic _ _ n

/-- The reinsertion of a pair of test functions. -/
def gwIsoKI_xT (c : ℝ) (hφ : IsTest φ) (hψ : IsTest ψ) : (Neck.scPair δ h0 hmono) 0 :=
  (c, Neck.qPo 3 δ h0 hmono 0 (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ),
    Neck.qNo 3 δ h0 hmono 0 (toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hψ))

include hFa hσf in
/-- **The reinsertion of test functions represents the section `gwIsoKI_eta`.** -/
theorem gwIsoKI_isRep_ins {hσ : 0 ≤ σ} (hσ1 : 1 ≤ σ) (c : ℝ) :
    IsRep (gwIsoKI_eta A S j σ c φ ψ k)
      (gwIsoKI_ins S j δ h0 hmono hσ 0 k (gwIsoKI_xT c hφ hψ)) := by
  have hpj := fun p hp => gwIsoKI_eta_polar_j S j hFa hφ hψ hσf (c := c) (k := k) (p := p) hp
  have hpπ := fun p hp => gwIsoKI_eta_polar_πj S j hFa hφ hψ hσf (c := c) (k := k) (p := p) hp
  refine ⟨fun i k' => ?_, fun j' k' => ⟨?_, ?_⟩⟩
  · have e : discBlock (gwIsoKI_ins S j δ h0 hmono hσ 0 k (gwIsoKI_xT c hφ hψ)) i k' = 0 := rfl
    rw [e]
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp]
    simp only [discRep, gwIso_tcc, Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · rw [gwIsoKI_eta_disc S j hFa hφ hψ hσf i (tsupport_discCut (subset_tsupport _ hc)),
        map_zero, mul_zero]
  · change ((gwIsoKI_ins S j δ h0 hmono hσ 0 k (gwIsoKI_xT c hφ hψ)).2 (j', k')).1 =
      crd k' (gwIsoKI_eta A S j σ c φ ψ k (A.node j'))
    rw [gwIsoKI_eta_node S j hFa, gwIsoKI_crd_b]
    by_cases hk : k' = k
    · subst hk
      rw [if_pos rfl]
      rcases gwIsoKI_neck_cases S hFa.inj j j' with rfl | rfl
      · rw [gwIsoKI_ins_j]; rfl
      · rw [gwIsoKI_ins_πj]; rfl
    · rw [if_neg hk, gwIsoKI_ins_other S j hσ 0 k (fun h => hk h.1)]; rfl
  · change (H.val ((gwIsoKI_ins S j δ h0 hmono hσ 0 k (gwIsoKI_xT c hφ hψ)).2 (j', k')).2 :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    by_cases hk : k' = k
    · subst hk
      rcases gwIsoKI_neck_cases S hFa.inj j j' with rfl | rfl
      · rw [gwIsoKI_ins_j, saLamX_apply]
        refine (gwIsoKI_val_blk hσ hσ1 c (val_toH (m := 3 + 0)
          (hδ := Neck.δ_nonneg δ h0 hmono 0) hφ)).trans (Eventually.of_forall fun p => ?_)
        rw [gwIsoKI_neckRep hpj (gwIsoKI_eta_node S _ hFa _) k' p, if_pos rfl]
      · rw [gwIsoKI_ins_πj, saLamY_apply]
        refine (gwIsoKI_val_blk hσ hσ1 c (gwIsoKI_val_reflH (h0 := h0) (hmono := hmono) hψ)).trans
          (Eventually.of_forall fun p => ?_)
        rw [gwIsoKI_neckRep hpπ (gwIsoKI_eta_node S _ hFa _) k' p, if_pos rfl]
    · rw [gwIsoKI_ins_other S j hσ 0 k (fun h => hk h.1)]
      refine (val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)).trans
        (Eventually.of_forall fun p => ?_)
      rcases gwIsoKI_neck_cases S hFa.inj j j' with rfl | rfl
      · rw [gwIsoKI_neckRep hpj (gwIsoKI_eta_node S _ hFa _) k' p, if_neg hk]; rfl
      · rw [gwIsoKI_neckRep hpπ (gwIsoKI_eta_node S j hFa _) k' p, if_neg hk]; rfl

include hFa hσf in
lemma gwIsoKI_ins_mem_sub {hσ : 0 ≤ σ} (hσ1 : 1 ≤ σ) (c : ℝ) :
    gwIsoKI_ins S j δ h0 hmono hσ 0 k (gwIsoKI_xT c hφ hψ) ∈ sectionsSub A δ h0 hmono := by
  refine ⟨gwIsoKI_eta A S j σ c φ ψ k, fun x => ?_, fun x y hxy => ?_,
    gwIsoKI_isRep_ins S j hFa hφ hψ hσf hσ1 c⟩
  · simp only [gwIso_tcc]; exact (gwIsoKI_continuous_eta S j hFa hφ hψ).continuousAt
  · obtain ⟨jx, rfl⟩ := A.nodal_node _ hxy x (Sym2.mem_mk_left x y)
    obtain ⟨jy, rfl⟩ := A.nodal_node _ hxy _ (Sym2.mem_mk_right _ y)
    rw [gwIsoKI_eta_node S j hFa, gwIsoKI_eta_node S j hFa]

end Rep

/-! ## 4. The reinsertion lies in `H^{3,δ₀}_c` -/

section Mem

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hFa : gwIsoKI_Far A)
  (k : Fin (Module.finrank ℝ E))

/-- **The reinsertion at the self-node lies in `H^{3,δ₀}_c`**, for the cut `σ = gwIsoKI_sig`. -/
theorem gwIsoKI_ins_mem (x : (Neck.scPair δ h0 hmono) 0) :
    gwIsoKI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hFa) 0 k x ∈ sectionSpace A δ h0 hmono := by
  set T : Set (H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) :=
    {g | ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}
  set D : Set ((Neck.scPair δ h0 hmono) 0) :=
    univ ×ˢ ((Neck.qPo 3 δ h0 hmono 0 '' T) ×ˢ (Neck.qNo 3 δ h0 hmono 0 '' T))
  have hD : Dense D := by
    have hP : Function.Surjective (Neck.qPo 3 δ h0 hmono 0) := Submodule.mkQ_surjective _
    have hN : Function.Surjective (Neck.qNo 3 δ h0 hmono 0) := Submodule.mkQ_surjective _
    exact dense_univ.prod ((hP.denseRange.dense_image (Neck.qPo 3 δ h0 hmono 0).continuous
      (dense_test _ _)).prod (hN.denseRange.dense_image (Neck.qNo 3 δ h0 hmono 0).continuous
      (dense_test _ _)))
  have hsub : gwIsoKI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hFa) 0 k '' D ⊆
      (sectionSpace A δ h0 hmono : Set _) := by
    rintro _ ⟨⟨c, p, r⟩, ⟨-, ⟨g1, ⟨φ, hφ, rfl⟩, rfl⟩, g2, ⟨ψ, hψ, rfl⟩, rfl⟩, rfl⟩
    exact Submodule.le_topologicalClosure _ (gwIsoKI_ins_mem_sub S j hFa hφ hψ
      (gwIsoKI_sig_far hFa) (gwIsoKI_sig_one hFa) c)
  exact closure_minimal hsub (isClosed_sectionSpace A δ h0 hmono)
    (image_closure_subset_closure_image (gwIsoKI_ins S j δ h0 hmono _ 0 k).continuous
      ⟨x, hD x, rfl⟩)

end Mem

end GWMemoir
