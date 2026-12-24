import GWMemoir.General.BubbleTreeState

/-!
# Smaller discs in a small disk structure

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Section 2.1 and Remark 4.10 (p. 104).  If the coordinates `z_x` of a small disk structure are
replaced by `l z_x`, `l ≥ 2`, and the gluing parameters `c_x` by `l² c_x`, then the glued surface does not
change.

* `shrinkDisks`, `shrinkPar`: the coordinates `l z_x` and the parameters `l² c_x`.
* **`shrinkIso`**, `shrinkIso_proj`: the isomorphism of the glued surfaces.
* **`GluedSeq.shrink`**, `GluedSeq.pull_shrink`: the presentation of a sequence with the smaller discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

lemma holChart_scl_chart {k : AlmostComplexStructure E2 X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (h : HolChart k φ) (l : SphereScale) : HolChart k (scl l φ) := by
  have h1 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (l.1 : ℂ) * z)
  have h2 : ContDiff ℝ ∞ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).symm :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (l.1 : ℂ)⁻¹ * z)
  have h3 := holChart_trans (X := X) (k := k) h.smoothChart
    (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) h1 h2 fun z hz v => by
      have hd : ∀ v, fderiv ℝ (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero) z v = l.1 * v := fun v => by
        have h2 : HasFDerivAt (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero)
            ((ContinuousLinearMap.mul ℝ ℂ) l.1) z := ((ContinuousLinearMap.mul ℝ ℂ) l.1).hasFDerivAt
        rw [h2.fderiv]; rfl
      have hr : readE φ k.J z v = Complex.I * v := by
        rw [readE_of_holChart h hz, nodeBel_Jc_apply]
      rw [hd, hd]
      exact (congrArg ((l.1 : ℂ) * ·) hr).trans (by ring)
  exact ⟨h3.smooth, h3.smooth_symm, h3.holo⟩

lemma mem_scl_target {φ : OpenPartialHomeomorph X.S ℂ} {l : SphereScale} {z : ℂ}
    (h : z / l.1 ∈ φ.target) : z ∈ (scl l φ).target := by
  rw [scl, OpenPartialHomeomorph.trans_target]
  refine ⟨trivial, ?_⟩
  have h1 : (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).symm z = z / l.1 := by
    rw [Homeomorph.symm_apply_eq]; exact (mul_div_cancel₀ z l.ne_zero).symm
  change (Homeomorph.mulLeft₀ (l.1 : ℂ) l.ne_zero).symm z ∈ φ.target
  rwa [h1]

lemma SphereScale.norm_div_le (l : SphereScale) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z / l.1‖ ≤ 1 / l.1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos]
  exact div_le_div_of_nonneg_right hz l.pos.le

lemma SphereScale.one_div_le (l : SphereScale) : 1 / l.1 ≤ 1 := by
  rw [div_le_one l.pos]; linarith [l.2]

variable (𝒟 : SmallDiskStructure X) (l : SphereScale)

lemma scl_image_subset (x : nodalPts X) :
    (scl l (𝒟.chart x)).symm '' closedBall 0 1 ⊆ (𝒟.chart x).symm '' closedBall 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z / l.1, by
    simpa using (l.norm_div_le (by simpa using hz)).trans l.one_div_le, (scl_symm z).symm⟩

/-- **The coordinates `l z_x`.** -/
def shrinkDisks : SmallDiskStructure X where
  chart x := scl l (𝒟.chart x)
  hol x := by
    have h := holChart_scl_chart (k := X.j) ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩ l
    exact ⟨h.smooth, h.smooth_symm, h.holo⟩
  mem x := by rw [scl_source]; exact 𝒟.mem x
  zero x := by rw [scl_apply, 𝒟.zero, mul_zero]
  target x z hz := mem_scl_target (𝒟.target x (by
    simpa using (l.norm_div_le (by simpa using hz)).trans l.one_div_le))
  disjoint x y hxy := (𝒟.disjoint x y hxy).mono (scl_image_subset 𝒟 l x) (scl_image_subset 𝒟 l y)
  marked x i h := 𝒟.marked x i (scl_image_subset 𝒟 l x h)

variable {𝒟 l}

lemma mem_shrink_cdisk {x : nodalPts X} {p : X.S} {r : ℝ} :
    p ∈ (shrinkDisks 𝒟 l).cdisk x r ↔ p ∈ (𝒟.chart x).source ∧ l.1 * ‖𝒟.chart x p‖ ≤ r := by
  change p ∈ (scl l (𝒟.chart x)).source ∧ ‖scl l (𝒟.chart x) p‖ ≤ r ↔ _
  rw [scl_source, scl_apply, l.norm_mul]

lemma mem_shrink_disk {x : nodalPts X} {p : X.S} {r : ℝ} :
    p ∈ (shrinkDisks 𝒟 l).disk x r ↔ p ∈ (𝒟.chart x).source ∧ l.1 * ‖𝒟.chart x p‖ < r := by
  change p ∈ (scl l (𝒟.chart x)).source ∧ ‖scl l (𝒟.chart x) p‖ < r ↔ _
  rw [scl_source, scl_apply, l.norm_mul]

variable (l) in
/-- **The parameters `l² c_x`.** -/
def shrinkPar (c : PlumbingPar X) (hc : ∀ x, l.1 ^ 2 * ‖c.at' x‖ < 1) : PlumbingPar X :=
  ⟨fun e => (l.1 : ℂ) ^ 2 * c.1 e, fun e => by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ nodalPts X := (mem_nodalPts_of_mem_nodes he).1
      have h1 := hc ⟨a, ha⟩
      have h2 : nodeOf ⟨a, ha⟩ = ⟨s(a, b), he⟩ := Subtype.ext
        (eq_nodeOf (x := ⟨a, ha⟩) he (Sym2.mem_mk_left _ _)).symm
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos, ← h2]
      exact h1⟩

variable {c : PlumbingPar X} (hc : ∀ x, l.1 ^ 2 * ‖c.at' x‖ < 1)

lemma shrinkPar_at (x : nodalPts X) : (shrinkPar l c hc).at' x = (l.1 : ℂ) ^ 2 * c.at' x := rfl

lemma norm_shrinkPar (x : nodalPts X) : ‖(shrinkPar l c hc).at' x‖ = l.1 ^ 2 * ‖c.at' x‖ := by
  rw [shrinkPar_at, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l.pos]

lemma shrinkPar_eq_zero_iff (x : nodalPts X) : (shrinkPar l c hc).at' x = 0 ↔ c.at' x = 0 := by
  rw [shrinkPar_at, mul_eq_zero]; exact or_iff_right (pow_ne_zero 2 l.ne_zero)

/-- The points which survive the gluing with the smaller discs. -/
lemma mem_shrink_dom_iff {p : X.S} : p ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc) ↔
    ∀ x, c.at' x ≠ 0 → p ∈ (𝒟.chart x).source → l.1 * ‖c.at' x‖ < ‖𝒟.chart x p‖ := by
  have hl := l.pos
  have key : ∀ x : nodalPts X, l.1 * ‖𝒟.chart x p‖ ≤ l.1 ^ 2 * ‖c.at' x‖ ↔ ‖𝒟.chart x p‖ ≤ l.1 * ‖c.at' x‖ :=
    fun x => by rw [pow_two, mul_assoc]; exact mul_le_mul_iff_of_pos_left hl
  constructor
  · intro h x h0 h1
    have h2 := h x (mt (shrinkPar_eq_zero_iff hc x).1 h0)
    rw [mem_shrink_cdisk, norm_shrinkPar, key] at h2
    exact not_le.1 fun h3 => h2 ⟨h1, h3⟩
  · intro h x h0 h1
    rw [mem_shrink_cdisk, norm_shrinkPar, key] at h1
    exact absurd h1.2 (not_le.2 (h x (mt (shrinkPar_eq_zero_iff hc x).2 h0) h1.1))

lemma shrink_dom_subset : (shrinkDisks 𝒟 l).dom (shrinkPar l c hc) ⊆ 𝒟.dom c := fun p hp x h0 h1 => by
  have h2 := (mem_shrink_dom_iff hc).1 hp x h0 h1.1
  have h3 := h1.2
  nlinarith [norm_nonneg (c.at' x), l.2]

lemma shrink_relAt {x : nodalPts X} {p q : X.S}
    (h : (shrinkDisks 𝒟 l).RelAt (shrinkPar l c hc) x p q) : 𝒟.RelAt c x p q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [mem_shrink_disk] at h1 h2
  have h4 : ((l.1 : ℂ) * 𝒟.chart x p) * ((l.1 : ℂ) * 𝒟.chart (partner x) q) = (l.1 : ℂ) ^ 2 * c.at' x := h3
  refine ⟨mt (shrinkPar_eq_zero_iff hc x).2 h0, ⟨h1.1, ?_⟩, ⟨h2.1, ?_⟩, ?_⟩
  · nlinarith [norm_nonneg (𝒟.chart x p), l.2, h1.2]
  · nlinarith [norm_nonneg (𝒟.chart (partner x) q), l.2, h2.2]
  · refine mul_left_cancel₀ (pow_ne_zero 2 l.ne_zero) ?_
    rw [← h4]; ring

lemma shrink_relAt_of {x : nodalPts X} {p q : X.S} (h : 𝒟.RelAt c x p q)
    (hp : p ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) (hq : q ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) :
    (shrinkDisks 𝒟 l).RelAt (shrinkPar l c hc) x p q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl := l.pos
  have h4 := (mem_shrink_dom_iff hc).1 hp x h0 h1.1
  have h5 := (mem_shrink_dom_iff hc).1 hq (partner x) (by rwa [c.at_partner]) h2.1
  rw [c.at_partner] at h5
  have h6 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) q‖ = ‖c.at' x‖ := by rw [← norm_mul, h3]
  have h7 : 0 < ‖c.at' x‖ := norm_pos_iff.2 h0
  have aux : ∀ a b : ℝ, 0 ≤ a → a * b = ‖c.at' x‖ → l.1 * ‖c.at' x‖ < b → l.1 * a < 1 := by
    intro a b ha hab hb
    by_contra hcon
    rw [not_lt] at hcon
    have h8 : b ≤ l.1 * a * b := le_mul_of_one_le_left (by nlinarith) hcon
    rw [mul_assoc, hab] at h8
    linarith
  refine ⟨mt (shrinkPar_eq_zero_iff hc x).1 h0, mem_shrink_disk.2 ⟨h1.1, ?_⟩,
    mem_shrink_disk.2 ⟨h2.1, ?_⟩, ?_⟩
  · exact aux _ _ (norm_nonneg _) h6 h5
  · exact aux _ _ (norm_nonneg _) (by rw [mul_comm]; exact h6) h4
  · change ((l.1 : ℂ) * 𝒟.chart x p) * ((l.1 : ℂ) * 𝒟.chart (partner x) q) = (l.1 : ℂ) ^ 2 * c.at' x
    rw [← h3]; ring

lemma shrink_injOn {p q : X.S} (hp : p ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc))
    (hq : q ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) (h : 𝒟.proj c p = 𝒟.proj c q) :
    p = q ∨ ∃ x, (shrinkDisks 𝒟 l).RelAt (shrinkPar l c hc) x p q :=
  ((SmallDiskStructure.proj_eq_iff (shrink_dom_subset hc hp) (shrink_dom_subset hc hq)).1 h).imp_right
    fun ⟨x, hx⟩ => ⟨x, shrink_relAt_of hc hx hp hq⟩

lemma shrink_surjOn (w : 𝒟.Glued c) :
    ∃ p ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc), 𝒟.proj c p = w := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ 𝒟.dom c, 𝒟.proj c q = w := GluingRel.exists_rep (G := 𝒟.plumb c) w
  have hl := l.pos
  by_cases h : q ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)
  · exact ⟨q, h, rfl⟩
  · rw [mem_shrink_dom_iff] at h
    push Not at h
    obtain ⟨x, h0, h1, h2⟩ := h
    have h7 : 0 < ‖c.at' x‖ := norm_pos_iff.2 h0
    have h8 := hc x
    have h3 : ‖𝒟.chart x q‖ < 1 := by nlinarith [l.2]
    have h4 : ‖c.at' x‖ < ‖𝒟.chart x q‖ := not_le.1 fun h4 => hq x h0 ⟨h1, h4⟩
    have h5 := SmallDiskStructure.relAt_trans h0 (⟨h1, h3⟩ : q ∈ 𝒟.disk x 1) h4
    refine ⟨𝒟.trans c x q, (mem_shrink_dom_iff hc).2 fun y hy0 hy => ?_, ?_⟩
    · have h6 : ‖𝒟.chart x q‖ * ‖𝒟.chart (partner x) (𝒟.trans c x q)‖ = ‖c.at' x‖ := by
        rw [← norm_mul, h5.2.2.2]
      have h9 : l.1 * ‖c.at' x‖ < ‖𝒟.chart (partner x) (𝒟.trans c x q)‖ := by
        by_contra hcon
        rw [not_lt] at hcon
        have h10 : ‖c.at' x‖ ≤ (l.1 * ‖c.at' x‖) * (l.1 * ‖c.at' x‖) := by
          conv_lhs => rw [← h6]
          exact mul_le_mul h2 hcon (norm_nonneg _) (by positivity)
        nlinarith
      by_cases hyx : y = partner x
      · subst hyx; rwa [c.at_partner]
      · refine not_le.1 fun h10 => hyx ?_
        exact SmallDiskStructure.eq_of_mem ⟨hy, by nlinarith [hc y, l.2, norm_nonneg (c.at' y)]⟩
          (SmallDiskStructure.disk_subset_cdisk _ _ h5.2.2.1)
    · exact h5.proj_eq.symm

/-! ### The isomorphism -/

variable (𝒟) in
/-- The comparison map on the glued surface. -/
def shrinkGlued : (shrinkDisks 𝒟 l).Glued (shrinkPar l c hc) → 𝒟.Glued c :=
  ((shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)).lift (𝒟.proj c)

lemma shrinkGlued_rel (a b : X.S) (hab : ((shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)).rel a b) :
    𝒟.proj c a = 𝒟.proj c b := by
  obtain ⟨ξ, hξ⟩ := hab
  exact (shrink_relAt hc hξ).proj_eq

lemma shrinkGlued_proj {a : X.S} (ha : a ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) :
    shrinkGlued 𝒟 hc ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) = 𝒟.proj c a :=
  GluingRel.lift_proj (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) (shrinkGlued_rel hc) ha

lemma shrinkGlued_continuous : Continuous (shrinkGlued 𝒟 (l := l) hc) :=
  continuous_iff_continuousAt.2 fun w => by
    obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) w
    exact GluingRel.continuousAt_lift (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc))
      (shrinkGlued_rel hc) ha (GluingRel.continuousAt_proj (G := 𝒟.plumb c) (shrink_dom_subset hc ha))

lemma shrinkGlued_bijective : Bijective (shrinkGlued 𝒟 (l := l) hc) := by
  constructor
  · intro w w' hw
    obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) w
    obtain ⟨b, hb, rfl⟩ := GluingRel.exists_rep (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) w'
    have h1 : 𝒟.proj c a = 𝒟.proj c b :=
      (shrinkGlued_proj hc ha).symm.trans (hw.trans (shrinkGlued_proj hc hb))
    exact (GluingRel.proj_eq_iff (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) ha hb).2
      (shrink_injOn hc ha hb h1)
  · intro w
    obtain ⟨a, ha, h1⟩ := shrink_surjOn (l := l) hc w
    exact ⟨_, (shrinkGlued_proj hc ha).trans h1⟩

variable (𝒟 l) in
/-- The comparison map as a homeomorphism. -/
def shrinkHomeo : (shrinkDisks 𝒟 l).Glued (shrinkPar l c hc) ≃ₜ 𝒟.Glued c :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (shrinkGlued_bijective hc)) (shrinkGlued_continuous hc)

lemma shrinkHomeo_proj {a : X.S} (ha : a ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) :
    shrinkHomeo 𝒟 l hc ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) = 𝒟.proj c a :=
  shrinkGlued_proj hc ha

variable {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)

include hk in
lemma shrink_agreesOn : (shrinkDisks 𝒟 l).AgreesOn k := fun x p hp => hk x p (by
  rw [mem_shrink_cdisk] at hp
  exact ⟨hp.1, by nlinarith [norm_nonneg (𝒟.chart x p), l.2, hp.2]⟩)

/-- **Smaller discs do not change the glued surface.** -/
def shrinkIso : ((shrinkDisks 𝒟 l).glueC (shrinkPar l c hc) k (shrink_agreesOn hk)).Iso (𝒟.glueC c k hk) := by
  have key : ∀ a ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc),
      HolMapAt ((shrinkDisks 𝒟 l).glueC (shrinkPar l c hc) k (shrink_agreesOn hk)) (𝒟.glueC c k hk)
        (shrinkHomeo 𝒟 l hc) ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) ∧
      HolMapAt (𝒟.glueC c k hk) ((shrinkDisks 𝒟 l).glueC (shrinkPar l c hc) k (shrink_agreesOn hk))
        (shrinkHomeo 𝒟 l hc).symm (𝒟.proj c a) := by
    intro a ha
    have ha' := shrink_dom_subset hc ha
    obtain ⟨φ, hφ, haφ, -⟩ := p1so_exists_holChart (withJ X k) a
    obtain ⟨U, hU, haU, hUd, hUi⟩ := GluingRel.exists_injOn
      (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) ha
    obtain ⟨V, hV, haV, hVd, hVi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) ha'
    set φ₁ : OpenPartialHomeomorph X.S ℂ := φ.restrOpen (U ∩ V) (hU.inter hV) with hφ₁
    have s1 : φ₁.source ⊆ U := fun _ hp => hp.2.1
    have s2 : φ₁.source ⊆ V := fun _ hp => hp.2.2
    have c1 : P1soHolChart (withJ X k) φ₁ :=
      SmallDiskStructure.P1soHolChart_restrOpen hφ (hU.inter hV)
    have d1 := SmallDiskStructure.pushChart_hol (𝒟 := shrinkDisks 𝒟 l)
      (c := shrinkPar l c hc) (s1.trans hUd) (hUi.mono s1) (shrink_agreesOn hk) c1
    have d2 := SmallDiskStructure.pushChart_hol (𝒟 := 𝒟) (c := c) (s2.trans hVd) (hVi.mono s2) hk c1
    have a1 : a ∈ φ₁.source := ⟨haφ, haU, haV⟩
    have e1 := shrinkHomeo_proj hc ha
    have e2 : SmallDiskStructure.pushChart φ₁ (s1.trans hUd) (hUi.mono s1)
        ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) = φ₁ a :=
      SmallDiskStructure.pushChart_proj (𝒟 := shrinkDisks 𝒟 l) _ _ a1
    have h1 := holMapAt_of_mul (Y := (shrinkDisks 𝒟 l).glueC (shrinkPar l c hc) k (shrink_agreesOn hk))
      (Y' := 𝒟.glueC c k hk) (shrinkHomeo 𝒟 l hc) d1 d2
      (y := (shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) (by
        rw [SmallDiskStructure.pushChart_source]; exact ⟨a, a1, rfl⟩) (by
        rw [SmallDiskStructure.pushChart_source]; exact ⟨a, a1, e1.symm⟩) one_ne_zero (by
        rw [e2]
        filter_upwards [φ₁.open_target.mem_nhds (φ₁.map_source a1)] with z hz
        have g4 := φ₁.map_target hz
        have g5 : shrinkHomeo 𝒟 l hc ((SmallDiskStructure.pushChart φ₁ (s1.trans hUd)
            (hUi.mono s1)).symm z) = 𝒟.proj c (φ₁.symm z) := shrinkHomeo_proj hc (hUd (s1 g4))
        rw [g5, SmallDiskStructure.pushChart_proj _ _ g4, φ₁.right_inv hz, one_mul])
    rw [e1] at h1
    exact h1
  refine isoOfHol (shrinkHomeo 𝒟 l hc) (fun w => ?_) (fun w => ?_) (fun i => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := GluingRel.exists_rep (G := (shrinkDisks 𝒟 l).plumb (shrinkPar l c hc)) w
    exact (key a ha).1
  · obtain ⟨a, ha, h1⟩ := shrink_surjOn (l := l) hc w
    rw [← h1]; exact (key a ha).2
  · exact shrinkHomeo_proj hc (SmallDiskStructure.marked_mem_dom (𝒟 := shrinkDisks 𝒟 l) i)
  · have hn : ∀ y : nodalPts X, c.at' y = 0 → shrinkHomeo 𝒟 l hc
        ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) y.1) = 𝒟.proj c y.1 := fun y h0 =>
      shrinkHomeo_proj hc ((SmallDiskStructure.nodal_mem_dom_iff y).2 ((shrinkPar_eq_zero_iff hc y).2 h0))
    ext e
    constructor
    · rintro ⟨_, ⟨y, h0, rfl⟩, rfl⟩
      have h1 := (shrinkPar_eq_zero_iff hc y).1 h0
      exact ⟨y, h1, (Sym2.map_mk _ _ _).trans (congrArg₂ (fun a b => s(a, b)) (hn y h1)
        (hn (partner y) (by rw [PlumbingPar.at_partner]; exact h1)))⟩
    · rintro ⟨y, h0, rfl⟩
      exact ⟨_, ⟨y, (shrinkPar_eq_zero_iff hc y).2 h0, rfl⟩, (Sym2.map_mk _ _ _).trans
        (congrArg₂ (fun a b => s(a, b)) (hn y h0)
          (hn (partner y) (by rw [PlumbingPar.at_partner]; exact h0)))⟩

lemma shrinkIso_proj {a : X.S} (ha : a ∈ (shrinkDisks 𝒟 l).dom (shrinkPar l c hc)) :
    (shrinkIso hc hk).φ ((shrinkDisks 𝒟 l).proj (shrinkPar l c hc) a) = 𝒟.proj c a :=
  shrinkHomeo_proj hc ha

/-! ### Sequences -/

/-- **The presentation of a sequence with smaller discs.** -/
def GluedSeq.shrink {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (l : SphereScale)
    (hc : ∀ n, ∀ x, l.1 ^ 2 * ‖(D.c n).at' x‖ < 1) : GluedSeq Y where
  X := D.X
  𝒟 := shrinkDisks D.𝒟 l
  c n := shrinkPar l (D.c n) (hc n)
  k := D.k
  agrees n := shrink_agreesOn (D.agrees n)
  iso n := (shrinkIso (hc n) (D.agrees n)).trans (D.iso n)
  c_lim x := by simpa only [shrinkPar_at, mul_zero] using (D.c_lim x).const_mul ((l.1 : ℂ) ^ 2)
  k_lim := D.k_lim

lemma GluedSeq.pull_shrink {Q : Type} {Y : ℕ → NodalSurface m} (D : GluedSeq Y) (l : SphereScale)
    (hc : ∀ n, ∀ x, l.1 ^ 2 * ‖(D.c n).at' x‖ < 1) (U : ∀ n, (Y n).S → Q) {n : ℕ} {q : D.X.S}
    (hq : q ∈ (shrinkDisks D.𝒟 l).dom (shrinkPar l (D.c n) (hc n))) :
    (D.shrink l hc).pull U n q = D.pull U n q :=
  congrArg (fun p => U n ((D.iso n).φ p)) (shrinkIso_proj (hc n) (D.agrees n) hq)

end GWMemoir.General
