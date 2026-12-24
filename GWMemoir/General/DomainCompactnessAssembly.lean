import GWMemoir.General.DomainCompactnessCutDisks
import GWMemoir.General.DomainCompactnessStatement

/-!
# Surfaces with long annuli as glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  Let `S` be a noded surface with disjoint annuli
(`NeckSystem`).  A noded surface `Z` is described by `S`, a structure `κ` which is equal to `j` on the annuli,
and numbers `δ_e ≠ 0`: off the annuli `Z` is `(S, κ)`, and in place of the annulus number `e` it contains the
annulus `{|δ_e| < |v| < 1}`.  Then `Z` is the glued surface `X_c`, `c_e = 4 δ_e`, of the surface `X`
obtained from `S` by cutting along the annuli.

* `CoverNeckMap 𝔑 Z κ δ`: the description.
* `NeckSystem.cutPar`: the parameters of the new surface.
* **`CoverNeckMap.exists_iso`**: `Z` is a glued surface of `X`.
* **`NeckSystem.exists_gluedSeq`**: if `κ_n → j` and `δ_n → 0`, the surfaces `Z_n` are a sequence of glued
  surfaces of `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m n : ℕ} {Y : NodalSurface m}

/-- **A noded surface `Z` described by `S`, a structure `κ` and long annuli.** -/
structure CoverNeckMap (𝔑 : NeckSystem Y n) (Z : NodalSurface m) (κ : AlmostComplexStructure E2 Y.S)
    (δ : Fin n → ℂ) where
  /-- The map of `S` without the circles. -/
  h : Y.S → Z.S
  /-- The annuli of `Z`. -/
  β : Fin n → ℂ → Z.S
  ne : ∀ e, δ e ≠ 0
  small : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2
  hβ : ∀ e v, ‖δ e‖ < ‖v‖ → ‖v‖ < 1 → HolInto Z (β e) v
  β_inj : ∀ e e' v v', ‖δ e‖ < ‖v‖ → ‖v‖ < 1 → ‖δ e'‖ < ‖v'‖ → ‖v'‖ < 1 → β e v = β e' v' →
    e = e' ∧ v = v'
  outer_eq : ∀ e, ∀ p ∈ (𝔑.v e).source, 𝔑.s e < ‖𝔑.v e p‖ → h p = β e (𝔑.v e p)
  inner_eq : ∀ e, ∀ p ∈ (𝔑.v e).source, ‖𝔑.v e p‖ < 𝔑.s e →
    h p = β e (δ e * 𝔑.v e p / (𝔑.s e ^ 2 : ℝ))
  hol : ∀ p, (∀ e, p ∉ (𝔑.v e).source) → HolMapAt (withJ Y κ) Z h p
  inj : ∀ p q, (∀ e, p ∉ (𝔑.v e).source) → (∀ e, q ∉ (𝔑.v e).source) → h p = h q → p = q
  h_ne_β : ∀ p, (∀ e, p ∉ (𝔑.v e).source) → ∀ e v, ‖δ e‖ < ‖v‖ → ‖v‖ < 1 → h p ≠ β e v
  surj : ∀ y, (∃ p, (∀ e, p ∉ (𝔑.v e).source) ∧ h p = y) ∨ ∃ e v, ‖δ e‖ < ‖v‖ ∧ ‖v‖ < 1 ∧ β e v = y
  marked : ∀ i, h (Y.marked i) = Z.marked i
  nodes : Z.nodes = Sym2.map h '' Y.nodes

namespace NeckSystem

variable (𝔑 : NeckSystem Y n)

/-! ## 1. The parameters -/

private def parVal (δ : Fin n → ℂ) (ξ : nodalPts 𝔑.cut) : ℂ :=
  Sum.elim (fun _ => 0) (fun i => 4 * δ i.1) (𝔑.nodeEquiv.symm ξ)

variable {𝔑}

private lemma parVal_old (δ : Fin n → ℂ) (x : nodalPts Y) : 𝔑.parVal δ (𝔑.oldNode x) = 0 := by
  have : 𝔑.nodeEquiv.symm (𝔑.oldNode x) = Sum.inl x := (Equiv.symm_apply_eq _).2 rfl
  rw [parVal, this]; rfl

private lemma parVal_new (δ : Fin n → ℂ) (i : NeckEnd n) :
    𝔑.parVal δ (𝔑.newNode i) = 4 * δ i.1 := by
  have : 𝔑.nodeEquiv.symm (𝔑.newNode i) = Sum.inr i := (Equiv.symm_apply_eq _).2 rfl
  rw [parVal, this]; rfl

private lemma parVal_partner (δ : Fin n → ℂ) (ξ : nodalPts 𝔑.cut) :
    𝔑.parVal δ (partner ξ) = 𝔑.parVal δ ξ := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [partner_oldNode, parVal_old, parVal_old]
  · rw [partner_newNode, parVal_new, parVal_new]; rfl

private lemma parVal_norm {δ : Fin n → ℂ} (hδ : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2) (ξ : nodalPts 𝔑.cut) :
    ‖𝔑.parVal δ ξ‖ < 1 := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [parVal_old]; simp
  · rw [parVal_new, norm_mul, Complex.norm_ofNat]
    nlinarith [hδ i.1, 𝔑.s_pos i.1, 𝔑.s_lt i.1]

variable (𝔑) in
/-- **The parameters of the new surface**: `4 δ_e` at the new nodal pair number `e`, and `0` at the old
ones. -/
def cutPar (δ : Fin n → ℂ) (hδ : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2) : PlumbingPar 𝔑.cut :=
  ⟨fun a => 𝔑.parVal δ (exists_nodeOf a).choose, fun _ => parVal_norm hδ _⟩

private lemma cutPar_at (δ : Fin n → ℂ) (hδ : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2) (ξ : nodalPts 𝔑.cut) :
    (𝔑.cutPar δ hδ).at' ξ = 𝔑.parVal δ ξ := by
  change 𝔑.parVal δ (exists_nodeOf (nodeOf ξ)).choose = _
  rcases nodeOf_eq_iff.1 (exists_nodeOf (nodeOf ξ)).choose_spec.symm with h | h
  · rw [h]
  · rw [h, parVal_partner]

lemma cutPar_old (δ : Fin n → ℂ) (hδ : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2) (x : nodalPts Y) :
    (𝔑.cutPar δ hδ).at' (𝔑.oldNode x) = 0 := (cutPar_at δ hδ _).trans (parVal_old δ x)

lemma cutPar_new (δ : Fin n → ℂ) (hδ : ∀ e, ‖δ e‖ < 𝔑.s e ^ 2) (i : NeckEnd n) :
    (𝔑.cutPar δ hδ).at' (𝔑.newNode i) = 4 * δ i.1 := (cutPar_at δ hδ _).trans (parVal_new δ i)

lemma tendsto_cutPar {ι : Type*} {l : Filter ι} {δ : ι → Fin n → ℂ}
    (hδ : ∀ a e, ‖δ a e‖ < 𝔑.s e ^ 2) (h : ∀ e, Tendsto (fun a => δ a e) l (𝓝 0))
    (ξ : nodalPts 𝔑.cut) : Tendsto (fun a => (𝔑.cutPar (δ a) (hδ a)).at' ξ) l (𝓝 0) := by
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · simp only [cutPar_old]; exact tendsto_const_nhds
  · simp only [cutPar_new]; simpa using (h i.1).const_mul 4

end NeckSystem

namespace CoverNeckMap

open NeckSystem

variable {𝔑 : NeckSystem Y n} {Z : NodalSurface m} {κ : AlmostComplexStructure E2 Y.S} {δ : Fin n → ℂ}
  (N : CoverNeckMap 𝔑 Z κ δ) {i i' : NeckEnd n} {w w' : ℂ} {p q : Y.S}

/-! ## 2. The map -/

/-- The parameter of the annulus of `Z` at the point `w` of the disc number `i`: `w`, or `δ / w`. -/
def turn (δ : Fin n → ℂ) (i : NeckEnd n) (w : ℂ) : ℂ := if i.2 then w else δ i.1 / w

/-- The map on the discs. -/
def endMap (i : NeckEnd n) (w : ℂ) : Z.S := N.β i.1 (turn δ i w)

include N in
lemma two_lt (e : Fin n) : 2 * ‖δ e‖ < 𝔑.s e := by
  nlinarith [N.small e, 𝔑.s_pos e, 𝔑.s_lt e]

include N in
lemma lt_quarter (e : Fin n) : ‖δ e‖ < 1 / 4 := by
  nlinarith [N.small e, 𝔑.s_pos e, 𝔑.s_lt e]

include N in
lemma turn_mem (h1 : ‖δ i.1‖ < ‖w‖) (h2 : ‖w‖ < 1) :
    ‖δ i.1‖ < ‖turn δ i w‖ ∧ ‖turn δ i w‖ < 1 := by
  unfold turn
  split_ifs
  · exact ⟨h1, h2⟩
  · have h0 : 0 < ‖w‖ := (norm_nonneg _).trans_lt h1
    have h3 := norm_pos_iff.2 (N.ne i.1)
    rw [norm_div]
    exact ⟨by rw [lt_div_iff₀ h0]; nlinarith, (div_lt_one h0).2 h1⟩

lemma holInto_endMap (h1 : ‖δ i.1‖ < ‖w‖) (h2 : ‖w‖ < 1) : HolInto Z (N.endMap i) w := by
  have h0 : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have h3 : AnalyticAt ℂ (turn δ i) w := by
    by_cases hi : i.2
    · exact analyticAt_id.congr (Eventually.of_forall fun z => by simp [turn, hi])
    · exact ((analyticAt_const (v := δ i.1)).div analyticAt_id h0).congr
        (Eventually.of_forall fun z => by simp [turn, hi])
  have h4 := N.turn_mem h1 h2
  exact (N.hβ i.1 _ h4.1 h4.2).comp_analytic h3

/-- The map of the ends of `S`. -/
lemma h_endPt (h1 : 𝔑.s i.1 < ‖w‖) (h2 : ‖w‖ < 1) : N.h (𝔑.endPt i w) = N.endMap i w := by
  have h3 := (𝔑.sq_lt i.1).trans h1
  have hv := v_endPt (𝔑 := 𝔑) h3 h2
  have hm := endPt_mem (𝔑 := 𝔑) h3 h2
  have h0 := ne_zero_of_lt h3
  obtain ⟨e, b⟩ := i
  cases b
  · have hf : 𝔑.flip (e, false) w = ((𝔑.s e ^ 2 : ℝ) : ℂ) / w := by simp [NeckSystem.flip]
    have hs0 : ((𝔑.s e ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (𝔑.s_pos e) 2).ne'
    have h4 : ‖𝔑.v e (𝔑.endPt (e, false) w)‖ < 𝔑.s e := by
      have := hv; simp only at this
      rw [this, ← lt_flip_false (𝔑 := 𝔑) (by rw [hf]; exact div_ne_zero hs0 h0), flip_flip h0]
      exact h1
    rw [N.inner_eq e _ hm h4]
    simp only at hv
    rw [hv, hf, endMap]
    simp only [turn, Bool.false_eq_true, if_false]
    congr 1
    rw [mul_div_assoc, div_right_comm, div_self hs0, mul_one_div]
  · have hf : 𝔑.flip (e, true) w = w := by simp [NeckSystem.flip]
    simp only [hf] at hv
    rw [N.outer_eq e _ hm (by rw [hv]; exact h1), hv]
    simp [endMap, turn]

open Classical in
/-- **The map** of the new surface to `Z`. -/
def map (x : 𝔑.cut.S) : Z.S :=
  if h : ∃ i w, ‖w‖ < 1 ∧ 𝔑.inner i w = x then N.endMap h.choose h.choose_spec.choose
  else N.h ((cut_cases x).resolve_right h).choose

lemma map_inner (hw : ‖w‖ < 1) : N.map (𝔑.inner i w) = N.endMap i w := by
  have h : ∃ i' w', ‖w'‖ < 1 ∧ 𝔑.inner i' w' = 𝔑.inner i w := ⟨i, w, hw, rfl⟩
  have h1 := h.choose_spec.choose_spec
  obtain ⟨h2, h3⟩ := inner_inj h1.1 hw h1.2
  have h4 : N.map (𝔑.inner i w) = N.endMap h.choose h.choose_spec.choose := dif_pos h
  rw [h4, h3, h2]

lemma map_outer (hp : p ∈ 𝔑.core) : N.map (𝔑.outer p) = N.h p := by
  by_cases h : ∃ i w, ‖w‖ < 1 ∧ 𝔑.inner i w = 𝔑.outer p
  · obtain ⟨i, w, hw, h⟩ := h
    obtain ⟨h1, rfl⟩ := outer_eq_inner hp hw h.symm
    rw [← h, N.map_inner hw, N.h_endPt h1 hw]
  · have h1 := ((cut_cases (𝔑.outer p)).resolve_right h).choose_spec
    have h2 : N.map (𝔑.outer p) = N.h ((cut_cases (𝔑.outer p)).resolve_right h).choose := dif_neg h
    rw [h2, outer_inj h1.1 hp h1.2]

/-! ## 3. The domain and the fibres -/

variable {ζ η : 𝔑.cut.S}

/-- The parameters. -/
abbrev par : PlumbingPar 𝔑.cut := 𝔑.cutPar δ N.small

lemma two_lt_of_mem_dom (hw : ‖w‖ < 1) :
    𝔑.inner i w ∈ 𝔑.cutDisks.dom N.par → 2 * ‖δ i.1‖ < ‖w‖ := by
  intro h
  by_contra h1
  push Not at h1
  refine h (𝔑.newNode i) (by rw [cutPar_new]; exact mul_ne_zero (by norm_num) (N.ne _)) ⟨?_, ?_⟩
  · change _ ∈ (𝔑.cutChart (𝔑.newNode i)).source
    rw [cutChart_new, scl_source]; exact inner_mem_source hw
  · change ‖𝔑.cutChart (𝔑.newNode i) (𝔑.inner i w)‖ ≤ _
    rw [cutChart_new_inner hw, cutPar_new, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith

/-- The points of the disc at a new nodal point. -/
lemma mem_disk_new {r : ℝ} (hr : r ≤ 1) (h : ζ ∈ 𝔑.cutDisks.cdisk (𝔑.newNode i) r) :
    ∃ w, 2 * ‖w‖ ≤ r ∧ 𝔑.inner i w = ζ := by
  rw [SmallDiskStructure.cdisk_eq_image hr] at h
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨z / 2, ?_, (cutChart_new_symm i z).symm⟩
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_div, Complex.norm_ofNat]; linarith

lemma inner_mem_dom (hw : ‖w‖ < 1) (h : 2 * ‖δ i.1‖ < ‖w‖) : 𝔑.inner i w ∈ 𝔑.cutDisks.dom N.par := by
  intro ξ hξ hd
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i', rfl⟩
  · exact hξ (cutPar_old _ _ x)
  · rw [cutPar_new, norm_mul, Complex.norm_ofNat] at hd
    have := N.lt_quarter i'.1
    obtain ⟨w', h1, h2⟩ := mem_disk_new (by linarith) hd
    obtain ⟨rfl, rfl⟩ := inner_inj (by linarith) hw h2
    linarith

lemma outer_mem_dom (hp : p ∈ 𝔑.core) : 𝔑.outer p ∈ 𝔑.cutDisks.dom N.par := by
  by_cases h : ∃ i w, ‖w‖ < 1 ∧ 𝔑.inner i w = 𝔑.outer p
  · obtain ⟨i, w, hw, h⟩ := h
    rw [← h]
    exact N.inner_mem_dom hw ((N.two_lt _).trans (outer_eq_inner hp hw h.symm).1)
  · intro ξ hξ hd
    rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i', rfl⟩
    · exact hξ (cutPar_old _ _ x)
    · rw [cutPar_new, norm_mul, Complex.norm_ofNat] at hd
      have := N.lt_quarter i'.1
      obtain ⟨w', h1, h2⟩ := mem_disk_new (by linarith) hd
      exact h ⟨i', w', by linarith, h2⟩

/-- Every point of the domain is a point of `S` off the annuli, or a point of a disc. -/
lemma dom_cases (hζ : ζ ∈ 𝔑.cutDisks.dom N.par) :
    (∃ p, (∀ e, p ∉ (𝔑.v e).source) ∧ 𝔑.outer p = ζ) ∨
      ∃ i w, 2 * ‖δ i.1‖ < ‖w‖ ∧ ‖w‖ < 1 ∧ 𝔑.inner i w = ζ := by
  rcases cut_cases ζ with ⟨p, hp, rfl⟩ | ⟨i, w, hw, rfl⟩
  · by_cases h : ∀ e, p ∉ (𝔑.v e).source
    · exact Or.inl ⟨p, h, rfl⟩
    · push Not at h
      obtain ⟨e, he⟩ := h
      obtain ⟨b, hb⟩ := mem_core_cases he hp
      rw [endChart_source] at hb
      obtain ⟨w, hw, rfl⟩ := hb
      exact Or.inr ⟨(e, b), w, (N.two_lt e).trans hw.1, hw.2, (outer_endPt hw.1 hw.2).symm⟩
  · exact Or.inr ⟨i, w, N.two_lt_of_mem_dom hw hζ, hw, rfl⟩

private lemma inner_mem_disk (hw : ‖w‖ < 1 / 2) : 𝔑.inner i w ∈ 𝔑.cutDisks.disk (𝔑.newNode i) 1 := by
  have h1 : ‖w‖ < 1 := hw.trans (by norm_num)
  constructor
  · change _ ∈ (𝔑.cutChart (𝔑.newNode i)).source
    rw [cutChart_new, scl_source]; exact inner_mem_source h1
  · change ‖𝔑.cutChart (𝔑.newNode i) (𝔑.inner i w)‖ < _
    rw [cutChart_new_inner h1, norm_mul, Complex.norm_ofNat]; linarith

private lemma relAt_of (h1 : 2 * ‖δ i.1‖ < ‖w‖) (h2 : 2 * ‖δ i.1‖ < ‖w'‖) (h : w * w' = δ i.1) :
    𝔑.cutDisks.RelAt N.par (𝔑.newNode i) (𝔑.inner i w) (𝔑.inner i.other w') := by
  have h3 := congrArg norm h
  rw [norm_mul] at h3
  have h0 := norm_pos_iff.2 (N.ne i.1)
  have hw : ‖w‖ < 1 / 2 := by by_contra h4; push Not at h4; nlinarith
  have hw' : ‖w'‖ < 1 / 2 := by by_contra h4; push Not at h4; nlinarith
  refine ⟨by rw [cutPar_new]; exact mul_ne_zero (by norm_num) (N.ne _), inner_mem_disk hw, ?_, ?_⟩
  · rw [partner_newNode]; exact inner_mem_disk hw'
  · rw [partner_newNode, cutPar_new]
    change 𝔑.cutChart (𝔑.newNode i) (𝔑.inner i w) *
      𝔑.cutChart (𝔑.newNode i.other) (𝔑.inner i.other w') = _
    rw [cutChart_new_inner (by linarith), cutChart_new_inner (by linarith), ← h]; ring

/-- Identified points have the same image. -/
lemma map_eq_of_relAt {ξ : nodalPts 𝔑.cut} (h : 𝔑.cutDisks.RelAt N.par ξ ζ η) :
    N.map ζ = N.map η := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · exact absurd (cutPar_old _ _ x) h0
  · rw [partner_newNode] at h2 h3
    obtain ⟨w, hw, rfl⟩ := mem_disk_new le_rfl ⟨h1.1, h1.2.le⟩
    obtain ⟨w', hw', rfl⟩ := mem_disk_new le_rfl ⟨h2.1, h2.2.le⟩
    have hw1 : ‖w‖ < 1 := by linarith
    have hw1' : ‖w'‖ < 1 := by linarith
    change 𝔑.cutChart (𝔑.newNode i) (𝔑.inner i w) *
      𝔑.cutChart (𝔑.newNode i.other) (𝔑.inner i.other w') = _ at h3
    rw [cutChart_new_inner hw1, cutChart_new_inner hw1', cutPar_new] at h3
    have h4 : w * w' = δ i.1 := by linear_combination h3 / 4
    have h5 : w ≠ 0 := fun h => N.ne i.1 (by rw [← h4, h, zero_mul])
    have h6 : w' ≠ 0 := fun h => N.ne i.1 (by rw [← h4, h, mul_zero])
    rw [N.map_inner hw1, N.map_inner hw1', endMap, endMap]
    obtain ⟨e, b⟩ := i
    simp only at h4
    cases b
    · simp [turn, NeckEnd.other, ← h4, h5]
    · simp [turn, NeckEnd.other, ← h4, h6]

/-- **The fibres of the map** are the classes of the gluing relation. -/
lemma map_eq_iff (hζ : ζ ∈ 𝔑.cutDisks.dom N.par) (hη : η ∈ 𝔑.cutDisks.dom N.par) :
    N.map ζ = N.map η ↔ ζ = η ∨ ∃ ξ, 𝔑.cutDisks.RelAt N.par ξ ζ η := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro (rfl | ⟨ξ, h⟩)
    exacts [rfl, N.map_eq_of_relAt h]
  have key : ∀ {i : NeckEnd n} {w : ℂ}, 2 * ‖δ i.1‖ < ‖w‖ → ‖w‖ < 1 →
      ‖δ i.1‖ < ‖turn δ i w‖ ∧ ‖turn δ i w‖ < 1 := fun {i w} h1 h2 =>
    N.turn_mem (by linarith [norm_nonneg (δ i.1)]) h2
  rcases N.dom_cases hζ with ⟨p, hp, rfl⟩ | ⟨i, w, h1, h2, rfl⟩ <;>
    rcases N.dom_cases hη with ⟨q, hq, rfl⟩ | ⟨i', w', h1', h2', rfl⟩
  · rw [N.map_outer (mem_core_of_not hp), N.map_outer (mem_core_of_not hq)] at h
    rw [N.inj p q hp hq h]; exact Or.inl rfl
  · rw [N.map_outer (mem_core_of_not hp), N.map_inner h2'] at h
    exact absurd h (N.h_ne_β p hp _ _ (key h1' h2').1 (key h1' h2').2)
  · rw [N.map_outer (mem_core_of_not hq), N.map_inner h2] at h
    exact absurd h.symm (N.h_ne_β q hq _ _ (key h1 h2).1 (key h1 h2).2)
  · rw [N.map_inner h2, N.map_inner h2'] at h
    obtain ⟨h3, h4⟩ := N.β_inj _ _ _ _ (key h1 h2).1 (key h1 h2).2 (key h1' h2').1 (key h1' h2').2 h
    obtain ⟨e, b⟩ := i
    obtain ⟨e', b'⟩ := i'
    obtain rfl : e = e' := h3
    have h0 : w ≠ 0 := norm_pos_iff.1 (by linarith [norm_nonneg (δ e)])
    have h0' : w' ≠ 0 := norm_pos_iff.1 (by linarith [norm_nonneg (δ e)])
    cases b <;> cases b' <;> simp only [turn, Bool.false_eq_true, if_false, if_true] at h4
    · left
      have h5 : w = w' := by
        rw [div_eq_div_iff h0 h0'] at h4; exact (mul_left_cancel₀ (N.ne e) h4).symm
      rw [h5]
    · right; exact ⟨_, N.relAt_of h1 h1' (by rw [← h4, mul_div_cancel₀ _ h0])⟩
    · right; exact ⟨_, N.relAt_of h1 h1' (by rw [h4, div_mul_cancel₀ _ h0'])⟩
    · left; rw [h4]

/-! ## 4. The isomorphism -/

private lemma holInto_at {F : ℂ → Z.S} {a b : ℂ} (h : a = b) (hF : HolInto Z F b) : HolInto Z F a :=
  h ▸ hF

private lemma holMapAt_map (hκ : 𝔑.AgreesOn κ) (hζ : ζ ∈ 𝔑.cutDisks.dom N.par) :
    HolMapAt (withJ 𝔑.cut (cutJ hκ)) Z N.map ζ := by
  rcases N.dom_cases hζ with ⟨p, hp, rfl⟩ | ⟨i, w, h1, h2, rfl⟩
  · obtain ⟨φ₀, hφ₀, hpφ₀, hh⟩ := N.hol p hp
    have hc := mem_core_of_not hp
    have hφ : HolChart κ (𝔑.coreChart φ₀) :=
      holChart_coreChart ⟨hφ₀.smooth, hφ₀.smooth_symm, hφ₀.holo⟩
    have hpφ : p ∈ (𝔑.coreChart φ₀).source := mem_coreChart_source hpφ₀ hc
    refine ⟨outerChart (𝔑.coreChart φ₀) coreChart_source_subset,
      (holChart_outerChart coreChart_source_subset hκ hφ).toP1so (X := 𝔑.cut),
      outer_mem_source _ hpφ, ?_⟩
    refine holInto_at (outerChart_outer _ hpφ) (HolInto.congr hh ?_)
    filter_upwards [(𝔑.coreChart φ₀).open_target.mem_nhds ((𝔑.coreChart φ₀).map_source hpφ)] with z hz
    exact (N.map_outer (coreChart_source_subset ((𝔑.coreChart φ₀).map_target hz))).symm
  · refine ⟨𝔑.innerChart i, (holChart_innerChart hκ i).toP1so (X := 𝔑.cut), inner_mem_source h2, ?_⟩
    refine holInto_at (innerChart_inner h2)
      ((N.holInto_endMap (by linarith [norm_nonneg (δ i.1)]) h2).congr ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2)] with z hz
    exact ((congrArg N.map (innerChart_symm z)).trans (N.map_inner (mem_ball_zero_iff.1 hz))).symm

private lemma map_surj (y : Z.S) : ∃ ζ ∈ 𝔑.cutDisks.dom N.par, N.map ζ = y := by
  rcases N.surj y with ⟨p, hp, rfl⟩ | ⟨e, v, h1, h2, rfl⟩
  · exact ⟨_, N.outer_mem_dom (mem_core_of_not hp), N.map_outer (mem_core_of_not hp)⟩
  · have h0 : v ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
    have h3 := N.lt_quarter e
    by_cases h : 2 * ‖δ e‖ < ‖v‖
    · exact ⟨_, N.inner_mem_dom (i := (e, true)) h2 h, (N.map_inner h2).trans (by simp [endMap, turn])⟩
    · push Not at h
      have h4 : ‖δ e / v‖ = ‖δ e‖ / ‖v‖ := norm_div _ _
      have hv := norm_pos_iff.2 h0
      have h5 : ‖δ e / v‖ < 1 := by rw [h4, div_lt_one hv]; exact h1
      have h6 : 2 * ‖δ e‖ < ‖δ e / v‖ := by
        rw [h4, lt_div_iff₀ hv]; nlinarith [norm_pos_iff.2 (N.ne e)]
      refine ⟨_, N.inner_mem_dom (i := (e, false)) h5 h6, (N.map_inner h5).trans ?_⟩
      simp only [endMap, turn, Bool.false_eq_true, if_false]
      rw [div_div_cancel₀ (N.ne e)]

private lemma map_nodes (a : Sym2 Z.S) : a ∈ Z.nodes ↔
    ∃ ξ : nodalPts 𝔑.cut, N.par.at' ξ = 0 ∧ a = s(N.map ξ.1, N.map (partner ξ).1) := by
  have key : ∀ x : nodalPts Y, s(N.map (𝔑.oldNode x).1, N.map (partner (𝔑.oldNode x)).1) =
      s(N.h x.1, N.h (partner x).1) := fun x => by
    rw [partner_oldNode]
    exact congrArg₂ (fun a b => s(a, b)) (N.map_outer (nodal_mem_core x.2))
      (N.map_outer (nodal_mem_core (partner x).2))
  rw [N.nodes]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx⟩ := exists_nodeOf (X := Y) ⟨a, ha⟩
    have h1 : a = s(x.1, (partner x).1) := by rw [← nodeOf_eq, hx]
    exact ⟨𝔑.oldNode x, cutPar_old _ _ x, by rw [key, h1, Sym2.map_mk]⟩
  · rintro ⟨ξ, h0, rfl⟩
    rcases cut_nodal_cases ξ with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [key]; exact ⟨_, pair_mem x, Sym2.map_mk ..⟩
    · rw [cutPar_new] at h0
      exact absurd h0 (mul_ne_zero (by norm_num) (N.ne _))

/-- **`Z` is the glued surface** of the surface obtained by cutting along the annuli, with the parameters
`4 δ_e` at the new nodal pairs and `0` at the old ones. -/
theorem exists_iso (hκ : 𝔑.AgreesOn κ) (hκ' : 𝔑.𝒟.AgreesOn κ) :
    ∃ Φ : (𝔑.cutDisks.glueC N.par (cutJ hκ) (cutJ_agrees hκ hκ')).Iso Z,
      ∀ ζ ∈ 𝔑.cutDisks.dom N.par, Φ.φ (𝔑.cutDisks.proj N.par ζ) = N.map ζ :=
  exists_gluedIso _ (fun _ h => N.holMapAt_map hκ h) N.map_surj
    (fun _ h _ h' => N.map_eq_iff h h')
    (fun l => (N.map_outer (marked_mem_core l)).trans (N.marked l)) N.map_nodes

end CoverNeckMap

/-- **Surfaces with long annuli are a sequence of glued surfaces**: `κ_a → j` and `δ_a → 0`. -/
theorem NeckSystem.exists_gluedSeq (𝔑 : NeckSystem Y n) {Z : ℕ → NodalSurface m}
    {κ : ℕ → AlmostComplexStructure E2 Y.S} {δ : ℕ → Fin n → ℂ} (hκ : ∀ a, 𝔑.AgreesOn (κ a))
    (hκ' : ∀ a, 𝔑.𝒟.AgreesOn (κ a)) (N : ∀ a, CoverNeckMap 𝔑 (Z a) (κ a) (δ a))
    (hκ_lim : Tendsto κ atTop (𝓝 Y.j)) (hδ : ∀ e, Tendsto (fun a => δ a e) atTop (𝓝 0)) :
    Nonempty (GluedSeq Z) :=
  ⟨{ X := 𝔑.cut
     𝒟 := 𝔑.cutDisks
     c := fun a => (N a).par
     k := fun a => cutJ (hκ a)
     agrees := fun a => cutJ_agrees (hκ a) (hκ' a)
     iso := fun a => ((N a).exists_iso (hκ a) (hκ' a)).choose
     c_lim := tendsto_cutPar (fun a => (N a).small) hδ
     k_lim := tendsto_cutJ hκ hκ_lim }⟩

end GWMemoir.General
