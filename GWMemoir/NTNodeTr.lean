import GWMemoir.NTSec

/-!
# The frame multipliers at a node of a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and (4.2) (p. 102), for genus `0`, `Q = ℙ¹ = S²`, at a normalized centre `c : NTCentre T` on a
tree of round spheres, with the data `C : NTChart T c` (`GWMemoir.NTSec`): the changes of frame
`Θ⁺ⱼ = χ₃ⱼ Γ` and `Θ⁻ⱼ = χ₄ⱼ Γ⁻¹` at the node `j`, on sections and on forms, as multipliers on
the blocks of the atlas `A`; the generalization of `GWMemoir.P1NDensCut` §§2–4 and
`GWMemoir.P1NCGDens` §2 from `twoSpheres` (one node) to trees.

## The cut-offs of a node

`NTIsEnd T j vb`: `vb` is one of the two ends of the node `j`.  `ntNodeCut T a c j` is the sum of
the cut-offs `ntCut` at the two ends of the node `j`; `ntNChi3 T j`, `ntNChi4 T j` the heights of
`ntChi3`, `ntChi4`.  On a cap of height `h ≥ c` at an end `vb` (with `a + h > 0`) the cut-off is
`1` if `vb` is an end of `j` and `0` otherwise (**`ntNodeCut_of_cap`**); in particular at the
nodal points (`ntNodeCut_endPt`) and on the necks of `A` (in `ntNodeCut_for`), and it has equal
values at the two points of every node (`ntNodeCut_matching`).  `ntNChi3_eq_one`: `χ₃ⱼ = 1`
where `χ₄ⱼ ≠ 0`.

## The changes of frame

`NTCutFor C χ S`: `χ` is smooth, supported where `c.fold` lies in the chart of `S²` at `e₂`,
`1` on the necks (and their nodal points) of the set `S` of neck indices, `0` on the others, and
has equal values at the two points of every node.  **`ntNodeCut_for`**: the cut-offs of the node
`j` are of this kind, with `S` the necks at the ends of `j` (`ntNeckOf`).

* `ntUp c χ ζ = χ Γ ζ`, `ntDown c χ η = χ Γ⁻¹ η`; **`nt_recompose`**:
  `χ' Γ (χ Γ⁻¹ η) = χ η` when `χ' = 1` where `χ ≠ 0`; **`nt_partition_sec`**: with
  `χ = χ₄ⱼ`, `χ' = χ₃ⱼ`, `∑ⱼ Θ⁺ⱼ Θ⁻ⱼ η + (1 − ∑ⱼ χ₄ⱼ) η = η`.
* `ntNeckSel S`, `ntNeckSelF S`: keep the neck blocks of `S`, `0` on the others.
* `ntThUp`, `ntThDown` (sections), `ntThUpF`, `ntThDownF` (forms): the multipliers of the
  matrices of `χ Γ`, `χ Γ⁻¹` along the discs, followed by `ntNeckSel S`.  They commute with the
  inclusions of the levels, and **`ntUp_isRep`**, **`ntDown_isRep`**, **`ntUpF_isFormRep`**,
  **`ntDownF_isFormRep`**: they map the representatives of a section (form) to those of its
  image.  `ntUp_mem`, `ntDown_mem`: `Θ⁺` maps `H^{3,δ₀}_c` of the constant map into that of
  `c.fold`, `Θ⁻` the converse.
* The sc-operators on the block spaces: `ntUpB C hχ`, `ntDnB C hχ`, `ntUpFB C hχ`,
  `ntDnFB C hχ`; at the node `j`: `ntS₂B C j = Θ⁺ⱼ` (from `χ₃ⱼ`), `ntR₂B C j = Θ⁻ⱼ` (from
  `χ₄ⱼ`) on sections, `ntUB C j = Θ⁺ⱼ`, `ntQ₂B C j = Θ⁻ⱼ` on forms; **`nt_sum_S₂R₂_isRep`**:
  `∑ⱼ S₂ⱼ R₂ⱼ` maps the representatives of `η` to those of `(∑ⱼ χ₄ⱼ) η`.

## The node model

The operators above act on the blocks of `A` on the whole tree.  The model operator at the node
`j` is the operator of the constant map `e₂` of `twoSpheres` with gluing data on a standard atlas
`A₂` (`crScN`, `glueFam`); reading the blocks of `A` near the node `j` in the blocks of `A₂`
(the neck blocks of the two ends of `j` on the two necks of `A₂`, the disc blocks through a change
of atlas between the two surfaces) is not constructed here.  Gluing data `GlueDataN A₂` are not a
restriction of `C.G`: they contain a partition of unity of all of `twoSpheres` subordinate to the
discs of `A₂`, which the data of `A` near the node do not determine.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs of a node -/

section Cut

variable {m : ℕ} (T : SphTree m)

/-- `vb` is one of the two ends of the node `j`. -/
abbrev NTIsEnd (j : Fin T.k) (vb : Fin (T.k + 1) × Bool) : Prop :=
  vb = (T.ends j).1 ∨ vb = (T.ends j).2

/-- **The cut-off of the node `j`**: the sum of the cut-offs at its two ends. -/
def ntNodeCut (a c : ℝ) (j : Fin T.k) : T.X.S → ℝ := fun y =>
  ntCut T a c (T.ends j).1 y + ntCut T a c (T.ends j).2 y

/-- `χ₃` at the node `j`. -/
def ntNChi3 (j : Fin T.k) : T.X.S → ℝ := ntNodeCut T (19 / 25) (39 / 50) j

/-- `χ₄` at the node `j`. -/
def ntNChi4 (j : Fin T.k) : T.X.S → ℝ := ntNodeCut T (21 / 25) (43 / 50) j

/-- The end of a point of a tree: its component, and `true` on the closed upper hemisphere. -/
def ntEndOf (y : T.X.S) : Fin (T.k + 1) × Bool :=
  ((NTSph.proj T.k y).1, decide (0 ≤ ((NTSph.proj T.k y).2 : E3) 2))

variable {T}

lemma ntEndOf_endPt (vb : Fin (T.k + 1) × Bool) : ntEndOf T (T.endPt vb) = vb := by
  obtain ⟨v, b⟩ := vb
  simp only [ntEndOf, SphTree.endPt, NTSph.proj_comp, ntSignPt_coe2]
  cases b <;> norm_num

lemma nt_ends_ne (j : Fin T.k) : (T.ends j).1 ≠ (T.ends j).2 := fun h =>
  Bool.false_ne_true (T.ends_inj (j := j) (j' := j) (a := false) (a' := true)
    (by simp only [cond_false, cond_true]; rw [h])).2

lemma nt_endPt_ends_nodal (j : Fin T.k) (b : Bool) :
    T.endPt (bif b then (T.ends j).2 else (T.ends j).1) ∈ T.X.nodalPts :=
  T.mem_nodalPts_iff.2 ⟨j, b, rfl⟩

/-- The ends of the node `j'` are ends of the node `j` exactly when `j' = j`. -/
lemma ntIsEnd_ends_iff (j j' : Fin T.k) (b : Bool) :
    NTIsEnd T j (bif b then (T.ends j').2 else (T.ends j').1) ↔ j' = j := by
  constructor
  · rintro (h | h)
    · exact (T.ends_inj (a := b) (a' := false) (by simp only [cond_false]; rw [h])).1
    · exact (T.ends_inj (a := b) (a' := true) (by simp only [cond_true]; rw [h])).1
  · rintro rfl
    cases b
    exacts [Or.inl rfl, Or.inr rfl]

variable {a c : ℝ}

theorem contMDiff_ntNodeCut (a c : ℝ) (j : Fin T.k) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntNodeCut T a c j) :=
  (contMDiff_ntCut a c _).add (contMDiff_ntCut a c _)

theorem tsupport_ntNodeCut (hac : a < c) (j : Fin T.k) :
    tsupport (ntNodeCut T a c j) ⊆ ntCap T a (T.ends j).1 ∪ ntCap T a (T.ends j).2 :=
  (tsupport_add (ntCut T a c (T.ends j).1) (ntCut T a c (T.ends j).2)).trans
    (union_subset_union (tsupport_ntCut hac) (tsupport_ntCut hac))

/-- **On a cap of height `h ≥ c` at an end `vb`, the cut-off of the node `j` is `1` if `vb` is
an end of `j`, `0` otherwise.** -/
theorem ntNodeCut_of_cap {h : ℝ} (hac : a < c) (hch : c ≤ h) (hpos : 0 < a + h) (j : Fin T.k)
    {vb : Fin (T.k + 1) × Bool} {y : T.X.S} (hy : y ∈ ntCap T h vb) :
    ntNodeCut T a c j y = if NTIsEnd T j vb then 1 else 0 := by
  have key : ∀ vb', ntCut T a c vb' y = if vb' = vb then 1 else 0 := by
    intro vb'
    split_ifs with he
    · subst he
      obtain ⟨z, hz, rfl⟩ := hy
      exact ntCut_eq_one hac (hch.trans hz)
    · by_contra hne
      exact Set.disjoint_left.1 (ntCap_disjoint hpos he) (ntCut_ne_zero hac hne) hy
  have hne := nt_ends_ne j
  rw [ntNodeCut, key, key]
  by_cases h1 : (T.ends j).1 = vb
  · subst h1
    rw [if_pos rfl, if_neg (Ne.symm hne), if_pos (Or.inl rfl), add_zero]
  · by_cases h2 : (T.ends j).2 = vb
    · subst h2
      rw [if_neg h1, if_pos rfl, if_pos (Or.inr rfl), zero_add]
    · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h) <;> simp_all), add_zero]

/-- At the nodal points. -/
theorem ntNodeCut_endPt (hac : a < c) (hc : c ≤ 1) (hpos : 0 < a + 1) (j : Fin T.k)
    (vb : Fin (T.k + 1) × Bool) :
    ntNodeCut T a c j (T.endPt vb) = if NTIsEnd T j vb then 1 else 0 :=
  ntNodeCut_of_cap hac hc hpos j ⟨ntSignPt vb.2, by rw [mem_ofPred_eq, ntHt_signPt], rfl⟩

/-- **The cut-off of a node has equal values at the two points of every node.** -/
theorem ntNodeCut_matching (hac : a < c) (hc : c ≤ 1) (hpos : 0 < a + 1) (j : Fin T.k)
    {x y : T.X.S} (h : s(x, y) ∈ T.X.nodes) : ntNodeCut T a c j x = ntNodeCut T a c j y := by
  obtain ⟨i1, a1, e1, rfl⟩ := (T.mem_nodeSet_iff h).1 (Sym2.mem_mk_left x y)
  obtain ⟨i2, a2, e2, rfl⟩ := (T.mem_nodeSet_iff h).1 (Sym2.mem_mk_right _ y)
  have e : s(T.endPt (T.ends i1).1, T.endPt (T.ends i1).2) =
      s(T.endPt (T.ends i2).1, T.endPt (T.ends i2).2) := e1.symm.trans e2
  have hi12 : i1 = i2 := by
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
    · exact (T.ends_inj (a := false) (a' := false) (by simpa using h)).1
    · exact (T.ends_inj (a := false) (a' := true) (by simpa using h)).1
  subst hi12
  rw [ntNodeCut_endPt hac hc hpos, ntNodeCut_endPt hac hc hpos]
  simp only [ntIsEnd_ends_iff]

/-- `χ₃ⱼ = 1` where `χ₄ⱼ ≠ 0`. -/
theorem ntNChi3_eq_one (j : Fin T.k) {y : T.X.S} (h : ntNChi4 T j y ≠ 0) : ntNChi3 T j y = 1 := by
  have hcap : ∃ vb, NTIsEnd T j vb ∧ y ∈ ntCap T (21 / 25) vb := by
    by_contra hn
    push Not at hn
    apply h
    have h1 : ntChi4 T (T.ends j).1 y = 0 := by
      by_contra h1
      exact hn _ (Or.inl rfl) (ntCut_ne_zero (by norm_num) h1)
    have h2 : ntChi4 T (T.ends j).2 y = 0 := by
      by_contra h2
      exact hn _ (Or.inr rfl) (ntCut_ne_zero (by norm_num) h2)
    change ntChi4 T (T.ends j).1 y + ntChi4 T (T.ends j).2 y = 0
    rw [h1, h2, add_zero]
  obtain ⟨vb, hvb, hy⟩ := hcap
  rw [ntNChi3, ntNodeCut_of_cap (by norm_num) (by norm_num) (by norm_num) j hy, if_pos hvb]

end Cut

/-! ## 2. Cut-offs adapted to the necks of an atlas -/

section For

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The necks of `A` at the ends of the node `j`. -/
def ntNeckOf (j : Fin T.k) (j' : Fin C.A.nn) : Prop := NTIsEnd T j (ntEndOf T (C.A.node j'))

instance (j : Fin T.k) : DecidablePred (ntNeckOf C j) := fun _ => by
  unfold ntNeckOf; infer_instance

/-- **A cut-off adapted to the necks `S`**: smooth, supported where `c.fold` lies in the chart
at `e₂`, `1` on the necks of `S` and at their nodal points, `0` on the other necks and at their
nodal points, with equal values at the two points of every node. -/
structure NTCutFor (χ : T.X.S → ℝ) (S : Fin C.A.nn → Prop) [DecidablePred S] : Prop where
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ
  supp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
  node : ∀ j', χ (C.A.node j') = if S j' then 1 else 0
  neck : ∀ j' (p : ℝ × ℝ), C.A.s0 j' ≤ p.1 →
    χ (T.X.polar (C.A.hol j') p) = if S j' then 1 else 0
  matching : ∀ x y, s(x, y) ∈ T.X.nodes → χ x = χ y

/-- **The cut-offs of the node `j`** of heights `3/4 ≤ a < c ≤ 9/10` are adapted to the necks at
the ends of `j`. -/
theorem ntNodeCut_for {a c' : ℝ} (ha : 3 / 4 ≤ a) (hac : a < c') (hc : c' ≤ 9 / 10)
    (j : Fin T.k) : NTCutFor C (ntNodeCut T a c' j) (ntNeckOf C j) where
  smooth := contMDiff_ntNodeCut a c' j
  supp x hx := by
    rcases tsupport_ntNodeCut hac j hx with h | h
    · exact C.fold_cap ha (nt_endPt_ends_nodal j false) h
    · exact C.fold_cap ha (nt_endPt_ends_nodal j true) h
  node j' := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    rw [hvb, ntNodeCut_endPt hac (by linarith) (by linarith)]
    simp only [ntNeckOf, hvb, ntEndOf_endPt]
  neck j' p hp := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j' hvb p hp
    rw [hz, ntNodeCut_of_cap hac (hc.trans (by norm_num)) (by linarith) j
      (h := 9 / 10) ⟨z, hh, rfl⟩]
    simp only [ntNeckOf, hvb, ntEndOf_endPt]
  matching x y h := ntNodeCut_matching hac (by linarith) (by linarith) j h

theorem ntNChi3_for (j : Fin T.k) : NTCutFor C (ntNChi3 T j) (ntNeckOf C j) :=
  ntNodeCut_for C (by norm_num) (by norm_num) (by norm_num) j

theorem ntNChi4_for (j : Fin T.k) : NTCutFor C (ntNChi4 T j) (ntNeckOf C j) :=
  ntNodeCut_for C (by norm_num) (by norm_num) (by norm_num) j

end For

/-! ## 3. The changes of frame on sections -/

section Frame

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- `χ Γ ζ`, a section along `c.fold`, for a section `ζ` along the constant map `e₂`. -/
def ntUp (χ : T.X.S → ℝ) (ζ : Section E2 T.X) : Section E2 T.X := fun y => χ y • ntGam c y (ζ y)

/-- `χ Γ⁻¹ η`, a section along the constant map `e₂`, for a section `η` along `c.fold`. -/
def ntDown (χ : T.X.S → ℝ) (η : Section E2 T.X) : Section E2 T.X :=
  fun y => χ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (η y)

variable {c} {χ χ' : T.X.S → ℝ}
  (hsupp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)

include hsupp in
/-- **`χ' Γ (χ Γ⁻¹ η) = χ η`** when `χ' = 1` where `χ ≠ 0`. -/
theorem nt_recompose (h1 : ∀ y, χ y ≠ 0 → χ' y = 1) (η : Section E2 T.X) :
    ntUp c χ' (ntDown c χ η) = fun y => χ y • η y := by
  funext y
  change χ' y • ntGam c y (χ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2)
    (c.fold y) (η y)) = χ y • η y
  by_cases h : χ y = 0
  · simp [h]
  have h2 := hsupp y (subset_tsupport _ h)
  rw [h1 y h, one_smul, map_smul, ntGam,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.fold y), h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-- **The partition at the nodes**: `∑ⱼ χ₃ⱼ Γ (χ₄ⱼ Γ⁻¹ η) + (1 − ∑ⱼ χ₄ⱼ) η = η`. -/
theorem nt_partition_sec (C : NTChart T c) (η : Section E2 T.X) :
    (∑ j, ntUp c (ntNChi3 T j) (ntDown c (ntNChi4 T j) η)) +
      (fun y => (1 - ∑ j, ntNChi4 T j y) • η y) = η := by
  have e : ∀ j, ntUp c (ntNChi3 T j) (ntDown c (ntNChi4 T j) η) =
      fun y => ntNChi4 T j y • η y :=
    fun j => nt_recompose (ntNChi4_for C j).supp (fun y h => ntNChi3_eq_one j h) η
  funext y
  simp only [e, Finset.sum_apply, Pi.add_apply]
  rw [← Finset.sum_smul, ← add_smul]
  simp

lemma nt_isCont_const {ζ : Section E2 T.X} (h : Continuous ζ) :
    IsContSection (fun _ : T.X.S => (pt 2 : S2)) ζ := fun x => by
  have e : (fun y : T.X.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
      (pt 2 : S2) (ζ y)) = ζ :=
    funext fun y => tangentCoordChange_self (mem_extChartAt_source _)
  change ContinuousAt (fun y : T.X.S => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (pt 2 : S2) (pt 2 : S2) (ζ y)) x
  rw [e]
  exact h.continuousAt

include hsupp in
/-- `χ Γ ζ` is a continuous section along `c.fold`. -/
lemma ntUp_cont (hχc : Continuous χ) {ζ : Section E2 T.X}
    (hc : IsContSection (fun _ : T.X.S => (pt 2 : S2)) ζ) :
    IsContSection c.fold (ntUp c χ ζ) := by
  have hζ := nt_cont_of_const hc
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hx2 := hsupp x hx
    have hopen : (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
        (extChartAt 𝓘(ℝ, E2) (c.fold x)).source ∈ 𝓝 (c.fold x) :=
      ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨hx2, mem_extChartAt_source _⟩
    have hev : ∀ᶠ y in 𝓝 x, c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
        (extChartAt 𝓘(ℝ, E2) (c.fold x)).source :=
      c.contMDiff_fold.continuous.continuousAt.preimage_mem_nhds hopen
    have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold x)
        (c.fold y)) x :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2) (c.fold x)).continuousAt
        hopen).comp c.contMDiff_fold.continuous.continuousAt
    refine (hχc.continuousAt.smul (hM.clm_apply hζ.continuousAt)).congr ?_
    filter_upwards [hev] with y hy
    change _ = tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (c.fold x) (c.fold y)
      (χ y • ntGam c y (ζ y))
    rw [map_smul, nt_tcc_gam hy.1 hy.2]
    rfl
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [h0] with y hy
    simp [ntUp, hy]

include hsupp in
/-- `χ Γ⁻¹ η` is continuous. -/
lemma ntDown_cont (hχc : Continuous χ) {η : Section E2 T.X} (hc : IsContSection c.fold η) :
    Continuous (ntDown c χ η) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · have hx2 := hsupp x hx
    have hopen : (extChartAt 𝓘(ℝ, E2) (c.fold x)).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∈ 𝓝 (c.fold x) :=
      ((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨mem_extChartAt_source _, hx2⟩
    have hev : ∀ᶠ y in 𝓝 x, c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (c.fold x)).source ∩
        (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      c.contMDiff_fold.continuous.continuousAt.preimage_mem_nhds hopen
    have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (c.fold x) (pt 2 : S2)
        (c.fold y)) x :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (c.fold x) (pt 2 : S2)).continuousAt
        hopen).comp c.contMDiff_fold.continuous.continuousAt
    refine (hχc.continuousAt.smul (hM.clm_apply (hc x))).congr ?_
    filter_upwards [hev] with y hy
    change _ = χ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (η y)
    rw [← tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.fold y), hy.1⟩, hy.2⟩]
    rfl
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine (continuousAt_const (y := (0 : E2))).congr ?_
    filter_upwards [h0] with y hy
    simp [ntDown, hy]

lemma ntUp_nodal (ζ : Section E2 T.X) {x : T.X.S} (hx : x ∈ T.X.nodalPts) :
    ntUp c χ ζ x = χ x • ζ x := by
  rw [ntUp, ntGam_of_eq c (c.fold_nodal hx)]

lemma ntDown_nodal (η : Section E2 T.X) {x : T.X.S} (hx : x ∈ T.X.nodalPts) :
    ntDown c χ η x = χ x • η x := by
  rw [ntDown, c.fold_nodal hx, tangentCoordChange_self (mem_extChartAt_source _)]

/-- `χ Γ ζ` has matching values when `ζ` has and `χ` has equal values at the two points of every
node. -/
lemma ntUp_matching (hχm : ∀ x y, s(x, y) ∈ T.X.nodes → χ x = χ y) {ζ : Section E2 T.X}
    (hm : IsMatchingSection T.X ζ) : IsMatchingSection T.X (ntUp c χ ζ) := fun x y hxy => by
  rw [ntUp_nodal ζ ⟨_, hxy, Sym2.mem_mk_left x y⟩, ntUp_nodal ζ ⟨_, hxy, Sym2.mem_mk_right x y⟩,
    hχm x y hxy, hm x y hxy]

lemma ntDown_matching (hχm : ∀ x y, s(x, y) ∈ T.X.nodes → χ x = χ y) {η : Section E2 T.X}
    (hm : IsMatchingSection T.X η) : IsMatchingSection T.X (ntDown c χ η) := fun x y hxy => by
  rw [ntDown_nodal η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
    ntDown_nodal η ⟨_, hxy, Sym2.mem_mk_right x y⟩, hχm x y hxy, hm x y hxy]

end Frame

/-! ## 4. The matrices of the changes of frame along the discs -/

section Coef

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- The entry `(k, l)` of the change of charts of `S²` from `x` to `x'` at `c` of the disc point
of `(z, ε)`. -/
def ntEntry (x x' : S2) (z : T.X.S) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  crd k (tangentCoordChange 𝓘(ℝ, E2) x x' (c.fold (T.X.discPt z ε p)) (Module.finBasis ℝ E2 l))

/-- The entries are smooth where `c` of the disc point lies in both charts. -/
lemma contDiffOn_ntEntry (x x' : S2) (z : T.X.S) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (ntEntry c x x' z ε k l)
      {p | c.fold (T.X.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) x).source ∩
        (extChartAt 𝓘(ℝ, E2) x').source} := by
  set U : Set (ℝ × ℝ) := {p | c.fold (T.X.discPt z ε p) ∈
    (extChartAt 𝓘(ℝ, E2) x).source ∩ (extChartAt 𝓘(ℝ, E2) x').source} with hU
  set g : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) x (c.fold (T.X.discPt z ε p))
  have hg : ContDiffOn ℝ ∞ g U := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (fun p => c.fold (T.X.discPt z ε p)) :=
      c.contMDiff_fold.comp (contMDiff_discPt T.chartsOnto z ε)
    have h2 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := x)
    refine contMDiffOn_iff_contDiffOn.1 (h2.comp h1.contMDiffOn fun p hp => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hp.1
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 x, chart_mem_atlas E2 x⟩ ⟨chartAt E2 x', chart_mem_atlas E2 x'⟩
  have hmaps : MapsTo g U
      (((chartAt E2 x).extend 𝓘(ℝ, E2)).symm ≫ (chartAt E2 x').extend 𝓘(ℝ, E2)).source := by
    intro p hp
    refine ⟨(extChartAt 𝓘(ℝ, E2) x).map_source hp.1, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) x).symm (g p) ∈ (extChartAt 𝓘(ℝ, E2) x').source
    rw [(extChartAt 𝓘(ℝ, E2) x).left_inv hp.1]; exact hp.2
  have hc := (hF.comp hg hmaps).clm_apply (contDiffOn_const (c := Module.finBasis ℝ E2 l))
  refine ((contDiff_crd k).comp_contDiffOn hc).congr fun p _ => ?_
  simp only [ntEntry, tangentCoordChange_def]
  rfl

variable {c} {χ : T.X.S → ℝ}

/-- The cut-off times the entries is smooth, when `c` maps the points of `r² ≤ 3/16` of the disc
in the support of the cut-off into both charts. -/
lemma contDiff_ntCoef (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) {x x' : S2} {z : T.X.S} {ε : ℝ}
    (hdom : ∀ p ∈ KP, T.X.discPt z ε p ∈ tsupport χ →
      c.fold (T.X.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) x).source ∩
        (extChartAt 𝓘(ℝ, E2) x').source) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun p => chiP p * χ (T.X.discPt z ε p) * ntEntry c x x' z ε k l p :=
  contDiff_mul_of_compact (c := fun p => chiP p * χ (T.X.discPt z ε p))
    (K := T.X.discPt z ε ⁻¹' tsupport χ ∩ KP)
    (contDiff_chiP.mul (contDiff_comp_discPt T.chartsOnto ⟨χ, hχs⟩ z ε))
    (fun p hp => by
      by_cases h1 : T.X.discPt z ε p ∈ tsupport χ
      · have h2 : chiP p = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hp ⟨h1, tsupport_chiP h⟩
        simp [h2]
      · have : χ (T.X.discPt z ε p) = 0 := image_eq_zero_of_notMem_tsupport h1
        simp [this])
    (((isClosed_tsupport χ).preimage (continuous_discPt T.chartsOnto z ε)).inter isClosed_KP)
    (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
      (c.contMDiff_fold.continuous.comp (continuous_discPt T.chartsOnto z ε)))
    (fun p hp => hdom p hp.2 hp.1) (contDiffOn_ntEntry c x x' z ε k l)

lemma tsupport_ntCoef (x x' : S2) (z : T.X.S) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (fun p => chiP p * χ (T.X.discPt z ε p) * ntEntry c x x' z ε k l p) ⊆ KP :=
  tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_chiP)

variable (C : NTChart T c)

/-- The matrix of `χ Γ` along the disc `i`. -/
def ntCoefUp (χ : T.X.S → ℝ) (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  chiP p * χ (T.X.discPt (C.A.center i) (C.A.ε i) p) *
    ntEntry c (pt 2) (c.fold (C.A.center i)) (C.A.center i) (C.A.ε i) k l p

/-- The matrix of `χ Γ⁻¹` along the disc `i`. -/
def ntCoefDown (χ : T.X.S → ℝ) (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  chiP p * χ (T.X.discPt (C.A.center i) (C.A.ε i) p) *
    ntEntry c (c.fold (C.A.center i)) (pt 2) (C.A.center i) (C.A.ε i) k l p

variable {C} {S : Fin C.A.nn → Prop} [DecidablePred S] (hχ : NTCutFor C χ S)

include hχ in
lemma contDiff_ntCoefUp (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (ntCoefUp C χ i k l) :=
  contDiff_ntCoef hχ.smooth (fun p hp hs => ⟨hχ.supp _ hs, C.hdisc i p hp⟩) k l

include hχ in
lemma contDiff_ntCoefDown (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (ntCoefDown C χ i k l) :=
  contDiff_ntCoef hχ.smooth (fun p hp hs => ⟨C.hdisc i p hp, hχ.supp _ hs⟩) k l

lemma tsupport_ntCoefUp (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (ntCoefUp C χ i k l) ⊆ KP := tsupport_ntCoef _ _ _ _ k l

lemma tsupport_ntCoefDown (i : Fin C.A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (ntCoefDown C χ i k l) ⊆ KP := tsupport_ntCoef _ _ _ _ k l

end Coef

/-! ## 5. The changes of frame on representatives -/

section Rep

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {χ : T.X.S → ℝ}
  {S : Fin C.A.nn → Prop} [DecidablePred S] (hχ : NTCutFor C χ S)

lemma nt_discRep_const (i : Fin C.A.nd) (l : Fin (Module.finrank ℝ E2)) (ζ : Section E2 T.X)
    (p : ℝ × ℝ) :
    discRep C.A i l ζ p = discCut p * crd l (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)) := by
  change discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
    (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p))) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

lemma nt_hdisc_of_cut {i : Fin C.A.nd} {p : ℝ × ℝ} (hcut : discCut p ≠ 0) :
    c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p) ∈
      (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source := by
  have hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := discD_of_discCut_ne hcut
  exact C.hdisc i p (by linarith)

include hχ in
/-- The disc representatives of `χ Γ ζ` at `c`. -/
lemma ntUp_discRep (ζ : Section E2 T.X) (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) :
    discRep C.ntAtlas i k (ntUp c χ ζ) p = ∑ l, ntCoefUp C χ i k l p * discRep C.A i l ζ p := by
  have hB : discRep C.ntAtlas i k (ntUp c χ ζ) p = discCut p *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (c.fold (C.A.center i)) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (χ (T.X.discPt (C.A.center i) (C.A.ε i) p) •
          ntGam c (T.X.discPt (C.A.center i) (C.A.ε i) p)
            (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)))) := rfl
  rw [hB]
  simp only [nt_discRep_const, ntCoefUp, ntEntry]
  set z := T.X.discPt (C.A.center i) (C.A.ε i) p with hz
  by_cases hχz : χ z = 0
  · simp [hχz]
  by_cases hcut : discCut p = 0
  · simp [hcut]
  have h2 : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    hχ.supp z (subset_tsupport _ hχz)
  have hx : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source :=
    nt_hdisc_of_cut C hcut
  rw [map_smul, nt_tcc_gam h2 hx, map_smul, smul_eq_mul,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold (C.A.center i))
      (c.fold z)) k (ζ z), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [← discCut_mul_chiP p]
  ring

include hχ in
/-- The disc representatives of `χ Γ⁻¹ η` at the constant map. -/
lemma ntDown_discRep (η : Section E2 T.X) (i : Fin C.A.nd) (l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) :
    discRep C.A i l (ntDown c χ η) p = ∑ k, ntCoefDown C χ i l k p * discRep C.ntAtlas i k η p := by
  have hB : ∀ k, discRep C.ntAtlas i k η p = discCut p *
      crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (c.fold (C.A.center i)) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (η (T.X.discPt (C.A.center i) (C.A.ε i) p))) := fun _ => rfl
  simp only [hB, nt_discRep_const, ntCoefDown, ntEntry, ntDown]
  set z := T.X.discPt (C.A.center i) (C.A.ε i) p with hz
  by_cases hχz : χ z = 0
  · simp [hχz]
  by_cases hcut : discCut p = 0
  · simp [hcut]
  have h2 : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    hχ.supp z (subset_tsupport _ hχz)
  have hx : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source :=
    nt_hdisc_of_cut C hcut
  rw [map_smul, smul_eq_mul,
    ← tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.fold z), hx⟩, h2⟩,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (c.fold (C.A.center i)) (pt 2 : S2)
      (c.fold z)) l, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← discCut_mul_chiP p]
  ring

include hχ in
/-- On a neck of `S` the representatives of `χ Γ ζ` at `c` are those of `ζ`. -/
lemma ntUp_neckRep (ζ : Section E2 T.X) {j : Fin C.A.nn} (hS : S j)
    (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.ntAtlas j k (ntUp c χ ζ) = neckRep C.A j k ζ := by
  funext p
  by_cases hp : 0 ≤ p.1
  · set y := T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2) with hy
    have hχy : χ y = 1 := by
      rw [hχ.neck j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith), if_pos hS]
    have hy2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      C.fold_polar j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold y)
        (c.fold (C.A.node j)) (c.fold y) (χ y • ntGam c y (ζ y))) -
        crd k (χ (C.A.node j) • ntGam c (C.A.node j) (ζ (C.A.node j)))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2)
        (pt 2 : S2) (ζ y)) - crd k (ζ (C.A.node j)))
    rw [hχy, hχ.node j, if_pos hS, one_smul, one_smul, ntGam_of_eq c (C.fold_node j),
      C.fold_node j, nt_tcc_gam hy2 hy2, tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self hy2]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

include hχ in
/-- On a neck off `S` the representatives of `χ Γ ζ` at `c` vanish. -/
lemma ntUp_neckRep_zero (ζ : Section E2 T.X) {j : Fin C.A.nn} (hS : ¬ S j)
    (k : Fin (Module.finrank ℝ E2)) : neckRep C.ntAtlas j k (ntUp c χ ζ) = 0 := by
  funext p
  by_cases hp : 0 ≤ p.1
  · have hχy : χ (T.X.polar (C.ntAtlas.hol j) (p.1 + C.ntAtlas.s0 j, p.2)) = 0 := by
      have h := hχ.neck j (p.1 + C.A.s0 j, p.2) (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
      rw [if_neg hS] at h
      exact h
    have hχn : χ (C.ntAtlas.node j) = 0 := by
      have h := hχ.node j
      rw [if_neg hS] at h
      exact h
    simp [neckRep, neckConst, ntUp, hχy, hχn]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

include hχ in
/-- On a neck of `S` the representatives of `χ Γ⁻¹ η` at the constant map are those of `η` at
`c`. -/
lemma ntDown_neckRep (η : Section E2 T.X) {j : Fin C.A.nn} (hS : S j)
    (k : Fin (Module.finrank ℝ E2)) :
    neckRep C.A j k (ntDown c χ η) = neckRep C.ntAtlas j k η := by
  funext p
  by_cases hp : 0 ≤ p.1
  · set y := T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2) with hy
    have hχy : χ y = 1 := by
      rw [hχ.neck j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith), if_pos hS]
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (χ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2)
          (c.fold y) (η y))) -
        crd k (χ (C.A.node j) • tangentCoordChange 𝓘(ℝ, E2) (c.fold (C.A.node j)) (pt 2 : S2)
          (c.fold (C.A.node j)) (η (C.A.node j)))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold y)
        (c.fold (C.A.node j)) (c.fold y) (η y)) - crd k (η (C.A.node j)))
    rw [hχy, hχ.node j, if_pos hS, one_smul, one_smul, C.fold_node j,
      tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

include hχ in
/-- On a neck off `S` the representatives of `χ Γ⁻¹ η` at the constant map vanish. -/
lemma ntDown_neckRep_zero (η : Section E2 T.X) {j : Fin C.A.nn} (hS : ¬ S j)
    (k : Fin (Module.finrank ℝ E2)) : neckRep C.A j k (ntDown c χ η) = 0 := by
  funext p
  by_cases hp : 0 ≤ p.1
  · have hχy : χ (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)) = 0 := by
      rw [hχ.neck j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith), if_neg hS]
    have hχn : χ (C.A.node j) = 0 := by rw [hχ.node j, if_neg hS]
    simp [neckRep, neckConst, ntDown, hχy, hχn]
  · have h0 : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [neckRep, h0]

end Rep

/-! ## 6. The selection of neck blocks -/

section Sel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  (S : Fin A.nn → Prop) [DecidablePred S] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δ h0 hmono) in
/-- **The selection of the neck blocks of `S`** on the block space: the identity on the disc
blocks and on the neck blocks of `S`, `0` on the other neck blocks. -/
def ntNeckSel (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.fst ℝ (∀ _ : Fin A.nd × Fin (Module.finrank ℝ E), Neck.scCyl δ h0 hmono n)
    (∀ _ : Fin A.nn × Fin (Module.finrank ℝ E), Neck.scCylC δ h0 hmono n)).prod
    (ContinuousLinearMap.pi fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
      (if S o.1 then (1 : ℝ) else 0) • (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono n) o).comp
          (ContinuousLinearMap.snd ℝ _ _))

lemma ntNeckSel_fst (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (ntNeckSel S δ h0 hmono n v).1 = v.1 := rfl

lemma ntNeckSel_snd (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (o : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (ntNeckSel S δ h0 hmono n v).2 o = if S o.1 then v.2 o else 0 := by
  change (if S o.1 then (1 : ℝ) else 0) • v.2 o = _
  by_cases h : S o.1
  · rw [if_pos h, if_pos h, one_smul]
  · rw [if_neg h, if_neg h, zero_smul]

/-- **The selection commutes with the inclusions of the levels.** -/
lemma toBase_ntNeckSel (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (ntNeckSel S δ h0 hmono n v) =
      ntNeckSel S δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [blocks_toBase n (ntNeckSel S δ h0 hmono n v), blocks_toBase n v]
  refine Prod.ext rfl (funext fun o => ?_)
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylC δ h0 hmono).toScScale) n
  have h1 : ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        Neck.scCylC δ h0 hmono).toBase n
      (ntNeckSel S δ h0 hmono n v).2) o =
      (Neck.scCylC δ h0 hmono).toBase n ((ntNeckSel S δ h0 hmono n v).2 o) := congrFun (e2 _) o
  have h2 : ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        Neck.scCylC δ h0 hmono).toBase n v.2) o =
      (Neck.scCylC δ h0 hmono).toBase n (v.2 o) := congrFun (e2 _) o
  change ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono).toBase n
      (ntNeckSel S δ h0 hmono n v).2) o = (if S o.1 then (1 : ℝ) else 0) •
    ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono).toBase n v.2) o
  rw [h1, h2]
  exact map_smul ((Neck.scCylC δ h0 hmono).toBase n) _ _

variable (δ h0 hmono) in
/-- The selection of the neck blocks of `S` on the fibre blocks. -/
def ntNeckSelF (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.fst ℝ
    (∀ _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E), Neck.scCylOff 2 δ h0 hmono n)
    (∀ _ : Fin A.nn × Fin (Module.finrank ℝ E), Neck.scCylOff 2 δ h0 hmono n)).prod
    (ContinuousLinearMap.pi fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
      (if S o.1 then (1 : ℝ) else 0) • (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono n) o).comp
          (ContinuousLinearMap.snd ℝ _ _))

lemma ntNeckSelF_fst (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (ntNeckSelF S δ h0 hmono n v).1 = v.1 := rfl

lemma ntNeckSelF_snd (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (o : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (ntNeckSelF S δ h0 hmono n v).2 o = if S o.1 then v.2 o else 0 := by
  change (if S o.1 then (1 : ℝ) else 0) • v.2 o = _
  by_cases h : S o.1
  · rw [if_pos h, if_pos h, one_smul]
  · rw [if_neg h, if_neg h, zero_smul]

lemma toBase_ntNeckSelF (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (ntNeckSelF S δ h0 hmono n v) =
      ntNeckSelF S δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
  rw [p1ncg_fibre_toBase n (ntNeckSelF S δ h0 hmono n v), p1ncg_fibre_toBase n v]
  refine Prod.ext rfl (funext fun o => ?_)
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylOff 2 δ h0 hmono).toScScale) n
  have h1 : ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        Neck.scCylOff 2 δ h0 hmono).toBase n
      (ntNeckSelF S δ h0 hmono n v).2) o =
      (Neck.scCylOff 2 δ h0 hmono).toBase n ((ntNeckSelF S δ h0 hmono n v).2 o) := congrFun (e2 _) o
  have h2 : ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        Neck.scCylOff 2 δ h0 hmono).toBase n v.2) o =
      (Neck.scCylOff 2 δ h0 hmono).toBase n (v.2 o) := congrFun (e2 _) o
  change ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
        Neck.scCylOff 2 δ h0 hmono).toBase n
      (ntNeckSelF S δ h0 hmono n v).2) o = (if S o.1 then (1 : ℝ) else 0) •
    ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylOff 2 δ h0 hmono).toBase n v.2) o
  rw [h1, h2]
  exact map_smul ((Neck.scCylOff 2 δ h0 hmono).toBase n) _ _

end Sel

/-! ## 7. The multipliers on the blocks of sections -/

section Mult

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {χ : T.X.S → ℝ}
  {S : Fin C.A.nn → Prop} [DecidablePred S] (hχ : NTCutFor C χ S)

/-- **`Θ⁺ = χ Γ` on the blocks**, at every level: the multiplier of the matrices `ntCoefUp` on
the disc blocks, the selection of the necks of `S`. -/
def ntThUp (n : ℕ) : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) n :=
  ntNeckSel S C.δ C.h0 C.hmono n ∘L
    mOp C.δ C.h0 C.hmono (contDiff_ntCoefUp hχ) (tsupport_ntCoefUp (C := C) (χ := χ)) n

/-- **`Θ⁻ = χ Γ⁻¹` on the blocks**, at every level. -/
def ntThDown (n : ℕ) : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) n :=
  ntNeckSel S C.δ C.h0 C.hmono n ∘L
    mOp C.δ C.h0 C.hmono (contDiff_ntCoefDown hχ) (tsupport_ntCoefDown (C := C) (χ := χ)) n

lemma toBase_ntThUp (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono).toBase n (ntThUp C hχ n v) =
      ntThUp C hχ 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [ntThUp, ContinuousLinearMap.comp_apply, toBase_ntNeckSel, toBase_mOp]
  rfl

lemma toBase_ntThDown (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono).toBase n (ntThDown C hχ n v) =
      ntThDown C hχ 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [ntThDown, ContinuousLinearMap.comp_apply, toBase_ntNeckSel, toBase_mOp]
  rfl

/-- **`Θ⁺` maps the representatives of `ζ` in `A` to the representatives of `χ Γ ζ` in the
atlas at `c`.** -/
theorem ntUp_isRep {ζ : Section E2 T.X} {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsRep (A := C.A) ζ w) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntUp c χ ζ)
      (ntThUp C hχ 0 w) := by
  refine ⟨fun i k => ?_, fun (j : Fin C.A.nn) k => ?_⟩
  · have h1 := coeFn_mOp (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (contDiff_ntCoefUp hχ)
      (tsupport_ntCoefUp (C := C) (χ := χ)) w i k
    have h2 : ∀ᵐ x ∂cyl, ∀ l, H.val (w.1 (i, l)) x = discRep C.A i l ζ x :=
      ae_all_iff.2 fun l => hr.1 i l
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (ntUp_discRep C hχ ζ i k x).symm
    exact Finset.sum_congr rfl fun l _ => by rw [hx2 l]
  · have e : neckBlock (A := C.ntAtlas) (ntThUp C hχ 0 w) j k =
        if S j then neckBlock (A := C.A) w j k else 0 :=
      ntNeckSel_snd S 0 _ (j, k)
    have hn : C.A.node j ∈ T.X.nodalPts := C.node_nodal j
    by_cases hS : S j
    · rw [e, if_pos hS]
      refine ⟨(hr.2 j k).1.trans ?_, (hr.2 j k).2.trans
        (EventuallyEq.of_eq (ntUp_neckRep C hχ ζ hS k).symm)⟩
      change crd k (ζ (C.A.node j)) = crd k (ntUp c χ ζ (C.A.node j))
      rw [ntUp_nodal ζ hn, hχ.node j, if_pos hS, one_smul]
    · rw [e, if_neg hS]
      refine ⟨?_, ?_⟩
      · change (0 : ℝ) = crd k (ntUp c χ ζ (C.A.node j))
        rw [ntUp_nodal ζ hn, hχ.node j, if_neg hS, zero_smul, map_zero]
      · rw [ntUp_neckRep_zero C hχ ζ hS k]
        exact val_zero_ae

/-- **`Θ⁻` maps the representatives of `η` in the atlas at `c` to the representatives of
`χ Γ⁻¹ η` in `A`.** -/
theorem ntDown_isRep {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v) :
    IsRep (A := C.A) (ntDown c χ η) (ntThDown C hχ 0 v) := by
  refine ⟨fun i l => ?_, fun j k => ?_⟩
  · have h1 := coeFn_mOp (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (contDiff_ntCoefDown hχ)
      (tsupport_ntCoefDown (C := C) (χ := χ)) v i l
    have h2 : ∀ᵐ x ∂cyl, ∀ k, H.val (v.1 (i, k)) x = discRep C.ntAtlas i k η x :=
      ae_all_iff.2 fun k => hr.1 i k
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (ntDown_discRep C hχ η i l x).symm
    exact Finset.sum_congr rfl fun k _ => by rw [hx2 k]
  · have e : neckBlock (A := C.A) (ntThDown C hχ 0 v) j k =
        if S j then neckBlock (A := C.ntAtlas) v j k else 0 :=
      ntNeckSel_snd S 0 _ (j, k)
    have hn : C.A.node j ∈ T.X.nodalPts := C.node_nodal j
    by_cases hS : S j
    · rw [e, if_pos hS]
      refine ⟨(hr.2 j k).1.trans ?_, (hr.2 j k).2.trans
        (EventuallyEq.of_eq (ntDown_neckRep C hχ η hS k).symm)⟩
      change crd k (η (C.A.node j)) = crd k (ntDown c χ η (C.A.node j))
      rw [ntDown_nodal η hn, hχ.node j, if_pos hS, one_smul]
    · rw [e, if_neg hS]
      refine ⟨?_, ?_⟩
      · change (0 : ℝ) = crd k (ntDown c χ η (C.A.node j))
        rw [ntDown_nodal η hn, hχ.node j, if_neg hS, zero_smul, map_zero]
      · rw [ntDown_neckRep_zero C hχ η hS k]
        exact val_zero_ae

/-- **`Θ⁺` maps `H^{3,δ₀}_c` of the constant map into `H^{3,δ₀}_c(c*TS²)`.** -/
theorem ntUp_mem {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ sectionSpace C.A C.δ C.h0 C.hmono) : ntThUp C hχ 0 w ∈ ntFu C := by
  rw [sectionSpace_eq_sectionsSub continuous_const] at hw
  obtain ⟨ζ, hc, hm, hr⟩ := hw
  exact (mem_ntFu_iff C).2 ⟨ntUp c χ ζ, ntUp_cont hχ.supp hχ.smooth.continuous hc,
    ntUp_matching hχ.matching hm, ntUp_isRep C hχ hr⟩

/-- **`Θ⁻` maps `H^{3,δ₀}_c(c*TS²)` into `H^{3,δ₀}_c` of the constant map.** -/
theorem ntDown_mem {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hv : v ∈ ntFu C) :
    ntThDown C hχ 0 v ∈ sectionSpace C.A C.δ C.h0 C.hmono := by
  obtain ⟨η, hc, hm, hr⟩ := (mem_ntFu_iff C).1 hv
  rw [sectionSpace_eq_sectionsSub continuous_const]
  exact ⟨ntDown c χ η, nt_isCont_const (ntDown_cont hχ.supp hχ.smooth.continuous hc),
    ntDown_matching hχ.matching hm, ntDown_isRep C hχ hr⟩

/-- **`Θ⁺ = χ Γ` as an sc-operator** on the block space. -/
def ntUpB : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks C.A C.δ C.h0 C.hmono) :=
  IsScOperator.toScOperator (T₀ := ntThUp C hχ 0) fun n => ⟨ntThUp C hχ n, toBase_ntThUp C hχ n⟩

/-- **`Θ⁻ = χ Γ⁻¹` as an sc-operator** on the block space. -/
def ntDnB : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks C.A C.δ C.h0 C.hmono) :=
  IsScOperator.toScOperator (T₀ := ntThDown C hχ 0)
    fun n => ⟨ntThDown C hχ n, toBase_ntThDown C hχ n⟩

lemma ntUpB_zero : ntUpB C hχ 0 = ntThUp C hχ 0 := IsScOperator.toScOperator_zero _

lemma ntDnB_zero : ntDnB C hχ 0 = ntThDown C hχ 0 := IsScOperator.toScOperator_zero _

end Mult

/-! ## 8. The node `j` -/

section Node

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`S₂ⱼ = Θ⁺ⱼ = χ₃ⱼ Γ`** on the blocks at the node `j`. -/
def ntS₂B (j : Fin T.k) : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks C.A C.δ C.h0 C.hmono) :=
  ntUpB C (ntNChi3_for C j)

/-- **`R₂ⱼ = Θ⁻ⱼ = χ₄ⱼ Γ⁻¹`** on the blocks at the node `j`. -/
def ntR₂B (j : Fin T.k) : ScOperator (blocks C.A C.δ C.h0 C.hmono) (blocks C.A C.δ C.h0 C.hmono) :=
  ntDnB C (ntNChi4_for C j)

/-- **`∑ⱼ S₂ⱼ R₂ⱼ` is the multiplication by `∑ⱼ χ₄ⱼ` on representatives**: for a section `η`
along `c.fold` with representatives `v`, `∑ⱼ S₂ⱼ R₂ⱼ v` represents `(∑ⱼ χ₄ⱼ) η`. -/
theorem nt_sum_S₂R₂_isRep {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v) :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun y => (∑ j, ntNChi4 T j y) • η y) (∑ j, ntS₂B C j 0 (ntR₂B C j 0 v)) := by
  have e : ∀ j, IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun y => ntNChi4 T j y • η y) (ntS₂B C j 0 (ntR₂B C j 0 v)) := fun j => by
    rw [ntS₂B, ntR₂B, ntUpB_zero, ntDnB_zero, ← nt_recompose (ntNChi4_for C j).supp
      (fun y h => ntNChi3_eq_one j h) η]
    exact ntUp_isRep C _ (ntDown_isRep C _ hr)
  have hsum : ∀ s : Finset (Fin T.k), IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (fun y => (∑ j ∈ s, ntNChi4 T j y) • η y)
      (∑ j ∈ s, ntS₂B C j 0 (ntR₂B C j 0 v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_smul]
      exact isRep_zero
    | insert j s hj ih =>
      convert (e j).add ih using 1
      · funext y
        simp [Finset.sum_insert hj, add_smul]
      · exact Finset.sum_insert hj
  exact hsum Finset.univ

end Node

/-! ## 9. The changes of frame on forms -/

section Forms

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

variable (c) in
/-- `χ Γ ξ`, a form along `c.fold`, for a form `ξ` along the constant map `e₂`. -/
def ntUpF (χ : T.X.S → ℝ) (ξ : Form E2 T.X) : Form E2 T.X := fun y => χ y • (ntGam c y).comp (ξ y)

variable (c) in
/-- `χ Γ⁻¹ ξ`, a form along the constant map `e₂`, for a form `ξ` along `c.fold`. -/
def ntDownF (χ : T.X.S → ℝ) (ξ : Form E2 T.X) : Form E2 T.X :=
  fun y => χ y • (tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)).comp (ξ y)

/-- The vector field `ξ(∂_d)` of a form in the direction `d` of the disc chart `i`. -/
def ntVec (i : Fin C.A.nd) (d : Fin 2) (ξ : Form E2 T.X) : Section E2 T.X :=
  fun y => ξ y (tangentCoordChange 𝓘(ℝ, E2) (C.A.center i) y y (EuclideanSpace.single d 1))

variable {χ : T.X.S → ℝ} {S : Fin C.A.nn → Prop} [DecidablePred S] (hχ : NTCutFor C χ S)

include hχ in
/-- The disc representatives of `χ Γ ξ` at `c`. -/
lemma ntUpF_formDiscRep (ξ : Form E2 T.X) (i : Fin C.A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    formDiscRep C.ntAtlas i d k (ntUpF c χ ξ) p =
      ∑ l, ntCoefUp C χ i k l p * formDiscRep C.A i d l ξ p := by
  change discRep C.ntAtlas i k (ntUp c χ (ntVec C i d ξ)) p =
    ∑ l, ntCoefUp C χ i k l p * discRep C.A i l (ntVec C i d ξ) p
  exact ntUp_discRep C hχ _ i k p

include hχ in
/-- The disc representatives of `χ Γ⁻¹ ξ` at the constant map. -/
lemma ntDownF_formDiscRep (ξ : Form E2 T.X) (i : Fin C.A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    formDiscRep C.A i d l (ntDownF c χ ξ) p =
      ∑ k, ntCoefDown C χ i l k p * formDiscRep C.ntAtlas i d k ξ p := by
  change discRep C.A i l (ntDown c χ (ntVec C i d ξ)) p =
    ∑ k, ntCoefDown C χ i l k p * discRep C.ntAtlas i k (ntVec C i d ξ) p
  exact ntDown_discRep C hχ _ i l p

include hχ in
/-- On a neck of `S` the representatives of `χ Γ ξ` at `c` are those of `ξ`. -/
lemma ntUpF_formNeckRep (ξ : Form E2 T.X) {j : Fin C.A.nn} (hS : S j)
    (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep C.ntAtlas j k (ntUpF c χ ξ) = formNeckRep C.A j k ξ := by
  funext p
  by_cases hp : 0 < p.1 - C.A.s0 j
  · set y := T.X.polar (C.A.hol j) p with hy
    have hχy : χ y = 1 := by rw [hχ.neck j _ (by linarith), if_pos hS]
    have hy2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      C.fold_polar j _ (by linarith)
    set w := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0) with hw
    change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold y) (c.fold (C.A.node j)) (c.fold y) (χ y • ntGam c y (ξ y w))) =
      Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (ξ y w))
    rw [hχy, one_smul, C.fold_node j, nt_tcc_gam hy2 hy2,
      tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self hy2]
  · have h0 : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ =
      Real.smoothTransition (p.1 - C.A.s0 j) * _
    rw [h0, zero_mul, zero_mul]

include hχ in
/-- On a neck off `S` the representatives of `χ Γ ξ` at `c` vanish. -/
lemma ntUpF_formNeckRep_zero (ξ : Form E2 T.X) {j : Fin C.A.nn} (hS : ¬ S j)
    (k : Fin (Module.finrank ℝ E2)) : formNeckRep C.ntAtlas j k (ntUpF c χ ξ) = 0 := by
  funext p
  by_cases hp : 0 < p.1 - C.A.s0 j
  · have hχy : χ (T.X.polar (C.A.hol j) p) = 0 := by
      rw [hχ.neck j _ (by linarith), if_neg hS]
    change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold (T.X.polar (C.A.hol j) p)) (c.fold (C.A.node j))
        (c.fold (T.X.polar (C.A.hol j) p))
        (χ (T.X.polar (C.A.hol j) p) • ntGam c (T.X.polar (C.A.hol j) p)
          (ξ (T.X.polar (C.A.hol j) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0))))) = 0
    rw [hχy, zero_smul, map_zero, map_zero, mul_zero]
  · have h0 : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ = 0
    rw [h0, zero_mul]

include hχ in
/-- On a neck of `S` the representatives of `χ Γ⁻¹ ξ` at the constant map are those of `ξ` at
`c`. -/
lemma ntDownF_formNeckRep (ξ : Form E2 T.X) {j : Fin C.A.nn} (hS : S j)
    (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep C.A j k (ntDownF c χ ξ) = formNeckRep C.ntAtlas j k ξ := by
  funext p
  by_cases hp : 0 < p.1 - C.A.s0 j
  · set y := T.X.polar (C.A.hol j) p with hy
    have hχy : χ y = 1 := by rw [hχ.neck j _ (by linarith), if_pos hS]
    set w := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0) with hw
    change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) (χ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y)
          (pt 2 : S2) (c.fold y) (ξ y w))) =
      Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (c.fold y) (c.fold (C.A.node j)) (c.fold y) (ξ y w))
    rw [hχy, one_smul, C.fold_node j, tangentCoordChange_self (mem_extChartAt_source _)]
  · have h0 : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ =
      Real.smoothTransition (p.1 - C.A.s0 j) * _
    rw [h0, zero_mul, zero_mul]

include hχ in
/-- On a neck off `S` the representatives of `χ Γ⁻¹ ξ` at the constant map vanish. -/
lemma ntDownF_formNeckRep_zero (ξ : Form E2 T.X) {j : Fin C.A.nn} (hS : ¬ S j)
    (k : Fin (Module.finrank ℝ E2)) : formNeckRep C.A j k (ntDownF c χ ξ) = 0 := by
  funext p
  by_cases hp : 0 < p.1 - C.A.s0 j
  · have hχy : χ (T.X.polar (C.A.hol j) p) = 0 := by
      rw [hχ.neck j _ (by linarith), if_neg hS]
    change Real.smoothTransition (p.1 - C.A.s0 j) * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (χ (T.X.polar (C.A.hol j) p) • tangentCoordChange 𝓘(ℝ, E2)
          (c.fold (T.X.polar (C.A.hol j) p)) (pt 2 : S2) (c.fold (T.X.polar (C.A.hol j) p))
          (ξ (T.X.polar (C.A.hol j) p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) p (1, 0))))) = 0
    rw [hχy, zero_smul, map_zero, map_zero, mul_zero]
  · have h0 : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ = 0
    rw [h0, zero_mul]

/-- **`Θ⁺ = χ Γ` on the fibre blocks**, at every level. -/
def ntThUpF (n : ℕ) :
    (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  ntNeckSelF S C.δ C.h0 C.hmono n ∘L
    p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefUp hχ) (tsupport_ntCoefUp (C := C) (χ := χ)) n

/-- **`Θ⁻ = χ Γ⁻¹` on the fibre blocks**, at every level. -/
def ntThDownF (n : ℕ) :
    (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  ntNeckSelF S C.δ C.h0 C.hmono n ∘L
    p1ncgMul C.δ C.h0 C.hmono (contDiff_ntCoefDown hχ) (tsupport_ntCoefDown (C := C) (χ := χ)) n

lemma toBase_ntThUpF (n : ℕ) (v : (fibreBlocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntThUpF C hχ n v) =
      ntThUpF C hχ 0 ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [ntThUpF, ContinuousLinearMap.comp_apply, toBase_ntNeckSelF, toBase_p1ncgMul]
  rfl

lemma toBase_ntThDownF (n : ℕ) (v : (fibreBlocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntThDownF C hχ n v) =
      ntThDownF C hχ 0 ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [ntThDownF, ContinuousLinearMap.comp_apply, toBase_ntNeckSelF, toBase_p1ncgMul]
  rfl

/-- **`Θ⁺` maps the representatives of `ξ` in `A` to the representatives of `χ Γ ξ` in the atlas
at `c`.** -/
theorem ntUpF_isFormRep {ξ : Form E2 T.X} {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.A) ξ w) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntUpF c χ ξ)
      (ntThUpF C hχ 0 w) := by
  refine ⟨fun i d k => ?_, fun (j : Fin C.A.nn) k => ?_⟩
  · have h1 := coeFn_p1ncgMul (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (contDiff_ntCoefUp hχ) (tsupport_ntCoefUp (C := C) (χ := χ)) w i d k
    have h2 : ∀ᵐ x ∂cyl, ∀ l, H.val (w.1 (i, d, l)) x = formDiscRep C.A i d l ξ x :=
      ae_all_iff.2 fun l => hr.1 i d l
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (ntUpF_formDiscRep C hχ ξ i d k x).symm
    exact Finset.sum_congr rfl fun l _ => by rw [hx2 l]
  · have e : fNeckBlock (A := C.ntAtlas) (ntThUpF C hχ 0 w) j k =
        if S j then fNeckBlock (A := C.A) w j k else 0 :=
      ntNeckSelF_snd S 0 _ (j, k)
    by_cases hS : S j
    · rw [e, if_pos hS]
      exact (hr.2 j k).trans (EventuallyEq.of_eq (ntUpF_formNeckRep C hχ ξ hS k).symm)
    · rw [e, if_neg hS, ntUpF_formNeckRep_zero C hχ ξ hS k]
      exact val_zero_ae

/-- **`Θ⁻` maps the representatives of `ξ` in the atlas at `c` to the representatives of
`χ Γ⁻¹ ξ` in `A`.** -/
theorem ntDownF_isFormRep {ξ : Form E2 T.X} {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ v) :
    IsFormRep (A := C.A) (ntDownF c χ ξ) (ntThDownF C hχ 0 v) := by
  refine ⟨fun i d l => ?_, fun j k => ?_⟩
  · have h1 := coeFn_p1ncgMul (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (contDiff_ntCoefDown hχ) (tsupport_ntCoefDown (C := C) (χ := χ)) v i d l
    have h2 : ∀ᵐ x ∂cyl, ∀ k, H.val (v.1 (i, d, k)) x = formDiscRep C.ntAtlas i d k ξ x :=
      ae_all_iff.2 fun k => hr.1 i d k
    filter_upwards [h1, h2] with x hx1 hx2
    refine hx1.trans ?_
    refine Eq.trans ?_ (ntDownF_formDiscRep C hχ ξ i d l x).symm
    exact Finset.sum_congr rfl fun k _ => by rw [hx2 k]
  · have e : fNeckBlock (A := C.A) (ntThDownF C hχ 0 v) j k =
        if S j then fNeckBlock (A := C.ntAtlas) v j k else 0 :=
      ntNeckSelF_snd S 0 _ (j, k)
    by_cases hS : S j
    · rw [e, if_pos hS]
      exact (hr.2 j k).trans (EventuallyEq.of_eq (ntDownF_formNeckRep C hχ ξ hS k).symm)
    · rw [e, if_neg hS, ntDownF_formNeckRep_zero C hχ ξ hS k]
      exact val_zero_ae

/-- **`Θ⁺ = χ Γ` as an sc-operator** on the fibre blocks. -/
def ntUpFB :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  IsScOperator.toScOperator (T₀ := ntThUpF C hχ 0)
    fun n => ⟨ntThUpF C hχ n, toBase_ntThUpF C hχ n⟩

/-- **`Θ⁻ = χ Γ⁻¹` as an sc-operator** on the fibre blocks. -/
def ntDnFB :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  IsScOperator.toScOperator (T₀ := ntThDownF C hχ 0)
    fun n => ⟨ntThDownF C hχ n, toBase_ntThDownF C hχ n⟩

lemma ntUpFB_zero : ntUpFB C hχ 0 = ntThUpF C hχ 0 := IsScOperator.toScOperator_zero _

lemma ntDnFB_zero : ntDnFB C hχ 0 = ntThDownF C hχ 0 := IsScOperator.toScOperator_zero _

/-- **`Uⱼ = Θ⁺ⱼ = χ₃ⱼ Γ`** on the fibre blocks at the node `j`. -/
def ntUB (j : Fin T.k) :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  ntUpFB C (ntNChi3_for C j)

/-- **`Q₂ⱼ = Θ⁻ⱼ = χ₄ⱼ Γ⁻¹`** on the fibre blocks at the node `j`. -/
def ntQ₂B (j : Fin T.k) :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  ntDnFB C (ntNChi4_for C j)

end Forms

end GWMemoir
