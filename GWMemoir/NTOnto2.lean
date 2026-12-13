import GWMemoir.NTOnto

/-!
# The operator along the centre of a tree chart is onto: the solution near the ghost components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, for the operator
`D' = ntD C : E_c → F_c` along the centre `c = NTCentre.std T {v₀} hmn` of a tree chart with one
main component `v₀`; the generalization of `GWMemoir.P1NCVNode` from `twoSpheres` to trees.

The only nodal point of `v₀` is its point `e₂`, and `c` is the constant `e₂` on all the other
components.  Let `κ₄ = ntGhCut v₀ (21/25) (43/50)` and `κ₃ = ntGhCut v₀ (19/25) (39/50)`: on `v₀`
the transitions in the height from `e₂`, `1` on all the other components.  Both are adapted to all
necks (`ntGhCut_for`).  For a form `y ∈ F_c` representing `ξ`:

* `Θ⁻ y = κ₄ Γ⁻¹ ξ` lies in the fibre at the constant map `e₂` of the whole tree, and the
  Cauchy–Riemann operator along the constant map is onto on level `0`
  (`GWMemoir.ntCrLv_zero_surjective`, `SphTree.ntOntoHypStd`): `D e = Θ⁻ y` for a section `ζ`
  along `e₂` with blocks `e`;
* `v = κ₃ Γ ζ` lies in `H^{3,δ₀}_c(c*TS²)`, and on the ghost components and above the height
  `43/50` of `v₀`, where `κ₃ = κ₄ = 1` near the point, `ntForm c v = Γ ∂̄ ζ` and
  `κ₃ Γ (κ₄ Γ⁻¹ ξ) = ξ`.

Hence `y − ntOp v` represents a form vanishing on the ghost components and above the height
`43/50` of `v₀`, and ontoness reduces to the forms supported on `v₀` below that height, where `c`
is the identity of `S²`.

## Main results

* `ntGhCut v₀ a c`, `ntGhCut_contMDiff`, `ntGhCut_eventually_one`, **`ntGhCut_for`**;
* **`nt_node_step`**: for every `y ∈ F_c` on level `0` there is `v ∈ H^{3,δ₀}_c(c*TS²)` such that
  `y − ntOp v` represents a form vanishing on the ghost components and above the height `43/50`
  of `v₀`;
* `NTOntoMain C`: every element of `F_c` on level `0` representing such a form is `ntOp v` for
  some `v ∈ H^{3,δ₀}_c(c*TS²)`;
* **`nt_free_of_main`**, **`nt_onto_iff_main`**: `Surjective (D' 0) ↔ NTOntoMain C` for `s ≤ 3`;
  **`nt_onto_of_main`**: `NTOntoMain C` gives ontoness of `D'` on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off of the ghost components -/

section Cut

variable {m : ℕ} {T : SphTree m}

variable (T) in
/-- **The cut-off of the ghost components**: on the component `v₀` the transition in the height
from `e₂`, `1` on the other components. -/
def ntGhCut (v₀ : Fin (T.k + 1)) (a c : ℝ) : T.X.S → ℝ := fun y =>
  if (NTSph.proj T.k y).1 = v₀ then ntCutS a c true (NTSph.proj T.k y).2 else 1

variable {v₀ : Fin (T.k + 1)} {a c : ℝ}

lemma ntGhCut_comp (v : Fin (T.k + 1)) (z : S2) :
    ntGhCut T v₀ a c (NTSph.comp T.k v z) = if v = v₀ then ntCutS a c true z else 1 := by
  simp only [ntGhCut, NTSph.proj_comp]

lemma ntGhCut_comp_self (z : S2) : ntGhCut T v₀ a c (NTSph.comp T.k v₀ z) = ntCutS a c true z := by
  rw [ntGhCut_comp, if_pos rfl]

lemma ntGhCut_comp_ne {v : Fin (T.k + 1)} (hv : v ≠ v₀) (z : S2) :
    ntGhCut T v₀ a c (NTSph.comp T.k v z) = 1 := by
  rw [ntGhCut_comp, if_neg hv]

/-- **The cut-off is smooth.** -/
theorem ntGhCut_contMDiff (v₀ : Fin (T.k + 1)) (a c : ℝ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntGhCut T v₀ a c) := by
  intro y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [NTSph.contMDiffAt_comp_iff]
  by_cases hv : v = v₀
  · subst hv
    have e : ntGhCut T v a c ∘ NTSph.comp T.k v = ntCutS a c true :=
      funext fun z => ntGhCut_comp_self z
    rw [e]
    exact contMDiff_ntCutS a c true z
  · have e : ntGhCut T v₀ a c ∘ NTSph.comp T.k v = fun _ => 1 :=
      funext fun z => ntGhCut_comp_ne hv z
    rw [e]
    exact contMDiffAt_const

/-- **`= 1` near the points of the ghost components and above the height `c` of `v₀`.** -/
theorem ntGhCut_eventually_one (hac : a < c) {v : Fin (T.k + 1)} {z : S2}
    (h : v ≠ v₀ ∨ c < ntHt true z) :
    ∀ᶠ y in 𝓝 (NTSph.comp T.k v z), ntGhCut T v₀ a c y = 1 := by
  by_cases hv : v = v₀
  · subst hv
    have hz : c < ntHt true z := h.resolve_left (not_not.2 rfl)
    have hU : IsOpen (NTSph.comp T.k v '' {z | c < ntHt true z}) :=
      (NTSph.isOpenEmbedding_comp T.k v).isOpenMap _
        (isOpen_lt continuous_const (contMDiff_ntHt true).continuous)
    filter_upwards [hU.mem_nhds ⟨z, hz, rfl⟩]
    rintro _ ⟨z', hz', rfl⟩
    rw [ntGhCut_comp_self, ntCutS_one hac (le_of_lt hz')]
  · filter_upwards [(NTSph.isOpenEmbedding_comp T.k v).isOpen_range.mem_nhds ⟨z, rfl⟩]
    rintro _ ⟨z', rfl⟩
    exact ntGhCut_comp_ne hv z'

/-- `= 1` on the ghost components and above the height `c` of `v₀`. -/
lemma ntGhCut_eq_one (hac : a < c) {v : Fin (T.k + 1)} {z : S2}
    (h : v ≠ v₀ ∨ c ≤ ntHt true z) : ntGhCut T v₀ a c (NTSph.comp T.k v z) = 1 := by
  by_cases hv : v = v₀
  · subst hv
    rw [ntGhCut_comp_self, ntCutS_one hac (h.resolve_left (not_not.2 rfl))]
  · exact ntGhCut_comp_ne hv z

/-- The cut-off vanishes on `v₀` below the height `a`. -/
lemma ntGhCut_ne_zero (hac : a < c) {y : T.X.S} (hy : ntGhCut T v₀ a c y ≠ 0) :
    y ∈ (range (NTSph.comp T.k v₀))ᶜ ∪ ntCap T a (v₀, true) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  by_cases hv : v = v₀
  · subst hv
    rw [ntGhCut_comp_self] at hy
    exact Or.inr (mem_ntCap_comp.2 ⟨rfl, (ntCutS_pos hac hy).le⟩)
  · refine Or.inl fun ⟨z', he⟩ => hv ?_
    exact ((NTSph.comp_inj.1 he).1).symm

/-- The support of the cut-off. -/
theorem ntGhCut_tsupport (hac : a < c) :
    tsupport (ntGhCut T v₀ a c) ⊆ (range (NTSph.comp T.k v₀))ᶜ ∪ ntCap T a (v₀, true) :=
  closure_minimal (fun _ hy => ntGhCut_ne_zero hac hy)
    ((NTSph.isOpenEmbedding_comp T.k v₀).isOpen_range.isClosed_compl.union
      (isClosed_ntCap a _))

variable {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}

include hmn in
/-- `= 1` near the nodal points: the only nodal point of `v₀` is its point `e₂`. -/
lemma ntGhCut_end (hac : a < c) {vb : Fin (T.k + 1) × Bool} (hn : T.endPt vb ∈ T.X.nodalPts)
    {z : S2} (hz : c ≤ ntHt vb.2 z) : ntGhCut T v₀ a c (NTSph.comp T.k vb.1 z) = 1 := by
  obtain ⟨v, b⟩ := vb
  by_cases hv : v = v₀
  · subst hv
    cases b
    · exact absurd hn (hmn v (Finset.mem_singleton_self v))
    · exact ntGhCut_eq_one hac (Or.inr hz)
  · exact ntGhCut_comp_ne hv z

include hmn in
lemma ntGhCut_nodal (hac : a < c) (hc : c ≤ 1) {x : T.X.S} (hx : x ∈ T.X.nodalPts) :
    ntGhCut T v₀ a c x = 1 := by
  obtain ⟨vb, rfl⟩ := T.exists_endPt_of_nodal hx
  exact ntGhCut_end (hmn := hmn) hac hx (by rw [ntHt_signPt]; exact hc)

/-- **The cut-off of the ghost components is adapted to all necks** (`3/4 ≤ a < c ≤ 9/10`). -/
theorem ntGhCut_for (C : NTChart T (NTCentre.std T {v₀} hmn)) (ha : 3 / 4 ≤ a) (hac : a < c)
    (hc : c ≤ 9 / 10) : NTCutFor C (ntGhCut T v₀ a c) (fun _ => True) where
  smooth := ntGhCut_contMDiff v₀ a c
  supp x hx := by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
    by_cases hv : v = v₀
    · subst hv
      rw [nt_std_fold_main (Finset.mem_singleton_self _)]
      rcases ntGhCut_tsupport hac hx with h | h
      · exact absurd ⟨z, rfl⟩ h
      · obtain ⟨-, hz⟩ := mem_ntCap_comp.1 h
        exact ntE2_mem_source (by change -1 < ntHt true z; linarith)
    · rw [nt_std_fold_ghost (by rwa [Finset.mem_singleton])]
      exact mem_extChartAt_source _
  node j' := by
    rw [if_pos trivial]
    exact ntGhCut_nodal (hmn := hmn) hac (by linarith) (C.node_nodal j')
  neck j' p hp := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j' hvb p hp
    rw [if_pos trivial, hz]
    exact ntGhCut_end (hmn := hmn) hac (hvb ▸ C.node_nodal j') (hc.trans hh)
  matching x y h := by
    rw [ntGhCut_nodal (hmn := hmn) hac (by linarith) ⟨_, h, Sym2.mem_mk_left x y⟩,
      ntGhCut_nodal (hmn := hmn) hac (by linarith) ⟨_, h, Sym2.mem_mk_right x y⟩]

end Cut

/-! ## 2. The solution near the ghost components -/

section Node

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn))

set_option quotPrecheck false in
local notation "cs" => NTCentre.std T {v₀} hmn
local notation "FB" => fibreBlocks C.ntAtlas C.δ C.h0 C.hmono
local notation "κ₃" => ntGhCut T v₀ (19 / 25) (39 / 50)
local notation "κ₄" => ntGhCut T v₀ (21 / 25) (43 / 50)

/-- On the ghost components and at the points of height `> -1` of `v₀` the centre lies in the
chart at `e₂`. -/
lemma nt_std_fold_src {v : Fin (T.k + 1)} {z : S2} (h : v ≠ v₀ ∨ -1 < ntHt true z) :
    (cs).fold (NTSph.comp T.k v z) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  by_cases hv : v = v₀
  · subst hv
    rw [nt_std_fold_main (Finset.mem_singleton_self _)]
    exact ntE2_mem_source (h.resolve_left (not_not.2 rfl))
  · rw [nt_std_fold_ghost (by rwa [Finset.mem_singleton])]
    exact mem_extChartAt_source _

/-- `projF J₀ ξ` at a point depends only on `ξ` at that point. -/
lemma nt_projF_congr {ξ₁ ξ₂ : Form E2 T.X} {x : T.X.S} (h : ξ₁ x = ξ₂ x) :
    projF p1ncJ0 ξ₁ x = projF p1ncJ0 ξ₂ x := by
  simp only [projF, twist, Pi.smul_apply, Pi.add_apply, h]

/-- **The solution near the ghost components**: for every `y ∈ F_c` on level `0` there is
`v ∈ H^{3,δ₀}_c(c*TS²)` (the blocks of `κ₃ Γ ζ`, `D ζ = κ₄ Γ⁻¹ y` for the operator `D` of the
constant map) such that `y − ntOp v` represents a form vanishing on the ghost components and above
the height `43/50` of `v₀`. -/
theorem nt_node_step (y : (ntFib C) 0) :
    ∃ v ∈ ntFu C, ∃ ξ : Form E2 T.X,
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ
        (@HSub.hSub (FB 0) (FB 0) (FB 0) _ y.1 (ntOp C (ntLD C) 0 v)) ∧
      ∀ w z, (w ≠ v₀ ∨ 43 / 50 ≤ ntHt true z) → ξ (NTSph.comp T.k w z) = 0 := by
  have h4 := ntGhCut_for C (a := 21 / 25) (c := 43 / 50) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ntGhCut_for C (a := 19 / 25) (c := 39 / 50) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ξ, ha, hξ⟩ := (ntFib_mem_iff C 0 y.1).1 y.2
  -- `Θ⁻ y = κ₄ Γ⁻¹ ξ` in the fibre at the constant map
  set w := ntThDownF C h4 0 y.1 with hw
  have hwr : IsFormRep (A := C.A) (ntDownF cs κ₄ ξ) w := ntDownF_isFormRep C h4 hξ
  have hwm : w ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono := by
    rw [fibreSpace_eq_formsSub jStd C.A C.δ C.h0 C.hmono]
    exact ⟨ntDownF cs κ₄ ξ, ntDownF_anti h4.supp ha, hwr⟩
  -- `D e = Θ⁻ y`
  have hsm := T.neckSmooth_of_isStdNeck C.hA
  obtain ⟨e, he⟩ := ntCrLv_zero_surjective hsm
    (T.ntOntoHypStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ) ⟨w, hwm⟩
  have he' : linOpN T.chartsOnto C.G C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) e.1 = w :=
    (toBase_linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 _ e.1).symm.trans
      (congrArg Subtype.val he)
  have hem : e.1 ∈ sectionSpace C.A C.δ C.h0 C.hmono := e.2
  obtain ⟨ζ, hc, -, hr⟩ :=
    (sectionSpace_eq_sectionsSub continuous_const C.A C.δ C.h0 C.hmono).le hem
  have eJ : jStd.J (pt 2 : S2) = p1ncJ0 := ContinuousLinearMap.ext p1ncg_j_pt
  have hDr : IsFormRep (A := C.A) (projF p1ncJ0 (dForm ζ)) w := by
    rw [← he', ← eJ]
    exact isFormRep_linOpN T.chartsOnto hsm C.G hc hr _
  -- `v = κ₃ Γ ζ`
  set v := ntThUp C h3 0 e.1 with hv
  have hvm : v ∈ ntFu C := ntUp_mem C h3 hem
  have hvr := ntUp_isRep C h3 hr
  have hvc := ntUp_cont h3.supp h3.smooth.continuous hc
  have hO := ntForm_isFormRep C (ntLD C) hvc hvr
  have hU1 := ntUpF_isFormRep C h3 hwr
  have hU2 := ntUpF_isFormRep C h3 hDr
  refine ⟨v, hvm, (ξ - ntUpF cs κ₃ (ntDownF cs κ₄ ξ)) +
    (ntUpF cs κ₃ (projF p1ncJ0 (dForm ζ)) - ntForm cs (ntUp cs κ₃ ζ)), ?_, ?_⟩
  · have h := (hξ.sub hU1).add (hU2.sub hO)
    convert h using 1
    exact (sub_add_sub_cancel _ _ _).symm
  · intro w' z hz
    set x := NTSph.comp T.k w' z with hx
    have h2 : (cs).fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      nt_std_fold_src (hz.imp id fun h => by linarith)
    have hk4 : κ₄ x = 1 := ntGhCut_eq_one (by norm_num) hz
    have hk3 : ∀ᶠ x' in 𝓝 x, κ₃ x' = 1 :=
      ntGhCut_eventually_one (by norm_num) (hz.imp id fun h => by linarith)
    have hsrc : ∀ᶠ x' in 𝓝 x,
        (cs).fold x' ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
      (cs).contMDiff_fold.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds h2)
    -- `κ₃ Γ (κ₄ Γ⁻¹ ξ) = ξ` at `x`
    have e1 : ntUpF cs κ₃ (ntDownF cs κ₄ ξ) x = ξ x := by
      ext1 u
      simp only [ntUpF, ntDownF, hk3.self_of_nhds, hk4, one_smul,
        ContinuousLinearMap.comp_apply]
      rw [ntGam, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h2⟩,
        mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]
    -- `ntForm (κ₃ Γ ζ) = κ₃ Γ ∂̄ ζ` at `x`
    have hev : ntDown cs κ₃ (ntUp cs κ₃ ζ) =ᶠ[𝓝 x] ζ := by
      filter_upwards [hk3, hsrc] with x' h1 h2'
      simp only [ntDown, ntUp, h1, one_smul]
      exact nt_reg_tcc_gam cs h2' _
    have hd : dForm (ntDown cs κ₃ (ntUp cs κ₃ ζ)) x = dForm ζ x := hev.mfderiv_eq
    have e2 : ntForm cs (ntUp cs κ₃ ζ) x = ntUpF cs κ₃ (projF p1ncJ0 (dForm ζ)) x := by
      rw [ntForm_up cs _ hk3 h2]
      simp only [ntUpF, nt_projF_congr hd]
    change (ξ x - ntUpF cs κ₃ (ntDownF cs κ₄ ξ) x) +
      (ntUpF cs κ₃ (projF p1ncJ0 (dForm ζ)) x - ntForm cs (ntUp cs κ₃ ζ) x) = 0
    rw [e1, e2, sub_self, sub_self, add_zero]

/-- **The forms supported on `v₀` below the height `43/50`**: every element of the fibre `F_c` on
level `0` which represents a form vanishing on the ghost components and above the height `43/50`
of `v₀` is `ntOp v` for some `v ∈ H^{3,δ₀}_c(c*TS²)`.  There the centre is the identity of
`S²`. -/
def NTOntoMain : Prop :=
  ∀ f : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0,
    f ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono →
    (∃ ξ : Form E2 T.X,
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ f ∧
        ∀ w z, (w ≠ v₀ ∨ 43 / 50 ≤ ntHt true z) → ξ (NTSph.comp T.k w z) = 0) →
    ∃ v ∈ ntFu C, ntOp C (ntLD C) 0 v = f

/-- `NTOntoMain` gives ontoness without the condition at `σ`. -/
theorem nt_free_of_main (hM : NTOntoMain C) : NTOntoFree C := by
  intro y
  obtain ⟨v₂, hv₂, ξ, hξr, hξ0⟩ := nt_node_step C y
  have hf : @HSub.hSub (FB 0) (FB 0) (FB 0) _ y.1 (ntOp C (ntLD C) 0 v₂) ∈
      fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono :=
    Submodule.sub_mem _ y.2 (ntOp_mem_fibre C (ntLD C) hv₂)
  obtain ⟨v₁, hv₁, h1⟩ := hM _ hf ⟨ξ, hξr, hξ0⟩
  refine ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, ?_⟩
  rw [map_add, h1]
  exact sub_add_cancel (y.1 : FB 0) _

/-- `NTOntoFree` gives `NTOntoMain`. -/
theorem nt_main_of_free (hF : NTOntoFree C) : NTOntoMain C := fun f hf _ => hF ⟨f, hf⟩

/-- **Ontoness on level `0` is `NTOntoMain`** (`s ≤ 3`). -/
theorem nt_onto_iff_main (hs : C.s ≤ 3) : Surjective (ntD C 0) ↔ NTOntoMain C :=
  (nt_onto_iff_free C hs).trans ⟨nt_main_of_free C, nt_free_of_main C⟩

/-- **Ontoness on every level from `NTOntoMain`** (`s ≤ 3`). -/
theorem nt_onto_of_main (hs : C.s ≤ 3) (hM : NTOntoMain C) : ∀ n, Surjective (ntD C n) :=
  nt_onto_of_free C hs (nt_free_of_main C hM)

end Node

end GWMemoir
