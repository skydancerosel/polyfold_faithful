import GWMemoir.LocAddCmpTransfer
import GWMemoir.LocAddCmpPt
import GWMemoir.S2RegMain

/-!
# The section at `u = id` on `S²` under a change of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `f_u` at `u = id` on `sphere3`, `Q = S²`,
`J = jStd`, the radial local addition (`GWMemoir.s2F`, on the ball of radius `s2RegRad`).

`s2F` has `C^∞` level maps (`lacLvl_s2F`), so the transfer of `GWMemoir.LocAddCmpTransfer`
applies: for every change of coordinates `C` of the section space and the fibre at `u = id`
(`LacChange`), the changed map `g = N(·) s2F(Φ ·)` satisfies Propositions 4.7, 4.23 (index `6`),
4.25 and 4.8 on `W ∩ Φ⁻¹(ball)` (**`s2F_lac_props`**).

For two local additions `ex'`, `ex` the pointwise identity `s2FuL_lacTau` of
`GWMemoir.LocAddCmpPt` has exactly this shape, with `Φ(η) = τ ∘ η` and
`N(η) = Γ'(·, η)⁻¹ Γ(·, τ η)`.  The change of coordinates of the block spaces built from `τ`
and `N` is not constructed here; `LacChange.refl` (the identity) shows that the hypothesis can
be met.

* `LacLvl.id`, `LacMul.one`, `LacChange.refl`, `LacChange.g_refl`;
* `lacLvl_s2F`, **`s2F_lac_props`**, `s2LacRefl`, **`s2F_lac_props_witness`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The identity change of coordinates -/

section Refl

variable {E F : ScBanach}

/-- The identity has `C^∞` level maps. -/
lemma LacLvl.id : LacLvl (E := E) (F := E) id where
  mem _ x := ⟨x, rfl⟩
  cd m := by
    have e : levelMap (E := E) (F := E) _root_.id m = _root_.id :=
      funext fun x => levelMap_eq_of_toBase_eq rfl
    rw [e]; exact contDiff_id

/-- The identity multiplier. -/
def LacMul.one (E F : ScBanach) : LacMul E F where
  NL m _ := ContinuousLinearMap.id ℝ (F m)
  NS m _ := ContinuousLinearMap.id ℝ (F (m + 1))
  cdL _ := contDiff_const
  cdS _ := contDiff_const
  compL _ _ _ := rfl
  compS _ _ _ := rfl

/-- **The identity change of coordinates.** -/
def LacChange.refl (E F : ScBanach) : LacChange E F where
  Φ := id
  Ψ := id
  lvlΦ := LacLvl.id
  lvlΨ := LacLvl.id
  W := univ
  W' := univ
  isOpen_W := isOpen_univ
  isOpen_W' := isOpen_univ
  zero_mem := mem_univ _
  Φ_zero := rfl
  mapsTo_Φ := mapsTo_univ _ _
  mapsTo_Ψ := mapsTo_univ _ _
  left _ _ := rfl
  right _ _ := rfl
  M := LacMul.one E F
  M' := LacMul.one E F
  inv _ _ := rfl
  inv' _ _ := rfl

lemma LacChange.g_refl (f : E 0 → F 0) : (LacChange.refl E F).g f = f := rfl

lemma LacChange.dom_refl (U : Set (E 0)) : (LacChange.refl E F).dom U = U := by
  ext x; simp [LacChange.dom, LacChange.refl]

end Refl

/-! ## 2. The section at `u = id` -/

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `s2F` has `C^∞` level maps. -/
lemma lacLvl_s2F : LacLvl (s2F jStd hA G δ h0 hmono) :=
  ⟨mapsTo_level_s2F jStd hA G δ h0 hmono, contDiff_levelMap_s2F jStd hA G δ h0 hmono⟩

/-- **The four propositions for `s2F` under any change of coordinates**: for a change of
coordinates `C` of the section space and the fibre at `u = id`, the changed map
`g = N(·) s2F(Φ ·)` satisfies Propositions 4.7, 4.23, 4.25 and 4.8 on `W ∩ Φ⁻¹(ball)`, an open
set containing `0`, and `Dg(x)` is sc-Fredholm of index `6` at every smooth point. -/
theorem s2F_lac_props (hδ : 0 < δ 0)
    (C : LacChange (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)) :
    ∃ hgs : IsScSmooth (C.dom (ball 0 (s2RegRad A))) (C.g (s2F jStd hA G δ h0 hmono)),
      IsOpen (C.dom (ball 0 (s2RegRad A))) ∧ (0 : (s2SecSc hA δ h0 hmono) 0) ∈
        C.dom (ball 0 (s2RegRad A)) ∧
      Prop_4_7 (C.dom (ball 0 (s2RegRad A))) (C.g (s2F jStd hA G δ h0 hmono)) ∧
      Prop_4_23 (C.dom (ball 0 (s2RegRad A))) (C.g (s2F jStd hA G δ h0 hmono)) ⊥ ⊤ hgs ∧
      Prop_4_25 (C.dom (ball 0 (s2RegRad A))) (C.g (s2F jStd hA G δ h0 hmono)) ⊥ ⊤ ∧
      Prop_4_8 (C.dom (ball 0 (s2RegRad A))) (C.g (s2F jStd hA G δ h0 hmono)) ∧
      ∀ (x : (s2SecSc hA δ h0 hmono) 1)
        (hx : x ∈ (s2SecSc hA δ h0 hmono).lvlSet (C.dom (ball 0 (s2RegRad A))) 1)
        (hs : x ∈ (s2SecSc hA δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 := by
  obtain ⟨hgs, hO, h0', h47, h423, h425, h48, hind⟩ := C.props (lacLvl_s2F hA G δ h0 hmono)
    isOpen_ball (mem_ball_self (s2RegRad_pos A)) (isScSmooth_s2F_reg hA G δ h0 hmono)
    (prop_4_7_s2F_reg hA G δ h0 hmono) (prop_4_23_s2F_reg hA G δ h0 hmono hδ)
  refine ⟨hgs, hO, h0', h47, h423, h425, h48, fun x hx hs => ⟨h423.1.1 x hx hs, ?_⟩⟩
  rw [hind x hx hs]
  exact (s2_derivOpAt_reg hA G δ h0 hmono hδ _ _).2

/-- The identity change of coordinates of the section space and the fibre, `δ_n = n + 1`. -/
abbrev s2LacRefl {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) :
    LacChange (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
      (s2FibSc jStd hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) :=
  LacChange.refl _ _

/-- **The hypotheses can be met**: an atlas with discs in the charts and glue data exist, and
with `δ_n = n + 1` and the identity change of coordinates the conclusions of `s2F_lac_props`
hold. -/
theorem s2F_lac_props_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      0 < s2RegRad A ∧
      ∃ hgs : IsScSmooth ((s2LacRefl hA).dom (ball 0 (s2RegRad A)))
          ((s2LacRefl hA).g (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)),
        Prop_4_7 ((s2LacRefl hA).dom (ball 0 (s2RegRad A)))
          ((s2LacRefl hA).g (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)) ∧
        Prop_4_23 ((s2LacRefl hA).dom (ball 0 (s2RegRad A)))
          ((s2LacRefl hA).g (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)) ⊥ ⊤ hgs ∧
        Prop_4_25 ((s2LacRefl hA).dom (ball 0 (s2RegRad A)))
          ((s2LacRefl hA).g (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)) ⊥ ⊤ ∧
        Prop_4_8 ((s2LacRefl hA).dom (ball 0 (s2RegRad A)))
          ((s2LacRefl hA).g (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)) := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  obtain ⟨hgs, -, -, h47, h423, h425, h48, -⟩ :=
    s2F_lac_props hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hδ (s2LacRefl hA)
  exact ⟨A, hA, G, s2RegRad_pos A, hgs, h47, h423, h425, h48⟩

end GWMemoir
