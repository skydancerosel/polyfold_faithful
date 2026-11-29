import GWMemoir.NcAnyLocLin
import GWMemoir.NcAnyLocRegProps
import GWMemoir.NcJProps

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 near the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, with
`A = 0` and `H` the whole section space), for the section

  `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)`

on `sphere3`, `Q = E`, `ex = +`, at a smooth centre `u`, on the open ball `U = {‖η‖ < r}` of
`H^{3,δ₀}_c(S², u*TQ)`, for the data `GWMemoir.NcLocData` (`Γ` inverted only near the
diagonal).  On `U` every section has `‖η(y)‖ < ε` (`GWMemoir.norm_lt_of_mem_ball`), and the
block map `uF` represents the memoir's section (`uF_rep_ball`).

## Main results

* `ncLoc_levelDeriv_eq`, `ncLoc_derivOpAt`, `ncLoc_prop_4_25`, `ncLoc_prop_4_8`: for a map with
  smooth level maps, the derivatives on an open `U` are those on the whole space, Proposition 4.25
  passes to `U`, and Propositions 4.23 and 4.25 on `U` give Proposition 4.8 on `U`;
* **`uF_rep_ball`**: on `U`, `uF` represents `Γ(u + η, u)⁻¹ ∂̄_J(u + η)`;
* **`prop_4_23_uF`**, **`prop_4_25_uF_ball`**, **`prop_4_8_uF`** (and `prop_4_7_uF` in
  `GWMemoir.NcAnyLocRegProps`): the propositions for `uF` on `U`;
* `uFu`: the same map with the domain built with the atlas at `u`; **`prop_4_7_uFu`**,
  **`prop_4_23_uFu`**, **`prop_4_25_uFu`**, **`prop_4_8_uFu`**, **`derivOpAt_uFu_isScFredholm`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Maps with smooth level maps on an open set -/

section Open

variable {E F : ScBanach} {f : E 0 → F 0}
  (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) {U : Set (E 0)} (hU : IsOpen U)

include hmem hcd hU in
theorem ncLoc_isScSmooth : IsScSmooth U f :=
  (ncMap_isScSmooth_of hmem hcd).of_subset (relOpen_of_isOpen hU).isScDomain (subset_univ _)

include hmem hcd hU in
/-- On an open `U` the level derivatives are those on the whole space. -/
theorem ncLoc_levelDeriv_eq (m : ℕ) {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) :
    levelDeriv (scDeriv U f) m x = levelDeriv (scDeriv univ f) m x := by
  rw [ncMap_levelDeriv_of hmem hcd]
  exact (ncLoc_isScSmooth hmem hcd hU).isSc1.isSc1With_scDeriv.levelDeriv_eq
    (relOpen_of_isOpen hU).isScDomain hx
    (((hcd m).differentiable (by simp)) _).hasFDerivAt.hasFDerivWithinAt

include hmem hcd hU in
/-- On an open `U` the linearizations are those on the whole space. -/
theorem ncLoc_derivOpAt (hf : IsScSmooth U f) (hf' : IsScSmooth univ f) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (hx' : x ∈ E.lvlSet univ 1) (hs : x ∈ E.smoothLvl 1) :
    derivOpAt hf hx hs = derivOpAt hf' hx' hs := by
  refine ScOperator.ext_base ?_
  rw [derivOpAt_zero, derivOpAt_zero]
  have h := ncLoc_levelDeriv_eq hmem hcd hU 0 (x := x) hx
  simpa only [levelDeriv_zero] using h

include hmem hcd hU in
/-- **Proposition 4.25 passes to an open `U`.** -/
theorem ncLoc_prop_4_25 (h : Prop_4_25 univ f ⊥ ⊤) : Prop_4_25 U f ⊥ ⊤ := by
  intro m lam hlam
  obtain ⟨r, hr, H⟩ := h m lam hlam
  refine ⟨r, hr, fun a ha har haU η hη hηr haηU k hk => ?_⟩
  rw [ncLoc_levelDeriv_eq hmem hcd hU m haU, ncLoc_levelDeriv_eq hmem hcd hU m haηU]
  exact H a ha har (mem_univ _) η hη hηr (mem_univ _) k hk

include hcd in
/-- Bullet (2) of Proposition 4.23 on any `U`. -/
theorem ncLoc_prop_4_23_2 : ∀ m : ℕ, ∃ r > 0, ∀ a : E m, E.toBase m a ∈ (⊥ : Submodule ℝ (E 0)) →
    ‖E.toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : E.levelSub ⊤ m => levelMap f m (a + η))
      {η | a + (η : E m) ∈ E.lvlSet U m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  exact (((hcd m).comp (contDiff_const.add
    (E.levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn

end Open

section Filled

variable {E F : ScBanach} {g : E 0 → F 0} {U : Set (E 0)}

/-- **Propositions 4.23 and 4.25 on an open `U ∋ 0` give Proposition 4.8 on `U`** (`A = 0`,
`H = E₀`), by the proof of p. 121 (memoir Proposition 4.26 with `B = ker Dg(0)`). -/
theorem ncLoc_prop_4_8 (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) (hg : IsScSmooth U g)
    (h423 : Prop_4_23 U g ⊥ ⊤ hg) (h425 : Prop_4_25 U g ⊥ ⊤) : Prop_4_8 U g := by
  have hx : (0 : E 1) ∈ E.lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hs : (0 : E 1) ∈ E.smoothLvl 1 := by
    change E.toBase 1 0 ∈ E.smooth
    rw [map_zero]; exact E.smooth.zero_mem
  obtain ⟨s⟩ := h423.1.1 0 hx hs
  have := s.finite_K
  have hker : LinearMap.ker (scDeriv U g 0 : E 0 →ₗ[ℝ] F 0) ≤ s.K := by
    rw [s.ker_eq, derivOpAt_zero]
  exact ⟨hg, memoir_proposition_4_26 hU h0 hg h423.1.1 h423.1.2 s.splitE hker
    (compactnessCondition371_of_prop_4_23 hg E.isScSplitting_bot_top s.splitE bot_le le_top h423)
    (derivCondition371_of_prop_4_25 hU h0 E.isScSplitting_bot_top s.splitE le_top h425)⟩

end Filled

section Transport

/-- **The four propositions on balls are invariant under equalities of the sc-spaces.** -/
theorem ncLoc_transport {E E' F F' : ScBanach} (hE : E = E') (hF : F = F') {f : E 0 → F 0}
    {f' : E' 0 → F' 0} (h : HEq f f') (r : ℝ) :
    (Prop_4_7 (Metric.ball 0 r) f → Prop_4_7 (Metric.ball 0 r) f') ∧
      (Prop_4_25 (Metric.ball 0 r) f ⊥ ⊤ → Prop_4_25 (Metric.ball 0 r) f' ⊥ ⊤) ∧
      (Prop_4_8 (Metric.ball 0 r) f → Prop_4_8 (Metric.ball 0 r) f') ∧
      (IsScSmooth (Metric.ball 0 r) f → IsScSmooth (Metric.ball 0 r) f') ∧
      ∀ (hf : IsScSmooth (Metric.ball 0 r) f) (hf' : IsScSmooth (Metric.ball 0 r) f'),
        Prop_4_23 (Metric.ball 0 r) f ⊥ ⊤ hf → Prop_4_23 (Metric.ball 0 r) f' ⊥ ⊤ hf' := by
  subst hE; subst hF
  obtain rfl := eq_of_heq h
  exact ⟨id, id, id, id, fun _ _ h => h⟩

/-- The Fredholm properties on balls pass along equalities of the sc-spaces. -/
theorem ncLoc_transport_fredholm {E E' F F' : ScBanach} (hE : E = E') (hF : F = F')
    {f : E 0 → F 0} {f' : E' 0 → F' 0} (h : HEq f f') (r : ℝ)
    (hf : IsScSmooth (Metric.ball 0 r) f) (hf' : IsScSmooth (Metric.ball 0 r) f') (n : ℤ)
    (H : ∀ (x : E 1) (hx : x ∈ E.lvlSet (Metric.ball 0 r) 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = n ∧
      (∀ m, (derivOpAt hf hx hs m).IsFredholm ∧ fredholmIndex (derivOpAt hf hx hs m) = n) ∧
      (derivOpAt hf hx hs).IsRegularizing) :
    ∀ (x : E' 1) (hx : x ∈ E'.lvlSet (Metric.ball 0 r) 1) (hs : x ∈ E'.smoothLvl 1),
      IsScFredholm (derivOpAt hf' hx hs) ∧ scIndex (derivOpAt hf' hx hs) = n ∧
      (∀ m, (derivOpAt hf' hx hs m).IsFredholm ∧ fredholmIndex (derivOpAt hf' hx hs m) = n) ∧
      (derivOpAt hf' hx hs).IsRegularizing := by
  subst hE; subst hF
  obtain rfl := eq_of_heq h
  exact H

end Transport

namespace NcLocData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcLocData E)

/-! ## 2. The propositions for `uF` on the ball -/

section Props

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **On the ball `uF` represents the memoir's section** `Γ(u + η, u)⁻¹ ∂̄_J(u + η)`. -/
theorem uF_rep_ball {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) (x : (secSc A δ h0 hmono) 0)
    (hx : x ∈ Metric.ball 0 D.rad) (hr : IsRep η x.1) :
    IsFormRep (fun y => Ring.inverse ((modelLocalAddition E).transport D.acs (u y) (η y)) ∘L
      sphere3.dbar D.acs (u + η) y) (D.uF G δ h0 hmono hus x).1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have e : D.Fu u η = fun y => Ring.inverse ((modelLocalAddition E).transport D.acs (u y)
      (η y)) ∘L sphere3.dbar D.acs (u + η) y :=
    funext fun y => D.Fu_eq_inverse u η y (norm_lt_of_mem_ball hx hc hr y)
  rw [← e]
  exact D.uF_rep G δ h0 hmono hus hc x hr

theorem isScSmooth_uF_ball : IsScSmooth (Metric.ball 0 D.rad) (D.uF G δ h0 hmono hus) :=
  (D.prop_4_7_uF G δ h0 hmono hus).1

lemma small_of_ball {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet (Metric.ball 0 D.rad) 1) :
    ∀ (η : Section E sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η),
      (secSc A δ h0 hmono).toBase 1 x = ncJ_pt δ h0 hmono hη → ∀ y, ‖η y‖ < D.eps := by
  intro η hη he y
  have hx' : ncJ_pt (A := A) δ h0 hmono hη ∈ Metric.ball 0 (D.eps / (ncLocK E + 1)) := by
    rw [← he]; exact hx
  exact smooth_mem_ball η hη hx' y

/-- **At every smooth point of the ball the linearization of `f_u` is sc-Fredholm of index
`dim E`**, every level is Fredholm of index `dim E`, and it is regularizing. -/
theorem derivOpAt_uF_ball (hδ : 0 < δ 0) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet (Metric.ball 0 D.rad) 1)
    (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (D.isScSmooth_uF_ball G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (D.isScSmooth_uF_ball G δ h0 hmono hus) hx hs) = Module.finrank ℝ E ∧
      (∀ m, (derivOpAt (D.isScSmooth_uF_ball G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (D.isScSmooth_uF_ball G δ h0 hmono hus) hx hs m) =
          Module.finrank ℝ E) ∧
      (derivOpAt (D.isScSmooth_uF_ball G δ h0 hmono hus) hx hs).IsRegularizing := by
  rw [ncLoc_derivOpAt (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) Metric.isOpen_ball _
    (D.isScSmooth_uF G δ h0 hmono hus) hx (mem_univ _) hs]
  exact D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ (mem_univ _) hs
    (D.small_of_ball δ h0 hmono hx)

/-- **Memoir Proposition 4.23, p. 118, on the ball**, as printed (`A = 0`, `H` the section
space). -/
theorem prop_4_23_uF (hδ : 0 < δ 0) :
    Prop_4_23 (Metric.ball 0 D.rad) (D.uF G δ h0 hmono hus) ⊥ ⊤
      (D.isScSmooth_uF_ball G δ h0 hmono hus) := by
  refine ⟨⟨fun x hx hs => (D.derivOpAt_uF_ball G δ h0 hmono hus hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (D.contDiff_levelMap_uF G δ h0 hmono hus), ?_⟩
  · rw [(D.derivOpAt_uF_ball G δ h0 hmono hus hδ hx hs).2.1,
      (D.derivOpAt_uF_ball G δ h0 hmono hus hδ hx' hs').2.1]
  · intro K hK hKH hKs m p p₀ h y z hp hp0 hpt hH hhb hD hy hz
    refine D.prop_4_23_3_uF G δ h0 hmono hus hδ (Metric.ball 0 D.rad)
      (fun η hη hm y => smooth_mem_ball η hη hm y) K hK hKH hKs m p p₀ h y z
      (fun j => ⟨(hp j).1, mem_univ _⟩) hp0 hpt hH hhb (fun j => ?_) hy hz
    rw [← ncLoc_levelDeriv_eq (D.mapsTo_level_uF G δ h0 hmono hus)
      (D.contDiff_levelMap_uF G δ h0 hmono hus) Metric.isOpen_ball m (hp j).2]
    exact hD j

/-- **Memoir Proposition 4.25, p. 121, on the ball** (`A = 0`, `H` the section space). -/
theorem prop_4_25_uF_ball : Prop_4_25 (Metric.ball 0 D.rad) (D.uF G δ h0 hmono hus) ⊥ ⊤ :=
  ncLoc_prop_4_25 (D.mapsTo_level_uF G δ h0 hmono hus) (D.contDiff_levelMap_uF G δ h0 hmono hus)
    Metric.isOpen_ball (D.prop_4_25_uF G δ h0 hmono hus)

/-- **Memoir Proposition 4.8, p. 104, on the ball**: `f_u` is sc-smooth and, with the constant
`s = f_u(0)`, the germ `f_u − s` is conjugated near `0` to a basic germ. -/
theorem prop_4_8_uF (hδ : 0 < δ 0) : Prop_4_8 (Metric.ball 0 D.rad) (D.uF G δ h0 hmono hus) :=
  ncLoc_prop_4_8 Metric.isOpen_ball (Metric.mem_ball_self D.rad_pos)
    (D.isScSmooth_uF_ball G δ h0 hmono hus) (D.prop_4_23_uF G δ h0 hmono hus hδ)
    (D.prop_4_25_uF_ball G δ h0 hmono hus)

end Props

/-! ## 3. The domain built with the atlas at `u` -/

section Centre

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The block representative of `f_u` on the sc-spaces at the centre `u`**. -/
def uFu (x : (ncJ_secSc u A δ h0 hmono) 0) : (D.fibScU hus A δ h0 hmono) 0 :=
  ⟨D.uFL G δ h0 hmono hus 0 (show (blocks A δ h0 hmono) 0 from x.1),
    D.uFL_mem G δ h0 hmono hus (NcJData.ncJ_mem_secSc δ h0 hmono x)⟩

/-- `uFu` is `uF` under the identification of the sc-spaces at `u` with those at `0`. -/
theorem uFu_heq : HEq (D.uFu G δ h0 hmono hus) (D.uF G δ h0 hmono hus) :=
  ncMap_heq_ofSubspace (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono)
    (ncJ_sectionSpace_eq u A δ h0 hmono) rfl _ _ _ _ _ _ fun _ _ _ => rfl

/-- **`uFu` represents `f_u`** in the representatives at `u`, and on the ball it is the memoir's
`Γ(u + η, u)⁻¹ ∂̄_J(u + η)`. -/
theorem uFu_rep_ball {η : Section E sphere3} (hc : IsContSection u η)
    (x : (ncJ_secSc u A δ h0 hmono) 0) (hx : x ∈ Metric.ball 0 D.rad)
    (hr : IsRep (A := ncJ_atlas u A) η x.1) :
    IsFormRep (A := ncJ_atlas u A)
      (fun y => Ring.inverse ((modelLocalAddition E).transport D.acs (u y) (η y)) ∘L
        sphere3.dbar D.acs (u + η) y) (D.uFu G δ h0 hmono hus x).1 :=
  (ncJ_isFormRep_iff u A δ h0 hmono _ _).2 (D.uF_rep_ball G δ h0 hmono hus
    ((ncJ_isContSection_iff u η).1 hc) ⟨x.1, NcJData.ncJ_mem_secSc δ h0 hmono x⟩ hx
    ((ncJ_isRep_iff u A δ h0 hmono η _).1 hr))

/-- **Memoir Proposition 4.7, p. 102, on the ball, at the centre `u`.** -/
theorem prop_4_7_uFu : Prop_4_7 (Metric.ball 0 D.rad) (D.uFu G δ h0 hmono hus) :=
  (ncLoc_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl (D.uFu_heq G δ h0 hmono hus).symm
    D.rad).1 (D.prop_4_7_uF G δ h0 hmono hus)

theorem isScSmooth_uFu_ball : IsScSmooth (Metric.ball 0 D.rad) (D.uFu G δ h0 hmono hus) :=
  (D.prop_4_7_uFu G δ h0 hmono hus).1

/-- **Memoir Proposition 4.25, p. 121, on the ball, at the centre `u`.** -/
theorem prop_4_25_uFu : Prop_4_25 (Metric.ball 0 D.rad) (D.uFu G δ h0 hmono hus) ⊥ ⊤ :=
  (ncLoc_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl (D.uFu_heq G δ h0 hmono hus).symm
    D.rad).2.1 (D.prop_4_25_uF_ball G δ h0 hmono hus)

/-- **Memoir Proposition 4.23, p. 118, on the ball, at the centre `u`.** -/
theorem prop_4_23_uFu (hδ : 0 < δ 0) :
    Prop_4_23 (Metric.ball 0 D.rad) (D.uFu G δ h0 hmono hus) ⊥ ⊤
      (D.isScSmooth_uFu_ball G δ h0 hmono hus) :=
  (ncLoc_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl (D.uFu_heq G δ h0 hmono hus).symm
    D.rad).2.2.2.2 _ _ (D.prop_4_23_uF G δ h0 hmono hus hδ)

/-- **Memoir Proposition 4.8, p. 104, on the ball, at the centre `u`.** -/
theorem prop_4_8_uFu (hδ : 0 < δ 0) : Prop_4_8 (Metric.ball 0 D.rad) (D.uFu G δ h0 hmono hus) :=
  (ncLoc_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl (D.uFu_heq G δ h0 hmono hus).symm
    D.rad).2.2.1 (D.prop_4_8_uF G δ h0 hmono hus hδ)

/-- **At every smooth point of the ball the linearization of `f_u` is sc-Fredholm of index
`dim E`** (on the sc-spaces at `u`). -/
theorem derivOpAt_uFu_isScFredholm (hδ : 0 < δ 0) {x : (ncJ_secSc u A δ h0 hmono) 1}
    (hx : x ∈ (ncJ_secSc u A δ h0 hmono).lvlSet (Metric.ball 0 D.rad) 1)
    (hs : x ∈ (ncJ_secSc u A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (D.isScSmooth_uFu_ball G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (D.isScSmooth_uFu_ball G δ h0 hmono hus) hx hs) = Module.finrank ℝ E ∧
      (∀ m, (derivOpAt (D.isScSmooth_uFu_ball G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (D.isScSmooth_uFu_ball G δ h0 hmono hus) hx hs m) =
          Module.finrank ℝ E) ∧
      (derivOpAt (D.isScSmooth_uFu_ball G δ h0 hmono hus) hx hs).IsRegularizing :=
  ncLoc_transport_fredholm (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm D.rad (D.isScSmooth_uF_ball G δ h0 hmono hus)
    (D.isScSmooth_uFu_ball G δ h0 hmono hus) (Module.finrank ℝ E)
    (fun _ hx hs => D.derivOpAt_uF_ball G δ h0 hmono hus hδ hx hs) x hx hs

end Centre

end NcLocData

end GWMemoir
