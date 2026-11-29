import GWMemoir.NcQSec
import GWMemoir.NcQSmall

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 for a target `Q = V`, an open subset of `E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), for `sphere3`, a target manifold `Q = V ⊊ E` open
(the charts of Mathlib), an almost complex structure `J_V` on `V`, the local addition
`ex(q, v) = q + v` of `GWMemoir.ncQ_localAddition` and a smooth centre `u : S² → V`.

The section of the memoir at `u` is
`f_u(η)(y) = Γ(ex_{u(y)} η(y), u(y))⁻¹ ∂̄_{J_V}(ex_u η)(y)` (`NcQProps`).

## The reduction

Let `J` be an almost complex structure on `E` with `J = J_V` on the points of `V` at distance
`< ρ` from `u(S²)`.  On the ball of the main result:

1. every represented `η` has `‖η(y)‖ < min(ρ, d)`, `d = min_y dist(u(y), Vᶜ) > 0`
   (`GWMemoir.ncLoc_memoir_props_small`);
2. so `ex_u η = ι ∘ u + η` (`ι : V → E`), `Γ` is that of `ex = +` on `E` (`ncQ_transport`), and
   `∂̄_{J_V}(ex_u η) = ∂̄_J(ι ∘ u + η)` (`ncQ_mfderiv`);
3. the section spaces and the fibres at `u` are those at `ι ∘ u` (`GWMemoir.NcQSec`).

## Main results

* **`ncQ_memoir_props`**: under the agreement of `J_V` with some `J` near `u(S²)`;
* **`ncQ_memoir_props_restrict`**: for the restriction to `V` of any `J` on `E`, any smooth `u`;
* **`ncQ_memoir_props_ball`**: for any `J_V` and any smooth `u` with values in a ball
  `‖q − c‖ ≤ R/2` whose closed double `‖q − c‖ ≤ 2R` lies in `V` (here `J` is `J_V` composed with
  a compression of `E` into that closed ball, as in `GWMemoir.NcAnyLocCons`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : TopologicalSpace.Opens E}

/-- Maps between sc-subspaces pass to equal sc-subspaces, with the same values. -/
lemma ncQ_map_transport {B C : ScBanach} {S S' : Submodule ℝ (B 0)} {T T' : Submodule ℝ (C 0)}
    (hS : S = S') (hT : T = T') (h : B.IsScSubspace S) (h' : B.IsScSubspace S')
    (k : C.IsScSubspace T) (k' : C.IsScSubspace T') (f : (B.ofSubspace h) 0 → (C.ofSubspace k) 0) :
    ∃ (f' : (B.ofSubspace h') 0 → (C.ofSubspace k') 0)
      (g : (B.ofSubspace h') 0 → (B.ofSubspace h) 0),
      B.ofSubspace h = B.ofSubspace h' ∧ C.ofSubspace k = C.ofSubspace k' ∧ HEq f f' ∧
      (∀ x, ((g x).1 : B 0) = x.1 ∧ ‖g x‖ = ‖x‖) ∧ ∀ x, ((f' x).1 : C 0) = (f (g x)).1 := by
  subst hS; subst hT
  exact ⟨f, id, rfl, rfl, HEq.rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

variable (V) in
/-- **The conclusion in memoir form** for `Q = V`, `J_V`, `ex = +` and the centre `u`: the fibre at
`u` is an sc-space, and there are `r > 0` and a map `f` from the ball of radius `r` of
`H^{3,δ₀}_c(S², u*TV)` to the fibre such that

* `f` represents `f_u(η) = Γ(ex_u η, u)⁻¹ ∂̄_{J_V}(ex_u η)` on the ball;
* Propositions 4.7, 4.25, 4.23 (`A = 0`, `H` the section space) and 4.8 hold on the ball;
* at every smooth point of the ball the linearization is sc-Fredholm of index `dim E` and
  regularizing. -/
def NcQProps (hV : ((V : Set E)ᶜ).Nonempty) (JV : AlmostComplexStructure E V)
    (u : sphere3.S → V) (A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : Prop :=
  ∃ (hd : FormsDense JV (ncQ_atlas u A) δ h0 hmono) (r : ℝ) (_ : 0 < r)
    (f : (ncQ_secSc u A δ h0 hmono) 0 → (fibreSc JV (ncQ_atlas u A) δ h0 hmono hd) 0)
    (hf : IsScSmooth (Metric.ball 0 r) f),
    (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncQ_secSc u A δ h0 hmono) 0),
      x ∈ Metric.ball 0 r → IsRep (A := ncQ_atlas u A) η x.1 →
      IsFormRep (A := ncQ_atlas u A)
        (fun y => Ring.inverse ((ncQ_localAddition V hV).transport JV (u y) (η y)) ∘L
          sphere3.dbar JV (fun y => (ncQ_localAddition V hV).ex ⟨u y, η y⟩) y)
        ((f x).1 : (fibreBlocks A δ h0 hmono) 0)) ∧
    Prop_4_7 (Metric.ball 0 r) f ∧ Prop_4_25 (Metric.ball 0 r) f ⊥ ⊤ ∧
    Prop_4_23 (Metric.ball 0 r) f ⊥ ⊤ hf ∧ Prop_4_8 (Metric.ball 0 r) f ∧
    ∀ (x : (ncQ_secSc u A δ h0 hmono) 1)
      (hx : x ∈ (ncQ_secSc u A δ h0 hmono).lvlSet (Metric.ball 0 r) 1)
      (hs : x ∈ (ncQ_secSc u A δ h0 hmono).smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = Module.finrank ℝ E ∧
      (derivOpAt hf hx hs).IsRegularizing

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : sphere3.S → V} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hus in
/-- `u(S²)` keeps a positive distance from `Vᶜ`. -/
lemma ncQ_exists_dist (hV : ((V : Set E)ᶜ).Nonempty) :
    ∃ d > 0, ∀ y, d ≤ ncQ_rho V (u y) := by
  have hc : Continuous fun y => ncQ_rho V (u y) :=
    continuous_ncQ_rho.comp (continuous_subtype_val.comp hus.continuous)
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ (X := sphere3.S)).exists_isMinOn
    ⟨show sphere3.S from pt 0, mem_univ _⟩ hc.continuousOn
  exact ⟨_, ncQ_rho_pos hV (u y₀), fun y => hy₀ (mem_univ y)⟩

/-- **`f_u` on `V` is `f_{ι ∘ u}` on `E`** for sections with small values, if `J_V = J` near
`u(S²)`. -/
lemma ncQ_section_eq (hV : ((V : Set E)ᶜ).Nonempty) (JV : AlmostComplexStructure E V)
    (J : AlmostComplexStructure E E) {ρ : ℝ}
    (hJ : ∀ q : V, (∃ y, ‖(q : E) - u y‖ < ρ) → JV.J q = J.J q) {η : Section E sphere3}
    (hsm : ∀ y, ‖η y‖ < ρ) (hd : ∀ y, ‖η y‖ < ncQ_rho V (u y)) :
    (fun y => Ring.inverse ((ncQ_localAddition V hV).transport JV (u y) (η y)) ∘L
        sphere3.dbar JV (fun y => (ncQ_localAddition V hV).ex ⟨u y, η y⟩) y) =
      (fun y => Ring.inverse ((modelLocalAddition E).transport J ((u y : V) : E) (η y)) ∘L
        sphere3.dbar J ((Subtype.val ∘ u) + η) y) := by
  have hρ : ∀ y, 0 < ρ := fun y => (norm_nonneg _).trans_lt (hsm y)
  have hex : ∀ y, (((ncQ_localAddition V hV).ex ⟨u y, η y⟩ : V) : E) = u y + η y :=
    fun y => ncQ_ex_val (ncQ_add_mem (hd y))
  have hw : (Subtype.val ∘ fun y => (ncQ_localAddition V hV).ex ⟨u y, η y⟩) =
      (Subtype.val ∘ u) + η := funext hex
  have h1 : ∀ y, JV.J (u y) = J.J (u y) := fun y =>
    hJ (u y) ⟨y, by rw [sub_self, norm_zero]; exact hρ y⟩
  have h2 : ∀ y, JV.J ((ncQ_localAddition V hV).ex ⟨u y, η y⟩) = J.J (u y + η y) := fun y => by
    rw [hJ _ ⟨y, by rw [hex, add_sub_cancel_left]; exact hsm y⟩, hex]
  funext y
  rw [ncQ_transport hV JV (hd y), modelLocalAddition_transport]
  change Ring.inverse (complexPart (JV.J (u y)) (JV.J ((ncQ_localAddition V hV).ex ⟨u y, η y⟩))
    (ContinuousLinearMap.id ℝ E)) ∘L _ = _
  rw [h1, h2]
  congr 1
  unfold NodalSurface.dbar NodalSurface.Tu
  rw [ncQ_mfderiv, hw, h2]
  rfl

/-- The Fredholm properties on balls pass along equalities of the sc-spaces. -/
lemma ncQ_transport_fredholm {X X' Y Y' : ScBanach} (hX : X = X') (hY : Y = Y')
    {f : X 0 → Y 0} {f' : X' 0 → Y' 0} (h : HEq f f') (r : ℝ)
    (hf : IsScSmooth (Metric.ball 0 r) f) (hf' : IsScSmooth (Metric.ball 0 r) f') (n : ℤ)
    (H : ∀ (x : X 1) (hx : x ∈ X.lvlSet (Metric.ball 0 r) 1) (hs : x ∈ X.smoothLvl 1),
      IsScFredholm (derivOpAt hf hx hs) ∧ scIndex (derivOpAt hf hx hs) = n ∧
      (derivOpAt hf hx hs).IsRegularizing) :
    ∀ (x : X' 1) (hx : x ∈ X'.lvlSet (Metric.ball 0 r) 1) (hs : x ∈ X'.smoothLvl 1),
      IsScFredholm (derivOpAt hf' hx hs) ∧ scIndex (derivOpAt hf' hx hs) = n ∧
      (derivOpAt hf' hx hs).IsRegularizing := by
  subst hX; subst hY
  obtain rfl := eq_of_heq h
  exact H

include G hus in
/-- **Memoir Propositions 4.7, 4.25, 4.23 and 4.8 for `Q = V` open in `E`**, `ex = +`, at a smooth
centre `u : S² → V`, for an almost complex structure `J_V` on `V` which agrees, at the points of
`V` at distance `< ρ` from `u(S²)`, with an almost complex structure `J` on `E`. -/
theorem ncQ_memoir_props (hV : ((V : Set E)ᶜ).Nonempty) (JV : AlmostComplexStructure E V)
    (J : AlmostComplexStructure E E) {ρ : ℝ} (hρ : 0 < ρ)
    (hJ : ∀ q : V, (∃ y, ‖(q : E) - u y‖ < ρ) → JV.J q = J.J q) (hδ : 0 < δ 0) :
    NcQProps V hV JV u A δ h0 hmono := by
  obtain ⟨d, hd0, hdρ⟩ := ncQ_exists_dist hus hV
  have hus' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (Subtype.val ∘ u) := contMDiff_subtype_val.comp hus
  obtain ⟨hdE, r, hr, f, hf, hsmall, hrep, h47, h425, h423, h48, hfr⟩ :=
    ncLoc_memoir_props_small G δ h0 hmono hus' J hδ (lt_min hρ hd0)
  have hJu : ∀ y, JV.J (u y) = J.J (u y) := fun y =>
    hJ (u y) ⟨y, by rw [sub_self, norm_zero]; exact hρ⟩
  obtain ⟨f', g, hSeq, hFeq, hheq, hg, hval⟩ := ncQ_map_transport
    ((ncJ_sectionSpace_eq (Subtype.val ∘ u) A δ h0 hmono).trans
      (ncQ_sectionSpace_eq u A δ h0 hmono).symm)
    (ncQ_fibreSpace_eq A δ h0 hmono hJu).symm
    (ncJ_sectionsDense (Subtype.val ∘ u) A δ h0 hmono) (ncQ_sectionsDense u A δ h0 hmono)
    hdE (ncQ_formsDense A δ h0 hmono hJu hdE) f
  have T := ncLoc_transport hSeq hFeq hheq r
  have hf' : IsScSmooth (Metric.ball 0 r) f' := T.2.2.2.1 hf
  refine ⟨ncQ_formsDense A δ h0 hmono hJu hdE, r, hr, f', hf', ?_, T.1 h47, T.2.1 h425,
    T.2.2.2.2 hf hf' h423, T.2.2.1 h48,
    ncQ_transport_fredholm hSeq hFeq hheq r hf hf' _ hfr⟩
  intro η hc x hx hrV
  have hx0 : g x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, (hg x).2]
    rwa [Metric.mem_ball, dist_zero_right] at hx
  have hr0 : IsRep (A := ncJ_atlas (Subtype.val ∘ u) A) η (g x).1 := by
    rw [(hg x).1]; exact (ncQ_isRep_iff' u A δ h0 hmono η _).1 hrV
  have hc0 := (ncQ_isContSection_iff' u η).1 hc
  have hs := hsmall η hc0 (g x) hx0 hr0
  refine (ncQ_isFormRep_iff' u A δ h0 hmono _ _).2 ?_
  rw [hval x, ncQ_section_eq hV JV J hJ
    (fun y => (hs y).trans_le (min_le_left _ _))
    (fun y => (hs y).trans_le ((min_le_right _ _).trans (hdρ y)))]
  exact hrep η hc0 (g x) hx0 hr0

include G hus in
/-- **Memoir Propositions 4.7, 4.25, 4.23 and 4.8 for `Q = V` open in `E`**, `ex = +`, at any
smooth centre `u : S² → V`, for the restriction to `V` of any almost complex structure on `E`. -/
theorem ncQ_memoir_props_restrict (hV : ((V : Set E)ᶜ).Nonempty)
    (J : AlmostComplexStructure E E) (hδ : 0 < δ 0) :
    NcQProps V hV (ncQ_restrict J) u A δ h0 hmono :=
  ncQ_memoir_props G δ h0 hmono hus hV (ncQ_restrict J) J one_pos (fun _ _ => rfl) hδ

/-- The point `c + r(w − c)` of the closed ball of radius `2R` at `c`, `r` the compression of
`GWMemoir.NcLocCons`. -/
def ncQ_comp {c : E} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c (2 * R) ⊆ V) (w : E) :
    V :=
  ⟨c + NcLocCons.rc hR (w - c), hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact NcLocCons.norm_rc_le hR _)⟩

lemma contMDiff_ncQ_comp {c : E} {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall c (2 * R) ⊆ V) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ncQ_comp hR hball) := fun w => by
  rw [ncQ_contMDiffAt_iff]
  exact (contMDiff_iff_contDiff.2
    (contDiff_const.add ((NcLocCons.contDiff_rc hR).comp (contDiff_id.sub contDiff_const)))) w

/-- **An almost complex structure on `E` equal to `J_V` on the closed ball of radius `R`**:
`J_V(c + r(w − c))`. -/
def ncQ_extend (JV : AlmostComplexStructure E V) {c : E} {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall c (2 * R) ⊆ V) : AlmostComplexStructure E E :=
  NcLocCons.acsOfFun (fun w => JV.J (ncQ_comp hR hball w)) (fun _ => JV.sq _)
    (contMDiff_iff_contDiff.1 ((ncQ_contMDiff_J JV).comp (contMDiff_ncQ_comp hR hball)))

lemma ncQ_extend_J (JV : AlmostComplexStructure E V) {c : E} {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall c (2 * R) ⊆ V) {q : V} (hq : ‖(q : E) - c‖ ≤ R) :
    (ncQ_extend JV hR hball).J q = JV.J q := by
  change JV.J (ncQ_comp hR hball q) = JV.J q
  congr 1
  apply Subtype.ext
  change c + NcLocCons.rc hR ((q : E) - c) = q
  rw [NcLocCons.rc_eq hR hq, add_sub_cancel]

include G hus in
/-- **Memoir Propositions 4.7, 4.25, 4.23 and 4.8 for `Q = V` open in `E`**, `ex = +`, for any
almost complex structure `J_V` on `V` and any smooth centre `u` with values in the ball
`‖q − c‖ ≤ R/2`, if the closed ball `‖q − c‖ ≤ 2R` lies in `V`. -/
theorem ncQ_memoir_props_ball (hV : ((V : Set E)ᶜ).Nonempty) (JV : AlmostComplexStructure E V)
    {c : E} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c (2 * R) ⊆ V)
    (hu : ∀ y, ‖(u y : E) - c‖ ≤ R / 2) (hδ : 0 < δ 0) :
    NcQProps V hV JV u A δ h0 hmono :=
  ncQ_memoir_props G δ h0 hmono hus hV JV (ncQ_extend JV hR hball) (half_pos hR)
    (fun q ⟨y, hy⟩ => (ncQ_extend_J JV hR hball (by
      linarith [norm_sub_le_norm_sub_add_norm_sub (q : E) (u y : E) c, hu y])).symm) hδ

end GWMemoir
