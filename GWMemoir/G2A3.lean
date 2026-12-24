import GWMemoir.P1BunN3Pt
import GWMemoir.GwIsoFormBun

/-!
# The hypotheses `P1BgPoint` over a whole splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 ((4.4)–(4.6), (4.18),
Propositions 4.7, 4.23, 4.25, pp. 101–121), read through the 2021 book, Definition 3.1.4
(fillings).

Let `S = (π, X, V_S)` be a splicing with parameters in a finite-dimensional space `V` and
`V_S ⊂ V` open, `O = K^S` its whole core, `Φ` a family of sc-projections `P_a` of a space of forms
with `‖a‖ < Φ.r` on `V_S`.  The statements are those of `GWMemoir.P1BunN3Pt`, with the retraction
`(a, η) ↦ (a, π_a η)` on `V_S × X` and no bound on `‖η‖`.

* `g2aBase : P1BgBase S.core Φ`.
* `g2aB_derivs`, `g2aB_Dr_eq_zero_iff`: the linearizations at a smooth point `e` of the core.
* **`g2aB_kerEquiv_of_filler`**: the field `kerEquiv` of `P1BgPoint` from `P1B3Filler`.
* **`g2aB_point`**: `P1BgPoint` at a smooth point of the core, from the global condition (2) of a
  filling, `P1B3Filler` and `P1B3Coord`.
* `g2aFib Φ`: the `P1FibFam ℂ` of a `GwIsoFormFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

/-- The family of projections of a `GwIsoFormFam`, without the action. -/
def g2aFib (Φ : GwIsoFormFam) : P1FibFam ℂ where
  X := Φ.X
  r := Φ.r
  r_pos := Φ.r_pos
  P := Φ.P
  smooth := Φ.smooth
  idem := Φ.idem
  zero := Φ.zero

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 1. The base retraction -/

/-- **The base retraction onto the whole core**: `(a, η) ↦ (a, π_a η)` on `V_S × X`. -/
def g2aBase {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ) {Φ : P1FibFam V}
    (hVo : IsOpen (S.V : Set V)) (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r) :
    P1BgBase (V := V) (W := X) S.core Φ where
  r := S.retraction
  retract_eq := S.retraction_retract
  isOpen := hVo.prod isOpen_univ
  fst _ _ := rfl
  rad _ hu := hSr _ hu.1

/-! ## 2. The linearizations at a smooth point of the core -/

section Deriv

variable {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ}
  {Φ : P1FibFam V} (hVo : IsOpen (S.V : Set V)) (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  {e : (parDom V X) 0} (heO : e ∈ S.core) (he : e ∈ (parDom V X).smooth)

set_option hygiene false in
local notation "DD" => g2aBase S hVo hSr
set_option hygiene false in
local notation "UE" => (fun v : (parDom V X) 0 => v + e) ⁻¹' (g2aBase S hVo hSr).r.U

include heO he

/-- **The linearizations at `e`**: `Dr_e(0)(0, w) = (0, π_{e₁} w)`, `Dr_e(0)` keeps the first
coordinate, and the linearization of `v ↦ [1 − P_{(v+e)₁}] g(v + e)` on `(0, w)` is
`[1 − P_{e₁}] D(g(· + e))(0)(0, w)`. -/
theorem g2aB_derivs {g : (parDom V X) 0 → Φ.X 0} (hg : IsScSmooth (DD).r.U g) :
    (∀ h, scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) (p1b3LV X 0 h) =
      ((0 : V), S.proj e.1 h.2)) ∧
    (∀ h, (scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) h).1 = h.1) ∧
    (∀ h, scDeriv UE (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) (0 : (parDom V X) 1)
      (p1b3LV X 0 h) = p1b3Co Φ e.1 0 (scDeriv UE (fun v => g (v + e)) 0 (p1b3LV X 0 h))) := by
  have heP : S.proj e.1 e.2 = e.2 := heO.2
  have hUeo : IsOpen UE := (DD).isOpen.preimage (continuous_id.add continuous_const)
  have hUeD : IsScDomain (parDom V X) UE := (relOpen_of_isOpen hUeo).isScDomain
  have heU : e ∈ (DD).r.U := p1bg_mem_O_U (DD) heO
  have h0 : (0 : (parDom V X) 0) ∈ UE := by
    change (0 : (parDom V X) 0) + e ∈ (DD).r.U
    rw [zero_add]; exact heU
  have hx : (0 : (parDom V X) 1) ∈ (parDom V X).lvlSet UE 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  set U₁ : Set ((parDom V X) 0) := (p1b3LV X 0) ⁻¹' UE with hU₁
  have hU₁o : IsOpen U₁ := hUeo.preimage (p1b3LV X 0).continuous
  have hU₁D : IsScDomain (parDom V X) U₁ := (relOpen_of_isOpen hU₁o).isScDomain
  have h01 : (0 : (parDom V X) 0) ∈ U₁ := by
    change p1b3LV X 0 0 ∈ UE
    rw [map_zero]; exact h0
  have hx1 : (0 : (parDom V X) 1) ∈ (parDom V X).lvlSet U₁ 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h01
  have hLV1 : IsSc1 U₁ (p1b3LV X 0) := ((p1b3LV X).isScSmooth hU₁D).isSc1
  have hmaps : MapsTo (p1b3LV X 0) U₁ UE := fun _ h => h
  have hrr : IsScSmooth UE fun v => (DD).r (v + e) - e :=
    IsScSmooth.comp hUeD (isScDomain_univ _) (isScSmooth_sub_const he (isScDomain_univ _))
      (IsScSmooth.comp hUeD (DD).r.isScDomain (DD).r.isScSmooth (isScSmooth_add_const he hUeD)
        fun _ hv => hv) (mapsTo_univ _ _)
  have hG : IsScSmooth UE fun v => g (v + e) :=
    IsScSmooth.comp hUeD (DD).r.isScDomain hg (isScSmooth_add_const he hUeD) fun _ hv => hv
  have hkk : IsScSmooth UE fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e)) :=
    IsScSmooth.comp hUeD (DD).r.isScDomain (p1bg_fill_smooth (D := DD) hg)
      (isScSmooth_add_const he hUeD) fun _ hv => hv
  set LVP : (parDom V X) 0 →L[ℝ] (parDom V X) 0 :=
    (ContinuousLinearMap.inr ℝ _ _).comp ((S.proj e.1).comp (ContinuousLinearMap.snd ℝ _ _))
    with hLVP
  have F1 : (fun v => (DD).r (v + e) - e) ∘ p1b3LV X 0 = LVP := by
    funext p
    refine Prod.ext ?_ ?_
    · change (0 : V) + e.1 - e.1 = 0
      rw [zero_add, sub_self]
    · change S.proj ((0 : V) + e.1) (p.2 + e.2) - e.2 = S.proj e.1 p.2
      rw [zero_add, map_add, heP, add_sub_cancel_right]
  have F3 : p1b3LA X 0 ∘ (fun v => (DD).r (v + e) - e) = p1b3LA X 0 := by
    funext v
    refine Prod.ext ?_ rfl
    change v.1 + e.1 - e.1 = v.1
    rw [add_sub_cancel_right]
  have F2 : (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) ∘ p1b3LV X 0 =
      p1b3Co Φ e.1 0 ∘ ((fun v => g (v + e)) ∘ p1b3LV X 0) := by
    funext p
    have h1 : (p1b3LV X 0 p + e).1 = e.1 := zero_add e.1
    change g (p1b3LV X 0 p + e) - Φ.P (p1b3LV X 0 p + e).1 0 (g (p1b3LV X 0 p + e)) =
      g (p1b3LV X 0 p + e) - Φ.P e.1 0 (g (p1b3LV X 0 p + e))
    rw [h1]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have key := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o) (relOpen_of_isOpen hUeo) hLV1
      hrr.isSc1 hmaps hx1 h
    rw [ScOperator.levelMap_eq, map_zero, (p1b3LV X).scDeriv_eq hU₁D hx1, F1] at key
    have hc1 : IsSc1 U₁ LVP := by
      have := (theorem_1_3_1' hU₁D hUeD hLV1 hrr.isSc1 hmaps).1
      rwa [F1] at this
    rw [key, scDeriv_zero_eq_of_hasFDerivAt (relOpen_of_isOpen hU₁o) hc1 h01 LVP.hasFDerivAt]
    rfl
  · have key := scDeriv_comp_apply' (relOpen_of_isOpen hUeo)
      (relOpen_of_isOpen (E := parDom V X) isOpen_univ) hrr.isSc1
      ((p1b3LA X).isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hx h
    rw [(p1b3LA X).scDeriv_eq (isScDomain_univ _) (mem_univ _), F3,
      (p1b3LA X).scDeriv_eq hUeD hx] at key
    have k1 := congrArg Prod.fst key
    exact k1
  · have key1 := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o) (relOpen_of_isOpen hUeo) hLV1
      hkk.isSc1 hmaps hx1 h
    rw [ScOperator.levelMap_eq, map_zero, (p1b3LV X).scDeriv_eq hU₁D hx1, F2] at key1
    have key3 := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o) (relOpen_of_isOpen hUeo) hLV1
      hG.isSc1 hmaps hx1 h
    rw [ScOperator.levelMap_eq, map_zero, (p1b3LV X).scDeriv_eq hU₁D hx1] at key3
    have hGL : IsSc1 U₁ ((fun v => g (v + e)) ∘ p1b3LV X 0) :=
      (theorem_1_3_1' hU₁D hUeD hLV1 hG.isSc1 hmaps).1
    have key2 := scDeriv_comp_apply' (relOpen_of_isOpen hU₁o)
      (relOpen_of_isOpen (E := Φ.X) isOpen_univ) hGL
      ((p1b3Co Φ e.1).isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hx1 h
    rw [(p1b3Co Φ e.1).scDeriv_eq (isScDomain_univ _) (mem_univ _)] at key2
    rw [key1, ← key2, key3]

/-- **`ker Dr_e(0) = 0 ⊕ ker π_{e₁}`.** -/
theorem g2aB_Dr_eq_zero_iff (v : (parDom V X) 0) :
    scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) v = 0 ↔
      v.1 = 0 ∧ S.proj e.1 v.2 = 0 := by
  obtain ⟨D1, D2, -⟩ := g2aB_derivs hVo hSr heO he (g := fun _ => (0 : Φ.X 0))
    (isScSmooth_const_of_mem_smooth (DD).r.isScDomain Φ.X.smooth.zero_mem)
  constructor
  · intro hz
    have h1 := D2 v
    rw [hz] at h1
    have h1' : v.1 = 0 := h1.symm
    have ev : v = p1b3LV X 0 v := Prod.ext (by rw [h1']; rfl) rfl
    rw [ev, D1] at hz
    exact ⟨h1', congrArg Prod.snd hz⟩
  · rintro ⟨h1, h2⟩
    have ev : v = p1b3LV X 0 v := Prod.ext (by rw [h1]; rfl) rfl
    rw [ev, D1]
    exact Prod.ext rfl h2

end Deriv

/-! ## 3. The field `kerEquiv`, and `P1BgPoint` -/

section Filler

variable {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ}
  {Φ : P1FibFam V} {g : (parDom V X) 0 → Φ.X 0} (hVo : IsOpen (S.V : Set V))
  (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  {e : (parDom V X) 0} (heO : e ∈ S.core) (he : e ∈ (parDom V X).smooth)

set_option hygiene false in
local notation "DD" => g2aBase S hVo hSr
set_option hygiene false in
local notation "UE" => (fun v : (parDom V X) 0 => v + e) ⁻¹' (g2aBase S hVo hSr).r.U

include heO he

/-- **The field `kerEquiv` of `P1BgPoint` from the filler on `ker π_{e₁}`**: `ker Dr_e(0) =
0 ⊕ ker π_{e₁}` (`g2aB_Dr_eq_zero_iff`) and the linearization of the filled section on
`(0, w)` is the filler (`g2aB_derivs`). -/
theorem g2aB_kerEquiv_of_filler (hg : IsScSmooth (DD).r.U g)
    (hF : P1B3Filler S Φ (DD).r.U g e) :
    ∃ Ψ : LinearMap.ker ((scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) :
        (parDom V X) 0 →L[ℝ] (parDom V X) 0) : (parDom V X) 0 →ₗ[ℝ] (parDom V X) 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ v, (Ψ v : Φ.X 0) = scDeriv UE
      (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 (v : (parDom V X) 0) := by
  obtain ⟨-, -, D3⟩ := g2aB_derivs hVo hSr heO he hg
  set Dr := scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) with hDr
  have hiff := g2aB_Dr_eq_zero_iff hVo hSr heO he
  set KD := LinearMap.ker (Dr : (parDom V X) 0 →ₗ[ℝ] (parDom V X) 0)
  set KP := LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0)
  have h1 : ∀ v : KD, (v : (parDom V X) 0).2 ∈ KP := fun v =>
    LinearMap.mem_ker.2 ((hiff v).1 (LinearMap.mem_ker.1 v.2)).2
  have h2 : ∀ w : KP, (((0 : V), (w : X 0)) : (parDom V X) 0) ∈ KD := fun w =>
    LinearMap.mem_ker.2 ((hiff _).2 ⟨rfl, LinearMap.mem_ker.1 w.2⟩)
  set f₁ : KD →L[ℝ] KP :=
    ((ContinuousLinearMap.snd ℝ (V) (X 0)).comp KD.subtypeL).codRestrict KP h1 with hf₁
  set f₂ : KP →L[ℝ] KD :=
    ((ContinuousLinearMap.inr ℝ (V) (X 0)).comp KP.subtypeL).codRestrict KD h2 with hf₂
  obtain ⟨Λ, hΛ⟩ := hF
  have hfst : ∀ v : KD, (v : (parDom V X) 0).1 = 0 := fun v =>
    ((hiff v).1 (LinearMap.mem_ker.1 v.2)).1
  have e₁ : ContinuousLinearMap.comp f₂ f₁ = ContinuousLinearMap.id ℝ KD := by
    ext v
    · exact (hfst v).symm
    · rfl
  have e₂ : ContinuousLinearMap.comp f₁ f₂ = ContinuousLinearMap.id ℝ KP := by
    ext w; rfl
  set E₁ : KD ≃L[ℝ] KP := ContinuousLinearEquiv.equivOfInverse f₁ f₂
    (fun v => by simpa using congrArg (fun F => F v) e₁)
    (fun w => by simpa using congrArg (fun F => F w) e₂) with hE₁
  refine ⟨E₁.trans Λ, fun v => ?_⟩
  have ev : (v : (parDom V X) 0) = p1b3LV X 0 v := Prod.ext (by rw [hfst v]; rfl) rfl
  change (Λ (f₁ v) : Φ.X 0) = _
  rw [hΛ, ev, D3]
  rfl

/-- **`P1BgPoint` at a smooth point `e` of the core**: from condition (2) of a filling on
`V_S × X`, the filler on `ker π_{e₁}` and Propositions 4.7, 4.23, 4.25 for `v ↦ g(v + e)`. -/
theorem g2aB_point (hg : IsScSmooth (DD).r.U g)
    (hfix : ∀ y : (parDom V X) 0, y.1 ∈ S.V → Φ.P y.1 0 (g y) = g y → S.proj y.1 y.2 = y.2)
    (hF : P1B3Filler S Φ (DD).r.U g e) (hc : P1B3Coord Φ (DD).r.U g e) :
    P1BgPoint (DD) g e :=
  ⟨Eventually.of_forall fun y hy hP => Prod.ext rfl (hfix y hy.1 hP),
    g2aB_kerEquiv_of_filler hVo hSr heO he hg hF, hc⟩

end Filler

end GWMemoir
