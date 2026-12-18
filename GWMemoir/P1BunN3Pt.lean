import GWMemoir.P1BunN2Taut

/-!
# The hypotheses `P1BgPoint` over a splicing core: reduction to the filler on `ker π_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the filled section and
its filler, (4.4)–(4.6), (4.18), Propositions 4.7, 4.23, 4.25, pp. 101–121), read through the
2021 book, Definition 3.1.4 (fillers) and Definition 2.5.1 (re-centring at a smooth point).

Let `S = (π, X, V_S)` be a splicing with parameters in a finite-dimensional space `V`,
`O = K^S ∩ {‖η‖ < ρ}`, `Φ` a family of sc-projections `P_a` of a space of forms (`P1FibFam V`)
with `‖a‖ < Φ.r` on `V_S`, and `g` a map into the forms.

## The base retraction

`p1b3Base`: the retraction `(a, η) ↦ (a, π_a η)` of
`U = {a ∈ V_S, ‖π_a η‖ < ρ, ‖η‖ < ρ'}` onto `O` (`ρ ≤ ρ'`), a `P1BgBase O Φ`.  The outer ball
`‖η‖ < ρ'` lets `U` lie in the domain of a filled section defined near `η = 0` only.

## The linearizations at a smooth point `e ∈ O`

* **`p1b3_derivs`**: `Dr_e(0)(0, w) = (0, π_{e₁} w)`, `Dr_e(0)` keeps the first coordinate, and
  the linearization of `v ↦ [1 − P_{(v+e)₁}] g(v + e)` on `(0, w)` is
  `[1 − P_{e₁}] D(g(· + e))(0)(0, w)`;
* **`p1b3_Dr_eq_zero_iff`**: `ker Dr_e(0) = 0 ⊕ ker π_{e₁}`.

## The pointwise hypotheses

* `P1B3Filler g e`: the filler on the anti-glued directions,
  `w ↦ [1 − P_{e₁}] D(g(· + e))(0)(0, w)`, is a topological linear isomorphism
  `ker π_{e₁} → ker P_{e₁}` (the memoir's anti-gluing Cauchy–Riemann operator on the anti-glued
  cylinder, for the Cauchy–Riemann section);
* **`p1b3_kerEquiv_of_filler`**: `P1B3Filler` gives the field `kerEquiv` of `P1BgPoint`;
* **`p1b3_filler_of_fst_eq_zero`**: on the stratum `e₁ = 0` (`π_0 = 1`, `P_0 = 1`) both kernels
  are `0` and `P1B3Filler` holds for every `g`;
* **`p1b3_fixed`**: the field `fixed` from the global statement that a point of `U` at which
  `P_{y₁} g(y) = g(y)` lies in the core;
* `P1B3Inputs D g`: this global statement, `P1B3Filler` at the smooth points of `O` with
  `e₁ ≠ 0`, and Propositions 4.7, 4.23, 4.25 for `v ↦ g(v + e)` (`P1B3Coord`) at the smooth
  points of `O`; **`p1b3_point`**: they give `P1BgPoint` at every smooth point of `O`.

## Witness

**`p1b3_taut_inputs`**: for a splicing with parameters in `ℂ` and `π_0 = 1`, the family `π_a`
(`p1btFam`) and the tautological section `g(a, η) = η` satisfy `P1B3Inputs`; the filler is the
identity of `ker π_{e₁}` at every point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 1. The base retraction with an outer ball -/

section Base

variable {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ) (ρ ρ' : ℝ)

/-- The domain `{a ∈ V_S, ‖π_a η‖ < ρ, ‖η‖ < ρ'}`. -/
def p1b3U : Set ((parDom V X) 0) := {x | x.1 ∈ S.V ∧ ‖S.proj x.1 x.2‖ < ρ ∧ ‖x.2‖ < ρ'}

lemma p1b3U_isOpen : IsOpen (p1b3U S ρ ρ') := by
  have h := p1btU_isOpen S ρ
  have h2 : IsOpen {x : (parDom V X) 0 | ‖x.2‖ < ρ'} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  convert h.inter h2 using 1
  ext x
  exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩, fun hx => ⟨hx.1.1, hx.1.2, hx.2⟩⟩

variable {ρ ρ'} (hρ : ρ ≤ ρ')

/-- **The retraction** `(a, η) ↦ (a, π_a η)` of `{a ∈ V_S, ‖π_a η‖ < ρ, ‖η‖ < ρ'}`. -/
def p1b3R : ScRetraction (parDom V X) (univ ×ˢ univ) where
  U := p1b3U S ρ ρ'
  toFun := S.retr
  relOpen := by rw [univ_prod_univ]; exact relOpen_of_isOpen (p1b3U_isOpen S ρ ρ')
  mapsTo x hx := by
    change x.1 ∈ S.V ∧ ‖S.proj x.1 (S.proj x.1 x.2)‖ < ρ ∧ ‖S.proj x.1 x.2‖ < ρ'
    rw [S.proj_proj hx.1]
    exact ⟨hx.1, hx.2.1, hx.2.1.trans_le hρ⟩
  isScSmooth := S.isScSmooth_retr.of_subset
    (relOpen_of_isOpen (p1b3U_isOpen S ρ ρ')).isScDomain
    fun x (hx : x ∈ p1b3U S ρ ρ') => (⟨hx.1, mem_univ _⟩ : x ∈ S.V ×ˢ (univ : Set (X 0)))
  idem x hx := Prod.ext rfl (S.proj_proj hx.1 x.2)

variable {S} {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {Φ : P1FibFam V} (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)

/-- **The base retraction onto `O`** (`P1BgBase`): `(a, η) ↦ (a, π_a η)` on
`{a ∈ V_S, ‖π_a η‖ < ρ, ‖η‖ < ρ'}`. -/
def p1b3Base : P1BgBase O Φ where
  r := p1b3R S hρ
  retract_eq := by
    ext x
    rw [ScRetraction.mem_retract_iff, hO]
    constructor
    · rintro ⟨hU, hfix⟩
      have h2 : S.proj x.1 x.2 = x.2 := congrArg Prod.snd hfix
      refine ⟨⟨hU.1, h2⟩, ?_⟩
      have := hU.2.1
      rwa [h2] at this
    · rintro ⟨⟨hV, hp⟩, hn⟩
      exact ⟨⟨hV, by rw [hp]; exact hn, hn.trans_le hρ⟩, Prod.ext rfl hp⟩
  isOpen := p1b3U_isOpen S ρ ρ'
  fst _ _ := rfl
  rad x hx := hSr _ hx.1

lemma p1b3Base_r (x : (parDom V X) 0) : (p1b3Base hρ hO hSr).r x = (x.1, S.proj x.1 x.2) := rfl

lemma p1b3Base_U : (p1b3Base hρ hO hSr).r.U = p1b3U S ρ ρ' := rfl

include hO in
lemma p1b3_mem_O {x : (parDom V X) 0} (hx : x ∈ O) : x.1 ∈ S.V ∧ S.proj x.1 x.2 = x.2 :=
  ((hO x).1 hx).1

end Base

/-! ## 2. Operators on `V ⊕ X` -/

section Ops

/-- `(b, w) ↦ (0, w)` on `V ⊕ X`. -/
def p1b3LV (X : ScBanach) : ScOperator (parDom V X) (parDom V X) where
  lvl _ := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm m _ := Prod.ext (by change (ScBanach.const V).incl m 0 = 0; exact map_zero _) rfl

/-- `(b, w) ↦ (b, 0)` on `V ⊕ X`. -/
def p1b3LA (X : ScBanach) : ScOperator (parDom V X) (parDom V X) where
  lvl _ := (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm m _ := Prod.ext rfl (by change X.incl m 0 = 0; exact map_zero _)

lemma p1b3LV_apply (X : ScBanach) (p : (parDom V X) 0) :
    p1b3LV (V := V) X 0 p = ((0 : V), p.2) := rfl

/-- `1 − P_b` as an sc-operator. -/
def p1b3Co (Φ : P1FibFam V) (b : V) : ScOperator Φ.X Φ.X where
  lvl n := ContinuousLinearMap.id ℝ _ - Φ.P b n
  incl_comm n x := by
    change Φ.X.incl n (x - (Φ.P b).lvl (n + 1) x) = Φ.X.incl n x - (Φ.P b).lvl n (Φ.X.incl n x)
    rw [map_sub, (Φ.P b).incl_comm]

lemma p1b3Co_apply (Φ : P1FibFam V) (b : V) (x : Φ.X 0) :
    p1b3Co Φ b 0 x = x - Φ.P b 0 x := rfl

end Ops

/-! ## 3. The linearizations at a smooth point of `O` -/

section Deriv

variable {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
  {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {Φ : P1FibFam V} (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  {e : (parDom V X) 0} (heO : e ∈ O) (he : e ∈ (parDom V X).smooth)

set_option hygiene false in
local notation "DD" => p1b3Base hρ hO hSr
set_option hygiene false in
local notation "UE" => (fun v : (parDom V X) 0 => v + e) ⁻¹' (p1b3Base hρ hO hSr).r.U

include heO he

/-- **The linearizations at `e`**: `Dr_e(0)(0, w) = (0, π_{e₁} w)`, `Dr_e(0)` keeps the first
coordinate, and the linearization of `v ↦ [1 − P_{(v+e)₁}] g(v + e)` on `(0, w)` is
`[1 − P_{e₁}] D(g(· + e))(0)(0, w)`. -/
theorem p1b3_derivs {g : (parDom V X) 0 → Φ.X 0} (hg : IsScSmooth (DD).r.U g) :
    (∀ h, scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) (p1b3LV X 0 h) =
      ((0 : V), S.proj e.1 h.2)) ∧
    (∀ h, (scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) h).1 = h.1) ∧
    (∀ h, scDeriv UE (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) (0 : (parDom V X) 1)
      (p1b3LV X 0 h) = p1b3Co Φ e.1 0 (scDeriv UE (fun v => g (v + e)) 0 (p1b3LV X 0 h))) := by
  have heP : S.proj e.1 e.2 = e.2 := (p1b3_mem_O hO heO).2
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
theorem p1b3_Dr_eq_zero_iff (v : (parDom V X) 0) :
    scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) v = 0 ↔
      v.1 = 0 ∧ S.proj e.1 v.2 = 0 := by
  obtain ⟨D1, D2, -⟩ := p1b3_derivs hρ hO hSr heO he (g := fun _ => (0 : Φ.X 0))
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

/-! ## 4. The filler on `ker π_{e₁}` and the field `kerEquiv` -/

section Filler

variable {X : ScBanach} (S : ScSplicing (ScBanach.const V) X univ) (Φ : P1FibFam V)
  (U : Set ((parDom V X) 0)) (g : (parDom V X) 0 → Φ.X 0) (e : (parDom V X) 0)

/-- **The filler on the anti-glued directions is an isomorphism at `e`**:
`w ↦ [1 − P_{e₁}] D(g(· + e))(0)(0, w)` is a topological linear isomorphism
`ker π_{e₁} → ker P_{e₁}`. -/
def P1B3Filler : Prop :=
  ∃ Λ : LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ w, (Λ w : Φ.X 0) = p1b3Co Φ e.1 0 (scDeriv ((fun v => v + e) ⁻¹' U)
      (fun v => g (v + e)) 0 (((0 : V), (w : X 0)) : (parDom V X) 0))

/-- The field `coord` of `P1BgPoint`: Propositions 4.7, 4.23, 4.25 for `v ↦ g(v + e)` on
`U − e`, with the splittings of `memoir_proposition_4_8_of_4_23`. -/
def P1B3Coord : Prop :=
  ∃ (A H : Submodule ℝ ((parDom V X) 0))
      (h47 : Prop_4_7 ((fun v => v + e) ⁻¹' U) fun v => g (v + e)),
    Prop_4_23 ((fun v => v + e) ⁻¹' U) (fun v => g (v + e)) A H h47.1 ∧
      Prop_4_25 ((fun v => v + e) ⁻¹' U) (fun v => g (v + e)) A H ∧
      (parDom V X).IsScSplitting A H ∧ FiniteDimensional ℝ A ∧
      ∃ B' X' : Submodule ℝ ((parDom V X) 0), (parDom V X).IsScSplitting B' X' ∧
        FiniteDimensional ℝ B' ∧ A ≤ B' ∧ X' ≤ H ∧
        LinearMap.ker (scDeriv ((fun v => v + e) ⁻¹' U) (fun v => g (v + e)) 0 :
          (parDom V X) 0 →ₗ[ℝ] Φ.X 0) ≤ B'

variable {S Φ g e}

/-- **On the stratum `e₁ = 0` the filler condition holds for every `g`**: `π_0 = 1` and
`P_0 = 1`, so both kernels are `0`. -/
theorem p1b3_filler_of_fst_eq_zero (hS0 : ∀ η, S.proj 0 η = η) (he1 : e.1 = 0) :
    P1B3Filler S Φ U g e := by
  have key1 : ∀ x : X 0, S.proj e.1 x = 0 → x = 0 := fun x hx => by
    rw [he1, hS0] at hx; exact hx
  have key2 : ∀ x : Φ.X 0, Φ.P e.1 0 x = 0 → x = 0 := fun x hx => by
    rw [he1, Φ.zero] at hx; exact hx
  have hk1 : ∀ w : LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0), w = 0 :=
    fun w => Subtype.ext (key1 _ (LinearMap.mem_ker.1 w.2))
  have hk2 : ∀ w : LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
      w = 0 := fun w => Subtype.ext (key2 _ (LinearMap.mem_ker.1 w.2))
  refine ⟨ContinuousLinearEquiv.equivOfInverse 0 0 (fun w => (hk1 w).symm)
    (fun w => (hk2 w).symm), fun w => ?_⟩
  rw [hk1 w]
  change (0 : Φ.X 0) = p1b3Co Φ e.1 0 (scDeriv ((fun v => v + e) ⁻¹' U)
    (fun v => g (v + e)) 0 (((0 : V), (0 : X 0)) : (parDom V X) 0))
  have h00 : (((0 : V), (0 : X 0)) : (parDom V X) 0) = 0 := rfl
  rw [h00, map_zero, map_zero]

variable {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') {O : Set ((parDom V X) 0)}
  (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ) (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  (heO : e ∈ O) (he : e ∈ (parDom V X).smooth)

set_option hygiene false in
local notation "DD" => p1b3Base hρ hO hSr
set_option hygiene false in
local notation "UE" => (fun v : (parDom V X) 0 => v + e) ⁻¹' (p1b3Base hρ hO hSr).r.U

include heO he

/-- **The field `kerEquiv` of `P1BgPoint` from the filler on `ker π_{e₁}`**: `ker Dr_e(0) =
0 ⊕ ker π_{e₁}` (`p1b3_Dr_eq_zero_iff`) and the linearization of the filled section on
`(0, w)` is the filler (`p1b3_derivs`). -/
theorem p1b3_kerEquiv_of_filler (hg : IsScSmooth (DD).r.U g)
    (hF : P1B3Filler S Φ (DD).r.U g e) :
    ∃ Ψ : LinearMap.ker ((scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) :
        (parDom V X) 0 →L[ℝ] (parDom V X) 0) : (parDom V X) 0 →ₗ[ℝ] (parDom V X) 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ v, (Ψ v : Φ.X 0) = scDeriv UE
      (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 (v : (parDom V X) 0) := by
  obtain ⟨-, -, D3⟩ := p1b3_derivs hρ hO hSr heO he hg
  set Dr := scDeriv UE (fun v => (DD).r (v + e) - e) (0 : (parDom V X) 1) with hDr
  have hiff := p1b3_Dr_eq_zero_iff hρ hO hSr heO he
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

/-- **The field `fixed` of `P1BgPoint`** from the global statement that a point of `U` at which
`P_{y₁} g(y) = g(y)` lies in the core. -/
theorem p1b3_fixed (hfix : ∀ y ∈ (DD).r.U, Φ.P y.1 0 (g y) = g y → S.proj y.1 y.2 = y.2) :
    ∀ᶠ y in 𝓝 e, y ∈ (DD).r.U → Φ.P y.1 0 (g y) = g y → (DD).r y = y :=
  Eventually.of_forall fun y hy hP => Prod.ext rfl (hfix y hy hP)

omit heO he in
/-- **The named inputs for `P1BgPoint` over the core**: the filled version `g` has the property
(2) of a filler globally on `U`, the filler on `ker π_{e₁}` is an isomorphism at the smooth points
of `O` with `e₁ ≠ 0`, and Propositions 4.7, 4.23, 4.25 hold for `v ↦ g(v + e)` at the smooth
points of `O`. -/
structure P1B3Inputs (g : (parDom V X) 0 → Φ.X 0) : Prop where
  fixed : ∀ y ∈ (DD).r.U, Φ.P y.1 0 (g y) = g y → S.proj y.1 y.2 = y.2
  filler : ∀ e ∈ O, e ∈ (parDom V X).smooth → e.1 ≠ 0 → P1B3Filler S Φ (DD).r.U g e
  coord : ∀ e ∈ O, e ∈ (parDom V X).smooth → P1B3Coord Φ (DD).r.U g e

omit heO he in
/-- **`P1BgPoint` at every smooth point of `O`** from the named inputs; on the stratum
`e₁ = 0` the filler condition is automatic (`p1b3_filler_of_fst_eq_zero`). -/
theorem p1b3_point (hS0 : ∀ η, S.proj 0 η = η) (hg : IsScSmooth (DD).r.U g)
    (hin : P1B3Inputs hρ hO hSr g) :
    ∀ e ∈ O, e ∈ (parDom V X).smooth → P1BgPoint (DD) g e := by
  intro e heO he
  have hF : P1B3Filler S Φ (DD).r.U g e := by
    by_cases he1 : e.1 = 0
    · exact p1b3_filler_of_fst_eq_zero _ hS0 he1
    · exact hin.filler e heO he he1
  exact ⟨p1b3_fixed hρ hO hSr heO he hin.fixed,
    p1b3_kerEquiv_of_filler hρ hO hSr heO he hg hF, hin.coord e heO he⟩

end Filler

/-! ## 5. The section is sc-Fredholm, given the named inputs -/

section Main

variable {X : ScBanach} {S : ScSplicing (ScBanach.const V) X univ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
  {O : Set ((parDom V X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {Φ : P1FibFam V} (hSr : ∀ a, a ∈ S.V → ‖a‖ < Φ.r)
  (hOr : IsScRetract (parDom V X) (univ ×ˢ univ) O) (o₀ : O)
  {g : (parDom V X) 0 → Φ.X 0} (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

set_option hygiene false in
local notation "DD" => p1b3Base hρ hO hSr

/-- **The section `u ↦ (u, g u)` of the bundle with fibres `P_{u₁}(X)` over `O` is sc-Fredholm
with tame germs**, from Proposition 4.7 for `g` on `U` and the named inputs `P1B3Inputs`. -/
theorem p1b3_isScFredholmSectionTame (hS0 : ∀ η, S.proj 0 η = η) (h47 : Prop_4_7 (DD).r.U g)
    (hin : P1B3Inputs hρ hO hSr g) :
    (p1bgBundle hOr o₀ (DD)).IsScFredholmSection (p1bgSec hgK) ∧
      (p1bgBundle hOr o₀ (DD)).IsScFredholmSectionTame (p1bgSec hgK) :=
  p1bg_isScFredholmSectionTame hOr o₀ (DD) hgK h47 (p1b3_point hρ hO hSr hS0 h47.1 hin)

end Main

/-! ## 6. Witness: the tautological section -/

section Taut

variable {X : ScBanach} {S : ScSplicing (ScBanach.const ℂ) X univ} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
  {O : Set ((parDom ℂ X) 0)} (hO : ∀ x, x ∈ O ↔ x ∈ S.core ∧ ‖x.2‖ < ρ)
  {ρ₁ : ℝ} (hSV : ∀ a, a ∈ S.V ↔ ‖a‖ < ρ₁) (hρ₁ : 0 < ρ₁) (hS0 : ∀ η, S.proj 0 η = η)

set_option hygiene false in
local notation "DD" => p1b3Base (Φ := p1btFam S hSV hρ₁ hS0) hρ hO (fun a ha => (hSV a).1 ha)

/-- **The named inputs hold for the tautological section** `g(a, η) = η` and the family `π_a`
(`p1btFam`): the filler at `e` is the identity of `ker π_{e₁}`. -/
theorem p1b3_taut_inputs : P1B3Inputs (Φ := p1btFam S hSV hρ₁ hS0) hρ hO
    (fun a ha => (hSV a).1 ha) (fun x : (parDom ℂ X) 0 => x.2) := by
  refine ⟨fun y hy hP => ?_, fun e heO he _ => ?_, fun e heO he => ?_⟩
  · rwa [p1btFam_apply S hSV hρ₁ hS0 hy.1] at hP
  · have hUeo : IsOpen ((fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U) :=
      (DD).isOpen.preimage (continuous_id.add continuous_const)
    have hc := p1bt_snd_smooth he
    have heV : e.1 ∈ S.V := (p1b3_mem_O hO heO).1
    have h0 : (0 : (parDom ℂ X) 0) ∈ (fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U := by
      change (0 : (parDom ℂ X) 0) + e ∈ (DD).r.U
      rw [zero_add]; exact p1bg_mem_O_U (DD) heO
    have hx : (0 : (parDom ℂ X) 1) ∈
        (parDom ℂ X).lvlSet ((fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; exact h0
    have hD := p1bt_aff_scDeriv ((ScBanach.const ℂ).prodSndOp X) hc hUeo hx
    have hfun : (fun v : (parDom ℂ X) 0 => (v + e).2) =
        fun v => ((ScBanach.const ℂ).prodSndOp X) 0 v + e.2 := rfl
    have hP : ∀ k, (p1btFam S hSV hρ₁ hS0).P e.1 0 k = S.proj e.1 k :=
      p1btFam_apply S hSV hρ₁ hS0 heV
    have hK : LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0) =
        LinearMap.ker (((p1btFam S hSV hρ₁ hS0).P e.1 0 :
          (p1btFam S hSV hρ₁ hS0).X 0 →L[ℝ] (p1btFam S hSV hρ₁ hS0).X 0) :
          (p1btFam S hSV hρ₁ hS0).X 0 →ₗ[ℝ] (p1btFam S hSV hρ₁ hS0).X 0) := by
      ext x
      change S.proj e.1 x = 0 ↔ (p1btFam S hSV hρ₁ hS0).P e.1 0 x = 0
      rw [hP x]
      exact Iff.rfl
    have hmem : ∀ w : LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0),
        (w : X 0) ∈ LinearMap.ker (((p1btFam S hSV hρ₁ hS0).P e.1 0 :
          (p1btFam S hSV hρ₁ hS0).X 0 →L[ℝ] (p1btFam S hSV hρ₁ hS0).X 0) :
          (p1btFam S hSV hρ₁ hS0).X 0 →ₗ[ℝ] (p1btFam S hSV hρ₁ hS0).X 0) := fun w =>
        (SetLike.ext_iff.1 hK _).1 w.2
    have hmem' : ∀ w : LinearMap.ker (((p1btFam S hSV hρ₁ hS0).P e.1 0 :
          (p1btFam S hSV hρ₁ hS0).X 0 →L[ℝ] (p1btFam S hSV hρ₁ hS0).X 0) :
          (p1btFam S hSV hρ₁ hS0).X 0 →ₗ[ℝ] (p1btFam S hSV hρ₁ hS0).X 0),
        (w : (p1btFam S hSV hρ₁ hS0).X 0) ∈
          LinearMap.ker ((S.proj e.1 : X 0 →L[ℝ] X 0) : X 0 →ₗ[ℝ] X 0) := fun w =>
          (SetLike.ext_iff.1 hK _).2 w.2
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      ((Submodule.subtypeL _).codRestrict _ hmem) ((Submodule.subtypeL _).codRestrict _ hmem')
      (fun _ => rfl) (fun _ => rfl), fun w => ?_⟩
    change (w : X 0) = p1b3Co (p1btFam S hSV hρ₁ hS0) e.1 0
      (scDeriv ((fun v => v + e) ⁻¹' (DD).r.U) (fun v : (parDom ℂ X) 0 => (v + e).2) 0
        (((0 : ℂ), (w : X 0)) : (parDom ℂ X) 0))
    rw [hfun, hD]
    have hw : S.proj e.1 (w : X 0) = 0 := LinearMap.mem_ker.1 w.2
    change (w : X 0) = p1b3Co (p1btFam S hSV hρ₁ hS0) e.1 0 (w : X 0)
    erw [p1b3Co_apply, hP, hw, sub_zero]
  · have hUeo : IsOpen ((fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U) :=
      (DD).isOpen.preimage (continuous_id.add continuous_const)
    have h0 : (0 : (parDom ℂ X) 0) ∈ (fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U := by
      change (0 : (parDom ℂ X) 0) + e ∈ (DD).r.U
      rw [zero_add]; exact p1bg_mem_O_U (DD) heO
    have hx : (0 : (parDom ℂ X) 1) ∈
        (parDom ℂ X).lvlSet ((fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; exact h0
    have hc := p1bt_snd_smooth he
    have hTF := p1bt_snd_fredholm X
    have h47 := p1bt_aff_prop_4_7 ((ScBanach.const ℂ).prodSndOp X) hc hUeo
      (p1bt_snd_regularizing X)
    have h423 := p1bt_aff_prop_4_23 ((ScBanach.const ℂ).prodSndOp X) hc hUeo hTF
    have h425 := p1bt_aff_prop_4_25 ((ScBanach.const ℂ).prodSndOp X) hc hUeo ⊥ ⊤
    obtain ⟨s⟩ := hTF
    have hk : LinearMap.ker (scDeriv ((fun v : (parDom ℂ X) 0 => v + e) ⁻¹' (DD).r.U)
        (fun v => ((ScBanach.const ℂ).prodSndOp X) 0 v + e.2) (0 : (parDom ℂ X) 1) :
          (parDom ℂ X) 0 →ₗ[ℝ] X 0) ≤ s.K := by
      rw [p1bt_aff_scDeriv _ hc hUeo hx, s.ker_eq]
    have := s.finite_K
    exact ⟨⊥, ⊤, h47, h423, h425, (parDom ℂ X).isScSplitting_bot_top, inferInstance, s.K, s.X,
      s.splitE, this, bot_le, le_top, hk⟩

end Taut

end GWMemoir
