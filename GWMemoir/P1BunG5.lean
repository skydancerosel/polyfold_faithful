import GWMemoir.P1BunN4

/-!
# Propositions 4.7, 4.23, 4.25 and the pointwise hypotheses `P1BgPoint` under a linear change of
coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), in the local coordinates of `GWMemoir.FilledSection`.

For an sc-isomorphism `L : E' → E` and a map `f` on an open `U ⊆ E₀`, the map `f ∘ L₀` on
`L₀⁻¹(U)` has the derivatives `Df(L x) ∘ L` (`p1gt_scDeriv`, `p1gt_levelDeriv`,
`p1gt_derivOpAt`), and Propositions 4.7, 4.23, 4.25 pass from `f` to `f ∘ L₀`, with the
splittings pulled back by `L₀` (`p1gt_prop_4_7`, `p1gt_prop_4_23`, `p1gt_prop_4_25`,
`p1gt_isScSplitting`).

On parameter domains `V' ⊕ W'`, `V ⊕ W` and for `L = ℓ ⊕ ι` (`p1gtPar`, `ℓ` a norm-preserving
linear isomorphism, `ι` an sc-isomorphism), a family of sc-projections `Φ` on `V` gives the
family `a' ↦ Φ_{ℓ a'}` on `V'` (`p1gtFam`), and:

* **`p1gt_point`**: if the base retractions are conjugated by `L`, the pointwise hypotheses
  `P1BgPoint` for `g` at `L e'` give `P1BgPoint` for `g ∘ L₀` at `e'`;
* **`p1gt_fillerIndex`**: on the bundle `p1bgBundle` of `GWMemoir.P1BunN2Gen`, `P1BgPoint` at a
  smooth point together with the Fredholm index `i` of the linearization of `v ↦ g(v + e)` at `0`
  gives `Index46FFillerIndex … i` (the filling of the re-centred chart has index `i`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Maps composed with an sc-isomorphism -/

section Iso

variable {E E' F : ScBanach} (L : ScIso E' E)

/-- `L₀` as a linear map. -/
abbrev p1gtLin : E' 0 →ₗ[ℝ] E 0 := ((L 0 : E' 0 →L[ℝ] E 0) : E' 0 →ₗ[ℝ] E 0)

lemma p1gt_levelMap (f : E 0 → F 0) (m : ℕ) (x : E' m) :
    levelMap (f ∘ L 0) m x = levelMap f m (L m x) := by
  unfold levelMap
  rw [L.toBase_comm]
  rfl

variable {U : Set (E 0)} (hU : IsOpen U) {f : E 0 → F 0}

include hU in
lemma p1gt_isOpen : IsOpen (L 0 ⁻¹' U) := hU.preimage (L 0).continuous

lemma p1gt_mem_lvlSet {m : ℕ} {x : E' m} :
    x ∈ E'.lvlSet (L 0 ⁻¹' U) m ↔ L m x ∈ E.lvlSet U m := by
  change L 0 (E'.toBase m x) ∈ U ↔ E.toBase m (L m x) ∈ U
  rw [L.toBase_comm]

lemma p1gt_mem_smooth0 {x : E' 0} : x ∈ E'.smooth ↔ L 0 x ∈ E.smooth := by
  rw [E'.mem_smooth_iff, E.mem_smooth_iff]
  refine ⟨fun h m => ?_, fun h m => ?_⟩
  · obtain ⟨y, hy⟩ := h m
    exact ⟨L m y, by rw [L.toBase_comm, hy]⟩
  · obtain ⟨y, hy⟩ := h m
    exact ⟨(L m).symm y, by rw [L.symm_toBase_comm, hy, ContinuousLinearEquiv.symm_apply_apply]⟩

lemma p1gt_mem_smoothLvl {m : ℕ} {x : E' m} :
    x ∈ E'.smoothLvl m ↔ L m x ∈ E.smoothLvl m := by
  change E'.toBase m x ∈ E'.smooth ↔ E.toBase m (L m x) ∈ E.smooth
  rw [L.toBase_comm]
  exact p1gt_mem_smooth0 L

lemma p1gt_mem_smooth {x : E' 0} : x ∈ E'.smooth ↔ L 0 x ∈ E.smooth :=
  p1gt_mem_smooth0 L

lemma p1gt_mem_levelSub {A : Submodule ℝ (E 0)} {m : ℕ} {x : E' m} :
    x ∈ E'.levelSub (A.comap (p1gtLin L)) m ↔ L m x ∈ E.levelSub A m := by
  change L 0 (E'.toBase m x) ∈ A ↔ E.toBase m (L m x) ∈ A
  rw [L.toBase_comm]

/-- `‖T x‖ < r` for `‖x‖ < r / (‖T‖ + 1)`. -/
lemma p1gt_norm_lt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {r : ℝ} {x : X} (hx : ‖x‖ < r / (‖T‖ + 1)) : ‖T x‖ < r := by
  have hc : 0 < ‖T‖ + 1 := by positivity
  calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ (‖T‖ + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
    _ < (‖T‖ + 1) * (r / (‖T‖ + 1)) := mul_lt_mul_of_pos_left hx hc
    _ = r := by field_simp

include hU in
theorem p1gt_isScSmooth (hf : IsScSmooth U f) : IsScSmooth (L 0 ⁻¹' U) (f ∘ L 0) :=
  IsScSmooth.comp (relOpen_of_isOpen (p1gt_isOpen L hU)).isScDomain
    (relOpen_of_isOpen hU).isScDomain hf
    (L.toScOperator.isScSmooth (relOpen_of_isOpen (p1gt_isOpen L hU)).isScDomain) fun _ hx => hx

include hU in
lemma p1gt_isSc1 (hf : IsSc1 U f) : IsSc1 (L 0 ⁻¹' U) (f ∘ L 0) :=
  (theorem_1_3_1' (relOpen_of_isOpen (p1gt_isOpen L hU)).isScDomain
    (relOpen_of_isOpen hU).isScDomain
    (L.toScOperator.isScSmooth (relOpen_of_isOpen (p1gt_isOpen L hU)).isScDomain).isSc1 hf
    fun _ hx => hx).1

include hU in
/-- **The derivative of `f ∘ L₀`**: `D(f ∘ L₀)(x) = Df(L₁ x) ∘ L₀`. -/
theorem p1gt_scDeriv (hf : IsSc1 U f) {x : E' 1} (hx : x ∈ E'.lvlSet (L 0 ⁻¹' U) 1) :
    scDeriv (L 0 ⁻¹' U) (f ∘ L 0) x = (scDeriv U f (L 1 x)).comp (L 0 : E' 0 →L[ℝ] E 0) := by
  refine p1ncd_scDeriv_eq (p1gt_isOpen L hU) (p1gt_isSc1 L hU hf) hx ?_
  have h1 := (p1ncd_hasFDerivAt hU hf ((p1gt_mem_lvlSet L).1 hx)).comp x
    (L 1 : E' 1 →L[ℝ] E 1).hasFDerivAt
  have e1 : (f ∘ E.toBase 1) ∘ L 1 = (f ∘ L 0) ∘ E'.toBase 1 := by
    funext z
    simp only [Function.comp_apply, L.toBase_comm]
  have e2 : ((scDeriv U f (L 1 x)).comp (E.toBase 1)).comp (L 1 : E' 1 →L[ℝ] E 1) =
      ((scDeriv U f (L 1 x)).comp (L 0 : E' 0 →L[ℝ] E 0)).comp (E'.toBase 1) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L.toBase_comm]
  rw [e1, e2] at h1
  exact h1

include hU in
/-- **Conjugate maps**: if `M ∘ f' = f ∘ L₀` on `L₀⁻¹(U)` for a continuous linear `M`, then
`M ∘ Df'(x) = Df(L₁ x) ∘ L₀`. -/
lemma p1gt_scDeriv_conj {F' : ScBanach} (M : F' 0 →L[ℝ] F 0) (hf : IsSc1 U f)
    {f' : E' 0 → F' 0} (hf' : IsSc1 (L 0 ⁻¹' U) f') (hc : ∀ v ∈ L 0 ⁻¹' U, M (f' v) = f (L 0 v))
    {x : E' 1} (hx : x ∈ E'.lvlSet (L 0 ⁻¹' U) 1) :
    M.comp (scDeriv (L 0 ⁻¹' U) f' x) = (scDeriv U f (L 1 x)).comp (L 0 : E' 0 →L[ℝ] E 0) := by
  rw [← p1gt_scDeriv L hU hf hx]
  symm
  refine p1ncd_scDeriv_eq (p1gt_isOpen L hU) (p1gt_isSc1 L hU hf) hx ?_
  have h1 := M.hasFDerivAt.comp x (p1ncd_hasFDerivAt (p1gt_isOpen L hU) hf' hx)
  rw [← ContinuousLinearMap.comp_assoc] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(E'.isOpen_lvlSet (p1gt_isOpen L hU) 1).mem_nhds hx] with y hy
  exact (hc _ hy).symm

/-- A finite-dimensional subspace pulls back to a finite-dimensional subspace. -/
lemma p1gt_finiteDimensional {A : Submodule ℝ (E 0)} (hA : FiniteDimensional ℝ A) :
    FiniteDimensional ℝ (A.comap (p1gtLin L)) :=
  ((L 0).ofSubmodule' A).symm.toLinearEquiv.finiteDimensional

include hU in
/-- `p1gt_scDeriv` for a map equal to `f ∘ L₀`. -/
lemma p1gt_scDeriv_of_eq (hf : IsSc1 U f) {f' : E' 0 → F 0} (hf' : ∀ v, f' v = f (L 0 v))
    {x : E' 1} (hx : x ∈ E'.lvlSet (L 0 ⁻¹' U) 1) :
    scDeriv (L 0 ⁻¹' U) f' x = (scDeriv U f (L 1 x)).comp (L 0 : E' 0 →L[ℝ] E 0) := by
  rw [show f' = f ∘ L 0 from funext hf']
  exact p1gt_scDeriv L hU hf hx

include hU in
/-- **The level derivatives of `f ∘ L₀`.** -/
theorem p1gt_levelDeriv (hf : IsSc1 U f) {m : ℕ} {x : E' (m + 1)}
    (hx : x ∈ E'.lvlSet (L 0 ⁻¹' U) (m + 1)) :
    levelDeriv (scDeriv (L 0 ⁻¹' U) (f ∘ L 0)) m x =
      (levelDeriv (scDeriv U f) m (L (m + 1) x)).comp (L m : E' m →L[ℝ] E m) := by
  have hc := (p1gt_isSc1 L hU hf).isSc1With_scDeriv
  have hy : E'.shift.toBase m x ∈ E'.lvlSet (L 0 ⁻¹' U) 1 := by
    rw [ScBanach.mem_lvlSet, ← E'.shift_toBase]; exact hx
  have key : L 1 (E'.shift.toBase m x) = E.shift.toBase m (L (m + 1) x) := by
    apply E.toBase_injective 1
    rw [← E.shift_toBase, L.toBase_comm, L.toBase_comm, ← E'.shift_toBase]
  ext v
  apply F.toBase_injective m
  rw [hc.toBase_levelDeriv hx, ContinuousLinearMap.comp_apply,
    hf.isSc1With_scDeriv.toBase_levelDeriv ((p1gt_mem_lvlSet L).1 hx), p1gt_scDeriv L hU hf hy,
    ContinuousLinearMap.comp_apply, key]
  exact congrArg _ (L.toBase_comm m v).symm

include hU in
/-- **The linearization of `f ∘ L₀` at a smooth point** is `Df(L x) ∘ L`. -/
theorem p1gt_derivOpAt (hf : IsScSmooth U f) (hf' : IsScSmooth (L 0 ⁻¹' U) (f ∘ L 0))
    {x : E' 1} (hx : x ∈ E'.lvlSet (L 0 ⁻¹' U) 1) (hs : x ∈ E'.smoothLvl 1) :
    derivOpAt hf' hx hs =
      (derivOpAt hf ((p1gt_mem_lvlSet L).1 hx) ((p1gt_mem_smoothLvl L).1 hs)).comp
        L.toScOperator :=
  ScOperator.ext_base (by
    rw [derivOpAt_zero]
    change _ = (derivOpAt hf _ _ 0).comp (L 0 : E' 0 →L[ℝ] E 0)
    rw [derivOpAt_zero, p1gt_scDeriv L hU hf.isSc1 hx])

/-- **An sc-isomorphism before an sc-Fredholm operator**: `T ∘ L` is sc-Fredholm with the
index of `T`. -/
theorem p1gt_isScFredholm_comp {T : ScOperator E F} (hT : IsScFredholm T) :
    IsScFredholm (T.comp L.toScOperator) ∧ scIndex (T.comp L.toScOperator) = scIndex T := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hu := IsFredholm.hasFiniteIndex hF
  have hv := HasFiniteIndex.equiv (L 0).toLinearEquiv
  have hc := hv.comp_and_linIndex hu
  have e0 : ((T.comp L.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) =
      (T 0 : E 0 →ₗ[ℝ] F 0) ∘ₗ ((L 0).toLinearEquiv : E' 0 →ₗ[ℝ] E 0) := rfl
  have hr : (LinearMap.range ((T.comp L.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) : Set (F 0)) =
      LinearMap.range (T 0 : E 0 →ₗ[ℝ] F 0) := by
    ext y
    simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨L 0 x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(L 0).symm x, by simp⟩
  have hF' : ((T.comp L.toScOperator) 0).IsFredholm := by
    refine isFredholm_of_banach _ ?_ ?_ ?_
    · have := hc.1.finite_ker
      change FiniteDimensional ℝ (LinearMap.ker ((T.comp L.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0))
      rw [e0]; exact this
    · rw [hr]; exact hF.isClosed_range
    · have := hc.1.finite_coker
      change (LinearMap.range ((T.comp L.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0)).CoFG
      rw [e0]; exact this
  refine ⟨isScFredholm_of_isRegularizing hF' fun m e he => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hreg m (L 0 e) he
    refine ⟨(L m).symm y, ?_⟩
    rw [ScIso.symm_toBase_comm, hy]
    exact (L 0).symm_apply_apply e
  · change linIndex ((T.comp L.toScOperator) 0 : E' 0 →ₗ[ℝ] F 0) = linIndex (T 0 : E 0 →ₗ[ℝ] F 0)
    rw [e0, hc.2, linIndex_equiv, zero_add]

include hU in
/-- **Proposition 4.7 passes to `f ∘ L₀`.** -/
theorem p1gt_prop_4_7 (h : Prop_4_7 U f) : Prop_4_7 (L 0 ⁻¹' U) (f ∘ L 0) := by
  refine ⟨p1gt_isScSmooth L hU h.1, fun m x hx hfx => ?_⟩
  obtain ⟨z, hz⟩ := h.2 m (L m x) ((p1gt_mem_lvlSet L).1 hx)
    (by rw [L.toBase_comm]; exact hfx)
  refine ⟨(L (m + 1)).symm z, ?_⟩
  rw [L.symm_toBase_comm, hz, L.toBase_comm, ContinuousLinearEquiv.symm_apply_apply]

theorem p1gt_isScSubspace {A : Submodule ℝ (E 0)} (h : E.IsScSubspace A) :
    E'.IsScSubspace (A.comap (p1gtLin L)) := by
  refine ⟨h.1.preimage (L 0).continuous, fun m x hx => ?_⟩
  have h1 := h.2 m ((p1gt_mem_levelSub L).1 hx)
  have h2 := map_mem_closure (L m).symm.continuous h1 (t := E'.levelSub (A.comap (p1gtLin L)) m ∩
    E'.smoothLvl m) fun y hy => ⟨(p1gt_mem_levelSub L).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy.1), (p1gt_mem_smoothLvl L).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy.2)⟩
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h2

theorem p1gt_isScSplitting {A H : Submodule ℝ (E 0)} (h : E.IsScSplitting A H) :
    E'.IsScSplitting (A.comap (p1gtLin L)) (H.comap (p1gtLin L)) := by
  refine ⟨p1gt_isScSubspace L h.1, p1gt_isScSubspace L h.2.1, fun m => ?_⟩
  have hc := h.2.2 m
  constructor
  · rw [Submodule.disjoint_def]
    intro x hA hH
    have := Submodule.disjoint_def.1 hc.disjoint _ ((p1gt_mem_levelSub L).1 hA)
      ((p1gt_mem_levelSub L).1 hH)
    exact (L m).map_eq_zero_iff.1 this
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : L m x ∈ E.levelSub A m ⊔ E.levelSub H m := by
      rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    refine Submodule.mem_sup.2 ⟨(L m).symm a, (p1gt_mem_levelSub L).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact ha), (L m).symm b,
      (p1gt_mem_levelSub L).2 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hb), ?_⟩
    rw [← map_add, hab, ContinuousLinearEquiv.symm_apply_apply]

include hU in
/-- **Proposition 4.23 passes to `f ∘ L₀`**, with the splitting pulled back by `L₀`. -/
theorem p1gt_prop_4_23 {A H : Submodule ℝ (E 0)} (hf : IsScSmooth U f)
    (h : Prop_4_23 U f A H hf) (hf' : IsScSmooth (L 0 ⁻¹' U) (f ∘ L 0)) :
    Prop_4_23 (L 0 ⁻¹' U) (f ∘ L 0) (A.comap (p1gtLin L)) (H.comap (p1gtLin L)) hf' := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩
  · rw [p1gt_derivOpAt L hU hf hf' hx hs]
    exact (p1gt_isScFredholm_comp L (h.1.1 _ _ _)).1
  · rw [p1gt_derivOpAt L hU hf hf' hx hs, p1gt_derivOpAt L hU hf hf' hx' hs',
      (p1gt_isScFredholm_comp L (h.1.1 _ _ _)).2, (p1gt_isScFredholm_comp L (h.1.1 _ _ _)).2]
    exact h.1.2 _ _ _ _ _ _
  · obtain ⟨r, hr, hC⟩ := h.2.1 m
    refine ⟨r / (‖(L 0 : E' 0 →L[ℝ] E 0)‖ + 1), by positivity, fun a ha har => ?_⟩
    have hLa : E.toBase m (L m a) ∈ A := by rw [L.toBase_comm]; exact ha
    have hLr : ‖E.toBase m (L m a)‖ < r := by
      rw [L.toBase_comm]; exact p1gt_norm_lt (L 0 : E' 0 →L[ℝ] E 0) har
    have hC' := hC (L m a) hLa hLr
    let Λ : E'.levelSub (H.comap (p1gtLin L)) m →L[ℝ] E.levelSub H m :=
      ((L m : E' m →L[ℝ] E m).comp (Submodule.subtypeL _)).codRestrict (E.levelSub H m)
        fun η => (p1gt_mem_levelSub L).1 η.2
    have hΛ : ∀ η, ((Λ η : E.levelSub H m) : E m) = L m η := fun _ => rfl
    refine (hC'.comp Λ.contDiff.contDiffOn fun η hη => ?_).congr fun η _ => ?_
    · change L m a + ((Λ η : E.levelSub H m) : E m) ∈ E.lvlSet U m
      rw [hΛ, ← map_add]
      exact (p1gt_mem_lvlSet L).1 hη
    · rw [Function.comp_apply, hΛ, p1gt_levelMap, map_add]
  · intro K hK hKH hKs m p p₀ hh y z hp hp₀ hpt hH hhb hD hy hz
    obtain ⟨M, hM⟩ := hhb
    have hKm : K.map (p1gtLin L) ≤ E.smooth := by
      rintro _ ⟨x, hx, rfl⟩
      exact (p1gt_mem_smooth L).1 (hKs hx)
    have hpA : ∀ j, E.toBase (m + 1) (L (m + 1) (p j)) ∈ A ⊔ K.map (p1gtLin L) := by
      intro j
      rw [L.toBase_comm]
      have h1 := Submodule.mem_map_of_mem (f := p1gtLin L) (hp j).1
      rw [Submodule.map_sup] at h1
      exact SetLike.le_def.1 (sup_le_sup_right (Submodule.map_comap_le _ _) _) h1
    have hpt' : Tendsto (fun j => E.incl m (L (m + 1) (p j))) atTop (𝓝 (L m p₀)) := by
      refine ((L m).continuous.tendsto p₀ |>.comp hpt).congr fun j => ?_
      simp only [Function.comp_apply]
      exact (L.incl_comm m (p j)).symm
    have hD' : ∀ j, levelDeriv (scDeriv U f) m (L (m + 1) (p j)) (L m (hh j)) =
        y j + F.incl m (z j) := by
      intro j
      rw [← hD j, p1gt_levelDeriv L hU hf.isSc1 (hp j).2]
      rfl
    obtain ⟨h₀, φ, hφ, hlim⟩ := h.2.2 (K.map (p1gtLin L)) inferInstance
      (Submodule.map_le_iff_le_comap.2 hKH) hKm m (fun j => L (m + 1) (p j)) (L m p₀)
      (fun j => L m (hh j)) y z (fun j => ⟨hpA j, (p1gt_mem_lvlSet L).1 (hp j).2⟩)
      (by rw [L.toBase_comm]; exact hp₀) hpt' (fun j => (p1gt_mem_levelSub L).1 (hH j))
      ⟨‖(L m : E' m →L[ℝ] E m)‖ * M, fun j => ((L m : E' m →L[ℝ] E m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))⟩ hD' hy hz
    refine ⟨(L m).symm h₀, φ, hφ, ?_⟩
    refine (((L m).symm.continuous.tendsto h₀).comp hlim).congr fun j => ?_
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]

include hU in
/-- **Proposition 4.25 passes to `f ∘ L₀`**, with the splitting pulled back by `L₀`. -/
theorem p1gt_prop_4_25 {A H : Submodule ℝ (E 0)} (hf : IsSc1 U f) (h : Prop_4_25 U f A H) :
    Prop_4_25 (L 0 ⁻¹' U) (f ∘ L 0) (A.comap (p1gtLin L)) (H.comap (p1gtLin L)) := by
  intro m lam hlam
  set cL := ‖(L m : E' m →L[ℝ] E m)‖ + 1 with hcL
  have hcL0 : 0 < cL := by positivity
  obtain ⟨r, hr, hest⟩ := h m (lam / cL) (div_pos hlam hcL0)
  refine ⟨min (r / (‖(L 0 : E' 0 →L[ℝ] E 0)‖ + 1)) (r / cL), by positivity,
    fun a ha har haU η hη hηr haηU hh hhH => ?_⟩
  have h1 := hest (L (m + 1) a) (by rw [L.toBase_comm]; exact ha)
    (by rw [L.toBase_comm]; exact p1gt_norm_lt _ (lt_of_lt_of_le har (min_le_left _ _)))
    ((p1gt_mem_lvlSet L).1 haU) (L (m + 1) η) ((p1gt_mem_levelSub L).1 hη)
    (by rw [L.incl_comm]; exact p1gt_norm_lt _ (lt_of_lt_of_le hηr (min_le_right _ _)))
    (by rw [← map_add]; exact (p1gt_mem_lvlSet L).1 haηU) (L m hh)
    ((p1gt_mem_levelSub L).1 hhH)
  rw [p1gt_levelDeriv L hU hf haU, p1gt_levelDeriv L hU hf haηU, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_add]
  calc _ ≤ lam / cL * ‖L m hh‖ := h1
    _ ≤ lam / cL * (cL * ‖hh‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_pos hlam hcL0).le
        calc ‖L m hh‖ ≤ ‖(L m : E' m →L[ℝ] E m)‖ * ‖hh‖ := (L m : E' m →L[ℝ] E m).le_opNorm hh
          _ ≤ cL * ‖hh‖ := by rw [hcL]; nlinarith [norm_nonneg hh]
    _ = lam * ‖hh‖ := by field_simp

end Iso

/-! ## 2. Parameter domains -/

section Par

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  (ℓ : V' ≃L[ℝ] V) {W W' : ScBanach} (ι : ScIso W' W)

/-- **The sc-isomorphism `ℓ ⊕ ι : V' ⊕ W' → V ⊕ W`.** -/
def p1gtPar : ScIso (parDom V' W') (parDom V W) where
  lvl m := ContinuousLinearEquiv.prodCongr ℓ (ι m)
  incl_comm m x := by exact Prod.ext rfl (ι.incl_comm m x.2)

@[simp] lemma p1gtPar_apply (m : ℕ) (x : (parDom V' W') m) :
    p1gtPar ℓ ι m x = (ℓ x.1, ι m x.2) := rfl

variable (hℓ : ∀ a, ‖ℓ a‖ = ‖a‖)

/-- **The family `a' ↦ Φ_{ℓ a'}`** on `V'`, for a norm-preserving `ℓ`. -/
def p1gtFam (Φ : P1FibFam V) : P1FibFam V' where
  X := Φ.X
  r := Φ.r
  r_pos := Φ.r_pos
  P a := Φ.P (ℓ a)
  smooth := by
    refine IsScSmooth.comp isScDomain_parU isScDomain_parU Φ.smooth
      ((p1gtPar ℓ (ScIso.refl Φ.X)).toScOperator.isScSmooth isScDomain_parU) fun p hp => ?_
    change ‖ℓ p.1‖ < Φ.r
    rw [hℓ]; exact hp
  idem a ha x := Φ.idem (ℓ a) (by rw [hℓ]; exact ha) x
  zero x := by rw [map_zero]; exact Φ.zero x

@[simp] lemma p1gtFam_P (Φ : P1FibFam V) (a : V') : (p1gtFam ℓ hℓ Φ).P a = Φ.P (ℓ a) := rfl

variable {Φ : P1FibFam V} {O : Set ((parDom V W) 0)} {O' : Set ((parDom V' W') 0)}
  (DB : P1BgBase O Φ) (DB' : P1BgBase O' (p1gtFam ℓ hℓ Φ))

/-- **`P1BgPoint` under the change of coordinates `ℓ ⊕ ι`**: if the base retractions are
conjugated by `L = ℓ ⊕ ι` (`U' = L₀⁻¹(U)` and `L₀ ∘ r' = r ∘ L₀` on `U'`), then `P1BgPoint` for
`g` at `L₀ e'` gives `P1BgPoint` for `g ∘ L₀` at `e'`. -/
theorem p1gt_point {g : (parDom V W) 0 → Φ.X 0}
    (hU : ∀ y, y ∈ DB'.r.U ↔ p1gtPar ℓ ι 0 y ∈ DB.r.U)
    (hr : ∀ y ∈ DB'.r.U, p1gtPar ℓ ι 0 (DB'.r y) = DB.r (p1gtPar ℓ ι 0 y))
    (hg : IsScSmooth DB.r.U g) {e' : (parDom V' W') 0} (he' : e' ∈ (parDom V' W').smooth)
    (heU : e' ∈ DB'.r.U) (h : P1BgPoint DB g (p1gtPar ℓ ι 0 e')) :
    P1BgPoint DB' (g ∘ p1gtPar ℓ ι 0) e' := by
  have he : p1gtPar ℓ ι 0 e' ∈ (parDom V W).smooth := (p1gt_mem_smooth _).1 he'
  have hU1o : IsOpen ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U) :=
    DB.isOpen.preimage (continuous_id.add continuous_const)
  have hU1 : (fun v => v + e') ⁻¹' DB'.r.U =
      p1gtPar ℓ ι 0 ⁻¹' ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U) := by
    ext v
    simp only [mem_preimage]
    rw [hU, map_add]
  have h0 : (0 : (parDom V' W') 1) ∈ (parDom V' W').lvlSet
      (p1gtPar ℓ ι 0 ⁻¹' ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U)) 1 := by
    change p1gtPar ℓ ι 0 ((parDom V' W').toBase 1 0) + p1gtPar ℓ ι 0 e' ∈ DB.r.U
    rw [map_zero, map_zero, zero_add]
    exact (hU e').1 heU
  obtain ⟨hfix, hker, hcoord⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [((p1gtPar ℓ ι 0).continuous.tendsto e').eventually hfix] with y hy hyU hP
    have h1 := hy ((hU y).1 hyU) hP
    apply (p1gtPar ℓ ι 0).injective
    rw [hr y hyU, h1]
  · rw [hU1]
    have hD := DB.r.isScDomain
    have hD' := DB'.r.isScDomain
    have hρ : IsScSmooth ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U)
        (fun w => DB.r (w + p1gtPar ℓ ι 0 e') - p1gtPar ℓ ι 0 e') :=
      p1b4_isScSmooth_transl DB.isOpen he (f := fun x => DB.r x - p1gtPar ℓ ι 0 e')
        (IsScSmooth.comp hD hD (isScSmooth_sub_const he hD) DB.r.isScSmooth DB.r.mapsTo)
    have hρ' : IsScSmooth ((fun v => v + e') ⁻¹' DB'.r.U) (fun v => DB'.r (v + e') - e') :=
      p1b4_isScSmooth_transl DB'.isOpen he' (f := fun x => DB'.r x - e')
        (IsScSmooth.comp hD' hD' (isScSmooth_sub_const he' hD') DB'.r.isScSmooth DB'.r.mapsTo)
    rw [hU1] at hρ'
    have hσ : IsScSmooth ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U)
        (fun w => g (w + p1gtPar ℓ ι 0 e') -
          Φ.P (w + p1gtPar ℓ ι 0 e').1 0 (g (w + p1gtPar ℓ ι 0 e'))) :=
      p1b4_isScSmooth_transl DB.isOpen he (p1bg_fill_smooth (D := DB) hg)
    have hc : ∀ v ∈ p1gtPar ℓ ι 0 ⁻¹' ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U),
        p1gtPar ℓ ι 0 (DB'.r (v + e') - e') =
          DB.r (p1gtPar ℓ ι 0 v + p1gtPar ℓ ι 0 e') - p1gtPar ℓ ι 0 e' := by
      intro v hv
      have hv' : v + e' ∈ DB'.r.U := by rw [hU, map_add]; exact hv
      rw [map_sub, hr _ hv', map_add]
    have key := p1gt_scDeriv_conj (p1gtPar ℓ ι) hU1o (p1gtPar ℓ ι 0 : _ →L[ℝ] _) hρ.isSc1
      hρ'.isSc1 hc h0
    rw [map_zero] at key
    have hk : LinearMap.ker (scDeriv (p1gtPar ℓ ι 0 ⁻¹' ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹'
          DB.r.U)) (fun v => DB'.r (v + e') - e') (0 : (parDom V' W') 1) :
          (parDom V' W') 0 →ₗ[ℝ] (parDom V' W') 0) =
        (LinearMap.ker (scDeriv ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U)
          (fun w => DB.r (w + p1gtPar ℓ ι 0 e') - p1gtPar ℓ ι 0 e') (0 : (parDom V W) 1) :
          (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0)).comap (p1gtLin (p1gtPar ℓ ι)) := by
      ext v
      have := congrArg (fun T => T v) key
      simp only [ContinuousLinearMap.comp_apply] at this
      simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      rw [← this]
      exact ((p1gtPar ℓ ι 0).map_eq_zero_iff).symm
    obtain ⟨Ψ, hΨ⟩ := hker
    refine ⟨(ContinuousLinearEquiv.ofEq _ _ hk).trans
      (((p1gtPar ℓ ι 0).ofSubmodule' _).trans Ψ), fun v => ?_⟩
    refine (hΨ _).trans ?_
    symm
    refine (congrArg (fun T => T v) (p1gt_scDeriv_of_eq (p1gtPar ℓ ι) hU1o hσ.isSc1
      (fun v => ?_) h0)).trans ?_
    · change g (p1gtPar ℓ ι 0 (v + e')) - Φ.P (ℓ (v + e').1) 0 (g (p1gtPar ℓ ι 0 (v + e'))) =
        g (p1gtPar ℓ ι 0 v + p1gtPar ℓ ι 0 e') -
          Φ.P (p1gtPar ℓ ι 0 v + p1gtPar ℓ ι 0 e').1 0 (g (p1gtPar ℓ ι 0 v + p1gtPar ℓ ι 0 e'))
      rw [map_add (p1gtPar ℓ ι 0) v e', Prod.fst_add, map_add ℓ]
      rfl
    · simp only [map_zero]
      rfl
  · obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB, hAB, hXH, hkerB⟩ := hcoord
    have hfun : (fun v => (@Function.comp _ _ ((p1gtFam ℓ hℓ Φ).X 0) g (p1gtPar ℓ ι 0)) (v + e')) =
        (fun w => g (w + p1gtPar ℓ ι 0 e')) ∘ p1gtPar ℓ ι 0 := by
      funext v
      change g (p1gtPar ℓ ι 0 (v + e')) = g (p1gtPar ℓ ι 0 v + p1gtPar ℓ ι 0 e')
      rw [map_add]
    rw [hU1, hfun]
    have h47' := p1gt_prop_4_7 (p1gtPar ℓ ι) hU1o h47
    refine ⟨A.comap (p1gtLin (p1gtPar ℓ ι)), H.comap (p1gtLin (p1gtPar ℓ ι)), h47',
      p1gt_prop_4_23 _ hU1o h47.1 h423 h47'.1, p1gt_prop_4_25 _ hU1o h47.1.isSc1 h425,
      p1gt_isScSplitting _ hAH, p1gt_finiteDimensional _ hA, B'.comap (p1gtLin (p1gtPar ℓ ι)),
      X'.comap (p1gtLin (p1gtPar ℓ ι)), p1gt_isScSplitting _ hBX, p1gt_finiteDimensional _ hB,
      Submodule.comap_mono hAB, Submodule.comap_mono hXH, ?_⟩
    intro v hv
    have hv' : scDeriv (p1gtPar ℓ ι 0 ⁻¹' ((fun w => w + p1gtPar ℓ ι 0 e') ⁻¹' DB.r.U))
        ((fun w => g (w + p1gtPar ℓ ι 0 e')) ∘ p1gtPar ℓ ι 0) 0 v = 0 := hv
    rw [p1gt_scDeriv _ hU1o h47.1.isSc1 h0, map_zero] at hv'
    exact hkerB hv'

end Par

end GWMemoir
