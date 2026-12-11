import GWMemoir.P1Mob
import GWMemoir.P1H0
import GWMemoir.NodeQSphere
import GWMemoir.NodeQReg
import GWMemoir.Evaluation
import GWMemoir.SaUnifFam
import GWMemoir.FibreInstance

/-!
# The smooth part of `Z_{0,3}(ℙ¹)` near the Möbius maps: the parameter space and Proposition 3.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1–3.2 (pp. 62–75),
Definition 3.9 and Proposition 3.12 (p. 70), for Theorem 1.12 (p. 9) with genus `0`, three
marked points and `Q = ℙ¹ = S²` (`S2`, `ω = omS2`, `J = jStd`).  The global smooth uniformizer of
the Möbius stratum is

  `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`,   `(p, ξ) ∈ O_sm = Conf₃(S²) × (H₀ ∩ B_r)`,

with `M_p` the Möbius map of `GWMemoir.P1Mob` and `H₀` the sections vanishing at `e₀, e₁, e₂`
(`GWMemoir.P1H0`).  The group is trivial: an isomorphism of `sphere3` fixes `e₀, e₁, e₂` and is
holomorphic, hence the identity (`eq_id_of_fix`).

## What is formalized

* **`p1sm_area_nonneg`**: for any noded surface and any target, if `ω(du v, du (j v)) ≥ 0` at every
  point, then the area `∫_C u*ω` of every component is `≥ 0` (the field `area_nonneg` of a stable
  map): in each chart the integrand is `sign(β) ω(du a, du b) ≥ 0`, `j a = α a + β b`.
  **`p1sm_omS2_tame`**: `ω_x(w, j w) = ‖x × w‖² ≥ 0` on `(S², omS2, jStd)`, so holomorphic maps
  into `S²` have `area ≥ 0` (`p1sm_area_nonneg_of_holo`).
* **`p1MobStableMap p`**: `(sphere3, M_p)` as a stable map of class `(3, d)`;
  `p1sm_sphere3_iso_apply`: every isomorphism of `sphere3` is the identity.
* **The parameter space**: `p1SmB r` (the ball `B_r ⊆ H₀`), `p1SmO r = Conf₃ × B_r` and
  **`p1SmPoly r hr`**: its M-polyfold structure, the product of the manifold `Conf₃(S²)`
  (`p1ConfPoly`) and the retract `B_r` of `H₀`.
* **The maps**: `p1SmEx η = ex_id(η)`, `p1SmU p ξ = M_p ∘ ex_id(ξ)`;
  `p1SmU_eval`: `M_p ∘ ex_id(ξ)` maps `eᵢ` to `pᵢ` for `ξ ∈ H₀`;
  **`p1SmU_injective`**: `M_p ∘ ex_id(ξ) = M_{p'} ∘ ex_id(ξ')` forces `p = p'`, `ξ = ξ'` (no
  smallness needed); **`p1Sm_iso_eq`**: if a domain isomorphism `φ` of `sphere3` satisfies
  `M_{p'} ∘ ex_id(ξ') ∘ φ = M_p ∘ ex_id(ξ)`, then `φ = id`, `p = p'`, `ξ = ξ'` (the content of
  Proposition 3.12 on `O_sm`: injective on objects, full and faithful with trivial isotropy).
* **The Möbius stratum** (`ξ = 0`): `p1MobCat` (the full subcategory of the `p1MobStableMap p`),
  every morphism a unit, and **`p1MobUnif`**: the uniformizer `{1} ⋉ Conf₃ → p1MobCat`,
  `p ↦ (sphere3, M_p)`, fully faithful and injective on objects.

## What remains for `Ψ_sm` on `Conf₃ × (H₀ ∩ B_r)`

The objects `(sphere3, M_p ∘ ex_id(ξ))` for `ξ ≠ 0` are stable maps once two fields are proved:

1. `regular`: `M_p ∘ ex_id(ξ)` is of class `H³_loc` (`IsHlocNear 3`) at every point, for
   `ξ ∈ H^{3,δ₀}_c(S², u*TS²)`.  The disc coordinates of `ξ` are in `H³`; what is missing is
   the chart reading `x ↦ σ(M_p(ex(φ⁻¹x, ξ(φ⁻¹x))))` as an `H³` function: the composition of the
   `H³` disc coordinates with the smooth map `(x, c) ↦ σ ∘ M_p ∘ ex(φ⁻¹ x, Γ c)` (an `H³ ∘ C^∞`
   lemma in two variables on the strip, `SobInvAt`).
2. `area_nonneg`: by `p1sm_area_nonneg` it suffices that `ω(du v, du (j v)) ≥ 0`; for
   `u = M_p ∘ ex_id(ξ)` this holds when `‖∇ξ‖_{C⁰}` is small compared with the conformal factor
   of `dM_p`.  What is missing is a uniform `C¹` bound `‖ξ‖_{C¹} ≤ K ‖ξ‖_{H^{3,δ₀}}` (the library
   has the `C⁰` bound `s2_sup_bound` and a `C¹` representative per disc, `exists_C1_rep`, without
   a uniform constant), and the choice of `r` (depending on `p` through the conformal factor of
   `M_p` on `S²`, so `O_sm` is then `{(p, ξ) | ‖ξ‖ < r(p)}`, an open subset of `Conf₃ × H₀`).

With 1 and 2, the category, the functor and the fields `injective_obj`, `full`, `faithful` are
those of `p1MobUnif` with `p1SmU_injective` and `p1Sm_iso_eq` in place of `p1Mob_inj` and
`p1sm_sphere3_iso_apply`; `smooth_smul` is the identity (trivial group).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Area `≥ 0` from pointwise tameness -/

section Area

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

lemma p1sm_sign_mul_nonneg {c x : ℝ} (h : 0 ≤ c * x) : 0 ≤ (SignType.sign c : ℝ) * x := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [sign_neg hc]
    have : x ≤ 0 := by nlinarith
    simp only [SignType.coe_neg, SignType.coe_one]
    linarith
  · rw [hc, sign_zero]; simp
  · rw [sign_pos hc]
    have : 0 ≤ x := by nlinarith
    simp only [SignType.coe_one, one_mul]
    exact this

/-- `w = w₀ e₀ + w₁ e₁` in `ℝ²`. -/
lemma p1sm_E2_decomp (w : E2) :
    w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- **Area `≥ 0` from pointwise tameness**: if `ω(du v, du (j v)) ≥ 0` for all `y` and `v`, then
`∫_C u*ω ≥ 0` for every component `C`. -/
theorem p1sm_area_nonneg {m : ℕ} (X : NodalSurface m) (om : SymplecticForm E Q) (u : X.S → Q)
    (h : ∀ y v, 0 ≤ om.form (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y (X.j.J y v))) (x : X.S) : 0 ≤ X.area om u x := by
  unfold NodalSurface.area NodalSurface.surfaceIntegral
  dsimp only
  set ρ := (SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E2) X.S).choose
  refine finsum_nonneg fun i => ?_
  unfold NodalSurface.chartIntegral
  refine setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet fun y hy => ?_
  dsimp only
  set z := (extChartAt 𝓘(ℝ, E2) i).symm y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E2) i).source := (extChartAt 𝓘(ℝ, E2) i).map_target hy
  set T := tangentCoordChange 𝓘(ℝ, E2) i z z
  set Ti := tangentCoordChange 𝓘(ℝ, E2) z i z
  have hTTi : ∀ w, T (Ti w) = w := fun w => by
    rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := z) (x := i) (y := z) (z := z)
      ⟨⟨mem_extChartAt_source z, hz⟩, mem_extChartAt_source z⟩,
      tangentCoordChange_self (mem_extChartAt_source z)]
  set a := T (EuclideanSpace.single 0 1)
  set b := T (EuclideanSpace.single 1 1)
  set c := Ti (X.j.J z a)
  have hja : X.j.J z a = c 0 • a + c 1 • b := by
    rw [← hTTi (X.j.J z a), p1sm_E2_decomp (Ti (X.j.J z a)), map_add, map_smul, map_smul]
  set D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z
  have hB : 0 ≤ om.form (u z) (D a) (D (X.j.J z a)) := h z a
  rw [hja, map_add, map_smul, map_smul, map_add, map_smul, map_smul] at hB
  have haa : om.form (u z) (D a) (D a) = 0 := by
    have := om.antisymm (u z) (D a) (D a); linarith
  rw [haa, smul_zero, zero_add, smul_eq_mul] at hB
  have hρ : 0 ≤ ρ i z := ρ.nonneg i z
  have key : 0 ≤ (SignType.sign (c 1) : ℝ) * om.form (u z) (D a) (D b) :=
    p1sm_sign_mul_nonneg hB
  change 0 ≤ (SignType.sign (c 1) : ℝ) * (ρ i z • (connectedComponent x).indicator
    (fun y => (om.form (u y)).bilinearComp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)) z) a b
  by_cases hzc : z ∈ connectedComponent x
  · rw [Set.indicator_of_mem hzc]
    simp only [_root_.smul_apply, smul_eq_mul]
    have : (SignType.sign (c 1) : ℝ) * (ρ i z * om.form (u z) (D a) (D b)) =
        ρ i z * ((SignType.sign (c 1) : ℝ) * om.form (u z) (D a) (D b)) := by ring
    change 0 ≤ (SignType.sign (c 1) : ℝ) * (ρ i z * om.form (u z) (D a) (D b))
    rw [this]
    exact mul_nonneg hρ key
  · rw [Set.indicator_of_notMem hzc]
    simp

end Area

/-- **`ω_x(w, j w) = ‖x × w‖² ≥ 0`** on `(S², omS2, jStd)`. -/
theorem p1sm_omS2_tame (x : S2) (w : E2) : 0 ≤ omS2.form x w (jStdMap x w) := by
  change 0 ≤ omS2Map x w (jStdMap x w)
  rw [omS2Map_apply, jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp x (inner_crossL_self _ _)]
  exact real_inner_self_nonneg

/-- **Holomorphic maps into `(S², jStd)` have area `≥ 0`.** -/
theorem p1sm_area_nonneg_of_holo {m : ℕ} (X : NodalSurface m) (u : X.S → S2)
    (hu : ∀ y v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y (X.j.J y v) =
      jStdMap (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v)) (x : X.S) : 0 ≤ X.area omS2 u x :=
  p1sm_area_nonneg X omS2 u (fun y v => by
    convert p1sm_omS2_tame (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y v) using 2
    exact congrArg _ (hu y v)) x

/-! ## 2. The Möbius maps as stable maps -/

/-- **Every isomorphism of `sphere3` is the identity** (it fixes `e₀, e₁, e₂`). -/
theorem p1sm_sphere3_iso_apply (f : sphere3.Iso sphere3) (y : S2) : f.φ y = y :=
  eq_id_of_fix (ψ := f.φ) f.marked f.holo y

/-- **`(sphere3, M_p)` as a stable map of class `(3, d)`**: smooth, hence `H³_loc`
(`nodeQ_isHlocNear`), holomorphic, hence of area `≥ 0`, on the stable domain `sphere3`. -/
def p1MobStableMap (p : p1Conf3) (d : ℝ) : StableMap omS2 3 3 d where
  dom := sphere3
  u := p1Mob p
  continuous := (contMDiff_p1Mob_left p).continuous
  nodal q hq := absurd hq (Set.notMem_empty q)
  regular x _ := nodeQ_isHlocNear sphere3 sphere3_chartsOnto (contMDiff_p1Mob_left p) 3 x
  matching _ _ h := absurd h (Set.notMem_empty _)
  area_nonneg := p1sm_area_nonneg_of_holo sphere3 (p1Mob p) fun y v => (p1Mob_holo p y v).symm
  stable y h := absurd h (sphere3_not_unstable y)

lemma p1MobStableMap_u (p : p1Conf3) (d : ℝ) : (p1MobStableMap p d).u = p1Mob p := rfl

/-- An isomorphism `(sphere3, M_p) → (sphere3, M_{p'})` forces `p = p'`. -/
theorem p1MobStableMap_of_iso {p p' : p1Conf3} {d : ℝ}
    (f : (p1MobStableMap p d).Iso (p1MobStableMap p' d)) : p = p' :=
  p1Mob_inj fun y => by
    have h := f.comm y
    rw [show f.φ.φ y = y from p1sm_sphere3_iso_apply f.φ y] at h
    exact h.symm

/-- Two isomorphisms of Möbius stable maps are equal (both are the identity). -/
theorem p1MobStableMap_iso_eq {p p' : p1Conf3} {d : ℝ}
    (f g : (p1MobStableMap p d).Iso (p1MobStableMap p' d)) : f = g :=
  StableMap.Iso.ext fun z =>
    (p1sm_sphere3_iso_apply f.φ (@id S2 z)).trans (p1sm_sphere3_iso_apply g.φ (@id S2 z)).symm

/-! ## 3. The parameter space `Conf₃ × (H₀ ∩ B_r)` -/

section Par

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `Conf₃(S²)` as a finite-dimensional M-polyfold (`manifoldMPolyfold`). -/
abbrev p1ConfPoly : MPolyfold p1Conf3 := manifoldMPolyfold p1I3 p1Conf3 (Homeomorph.refl _)

/-- The ball `‖ξ‖ < r` of `H₀`. -/
abbrev p1SmB (r : ℝ) : Set ((p1H0 hA δ h0 hmono) 0) := ball 0 r

lemma p1sm_isScRetract_ball (r : ℝ) :
    IsScRetract (p1H0 hA δ h0 hmono) univ (p1SmB hA δ h0 hmono r) :=
  (show IsRelOpenInQuadrant (p1H0 hA δ h0 hmono) univ (p1SmB hA δ h0 hmono r) from
    ⟨isPartialQuadrant_univ _, p1SmB hA δ h0 hmono r, isOpen_ball, (inter_univ _).symm⟩).isScRetract

/-- **`O_sm = Conf₃(S²) × (H₀ ∩ B_r)`.** -/
abbrev p1SmO (r : ℝ) : Type 1 := p1Conf3 × ULift.{1} (p1SmB hA δ h0 hmono r)

/-- **The M-polyfold `O_sm`**: the product of the manifold `Conf₃(S²)` and the retract `B_r` of
`H₀` (`r > 0`). -/
abbrev p1SmPoly {r : ℝ} (hr : 0 < r) : MPolyfold (p1SmO hA δ h0 hmono r) :=
  p1ConfPoly.prod (saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩)

lemma p1SmO_paracompact {r : ℝ} (hr : 0 < r) : ParacompactSpace (p1SmO hA δ h0 hmono r) :=
  MPolyfold.paracompactSpace_prod p1ConfPoly
    (saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩)

end Par

/-! ## 4. The maps `M_p ∘ ex_id(ξ)` and Proposition 3.12 -/

/-- `ex_id(η)(y) = ex(y, η(y))` (the radial local addition `ncM_localAddition`). -/
def p1SmEx (η : Section E2 sphere3) (y : S2) : S2 := ncM_localAddition.ex ⟨y, η y⟩

lemma p1sm_ex_zero (y : S2) : ncM_localAddition.ex ⟨y, (0 : E2)⟩ = y := by
  apply Subtype.ext
  rw [ncM_localAddition_ex_coe, map_zero, add_zero, p1m_norm, inv_one, one_smul]

/-- `v ↦ ex(y, v)` is injective. -/
lemma p1sm_ex_inj (y : S2) {v v' : E2}
    (h : ncM_localAddition.ex ⟨y, v⟩ = ncM_localAddition.ex ⟨y, v'⟩) : v = v' := by
  have h' := congrArg (fun z : S2 => (z : E3)) h
  simp only [ncM_localAddition_ex_coe] at h'
  have hi : ∀ w : E2, inner ℝ (y : E3) ((y : E3) + incD y w) = 1 := fun w => by
    rw [inner_add_right, inner_incD, add_zero, real_inner_self_eq_norm_sq, p1m_norm]; norm_num
  have hpos : ∀ w : E2, (y : E3) + incD y w ≠ 0 := fun w h0 => by
    have := hi w; rw [h0, inner_zero_right] at this; norm_num at this
  have hk := congrArg (inner ℝ (y : E3)) h'
  simp only [inner_smul_right, hi, mul_one] at hk
  have hn : ‖(y : E3) + incD y v‖ = ‖(y : E3) + incD y v'‖ := inv_inj.1 hk
  rw [hn] at h'
  have hn0 : ‖(y : E3) + incD y v'‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hpos v'))
  have h2 := smul_right_injective E3 hn0 h'
  have h3 : incD y v = incD y v' := add_left_cancel h2
  rw [← retrD_incD y v, h3, retrD_incD]

section Maps

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)`**, `ξ ∈ H₀` read through its continuous representative. -/
def p1SmU (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) : S2 → S2 :=
  p1Mob p ∘ p1SmEx (p1H0Sec hA δ h0 hmono ξ.1)

/-- The continuous section of `ξ ∈ H₀` vanishes at `eᵢ`. -/
lemma p1sm_sec_pt (ξ : (p1H0 hA δ h0 hmono) 0) (i : Fin 3) :
    p1H0Sec hA δ h0 hmono ξ.1 (pt i) = 0 := by
  have h := ξ.2
  change p1H0EvL hA δ h0 hmono ξ.1 = 0 at h
  exact congrFun h i

/-- **`M_p ∘ ex_id(ξ)` maps `eᵢ` to `pᵢ`** for `ξ ∈ H₀`. -/
theorem p1SmU_eval (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) (i : Fin 3) :
    p1SmU hA δ h0 hmono p ξ (pt i) = p1Pt p i := by
  simp only [p1SmU, Function.comp_apply, p1SmEx, p1sm_sec_pt, p1sm_ex_zero, p1Mob_eval]

/-- At `ξ = 0`, `M_p ∘ ex_id(0) = M_p`. -/
theorem p1SmU_zero (p : p1Conf3) : p1SmU hA δ h0 hmono p 0 = p1Mob p := by
  have h0' : p1H0Sec hA δ h0 hmono (0 : (p1H0 hA δ h0 hmono) 0).1 = 0 :=
    p1H0Sec_eq hA δ h0 hmono isContSection_zero isRep_zero
  funext y
  simp only [p1SmU, Function.comp_apply, p1SmEx, h0']
  rw [show (0 : Section E2 sphere3) y = 0 from rfl, p1sm_ex_zero]

/-- **`Ψ_sm` is injective**: `M_p ∘ ex_id(ξ) = M_{p'} ∘ ex_id(ξ')` forces `p = p'` and `ξ = ξ'`. -/
theorem p1SmU_injective {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0}
    (h : p1SmU hA δ h0 hmono p ξ = p1SmU hA δ h0 hmono p' ξ') : p = p' ∧ ξ = ξ' := by
  have hpt : ∀ i, p1Pt p i = p1Pt p' i := fun i => by
    rw [← p1SmU_eval hA δ h0 hmono p ξ i, ← p1SmU_eval hA δ h0 hmono p' ξ' i, h]
  have hp : p = p' := Subtype.ext (Prod.ext (hpt 0) (Prod.ext (hpt 1) (hpt 2)))
  subst hp
  refine ⟨rfl, ?_⟩
  have hη : p1H0Sec hA δ h0 hmono ξ.1 = p1H0Sec hA δ h0 hmono ξ'.1 := funext fun y =>
    p1sm_ex_inj y (p1Mob_injective p (congrFun h y))
  have hr := (p1H0Sec_spec hA δ h0 hmono ξ.1).2
  have hr' := (p1H0Sec_spec hA δ h0 hmono ξ'.1).2
  rw [hη] at hr
  exact Subtype.ext (Subtype.ext (secRep_unique hr hr'))

/-- **Proposition 3.12 on `O_sm`, at the level of maps**: if a domain isomorphism `φ` of
`sphere3` satisfies `M_{p'} ∘ ex_id(ξ') ∘ φ = M_p ∘ ex_id(ξ)`, then `φ = id`, `p = p'` and
`ξ = ξ'`.  So `Ψ_sm` is injective on objects, and full and faithful with trivial isotropy. -/
theorem p1Sm_iso_eq {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0} (f : sphere3.Iso sphere3)
    (hf : ∀ y, p1SmU hA δ h0 hmono p' ξ' (f.φ y) = p1SmU hA δ h0 hmono p ξ y) :
    (∀ y, f.φ y = y) ∧ p = p' ∧ ξ = ξ' := by
  have hid := p1sm_sphere3_iso_apply f
  refine ⟨hid, ?_⟩
  have h : p1SmU hA δ h0 hmono p ξ = p1SmU hA δ h0 hmono p' ξ' := funext fun y => by
    rw [← hf y, hid]
  exact p1SmU_injective hA δ h0 hmono h

end Maps

/-! ## 5. The Möbius stratum: category and uniformizer -/

section MobCat

variable (d : ℝ)

/-- The Möbius stable maps `(sphere3, M_p)`, `p ∈ Conf₃(S²)`. -/
def p1MobOb : Set (StableMap omS2 3 3 d) := range fun p : p1Conf3 => p1MobStableMap p d

lemma p1MobOb_finite : ∀ α ∈ p1MobOb d, ∀ β ∈ p1MobOb d, Finite (StableMap.Iso α β) := by
  rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
  have : Subsingleton ((p1MobStableMap p d).Iso (p1MobStableMap p' d)) :=
    ⟨p1MobStableMap_iso_eq⟩
  exact Finite.of_subsingleton

/-- **The full subcategory of the Möbius maps** `(sphere3, M_p)`. -/
abbrev p1MobCat : GroupoidalCategory.{1} := gwSub (p1MobOb d) (p1MobOb_finite d)

/-- The object `(sphere3, M_p)`. -/
def p1MobObj (p : ULift.{1} p1Conf3) : (p1MobCat d).Obj := ⟨p1MobStableMap p.down d, p.down, rfl⟩

variable {d}

theorem p1MobObj_injective : Injective (p1MobObj d) := by
  intro p p' h
  have h1 : p1MobStableMap p.down d = p1MobStableMap p'.down d := congrArg Subtype.val h
  have f : (p1MobStableMap p.down d).Iso (p1MobStableMap p'.down d) :=
    h1 ▸ StableMap.Iso.refl _
  exact ULift.ext _ _ (p1MobStableMap_of_iso f)

theorem exists_p1MobObj (a : (p1MobCat d).Obj) : ∃ p, p1MobObj d p = a := by
  obtain ⟨_, p, rfl⟩ := a
  exact ⟨ULift.up p, rfl⟩

/-- **Every morphism of `p1MobCat` is a unit.** -/
theorem p1MobCat_mor_eq_unit (φ : (p1MobCat d).Mor) :
    φ = (p1MobCat d).toGroupoidStr.unit ((p1MobCat d).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, β, f⟩, hα, hβ⟩ := φ
  obtain ⟨p, hp⟩ := hα
  obtain ⟨p', hp'⟩ := hβ
  change p1MobStableMap p d = α at hp
  change p1MobStableMap p' d = β at hp'
  subst hp
  have hb : β = p1MobStableMap p d := by
    subst hp'
    rw [p1MobStableMap_of_iso f]
  subst hb
  have hf : f = StableMap.Iso.refl _ := p1MobStableMap_iso_eq _ _
  subst hf
  rfl

theorem p1MobCat_src_eq_tgt (φ : (p1MobCat d).Mor) :
    (p1MobCat d).toGroupoidStr.src φ = (p1MobCat d).toGroupoidStr.tgt φ := by
  conv_rhs => rw [p1MobCat_mor_eq_unit φ]
  exact ((p1MobCat d).toGroupoidStr.tgt_unit _).symm

variable (d)

/-- `Conf₃(S²)` on `ULift`, as an M-polyfold. -/
abbrev p1MobPoly : MPolyfold (ULift.{1} p1Conf3) :=
  manifoldMPolyfold p1I3 p1Conf3 Homeomorph.ulift

/-- The trivial action of `{1}` on `Conf₃(S²)`. -/
@[instance_reducible] def p1MobAct : MulAction PUnit.{2} (ULift.{1} p1Conf3) where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The functor `{1} ⋉ Conf₃ → p1MobCat`, `p ↦ (sphere3, M_p)`, every morphism to a unit. -/
def p1MobFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} p1Conf3) _ p1MobAct)
    (p1MobCat d).toGroupoidStr :=
  letI := p1MobAct
  { obj := fun z => p1MobObj d z
    mor := fun p => (p1MobCat d).toGroupoidStr.unit (p1MobObj d p.2)
    src_mor := fun _ => (p1MobCat d).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (p1MobCat d).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (p1MobCat d).toGroupoidStr.unit (p1MobObj d y.2) =
        (p1MobCat d).toGroupoidStr.comp ((p1MobCat d).toGroupoidStr.unit
          (p1MobObj d x.2)) ((p1MobCat d).toGroupoidStr.unit (p1MobObj d y.2))
      rw [h']
      exact ((p1MobCat d).toGroupoidStr.unit_comp_of_eq
        ((p1MobCat d).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

/-- **The uniformizer of the Möbius stratum** (Proposition 3.12 at `ξ = 0`): `O = Conf₃(S²)`,
`G = {1}`, `Ψ(p) = (sphere3, M_p)`; fully faithful and injective on objects. -/
def p1MobUnif : (p1MobCat d).Uniformizer where
  O := ULift.{1} p1Conf3
  P := p1MobPoly
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := p1MobAct
  smooth_smul _ := p1MobPoly.isScSmoothMap_id
  functor := p1MobFunctor d
  injective_obj z z' h := p1MobObj_injective h
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun z z' φ hs ht => ?_
    have hz : z = z' := p1MobObj_injective
      (hs.symm.trans ((p1MobCat_src_eq_tgt φ).trans ht))
    subst hz
    refine ⟨(PUnit.unit, z), rfl, rfl, ?_⟩
    change (p1MobCat d).toGroupoidStr.unit (p1MobObj d z) = φ
    rw [p1MobCat_mor_eq_unit φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem p1MobUnif_surjective (a : (p1MobCat d).Obj) :
    ∃ z : (p1MobUnif d).O, (p1MobUnif d).obj z = a :=
  exists_p1MobObj a

end MobCat

end GWMemoir
