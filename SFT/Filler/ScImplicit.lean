import SFT.Orbit.FamilyTools
import SFT.Orbit.ParamCompositionOpen

/-!
# A fixed point which depends sc-smoothly on a parameter

`Λ(x, t)` is an sc-smooth function on `{(x, t) | x ∈ U, |t| < η} ⊂ E ⊕ ℝ`, with values in `ℝ`, and a contraction in `t` with the constant `1/2`.
If `d(x)` is the fixed point, then `d : U → ℝ` is sc-smooth: **`isScSmooth_fixedPoint`**.  This is the implicit function theorem for one
real unknown; no inverse function theorem in the sc-calculus is needed.

The proof is by induction on the order `n` of `sc^n`: the derivative is `Dd(x) y = (1 - ∂_tΛ)⁻¹ D_xΛ(x, d(x)) y`, so the tangent map of `d` is a smooth function
of `d` and of the tangent map of `Λ` at `((x, d(x)), (y, 0))` and at `((x, d(x)), (0, 1))`.

It is used for the phase in the third coretraction near a periodic orbit (Fish–Hofer, *Polyfold and SFT Notes II*, Definition 3.43, with a linear condition).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology Asymptotics
open Polyfold

noncomputable section

namespace SFT.Filler

section Fix

variable {E : ScBanach} {U : Set (E 0)} {η : ℝ}

/-- `E ⊕ ℝ`. -/
abbrev exSc (E : ScBanach) : ScBanach := E.prod (ScBanach.const ℝ)

/-- `{(x, t) | x ∈ U, |t| < η}`. -/
def exDom (U : Set (E 0)) (η : ℝ) : Set ((exSc E) 0) := {z | z.1 ∈ U ∧ |(z.2 : ℝ)| < η}

lemma isOpen_exDom (hU : IsOpen U) : IsOpen (exDom U η) :=
  (hU.preimage continuous_fst).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

variable {Λ : E 0 × ℝ → ℝ} {d : E 0 → ℝ}

/-- `d(x)` is a fixed point of the contraction `Λ(x, ·)`. -/
structure IsFix (U : Set (E 0)) (η : ℝ) (Λ : E 0 × ℝ → ℝ) (d : E 0 → ℝ) : Prop where
  lip : ∀ x ∈ U, ∀ t t' : ℝ, |t| < η → |t'| < η → |Λ (x, t) - Λ (x, t')| ≤ 1 / 2 * |t - t'|
  small : ∀ x ∈ U, |d x| < η
  fix : ∀ x ∈ U, Λ (x, d x) = d x

variable (h : IsFix U η Λ d) (hU : IsOpen U)

include h in
lemma IsFix.mem {x : E 0} (hx : x ∈ U) : ((x, d x) : (exSc E) 0) ∈ exDom U η := ⟨hx, h.small x hx⟩

include h hU in
/-- The fixed point is continuous. -/
lemma IsFix.continuousOn (hc : ContinuousOn Λ {z | z.1 ∈ U ∧ |z.2| < η}) : ContinuousOn d U := fun x hx => by
  have h1 : ContinuousWithinAt (fun x' => Λ (x', d x)) U x :=
    ContinuousWithinAt.comp (f := fun x' : E 0 => (x', d x)) (t := {z | z.1 ∈ U ∧ |z.2| < η}) (hc (x, d x) ⟨hx, h.small x hx⟩)
      (continuous_id.prodMk continuous_const).continuousWithinAt fun x' hx' => ⟨hx', h.small x hx⟩
  have h2 : Tendsto (fun x' => 2 * |Λ (x', d x) - Λ (x, d x)|) (𝓝[U] x) (𝓝 0) := by
    have := ((h1.tendsto.sub_const (Λ (x, d x))).abs).const_mul 2
    simpa using this
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  have h3 := h.lip x' hx' (d x') (d x) (h.small x' hx') (h.small x hx)
  have h4 : |d x' - d x| ≤ |Λ (x', d x') - Λ (x', d x)| + |Λ (x', d x) - Λ (x, d x)| := by
    calc |d x' - d x| = |Λ (x', d x') - Λ (x, d x)| := by rw [h.fix x' hx', h.fix x hx]
      _ ≤ _ := abs_sub_le _ _ _
  rw [Real.dist_eq]; linarith

variable (U η Λ d) in
/-- `DΛ` at `(x, d(x))`. -/
def fixL (x : E 1) : (exSc E) 0 →L[ℝ] ℝ :=
  scDeriv (E := exSc E) (F := ScBanach.const ℝ) (exDom U η) Λ ((x, d (E.toBase 1 x)) : (exSc E) 1)

variable (U η Λ d) in
/-- The derivative of the fixed point. -/
def fixD (x : E 1) : E 0 →L[ℝ] ℝ :=
  (1 - fixL U η Λ d x ((0 : E 0), (1 : ℝ)))⁻¹ • (fixL U η Λ d x).comp (ContinuousLinearMap.inl ℝ (E 0) ℝ)

variable (hΛ : IsSc1 (E := exSc E) (F := ScBanach.const ℝ) (exDom U η) Λ)

lemma exSc_toBase (x : E 1) (t : ℝ) : (exSc E).toBase 1 ((x, t) : (exSc E) 1) = ((E.toBase 1 x, t) : (exSc E) 0) :=
  (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext rfl (ScBanach.const_toBase ℝ 1 t))

include h hΛ in
/-- `DΛ` at `(x, d(x))` is the derivative on level one. -/
lemma fixL_hasFDerivWithinAt {x : E 1} (hx : E.toBase 1 x ∈ U) :
    HasFDerivWithinAt (fun z : E 1 × ℝ => Λ (E.toBase 1 z.1, z.2)) ((fixL U η Λ d x).comp ((E.toBase 1).prodMap (ContinuousLinearMap.id ℝ ℝ)))
      {z | E.toBase 1 z.1 ∈ U ∧ |z.2| < η} (x, d (E.toBase 1 x)) := by
  have h1 := hΛ.isSc1With_scDeriv.hasFDerivWithinAt ((x, d (E.toBase 1 x)) : (exSc E) 1) (by
    rw [ScBanach.mem_lvlSet, exSc_toBase]; exact h.mem hx)
  have e1 : (Λ ∘ (exSc E).toBase 1 : E 1 × ℝ → ℝ) = fun z : E 1 × ℝ => Λ (E.toBase 1 z.1, z.2) :=
    funext fun z => congrArg Λ (exSc_toBase z.1 z.2)
  have e2 : (exSc E).lvlSet (exDom U η) 1 = {z : E 1 × ℝ | E.toBase 1 z.1 ∈ U ∧ |z.2| < η} := by
    ext z
    rw [ScBanach.mem_lvlSet, exSc_toBase z.1 z.2]; rfl
  have e3 : ((exSc E).toBase 1 : E 1 × ℝ →L[ℝ] E 0 × ℝ) = (E.toBase 1).prodMap (ContinuousLinearMap.id ℝ ℝ) :=
    ContinuousLinearMap.ext fun z => exSc_toBase z.1 z.2
  rw [← e1, ← e2, ← e3]
  exact h1

include h hΛ in
/-- `|∂_tΛ| ≤ 1/2`. -/
lemma abs_fixL_le {x : E 1} (hx : E.toBase 1 x ∈ U) : |fixL U η Λ d x ((0 : E 0), (1 : ℝ))| ≤ 1 / 2 := by
  have h1 := fixL_hasFDerivWithinAt h hΛ hx
  have hI : {t : ℝ | |t| < η} ∈ 𝓝 (d (E.toBase 1 x)) := (isOpen_lt continuous_abs continuous_const).mem_nhds (h.small _ hx)
  have h2 : HasDerivWithinAt (fun t : ℝ => ((x, t) : E 1 × ℝ)) ((0 : E 1), (1 : ℝ)) {t | |t| < η} (d (E.toBase 1 x)) :=
    ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _)).hasDerivWithinAt
  have h3 := (h1.comp_hasDerivWithinAt _ h2 fun t ht => ⟨hx, ht⟩).hasDerivAt hI
  have h4 := h3.le_of_lipschitzOn (C := 1 / 2) hI (LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact (h.lip _ hx t t' ht ht').trans (le_of_eq (by norm_num)))
  have e : ((fixL U η Λ d x).comp ((E.toBase 1).prodMap (ContinuousLinearMap.id ℝ ℝ))) ((0 : E 1), (1 : ℝ)) =
      fixL U η Λ d x ((0 : E 0), (1 : ℝ)) := by
    change fixL U η Λ d x (E.toBase 1 0, (1 : ℝ)) = _
    rw [map_zero]
  rw [e, Real.norm_eq_abs] at h4
  simpa using h4

include h hΛ in
/-- **The derivative of the fixed point** on level one. -/
theorem hasFDerivWithinAt_fix (hc : ContinuousOn d U) {x : E 1} (hx : E.toBase 1 x ∈ U) :
    HasFDerivWithinAt (d ∘ E.toBase 1) ((fixD U η Λ d x).comp (E.toBase 1)) (E.lvlSet U 1) x := by
  set L := fixL U η Λ d x with hL
  set b := L ((0 : E 0), (1 : ℝ)) with hb
  have hb2 : |b| ≤ 1 / 2 := abs_fixL_le h hΛ hx
  have hb3 : 1 / 2 ≤ 1 - b := by linarith [le_abs_self b]
  set l := 𝓝[E.lvlSet U 1] x
  have hd1 : ContinuousWithinAt (d ∘ E.toBase 1) (E.lvlSet U 1) x :=
    ContinuousWithinAt.comp (hc _ hx) (E.toBase 1).continuous.continuousWithinAt fun _ h => h
  have ht : Tendsto (fun x' : E 1 => ((x', d (E.toBase 1 x')) : E 1 × ℝ)) l
      (𝓝[{z | E.toBase 1 z.1 ∈ U ∧ |z.2| < η}] (x, d (E.toBase 1 x))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousWithinAt_id.prodMk hd1), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    exact ⟨hx', h.small _ hx'⟩
  have h1 := ((fixL_hasFDerivWithinAt h hΛ hx).isLittleO).comp_tendsto ht
  have h2 : (fun x' : E 1 => (1 - b) * (d (E.toBase 1 x') - d (E.toBase 1 x)) - L (E.toBase 1 (x' - x), 0)) =o[l]
      fun x' => ((x' - x, d (E.toBase 1 x') - d (E.toBase 1 x)) : E 1 × ℝ) := by
    refine h1.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    have e : L (E.toBase 1 (x' - x), d (E.toBase 1 x') - d (E.toBase 1 x)) =
        L (E.toBase 1 (x' - x), 0) + (d (E.toBase 1 x') - d (E.toBase 1 x)) * b := by
      rw [hb, ← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext ?_ ?_
      · change _ = E.toBase 1 (x' - x) + _ • (0 : E 0)
        rw [smul_zero, add_zero]
      · change _ = (0 : ℝ) + _ • (1 : ℝ)
        rw [smul_eq_mul, mul_one, zero_add]
    change Λ (E.toBase 1 x', d (E.toBase 1 x')) - Λ (E.toBase 1 x, d (E.toBase 1 x)) -
      L (E.toBase 1 (x' - x), d (E.toBase 1 x') - d (E.toBase 1 x)) = _
    rw [h.fix _ hx', h.fix _ hx, e]; ring
  -- `δ = O(h)`
  have h3 : (fun x' : E 1 => d (E.toBase 1 x') - d (E.toBase 1 x)) =O[l] fun x' => x' - x := by
    set M := L.comp ((ContinuousLinearMap.inl ℝ (E 0) ℝ).comp (E.toBase 1)) with hM
    refine IsBigO.of_bound (4 * (‖M‖ + 1)) ?_
    filter_upwards [h2.bound (by norm_num : (0 : ℝ) < 1 / 4)] with x' h4
    have h5 : ‖L (E.toBase 1 (x' - x), 0)‖ ≤ ‖M‖ * ‖x' - x‖ := M.le_opNorm (x' - x)
    have h6 : ‖((x' - x, d (E.toBase 1 x') - d (E.toBase 1 x)) : E 1 × ℝ)‖ ≤ ‖x' - x‖ + ‖d (E.toBase 1 x') - d (E.toBase 1 x)‖ :=
      max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    set D := d (E.toBase 1 x') - d (E.toBase 1 x)
    have h7 : (1 / 2) * ‖D‖ ≤ ‖(1 - b) * D‖ := by
      rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - b)]
      exact mul_le_mul_of_nonneg_right hb3 (norm_nonneg _)
    have h8 := norm_le_norm_add_norm_sub' ((1 - b) * D) (L (E.toBase 1 (x' - x), 0))
    nlinarith [norm_nonneg (x' - x), norm_nonneg D]
  have h4 : (fun x' : E 1 => ((x' - x, d (E.toBase 1 x') - d (E.toBase 1 x)) : E 1 × ℝ)) =O[l] fun x' => x' - x :=
    (isBigO_refl _ _).prod_left h3
  have h5 := (h2.trans_isBigO h4).const_mul_left (1 - b)⁻¹
  refine .of_isLittleO (h5.congr_left fun x' => ?_)
  change (1 - b)⁻¹ * ((1 - b) * (d (E.toBase 1 x') - d (E.toBase 1 x)) - L (E.toBase 1 (x' - x), 0)) =
    d (E.toBase 1 x') - d (E.toBase 1 x) - (1 - b)⁻¹ * L (E.toBase 1 (x' - x), 0)
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]

/-! ### The induction -/

/-- `(x, y) ↦ (x, c y)` on `TE`. -/
def tanScale (E : ScBanach) (c : ℝ) : ScOperator E.tangent E.tangent where
  lvl m := (ContinuousLinearMap.id ℝ (E (m + 1))).prodMap (c • ContinuousLinearMap.id ℝ (E m))
  incl_comm m x := Prod.ext rfl (map_smul (E.incl m) c x.2)

/-- `TE → E`, `(x, y) ↦ x`. -/
def tanBase (E : ScBanach) : ScOperator E.tangent E where
  lvl m := (E.incl m).comp (ContinuousLinearMap.fst ℝ (E (m + 1)) (E m))
  incl_comm _ _ := rfl

/-- `ℝ → ℝ¹`. -/
def constShift : ScOperator (ScBanach.const ℝ) (ScBanach.const ℝ).shift where
  lvl _ := ContinuousLinearMap.id ℝ ℝ
  incl_comm _ _ := rfl

/-- The second component `Tℝ → ℝ`. -/
def tanSnd : ScOperator (ScBanach.const ℝ).tangent (ScBanach.const ℝ) where
  lvl _ := ContinuousLinearMap.snd ℝ ℝ ℝ
  incl_comm _ _ := rfl

lemma isSck_op {F G : ScBanach} (S : ScOperator F G) (V : Set (F 0)) (hV : IsScDomain F V) (n : ℕ) : IsSck n F G V (S 0) :=
  S.isScSmooth hV n

include h hU in
/-- If `d` is `sc^n`, then its tangent map is `sc^n`. -/
lemma isSck_tangent_fix (hΛs : IsScSmooth (E := exSc E) (F := ScBanach.const ℝ) (exDom U η) Λ) {n : ℕ}
    (hd : IsSck n E (ScBanach.const ℝ) U d) :
    IsSck n E.tangent (ScBanach.const ℝ).tangent (E.tangentSet U) (tangentMapWith (F := ScBanach.const ℝ) d (fixD U η Λ d)) := by
  have hUd : IsScDomain E U := Orbit.isScDomain_of_isOpen hU
  have hTd := hUd.tangentSet
  have hVd : IsScDomain (exSc E) (exDom U η) := Orbit.isScDomain_of_isOpen (isOpen_exDom hU)
  have hΛ1 := hΛs.isSc1
  have hd0 : IsSck n E.tangent (ScBanach.const ℝ) (E.tangentSet U) (fun p => d (E.toBase 1 p.1)) :=
    IsSck.comp hTd hUd hd (isSck_op (tanBase E) _ hTd n) fun _ hp => hp
  have hd1 : IsSck n E.tangent (ScBanach.const ℝ).shift (E.tangentSet U) (fun p => d (E.toBase 1 p.1)) :=
    IsSck.comp (g := constShift 0) hTd (isScDomain_univ _) (isSck_op constShift _ (isScDomain_univ _) n) hd0 (mapsTo_univ _ _)
  have hcst : ∀ c : ℝ, IsSck n E.tangent (ScBanach.const ℝ) (E.tangentSet U) (fun _ => c) := fun c =>
    IsScSmooth.of_contDiffOn_finiteDimensional hTd contDiffOn_const n
  have hQ : ∀ c c' : ℝ, IsSck n E.tangent (ScBanach.const ℝ) (E.tangentSet U)
      (fun p => fixL U η Λ d p.1 (c • p.2, c')) := fun c c' => by
    have q1 := (isSck_op (tanScale E c) _ hTd n).scPair hTd (hd1.scPair hTd (hcst c'))
    have q2 := IsSck.comp hTd (isScDomain_univ _) (isSck_op (tangentProdSwap E (ScBanach.const ℝ)) _ (isScDomain_univ _) n) q1
      (mapsTo_univ _ _)
    have q3 := IsSck.comp hTd hVd.tangentSet ((isScSmooth_iff.1 hΛs).2 n) q2 fun p hp => by
      change (exSc E).toBase 1 ((p.1, d (E.toBase 1 p.1)) : (exSc E) 1) ∈ exDom U η
      rw [exSc_toBase]; exact h.mem hp
    exact IsSck.comp hTd (isScDomain_univ _) (isSck_op tanSnd _ (isScDomain_univ _) n) q3 (mapsTo_univ _ _)
  have hO : IsOpen {z : ℝ × ℝ | z.2 < 3 / 4} := isOpen_lt continuous_snd continuous_const
  have hg : IsSck n ((ScBanach.const ℝ).prod (ScBanach.const ℝ)) (ScBanach.const ℝ) {z : ℝ × ℝ | z.2 < 3 / 4}
      (fun z : ℝ × ℝ => (1 - z.2)⁻¹ * z.1) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (E := (ScBanach.const ℝ).prod (ScBanach.const ℝ)) (Orbit.isScDomain_of_isOpen hO)
      (((contDiff_const.sub contDiff_snd).contDiffOn.inv fun z (hz : z.2 < 3 / 4) => by
        have : (0 : ℝ) < 1 - z.2 := by linarith
        exact this.ne').mul contDiff_fst.contDiffOn) n
  have r1 := IsSck.comp hTd (Orbit.isScDomain_of_isOpen hO) hg ((hQ 1 0).scPair hTd (hQ 0 1)) fun p hp => by
    change fixL U η Λ d p.1 ((0 : ℝ) • p.2, (1 : ℝ)) < 3 / 4
    rw [zero_smul]
    linarith [le_abs_self (fixL U η Λ d p.1 ((0 : E 0), (1 : ℝ))), abs_fixL_le h hΛ1 hp]
  refine IsSck.congr hTd (fun p _ => ?_) (hd1.scPair hTd r1)
  refine Prod.ext ?_ ?_
  · exact (levelMap_eq_of_toBase_eq (F := ScBanach.const ℝ) (ScBanach.const_toBase ℝ 1 _)).symm
  · change (1 - fixL U η Λ d p.1 ((0 : ℝ) • p.2, (1 : ℝ)))⁻¹ * fixL U η Λ d p.1 ((1 : ℝ) • p.2, (0 : ℝ)) =
      (1 - fixL U η Λ d p.1 ((0 : E 0), (1 : ℝ)))⁻¹ * fixL U η Λ d p.1 (p.2, (0 : ℝ))
    rw [zero_smul, one_smul]

include h hU in
/-- **The fixed point is sc-smooth.** -/
theorem isScSmooth_fixedPoint (hΛs : IsScSmooth (E := exSc E) (F := ScBanach.const ℝ) (exDom U η) Λ) :
    IsScSmooth (E := E) (F := ScBanach.const ℝ) U d := by
  have hUd : IsScDomain E U := Orbit.isScDomain_of_isOpen hU
  have hc : ContinuousOn d U := h.continuousOn hU hΛs.isSc1.isSc0.continuousOn_base
  have hb : ∀ m (x : E m), levelMap (F := ScBanach.const ℝ) d m x = d (E.toBase m x) := fun m x =>
    levelMap_eq_of_toBase_eq (F := ScBanach.const ℝ) (ScBanach.const_toBase ℝ m _)
  have h0 : IsSck 0 E (ScBanach.const ℝ) U d :=
    ⟨fun m x _ => ⟨d (E.toBase m x), ScBanach.const_toBase ℝ m _⟩, fun m => by
      rw [show levelMap (F := ScBanach.const ℝ) d m = d ∘ E.toBase m from funext (hb m)]
      exact hc.comp (E.toBase m).continuous.continuousOn (E.mapsTo_toBase_lvlSet U m)⟩
  have h1 : IsSc1With (F := ScBanach.const ℝ) U d (fixD U η Λ d) :=
    ⟨h0, fun x hx => hasFDerivWithinAt_fix h hΛs.isSc1 hc hx, isSck_tangent_fix h hU hΛs h0⟩
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact ⟨h1.isSc1, IsSck.congr hUd.tangentSet (IsSc1.tangentMap_eqOn h1 (hUd.uniqueDiffWithinAt 1)).symm
      (isSck_tangent_fix h hU hΛs ih)⟩

end Fix

end SFT.Filler
