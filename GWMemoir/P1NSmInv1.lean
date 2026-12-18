import Polyfold.Chapter2.TangentBundle

/-!
# An sc-implicit function theorem with a finite-dimensional unknown

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart into the smooth chart of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: the gluing parameter of a point of the smooth chart is read from the point
`y♯` where the map takes a given value, a finite-dimensional unknown depending on an element of
an sc-Banach space.

Let `X` be an sc-Banach space, `V` a finite-dimensional space (constant sc-structure `K`),
`F : X ⊕ K → K` sc-smooth on an open `U`, and `g : X → V` continuous on an open `O` with
`F(x, g x) = 0`.  If at the points `x ∈ O₁` the partial derivative `∂_y F(x, g x)` is injective,
then `g` is sc-smooth on `O` (**`p1nsi_isScSmooth_implicit`**).

## Proof

* `p1nsi_hasFDerivAt_implicit`: a continuous solution of `Φ(x, g x) = Φ(x₀, g x₀)`, `Φ`
  differentiable at `(x₀, g x₀)` with a left inverse `M` of `∂_yΦ`, is differentiable at `x₀`
  with derivative `-M ∘ ∂_xΦ` (no finite dimension needed).
* On level `1` this gives `Dg(x) = -A(x)⁻¹ ∘ DF(x, g x) ∘ inl`, `A(x) = DF(x, g x) ∘ inr`
  (`p1nsiD`), which depends continuously on `x ∈ O₁` (`Ring.inverse` is continuous at units);
  so `g` is sc¹ (`p1nsi_isSc1With`).
* The tangent map `Tg(x, h) = (g x, Dg(x) h)` solves the implicit equation of the tangent map
  `TF`, read on `TX ⊕ (V × V)` through the re-association `p1nsiSig` and the identity of
  `T K` with the constant structure on `V × V` (`p1nsiTau`, `p1nsiIota`); its partial derivative
  in `(y, w)` is block triangular with diagonal `A(x)`, hence injective.  Induction on `k`
  (for all `X`, `V` at once) gives sc^k for every `k`.

## Witness

`p1nsi_witness`: for `F(x, y) = y` and `g = 0` all hypotheses hold.
-/

set_option linter.unusedSectionVars false

open Set Function Filter Topology Asymptotics
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The implicit function, pointwise -/

section Pt

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **A continuous solution of an implicit equation is differentiable**: if
`Φ(x, g x) = Φ(x₀, g x₀)` near `x₀`, `g` is continuous at `x₀`, `Φ` is differentiable at
`(x₀, g x₀)` with derivative `L`, and `M` is a left inverse of `v ↦ L(0, v)`, then `g` is
differentiable at `x₀` with derivative `-M ∘ L ∘ inl`. -/
theorem p1nsi_hasFDerivAt_implicit {Φ : E × V → V} {L : E × V →L[ℝ] V} {g : E → V} {x₀ : E}
    (hΦ : HasFDerivAt Φ L (x₀, g x₀)) (hg : ContinuousAt g x₀)
    (h0 : ∀ᶠ x in 𝓝 x₀, Φ (x, g x) = Φ (x₀, g x₀)) (M : V →L[ℝ] V)
    (hM : ∀ v, M (L (0, v)) = v) :
    HasFDerivAt g (-(M.comp (L.comp (ContinuousLinearMap.inl ℝ E V)))) x₀ := by
  set p₀ : E × V := (x₀, g x₀) with hp₀
  set r : E → V := fun x => Φ (x, g x) - Φ p₀ - L ((x, g x) - p₀) with hr_def
  have hk : Tendsto (fun x => (x, g x)) (𝓝 x₀) (𝓝 p₀) :=
    (continuousAt_id.prodMk hg).tendsto
  have hr : r =o[𝓝 x₀] fun x => (x, g x) - p₀ := hΦ.isLittleO.comp_tendsto hk
  have hsplit : ∀ x, M (L ((x, g x) - p₀)) = M (L (x - x₀, 0)) + (g x - g x₀) := by
    intro x
    have e : (x, g x) - p₀ = (x - x₀, 0) + (0, g x - g x₀) := by
      ext <;> simp [hp₀]
    rw [e, map_add, map_add, hM]
  have key : ∀ᶠ x in 𝓝 x₀,
      g x - g x₀ - (-(M.comp (L.comp (ContinuousLinearMap.inl ℝ E V)))) (x - x₀) = -M (r x) := by
    filter_upwards [h0] with x hx
    have hrx : r x = -L ((x, g x) - p₀) := by
      simp only [hr_def, hx, sub_self, zero_sub]
    rw [hrx, map_neg, neg_neg, hsplit]
    change g x - g x₀ - -(M (L (x - x₀, 0))) = M (L (x - x₀, 0)) + (g x - g x₀)
    abel
  -- `M r` is small compared with `(x - x₀, g x - g x₀)`
  have hMr : (fun x => M (r x)) =o[𝓝 x₀] fun x => (x, g x) - p₀ :=
    (M.isBigO_comp r _).trans_isLittleO hr
  -- `(x - x₀, g x - g x₀) = O(x - x₀)`
  set C : ℝ := ‖M.comp (L.comp (ContinuousLinearMap.inl ℝ E V))‖ with hC
  have hbd : ∀ᶠ x in 𝓝 x₀, ‖g x - g x₀‖ ≤ (2 * C + 1) * ‖x - x₀‖ := by
    have h2 := hMr.def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h2, key] with x hx hkx
    have e : g x - g x₀ =
        (-(M.comp (L.comp (ContinuousLinearMap.inl ℝ E V)))) (x - x₀) + -M (r x) := by
      rw [← hkx]; abel
    have hn : ‖(x, g x) - p₀‖ ≤ ‖x - x₀‖ + ‖g x - g x₀‖ := by
      have : (x, g x) - p₀ = (x - x₀, g x - g x₀) := by ext <;> simp [hp₀]
      rw [this, Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    have h1 : ‖g x - g x₀‖ ≤ C * ‖x - x₀‖ + 1 / 2 * (‖x - x₀‖ + ‖g x - g x₀‖) := by
      nth_rewrite 1 [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
        rw [norm_neg, hC]
      · rw [norm_neg]
        exact hx.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have hC0 : 0 ≤ C := norm_nonneg _
    nlinarith [norm_nonneg (x - x₀), norm_nonneg (g x - g x₀)]
  have hO : (fun x => (x, g x) - p₀) =O[𝓝 x₀] fun x => x - x₀ := by
    refine IsBigO.of_bound (max 1 (2 * C + 1)) ?_
    filter_upwards [hbd] with x hx
    have : (x, g x) - p₀ = (x - x₀, g x - g x₀) := by ext <;> simp [hp₀]
    rw [this, Prod.norm_def]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    · exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine HasFDerivAt.of_isLittleO ?_
  refine IsLittleO.congr' ((hMr.trans_isBigO hO).neg_left) ?_ EventuallyEq.rfl
  filter_upwards [key] with x hx
  exact hx.symm

end Pt

/-! ## 2. Constant targets -/

section Const

variable {X : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- An injective endomorphism of a finite-dimensional space is a unit. -/
lemma p1nsi_isUnit {A : V →L[ℝ] V} (h : Injective A) : IsUnit A := by
  let e : V ≃L[ℝ] V :=
    (LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℝ] V) h).toContinuousLinearEquiv
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ V).symm e, ?_⟩
  ext v
  rfl

lemma p1nsi_inverse_apply {A : V →L[ℝ] V} (h : Injective A) (v : V) :
    Ring.inverse A (A v) = v := by
  have e := Ring.inverse_mul_cancel A (p1nsi_isUnit h)
  exact congrArg (fun T : V →L[ℝ] V => T v) e

lemma p1nsi_apply_inverse {A : V →L[ℝ] V} (h : Injective A) (v : V) :
    A (Ring.inverse A v) = v := by
  have e := Ring.mul_inverse_cancel A (p1nsi_isUnit h)
  exact congrArg (fun T : V →L[ℝ] V => T v) e

/-- The level maps of a map into a constant structure. -/
lemma p1nsi_levelMap_const (f : X 0 → (ScBanach.const V) 0) (m : ℕ) :
    levelMap f m = f ∘ X.toBase m :=
  funext fun _ => levelMap_eq_of_toBase_eq (ScBanach.const_toBase V m _)

/-- **A map into a constant structure, continuous on `O`, is sc⁰ on `O`.** -/
lemma p1nsi_isSc0_const {O : Set (X 0)} {f : X 0 → (ScBanach.const V) 0}
    (hf : ContinuousOn f O) : IsSc0 X (ScBanach.const V) O f :=
  ⟨fun m x _ => ⟨f (X.toBase m x), ScBanach.const_toBase V m _⟩, fun m => by
    rw [p1nsi_levelMap_const]
    exact hf.comp (X.toBase m).continuous.continuousOn (X.mapsTo_toBase_lvlSet O m)⟩

lemma p1nsi_toBase_constT (m : ℕ) (t : (ScBanach.const V).tangent m) :
    (ScBanach.const V).tangent.toBase m t = t := by
  rw [ScBanach.prod_toBase]
  refine Prod.ext ?_ (ScBanach.const_toBase V m _)
  have e := (ScBanach.const V).shift_toBase m t.1
  rw [ScBanach.const_toBase, ScBanach.const_toBase] at e
  exact e.symm

/-- **A map into `T K`, continuous on `O`, is sc⁰ on `O`.** -/
lemma p1nsi_isSc0_constT {O : Set (X 0)} {f : X 0 → (ScBanach.const V).tangent 0}
    (hf : ContinuousOn f O) : IsSc0 X (ScBanach.const V).tangent O f := by
  have hl : ∀ m, levelMap f m = f ∘ X.toBase m := fun m =>
    funext fun _ => levelMap_eq_of_toBase_eq (p1nsi_toBase_constT m _)
  refine ⟨fun m x _ => ⟨f (X.toBase m x), p1nsi_toBase_constT m _⟩, fun m => ?_⟩
  rw [hl]
  exact hf.comp (X.toBase m).continuous.continuousOn (X.mapsTo_toBase_lvlSet O m)

/-- An open set is an sc-domain. -/
lemma p1nsi_isScDomain {Y : ScBanach} {U : Set (Y 0)} (hU : IsOpen U) : IsScDomain Y U :=
  (IsRelOpenInQuadrant.mk (isPartialQuadrant_univ Y) ⟨U, hU, (inter_univ U).symm⟩).isScDomain

lemma p1nsi_isOpen_tangentSet {Y : ScBanach} {U : Set (Y 0)} (hU : IsOpen U) :
    IsOpen (Y.tangentSet U) :=
  (Y.isOpen_lvlSet hU 1).preimage continuous_fst

lemma p1nsi_toBase_prod (x : X 1) (y : V) :
    (X.prod (ScBanach.const V)).toBase 1 (x, y) = (X.toBase 1 x, y) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

lemma p1nsi_toBase_prod' (x : X 1) (y : V) :
    (ScBanach.prodScale X.toScScale (ScBanach.constScale V)).toBase 1 (x, y) =
      (X.toBase 1 x, y) :=
  p1nsi_toBase_prod x y

end Const

/-! ## 3. The sc-operators of the induction -/

section Ops

variable (X : ScBanach) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The identity of `V × V`, from the constant structure to `T K`. -/
def p1nsiIota : ScOperator (ScBanach.const (V × V)) (ScBanach.const V).tangent where
  lvl _ := ContinuousLinearMap.id ℝ (V × V)
  incl_comm _ _ := rfl

/-- The identity of `V × V`, from `T K` to the constant structure. -/
def p1nsiTau : ScOperator (ScBanach.const V).tangent (ScBanach.const (V × V)) where
  lvl _ := ContinuousLinearMap.id ℝ (V × V)
  incl_comm _ _ := rfl

/-- **The re-association** `((x₁, x₀), (y₁, y₀)) ↦ ((x₁, y₁), (x₀, y₀))` of
`TX ⊕ (V × V)` onto `T(X ⊕ K)`. -/
def p1nsiSig : ScOperator (X.tangent.prod (ScBanach.const (V × V)))
    (X.prod (ScBanach.const V)).tangent where
  lvl m :=
    (((ContinuousLinearMap.fst ℝ (X (m + 1)) (X m)).comp
        (ContinuousLinearMap.fst ℝ (X (m + 1) × X m) (V × V))).prod
      ((ContinuousLinearMap.fst ℝ V V).comp
        (ContinuousLinearMap.snd ℝ (X (m + 1) × X m) (V × V)))).prod
    (((ContinuousLinearMap.snd ℝ (X (m + 1)) (X m)).comp
        (ContinuousLinearMap.fst ℝ (X (m + 1) × X m) (V × V))).prod
      ((ContinuousLinearMap.snd ℝ V V).comp
        (ContinuousLinearMap.snd ℝ (X (m + 1) × X m) (V × V))))
  incl_comm _ _ := rfl

lemma p1nsiSig_apply (z : (X.tangent.prod (ScBanach.const (V × V))) 0) :
    p1nsiSig X V 0 z = ((z.1.1, z.2.1), (z.1.2, z.2.2)) := rfl

end Ops

/-! ## 4. The derivative of the implicit solution -/

section Deriv

variable {X : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The level-`1` point `(x, g x)`. -/
def p1nsiP (g : X 0 → (ScBanach.const V) 0) (x : X 1) : (X.prod (ScBanach.const V)) 1 := (x, g (X.toBase 1 x))

/-- **`A(x) = ∂_y F(x, g x)`**, the partial derivative along `V`, `x ∈ X₁`. -/
def p1nsiA (U : Set ((X.prod (ScBanach.const V)) 0)) (F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0) (g : X 0 → (ScBanach.const V) 0) (x : X 1) :
    V →L[ℝ] V :=
  (scDeriv U F (p1nsiP g x)).comp (ContinuousLinearMap.inr ℝ (X 0) V)

/-- **`Dg(x) = -A(x)⁻¹ ∂_x F(x, g x)`**, `x ∈ X₁`. -/
def p1nsiD (U : Set ((X.prod (ScBanach.const V)) 0)) (F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0) (g : X 0 → (ScBanach.const V) 0) (x : X 1) :
    X 0 →L[ℝ] V :=
  -((Ring.inverse (p1nsiA U F g x)).comp
    ((scDeriv U F (p1nsiP g x)).comp (ContinuousLinearMap.inl ℝ (X 0) V)))

variable {U : Set ((X.prod (ScBanach.const V)) 0)} {F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0} {g : X 0 → (ScBanach.const V) 0} {O : Set (X 0)}

lemma p1nsi_mem_lvl (hgU : ∀ x ∈ O, (x, g x) ∈ U) {x : X 1} (hx : X.toBase 1 x ∈ O) :
    p1nsiP g x ∈ (X.prod (ScBanach.const V)).lvlSet U 1 := by
  change (X.prod (ScBanach.const V)).toBase 1 (x, g (X.toBase 1 x)) ∈ U
  rw [p1nsi_toBase_prod]
  exact hgU _ hx

lemma p1nsi_hasFDerivAt_F (hU : IsOpen U) (hF : IsSc1 U F) {p : (X.prod (ScBanach.const V)) 1}
    (hp : p ∈ (X.prod (ScBanach.const V)).lvlSet U 1) :
    HasFDerivAt (F ∘ (X.prod (ScBanach.const V)).toBase 1) ((scDeriv U F p).comp ((X.prod (ScBanach.const V)).toBase 1)) p :=
  (hF.isSc1With_scDeriv.hasFDerivWithinAt p hp).hasFDerivAt
    (((X.prod (ScBanach.const V)).isOpen_lvlSet hU 1).mem_nhds hp)

/-- **The partial derivative along `V`** of `y ↦ F(x, y)` at a level-`1` point. -/
lemma p1nsi_hasFDerivAt_y (hU : IsOpen U) (hF : IsSc1 U F) {x : X 1} {y : V}
    (hp : ((x, y) : (X.prod (ScBanach.const V)) 1) ∈ (X.prod (ScBanach.const V)).lvlSet U 1) :
    HasFDerivAt (fun y' => F (X.toBase 1 x, y'))
      ((scDeriv U F (x, y)).comp (ContinuousLinearMap.inr ℝ (X 0) V)) y := by
  have h1 := p1nsi_hasFDerivAt_F hU hF hp
  have h2 : HasFDerivAt (fun y' : V => ((x, y') : (X.prod (ScBanach.const V)) 1))
      (ContinuousLinearMap.inr ℝ (X 1) V) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have h3 := h1.comp y h2
  convert h3 using 1
  · funext y'
    rfl
  · ext v
    change _ = scDeriv U F (x, y) ((X.prod (ScBanach.const V)).toBase 1 (0, v))
    rw [p1nsi_toBase_prod, map_zero]
    rfl

/-- The hypothesis on the partial derivative. -/
def P1nsiInj (O : Set (X 0)) (F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0) (g : X 0 → (ScBanach.const V) 0) : Prop :=
  ∀ x : X 1, X.toBase 1 x ∈ O → ∃ A : V →L[ℝ] V,
    HasFDerivAt (fun y => F (X.toBase 1 x, y)) A (g (X.toBase 1 x)) ∧ Injective A

lemma p1nsi_A_inj (hU : IsOpen U) (hF : IsSc1 U F) (hgU : ∀ x ∈ O, (x, g x) ∈ U)
    (hA : P1nsiInj O F g) {x : X 1} (hx : X.toBase 1 x ∈ O) : Injective (p1nsiA U F g x) := by
  obtain ⟨A, hA1, hA2⟩ := hA x hx
  have h := p1nsi_hasFDerivAt_y hU hF (p1nsi_mem_lvl hgU hx)
  rw [hA1.unique h] at hA2
  exact hA2

/-- **The implicit solution is differentiable on level `1`.** -/
lemma p1nsi_hasFDerivAt_g (hU : IsOpen U) (hF : IsSc1 U F) (hO : IsOpen O)
    (hg : ContinuousOn g O) (hgU : ∀ x ∈ O, (x, g x) ∈ U) (hFg : ∀ x ∈ O, F (x, g x) = 0)
    (hA : P1nsiInj O F g) {x : X 1} (hx : X.toBase 1 x ∈ O) :
    HasFDerivAt (g ∘ X.toBase 1) ((p1nsiD U F g x).comp (X.toBase 1)) x := by
  have hp := p1nsi_mem_lvl hgU hx
  have h1 := p1nsi_hasFDerivAt_F hU hF hp
  have hcont : ContinuousAt (g ∘ X.toBase 1) x :=
    (hg.continuousAt (hO.mem_nhds hx)).comp (X.toBase 1).continuous.continuousAt
  have h0 : ∀ᶠ x' in 𝓝 x, (F ∘ (X.prod (ScBanach.const V)).toBase 1) (x', (g ∘ X.toBase 1) x') =
      (F ∘ (X.prod (ScBanach.const V)).toBase 1) (x, (g ∘ X.toBase 1) x) := by
    filter_upwards [(X.toBase 1).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hx)]
      with x' hx'
    change F ((X.prod (ScBanach.const V)).toBase 1 (x', g (X.toBase 1 x'))) =
      F ((X.prod (ScBanach.const V)).toBase 1 (x, g (X.toBase 1 x)))
    rw [p1nsi_toBase_prod, p1nsi_toBase_prod, hFg _ hx', hFg _ hx]
  have hinj := p1nsi_A_inj hU hF hgU hA hx
  have hM : ∀ v, Ring.inverse (p1nsiA U F g x)
      (((scDeriv U F (p1nsiP g x)).comp ((X.prod (ScBanach.const V)).toBase 1)) (0, v)) = v := fun v => by
    have e : ((scDeriv U F (p1nsiP g x)).comp ((X.prod (ScBanach.const V)).toBase 1)) (0, v) =
        p1nsiA U F g x v := by
      change scDeriv U F (p1nsiP g x) ((X.prod (ScBanach.const V)).toBase 1 (0, v)) = _
      rw [p1nsi_toBase_prod, map_zero]
      rfl
    rw [e, p1nsi_inverse_apply hinj]
  have h := p1nsi_hasFDerivAt_implicit (g := g ∘ X.toBase 1) h1 hcont h0 _ hM
  convert h using 1
  ext h'
  rfl

lemma p1nsi_continuousOn_gb (hg : ContinuousOn g O) :
    ContinuousOn (fun x : X 1 => g (X.toBase 1 x)) (X.lvlSet O 1) :=
  hg.comp (X.toBase 1).continuous.continuousOn (X.mapsTo_toBase_lvlSet O 1)

lemma p1nsi_continuousOn_A (hF : IsSc1 U F) (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ U) : ContinuousOn (p1nsiA U F g) (X.lvlSet O 1) := by
  refine continuousOn_clm_apply.2 fun v => ?_
  have hd := hF.isSc1With_scDeriv.continuousOn_deriv
  have hc : ContinuousOn (fun x : X 1 =>
      ((((x, g (X.toBase 1 x)) : (X.prod (ScBanach.const V)) 1), ((0, v) : (X.prod (ScBanach.const V)) 0))))
      (X.lvlSet O 1) :=
    (continuousOn_id.prodMk (p1nsi_continuousOn_gb hg)).prodMk continuousOn_const
  exact hd.comp hc fun x hx => p1nsi_mem_lvl hgU hx

lemma p1nsi_continuousOn_invA (hU : IsOpen U) (hF : IsSc1 U F) (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ U) (hA : P1nsiInj O F g) :
    ContinuousOn (fun x => Ring.inverse (p1nsiA U F g x)) (X.lvlSet O 1) := by
  intro x hx
  have hu := p1nsi_isUnit (p1nsi_A_inj hU hF hgU hA hx)
  have hc : ContinuousAt Ring.inverse (p1nsiA U F g x) := NormedRing.inverse_continuousAt hu.unit
  exact hc.comp_continuousWithinAt (p1nsi_continuousOn_A hF hg hgU x hx)

/-- **The tangent map `(x, h) ↦ (g x, Dg(x) h)` is continuous on `TO`** (level `0`). -/
lemma p1nsi_continuousOn_T (hU : IsOpen U) (hF : IsSc1 U F) (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ U) (hA : P1nsiInj O F g) :
    ContinuousOn (tangentMapWith g (p1nsiD U F g)) (X.tangentSet O) := by
  have hgc := p1nsi_continuousOn_gb hg
  have h1 : ContinuousOn (fun q : X.tangent 0 => levelMap g 1 q.1) (X.tangentSet O) := by
    rw [p1nsi_levelMap_const]
    exact hgc.comp continuous_fst.continuousOn fun q hq => hq
  have hd := hF.isSc1With_scDeriv.continuousOn_deriv
  have hw : ContinuousOn (fun q : X.tangent 0 =>
      scDeriv U F (p1nsiP g q.1) ((q.2, 0) : (X.prod (ScBanach.const V)) 0)) (X.tangentSet O) := by
    have hc : ContinuousOn (fun q : X.tangent 0 =>
        ((((q.1, g (X.toBase 1 q.1)) : (X.prod (ScBanach.const V)) 1), ((q.2, 0) : (X.prod (ScBanach.const V)) 0))))
        (X.tangentSet O) :=
      (continuous_fst.continuousOn.prodMk (hgc.comp continuous_fst.continuousOn
        fun q hq => hq)).prodMk (continuous_snd.continuousOn.prodMk continuousOn_const)
    exact hd.comp hc fun q hq => p1nsi_mem_lvl hgU hq
  have hi := (p1nsi_continuousOn_invA hU hF hg hgU hA).comp continuous_fst.continuousOn
    (fun q (hq : q ∈ X.tangentSet O) => hq)
  have h2 : ContinuousOn (fun q : X.tangent 0 => p1nsiD U F g q.1 q.2) (X.tangentSet O) :=
    ((hi.clm_apply hw).neg).congr fun q _ => rfl
  exact h1.prodMk h2

/-- **The implicit solution is sc¹**, with derivative `Dg(x) = -A(x)⁻¹ ∂_x F(x, g x)`. -/
theorem p1nsi_isSc1With (hU : IsOpen U) (hF : IsSc1 U F) (hO : IsOpen O)
    (hg : ContinuousOn g O) (hgU : ∀ x ∈ O, (x, g x) ∈ U) (hFg : ∀ x ∈ O, F (x, g x) = 0)
    (hA : P1nsiInj O F g) : IsSc1With O g (p1nsiD U F g) where
  isSc0 := p1nsi_isSc0_const hg
  hasFDerivWithinAt x hx := (p1nsi_hasFDerivAt_g hU hF hO hg hgU hFg hA hx).hasFDerivWithinAt
  tangent_isSc0 := p1nsi_isSc0_constT (p1nsi_continuousOn_T hU hF hg hgU hA)

end Deriv

/-! ## 5. The implicit equation of the tangent map -/

section Tan

variable {X : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **The tangent equation** `F'(z, w) = TF(σ(z, w))` on `TX ⊕ (V × V)`. -/
def p1nsiF' (U : Set ((X.prod (ScBanach.const V)) 0))
    (F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0) :
    (X.tangent.prod (ScBanach.const (V × V))) 0 → (ScBanach.const (V × V)) 0 :=
  fun z => p1nsiTau V 0 (tangentMap U F (p1nsiSig X V 0 z))

/-- Its domain `σ⁻¹(TU)`. -/
def p1nsiU' (U : Set ((X.prod (ScBanach.const V)) 0)) :
    Set ((X.tangent.prod (ScBanach.const (V × V))) 0) :=
  p1nsiSig X V 0 ⁻¹' (X.prod (ScBanach.const V)).tangentSet U

/-- **The tangent map of the implicit solution**, `(x, h) ↦ (g x, Dg(x) h)`, into `V × V`. -/
def p1nsiG' (U : Set ((X.prod (ScBanach.const V)) 0))
    (F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0) (g : X 0 → (ScBanach.const V) 0) :
    X.tangent 0 → (ScBanach.const (V × V)) 0 :=
  fun q => p1nsiTau V 0 (tangentMapWith g (p1nsiD U F g) q)

variable {U : Set ((X.prod (ScBanach.const V)) 0)}
  {F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0} {g : X 0 → (ScBanach.const V) 0}
  {O : Set (X 0)}

lemma p1nsiF'_apply (z : (X.tangent.prod (ScBanach.const (V × V))) 0) :
    p1nsiF' U F z = (levelMap F 1 ((z.1.1, z.2.1) : (X.prod (ScBanach.const V)) 1),
      scDeriv U F (z.1.1, z.2.1) ((z.1.2, z.2.2) : (X.prod (ScBanach.const V)) 0)) := rfl

lemma p1nsiG'_apply (q : X.tangent 0) :
    p1nsiG' U F g q = (g (X.toBase 1 q.1), p1nsiD U F g q.1 q.2) := by
  change (levelMap g 1 q.1, p1nsiD U F g q.1 q.2) = _
  rw [p1nsi_levelMap_const]
  rfl

lemma p1nsi_levelMap_F (x : X 1) (y : V) :
    levelMap F 1 ((x, y) : (X.prod (ScBanach.const V)) 1) = F (X.toBase 1 x, y) := by
  rw [p1nsi_levelMap_const]
  exact congrArg F (p1nsi_toBase_prod x y)

lemma p1nsi_isOpen_U' (hU : IsOpen U) : IsOpen (p1nsiU' (X := X) U) :=
  (p1nsi_isOpen_tangentSet hU).preimage (p1nsiSig X V 0).continuous

/-- **The tangent equation is sc-smooth.** -/
lemma p1nsi_isScSmooth_F' (hU : IsOpen U) (hF : IsScSmooth U F) :
    IsScSmooth (p1nsiU' U) (p1nsiF' U F) := by
  have hT := (isScSmooth_iff.1 hF).2
  have hD' := p1nsi_isScDomain (p1nsi_isOpen_U' (X := X) hU)
  have hDT := (p1nsi_isScDomain hU).tangentSet
  have h2 := IsScSmooth.comp hD' hDT hT ((p1nsiSig X V).isScSmooth hD') fun z hz => hz
  exact IsScSmooth.comp hD' (p1nsi_isScDomain isOpen_univ) ((p1nsiTau V).isScSmooth (p1nsi_isScDomain isOpen_univ)) h2
    (mapsTo_univ _ _)

lemma p1nsi_mem_U' (hgU : ∀ x ∈ O, (x, g x) ∈ U) :
    ∀ q ∈ X.tangentSet O, (q, p1nsiG' U F g q) ∈ p1nsiU' U := by
  intro q hq
  change (((q.1, (p1nsiG' U F g q).1) : (X.prod (ScBanach.const V)) 1)) ∈
    (X.prod (ScBanach.const V)).lvlSet U 1
  rw [p1nsiG'_apply]
  exact p1nsi_mem_lvl hgU hq

/-- **The tangent map of `g` solves the tangent equation.** -/
lemma p1nsi_F'_G' (hU : IsOpen U) (hF : IsSc1 U F) (hgU : ∀ x ∈ O, (x, g x) ∈ U)
    (hFg : ∀ x ∈ O, F (x, g x) = 0) (hA : P1nsiInj O F g) :
    ∀ q ∈ X.tangentSet O, p1nsiF' U F (q, p1nsiG' U F g q) = 0 := by
  intro q hq
  have hinj := p1nsi_A_inj hU hF hgU hA hq
  rw [p1nsiF'_apply]
  simp only [p1nsiG'_apply]
  refine Prod.ext ?_ ?_
  · change levelMap F 1 ((q.1, g (X.toBase 1 q.1)) : (X.prod (ScBanach.const V)) 1) = 0
    rw [p1nsi_levelMap_F]
    exact hFg _ hq
  · have e : ((q.2, p1nsiD U F g q.1 q.2) : (X.prod (ScBanach.const V)) 0) =
        (q.2, 0) + (0, p1nsiD U F g q.1 q.2) := by
      ext <;> simp
    change scDeriv U F (p1nsiP g q.1) ((q.2, p1nsiD U F g q.1 q.2) :
      (X.prod (ScBanach.const V)) 0) = 0
    rw [e, map_add]
    change scDeriv U F (p1nsiP g q.1) (q.2, 0) + p1nsiA U F g q.1 (p1nsiD U F g q.1 q.2) = 0
    change _ + p1nsiA U F g q.1 (-(Ring.inverse (p1nsiA U F g q.1)
      (scDeriv U F (p1nsiP g q.1) (q.2, 0)))) = 0
    rw [map_neg, p1nsi_apply_inverse hinj, add_neg_cancel]

/-- **The partial derivative of the tangent equation along `V × V` is injective**: it is block
triangular with diagonal `A(x)`. -/
lemma p1nsi_inj' (hU : IsOpen U) (hF : IsScSmooth U F) (hgU : ∀ x ∈ O, (x, g x) ∈ U)
    (hA : P1nsiInj O F g) : P1nsiInj (X.tangentSet O) (p1nsiF' U F) (p1nsiG' U F g) := by
  intro z hz
  set q := X.tangent.toBase 1 z with hqdef
  have hq : q ∈ X.tangentSet O := hz
  have hx1 : X.toBase 1 q.1 ∈ O := hq
  have hinj := p1nsi_A_inj hU hF.isSc1 hgU hA hx1
  have hp' : ((z, p1nsiG' U F g q) : (X.tangent.prod (ScBanach.const (V × V))) 1) ∈
      (X.tangent.prod (ScBanach.const (V × V))).lvlSet (p1nsiU' U) 1 := by
    change (X.tangent.prod (ScBanach.const (V × V))).toBase 1 (z, _) ∈ p1nsiU' U
    rw [p1nsi_toBase_prod (X := X.tangent)]
    exact p1nsi_mem_U' hgU q hq
  have hd := p1nsi_hasFDerivAt_y (p1nsi_isOpen_U' hU) (p1nsi_isScSmooth_F' hU hF).isSc1 hp'
  refine ⟨_, hd, ?_⟩
  set A' := (scDeriv (p1nsiU' U) (p1nsiF' U F) (z, p1nsiG' U F g q)).comp
    (ContinuousLinearMap.inr ℝ (X.tangent 0) (V × V)) with hA'def
  rw [p1nsiG'_apply] at hd
  -- the first component depends only on `y`
  have hψ := p1nsi_hasFDerivAt_y hU hF.isSc1 (p1nsi_mem_lvl hgU hx1)
  have hψ' := hψ.comp ((g (X.toBase 1 q.1), p1nsiD U F g q.1 q.2) : V × V)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((g (X.toBase 1 q.1), p1nsiD U F g q.1 q.2) : V × V)))
  have ef : (fun w : V × V => (p1nsiF' U F (q, w)).1) =
      (fun y => F (X.toBase 1 q.1, y)) ∘ Prod.fst := by
    funext w
    rw [p1nsiF'_apply]
    exact p1nsi_levelMap_F _ _
  have h1 := hd.fst
  rw [ef] at h1
  have e1 := h1.unique hψ'
  -- the second component is affine in `w` with linear part `A(x)`
  set c : V × V := (F (X.toBase 1 q.1, g (X.toBase 1 q.1)),
    scDeriv U F (p1nsiP g q.1) ((q.2, 0) : (X.prod (ScBanach.const V)) 0)) with hc
  have es : (fun w : V => p1nsiF' U F (q, (g (X.toBase 1 q.1), w))) =
      fun w => c + ((ContinuousLinearMap.inr ℝ V V).comp (p1nsiA U F g q.1)) w := by
    funext w
    rw [p1nsiF'_apply]
    refine Prod.ext ?_ ?_
    · exact (p1nsi_levelMap_F _ _).trans (add_zero _).symm
    · have e : ((q.2, w) : (X.prod (ScBanach.const V)) 0) = (q.2, 0) + (0, w) := by
        ext <;> simp
      change scDeriv U F (p1nsiP g q.1) ((q.2, w) : (X.prod (ScBanach.const V)) 0) = _
      rw [e, map_add]
      rfl
  have h2 := hd.comp (p1nsiD U F g q.1 q.2)
    ((hasFDerivAt_const (g (X.toBase 1 q.1)) (p1nsiD U F g q.1 q.2)).prodMk
      (hasFDerivAt_id (p1nsiD U F g q.1 q.2)))
  have h3 : HasFDerivAt
      (fun w : V => c + ((ContinuousLinearMap.inr ℝ V V).comp (p1nsiA U F g q.1)) w)
      ((ContinuousLinearMap.inr ℝ V V).comp (p1nsiA U F g q.1)) (p1nsiD U F g q.1 q.2) :=
    ((ContinuousLinearMap.inr ℝ V V).comp (p1nsiA U F g q.1)).hasFDerivAt.const_add c
  rw [← es] at h3
  have e2 := h2.unique h3
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hw1 : w.1 = 0 := by
    have h := congrArg (fun T : V × V →L[ℝ] V => T w) e1
    change (A' w).1 = p1nsiA U F g q.1 w.1 at h
    rw [hw] at h
    exact (injective_iff_map_eq_zero _).1 hinj _ h.symm
  have hw2 : p1nsiA U F g q.1 w.2 = 0 := by
    have h := congrArg (fun T : V →L[ℝ] V × V => T w.2) e2
    change A' (0, w.2) = (0, p1nsiA U F g q.1 w.2) at h
    have hw' : ((0 : V), w.2) = w := Prod.ext hw1.symm rfl
    rw [hw', hw] at h
    exact (congrArg Prod.snd h).symm
  exact Prod.ext hw1 ((injective_iff_map_eq_zero _).1 hinj _ hw2)

end Tan

/-! ## 6. The theorem -/

/-- **The sc-implicit function theorem with a finite-dimensional unknown**, order `k`: let
`F : X ⊕ V → V` be sc-smooth on an open `U`, `g : O → V` continuous on an open `O ⊆ X₀` with
`(x, g x) ∈ U` and `F(x, g x) = 0`, and at every `x ∈ O₁` let `y ↦ F(x, y)` have an injective
derivative at `g x`.  Then `g` is sc^k on `O`. -/
theorem p1nsi_isSck_implicit : ∀ (k : ℕ) {X : ScBanach} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set ((X.prod (ScBanach.const V)) 0)}
    {F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0} {O : Set (X 0)}
    {g : X 0 → (ScBanach.const V) 0}, IsOpen U → IsScSmooth U F → IsOpen O →
    ContinuousOn g O → (∀ x ∈ O, (x, g x) ∈ U) → (∀ x ∈ O, F (x, g x) = 0) →
    P1nsiInj O F g → IsSck k X (ScBanach.const V) O g
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hg, _, _, _ => p1nsi_isSc0_const hg
  | k + 1, X, V, _, _, _, U, F, O, g, hU, hF, hO, hg, hgU, hFg, hA => by
    have h1 := p1nsi_isSc1With hU hF.isSc1 hO hg hgU hFg hA
    refine ⟨h1.isSc1, ?_⟩
    have hO' := p1nsi_isOpen_tangentSet (Y := X) hO
    have ih := p1nsi_isSck_implicit k (p1nsi_isOpen_U' hU) (p1nsi_isScSmooth_F' hU hF) hO'
      (((p1nsiTau V).lvl 0).continuous.comp_continuousOn
        (p1nsi_continuousOn_T hU hF.isSc1 hg hgU hA))
      (p1nsi_mem_U' hgU) (p1nsi_F'_G' hU hF.isSc1 hgU hFg hA) (p1nsi_inj' hU hF hgU hA)
    have hc := IsSck.comp (p1nsi_isScDomain hO') (p1nsi_isScDomain isOpen_univ)
      ((p1nsiIota V).isScSmooth (p1nsi_isScDomain isOpen_univ) k) ih (mapsTo_univ _ _)
    refine IsSck.congr (p1nsi_isScDomain hO') (fun q hq => ?_) hc
    rw [IsSc1.tangentMap_eqOn h1 ((p1nsi_isScDomain hO).uniqueDiffWithinAt 1) hq]
    rfl

/-- **The sc-implicit function theorem with a finite-dimensional unknown**: under the
hypotheses of `p1nsi_isSck_implicit`, `g` is sc-smooth on `O`. -/
theorem p1nsi_isScSmooth_implicit {X : ScBanach} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set ((X.prod (ScBanach.const V)) 0)}
    {F : (X.prod (ScBanach.const V)) 0 → (ScBanach.const V) 0} {O : Set (X 0)}
    {g : X 0 → (ScBanach.const V) 0} (hU : IsOpen U) (hF : IsScSmooth U F) (hO : IsOpen O)
    (hg : ContinuousOn g O) (hgU : ∀ x ∈ O, (x, g x) ∈ U) (hFg : ∀ x ∈ O, F (x, g x) = 0)
    (hA : P1nsiInj O F g) : IsScSmooth O g :=
  fun k => p1nsi_isSck_implicit k hU hF hO hg hgU hFg hA

/-! ## 7. Witness -/

section Witness

variable (X : ScBanach) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- `(x, y) ↦ y`. -/
def p1nsiSnd : ScOperator (X.prod (ScBanach.const V)) (ScBanach.const V) where
  lvl m := ContinuousLinearMap.snd ℝ (X m) V
  incl_comm _ _ := rfl

/-- **The hypotheses of `p1nsi_isScSmooth_implicit` are satisfiable**: `F(x, y) = y` on
`U = X ⊕ V`, `O = X` and `g = 0`. -/
theorem p1nsi_witness :
    IsScSmooth (F := ScBanach.const V) (univ : Set (X 0)) (fun _ => (0 : V)) := by
  refine p1nsi_isScSmooth_implicit (U := univ) (F := p1nsiSnd X V 0) isOpen_univ
    ((p1nsiSnd X V).isScSmooth (p1nsi_isScDomain isOpen_univ)) isOpen_univ
    continuousOn_const (fun _ _ => mem_univ _) (fun _ _ => rfl) fun x _ => ?_
  refine ⟨ContinuousLinearMap.id ℝ V, ?_, fun _ _ h => h⟩
  change HasFDerivAt (fun y : V => y) _ _
  exact hasFDerivAt_id _

end Witness

end GWMemoir
