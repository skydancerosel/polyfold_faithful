import SFT.Orientation.StrongConj
import SFT.Orientation.StabLocal
import SFT.Orientation.NeckDecay

/-!
# Paths of operators which are changed in a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, §15.

`T : E → F` is the operator of a surface with cylindrical ends, `D : X → Y` the operator of the cylinders, an isomorphism; `j : X → E`, `j' : Y → F` extend by cut-off functions, `x_i : E → X` restrict to the necks, and `c_i : Y → Y` are the cut-off functions of the necks. The difference `T j - j' D` is compact.
A change in the neck is an operator `K : X → Y` with `c_i K = K = K x_i j` such that `D + K` is an isomorphism with a bound for `K (D + K)⁻¹ c_i`. No compactness of `K` is used.

* `NeckChange`: the hypotheses for one `K`.
* **`eventually_bijective_neck`**: for every stabilization of `T` there is a `ρ > 0` such that for large `i` the same data stabilize all operators in the ball of radius `ρ` around `T + j' K x_i`, for all changes `K` with the same bounds.
* **`eventually_move_neck_path`**: along a path of such operators which is continuous in the norm, the transport through the stabilization is the transport of the determinant bundle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. Inverses -/

section Inverse

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The inverse of a small change, with a bound. -/
theorem exists_inverse_add [CompleteSpace Y] {A W Δ : Y →L[ℝ] Y} (h1 : A * W = 1) (h2 : W * A = 1) (hs : ‖W‖ * ‖Δ‖ ≤ 1 / 2) : ∃ w : Y →L[ℝ] Y, (A + Δ) * w = 1 ∧ w * (A + Δ) = 1 ∧ ‖w‖ ≤ 2 * ‖W‖ := by
  have hn : ‖-(W * Δ)‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt ((norm_mul_le _ _).trans hs) (by norm_num)
  set u := Units.oneSub (-(W * Δ)) hn with hu
  have hv : (u : Y →L[ℝ] Y) = 1 + W * Δ := by rw [hu, Units.val_oneSub, sub_neg_eq_add]
  have e : A + Δ = A * u := by rw [hv, mul_add, mul_one, ← mul_assoc, h1, one_mul]
  refine ⟨↑u⁻¹ * W, ?_, ?_, ?_⟩
  · rw [e, mul_assoc, ← mul_assoc (u : Y →L[ℝ] Y), u.mul_inv, one_mul, h1]
  · rw [e, mul_assoc, ← mul_assoc W, h2, one_mul, u.inv_mul]
  · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun y => ?_
    set z := (↑u⁻¹ : Y →L[ℝ] Y) y with hz
    have h3 : z + (W * Δ) z = y := by
      have : ((u : Y →L[ℝ] Y) * (↑u⁻¹ : Y →L[ℝ] Y)) y = y := by rw [u.mul_inv]; rfl
      rw [hv] at this; exact this
    have h4 : ‖(W * Δ) z‖ ≤ 1 / 2 * ‖z‖ := ((W * Δ).le_opNorm z).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans hs) (norm_nonneg _))
    have h5 : ‖z‖ ≤ ‖y‖ + ‖(W * Δ) z‖ := by
      calc ‖z‖ = ‖y - (W * Δ) z‖ := by rw [← h3, add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    linarith

/-- `1 + b a` is inverted by `1 - b w a` if `w` is the inverse of `1 + a b`; the two products act on different spaces. -/
theorem swap_inverse_two {a : V →L[ℝ] Y} {b : Y →L[ℝ] V} {w : Y →L[ℝ] Y} (h1 : (1 + a ∘L b) * w = 1) (h2 : w * (1 + a ∘L b) = 1) :
    (1 + b ∘L a) * (1 - b ∘L w ∘L a) = 1 ∧ (1 - b ∘L w ∘L a) * (1 + b ∘L a) = 1 := by
  have e1 : ∀ y, w y + a (b (w y)) = y := fun y => DFunLike.congr_fun h1 y
  have e2 : ∀ y, w (y + a (b y)) = y := fun y => DFunLike.congr_fun h2 y
  constructor
  · refine ContinuousLinearMap.ext fun v => ?_
    change v - b (w (a v)) + b (a (v - b (w (a v)))) = v
    have := congrArg b (e1 (a v))
    rw [map_add] at this
    rw [map_sub, map_sub, ← this]
    abel
  · refine ContinuousLinearMap.ext fun v => ?_
    change v + b (a v) - b (w (a (v + b (a v)))) = v
    rw [map_add, e2, add_sub_cancel_right]

theorem bijective_of_isUnit {A : V →L[ℝ] V} (h : IsUnit A) : Function.Bijective A := by
  obtain ⟨u, rfl⟩ := h
  exact Function.bijective_iff_has_inverse.2 ⟨(↑u⁻¹ : V →L[ℝ] V), fun x => DFunLike.congr_fun u.inv_mul x, fun x => DFunLike.congr_fun u.mul_inv x⟩

end Inverse

/-! ## 2. Changes in a neck -/

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **A change `K` of the operator `D` in the neck**: it sees only the neck, `D + K` is an isomorphism, and its inverse is bounded in the neck. `K` need not be compact. -/
structure NeckChange (D : X →L[ℝ] Y) (j : X →L[ℝ] E) (x : E →L[ℝ] X) (c : Y →L[ℝ] Y) (M : ℝ) (K : X →L[ℝ] Y) : Prop where
  right : ∀ v, K (x (j v)) = K v
  left : ∀ v, c (K v) = K v
  norm_K : ‖K‖ ≤ M
  inv : ∃ W : Y →L[ℝ] X, (∀ v, W (D v + K v) = v) ∧ (∀ f, D (W f) + K (W f) = f) ∧ ‖(K ∘L W) ∘L c‖ ≤ M

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **One stabilization is good for all operators with a change in the neck**, uniformly: also for all operators in a ball of a fixed radius around them. -/
theorem eventually_bijective_neck {𝒮 : Stab E F A B} {T : FredholmOp E F} (h : 𝒮.Good T) {D : X →L[ℝ] Y} {Q : Y →L[ℝ] X} (hQ : ∀ f, D (Q f) = f) (hQ' : ∀ v, Q (D v) = v) {j : X →L[ℝ] E} {j' : Y →L[ℝ] F}
    (hm : IsCompactOperator (T.1 ∘L j - j' ∘L D)) {ι : Type*} {l : Filter ι} {x : ι → E →L[ℝ] X} {c : ι → Y →L[ℝ] Y} {M : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ M) (hcM : ∀ᶠ i in l, ‖c i‖ ≤ M)
    (hc : ∀ g : Y →L[ℝ] ℝ, Tendsto (fun i => ‖g ∘L c i‖) l (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ K, NeckChange D j (x i) (c i) M K → ∀ S : E →L[ℝ] F, ‖S - (T.1 + j' ∘L K ∘L x i)‖ < ρ → Function.Bijective (𝒮.opL S) := by
  set P : F × B →L[ℝ] E × A := ((Stab.inv h).symm : F × B →L[ℝ] E × A) with hP
  set m := |M|
  have hm0 : 0 ≤ m := abs_nonneg M
  set W₀ := 2 * (1 + m)
  have hW₀ : 0 < W₀ := by positivity
  set B' := 1 + ‖j'‖ * m * (W₀ * (m * m * ‖P‖))
  have hB' : 0 < B' := by positivity
  -- the two terms which are small in the neck
  have t1 := tendsto_comp_compact (L := (T.1 ∘L j - j' ∘L D) ∘L Q) hcM hc (hm.comp_clm Q)
  have t2 := tendsto_comp_compact (L := 𝒮.π ∘L j ∘L Q) hcM hc (isCompactOperator_of_locallyCompactSpace_dom (𝒮.π ∘L j ∘L Q))
  have t3 : Tendsto (fun i => (1 + m) * (m * (m * (‖Stab.G h‖ * ‖((T.1 ∘L j - j' ∘L D) ∘L Q) ∘L c i‖ + ‖Stab.H h‖ * ‖(𝒮.π ∘L j ∘L Q) ∘L c i‖)))) l (𝓝 0) := by
    simpa using ((((t1.const_mul ‖Stab.G h‖).add (t2.const_mul ‖Stab.H h‖)).const_mul m).const_mul m).const_mul (1 + m)
  refine ⟨1 / (B' * ‖P‖ + 1), by positivity, ?_⟩
  filter_upwards [hx, hcM, t3.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with i h1 h2 h3 K hK S hS
  have n1 : ‖x i‖ ≤ m := h1.trans (le_abs_self M)
  have n2 : ‖c i‖ ≤ m := h2.trans (le_abs_self M)
  have n3 : ‖K‖ ≤ m := hK.norm_K.trans (le_abs_self M)
  obtain ⟨W, w1, w2, w3⟩ := hK.inv
  -- the model
  let X₀ : Y →L[ℝ] Y := 1 + K ∘L Q ∘L c i
  let V₀ : Y →L[ℝ] Y := 1 - (K ∘L W) ∘L c i
  have rs : ∀ f, Q f - W f = Q (K (W f)) := fun f => by
    have := congrArg Q (w2 f)
    rw [map_add, hQ'] at this
    rw [← this]; abel
  have rs' : ∀ f, Q f - W f = W (K (Q f)) := fun f => by
    have := w1 (Q f)
    rw [hQ, map_add] at this
    nth_rewrite 1 [← this]; abel
  have v1 : X₀ * V₀ = 1 := ContinuousLinearMap.ext fun f => by
    change f - K (W (c i f)) + K (Q (c i (f - K (W (c i f))))) = f
    have := congrArg K (rs (c i f))
    rw [map_sub (c i), hK.left, map_sub Q, map_sub K, ← this, map_sub]; abel
  have v2 : V₀ * X₀ = 1 := ContinuousLinearMap.ext fun f => by
    change f + K (Q (c i f)) - K (W (c i (f + K (Q (c i f))))) = f
    have := congrArg K (rs' (c i f))
    rw [map_add (c i), hK.left, map_add W, map_add K, ← this, map_sub]; abel
  have v3 : ‖V₀‖ ≤ 1 + m := (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (w3.trans (le_abs_self M)))
  -- the surface
  let Δ : Y →L[ℝ] Y := K ∘L x i ∘L Stab.G h ∘L j' ∘L c i - K ∘L Q ∘L c i
  have hΔ : Δ = -(K ∘L x i ∘L (Stab.G h ∘L (((T.1 ∘L j - j' ∘L D) ∘L Q) ∘L c i) + Stab.H h ∘L ((𝒮.π ∘L j ∘L Q) ∘L c i))) := ContinuousLinearMap.ext fun f => by
    change K (x i (Stab.G h (j' (c i f)))) - K (Q (c i f)) = -K (x i (Stab.G h (T.1 (j (Q (c i f))) - j' (D (Q (c i f)))) + Stab.H h (𝒮.π (j (Q (c i f))))))
    have e1 := Stab.G_T h (j (Q (c i f)))
    rw [hQ, map_sub, sub_add_eq_add_sub, e1, map_sub, map_sub, hK.right]; abel
  have nΔ : ‖Δ‖ ≤ m * (m * (‖Stab.G h‖ * ‖((T.1 ∘L j - j' ∘L D) ∘L Q) ∘L c i‖ + ‖Stab.H h‖ * ‖(𝒮.π ∘L j ∘L Q) ∘L c i‖)) := by
    rw [hΔ, norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul n3 ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul n1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hm0)) (norm_nonneg _) hm0)
    · exact ContinuousLinearMap.opNorm_comp_le _ _
    · exact ContinuousLinearMap.opNorm_comp_le _ _
  obtain ⟨w, k1, k2, k3⟩ := exists_inverse_add v1 v2 ((mul_le_mul v3 nΔ (norm_nonneg _) (by positivity)).trans h3.le)
  have k3' : ‖w‖ ≤ W₀ := k3.trans (mul_le_mul_of_nonneg_left v3 zero_le_two)
  -- from `Y` to `F × B`
  let a : F × B →L[ℝ] Y := K ∘L x i ∘L ContinuousLinearMap.fst ℝ E A ∘L P
  let b : Y →L[ℝ] F × B := ContinuousLinearMap.inl ℝ F B ∘L j' ∘L c i
  have e2 : X₀ + Δ = 1 + a ∘L b := by
    change 1 + K ∘L Q ∘L c i + (K ∘L x i ∘L Stab.G h ∘L j' ∘L c i - K ∘L Q ∘L c i) = 1 + K ∘L x i ∘L Stab.G h ∘L j' ∘L c i
    abel
  rw [e2] at k1 k2
  obtain ⟨q1, q2⟩ := swap_inverse_two k1 k2
  let V : F × B →L[ℝ] F × B := 1 - b ∘L w ∘L a
  have nb : ‖b‖ ≤ ‖j'‖ * m := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    change ‖(j' (c i y), (0 : B))‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    exact (j'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((c i).le_opNorm y).trans (mul_le_mul_of_nonneg_right n2 (norm_nonneg _))) (norm_nonneg _))
  have na : ‖a‖ ≤ m * m * ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    change ‖K (x i (P y).1)‖ ≤ _
    calc _ ≤ ‖K‖ * (‖x i‖ * ‖(P y).1‖) := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((x i).le_opNorm _) (norm_nonneg _))
      _ ≤ m * (m * (‖P‖ * ‖y‖)) := mul_le_mul n3 (mul_le_mul n1 ((norm_fst_le _).trans (P.le_opNorm y)) (norm_nonneg _) hm0) (by positivity) hm0
      _ = _ := by ring
  have nV : ‖V‖ ≤ B' := by
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul nb ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul k3' na (norm_nonneg _) hW₀.le)) (norm_nonneg _) (by positivity))
  -- the perturbation
  let d : F × B →L[ℝ] F × B := ContinuousLinearMap.inl ℝ F B ∘L (S - (T.1 + j' ∘L K ∘L x i)) ∘L ContinuousLinearMap.fst ℝ E A ∘L P
  have nd : ‖d‖ ≤ ‖S - (T.1 + j' ∘L K ∘L x i)‖ * ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
    change ‖((S - (T.1 + j' ∘L K ∘L x i)) (P y).1, (0 : B))‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (P.le_opNorm y)) (norm_nonneg _))
  have nVd : ‖-(V * d)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul nV (nd.trans (mul_le_mul_of_nonneg_right hS.le (norm_nonneg _))) (norm_nonneg _) hB'.le)) ?_
    rw [one_div, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  have hu : IsUnit (1 + b ∘L a + d) := by
    have e3 : 1 + b ∘L a + d = (1 + b ∘L a) * (1 + V * d) := by rw [mul_add, mul_one, ← mul_assoc, q1, one_mul]
    rw [e3]
    refine IsUnit.mul ⟨⟨_, V, q1, q2⟩, rfl⟩ ?_
    have := (Units.oneSub (-(V * d)) nVd).isUnit
    rwa [Units.val_oneSub, sub_neg_eq_add] at this
  have e4 : ∀ v, 𝒮.opL S (P v) = (1 + b ∘L a + d) v := fun v => by
    have p1 : (𝒮.op T).1 (P v) = v := (Stab.inv h).apply_symm_apply v
    have p2 : T.1 (P v).1 + 𝒮.c (P v).2 = v.1 := congrArg Prod.fst p1
    have p3 : 𝒮.π (P v).1 = v.2 := congrArg Prod.snd p1
    rw [Stab.opL_apply]
    refine Prod.ext ?_ ?_
    · change S (P v).1 + 𝒮.c (P v).2 = v.1 + j' (c i (K (x i (P v).1))) + (S (P v).1 - (T.1 (P v).1 + j' (K (x i (P v).1))))
      rw [hK.left, ← p2]; abel
    · change 𝒮.π (P v).1 = v.2 + 0 + 0
      rw [p3, add_zero, add_zero]
  have hb := bijective_of_isUnit hu
  have e5 : ⇑(𝒮.opL S) ∘ ⇑(Stab.inv h).symm = ⇑(1 + b ∘L a + d) := funext e4
  rw [← e5] at hb
  exact (Function.Bijective.of_comp_iff _ (Stab.inv h).symm.bijective).1 hb

/-! ## 3. Paths -/

/-- **The transport through the stabilization along paths of changes in the neck.** For large `i` let `S` be a path of operators, continuous in the norm, at the distance less than `ρ` from operators `T + j' K x_i` with changes `K` in the neck. Then the stabilization is good along the path, and the transport from the
beginning to the end is the one of the determinant bundle. -/
theorem eventually_move_neck_path {𝒮 : Stab E F A B} {T : FredholmOp E F} (h : 𝒮.Good T) {D : X →L[ℝ] Y} {Q : Y →L[ℝ] X} (hQ : ∀ f, D (Q f) = f) (hQ' : ∀ v, Q (D v) = v) {j : X →L[ℝ] E} {j' : Y →L[ℝ] F}
    (hm : IsCompactOperator (T.1 ∘L j - j' ∘L D)) {ι : Type*} {l : Filter ι} {x : ι → E →L[ℝ] X} {c : ι → Y →L[ℝ] Y} {M : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ M) (hcM : ∀ᶠ i in l, ‖c i‖ ≤ M)
    (hc : ∀ g : Y →L[ℝ] ℝ, Tendsto (fun i => ‖g ∘L c i‖) l (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in l, ∀ S : I → FredholmOp E F, Continuous S → (∀ t, ∃ K, NeckChange D j (x i) (c i) M K ∧ ‖(S t).1 - (T.1 + j' ∘L K ∘L x i)‖ < ρ) →
      ∃ hS : ∀ t, 𝒮.Good (S t), ∀ {o : ∀ t, Or (S t)}, IsOrn S o → ∀ r : Or T, Stab.move h (hS 0) r = o 0 → Stab.move h (hS 1) r = o 1 := by
  obtain ⟨ρ, hρ, H⟩ := eventually_bijective_neck h hQ hQ' hm hx hcM hc
  refine ⟨ρ, hρ, H.mono fun i hi S hS hK => ?_⟩
  have g : ∀ t, 𝒮.Good (S t) := fun t => by
    obtain ⟨K, h1, h2⟩ := hK t
    exact hi K h1 _ h2
  refine ⟨g, fun ho r hr => ?_⟩
  rw [← Stab.move_move h (g 0) (g 1), hr]
  exact Stab.move_isOrn S hS g ho

end SFT.Orientation
