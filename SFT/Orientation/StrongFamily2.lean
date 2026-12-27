import SFT.Orientation.StrongFamily
import SFT.Building.EndRate
import SFT.Building.MapAsymptotic

/-!
# Strong continuity of families of substitutions on forms and sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §13 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §1.1 and §2.2 (sc-continuity of the action by reparametrization).

Let `e_t` be a family of substitutions (`StrongSubst`), `De_t` a family of linear maps `T_yS → T_{e_t(y)}S` (`StrongDiff`) and `c_t` a family of coefficients (`StrongCoeff`).

* **`strong_forms`**: the operators `(T_t ζ)(y) v = c_t(y) ζ(e_t y)(De_t v)` on the forms of type `(0,1)` depend continuously on `t` for each `ζ`, and their norms are locally bounded.
* **`strong_secs`**: the same for `(T_t ζ)(y) = c_t(y) ζ(e_t y)` on the sections. Here `W` has no nodal pairs, `W.D = ∅`; then the sections vanish at all points of `W`, and no limits at nodal points occur.
* `StrongSubst.inv` (in `SFT.Orientation.StrongFamily`), **`StrongDiff.inv`**, **`StrongCoeff.inv`**: the inverse families satisfy the same conditions.
* `StrongDiff.of_mfderiv`: the condition at the points of `W` holds if `De_t` is the derivative of `e_t` near them.
* **`strong_const`**: a family `σ_t` which decays at the points of `W` with its derivatives, in every weight and locally uniformly in `t`, is a continuous family of sections. It is applied to `c_t - lim c_t` for coefficients with constant limits at the punctures; again `W.D = ∅`.
* `strongDiff_id`, `StrongCoeff.of_isCoeff`: the constant families satisfy the conditions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {φ : X.S → OpenPartialHomeomorph X.S ℂ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {e e' : ℝ → X.S → X.S}

/-! ## 1. More on coefficients -/

/-- Functions of `t` only. -/
theorem EndBdd.of_param {t₀ : ℝ} {f : ℝ → V} (hf : ContinuousAt f t₀) : EndBdd t₀ fun t _ => f t := by
  refine ⟨0, Eventually.of_forall fun t p _ => contDiffAt_const, fun k => ⟨‖f t₀‖ + 1, ?_⟩⟩
  filter_upwards [hf.norm.eventually (gt_mem_nhds (lt_add_one ‖f t₀‖))] with t ht p _
  rcases k with - | k
  · rw [norm_iteratedFDeriv_zero]; exact ht.le
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero]; positivity

namespace StrongCoeff
variable {c d : ℝ → X.S → V}

/-- The family `0`. -/
theorem zero : StrongCoeff W φ fun _ _ => (0 : V) :=
  ⟨fun _ _ _ => contMDiffAt_const, fun _ _ _ => ⟨0, fun k => ⟨0, Eventually.of_forall fun _ _ _ => by rw [iteratedFDeriv_fun_zero]; simp⟩⟩⟩

/-- Sums of two families. -/
theorem add (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) (h : StrongCoeff W φ c) (h' : StrongCoeff W φ d) : StrongCoeff W φ fun t y => c t y + d t y :=
  .of_endBdd (fun t y hy => (h.smooth t y hy).add (h'.smooth t y hy)) fun t₀ x hx => (h.endBdd hx (hφ x hx) t₀).add (h'.endBdd hx (hφ x hx) t₀)

/-- Finite sums. -/
theorem sum (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {ι : Type*} (s : Finset ι) {c : ι → ℝ → X.S → V} (h : ∀ i, StrongCoeff W φ (c i)) :
    StrongCoeff W φ fun t y => ∑ i ∈ s, c i t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hφ ih

/-- The substitution in a family of coefficients. -/
theorem subst (h : StrongCoeff W φ c) (he : StrongSubst W φ e e') : StrongCoeff W φ fun t y => c t (e t y) := by
  refine .of_endBdd (fun t y hy => ContMDiffAt.comp (g := fun q : ℝ × X.S => c q.1 q.2) (f := fun q : ℝ × X.S => (q.1, e q.1 q.2)) (t, y) (h.smooth t _ (he.notMem t hy))
    (contMDiffAt_fst.prodMk he.smooth.contMDiffAt)) fun t₀ x hx => ?_
  obtain ⟨ϑ, s₀, h1⟩ := he.rot t₀ x hx
  refine ((h.endBdd hx (he.chart x hx) t₀).subst (r := fun t _ => (0, ϑ t)) (EndBdd.of_param (continuousAt_const.prodMk h1.self_of_nhds.1.continuousAt))).congr (s₁ := s₀) ?_
  filter_upwards [h1] with t ht p hp
  rw [ht.2 p hp, show p + (0, ϑ t) = (p.1, p.2 + ϑ t) from Prod.ext (add_zero _) rfl]

end StrongCoeff

/-! ## 2. Maps -/

/-- **`v ↦ Λ_t (v ∘ e_t)` on the maps which vanish at the points of `W`**: bounds on every level, locally uniform in `t`. -/
theorem strong_free {Λ : ℝ → X.S → F →L[ℝ] G} (hΛ : StrongCoeff W φ Λ) (he : StrongSubst W φ e e') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (t₀ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ v : (W.free.sp F ℓ hℓ) m, ∃ w : (W.free.sp G ℓ hℓ) m,
      (∀ y ∉ W.pts, W.free.ev G hℓ m y w = Λ t y (W.free.ev F hℓ m (e t y) v)) ∧ ‖w‖ ≤ C * ‖v‖ := by
  obtain ⟨C, h0, hC⟩ := he.exists_bound (F := F) hℓ m t₀
  obtain ⟨D, h1, hD⟩ := hΛ.exists_bound he.chart hℓ m t₀
  refine ⟨D * C, mul_nonneg h1 h0, ?_⟩
  filter_upwards [hC, hD] with t h2 h3 v
  obtain ⟨u, hu, hu'⟩ := h2 v
  obtain ⟨T, hT⟩ := (hΛ.isCoeff he.chart t).exists_op hℓ
  refine ⟨T m u, fun y _ => by rw [hT, hu], ?_⟩
  calc ‖T m u‖ ≤ D * ‖u‖ := h3 u _ fun y _ => hT m u y
    _ ≤ D * (C * ‖v‖) := mul_le_mul_of_nonneg_left hu' h1
    _ = D * C * ‖v‖ := (mul_assoc _ _ _).symm

/-- The maps vanish at the points of `W`. -/
lemma free_zero {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} (v : (W.free.sp F ℓ hℓ) m) {x : X.S} (hx : x ∈ W.pts) : W.free.ev F hℓ m x v = 0 :=
  (EndSystem.mem_free.1 (EndSystem.ev_mem v)).1 x hx

/-- **The two assertions for operators which are given by such a formula** after embeddings of the spaces into spaces of maps. -/
theorem strong_of_free {E E' : ScBanach} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {m : ℕ} {Λ : ℝ → X.S → F →L[ℝ] G} (hΛ : StrongCoeff W φ Λ) (he : StrongSubst W φ e e')
    (I : ∀ m, E m →L[ℝ] (W.free.sp F ℓ hℓ) m) (I' : ∀ m, E' m →L[ℝ] (W.free.sp G ℓ hℓ) m)
    (hI : ∀ v y, W.free.ev F hℓ m y (I m (E.incl m v)) = W.free.ev F hℓ (m + 1) y (I (m + 1) v))
    (hI' : ∀ v y, W.free.ev G hℓ m y (I' m (E'.incl m v)) = W.free.ev G hℓ (m + 1) y (I' (m + 1) v))
    {K : ℝ} (hK : ∀ v : E' m, ‖v‖ ≤ K * ‖I' m v‖) (hK' : ∀ v : E' (m + 1), ‖v‖ ≤ K * ‖I' (m + 1) v‖)
    (hR : ∀ (u : E' m) (w : (W.free.sp G ℓ hℓ) (m + 1)), (∀ y, W.free.ev G hℓ (m + 1) y w = W.free.ev G hℓ m y (I' m u)) → ∃ v, I' (m + 1) v = w)
    (T : ℝ → E m →L[ℝ] E' m) (hT : ∀ t ζ, ∀ y ∉ W.pts, W.free.ev G hℓ m y (I' m (T t ζ)) = Λ t y (W.free.ev F hℓ m (e t y) (I m ζ))) :
    (∀ ζ, Continuous fun t => T t ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T t‖ ≤ M := by
  have hK0 : ∀ {k} {v : E' k}, ‖v‖ ≤ K * ‖I' k v‖ → ‖v‖ ≤ |K| * ‖I' k v‖ := fun h => h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  have hb : ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T t‖ ≤ M := fun t₀ => by
    obtain ⟨C, h0, hC⟩ := strong_free hΛ he hℓ m t₀
    refine ⟨|K| * (C * ‖I m‖), hC.mono fun t ht => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_⟩
    obtain ⟨w, h1, h2⟩ := ht (I m ζ)
    have e1 : I' m (T t ζ) = w := EndSystem.ev_injective fun y => by
      by_cases hy : y ∈ W.pts
      · rw [free_zero _ hy, free_zero _ hy]
      · rw [hT t ζ y hy, h1 y hy]
    calc ‖T t ζ‖ ≤ |K| * ‖w‖ := e1 ▸ hK0 (hK _)
      _ ≤ |K| * (C * (‖I m‖ * ‖ζ‖)) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ((I m).le_opNorm ζ) h0)) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨fun ζ => continuous_iff_continuousAt.2 fun t₀ => ?_, hb⟩
  refine strong_of_level (Λ := fun y u => W.free.ev G hℓ m y (I' m u)) (fun y => ((W.free.ev G hℓ m y).comp (I' m)).continuous) (fun u w h => ?_) (hb t₀) ?_ (fun y ζ => ?_) ζ
  · have h1 : I' m (u - w) = 0 := by rw [map_sub, EndSystem.ev_injective h, sub_self]
    have h2 := hK (u - w)
    rw [h1, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  · obtain ⟨C, h0, hC⟩ := strong_free hΛ he hℓ (m + 1) t₀
    refine ⟨|K| * (C * ‖I (m + 1)‖), hC.mono fun t ht v => ?_⟩
    obtain ⟨w, h1, h2⟩ := ht (I (m + 1) v)
    have h3 : ∀ y, W.free.ev G hℓ (m + 1) y w = W.free.ev G hℓ m y (I' m (T t (E.incl m v))) := fun y => by
      by_cases hy : y ∈ W.pts
      · rw [free_zero _ hy, free_zero _ hy]
      · rw [hT t _ y hy, h1 y hy, hI]
    obtain ⟨u, hu⟩ := hR _ w h3
    refine ⟨u, ?_, ?_⟩
    · have h4 : I' m (E'.incl m u - T t (E.incl m v)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact EndSystem.ev_injective fun y => by rw [hI', hu, h3]
      have h5 := hK (E'.incl m u - T t (E.incl m v))
      rw [h4, norm_zero, mul_zero] at h5
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
    · calc ‖u‖ ≤ |K| * ‖w‖ := hu ▸ hK0 (hK' _)
        _ ≤ |K| * (C * (‖I (m + 1)‖ * ‖v‖)) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ((I (m + 1)).le_opNorm v) h0)) (abs_nonneg _)
        _ = _ := by ring
  · by_cases hy : y ∈ W.pts
    · simp only [free_zero _ hy]; exact continuousAt_const
    · simp only [hT _ ζ y hy]
      have h1 : ContinuousAt (fun t => Λ t y) t₀ := ContinuousAt.comp (g := fun q : ℝ × X.S => Λ q.1 q.2) (f := fun t => (t, y)) (hΛ.smooth t₀ y hy).continuousAt (Continuous.prodMk_left y).continuousAt
      have h2 : ContinuousAt (fun t => W.free.ev F hℓ m (e t y) (I m ζ)) t₀ :=
        ((EndSystem.mem_maps.1 (EndSystem.ev_mem (I m ζ))).1.comp (he.smooth.continuous.comp (Continuous.prodMk_left y))).continuousAt
      exact h1.clm_apply h2

/-! ## 3. Sections -/

section Secs
variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ)

/-- Without nodal pairs the maps are those which vanish at the points of `W`. -/
theorem exists_free (hD : W.D = ∅) : ∃ (I : ScOperator (W.sp F ℓ hℓ) (W.free.sp F ℓ hℓ)) (I' : ScOperator (W.free.sp F ℓ hℓ) (W.sp F ℓ hℓ)),
    (∀ m v y, W.free.ev F hℓ m y (I m v) = W.ev F hℓ m y v) ∧ ∀ m v y, W.ev F hℓ m y (I' m v) = W.free.ev F hℓ m y v := by
  have hΓ : W.pts = W.Γ := by rw [EndSystem.pts, hD]; ext x; simp
  have h1 : ∀ m (h : X.S → F), h ∈ W.maps F ℓ hℓ m ↔ h ∈ W.free.maps F ℓ hℓ m := fun m h => by
    rw [EndSystem.mem_maps, EndSystem.mem_maps, EndSystem.free_pts, hD]
    exact and_congr_right fun _ => and_congr (by rw [show W.free.Γ = W.pts from rfl, hΓ]) Iff.rfl
  obtain ⟨I, hI⟩ := EndSystem.exists_opTo (E := W.sp F ℓ hℓ) (W := W.free) (hℓ := hℓ) (fun y => W.ev F hℓ 0 y) fun m v => by
    simp only [EndSystem.ev_toBase]; exact (h1 m _).1 (EndSystem.ev_mem v)
  obtain ⟨I', hI'⟩ := EndSystem.exists_opTo (E := W.free.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (fun y => W.free.ev F hℓ 0 y) fun m v => by
    simp only [EndSystem.ev_toBase]; exact (h1 m _).2 (EndSystem.ev_mem v)
  exact ⟨I, I', fun m v y => by rw [hI, EndSystem.ev_toBase], fun m v y => by rw [hI', EndSystem.ev_toBase]⟩

/-- **Strong continuity on the sections**, for `W` without nodal pairs. -/
theorem strong_secs {B : W.EndBundle F} (hB : B.IsMatched) (hD : W.D = ∅) {c : ℝ → X.S → F →L[ℝ] F} (he : StrongSubst W φ e e') (hc : StrongCoeff W φ c) (m : ℕ)
    (T : ℝ → (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) m) (hT : ∀ t ζ, ∀ y ∉ W.pts, sev hB hℓ m y (T t ζ) = c t y (sev hB hℓ m (e t y) ζ)) :
    (∀ ζ, Continuous fun t => T t ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T t‖ ≤ M := by
  obtain ⟨I, I', hI, hI'⟩ := exists_free (F := F) hℓ hD
  have hinv : ∀ k (v : (W.sp F ℓ hℓ) k), I' k (I k v) = v := fun k v => EndSystem.ev_injective fun y => by rw [hI', hI]
  have hv : ∀ k (v : (sec hB ℓ hℓ) k) y, W.free.ev F hℓ k y ((I k ∘L incS hB hℓ k) v) = sev hB hℓ k y v := fun k v y => hI k _ y
  have hi : ∀ (v : (sec hB ℓ hℓ) (m + 1)) y, sev hB hℓ m y ((sec hB ℓ hℓ).incl m v) = sev hB hℓ (m + 1) y v := fun v y => by
    rw [← sev_base, ← sev_base hB (m := m + 1)]; rfl
  have hn : ∀ k (v : (sec hB ℓ hℓ) k), ‖v‖ ≤ ‖I' k‖ * ‖(I k ∘L incS hB hℓ k) v‖ := fun k v => by
    have h1 := (I' k).le_opNorm (I k (incS hB hℓ k v))
    rwa [hinv] at h1
  refine strong_of_free (E := sec hB ℓ hℓ) (E' := sec hB ℓ hℓ) hℓ hc he (fun k => I k ∘L incS hB hℓ k) (fun k => I k ∘L incS hB hℓ k)
    (fun v y => by rw [hv, hv, hi]) (fun v y => by rw [hv, hv, hi]) (K := max ‖I' m‖ ‖I' (m + 1)‖)
    (fun v => (hn m v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (fun v => (hn (m + 1) v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    (fun u w hw => ?_) T fun t ζ y hy => by rw [hv, hv, hT t ζ y hy]
  obtain ⟨v, hv'⟩ := exists_sec hB (hℓ := hℓ) (m := m + 1) (h := fun y => sev hB hℓ m y u) ⟨by
    have h1 := EndSystem.ev_mem (I' (m + 1) w)
    simpa only [hI', hw, hv] using h1, fun y _ => sev_proj hB u y⟩
  exact ⟨v, EndSystem.ev_injective fun y => by rw [hv, hv', hw, hv]⟩

end Secs

/-! ## 4. Forms -/

variable (W φ) in
/-- **A family of derivatives over `e_t`**: linear maps `De_t(y) : T_yS → T_{e_t(y)}S`, smooth in `(t, y)` off the points of `W`, which near `x ∈ W` are the derivatives of the rotations: the vector with the coordinate `z β` at the point with the coordinate `z`
is mapped to the vector with the coordinate `z' β` at the point with the coordinate `z'`. -/
structure StrongDiff (e : ℝ → X.S → X.S) (De : ℝ → X.S → E2 →L[ℝ] E2) : Prop where
  smooth : ∀ t, ∀ y ∉ W.pts, ∀ (ψ ψ' : OpenPartialHomeomorph X.S ℂ) (c c' : X.S), X.IsHolChart ψ c → X.IsHolChart ψ' c' → e t y ∈ ψ.source → y ∈ ψ'.source →
    ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => X.dφ ψ (e q.1 q.2) (De q.1 q.2 (X.vec ψ' q.2 b))) (t, y)
  rot : ∀ t₀, ∀ x ∈ W.pts, ∃ s₀ : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ∀ b : ℂ,
    De t (X.polar (φ x) p) (X.vec (φ x) (X.polar (φ x) p) (expPolar p * b)) = X.vec (φ x) (e t (X.polar (φ x) p)) (φ x (e t (X.polar (φ x) p)) * b)

section Forms
variable {De : ℝ → X.S → E2 →L[ℝ] E2}

/-- The derivative of a holomorphic coordinate in another one is complex linear. -/
lemma dφ_vec_mul {ψ ψ' : OpenPartialHomeomorph X.S ℂ} {c c' y : X.S} (hψ : X.IsHolChart ψ c) (hψ' : X.IsHolChart ψ' c') (h : y ∈ ψ.source) (h' : y ∈ ψ'.source) (q b : ℂ) :
    X.dφ ψ y (X.vec ψ' y (q * b)) = q * X.dφ ψ y (X.vec ψ' y b) := by
  have h1 := anti_mul (K := -ContinuousLinearMap.mul ℝ ℂ Complex.I) (η := X.dφ ψ y) (fun v => by
    have h2 : X.dφ ψ y (X.j.J y v) = Complex.I * X.dφ ψ y v := (hψ.2.2 y h).2 v
    rw [h2]; simp) hψ' h' q b
  rw [h1]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, _root_.neg_apply, ContinuousLinearMap.mul_apply', Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im q]
  ring

/-- The matrix of `De_t` with respect to the fields `∂_s` of the covering, cut off by the partition, is a family of coefficients. -/
theorem strongCoeff_lam (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (a b : W.cov.Idx) :
    StrongCoeff W φ fun t y => (W.part a y * EndBundle.cf b (e t y)) • EndBundle.lam (W.cov.ch b) (e t y) (De t y (X.ds (W.cov.ch a) y)) := by
  refine .of_endBdd (fun t y hy => ?_) fun t₀ x hx => ?_
  · have hec : ContinuousAt (fun q : ℝ × X.S => e q.1 q.2) (t, y) := he.smooth.continuous.continuousAt
    rcases part_cases a hy with h1 | ⟨h1, h1'⟩
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_snd (p := (t, y))).eventually h1] with q hq
      rw [hq, zero_mul, zero_smul]
    rcases part_cases b (he.notMem t hy) with h2 | ⟨h2, h2'⟩
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hec.eventually h2] with q hq
      rw [EndBundle.cf, hq, zero_div, mul_zero, zero_smul]
    have ha := W.cov.isHol a
    have hb := W.cov.isHol b
    have k1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X.S => W.part a q.2) (t, y) := (W.part a).contMDiff.contMDiffAt.comp (t, y) contMDiffAt_snd
    have k2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X.S => EndBundle.cf b (e q.1 q.2)) (t, y) :=
      ContMDiffAt.comp (g := EndBundle.cf (W := W) b) (f := fun q : ℝ × X.S => e q.1 q.2) (t, y) (smooth_cf b _) he.smooth.contMDiffAt
    have k3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => W.cov.ch a q.2) (t, y) :=
      ContMDiffAt.comp (g := W.cov.ch a) (f := fun q : ℝ × X.S => q.2) (t, y) (ha.smooth _ h1) contMDiffAt_snd
    have k4 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => W.cov.ch b (e q.1 q.2)) (t, y) :=
      ContMDiffAt.comp (g := W.cov.ch b) (f := fun q : ℝ × X.S => e q.1 q.2) (t, y) (hb.smooth _ h2) he.smooth.contMDiffAt
    have k5 := hd.smooth t y hy _ _ _ _ hb ha h2 h1 1
    have k6 := hd.smooth t y hy _ _ _ _ hb ha h2 h1 Complex.I
    let g : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun w => (w.1.1 * w.1.2) • ((-2 * Real.pi * w.2.1.2)⁻¹ * ((-2 * Real.pi * w.2.1.1 : ℂ).re • w.2.2.1 + (-2 * Real.pi * w.2.1.1 : ℂ).im • w.2.2.2))
    have hg : ContDiffAt ℝ ∞ g ((W.part a y, EndBundle.cf b (e t y)), (W.cov.ch a y, W.cov.ch b (e t y)), (X.dφ (W.cov.ch b) (e t y) (De t y (X.vec (W.cov.ch a) y 1)), X.dφ (W.cov.ch b) (e t y) (De t y (X.vec (W.cov.ch a) y Complex.I)))) := by
      have n1 : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) => (-2 * Real.pi * w.2.1.2 : ℂ) := contDiff_const.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
      have n2 : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) => (-2 * Real.pi * w.2.1.1 : ℂ) := contDiff_const.mul (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
      have n3 := (Complex.reCLM.contDiff.comp n2).smul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd) : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) => w.2.2.1)
      have n4 := (Complex.imCLM.contDiff.comp n2).smul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd) : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) => w.2.2.2)
      have n5 : ContDiff ℝ ∞ fun w : (ℝ × ℝ) × (ℂ × ℂ) × (ℂ × ℂ) => w.1.1 * w.1.2 := (contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)
      exact n5.contDiffAt.smul ((n1.contDiffAt.inv (mul_ne_zero (by simp [Real.pi_ne_zero]) h2')).mul (n3.add n4).contDiffAt)
    refine (hg.contMDiffAt.comp (t, y) ((k1.prodMk_space k2).prodMk_space ((k3.prodMk_space k4).prodMk_space (k5.prodMk_space k6)))).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    simp only [g, comp_apply, EndBundle.lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', NodedSurface.ds]
    congr 2
    conv_lhs => rw [show (-2 * Real.pi * W.cov.ch a q.2 : ℂ) = (-2 * Real.pi * W.cov.ch a q.2 : ℂ).re • (1 : ℂ) + (-2 * Real.pi * W.cov.ch a q.2 : ℂ).im • Complex.I by
      simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im _).symm]
    simp only [map_add, map_smul]
  · obtain ⟨ϑ, s₀, h1⟩ := he.rot t₀ x hx
    have hφ := he.chart x hx
    obtain ⟨s₁, h2⟩ := hφ.exists_polar_nhds (part_near ⟨x, hx⟩)
    by_cases hab : a = Sum.inr ⟨x, hx⟩ ∧ b = Sum.inr ⟨x, hx⟩
    · obtain ⟨rfl, rfl⟩ := hab
      set χ := W.cov.ch (Sum.inr ⟨x, hx⟩)
      have hχ : X.IsHolChart χ x := W.cov.isHol (Sum.inr ⟨x, hx⟩)
      obtain ⟨q, hq, -, hq1⟩ := hφ.exists_ds_factor hχ
      obtain ⟨q', hq', -, hq1'⟩ := hχ.exists_ds_factor hφ
      obtain ⟨s₂, h3⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (hq1.and (hq1'.and ((show ∀ᶠ y in 𝓝 x, y ∈ (φ x).source from (φ x).open_source.mem_nhds hφ.1).and (show ∀ᶠ y in 𝓝 x, y ∈ χ.source from χ.open_source.mem_nhds hχ.1))))))
      obtain ⟨s₃, h4⟩ := hd.rot t₀ x hx
      have k1 : BddEnd fun p => q (χ ((φ x).symm (expPolar p))) := bddEnd_polar (a := fun z => q (χ ((φ x).symm z))) (by
        have hs0 : (φ x).symm 0 = x := by rw [← hφ.2.1, (φ x).left_inv hφ.1]
        have ht0 : (0 : ℂ) ∈ (φ x).target := by rw [← hφ.2.1]; exact (φ x).map_source hφ.1
        have hc0 : ContinuousAt (φ x).symm 0 := (φ x).continuousAt_symm ht0
        filter_upwards [(φ x).open_target.mem_nhds ht0, hc0.eventually (χ.open_source.mem_nhds (by rw [hs0]; exact hχ.1))] with z hz hz'
        exact hq.contDiffAt.comp z (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := χ) z (hχ.smooth _ hz') (hφ.smooth_symm _ hz))))
      have k2 : BddEnd fun p => q' (expPolar p) := bddEnd_polar (Eventually.of_forall fun z => hq'.contDiffAt)
      have k3 : EndBdd t₀ fun t p => q' (expPolar (p + (0, ϑ t))) := (EndBdd.of_bddEnd k2).subst (EndBdd.of_param (continuousAt_const.prodMk h1.self_of_nhds.1.continuousAt))
      refine (((EndBdd.of_bddEnd k1).prodMk k3).comp (g := fun w : ℂ × ℂ => w.1 * w.2) (contDiff_fst.mul contDiff_snd)).congr (s₁ := max (max s₀ s₁) (max s₂ s₃)) ?_
      filter_upwards [h1, h4] with t h5 h6 p hp
      simp only [max_le_iff] at hp
      obtain ⟨⟨p0, p1⟩, p2, p3⟩ := hp
      set y := X.polar (φ x) p
      have hey : e t y = X.polar (φ x) (p.1, p.2 + ϑ t) := h5.2 p p0
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := h3 p p2
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h3 (p.1, p.2 + ϑ t) p2
      have hp1 := (h2 p p1).2.1
      have hp2 := (h2 (p.1, p.2 + ϑ t) p1).2.2.1
      rw [← hey] at r2 r3 r4 r5 r6 hp2
      have hy1 : φ x y = expPolar p := (φ x).right_inv m1
      have hy2 : φ x (e t y) = expPolar (p + (0, ϑ t)) := by
        rw [hey, show p + (0, ϑ t) = (p.1, p.2 + ϑ t) from Prod.ext (add_zero _) rfl]; exact (φ x).right_inv r1
      have hχ0 : χ (e t y) ≠ 0 := fun h0 => r2 (by
        have : e t y = x := χ.injOn r6 hχ.1 (h0.trans hχ.2.1.symm)
        rw [this]; exact hx)
      change q (χ y) * q' (expPolar (p + (0, ϑ t))) = _
      have e1 : X.ds χ y = X.vec (φ x) y (expPolar p * (q (χ y) * (-2 * Real.pi))) := by
        rw [← hφ.vec_dφ m5 (X.ds χ y), m3, hy1]; congr 1; ring
      have e2 : X.dφ χ (e t y) (De t y (X.ds χ y)) = q (χ y) * (q' (expPolar (p + (0, ϑ t))) * (-2 * Real.pi * χ (e t y))) := by
        rw [e1, h6 p p3, show φ x (e t y) * (q (χ y) * (-2 * Real.pi)) = q (χ y) * (-2 * Real.pi * φ x (e t y)) by ring, dφ_vec_mul hχ hφ r6 r5]
        change q (χ y) * X.dφ χ (e t y) (X.ds (φ x) (e t y)) = _
        rw [r4, hy2]
      have h7 : (-2 * Real.pi * χ (e t y) : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) hχ0
      rw [hp1, hp2, one_mul, one_smul, EndBundle.lam, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', e2]
      field_simp
    · refine (EndBdd.of_bddEnd (t₀ := t₀) (BddEnd.const (0 : ℂ))).congr (s₁ := max s₀ s₁) ?_
      filter_upwards [h1] with t h5 p hp
      obtain ⟨p0, p1⟩ := max_le_iff.1 hp
      rw [h5.2 p p0]
      rcases not_and_or.1 hab with h | h
      · rw [(h2 p p1).2.2.2 a h, zero_mul, zero_smul]
      · rw [EndBundle.cf, (h2 (p.1, p.2 + ϑ t) p1).2.2.2 b h, zero_div, mul_zero, zero_smul]

open Classical in
/-- The coefficients of the operator on the tuples. -/
def formCoef (B : W.EndBundle F) (e : ℝ → X.S → X.S) (De : ℝ → X.S → E2 →L[ℝ] E2) (c : ℝ → X.S → F →L[ℝ] F) (t : ℝ) (y : X.S) : (W.cov.Idx → F) →L[ℝ] W.cov.Idx → F :=
  ∑ a, ∑ b, ((ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => F) a).comp
    ((((W.part a y * EndBundle.cf b (e t y)) • EndBundle.lam (W.cov.ch b) (e t y) (De t y (X.ds (W.cov.ch a) y))).re • (c t y ∘L B.P (e t y)) -
      ((W.part a y * EndBundle.cf b (e t y)) • EndBundle.lam (W.cov.ch b) (e t y) (De t y (X.ds (W.cov.ch a) y))).im • (c t y ∘L B.K (e t y))))).comp (ContinuousLinearMap.proj b)

/-- They form a family of coefficients. -/
theorem strongCoeff_formCoef (B : W.EndBundle F) {c : ℝ → X.S → F →L[ℝ] F} (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hc : StrongCoeff W φ c) :
    StrongCoeff W φ (formCoef B e De c) := by
  classical
  refine .sum he.chart _ fun a => .sum he.chart _ fun b => ?_
  have hP := (StrongCoeff.of_isCoeff (φ := φ) he.chart B.P_coeff).subst he
  have hK := (StrongCoeff.of_isCoeff (φ := φ) he.chart B.K_coeff).subst he
  have h1 := ((strongCoeff_lam he hd a b).prodMk he.chart (hc.prodMk he.chart (hP.prodMk he.chart hK))).comp he.chart
    (g := fun w : ℂ × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) => w.1.re • (w.2.1 ∘L w.2.2.1) - w.1.im • (w.2.1 ∘L w.2.2.2)) (by
      have n1 : ContDiff ℝ ∞ fun w : ℂ × (F →L[ℝ] F) × (F →L[ℝ] F) × (F →L[ℝ] F) => w.2.1 := contDiff_fst.comp contDiff_snd
      exact ((Complex.reCLM.contDiff.comp contDiff_fst).smul (n1.clm_comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).sub
        ((Complex.imCLM.contDiff.comp contDiff_fst).smul (n1.clm_comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  exact h1.clm he.chart ((ContinuousLinearMap.compL ℝ (W.cov.Idx → F) F (W.cov.Idx → F) (ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => F) a)) ∘L
    ((ContinuousLinearMap.compL ℝ (W.cov.Idx → F) F F).flip (ContinuousLinearMap.proj b)))

/-- The operator on the tuples. -/
theorem formCoef_apply (B : W.EndBundle F) (he : StrongSubst W φ e e') (c : ℝ → X.S → F →L[ℝ] F) (t : ℝ) {y : X.S} (hy : y ∉ W.pts) (u : W.cov.Idx → F) :
    formCoef B e De c t y u = res W F y (c t y ∘L B.ext (e t y) u ∘L De t y) := by
  classical
  funext a
  rw [res_apply, formCoef]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_apply, ContinuousLinearMap.single_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single a (fun a' _ h => Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne (Ne.symm h) _) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same]
  rw [ext_apply B (he.notMem t hy), _root_.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, antiForm_apply, map_smul, map_sub, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  simp only [smul_sub, smul_smul, mul_assoc]

/-- **Strong continuity on the forms.** The operators `(T_t ζ)(y) v = c_t(y) ζ(e_t y)(De_t v)` depend continuously on `t` for each `ζ`, and their norms are locally bounded. -/
theorem strong_forms {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {c : ℝ → X.S → F →L[ℝ] F} (B : W.EndBundle F) (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (hc : StrongCoeff W φ c) (m : ℕ)
    (T : ℝ → (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m) (hT : ∀ t ζ, ∀ y ∉ W.pts, ∀ v, B.ev hℓ m y (T t ζ) v = c t y (B.ev hℓ m (e t y) ζ (De t y v))) :
    (∀ ζ, Continuous fun t => T t ζ) ∧ ∀ t₀, ∃ M, ∀ᶠ t in 𝓝 t₀, ‖T t‖ ≤ M := by
  have hi : ∀ (v : (B.sp ℓ hℓ) (m + 1)) y, W.free.ev _ hℓ m y (B.tup hℓ m ((B.sp ℓ hℓ).incl m v)) = W.free.ev _ hℓ (m + 1) y (B.tup hℓ (m + 1) v) := fun v y => by
    rw [B.ev_tup, B.ev_tup, ← B.ev_base, ← B.ev_base (m := m + 1)]; rfl
  refine strong_of_free (E := B.sp ℓ hℓ) (E' := B.sp ℓ hℓ) hℓ (strongCoeff_formCoef B he hd hc) he (fun k => B.tup hℓ k) (fun k => B.tup hℓ k) hi hi (K := 1)
    (fun v => (one_mul _).symm.le) (fun v => (one_mul _).symm.le) (fun u w hw => ?_) T fun t ζ y hy => ?_
  · have h1 : B.projF ℓ hℓ (m + 1) w = w := EndSystem.ev_injective fun y => by
      rw [projF_ev, hw, ← B.ev_eq, ← B.ev_tup]
    exact ⟨⟨w, (B.projF_eq w).2 h1⟩, rfl⟩
  · rw [formCoef_apply B he c t hy, B.ev_tup]
    exact congrArg _ (ContinuousLinearMap.ext fun v => hT t ζ y hy v)

end Forms

/-! ## 5. The inverse family -/

section Inverse
variable {De De' : ℝ → X.S → E2 →L[ℝ] E2} {c c' : ℝ → X.S → F →L[ℝ] F}

/-- **The inverse family of coefficients.** -/
theorem StrongCoeff.inv (he : StrongSubst W φ e e') (hc : StrongCoeff W φ c) (h1 : ∀ t, ∀ y ∉ W.pts, ‖c t y - 1‖ ≤ 1 / 2)
    (h : ∀ t, ∀ y ∉ W.pts, ∀ v, c' t (e t y) (c t y v) = v) : StrongCoeff W φ c' := by
  have h2 := hc.subst he.inv
  have hK : IsCompact (closedBall (1 : F →L[ℝ] F) (1 / 2)) := isCompact_closedBall _ _
  have hu : ∀ T ∈ closedBall (1 : F →L[ℝ] F) (1 / 2), IsUnit T := fun T hT => by
    have h3 : ‖1 - T‖ < 1 := by rw [norm_sub_rev]; exact (mem_closedBall_iff_norm.1 hT).trans_lt (by norm_num)
    have := (Units.oneSub (1 - T) h3).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at this
  have hg : ∀ T ∈ closedBall (1 : F →L[ℝ] F) (1 / 2), ContDiffAt ℝ ∞ Ring.inverse T := fun T hT => by
    obtain ⟨u, rfl⟩ := hu T hT
    exact contDiffAt_ringInverse ℝ u
  have hm : ∀ t, ∀ y ∉ W.pts, c t (e' t y) ∈ closedBall (1 : F →L[ℝ] F) (1 / 2) := fun t y hy => mem_closedBall_iff_norm.2 (h1 t _ (he.inv.notMem t hy))
  have hv : ∀ t, ∀ y ∉ W.pts, Ring.inverse (c t (e' t y)) = c' t y := fun t y hy => by
    have h3 : c' t y * c t (e' t y) = 1 := ContinuousLinearMap.ext fun v => by
      have := h t (e' t y) (he.inv.notMem t hy) v
      rwa [he.right] at this
    obtain ⟨u, h4⟩ := hu _ (hm t y hy)
    rw [← h4] at h3 ⊢
    rw [Ring.inverse_unit]
    exact ((Units.mul_eq_one_iff_eq_inv (u := u)).1 h3).symm
  refine .of_endBdd (fun t y hy => ?_) fun t₀ x hx => ?_
  · refine (((hg _ (hm t y hy)).contMDiffAt).comp (t, y) (h2.smooth t y hy)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually (EndSystem.eventually_notMem hy)] with q hq
    exact (hv _ _ hq).symm
  · obtain ⟨s, hs⟩ := (he.chart x hx).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    exact ((h2.endBdd hx (he.chart x hx) t₀).map (s₁ := s) hK hg (Eventually.of_forall fun t p hp => hm t _ (hs p hp).2)).congr (s₁ := s)
      (Eventually.of_forall fun t p hp => hv t _ (hs p hp).2)

/-- A family of linear maps on `ℂ` is smooth if its values at `1` and `i` are. -/
lemma smooth_of_basis {M : ℝ × X.S → ℂ →L[ℝ] ℂ} {q : ℝ × X.S} (h : ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q => M q b) q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ M q := by
  let L : ℂ × ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM) ∘L ContinuousLinearMap.fst ℝ ℂ ℂ + (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ
  refine (L.contDiff.contMDiff.contMDiffAt.comp q ((h 1).prodMk_space (h Complex.I))).congr_of_eventuallyEq (Eventually.of_forall fun q => ContinuousLinearMap.ext fun z => ?_)
  change M q z = z.re • M q 1 + z.im • M q Complex.I
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im z).symm

/-- **The inverse family of derivatives.** -/
theorem StrongDiff.inv (he : StrongSubst W φ e e') (hd : StrongDiff W φ e De) (h : ∀ t, ∀ y ∉ W.pts, ∀ v, De' t (e t y) (De t y v) = v) : StrongDiff W φ e' De' := by
  refine ⟨fun t z hz ψ ψ' x x' hψ hψ' h1 h2 b => ?_, fun t₀ x hx => ?_⟩
  · let M : ℝ × X.S → ℂ →L[ℝ] ℂ := fun q => X.dφ ψ' (e q.1 q.2) ∘L De q.1 q.2 ∘L X.vec ψ q.2
    let N : ℝ × X.S → ℂ →L[ℝ] ℂ := fun q => X.dφ ψ (e' q.1 q.2) ∘L De' q.1 q.2 ∘L X.vec ψ' q.2
    have hy : e' t z ∉ W.pts := he.inv.notMem t hz
    have hM : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ M (t, e' t z) := smooth_of_basis fun b => hd.smooth t _ hy ψ' ψ x' x hψ' hψ (by rwa [he.right]) h1 b
    have hM' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun q : ℝ × X.S => M (q.1, e' q.1 q.2)) (t, z) :=
      ContMDiffAt.comp (g := M) (f := fun q : ℝ × X.S => (q.1, e' q.1 q.2)) (t, z) hM (contMDiffAt_fst.prodMk he.smooth'.contMDiffAt)
    have key : ∀ q : ℝ × X.S, q.2 ∉ W.pts → e' q.1 q.2 ∈ ψ.source → q.2 ∈ ψ'.source → N q * M (q.1, e' q.1 q.2) = 1 := fun q k1 k2 k3 => ContinuousLinearMap.ext fun b => by
      change X.dφ ψ (e' q.1 q.2) (De' q.1 q.2 (X.vec ψ' q.2 (X.dφ ψ' (e q.1 (e' q.1 q.2)) (De q.1 (e' q.1 q.2) (X.vec ψ (e' q.1 q.2) b))))) = b
      have k4 := h q.1 (e' q.1 q.2) (he.inv.notMem _ k1) (X.vec ψ (e' q.1 q.2) b)
      rw [he.right] at k4 ⊢
      rw [hψ'.vec_dφ k3, k4, hψ.dφ_vec k2]
    have hun : ∀ {S T : ℂ →L[ℝ] ℂ}, S * T = 1 → ∃ u : (ℂ →L[ℝ] ℂ)ˣ, (u : ℂ →L[ℝ] ℂ) = T ∧ S = Ring.inverse T := fun {S T} hST => by
      have h3 : (T : ℂ →ₗ[ℝ] ℂ) * (S : ℂ →ₗ[ℝ] ℂ) = 1 := mul_eq_one_comm.1 (by ext1; all_goals exact congrArg (fun L : ℂ →L[ℝ] ℂ => L _) hST)
      have h4 : T * S = 1 := ContinuousLinearMap.ext fun v => congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L v) h3
      exact ⟨⟨T, S, h4, hST⟩, rfl, (Ring.inverse_unit (⟨T, S, h4, hST⟩ : (ℂ →L[ℝ] ℂ)ˣ)).symm⟩
    obtain ⟨u, hu, -⟩ := hun (key (t, z) hz h1 h2)
    have h5 : ContDiffAt ℝ ∞ Ring.inverse (M (t, e' t z)) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
    have h6 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ N (t, z) := by
      refine (ContMDiffAt.comp (g := Ring.inverse) (f := fun q : ℝ × X.S => M (q.1, e' q.1 q.2)) (t, z) h5.contMDiffAt hM').congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_snd (p := (t, z))).eventually ((EndSystem.eventually_notMem hz).and (ψ'.open_source.mem_nhds h2)),
        (he.smooth'.continuous.continuousAt (x := (t, z))).eventually (ψ.open_source.mem_nhds h1)] with q k1 k2
      exact (hun (key q k1.1 k2 k1.2)).choose_spec.2
    exact (ContinuousLinearMap.apply ℝ ℂ b).contDiff.contMDiff.contMDiffAt.comp (t, z) h6
  · obtain ⟨ϑ, s₀, h1⟩ := he.inv.rot t₀ x hx
    obtain ⟨s₁, h2⟩ := hd.rot t₀ x hx
    obtain ⟨s₂, h3⟩ := (he.chart x hx).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    refine ⟨max s₀ (max s₁ s₂), ?_⟩
    filter_upwards [h1, h2] with t h4 h5 p hp b
    simp only [max_le_iff] at hp
    set p' : ℝ × ℝ := (p.1, p.2 + ϑ t)
    have h6 : e' t (X.polar (φ x) p) = X.polar (φ x) p' := h4.2 p hp.1
    have h7 : e t (X.polar (φ x) p') = X.polar (φ x) p := by rw [← h6, he.right]
    have h8 := h5 p' hp.2.1 b
    have h9 := h t (X.polar (φ x) p') (h3 p' hp.2.2).2 (X.vec (φ x) (X.polar (φ x) p') (expPolar p' * b))
    have e1 : φ x (X.polar (φ x) p) = expPolar p := (φ x).right_inv (h3 p hp.2.2).1
    have e2 : φ x (X.polar (φ x) p') = expPolar p' := (φ x).right_inv (h3 p' hp.2.2).1
    rw [h8, h7, e1] at h9
    rw [h6, e2, h9]

/-- **The condition at the points of `W` for the derivatives** `De_t = D(e_t)` near these points. -/
theorem StrongDiff.of_mfderiv (he : StrongSubst W φ e e')
    (hs : ∀ t, ∀ y ∉ W.pts, ∀ (ψ ψ' : OpenPartialHomeomorph X.S ℂ) (c c' : X.S), X.IsHolChart ψ c → X.IsHolChart ψ' c' → e t y ∈ ψ.source → y ∈ ψ'.source →
      ∀ b : ℂ, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × X.S => X.dφ ψ (e q.1 q.2) (De q.1 q.2 (X.vec ψ' q.2 b))) (t, y))
    (h : ∀ t₀, ∀ x ∈ W.pts, ∀ᶠ q : ℝ × X.S in 𝓝 (t₀, x), De q.1 q.2 = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e q.1) q.2) : StrongDiff W φ e De := by
  refine ⟨hs, fun t₀ x hx => ?_⟩
  have hφ := he.chart x hx
  obtain ⟨ϑ, s₀, h1⟩ := he.rot t₀ x hx
  obtain ⟨O, hO, M, hM, hOM⟩ := mem_nhds_prod_iff.1 (h t₀ x hx)
  obtain ⟨s₁, h2⟩ := hφ.exists_polar_nhds hM
  refine ⟨max (s₀ + 1) s₁, ?_⟩
  filter_upwards [h1, hO] with t h3 h4 p hp b
  obtain ⟨hp0, hp1⟩ := max_le_iff.1 hp
  set y := X.polar (φ x) p
  have ht := (h2 p hp1).1
  have hys : y ∈ (φ x).source := (φ x).map_target ht
  have hy1 : φ x y = expPolar p := (φ x).right_inv ht
  have hD : De t y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) y := hOM (Set.mk_mem_prod h4 (h2 p hp1).2)
  set u : ℂ := expPolar (0, ϑ t)
  have hu : ∀ q : ℝ × ℝ, expPolar (q.1, q.2 + ϑ t) = u * expPolar q := fun q => by
    simp only [u, expPolar]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hey : e t y = X.polar (φ x) (p.1, p.2 + ϑ t) := h3.2 p (by linarith)
  have ht' : expPolar (p.1, p.2 + ϑ t) ∈ (φ x).target := (h2 (p.1, p.2 + ϑ t) hp1).1
  have hey1 : φ x (e t y) = u * expPolar p := by rw [hey, ← hu]; exact (φ x).right_inv ht'
  have heys : e t y ∈ (φ x).source := by rw [hey]; exact (φ x).map_target ht'
  have hz : ∀ᶠ z in 𝓝 (expPolar p), e t ((φ x).symm z) = (φ x).symm (u * z) := by
    have k1 : ‖expPolar p‖ < Real.exp (-2 * Real.pi * s₀) := by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds k1), isOpen_ne.mem_nhds (expPolar_ne_zero p)] with z k2 k3
    obtain ⟨q, rfl⟩ := exists_expPolar k3
    rw [GWMemoir.norm_expPolar] at k2
    have k4 : s₀ ≤ q.1 := by have := Real.exp_lt_exp.1 k2; nlinarith [Real.pi_pos]
    rw [← hu]; exact h3.2 q k4
  have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (φ x).symm (expPolar p) (X.vec (φ x) y) := by have := hφ.hasMFDerivAt_symm hys; rwa [hy1] at this
  have d2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) ((φ x).symm (expPolar p)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e t) y) :=
    ((he.smooth.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (e t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have d3 := d2.comp _ d1
  have d4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (φ x).symm (u * expPolar p) (X.vec (φ x) (e t y)) := by have := hφ.hasMFDerivAt_symm heys; rwa [hey1] at this
  have d5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => u * z) (expPolar p) (ContinuousLinearMap.mul ℝ ℂ u) := (ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.hasMFDerivAt
  have d6 := (HasMFDerivAt.comp (g := (φ x).symm) (f := fun z : ℂ => u * z) (expPolar p) d4 d5).congr_of_eventuallyEq (hz.mono fun z hz => hz)
  have d7 := hasMFDerivAt_unique d3 d6
  have d8 := congrArg (fun L : ℂ →L[ℝ] E2 => L (expPolar p * b)) d7
  rw [hD, hey1, mul_assoc]
  exact d8

/-- The identity is a family of derivatives over the constant family of substitutions. -/
theorem strongDiff_id (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) : StrongDiff W φ (fun _ y => y) fun _ _ => ContinuousLinearMap.id ℝ E2 := by
  refine ⟨fun t y hy ψ ψ' x x' hψ hψ' h h' b => ?_, fun t₀ x hx => ?_⟩
  · have key : ∀ z ∈ ψ.source ∩ ψ'.source, X.dφ ψ z (X.vec ψ' z b) = fderiv ℝ (fun w => ψ (ψ'.symm w)) (ψ' z) b := fun z hz => by
      have d1 := hψ'.hasMFDerivAt_symm hz.2
      have d2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (ψ'.symm (ψ' z)) (X.dφ ψ z) := by rw [ψ'.left_inv hz.2]; exact hψ.hasMFDerivAt hz.1
      have d3 : HasFDerivAt (ψ ∘ ψ'.symm) ((X.dφ ψ z).comp (X.vec ψ' z)) (ψ' z) := hasMFDerivAt_iff_hasFDerivAt.1 (d2.comp _ d1)
      have d4 : fderiv ℝ (fun w => ψ (ψ'.symm w)) (ψ' z) = _ := d3.fderiv
      rw [d4]; rfl
    have h1 : ContDiffAt ℝ ∞ (fun w => ψ (ψ'.symm w)) (ψ' y) := contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := ψ) (ψ' y) (hψ.smooth _ (by rw [ψ'.left_inv h']; exact h)) (hψ'.smooth_symm _ (ψ'.map_source h')))
    have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun w => ψ (ψ'.symm w)) w b) (ψ' y) := (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine (ContMDiffAt.comp (g := fun w => fderiv ℝ (fun w => ψ (ψ'.symm w)) w b) (f := fun q : ℝ × X.S => ψ' q.2) (t, y) h2.contMDiffAt
      (ContMDiffAt.comp (g := ψ') (f := fun q : ℝ × X.S => q.2) (t, y) (hψ'.smooth _ h') contMDiffAt_snd)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually ((ψ.open_source.inter ψ'.open_source).mem_nhds ⟨h, h'⟩)] with q hq
    exact key _ hq
  · obtain ⟨s, hs⟩ := (hφ x hx).exists_polar_nhds univ_mem
    refine ⟨s, Eventually.of_forall fun t p hp b => ?_⟩
    have h1 : φ x (X.polar (φ x) p) = expPolar p := (φ x).right_inv (hs p hp).1
    rw [h1]; rfl

end Inverse

/-! ## 6. Constants at the punctures -/

/-- The derivatives of `e^{α s}`. -/
lemma norm_iteratedFDeriv_exp_le (α : ℝ) (k : ℕ) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => Real.exp (α * p.1)) p‖ ≤ ‖α • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ k * Real.exp (α * p.1) := by
  have h1 := (α • ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (f := Real.exp) Real.contDiff_exp p (i := k) (n := ∞) (by exact_mod_cast le_top)
  have h2 : (Real.exp ∘ (α • ContinuousLinearMap.fst ℝ ℝ ℝ)) = fun p : ℝ × ℝ => Real.exp (α * p.1) := rfl
  rw [h2] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rfl

/-- **Bounds for large `s` only**, with a constant `s` for each order: between two values of `s` the derivatives are bounded, since the functions are periodic and smooth in `(t, p)`. -/
theorem EndBdd.of_large {t₀ : ℝ} {f : ℝ → ℝ × ℝ → V} {s₁ : ℝ} (hs : ∀ t, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ) => f x.1 x.2) (t, p))
    (hper : ∀ t s τ, f t (s, τ + 1) = f t (s, τ)) (hb : ∀ k : ℕ, ∃ s C : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s ≤ p.1 → ‖iteratedFDeriv ℝ k (f t) p‖ ≤ C) : EndBdd t₀ f := by
  refine ⟨s₁, Eventually.of_forall fun t p hp => (hs t p hp).comp p (contDiffAt_const.prodMk contDiffAt_id), fun k => ?_⟩
  obtain ⟨s, C, hC⟩ := hb k
  let Gh : ℝ × (ℝ × ℝ) → V := fun x => f x.1 x.2
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ (Icc s₁ s ×ˢ Icc (0 : ℝ) 1)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k Gh) fun x hx =>
    ((hs x.1 x.2 hx.2.1.1).iteratedFDeriv_right (m := 0) (i := k) (by rw [zero_add]; exact_mod_cast le_top)).continuousAt.continuousWithinAt
  refine ⟨max C D, ?_⟩
  filter_upwards [hC, Icc_mem_nhds (show t₀ - 1 < t₀ by linarith) (show t₀ < t₀ + 1 by linarith)] with t h3 h4 p hp
  by_cases h6 : s ≤ p.1
  · exact (h3 p h6).trans (le_max_left _ _)
  have hP : Function.Periodic (iteratedFDeriv ℝ k (f t)) ((0, 1) : ℝ × ℝ) := fun q => by
    rw [← iteratedFDeriv_comp_add_right]
    congr 1
    funext q
    rw [show q + (0, 1) = (q.1, q.2 + 1) from Prod.ext (add_zero _) rfl, hper]
  set y : ℝ × ℝ := (p.1, Int.fract p.2)
  have h7 : iteratedFDeriv ℝ k (f t) p = iteratedFDeriv ℝ k (f t) y := by
    rw [← (hP.zsmul ⌊p.2⌋) y]
    congr 1
    refine Prod.ext (by simp [y]) ?_
    simp [y, Int.fract_add_floor]
  have h8 : ‖iteratedFDeriv ℝ k (f t) y‖ ≤ ‖iteratedFDeriv ℝ k Gh (t, y)‖ := by
    have hGh : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ) => Gh ((t, 0) + x)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) y) := by
      have h9 : ContDiffAt ℝ ∞ Gh ((t, 0) + ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) y) := by
        simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using hs t y hp
      exact ContDiffAt.comp (g := Gh) _ h9 (contDiffAt_const.add contDiffAt_id)
    have h9 := norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (x := y) hGh k
    rw [iteratedFDeriv_comp_add_left] at h9
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h9
    exact h9.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))))
  rw [h7]
  exact (h8.trans (hD (t, y) ⟨h4, ⟨hp, (not_le.1 h6).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)).trans (le_max_right _ _)

section Const

/-- **A weight function**: smooth and positive off the points of `W`, of class `H^{ℓ+m}` with the weights of level `m`, and equal to `e^{-w s}` near `x ∈ W`, with the weight `w` of the level `m + 1`, in one coordinate at `x`. -/
theorem exists_weightFun (W : EndSystem X) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ g : X.S → ℝ, g ∈ W.free.maps ℝ ℓ hℓ m ∧ (∀ y ∉ W.pts, 0 < g y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g y) ∧
    ∀ x ∈ W.pts, ∃ χ, X.IsHolChart χ x ∧ ∃ s, ∀ p : ℝ × ℝ, s ≤ p.1 → g (X.polar χ p) = Real.exp (-(W.w (m + 1) x * p.1)) := by
  classical
  let α : W.cov.Idx → ℝ := Sum.elim (fun _ => 0) fun x => W.w (m + 1) x / (2 * Real.pi)
  let g₀ : X.S → ℝ := fun y => ∑ a, W.part a y * Real.exp (α a * Real.log ‖W.cov.ch a y‖)
  let g : X.S → ℝ := fun y => if y ∈ W.pts then 0 else g₀ y
  have hpi := Real.pi_pos
  have h0 : ∀ y, y ∉ W.pts → g y = g₀ y := fun y hy => if_neg hy
  have hpos : ∀ y, 0 < g₀ y := fun y => by
    have h1 : ∑ a, W.part a y = 1 := Cover.sum_partition y
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun a _ => mul_nonneg (W.part.nonneg a y) (Real.exp_pos _).le) ⟨a, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (W.part.nonneg a y) (Ne.symm ha)) (Real.exp_pos _)⟩
  have hsm : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g y := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ g₀ y := by
      refine contMDiffAt_finsetSum fun a _ => ?_
      rcases part_cases a hy with h2 | ⟨h2, h3⟩
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [h2] with z hz
        rw [hz, zero_mul]
      · have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => Real.exp (α a * Real.log ‖z‖)) (W.cov.ch a y) := (contDiffAt_const.mul ((contDiffAt_norm ℝ h3).log (norm_ne_zero_iff.2 h3))).exp
        have h5 := ContMDiffAt.comp (g := fun z : ℂ => Real.exp (α a * Real.log ‖z‖)) y h4.contMDiffAt ((W.cov.isHol a).smooth y h2)
        exact (contDiff_mul.contMDiff.contMDiffAt (x := (W.part a y, _))).comp y (((W.part a).contMDiff y).prodMk_space h5)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [EndSystem.eventually_notMem hy] with z hz using h0 z hz
  have hend : ∀ x ∈ W.pts, ∃ χ, X.IsHolChart χ x ∧ ∃ s, ∀ p : ℝ × ℝ, s ≤ p.1 → g (X.polar χ p) = Real.exp (-(W.w (m + 1) x * p.1)) := fun x hx => by
    refine ⟨W.cov.ch (Sum.inr ⟨x, hx⟩), W.cov.isHol (Sum.inr ⟨x, hx⟩), ?_⟩
    obtain ⟨s, hs⟩ := IsHolChart.exists_polar_mem (W.cov.isHol (Sum.inr ⟨x, hx⟩)) ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds (part_near ⟨x, hx⟩)))
    refine ⟨s, fun p hp => ?_⟩
    obtain ⟨h1, h2, h3, -, h4⟩ := hs p hp
    rw [h0 _ h2]
    simp only [g₀]
    rw [Finset.sum_eq_single (Sum.inr ⟨x, hx⟩) (fun b _ hb => by rw [h4 b hb, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), h3, one_mul]
    have h5 : W.cov.ch (Sum.inr ⟨x, hx⟩) (X.polar (W.cov.ch (Sum.inr ⟨x, hx⟩)) p) = expPolar p := OpenPartialHomeomorph.right_inv _ h1
    rw [h5, GWMemoir.norm_expPolar, Real.log_exp]
    simp only [α, Sum.elim_inr]
    congr 1; field_simp
  refine ⟨g, EndSystem.mem_free.2 ⟨fun x hx => if_pos hx, fun x hx => ?_, fun y hy => hloc_of_contMDiff _ ((EndSystem.eventually_notMem hy).mono hsm)⟩, fun y hy => ⟨by rw [h0 y hy]; exact hpos y, hsm y hy⟩, hend⟩
  obtain ⟨χ, hχ, s, hs⟩ := hend x hx
  refine ⟨χ, hχ, ?_⟩
  have h1 : P1WiEnd (ℓ + m) (W.w m x) fun p : ℝ × ℝ => Real.exp (-W.w (m + 1) x * p.1) := by
    set L : ℝ := ‖(-W.w (m + 1) x) • ContinuousLinearMap.fst ℝ ℝ ℝ‖
    refine end_of_decay_real (S := 0) (M := (1 + L) ^ (ℓ + m)) (W.w_nonneg m x) (W.mono x (Nat.lt_succ_self m)) (contDiff_const.mul contDiff_fst).exp.contDiffOn (fun _ _ _ => rfl) fun j hj p _ => ?_
    refine (norm_iteratedFDeriv_exp_le _ j p).trans ?_
    rw [neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hL : 0 ≤ L := norm_nonneg _
    exact (pow_le_pow_left₀ hL (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  exact h1.congr (s₁ := s) fun p hp => by rw [hs p hp, neg_mul]

/-- **Families which decay at the points of `W`** are continuous families of sections, on every level. -/
theorem strong_const {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {B : W.EndBundle F} (hB : B.IsMatched) (hD : W.D = ∅) (hφ : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) {σ : ℝ → X.S → F}
    (hσ : ∀ t, ∀ y ∉ W.pts, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) ∞ (fun q : ℝ × X.S => σ q.1 q.2) (t, y))
    (he : ∀ t₀, ∀ x ∈ W.pts, ∀ k m : ℕ, ∃ s₀ C : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
      Real.exp (W.w m x * p.1) * ‖iteratedFDeriv ℝ k (fun p => σ t (X.polar (φ x) p)) p‖ ≤ C) (m : ℕ)
    (s : ℝ → (sec hB ℓ hℓ) m) (hs : ∀ t, ∀ y ∉ W.pts, sev hB hℓ m y (s t) = σ t y) : Continuous s := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_weightFun W hℓ m
  let L : F →L[ℝ] ℝ →L[ℝ] F := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have hτ : StrongCoeff W φ fun t y => (g y)⁻¹ • σ t y := by
    refine .of_endBdd (fun t y hy => ?_) fun t₀ x hx => ?_
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X.S => g q.2) (t, y) := (hg1 y hy).2.comp (t, y) contMDiffAt_snd
      exact ContMDiffAt.comp (g := fun w : ℝ × F => w.1⁻¹ • w.2) (t, y)
        ((contDiffAt_fst.inv (hg1 y hy).1.ne').smul contDiffAt_snd : ContDiffAt ℝ ∞ (fun w : ℝ × F => w.1⁻¹ • w.2) (g y, σ t y)).contMDiffAt (h1.prodMk_space (hσ t y hy))
    · obtain ⟨χ, hχ, s₀, h1⟩ := hg2 x hx
      obtain ⟨r, hr, -, s₁, h2⟩ := hχ.exists_change (hφ x hx)
      obtain ⟨s₂, h3⟩ := (hφ x hx).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
      obtain ⟨C₀, s₃, h4⟩ : ∃ C₀ s₃ : ℝ, ∀ p : ℝ × ℝ, s₃ ≤ p.1 → |(r (expPolar p)).re| ≤ C₀ := by
        obtain ⟨R, s₃, -, hR⟩ := (EndBdd.of_bddEnd (t₀ := t₀) (bddEnd_polar (a := fun z => (r z).re) (Eventually.of_forall fun z => (Complex.reCLM.contDiff.comp hr).contDiffAt))).exists_ball
        exact ⟨R, s₃, fun p hp => mem_closedBall_zero_iff.1 (hR.self_of_nhds p hp)⟩
      set w : ℝ := W.w (m + 1) x
      have k1 : EndBdd t₀ fun _ p => Real.exp (w * (r (expPolar p)).re) := .of_bddEnd (bddEnd_polar (a := fun z => Real.exp (w * (r z).re))
        (Eventually.of_forall fun z => (contDiff_const.mul (Complex.reCLM.contDiff.comp hr)).exp.contDiffAt))
      have hj : ∀ t, ∀ p : ℝ × ℝ, s₂ ≤ p.1 → ContDiffAt ℝ ∞ (fun x' : ℝ × (ℝ × ℝ) => σ x'.1 (X.polar (φ x) x'.2)) (t, p) := fun t p hp =>
        contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun q : ℝ × X.S => σ q.1 q.2) (t, p) (hσ t _ (h3 p hp).2) (contMDiffAt_param_polar (hφ x hx) t (h3 p hp).1))
      have k2 : EndBdd t₀ fun t p => Real.exp (w * p.1) • σ t (X.polar (φ x) p) := by
        refine .of_large (s₁ := s₂) (fun t p hp => ?_) (fun t s τ => ?_) fun k => ?_
        · exact ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).exp.contDiffAt).smul (hj t p hp)
        · rw [NodedSurface.polar_add_one]
        · choose S C hC using fun i : ℕ => he t₀ x hx i (m + 1)
          let N : ℝ := ‖w • ContinuousLinearMap.fst ℝ ℝ ℝ‖
          refine ⟨max s₂ (∑ i ∈ Finset.range (k + 1), |S i|), ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * N ^ i * C (k - i), ?_⟩
          filter_upwards [(Finset.range (k + 1)).eventually_all.2 fun i _ => hC i] with t ht p hp
          obtain ⟨hp1, hp2⟩ := max_le_iff.1 hp
          refine (norm_iteratedFDeriv_smul_le_at (contDiff_const.mul contDiff_fst).exp.contDiffAt ((hj t p hp1).comp p (contDiffAt_const.prodMk contDiffAt_id)) k).trans (Finset.sum_le_sum fun i hi => ?_)
          have hi' : k - i ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
          have h5 := ht (k - i) hi' p (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|) (fun i _ => abs_nonneg _) hi')).trans hp2)
          have h6 := norm_iteratedFDeriv_exp_le w i p
          calc _ ≤ (k.choose i : ℝ) * (N ^ i * Real.exp (w * p.1)) * ‖iteratedFDeriv ℝ (k - i) (fun p => σ t (X.polar (φ x) p)) p‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)) (norm_nonneg _)
            _ = (k.choose i : ℝ) * N ^ i * (Real.exp (w * p.1) * ‖iteratedFDeriv ℝ (k - i) (fun p => σ t (X.polar (φ x) p)) p‖) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h5 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
      refine ((k1.prodMk k2).comp (g := fun q : ℝ × F => q.1 • q.2) (contDiff_fst.smul contDiff_snd)).congr (s₁ := max (s₀ + C₀) (max s₁ s₃)) (Eventually.of_forall fun t p hp => ?_)
      simp only [max_le_iff] at hp
      have h5 := h4 p hp.2.2
      have h6 : g (X.polar (φ x) p) = _ := (congrArg g (h2 p hp.2.1).2.2).trans (h1 (p.1 + (r (expPolar p)).re, _) (by
        change s₀ ≤ p.1 + (r (expPolar p)).re
        linarith [(abs_le.1 h5).1, hp.1]))
      rw [h6, ← Real.exp_neg, neg_neg, smul_smul, ← Real.exp_add]
      congr 2; simp only [w]; ring
  have hΛ : StrongCoeff W φ fun t y => L ((g y)⁻¹ • σ t y) := hτ.clm hφ L
  choose T hT using fun t => (hΛ.isCoeff hφ t).exists_op hℓ
  obtain ⟨ζ, hζ⟩ := EndSystem.exists_ev hg
  have h1 := (strong_of_free (E := W.free.sp ℝ ℓ hℓ) (E' := W.free.sp F ℓ hℓ) hℓ hΛ (strongSubst_id hφ) (fun k => ContinuousLinearMap.id ℝ _) (fun k => ContinuousLinearMap.id ℝ _)
    (fun v y => by
      change W.free.ev ℝ hℓ m y ((W.free.sp ℝ ℓ hℓ).incl m v) = W.free.ev ℝ hℓ (m + 1) y v
      rw [← EndSystem.ev_toBase, ← EndSystem.ev_toBase (m := m + 1)]; rfl)
    (fun v y => by
      change W.free.ev F hℓ m y ((W.free.sp F ℓ hℓ).incl m v) = W.free.ev F hℓ (m + 1) y v
      rw [← EndSystem.ev_toBase, ← EndSystem.ev_toBase (m := m + 1)]; rfl)
    (K := 1) (fun v => (one_mul _).symm.le) (fun v => (one_mul _).symm.le) (fun u w _ => ⟨w, rfl⟩) (fun t => T t m) fun t ζ y _ => hT t m ζ y).1 ζ
  obtain ⟨-, I', -, hI'⟩ := exists_free (F := F) hℓ hD
  have h2 : ∀ t, incS hB hℓ m (s t) = I' m (T t m ζ) := fun t => EndSystem.ev_injective fun y => by
    rw [hI', hT, hζ]
    by_cases hy : y ∈ W.pts
    · rw [(EndSystem.mem_free.1 hg).1 y hy]
      have hΓ : y ∈ W.Γ := by rwa [EndSystem.pts, hD, show {x : X.S | ∃ p ∈ (∅ : Set (Sym2 X.S)), x ∈ p} = ∅ by ext; simp, union_empty] at hy
      exact ((EndSystem.mem_maps.1 (EndSystem.ev_mem (incS hB hℓ m (s t)))).2.1 y hΓ).trans (map_zero _).symm
    · refine (hs t y hy).trans ?_
      change σ t y = g y • ((g y)⁻¹ • σ t y)
      rw [smul_smul, mul_inv_cancel₀ (hg1 y hy).1.ne', one_smul]
  have h3 : Continuous fun t => incS hB hℓ m (s t) := by
    simp only [h2]; exact (I' m).continuous.comp h1
  exact continuous_induced_rng.2 h3

end Const
/-! ## 7. The conditions can be met -/

/-- The constant families `e_t = id`, `De_t = id`, `c_t = 1` satisfy all conditions, for coordinates `φ x` at the points of `W`. -/
example (h : ∀ x ∈ W.pts, X.IsHolChart (φ x) x) : StrongSubst W φ (fun _ y => y) (fun _ y => y) ∧ StrongDiff W φ (fun _ y => y) (fun _ _ => ContinuousLinearMap.id ℝ E2) ∧
    StrongCoeff W φ fun _ _ => (1 : F →L[ℝ] F) :=
  ⟨strongSubst_id h, strongDiff_id h, .of_endBdd (fun _ _ _ => contMDiffAt_const) fun _ _ _ => .of_bddEnd (.const 1)⟩

end SFT.Orientation
