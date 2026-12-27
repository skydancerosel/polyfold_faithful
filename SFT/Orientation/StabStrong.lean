import SFT.Orientation.PathShift
import SFT.Orientation.StrongConj

/-!
# Stabilizations which converge strongly, at operators which converge strongly

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6 (the determinant along a path of points, Proposition 6.6.3 and Lemma 6.6.5).

`Stab.eventually_seg_good` treats operators which are continuous in the norm. Along points which converge to a building the linearizations converge at each vector only. If one stabilization is good at all operators in balls of a fixed radius around them, the result holds as well.

* `Stab.exists_inverses`: the inverses of the stabilized operators `A_i^♯`; they are bounded and converge at each vector.
* **`Stab.eventually_bijective_seg`**: if `(c_i, π_i) → (c, π)` at each vector and the `π_i` are bounded, then finally the segment from `(c, π)` to `(c_i, π_i)` stabilizes `A_i`.
* **`Stab.eventually_read_strong`**: finally the readings by `(c, π)` and by `(c_i, π_i)` agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module

noncomputable section

namespace SFT.Orientation

open Polyfold SFT.Fredholm

variable {E F C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- On a finite-dimensional space, convergence at each vector is convergence in the norm. -/
theorem tendsto_clm_of_apply {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {L : ι → V →L[ℝ] W} {L₀ : V →L[ℝ] W} (h : ∀ v, Tendsto (fun i => L i v) l (𝓝 (L₀ v))) : Tendsto L l (𝓝 L₀) := by
  have d : finrank ℝ V = finrank ℝ (Fin (finrank ℝ V) → ℝ) := (finrank_fin_fun ℝ).symm
  let e₁ : V ≃L[ℝ] Fin (finrank ℝ V) → ℝ := ContinuousLinearEquiv.ofFinrankEq d
  let e₂ : (V →L[ℝ] W) ≃L[ℝ] Fin (finrank ℝ V) → W := (e₁.arrowCongr (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing (Fin (finrank ℝ V)))
  have h1 : Tendsto (fun i => e₂ (L i)) l (𝓝 (e₂ L₀)) := tendsto_pi_nhds.2 fun _ => h _
  have h2 := (e₂.symm.continuous.tendsto _).comp h1
  rw [e₂.symm_apply_apply] at h2
  exact h2.congr fun i => e₂.symm_apply_apply _

/-- **The inverses of `A_i^♯`** are bounded and converge at each vector to the inverse of `T^♯`. -/
theorem Stab.exists_inverses {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {ρ M : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {A : ι → E →L[ℝ] F} (hM : ∀ᶠ i in l, ‖A i‖ ≤ M) (hS : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - A i‖ < ρ → Function.Bijective (𝒮.opL S))
    (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T.1 x))) :
    ∃ (c : ℝ) (G : ι → F × K →L[ℝ] E × C), 0 ≤ c ∧ (∀ᶠ i in l, (∀ v, G i (𝒮.opL (A i) v) = v) ∧ (∀ w, 𝒮.opL (A i) (G i w) = w) ∧ ‖G i‖ ≤ c) ∧ ∀ w, Tendsto (fun i => G i w) l (𝓝 (isoInv h w)) := by
  classical
  obtain ⟨c, c0, hc⟩ := Stab.exists_bound h hρ M
  have hinv : ∀ i, ∃ G : F × K →L[ℝ] E × C, Function.Bijective (𝒮.opL (A i)) → (∀ v, G (𝒮.opL (A i) v) = v) ∧ ∀ w, 𝒮.opL (A i) (G w) = w := fun i => by
    by_cases hb : Function.Bijective (𝒮.opL (A i))
    · let e := ContinuousLinearEquiv.ofBijective (𝒮.opL (A i)) (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
      exact ⟨(e.symm : F × K →L[ℝ] E × C), fun _ => ⟨fun v => e.symm_apply_apply v, fun w => e.apply_symm_apply w⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose G hG using hinv
  have hgood : ∀ᶠ i in l, (∀ v, G i (𝒮.opL (A i) v) = v) ∧ (∀ w, 𝒮.opL (A i) (G i w) = w) ∧ ‖G i‖ ≤ c := by
    filter_upwards [hM, hS] with i a b
    obtain ⟨g1, g2⟩ := hG i (b _ (by rwa [sub_self, norm_zero]))
    refine ⟨g1, g2, ContinuousLinearMap.opNorm_le_bound _ c0 fun w => ?_⟩
    have := hc _ a (fun S hS => (b S hS).1) (G i w)
    rwa [g2] at this
  refine ⟨c, G, c0, hgood, fun w => ?_⟩
  have t1 : Tendsto (fun i => 𝒮.opL (A i) (isoInv h w)) l (𝓝 w) := by
    have a1 : Tendsto (fun i => (A i (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1)) l (𝓝 (T.1 (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1)) := ((hA _).add tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    have a2 : (T.1 (isoInv h w).1 + 𝒮.c (isoInv h w).2, 𝒮.π (isoInv h w).1) = w := isoInv_right h w
    rwa [a2] at a1
  rw [tendsto_iff_norm_sub_tendsto_zero] at t1 ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using t1.const_mul c)
  filter_upwards [hgood] with i ⟨g1, g2, g3⟩
  have e : G i w - isoInv h w = G i (w - 𝒮.opL (A i) (isoInv h w)) := by rw [map_sub, g1]
  rw [e, norm_sub_rev _ w]
  exact ((G i).le_opNorm _).trans (mul_le_mul_of_nonneg_right g3 (norm_nonneg _))

/-- **Strongly convergent stabilizations at strongly convergent operators.** `𝒮 = (c, π)` is good at `T` and at all operators at a distance less than `ρ` from `A_i`; `A_i → T`, `c_i → c`, `π_i → π` at each vector, and the `π_i` are bounded. Then finally all points of the segment from `(c, π)` to `(c_i, π_i)` stabilize `A_i`. -/
theorem Stab.eventually_bijective_seg {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {ρ M : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {A : ι → E →L[ℝ] F} (hM : ∀ᶠ i in l, ‖A i‖ ≤ M) (hS : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - A i‖ < ρ → Function.Bijective (𝒮.opL S))
    (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T.1 x))) {𝒮' : ι → Stab E F C K} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ e, Tendsto (fun i => (𝒮' i).π e) l (𝓝 (𝒮.π e))) {N : ℝ} (hN : ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ N) :
    ∀ᶠ i in l, ∀ t : unitInterval, Function.Bijective ((𝒮.seg (𝒮' i) t).opL (A i)) := by
  obtain ⟨c, G, c0, hG, hG0⟩ := Stab.exists_inverses h hρ hM hS hA
  let γ : ι → (C →L[ℝ] F) := fun i => (𝒮' i).c - 𝒮.c
  let ϖ : ι → (E →L[ℝ] K) := fun i => (𝒮' i).π - 𝒮.π
  have lγ : Tendsto (fun i => ‖γ i‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_clm_of_apply hc)
  let P := |N| + ‖𝒮.π‖
  have P0 : 0 ≤ P := by positivity
  have bϖ : ∀ᶠ i in l, ‖ϖ i‖ ≤ P := hN.mono fun i hi => (norm_sub_le _ _).trans (add_le_add (hi.trans (le_abs_self N)) le_rfl)
  have zϖ : ∀ e, Tendsto (fun i => ϖ i e) l (𝓝 0) := fun e => by
    have := (hπ e).sub (tendsto_const_nhds (x := 𝒮.π e)); rwa [sub_self] at this
  -- the four entries of the change, after composition with the inverse
  let G₁ : ι → F →L[ℝ] E := fun i => ContinuousLinearMap.fst ℝ E C ∘L G i ∘L ContinuousLinearMap.inl ℝ F K
  let G₂ : ι → K →L[ℝ] E := fun i => ContinuousLinearMap.fst ℝ E C ∘L G i ∘L ContinuousLinearMap.inr ℝ F K
  let g₁ : ι → F →L[ℝ] C := fun i => ContinuousLinearMap.snd ℝ E C ∘L G i ∘L ContinuousLinearMap.inl ℝ F K
  let g₂ : ι → K →L[ℝ] C := fun i => ContinuousLinearMap.snd ℝ E C ∘L G i ∘L ContinuousLinearMap.inr ℝ F K
  have inlb : ∀ f : F, ‖((f, 0) : F × K)‖ = ‖f‖ := fun f => by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have inrb : ∀ k : K, ‖((0, k) : F × K)‖ = ‖k‖ := fun k => by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have bG : ∀ᶠ i in l, ‖G₁ i‖ ≤ c ∧ ‖g₁ i‖ ≤ c ∧ ‖g₂ i‖ ≤ c := by
    filter_upwards [hG] with i ⟨_, _, g3⟩
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ c0 fun f => ?_, ContinuousLinearMap.opNorm_le_bound _ c0 fun f => ?_, ContinuousLinearMap.opNorm_le_bound _ c0 fun k => ?_⟩
    · exact (norm_fst_le _).trans (((G i).le_of_opNorm_le g3 (f, 0)).trans_eq (by rw [inlb]))
    · exact (norm_snd_le _).trans (((G i).le_of_opNorm_le g3 (f, 0)).trans_eq (by rw [inlb]))
    · exact (norm_snd_le _).trans (((G i).le_of_opNorm_le g3 (0, k)).trans_eq (by rw [inrb]))
  have ld : Tendsto (fun i => ‖ϖ i ∘L G₂ i‖) l (𝓝 0) := by
    have k1 : Tendsto (fun i => ϖ i ∘L G₂ i) l (𝓝 0) := tendsto_clm_of_apply fun k => by
      have a1 : Tendsto (fun i => ‖(G i (0, k)).1 - (isoInv h (0, k)).1‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_fst.tendsto _).comp (hG0 (0, k)))
      have a2 : Tendsto (fun i => ϖ i ((G i (0, k)).1 - (isoInv h (0, k)).1)) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using a1.const_mul P)
        filter_upwards [bϖ] with i a using ((ϖ i).le_opNorm _).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
      have a3 := a2.add (zϖ (isoInv h (0, k)).1)
      rw [add_zero] at a3
      exact a3.congr fun i => by rw [← map_add, sub_add_cancel]; rfl
    simpa using k1.norm
  set s : ℝ := 2 * (P * c) + 1 with hs
  have s0 : 0 < s := by positivity
  have lu : Tendsto (fun i => ‖γ i‖ * c + s * (‖γ i‖ * c)) l (𝓝 0) := by simpa using (lγ.mul_const c).add ((lγ.mul_const c).const_mul s)
  filter_upwards [hG, bG, bϖ, lu.eventually_lt_const one_pos, ld.eventually_lt_const (half_pos one_pos)] with i ⟨g1, g2, _⟩ ⟨b1, b2, b3⟩ b4 m1 m2 t
  have ht : ∀ x : ℝ, 0 ≤ x → ‖(t : ℝ)‖ * x ≤ x := fun x hx => mul_le_of_le_one_left hx (by rw [Real.norm_of_nonneg t.2.1]; exact t.2.2)
  have n1 : ‖(t : ℝ) • (γ i ∘L g₁ i)‖ ≤ ‖γ i‖ * c := by
    rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left b2 (norm_nonneg _)))
  have n2 : ‖(t : ℝ) • (γ i ∘L g₂ i)‖ ≤ ‖γ i‖ * c := by
    rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left b3 (norm_nonneg _)))
  have n3 : ‖(t : ℝ) • (ϖ i ∘L G₁ i)‖ ≤ P * c := by
    rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul b4 b1 (norm_nonneg _) P0))
  have n4 : ‖(t : ℝ) • (ϖ i ∘L G₂ i)‖ < 1 / 2 := by rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans_lt m2
  have n5 : s⁻¹ * (P * c) ≤ 1 / 2 := by rw [inv_mul_le_iff₀ s0, hs]; linarith
  have key := bijective_block (K := K) (a := (t : ℝ) • (γ i ∘L g₁ i)) (b := (t : ℝ) • (γ i ∘L g₂ i)) (c := (t : ℝ) • (ϖ i ∘L G₁ i)) (d := (t : ℝ) • (ϖ i ∘L G₂ i)) s0
    ((add_le_add n1 (mul_le_mul_of_nonneg_left n2 s0.le)).trans_lt m1) (by have := mul_le_mul_of_nonneg_left n3 (inv_pos.2 s0).le; linarith)
  have hsum : ∀ v : F × K, G i v = G i (v.1, 0) + G i (0, v.2) := fun v => by rw [← map_add]; exact congrArg (G i) (Prod.ext (add_zero _).symm (zero_add _).symm)
  have bj : Function.Bijective (𝒮.opL (A i)) := ⟨fun v w hvw => by rw [← g1 v, hvw, g1], fun w => ⟨_, g2 w⟩⟩
  have e : ⇑((𝒮.seg (𝒮' i) t).opL (A i)) = (fun v : F × K => (v.1 + (((t : ℝ) • (γ i ∘L g₁ i)) v.1 + ((t : ℝ) • (γ i ∘L g₂ i)) v.2), v.2 + (((t : ℝ) • (ϖ i ∘L G₁ i)) v.1 + ((t : ℝ) • (ϖ i ∘L G₂ i)) v.2))) ∘ 𝒮.opL (A i) := funext fun x => by
    obtain ⟨v, rfl⟩ : ∃ v, G i v = x := ⟨_, g1 x⟩
    have a := g2 v
    have a1 : A i (G i v).1 + 𝒮.c (G i v).2 = v.1 := congrArg Prod.fst a
    have a2 : 𝒮.π (G i v).1 = v.2 := congrArg Prod.snd a
    have w1 : (G i v).1 = G₁ i v.1 + G₂ i v.2 := congrArg Prod.fst (hsum v)
    have w2 : (G i v).2 = g₁ i v.1 + g₂ i v.2 := congrArg Prod.snd (hsum v)
    rw [Function.comp_apply, a]
    refine Prod.ext ?_ ?_
    · change A i (G i v).1 + (𝒮.c (G i v).2 + (t : ℝ) • γ i (G i v).2) = v.1 + ((t : ℝ) • γ i (g₁ i v.1) + (t : ℝ) • γ i (g₂ i v.2))
      rw [← add_assoc, a1, w2, map_add, smul_add]
    · change 𝒮.π (G i v).1 + (t : ℝ) • ϖ i (G i v).1 = v.2 + ((t : ℝ) • ϖ i (G₁ i v.1) + (t : ℝ) • ϖ i (G₂ i v.2))
      rw [a2, w1, map_add, smul_add]
  rw [e]
  exact key.comp bj

/-- **The readings by `(c, π)` and by `(c_i, π_i)` agree** finally at the operators `A_i`. -/
theorem Stab.eventually_read_strong {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) {ρ M : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {A : ι → E →L[ℝ] F} (hM : ∀ᶠ i in l, ‖A i‖ ≤ M) (hS : ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - A i‖ < ρ → Function.Bijective (𝒮.opL S))
    (hA : ∀ x, Tendsto (fun i => A i x) l (𝓝 (T.1 x))) {𝒮' : ι → Stab E F C K} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ e, Tendsto (fun i => (𝒮' i).π e) l (𝓝 (𝒮.π e))) {N : ℝ} (hN : ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ N) :
    ∀ᶠ i in l, ∀ hF : (A i).IsFredholm, ∃ (h₀ : 𝒮.Good ⟨A i, hF⟩) (h₁ : (𝒮' i).Good ⟨A i, hF⟩), ∀ r : Or (⟨A i, hF⟩ : FredholmOp E F), Stab.read h₁ r = Stab.read h₀ r := by
  filter_upwards [Stab.eventually_bijective_seg h hρ hM hS hA hc hπ hN] with i hi hF
  have hg : ∀ t : unitInterval, (𝒮.seg (𝒮' i) t).Good ⟨A i, hF⟩ := fun t => hi t
  have h₀ : 𝒮.Good ⟨A i, hF⟩ := by have := hg 0; rwa [Set.Icc.coe_zero, Stab.seg_zero] at this
  have h₁ : (𝒮' i).Good ⟨A i, hF⟩ := by have := hg 1; rwa [Set.Icc.coe_one, Stab.seg_one] at this
  exact ⟨h₀, h₁, fun r => Stab.read_seg hg h₀ h₁ r⟩

end SFT.Orientation
