import SFT.Orientation.StrongConj
import SFT.Orientation.PathShift

/-!
# Gluing along families with collectively compact differences

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.4 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.3–6.6.

`IsOrn.glue_strong` compares two families `T`, `S` of Fredholm operators, continuous in the norm, by isomorphisms `A_p`, `Γ_p` which are continuous only at each vector, if `S_p A_p - Γ_p T_p` is compact and continuous in the norm. Here the last condition is replaced by a weaker one:
`K_p = Γ_p⁻¹ S_p A_p - T_p` is compact, and near a given point `K_p = c_p + ν_p`, where all `c_p` map the unit ball into one compact set and `ν_p` is continuous in the norm. This is the form in which the linearizations at points where the section does not vanish are given.

* `continuous_symm_apply`: the inverses of a strongly continuous family with locally bounded inverses.
* `Stab.eventually_bijective_sub_add`: `Stab.eventually_bijective_sub` with an additional perturbation which tends to `0` in the norm.
* `Stab.read_tr_of_path`: the reading does not change along a path of compact perturbations.
* **`IsOrn.glue_collCpt`**: the gluing map takes orientations along `T` to orientations along `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Set Metric SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
  {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [CompleteSpace C] [CompleteSpace K]
  {B : Type*} [TopologicalSpace B]

omit [CompleteSpace E] [CompleteSpace G] in
/-- The inverses of a strongly continuous family of isomorphisms are strongly continuous, if they are locally bounded. -/
theorem continuous_symm_apply {A : B → E ≃L[ℝ] G} (hA : ∀ e, Continuous fun p => A p e) (hAb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖((A p).symm : G →L[ℝ] E)‖ ≤ M) (g : G) : Continuous fun p => (A p).symm g := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  obtain ⟨M, hM⟩ := hAb q
  have h1 : Tendsto (fun p => M * ‖A q ((A q).symm g) - A p ((A q).symm g)‖) (𝓝 q) (𝓝 0) := by
    have h2 : Tendsto (fun p => A q ((A q).symm g) - A p ((A q).symm g)) (𝓝 q) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A q ((A q).symm g))).sub ((hA ((A q).symm g)).tendsto q)
    simpa using h2.norm.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [hM] with p hp
  have e : (A p).symm g - (A q).symm g = (A p).symm (A q ((A q).symm g) - A p ((A q).symm g)) := by
    rw [map_sub, (A p).symm_apply_apply, (A q).apply_symm_apply]
  rw [e]
  exact (((A p).symm : G →L[ℝ] E).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

omit [CompleteSpace E] [CompleteSpace F] in
/-- A strongly continuous, locally bounded family is continuous in both variables along `p ↦ y_p`. -/
theorem continuous_strong_apply {L : B → E →L[ℝ] F} (hL : ∀ e, Continuous fun p => L p e) (hLb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖L p‖ ≤ M) {y : B → E} (hy : Continuous y) : Continuous fun p => L p (y p) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨M, hM⟩ := hLb q
  have h1 : Tendsto (fun p => M * ‖y p - y q‖) (𝓝 q) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hy.tendsto q)).const_mul M
  have h2 : Tendsto (fun p => L p (y p - y q)) (𝓝 q) (𝓝 0) :=
    squeeze_zero_norm' (hM.mono fun p hp => ((L p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) h1
  have h3 := h2.add ((hL (y q)).tendsto q)
  rw [zero_add] at h3
  exact h3.congr fun p => by rw [← map_add, sub_add_cancel]

/-- Collectively compact operators between bounded operators and a fixed one. -/
theorem CollCpt.comp_comp {X X' Y Y' ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {l : Filter ι}
    {κ : ι → X →L[ℝ] Y} (h : CollCpt κ l) (L : Y →L[ℝ] Y') {R : ι → X' →L[ℝ] X} {M : ℝ} (hR : ∀ᶠ i in l, ‖R i‖ ≤ M) : CollCpt (fun i => L ∘L κ i ∘L R i) l := by
  obtain ⟨Q, hQ, h1⟩ := h
  have hM' : 0 < |M| + 1 := by positivity
  refine ⟨(fun y => L ((|M| + 1) • y)) '' Q, hQ.image (L.continuous.comp (continuous_const_smul _)), ?_⟩
  filter_upwards [h1, hR] with i a b x hx
  refine ⟨κ i ((|M| + 1)⁻¹ • R i x), a _ ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hM'.le, inv_mul_le_iff₀ hM', mul_one]
    have h2 : ‖R i x‖ ≤ ‖R i‖ * 1 := (R i).le_opNorm_of_le hx
    rw [mul_one] at h2
    exact h2.trans (b.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  · change L ((|M| + 1) • κ i ((|M| + 1)⁻¹ • R i x)) = L (κ i (R i x))
    rw [map_smul (κ i), smul_inv_smul₀ hM'.ne']

/-- The operators for which a stabilization is good are open. -/
theorem Stab.exists_radius {𝒮 : Stab E F C K} {T : FredholmOp E F} (h : 𝒮.Good T) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : E →L[ℝ] F, ‖S - T.1‖ < ρ → Function.Bijective (𝒮.opL S) := by
  let e : (E × C) ≃L[ℝ] F × K := ContinuousLinearEquiv.ofBijective (𝒮.opL T.1) (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)
  have hc : Continuous fun S : E →L[ℝ] F => 𝒮.opL S := by
    have h1 : (fun S : E →L[ℝ] F => 𝒮.opL S) = fun S => (ContinuousLinearMap.inl ℝ F K).comp (S.comp (ContinuousLinearMap.fst ℝ E C)) + 𝒮.opL 0 := funext fun S => ContinuousLinearMap.ext fun v => by
      change (S v.1 + 𝒮.c v.2, 𝒮.π v.1) = (S v.1, (0 : K)) + ((0 : F) + 𝒮.c v.2, 𝒮.π v.1)
      rw [Prod.mk_add_mk, zero_add, zero_add]
    rw [h1]
    exact (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const
  have h2 : ∀ᶠ S in 𝓝 T.1, 𝒮.opL S ∈ range ((↑) : ((E × C) ≃L[ℝ] F × K) → (E × C) →L[ℝ] F × K) := hc.continuousAt.eventually (by
    have := ContinuousLinearEquiv.nhds e
    exact this)
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ρ, hρ, fun S hS => ?_⟩
  obtain ⟨g, hg⟩ := h3 (by rwa [dist_eq_norm])
  rw [← hg]; exact g.bijective

/-- **A stabilization which is good at `S_q` is good at `S_p - t (κ_p + β_p)`**, `0 ≤ t ≤ 1`, for all `p` near `q`, if `S` is continuous in the norm, the `κ_p` are collectively compact and tend to `0` at each vector, and `β_p → 0` in the norm. -/
theorem Stab.eventually_bijective_sub_add {S : B → FredholmOp E F} {q : B} (hS : ContinuousAt S q) {𝒮 : Stab E F C K} (h₀ : 𝒮.Good (S q)) {κ β : B → E →L[ℝ] F} (hκ : CollCpt κ (𝓝 q)) (hκ0 : ∀ x, Tendsto (fun p => κ p x) (𝓝 q) (𝓝 0))
    (hβ : Tendsto (fun p => ‖β p‖) (𝓝 q) (𝓝 0)) : ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL ((S p).1 - t • (κ p + β p))) := by
  obtain ⟨ρ, hρ, h1⟩ := Stab.exists_radius h₀
  let l : Filter (B × I) := comap Prod.fst (𝓝 q)
  have hl : Tendsto (Prod.fst : B × I → B) l (𝓝 q) := tendsto_comap
  let A : B × I → E →L[ℝ] F := fun i => (S i.1).1 - (i.2 : ℝ) • β i.1
  have hAn : Tendsto (fun i => ‖A i - (S q).1‖) l (𝓝 0) := by
    have a1 : Tendsto (fun p => ‖(S p).1 - (S q).1‖ + ‖β p‖) (𝓝 q) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (continuous_subtype_val.continuousAt.comp hS)).add hβ
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (a1.comp hl)
    have e : A i - (S q).1 = ((S i.1).1 - (S q).1) - (i.2 : ℝ) • β i.1 := by change (S i.1).1 - (i.2 : ℝ) • β i.1 - (S q).1 = _; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg i.2.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) i.2.2.2
  have hAt : Tendsto A l (𝓝 (S q).1) := tendsto_iff_norm_sub_tendsto_zero.2 hAn
  have hb : ∀ᶠ i in l, ‖A i‖ ≤ ‖(S q).1‖ + 1 := (hAt.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hs : ∀ᶠ i in l, ∀ S' : E →L[ℝ] F, ‖S' - A i‖ < ρ / 2 → Function.Bijective (𝒮.opL S') := by
    filter_upwards [hAn.eventually_lt_const (half_pos hρ)] with i hi S' hS'
    refine h1 S' ?_
    have e : S' - (S q).1 = (S' - A i) + (A i - (S q).1) := by abel
    rw [e]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hκ' : CollCpt (fun i : B × I => κ i.1) l := by
    obtain ⟨Q, hQ, h2⟩ := hκ
    exact ⟨Q, hQ, hl.eventually h2⟩
  have key := Stab.eventually_bijective_sub h₀ (half_pos hρ) hb hs (fun x => ((ContinuousLinearMap.apply ℝ F x).continuous.tendsto _).comp hAt) hκ' fun x => (hκ0 x).comp hl
  filter_upwards [eventually_comap.1 key] with p hp t ht
  have h3 := hp (p, ⟨t, ht⟩) rfl t ht
  have e : A (p, ⟨t, ht⟩) - t • κ p = (S p).1 - t • (κ p + β p) := by
    change (S p).1 - t • β p - t • κ p = _
    rw [smul_add]; abel
  rwa [e] at h3

/-- The reading does not change along a path of compact perturbations on which the stabilization is good. -/
theorem Stab.read_tr_of_path {𝒮 : Stab E F C K} {S₀ S₁ : FredholmOp E F} (S : I → FredholmOp E F) (hS : Continuous S) (e₀ : S 0 = S₀) (e₁ : S 1 = S₁) (h : ∀ t, 𝒮.Good (S t)) (hc : ∀ t, Cpt S₀ (S t)) (h₀ : 𝒮.Good S₀) (h₁ : 𝒮.Good S₁) (c : Cpt S₀ S₁) (r : Or S₀) :
    Stab.read h₁ (tr c r) = Stab.read h₀ r := by
  subst e₀ e₁
  rw [← Stab.move_eq_tr_of_path S hS h hc r, Stab.read_move]

/-- The same for the segment from `S - θ` to `S`. -/
theorem Stab.read_tr_of_sub {𝒮 : Stab E F C K} {S₀ S : FredholmOp E F} {θ : E →L[ℝ] F} (e : S₀.1 = S.1 - θ) (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL (S.1 - t • θ))) (h₀ : 𝒮.Good S₀) (h : 𝒮.Good S) (c : Cpt S₀ S) (r : Or S₀) :
    Stab.read h (tr c r) = Stab.read h₀ r := by
  have hθ : IsCompactOperator θ := by
    have h1 : IsCompactOperator (S.1 - S₀.1) := c
    rwa [e, sub_sub_cancel] at h1
  have hb' : ∀ t : I, Function.Bijective (𝒮.opL (S.1 - (1 - (t : ℝ)) • θ)) := fun t => hb _ ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  refine Stab.read_tr_of_path (fun t => ⟨S.1 - (1 - (t : ℝ)) • θ, Stab.isFredholm_of_bijective (hb' t)⟩) ?_ ?_ ?_ (fun t => hb' t) (fun t => ?_) h₀ h c r
  · exact (continuous_const.sub ((continuous_const.sub continuous_subtype_val).smul continuous_const)).subtype_mk _
  · refine Subtype.ext ?_
    change S.1 - (1 - (0 : ℝ)) • θ = S₀.1
    rw [sub_zero, one_smul, e]
  · refine Subtype.ext ?_
    change S.1 - (1 - (1 : ℝ)) • θ = S.1
    rw [sub_self, zero_smul, sub_zero]
  · change IsCompactOperator (S.1 - (1 - (t : ℝ)) • θ - S₀.1)
    have e2 : S.1 - (1 - (t : ℝ)) • θ - S₀.1 = (t : ℝ) • θ := by rw [e]; module
    rw [e2]; exact hθ.smul _

/-- **Gluing along a family with strongly continuous identifications and collectively compact differences.** `T`, `S` are continuous in the norm; `A_p e` and `Γ_p f` are continuous in `p` for all `e`, `f`, and `A_p`, `Γ_p` and their inverses are locally bounded; near every point the operators
`Γ_p⁻¹ S_p A_p - T_p` are sums of operators which map the unit ball into one compact set and of a part which is continuous in the norm. Then the gluing map takes orientations along `T` to orientations along `S`. -/
theorem IsOrn.glue_collCpt {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} (hS : Continuous S) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : ∀ e, Continuous fun p => A p e) (hAb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖(A p : E →L[ℝ] G)‖ ≤ M)
    (hAb' : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖((A p).symm : G →L[ℝ] E)‖ ≤ M) (hΓ : ∀ f, Continuous fun p => Γ p f) (hΓb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖(Γ p : F →L[ℝ] H)‖ ≤ M) (hΓb' : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖((Γ p).symm : H →L[ℝ] F)‖ ≤ M)
    (hK : ∀ q, ∃ c ν : B → E →L[ℝ] F, (∀ p, ((Γ p).symm : H →L[ℝ] F) ∘L (S p).1 ∘L (A p : E →L[ℝ] G) - (T p).1 = c p + ν p) ∧ CollCpt c (𝓝 q) ∧ ContinuousAt ν q) (h : ∀ p, Near (A p) (Γ p) (T p) (S p)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => Orientation.glue (h p) (o p) := by
  let k : B → E →L[ℝ] F := fun p => ((Γ p).symm : H →L[ℝ] F) ∘L (S p).1 ∘L (A p : E →L[ℝ] G) - (T p).1
  have hΓ' := continuous_symm_apply hΓ hΓb'
  have hA' := continuous_symm_apply hA hAb'
  have hk : ∀ e, Continuous fun p => k p e := fun e =>
    (continuous_strong_apply (L := fun p => ((Γ p).symm : H →L[ℝ] F)) hΓ' hΓb' ((continuous_subtype_val.comp hS).clm_apply (hA e))).sub ((continuous_subtype_val.comp hT).clm_apply continuous_const)
  have hkS : ∀ p v, (S p).1 (A p v) = Γ p ((T p).1 v + k p v) := fun p v => by
    change _ = Γ p ((T p).1 v + ((Γ p).symm ((S p).1 (A p v)) - (T p).1 v))
    rw [add_sub_cancel, (Γ p).apply_symm_apply]
  have hkc : ∀ p, IsCompactOperator (k p) := fun p => by
    have h1 : IsCompactOperator (((S p).1 - (conjOp (A p) (Γ p) (T p)).1) ∘L (A p : E →L[ℝ] G)) := IsCompactOperator.comp_clm (h p) (A p : E →L[ℝ] G)
    have e : k p = ((Γ p).symm : H →L[ℝ] F) ∘L (((S p).1 - (conjOp (A p) (Γ p) (T p)).1) ∘L (A p : E →L[ℝ] G)) := ContinuousLinearMap.ext fun v => by
      change (Γ p).symm ((S p).1 (A p v)) - (T p).1 v = (Γ p).symm ((S p).1 (A p v) - (conjOp (A p) (Γ p) (T p)).1 (A p v))
      rw [conjOp_spec, map_sub, (Γ p).symm_apply_apply]
    rw [e]; exact h1.clm_comp ((Γ p).symm : H →L[ℝ] F)
  refine isOrn_of_eventually_read hS fun q => ?_
  have : FiniteDimensional ℝ (Ker (S q)) := (S q).2.finite_ker
  obtain ⟨n, 𝒮, h₀⟩ := Stab.exists_good (S q)
  refine ⟨n, 𝒮, h₀, ?_⟩
  -- the operators `T_p + K_q`, and their conjugates
  let T' : B → FredholmOp E F := fun p => ⟨(T p).1 + k q, isFredholm_add_isCompactOperator (T p).2 (hkc q)⟩
  have hT' : Continuous T' := ((continuous_subtype_val.comp hT).add continuous_const).subtype_mk _
  have hc : ∀ p, Cpt (T p) (T' p) := fun p => by
    change IsCompactOperator ((T p).1 + k q - (T p).1)
    rw [add_sub_cancel_left]; exact hkc q
  let S' : B → FredholmOp G H := fun p => conjOp (A p) (Γ p) (T' p)
  have hS'q : S' q = S q := (eq_conjOp (A q) (Γ q) (T := T' q) (T' := S q) fun v => hkS q v).symm
  obtain ⟨c, ν, hcν, hcc, hν⟩ := hK q
  have hkd : ∀ p v, k p v - k q v = (c p - c q) v + (ν p - ν q) v := fun p v => by
    have e : ∀ p, k p v = c p v + ν p v := fun p => congrArg (fun L : E →L[ℝ] F => L v) (hcν p)
    rw [e, e]; change _ = (c p v - c q v) + (ν p v - ν q v); abel
  let κ : B → G →L[ℝ] H := fun p => (Γ q : F →L[ℝ] H) ∘L (c p - c q) ∘L ((A p).symm : G →L[ℝ] E)
  let β₁ : B → G →L[ℝ] H := fun p => ((Γ p : F →L[ℝ] H) - (Γ q : F →L[ℝ] H)) ∘L ((c p - c q) ∘L ((A p).symm : G →L[ℝ] E))
  let β₂ : B → G →L[ℝ] H := fun p => (Γ p : F →L[ℝ] H) ∘L (ν p - ν q) ∘L ((A p).symm : G →L[ℝ] E)
  let β : B → G →L[ℝ] H := fun p => β₁ p + β₂ p
  have hSS' : ∀ p, (S' p).1 = (S p).1 - (κ p + β p) := fun p => ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := (A p).surjective w
    rw [conjOp_spec]
    change Γ p ((T p).1 v + k q v) = (S p).1 (A p v) - (Γ q ((c p - c q) ((A p).symm (A p v))) + ((Γ p ((c p - c q) ((A p).symm (A p v))) - Γ q ((c p - c q) ((A p).symm (A p v)))) + Γ p ((ν p - ν q) ((A p).symm (A p v)))))
    have d1 : k p v = k q v + ((c p - c q) v + (ν p - ν q) v) := by rw [← hkd, add_sub_cancel]
    rw [(A p).symm_apply_apply, hkS, d1, map_add, map_add, map_add, map_add]; abel
  obtain ⟨M, hM⟩ := hAb' q
  obtain ⟨M', hM'⟩ := hΓb q
  have c0 : CollCpt (fun p => c p - c q) (𝓝 q) := hcc.sub (collCpt_const hcc.isCompact.self_of_nhds)
  have c1 : CollCpt κ (𝓝 q) := c0.comp_comp _ hM
  have c2 : CollCpt (fun p => (c p - c q) ∘L ((A p).symm : G →L[ℝ] E)) (𝓝 q) := c0.comp_comp (ContinuousLinearMap.id ℝ F) hM
  have hβ₁ : Tendsto (fun p => ‖β₁ p‖) (𝓝 q) (𝓝 0) := by
    refine tendsto_comp_collCpt (C := M' + ‖(Γ q : F →L[ℝ] H)‖) (hM'.mono fun p hp => (norm_sub_le _ _).trans (add_le_add hp le_rfl)) (fun y => ?_) c2
    simpa using ((hΓ y).tendsto q).sub (tendsto_const_nhds (x := Γ q y))
  have hν0 : Tendsto (fun p => ‖ν p - ν q‖) (𝓝 q) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hν
  have hβ₂ : Tendsto (fun p => ‖β₂ p‖) (𝓝 q) (𝓝 0) := by
    have a1 : Tendsto (fun p => |M'| * (‖ν p - ν q‖ * |M|)) (𝓝 q) (𝓝 0) := by simpa using (hν0.mul_const |M|).const_mul |M'|
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ a1
    filter_upwards [hM, hM'] with p b1 b2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (b2.trans (le_abs_self _)) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (b1.trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _))
  have hβ : Tendsto (fun p => ‖β p‖) (𝓝 q) (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) (fun p => norm_add_le _ _) (by simpa using hβ₁.add hβ₂)
  have hc0 : ∀ e, Tendsto (fun p => (c p - c q) e) (𝓝 q) (𝓝 0) := fun e => by
    have a1 : Tendsto (fun p => k p e - k q e) (𝓝 q) (𝓝 0) := by simpa using ((hk e).tendsto q).sub (tendsto_const_nhds (x := k q e))
    have a2 : Tendsto (fun p => (ν p - ν q) e) (𝓝 q) (𝓝 0) := by
      have a3 : Tendsto (fun p => ‖ν p - ν q‖ * ‖e‖) (𝓝 q) (𝓝 0) := by simpa using hν0.mul_const ‖e‖
      exact squeeze_zero_norm (fun p => (ν p - ν q).le_opNorm e) a3
    have a4 := a1.sub a2
    rw [sub_zero] at a4
    exact a4.congr fun p => by rw [hkd, add_sub_cancel_right]
  have hκ0 : ∀ x, Tendsto (fun p => κ p x) (𝓝 q) (𝓝 0) := fun x => by
    obtain ⟨M₁, -, hM₁⟩ := c0.bound
    have a1 : Tendsto (fun p => (c p - c q) ((A p).symm x - (A q).symm x)) (𝓝 q) (𝓝 0) := by
      have a2 : Tendsto (fun p => M₁ * ‖(A p).symm x - (A q).symm x‖) (𝓝 q) (𝓝 0) := by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 ((hA' x).tendsto q)).const_mul M₁
      exact squeeze_zero_norm' (hM₁.mono fun p hp => ((c p - c q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) a2
    have a3 : Tendsto (fun p => (c p - c q) ((A q).symm x)) (𝓝 q) (𝓝 0) := hc0 _
    have a4 := ((Γ q).continuous.tendsto _).comp (a1.add a3)
    rw [add_zero, map_zero] at a4
    refine a4.congr fun p => ?_
    change Γ q ((c p - c q) ((A p).symm x - (A q).symm x) + (c p - c q) ((A q).symm x)) = Γ q ((c p - c q) ((A p).symm x))
    rw [← map_add, sub_add_cancel]
  have h₀' : 𝒮.Good (S' q) := by rw [hS'q]; exact h₀
  have n1 := (IsOrn.tr hT hT' hc ho).eventually_read_strong hT' hA hAb hΓ' (S := S') (fun p v => conjOp_spec _ _ _ v) h₀'
  have n2 := Stab.eventually_bijective_sub_add hS.continuousAt h₀ c1 hκ0 hβ
  -- the reading at `S_p` is the one at the conjugate of `T_p + K_q`
  have key : ∀ p, (∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (𝒮.opL ((S p).1 - t • (κ p + β p)))) → ∀ (g' : 𝒮.Good (S' p)) (g : 𝒮.Good (S p)),
      Stab.read g (Orientation.glue (h p) (o p)) = Stab.read g' (conjOr (A p) (Γ p) (conjOp_spec (A p) (Γ p) (T' p)) (Orientation.tr (hc p) (o p))) := fun p hb g' g => by
    have c3 : Cpt (conjOp (A p) (Γ p) (T p)) (S' p) := by
      have e : (S' p).1 - (conjOp (A p) (Γ p) (T p)).1 = (Γ p : F →L[ℝ] H) ∘L k q ∘L ((A p).symm : G →L[ℝ] E) := ContinuousLinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := (A p).surjective w
        change (S' p).1 (A p v) - (conjOp (A p) (Γ p) (T p)).1 (A p v) = Γ p (k q ((A p).symm (A p v)))
        rw [conjOp_spec, conjOp_spec, (A p).symm_apply_apply]
        change Γ p ((T p).1 v + k q v) - Γ p ((T p).1 v) = _
        rw [map_add, add_sub_cancel_left]
      change IsCompactOperator ((S' p).1 - (conjOp (A p) (Γ p) (T p)).1)
      rw [e]; exact ((hkc q).comp_clm ((A p).symm : G →L[ℝ] E)).clm_comp (Γ p : F →L[ℝ] H)
    have c4 : Cpt (S' p) (S p) := c3.symm.trans (h p)
    rw [← tr_conj (A p) (Γ p) (conjOp_spec _ _ _) (conjOp_spec _ _ _) (hc p) c3 (o p), ← Stab.read_tr_of_sub (hSS' p) hb g' g c4, tr_trans c3 c4 (h p)]
    rfl
  filter_upwards [n1, n2] with p a b
  obtain ⟨g', hg'⟩ := a
  have g : 𝒮.Good (S p) := by
    have := b 0 ⟨le_rfl, zero_le_one⟩
    rwa [zero_smul, sub_zero] at this
  exact ⟨g, (key p b g' g).trans (hg'.trans (key q n2.self_of_nhds h₀' h₀).symm)⟩

end SFT.Orientation
