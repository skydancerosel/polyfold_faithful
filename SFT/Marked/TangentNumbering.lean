import Polyfold.Chapter1.PartialCones
import Polyfold.Chapter4.ScFormsPullback

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.3.8 (sc-smooth maps) and Theorem 2.3.16
(tangent maps).

# Two numberings of the same finite family of values

Let `e₁, …, e_n` and `e'₁, …, e'_n` be sc-smooth maps from an open set `U` of an M-polyfold to an M-polyfold, such that at every
`y ∈ U` the families `(e_i(y))` and `(e'_i(y))` agree up to a permutation, which may depend on `y`.
**`exists_perm_tangentMapOn`**: at every `x ∈ U` of level `1` there is one permutation `τ` with `e_i(x) = e'_{τ(i)}(x)` and
`Te_i = Te'_{τ(i)}` on `T_x`, for all `i`.

The permutation is not claimed to be locally constant. Proof: along a curve `x + th`, `t → 0`, one permutation occurs for
arbitrarily small `t`; so the vectors `h` are covered by finitely many closed subspaces, one for each permutation, and one of them is
the whole space (`exists_eq_top_of_cone`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

/-- **A generating convex cone is not covered by finitely many proper subspaces.** -/
theorem exists_eq_top_of_cone {V : Type*} [AddCommGroup V] [Module ℝ V] {T : Type*} [Finite T] (S : T → Submodule ℝ V) {K : Set V}
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) (hgen : ∀ v, ∃ x ∈ K, ∃ y ∈ K, v = x - y)
    (hK : ∀ x ∈ K, ∃ τ, x ∈ S τ) : ∃ τ, S τ = ⊤ := by
  refine Subspace.exists_eq_top_of_iUnion_eq_univ (eq_univ_of_forall fun v => ?_)
  obtain ⟨x, hx, y, hy, rfl⟩ := hgen v
  have h1 : ∀ n : ℕ, ∃ τ, x + (n : ℝ) • y ∈ S τ := fun n => hK _ (hadd _ hx _ (hsmul _ n.cast_nonneg _ hy))
  choose τ hτ using h1
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite τ
  have hm := hτ m
  have hn := hτ n
  rw [← h] at hn
  have h2 : ((m : ℝ) - n) • y ∈ S (τ m) := by
    have := (S (τ m)).sub_mem hm hn
    rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
  have hy' : y ∈ S (τ m) := ((S (τ m)).smul_mem_iff (sub_ne_zero.2 (Nat.cast_injective.ne hmn))).1 h2
  have hx' : x ∈ S (τ m) := by
    have := (S (τ m)).sub_mem hm ((S (τ m)).smul_mem (m : ℝ) hy')
    rwa [add_sub_cancel_right] at this
  exact mem_iUnion.2 ⟨τ m, (S (τ m)).sub_mem hx' hy'⟩

/-- Two curves with one-sided derivatives at `0` which agree for arbitrarily small `t > 0` have the same derivative. -/
theorem derivs_eq_of_frequently {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {v w : F}
    (hf : HasDerivWithinAt f v (Ioi 0) 0) (hg : HasDerivWithinAt g w (Ioi 0) 0) (h0 : f 0 = g 0) (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), f t = g t) : v = w := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 hf
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 hg
  refine tendsto_nhds_unique_of_frequently_eq h1 h2 (h.mono fun t ht => ?_)
  rw [slope_def_module, slope_def_module, ht, h0]

variable {X N : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  [TopologicalSpace N] [T2Space N] [ParacompactSpace N] {Q : MPolyfold N}

/-- **The tangent map in charts `φ`, `ψ` with `f(dom φ) ⊆ dom ψ`**: the derivative of `ψ ∘ f ∘ φ⁻¹ ∘ r`. -/
theorem tangentFiberEquiv_tangentMapOnFiber {f : X → N} {U : Set X} (hf : P.IsScSmoothOn Q f U) {φ : MChart X} {ψ : MChart N} (hφ : P.IsChart φ) (hψ : Q.IsChart ψ)
    (hφU : φ.source ⊆ U) (hfφ : MapsTo f φ.source ψ.source) (R : ScRetraction φ.model.E φ.model.C) (hR : R.retract = φ.model.O)
    {x : P.Level 1} {y : Q.Level 1} (hxy : f (P.levelVal 1 x) = Q.levelVal 1 y) (hxφ : P.levelVal 1 x ∈ φ.source) (hyψ : Q.levelVal 1 y ∈ ψ.source) (α : P.tangentFiber x) :
    (tangentFiberEquiv hψ hyψ (tangentMapOnFiber hf (hφU hxφ) hxy α) : ψ.model.E 0) =
      scDeriv R.U ((ψ ∘ f ∘ φ.symm) ∘ R) (levelLift φ 1 (P.levelVal 1 x)) (tangentFiberEquiv hφ hxφ α) := by
  have hV : TangentPre.fdomOn U φ f ψ = φ.source := by
    ext z; exact ⟨fun h => h.1.2, fun h => ⟨⟨hφU h, h⟩, hfφ h⟩⟩
  have him : φ '' TangentPre.fdomOn U φ f ψ = φ.model.O := by rw [hV]; exact φ.image_source
  have hsm : IsScSmoothRetractMap φ.model.E φ.model.C (φ '' TangentPre.fdomOn U φ f ψ) ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm) :=
    hf.smooth φ ψ hφ hψ _ (TangentPre.isOpen_fdomOn hf φ ψ) (fun _ h => h.1) (fun _ h => h.2)
  have hmem : α.1 ∈ P.tangentPreimage (TangentPre.fdomOn U φ f ψ) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2, hV]; exact hxφ
  have hαV : tangentChartMap hφ α.1 ∈ retractTangent φ.model.E φ.model.C (φ '' TangentPre.fdomOn U φ f ψ) := by
    rw [him]; exact tangentChartMap_mem hφ (mem_tangentChartSet_of_mem_fiber hxφ α.2)
  rw [coe_tangentFiberEquiv_apply, coe_tangentFiberEquiv_apply, tangentMapOnFiber_val, tangentChartMap_tangentMapOn hf hφ hψ hmem,
    retractTangentMap_apply hsm R (hR.trans him.symm) hαV]
  change scDeriv R.U _ (tangentChartMap hφ α.1).1 _ = _
  rw [tangentChartMap_fst_of_mem_fiber hφ hxφ α.2]

/-- **Two numberings of the same values.** -/
theorem exists_perm_tangentMapOn {n : ℕ} {e e' : Fin n → X → N} {U : Set X} (he : ∀ i, P.IsScSmoothOn Q (e i) U) (he' : ∀ i, P.IsScSmoothOn Q (e' i) U)
    (h : ∀ y ∈ U, ∃ τ : Equiv.Perm (Fin n), ∀ i, e i y = e' (τ i) y) {x : P.Level 1} (hx : P.levelVal 1 x ∈ U) (hU : IsOpen U) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, e i (P.levelVal 1 x) = e' (τ i) (P.levelVal 1 x)) ∧
      ∀ i, ∀ α ∈ P.tangentFiber x, tangentMapOn (he i) α = tangentMapOn (he' (τ i)) α := by
  classical
  set x₀ := P.levelVal 1 x
  -- charts at the values, one for each value
  have hψ : ∀ q : N, ∃ ψ : MChart N, Q.IsChart ψ ∧ q ∈ ψ.source := fun q => Q.exists_isChart_mem_source q
  choose ψ hψ hqψ using hψ
  -- a chart at `x` with small domain
  obtain ⟨φ₀, hφ₀, hxφ₀⟩ := P.exists_isChart_mem_source x₀
  have hW : ∀ᶠ z in 𝓝 x₀, z ∈ φ₀.source ∩ U ∧ (∀ i, e i z ∈ (ψ (e i x₀)).source) ∧ ∀ i, e' i z ∈ (ψ (e' i x₀)).source := by
    refine Filter.Eventually.and (p := fun z => z ∈ φ₀.source ∩ U) ((φ₀.isOpen_source.inter hU).mem_nhds ⟨hxφ₀, hx⟩) ((eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => ?_))
    · exact ((he i).continuousOn.continuousAt (hU.mem_nhds hx)).eventually ((ψ _).isOpen_source.mem_nhds (hqψ _))
    · exact ((he' i).continuousOn.continuousAt (hU.mem_nhds hx)).eventually ((ψ _).isOpen_source.mem_nhds (hqψ _))
  obtain ⟨W, hW1, hWo, hxW⟩ := eventually_nhds_iff.1 hW
  have hWφ : W ⊆ φ₀.source := fun z hz => (hW1 z hz).1.1
  set φ := φ₀.restrict hWφ hWo
  have hφ : P.IsChart φ := MPolyfold.IsChart.restrict P hφ₀ _ _
  have hφU : φ.source ⊆ U := fun z hz => (hW1 z hz).1.2
  have hxφ : x₀ ∈ φ.source := hxW
  obtain ⟨R, hR⟩ := φ.model.isScRetract
  set a := levelLift φ 1 x₀
  have ha0 : φ.model.E.toBase 1 a = φ x₀ := P.toBase_levelLift hφ hxφ (levelVal_mem x)
  have haO : a ∈ φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, hR, ha0]; exact φ.image_source ▸ mem_image_of_mem φ hxφ
  have haU : a ∈ φ.model.E.lvlSet R.U 1 := R.lvlSet_retract_subset 1 haO
  have hRa : R (φ.model.E.toBase 1 a) = φ x₀ := by
    rw [← ha0]; exact R.apply_eq_self_of_mem_retract haO
  have hC := R.relOpen.isPartialQuadrant
  have hC1 := IsPartialQuadrant.isPartialCone (IsPartialQuadrant.shift hC)
  -- the curves
  have hcur : ∀ c ∈ φ.model.E.lvlSet φ.model.C 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t • c ∈ φ.model.E.lvlSet R.U 1 := fun c hc => by
    obtain ⟨O, hO, hUO⟩ := R.relOpen.relOpen
    have h1 : Tendsto (fun t : ℝ => a + t • c) (𝓝[>] 0) (𝓝 a) := by
      have : Continuous fun t : ℝ => a + t • c := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have haC : a ∈ φ.model.E.lvlSet φ.model.C 1 := (hUO ▸ haU : φ.model.E.toBase 1 a ∈ O ∩ φ.model.C).2
    filter_upwards [h1.eventually ((φ.model.E.isOpen_lvlSet hO 1).mem_nhds (hUO ▸ haU : φ.model.E.toBase 1 a ∈ O ∩ φ.model.C).1), self_mem_nhdsWithin] with t ht1 ht2
    rw [ScBanach.mem_lvlSet, hUO]
    refine ⟨ht1, ?_⟩
    have h2 : (2 : ℝ)⁻¹ • ((2 : ℝ) • a) + (2 : ℝ)⁻¹ • ((2 * t) • c) ∈ φ.model.E.lvlSet φ.model.C 1 :=
      hC1.convex (hC1.smul_mem 2 zero_le_two a haC) (hC1.smul_mem (2 * t) (by have := mem_Ioi.1 ht2; positivity) c hc) (by norm_num) (by norm_num) (by norm_num)
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at h2
  have hz : ∀ z ∈ R.U, φ.symm (R z) ∈ φ.source := fun z hz => φ.symm_mapsTo (hR ▸ mem_image_of_mem R hz)
  have hzc : ∀ c ∈ φ.model.E.lvlSet φ.model.C 1, Tendsto (fun t : ℝ => φ.symm (R (φ.model.E.toBase 1 (a + t • c)))) (𝓝[>] 0) (𝓝 x₀) := fun c hc => by
    have h1 : Tendsto (fun t : ℝ => φ.model.E.toBase 1 (a + t • c)) (𝓝[>] 0) (𝓝[R.U] (φ.model.E.toBase 1 a)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hcur c hc⟩
      have : Continuous fun t : ℝ => φ.model.E.toBase 1 (a + t • c) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : ContinuousOn (fun z => φ.symm (R z)) R.U := φ.continuousOn_invFun.comp R.isSc1.isSc0.continuousOn_base fun z hz => hR ▸ mem_image_of_mem R hz
    have h3 := (h2 _ haU).tendsto.comp h1
    rwa [hRa, φ.symm_apply_apply hxφ] at h3
  -- the functions in the charts
  let g : ∀ (q : N) (f : X → N), φ.model.E 0 → (ψ q).model.E 0 := fun q f => (ψ q ∘ f ∘ φ.symm) ∘ R
  have hg : ∀ (q : N) (f : X → N), P.IsScSmoothOn Q f U → MapsTo f φ.source (ψ q).source → IsSc1 R.U (g q f) := fun q f hf hm =>
    ((hf.smooth φ (ψ q) hφ (hψ _) φ.source φ.isOpen_source (fun z hz => ⟨hφU hz, hz⟩) hm).comp_isScSmooth R (hR.trans φ.image_source.symm)).isSc1
  have hder : ∀ (q : N) (f : X → N), P.IsScSmoothOn Q f U → MapsTo f φ.source (ψ q).source → ∀ c ∈ φ.model.E.lvlSet φ.model.C 1,
      HasDerivWithinAt (fun t : ℝ => g q f (φ.model.E.toBase 1 (a + t • c))) (scDeriv R.U (g q f) a (φ.model.E.toBase 1 c)) (Ioi 0) 0 := fun q f hf hm c hc => by
    have h1 := (hg q f hf hm).isSc1With_scDeriv.hasFDerivWithinAt a haU
    have h2 : HasDerivWithinAt (fun t : ℝ => a + t • c) c {t : ℝ | a + t • c ∈ φ.model.E.lvlSet R.U 1} 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const c).const_add a).hasDerivWithinAt
    have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1 h2 (fun t ht => ht) (by simp)
    exact h3.mono_of_mem_nhdsWithin (hcur c hc)
  let T := {τ : Equiv.Perm (Fin n) // ∀ i, e i x₀ = e' (τ i) x₀}
  let L : T → ∀ i, φ.model.E 0 →L[ℝ] (ψ (e i x₀)).model.E 0 := fun τ i => scDeriv R.U (g (e i x₀) (e i)) a - scDeriv R.U (g (e i x₀) (e' (τ.1 i))) a
  let S : T → Submodule ℝ (φ.model.E 1) := fun τ => ⨅ i, LinearMap.ker (((L τ i).comp (φ.model.E.toBase 1) : φ.model.E 1 →L[ℝ] (ψ (e i x₀)).model.E 0) : φ.model.E 1 →ₗ[ℝ] (ψ (e i x₀)).model.E 0)
  have hme : ∀ i, MapsTo (e i) φ.source (ψ (e i x₀)).source := fun i z hz => (hW1 z hz).2.1 i
  have hme' : ∀ (τ : T) i, MapsTo (e' (τ.1 i)) φ.source (ψ (e i x₀)).source := fun τ i z hz => by
    rw [τ.2 i]; exact (hW1 z hz).2.2 _
  have hcov : ∀ c ∈ φ.model.E.lvlSet φ.model.C 1, ∃ τ, c ∈ S τ := fun c hc => by
    have h1 : ∃ τ : Equiv.Perm (Fin n), ∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, e i (φ.symm (R (φ.model.E.toBase 1 (a + t • c)))) = e' (τ i) (φ.symm (R (φ.model.E.toBase 1 (a + t • c)))) := by
      by_contra hn
      push Not at hn
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
        filter_upwards [hcur c hc, eventually_all.2 hn] with t ht1 ht2
        obtain ⟨τ, hτ⟩ := h _ (hφU (hz _ ht1))
        obtain ⟨i, hi⟩ := ht2 τ
        exact hi (hτ i)
      exact h2.exists.elim fun _ h => h
    obtain ⟨τ, hτ⟩ := h1
    have hτ0 : ∀ i, e i x₀ = e' (τ i) x₀ := fun i =>
      tendsto_nhds_unique_of_frequently_eq ((((he i).continuousOn.continuousAt (hU.mem_nhds hx)).tendsto).comp (hzc c hc))
        ((((he' (τ i)).continuousOn.continuousAt (hU.mem_nhds hx)).tendsto).comp (hzc c hc)) (hτ.mono fun t ht => ht i)
    refine ⟨⟨τ, hτ0⟩, Submodule.mem_iInf _ |>.2 fun i => ?_⟩
    have h3 := derivs_eq_of_frequently (hder _ _ (he i) (hme i) c hc) (hder _ _ (he' (τ i)) (hme' ⟨τ, hτ0⟩ i) c hc) ?_ (hτ.mono fun t ht => congrArg (ψ (e i x₀)) (ht i))
    · exact sub_eq_zero.2 h3
    · have h4 : φ.symm (R (φ.model.E.toBase 1 (a + (0 : ℝ) • c))) = x₀ := by
        rw [zero_smul, add_zero, hRa, φ.symm_apply_apply hxφ]
      change ψ (e i x₀) (e i (φ.symm (R _))) = ψ (e i x₀) (e' (τ i) (φ.symm (R _)))
      rw [h4, ← hτ0 i]
  obtain ⟨τ, hτ⟩ := exists_eq_top_of_cone S (K := φ.model.E.lvlSet φ.model.C 1) (fun x hx y hy => by
      have h2 := hC1.convex (hC1.smul_mem 2 zero_le_two x hx) (hC1.smul_mem 2 zero_le_two y hy) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul] at h2) hC1.smul_mem (fun v => by
      obtain ⟨c₀, hc₀⟩ := hC1.interior_nonempty
      have h1 : Tendsto (fun t : ℝ => (c₀ : φ.model.E 1) + t • v) (𝓝[>] 0) (𝓝 c₀) := by
        have : Continuous fun t : ℝ => (c₀ : φ.model.E 1) + t • v := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht1, ht2⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hc₀)).and self_mem_nhdsWithin).exists
      have ht0 : (0 : ℝ) < t := ht2
      refine ⟨_, hC1.smul_mem t⁻¹ (inv_nonneg.2 ht0.le) _ ht1, _, hC1.smul_mem t⁻¹ (inv_nonneg.2 ht0.le) _ (interior_subset hc₀), ?_⟩
      rw [← smul_sub]
      change v = t⁻¹ • ((c₀ : φ.model.E 1) + t • v - c₀)
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]) hcov
  refine ⟨τ.1, τ.2, fun i α hα => ?_⟩
  have hL : scDeriv R.U (g (e i x₀) (e i)) a = scDeriv R.U (g (e i x₀) (e' (τ.1 i))) a := by
    refine ContinuousLinearMap.coeFn_injective ((φ.model.E.denseRange_inclK 0 1).equalizer (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext fun c => ?_))
    have h1 : c ∈ S τ := hτ ▸ Submodule.mem_top
    exact sub_eq_zero.1 ((Submodule.mem_iInf _).1 h1 i)
  -- the point `e_i(x)` of level `1`
  have hy1 : e i x₀ ∈ Q.levelSet 1 := (he i).mapsTo_levelSet 1 ⟨hx, levelVal_mem x⟩
  have hxy : e i x₀ = Q.levelVal 1 (Q.levelMk 1 _ hy1) := (levelVal_levelMk _ _ _).symm
  have hyψ : Q.levelVal 1 (Q.levelMk 1 _ hy1) ∈ (ψ (e i x₀)).source := hxy ▸ hqψ _
  have k1 := tangentFiberEquiv_tangentMapOnFiber (he i) hφ (hψ _) hφU (hme i) R hR hxy hxφ hyψ ⟨α, hα⟩
  have k2 := tangentFiberEquiv_tangentMapOnFiber (he' (τ.1 i)) hφ (hψ _) hφU (hme' τ i) R hR ((τ.2 i).symm.trans hxy) hxφ hyψ ⟨α, hα⟩
  have k3 := (tangentFiberEquiv (hψ _) hyψ).injective (Subtype.ext (k1.trans ((congrArg (fun D : φ.model.E 0 →L[ℝ] (ψ (e i x₀)).model.E 0 => D (tangentFiberEquiv hφ hxφ ⟨α, hα⟩)) hL).trans k2.symm)))
  exact congrArg Subtype.val k3

end SFT
