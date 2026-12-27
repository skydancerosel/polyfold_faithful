import SFT.Orientation.GlueFamily
import SFT.Orientation.StabFamily
import GWMemoir.General.GluedLinearParametrix

/-!
# Conjugation of orientations by families which are continuous only strongly

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6: the orientations of the linearized operators are compared at different points of the space of maps. The identifications of the
spaces of sections at two points contain rotations and shifts of the domain. These depend on the point continuously for every fixed section, but not in the operator norm, so `IsOrn.conj_family` does not apply to them.

`T_p : E → F` are Fredholm operators, continuous in the norm in the parameter `p ∈ B`; `B` is an arbitrary topological space. `A_p : E ≃ G`, `Γ_p : F ≃ H` are isomorphisms such that

* `p ↦ A_p e` is continuous for every `e`, and `‖A_p‖` is locally bounded,
* `p ↦ Γ_p⁻¹ f` is continuous for every `f`.

`S_p = Γ_p T_p A_p⁻¹`, and an orientation `o` along `T` is carried to `o'_p = (A_p, Γ_p)_* o_p`.

* `Stab.pull`: the stabilization `(Γ⁻¹ c, π A)`; `Stab.pull_good_iff`, `Stab.read_pull`: the reading of an orientation is natural.
* `Stab.read_congr`: the reading of a fixed orientation does not change along a path of stabilizations.
* `Stab.eventually_read`, `isOrn_of_eventually_read`: a family of orientations is an orientation along `T` if and only if its readings in stabilizations are locally constant.
* **`Stab.eventually_seg_good`**: if `(c_p, π_p)` converges strongly to `(c_q, π_q)` and is locally bounded, the segment from `(c_q, π_q)` to `(c_p, π_p)` consists of stabilizations of `T_p`, for `p` near `q`.
* **`IsOrn.eventually_read_strong`**: a stabilization of `S_q` stabilizes `S_p` for all `p` near `q`, and the reading of `o'_p` is constant near `q`. Nothing is supposed about the continuity of `S_p`.
* **`IsOrn.conj_strong`**: if `S_p` is continuous in the norm, `o'` is an orientation along `S`.
* **`IsOrn.glue_strong`**: the same if `S_p A_p - Γ_p T_p` is compact and continuous in the norm, and `‖Γ_p⁻¹‖` is locally bounded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Bundle GWMemoir.General
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-! ## 1. Naturality of the reading -/

/-- The stabilization `(Γ⁻¹ c, π A)`. -/
def Stab.pull (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (𝒮 : Stab G H C K) : Stab E F C K := ⟨(Γ.symm : H →L[ℝ] F) ∘L 𝒮.c, 𝒮.π ∘L (A : E →L[ℝ] G)⟩

section Pull

variable {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {T : FredholmOp E F} {S : FredholmOp G H} {𝒮 : Stab G H C K}

theorem Stab.pull_conj (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (v : E × C) : (𝒮.op S).1 (A.prodCongr (ContinuousLinearEquiv.refl ℝ C) v) = Γ.prodCongr (ContinuousLinearEquiv.refl ℝ K) (((𝒮.pull A Γ).op T).1 v) := by
  refine Prod.ext ?_ rfl
  change S.1 (A v.1) + 𝒮.c v.2 = Γ (T.1 v.1 + Γ.symm (𝒮.c v.2))
  rw [map_add, Γ.apply_symm_apply, e]

theorem Stab.pull_good_iff (e : ∀ v, S.1 (A v) = Γ (T.1 v)) : (𝒮.pull A Γ).Good T ↔ 𝒮.Good S := by
  refine ⟨fun h => IsIso.conj h (Stab.pull_conj e), fun h => ?_⟩
  refine IsIso.conj (A := (A.prodCongr (ContinuousLinearEquiv.refl ℝ C)).symm) (Γ := (Γ.prodCongr (ContinuousLinearEquiv.refl ℝ K)).symm) h fun v => ?_
  rw [ContinuousLinearEquiv.eq_symm_apply, ← Stab.pull_conj e, ContinuousLinearEquiv.apply_symm_apply]

/-- **The reading is natural**: `(A, Γ)_* r` read in `(c, π)` is `r` read in `(Γ⁻¹ c, π A)`. -/
theorem Stab.read_pull (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (h : (𝒮.pull A Γ).Good T) (h' : 𝒮.Good S) (r : Or T) : Stab.read h' (conjOr A Γ e r) = Stab.read h r := by
  refine Stab.read_eq_of h' ?_
  have e0 : ∀ v, (zeroCK C K).1 (ContinuousLinearEquiv.refl ℝ C v) = ContinuousLinearEquiv.refl ℝ K ((zeroCK C K).1 v) := fun _ => rfl
  have e1 : ∀ v, (prodOp S (zeroCK C K)).1 (A.prodCongr (ContinuousLinearEquiv.refl ℝ C) v) = Γ.prodCongr (ContinuousLinearEquiv.refl ℝ K) ((prodOp T (zeroCK C K)).1 v) := fun v => Prod.ext (e v.1) rfl
  have a1 := conj_sumRay A Γ e (ContinuousLinearEquiv.refl ℝ C) (ContinuousLinearEquiv.refl ℝ K) e0 e1 r (Stab.read h r)
  rw [conjOr_refl e0] at a1
  rw [← a1, tr_conj _ _ e1 (Stab.pull_conj e) ((𝒮.pull A Γ).cpt_op T) (𝒮.cpt_op S), Stab.read_spec h r]
  exact conjOr_unitOr h h' _

end Pull

/-! ## 2. Change of the stabilization -/

/-- **A path of stabilizations of a fixed operator does not change the reading.** -/
theorem Stab.read_congr {T : FredholmOp E F} (𝒮 : I → Stab E F C K) (hc : Continuous fun t => (𝒮 t).c) (hπ : Continuous fun t => (𝒮 t).π) (h : ∀ t, (𝒮 t).Good T) (r : Or T) : Stab.read (h 1) r = Stab.read (h 0) r := by
  have hS : Continuous fun t => (𝒮 t).op T := by
    refine Continuous.subtype_mk ?_ _
    have e : (fun t => (𝒮 t).opL T.1) = fun t => (ContinuousLinearMap.inl ℝ F K).comp (T.1.comp (ContinuousLinearMap.fst ℝ E C)) + (ContinuousLinearMap.inl ℝ F K).comp ((𝒮 t).c.comp (ContinuousLinearMap.snd ℝ E C)) +
        (ContinuousLinearMap.inr ℝ F K).comp ((𝒮 t).π.comp (ContinuousLinearMap.fst ℝ E C)) := funext fun t => ContinuousLinearMap.ext fun v => Prod.ext (add_zero _).symm (by
      change (𝒮 t).π v.1 = 0 + 0 + (𝒮 t).π v.1; rw [zero_add, zero_add])
    rw [e]
    exact (continuous_const.add (continuous_const.clm_comp (hc.clm_comp continuous_const))).add (continuous_const.clm_comp (hπ.clm_comp continuous_const))
  have k : ∀ t, Cpt ((𝒮 0).op T) ((𝒮 t).op T) := fun t => ((𝒮 0).cpt_op T).symm.trans ((𝒮 t).cpt_op T)
  refine Stab.read_eq_of (h 1) ?_
  rw [← tr_trans ((𝒮 0).cpt_op T) (k 1), Stab.read_spec (h 0) r]
  exact tr_unitOr (fun t => (𝒮 t).op T) hS h k

/-- The segment from `𝒮` to `𝒮'`. -/
def Stab.seg (𝒮 𝒮' : Stab E F C K) (t : ℝ) : Stab E F C K := ⟨𝒮.c + t • (𝒮'.c - 𝒮.c), 𝒮.π + t • (𝒮'.π - 𝒮.π)⟩

theorem Stab.seg_zero (𝒮 𝒮' : Stab E F C K) : 𝒮.seg 𝒮' 0 = 𝒮 := by simp [Stab.seg]

theorem Stab.seg_one (𝒮 𝒮' : Stab E F C K) : 𝒮.seg 𝒮' 1 = 𝒮' := by simp [Stab.seg]

theorem Stab.read_cast {T : FredholmOp E F} {𝒮 𝒮' : Stab E F C K} (e : 𝒮 = 𝒮') (h : 𝒮.Good T) (h' : 𝒮'.Good T) (r : Or T) : Stab.read h r = Stab.read h' r := by subst e; rfl

theorem Stab.read_seg {T : FredholmOp E F} {𝒮 𝒮' : Stab E F C K} (h : ∀ t : I, (𝒮.seg 𝒮' t).Good T) (h₀ : 𝒮.Good T) (h₁ : 𝒮'.Good T) (r : Or T) : Stab.read h₁ r = Stab.read h₀ r := by
  have key := Stab.read_congr (T := T) (fun t : I => 𝒮.seg 𝒮' t) (continuous_const.add (continuous_subtype_val.smul continuous_const)) (continuous_const.add (continuous_subtype_val.smul continuous_const)) h r
  exact (Stab.read_cast (𝒮.seg_one 𝒮').symm h₁ (h 1) r).trans (key.trans (Stab.read_cast (𝒮.seg_zero 𝒮') (h 0) h₀ r))

/-! ## 3. Orientations along a family and their readings -/

/-- An operator which is stabilized by finitely many parameters and conditions is Fredholm. -/
theorem Stab.isFredholm_of_bijective {𝒮 : Stab E F C K} {T : E →L[ℝ] F} (h : Function.Bijective (𝒮.opL T)) : T.IsFredholm := by
  let e₀ : (E × C) ≃L[ℝ] F × K := ContinuousLinearEquiv.ofBijective (𝒮.opL T) (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)
  have he : ∀ v, e₀ v = (T v.1 + 𝒮.c v.2, 𝒮.π v.1) := fun _ => rfl
  let W : F × K →L[ℝ] E × C := (e₀.symm : F × K →L[ℝ] E × C)
  let w : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E C) ∘L W ∘L (ContinuousLinearMap.inl ℝ F K)
  let a : K →ₗ[ℝ] E := ((ContinuousLinearMap.fst ℝ E C) ∘L W ∘L (ContinuousLinearMap.inr ℝ F K) : K →L[ℝ] E)
  let b : F →ₗ[ℝ] C := ((ContinuousLinearMap.snd ℝ E C) ∘L W ∘L (ContinuousLinearMap.inl ℝ F K) : F →L[ℝ] C)
  have ha : (-a).HasFiniteRange := by rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]; infer_instance
  have hc : (-(𝒮.c : C →ₗ[ℝ] F)).HasFiniteRange := by rw [LinearMap.HasFiniteRange, Submodule.fg_iff_finiteDimensional]; infer_instance
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := w) ⟨?_, ?_⟩
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have e : (w : F →ₗ[ℝ] E) ∘ₗ (T : E →ₗ[ℝ] F) - LinearMap.id = (-a) ∘ₗ (𝒮.π : E →ₗ[ℝ] K) := LinearMap.ext fun x => by
      have h1 : W (T x, 0) + W (0, 𝒮.π x) = (x, 0) := by
        rw [← map_add]
        refine (congrArg W ?_).trans (e₀.symm_apply_apply (x, 0))
        rw [he, map_zero, Prod.mk_add_mk, zero_add]
      have h2 : (W (T x, 0)).1 + (W (0, 𝒮.π x)).1 = x := congrArg Prod.fst h1
      change (W (T x, 0)).1 - x = -(W (0, 𝒮.π x)).1
      exact sub_eq_iff_eq_add.2 (eq_neg_add_of_add_eq ((add_comm _ _).trans h2))
    exact e ▸ ha.comp_right _
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have e : (T : E →ₗ[ℝ] F) ∘ₗ (w : F →ₗ[ℝ] E) - LinearMap.id = (-(𝒮.c : C →ₗ[ℝ] F)) ∘ₗ b := LinearMap.ext fun y => by
      have h1 : e₀ (W (y, 0)) = (y, 0) := e₀.apply_symm_apply _
      rw [he] at h1
      have h2 : T (W (y, 0)).1 + 𝒮.c (W (y, 0)).2 = y := congrArg Prod.fst h1
      change T (W (y, 0)).1 - y = -𝒮.c (W (y, 0)).2
      exact sub_eq_iff_eq_add.2 (eq_neg_add_of_add_eq ((add_comm _ _).trans h2))
    exact e ▸ hc.comp_right _

/-- The operators stabilized by `𝒮` form a neighbourhood of each of them. -/
theorem Stab.exists_ball {𝒮 : Stab E F C K} {T₀ : FredholmOp E F} (h₀ : 𝒮.Good T₀) : ∃ ε > 0, ∀ T ∈ Metric.ball T₀.1 ε, T.IsFredholm ∧ Function.Bijective (𝒮.opL T) := by
  have hop : Continuous fun T : E →L[ℝ] F => 𝒮.opL T := by
    have e : (fun T : E →L[ℝ] F => 𝒮.opL T) = fun T => (ContinuousLinearMap.inl ℝ F K).comp (T.comp (ContinuousLinearMap.fst ℝ E C)) + 𝒮.opL 0 := funext fun T => ContinuousLinearMap.ext fun v => Prod.ext (by
      change T v.1 + 𝒮.c v.2 = T v.1 + (0 + 𝒮.c v.2); rw [zero_add]) (zero_add _).symm
    rw [e]
    exact (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const
  let e₀ : (E × C) ≃L[ℝ] F × K := ContinuousLinearEquiv.ofBijective (𝒮.op T₀).1 (LinearMap.ker_eq_bot.2 h₀.1) (LinearMap.range_eq_top.2 h₀.2)
  have he₀ : (e₀ : E × C →L[ℝ] F × K) = 𝒮.opL T₀.1 := ContinuousLinearMap.ext fun _ => rfl
  have n1 : ∀ᶠ T in 𝓝 T₀.1, 𝒮.opL T ∈ Set.range ((↑) : ((E × C) ≃L[ℝ] F × K) → (E × C →L[ℝ] F × K)) := hop.continuousAt.eventually (show _ ∈ 𝓝 (𝒮.opL T₀.1) from he₀ ▸ e₀.nhds)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 n1
  have hB : ∀ T ∈ Metric.ball T₀.1 ε, Function.Bijective (𝒮.opL T) := fun T hT => by
    obtain ⟨e, he⟩ := hb hT
    rw [← he]; exact e.bijective
  exact ⟨ε, hε, fun T hT => ⟨Stab.isFredholm_of_bijective (hB T hT), hB T hT⟩⟩

/-- Over a convex set of operators which are stabilized by `𝒮` the reading of an orientation of the determinant bundle is constant. -/
theorem Stab.read_convex {𝒮 : Stab E F C K} {D : Set (E →L[ℝ] F)} (hD : Convex ℝ D) (hF : ∀ T ∈ D, T.IsFredholm) (hG : ∀ T : D, 𝒮.Good (fredholmIncl hF T)) {w : ∀ T : D, Or (fredholmIncl hF T)} (hw : IsOrn (fredholmIncl hF) w) (T₀ T : D) :
    Stab.read (hG T) (w T) = Stab.read (hG T₀) (w T₀) := by
  let g : I → D := fun t => ⟨T₀.1 + (t : ℝ) • (T.1 - T₀.1), hD.add_smul_sub_mem T₀.2 T.2 t.2⟩
  have hg : Continuous g := (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have h1 := Stab.move_isOrn (𝒮 := 𝒮) (fun t => fredholmIncl hF (g t)) ((fredholmIncl hF).continuous.comp hg) (fun t => hG (g t)) (hw.comp hg)
  have h2 := (Stab.read_move (hG (g 0)) (hG (g 1)) (w (g 0))).symm.trans (congrArg _ h1)
  have g0 : g 0 = T₀ := Subtype.ext (_root_.SFT.Orientation.seg_zero _ _)
  have g1 : g 1 = T := Subtype.ext (_root_.SFT.Orientation.seg_one _ _)
  have key : ∀ x y : D, x = y → Stab.read (hG x) (w x) = Stab.read (hG y) (w y) := by rintro x _ rfl; rfl
  exact (key _ _ g1).symm.trans (h2.symm.trans (key _ _ g0))

/-- Near an operator stabilized by `𝒮`, the sign in a chart of the determinant bundle and the reading in `𝒮` determine each other. -/
theorem Stab.exists_pos_iff_read {𝒮 : Stab E F C K} {T₀ : FredholmOp E F} (h₀ : 𝒮.Good T₀) (r : Or T₀) (c : LocalDetChart E F) (hc : T₀ ∈ c.baseSet) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ T in 𝓝 T₀, ∃ h : 𝒮.Good T, ∀ r' : Or T, Pos c s T r' ↔ Stab.read h r' = Stab.read h₀ r := by
  obtain ⟨ε, hε, hb⟩ := Stab.exists_ball h₀
  have hm : T₀.1 ∈ Metric.ball T₀.1 ε := Metric.mem_ball_self hε
  have ho : IsOpen (Metric.ball T₀.1 ε) := Metric.isOpen_ball
  have hD := convex_ball T₀.1 ε
  generalize Metric.ball T₀.1 ε = D at hb hm ho hD
  have hF : ∀ T ∈ D, T.IsFredholm := fun T hT => (hb T hT).1
  obtain ⟨w, hw⟩ := exists_convex_or hF hD hm r
  have hw1 : IsOrn (fredholmIncl hF) w.1 := (isOrn_iff (fredholmIncl hF) w.1).1 w.2
  have hG : ∀ T : D, 𝒮.Good (fredholmIncl hF T) := fun T => (hb T.1 T.2).2
  have hread : ∀ (T : FredholmOp E F) (hT : T.1 ∈ D), Stab.read (hG ⟨T.1, hT⟩) (w.1 ⟨T.1, hT⟩) = Stab.read h₀ r := fun T hT =>
    (Stab.read_convex hD hF hG hw1 ⟨T₀.1, hm⟩ ⟨T.1, hT⟩).trans (congrArg (Stab.read h₀) hw)
  obtain ⟨s, hs, hp⟩ := hw1.exists_pos (fredholmIncl hF).continuous c (b₀ := ⟨T₀.1, hm⟩) hc
  refine ⟨s, hs, ?_⟩
  have n2 : ∀ᶠ T : FredholmOp E F in 𝓝 T₀, T.1 ∈ D := continuous_subtype_val.continuousAt.eventually (ho.mem_nhds hm)
  have n3 : ∀ᶠ T : E →L[ℝ] F in 𝓝 T₀.1, ∀ hT : T ∈ D, Pos c s (fredholmIncl hF ⟨T, hT⟩) (w.1 ⟨T, hT⟩) := by
    rw [nhds_subtype_eq_comap, eventually_comap] at hp
    filter_upwards [hp] with T hT hT' using hT ⟨T, hT'⟩ rfl
  have n4 : ∀ᶠ T : FredholmOp E F in 𝓝 T₀, ∀ hT : T.1 ∈ D, Pos c s (fredholmIncl hF ⟨T.1, hT⟩) (w.1 ⟨T.1, hT⟩) := continuous_subtype_val.continuousAt.eventually n3
  filter_upwards [n2, n4] with T hT hT'
  refine ⟨hG ⟨T.1, hT⟩, fun r' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (congrArg (Stab.read (hG ⟨T.1, hT⟩)) (pos_unique c (mul_self_pos.2 hs) h (hT' hT))).trans (hread T hT)
  · have e : r' = w.1 ⟨T.1, hT⟩ := (Stab.read_bijective (hG ⟨T.1, hT⟩)).1 (h.trans (hread T hT).symm)
    rw [e]; exact hT' hT

section Family

variable {B : Type*} [TopologicalSpace B]

/-- **The readings of an orientation along a family are locally constant.** -/
theorem IsOrn.eventually_read {T : B → FredholmOp E F} (hT : Continuous T) {o : ∀ p, Or (T p)} (ho : IsOrn T o) {q : B} {𝒮 : Stab E F C K} (h₀ : 𝒮.Good (T q)) : ∀ᶠ p in 𝓝 q, ∃ h : 𝒮.Good (T p), Stab.read h (o p) = Stab.read h₀ (o q) := by
  have hb := mem_baseSet_localDetChartAt (T q)
  obtain ⟨s, hs, h1⟩ := Stab.exists_pos_iff_read h₀ (o q) _ hb
  obtain ⟨s', hs', h2⟩ := ho.exists_pos hT _ hb
  obtain ⟨h3, h4⟩ := h1.self_of_nhds
  have h5 := (h4 (o q)).2 rfl
  have hss : 0 < s * s' := by
    obtain ⟨-, x, hx, e, a⟩ := h5
    have b := h2.self_of_nhds
    rw [e, pos_ray_iff _ _ hb hx] at b
    have := mul_pos a b
    have e2 : ∀ y : ℝ, s * y * (s' * y) = s * s' * (y * y) := fun y => by ring
    rw [e2] at this
    exact pos_of_mul_pos_left this (mul_self_nonneg _)
  filter_upwards [hT.continuousAt.eventually h1, h2] with p a b
  obtain ⟨h, a⟩ := a
  obtain ⟨r, hr⟩ := (Stab.read_bijective h).2 (Stab.read h₀ (o q))
  refine ⟨h, ?_⟩
  rw [← pos_unique _ hss ((a r).2 hr) b]
  exact hr

/-- **The converse**: a family of orientations whose readings are locally constant is an orientation along the family. The stabilization may depend on the point. -/
theorem isOrn_of_eventually_read {T : B → FredholmOp E F} (hT : Continuous T) {o : ∀ p, Or (T p)}
    (h : ∀ q, ∃ (n : ℕ) (𝒮 : Stab E F (Fin n → ℝ) (Ker (T q))) (h₀ : 𝒮.Good (T q)), ∀ᶠ p in 𝓝 q, ∃ h : 𝒮.Good (T p), Stab.read h (o p) = Stab.read h₀ (o q)) : IsOrn T o := fun q => by
  have : FiniteDimensional ℝ (Ker (T q)) := (T q).2.finite_ker
  obtain ⟨n, 𝒮, h₀, h1⟩ := h q
  obtain ⟨s, hs, h2⟩ := Stab.exists_pos_iff_read h₀ (o q) _ (mem_baseSet_localDetChartAt (T q))
  refine ⟨localDetChartAt (T q), s, hs, ?_⟩
  filter_upwards [h1, hT.continuousAt.eventually h2] with p a b
  obtain ⟨h, a⟩ := a
  obtain ⟨h', b⟩ := b
  exact (b (o p)).2 a

/-! ## 4. Stabilizations which converge strongly -/

/-- **A block matrix near the identity**: the entry `c` need not be small if `b` is small enough. -/
theorem bijective_block {a : F →L[ℝ] F} {b : K →L[ℝ] F} {c : F →L[ℝ] K} {d : K →L[ℝ] K} {s : ℝ} (hs : 0 < s) (h1 : ‖a‖ + s * ‖b‖ < 1) (h2 : s⁻¹ * ‖c‖ + ‖d‖ < 1) :
    Function.Bijective fun v : F × K => (v.1 + (a v.1 + b v.2), v.2 + (c v.1 + d v.2)) := by
  let X : F × K →L[ℝ] F × K := (a.coprod (s • b)).prod ((s⁻¹ • c).coprod d)
  have hX : ‖X‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (add_nonneg (norm_nonneg a) (mul_nonneg hs.le (norm_nonneg b)))) fun v => ?_) (max_lt h1 h2)
    have v1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have v2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    refine max_le ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
      change ‖a v.1 + s • b v.2‖ ≤ _
      calc _ ≤ ‖a v.1‖ + ‖s • b v.2‖ := norm_add_le _ _
        _ ≤ ‖a‖ * ‖v‖ + s * (‖b‖ * ‖v‖) := by
          rw [norm_smul, Real.norm_of_nonneg hs.le]
          exact add_le_add (a.le_opNorm_of_le v1) (mul_le_mul_of_nonneg_left (b.le_opNorm_of_le v2) hs.le)
        _ = _ := by ring
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
      change ‖s⁻¹ • c v.1 + d v.2‖ ≤ _
      calc _ ≤ ‖s⁻¹ • c v.1‖ + ‖d v.2‖ := norm_add_le _ _
        _ ≤ s⁻¹ * (‖c‖ * ‖v‖) + ‖d‖ * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le]
          exact add_le_add (mul_le_mul_of_nonneg_left (c.le_opNorm_of_le v1) (inv_pos.2 hs).le) (d.le_opNorm_of_le v2)
        _ = _ := by ring
  have hF : CompleteSpace K := FiniteDimensional.complete ℝ K
  have hu : IsUnit (1 + X) := by
    have := (Units.oneSub (-X) (by rwa [norm_neg])).isUnit
    rwa [Units.val_oneSub, sub_neg_eq_add] at this
  obtain ⟨u, hu⟩ := hu
  have hb : Function.Bijective (1 + X : F × K →L[ℝ] F × K) := by
    rw [← hu]; exact (ContinuousLinearEquiv.unitsEquiv ℝ (F × K) u).bijective
  let Λ : (F × K) ≃ₗ[ℝ] F × K := (LinearEquiv.refl ℝ F).prodCongr (LinearEquiv.smulOfNeZero ℝ K s hs.ne')
  have e : (fun v : F × K => (v.1 + (a v.1 + b v.2), v.2 + (c v.1 + d v.2))) = Λ ∘ (1 + X : F × K →L[ℝ] F × K) ∘ Λ.symm := by
    refine funext fun v => ?_
    obtain ⟨w, rfl⟩ := Λ.surjective v
    rw [Function.comp_apply, Function.comp_apply, Λ.symm_apply_apply]
    refine Prod.ext ?_ ?_
    · change w.1 + (a w.1 + b (s • w.2)) = w.1 + (a w.1 + s • b w.2)
      rw [map_smul]
    · change s • w.2 + (c w.1 + d (s • w.2)) = s • (w.2 + (s⁻¹ • c w.1 + d w.2))
      rw [smul_add, smul_add, smul_inv_smul₀ hs.ne', map_smul]
  rw [e]
  exact Λ.bijective.comp (hb.comp Λ.symm.bijective)

/-- **Strongly convergent stabilizations.** Let `T_p` be continuous in the norm at `q`, let `c_p x` and `π_p e` be continuous at `q` for all `x`, `e`, and let `‖π_p‖` be bounded near `q`. If `(c_q, π_q)` stabilizes `T_q`, then for `p` near `q` all the points of the segment from
`(c_q, π_q)` to `(c_p, π_p)` stabilize `T_p`. The maps `π_p` need not converge in the norm. -/
theorem Stab.eventually_seg_good {T : B → FredholmOp E F} {q : B} (hT : ContinuousAt T q) {𝒮 : B → Stab E F C K} (hc : ∀ x, ContinuousAt (fun p => (𝒮 p).c x) q) (hπ : ∀ e, ContinuousAt (fun p => (𝒮 p).π e) q)
    {M : ℝ} (hM : ∀ᶠ p in 𝓝 q, ‖(𝒮 p).π‖ ≤ M) (h₀ : (𝒮 q).Good (T q)) : ∀ᶠ p in 𝓝 q, ∀ t : I, ((𝒮 q).seg (𝒮 p) t).Good (T p) := by
  let e₀ : (E × C) ≃L[ℝ] F × K := ContinuousLinearEquiv.ofBijective ((𝒮 q).op (T q)).1 (LinearMap.ker_eq_bot.2 h₀.1) (LinearMap.range_eq_top.2 h₀.2)
  have he₀ : ∀ v, ((T q).1 v.1 + (𝒮 q).c v.2, (𝒮 q).π v.1) = e₀ v := fun _ => rfl
  -- the inverse of the stabilized operator at `q`, as a matrix
  let W : F × K →L[ℝ] E × C := (e₀.symm : F × K →L[ℝ] E × C)
  let G₁ : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E C) ∘L W ∘L (ContinuousLinearMap.inl ℝ F K)
  let G₂ : K →L[ℝ] E := (ContinuousLinearMap.fst ℝ E C) ∘L W ∘L (ContinuousLinearMap.inr ℝ F K)
  let g₁ : F →L[ℝ] C := (ContinuousLinearMap.snd ℝ E C) ∘L W ∘L (ContinuousLinearMap.inl ℝ F K)
  let g₂ : K →L[ℝ] C := (ContinuousLinearMap.snd ℝ E C) ∘L W ∘L (ContinuousLinearMap.inr ℝ F K)
  have hW : ∀ v : F × K, W v = (G₁ v.1 + G₂ v.2, g₁ v.1 + g₂ v.2) := fun v => by
    have a : W v = W (v.1, 0) + W (0, v.2) := by rw [← map_add]; exact congrArg W (Prod.ext (add_zero _).symm (zero_add _).symm)
    rw [a]; rfl
  let τ : B → (E →L[ℝ] F) := fun p => (T p).1 - (T q).1
  let γ : B → (C →L[ℝ] F) := fun p => (𝒮 p).c - (𝒮 q).c
  let ϖ : B → (E →L[ℝ] K) := fun p => (𝒮 p).π - (𝒮 q).π
  have lτ : Tendsto (fun p => ‖τ p‖) (𝓝 q) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (continuous_subtype_val.continuousAt.comp hT)
  have lγ : Tendsto (fun p => ‖γ p‖) (𝓝 q) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 (continuousAt_clm_apply.2 hc)
  have ld : Tendsto (fun p => ‖ϖ p ∘L G₂‖) (𝓝 q) (𝓝 0) := by
    have : ContinuousAt (fun p => (𝒮 p).π ∘L G₂) q := continuousAt_clm_apply.2 fun k => hπ (G₂ k)
    have h := tendsto_iff_norm_sub_tendsto_zero.1 this
    exact h
  -- the scale of the last coordinate
  set N : ℝ := (|M| + ‖(𝒮 q).π‖) * ‖G₁‖ with hN
  have hN0 : 0 ≤ N := by positivity
  set s : ℝ := 2 * N + 1 with hs
  have hs0 : 0 < s := by positivity
  have lu : Tendsto (fun p => (‖τ p‖ * ‖G₁‖ + ‖γ p‖ * ‖g₁‖) + s * (‖τ p‖ * ‖G₂‖ + ‖γ p‖ * ‖g₂‖)) (𝓝 q) (𝓝 0) := by
    have := ((lτ.mul_const ‖G₁‖).add (lγ.mul_const ‖g₁‖)).add (((lτ.mul_const ‖G₂‖).add (lγ.mul_const ‖g₂‖)).const_mul s)
    simpa only [zero_mul, add_zero, mul_zero] using this
  filter_upwards [hM, lu.eventually (gt_mem_nhds one_pos), ld.eventually (gt_mem_nhds (half_pos one_pos))] with p m1 m2 m3 t
  have ht0 : ‖(t : ℝ)‖ ≤ 1 := by rw [Real.norm_of_nonneg t.2.1]; exact t.2.2
  have ht : ∀ x : ℝ, 0 ≤ x → ‖(t : ℝ)‖ * x ≤ x := fun x hx => mul_le_of_le_one_left hx ht0
  have b1 : ‖τ p ∘L G₁ + (t : ℝ) • (γ p ∘L g₁)‖ ≤ ‖τ p‖ * ‖G₁‖ + ‖γ p‖ * ‖g₁‖ := (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (by
    rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans (ContinuousLinearMap.opNorm_comp_le _ _)))
  have b2 : ‖τ p ∘L G₂ + (t : ℝ) • (γ p ∘L g₂)‖ ≤ ‖τ p‖ * ‖G₂‖ + ‖γ p‖ * ‖g₂‖ := (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (by
    rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans (ContinuousLinearMap.opNorm_comp_le _ _)))
  have b3 : ‖(t : ℝ) • (ϖ p ∘L G₁)‖ ≤ N := by
    rw [norm_smul]
    refine (ht _ (norm_nonneg _)).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    exact (norm_sub_le _ _).trans (add_le_add (m1.trans (le_abs_self M)) le_rfl)
  have b4 : ‖(t : ℝ) • (ϖ p ∘L G₂)‖ < 1 / 2 := by rw [norm_smul]; exact (ht _ (norm_nonneg _)).trans_lt m3
  have b5 : s⁻¹ * N ≤ 1 / 2 := by rw [inv_mul_le_iff₀ hs0, hs]; linarith
  have key := bijective_block (K := K) (a := τ p ∘L G₁ + (t : ℝ) • (γ p ∘L g₁)) (b := τ p ∘L G₂ + (t : ℝ) • (γ p ∘L g₂)) (c := (t : ℝ) • (ϖ p ∘L G₁)) (d := (t : ℝ) • (ϖ p ∘L G₂)) hs0
    ((add_le_add b1 (mul_le_mul_of_nonneg_left b2 hs0.le)).trans_lt m2)
    (by have := mul_le_mul_of_nonneg_left b3 (inv_pos.2 hs0).le; linarith)
  have e1 : (fun v : F × K => (v.1 + ((τ p ∘L G₁ + (t : ℝ) • (γ p ∘L g₁)) v.1 + (τ p ∘L G₂ + (t : ℝ) • (γ p ∘L g₂)) v.2), v.2 + (((t : ℝ) • (ϖ p ∘L G₁)) v.1 + ((t : ℝ) • (ϖ p ∘L G₂)) v.2))) =
      (((𝒮 q).seg (𝒮 p) t).op (T p)).1 ∘ e₀.symm := by
    refine funext fun v => ?_
    have a := (he₀ (W v)).trans (e₀.apply_symm_apply v)
    have a1 : (T q).1 (W v).1 + (𝒮 q).c (W v).2 = v.1 := congrArg Prod.fst a
    have a2 : (𝒮 q).π (W v).1 = v.2 := congrArg Prod.snd a
    have w1 : (W v).1 = G₁ v.1 + G₂ v.2 := congrArg Prod.fst (hW v)
    have w2 : (W v).2 = g₁ v.1 + g₂ v.2 := congrArg Prod.snd (hW v)
    refine Prod.ext ?_ ?_
    · change v.1 + ((τ p (G₁ v.1) + (t : ℝ) • γ p (g₁ v.1)) + (τ p (G₂ v.2) + (t : ℝ) • γ p (g₂ v.2))) = (T p).1 (W v).1 + ((𝒮 q).c (W v).2 + (t : ℝ) • γ p (W v).2)
      have c1 : (T p).1 (W v).1 = (T q).1 (W v).1 + τ p (W v).1 := (add_sub_cancel _ _).symm
      have c2 : (T q).1 (W v).1 + τ p (W v).1 + ((𝒮 q).c (W v).2 + (t : ℝ) • γ p (W v).2) = ((T q).1 (W v).1 + (𝒮 q).c (W v).2) + (τ p (W v).1 + (t : ℝ) • γ p (W v).2) := add_add_add_comm _ _ _ _
      rw [c1, c2, a1, w1, w2, map_add, map_add, smul_add, add_add_add_comm]
    · change v.2 + ((t : ℝ) • ϖ p (G₁ v.1) + (t : ℝ) • ϖ p (G₂ v.2)) = (𝒮 q).π (W v).1 + (t : ℝ) • ϖ p (W v).1
      rw [a2, w1, map_add, smul_add]
  rw [e1] at key
  have e2 : (((𝒮 q).seg (𝒮 p) t).op (T p)).1 = ((((𝒮 q).seg (𝒮 p) t).op (T p)).1 ∘ e₀.symm) ∘ e₀ := funext fun v => by
    rw [Function.comp_apply, Function.comp_apply, e₀.symm_apply_apply]
  change Function.Bijective ⇑(((𝒮 q).seg (𝒮 p) t).op (T p)).1
  rw [e2]
  exact key.comp e₀.bijective

/-! ## 5. Conjugation by strongly continuous families -/

/-- **The reading of the conjugated orientation is locally constant.** `T` is continuous in the norm, `A_p e` and `Γ_p⁻¹ f` are continuous in `p` for all `e`, `f`, and `‖A_p‖` is locally bounded. If `(c, π)` stabilizes `S_q = Γ_q T_q A_q⁻¹`, it stabilizes `S_p` for all `p` near `q`,
and the orientation `(A_p, Γ_p)_* o_p`, read in `(c, π)`, does not depend on `p` near `q`. Nothing is supposed about the continuity of `S`. -/
theorem IsOrn.eventually_read_strong {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : ∀ e, Continuous fun p => A p e) (hAb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖(A p : E →L[ℝ] G)‖ ≤ M)
    (hΓ : ∀ f, Continuous fun p => (Γ p).symm f) (h : ∀ p v, (S p).1 (A p v) = Γ p ((T p).1 v)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) {q : B} {𝒮 : Stab G H C K} (h₀ : 𝒮.Good (S q)) :
    ∀ᶠ p in 𝓝 q, ∃ h' : 𝒮.Good (S p), Stab.read h' (conjOr (A p) (Γ p) (h p) (o p)) = Stab.read h₀ (conjOr (A q) (Γ q) (h q) (o q)) := by
  let 𝒬 : B → Stab E F C K := fun p => 𝒮.pull (A p) (Γ p)
  have g₀ : (𝒬 q).Good (T q) := (Stab.pull_good_iff (h q)).2 h₀
  obtain ⟨M, hM⟩ := hAb q
  have n1 : ∀ᶠ p in 𝓝 q, ∀ t : I, ((𝒬 q).seg (𝒬 p) t).Good (T p) := by
    refine Stab.eventually_seg_good (𝒮 := 𝒬) (M := ‖𝒮.π‖ * M) hT.continuousAt (fun x => (hΓ (𝒮.c x)).continuousAt) (fun e => (𝒮.π.continuous.comp (hA e)).continuousAt) ?_ g₀
    filter_upwards [hM] with p hp using (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  filter_upwards [n1, ho.eventually_read hT g₀] with p a b
  obtain ⟨b1, b2⟩ := b
  have a1 : (𝒬 p).Good (T p) := by
    have := a 1
    rwa [show ((1 : I) : ℝ) = 1 from rfl, Stab.seg_one] at this
  have h' : 𝒮.Good (S p) := (Stab.pull_good_iff (h p)).1 a1
  refine ⟨h', ?_⟩
  rw [Stab.read_pull (h p) a1 h', Stab.read_pull (h q) g₀ h₀, Stab.read_seg a b1 a1, b2]

/-- **Conjugation by families which are continuous only strongly** takes orientations along `T` to orientations along `S`, if `T` and `S = Γ T A⁻¹` are continuous in the norm. `A_p e` and `Γ_p⁻¹ f` are continuous in `p` for all `e`, `f`, and `‖A_p‖` is locally bounded. -/
theorem IsOrn.conj_strong {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} (hS : Continuous S) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : ∀ e, Continuous fun p => A p e) (hAb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖(A p : E →L[ℝ] G)‖ ≤ M)
    (hΓ : ∀ f, Continuous fun p => (Γ p).symm f) (h : ∀ p v, (S p).1 (A p v) = Γ p ((T p).1 v)) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => conjOr (A p) (Γ p) (h p) (o p) := by
  refine isOrn_of_eventually_read hS fun q => ?_
  have : FiniteDimensional ℝ (Ker (S q)) := (S q).2.finite_ker
  obtain ⟨n, 𝒮, h₀⟩ := Stab.exists_good (S q)
  exact ⟨n, 𝒮, h₀, ho.eventually_read_strong hT hA hAb hΓ h h₀⟩

/-! ## 6. Conjugation up to compact operators -/

/-- A locally bounded, strongly continuous family, composed with a family of compact operators which is continuous in the norm, is continuous in the norm. -/
theorem continuous_strong_comp_compact {L : B → F →L[ℝ] G} (hL : ∀ f, Continuous fun p => L p f) (hLb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖L p‖ ≤ M) {κ : B → E →L[ℝ] F} (hκ : Continuous κ) (hκc : ∀ p, IsCompactOperator (κ p)) : Continuous fun p => L p ∘L κ p := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  obtain ⟨M, hM⟩ := hLb q
  have h1 : Tendsto (fun p => ‖(L p - L q).comp (κ q)‖) (𝓝 q) (𝓝 0) := (StronglyContAt.of_dense hM dense_univ fun f _ => (hL f).continuousAt).tendsto_comp_compact (hκc q)
  have h2 : Tendsto (fun p => ‖κ p - κ q‖) (𝓝 q) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hκ.continuousAt
  have h3 : Tendsto (fun p => M * ‖κ p - κ q‖ + ‖(L p - L q).comp (κ q)‖) (𝓝 q) (𝓝 0) := by simpa only [mul_zero, add_zero] using (h2.const_mul M).add h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [hM] with p hp
  have e : L p ∘L κ p - L q ∘L κ q = L p ∘L (κ p - κ q) + (L p - L q).comp (κ q) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) le_rfl)

/-- **Gluing along a family with strongly continuous identifications.** `T`, `S` are continuous in the norm, `S_p A_p - Γ_p T_p` is compact for every `p` and continuous in the norm; `A_p e` and `Γ_p⁻¹ f` are continuous in `p` for all `e`, `f`; `‖A_p‖` and `‖Γ_p⁻¹‖` are locally bounded.
Then the gluing map takes orientations along `T` to orientations along `S`. -/
theorem IsOrn.glue_strong {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} (hS : Continuous S) {A : B → E ≃L[ℝ] G} {Γ : B → F ≃L[ℝ] H} (hA : ∀ e, Continuous fun p => A p e) (hAb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖(A p : E →L[ℝ] G)‖ ≤ M)
    (hΓ : ∀ f, Continuous fun p => (Γ p).symm f) (hΓb : ∀ q, ∃ M, ∀ᶠ p in 𝓝 q, ‖((Γ p).symm : H →L[ℝ] F)‖ ≤ M) (hκ : Continuous fun p => (S p).1 ∘L (A p : E →L[ℝ] G) - (Γ p : F →L[ℝ] H) ∘L (T p).1) (h : ∀ p, Near (A p) (Γ p) (T p) (S p))
    {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn S fun p => Orientation.glue (h p) (o p) := by
  have hκc : ∀ p, IsCompactOperator ((S p).1 ∘L (A p : E →L[ℝ] G) - (Γ p : F →L[ℝ] H) ∘L (T p).1) := fun p => by
    have h1 : IsCompactOperator (((S p).1 - (conjOp (A p) (Γ p) (T p)).1) ∘L (A p : E →L[ℝ] G)) := IsCompactOperator.comp_clm (h p) (A p : E →L[ℝ] G)
    have e : ((S p).1 - (conjOp (A p) (Γ p) (T p)).1) ∘L (A p : E →L[ℝ] G) = (S p).1 ∘L (A p : E →L[ℝ] G) - (Γ p : F →L[ℝ] H) ∘L (T p).1 := ContinuousLinearMap.ext fun v => by
      change (S p).1 (A p v) - (conjOp (A p) (Γ p) (T p)).1 (A p v) = (S p).1 (A p v) - Γ p ((T p).1 v)
      rw [conjOp_spec]
    rwa [e] at h1
  let k : B → (E →L[ℝ] F) := fun p => ((Γ p).symm : H →L[ℝ] F) ∘L ((S p).1 ∘L (A p : E →L[ℝ] G) - (Γ p : F →L[ℝ] H) ∘L (T p).1)
  have hk : Continuous k := continuous_strong_comp_compact hΓ hΓb hκ hκc
  have hkc : ∀ p, IsCompactOperator (k p) := fun p => (hκc p).clm_comp ((Γ p).symm : H →L[ℝ] F)
  -- the operator which is conjugated to `S_p` exactly
  let T' : B → FredholmOp E F := fun p => ⟨(T p).1 + k p, isFredholm_add_isCompactOperator (T p).2 (hkc p)⟩
  have hT' : Continuous T' := ((continuous_subtype_val.comp hT).add hk).subtype_mk _
  have hc : ∀ p, Cpt (T p) (T' p) := fun p => by
    change IsCompactOperator ((T p).1 + k p - (T p).1)
    rw [add_sub_cancel_left]; exact hkc p
  have e' : ∀ p v, (S p).1 (A p v) = Γ p ((T' p).1 v) := fun p v => by
    change _ = Γ p ((T p).1 v + (Γ p).symm ((S p).1 (A p v) - Γ p ((T p).1 v)))
    rw [map_add, (Γ p).apply_symm_apply, add_sub_cancel]
  have key := (IsOrn.tr hT hT' hc ho).conj_strong hT' hS hA hAb hΓ e'
  have e2 : (fun p => Orientation.glue (h p) (o p)) = fun p => conjOr (A p) (Γ p) (e' p) (Orientation.tr (hc p) (o p)) := funext fun p => tr_conj (A p) (Γ p) (conjOp_spec (A p) (Γ p) (T p)) (e' p) (hc p) (h p) (o p)
  rw [e2]; exact key

end Family

end SFT.Orientation
