import SFT.Orientation.Stab
import SFT.Orientation.GlueExample
import GWMemoir.General.OrientationContinuity

/-!
# The transport through stabilized operators and continuous families

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6: an orientation of the determinants along a family is locally constant when the determinants are read through the kernels of stabilized operators.

* `IsOrn.unit_path`: along a path of isomorphisms, continuous in the norm, an orientation which begins with `1 ⊗ 1*` ends with `1 ⊗ 1*`.
* **`Stab.move_isOrn`**: along a path of stabilized operators, continuous in the norm, the transport `Stab.move` is the one given by any orientation of the determinant bundle. Nothing is supposed about differences of the operators.

So `Stab.move` extends the transport of the determinant bundle over the Fredholm operators to families for which only the stabilized operators are under control.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm Bundle
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- **An orientation along a family over a simply connected space**, with a given value. -/
theorem exists_isOrn {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] (f : C(B, FredholmOp E F)) (b₀ : B) (r : Or (f b₀)) : ∃ o : ∀ b, Or (f b), IsOrn f o ∧ o b₀ = r := by
  obtain ⟨o, ho⟩ := exists_lineOrientation_apply_eq (L := (f : B → FredholmOp E F) *ᵖ (DetFiber (E := E) (F := F))) b₀ r
  exact ⟨o.1, (isOrn_iff f o.1).1 o.2, ho⟩

instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

instance : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

theorem conj_path_aux' {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (w : LineOrientation (DetOn C hC)) (S : I → FredholmOp E F) (hS : Continuous S) (hSC : ∀ t, (S t).1 ∈ C) (Γ : I → F ≃L[ℝ] F) (hΓ : Continuous fun t => (Γ t : F →L[ℝ] F))
    (h : ∀ t v, (S t).1 (ContinuousLinearEquiv.refl ℝ E v) = Γ t ((S 0).1 v)) (hΓ0 : ∀ v, Γ 0 v = v) : w.1 ⟨(S 1).1, hSC 1⟩ = conjOr (ContinuousLinearEquiv.refl ℝ E) (Γ 1) (h 1) (w.1 ⟨(S 0).1, hSC 0⟩) :=
  GWMemoir.General.orientation_conj_path w (T := (S 0).1) (fun t => (S t).1) (continuous_subtype_val.comp hS) hSC (fun _ => ContinuousLinearEquiv.refl ℝ E) Γ continuous_const hΓ h (hSC 0) (fun _ => rfl) hΓ0

/-- `1 ⊗ 1*` along a path, for an orientation over a set of operators. -/
theorem unit_along {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (w : LineOrientation (DetOn C hC)) (S : I → FredholmOp E F) (hS : Continuous S) (hSC : ∀ t, (S t).1 ∈ C) (h : ∀ t, IsIso (S t)) :
    (w.1 ⟨(S 1).1, hSC 1⟩ = unitOr (h 1)) ↔ (w.1 ⟨(S 0).1, hSC 0⟩ = unitOr (h 0)) := by
  let e : ∀ t, E ≃L[ℝ] F := fun t => ContinuousLinearEquiv.ofBijective (S t).1 (LinearMap.ker_eq_bot.2 (h t).1) (LinearMap.range_eq_top.2 (h t).2)
  have he : ∀ t v, e t v = (S t).1 v := fun _ _ => rfl
  let Γ : I → F ≃L[ℝ] F := fun t => (e 0).symm.trans (e t)
  have hΓ : Continuous fun t => (Γ t : F →L[ℝ] F) := by
    have : (fun t => (Γ t : F →L[ℝ] F)) = fun t => (S t).1.comp ((e 0).symm : F →L[ℝ] E) := rfl
    rw [this]; exact (continuous_subtype_val.comp hS).clm_comp continuous_const
  have hs : ∀ t v, (S t).1 (ContinuousLinearEquiv.refl ℝ E v) = Γ t ((S 0).1 v) := fun t v => by
    change (S t).1 v = e t ((e 0).symm ((S 0).1 v)); rw [← he 0, (e 0).symm_apply_apply]; rfl
  have key := conj_path_aux' w S hS hSC Γ hΓ hs fun v => (e 0).apply_symm_apply v
  have k2 := conjOr_unitOr (h 0) (h 1) (hs 1)
  exact ⟨fun k => conjOr_injective _ _ (hs 1) (key.symm.trans (k.trans k2.symm)), fun k => key.trans ((congrArg _ k).trans k2)⟩

theorem unit_congr {S : I → FredholmOp E F} (h : ∀ t, IsIso (S t)) {o : ∀ t, Or (S t)} {a b a' b' : I} (ha : a = a') (hb : b = b') (k : o b = unitOr (h b) ↔ o a = unitOr (h a)) : o b' = unitOr (h b') ↔ o a' = unitOr (h a') := by
  subst ha hb; exact k

/-- An orientation over a set of operators, restricted to a family; compared with an orientation along the family. -/
theorem incl_eq {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} {o' : ∀ b : C, Or (fredholmIncl hC b)} (ho' : IsOrn (fredholmIncl hC) o') {B : Type*} [TopologicalSpace B] [PreconnectedSpace B] {f : B → FredholmOp E F} (hf : Continuous f)
    (hfC : ∀ b, (f b).1 ∈ C) {o : ∀ b, Or (f b)} (ho : IsOrn f o) (b₀ : B) (h : o' ⟨(f b₀).1, hfC b₀⟩ = o b₀) (b : B) : o' ⟨(f b).1, hfC b⟩ = o b := by
  have hg : Continuous fun b => (⟨(f b).1, hfC b⟩ : C) := (continuous_subtype_val.comp hf).subtype_mk _
  have h0 := IsOrn.comp (f := fredholmIncl hC) (o := o') ho' hg
  have h1 : IsOrn f (fun b => o' ⟨(f b).1, hfC b⟩) := h0
  have h2 := IsOrn.eq_of_eq (f := f) (o := fun b => o' ⟨(f b).1, hfC b⟩) (o' := o) hf h1 ho b₀
  have h3 : (fun b => o' ⟨(f b).1, hfC b⟩) b₀ = o b₀ := h
  exact h2 h3 b

theorem unit_on {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm} (w : LineOrientation (DetOn C hC)) (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, IsIso (S t)) {o : ∀ t, Or (S t)} (ho : IsOrn S o) {V : Set I} (hVc : IsPathConnected V)
    (hVU : ∀ t ∈ V, (S t).1 ∈ C) {t₀ t : I} (h₀ : t₀ ∈ V) (ht : t ∈ V) (hw : w.1 ⟨(S t₀).1, hVU t₀ h₀⟩ = o t₀) : o t = unitOr (h t) ↔ o t₀ = unitOr (h t₀) := by
  have hw1 : IsOrn (fredholmIncl hC) w.1 := (isOrn_iff (fredholmIncl hC) w.1).1 w.2
  have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1 hVc
  have e1 : ∀ v : V, w.1 ⟨(S v).1, hVU v v.2⟩ = o v := incl_eq hw1 (f := fun v : V => S v) (hS.comp continuous_subtype_val) (fun v => hVU v v.2) (ho.comp continuous_subtype_val) ⟨t₀, h₀⟩ hw
  have γ : Path (⟨t₀, h₀⟩ : V) ⟨t, ht⟩ := PathConnectedSpace.somePath _ _
  have key := unit_along w (fun s => S (γ s)) (hS.comp (continuous_subtype_val.comp γ.continuous)) (fun s => hVU (γ s) (γ s).2) fun s => h (γ s)
  have k1 : o (γ 1) = unitOr (h (γ 1)) ↔ o (γ 0) = unitOr (h (γ 0)) := ⟨fun k => (e1 (γ 0)).symm.trans (key.1 ((e1 (γ 1)).trans k)), fun k => (e1 (γ 1)).symm.trans (key.2 ((e1 (γ 0)).trans k))⟩
  exact unit_congr h (congrArg Subtype.val γ.source) (congrArg Subtype.val γ.target) k1

/-- Near an isomorphism there is a convex open set of isomorphisms. -/
theorem exists_convex_iso {S₀ : FredholmOp E F} (h : IsIso S₀) : ∃ C : Set (E →L[ℝ] F), S₀.1 ∈ C ∧ IsOpen C ∧ Convex ℝ C ∧ ∀ T ∈ C, T.IsFredholm := by
  let e₀ : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective S₀.1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)
  have he₀ : (e₀ : E →L[ℝ] F) = S₀.1 := ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (e₀.nhds)
  rw [he₀] at hb
  refine ⟨Metric.ball S₀.1 ε, Metric.mem_ball_self hε, Metric.isOpen_ball, convex_ball _ _, fun T hT => ?_⟩
  obtain ⟨e, he⟩ := hb hT
  have hi : Function.Bijective T := by rw [← he]; exact e.bijective
  exact isFredholm_of_surjective_of_finite_ker hi.2 (by rw [LinearMap.ker_eq_bot.2 hi.1]; infer_instance)

/-- An orientation over a convex set of Fredholm operators with a given value. -/
theorem exists_convex_or {C : Set (E →L[ℝ] F)} (hC : ∀ T ∈ C, T.IsFredholm) (hc : Convex ℝ C) {S₀ : FredholmOp E F} (h₀ : S₀.1 ∈ C) (r : Or S₀) : ∃ w : LineOrientation (DetOn C hC), w.1 ⟨S₀.1, h₀⟩ = r := by
  have : ContractibleSpace C := hc.contractibleSpace ⟨_, h₀⟩
  have : LocallyPathConnectedSpace C := hc.locallyPathConnectedSpace
  exact exists_lineOrientation_apply_eq (L := DetOn _ hC) ⟨S₀.1, h₀⟩ r

/-- Near a path of isomorphisms: the property to be `1 ⊗ 1*` is locally constant. -/
theorem unit_local (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, IsIso (S t)) {o : ∀ t, Or (S t)} (ho : IsOrn S o) (t₀ : I) : ∀ᶠ t in 𝓝 t₀, (o t = unitOr (h t) ↔ o t₀ = unitOr (h t₀)) := by
  obtain ⟨C, h0C, hCo, hCc, hC⟩ := exists_convex_iso (h t₀)
  have hU : S ⁻¹' (Subtype.val ⁻¹' C) ∈ 𝓝 t₀ := (continuous_subtype_val.comp hS).continuousAt.preimage_mem_nhds (hCo.mem_nhds h0C)
  obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (path_connected_basis t₀).mem_iff.1 hU
  filter_upwards [hV] with t ht
  exact (exists_convex_or hC hCc h0C (o t₀)).elim fun w hw => unit_on w S hS h ho hVc (fun t ht => hVU ht) (mem_of_mem_nhds hV) ht hw

/-- **The orientation `1 ⊗ 1*` along a path of isomorphisms**, continuous in the norm. -/
theorem IsOrn.unit_path (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, IsIso (S t)) {o : ∀ t, Or (S t)} (ho : IsOrn S o) (h0 : o 0 = unitOr (h 0)) : o 1 = unitOr (h 1) := by
  have hc : IsClopen {t : I | o t = unitOr (h t)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩, isOpen_iff_mem_nhds.2 fun t₀ h1 => ?_⟩
    · filter_upwards [unit_local S hS h ho t₀] with t ht using fun h2 => h1 (ht.1 h2)
    · filter_upwards [unit_local S hS h ho t₀] with t ht using ht.2 h1
  have := hc.eq_univ ⟨0, h0⟩
  exact (this ▸ Set.mem_univ (1 : I) : (1 : I) ∈ {t : I | o t = unitOr (h t)})

variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- An orientation of an operator as one of an equal operator. -/
def castOr {T T' : FredholmOp E F} (h : T = T') (r : Or T) : Or T' := h ▸ r

theorem castOr_castOr {T T' : FredholmOp E F} (h : T = T') (h' : T' = T) (r : Or T') : castOr h (castOr h' r) = r := by subst h; rfl

theorem IsOrn.cast {B : Type*} [TopologicalSpace B] {f f' : B → FredholmOp E F} (h : ∀ b, f b = f' b) {o : ∀ b, Or (f b)} (ho : IsOrn f o) : IsOrn f' fun b => castOr (h b) (o b) := by
  obtain rfl : f = f' := funext h
  exact ho

theorem tr_castOr {T T' S S' : FredholmOp E F} (h : T = T') (h' : S = S') (k : Cpt T S) (k' : Cpt T' S') (r : Or T) : tr k' (castOr h r) = castOr h' (tr k r) := by subst h h'; rfl

/-- **The transport through stabilized operators is the one of the determinant bundle**, along every path of stabilized operators which is continuous in the norm. -/
theorem Stab.move_isOrn {𝒮 : Stab E F C K} (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, 𝒮.Good (S t)) {o : ∀ t, Or (S t)} (ho : IsOrn S o) : Stab.move (h 0) (h 1) (o 0) = o 1 := by
  set q := Stab.read (h 0) (o 0) with hq
  -- the square of the operators between `S t ⊕ 0` and the stabilized one
  let f : I × I → FredholmOp (E × C) (F × K) := fun p => ⟨(prodOp (S p.1) (zeroCK C K)).1 + (p.2 : ℝ) • (𝒮.opL (S p.1).1 - (prodOp (S p.1) (zeroCK C K)).1),
    isFredholm_add_isCompactOperator (prodOp (S p.1) (zeroCK C K)).2 ((𝒮.isCompact_opL_sub (S p.1)).smul (p.2 : ℝ))⟩
  have c1 : Continuous fun t => prodOp (S t) (zeroCK C K) := continuous_prodOp.comp (hS.prodMk continuous_const)
  have c2 : Continuous fun t => 𝒮.op (S t) := Stab.continuous_op.comp hS
  have hf : Continuous f := Continuous.subtype_mk (((continuous_subtype_val.comp c1).comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).smul
    (((continuous_subtype_val.comp c2).comp continuous_fst).sub ((continuous_subtype_val.comp c1).comp continuous_fst)))) _
  have f0 : ∀ t, f (t, 0) = prodOp (S t) (zeroCK C K) := fun t => Subtype.ext (by
    change (prodOp (S t) (zeroCK C K)).1 + (0 : ℝ) • _ = _; rw [zero_smul, add_zero])
  have f1 : ∀ t, f (t, 1) = 𝒮.op (S t) := fun t => Subtype.ext (by
    change (prodOp (S t) (zeroCK C K)).1 + (1 : ℝ) • (𝒮.opL (S t).1 - (prodOp (S t) (zeroCK C K)).1) = _; rw [one_smul, add_sub_cancel]; rfl)
  obtain ⟨w, hw, hw0⟩ := exists_isOrn ⟨f, hf⟩ ((0, 0) : I × I) (castOr (f0 0).symm (sumRay (o 0) q))
  -- the side `S t ⊕ 0`
  have a1 : IsOrn (fun t => prodOp (S t) (zeroCK C K)) fun t => castOr (f0 t) (w (t, 0)) := IsOrn.cast f0 (hw.comp (g := fun t : I => (t, (0 : I))) (continuous_id.prodMk continuous_const))
  have a2 : IsOrn (fun t => prodOp (S t) (zeroCK C K)) fun t => sumRay (o t) q := IsOrn.sum hS continuous_const ho (isOrn_const q)
  have a3 : ∀ t, castOr (f0 t) (w (t, 0)) = sumRay (o t) q := IsOrn.eq_of_eq c1 a1 a2 0 (by rw [hw0]; exact castOr_castOr _ _ _)
  -- the side of the stabilized operators
  have b1 : IsOrn (fun t => 𝒮.op (S t)) fun t => castOr (f1 t) (w (t, 1)) := IsOrn.cast f1 (hw.comp (g := fun t : I => (t, (1 : I))) (continuous_id.prodMk continuous_const))
  have hc : ∀ t s, Cpt (f (t, 0)) (f (t, s)) := fun t s => by
    have e : (f (t, s)).1 - (f (t, 0)).1 = (s : ℝ) • (𝒮.opL (S t).1 - (prodOp (S t) (zeroCK C K)).1) := by
      rw [f0]; exact add_sub_cancel_left _ _
    change IsCompactOperator ((f (t, s)).1 - (f (t, 0)).1)
    rw [e]; exact (𝒮.isCompact_opL_sub (S t)).smul (s : ℝ)
  have b2 : ∀ t, tr (𝒮.cpt_op (S t)) (sumRay (o t) q) = castOr (f1 t) (w (t, 1)) := fun t => by
    have k := tr_eq_of_isOrn (f := fun s : I => f (t, s)) (hf.comp (continuous_const.prodMk continuous_id)) (hw.comp (g := fun s : I => (t, s)) (continuous_const.prodMk continuous_id)) 0 1 (hc t)
    rw [← a3, tr_castOr (f0 t) (f1 t) (hc t 1), k]
  have b3 : castOr (f1 0) (w (0, 1)) = unitOr (h 0) := (b2 0).symm.trans (Stab.read_spec (h 0) (o 0))
  have b4 := IsOrn.unit_path (fun t => 𝒮.op (S t)) c2 h b1 b3
  exact (Stab.read_bijective (h 1)).1 ((Stab.read_move (h 0) (h 1) (o 0)).trans (Stab.read_eq_of (h 1) ((b2 1).trans b4)).symm)

end SFT.Orientation
