import SFT.Orientation.Homotopy

/-!
# The transport of orientations through stabilized operators

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6: in a family of linearizations which is continuous only strongly, the determinants are compared through the kernels of operators which are made surjective by finitely
many parameters.

`c : C → F` and `π : E → K` are linear maps, `C` and `K` of finite dimension. `T` is stabilized by `(c, π)` if `T^♯ : E × C → F × K`, `(e, x) ↦ (T e + c x, π e)`, is an isomorphism; then `π` identifies the kernel of `T + c` with `K`.

* `UnitTr S S'`: `S`, `S'` are isomorphisms, `S' - S` is compact, and the transport along compact perturbations takes `1 ⊗ 1*` to `1 ⊗ 1*`; `UnitTr.of_path`, `UnitTr.trans`, `UnitTr.conj`, `UnitTr.sum`.
* `Stab.op`: the operator `T^♯`; `Stab.Good T`: it is an isomorphism.
* **`Stab.read`**: `Or T → Or (0 : C → K)`, `r ↦ q` with `r ⊕ q ↦ 1 ⊗ 1*` under the transport from `T ⊕ 0` to `T^♯`. For all `T` which are stabilized by `(c, π)` the values are in the same set of two elements.
* **`Stab.move`**: `Or T → Or S`, for two operators stabilized by `(c, π)`. Nothing is supposed about `S - T`.
* **`Stab.move_eq_tr`**: if `S - T` is compact and `UnitTr T^♯ S^♯`, this is the transport along compact perturbations; `Stab.move_eq_tr_of_path`: for a path of stabilized operators.
* `Stab.exists_good`: every Fredholm operator is stabilized by some `(c, π)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E' F' G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace G] [CompleteSpace H]

/-! ## 1. Isomorphisms whose orientations `1 ⊗ 1*` are transported to each other -/

/-- The transport along compact perturbations takes `1 ⊗ 1*` to `1 ⊗ 1*`. -/
def UnitTr (S S' : FredholmOp E F) : Prop := ∃ (h : IsIso S) (h' : IsIso S') (k : Cpt S S'), tr k (unitOr h) = unitOr h'

theorem UnitTr.refl {S : FredholmOp E F} (h : IsIso S) : UnitTr S S := ⟨h, h, Cpt.refl S, tr_self _ _⟩

theorem UnitTr.trans {S S' S'' : FredholmOp E F} (a : UnitTr S S') (b : UnitTr S' S'') : UnitTr S S'' := by
  obtain ⟨h, h', k, e⟩ := a
  obtain ⟨h1, h1', k1, e1⟩ := b
  exact ⟨h, h1', k.trans k1, by rw [← tr_trans k k1, e, e1]⟩

theorem UnitTr.symm {S S' : FredholmOp E F} (a : UnitTr S S') : UnitTr S' S := by
  obtain ⟨h, h', k, e⟩ := a
  exact ⟨h', h, k.symm, by rw [← e, tr_trans k k.symm (Cpt.refl S), tr_self]⟩

theorem UnitTr.of_path (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, IsIso (S t)) (hc : ∀ t, Cpt (S 0) (S t)) : UnitTr (S 0) (S 1) := ⟨h 0, h 1, hc 1, tr_unitOr S hS h hc⟩

theorem IsIso.conj {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {S : FredholmOp E F} {T : FredholmOp G H} (h : IsIso S) (e : ∀ v, T.1 (A v) = Γ (S.1 v)) : IsIso T := by
  have h1 : (⇑T.1 : G → H) = Γ ∘ S.1 ∘ A.symm := funext fun w => by
    have := e (A.symm w); rw [A.apply_symm_apply] at this; exact this
  change Function.Bijective ⇑T.1
  rw [h1]; exact Γ.bijective.comp (Function.Bijective.comp h A.symm.bijective)

theorem UnitTr.conj {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {S S' : FredholmOp E F} {T T' : FredholmOp G H} (a : UnitTr S S') (e : ∀ v, T.1 (A v) = Γ (S.1 v)) (e' : ∀ v, T'.1 (A v) = Γ (S'.1 v)) : UnitTr T T' := by
  obtain ⟨h, h', k, u⟩ := a
  refine ⟨h.conj e, h'.conj e', Cpt.conj A Γ e e' k, ?_⟩
  rw [← conjOr_unitOr h (h.conj e) e, ← conjOr_unitOr h' (h'.conj e') e', ← u]
  exact tr_conj A Γ e e' k (Cpt.conj A Γ e e' k) (unitOr h)

theorem IsIso.sum {S : FredholmOp E F} {S' : FredholmOp E' F'} (h : IsIso S) (h' : IsIso S') : IsIso (prodOp S S') := Function.Bijective.prodMap h h'

theorem sumRay_unitOr {S : FredholmOp E F} {S' : FredholmOp E' F'} (h : IsIso S) (h' : IsIso S') : sumRay (unitOr h) (unitOr h') = unitOr (h.sum h') := by
  have e := vecSum_vec (T := S) (S := S') (linearIndependent_empty_type (R := ℝ)) h.ker (linearIndependent_empty_type (R := ℝ)) h.coker (linearIndependent_empty_type (R := ℝ)) h'.ker (linearIndependent_empty_type (R := ℝ)) h'.coker
    (h.sum h').ker (h.sum h').coker (a := (Fin.elim0 : Fin 0 → Ker S)) (d := (Fin.elim0 : Fin 0 → Coker S)) (a' := (Fin.elim0 : Fin 0 → Ker S')) (d' := (Fin.elim0 : Fin 0 → Coker S'))
  refine (sumRay_ray h.unit_ne_zero h'.unit_ne_zero).trans (ray_congr (e.trans ?_) _ _)
  rw [Nat.zero_mul, pow_zero, one_smul]
  exact vec_congr (funext fun i => i.elim0) (funext fun i => i.elim0) _ _ _ _

theorem UnitTr.sum {S S₁ : FredholmOp E F} {S' S₁' : FredholmOp E' F'} (a : UnitTr S S₁) (b : UnitTr S' S₁') : UnitTr (prodOp S S') (prodOp S₁ S₁') := by
  obtain ⟨h, h', k, u⟩ := a
  obtain ⟨h1, h1', k1, u1⟩ := b
  exact ⟨h.sum h1, h'.sum h1', k.sum k1, by rw [← sumRay_unitOr h h1, ← sumRay_unitOr h' h1', tr_sum k k1, u, u1]⟩

/-! ## 2. Stabilized operators -/

section Stab

variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

variable (E F C K) in
/-- **The data of a stabilization**: finitely many parameters `c : C → F` and finitely many conditions `π : E → K`. -/
structure Stab where
  c : C →L[ℝ] F
  π : E →L[ℝ] K

variable (C K) in
/-- The operator `0 : C → K`. -/
def zeroCK : FredholmOp C K := ⟨0, isFredholm_of_finiteDimensional _⟩

namespace Stab

variable (𝒮 : Stab E F C K)

/-- **The stabilized operator** `T^♯(e, x) = (T e + c x, π e)`. -/
def opL (T : E →L[ℝ] F) : E × C →L[ℝ] F × K := (T.coprod 𝒮.c).prod (𝒮.π.comp (ContinuousLinearMap.fst ℝ E C))

theorem opL_apply (T : E →L[ℝ] F) (v : E × C) : 𝒮.opL T v = (T v.1 + 𝒮.c v.2, 𝒮.π v.1) := rfl

theorem isCompact_opL_sub (T : FredholmOp E F) : IsCompactOperator (𝒮.opL T.1 - (prodOp T (zeroCK C K)).1) := by
  have h1 : IsCompactOperator ((ContinuousLinearMap.inl ℝ F K).comp (𝒮.c.comp (ContinuousLinearMap.snd ℝ E C)) : E × C →L[ℝ] F × K) :=
    (isCompactOperator_of_locallyCompactSpace_rng ((ContinuousLinearMap.inl ℝ F K).comp 𝒮.c)).comp_clm (ContinuousLinearMap.snd ℝ E C)
  have h2 : IsCompactOperator ((ContinuousLinearMap.inr ℝ F K).comp (𝒮.π.comp (ContinuousLinearMap.fst ℝ E C)) : E × C →L[ℝ] F × K) :=
    (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.inr ℝ F K)).comp_clm (𝒮.π.comp (ContinuousLinearMap.fst ℝ E C))
  have h3 : IsCompactOperator ((ContinuousLinearMap.inl ℝ F K).comp (𝒮.c.comp (ContinuousLinearMap.snd ℝ E C)) + (ContinuousLinearMap.inr ℝ F K).comp (𝒮.π.comp (ContinuousLinearMap.fst ℝ E C)) : E × C →L[ℝ] F × K) := h1.add h2
  refine cast (congrArg (fun L : E × C →L[ℝ] F × K => IsCompactOperator L) (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)) h3
  · change 𝒮.c v.2 + 0 = T.1 v.1 + 𝒮.c v.2 - T.1 v.1; abel
  · change 0 + 𝒮.π v.1 = 𝒮.π v.1 - 0; abel

/-- The stabilized operator as a Fredholm operator. -/
def op (T : FredholmOp E F) : FredholmOp (E × C) (F × K) := ⟨𝒮.opL T.1, by
  have h := isFredholm_add_isCompactOperator (prodOp T (zeroCK C K)).2 (𝒮.isCompact_opL_sub T)
  rwa [add_sub_cancel] at h⟩

theorem op_apply (T : FredholmOp E F) (v : E × C) : (𝒮.op T).1 v = (T.1 v.1 + 𝒮.c v.2, 𝒮.π v.1) := rfl

theorem cpt_op (T : FredholmOp E F) : Cpt (prodOp T (zeroCK C K)) (𝒮.op T) := 𝒮.isCompact_opL_sub T

/-- **`T` is stabilized by `(c, π)`.** -/
def Good (T : FredholmOp E F) : Prop := IsIso (𝒮.op T)

variable {𝒮} {T S : FredholmOp E F}

theorem exists_unique_right (r : Or T) (q : Or (𝒮.op T)) : ∃! r' : Or (zeroCK C K), tr (𝒮.cpt_op T) (sumRay r r') = q := by
  have r₁ : Or (zeroCK C K) := rayOfNeZero ℝ _ (stdVec_ne_zero (zeroCK C K))
  have inj : ∀ a b : Or (zeroCK C K), tr (𝒮.cpt_op T) (sumRay r a) = tr (𝒮.cpt_op T) (sumRay r b) → a = b := fun a b h => by
    rcases eq_or_eq_sgn b a with e | e
    · exact e
    · rw [e, sumRay_sgn_right, tr_sgn] at h
      exact absurd h (sgn_one_ne _)
  rcases eq_or_eq_sgn (tr (𝒮.cpt_op T) (sumRay r r₁)) q with e | e
  · exact ⟨r₁, e.symm, fun a h => inj _ _ (h.trans e)⟩
  · have e1 : tr (𝒮.cpt_op T) (sumRay r (sgn 1 r₁)) = q := by rw [sumRay_sgn_right, tr_sgn]; exact e.symm
    exact ⟨sgn 1 r₁, e1, fun a h => inj _ _ (h.trans e1.symm)⟩

/-- **The orientation of `T` read in the stabilization**: the orientation `q` of `0 : C → K` such that `r ⊕ q` is transported to `1 ⊗ 1*`. -/
def read (h : 𝒮.Good T) (r : Or T) : Or (zeroCK C K) := (exists_unique_right r (unitOr h)).choose

theorem read_spec (h : 𝒮.Good T) (r : Or T) : tr (𝒮.cpt_op T) (sumRay r (read h r)) = unitOr h := (exists_unique_right r (unitOr h)).choose_spec.1

theorem read_eq_of (h : 𝒮.Good T) {r : Or T} {q : Or (zeroCK C K)} (e : tr (𝒮.cpt_op T) (sumRay r q) = unitOr h) : read h r = q := ((exists_unique_right r (unitOr h)).choose_spec.2 q e).symm

theorem read_sgn (h : 𝒮.Good T) (n : ℕ) (r : Or T) : read h (sgn n r) = sgn n (read h r) :=
  read_eq_of h (by rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, sgn_of_even (Even.add_self n), read_spec])

theorem read_bijective (h : 𝒮.Good T) : Function.Bijective (read h) := by
  have r₁ : Or T := rayOfNeZero ℝ _ (stdVec_ne_zero T)
  refine ⟨fun a b e => ?_, fun q => ?_⟩
  · rcases eq_or_eq_sgn b a with e' | e'
    · exact e'
    · rw [e', read_sgn] at e; exact absurd e (sgn_one_ne _)
  · rcases eq_or_eq_sgn (read h r₁) q with e | e
    · exact ⟨r₁, e.symm⟩
    · exact ⟨sgn 1 r₁, (read_sgn h 1 r₁).trans e.symm⟩

/-- **The transport of orientations through the stabilized operators**, from `T` to `S`. -/
def move (h : 𝒮.Good T) (h' : 𝒮.Good S) (r : Or T) : Or S := ((read_bijective h').2 (read h r)).choose

theorem read_move (h : 𝒮.Good T) (h' : 𝒮.Good S) (r : Or T) : read h' (move h h' r) = read h r := ((read_bijective h').2 (read h r)).choose_spec

theorem move_self (h : 𝒮.Good T) (r : Or T) : move h h r = r := (read_bijective h).1 (read_move h h r)

theorem move_move {R : FredholmOp E F} (h : 𝒮.Good T) (h' : 𝒮.Good S) (h'' : 𝒮.Good R) (r : Or T) : move h' h'' (move h h' r) = move h h'' r :=
  (read_bijective h'').1 (by rw [read_move, read_move, read_move])

/-- **The comparison with the transport along compact perturbations.** -/
theorem move_eq_tr (k : Cpt T S) (u : UnitTr (𝒮.op T) (𝒮.op S)) (h : 𝒮.Good T) (h' : 𝒮.Good S) (r : Or T) : move h h' r = tr k r := by
  obtain ⟨u1, u2, u3, u4⟩ := u
  refine (read_bijective h').1 ((read_move h h' r).trans (read_eq_of h' ?_).symm)
  have k0 := Cpt.refl (zeroCK C K)
  have e1 := tr_sum k k0 (k.sum k0) r (read h r)
  rw [tr_self] at e1
  have e2 := tr_trans (𝒮.cpt_op T) u3 ((𝒮.cpt_op T).trans u3) (sumRay r (read h r))
  have e3 := tr_trans (k.sum k0) (𝒮.cpt_op S) ((𝒮.cpt_op T).trans u3) (sumRay r (read h r))
  rw [← e1, e3, ← e2, read_spec h r]
  exact u4

theorem continuous_op : Continuous 𝒮.op := by
  refine Continuous.subtype_mk ?_ _
  have : (fun T : FredholmOp E F => 𝒮.opL T.1) = fun T => (ContinuousLinearMap.inl ℝ F K).comp (T.1.comp (ContinuousLinearMap.fst ℝ E C)) +
      ((0 : E →L[ℝ] F).coprod 𝒮.c).prod (𝒮.π.comp (ContinuousLinearMap.fst ℝ E C)) := funext fun T => ContinuousLinearMap.ext fun v => Prod.ext (by
    change T.1 v.1 + 𝒮.c v.2 = T.1 v.1 + (0 + 𝒮.c v.2); rw [zero_add]) (zero_add _).symm
  rw [this]
  exact (continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)).add continuous_const

theorem cpt_op_op (k : Cpt T S) : Cpt (𝒮.op T) (𝒮.op S) := (𝒮.cpt_op T).symm.trans ((k.sum (Cpt.refl (zeroCK C K))).trans (𝒮.cpt_op S))

/-- Along a path of stabilized operators which differ by compact operators the two transports agree. -/
theorem move_eq_tr_of_path (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, 𝒮.Good (S t)) (hc : ∀ t, Cpt (S 0) (S t)) (r : Or (S 0)) : move (h 0) (h 1) r = tr (hc 1) r :=
  move_eq_tr (hc 1) (UnitTr.of_path (fun t => 𝒮.op (S t)) (continuous_op.comp hS) h fun t => cpt_op_op (hc t)) (h 0) (h 1) r

/-- **Every Fredholm operator is stabilized** by finitely many parameters and conditions. -/
theorem exists_good (T : FredholmOp E F) : ∃ (n : ℕ) (𝒮 : Stab E F (Fin n → ℝ) (Ker T)), 𝒮.Good T := by
  have : FiniteDimensional ℝ (Ker T) := T.2.finite_ker
  have : FiniteDimensional ℝ (Coker T) := T.2.finite_coker
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (Ker T)
  let b := finBasis ℝ (Coker T)
  choose f hf using fun i => Submodule.mkQ_surjective (LinearMap.range (T.1 : E →ₗ[ℝ] F)) (b i)
  let c₀ : (Fin (finrank ℝ (Coker T)) → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ f
  have hc : ∀ x, (LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ (c₀ x) = b.equivFun.symm x := fun x => by
    simp only [c₀, Fintype.linearCombination_apply, map_sum, map_smul, hf, Basis.equivFun_symm_apply]
  have hT : ∀ e, (LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ (T.1 e) = 0 := fun e => (Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩
  refine ⟨_, ⟨LinearMap.toContinuousLinearMap c₀, p⟩, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : T.1 v.1 + c₀ v.2 = 0 := congrArg Prod.fst hv
    have h2 : p v.1 = 0 := congrArg Prod.snd hv
    have h3 : v.2 = 0 := by
      have := congrArg (LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ h1
      rw [map_add, hT, zero_add, hc, map_zero] at this
      exact (b.equivFun.symm.map_eq_zero_iff).1 this
    rw [h3, map_zero, add_zero] at h1
    have h4 : v.1 = 0 := by
      have := hp ⟨v.1, h1⟩
      rw [h2] at this
      exact (congrArg Subtype.val this).symm
    exact Prod.ext h4 h3
  · rintro ⟨y, k⟩
    obtain ⟨x, hx⟩ := b.equivFun.symm.surjective ((LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ y)
    have h1 : (LinearMap.range (T.1 : E →ₗ[ℝ] F)).mkQ (y - c₀ x) = 0 := by rw [map_sub, hc, hx, sub_self]
    obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
    have he' : T.1 e = y - c₀ x := he
    refine ⟨(e - (p e : E) + (k : E), x), Prod.ext ?_ ?_⟩
    · change T.1 (e - (p e : E) + (k : E)) + c₀ x = y
      have a1 : T.1 (p e : E) = 0 := (p e).2
      have a2 : T.1 (k : E) = 0 := k.2
      rw [map_add, map_sub, a1, a2, he']; abel
    · change p (e - (p e : E) + (k : E)) = k
      rw [map_add, map_sub, hp, hp]; abel

end Stab

end Stab

end SFT.Orientation
