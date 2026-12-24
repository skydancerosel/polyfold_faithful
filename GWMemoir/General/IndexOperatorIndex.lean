import GWMemoir.General.IndexOperatorSections
import GWMemoir.General.IndexElementary

/-!
# The index of an operator of Cauchy–Riemann type and of its holomorphic bundle

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).
`D` is an operator of Cauchy–Riemann type along a smooth map `u` which is matched at the nodal pairs.
On the spaces with exponential weights `0 < δ < 2π` and matched asymptotic constants it has the same
index as `∂̄` on the smooth sections of the holomorphic bundle over the closed surface, with the
matching conditions at the nodal pairs.

* `sup_range_eq_top_of_dense`: a dense subspace and a closed subspace of finite codimension span.
* `OperatorSystem.jump`: the differences of the values at the nodal pairs; `jump_surjective`.
* **`OperatorSystem.index_eq`**: `ind D = 2 ind_ℂ 𝔤 - #D · dim Q`, and `𝔤` has a finite index.
* **`exists_system_index`**: for an arbitrary operator `D` there is a frame system with this property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Linear algebra -/

/-- A dense subspace and a closed subspace of finite codimension span the space. -/
theorem sup_range_eq_top_of_dense {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {R N : Submodule ℝ B} (hR : IsClosed (R : Set B)) [FiniteDimensional ℝ (B ⧸ R)]
    (hN : Dense (N : Set B)) (b : B) : ∃ r ∈ R, ∃ n ∈ N, b = r + n := by
  have : IsClosed (R : Set B) := hR
  have h1 : IsClosed ((N.map R.mkQ : Submodule ℝ (B ⧸ R)) : Set (B ⧸ R)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : Dense ((N.map R.mkQ : Submodule ℝ (B ⧸ R)) : Set (B ⧸ R)) := by
    rw [Submodule.map_coe]
    exact (Submodule.mkQ_surjective R).denseRange.dense_image R.mkQL.continuous hN
  have h3 : R.mkQ b ∈ ((N.map R.mkQ : Submodule ℝ (B ⧸ R)) : Set (B ⧸ R)) := by
    rw [← h1.closure_eq]; exact h2 _
  obtain ⟨n, hn, hn'⟩ := h3
  refine ⟨b - n, (Submodule.Quotient.eq R).1 hn'.symm, n, hn, (sub_add_cancel b n).symm⟩

/-- A linear map with values in the image of an injective linear map lifts. -/
lemma exists_linear_lift {V U Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U]
    [Module ℝ U] [AddCommGroup Y] [Module ℝ Y] (L : V →ₗ[ℝ] Y) (g : U →ₗ[ℝ] Y) (hg : Injective g)
    (h : ∀ v, ∃ u, g u = L v) : ∃ i : V →ₗ[ℝ] U, ∀ v, g (i v) = L v := by
  refine ⟨(LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ L.codRestrict (LinearMap.range g) h,
    fun v => ?_⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply
    (L.codRestrict (LinearMap.range g) h v))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

/-! ## 2. The values at the nodal pairs -/

/-- The two points of a nodal pair, in some order. -/
def nodeFst (p : X.nodes) : X.S := (Quot.out p.1).1

/-- The two points of a nodal pair, in some order. -/
def nodeSnd (p : X.nodes) : X.S := (Quot.out p.1).2

lemma node_eq (p : X.nodes) : s(nodeFst p, nodeSnd p) = p.1 := Quot.out_eq p.1

lemma fst_mem (p : X.nodes) : nodeFst p ∈ p.1 := by rw [← node_eq p]; exact Sym2.mem_mk_left _ _

lemma snd_mem (p : X.nodes) : nodeSnd p ∈ p.1 := by rw [← node_eq p]; exact Sym2.mem_mk_right _ _

lemma fst_ne_snd (p q : X.nodes) : nodeFst p ≠ nodeSnd q := fun h => by
  have h1 : p = q := Subtype.ext (X.disjoint _ p.2 _ q.2 _ (fst_mem p) (h ▸ snd_mem q))
  subst h1
  exact X.not_diag _ p.2 (by rw [← node_eq p]; exact h)

lemma fst_injective : Injective (nodeFst (X := X)) := fun p q h =>
  Subtype.ext (X.disjoint _ p.2 _ q.2 _ (fst_mem p) (h ▸ fst_mem q))

namespace OperatorSystem

variable {D : CROperator JJ} (O : OperatorSystem W D)

/-- `toSection` as a linear map. -/
def toSectionL : O.𝔤.sec →ₗ[ℝ] Section E X where
  toFun s := O.toSection s.1
  map_add' s s' := funext fun z => (O.φ z).map_add _ _
  map_smul' c s := funext fun z => by
    change O.φ z ((c : ℂ) • s.1 z) = c • O.φ z (s.1 z)
    rw [Complex.coe_smul, map_smul]

/-- `toFormAt` as a linear map. -/
def toFormL : O.punctured.frm →ₗ[ℝ] Form E X where
  toFun s := O.toFormAt s.1
  map_add' s s' := funext fun z => by
    change O.toFormAt (s.1 + s'.1) z = O.toFormAt s.1 z + O.toFormAt s'.1 z
    simp only [toFormAt]
    split_ifs
    · rw [add_zero]
    · rw [Pi.add_apply, map_add, ← reconL_apply, map_add]; rfl
  map_smul' c s := funext fun z => by
    change O.toFormAt ((c : ℂ) • s.1) z = c • O.toFormAt s.1 z
    simp only [toFormAt]
    split_ifs
    · rw [smul_zero]
    · rw [Pi.smul_apply, Complex.coe_smul, map_smul, ← reconL_apply, map_smul]; rfl

/-- **The differences of the values at the nodal pairs.** -/
def jump : O.𝔤.sec →ₗ[ℝ] (X.nodes → E) where
  toFun s p := O.toSectionL s (nodeFst p) - O.toSectionL s (nodeSnd p)
  map_add' s s' := funext fun p => by
    simp only [map_add, Pi.add_apply]; abel
  map_smul' c s := funext fun p => by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- **The matching conditions are independent.** -/
theorem jump_surjective : Surjective O.jump := by
  classical
  have : Fintype X.nodes := X.finite_nodes.fintype
  intro c
  -- a section with a given value at one point
  have key : ∀ p : X.nodes, ∃ s : O.𝔤.sec, O.toSectionL s (nodeFst p) = c p ∧
      ∀ z ∈ nodalPts X, z ≠ nodeFst p → O.toSectionL s z = 0 := fun p => by
    have hU := (O.𝔤.unit (nodeFst p)).self_of_nhds (O.notMem_T _)
    have hN : {z | z ≠ nodeFst p → z ∉ nodalPts X} ∈ 𝓝 (nodeFst p) := eventually_not_nodal _
    obtain ⟨s, h1, h2, N', h3, -, h4⟩ := O.𝔤.exists_sec_near
      (SmoothNear.const (Ring.inverse (O.𝔤.g (nodeFst p) (nodeFst p)) ((O.φ (nodeFst p)).symm (c p))))
      hN
    refine ⟨⟨s, h1⟩, ?_, fun z hz hzp => ?_⟩
    · change O.φ _ (s _) = _
      rw [h2.self_of_nhds (O.notMem_T _), mul_ringInverse_apply hU,
        ContinuousLinearEquiv.apply_symm_apply]
    · change O.φ _ (s _) = _
      rw [h4 z fun h => h3 h hzp hz, map_zero]
  choose s h1 h2 using key
  have hn : ∀ q : X.nodes, nodeFst q ∈ nodalPts X ∧ nodeSnd q ∈ nodalPts X := fun q =>
    ⟨⟨q.1, q.2, fst_mem q⟩, ⟨q.1, q.2, snd_mem q⟩⟩
  refine ⟨∑ p, s p, funext fun q => ?_⟩
  change O.toSectionL (∑ p, s p) (nodeFst q) - O.toSectionL (∑ p, s p) (nodeSnd q) = c q
  rw [map_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_zero fun p _ => h2 p _ (hn q).2 (fst_ne_snd p q).symm, sub_zero,
    Finset.sum_eq_single q (fun p _ hp => h2 p _ (hn q).1 fun h => hp (fst_injective h).symm)
      (fun h => absurd (Finset.mem_univ q) h), h1]

lemma jump_eq_zero_iff {s : O.𝔤.sec} : O.jump s = 0 ↔ IsMatchingSection X (O.toSection s.1) := by
  constructor
  · intro h x y hxy
    have h1 : O.toSection s.1 (nodeFst ⟨_, hxy⟩) = O.toSection s.1 (nodeSnd ⟨_, hxy⟩) :=
      sub_eq_zero.1 (congrFun h ⟨_, hxy⟩)
    have h2 := node_eq (X := X) ⟨_, hxy⟩
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h3, h4] at h1
    · rw [h3, h4] at h1; exact h1.symm
  · intro h
    exact funext fun p => sub_eq_zero.2 (h _ _ (by rw [node_eq p]; exact p.2))

/-! ## 3. The index -/

/-- `∂̄` with values in the forms which are zero at the nodal points. -/
def puncturedD : O.𝔤.sec →ₗ[ℂ] O.punctured.frm :=
  (O.𝔤.enlargeFrm (T' := nodal X) (by rw [O.T_eq]; exact Finset.empty_subset _)).toLinearMap ∘ₗ
    O.𝔤.D

lemma puncturedD_val (s : O.𝔤.sec) {z : X.S} (hz : z ∉ nodalPts X) :
    (O.puncturedD s).1 z = O.𝔤.dfun s.1 z :=
  FrameSystem.cutOff_of_notMem (T' := nodal X) (η := O.𝔤.dfun s.1) fun h => hz (mem_nodal.1 h)

lemma puncturedD_index : (HasFiniteIndex O.puncturedD ↔ O.𝔤.IsFinite) ∧
    (O.𝔤.IsFinite → linIndex O.puncturedD = O.𝔤.index) := by
  have h : ∀ e : O.𝔤.frm ≃ₗ[ℂ] O.punctured.frm, (HasFiniteIndex (e.toLinearMap ∘ₗ O.𝔤.D) ↔
      O.𝔤.IsFinite) ∧ (O.𝔤.IsFinite → linIndex (e.toLinearMap ∘ₗ O.𝔤.D) = O.𝔤.index) := fun e => by
    have h1 := hasFiniteIndex_conj (D := e.toLinearMap ∘ₗ O.𝔤.D) (D' := O.𝔤.D)
      (LinearEquiv.refl ℂ _) e fun _ => rfl
    have h2 := hasFiniteIndex_conj (D' := e.toLinearMap ∘ₗ O.𝔤.D) (D := O.𝔤.D)
      (LinearEquiv.refl ℂ _) e.symm fun a => (e.symm_apply_apply _).symm
    exact ⟨⟨fun h => (h2 h).1, fun h => (h1 h).1⟩, fun h => (h1 h).2⟩
  exact h _

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

/-- **The index of the operator and of its holomorphic bundle.** -/
theorem index_eq (h : IsCentre A δ) :
    O.𝔤.IsFinite ∧ D.index h = 2 * O.𝔤.index - X.nodes.ncard * finrank ℝ E := by
  classical
  have : Fintype X.nodes := X.finite_nodes.fintype
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h2π := h.lt 0
  -- the forms
  obtain ⟨j, hj⟩ := exists_linear_lift O.toFormL (h.form JJ) h.form_injective fun θ =>
    h.exists_form_eq ((O.isSmoothForm_toFormAt hu.continuous θ.2).isForm hu)
      ((O.isSmoothForm_toFormAt hu.continuous θ.2).formClass hu h0 h2π)
  have hji : Injective j := fun θ θ' hθ => Subtype.ext (O.toFormAt_injective θ.2 θ'.2 (by
    have := congrArg (h.form JJ) hθ
    rwa [hj, hj] at this))
  have hjr : ∀ b : h.forms JJ 0, IsSmoothForm JJ (h.form JJ b) → b ∈ LinearMap.range j := fun b hb => by
    obtain ⟨θ, hθ, e⟩ := O.exists_toFormAt hu.continuous hb
    exact ⟨⟨θ, hθ⟩, h.form_injective ((hj _).trans e)⟩
  -- the matched sections
  let M : Submodule ℝ O.𝔤.sec := LinearMap.ker O.jump
  obtain ⟨i, hi⟩ := exists_linear_lift (O.toSectionL ∘ₗ M.subtype) h.sec h.sec_injective fun s =>
    h.exists_sec_eq (O.jump_eq_zero_iff.1 s.2)
      ((O.isSmoothSection_toSection s.1.2).secClass hu le_rfl h0 h2π)
  have hii : Injective i := fun s s' hs => Subtype.ext (Subtype.ext (funext fun z => by
    have h1 := congrArg h.sec hs
    rw [hi, hi] at h1
    exact (O.φ z).injective (congrFun h1 z)))
  let D₀ : h.sections 0 →ₗ[ℝ] h.forms JJ 0 := (D.op h 0 : h.sections 0 →ₗ[ℝ] h.forms JJ 0)
  let D₁ : O.𝔤.sec →ₗ[ℝ] O.punctured.frm := O.puncturedD.restrictScalars ℝ
  let D' : M →ₗ[ℝ] O.punctured.frm := D₁ ∘ₗ M.subtype
  -- the operators agree
  have hop : ∀ s : O.𝔤.sec, D.toFun (O.toSection s.1) = O.toFormAt (O.puncturedD s).1 := fun s =>
    (O.toFormAt_coef (D.anti _) (D.node _) fun z hz => by
      rw [O.puncturedD_val s hz, O.toFun_toSection hu.continuous (s.2.2 z) hz]).symm
  have hcomm : ∀ s, D₀ (i s) = j (D' s) := fun s => h.form_injective (by
    change h.form JJ (D.op h 0 (i s)) = _
    rw [D.op_spec, hi, hj]
    exact hop s.1)
  -- the range of `D` and the smooth forms span
  have hsurj : ∀ b, ∃ a b', b = D₀ a + j b' := fun b => by
    have := (Polyfold.IsFredholm.hasFiniteIndex (D.isFredholm h 0)).finite_coker
    have hd : Dense (LinearMap.range j : Set (h.forms JJ 0)) :=
      (dense_isSmoothForm JJ h).mono fun b hb => hjr b hb
    obtain ⟨-, ⟨a, rfl⟩, -, ⟨b', rfl⟩, hb⟩ := sup_range_eq_top_of_dense (D.isClosed_range h 0) hd b
    exact ⟨a, b', hb⟩
  -- regularity
  have hreg : ∀ a : h.sections 0, D₀ a ∈ LinearMap.range j → ∃ s, i s = a := fun a ⟨θ, hθ⟩ => by
    have h1 : IsSmoothForm JJ (D.toFun (h.sec a)) := by
      rw [← D.op_spec h]
      have h2 := congrArg (h.form JJ) hθ
      rw [hj] at h2
      exact h2 ▸ O.isSmoothForm_toFormAt hu.continuous θ.2
    have h2 := O.mem_sec_of_smooth hu h0 h2π (h.secClass_sec a) h1
    have h3 : O.toSection (fun z => (O.φ z).symm (h.sec a z)) = h.sec a :=
      funext fun z => (O.φ z).apply_symm_apply _
    refine ⟨⟨⟨_, h2⟩, O.jump_eq_zero_iff.2 (by rw [h3]; exact h.isMatching_sec a)⟩,
      h.sec_injective ((hi _).trans h3)⟩
  let R₀ : (LinearMap.range j).comap D₀ →ₗ[ℝ] (Fin 0 → ℝ) := 0
  have hR₀ : Surjective R₀ := fun v => ⟨0, Subsingleton.elim _ _⟩
  have hk₀ : ∀ a, R₀ a = 0 ↔ ∃ a', i a' = a := fun a => ⟨fun _ => hreg a.1 a.2, fun _ => rfl⟩
  have f0 : HasFiniteIndex D₀ := (Polyfold.IsFredholm.hasFiniteIndex (D.isFredholm h 0))
  have f1 := (hasFiniteIndex_extend_iff hji hsurj hii hcomm R₀ hR₀ hk₀).1 f0
  have e1 := linIndex_extend hji hsurj hii hcomm R₀ hR₀ hk₀ f1
  -- the matching conditions
  let R₁ : (LinearMap.range (LinearMap.id : O.punctured.frm →ₗ[ℝ] O.punctured.frm)).comap D₁
      →ₗ[ℝ] (X.nodes → E) := O.jump ∘ₗ Submodule.subtype _
  have hR₁ : Surjective R₁ := fun v => by
    obtain ⟨s, hs⟩ := O.jump_surjective v
    exact ⟨⟨s, ⟨_, rfl⟩⟩, hs⟩
  have hk₁ : ∀ a, R₁ a = 0 ↔ ∃ a' : M, M.subtype a' = a := fun a =>
    ⟨fun ha => ⟨⟨a.1, ha⟩, rfl⟩, fun ⟨a', ha'⟩ => by
      change O.jump a.1 = 0; rw [← ha']; exact a'.2⟩
  have hs₁ : ∀ b, ∃ a b', b = D₁ a + (LinearMap.id : O.punctured.frm →ₗ[ℝ] O.punctured.frm) b' :=
    fun b => ⟨0, b, by rw [map_zero, zero_add]; rfl⟩
  have f2 : HasFiniteIndex D₁ := (hasFiniteIndex_extend_iff (D' := D') (i := M.subtype)
    Function.injective_id hs₁ M.injective_subtype (fun _ => rfl) R₁ hR₁ hk₁).2 f1
  have e2 : linIndex D₁ = linIndex D' + _ := linIndex_extend (D' := D') (i := M.subtype)
    Function.injective_id hs₁ M.injective_subtype (fun _ => rfl) R₁ hR₁ hk₁ f1
  obtain ⟨f3, e3⟩ := linIndex_restrictScalars O.puncturedD
  have f4 := O.puncturedD_index.1.1 (f3.1 f2)
  refine ⟨f4, ?_⟩
  have e4 := O.puncturedD_index.2 f4
  change linIndex D₀ = _
  have e5 : (finrank ℝ (X.nodes → E) : ℤ) = X.nodes.ncard * finrank ℝ E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
    push_cast; rfl
  have e6 : (finrank ℝ (Fin 0 → ℝ) : ℤ) = 0 := by simp
  rw [e6] at e1
  rw [e5] at e2
  have e7 : linIndex D₁ = 2 * linIndex O.puncturedD := e3
  rw [e4] at e7
  linarith

end OperatorSystem

variable (W) in
/-- **The index of an arbitrary operator of Cauchy–Riemann type** along `(u, J)`: the bundle belongs to
its complex linear part. -/
theorem exists_system_index (D : CROperator JJ) (hd : finrank ℝ E = 2 * finrank ℂ W)
    {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) :
    ∃ O : OperatorSystem W (D.complexLinearPart h.smooth.continuous), O.𝔤.IsFinite ∧
      D.index h = 2 * O.𝔤.index - X.nodes.ncard * finrank ℝ E := by
  obtain ⟨O⟩ := exists_operatorSystem (W := W) (D.complexLinearPart h.smooth.continuous) h.smooth
    (isComplexCR_complexLinearPart D h.smooth.continuous) hd
  obtain ⟨h1, h2⟩ := O.index_eq h
  exact ⟨O, h1, (D.index_eq _ h).symm.trans h2⟩

end GWMemoir.General
