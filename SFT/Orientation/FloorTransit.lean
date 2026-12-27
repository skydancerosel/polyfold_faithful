import SFT.Orientation.FloorIndep

/-!
# The isomorphism given by the derivative of a transition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

Two charts at the same building describe the maps near it by two sets of choices. The derivative `M` of the transition satisfies `M x = x + T(a,u) Y + r ∂_a`, with one shift `r` for the whole floor (`IsRelated` with `t = 0`). The isomorphism `Θ` of `floorSecOr_indep` has the same
form, but without a shift on the trivial cylinders (`t = 1`). If the map is not holomorphic, the two can be different.

* `near_of_sub`, **`glue_of_nilp`**: `Θ` and `Θ + N` act in the same way on orientations, if `N` is compact and `N Θ⁻¹ N = 0`.
* `DomainVar.SplitsOff 𝒱 S`: the family of variations contains with `A_v` also its restriction to the complement of `S`. This holds for families which are given on every component of the surface.
* `IsRelatedBy.off_cyl`: an element of `{e = 0, ℓ = 0}` which has off the trivial cylinders the form `T(a,u) K + r ∂_a` is zero there, and `r = 0`.
* **`IsRelated.eq`**: for a family which splits off the trivial cylinders an element of `{e = 0, ℓ = 0}` which is related to `w₁` is unique, for every `t`.
* **`glue_of_related`**: every isomorphism `M` for which `M x` is related to `x` takes one orientation to the other, for every `t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

/-! ## 1. Isomorphisms which differ by a nilpotent map -/

namespace SFT.Orientation

section Nilp

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {T : FredholmOp E F} {S : FredholmOp G F} {Θ M : E ≃L[ℝ] G}

/-- A compact change of the isomorphism. -/
theorem near_of_sub (h : Near Θ (ContinuousLinearEquiv.refl ℝ F) T S) (hc : IsCompactOperator ((M : E →L[ℝ] G) - (Θ : E →L[ℝ] G))) : Near M (ContinuousLinearEquiv.refl ℝ F) T S := by
  have e : S.1 - (conjOp M (ContinuousLinearEquiv.refl ℝ F) T).1 = (S.1 - (conjOp Θ (ContinuousLinearEquiv.refl ℝ F) T).1) + (T.1 ∘L (Θ.symm : G →L[ℝ] E)) ∘L (((M : E →L[ℝ] G) - (Θ : E →L[ℝ] G)) ∘L (M.symm : G →L[ℝ] E)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := M.surjective w
    have e1 : (conjOp M (ContinuousLinearEquiv.refl ℝ F) T).1 (M v) = T.1 v := conjOp_spec M _ T v
    have e2 : (conjOp Θ (ContinuousLinearEquiv.refl ℝ F) T).1 (M v) = T.1 (Θ.symm (M v)) := by
      have := conjOp_spec Θ (ContinuousLinearEquiv.refl ℝ F) T (Θ.symm (M v))
      rwa [Θ.apply_symm_apply] at this
    change S.1 (M v) - (conjOp M (ContinuousLinearEquiv.refl ℝ F) T).1 (M v) = S.1 (M v) - (conjOp Θ (ContinuousLinearEquiv.refl ℝ F) T).1 (M v) + T.1 (Θ.symm (M (M.symm (M v)) - Θ (M.symm (M v))))
    rw [e1, e2, M.symm_apply_apply, map_sub, Θ.symm_apply_apply, map_sub]; abel
  change IsCompactOperator (S.1 - (conjOp M (ContinuousLinearEquiv.refl ℝ F) T).1)
  rw [e]
  exact IsCompactOperator.add h ((hc.comp_clm (M.symm : G →L[ℝ] E)).clm_comp (T.1 ∘L (Θ.symm : G →L[ℝ] E)))

/-- **A nilpotent change of the isomorphism does not change the map on orientations**: if `N = M - Θ` is compact and `N y = 0` whenever `Θ y` is a value of `N`. -/
theorem glue_of_nilp (h : Near Θ (ContinuousLinearEquiv.refl ℝ F) T S) (h' : Near M (ContinuousLinearEquiv.refl ℝ F) T S) (hc : IsCompactOperator ((M : E →L[ℝ] G) - (Θ : E →L[ℝ] G))) (hn : ∀ x y, Θ y = M x - Θ x → M y = Θ y) (r : Or T) :
    glue h' r = glue h r := by
  let N : E →L[ℝ] G := (M : E →L[ℝ] G) - (Θ : E →L[ℝ] G)
  have hN : ∀ x, N x = M x - Θ x := fun _ => rfl
  let ν : E →L[ℝ] E := (1 / 2 : ℝ) • ((Θ.symm : G →L[ℝ] E) ∘L N)
  have hν' : ∀ x, ν x = (1 / 2 : ℝ) • Θ.symm (N x) := fun _ => rfl
  have h0 : ∀ x, N (Θ.symm (N x)) = 0 := fun x => by
    rw [hN (Θ.symm (N x)), sub_eq_zero]
    exact hn x _ (Θ.apply_symm_apply _)
  have hν : ∀ x, ν (ν x) = 0 := fun x => by rw [hν', hν' x, map_smul, h0, smul_zero, map_zero, smul_zero]
  let A : E ≃L[ℝ] G := (unip ν hν).trans Θ
  have hA : ∀ x, A x = Θ x + (1 / 2 : ℝ) • N x := fun x => by
    change Θ (x + ν x) = _
    rw [map_add, hν', map_smul, Θ.apply_symm_apply]
  have hm : Near A (ContinuousLinearEquiv.refl ℝ F) T S := near_of_sub h (by
    have e : (A : E →L[ℝ] G) - (Θ : E →L[ℝ] G) = (1 / 2 : ℝ) • N := ContinuousLinearMap.ext fun x => by
      change A x - Θ x = (1 / 2 : ℝ) • N x
      rw [hA, add_sub_cancel_left]
    rw [e]; exact hc.smul _)
  refine (glue_eq_of_mid h h' hm (fun v => ?_) (fun _ => rfl) r).symm
  have e1 : Θ.symm (A v) = v + (1 / 2 : ℝ) • Θ.symm (N v) := by rw [hA, map_add, map_smul, Θ.symm_apply_apply]
  have e2 : N (Θ.symm (A v)) = N v := by rw [e1, map_add, map_smul, h0, smul_zero, add_zero]
  rw [hA, e2, Θ.apply_symm_apply, hA, add_assoc, ← add_smul, add_halves, one_smul, hN]; abel

/-- A continuous linear map which vanishes on the kernel of a map to a space of finite dimension is compact. -/
theorem isCompactOperator_of_ker {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (N : E →L[ℝ] G) (ρ : E →ₗ[ℝ] K) (h : ∀ x, ρ x = 0 → N x = 0) : IsCompactOperator N := by
  obtain ⟨g, hg⟩ : ∃ g : K →ₗ[ℝ] G, g ∘ₗ ρ = N := by
    obtain ⟨s, hs⟩ := ρ.rangeRestrict.exists_rightInverse_of_surjective ρ.range_rangeRestrict
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((N : E →ₗ[ℝ] G) ∘ₗ s)
    refine ⟨g, LinearMap.ext fun x => ?_⟩
    have e1 : g (ρ x) = N (s (ρ.rangeRestrict x)) := LinearMap.congr_fun hg (ρ.rangeRestrict x)
    refine e1.trans (sub_eq_zero.1 ?_)
    change N (s (ρ.rangeRestrict x)) - N x = 0
    rw [← map_sub]
    refine h _ ?_
    have e2 : ρ (s (ρ.rangeRestrict x)) = ρ x := congrArg Subtype.val (LinearMap.congr_fun hs (ρ.rangeRestrict x))
    rw [map_sub, e2, sub_self]
  have hf : FiniteDimensional ℝ (LinearMap.range (N : E →ₗ[ℝ] G)) := by
    rw [← hg]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range ρ g)
  exact isCompactOperator_of_finiteDimensional_range N

theorem isCompactOperator_sub_of_ker {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (ρ : E →ₗ[ℝ] K) (h : ∀ x, ρ x = 0 → M x = Θ x) : IsCompactOperator ((M : E →L[ℝ] G) - (Θ : E →L[ℝ] G)) :=
  isCompactOperator_of_ker ((M : E →L[ℝ] G) - (Θ : E →L[ℝ] G)) ρ fun x hx => sub_eq_zero.2 (h x hx)

end Nilp

end SFT.Orientation

namespace SFT

open EndSystem EndSystem.EndBundle Orientation

/-! ## 2. Families which split -/

section Split

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- **The family of variations splits off `S`**: with `A_v` it contains also the restriction of `A_v` to the complement of `S`. -/
def DomainVar.SplitsOff (𝒱 : DomainVar k Z V) (S : Set M) : Prop := ∀ v, ∃ v', (∀ y ∈ S, (𝒱.A v').val y = 0) ∧ ∀ y ∉ S, (𝒱.A v').val y = (𝒱.A v).val y

theorem DomainVar.splitsOff_empty (𝒱 : DomainVar k Z V) : 𝒱.SplitsOff ∅ := fun v => ⟨v, fun _ h => absurd h (notMem_empty _), fun _ _ => rfl⟩

open Classical in
/-- The restriction of a vector field to the complement of `S`. -/
def offField (S : Set M) (Y : M → E2) (x : M) : E2 := if x ∈ S then 0 else Y x

theorem offField_mem {S : Set M} (Y : M → E2) {x : M} (h : x ∈ S) : offField S Y x = 0 := if_pos h
theorem offField_notMem {S : Set M} (Y : M → E2) {x : M} (h : x ∉ S) : offField S Y x = Y x := if_neg h

variable {S : Set M} (hS : IsClopen S) {Y : M → E2}

include hS in
theorem offField_eventually (x : M) : (x ∈ S ∧ offField S Y =ᶠ[𝓝 x] fun _ => 0) ∨ (x ∉ S ∧ offField S Y =ᶠ[𝓝 x] Y) := by
  by_cases h : x ∈ S
  · exact Or.inl ⟨h, by filter_upwards [hS.isOpen.mem_nhds h] with y hy using offField_mem Y hy⟩
  · exact Or.inr ⟨h, by filter_upwards [hS.compl.isOpen.mem_nhds h] with y hy using offField_notMem Y hy⟩

include hS in
theorem smoothVectorField_offField (hY : SmoothVectorField Y) : SmoothVectorField (offField S Y) := fun x => by
  rcases offField_eventually hS (Y := Y) x with ⟨-, h⟩ | ⟨-, h⟩
  · exact (smoothVectorField_zero (M := M) x).congr_of_eventuallyEq (h.mono fun y hy => by simp only [hy])
  · exact (hY x).congr_of_eventuallyEq (h.mono fun y hy => by simp only [hy])

include hS in
theorem isDbar_offField {A B : M → E2 →L[ℝ] E2} (h : IsDbar k Y A) (h1 : ∀ y ∈ S, B y = 0) (h2 : ∀ y ∉ S, B y = A y) : IsDbar k (offField S Y) B := fun φ hφ x hx v => by
  rcases offField_eventually hS (Y := Y) x with ⟨hx', h'⟩ | ⟨hx', h'⟩
  · have e : dC (readVF φ (offField S Y)) x = dC (readVF φ fun _ => 0) x := Filter.EventuallyEq.mfderiv_eq (h'.mono fun y hy => by simp only [readVF, hy])
    rw [e, h1 x hx']; exact isDbar_zero φ hφ x hx v
  · have e : dC (readVF φ (offField S Y)) x = dC (readVF φ Y) x := Filter.EventuallyEq.mfderiv_eq (h'.mono fun y hy => by simp only [readVF, hy])
    rw [e, h2 x hx']; exact h φ hφ x hx v

end Split

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {I : Type} [Fintype I] [DecidableEq I]

/-! ## 3. Uniqueness -/

section Unique

variable {𝓁 : FloorLevels W I} {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] {𝒱₁ : DomainVar X.j Z₁ V₁} {𝒱₂ : DomainVar X.j Z₂ V₂}
  {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N} (hs : 𝒱₂.SplitsOff 𝓁.cyl)
  (hZ : Z₂ = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z₂ = ⊥) (ht : 𝒦.IsTransversal Φ a u)

variable {𝒜 h hℓ m}

include hs hZ hol ht in
/-- **Off the trivial cylinders.** Let `w` be an element of `{e = 0, ℓ = 0}` whose section is `T(a,u) K + r ∂_a` off the trivial cylinders, where `K = 0` on `Z₀` and `∂̄ K = -½ i A_w` there. Then `r = 0`, and `K` and `A_w` are zero off the trivial cylinders. -/
theorem off_cyl {w : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (e1 : 𝒦.conV 𝒜 h D₁ hℓ m V₂ w = 0) (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 = 0) {K : X.S → E2} (k1 : SmoothVectorField K) (k2 : ∀ x ∈ Z₀, K x = 0)
    {B : X.S → E2 →L[ℝ] E2} (k3 : IsDbar X.j K B) (hB : ∀ y ∉ 𝓁.cyl, B y = -((Complex.I / 2) • 𝒱₂.A w.1).val y) {r : I → ℝ}
    (k4 : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w.2 = tanField Φ a u K y + (r (𝓁.fl y), 0)) :
    r = 0 ∧ (∀ y ∉ 𝓁.cyl, K y = 0) ∧ ∀ y ∉ 𝓁.cyl, (𝒱₂.A w.1).val y = 0 := by
  have hL : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → ∀ s : ℝ, 𝒦.L p (s, 0) = 0 := fun p hp s => by
    have : ((s, 0) : ℝ × (ι → ℝ)) = s • ((1, 0) : ℝ × (ι → ℝ)) := Prod.ext (mul_one _).symm (smul_zero _).symm
    rw [this, map_smul, 𝒦.inv p hp, smul_zero]
  -- `K` vanishes at the points with constraints
  have h3 : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → K (𝒦.pt p) = 0 := fun p hp => by
    have e2 : 𝒦.L p (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (𝒦.pt p) w.2 - (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 (𝓁.fl (𝒦.pt p)), 0)) = 0 := congrFun e1 p
    rw [k4 _ (𝒦.off p) hp, map_sub, map_add, hL p hp, hL p hp, add_zero, sub_zero] at e2
    exact (ht p).1 (e2.trans (map_zero (𝒦.tan Φ a u p)).symm)
  obtain ⟨v', s1, s2⟩ := hs w.1
  let K' := offField 𝓁.cyl K
  have h4 : ∀ x ∈ Z₂, K' x = 0 := fun x hx => by
    by_cases hc : x ∈ 𝓁.cyl
    · exact offField_mem K hc
    · refine (offField_notMem K hc).trans ?_
      rw [hZ] at hx
      rcases hx with hx | ⟨p, rfl⟩
      · exact k2 x hx
      · exact h3 p hc
  have a1 : SmoothVectorField K' := smoothVectorField_offField 𝓁.cyl_clopen k1
  have val_c : ∀ (A : Omega01 X.j) (y : X.S), ((Complex.I / 2) • (0 - A)).val y = -((Complex.I / 2) • A).val y := fun A y => by rw [zero_sub, smul_neg]; rfl
  have zero_c : ∀ (A : Omega01 X.j) (y : X.S), A.val y = 0 → ((Complex.I / 2) • A).val y = 0 := fun A y hy => ContinuousLinearMap.ext fun v => by
    rw [Omega01.smul_apply, hy]; simp
  have congr_c : ∀ (A A' : Omega01 X.j) (y : X.S), A.val y = A'.val y → ((Complex.I / 2) • A).val y = ((Complex.I / 2) • A').val y := fun A A' y hy => ContinuousLinearMap.ext fun v => by
    rw [Omega01.smul_apply, Omega01.smul_apply, hy]
  have a3 : IsDbar X.j K' ((Complex.I / 2) • (0 - 𝒱₂.A v')).val := isDbar_offField 𝓁.cyl_clopen k3 (fun y hy => by rw [val_c, zero_c _ _ (s1 y hy), neg_zero]) fun y hy => by rw [val_c, hB y hy, congr_c _ _ _ (s2 y hy)]
  have h5 : General.H1.mk X.j Z₂ ((Complex.I / 2) • (0 - 𝒱₂.A v')) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨K', ⟨a1, h4⟩, a3⟩
  have h6 : v' = 0 := 𝒱₂.cls.injective (by
    rw [← map_zero 𝒱₂.A, DomainVar.mk_smul, DomainVar.mk_sub] at h5
    have := (smul_eq_zero.1 h5).resolve_left (div_ne_zero Complex.I_ne_zero two_ne_zero)
    exact (sub_eq_zero.1 this).symm)
  have h7 : K' = 0 := by
    rw [h6, map_zero, sub_zero, smul_zero] at a3
    have e1 : K' ∈ holFields X.j Z₂ := ⟨⟨a1, h4⟩, a3⟩
    rw [hol] at e1; exact (Submodule.mem_bot ℝ).1 e1
  have h8 : ∀ y ∉ 𝓁.cyl, K y = 0 := fun y hy => (offField_notMem K hy).symm.trans (congrFun h7 y)
  refine ⟨funext fun i => ?_, h8, fun y hy => ?_⟩
  · have c1 := (𝓁.lev_apply (m := m) (hB := isMatched_mapBundle 𝒜 h) (Z := D₁.fields 𝒜 h) (hℓ := hℓ) w.2 i).symm.trans (congrFun l1 i)
    refine Eq.trans (𝓁.lvl_const fun x hx => ?_).symm c1
    have hx' := 𝓁.cyl_anchor i x hx
    rw [k4 x (𝓁.off i x hx) hx', tanField, h8 x hx', map_zero, zero_add, 𝓁.floor i x hx]
  · rw [← s2 y hy, h6, map_zero]; rfl

include ho hs hZ hol ht in
/-- **An element of `{e = 0, ℓ = 0}` which is related to `w₁` is unique**, if the family of variations splits off the trivial cylinders. -/
theorem IsRelated.eq {t : ℝ} {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w w' : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    (e1 : 𝒦.conV 𝒜 h D₁ hℓ m V₂ w = 0) (e2 : 𝒦.conV 𝒜 h D₁ hℓ m V₂ w' = 0) (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 = 0) (l2 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w'.2 = 0)
    (h1 : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w t) (h2 : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w' t) : w = w' := by
  obtain ⟨r, h1⟩ := h1
  obtain ⟨r', h2⟩ := h2
  obtain ⟨Y, a1, a2, a3, a4⟩ := h2.add_smul (-1) h1
  have hw : ∀ (x : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ), x + (-1 : ℝ) • x = 0 := fun x => by rw [neg_one_smul, add_neg_cancel]
  have hw₁ : w₁ + (-1 : ℝ) • w₁ = 0 := by rw [neg_one_smul, add_neg_cancel]
  rw [hw₁] at a3 a4
  let d := w' + (-1 : ℝ) • w
  have hd : d = w' - w := by change w' + (-1 : ℝ) • w = _; rw [neg_one_smul, sub_eq_add_neg]
  let s := r' + (-1 : ℝ) • r
  have ev0 : ∀ y, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (0 : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).2 = 0 := fun y => map_zero _
  have ed : 𝒦.conV 𝒜 h D₁ hℓ m V₂ d = 0 := by rw [hd, map_sub, e1, e2, sub_zero]
  have ld : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ d.2 = 0 := by
    rw [hd]; change 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (w'.2 - w.2) = 0; rw [map_sub, l1, l2, sub_zero]
  have a3' : IsDbar X.j Y ((Complex.I / 2) • (0 - 𝒱₂.A d.1)).val := by
    have e : 𝒱₁.A (0 : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1 = 0 := map_zero _
    rwa [e] at a3
  obtain ⟨b1, b2, -⟩ := off_cyl hs hZ hol ht ed ld a1 a2 a3' (fun y _ => by rw [zero_sub, smul_neg]; rfl) (r := s) fun y hy hc => by
    rw [a4 y hy, ev0, 𝓁.cylF_notMem _ hc, smul_zero, sub_zero, zero_add]; rfl
  -- so there is no shift, and `w'` is obtained from `w` by moving points
  have hl : 𝓁.lvl (tanField Φ a u Y) = 0 := funext fun i => 𝓁.lvl_const fun x hx => by
    rw [tanField, b2 x (𝓁.cyl_anchor i x hx), map_zero]; rfl
  refine IsMoved.eq (𝓁 := 𝓁) (𝒱₂ := 𝒱₂) (Z₀ := Z₀) ho 𝒦 hZ hol ht e1 e2 ⟨Y, a1, a2, ?_, fun y hy => ?_⟩
  · have e : 0 - 𝒱₂.A d.1 = 𝒱₂.A w.1 - 𝒱₂.A w'.1 := by
      rw [hd]; change 0 - 𝒱₂.A (w'.1 - w.1) = _; rw [map_sub]; abel
    rwa [e] at a3'
  · have e : w'.2 - w.2 = d.2 := by rw [hd]; rfl
    rw [e, a4 y hy, ev0, show r' + (-1 : ℝ) • r = 0 from b1, hl, map_zero, map_zero, Pi.add_apply]
    simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero, zero_add]

end Unique

/-! ## 4. The orientation -/

variable {𝓁 𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl) {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [CompleteSpace V₂] (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)]
  [∀ p, CompleteSpace (N₁ p)] {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)] [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] {𝒦₁ : PointCon 𝓁 ι P₁ N₁} {𝒦₂ : PointCon 𝓁' ι P₂ N₂}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u)
  (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₁ hℓ m V₂) X₂) (τ : Or (Orientation.zK (I → ℝ)))

set_option maxHeartbeats 1600000 in
include hfl hcyl in
/-- **Every isomorphism for which `M x` is related to `x` takes one orientation to the other**: `M x = x + T(a,u) Y + r ∂_a`, with the shift `(1 - t) r` on the trivial cylinders. The families of variations split off the trivial cylinders. For `t = 0` this applies to the derivative of
a transition. -/
theorem glue_of_related [Nonempty X.S] (hs₁ : 𝒱₁.SplitsOff 𝓁.cyl) (hs₂ : 𝒱₂.SplitsOff 𝓁.cyl) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) {t : ℝ}
    (M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
    (hM : ∀ x, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x)) (c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl (M x))) t) :
    ∃ hN : Orientation.Near M (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).op (floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op,
      ∀ o : Or (floorSec 𝒜 h ho hℓ m), glue hN (floorSecOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ τ o) = floorSecOr 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ τ o := by
  obtain ⟨Θ, hΘ, h1, h2⟩ := floorSecOr_indep 𝒜 h ho hℓ m hfl hcyl 𝒱₁ 𝒱₂ hW₁ hW₂ ht₁ ht₂ c₁ c₂ τ hZ₀ hW hZ₁ hZ₂ hP₁ hP₂ hol₁ hol₂
  let d₁ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁
  let d₂ := floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂
  let i₁ : _ →L[ℝ] V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := c₁.incl ∘L d₁.incl
  let i₂ : _ →L[ℝ] V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := c₂.incl ∘L d₂.incl
  have inj₂ : Injective i₂ := c₂.incl_injective.comp fun x y hxy => by
    have := congrArg (fun z => (d₂.toE z).2) hxy
    exact (congrArg Prod.snd (d₂.toE_incl x)).symm.trans (this.trans (congrArg Prod.snd (d₂.toE_incl y)))
  have hM' : ∀ x, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ (M x)) t := hM
  have E₁ : ∀ x, 𝒦₁.conV 𝒜 h D₀ hℓ m V₁ (i₁ x) = 0 := fun x => c₁.e_incl _
  have E₂ : ∀ x, 𝒦₂.conV 𝒜 h D₁ hℓ m V₂ (i₂ x) = 0 := fun x => c₂.e_incl _
  have L₁ : ∀ x, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (i₁ x).2 = 0 := fun x => lev_floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁ x
  have L₂ : ∀ x, 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (i₂ x).2 = 0 := fun x => lev_floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂ x
  have hs₂' : 𝒱₂.SplitsOff 𝓁'.cyl := hcyl.symm ▸ hs₂
  -- the relations with the floors of `𝓁'`
  have cg : ∀ {w₁ w₂} {t' : ℝ} {r : I → ℝ}, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t' r → IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁' w₁ w₂ t' r := fun ⟨Y, a1, a2, a3, a4⟩ =>
    ⟨Y, a1, a2, a3, by rwa [FloorLevels.shiftF_congr hfl, FloorLevels.cylF_congr hfl hcyl]⟩
  -- without a shift `t` does not matter, and `M x = Θ x`
  have key : ∀ x, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ (Θ x)) 1 0 → M x = Θ x := fun x ⟨Y, a1, a2, a3, a4⟩ => by
    refine inj₂ (IsRelated.eq ho hs₂' hZ₂ hol₂ ht₂ (E₂ _) (E₂ _) (L₂ _) (L₂ _) ((hM' x).imp fun r hr => cg hr) ⟨0, cg ⟨Y, a1, a2, a3, fun y hy => ?_⟩⟩)
    rw [a4 y hy, map_zero, map_zero]; simp only [Pi.zero_apply, smul_zero]
  -- the shift is determined by `x`
  have uniq : ∀ {s : I → ℝ}, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ 0) (i₂ (Θ 0)) 1 s → s = 0 := fun {s} hs => by
    rw [map_zero, map_zero, map_zero] at hs
    obtain ⟨Y, a1, a2, a3, a4⟩ := cg hs
    have b1 : ∀ y ∉ 𝓁'.cyl, ((Complex.I / 2) • (𝒱₁.A (0 : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1 - 𝒱₂.A (0 : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1)).val y =
        -((Complex.I / 2) • 𝒱₂.A (0 : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1).val y := fun y _ => by
      have e : 𝒱₁.A (0 : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1 = 0 := map_zero _
      rw [e, zero_sub, smul_neg]; rfl
    have b2 : ∀ y ∉ W.pts, y ∉ 𝓁'.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y (0 : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).2 = tanField Φ a u Y y + (s (𝓁'.fl y), 0) := fun y hy hc => by
      have e0 : fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (0 : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).2 = 0 := map_zero _
      rw [a4 y hy, e0, 𝓁'.cylF_notMem _ hc, smul_zero, sub_zero, zero_add]; rfl
    exact (off_cyl hs₂' hZ₂ hol₂ ht₂ (map_zero _) (map_zero _) a1 a2 a3 b1 b2).1
  choose ρ hρ using h1
  have hρ' : ∀ x, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ (Θ x)) 1 (ρ x) := hρ
  have lin : ∀ {x s s'}, IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ (Θ x)) 1 s → IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ (Θ x)) 1 s' → s = s' := fun {x s s'} h1 h2 => by
    have h3 := h1.add_smul (-1) h2
    rw [← map_smul, ← map_add, ← map_smul i₂, ← map_add i₂, ← map_smul, ← map_add, show x + (-1 : ℝ) • x = 0 by rw [neg_one_smul, add_neg_cancel]] at h3
    have h4 := uniq h3
    rw [neg_one_smul, ← sub_eq_add_neg] at h4
    exact sub_eq_zero.1 h4
  have comb : ∀ x (c : ℝ) y, ρ (x + c • y) = ρ x + c • ρ y := fun x c y => lin (hρ' _) (by
    have h3 := (hρ' x).add_smul c (hρ' y)
    rwa [← map_smul, ← map_add, ← map_smul i₂, ← map_add i₂, ← map_smul, ← map_add] at h3)
  have ρ0 : ρ 0 = 0 := uniq (hρ' 0)
  let ρL : _ →ₗ[ℝ] (I → ℝ) :=
    { toFun := ρ
      map_add' := fun x y => by have := comb x 1 y; rwa [one_smul, one_smul] at this
      map_smul' := fun c y => by have := comb 0 c y; rwa [zero_add, ρ0, zero_add] at this }
  have hc := isCompactOperator_sub_of_ker (M := M) (Θ := Θ) ρL fun x hx => by
    exact key x ((show ρ x = 0 from hx) ▸ hρ' x)
  -- the difference is nilpotent
  have hn : ∀ x y, Θ y = M x - Θ x → M y = Θ y := fun x y hy => by
    obtain ⟨r, hr⟩ := hM' x
    obtain ⟨Y₁, a1, a2, a3, a4⟩ := cg hr
    obtain ⟨Y₂, b1, b2, b3, b4⟩ := cg (hρ' x)
    have hd : i₂ (Θ y) = i₂ (M x) - i₂ (Θ x) := by rw [hy, map_sub]
    -- the difference is zero off the trivial cylinders
    obtain ⟨d1, d2, d3⟩ := off_cyl hs₂' hZ₂ hol₂ ht₂ (E₂ (Θ y)) (L₂ (Θ y)) (K := fun z => Y₁ z - Y₂ z) (by have := a1.add (b1.smul (-1)); simpa only [neg_one_smul, ← sub_eq_add_neg] using this)
      (fun z hz => by change Y₁ z - Y₂ z = 0; rw [a2 z hz, b2 z hz, sub_zero]) (isDbar_sub a1 b1 a3 b3) (fun z _ => by
        have e : -((Complex.I / 2) • 𝒱₂.A (i₂ (Θ y)).1) = (Complex.I / 2) • (𝒱₁.A (i₁ x).1 - 𝒱₂.A (i₂ (M x)).1) - (Complex.I / 2) • (𝒱₁.A (i₁ x).1 - 𝒱₂.A (i₂ (Θ x)).1) := by
          rw [hd, ← smul_sub, ← smul_neg]; congr 1
          change -𝒱₂.A ((i₂ (M x)).1 - (i₂ (Θ x)).1) = _
          rw [map_sub]; abel
        exact (congrArg (fun A : Omega01 X.j => A.val z) e).symm) (r := r - ρ x) fun z hz hc => by
        rw [hd]
        change fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ z ((i₂ (M x)).2 - (i₂ (Θ x)).2) = _
        have e : tanField Φ a u (fun z => Y₁ z - Y₂ z) z = tanField Φ a u Y₁ z - tanField Φ a u Y₂ z := map_sub (X.d (ambMap Φ a u) z) _ _
        have e' : (((r - ρ x) (𝓁'.fl z), 0) : ℝ × (ι → ℝ)) = 𝓁'.shiftF ι r z - 𝓁'.shiftF ι (ρ x) z := Prod.ext rfl (sub_zero _).symm
        rw [map_sub, a4 z hz, b4 z hz, 𝓁'.cylF_notMem _ hc, 𝓁'.cylF_notMem _ hc, e, e', smul_zero, smul_zero, sub_zero, sub_zero]; abel
    have hv : ∀ z ∉ W.pts, z ∉ 𝓁'.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ z (i₂ (Θ y)).2 = 0 := fun z hz hc => by
      rw [hd]
      change fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ z ((i₂ (M x)).2 - (i₂ (Θ x)).2) = 0
      have e : tanField Φ a u Y₁ z = tanField Φ a u Y₂ z := congrArg (X.d (ambMap Φ a u) z) (sub_eq_zero.1 (d2 z hc))
      rw [map_sub, a4 z hz, b4 z hz, 𝓁'.cylF_notMem _ hc, 𝓁'.cylF_notMem _ hc, e, sub_eq_zero.1 d1, smul_zero, smul_zero, sub_self]
    -- so `Θ y` is related to `y` without a shift
    refine key y ?_
    have h3 := hρ' y
    obtain ⟨Y₃, c1, c2, c3, c4⟩ := h3
    have c3' := IsDbar.smul c1 c3 (-1 : ℂ)
    obtain ⟨f1, -, -⟩ := off_cyl hs₁ hZ₁ hol₁ ht₁ (E₁ y) (L₁ y) (K := fun z => (-1 : ℝ) • Y₃ z) (r := -ρ y) (c1.smul (-1)) (fun z hz => by change (-1 : ℝ) • Y₃ z = 0; rw [c2 z hz, smul_zero])
      (by simpa only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_smul, add_zero] using c3') (fun z hz => by
        have hz' : z ∉ 𝓁'.cyl := hcyl.symm ▸ hz
        refine ContinuousLinearMap.ext fun v => ?_
        have g1 : (𝒱₂.A (i₂ (Θ y)).1).val z = 0 := d3 z hz'
        have g2 : (𝒱₁.A (i₁ y).1 - 𝒱₂.A (i₂ (Θ y)).1).val z = (𝒱₁.A (i₁ y).1).val z := by
          change (𝒱₁.A (i₁ y).1).val z - (𝒱₂.A (i₂ (Θ y)).1).val z = _; rw [g1, sub_zero]
        have g3 : ((Complex.I / 2) • (𝒱₁.A (i₁ y).1 - 𝒱₂.A (i₂ (Θ y)).1)).val z = ((Complex.I / 2) • 𝒱₁.A (i₁ y).1).val z := ContinuousLinearMap.ext fun v => by rw [Omega01.smul_apply, Omega01.smul_apply, g2]
        exact (neg_one_smul ℝ _).trans (congrArg Neg.neg (congrArg (fun L : E2 →L[ℝ] E2 => L v) g3))) fun z hz hc => by
        have hc' : z ∉ 𝓁'.cyl := hcyl.symm ▸ hc
        have g := c4 z hz
        rw [hv z hz hc', 𝓁.cylF_notMem _ hc, smul_zero, sub_zero] at g
        have e : tanField Φ a u (fun z => (-1 : ℝ) • Y₃ z) z = (-1 : ℝ) • tanField Φ a u Y₃ z := map_smul (X.d (ambMap Φ a u) z) _ _
        have e' : (((-ρ y) (𝓁.fl z), 0) : ℝ × (ι → ℝ)) = -𝓁.shiftF ι (ρ y) z := Prod.ext rfl neg_zero.symm
        rw [e, e', neg_one_smul, ← neg_add]; exact eq_neg_of_add_eq_zero_left g.symm
    have h4 := hρ' y
    rwa [neg_eq_zero.1 f1] at h4
  have hN := near_of_sub hΘ hc
  exact ⟨hN, fun o => (glue_of_nilp hΘ hN hc hn _).trans (h2 o)⟩

end SFT
