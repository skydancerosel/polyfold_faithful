import SFT.Orientation.FloorMove

/-!
# The orientation of a floor does not depend on the points with constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1.

`(a, u)` is a smooth map of a floor, not necessarily holomorphic, `Z₀` a finite set which contains the points with weights, and `P₁`, `P₂` are two sets of points outside `Z₀` with constraints to which the map is transversal. For `Z_i = Z₀ ∪ P_i` there are no holomorphic
vector fields which vanish on `Z_i`. The sets `P₁` and `P₂` may have common points, with different constraints.

* `eventually_transversal`, `eventually_holFields`: transversality, and the condition on the holomorphic vector fields, are preserved if the points are moved a little.
* `PointCon.exists_near`: so there is a third set of points with constraints, disjoint from any given finite set.
* **`floorOr_compare`**: there is exactly one isomorphism `Θ : {e₁ = 0} ≃ {e₂ = 0}` for which `Θ x` is obtained from `x` by moving points (`IsMoved`). It intertwines the operators up to a compact operator, exactly if the map is holomorphic, and takes the orientation `floorOr` for `P₁` to the one for `P₂`, for every
  orientation of `D`.
* **`floorLevelOr_compare`**: the same for the spaces `{e = 0, ℓ = 0}`, up to the shifts of the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle Orientation

/-! ## 1. Points can be moved -/

section Near

variable {X : NodedSurface}

/-- **Transversality is an open condition**: if `L ∘ dF (x)` is an isomorphism, so is `L ∘ dF (y)` for `y` near `x`. -/
theorem eventually_transversal {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] {f : X.S → F} {x : X.S} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y) (L : F →L[ℝ] N)
    (h : Bijective (L ∘L (X.d f x : E2 →L[ℝ] F))) : ∀ᶠ y in 𝓝 x, Bijective (L ∘L (X.d f y : E2 →L[ℝ] F)) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hc := holChart_of hφ
  let g : ℂ → N := fun z => L (f (φ.symm z))
  have key : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y → ∀ v, fderiv ℝ g (φ y) (dC φ y v) = L (X.d f y v) := fun y hy h1 v => by
    have h2 := (hc.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)
    have h0 : φ.symm (φ y) = y := φ.left_inv hy
    have h1' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (φ.symm (φ y)) := by rw [h0]; exact h1.mdifferentiableAt (by simp)
    have h3 := (L.hasFDerivAt.hasMFDerivAt.comp (φ y) (h1'.hasMFDerivAt.comp (φ y) h2.hasMFDerivAt)).mfderiv
    rw [mfderiv_eq_fderiv] at h3
    have h4 : fderiv ℝ g (φ y) (dC φ y v) = L (X.d f (φ.symm (φ y)) (dCsymm φ y (dC φ y v))) := congrArg (fun T : ℂ →L[ℝ] N => T (dC φ y v)) h3
    rw [h4, hc.dCsymm_dC hy, h0]
  have hx := hφ.1
  have g1 : ContDiffAt ℝ ∞ g (φ x) := by
    have h0 : φ.symm (φ x) = x := φ.left_inv hx
    have h1' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f (φ.symm (φ x)) := by rw [h0]; exact hf.self_of_nhds
    exact L.contDiff.contDiffAt.comp _ (h1'.comp (φ x) (hc.smooth_symm _ (φ.map_source hx))).contDiffAt
  have g2 : ContinuousAt (fun y => fderiv ℝ g (φ y)) x := ContinuousAt.comp (g := fderiv ℝ g) ((g1.fderiv_right (m := ∞) (by simp)).continuousAt) (φ.continuousAt hx)
  have b1 : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y → Injective (L ∘L (X.d f y : E2 →L[ℝ] F)) → Injective (fderiv ℝ g (φ y)) := fun y hy h1 hi z z' hz => by
    have e : ∀ w, fderiv ℝ g (φ y) w = (L ∘L (X.d f y : E2 →L[ℝ] F)) (dCsymm φ y w) := fun w => by
      have := key y hy h1 (dCsymm φ y w)
      rw [hc.dC_dCsymm hy] at this; exact this
    rw [e, e] at hz
    have := congrArg (dC φ y) (hi hz)
    rwa [hc.dC_dCsymm hy, hc.dC_dCsymm hy] at this
  have hdim : finrank ℝ E2 = finrank ℝ N := (LinearEquiv.ofBijective (L ∘L (X.d f x : E2 →L[ℝ] F) : E2 →ₗ[ℝ] N) h).finrank_eq
  have b2 : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ g (φ y)) := g2.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (b1 x hx hf.self_of_nhds h.1))
  filter_upwards [b2, hf, φ.open_source.mem_nhds hx] with y h1 h2 h3
  have h4 : Injective (L ∘L (X.d f y : E2 →L[ℝ] F)) := fun v v' hv => hc.dC_injective h3 (h1 (by rw [key y h3 h2, key y h3 h2]; exact hv))
  exact ⟨h4, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L ∘L (X.d f y : E2 →L[ℝ] F) : E2 →ₗ[ℝ] N)) hdim).1 h4⟩

/-- **The condition on the holomorphic vector fields is open** in the points. -/
theorem eventually_holFields [Nonempty X.S] {Z₀ : Set X.S} (hZ : Z₀.Finite) {P : Type} [Fintype P] {pt : P → X.S} (h : holFields X.j (Z₀ ∪ range pt) = ⊥) : ∀ᶠ y : P → X.S in 𝓝 pt, holFields X.j (Z₀ ∪ range y) = ⊥ := by
  haveI : FiniteDimensional ℝ (holFields X.j Z₀) := (finrank_H1_sub_holFields (X := X.conn) hZ).2.1
  choose φ hφ using fun p => X.exists_isHolChart (pt p)
  have hc := fun p => holChart_of (hφ p)
  -- coordinates on the space of holomorphic vector fields
  let b : (Fin (finrank ℝ (holFields X.j Z₀)) → ℝ) ≃ₗ[ℝ] holFields X.j Z₀ := (finBasis ℝ (holFields X.j Z₀)).equivFun.symm
  let R : (P → X.S) → (Fin (finrank ℝ (holFields X.j Z₀)) → ℝ) →L[ℝ] (P → ℂ) := fun y => LinearMap.toContinuousLinearMap
    { toFun := fun t p => dC (φ p) (y p) ((b t).1 (y p))
      map_add' := fun t t' => funext fun p => by
        rw [map_add]; exact map_add (dC (φ p) (y p)) _ _
      map_smul' := fun r t => funext fun p => by
        rw [map_smul]; exact map_smul (dC (φ p) (y p)) r _ }
  have hR : ContinuousAt R pt := continuousAt_clm_apply.2 fun t => continuousAt_pi.2 fun p =>
    ContinuousAt.comp (g := readVF (φ p) (b t).1) (f := fun y : P → X.S => y p) (contMDiffAt_readVF (hc p) (b t).2.1.1 (hφ p).1).continuousAt (continuous_apply p).continuousAt
  have h0 : Injective (R pt) := (injective_iff_map_eq_zero (R pt)).2 fun t ht => by
    have h1 : ∀ p, (b t).1 (pt p) = 0 := fun p => (hc p).dC_injective (hφ p).1 ((congrFun ht p).trans (map_zero (dC (φ p) (pt p))).symm)
    have h2 : (b t).1 ∈ holFields X.j (Z₀ ∪ range pt) := ⟨⟨(b t).2.1.1, fun x hx => by
      rcases hx with hx | ⟨p, rfl⟩
      · exact (b t).2.1.2 x hx
      · exact h1 p⟩, (b t).2.2⟩
    rw [h] at h2
    exact b.map_eq_zero_iff.1 (Subtype.ext ((Submodule.mem_bot ℝ).1 h2))
  filter_upwards [hR.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h0)] with y hy
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ => ?_
  let ξ' : holFields X.j Z₀ := ⟨ξ, ⟨⟨hξ.1.1, fun x hx => hξ.1.2 x (Or.inl hx)⟩, hξ.2⟩⟩
  have h1 : R y (b.symm ξ') = 0 := funext fun p => by
    change dC (φ p) (y p) ((b (b.symm ξ')).1 (y p)) = 0
    rw [b.apply_symm_apply]
    change dC (φ p) (y p) (ξ (y p)) = 0
    rw [hξ.1.2 (y p) (Or.inr ⟨p, rfl⟩), map_zero]
  have h2 : b.symm ξ' = 0 := hy (h1.trans (map_zero (R y)).symm)
  exact congrArg Subtype.val (b.symm.map_eq_zero_iff.1 h2)

/-- Every neighbourhood of a point contains another point, outside a given finite set. -/
theorem exists_mem_notMem {U : Set X.S} {x : X.S} (hU : U ∈ 𝓝 x) {G : Set X.S} (hG : G.Finite) : ∃ y ∈ U, y ∉ G := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h1 : (G \ {x})ᶜ ∈ 𝓝 x := (hG.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((eventually_mem_nhdsWithin (a := x) (s := {x}ᶜ)).and (nhdsWithin_le_nhds (inter_mem hU h1)))
  obtain ⟨-, h2, h3, h4⟩ := hs (s, 0) le_rfl
  exact ⟨_, h3, fun h' => h4 ⟨h', h2⟩⟩

end Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I}

include 𝒜 h in
/-- **Other points with constraints**, outside a finite set `G`, with the same linear maps `L_p`. -/
theorem PointCon.exists_near [Nonempty X.S] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N) {Z₀ : Set X.S} (hZ : Z₀.Finite)
    (hol : holFields X.j (Z₀ ∪ range 𝒦.pt) = ⊥) (ht : 𝒦.IsTransversal Φ a u) {G : Set X.S} (hG : G.Finite) :
    ∃ 𝒦' : PointCon 𝓁 ι P N, (∀ p, 𝒦'.pt p ∉ G) ∧ holFields X.j (Z₀ ∪ range 𝒦'.pt) = ⊥ ∧ 𝒦'.IsTransversal Φ a u := by
  have c : ∀ p, Tendsto (fun y : P → X.S => y p) (𝓝 𝒦.pt) (𝓝 (𝒦.pt p)) := fun p => (continuous_apply p).continuousAt
  have h1 : ∀ᶠ y : P → X.S in 𝓝 𝒦.pt, Injective y := by
    have : ∀ᶠ y : P → X.S in 𝓝 𝒦.pt, ∀ p p', p ≠ p' → y p ≠ y p' := eventually_all.2 fun p => eventually_all.2 fun p' => by
      by_cases hp : p = p'
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((c p).prodMk_nhds (c p')).eventually (isClosed_diagonal.isOpen_compl.mem_nhds fun h' => hp (𝒦.inj h')) |>.mono fun y hy _ => hy
    exact this.mono fun y hy p p' h' => by_contra fun hne => hy p p' hne h'
  have h2 : ∀ p, ∀ᶠ y in 𝓝 (𝒦.pt p), y ∉ W.pts ∧ (∀ i, y ∉ 𝓁.Υ i) ∧ (y ∈ 𝓁.cyl ↔ 𝒦.pt p ∈ 𝓁.cyl) ∧ Bijective (𝒦.L p ∘L (X.d (ambMap Φ a u) y : E2 →L[ℝ] ℝ × (ι → ℝ))) := fun p => by
    have b1 : ∀ᶠ y in 𝓝 (𝒦.pt p), ∀ i, y ∉ 𝓁.Υ i := eventually_all.2 fun i => (𝓁.Υ i).finite_toSet.isClosed.isOpen_compl.mem_nhds (𝒦.anchor p i)
    have b2 : ∀ᶠ y in 𝓝 (𝒦.pt p), (y ∈ 𝓁.cyl ↔ 𝒦.pt p ∈ 𝓁.cyl) := by
      by_cases hp : 𝒦.pt p ∈ 𝓁.cyl
      · filter_upwards [𝓁.cyl_clopen.isOpen.mem_nhds hp] with y hy using iff_of_true hy hp
      · filter_upwards [𝓁.cyl_clopen.compl.isOpen.mem_nhds hp] with y hy using iff_of_false hy hp
    have b3 : ∀ᶠ y in 𝓝 (𝒦.pt p), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (ambMap Φ a u) y := (EndSystem.eventually_notMem (𝒦.off p)).mono fun y hy =>
      (h.smooth y hy).1.prodMk_space (smooth_emb 𝒜 (h.smooth y hy).2)
    filter_upwards [EndSystem.eventually_notMem (𝒦.off p), b1, b2, eventually_transversal b3 (𝒦.L p) (ht p)] with y a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  have h3 := h1.and ((eventually_holFields hZ hol).and (eventually_all.2 fun p => (c p).eventually (h2 p)))
  rw [nhds_pi] at h3
  obtain ⟨S, -, U, hU, hS⟩ := Filter.mem_pi.1 h3
  choose y hy hyG using fun p => exists_mem_notMem (hU p) hG
  obtain ⟨a1, a2, a3⟩ := hS fun p _ => hy p
  exact ⟨⟨y, a1, fun p => (a3 p).1, fun p => (a3 p).2.1, 𝒦.L, fun p hp => 𝒦.inv p fun h' => hp ((a3 p).2.2.1.2 h')⟩, hyG, a2, fun p => (a3 p).2.2.2⟩

/-! ## 2. The comparison -/

variable [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)]
  [∀ p, CompleteSpace (N₁ p)] {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)] [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] (𝒦₁ : PointCon 𝓁 ι P₁ N₁) (𝒦₂ : PointCon 𝓁 ι P₂ N₂)
  {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]

/-- **The orientation of a floor does not depend on the points with constraints.** There is an isomorphism `Θ : {e₁ = 0} ≃ {e₂ = 0}` for which `Θ x` is obtained from `x` by moving points; `Θ x` is the only element of `{e₂ = 0}` with this property. `Θ`
intertwines the operators up to a compact operator (exactly, if the map is holomorphic), and takes the orientation for `P₁` to the one for `P₂`, for every orientation `o` of `D`. -/
theorem floorOr_compare [Nonempty X.S] (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂)
    (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₀ hℓ m V₂) X₂) :
    ∃ (Θ : X₁ ≃L[ℝ] X₂) (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m)) (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m))),
      (IsHolAmb W 𝒜 a u → ∀ x, (c₂.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₂ hW₂) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((c₁.op (varCol 𝒜 h ho D₀ hℓ m 𝒱₁ hW₁) (floorMapOp 𝒜 h ho D₀ hℓ m)).1 x)) ∧
      (∀ x y, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl x) (c₂.incl y) ↔ y = Θ x) ∧
      ∀ o : Or (floorMapOp 𝒜 h ho D₀ hℓ m), glue hΘ (floorOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ o) = floorOr 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ o := by
  -- a third set of points, disjoint from both
  obtain ⟨𝒦₃, g1, hol₃, ht₃⟩ := 𝒦₁.exists_near 𝒜 h hZ₀ (hZ₁ ▸ hol₁) ht₁ ((hZ₀.union (finite_range 𝒦₁.pt)).union (finite_range 𝒦₂.pt))
  have hP₃ : ∀ p, 𝒦₃.pt p ∉ Z₀ := fun p hp => g1 p (Or.inl (Or.inl hp))
  have hW₃ : W.pts ⊆ Z₀ ∪ range 𝒦₃.pt := hW.trans subset_union_left
  obtain ⟨d, ⟨𝒱₃⟩⟩ := exists_domainVar (X := X) (hZ₀.union (finite_range 𝒦₃.pt))
  obtain ⟨c₃, -⟩ := ConstraintCut.exists_ofKer (𝒦₃.conV_surjective (V := EuclideanSpace ℝ (Fin d)) 𝒜 h D₀ hℓ m ht₃)
  obtain ⟨Θ₁, hΘ₁, x₁, m₁, r₁⟩ := floorOr_compare_disjoint 𝒜 h ho D₀ hℓ m 𝒦₁ 𝒦₃ 𝒱₁ 𝒱₃ hZ₀ hW hZ₁ rfl hP₁ hP₃ (fun p p' h' => g1 p' (Or.inl (Or.inr ⟨p, h'⟩))) hol₁ hol₃ ht₁ ht₃ hW₁ hW₃ c₁ c₃
  obtain ⟨Θ₂, hΘ₂, x₂, m₂, r₂⟩ := floorOr_compare_disjoint 𝒜 h ho D₀ hℓ m 𝒦₃ 𝒦₂ 𝒱₃ 𝒱₂ hZ₀ hW rfl hZ₂ hP₃ hP₂ (fun p p' h' => g1 p (Or.inr ⟨p', h'.symm⟩)) hol₃ hol₂ ht₃ ht₂ hW₃ hW₂ c₃ c₂
  have hm : ∀ x, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl x) (c₂.incl ((Θ₁.trans Θ₂) x)) := fun x => (m₁ x).trans (m₂ (Θ₁ x))
  refine ⟨Θ₁.trans Θ₂, near_comp hΘ₁ hΘ₂, fun hhol x => (x₂ hhol (Θ₁ x)).trans (x₁ hhol x), fun x y => ⟨fun hy => c₂.incl_injective ?_, fun hy => hy ▸ hm x⟩, fun o => ?_⟩
  · exact IsMoved.eq (𝓁 := 𝓁) (Z₀ := Z₀) ho 𝒦₂ hZ₂ hol₂ ht₂ (c₂.e_incl _) (c₂.e_incl _) (hy.sub (hm x))
  · rw [← r₂ o, ← r₁ o, glue_comp]

/-- **The same with the levels.** The isomorphism `Θ : {e₁ = 0, ℓ = 0} ≃ {e₂ = 0, ℓ = 0}` is the only one for which `Θ x` is obtained from `x` by moving points and by a shift of the floors. -/
theorem floorLevelOr_compare [Nonempty X.S] (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂)
    (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₀ hℓ m V₂) X₂) :
    ∃ (Θ : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ))
      (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ _) (floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).op (floorSplit 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op),
      (IsHolAmb W 𝒜 a u → ∀ x, (floorSplit 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).op.1 (Θ x) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).op.1 x)) ∧
      (∀ x y, (∃ r : I → ℝ, IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x))
        (c₂.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl y) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 r))) ↔ y = Θ x) ∧
      ∀ (τ : Or (zK (I → ℝ))) (o : Or (floorMapOp 𝒜 h ho D₀ hℓ m)),
        glue hΘ (floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ τ o) = floorLevelOr 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ ht₂ c₂ τ o := by
  obtain ⟨Θ, hΘ, h0, h1, h2⟩ := floorOr_compare 𝒜 h ho D₀ hℓ m 𝒦₁ 𝒦₂ 𝒱₁ 𝒱₂ hZ₀ hW hZ₁ hZ₂ hP₁ hP₂ hol₁ hol₂ ht₁ ht₂ hW₁ hW₂ c₁ c₂
  let d₁ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁
  let d₂ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂
  have s₁ : ∀ w, c₁.incl (d₁.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) := fun w => by
    have e : d₁.shift w = cutShift c₁ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₁ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦₁) _
  have s₂ : ∀ w, c₂.incl (d₂.shift w) = (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 w) := fun w => by
    have e : d₂.shift w = cutShift c₂ _ w := cutSplit_shift ..
    rw [e]; exact incl_cutShift c₂ _ (conV_shift 𝒜 h D₀ hℓ m 𝒦₂) _
  have hs : ∀ w, Θ (d₁.shift w) = d₂.shift w := fun w => ((h1 _ _).1 (by
    rw [s₁, s₂]
    exact isMoved_of_eq (by rw [map_zero, map_zero]) rfl)).symm
  -- the elements of `{e₂ = 0}` with a shift
  have hadd : ∀ y r, c₂.incl (d₂.incl y) + (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 r) = c₂.incl (d₂.incl y + d₂.shift r) := fun y r => by rw [map_add, s₂]
  refine ⟨d₁.trans d₂ Θ hs, near_trans d₁ d₂ Θ hΘ hs, fun hhol => d₁.trans_op d₂ Θ hs (h0 hhol), fun x y => ⟨?_, ?_⟩, fun τ o => ?_⟩
  · rintro ⟨r, hr⟩
    have e1 : d₂.incl y + d₂.shift r = Θ (d₁.incl x) := (h1 _ _).1 ((congrArg (IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl (d₁.incl x))) (hadd y r)).mp hr)
    have e2 : d₁.trans d₂ Θ hs x = (d₂.toE (Θ (d₁.incl x))).2 := rfl
    rw [e2, ← e1, map_add, d₂.toE_incl, d₂.toE_shift]
    exact (add_zero y).symm
  · rintro rfl
    refine ⟨(d₂.toE (Θ (d₁.incl x))).1, ?_⟩
    have e1 : d₂.incl (d₁.trans d₂ Θ hs x) + d₂.shift (d₂.toE (Θ (d₁.incl x))).1 = Θ (d₁.incl x) := (add_comm _ _).trans (d₂.shift_add_incl (Θ (d₁.incl x)))
    exact (congrArg (IsMoved (𝓁 := 𝓁) 𝒜 h D₀ hℓ m 𝒱₂ 𝒱₁ Z₀ (c₁.incl (d₁.incl x))) (hadd _ _)).mpr ((h1 _ _).2 e1)
  · have e := levelOr_near d₁ d₂ Θ hΘ hs τ (floorOr 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ ht₁ c₁ o)
    rw [h2] at e
    exact e

end SFT
