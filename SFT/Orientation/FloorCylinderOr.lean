import SFT.Orientation.OnePointCylinders
import SFT.Orientation.FaceCentreRead

/-!
# The orientation of a floor with trivial cylinders

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The floor has any number of constraint points, at least one on every trivial cylinder. All points off the trivial cylinders and one point on each of them are kept (`PointCon.exists_onePoint`). By `floorSurfOr_indep` the orientation of the floor is the one with these points, and by `glue_floorLevelOr_curveCylinders` it is the orientation of the curves of the floor times `1 ⊗ 1*`, up to a Koszul sign.

* `cylConV_surjective`: the constraints on the trivial cylinders are onto.
* `exists_isCylUnion_sub`: the cylinders with the points which are kept satisfy `IsCylUnion`.
* `exists_cylinderChoice`: all choices exist. `perm_curveCylinders`: the order of the punctures.
* **`exists_glue_floorSurfOr_cylinders`**: the statement for a floor.
* `exists_glue_of_conj`: the same operator with another splitting of the shifts. `exists_glue_noCylinder`: a floor without trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

namespace Orientation

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

/-- **Two names of one operator**: an isomorphism for `T` is one for `S`, if `S = T` as maps, with the same effect on orientations. -/
theorem exists_glue_of_conj {S T : FredholmOp E F} {U : FredholmOp E' F'} {A : E ≃L[ℝ] E'} {G : F ≃L[ℝ] F'} (n : Orientation.Near A G T U) (k : ∀ y, S.1 (ContinuousLinearEquiv.refl ℝ E y) = ContinuousLinearEquiv.refl ℝ F (T.1 y)) :
    ∃ n' : Orientation.Near A G S U, ∀ r, glue n' (conjOr (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) k r) = glue n r := by
  obtain rfl : S = T := Subtype.ext (ContinuousLinearMap.ext k)
  exact ⟨n, fun r => congrArg _ (conjOr_refl k r)⟩

/-- **Without trivial cylinders** the second factor is `0 → 0`. -/
theorem exists_glue_noCylinder {T : FredholmOp E F} (r : Or T) :
    ∃ (n : Orientation.Near (inlEquiv E PUnit.{1}) (inlEquiv F PUnit.{1}) T (Orientation.prodOp T (zK PUnit.{1}))) (hI : IsIso (zK PUnit.{1})), glue n r = sgn 0 (sumRay r (unitOr hI)) :=
  ⟨near_of_eq fun _ => rfl, ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩, (glue_inlEquiv _ _ r).trans (sgn_of_even Even.zero _).symm⟩

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ]

attribute [local instance] Classical.propDecidable

/-! ## 1. The constraints on the trivial cylinders -/

section Onto

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  (κ : (∀ i, V' i) ≃L[ℝ] V) {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N)

include κ ho in
/-- **The constraints on the trivial cylinders are onto.** -/
theorem cylConV_surjective [DecidableEq K] (ht : 𝒦.IsTransversal Φ a u) : Surjective (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) := fun t => by
  obtain ⟨y, hy⟩ := 𝒦.conV_surjective (V := V) 𝒜 h D₀ hℓ m ht (conPair 𝒰 𝒦 N (0, t))
  let s := 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y.2
  obtain ⟨w, hw⟩ := (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ).surjective (y - (0, floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s))
  have h1 : 𝒦.conV 𝒜 h D₀ hℓ m V (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w) = conPair 𝒰 𝒦 N (0, t) := by
    rw [hw, map_sub, conV_shift, sub_zero, hy]
  have h2 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 = 0 := by
    rw [hw]
    change 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (y.2 - floorShiftMap 𝒜 h D₀ hℓ m 𝓁 s) = 0
    rw [map_sub, lev_floorShift, sub_self]
  exact ⟨w.2, funext fun q => (con_pairS_false 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 w h2 q).symm.trans ((congrFun h1 q.1).trans (conPair_false 𝒰 𝒦 (0, t) q))⟩

end Onto

/-! ## 2. The cylinders with the points which are kept -/

section Cyl

variable {a : X.S → ℝ} {u : X.S → Q} {𝒪 : OrbitData W J a u} {K : Type} [Fintype K] {𝓁 : FloorLevels W K} {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N}

/-- **The trivial cylinders, with the points which are kept**, are numbered by these points. `R` is any other property of the pairs of ends. -/
theorem exists_isCylUnion_sub {s : P → Prop} (hs : ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y) {R : W.Γ → W.Γ → Prop} (hC : ∀ y ∈ 𝓁.cyl, ∃ p n' : W.Γ, y ∈ connectedComponent p.1 ∧ 𝒪.IsCylOf p n' ∧ R p n') :
    ∃ pp nn : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ, IsCylUnion (𝓁.cylPart.orbits 𝒪 false) pp nn ((𝒦.sub s).ptAt 𝓁.cylPart false) ∧
      ∀ q, 𝒪.IsCylOf (Partition.IsSplit.pt 𝓁.cylPart false (pp q)) (Partition.IsSplit.pt 𝓁.cylPart false (nn q)) ∧ R (Partition.IsSplit.pt 𝓁.cylPart false (pp q)) (Partition.IsSplit.pt 𝓁.cylPart false (nn q)) ∧ (𝒦.sub s).pt q.1 ∈ connectedComponent (Partition.IsSplit.pt 𝓁.cylPart false (pp q)).1 := by
  have hm : ∀ q : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false}, (𝒦.sub s).pt q.1 ∈ 𝓁.cyl := fun q => 𝓁.mem_cylPart_false.1 q.2
  choose p n' h1 h2 h3 using fun q => hC _ (hm q)
  have hU : ∀ q x, x ∈ connectedComponent (p q).1 → x ∈ 𝓁.cylPart.U false := fun q x hx => 𝓁.mem_cylPart_false.2 (𝓁.cyl_clopen.connectedComponent_subset (hm q) (connectedComponent_eq (h1 q) ▸ hx))
  choose p₁ e1 using fun q => exists_pval (hU := 𝓁.cylPart.closed false) (hU q _ mem_connectedComponent)
  choose n₁ e2 using fun q => exists_pval (hU := 𝓁.cylPart.closed false) (hU q _ (h2 q).neg)
  let pp : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ := fun q => ⟨p₁ q, show pval _ (p₁ q) ∈ W.Γ from (e1 q).symm ▸ (p q).2⟩
  let nn : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ := fun q => ⟨n₁ q, show pval _ (n₁ q) ∈ W.Γ from (e2 q).symm ▸ (n' q).2⟩
  have g1 : ∀ q, Partition.IsSplit.pt 𝓁.cylPart false (pp q) = p q := fun q => Subtype.ext (e1 q)
  have g2 : ∀ q, Partition.IsSplit.pt 𝓁.cylPart false (nn q) = n' q := fun q => Subtype.ext (e2 q)
  refine ⟨pp, nn, isCylUnion_of_isCylOf (p := p) (n' := n') (z := fun q => (𝒦.sub s).pt q.1) 𝓁.cylPart h2 (fun x hx => ?_) (fun q q' h' => ?_) h1 (fun q => (𝒦.sub s).off q.1) e1 e2 fun q => (𝒦.sub s).val_ptAt false q, fun q => ⟨by rw [g1, g2]; exact h2 q, by rw [g1, g2]; exact h3 q, by rw [g1]; exact h1 q⟩⟩
  · have hx' := 𝓁.mem_cylPart_false.1 hx
    obtain ⟨r, ⟨k1, k2⟩, -⟩ := hs x hx'
    let q : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} := ⟨⟨r, k1⟩, 𝓁.mem_cylPart_false.2 (𝓁.cyl_clopen.connectedComponent_subset hx' k2)⟩
    refine ⟨q, ?_⟩
    rw [connectedComponent_eq (h1 q)]
    exact (connectedComponent_eq k2).subset mem_connectedComponent
  · have e : connectedComponent ((𝒦.sub s).pt q'.1) = connectedComponent ((𝒦.sub s).pt q.1) := by rw [← connectedComponent_eq (h1 q'), ← connectedComponent_eq h', connectedComponent_eq (h1 q)]
    obtain ⟨r, -, k⟩ := hs _ (hm q)
    exact Subtype.ext (Subtype.ext ((k _ ⟨q.1.2, mem_connectedComponent⟩).trans (k _ ⟨q'.1.2, e ▸ mem_connectedComponent⟩).symm))

/-- **All choices exist**: the points which are kept, variations which are divided and `0` on the trivial cylinders, and the numbering of the cylinders. -/
theorem exists_cylinderChoice [Nonempty K] [Finite P] {𝒦 : PointCon 𝓁 ι P N} (hne : 𝓁.cyl.Nonempty) {Z₀ : Set X.S} (hZ₀ : Z₀.Finite) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hsc : ∀ y ∈ 𝓁.cyl, SimplyConnectedSpace (connectedComponent y) ∧ (Z₀ ∩ connectedComponent y).ncard = 2)
    (hpt : ∀ y ∈ 𝓁.cyl, ∃ p, 𝒦.pt p ∈ connectedComponent y) {R : W.Γ → W.Γ → Prop} (hC : ∀ y ∈ 𝓁.cyl, ∃ p n' : W.Γ, y ∈ connectedComponent p.1 ∧ 𝒪.IsCylOf p n' ∧ R p n') :
    ∃ s : P → Prop, (∀ p, 𝒦.pt p ∉ 𝓁.cyl → s p) ∧ (∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y) ∧ Nonempty (∀ i, (𝓁.cylPart.surf i).S) ∧
      (∃ (d : ℕ) (𝒱 : DomainVar X.j (Z₀ ∪ range (𝒦.sub s).pt) (EuclideanSpace ℝ (Fin d))), 𝒱.IsDivided 𝓁.cylPart ∧ Subsingleton (𝒱.partV 𝓁.cylPart false)) ∧
      ∃ pp nn : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ, IsCylUnion (𝓁.cylPart.orbits 𝒪 false) pp nn ((𝒦.sub s).ptAt 𝓁.cylPart false) ∧
        ∀ q, 𝒪.IsCylOf (Partition.IsSplit.pt 𝓁.cylPart false (pp q)) (Partition.IsSplit.pt 𝓁.cylPart false (nn q)) ∧ R (Partition.IsSplit.pt 𝓁.cylPart false (pp q)) (Partition.IsSplit.pt 𝓁.cylPart false (nn q)) ∧ (𝒦.sub s).pt q.1 ∈ connectedComponent (Partition.IsSplit.pt 𝓁.cylPart false (pp q)).1 := by
  obtain ⟨y₀, hy₀⟩ := hne
  have : Nonempty X.S := ⟨y₀⟩
  obtain ⟨s, h1, h2⟩ := 𝒦.exists_onePoint hpt
  obtain ⟨x₀, hx₀⟩ := 𝓁.nonempty (Classical.arbitrary K)
  refine ⟨s, h1, h2, ⟨fun i => ?_⟩, exists_domainVar_cyl 𝓁 (hZ₀.union (finite_range _)) (isThreePt_sub h2 hP hsc), exists_isCylUnion_sub h2 hC⟩
  cases i
  · exact (exists_pval (hU := 𝓁.cylPart.closed false) (𝓁.mem_cylPart_false.2 hy₀)).choose
  · exact (exists_pval (hU := 𝓁.cylPart.closed true) (𝓁.anchor_cylPart _ _ hx₀)).choose

omit [Fintype W.Γ] in
/-- **The order (punctures of the curves, pairs of the ends of the cylinders)** is an order of all punctures. -/
theorem perm_curveCylinders {𝒰 : W.Partition Bool} {l₀ : List W.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) {lA : List (𝒰.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) {C : Type} {pp nn : C → (𝒰.sys false).Γ} {z : C → (𝒰.surf false).S}
    (hC : IsCylUnion (𝒰.orbits 𝒪 false) pp nn z) {lC : List C} (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) : (lA.map (Partition.IsSplit.pt 𝒰 true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝒰 false)).Perm l₀ := by
  have hi : ∀ i, Injective (Partition.IsSplit.pt 𝒰 i) := fun i x y e => Subtype.ext (pval_injective (hU := 𝒰.closed i) (congrArg (fun w : W.Γ => w.1) e))
  have d1 : ∀ q q', pp q = pp q' → q = q' := fun q q' e => hC.disj q q' (e ▸ mem_connectedComponent)
  have d2 : ∀ q q', pp q ≠ nn q' := fun q q' e => by
    obtain rfl := hC.disj q' q (e ▸ hC.neg q')
    exact hC.ne _ e
  have d3 : ∀ q q', nn q = nn q' → q = q' := fun q q' e => hC.disj q q' (by
    rw [connectedComponent_eq (hC.neg q), e, ← connectedComponent_eq (hC.neg q')]; exact mem_connectedComponent)
  have hP : (pairList pp nn lC).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun q _ => by simpa using hC.ne q, hn.imp fun {q q'} hq => ?_⟩
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    exacts [hq (d1 _ _ h), d2 _ _ h, d2 _ _ h.symm, hq (d3 _ _ h)]
  refine (List.perm_ext_iff_of_nodup (List.Nodup.append (hA.map (hi _)) (hP.map (hi _)) ?_) hl).2 fun x => ⟨fun _ => hl' x, fun _ => ?_⟩
  · intro x hx hx'
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', -, e⟩ := List.mem_map.1 hx'
    have h1 : 𝒰.val true y.1 ∈ 𝒰.U true := pval_mem y.1
    have h2 : 𝒰.val true y.1 ∈ 𝒰.U false := by
      have e' : 𝒰.val false y'.1 = 𝒰.val true y.1 := congrArg (fun w : W.Γ => w.1) e
      rw [← e']; exact pval_mem y'.1
    exact Bool.noConfusion ((𝒰.cover _).unique h1 h2)
  · obtain ⟨i, hx, -⟩ := 𝒰.cover x.1
    obtain ⟨y, hy⟩ := exists_pval (hU := 𝒰.closed i) hx
    have hy' : pval (𝒰.closed i) y ∈ W.Γ := hy.symm ▸ x.2
    refine List.mem_append.2 ?_
    cases i
    · refine Or.inr (List.mem_map.2 ⟨⟨y, hy'⟩, ?_, Subtype.ext hy⟩)
      obtain ⟨q, hq⟩ := hC.pts y (Or.inl hy')
      exact List.mem_flatMap.2 ⟨q, hm q, by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq.imp (fun h => Subtype.ext h) fun h => Subtype.ext h⟩
    · exact Or.inl (List.mem_map.2 ⟨⟨y, hy'⟩, hA' _, Subtype.ext hy⟩)

end Cyl

/-! ## 3. The orientation -/

section Floor

variable (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {𝒪 : OrbitData W J a u} (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m) [DecidableEq W.Γ]
  {K : Type} [Fintype K] [DecidableEq K] {𝓁 : FloorLevels W K} [∀ i, Fintype (𝓁.cylPart.sys i).Γ] [∀ i, DecidableEq (𝓁.cylPart.sys i).Γ] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]
  {𝒦 : PointCon 𝓁 ι P N} {Z₀ Z : Set X.S} {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar X.j Z V₁) (hW₁ : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V₁) X₁) (τ : Or (zK (K → ℝ)))
  -- the points which are kept, and variations which are divided and `0` on the trivial cylinders
  {s : P → Prop} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j (Z₀ ∪ range (𝒦.sub s).pt) V) (hd : 𝒱.IsDivided 𝓁.cylPart) (p : ∀ i, (𝓁.cylPart.surf i).S) (hW : W.pts ⊆ Z₀)
  {X₂ X₃ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃]
  (c₂ : ConstraintCut (((𝒦.sub s).onPart 𝓁.anchor_cylPart).conV 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) hℓ m (𝒱.partV 𝓁.cylPart true)) X₂) (c₃ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝓁.cylPart (fun i => 𝒱.partV 𝓁.cylPart i) (𝒦.sub s)) X₃)
  {l₀ : List W.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) {lA : List (𝓁.cylPart.sys true).Γ} (hA : lA.Nodup) (hA' : ∀ x, x ∈ lA) {pp nn : {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false} → (𝓁.cylPart.sys false).Γ} {lC : List {q // (𝒦.sub s).pt q ∈ 𝓁.cylPart.U false}}

set_option maxHeartbeats 4000000 in
/-- **The orientation of a floor and of its curves and trivial cylinders**, for any number of constraint points. `S₀` is the operator of the floor, possibly with another splitting of the shifts, for example the one of `floorSurfOr_csts`. In coordinates `A`, `G`, for which `A x` is related to `x`, the orientation of the floor is the one of the curves times `1 ⊗ 1*`, up to the Koszul sign for the order (punctures of the curves, pairs of the ends of the cylinders). -/
theorem exists_glue_floorSurfOr_cylinders [Nonempty X.S] [Subsingleton (𝒱.partV 𝓁.cylPart false)] (hZ₀ : Z₀.Finite) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hol : holFields X.j Z = ⊥)
    (hsc : ∀ y ∈ 𝓁.cyl, SimplyConnectedSpace (connectedComponent y) ∧ (Z₀ ∩ connectedComponent y).ncard = 2) (hs : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → s p) (hs' : ∀ y ∈ 𝓁.cyl, ∃! p, s p ∧ 𝒦.pt p ∈ connectedComponent y)
    {S₀ : FredholmOp (LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] K → ℝ)) ((mapBundle 𝒜 h).sp ℓ hℓ m)} (k : ∀ y, S₀.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).op.1 y))
    (hC : IsCylUnion (𝓁.cylPart.orbits 𝒪 false) pp nn ((𝒦.sub s).ptAt 𝓁.cylPart false)) (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) (hp : (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)).Perm l₀) :
    ∃ (A : _ ≃L[ℝ] (_ × X₃)) (G : _ ≃L[ℝ] _) (nA : Orientation.Near A G S₀
        (Orientation.prodOp (floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds (𝓁.cylPart.choice D₀ true) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) ((𝒦.sub s).onPart 𝓁.anchor_cylPart) (pts_part 𝓁.cylPart (hW.trans subset_union_left) true) c₂).op
          (c₃.op (varCol 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) false) (pts_part 𝓁.cylPart (hW.trans subset_union_left) false))
            (floorMapOp 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m))))
      (hI : IsIso (c₃.op (varCol 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) false) (pts_part 𝓁.cylPart (hW.trans subset_union_left) false))
            (floorMapOp 𝒜 (𝓁.cylPart.restr_map h false) (𝓁.cylPart.orbits 𝒪 false).hasOrbitEnds (𝓁.cylPart.choice D₀ false) hℓ m)))
      (ku : ℕ), (ku : ZMod 2) = Weyl.koszulExp (ptPr 𝒪 𝔉) l₀ (lA.map (Partition.IsSplit.pt 𝓁.cylPart true) ++ (pairList pp nn lC).map (Partition.IsSplit.pt 𝓁.cylPart false)) ∧
      (∀ x, IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x))
        (pairS 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart (DomainVar.partE hd) (c₂.incl ((floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds (𝓁.cylPart.choice D₀ true) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) ((𝒦.sub s).onPart 𝓁.anchor_cylPart) (pts_part 𝓁.cylPart (hW.trans subset_union_left) true) c₂).incl (A x).1), c₃.incl (A x).2)) 1) ∧
      (∀ f, G f = ((isSplit_map 𝒜 h 𝓁.cylPart).formU hℓ m).symm f) ∧
      glue nA (conjOr (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) k (floorSurfOr 𝒜 h D₀ hℓ m 𝒱₁ 𝒦 hW₁ ht c τ hU hl hl')) =
        sgn ku
          (sumRay (floorSurfOr 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) ((𝒦.sub s).onPart 𝓁.anchor_cylPart) (pts_part 𝓁.cylPart (hW.trans subset_union_left) true)
            ((𝒦.sub s).isTransversal_onPart 𝓁.cylPart 𝒜 h 𝓁.anchor_cylPart fun p => ht p.1) c₂ τ (hU.part true) hA hA') (unitOr hI)) := by
  have ht' : (𝒦.sub s).IsTransversal Φ a u := fun p => ht p.1
  have hW' : W.pts ⊆ Z₀ ∪ range (𝒦.sub s).pt := hW.trans subset_union_left
  have hol' : holFields X.j (Z₀ ∪ range (𝒦.sub s).pt) = ⊥ := holFields_eq_bot_of_comp (isThreePt_sub hs' hP hsc) (fun x hx hx' => by
    rw [hZ] at hx
    rcases hx with hx | ⟨q, rfl⟩
    exacts [Or.inl hx, Or.inr ⟨⟨q, hs q hx'⟩, rfl⟩]) hol
  obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer ((𝒦.sub s).conV_surjective (V := V) 𝒜 h D₀ hℓ m ht')
  obtain ⟨Θ, hΘ, r1, r2⟩ := floorSurfOr_indep 𝒜 h hℓ m (D₀ := D₀) (D₁ := D₀) (𝓁 := 𝓁) (𝓁' := 𝓁) rfl rfl 𝒱₁ 𝒱 hW₁ hW' ht ht' c c' τ hU hl hl' hZ₀ hW hZ rfl hP (fun p => hP p.1) hol hol'
  obtain ⟨hI, e⟩ := glue_floorLevelOr_curveCylinders 𝒜 h D₀ hℓ m hU 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) hW' (𝒦.sub s) 𝓁.anchor_cylPart hA hA' hl hl' hp ht' hC hn hm c' c₂ c₃ τ
  have n₂ := near_curveCylinders 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) hW' (𝒦.sub s) 𝓁.anchor_cylPart c' c₂ c₃
  obtain ⟨nA, q⟩ := exists_glue_of_conj (hΘ.trans n₂) k
  refine ⟨_, _, nA, hI, _, ZMod.natCast_zmod_val _, fun x => ?_, fun f => rfl, (q _).trans ?_⟩
  · refine (congrArg (fun w => IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱₁ 𝒱 𝓁 (c.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱₁ 𝒦 hW₁ c).incl x)) w 1) ?_).mp (r1 x)
    have i1 : ∀ y, (floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 (𝒦.sub s) hW' c').incl y = y := fun y => (congrArg (· + y.1) (map_zero (cutShift c' (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
    have i2 : ∀ y, (floorSplit 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.orbits 𝒪 true).hasOrbitEnds (𝓁.cylPart.choice D₀ true) hℓ m (DomainVar.restr 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) true) ((𝒦.sub s).onPart 𝓁.anchor_cylPart) (pts_part 𝓁.cylPart hW' true) c₂).incl y = y :=
      fun y => (congrArg (· + y.1) (map_zero (cutShift c₂ (floorShiftMap 𝒜 (𝓁.cylPart.restr_map h true) (𝓁.cylPart.choice D₀ true) hℓ m (𝓁.onPart 𝓁.anchor_cylPart))))).trans (zero_add _)
    rw [i1, i2]
    exact ((jointPair_floor 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝓁.cylPart p 𝒱 (DomainVar.partE hd) (DomainVar.partE_val hd) hW' (𝒦.sub s) 𝓁.anchor_cylPart).incl_iso c' c₂ c₃ (Θ x)).symm
  · exact (glue_glue hΘ n₂ (hΘ.trans n₂) _).symm.trans ((congrArg (glue n₂) r2).trans e)

end Floor

end SFT
