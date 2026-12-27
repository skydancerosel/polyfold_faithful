import SFT.Orientation.CylinderMarker

/-!
# Several trivial cylinders

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A surface all of whose components are trivial cylinders, with one constraint point on each component. Over a bad orbit the markers at the two punctures of a cylinder lie on one line `t = const`; over a good orbit they are arbitrary. For the order of the punctures in which the two punctures of every cylinder stand next to each other, the positive one first, the orientation of the operator on the kernel of the constraints is `1 ⊗ 1*`. The order of the
cylinders does not matter, since the two ends of a cylinder have the same parity.

* `IsCylUnion`: the hypotheses. `IsCylUnion.restr`: they pass to a part of the surface.
* **`IsCylUnion.exists_constrOr_eq_unitOr`**: the statement.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Components and coordinates of a part of a surface -/

namespace NodedSurface

variable {X : NodedSurface} {U : Opens X.S} {hU : IsClosed (U : Set X.S)}

/-- The components of a part of the surface. -/
theorem mem_connectedComponent_part {x y : (X.part U hU).S} : x ∈ connectedComponent y ↔ pval hU x ∈ connectedComponent (pval hU y) := by
  constructor
  · exact fun h => (continuous_pval (hU := hU)).mapsTo_connectedComponent y h
  · intro h
    have h1 : connectedComponent (pval hU y) ⊆ range (pval hU) := fun w hw => exists_pval (IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ (pval_mem y) hw)
    have h2 : IsPreconnected (pval hU ⁻¹' connectedComponent (pval hU y)) := isPreconnected_connectedComponent.preimage_of_isOpenMap pval_injective isOpenEmbedding_pval.isOpenMap h1
    exact h2.subset_connectedComponent (mem_connectedComponent (x := pval hU y)) h

theorem down_target {φ : OpenPartialHomeomorph X.S ℂ} {x : (X.part U hU).S} (ht : φ.target = univ) (hs : φ.source ⊆ U) : (down hU φ x).target = univ := eq_univ_of_forall fun w => by
  have h1 : φ.symm w ∈ φ.source := φ.map_target (ht ▸ mem_univ w)
  obtain ⟨y, hy⟩ := exists_pval (hU := hU) (hs h1)
  have h2 : y ∈ (down hU φ x).source := mem_down_source.2 (hy ▸ h1)
  have h3 : down hU φ x y = w := (congrArg φ hy).trans (φ.right_inv (ht ▸ mem_univ w))
  exact h3 ▸ (down hU φ x).map_source h2

/-- **Coordinates of a cylinder in a part of the surface.** -/
theorem IsCylCoord.down {z z' : (X.part U hU).S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord (pval hU z) (pval hU z') φ φ') (hz : pval hU z' ∈ connectedComponent (pval hU z)) (hne : z ≠ z') :
    (X.part U hU).IsCylCoord z z' (down hU φ z) (down hU φ' z') ∧ ∀ r, pval hU ((X.part U hU).polar (NodedSurface.down hU φ z) r) = X.polar φ r := by
  have hcc : connectedComponent (pval hU z) ⊆ U := IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ (pval_mem z)
  have hne' : pval hU z ≠ pval hU z' := fun e => hne (pval_injective e)
  have t1 : (NodedSurface.down hU φ z).target = univ := down_target h.target fun w hw => hcc (h.source ▸ hw).1
  have t2 : (NodedSurface.down hU φ' z').target = univ := down_target h.target' fun w hw => hcc ((h.source' hz hne').subset hw).1
  refine ⟨⟨isHolChart_down h.pos, isHolChart_down h.neg, t1, t2, Set.ext fun y => ?_, fun w hw => pval_injective ?_⟩, fun r => down_symm (t1 ▸ mem_univ _)⟩
  · rw [mem_down_source, h.source, mem_diff, mem_diff, mem_connectedComponent_part, mem_singleton_iff, mem_singleton_iff, pval_injective.eq_iff]
  · rw [down_symm (t2 ▸ mem_univ _), down_symm (t1 ▸ mem_univ _), h.inv w hw]

end NodedSurface

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-! ## 2. The hypotheses -/

section Def

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q}

/-- **The condition passes to a part of the surface.** -/
theorem OrbitData.IsAligned.restr {I : Type} [Fintype I] (𝒰 : W.Partition I) {𝒪 : OrbitData W J a u} {p n' : W.Γ} (h : 𝒪.IsAligned p n') {i : I} {p₁ n₁ : (𝒰.sys i).Γ} (e1 : Partition.IsSplit.pt 𝒰 i p₁ = p) (e2 : Partition.IsSplit.pt 𝒰 i n₁ = n')
    (hn : n'.1 ∈ connectedComponent p.1) (hne : p₁ ≠ n₁) : (𝒰.orbits 𝒪 i).IsAligned p₁ n₁ := by
  subst e1 e2
  obtain ⟨φ, φ', hc, ϑ, ⟨r, hr, h1⟩, ⟨r', hr', h2⟩⟩ := h
  obtain ⟨k1, -⟩ := NodedSurface.IsCylCoord.down (hU := 𝒰.closed i) hc hn fun e => hne (Subtype.ext e)
  refine ⟨_, _, k1, ϑ, ⟨r, hr, Eq.trans ?_ h1⟩, ⟨r', hr', Eq.trans ?_ h2⟩⟩
  · refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun w => ?_)
    exact congrArg (𝒪.φ (Partition.IsSplit.pt 𝒰 i p₁)) (down_symm (k1.target ▸ mem_univ w))
  · refine congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun w => ?_)
    exact congrArg (𝒪.φ (Partition.IsSplit.pt 𝒰 i n₁)) (down_symm (k1.target' ▸ mem_univ w))

/-- **Every component of the surface is a trivial cylinder, with one constraint point; over a bad orbit the two markers are aligned.** The components are numbered by `C`; the cylinder `q` has the positive puncture `p q`, the negative puncture `n' q` and the point `z q`. In some coordinates `φ`, `1/φ` it is `(T s + c, γ (k t))`. The data `𝒪` at the punctures may
have other coordinates. -/
structure IsCylUnion (𝒪 : OrbitData W J a u) {C : Type} (p n' : C → W.Γ) (z : C → X.S) : Prop where
  cover : ∀ x, ∃ q, x ∈ connectedComponent (p q).1
  disj : ∀ q q', (p q').1 ∈ connectedComponent (p q).1 → q = q'
  pts : ∀ y ∈ W.pts, ∃ q, y = (p q).1 ∨ y = (n' q).1
  ne : ∀ q, p q ≠ n' q
  neg : ∀ q, (n' q).1 ∈ connectedComponent (p q).1
  cyl : ∀ q, ∃ φ φ', X.IsCylCoord (p q).1 (n' q).1 φ φ' ∧ ∃ γ ∈ (𝒪.P (p q)).reps, ∃ c : ℝ, ∀ r : ℝ × ℝ, a (X.polar φ r) = (𝒪.P (p q)).T * r.1 + c ∧ u (X.polar φ r) = γ.1 (((𝒪.P (p q)).k * r.2 : ℝ) : S¹)
  weight : ∀ q m, W.w m (p q).1 = W.w m (n' q).1
  mark : ∀ q, IsBad H (𝒪.P (p q)) → 𝒪.IsAligned (p q) (n' q)
  mem : ∀ q, z q ∈ connectedComponent (p q).1
  off : ∀ q, z q ∉ W.pts

/-- The list of the punctures: the positive and the negative puncture of the first cylinder, those of the second one, and so on. -/
def pairList {C G : Type} (p n' : C → G) (l : List C) : List G := l.flatMap fun q => [p q, n' q]

theorem pairList_map {C C' G : Type} (p n' : C → G) (f : C' → C) (l : List C') : pairList p n' (l.map f) = pairList (fun q => p (f q)) (fun q => n' (f q)) l := by
  rw [pairList, List.flatMap_map]; rfl

theorem map_pairList {C G G' : Type} (p n' : C → G) (g : G → G') (l : List C) : (pairList p n' l).map g = pairList (fun q => g (p q)) (fun q => g (n' q)) l := by
  rw [pairList, List.map_flatMap]; rfl

variable {𝒪 : OrbitData W J a u} {C : Type} {p n' : C → W.Γ} {z : C → X.S}

theorem IsCylUnion.eq_of_mem (hC : IsCylUnion 𝒪 p n' z) {q q' : C} {x : X.S} (h : x ∈ connectedComponent (p q).1) (h' : x ∈ connectedComponent (p q').1) : q = q' :=
  hC.disj q q' (((connectedComponent_eq h).trans (connectedComponent_eq h').symm) ▸ mem_connectedComponent)

theorem IsCylUnion.injective_pt (hC : IsCylUnion 𝒪 p n' z) : Injective z := fun q q' e => hC.eq_of_mem (hC.mem q) (e ▸ hC.mem q')

/-- The cylinders may be numbered in another way. -/
theorem IsCylUnion.reindex (hC : IsCylUnion 𝒪 p n' z) {C' : Type} (f : C' ≃ C) : IsCylUnion 𝒪 (fun q => p (f q)) (fun q => n' (f q)) fun q => z (f q) where
  cover x := by
    obtain ⟨q, hq⟩ := hC.cover x
    exact ⟨f.symm q, by rw [f.apply_symm_apply]; exact hq⟩
  disj q q' h := f.injective (hC.disj _ _ h)
  pts y hy := by
    obtain ⟨q, hq⟩ := hC.pts y hy
    exact ⟨f.symm q, by rw [f.apply_symm_apply]; exact hq⟩
  ne _ := hC.ne _
  neg _ := hC.neg _
  cyl _ := hC.cyl _
  weight _ := hC.weight _
  mark _ := hC.mark _
  mem _ := hC.mem _
  off _ := hC.off _

variable {I : Type} [Fintype I] (𝒰 : W.Partition I)

/-- **The hypotheses pass to a part of the surface.** -/
theorem IsCylUnion.restr (hC : IsCylUnion 𝒪 p n' z) {i : I} {C' : Type} {f : C' → C} (hf : Injective f) {p₁ n₁ : C' → (𝒰.sys i).Γ} {z₁ : C' → (𝒰.surf i).S} (e1 : ∀ q, 𝒰.val i (p₁ q).1 = (p (f q)).1) (e2 : ∀ q, 𝒰.val i (n₁ q).1 = (n' (f q)).1)
    (e3 : ∀ q, 𝒰.val i (z₁ q) = z (f q)) (hs : ∀ q, (p q).1 ∈ 𝒰.U i → ∃ q', f q' = q) : IsCylUnion (𝒰.orbits 𝒪 i) p₁ n₁ z₁ := by
  have g1 : ∀ q, Partition.IsSplit.pt 𝒰 i (p₁ q) = p (f q) := fun q => Subtype.ext (e1 q)
  have gP : ∀ q, (𝒰.orbits 𝒪 i).P (p₁ q) = 𝒪.P (p (f q)) := fun q => congrArg 𝒪.P (g1 q)
  have hne : ∀ q, p₁ q ≠ n₁ q := fun q e => hC.ne (f q) (Subtype.ext ((e1 q).symm.trans ((congrArg (fun x : (𝒰.sys i).Γ => 𝒰.val i x.1) e).trans (e2 q))))
  have hU : ∀ x q, x ∈ connectedComponent (p q).1 → x ∈ 𝒰.U i → ∃ q', f q' = q := fun x q hx hx' => hs q (IsClopen.connectedComponent_subset ⟨𝒰.closed i, (𝒰.U i).isOpen⟩ hx' (connectedComponent_eq hx ▸ mem_connectedComponent))
  have hcc : ∀ x y : (𝒰.surf i).S, x ∈ connectedComponent y ↔ 𝒰.val i x ∈ connectedComponent (𝒰.val i y) := fun x y => mem_connectedComponent_part
  refine ⟨fun x => ?_, fun q q' h => ?_, fun y hy => ?_, hne, fun q => ?_, fun q => ?_, fun q m => ?_, fun q => ?_, fun q => ?_, fun q h => ?_⟩
  · obtain ⟨q, hq⟩ := hC.cover (𝒰.val i x)
    obtain ⟨q', rfl⟩ := hU _ q hq (pval_mem x)
    exact ⟨q', (hcc _ _).2 (by rw [e1]; exact hq)⟩
  · have h1 := (hcc _ _).1 h
    rw [e1, e1] at h1
    exact hf (hC.disj _ _ h1)
  · obtain ⟨q, hq⟩ : ∃ q, 𝒰.val i y = (p q).1 ∨ 𝒰.val i y = (n' q).1 := hC.pts _ ((pts_restr (𝒰.sat i)).1 hy)
    have h1 : 𝒰.val i y ∈ connectedComponent (p q).1 := by
      rcases hq with hq | hq <;> rw [hq]
      · exact mem_connectedComponent
      · exact hC.neg q
    obtain ⟨q', rfl⟩ := hU _ q h1 (pval_mem y)
    exact ⟨q', hq.imp (fun h => pval_injective (hU := 𝒰.closed i) (h.trans (e1 q').symm)) fun h => pval_injective (hU := 𝒰.closed i) (h.trans (e2 q').symm)⟩
  · exact (hcc _ _).2 (by rw [e1, e2]; exact hC.neg _)
  · obtain ⟨φ, φ', h1, γ, hγ, c, h2⟩ := hC.cyl (f q)
    rw [← e1, ← e2] at h1
    have h3 := hC.neg (f q)
    rw [← e1, ← e2] at h3
    obtain ⟨k1, k2⟩ := NodedSurface.IsCylCoord.down (hU := 𝒰.closed i) h1 h3 fun e => hne q (Subtype.ext e)
    refine ⟨_, _, k1, γ, by rw [gP]; exact hγ, c, fun r => ?_⟩
    rw [gP]
    exact ⟨(congrArg a (k2 r)).trans (h2 r).1, (congrArg u (k2 r)).trans (h2 r).2⟩
  · change W.w m (𝒰.val i (p₁ q).1) = W.w m (𝒰.val i (n₁ q).1)
    rw [e1, e2]; exact hC.weight _ m
  · rw [gP]; exact fun hb => (hC.mark _ hb).restr 𝒰 (g1 q) (Subtype.ext (e2 q)) (hC.neg _) (hne q)
  · exact (hcc _ _).2 (by rw [e1, e3]; exact hC.mem _)
  · exact hC.off (f q) (e3 q ▸ (pts_restr (𝒰.sat i)).1 h)

open Classical in
theorem isClopen_decide_component (x₀ : X.S) (i : Bool) : IsClopen {x : X.S | decide (x ∈ connectedComponent x₀) = i} := by
  have h1 : IsClopen (connectedComponent x₀) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  cases i
  · convert h1.compl using 1; ext x; simp
  · convert h1 using 1; ext x; simp

open Classical in
/-- The component of the cylinder `q` and the other components. -/
def IsCylUnion.parts (hC : IsCylUnion 𝒪 p n' z) (q : C) : W.Partition Bool where
  U i := ⟨{x | decide (x ∈ connectedComponent (p q).1) = i}, (isClopen_decide_component _ i).2⟩
  closed i := (isClopen_decide_component _ i).1
  sat i x y hxy _ := by
    obtain ⟨q', hq⟩ := hC.pts x (mem_pts_left W hxy)
    have h2 := W.disj _ hxy x (Sym2.mem_mk_left _ _)
    rcases hq with rfl | rfl
    · exact absurd (p q').2 h2
    · exact absurd (n' q').2 h2
  cover x := ⟨_, rfl, fun _ h => h.symm⟩

open Classical in
theorem IsCylUnion.mem_parts_true (hC : IsCylUnion 𝒪 p n' z) (q : C) {x : X.S} : x ∈ (hC.parts q).U true ↔ x ∈ connectedComponent (p q).1 := decide_eq_true_iff

open Classical in
theorem IsCylUnion.mem_parts_false (hC : IsCylUnion 𝒪 p n' z) (q : C) {x : X.S} : x ∈ (hC.parts q).U false ↔ x ∉ connectedComponent (p q).1 := decide_eq_false_iff_not

end Def

/-! ## 3. The constraints -/

section Constraint

variable {X : NodedSurface} {W : EndSystem X} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : Type} [Fintype C] {N : C → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {z : C → X.S} {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q}

/-- **The constraints at different points are onto.** -/
theorem ptConstraint_surjective (hz : ∀ q, z q ∉ W.pts) (hi : Injective z) (ht : IsPtTransversal Φ a u z Λ) : Surjective (ptConstraint 𝒜 h D₀ hℓ m V z Λ) := fun k => by
  classical
  choose v hv using fun q => (ht q).2 (k q)
  have hP : ∀ q, (mapBundle 𝒜 h).P (z q) (X.d (ambMap Φ a u) (z q) (v q)) = X.d (ambMap Φ a u) (z q) (v q) := fun q =>
    aP_d_ambMap 𝒜 ((h.smooth _ (hz q)).1.mdifferentiableAt (by simp)) ((h.smooth _ (hz q)).2.mdifferentiableAt (by simp)) _
  have hS : ∀ q, (z '' {q' | q' ≠ q})ᶜ ∈ 𝓝 (z q) := fun q => ((toFinite _).image _).isClosed.isOpen_compl.mem_nhds fun ⟨q', h1, h2⟩ => h1 (hi h2)
  choose w hw hw' using fun q => exists_bump (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ m (hz q) (hS q) (hP q)
  refine ⟨(0, ∑ q, w q), funext fun q => ?_⟩
  change Λ q (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (z q) (∑ q, w q)) = k q
  rw [map_sum, Finset.sum_eq_single q (fun q' _ h' => hw' q' _ fun h2 => h2 ⟨q, h'.symm, rfl⟩) fun h' => absurd (Finset.mem_univ _) h', hw]
  exact hv q

end Constraint

/-! ## 4. The orientation -/

/-- An isomorphism of the values of the constraints does not change the property of the orientation. -/
theorem Orientation.constrOr_unit_change {E F V N N' X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N]
    [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] {e : (V × E) →L[ℝ] N} {e' : (V × E) →L[ℝ] N'} (c : ConstraintCut e X) (c' : ConstraintCut e' X') {η : N ≃L[ℝ] N'}
    (he : ∀ w, e' w = η (e w)) {B : V →L[ℝ] F} {D : FredholmOp E F} {κ : Or (zK V)} {ν : Or (zK N)} {o : Or D} (H : ∃ hI : IsIso (c.op B D), constrOr c B κ ν o = unitOr hI) :
    ∃ hI : IsIso (c'.op B D), constrOr c' B κ (conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) ν) o = unitOr hI := by
  obtain ⟨hI, h1⟩ := H
  have he' : ∀ w : V × E, e' (ContinuousLinearEquiv.refl ℝ V w.1, ContinuousLinearEquiv.refl ℝ E w.2) = η (e w) := he
  have k0 : SFT.Orientation.Near (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) D D := near_of_eq fun _ => rfl
  let Θ := carryE c c' (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ V) η he'
  have h2 : ∀ x, (c'.op B D).1 (Θ x) = ContinuousLinearEquiv.refl ℝ F ((c.op B D).1 x) := fun x => congrArg (plusOp B D) (incl_carryE c c' he' x)
  have hI' : IsIso (c'.op B D) := by
    have h3 : ((c'.op B D).1 : X' → F) = (c.op B D).1 ∘ Θ.symm := funext fun x => by
      conv_lhs => rw [← Θ.apply_symm_apply x]
      exact h2 _
    change Bijective ((c'.op B D).1 : X' → F)
    rw [h3]
    exact Function.Bijective.comp hI Θ.symm.bijective
  refine ⟨hI', ?_⟩
  have h4 := constrOr_carry c c' k0 B B he' κ ν o
  rw [glue_refl, conjOr_refl, glue_eq_conjOr _ h2, h1, conjOr_unitOr hI hI'] at h4
  exact h4.symm

theorem even_finrank_of_transversal {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {C : Type} [Fintype C] {N : C → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {z : C → X.S} {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q}
    (ht : IsPtTransversal Φ a u z Λ) : Even (finrank ℝ (∀ q, N q)) := by
  rw [← (ptTanE ht).toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype]

/-- The orientation of the values of the constraints, if one point is separated. -/
theorem conjOr_consEquivL_ptNormalOr {X X₁ X₂ : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {a₂ : X₂.S → ℝ} {u₂ : X₂.S → Q} {r : ℕ} {N : Fin (r + 1) → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {z : Fin (r + 1) → X.S} {z₁ : X₁.S} {z₂ : Fin r → X₂.S}
    {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q} (ht : IsPtTransversal Φ a u z Λ) (ht₂ : IsPtTransversal Φ a₂ u₂ z₂ fun q => Λ q.succ) (T₁ : E2 ≃L[ℝ] N 0) (hT₁ : ∀ v, T₁ v = Λ 0 (X.d (ambMap Φ a u) (z 0) v)) (hT₂ : ∀ q v, X₂.d (ambMap Φ a₂ u₂) (z₂ q) v = X.d (ambMap Φ a u) (z q.succ) v)
    (j₁ : ∀ v, X₁.j.J z₁ v = X.j.J (z 0) v) (j₂ : ∀ q v, X₂.j.J (z₂ q) v = X.j.J (z q.succ) v) :
    conjOr (Fin.consEquivL ℝ N) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (conjOr T₁ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T₁) (vcx (GWMemoir.General.J_J X₁.j z₁))) (ptNormalOr ht₂)) = ptNormalOr ht := by
  let σ := Fin.consEquivL ℝ (fun _ : Fin (r + 1) => E2)
  have hσ : ∀ v, σ (((X₁.j.J z₁).prodMap (tanRot z₂)) v) = tanRot z (σ v) := fun v => funext fun q => by
    refine Fin.cases ?_ (fun q => ?_) q
    · exact j₁ v.1
    · exact j₂ q (v.2 q)
  have e1 := conjOr_vcx (prodJ_sq' (GWMemoir.General.J_J X₁.j z₁) (tanRot_sq z₂)) (tanRot_sq z) σ hσ (zK_equiv σ)
  rw [ptNormalOr, ptNormalOr, ← conjOr_sumK, sumK_vcx, ← e1]
  let R := (T₁.prodCongr (ptTanE ht₂)).trans (Fin.consEquivL ℝ N)
  refine (conjOr_conjOr_congr _ _ (zK_equiv R) (fun _ => rfl) (fun _ => rfl) _).trans (conjOr_conjOr_congr _ _ (zK_equiv R) (fun v => funext fun q => ?_) (fun _ => rfl) _).symm
  refine Fin.cases ?_ (fun q => ?_) q
  · exact (hT₁ v.1).symm
  · exact congrArg (Λ q.succ) (hT₂ q (v.2 q)).symm

/-- For cylinders which are numbered by `0, …, r - 1`. -/
theorem exists_constrOr_eq_unitOr_fin (𝒜 : Ambient J Φ) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (r : ℕ) :
    ∀ {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] [DecidableEq W.Γ] {𝒪 : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (D₀ : PunctChoice W J a u) {p n' : Fin r → W.Γ} {z : Fin r → X.S} (_ : IsCylUnion 𝒪 p n' z)
      {l : List W.Γ} (_ : l = pairList p n' (List.finRange r)) (hl : l.Nodup) (hl' : ∀ x, x ∈ l) {N : Fin r → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q} (ht : IsPtTransversal Φ a u z Λ)
      {V X₀ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m)
      (c : ConstraintCut (ptConstraint 𝒜 h D₀ hℓ m V z Λ) X₀),
      ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)), constrOr c B (vcx hJV) (ptNormalOr ht) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  induction r with
  | zero =>
    intro X W a u h _ _ 𝒪 hU D₀ p n' z hC l el hl hl' N _ _ _ _ Λ ht V X₀ _ _ _ _ _ _ _ _ JV hJV B c
    have : IsEmpty X.S := ⟨fun x => (hC.cover x).choose.elim0⟩
    refine constrOr_floorConstOr_of_isEmpty 𝒜 h D₀ hℓ m hU hl hl' c B (vcx_of_subsingleton hJV) ?_
    rw [ptNormalOr, vcx_of_subsingleton, conjOr_unitOr]
  | succ r ih =>
    intro X W a u h _ _ 𝒪 hU D₀ p n' z hC l el hl hl' N _ _ _ _ Λ ht V X₀ _ _ _ _ _ _ _ _ JV hJV B c
    classical
    let 𝒰 := hC.parts 0
    letI : ∀ i, Fintype (𝒰.sys i).Γ := fun i => Fintype.ofInjective _ (Partition.IsSplit.pt_injective (𝒰 := 𝒰) i)
    have hk : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
    -- the points on the parts
    have hf : ∀ q : Fin r, ∀ x, x ∈ connectedComponent (p q.succ).1 → x ∈ 𝒰.U false := fun q x hx => (hC.mem_parts_false 0).2 fun h' => (Fin.succ_ne_zero q).symm (hC.eq_of_mem h' hx)
    obtain ⟨p₁, ep₁⟩ := exists_pval (hU := 𝒰.closed true) ((hC.mem_parts_true 0).2 (mem_connectedComponent (x := (p 0).1)))
    obtain ⟨n₁, en₁⟩ := exists_pval (hU := 𝒰.closed true) ((hC.mem_parts_true 0).2 (hC.neg 0))
    obtain ⟨z₁, ez₁⟩ := exists_pval (hU := 𝒰.closed true) ((hC.mem_parts_true 0).2 (hC.mem 0))
    choose p₂ ep₂ using fun q : Fin r => exists_pval (hU := 𝒰.closed false) (hf q _ mem_connectedComponent)
    choose n₂ en₂ using fun q : Fin r => exists_pval (hU := 𝒰.closed false) (hf q _ (hC.neg q.succ))
    choose z₂ ez₂ using fun q : Fin r => exists_pval (hU := 𝒰.closed false) (hf q _ (hC.mem q.succ))
    let P₁ : (𝒰.sys true).Γ := ⟨p₁, by change pval _ p₁ ∈ W.Γ; rw [ep₁]; exact (p 0).2⟩
    let N₁ : (𝒰.sys true).Γ := ⟨n₁, by change pval _ n₁ ∈ W.Γ; rw [en₁]; exact (n' 0).2⟩
    let P₂ : Fin r → (𝒰.sys false).Γ := fun q => ⟨p₂ q, by change pval _ (p₂ q) ∈ W.Γ; rw [ep₂]; exact (p q.succ).2⟩
    let N₂ : Fin r → (𝒰.sys false).Γ := fun q => ⟨n₂ q, by change pval _ (n₂ q) ∈ W.Γ; rw [en₂]; exact (n' q.succ).2⟩
    have hC₁ : IsCylUnion (𝒰.orbits 𝒪 true) (fun _ : Unit => P₁) (fun _ => N₁) fun _ => z₁ :=
      hC.restr 𝒰 (f := fun _ : Unit => 0) (fun _ _ _ => rfl) (fun _ => ep₁) (fun _ => en₁) (fun _ => ez₁) fun q hq => ⟨(), hC.disj 0 q ((hC.mem_parts_true 0).1 hq)⟩
    have hC₂ : IsCylUnion (𝒰.orbits 𝒪 false) P₂ N₂ z₂ :=
      hC.restr 𝒰 (f := Fin.succ) (Fin.succ_injective r) ep₂ en₂ ez₂ fun q hq => Fin.exists_succ_eq.2 fun h0 => (hC.mem_parts_false 0).1 hq (h0 ▸ mem_connectedComponent)
    -- the order of the punctures
    let ls : ∀ i, List (𝒰.sys i).Γ := fun i => match i with
      | true => [P₁, N₁]
      | false => pairList P₂ N₂ (List.finRange r)
    have el' : l = (ls true).map (Partition.IsSplit.pt 𝒰 true) ++ (ls false).map (Partition.IsSplit.pt 𝒰 false) := by
      change l = [Partition.IsSplit.pt 𝒰 true P₁, Partition.IsSplit.pt 𝒰 true N₁] ++ (pairList P₂ N₂ (List.finRange r)).map (Partition.IsSplit.pt 𝒰 false)
      rw [map_pairList, el, List.finRange_succ, show Partition.IsSplit.pt 𝒰 true P₁ = p 0 from Subtype.ext ep₁, show Partition.IsSplit.pt 𝒰 true N₁ = n' 0 from Subtype.ext en₁,
        show (fun q => Partition.IsSplit.pt 𝒰 false (P₂ q)) = fun q => p q.succ from funext fun q => Subtype.ext (ep₂ q), show (fun q => Partition.IsSplit.pt 𝒰 false (N₂ q)) = fun q => n' q.succ from funext fun q => Subtype.ext (en₂ q)]
      exact congrArg ([p 0, n' 0] ++ ·) (pairList_map p n' Fin.succ _)
    have hn : ∀ i, (ls i).Nodup := fun i => by
      have h1 := List.nodup_append.1 (el' ▸ hl)
      cases i
      · exact List.Nodup.of_map _ h1.2.1
      · exact List.Nodup.of_map _ h1.1
    have hn' : ∀ i x, x ∈ ls i := fun i x => by
      have h1 := hl' (Partition.IsSplit.pt 𝒰 i x)
      rw [el', List.mem_append, List.mem_map, List.mem_map] at h1
      rcases h1 with ⟨y, hy, e⟩ | ⟨y, hy, e⟩ <;> cases i
      · exact absurd e (Partition.IsSplit.pt_ne (𝒰 := 𝒰) (by simp) _ _)
      · exact Partition.IsSplit.pt_injective (𝒰 := 𝒰) true e ▸ hy
      · exact Partition.IsSplit.pt_injective (𝒰 := 𝒰) false e ▸ hy
      · exact absurd e (Partition.IsSplit.pt_ne (𝒰 := 𝒰) (by simp) _ _)
    -- the constraints on the parts
    have hd : ∀ (i : Bool) (y : (𝒰.surf i).S), 𝒰.val i y ∉ W.pts → (𝒰.surf i).d (ambMap Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) y = X.d (ambMap Φ a u) (𝒰.val i y) := fun i y hy =>
      d_part (hU := 𝒰.closed i) (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ hy).1 (h.smooth _ hy).2).mdifferentiableAt (n := ∞) (by simp))
    have hz₁ : 𝒰.val true z₁ ∉ W.pts := fun h' => hC.off 0 (ez₁ ▸ h')
    have hz₂ : ∀ q, 𝒰.val false (z₂ q) ∉ W.pts := fun q h' => hC.off q.succ (ez₂ q ▸ h')
    have hd₁ : (𝒰.surf true).d (ambMap Φ (fun y => a (𝒰.val true y)) fun y => u (𝒰.val true y)) z₁ = X.d (ambMap Φ a u) (z 0) := (hd true z₁ hz₁).trans (congrArg (X.d (ambMap Φ a u)) ez₁)
    have hd₂ : ∀ q, (𝒰.surf false).d (ambMap Φ (fun y => a (𝒰.val false y)) fun y => u (𝒰.val false y)) (z₂ q) = X.d (ambMap Φ a u) (z q.succ) := fun q => (hd false (z₂ q) (hz₂ q)).trans (congrArg (X.d (ambMap Φ a u)) (ez₂ q))
    let T₁ : E2 ≃L[ℝ] N 0 := (LinearEquiv.ofBijective (Λ 0 ∘L X.d (ambMap Φ a u) (z 0) : E2 →ₗ[ℝ] N 0) (ht 0)).toContinuousLinearEquiv
    have hT₁ : ∀ v, T₁ v = Λ 0 (X.d (ambMap Φ a u) (z 0) v) := fun _ => rfl
    have ht₂ : IsPtTransversal Φ (fun y => a (𝒰.val false y)) (fun y => u (𝒰.val false y)) z₂ fun q => Λ q.succ := fun q => by rw [hd₂]; exact ht q.succ
    let e₁ : (PUnit.{1} × Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ) →L[ℝ] N 0 := Λ 0 ∘L fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ z₁ ∘L ContinuousLinearMap.snd ℝ _ _
    have s₁ : Surjective e₁ := fun k => by
      obtain ⟨w, hw⟩ := ptConstraint_surjective 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m PUnit.{1} (z := fun _ : Unit => z₁) (Λ := fun _ => Λ 0) (fun _ => hC₁.off ()) hC₁.injective_pt (fun _ => by rw [hd₁]; exact ht 0) fun _ => k
      exact ⟨w, congrFun hw ()⟩
    obtain ⟨c₁, -⟩ := ConstraintCut.exists_ofKer s₁
    obtain ⟨c₂, -⟩ := ConstraintCut.exists_ofKer (ptConstraint_surjective 𝒜 (𝒰.restr_map h false) (𝒰.choice D₀ false) hℓ m PUnit.{1} hC₂.off hC₂.injective_pt ht₂)
    have h0 : ∀ v : PUnit.{1}, (0 : PUnit.{1} →L[ℝ] PUnit.{1}) ((0 : PUnit.{1} →L[ℝ] PUnit.{1}) v) = -v := fun _ => rfl
    -- the two parts
    have hc₁ : connectedComponent P₁.1 = univ := eq_univ_of_forall fun x => (hC₁.cover x).choose_spec
    obtain ⟨φ, φ', k1, γ, hγ, c₀, k2⟩ := hC₁.cyl ()
    have i₁ := exists_constrOr_eq_unitOr_cyl_of_aligned 𝒜 (𝒰.restr_map h true) (hℓ := hℓ) (hU.part true) (𝒰.choice D₀ true) hk (hn true) (hn' true) hc₁ k1 (fun y hy => (hC₁.pts y hy).choose_spec) hγ (fun r => (k2 r).1) (fun r => (k2 r).2) (hC₁.weight ()) (hC₁.mark ()) h0 0 (hC₁.off ()) (Λ 0) T₁
      (fun v => by rw [hd₁]; rfl) (e := e₁) (fun _ => rfl) c₁
    have i₂ := ih (𝒰.restr_map h false) (hU.part false) (𝒰.choice D₀ false) hC₂ rfl (hn false) (hn' false) ht₂ h0 0 c₂
    -- the variations are `0`
    let δ : (PUnit.{1} × PUnit.{1}) ≃L[ℝ] V := ContinuousLinearEquiv.equivOfInverse 0 0 (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _
    have hκ : vcx hJV = conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (vcx h0) (vcx h0)) := by
      rw [sumK_vcx, vcx_of_subsingleton, vcx_of_subsingleton, conjOr_unitOr]
    have hν := conjOr_consEquivL_ptNormalOr (X₁ := 𝒰.surf true) (z₁ := z₁) ht ht₂ T₁ hT₁ (fun q v => by rw [hd₂]) (fun v => congrArg (fun y => X.j.J y v) ez₁) fun q v => congrArg (fun y => X.j.J y v) (ez₂ q)
    rw [hκ, ← hν]
    refine constrOr_floorConstOr_union 𝒜 h D₀ hℓ m hU 𝒰 hn hn' ⟨0, Module.finrank_zero_of_subsingleton⟩ (even_finrank_of_transversal ht₂) el' hl hl' c₁ c₂ c δ (fun v => ?_) (Fin.consEquivL ℝ N) (fun v w => funext fun q => ?_) i₁ i₂
    · rw [show δ v = 0 from Subsingleton.elim _ _, map_zero]; exact (map_zero _).symm
    · refine Fin.cases ?_ (fun q => ?_) q
      · change Λ 0 (fullEv m _ _ hℓ (z 0) _) = Λ 0 (fullEv m _ _ hℓ z₁ w.1)
        rw [← ez₁]
        exact congrArg (Λ 0) (pairDom_true 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 w (hC₁.off ()))
      · change Λ q.succ (fullEv m _ _ hℓ (z q.succ) _) = Λ q.succ (fullEv m _ _ hℓ (z₂ q) w.2)
        rw [← ez₂]
        exact congrArg (Λ q.succ) (pairDom_false 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰 w (hC₂.off q))

/-- **Trivial cylinders with one constraint point on each.** Every component of the surface is a trivial cylinder, over a bad orbit with aligned markers, `Λ_q ∘ T(a,u)` is an isomorphism at the point `z_q` of the cylinder `q`, and the punctures have the order `p⁺_{q₁}, p⁻_{q₁}, p⁺_{q₂}, p⁻_{q₂}, …` for any order `q₁, q₂, …` of the cylinders. There are no
other variations: `V = 0`. Then the operator on the kernel of the constraints is an isomorphism, and its orientation is `1 ⊗ 1*`. The values of the constraints have the image of the complex orientation of `∏ T_{z_q} S`. -/
theorem IsCylUnion.exists_constrOr_eq_unitOr (𝒜 : Ambient J Φ) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] [DecidableEq W.Γ] {𝒪 : OrbitData W J a u}
    (hU : 𝒪.Uses 𝔉 m) (D₀ : PunctChoice W J a u) {C : Type} [Fintype C] {p n' : C → W.Γ} {z : C → X.S} (hC : IsCylUnion 𝒪 p n' z) {lC : List C} (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) {l : List W.Γ} (el : l = pairList p n' lC) (hl : l.Nodup) (hl' : ∀ x, x ∈ l)
    {N : C → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q} (ht : IsPtTransversal Φ a u z Λ)
    {V X₀ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m)
    (c : ConstraintCut (ptConstraint 𝒜 h D₀ hℓ m V z Λ) X₀) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)), constrOr c B (vcx hJV) (ptNormalOr ht) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  classical
  let f : Fin lC.length ≃ C := List.Nodup.getEquivOfForallMemList lC hn hm
  have ef : lC = (List.finRange lC.length).map f := (List.map_get_finRange lC).symm
  have ht' : IsPtTransversal Φ a u (fun i => z (f i)) fun i => Λ (f i) := fun i => ht (f i)
  -- the cylinders are numbered by `f`
  let η : (∀ i, N (f i)) ≃L[ℝ] (∀ q, N q) := ContinuousLinearEquiv.piCongrLeft ℝ N f
  have hη : ∀ v i, η v (f i) = v i := fun v i => Equiv.piCongrLeft_apply_apply N f v i
  have hc' := ptConstraint_surjective 𝒜 h D₀ hℓ m V (fun i => (hC.reindex f).off i) (hC.reindex f).injective_pt ht'
  obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer hc'
  obtain ⟨hI', e'⟩ := exists_constrOr_eq_unitOr_fin 𝒜 hℓ (m := m) (𝔉 := 𝔉) lC.length h hU D₀ (hC.reindex f) (l := l) (by rw [el, ← pairList_map p n' f, ← ef]) hl hl' ht' hJV B c'
  have he : ∀ w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, ptConstraint 𝒜 h D₀ hℓ m V z Λ w = η (ptConstraint 𝒜 h D₀ hℓ m V (fun i => z (f i)) (fun i => Λ (f i)) w) := fun w => funext fun q => by
    obtain ⟨i, rfl⟩ := f.surjective q
    rw [hη]; rfl
  have hν : conjOr η (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv η) (ptNormalOr ht') = ptNormalOr ht := by
    let σ : (Fin lC.length → E2) ≃L[ℝ] (C → E2) := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => E2) f
    have hσ : ∀ v i, σ v (f i) = v i := fun v i => Equiv.piCongrLeft_apply_apply (fun _ => E2) f v i
    have e1 := conjOr_vcx (tanRot_sq fun i => z (f i)) (tanRot_sq z) σ (fun v => funext fun q => by
      obtain ⟨i, rfl⟩ := f.surjective q
      rw [hσ]
      change X.j.J (z (f i)) (v i) = X.j.J (z (f i)) (σ v (f i))
      rw [hσ]) (zK_equiv σ)
    rw [ptNormalOr, ptNormalOr, ← e1]
    refine (conjOr_conjOr_congr _ _ (zK_equiv ((ptTanE ht').trans η)) (fun _ => rfl) (fun _ => rfl) _).trans (conjOr_conjOr_congr _ _ _ (fun v => funext fun q => ?_) (fun _ => rfl) _).symm
    obtain ⟨i, rfl⟩ := f.surjective q
    change Λ (f i) (X.d (ambMap Φ a u) (z (f i)) (σ v (f i))) = η (ptTanE ht' v) (f i)
    rw [hσ, hη]; rfl
  rw [← hν]
  exact constrOr_unit_change c' c he ⟨hI', e'⟩

end SFT
