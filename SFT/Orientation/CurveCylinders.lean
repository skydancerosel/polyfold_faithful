import SFT.Orientation.UnionDomain

/-!
# One floor as the union of its curves and its trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

A floor of a building is divided into two unions of components, the first of which contains all anchors; the second one consists of trivial cylinders in the applications. The level of the floor is a level of the first part. The constraints at the points on the second part are relative to this level, so they do not split; but on `{ℓ = 0}` they do.

* `Orientation.JointPair`: the conditions on the variables, `{e = 0, ℓ = 0}` is the product of `{e₂ = 0, ℓ₂ = 0}` and `{e₁ = 0}`. **`Orientation.JointPair.near`**: the operator on `{e = 0, ℓ = 0}` is the direct sum.
* `FloorLevels.onPart`, `PointCon.onPart`: levels and constraints on the part with the anchors; `cylConV`: the constraints `L_p (ξ (z_p))` on the other part.
* **`jointPair_floor`**, `near_curveCylinders`: the operator of a floor with variations, constraints and the shift is the direct sum of the one of the first part, with its shift, and of the operator of the second part with variations and constraints, without a shift.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The slices -/

namespace Orientation

variable {E F V N X L E₂ F₂ V₂ N₂ X₂ L₂ E₁ F₁ V₁ N₁ X₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [FiniteDimensional ℝ L₂]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]

/-- **The variables of a floor and of its two parts.** `Ψ` takes the variables of the part `2` with the anchors and of the part `1` to those of the floor. The constraints and the levels vanish together if and only if those of the part `2` and the constraints of the part `1` vanish. -/
structure JointPair (e : (V × E) →L[ℝ] N) (l : E →L[ℝ] L) (R : (V × E) →L[ℝ] F) (e₂ : (V₂ × E₂) →L[ℝ] N₂) (l₂ : E₂ →L[ℝ] L₂) (R₂ : (V₂ × E₂) →L[ℝ] F₂) (e₁ : (V₁ × E₁) →L[ℝ] N₁) (R₁ : (V₁ × E₁) →L[ℝ] F₁)
    (Ψ : ((V₂ × E₂) × (V₁ × E₁)) ≃L[ℝ] (V × E)) (sF : F ≃L[ℝ] (F₂ × F₁)) : Prop where
  zero : ∀ w, (e (Ψ w) = 0 ∧ l (Ψ w).2 = 0) ↔ ((e₂ w.1 = 0 ∧ l₂ w.1.2 = 0) ∧ e₁ w.2 = 0)
  op : ∀ w, sF (R (Ψ w)) = (R₂ w.1, R₁ w.2)

namespace JointPair

open CutPair (mem_ker_iff)

variable {e : (V × E) →L[ℝ] N} {l : E →L[ℝ] L} {R : (V × E) →L[ℝ] F} {e₂ : (V₂ × E₂) →L[ℝ] N₂} {l₂ : E₂ →L[ℝ] L₂} {R₂ : (V₂ × E₂) →L[ℝ] F₂} {e₁ : (V₁ × E₁) →L[ℝ] N₁} {R₁ : (V₁ × E₁) →L[ℝ] F₁}
  {Ψ : ((V₂ × E₂) × (V₁ × E₁)) ≃L[ℝ] (V × E)} {sF : F ≃L[ℝ] (F₂ × F₁)}
variable (h : JointPair e l R e₂ l₂ R₂ e₁ R₁ Ψ sF) (c : ConstraintCut e X) (c₂ : ConstraintCut e₂ X₂) (c₁ : ConstraintCut e₁ X₁)

include h in
theorem zero_symm (x : CutPair.Ker c l) : (e₂ (Ψ.symm (c.incl (x : X))).1 = 0 ∧ l₂ (Ψ.symm (c.incl (x : X))).1.2 = 0) ∧ e₁ (Ψ.symm (c.incl (x : X))).2 = 0 :=
  (h.zero _).1 (by rw [Ψ.apply_symm_apply]; exact ⟨c.e_incl _, (mem_ker_iff (x : X)).1 x.2⟩)

/-- The two parts of an element of `{e = 0, ℓ = 0}`. -/
def toPair : CutPair.Ker c l →L[ℝ] (CutPair.Ker c₂ l₂ × X₁) :=
  ((ContinuousLinearMap.snd ℝ N₂ X₂ ∘L (c₂.toE : (V₂ × E₂) →L[ℝ] (N₂ × X₂)) ∘L ContinuousLinearMap.fst ℝ (V₂ × E₂) (V₁ × E₁) ∘L (Ψ.symm : (V × E) →L[ℝ] _) ∘L c.incl ∘L (CutPair.Ker c l).subtypeL).codRestrict _ fun x => by
      refine (mem_ker_iff (c := c₂) _).2 ?_
      change l₂ (c₂.incl (c₂.toE (Ψ.symm (c.incl (x : X))).1).2).2 = 0
      rw [c₂.incl_snd (h.zero_symm c x).1.1]; exact (h.zero_symm c x).1.2).prod
    (ContinuousLinearMap.snd ℝ N₁ X₁ ∘L (c₁.toE : (V₁ × E₁) →L[ℝ] (N₁ × X₁)) ∘L ContinuousLinearMap.snd ℝ (V₂ × E₂) (V₁ × E₁) ∘L (Ψ.symm : (V × E) →L[ℝ] _) ∘L c.incl ∘L (CutPair.Ker c l).subtypeL)

theorem incl_toPair (x : CutPair.Ker c l) : Ψ (c₂.incl ((h.toPair c c₂ c₁ x).1 : X₂), c₁.incl (h.toPair c c₂ c₁ x).2) = c.incl (x : X) := by
  have e2 : c₂.incl ((h.toPair c c₂ c₁ x).1 : X₂) = (Ψ.symm (c.incl (x : X))).1 := c₂.incl_snd (h.zero_symm c x).1.1
  have e1 : c₁.incl (h.toPair c c₂ c₁ x).2 = (Ψ.symm (c.incl (x : X))).2 := c₁.incl_snd (h.zero_symm c x).2
  rw [e2, e1]; exact Ψ.apply_symm_apply _

theorem toPair_bijective : Bijective (h.toPair c c₂ c₁) := by
  constructor
  · intro x y hxy
    refine Subtype.ext (c.incl_injective ?_)
    rw [← h.incl_toPair c c₂ c₁ x, ← h.incl_toPair c c₂ c₁ y, hxy]
  · rintro ⟨x₂, x₁⟩
    have h0 := (h.zero (c₂.incl (x₂ : X₂), c₁.incl x₁)).2 ⟨⟨c₂.e_incl _, (mem_ker_iff (c := c₂) _).1 x₂.2⟩, c₁.e_incl _⟩
    have h1 := c.incl_snd h0.1
    have h2 : (c.toE (Ψ (c₂.incl (x₂ : X₂), c₁.incl x₁))).2 ∈ CutPair.Ker c l := by
      refine (mem_ker_iff (c := c) _).2 ?_
      rw [h1]; exact h0.2
    refine ⟨⟨_, h2⟩, ?_⟩
    have h3 := Ψ.injective ((h.incl_toPair c c₂ c₁ ⟨_, h2⟩).trans h1)
    exact Prod.ext (Subtype.ext (c₂.incl_injective (congrArg (fun w : (V₂ × E₂) × (V₁ × E₁) => w.1) h3))) (c₁.incl_injective (congrArg (fun w : (V₂ × E₂) × (V₁ × E₁) => w.2) h3))

/-- **`{e = 0, ℓ = 0}` for the floor is the product of `{e₂ = 0, ℓ₂ = 0}` and `{e₁ = 0}`.** -/
def iso : CutPair.Ker c l ≃L[ℝ] (CutPair.Ker c₂ l₂ × X₁) :=
  ContinuousLinearEquiv.ofBijective (h.toPair c c₂ c₁) (LinearMap.ker_eq_bot.2 (h.toPair_bijective c c₂ c₁).1) (LinearMap.range_eq_top.2 (h.toPair_bijective c c₂ c₁).2)

/-- **The values of `iso`.** -/
theorem incl_iso (x : CutPair.Ker c l) : Ψ (c₂.incl ((h.iso c c₂ c₁ x).1 : X₂), c₁.incl (h.iso c c₂ c₁ x).2) = c.incl (x : X) := h.incl_toPair c c₂ c₁ x

variable {T : FredholmOp (CutPair.Ker c l) F} {T₂ : FredholmOp (CutPair.Ker c₂ l₂) F₂} {T₁ : FredholmOp X₁ F₁}

/-- **The operator of the floor is the direct sum of the operators of the parts.** -/
theorem op_iso (hT : ∀ x, T.1 x = R (c.incl (x : X))) (hT₂ : ∀ x, T₂.1 x = R₂ (c₂.incl (x : X₂))) (hT₁ : ∀ x, T₁.1 x = R₁ (c₁.incl x)) (x : CutPair.Ker c l) : (prodOp T₂ T₁).1 (h.iso c c₂ c₁ x) = sF (T.1 x) := by
  rw [hT, ← h.incl_iso c c₂ c₁ x, h.op]
  exact Prod.ext (hT₂ _) (hT₁ _)

theorem near (hT : ∀ x, T.1 x = R (c.incl (x : X))) (hT₂ : ∀ x, T₂.1 x = R₂ (c₂.incl (x : X₂))) (hT₁ : ∀ x, T₁.1 x = R₁ (c₁.incl x)) : Near (h.iso c c₂ c₁) sF T (prodOp T₂ T₁) :=
  near_of_eq (h.op_iso c c₂ c₁ hT hT₂ hT₁)

end JointPair

end Orientation

/-! ## 2. Levels and constraints on the parts -/

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι]

section Parts

variable {𝒰 : W.Partition Bool} {K : Type} {𝓁 : FloorLevels W K}

/-- **The levels on the part `true`**, if it contains all anchors. -/
def FloorLevels.onPart (𝓁 : FloorLevels W K) (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true) : FloorLevels (𝒰.sys true) K where
  fl y := 𝓁.fl (𝒰.val true y)
  clopen k := (𝓁.clopen k).preimage continuous_pval
  pair x y hxy := 𝓁.pair _ _ hxy
  Υ k := (𝓁.Υ k).preimage (𝒰.val true) pval_injective.injOn
  nonempty k := by
    obtain ⟨x, hx⟩ := 𝓁.nonempty k
    obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed true) (hΥ k x hx)
    exact ⟨y, Finset.mem_preimage.2 hx⟩
  floor k x hx := 𝓁.floor _ _ (Finset.mem_preimage.1 hx)
  off k x hx h' := 𝓁.off _ _ (Finset.mem_preimage.1 hx) ((pts_restr (𝒰.sat true)).1 h')
  cyl := 𝒰.val true ⁻¹' 𝓁.cyl
  cyl_clopen := 𝓁.cyl_clopen.preimage continuous_pval
  cyl_pair x y hxy := 𝓁.cyl_pair _ _ hxy
  cyl_anchor k x hx := 𝓁.cyl_anchor _ _ (Finset.mem_preimage.1 hx)

variable (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true)

theorem FloorLevels.onPart_lvl (ξ : X.S → ℝ × (ι → ℝ)) (k : K) : (𝓁.onPart hΥ).lvl (fun y => ξ (𝒰.val true y)) k = 𝓁.lvl ξ k := by
  have e : 𝓁.Υ k = ((𝓁.onPart hΥ).Υ k).map ⟨𝒰.val true, pval_injective⟩ := Finset.ext fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, rfl⟩ := exists_pval (hU := 𝒰.closed true) (hΥ k x hx)
      exact Finset.mem_map.2 ⟨y, (Finset.mem_preimage (hf := pval_injective.injOn)).2 hx, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_preimage (hf := pval_injective.injOn)).1 hy
  rw [FloorLevels.lvl, FloorLevels.lvl, e, Finset.card_map, Finset.sum_map]; rfl

variable {P : Type} {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] (𝒦 : PointCon 𝓁 ι P N)

variable (𝒰) in
/-- The point `z_p` as a point of the part `i`. -/
def PointCon.ptAt (i : Bool) (q : {p // 𝒦.pt p ∈ 𝒰.U i}) : (𝒰.surf i).S := (exists_pval (hU := 𝒰.closed i) q.2).choose

theorem PointCon.val_ptAt (i : Bool) (q : {p // 𝒦.pt p ∈ 𝒰.U i}) : 𝒰.val i (𝒦.ptAt 𝒰 i q) = 𝒦.pt q.1 := (exists_pval (hU := 𝒰.closed i) q.2).choose_spec

theorem PointCon.ptAt_off (i : Bool) (q : {p // 𝒦.pt p ∈ 𝒰.U i}) : 𝒦.ptAt 𝒰 i q ∉ (𝒰.sys i).pts := fun h' => 𝒦.off q.1 (𝒦.val_ptAt i q ▸ (pts_restr (𝒰.sat i)).1 h')

/-- **The constraints on the part with the anchors.** -/
def PointCon.onPart : PointCon (𝓁.onPart hΥ) ι {p // 𝒦.pt p ∈ 𝒰.U true} fun q => N q.1 where
  pt := 𝒦.ptAt 𝒰 true
  inj q q' e := Subtype.ext (𝒦.inj ((𝒦.val_ptAt true q).symm.trans ((congrArg (𝒰.val true) e).trans (𝒦.val_ptAt true q'))))
  off := 𝒦.ptAt_off true
  anchor q k h' := 𝒦.anchor q.1 k (𝒦.val_ptAt true q ▸ (Finset.mem_preimage (hf := pval_injective.injOn)).1 h')
  L q := 𝒦.L q.1
  inv q h' := 𝒦.inv q.1 fun h1 => h' (show 𝒰.val true _ ∈ 𝓁.cyl from (𝒦.val_ptAt true q).symm ▸ h1)

end Parts

/-! ## 3. The operator -/

section Pair

variable [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)]
  {Z : Set X.S} (p : ∀ i, (𝒰.surf i).S) (𝒱 : DomainVar X.j Z V) (κ : (∀ i, V' i) ≃L[ℝ] V) (hκ : ∀ v i (y : (𝒰.surf i).S), (𝒱.A (κ v)).val (𝒰.val i y) = (𝒱.A (κ (Pi.single i (v i)))).val (𝒰.val i y)) (hW : W.pts ⊆ Z)
  {K : Type} [Fintype K] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝓁 : FloorLevels W K} (𝒦 : PointCon 𝓁 ι P N) (hΥ : ∀ k, ∀ x ∈ 𝓁.Υ k, x ∈ 𝒰.U true)

attribute [local instance] Classical.propDecidable

variable (V') in
/-- **The constraints `L_p (ξ (z_p))` on the part without anchors.** -/
def cylConV : (V' false × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ) →L[ℝ] (∀ q : {p // 𝒦.pt p ∈ 𝒰.U false}, N q.1) :=
  ContinuousLinearMap.pi fun q => 𝒦.L q.1 ∘L fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) ((𝒰.choice D₀ false).fields 𝒜 (𝒰.restr_map h false)) hℓ (𝒦.ptAt 𝒰 false q) ∘L ContinuousLinearMap.snd ℝ _ _

/-- The levels of a pair are those of the first part. -/
theorem lev_pairS_true (w) (k : K) : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 k =
    (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.1.2 k := by
  rw [FloorLevels.lev_apply, FloorLevels.lev_apply, ← 𝓁.onPart_lvl hΥ]
  exact (𝓁.onPart hΥ).lvl_congr fun y hy => pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w true ((𝓁.onPart hΥ).off k y hy)

/-- The constraints of a pair at the points of the first part. -/
theorem con_pairS_true (w) (q : {p // 𝒦.pt p ∈ 𝒰.U true}) : 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 q.1 =
    (𝒦.onPart hΥ).con m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.1.2 q := by
  have e1 := pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w true (𝒦.ptAt_off true q)
  have e2 := lev_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ hΥ w (𝓁.fl (𝒦.pt q.1))
  rw [𝒦.val_ptAt true q] at e1
  rw [PointCon.con_apply, PointCon.con_apply, e1, e2]
  change 𝒦.L q.1 _ = 𝒦.L q.1 (_ - ((𝓁.onPart hΥ).lev m _ _ hℓ _ (𝓁.fl (𝒰.val true (𝒦.ptAt 𝒰 true q))), 0))
  rw [𝒦.val_ptAt true q]; rfl

/-- The constraints of a pair at the points of the second part, on `{ℓ = 0}`. -/
theorem con_pairS_false (w) (hl : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 = 0) (q : {p // 𝒦.pt p ∈ 𝒰.U false}) :
    𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 q.1 = cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦 w.2 q := by
  have e1 := pairS_apply 𝒜 h ho D₀ hℓ m 𝒰 κ w false (𝒦.ptAt_off false q)
  rw [𝒦.val_ptAt false q] at e1
  rw [PointCon.con_apply, e1, hl]
  exact congrArg (𝒦.L q.1) (sub_zero _)

/-- **The operator of a floor** with variations, constraints and the levels, and the operators of its two parts. -/
theorem jointPair_floor : JointPair (𝒦.conV 𝒜 h D₀ hℓ m V) (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) (plusOp (varCol 𝒜 h ho D₀ hℓ m 𝒱 hW) (floorMapOp 𝒜 h ho D₀ hℓ m))
    ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) ((𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ) (plusOp (varCol 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (pts_part 𝒰 hW true)) (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m))
    (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) (plusOp (varCol 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m))
    (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ) ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm where
  zero w := by
    have hl : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (pairS 𝒜 h ho D₀ hℓ m 𝒰 κ w).2 = (𝓁.onPart hΥ).lev m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ w.1.2 := funext fun k => lev_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ hΥ w k
    constructor
    · rintro ⟨e1, e2⟩
      exact ⟨⟨funext fun q => (con_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hΥ w q).symm.trans (congrFun e1 q.1), hl.symm.trans e2⟩, funext fun q => (con_pairS_false 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 w e2 q).symm.trans (congrFun e1 q.1)⟩
    · rintro ⟨⟨e1, e2⟩, e3⟩
      refine ⟨funext fun q => ?_, hl.trans e2⟩
      obtain ⟨i, hi, -⟩ := 𝒰.cover (𝒦.pt q)
      cases i
      · exact (con_pairS_false 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 w (hl.trans e2) ⟨q, hi⟩).trans (congrFun e3 ⟨q, hi⟩)
      · exact (con_pairS_true 𝒜 h ho D₀ hℓ m 𝒰 κ 𝒦 hΥ w ⟨q, hi⟩).trans (congrFun e1 ⟨q, hi⟩)
  op w := (ContinuousLinearEquiv.symm_apply_eq _).2 (op_pairS 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW w).symm

variable {X₀ X₂ X₁ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)]

/-- **The operator of a floor on `{e = 0, ℓ = 0}`** is the direct sum of the operator of the part with the anchors on `{e = 0, ℓ = 0}` and of the operator of the other part on `{e = 0}`. -/
theorem near_curveCylinders (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₀) (c₂ : ConstraintCut ((𝒦.onPart hΥ).conV 𝒜 (𝒰.restr_map h true) (𝒰.choice D₀ true) hℓ m (V' true)) X₂) (c₁ : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) :
    Orientation.Near ((jointPair_floor 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ).iso c c₂ c₁) ((isSplit_map 𝒜 h 𝒰).formU hℓ m).symm (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).op
      (Orientation.prodOp (floorSplit 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ true) (𝒦.onPart hΥ) (pts_part 𝒰 hW true) c₂).op
        (c₁.op (varCol 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m (DomainVar.restr 𝒰 p 𝒱 κ hκ false) (pts_part 𝒰 hW false)) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m))) :=
  (jointPair_floor 𝒜 h ho D₀ hℓ m 𝒰 p 𝒱 κ hκ hW 𝒦 hΥ).near c c₂ c₁ (floorSplit_op_apply 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c) (floorSplit_op_apply 𝒜 _ _ _ hℓ m _ _ _ c₂) fun _ => rfl

end Pair

end SFT
