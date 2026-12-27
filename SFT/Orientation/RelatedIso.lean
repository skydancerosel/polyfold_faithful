import SFT.Orientation.VariationsSupport
import SFT.Orientation.FloorTransfer
import SFT.Orientation.BreakCorrect

/-!
# The isomorphism of the variables of a floor given by the relation with a common shift

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

The operator of a floor is considered on the variables `{e = 0, ℓ = 0}`, and these depend on the points with constraints, the anchors, the family of variations of `j` and the coordinates at the punctures. For two choices the variables `w₁` and `w₂` are related if the sections differ by `T(a,u) Y` for a vector field `Y`, and by a shift of
the floor. For the derivative of a transition between charts the shift is the same on all components, also on the trivial cylinders.

* `Orientation.exists_equiv_of_graph`: a closed linear relation which is one to one is the graph of an isomorphism.
* `exists_related_shift`: a shift of the trivial cylinders can be compensated by moving the points with constraints on them.
* **`exists_iso_related`**: for two choices there is an isomorphism `M` of the variables such that `M x` is related to `x` with the same shift on all components.
* **`exists_iso_relatedAlong`**: the same for two surfaces and an isomorphism of these surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General FrozenBase SmallDiskStructure Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. Closed relations -/

namespace Orientation

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- **A closed linear relation which is one to one** is the graph of an isomorphism. -/
theorem exists_equiv_of_graph (G : Submodule ℝ (A × B)) (hG : IsClosed (G : Set (A × B))) (h1 : ∀ x, ∃ y, (x, y) ∈ G) (h2 : ∀ y, (0, y) ∈ G → y = 0) (h3 : ∀ y, ∃ x, (x, y) ∈ G) (h4 : ∀ x, (x, 0) ∈ G → x = 0) :
    ∃ M : A ≃L[ℝ] B, ∀ x, (x, M x) ∈ G := by
  have : CompleteSpace G := hG.completeSpace_coe
  let p : G →L[ℝ] A := .fst ℝ A B ∘L G.subtypeL
  let q : G →L[ℝ] B := .snd ℝ A B ∘L G.subtypeL
  have hp : LinearMap.ker (p : G →ₗ[ℝ] A) = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz => by
    obtain ⟨⟨x, y⟩, hxy⟩ := z
    have e : x = 0 := hz
    subst e
    exact Subtype.ext (Prod.ext rfl (h2 y hxy))
  have hq : LinearMap.ker (q : G →ₗ[ℝ] B) = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz => by
    obtain ⟨⟨x, y⟩, hxy⟩ := z
    have e : y = 0 := hz
    subst e
    exact Subtype.ext (Prod.ext (h4 x hxy) rfl)
  have hp' : LinearMap.range (p : G →ₗ[ℝ] A) = ⊤ := LinearMap.range_eq_top.2 fun x => by
    obtain ⟨y, hy⟩ := h1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hq' : LinearMap.range (q : G →ₗ[ℝ] B) = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, hx⟩ := h3 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  let ep := ContinuousLinearEquiv.ofBijective p hp hp'
  let eq := ContinuousLinearEquiv.ofBijective q hq hq'
  refine ⟨ep.symm.trans eq, fun x => ?_⟩
  have e1 : (ep.symm x).1.1 = x := ep.apply_symm_apply x
  have e2 := (ep.symm x).2
  have e3 : (ep.symm x).1 = (x, eq (ep.symm x)) := Prod.ext e1 rfl
  rw [e3] at e2
  exact e2

end Orientation

section Levels

open SFT.Orientation

variable {E F V N X L₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [FiniteDimensional ℝ L₀] [CompleteSpace L₀]
  {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} (s : L₀ →L[ℝ] E) (l : E →L[ℝ] L₀)

/-- Every element with `e = 0` and `ℓ = 0` is in the second part of the splitting. -/
theorem exists_cutSplit_incl (hs : ∀ w, D.1 (s w) = 0) (hl : ∀ w, l (s w) = w) (he : ∀ w, e (0, s w) = 0) {w : V × E} (h1 : e w = 0) (h2 : l w.2 = 0) : ∃ y, c.incl ((cutSplit c B s l hs hl he).incl y) = w := by
  have hz : c.incl (c.toE w).2 = w := c.incl_snd h1
  refine ⟨⟨(c.toE w).2, ?_⟩, ?_⟩
  · change l (c.incl (c.toE w).2).2 = 0
    rw [hz, h2]
  · refine Eq.trans (congrArg c.incl ?_) hz
    exact ShiftSplit.ofLevel_incl ..

end Levels

open NodedSurface EndSystem EndBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

section One

variable {X : NodedSurface} {W : EndSystem X} {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

section Rel

variable {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {𝒱₁ : DomainVar X.j Z₁ V₁} {𝒱₂ : DomainVar X.j Z₂ V₂} {𝓁 : FloorLevels W I}

/-! ## 2. The relation is symmetric and closed -/

/-- **The relation is symmetric.** -/
theorem IsRelated.symm {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t) :
    IsRelated 𝒜 h D₁ D₀ hℓ m Z₀ 𝒱₂ 𝒱₁ 𝓁 w₂ w₁ t := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := hr
  have k1 : ((-1 : ℝ) • Y) = -Y := neg_one_smul ℝ _
  refine ⟨-r, -Y, ?_, fun x hx => by rw [Pi.neg_apply, a2 x hx, neg_zero], ?_, fun y hy => ?_⟩
  · rw [← k1]; exact a1.smul (-1)
  · have h5 := a3.smul a1 ((-1 : ℝ) : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at h5
    have k2 : ((Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₁.A w₁.1)) = (-1 : ℝ) • ((Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1)) := by
      rw [neg_one_smul, ← smul_neg, neg_sub]
    rw [← k1, k2, DomainVar.val_smul]
    exact h5
  · rw [a4 y hy, tanField_neg, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, smul_neg]; abel

/-- **The relation passes to limits**, for the values of two continuous linear maps which are related on a dense set. -/
theorem isRelated_of_dense {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [Nonempty X.S] {Z₃ : Set X.S} (hZ : Z₃.Finite) (hol : holFields X.j Z₃ = ⊥) {t : ℝ} (F₁ : E₀ →L[ℝ] V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (F₂ : E₀ →L[ℝ] V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ)
    {S : Set E₀} (hS : Dense S) (hr : ∀ x ∈ S, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (F₁ x) (F₂ x) t) (x : E₀) : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (F₁ x) (F₂ x) t := by
  let B : V₁ × V₂ →ₗ[ℝ] Omega01 X.j := (Complex.I / 2) • ((𝒱₁.A : V₁ →ₗ[ℝ] Omega01 X.j) ∘ₗ LinearMap.fst ℝ V₁ V₂ - (𝒱₂.A : V₂ →ₗ[ℝ] Omega01 X.j) ∘ₗ LinearMap.snd ℝ V₁ V₂)
  let c : {y // y ∉ W.pts} → (X.S → E2) →ₗ[ℝ] ℝ × (ι → ℝ) := fun y => (X.d (ambMap Φ a u) y : E2 →ₗ[ℝ] ℝ × (ι → ℝ)) ∘ₗ LinearMap.proj (y : X.S)
  let s : {y // y ∉ W.pts} → (I → ℝ) →ₗ[ℝ] ℝ × (ι → ℝ) := fun y => LinearMap.proj (y : X.S) ∘ₗ (𝓁.shiftF ι - t • 𝓁.cylF ι)
  let d : {y // y ∉ W.pts} → E₀ →L[ℝ] ℝ × (ι → ℝ) := fun y =>
    fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y ∘L (ContinuousLinearMap.snd ℝ V₂ _) ∘L F₂ - fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y ∘L (ContinuousLinearMap.snd ℝ V₁ _) ∘L F₁
  let v : E₀ →L[ℝ] V₁ × V₂ := ((ContinuousLinearMap.fst ℝ V₁ _) ∘L F₁).prod ((ContinuousLinearMap.fst ℝ V₂ _) ∘L F₂)
  have e1 : ∀ {A B' C' D' : ℝ × (ι → ℝ)}, A - B' = C' + D' ↔ A = B' + (C' + D') := sub_eq_iff_eq_add'
  obtain ⟨r, η, ⟨k1, k2, k3⟩, k4⟩ := exists_vel_of_dense (Z₀ := Z₀) hZ hol B c s d v hS (fun z hz => by
    obtain ⟨r, η, k1, k2, k3, k4⟩ := hr z hz
    exact ⟨r, η, ⟨k1, k2, k3⟩, fun y => e1.2 (k4 y y.2)⟩) x
  exact ⟨r, η, k1, k2, k3, fun y hy => e1.1 (k4 ⟨y, hy⟩)⟩

/-! ## 3. A shift of the trivial cylinders -/

/-- **A shift `r` of the trivial cylinders alone can be compensated** by moving the points with constraints on them: if the family of variations splits off the trivial cylinders, there is an element `w₃` of `{e = 0, ℓ = 0}` which differs from `w` by `r ∂_a` on the trivial cylinders, up to a vector field. -/
theorem exists_related_shift [Nonempty X.S] {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N} (hs : 𝒱₂.SplitsOff 𝓁.cyl) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ : Z₂ = Z₀ ∪ range 𝒦.pt)
    (hP : ∀ p, 𝒦.pt p ∉ Z₀) (ht : 𝒦.IsTransversal Φ a u) {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    (e1 : 𝒦.conV 𝒜 h D₁ hℓ m V₂ w = 0) (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 = 0) (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w 1) :
    ∃ w₃ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, 𝒦.conV 𝒜 h D₁ hℓ m V₂ w₃ = 0 ∧ 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w₃.2 = 0 ∧ IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₃ 0 := by
  classical
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := hr
  have hZf : Z₂.Finite := hZ ▸ hZ₀.union (finite_range _)
  have hW₂ : W.pts ⊆ Z₂ := hW.trans (hZ ▸ subset_union_left)
  -- the vector field
  have hκ : (-(Complex.I / 2) : ℂ) ≠ 0 := neg_ne_zero.2 (div_ne_zero Complex.I_ne_zero two_ne_zero)
  obtain ⟨𝒟⟩ := exists_discAtlas (X := X.conn) X.j hZf
  choose β hβ using fun p => (ht p).2 (-𝒦.L p (r (𝓁.fl (𝒦.pt p)), 0))
  obtain ⟨M₀, hM₀, hF⟩ := (𝒱₂.cmul hκ).exists_variation_fields (X := X.conn) 𝒟 hZf 𝓁.cyl_clopen (hs.cmul (X := X.conn) hκ) (C := {p // 𝒦.pt p ∈ 𝓁.cyl}) (z := fun p => 𝒦.pt p.1) (fun p q hpq => Subtype.ext (𝒦.inj hpq)) (fun p => hZ ▸ Or.inr ⟨p.1, rfl⟩) fun p => p.2
  obtain ⟨v, (F : X.S → E2), f1, f2, f3, f4, f5, -, -⟩ := hF fun p => β p.1
  have f0 : ∀ x ∈ Z₀, F x = 0 := fun x hx => f4 x (hZ ▸ Or.inl hx) (by rintro ⟨p, rfl⟩; exact hP _ hx)
  have f2' : IsDbar X.j F ((Complex.I / 2) • (𝒱₂.A 0 - 𝒱₂.A v)).val := by
    have e : (Complex.I / 2) • (𝒱₂.A 0 - 𝒱₂.A v) = (𝒱₂.cmul hκ).A v := by
      change _ = (-(Complex.I / 2)) • 𝒱₂.A v
      rw [map_zero, zero_sub, smul_neg, neg_smul]
    rw [e]; exact f2
  obtain ⟨q, hq⟩ := exists_reps_tanField (m := m) (hℓ := hℓ) (𝒜 := 𝒜) (h := h) D₁ hW₂ hW₂ hW f1 f0 f2'
  let x₃ : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := w.2 + (q + cylShiftMap 𝒜 h D₁ hℓ m 𝓁 r)
  have hx : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y x₃ = fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w.2 + (tanField Φ a u F y + 𝓁.cylF ι r y) := fun y hy => by
    rw [map_add, map_add, hq y hy, reps_cylShift 𝒜 h D₁ hℓ m 𝓁 r y hy]
  have hoff : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y x₃ = fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w.2 := fun y hy hc => by
    rw [hx y hy, tanField, f5 y hc, map_zero, 𝓁.cylF_notMem r hc, add_zero, add_zero]
  have hl : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x₃ = 0 := by
    rw [← l1]
    refine funext fun i => ?_
    rw [𝓁.lev_apply, 𝓁.lev_apply]
    exact 𝓁.lvl_congr fun x hx => hoff x (𝓁.off i x hx) (𝓁.cyl_anchor i x hx)
  refine ⟨(w.1 + v, x₃), funext fun p => ?_, hl, r, Y + F, a1.add f1, fun x hx => by rw [Pi.add_apply, a2 x hx, f0 x hx, add_zero], ?_, fun y hy => ?_⟩
  · have c1 : 𝒦.L p (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (𝒦.pt p) w.2 - (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 (𝓁.fl (𝒦.pt p)), 0)) = 0 := congrFun e1 p
    change 𝒦.L p (fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (𝒦.pt p) x₃ - (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ x₃ (𝓁.fl (𝒦.pt p)), 0)) = 0
    rw [hl]
    rw [l1] at c1
    by_cases hp : 𝒦.pt p ∈ 𝓁.cyl
    · have c2 : 𝒦.L p (tanField Φ a u F (𝒦.pt p)) = -𝒦.L p (r (𝓁.fl (𝒦.pt p)), 0) := by
        rw [tanField, show F (𝒦.pt p) = β p from f3 ⟨p, hp⟩]; exact hβ p
      rw [hx _ (𝒦.off p), 𝓁.cylF_mem r hp, add_sub_right_comm, map_add, c1, zero_add, map_add, c2, neg_add_cancel]
    · rw [hoff _ (𝒦.off p) hp, c1]
  · have h5 := a3.add a1 f1 f2'
    refine (congrArg (IsDbar X.j _) (funext fun x => ?_)).mp h5
    have e2 : (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A (w.1 + v)) = (Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w.1) + (Complex.I / 2) • (𝒱₂.A 0 - 𝒱₂.A v) := by
      rw [← smul_add, map_add, map_zero]; congr 1; abel
    change _ = ((Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A (w.1 + v))).val x
    rw [e2]; rfl
  · change fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y x₃ = _
    rw [hx y hy, a4 y hy, tanField_add, one_smul, zero_smul, sub_zero]; abel

end Rel

/-! ## 4. The isomorphism -/

variable (𝒜 h) (ho : HasOrbitEnds W J a u) (D₀ D₁) (hℓ m)
  {𝓁 𝓁' : FloorLevels W I} (hfl : 𝓁'.fl = 𝓁.fl) (hcyl : 𝓁'.cyl = 𝓁.cyl) {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [CompleteSpace V₂] (𝒱₁ : DomainVar X.j Z₁ V₁) (𝒱₂ : DomainVar X.j Z₂ V₂) {P₁ P₂ : Type} [Fintype P₁] [Fintype P₂] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)]
  [∀ p, CompleteSpace (N₁ p)] {N₂ : P₂ → Type} [∀ p, NormedAddCommGroup (N₂ p)] [∀ p, NormedSpace ℝ (N₂ p)] [∀ p, FiniteDimensional ℝ (N₂ p)] [∀ p, CompleteSpace (N₂ p)] {𝒦₁ : PointCon 𝓁 ι P₁ N₁} {𝒦₂ : PointCon 𝓁' ι P₂ N₂}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (ht₁ : 𝒦₁.IsTransversal Φ a u) (ht₂ : 𝒦₂.IsTransversal Φ a u)
  (c₁ : ConstraintCut (𝒦₁.conV 𝒜 h D₀ hℓ m V₁) X₁) (c₂ : ConstraintCut (𝒦₂.conV 𝒜 h D₁ hℓ m V₂) X₂) (τ : Or (Orientation.zK (I → ℝ)))

/-- Every element with `e = 0` and `ℓ = 0` is a value of the inclusion. -/
theorem exists_floorSplit_incl {w : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} (e3 : 𝒦₂.conV 𝒜 h D₁ hℓ m V₂ w = 0) (l3 : 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ w.2 = 0) :
    ∃ y, c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl y) = w := exists_cutSplit_incl c₂ _ _ _ _ _ _ e3 l3

include hfl hcyl ht₁ ht₂ τ in
/-- Every element of the first space of variables is related to one of the second, with a common shift of all components. -/
theorem exists_related_zero [Nonempty X.S] (hs₂ : 𝒱₂.SplitsOff 𝓁.cyl) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) (x : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)) :
    ∃ y : LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ),
      IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x)) (c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl y)) 0 := by
  obtain ⟨Θ, -, h1, -⟩ := floorSecOr_indep 𝒜 h ho hℓ m hfl hcyl 𝒱₁ 𝒱₂ hW₁ hW₂ ht₁ ht₂ c₁ c₂ τ hZ₀ hW hZ₁ hZ₂ hP₁ hP₂ hol₁ hol₂
  have h2 := (h1 x).congr (𝓁 := 𝓁') hfl.symm hcyl.symm
  obtain ⟨w₃, e3, l3, r3⟩ := exists_related_shift (𝒦 := 𝒦₂) (hcyl.symm ▸ hs₂) hZ₀ hW hZ₂ hP₂ ht₂ (c₂.e_incl _) (lev_floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂ (Θ x)) h2
  obtain ⟨z, hz⟩ := exists_floorSplit_incl 𝒜 h D₁ hℓ m ho 𝒱₂ hW₂ c₂ e3 l3
  exact ⟨z, by rw [hz]; exact r3.congr hfl hcyl⟩

include hfl hcyl ht₁ ht₂ τ in
/-- **The isomorphism of the variables for two choices**: `M x` is related to `x`, with the same shift on all components of the floor. The families of variations split off the trivial cylinders. -/
theorem exists_iso_related [Nonempty X.S] (hs₁ : 𝒱₁.SplitsOff 𝓁.cyl) (hs₂ : 𝒱₂.SplitsOff 𝓁.cyl) (hZ₀ : Z₀.Finite) (hW : W.pts ⊆ Z₀) (hZ₁ : Z₁ = Z₀ ∪ range 𝒦₁.pt) (hZ₂ : Z₂ = Z₀ ∪ range 𝒦₂.pt) (hP₁ : ∀ p, 𝒦₁.pt p ∉ Z₀) (hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀)
    (hol₁ : holFields X.j Z₁ = ⊥) (hol₂ : holFields X.j Z₂ = ⊥) :
    ∃ M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ),
      ∀ x, IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (c₁.incl ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁).incl x)) (c₂.incl ((floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂).incl (M x))) 0 := by
  let A := LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)
  let B := LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ) : X₂ →ₗ[ℝ] I → ℝ)
  have : CompleteSpace A := (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ)).isClosed_ker.completeSpace_coe
  have : CompleteSpace B := (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ)).isClosed_ker.completeSpace_coe
  let d₁ := floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁
  let d₂ := floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂
  let i₁ : A →L[ℝ] V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := c₁.incl ∘L d₁.incl
  let i₂ : B →L[ℝ] V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := c₂.incl ∘L d₂.incl
  have inj₁ : Injective i₁ := c₁.incl_injective.comp fun x y hxy => by
    have := congrArg (fun z => (d₁.toE z).2) hxy
    exact (congrArg Prod.snd (d₁.toE_incl x)).symm.trans (this.trans (congrArg Prod.snd (d₁.toE_incl y)))
  have inj₂ : Injective i₂ := c₂.incl_injective.comp fun x y hxy => by
    have := congrArg (fun z => (d₂.toE z).2) hxy
    exact (congrArg Prod.snd (d₂.toE_incl x)).symm.trans (this.trans (congrArg Prod.snd (d₂.toE_incl y)))
  have E₁ : ∀ x, 𝒦₁.conV 𝒜 h D₀ hℓ m V₁ (i₁ x) = 0 := fun x => c₁.e_incl _
  have E₂ : ∀ x, 𝒦₂.conV 𝒜 h D₁ hℓ m V₂ (i₂ x) = 0 := fun x => c₂.e_incl _
  have L₁ : ∀ x, 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (i₁ x).2 = 0 := fun x => lev_floorSplit 𝒜 h ho D₀ hℓ m 𝒱₁ 𝒦₁ hW₁ c₁ x
  have L₂ : ∀ x, 𝓁'.lev m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ (i₂ x).2 = 0 := fun x => lev_floorSplit 𝒜 h ho D₁ hℓ m 𝒱₂ 𝒦₂ hW₂ c₂ x
  have hs₂' : 𝒱₂.SplitsOff 𝓁'.cyl := hcyl.symm ▸ hs₂
  have hs₁' : 𝒱₁.SplitsOff 𝓁'.cyl := hcyl.symm ▸ hs₁
  have r0 : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ 0) (i₂ 0) 0 := ⟨0, isRelatedBy_of_values (by
    rw [map_zero, map_zero]; exact (map_zero 𝒱₁.A).trans (map_zero 𝒱₂.A).symm) fun y hy => by
      rw [map_zero, map_zero, map_zero, map_zero]
      exact ((map_zero _).trans (by rw [Pi.zero_apply, smul_zero, sub_zero, add_zero]; exact (map_zero _).symm))⟩
  have ra : ∀ {x y x' y'} (c : ℝ), IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x) (i₂ y) 0 → IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ x') (i₂ y') 0 → IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ (x + c • x')) (i₂ (y + c • y')) 0 :=
    fun c ⟨r, h1⟩ ⟨r', h2⟩ => ⟨_, by rw [map_add, map_smul, map_add, map_smul]; exact h1.add_smul c h2⟩
  let G : Submodule ℝ (A × B) :=
    { carrier := {p | IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 (i₁ p.1) (i₂ p.2) 0}
      zero_mem' := r0
      add_mem' := fun {p q} hp hq => by
        have h1 := ra 1 hp hq
        rwa [one_smul, one_smul] at h1
      smul_mem' := fun c p hp => by
        have h1 := ra c r0 hp
        rwa [zero_add, zero_add] at h1 }
  have hG : IsClosed (G : Set (A × B)) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    let S : Set G.topologicalClosure := {z | (z : A × B) ∈ G}
    have hS : Dense S := by
      rw [Subtype.dense_iff]
      intro z hz
      refine closure_mono (fun w hw => ?_) hz
      exact ⟨⟨w, subset_closure hw⟩, hw, rfl⟩
    exact isRelated_of_dense (hZ₂ ▸ hZ₀.union (finite_range _)) hol₂ (i₁ ∘L (.fst ℝ A B) ∘L G.topologicalClosure.subtypeL) (i₂ ∘L (.snd ℝ A B) ∘L G.topologicalClosure.subtypeL) hS (fun z hz => hz) ⟨p, hp⟩
  refine exists_equiv_of_graph G hG (fun x => ?_) (fun y hy => ?_) (fun y => ?_) fun x hx => ?_
  · exact exists_related_zero 𝒜 h D₀ D₁ hℓ m ho hfl hcyl 𝒱₁ 𝒱₂ hW₁ hW₂ ht₁ ht₂ c₁ c₂ τ hs₂ hZ₀ hW hZ₁ hZ₂ hP₁ hP₂ hol₁ hol₂ x
  · exact inj₂ (IsRelated.eq ho hs₂' hZ₂ hol₂ ht₂ (E₂ _) (E₂ _) (L₂ _) (L₂ _) (IsRelated.congr hfl.symm hcyl.symm hy) (IsRelated.congr hfl.symm hcyl.symm r0))
  · obtain ⟨x, hx⟩ := exists_related_zero 𝒜 h D₁ D₀ hℓ m ho hfl.symm hcyl.symm 𝒱₂ 𝒱₁ hW₂ hW₁ ht₂ ht₁ c₂ c₁ τ hs₁' hZ₀ hW hZ₂ hZ₁ hP₂ hP₁ hol₂ hol₁ y
    exact ⟨x, IsRelated.symm (hx.congr hfl hcyl)⟩
  · exact inj₁ (IsRelated.eq ho hs₁ hZ₁ hol₁ ht₁ (E₁ _) (E₁ _) (L₁ _) (L₁ _) (IsRelated.symm hx) (IsRelated.symm r0))

end One

/-! ## 5. Two surfaces -/

section Two

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')
  {X Y : NodedSurface} (e : X.Iso Y) {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  (D₀ : PunctChoice W J a u) (D₁ : PunctChoice W' J a' u') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) {I : Type} [Fintype I] [DecidableEq I]
  [Nonempty X.S] [Nonempty Y.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  (𝒱 : DomainVar X.j Z V) (𝒱' : DomainVar Y.j Z' V') {𝓁 : FloorLevels W I} {𝓁' : FloorLevels W' I} {P P' : Type} [Fintype P] [Fintype P']
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] {N' : P' → Type} [∀ p, NormedAddCommGroup (N' p)] [∀ p, NormedSpace ℝ (N' p)] [∀ p, FiniteDimensional ℝ (N' p)] [∀ p, CompleteSpace (N' p)]
  (𝒦 : PointCon 𝓁 ι P N) (𝒦' : PointCon 𝓁' ι' P' N') (hW : W.pts ⊆ Z) (hW' : W'.pts ⊆ Z') (ht : 𝒦.IsTransversal Φ a u) (ht' : 𝒦'.IsTransversal Φ' a' u')
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c₁ : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁) (c₂ : ConstraintCut (𝒦'.conV 𝒜' h' D₁ hℓ m V') X₂)
  [DecidableEq W.Γ] [DecidableEq W'.Γ] {𝒪 : OrbitData W J a u} {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU' : 𝒪'.Uses 𝔉 m) (τ : Or (Orientation.zK (I → ℝ)))

include hc hl ha hu ht ht' hU' τ in
/-- **The isomorphism of the variables for two surfaces**: `M x` describes the variation `x` on the other surface, up to a vector field and a shift of the floor which is the same on all components. The assumptions are those of `floorSurfOr_transfer`, which gives the orientation for `M`. -/
theorem exists_iso_relatedAlong (hfl : ∀ y, 𝓁'.fl (e.φ y) = 𝓁.fl y) (hcyl : ∀ y, e.φ y ∈ 𝓁'.cyl ↔ y ∈ 𝓁.cyl) (hs : 𝒱.SplitsOff 𝓁.cyl) (hs' : 𝒱'.SplitsOff 𝓁'.cyl) (hZ₀ : Z₀.Finite) (hWZ : W.pts ⊆ Z₀) (hZZ : e.φ ⁻¹' Z₀' = Z₀)
    (hZ : Z = Z₀ ∪ range 𝒦.pt) (hZ' : Z' = Z₀' ∪ range 𝒦'.pt) (hP : ∀ p, 𝒦.pt p ∉ Z₀) (hP' : ∀ p, 𝒦'.pt p ∉ Z₀') (hol : holFields X.j Z = ⊥) (hol' : holFields Y.j Z' = ⊥)
    {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ M : LinearMap.ker (cutLevel c₁ (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ) ≃L[ℝ] LinearMap.ker (cutLevel c₂ (𝓁'.lev m (isMatched_mapBundle 𝒜' h') (D₁.fields 𝒜' h') hℓ) : X₂ →ₗ[ℝ] I → ℝ),
      ∀ x, IsRelatedAlong 𝒜 𝒜' e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 (c₁.incl ((floorSplit 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒱 𝒦 hW c₁).incl x)) (c₂.incl ((floorSplit 𝒜' h' 𝒪'.hasOrbitEnds D₁ hℓ m 𝒱' 𝒦' hW' c₂).incl (M x))) 0 := by
  -- the data of `Y` composed with `e`
  let D₂ := D₁.pullL hc hl ha hu
  let 𝒦₂ := 𝒦'.pull hc 𝒜 𝒜' u'
  let 𝒱₂ := 𝒱'.pull e
  have ht₂ : 𝒦₂.IsTransversal Φ a u := 𝒦'.isTransversal_pull hc 𝒜 𝒜' hl ha hu h' ht'
  have hW₂ : W.pts ⊆ e.φ ⁻¹' Z' := fun x hx => hW' ((hc.pts x).1 hx)
  obtain ⟨c₃, -⟩ := ConstraintCut.exists_ofKer (𝒦₂.conV_surjective (V := V') 𝒜 h D₂ hℓ m ht₂)
  obtain ⟨T, Θ, hΘ, hT, h1, h2⟩ := floorSurfOr_iso 𝒜 𝒜' hc hl ha hu h h' D₁ hℓ m 𝒱' 𝒦' hW₂ hW' ht₂ ht' c₃ c₂ hU' hn hn' e₁ hm hm' τ
  have hZ₂ : e.φ ⁻¹' Z' = Z₀ ∪ range 𝒦₂.pt := by
    ext y
    rw [hZ', ← hZZ, preimage_union]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, (congrArg e.φ.symm hp).trans (e.φ.symm_apply_apply y)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, (e.φ.apply_symm_apply _).symm⟩
  have hP₂ : ∀ p, 𝒦₂.pt p ∉ Z₀ := fun p hp => hP' p (by
    rw [← hZZ] at hp
    have : e.φ (e.φ.symm (𝒦'.pt p)) ∈ Z₀' := hp
    rwa [e.φ.apply_symm_apply] at this)
  have hcyl₂ : (𝓁'.pull hc).cyl = 𝓁.cyl := ext hcyl
  have hs₂ : 𝒱₂.SplitsOff 𝓁.cyl := hcyl₂ ▸ hs'.pull e
  obtain ⟨M, hM⟩ := exists_iso_related 𝒜 h D₀ D₂ hℓ m 𝒪.hasOrbitEnds (𝓁 := 𝓁) (𝓁' := 𝓁'.pull hc) (funext hfl) hcyl₂ 𝒱 𝒱₂ hW hW₂ ht ht₂ c₁ c₃ τ hs hs₂ hZ₀ hWZ hZ hZ₂ hP hP₂ hol (holFields_pull e hol')
  refine ⟨M.trans Θ, fun x => ?_⟩
  obtain ⟨r, η, k1, k2, k3, k4⟩ := hM x
  obtain ⟨j1, j2⟩ := h1 (M x)
  refine ⟨r, η, k1, k2, ?_, fun y hy => (j2 y hy).trans (congrArg _ (k4 y hy))⟩
  rw [← j1] at k3; exact k3

end Two

end SFT
