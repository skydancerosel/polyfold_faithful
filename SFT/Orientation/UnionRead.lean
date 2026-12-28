import SFT.Orientation.LooseUnion
import SFT.Orientation.FloorCurveOf
import SFT.Orientation.FloorCoordForms
import SFT.Orientation.FloorCoordUniqueT

/-!
# Variations up to vector fields, on a surface and on its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3.

A variation of a map on a surface has a variation `A` of the complex structure and values `φ`. Two descriptions of the same variation differ by a vector field with zeros at the special points, and by a shift in the direction `∂_a`.

* `VarRel`: this relation, with the shift `r`; it is an equivalence relation with `r` additive, and it can be restricted along holomorphic embeddings (`VarRel.emb`, `VarRel.part`).
* **`VarRel.eq_zero`**: an element with constraints and level `0` which is related to `0` is `0`, and the shift is `0`.
* `CentreSetup.Reads`: a tangent vector of the polyfold at a building without nodes has given values and a given variation on a surface.
* **`CentreSetup.exists_glue_any`**: the orientation at the centre, read on any surface isomorphic to the one of the chart, for any choice of the points, the variations and the anchor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-! ## 1. The relation -/

section Rel

variable {X Y : NodedSurface} (P : Set X.S) (Φ) (a : X.S → ℝ) (u : X.S → Q) (Z₀ : Set X.S)

/-- **Two descriptions `(φ, A)`, `(φ', A')` of the same variation**: `φ' = φ + T(a,u) η + r ∂_a` outside `P`, for a vector field `η` which vanishes on `Z₀`, with `∂̄ η = (i/2) (A - A')`. -/
def VarRel (φ : X.S → ℝ × (ι → ℝ)) (A : Omega01 X.j) (φ' : X.S → ℝ × (ι → ℝ)) (A' : Omega01 X.j) (r : ℝ) : Prop :=
  ∃ η : X.S → E2, SmoothVectorField η ∧ (∀ x ∈ Z₀, η x = 0) ∧ IsDbar X.j η ((Complex.I / 2) • (A - A')).val ∧ ∀ y ∉ P, φ' y = φ y + (tanField Φ a u η y + (r, 0))

variable {P Φ a u Z₀} {φ φ' φ'' : X.S → ℝ × (ι → ℝ)} {A A' A'' : Omega01 X.j} {r r' : ℝ}

theorem VarRel.of_shift (hA : A = A') (h : ∀ y ∉ P, φ' y = φ y + (r, 0)) : VarRel Φ P a u Z₀ φ A φ' A' r := by
  refine ⟨fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, ?_, fun y hy => ?_⟩
  · rw [hA, sub_self, smul_zero]; exact isDbar_zero
  · have e : tanField Φ a u (fun _ => 0) y = 0 := map_zero (X.d (ambMap Φ a u) y)
    rw [h y hy, e, zero_add]

theorem VarRel.trans (h1 : VarRel Φ P a u Z₀ φ A φ' A' r) (h2 : VarRel Φ P a u Z₀ φ' A' φ'' A'' r') : VarRel Φ P a u Z₀ φ A φ'' A'' (r + r') := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  obtain ⟨Y', b1, b2, b3, b4⟩ := h2
  refine ⟨fun x => Y x + Y' x, a1.add b1, fun x hx => by change Y x + Y' x = 0; rw [a2 x hx, b2 x hx, add_zero], ?_, fun y hy => ?_⟩
  · refine (congrArg (IsDbar X.j fun x => Y x + Y' x) (funext fun x => ?_)).mp (IsDbar.add a1 b1 a3 b3)
    have e1 : (Complex.I / 2) • (A - A'') = (Complex.I / 2) • (A - A') + (Complex.I / 2) • (A' - A'') := by
      rw [← smul_add]; congr 1; abel
    rw [e1]; rfl
  · have e : tanField Φ a u (fun x => Y x + Y' x) y = tanField Φ a u Y y + tanField Φ a u Y' y := map_add (X.d (ambMap Φ a u) y) _ _
    have e2 : ((r + r', 0) : ℝ × (ι → ℝ)) = (r, 0) + (r', 0) := Prod.ext rfl (add_zero _).symm
    rw [b4 y hy, a4 y hy, e, e2]; abel

theorem VarRel.symm (h1 : VarRel Φ P a u Z₀ φ A φ' A' r) : VarRel Φ P a u Z₀ φ' A' φ A (-r) := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  have b := isDbar_sub smoothVectorField_zero a1 (isDbar_zero (k := X.j)) a3
  have b0 : SmoothVectorField fun x => (0 : E2) - Y x := by
    have := a1.smul (-1); simpa only [neg_one_smul, zero_sub] using this
  refine ⟨fun x => 0 - Y x, b0, fun x hx => by change 0 - Y x = 0; rw [a2 x hx, sub_zero], ?_, fun y hy => ?_⟩
  · refine (congrArg (IsDbar X.j fun x => 0 - Y x) (funext fun x => ?_)).mp b
    have e1 : (Complex.I / 2) • (A' - A) = 0 - (Complex.I / 2) • (A - A') := by
      rw [← neg_sub A A', smul_neg, zero_sub]
    rw [e1]; rfl
  · have e : tanField Φ a u (fun x => 0 - Y x) y = 0 - tanField Φ a u Y y := (map_sub (X.d (ambMap Φ a u) y) _ _).trans (congrArg (· - _) (map_zero _))
    have e2 : ((-r, 0) : ℝ × (ι → ℝ)) = -(r, 0) := Prod.ext rfl neg_zero.symm
    rw [a4 y hy, e, e2]; abel

theorem VarRel.congr {ψ ψ' : X.S → ℝ × (ι → ℝ)} (h1 : VarRel Φ P a u Z₀ φ A φ' A' r) (h : ∀ y ∉ P, ψ y = φ y) (h' : ∀ y ∉ P, ψ' y = φ' y) : VarRel Φ P a u Z₀ ψ A ψ' A' r := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1
  exact ⟨Y, a1, a2, a3, fun y hy => by rw [h y hy, h' y hy, a4 y hy]⟩

/-- **The restriction along a holomorphic embedding** `f`, for maps with `T(a,u) ∘ Tf = T(a',u')`. -/
theorem VarRel.emb [Nonempty Y.S] (f : HolEmb Y.j X.j) {P' Z' : Set Y.S} {a' : Y.S → ℝ} {u' : Y.S → Q} (hP : ∀ y ∉ P', f.f y ∉ P) (hZ : MapsTo f.f Z' Z₀) (hd : ∀ y ∉ P', ∀ v, X.d (ambMap Φ a u) (f.f y) (tf f.f y v) = Y.d (ambMap Φ a' u') y v)
    (h1 : VarRel Φ P a u Z₀ φ A φ' A' r) : VarRel Φ P' a' u' Z' (fun y => φ (f.f y)) (f.pullΩ A) (fun y => φ' (f.f y)) (f.pullΩ A') r := by
  obtain ⟨η, a1, a2, a3, a4⟩ := h1
  have : Nonempty X.S := ⟨f.f (Classical.arbitrary _)⟩
  obtain ⟨b1, b2⟩ := f.pullV_mem hZ (ξ := η) ⟨a1, a2⟩
  refine ⟨f.pullV η, b1, b2, ?_, fun y hy => ?_⟩
  · have k := f.isDbar_pull (X := X.conn) (X' := Y.conn) a1 a3
    have e : f.pullΩ ((Complex.I / 2) • (A - A')) = (Complex.I / 2) • (f.pullΩ A - f.pullΩ A') := by rw [map_smul, map_sub]
    exact (congrArg (fun B : Omega01 Y.j => IsDbar Y.j (f.pullV η) B.val) e).mp k
  · have e : tanField Φ a' u' (f.pullV η) y = tanField Φ a u η (f.f y) := (hd y hy _).symm.trans (congrArg (X.d (ambMap Φ a u) (f.f y)) (f.tf_tg y (η (f.f y))))
    rw [e]; exact a4 _ (hP y hy)

end Rel

section Part

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] (p : ∀ i, (𝒰.surf i).S)

include 𝒜 h in
/-- **The restriction to a part.** -/
theorem VarRel.part {Z₀ : Set X.S} {φ φ' : X.S → ℝ × (ι → ℝ)} {A A' : Omega01 X.j} {r : ℝ} (h1 : VarRel Φ W.pts a u Z₀ φ A φ' A' r) (i : Bool) :
    VarRel Φ (𝒰.sys i).pts (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) (𝒰.val i ⁻¹' Z₀) (fun y => φ (𝒰.val i y)) ((𝒰.emb p i).pullΩ A) (fun y => φ' (𝒰.val i y)) ((𝒰.emb p i).pullΩ A') r :=
  have : Nonempty (𝒰.surf i).S := ⟨p i⟩
  h1.emb (𝒰.emb p i) (fun _ hy h1 => hy ((pts_restr (𝒰.sat i)).2 h1)) (fun _ hy => hy) fun y hy v => by
    have h2 := tanField_part 𝒰 i h 𝒜 (fun _ => v) hy
    rw [𝒰.tf_emb p i y]; exact h2.symm

end Part

section Zero

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u} {D₀ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty X.S] {Z₀ Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {𝒱 : DomainVar X.j Z V} {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N}

/-- **Uniqueness.** An element of `{e = 0, ℓ = 0}` on a floor without trivial cylinders which is related to `0` is `0`, and the shift is `0`. -/
theorem VarRel.eq_zero (ho : HasOrbitEnds W J a u) (hcyl : 𝓁.cyl = ∅) (hZ : Z = Z₀ ∪ range 𝒦.pt) (hol : holFields X.j Z = ⊥) (ht : 𝒦.IsTransversal Φ a u) {w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    (e1 : 𝒦.conV 𝒜 h D₀ hℓ m V w = 0) (l1 : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 = 0) {r : ℝ} (hr : VarRel Φ W.pts a u Z₀ 0 0 (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2) (𝒱.A w.1) r) : w = 0 ∧ r = 0 := by
  have hs : 𝒱.SplitsOff 𝓁.cyl := splitsOff_of_empty hcyl
  obtain ⟨η, k1, k2, k3, k4⟩ := hr
  have r1 : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱 𝒱 𝓁 (0 : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) 0 0 := ⟨0, isRelatedBy_of_values rfl fun y _ => by rw [map_zero, Pi.zero_apply, zero_smul, sub_zero, add_zero]⟩
  have r2 : IsRelated 𝒜 h D₀ D₀ hℓ m Z₀ 𝒱 𝒱 𝓁 (0 : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) w 0 := by
    refine ⟨fun _ => r, η, k1, k2, ?_, fun y hy => ?_⟩
    · have e : 𝒱.A (0 : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).1 = 0 := map_zero _
      rw [e]; exact k3
    · have e : fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y (0 : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ).2 = 0 := map_zero _
      rw [e, zero_smul, sub_zero]; exact k4 y hy
  refine ⟨(IsRelated.eq ho hs hZ hol ht (map_zero _) e1 (map_zero (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ)) l1 r1 r2).symm, ?_⟩
  have k := off_cyl (𝒱₂ := 𝒱) (r := fun _ => r) hs hZ hol ht e1 l1 k1 k2 k3 (fun y _ => by rw [zero_sub, smul_neg]; rfl) fun y hy _ => (k4 y hy).trans (zero_add _)
  exact congrFun k.1 (Classical.arbitrary I)

/-- The relation of the floors, without trivial cylinders. -/
theorem varRel_of_isRelated {D₁ : PunctChoice W J a u} {Z' : Set X.S} {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {𝒱' : DomainVar X.j Z' V'} [Unique I] (hcyl : 𝓁.cyl = ∅) {w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ}
    {w' : V' × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱 𝒱' 𝓁 w w' t) :
    ∃ r, VarRel Φ W.pts a u Z₀ (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2) (𝒱.A w.1) (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w'.2) (𝒱'.A w'.1) r := by
  obtain ⟨r, η, k1, k2, k3, k4⟩ := hr
  refine ⟨r default, η, k1, k2, k3, fun y hy => (k4 y hy).trans ?_⟩
  rw [𝓁.cylF_notMem r (hcyl ▸ notMem_empty y), smul_zero, sub_zero]
  exact congrArg (fun k => _ + (_ + ((r k, 0) : ℝ × (ι → ℝ)))) (Subsingleton.elim (𝓁.fl y) default)

end Zero

/-! ## 2. A composition -/

/-- Two gluing maps one after the other, where the first one is the identity on the second spaces. -/
theorem Orientation.exists_glue_comp {A₁ A₂ A₃ F F₃ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [CompleteSpace A₁] [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [CompleteSpace A₂] [NormedAddCommGroup A₃] [NormedSpace ℝ A₃] [CompleteSpace A₃] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃] {T₁ : FredholmOp A₁ F} {T₂ : FredholmOp A₂ F} {T₃ : FredholmOp A₃ F₃} {Θ : A₁ ≃L[ℝ] A₂} (hΘ : Orientation.Near Θ (ContinuousLinearEquiv.refl ℝ F) T₁ T₂)
    {r₁ : Or T₁} {r₂ : Or T₂} {r₃ : Or T₃} (h₁ : glue hΘ r₁ = r₂) {α : A₂ ≃L[ℝ] A₃} {γ : F ≃L[ℝ] F₃} (nc : Orientation.Near α γ T₂ T₃) (h₂ : glue nc r₂ = r₃) :
    ∃ (α' : A₁ ≃L[ℝ] A₃) (γ' : F ≃L[ℝ] F₃) (n : Orientation.Near α' γ' T₁ T₃), (∀ t, Θ (α'.symm t) = α.symm t) ∧ (∀ k, γ'.symm k = γ.symm k) ∧ glue n r₁ = r₃ :=
  ⟨Θ.trans α, (ContinuousLinearEquiv.refl ℝ F).trans γ, hΘ.trans nc, fun t => Θ.apply_symm_apply _, fun _ => rfl,
    (glue_glue hΘ nc (hΘ.trans nc) r₁).symm.trans ((congrArg (glue nc) h₁).trans h₂)⟩

/-! ## 3. Tangent vectors of the polyfold -/

section Read

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
  {X₀ : NodedSurface} (W₀ : EndSystem X₀) (𝒜 : Ambient J Φ) (u₀ : X₀.S → Q) (e : X₀.Iso S.T.i.X.Srf)

theorem of_map_eq {α β : Type*} {f : α → β} {P : α → β → Prop} (h : ∀ x, P x (f x)) {x : α} {y : β} (e : f x = y) : P x y := e ▸ h x

/-- **The tangent vector `t` has the values `φ` and the variation `A`** on the surface `X₀`, which `e` maps to the surface of the chart of `S`. -/
def CentreSetup.Reads (t : ↥p.T) (φ : X₀.S → ℝ × (ι → ℝ)) (A : Omega01 X₀.j) : Prop :=
  ∃ w' : DomX S.T.i.X S.𝒜 S.h, IsVarOf S.D₀ ((p.transferT (S.T.centrePt S.T.mem hys) t : ↥(S.T.centrePt S.T.mem hys).T) : (S.T.centrePt S.T.mem hys).c.φ.model.E 0) w' ∧ A = (isoHol e).pullΩ (S.T.i.X.𝓕.domainVar.A w'.1) ∧
    ∀ z ∉ W₀.pts, 𝒜.aP (Φ (u₀ z)) (φ z) = φ z ∧ fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (e.φ z) w'.2 = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z (φ z)

variable {S W₀ 𝒜 u₀ e} [Fintype W₀.Γ] [DecidableEq W₀.Γ]

/-- The values and the variation are determined by the tangent vector. -/
theorem CentreSetup.Reads.unique (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z)) {t : ↥p.T} {φ φ' : X₀.S → ℝ × (ι → ℝ)} {A A' : Omega01 X₀.j} (h1 : S.Reads W₀ 𝒜 u₀ e t φ A) (h2 : S.Reads W₀ 𝒜 u₀ e t φ' A') : A = A' ∧ ∀ z ∉ W₀.pts, φ z = φ' z := by
  obtain ⟨w, a1, a2, a3⟩ := h1
  obtain ⟨w', b1, b2, b3⟩ := h2
  obtain rfl : w = w' := a1.eq S.𝒪.hasOrbitEnds b1
  exact ⟨a2.trans b2.symm, fun z hz => tanG_injOn 𝒜 S.𝒜 e hu hz (a3 z hz).1 (b3 z hz).1 ((a3 z hz).2.symm.trans (b3 z hz).2)⟩

variable {a₀ : X₀.S → ℝ} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀) (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {r : X₀.S → ℝ} (hlc : IsLocallyConstant r) (hx : ∀ z ∉ W₀.pts, a₀ z = S.T.i.X.B.a (e.φ z) + r z) (hu : ∀ z ∉ W₀.pts, u₀ z = S.T.i.X.B.u (e.φ z))
  {K : Type} [Fintype K] [DecidableEq K] [Unique K] [Nonempty X₀.S]

set_option maxHeartbeats 4000000 in
/-- **The orientation at the centre, read on the surface `X₀` with any choices**: any family `𝒱` of variations, any anchor, any points with constraints, any coordinates `c`. The building has no trivial cylinder. The element of the floor `X₀` which belongs to a tangent vector `t` is related to the values and the variation of `t`. -/
theorem CentreSetup.exists_glue_any (hcy : ∀ z, ¬ S.T.i.X.B.IsTrivialCyl z) (hd : ⟦R⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet R.F)
    (D₀ : PunctChoice W₀ J a₀ u₀) {Z : Set X₀.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X₀.j Z V) {𝓁 : FloorLevels W₀ K} (hcyl : 𝓁.cyl = ∅)
    {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W₀.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a₀ u₀)
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h₀ D₀ (le_refl 2) 0 V) X₁)
    (hZ : Z = e.φ ⁻¹' S.T.i.X.B.special ∪ range 𝒦.pt) (hP : ∀ p, 𝒦.pt p ∉ e.φ ⁻¹' S.T.i.X.B.special) (hol : holFields X₀.j Z = ⊥)
    {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {l₀ : List W₀.Γ} (hl : l₀.Nodup) (hl' : ∀ x, x ∈ l₀) (e₁ : S.l = l₀.map (along_map hc 𝒜 hlc hx hu h₀ S.h).pt) (hϑ : ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 hlc hx hu h₀ S.h).pt x))) 0) :
    ∃ (α : LinearMap.ker (cutLevel c (𝓁.lev 0 (isMatched_mapBundle 𝒜 h₀) (D₀.fields 𝒜 h₀) (le_refl 2)) : X₁ →ₗ[ℝ] K → ℝ) ≃L[ℝ] ↥p.T) (γ : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0 ≃L[ℝ] ↥p.K)
      (nc : Orientation.Near α γ (floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒱 𝒦 hW c).op (ptOpr hF.2 p hT)),
      (∀ t : ↥p.T, ∃ φ A, S.Reads W₀ 𝒜 u₀ e t φ A) ∧
      (∀ (t : ↥p.T) φ A, S.Reads W₀ 𝒜 u₀ e t φ A → ∃ r, VarRel Φ W₀.pts a₀ u₀ (e.φ ⁻¹' S.T.i.X.B.special) (fun z => fullEv 0 (isMatched_mapBundle 𝒜 h₀) (D₀.fields 𝒜 h₀) (le_refl 2) z (c.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒱 𝒦 hW c).incl (α.symm t))).2)
        (𝒱.A (c.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒱 𝒦 hW c).incl (α.symm t))).1) φ A r) ∧
      (∀ k, S.IsReadK 𝒜 h₀ e p k (γ.symm k)) ∧
      glue nc (floorSurfOr 𝒜 h₀ D₀ (le_refl 2) 0 𝒱 𝒦 hW ht c (oneNameOr K) hU hl hl') = readOr hF.2 hys (S.or hd hF hsec) hT := by
  have n1 : Nonempty S.T.i.X.Srf.S := S.T.i.X.nonempty_srf
  have ht' := S.curveCon_isTransversal 𝒜 hc hlc hx hu K
  obtain ⟨X₄, _, _, _, ⟨c'⟩⟩ := exists_cut ((S.curveCon 𝒜 hc K).conV 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 S.T.i.X.𝓕.DefPar) ((S.curveCon 𝒜 hc K).conV_surjective 𝒜 h₀ (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 ht')
  have hcl : (S.curveLev hc K).cyl = ∅ := eq_empty_of_forall_notMem fun z hz => hcy _ hz
  have hfin : (e.φ ⁻¹' S.T.i.X.B.special).Finite := S.T.i.X.hB.finite_special.preimage e.φ.injective.injOn
  have hWZ : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special := fun z hz => S.T.i.X.pts_subset_specialPts ((hc.pts z).1 hz)
  refine Exists.elim (floorSurfOr_indep 𝒜 h₀ (le_refl 2) 0 (S.curveLev_fl hc K) (hcl.trans hcyl.symm) 𝒱 (S.T.i.X.𝓕.domainVar.pull e) hW (S.pts_subset_curveZ hc) ht ht' c c' (oneNameOr K) hU hl hl' hfin hWZ hZ (S.curveZ_eq 𝒜 hc K) hP (S.curveCon_notMem 𝒜 hc K) hol S.holFields_curveZ) fun Θ G => Exists.elim G fun hΘ G => ?_
  refine Exists.elim (S.exists_glue_curve_var 𝒜 h₀ hc hlc hx hu K hd hF hsec hT c' hU hl hl' e₁ hϑ) fun α G' => Exists.elim G' fun γ G' => Exists.elim G' fun nc G' => ?_
  have rd : ∀ t, S.Reads W₀ 𝒜 u₀ e t (fun z => fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).2)
      ((S.T.i.X.𝓕.domainVar.pull e).A (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl (α.symm t))).1) := fun t =>
    Exists.elim (G'.1 t) fun w b => ⟨w, b.1, congrArg (fun v => (isoHol e).pullΩ (S.T.i.X.𝓕.domainVar.A v)) b.2.1.symm, fun z hz => ⟨aP_fullEv 𝒜 h₀ (le_refl 2) 0 _ _ hz, b.2.2 z hz⟩⟩
  refine Exists.elim (Orientation.exists_glue_comp hΘ G.2 nc G'.2.2) fun α' B => Exists.elim B fun γ' B => Exists.elim B fun n B => ?_
  refine ⟨α', γ', n, fun t => ⟨_, _, rd t⟩, fun t φ A hr => ?_, fun k => (congrArg (S.IsReadK 𝒜 h₀ e p k) (B.2.1 k)).mpr (G'.2.1 k), B.2.2⟩
  have b := (rd t).unique hu hr
  have hr1 := of_map_eq (P := fun q q' => ∃ r, VarRel Φ W₀.pts a₀ u₀ (e.φ ⁻¹' S.T.i.X.B.special) (fun z => fullEv 0 (isMatched_mapBundle 𝒜 h₀) (D₀.fields 𝒜 h₀) (le_refl 2) z (c.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒱 𝒦 hW c).incl q)).2)
      (𝒱.A (c.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds D₀ (le_refl 2) 0 𝒱 𝒦 hW c).incl q)).1)
      (fun z => fullEv 0 (isMatched_mapBundle 𝒜 h₀) ((S.D₀.pullL hc hlc hx hu).fields 𝒜 h₀) (le_refl 2) z (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl q')).2)
      ((S.T.i.X.𝓕.domainVar.pull e).A (c'.incl ((floorSplit 𝒜 h₀ 𝒪.hasOrbitEnds (S.D₀.pullL hc hlc hx hu) (le_refl 2) 0 (S.T.i.X.𝓕.domainVar.pull e) (S.curveCon 𝒜 hc K) (S.pts_subset_curveZ hc) c').incl q')).1) r) (fun x => varRel_of_isRelated hcyl (G.1 x)) (B.1 t)
  exact hr1.imp fun r hr1 => (congrArg (fun B => VarRel Φ W₀.pts a₀ u₀ (e.φ ⁻¹' S.T.i.X.B.special) _ _ _ B r) b.1).mp (hr1.congr (fun _ _ => rfl) fun z hz => (b.2 z hz).symm)

end Read

end SFT
