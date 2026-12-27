import SFT.Orientation.BreakCylinder
import SFT.Orientation.BreakLevels
import SFT.Orientation.FloorIndep

/-!
# An element of the glued family with given variation, which satisfies the constraints

Sources: Y. Eliashberg, A. Givental, H. Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, §1.8; J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Section 18.3.

Let `w₂` belong to a family of variations `𝒱₂`, and let `η` be a vector field with `∂̄η = ½ i (A₂(w₂) - A₁(v₁))` for a second family. Then `w₂ + T(a,u) η` belongs to the variation `v₁` of the second family, and it is related to `w₂`.

* **`exists_related_con`**: after a shift of the floors off the trivial cylinders, and after addition of `T(a,u) F` for holomorphic vector fields `F` on the trivial cylinders, it has the level `0` and satisfies the constraints. Off the trivial cylinders its values are those of `w₂ + T(a,u) η`, up to the shift.
* **`exists_related_con_on`**: the same with the shift also on a part of the trivial cylinders. There no vector field `F` is needed, if the constraint holds for the values of `w₂ + T(a,u) η` with the common shift.
* `lvl_sub_eq`: the difference of the levels for two sets of anchors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface EndSystem EndBundle Filler SFT.Orientation
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {Z₀ Z₁ Z₂ : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {𝒱₁ : DomainVar X.j Z₁ V₁} {𝒱₂ : DomainVar X.j Z₂ V₂} {𝓁 𝓁' : FloorLevels W I} {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] {𝒦 : PointCon 𝓁 ι P N}

/-- `T(a,u)` is additive. -/
theorem tanField_add (Y Y' : X.S → E2) (y : X.S) : tanField Φ a u (Y + Y') y = tanField Φ a u Y y + tanField Φ a u Y' y := map_add (X.d (ambMap Φ a u) y) _ _

theorem tanField_neg (Y : X.S → E2) (y : X.S) : tanField Φ a u (-Y) y = -tanField Φ a u Y y := map_neg (X.d (ambMap Φ a u) y) _

/-- **The values of `T(a,u) Y`** are those of an element of the domain of the operator, if `∂̄Y` is a difference of variations. -/
theorem exists_reps_tanField (D₀ : PunctChoice W J a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (hW₀ : W.pts ⊆ Z₀) {Y : X.S → E2} (h1 : SmoothVectorField Y) (h2 : ∀ x ∈ Z₀, Y x = 0) {v₁ : V₁} {v₂ : V₂}
    (h3 : IsDbar X.j Y ((Complex.I / 2) • (𝒱₂.A v₂ - 𝒱₁.A v₁)).val) : ∃ q : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, Reps m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ q (tanField Φ a u Y) := by
  obtain ⟨c, hc⟩ := hasLimits_tanField (𝒜 := 𝒜) h h1 D₀ h3 (fun x hx => by
    filter_upwards [𝒱₂.off v₂ x (hW₂ hx), 𝒱₁.off v₁ x (hW₁ hx)] with y a1 a2
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Omega01.smul_apply, omega_sub_apply, a1, a2]
    simp) fun x hx => h2 x (hW₀ hx)
  obtain ⟨q, -, hq⟩ := exists_reps_map 𝒜 h D₀ hc hℓ m
  exact ⟨q, hq⟩

/-- **The element of the glued family**, with a shift also on a part of the trivial cylinders. The data `𝓁'` have the floors and the anchors of `𝓁`, and `𝓁'.cyl` is a union of trivial cylinders. Let `η` be a vector field with zeros on `Z₀` and `∂̄η = ½ i (A₂(w₂) - A₁(v₁))`, and `ξ = w₂ + T(a,u) η`. At the points
of `P` off `𝓁'.cyl` let `ξ - ℓ(ξ) ∂_a` satisfy the constraints, and let there be, for every point of `P` on `𝓁'.cyl`, holomorphic vector fields on `𝓁'.cyl` with given value at this point and zeros at the other points. Then there is an element `w₁` with the variation `v₁`, which is related to `w₂` with the
common shift off `𝓁'.cyl`, has the level `0` and satisfies the constraints; off `𝓁'.cyl` it is `ξ - ℓ(ξ) ∂_a`. For `𝓁'.cyl = ∅` no vector fields on trivial cylinders are used. -/
theorem exists_related_con_on (hfl : 𝓁'.fl = 𝓁.fl) (hsub : 𝓁'.cyl ⊆ 𝓁.cyl) (ho : HasOrbitEnds W J a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (hW₀ : W.pts ⊆ Z₀) (ht : 𝒦.IsTransversal Φ a u) (w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (v₁ : V₁) {η : X.S → E2} (h1 : SmoothVectorField η)
    (h2 : ∀ x ∈ Z₀, η x = 0) (h3 : IsDbar X.j η ((Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₁.A v₁)).val) {ξ : X.S → ℝ × (ι → ℝ)} (hξ : ∀ y ∉ W.pts, ξ y = fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 + tanField Φ a u η y)
    (hK : ∀ p, 𝒦.pt p ∉ 𝓁'.cyl → 𝒦.L p (ξ (𝒦.pt p) - (𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0)) = 0)
    (hF : ∀ p, 𝒦.pt p ∈ 𝓁'.cyl → ∀ v : E2, ∃ F : X.S → E2, SmoothVectorField F ∧ (∀ x ∈ Z₀, F x = 0) ∧ IsDbar X.j F (0 : Omega01 X.j).val ∧ F (𝒦.pt p) = v ∧ (∀ q ≠ p, F (𝒦.pt q) = 0) ∧ ∀ y ∉ 𝓁'.cyl, F y = 0) :
    ∃ w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, w₁.1 = v₁ ∧ IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁' w₁ w₂ 1 ∧ 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0 ∧
      𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0 ∧ ∀ y ∉ W.pts, y ∉ 𝓁'.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 = ξ y - (𝓁.lvl ξ (𝓁.fl y), 0) := by
  classical
  -- the fields on the trivial cylinders
  have hG : ∀ p, ∃ F : X.S → E2, SmoothVectorField F ∧ (∀ x ∈ Z₀, F x = 0) ∧ IsDbar X.j F (0 : Omega01 X.j).val ∧ (𝒦.pt p ∈ 𝓁'.cyl → 𝒦.L p (tanField Φ a u F (𝒦.pt p)) = -𝒦.L p (ξ (𝒦.pt p))) ∧ (∀ q ≠ p, F (𝒦.pt q) = 0) ∧ ∀ y ∉ 𝓁'.cyl, F y = 0 := fun p => by
    by_cases hp : 𝒦.pt p ∈ 𝓁'.cyl
    · obtain ⟨v, hv⟩ := (ht p).2 (-𝒦.L p (ξ (𝒦.pt p)))
      obtain ⟨F, a1, a2, a3, a4, a5, a6⟩ := hF p hp v
      refine ⟨F, a1, a2, a3, fun _ => ?_, a5, a6⟩
      rw [tanField, a4]; exact hv
    · exact ⟨fun _ => 0, smoothVectorField_zero, fun _ _ => rfl, isDbar_zero, fun h => absurd h hp, fun _ _ => rfl, fun _ _ => rfl⟩
  choose G g1 g2 g3 g4 g5 g6 using hG
  have key : ∀ s : Finset P, SmoothVectorField (∑ p ∈ s, G p) ∧ IsDbar X.j (∑ p ∈ s, G p) (0 : Omega01 X.j).val := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨smoothVectorField_zero, isDbar_zero⟩
    | insert p s hp ih =>
      rw [Finset.sum_insert hp]
      refine ⟨(g1 p).add ih.1, ?_⟩
      have h5 := (g3 p).add (g1 p) ih.1 ih.2
      refine (congrArg (IsDbar X.j _) (funext fun x => ?_)).mp h5
      exact add_zero _
  let F : X.S → E2 := ∑ p, G p
  have f0 : ∀ y, F y = ∑ p, G p y := fun y => Finset.sum_apply y _ _
  have f1 : SmoothVectorField F := (key _).1
  have f2 : ∀ x ∈ Z₀, F x = 0 := fun x hx => by rw [f0]; exact Finset.sum_eq_zero fun p _ => g2 p x hx
  have f3 : IsDbar X.j F (0 : Omega01 X.j).val := (key _).2
  have f4 : ∀ p, F (𝒦.pt p) = G p (𝒦.pt p) := fun p => by
    rw [f0]; exact Finset.sum_eq_single p (fun q _ hq => g5 q p hq.symm) fun h => absurd (Finset.mem_univ p) h
  have f5 : ∀ y ∉ 𝓁'.cyl, F y = 0 := fun y hy => by rw [f0]; exact Finset.sum_eq_zero fun p _ => g6 p y hy
  -- the sum of the fields
  have e1 : SmoothVectorField (η + F) := h1.add f1
  have e2 : ∀ x ∈ Z₀, (η + F) x = 0 := fun x hx => by rw [Pi.add_apply, h2 x hx, f2 x hx, add_zero]
  have e3 : IsDbar X.j (η + F) ((Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₁.A v₁)).val := by
    have h5 := h3.add h1 f1 f3
    refine (congrArg (IsDbar X.j _) (funext fun x => ?_)).mp h5
    exact add_zero _
  obtain ⟨q, hq⟩ := exists_reps_tanField (m := m) (hℓ := hℓ) (𝒜 := 𝒜) (h := h) D₀ hW₁ hW₂ hW₀ e1 e2 e3
  obtain ⟨sh, s1, -⟩ := 𝓁'.exists_shift h m D₀ hℓ (𝒜 := 𝒜)
  obtain ⟨sc, s2, -⟩ := 𝓁'.exists_cylShift h m D₀ hℓ (𝒜 := 𝒜)
  let r : I → ℝ := 𝓁.lvl ξ
  let w : Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ := coordE 𝒜 h ho D₁ D₀ hℓ m w₂.2 + q - (sh r - sc r)
  have hw : ∀ y ∉ W.pts, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w = ξ y + tanField Φ a u F y - (𝓁'.shiftF ι r y - (1 : ℝ) • 𝓁'.cylF ι r y) := fun y hy => by
    rw [map_sub, map_add, map_sub, fullEv_coordE 𝒜 h ho D₁ D₀ hℓ m w₂.2 hy, hq y hy, s1 r y hy, s2 r y hy, tanField_add, hξ y hy, one_smul, add_assoc]
  have hoff : ∀ y ∉ W.pts, y ∉ 𝓁'.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w = ξ y - (𝓁.lvl ξ (𝓁.fl y), 0) := fun y hy hc => by
    rw [hw y hy, 𝓁'.shiftF_sub_cylF r hc, tanField, f5 y hc, map_zero, add_zero, hfl]
  have hlev : 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w = 0 := funext fun i => by
    have k1 : ∀ x ∈ 𝓁.Υ i, fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ x w = (ξ + (-1 : ℝ) • 𝓁.shiftF ι r) x := fun x hx => by
      rw [hoff x (𝓁.off i x hx) fun h => 𝓁.cyl_anchor i x hx (hsub h), Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg]; rfl
    rw [𝓁.lev_apply, 𝓁.lvl_congr k1, 𝓁.lvl_add, 𝓁.lvl_smul, 𝓁.lvl_shiftF]
    change 𝓁.lvl ξ i + -1 * 𝓁.lvl ξ i = 0
    ring
  refine ⟨(v₁, w), rfl, ⟨r, -(η + F), ?_, ?_, ?_, fun y hy => ?_⟩, ?_, hlev, hoff⟩
  · rw [← neg_one_smul ℝ (η + F)]; exact e1.smul (-1)
  · intro x hx; rw [Pi.neg_apply, e2 x hx, neg_zero]
  · have h5 := e3.smul e1 ((-1 : ℝ) : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero] at h5
    have k1 : ((-1 : ℝ) • (η + F)) = -(η + F) := neg_one_smul ℝ _
    have k2 : ((Complex.I / 2) • (𝒱₁.A v₁ - 𝒱₂.A w₂.1)) = (-1 : ℝ) • ((Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₁.A v₁)) := by
      rw [neg_one_smul, ← smul_neg, neg_sub]
    rw [← k1]
    change IsDbar X.j _ ((Complex.I / 2) • (𝒱₁.A v₁ - 𝒱₂.A w₂.1)).val
    rw [k2, DomainVar.val_smul]
    exact h5
  · rw [hw y hy, tanField_neg, tanField_add, hξ y hy]; abel
  · refine funext fun p => ?_
    rw [𝒦.con_apply, hlev]
    have k0 : (((0 : I → ℝ) (𝓁.fl (𝒦.pt p)), 0) : ℝ × (ι → ℝ)) = 0 := rfl
    rw [k0, sub_zero]
    by_cases hp : 𝒦.pt p ∈ 𝓁'.cyl
    · have k1 : 𝓁'.shiftF ι r (𝒦.pt p) - (1 : ℝ) • 𝓁'.cylF ι r (𝒦.pt p) = 0 := by
        rw [𝓁'.cylF_mem r hp, one_smul]; exact sub_self _
      have k2 : tanField Φ a u F (𝒦.pt p) = tanField Φ a u (G p) (𝒦.pt p) := by rw [tanField, tanField, f4]
      rw [hw _ (𝒦.off p), k1, sub_zero, map_add, k2, g4 p hp]
      exact add_neg_cancel _
    · rw [hoff _ (𝒦.off p) hp, hK p hp]; rfl

/-- **The element of the glued family.** Let `η` be a vector field with zeros on `Z₀` and `∂̄η = ½ i (A₂(w₂) - A₁(v₁))`, and `ξ = w₂ + T(a,u) η`. Let the values of `ξ` at the points `P` off the trivial cylinders satisfy the constraints, and let there be, for every point of `P` on the trivial cylinders,
holomorphic vector fields on the trivial cylinders with given value at this point and zeros at the other points. Then there is an element `w₁` with the variation `v₁`, which is related to `w₂`, has the level `0` and satisfies the constraints; off the trivial cylinders it is `ξ` with a shift. -/
theorem exists_related_con (ho : HasOrbitEnds W J a u) (hW₁ : W.pts ⊆ Z₁) (hW₂ : W.pts ⊆ Z₂) (hW₀ : W.pts ⊆ Z₀) (ht : 𝒦.IsTransversal Φ a u) (w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) (v₁ : V₁) {η : X.S → E2} (h1 : SmoothVectorField η)
    (h2 : ∀ x ∈ Z₀, η x = 0) (h3 : IsDbar X.j η ((Complex.I / 2) • (𝒱₂.A w₂.1 - 𝒱₁.A v₁)).val) {ξ : X.S → ℝ × (ι → ℝ)} (hξ : ∀ y ∉ W.pts, ξ y = fullEv m (isMatched_mapBundle 𝒜 h) (D₁.fields 𝒜 h) hℓ y w₂.2 + tanField Φ a u η y)
    (hK : ∀ p, 𝒦.pt p ∉ 𝓁.cyl → 𝒦.L p (ξ (𝒦.pt p)) = 0)
    (hF : ∀ p, 𝒦.pt p ∈ 𝓁.cyl → ∀ v : E2, ∃ F : X.S → E2, SmoothVectorField F ∧ (∀ x ∈ Z₀, F x = 0) ∧ IsDbar X.j F (0 : Omega01 X.j).val ∧ F (𝒦.pt p) = v ∧ (∀ q ≠ p, F (𝒦.pt q) = 0) ∧ ∀ y ∉ 𝓁.cyl, F y = 0) :
    ∃ w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ, w₁.1 = v₁ ∧ IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ 1 ∧ 𝒦.con m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0 ∧
      𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w₁.2 = 0 ∧ ∀ y ∉ W.pts, y ∉ 𝓁.cyl → fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w₁.2 = ξ y - (𝓁.lvl ξ (𝓁.fl y), 0) := by
  refine exists_related_con_on (𝓁' := 𝓁) rfl subset_rfl ho hW₁ hW₂ hW₀ ht w₂ v₁ h1 h2 h3 hξ (fun p hp => ?_) hF
  have k1 : ((𝓁.lvl ξ (𝓁.fl (𝒦.pt p)), 0) : ℝ × (ι → ℝ)) = 𝓁.lvl ξ (𝓁.fl (𝒦.pt p)) • ((1, 0) : ℝ × (ι → ℝ)) := Prod.ext (mul_one _).symm (smul_zero _).symm
  rw [map_sub, hK p hp, k1, map_smul, 𝒦.inv p hp, smul_zero, sub_zero]

/-- The floors and the anchors of `𝓁`, without the trivial cylinders. -/
def FloorLevels.dropCyl (𝓁 : FloorLevels W I) : FloorLevels W I :=
  { 𝓁 with cyl := ∅, cyl_clopen := isClopen_empty, cyl_pair := fun _ _ _ => Iff.rfl, cyl_anchor := fun _ _ _ h => h }

/-- **The relation with the common shift on all components** is the relation with `t = 0`. -/
theorem IsRelated.of_dropCyl {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁.dropCyl w₁ w₂ t) :
    IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ 0 := by
  obtain ⟨r, Y, a1, a2, a3, a4⟩ := hr
  refine ⟨r, Y, a1, a2, a3, fun y hy => ?_⟩
  have h1 : 𝓁.dropCyl.cylF ι r y = 0 := 𝓁.dropCyl.cylF_notMem r (notMem_empty y)
  rw [a4 y hy, h1, smul_zero, zero_smul]; rfl

/-- **The difference of the levels** of an element which is `ξ` with a shift off the trivial cylinders. -/
theorem lvl_sub_eq {𝓁u 𝓁v : FloorLevels W I} (hu : 𝓁u.fl = 𝓁.fl) (hv : 𝓁v.fl = 𝓁.fl) (cu : 𝓁u.cyl = 𝓁.cyl) (cv : 𝓁v.cyl = 𝓁.cyl) {ξ ζ : X.S → ℝ × (ι → ℝ)} {r : I → ℝ}
    (hζ : ∀ y ∉ W.pts, y ∉ 𝓁.cyl → ζ y = ξ y - (r (𝓁.fl y), 0)) (i : I) : 𝓁u.lvl ζ i - 𝓁v.lvl ζ i = 𝓁u.lvl ξ i - 𝓁v.lvl ξ i := by
  have key : ∀ 𝓁' : FloorLevels W I, 𝓁'.fl = 𝓁.fl → 𝓁'.cyl = 𝓁.cyl → 𝓁'.lvl ζ i = 𝓁'.lvl ξ i - r i := fun 𝓁' hf hc => by
    have k1 : ∀ x ∈ 𝓁'.Υ i, ζ x = (ξ + (-1 : ℝ) • 𝓁'.shiftF ι r) x := fun x hx => by
      rw [hζ x (𝓁'.off i x hx) (hc ▸ 𝓁'.cyl_anchor i x hx), Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg, ← hf]; rfl
    rw [𝓁'.lvl_congr k1, 𝓁'.lvl_add, 𝓁'.lvl_smul, 𝓁'.lvl_shiftF]; ring
  rw [key 𝓁u hu cu, key 𝓁v hv cv]; ring

end SFT
