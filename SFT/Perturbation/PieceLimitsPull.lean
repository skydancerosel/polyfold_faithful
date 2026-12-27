import SFT.Perturbation.PieceLimitsDropPar
import SFT.Building.DropCylinderExample
import SFT.Building.MapSpaceTransition

/-!
# The building without the trivial floors, for isomorphic buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4, Definitions 3.1 and 3.2.

`IsDrop B W m C ε` says that `C` is the building of the kept floors of the range `W` of `B`. Here `B` is replaced by the same data on an isomorphic surface.

* `NodedSurface.mem_cylAngle_iso`: the correspondence of the decorations at the two punctures of a cylinder is preserved by isomorphisms; `compAngle_preimage`: so is the composition.
* `BuildingData.Chain.pull`, `BuildingData.Chain.of_pull`: chains of interface pairs.
* **`BuildingData.IsDrop.pullBase`**: `IsDrop (B.pull e) (e⁻¹(W)) m C (e⁻¹ ∘ ε)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.NodedSurface

noncomputable section

namespace SFT

namespace NodedSurface

variable {X X' : NodedSurface}

/-- Coordinates on a sphere with two points, carried back by an isomorphism. -/
theorem IsCylCoord.pull {z z' : X'.S} (e : X'.Iso X) {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord (e.φ z) (e.φ z') φ φ') : X'.IsCylCoord z z' (e.chart φ) (e.chart φ') := by
  refine ⟨hc.pos.comp_iso e, hc.neg.comp_iso e, (e.chart_target φ).trans hc.target, (e.chart_target φ').trans hc.target', ?_, fun w hw => ?_⟩
  · rw [e.chart_source, hc.source, ← preimage_connectedComponent e z]
    ext y
    simp only [mem_preimage, Set.mem_sdiff, mem_singleton_iff, e.injective.eq_iff]
  · refine e.injective ?_
    rw [e.φ_chart_symm, e.φ_chart_symm, hc.inv w hw]

theorem mem_cylAngle_of_iso (e : X'.Iso X) {z z' : X'.S} {v : E2 × E2} (h : (e.D z' v.1, e.D z v.2) ∈ X.cylAngle (e.φ z') (e.φ z)) : v ∈ X'.cylAngle z' z := by
  obtain ⟨φ, φ', hc, r, hr, h1⟩ := h
  refine ⟨_, _, hc.pull e, r, hr, ?_⟩
  rw [e.dφ_chart hc.neg, e.dφ_chart hc.pos]
  exact h1

/-- **The correspondence of the decorations along a cylinder** is preserved by isomorphisms. -/
theorem mem_cylAngle_iso (e : X'.Iso X) {z z' : X'.S} {v : E2 × E2} : v ∈ X'.cylAngle z' z ↔ (e.D z' v.1, e.D z v.2) ∈ X.cylAngle (e.φ z') (e.φ z) := by
  refine ⟨fun h => mem_cylAngle_of_iso e.symm ?_, mem_cylAngle_of_iso e⟩
  have h1 : ∀ x : X'.S, e.symm.φ (e.φ x) = x := fun x => e.φ.symm_apply_apply x
  have h2 : ∀ (x : X'.S) (w : E2), e.symm.D (e.φ x) (e.D x w) = w := fun x w => by
    have h3 := e.symm.D_apply_symm (e.φ x) w
    rw [show e.symm.φ (e.φ x) = x from h1 x] at h3
    exact h3
  rw [h1, h1, h2, h2]
  exact h

end NodedSurface

/-- The composition of correspondences, carried back by onto maps. -/
theorem compAngle_preimage {f g u v : E2 → E2} (hg : Surjective g) (hu : Surjective u) (A C A' : Set (E2 × E2)) :
    compAngle (Prod.map f g ⁻¹' A) (Prod.map g u ⁻¹' C) (Prod.map u v ⁻¹' A') = Prod.map f v ⁻¹' compAngle A C A' := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨w, t, h1, h2, h3⟩
    exact ⟨g w, u t, h1, h2, h3⟩
  · rintro ⟨w, t, h1, h2, h3⟩
    obtain ⟨w, rfl⟩ := hg w
    obtain ⟨t, rfl⟩ := hu t
    exact ⟨w, t, h1, h2, h3⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace BuildingData

variable {X X' Y : NodedSurface} {B : BuildingData H X} {W : Set X.S} {m : ℕ} {C : BuildingData H Y} {ε : Y.S → X.S} (e : X'.Iso X)

theorem surjective_D (x : X'.S) : Surjective (e.D x) := fun v => ⟨_, e.D_apply_symm x v⟩

theorem cylAngle_pull (q p : X'.S) : X'.cylAngle q p = Prod.map (e.D q) (e.D p) ⁻¹' X.cylAngle (e.φ q) (e.φ p) := by
  ext v; exact mem_cylAngle_iso e

/-- **Chains on an isomorphic surface.** -/
theorem Chain.of_pull {z q : X'.S} {R' : Set (E2 × E2)} (h : Chain (B.pull e) (e.φ ⁻¹' W) z q R') : ∃ R, Chain B W (e.φ z) (e.φ q) R ∧ R' = Prod.map (e.D z) (e.D q) ⁻¹' R := by
  induction h with
  | base hz hk h hq => exact ⟨_, .base hz ((kept_pull e _).1 hk) ((isIface_pull B e _ _).1 h) hq, rfl⟩
  | @step q p q' R hc hk hp h hq ih =>
    obtain ⟨R₀, h1, rfl⟩ := ih
    refine ⟨_, .step h1 (fun h2 => hk ((kept_pull e _).2 h2)) ((isCylPair_pull e _ _).1 hp) ((isIface_pull B e _ _).1 h) hq, ?_⟩
    rw [cylAngle_pull e q p]
    exact compAngle_preimage (surjective_D e _) (surjective_D e _) _ _ _

theorem Chain.pull {x y : X.S} {R : Set (E2 × E2)} (h : Chain B W x y R) : ∀ z q : X'.S, e.φ z = x → e.φ q = y → Chain (B.pull e) (e.φ ⁻¹' W) z q (Prod.map (e.D z) (e.D q) ⁻¹' R) := by
  induction h with
  | base hz hk h hq =>
    rintro z q rfl rfl
    exact .base hz ((kept_pull e _).2 hk) ((isIface_pull B e _ _).2 h) hq
  | @step y p y' R hc hk hp h hq ih =>
    rintro z q rfl rfl
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨p, rfl⟩ := e.surjective p
    have h1 := Chain.step (ih z y rfl rfl) (fun h2 => hk ((kept_pull e _).1 h2)) ((isCylPair_pull e _ _).2 hp) ((isIface_pull B e _ _).2 h) hq
    rw [cylAngle_pull e y p] at h1
    exact (compAngle_preimage (surjective_D e y) (surjective_D e p) R _ _) ▸ h1

theorem rank_pull (i : ℕ) : (B.pull e).rank (e.φ ⁻¹' W) i = B.rank W i := by
  classical
  rw [rank, rank]
  exact congrArg Finset.card (Finset.filter_congr fun j _ => kept_pull e j)

/-- **The building without the trivial floors, if the building is replaced by the same data on an isomorphic surface.** -/
theorem IsDrop.pullBase (D : IsDrop B W m C ε) : IsDrop (B.pull e) (e.φ ⁻¹' W) m C fun y => e.φ.symm (ε y) := by
  have h1 : ∀ x : X.S, e.φ (e.φ.symm x) = x := fun x => e.φ.apply_symm_apply x
  have hemb : NodedSurface.IsEmb (X := X') (Y := Y) fun y => e.φ.symm (ε y) := (NodedSurface.isEmb_iso e.symm).comp D.emb
  have htm : ∀ (y : Y.S) (v : E2), e.D (e.φ.symm (ε y)) (tm Y X' (fun y => e.φ.symm (ε y)) y v) = tm Y X ε y v := fun y v => by
    have h2 := (NodedSurface.isEmb_iso e).tm_comp hemb y v
    have h3 : (fun y => e.φ (e.φ.symm (ε y))) = ε := funext fun y => h1 _
    rw [h3] at h2
    exact h2.symm
  refine ⟨hemb, ?_, ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y y' => ?_, fun y y' => ?_, fun y y' R' hR' => ?_⟩
  · ext x
    have h2 : (x ∈ Set.range fun y => e.φ.symm (ε y)) ↔ e.φ x ∈ Set.range ε := by
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y, (h1 _).symm⟩
      · rintro ⟨y, hy⟩; exact ⟨y, by change e.φ.symm (ε y) = x; rw [hy]; exact e.φ.symm_apply_apply x⟩
    rw [h2, D.range]
    exact and_congr Iff.rfl (and_congr Iff.rfl (kept_pull e _).symm)
  · rw [rank_pull]; exact D.top
  · rw [rank_pull]; change _ = B.rank W (B.floor (e.φ (e.φ.symm (ε y)))); rw [h1]; exact D.floor y
  · change _ = B.a (e.φ (e.φ.symm (ε y))); rw [h1]; exact D.a y
  · change _ = B.u (e.φ (e.φ.symm (ε y))); rw [h1]; exact D.u y
  · change _ = B.orbit (e.φ (e.φ.symm (ε y))); rw [h1]; exact D.orbit y
  · change e.φ (e.φ.symm (ε y)) ∈ B.mark ↔ _; rw [h1]; exact D.mark y
  · rw [posAll_pull]; change e.φ (e.φ.symm (ε y)) ∈ B.posAll ↔ _; rw [h1]; exact D.posAll y
  · rw [negAll_pull]; change e.φ (e.φ.symm (ε y)) ∈ B.negAll ↔ _; rw [h1]; exact D.negAll y
  · rw [isTrivialCyl_pull, h1]; exact D.trivial y
  · rw [isNode_pull, h1, h1]; exact D.node y y'
  · rw [D.iface]
    constructor
    · rintro ⟨R, hR⟩; exact ⟨_, hR.pull e _ _ (h1 _) (h1 _)⟩
    · rintro ⟨R', hR'⟩
      obtain ⟨R, hR, -⟩ := hR'.of_pull e
      rw [h1, h1] at hR
      exact ⟨R, hR⟩
  · obtain ⟨R, hR, rfl⟩ := hR'.of_pull e
    rw [h1, h1] at hR
    rw [D.angle y y' R hR]
    ext v
    exact Iff.of_eq (congrArg (· ∈ R) (Prod.ext (htm y v.1) (htm y' v.2)).symm)

end BuildingData

end SFT
