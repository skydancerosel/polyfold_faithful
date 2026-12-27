import SFT.Orientation.BasedFrames

/-!
# The base points of the frames

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.2 and §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 18.2.

The orientations of the curves are defined for frames `𝔉` whose trivializations start at the base points of the periodic orbits (`OrbitFrames.IsBased`). So the base points are determined by the frames, and the theorems about the signs need only `𝔉`.

* **`OrbitFrames.basePoint 𝔉`**: the point at which the trivialization of `𝔉` over the orbit starts;
* `OrbitFrames.isBased_basePoint`, `OrbitFrames.IsBased.basePoint_eq`: these are the only base points at which `𝔉` starts;
* `OrbitFrames.isBase_basePoint`, `OrbitFrames.basePoint_cls`: they lie on the orbits, and a simple orbit and its covers have the same base point;
* **`exists_orbitFrames_basePoint_eq`**: each choice of base points with these two properties is `𝔉.basePoint` for some frames `𝔉`, for all weights;
* **`exists_orbitFrames_deco`**: frames, and decorations of all buildings for their base points, exist.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped ContDiff Manifold

noncomputable section

namespace SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace OrbitFrames

variable {d : WeightSelector J} {k : ℕ}

/-- **The base points of the frames**: the trivialization over the orbit `P` starts at `𝔉.basePoint P`. -/
def basePoint (𝔉 : OrbitFrames d k) (P : orbits H) : Q := (𝔉.ψ P).loop 0

theorem isBased_basePoint (𝔉 : OrbitFrames d k) : 𝔉.IsBased 𝔉.basePoint := fun _ => rfl

/-- The base points at which the frames start are `𝔉.basePoint`. -/
theorem IsBased.basePoint_eq {𝔉 : OrbitFrames d k} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) : 𝔉.basePoint = bp := funext hb

/-- The base points lie on the orbits. -/
theorem isBase_basePoint (𝔉 : OrbitFrames d k) : IsBase H 𝔉.basePoint := fun P => by
  obtain ⟨γ, hγ, h⟩ := 𝔉.isFor P
  exact ⟨γ, hγ, 0, (congrFun h 0).symm⟩

/-- A simple orbit and its covers have the same base point. -/
theorem basePoint_cls (𝔉 : OrbitFrames d k) {P P' : orbits H} (h : P.1.cls = P'.1.cls) : 𝔉.basePoint P = 𝔉.basePoint P' := 𝔉.isBased_basePoint.cls h

end OrbitFrames

/-- **All admissible base points occur**: if `bp` are points on the orbits, the same for all covers of a simple orbit, then for all weights there are frames with the base points `bp`. -/
theorem exists_orbitFrames_basePoint_eq (d : WeightSelector J) (k : ℕ) {bp : orbits H → Q} (hb : IsBase H bp) (hc : ∀ P P' : orbits H, P.1.cls = P'.1.cls → bp P = bp P') : ∃ 𝔉 : OrbitFrames d k, 𝔉.basePoint = bp := by
  obtain ⟨𝔉, h⟩ := exists_orbitFrames_isBased d k hb hc
  exact ⟨𝔉, h.basePoint_eq⟩

/-- **Frames exist, and for their base points each building has a decoration.** -/
theorem exists_orbitFrames_deco (d : WeightSelector J) (k : ℕ) {m : ℕ} {δ : OrbitsStar H → ℝ} (hm : 3 ≤ m) (h0 : ∀ o, 0 < δ o) (hlt : ∀ o, δ o < 2 * Real.pi) :
    ∃ 𝔉 : OrbitFrames d k, Nonempty (∀ α : Building H m δ, Building.Deco 𝔉.basePoint α) := by
  obtain ⟨𝔉⟩ := OrbitFrames.exists_orbitFrames d k
  exact ⟨𝔉, ⟨fun α => (Building.Deco.exists_deco hm h0 hlt 𝔉.isBase_basePoint α).some⟩⟩

end SFT.Orientation
