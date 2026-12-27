import SFT.Orientation.CentreMarker

/-!
# Trivializations of the orbits with given base points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.2 and §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 18.2.

The choice of the base points `bp` comes first: one point on each simple orbit, used for all its covers. The frames `𝔉` for the orbits depend on the weights and are chosen later.

* **`exists_orbitFrames_isBased`**: if `bp` are base points which are the same for all covers of a simple orbit, then for all weights and every class there are frames whose trivializations start at `bp`;
* `OrbitFrames.IsBased.cls`: the condition on the covers is necessary, since a simple orbit and its covers have one trivialization;
* `exists_isBase_cls`: such base points exist.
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

/-- **The base points are the same for all covers** of a simple orbit, if there are frames which start at them. -/
theorem OrbitFrames.IsBased.cls {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) {P P' : orbits H} (h : P.1.cls = P'.1.cls) : bp P = bp P' := by
  rw [← hb P, ← hb P', 𝔉.cls P P' h]

variable (H) in
/-- **Base points which are the same for all covers exist.** -/
theorem exists_isBase_cls : ∃ bp : orbits H → Q, IsBase H bp ∧ ∀ P P' : orbits H, P.1.cls = P'.1.cls → bp P = bp P' := by
  let γ : Quotient (loopSetoid E Q) → EmbeddedLoop E Q := fun c => c.exists_rep.choose
  exact ⟨fun P => (γ P.1.cls).1 0, fun P => ⟨γ P.1.cls, P.1.cls.exists_rep.choose_spec, 0, rfl⟩, fun P P' h => congrArg (fun c => (γ c).1 0) h⟩

/-- **Frames with given base points.** -/
theorem exists_orbitFrames_isBased (d : WeightSelector J) (k : ℕ) {bp : orbits H → Q} (hb : IsBase H bp) (hc : ∀ P P' : orbits H, P.1.cls = P'.1.cls → bp P = bp P') : ∃ 𝔉 : OrbitFrames d k, 𝔉.IsBased bp := by
  obtain ⟨𝔉⟩ := OrbitFrames.exists_orbitFrames d k
  have h1 : ∀ P : orbits H, ∃ c : ℝ, (𝔉.ψ P).loop ((c : ℝ) : AddCircle (1 : ℝ)) = bp P := fun P => by
    obtain ⟨γ, hγ, h⟩ := 𝔉.isFor P
    obtain ⟨γ', hγ', t, ht⟩ := hb P
    obtain ⟨s, hs⟩ := (P.1.mem_reps_iff hγ).1 hγ'
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (t + s)
    exact ⟨c, by rw [show ((c : ℝ) : AddCircle (1 : ℝ)) = t + s from hc, h, ← hs t, ht]⟩
  let r : orbits H → orbits H := fun P => (⟨P, rfl⟩ : ∃ P' : orbits H, P'.1.cls = P.1.cls).choose
  have hr : ∀ P, (r P).1.cls = P.1.cls := fun P => (⟨P, rfl⟩ : ∃ P' : orbits H, P'.1.cls = P.1.cls).choose_spec
  have key : ∀ (c c' : Quotient (loopSetoid E Q)) (_ : c = c') (h : ∃ P' : orbits H, P'.1.cls = c) (h' : ∃ P' : orbits H, P'.1.cls = c'), h.choose = h'.choose := by rintro c _ rfl h h'; rfl
  let ψ : orbits H → SpecialCoord J (stdCS (n - 1)) := fun P => (𝔉.ψ (r P)).rotate (h1 (r P)).choose
  have h2 : ∀ P, (ψ P).IsFor P.1 := fun P => by
    obtain ⟨γ, hγ, h⟩ := 𝔉.isFor (r P)
    have h3 : (r P).1.reps = P.1.reps := by unfold PeriodicOrbit.reps; rw [hr P]
    refine ⟨loopRot γ ((h1 (r P)).choose : ℝ), h3 ▸ ((r P).1.mem_reps_iff hγ).2 ⟨((h1 (r P)).choose : ℝ), fun t => rfl⟩, funext fun t => ?_⟩
    exact (SpecialCoord.rotate_loop _ _ t).trans (congrFun h _)
  refine ⟨⟨ψ, h2, fun P P' e => congrArg (fun P => (𝔉.ψ P).rotate (h1 P).choose) (key _ _ e _ _), fun P => rayOfNeZero ℝ _ (stdVec_ne_zero _)⟩, fun P => ?_⟩
  change ((𝔉.ψ (r P)).rotate (h1 (r P)).choose).loop 0 = bp P
  rw [SpecialCoord.rotate_loop, zero_add, (h1 (r P)).choose_spec]
  exact hc _ _ (hr P)

end SFT.Orientation

