import SFT.Invariance.SphereReplace
import SFT.Invariance.MarkedConstant
import SFT.Invariance.GivenData

/-!
# The solutions after the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

Let `Λ` be a functor over a set `𝒰` of buildings with a marked sphere which does not perturb on the marked sphere, and `q ∈ Q`. The functor `viaSphere q Λ` over the set `viaU q 𝒰` of all `α` with `setSphere α q ∈ 𝒰` has as solutions the buildings which are constant on the marked sphere and for which `setSphere α q` is a solution of `Λ`.
So its solutions are the solutions of `Λ` with the value `q` of the marked sphere, with every other value in place of `q`; they form a compact set, if the solutions of `Λ` do.

* **`Building.IsMarked.exists_const`**: if the Cauchy–Riemann form is `0` on the marked sphere, then the building is constant on it.
* `viaSphere_viaSphere`: the last value counts first: `viaSphere q' (viaSphere q Λ) = viaSphere q Λ`.
* `viaU`, `mem_viaU_iff`: the set `viaU q 𝒰` is invariant under the replacement.
* **`mem_sols_viaSphere`**: the solutions of `viaSphere q Λ`; **`sols_viaSphere_eq_image`**, **`isCompact_sols_viaSphere`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Constant marked spheres -/

/-- **A marked sphere on which the Cauchy–Riemann form is `0` is constant.** -/
theorem Building.IsMarked.exists_const {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (hz : SphereZero α.cr) :
    ∃ (c : ℝ) (q : Q), (∀ y ∈ α.sphereSet, α.data.a y = c) ∧ ∀ y ∈ α.sphereSet, α.data.u y = q := by
  obtain ⟨x, hx, hsub, hp, hi⟩ := h.exists_part
  have hr : range (Building.partIncl hp) = connectedComponent x := α.dom.range_incl _
  have h1 : (part hp).IsHolomorphic := Building.cr_eq_zero_iff.1 (by
    rw [← resPart_cr]
    refine Building.Forms.ext_eval fun y v => ?_
    rw [resPart_eval]
    exact hz x hx _ (hr.subset (mem_range_self y)) v)
  have key : ∀ y ∈ connectedComponent x, ∃ z, Building.partIncl hp z = y := fun y hy => hr.superset hy
  obtain ⟨z, hz⟩ := key x mem_connectedComponent
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    have h1 := congrArg zetaS h
    rwa [zetaS.right_inv (by rw [zetaS_target]; trivial), zetaS.right_inv (by rw [zetaS_target]; trivial)] at h1
  obtain ⟨P, -, -, hP⟩ := (infinite_univ : (univ : Set S2).Infinite).exists_subset_ncard_eq 3
  obtain ⟨f⟩ := h1.exists_iso_constSphere hi hP z
  obtain ⟨c, hc⟩ := f.comm_a
  have hpu : ∀ w, partIncl hp w ∈ α.sphereSet → w ∉ (part hp).data.punct := fun w hw h1 => h.notMem_punct hw (((agree_part hp).punct w).2 h1)
  refine ⟨0 - c ((part hp).data.floor z), (part hp).data.u z, fun y hy => ?_, fun y hy => ?_⟩
  all_goals
    obtain ⟨w, rfl⟩ := key y (h.sphereSet_eq hx ▸ hy)
  · have h2 : (part hp).data.floor w = (part hp).data.floor z := by
      have h3 : partIncl hp z ∈ α.sphereSet := by rw [hz]; exact mark_subset_sphereSet hx
      have h4 := h.floor_const hy h3
      rwa [(agree_part hp).floor, (agree_part hp).floor, Nat.add_right_cancel_iff] at h4
    rw [← h2]
    exact ((agree_part hp).a w).symm.trans (eq_sub_of_add_eq (hc w (hpu w hy)).symm)
  · exact ((agree_part hp).u w).symm.trans (f.comm_u w (hpu w hy)).symm

/-- Such a building is the building with the constant sphere of its own value. -/
theorem Building.IsMarked.exists_setSphere_eq {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (hz : SphereZero α.cr) : ∃ q : Q, α.setSphere h q = α := by
  obtain ⟨c, q, h1, h2⟩ := h.exists_const hz
  exact ⟨q, setSphere_eq_self_of_const h h1 h2⟩

/-! ## 2. The replacement twice -/

/-- Equal buildings with forms which are equal as functions. -/
theorem formClass_congr {α β : Building H 3 (δ.δ 0).δ} (h : α = β) {e : α.Forms} {e' : β.Forms} (h1 : HEq e.down.1 e'.down.1) : formClass α e = formClass β e' := by
  subst h
  exact congrArg (formClass α) (ULift.ext _ _ (Subtype.ext (eq_of_heq h1)))

/-- **The last value counts**, for the forms. -/
theorem formClass_setSphere_setSphere {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {q q' : Q} (h' : (α.setSphere h q).IsMarked) (e : α.Forms) :
    formClass ((α.setSphere h q).setSphere h' q') ((α.setSphere h q).setSphereForm h' q' (α.setSphereForm h q e)) = formClass (α.setSphere h q') (α.setSphereForm h q' e) := by
  refine formClass_congr (setSphere_setSphere h h') (heq_of_eq (funext fun y => ?_))
  by_cases hy : y ∈ α.sphereSet
  · exact (setSphereForm_mem h' _ ((sphereSet_setSphere h).superset hy)).trans (setSphereForm_mem h e hy).symm
  · exact (setSphereForm_notMem h' _ fun h1 => hy ((sphereSet_setSphere h).subset h1)).trans ((setSphereForm_notMem h e hy).trans (setSphereForm_notMem h e hy).symm)

/-- A form which is `0` on the marked sphere does not change, if the sphere is constant with the value `q`. -/
theorem formClass_setSphere_self {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {q : Q} (hq : α.setSphere h q = α) {e : α.Forms} (he : SphereZero e) : formClass (α.setSphere h q) (α.setSphereForm h q e) = formClass α e := by
  refine formClass_congr hq (heq_of_eq (funext fun y => ?_))
  by_cases hy : y ∈ α.sphereSet
  · obtain ⟨x, hx, hy'⟩ := hy
    exact (setSphereForm_mem h e ⟨x, hx, hy'⟩).trans (sphereZero_iff.1 he x hx y hy').symm
  · exact setSphereForm_notMem h e hy

/-- **The functor `viaSphere q Λ` does not depend on the map on the marked sphere.** -/
theorem viaSphere_viaSphere (q q' : Q) (Λ : FormSpace δ → ℚ≥0) : viaSphere q' (viaSphere q Λ) = viaSphere q Λ := by
  funext z
  obtain ⟨α, e, rfl⟩ := exists_formClass z
  by_cases h : α.IsMarked
  · rw [viaSphere_formClass h, viaSphere_formClass (h.setSphere q'), viaSphere_formClass h, if_pos (sphereZero_setSphereForm h e), formClass_setSphere_setSphere]
  · rw [viaSphere_of_not_isMarked h]

/-- `viaSphere q Λ` does not perturb on the marked sphere. -/
theorem sphereZero_of_viaSphere_pos {q : Q} {Λ : FormSpace δ → ℚ≥0} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {e : α.Forms} (he : 0 < viaSphere q Λ (formClass α e)) : SphereZero e := by
  rw [viaSphere_formClass h] at he
  by_contra h1
  rw [if_neg h1] at he
  exact lt_irrefl _ he

/-! ## 3. The set `viaU q 𝒰` -/

theorem setSphereClass_mem_markedSet {z : BldSpace δ} (hz : z ∈ markedSet δ) (q : Q) : setSphereClass z q ∈ markedSet δ := by
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  have h := mem_markedSet.1 hz
  rw [setSphereClass_buildingClass h]
  exact mem_markedSet.2 (h.setSphere q)

theorem setSphereClass_setSphereClass (z : BldSpace δ) (q q' : Q) : setSphereClass (setSphereClass z q) q' = setSphereClass z q' := by
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  by_cases h : α.IsMarked
  · rw [setSphereClass_buildingClass h, setSphereClass_buildingClass (h.setSphere q), setSphereClass_buildingClass h, setSphere_setSphere]
  · have h1 : buildingClass δ α ∉ markedSet δ := fun h1 => h (mem_markedSet.1 h1)
    rw [setSphereClass_of_notMem h1]

/-- The buildings with a marked sphere which lie in `𝒰` after the replacement of the sphere by the constant sphere with the value `q`. -/
def viaU (q : Q) (𝒰 : Set (BldSpace δ)) : Set (BldSpace δ) := {z | z ∈ markedSet δ ∧ setSphereClass z q ∈ 𝒰}

theorem viaU_subset (q : Q) (𝒰 : Set (BldSpace δ)) : viaU q 𝒰 ⊆ markedSet δ := fun _ h => h.1

theorem buildingClass_mem_viaU {q : Q} {𝒰 : Set (BldSpace δ)} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) : buildingClass δ α ∈ viaU q 𝒰 ↔ buildingClass δ (α.setSphere h q) ∈ 𝒰 := by
  rw [← setSphereClass_buildingClass h]
  exact and_iff_right (mem_markedSet.2 h)

/-- **The set `viaU q 𝒰` is invariant.** -/
theorem mem_viaU_iff {q : Q} {𝒰 : Set (BldSpace δ)} {z : BldSpace δ} (hz : z ∈ markedSet δ) (q' : Q) : setSphereClass z q' ∈ viaU q 𝒰 ↔ z ∈ viaU q 𝒰 := by
  change _ ∧ setSphereClass (setSphereClass z q') q ∈ 𝒰 ↔ _ ∧ _
  rw [setSphereClass_setSphereClass]
  exact and_congr_left' (iff_of_true (setSphereClass_mem_markedSet hz q') hz)

/-! ## 4. The solutions -/

/-- **The solutions of `viaSphere q Λ`**: `α` is a solution, with the time `t`, if and only if the Cauchy–Riemann form of `α` is `0` on the marked sphere and `setSphere α q` is a solution of `Λ`. -/
theorem mem_sols_viaSphere {q : Q} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {d d' : DiscFam δ} (hv : ClassData.SphereVanish ⟨𝒰, 𝒰, Λ, d'⟩) {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) {t : ℝ} :
    (buildingClass δ α, t) ∈ ClassData.sols ⟨viaU q 𝒰, viaU q 𝒰, viaSphere q Λ, d⟩ ↔ SphereZero α.cr ∧ (buildingClass δ (α.setSphere h q), t) ∈ ClassData.sols ⟨𝒰, 𝒰, Λ, d'⟩ := by
  constructor
  · intro h1
    obtain ⟨h2, h3, e, h4, h5⟩ := ClassData.mem_sols.1 h1
    have h6 := sphereZero_of_viaSphere_pos h h4
    refine ⟨h5 ▸ h6.smul t, ClassData.mem_sols.2 ⟨(buildingClass_mem_viaU h).1 h2, h3, α.setSphereForm h q e, ?_, ?_⟩⟩
    · change 0 < viaSphere q Λ (formClass α e) at h4
      rwa [viaSphere_formClass h, if_pos h6] at h4
    · rw [← setSphereForm_cr h, h5, map_smul]
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4, e, h5, h6⟩ := ClassData.mem_sols.1 h2
    obtain ⟨q', hq'⟩ := h.exists_setSphere_eq h1
    have hm := h.setSphere q
    have h7 : SphereZero e := hv _ h3 e h5
    have h8 : (α.setSphere h q).setSphere hm q' = α := (setSphere_setSphere h hm).trans hq'
    have h9 : ((α.setSphere h q).setSphere hm q').IsMarked := hm.setSphere q'
    rw [← h8]
    refine ClassData.mem_sols.2 ⟨?_, h4, (α.setSphere h q).setSphereForm hm q' e, ?_, ?_⟩
    · rw [h8]; exact (buildingClass_mem_viaU h).2 h3
    · change 0 < viaSphere q Λ _
      rw [viaSphere_formClass h9, if_pos (sphereZero_setSphereForm hm e), formClass_setSphere_setSphere, formClass_setSphere_self hm (setSphere_setSphere h hm) h7]
      exact h5
    · rw [← setSphereForm_cr hm, h6, map_smul]

/-- **The solutions of `viaSphere q Λ` are the solutions of `Λ` with the value `q` of the marked sphere, with every value `q'` in place of `q`.** -/
theorem sols_viaSphere_eq_image {q : Q} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {d d' : DiscFam δ} (h𝒰 : 𝒰 ⊆ markedSet δ) (hv : ClassData.SphereVanish ⟨𝒰, 𝒰, Λ, d'⟩) :
    ClassData.sols ⟨viaU q 𝒰, viaU q 𝒰, viaSphere q Λ, d⟩ = (fun p : (BldSpace δ × ℝ) × Q => (setSphereClass p.1.1 p.2, p.1.2)) ''
      ((ClassData.sols ⟨𝒰, 𝒰, Λ, d'⟩ ∩ {p | ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = p.1 → α.HasMarkValue q}) ×ˢ univ) := by
  ext ⟨z, t⟩
  obtain ⟨α, rfl⟩ := exists_buildingClass z
  constructor
  · intro h1
    have h : α.IsMarked := mem_markedSet.1 h1.1.1
    obtain ⟨h2, h3⟩ := (mem_sols_viaSphere hv h).1 h1
    obtain ⟨q', hq'⟩ := h.exists_setSphere_eq h2
    refine ⟨((buildingClass δ (α.setSphere h q), t), q'), ⟨⟨h3, fun β hβ => ?_⟩, mem_univ _⟩, Prod.ext ?_ rfl⟩
    · obtain ⟨f⟩ := buildingClass_eq.1 hβ
      exact (setSphere_hasMarkValue h).iso f.symm
    · change setSphereClass (buildingClass δ (α.setSphere h q)) q' = _
      rw [setSphereClass_buildingClass (h.setSphere q), setSphere_setSphere, hq']
  · rintro ⟨⟨⟨w, s⟩, q'⟩, ⟨⟨h1, h2⟩, -⟩, h3⟩
    obtain ⟨β, rfl⟩ := exists_buildingClass w
    have hβ : β.IsMarked := mem_markedSet.1 (h𝒰 h1.1)
    change (setSphereClass (buildingClass δ β) q', s) = _ at h3
    rw [← h3, setSphereClass_buildingClass hβ]
    have h4 : SphereZero β.cr := by
      obtain ⟨h5, -, e, h6, h7⟩ := ClassData.mem_sols.1 h1
      exact h7 ▸ (hv β h5 e h6).smul s
    obtain ⟨q₁, hq₁⟩ := hβ.exists_setSphere_eq h4
    obtain ⟨x, hx⟩ := hβ.nonempty_mark
    have h5 : q₁ = q := ((congrArg (fun γ : Building H 3 (δ.δ 0).δ => γ.HasMarkValue q₁) hq₁).mp (setSphere_hasMarkValue hβ) x hx).symm.trans (h2 β rfl x hx)
    rw [h5] at hq₁
    refine (mem_sols_viaSphere hv (hβ.setSphere q')).2 ⟨?_, ?_⟩
    · rw [← setSphereForm_cr hβ]; exact sphereZero_setSphereForm hβ _
    · rw [setSphere_setSphere, hq₁]; exact h1

/-- **The solutions of `viaSphere q Λ` form a compact set**, if the solutions of `Λ` do; the replacement of the sphere is continuous in the building and the value. -/
theorem isCompact_sols_viaSphere (hcont : ContinuousOn (fun p : BldSpace δ × Q => setSphereClass p.1 p.2) (markedSet δ ×ˢ univ)) {q : Q} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {d d' : DiscFam δ} (h𝒰 : 𝒰 ⊆ markedSet δ)
    (hv : ClassData.SphereVanish ⟨𝒰, 𝒰, Λ, d'⟩) (hK : IsCompact (ClassData.sols ⟨𝒰, 𝒰, Λ, d'⟩)) : IsCompact (ClassData.sols ⟨viaU q 𝒰, viaU q 𝒰, viaSphere q Λ, d⟩) := by
  rw [sols_viaSphere_eq_image h𝒰 hv]
  have h1 : IsClosed {p : BldSpace δ × ℝ | ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = p.1 → α.HasMarkValue q} := (isClosed_markValue q).preimage continuous_fst
  refine ((hK.inter_right h1).prod isCompact_univ).image_of_continuousOn ?_
  refine ContinuousOn.prodMk (hcont.comp (f := fun p : (BldSpace δ × ℝ) × Q => (p.1.1, p.2)) (by fun_prop) fun p hp => ⟨h𝒰 hp.1.1.1, mem_univ _⟩) (by fun_prop)

end SFT
