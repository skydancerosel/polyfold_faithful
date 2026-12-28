import SFT.MarkedInvariance.FormFloors
import SFT.Marked.FaceForms
import SFT.Marked.CutInjective
import SFT.Invariance.MarkedEmpty

/-!
# Solutions with a sphere and two floors are joined buildings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6, 1.7, 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14.

A building `b ⊔ c` with a constant sphere `c` is not connected. That it is joined from its floors uses only that no connected part consists of trivial cylinders. Such a part would have the invariant of a trivial cylinder, which `Building.HasSphere` excludes.

* **`Building.HasSphere.noCylPart`**: a building with the property has no connected part of trivial cylinders.
* **`Building.HasSphere.exists_join`**: with two floors and standard trivial cylinders it is `join v u M` for its floors `v`, `u` without their trivial cylinders. The matching `M` may be empty.
* **`Building.hasSphere_floors`**: exactly one of the floors `v`, `u` has the property.
* **`ConsistentPerturbation.exists_join_of_hasSphere`**: for a solution, `v` and `u` are solutions without trivial cylinders.
* **`CutsOn.exists_isTwoFloor`**: near a solution with the property, the cut maps carry the solutions of the face to their floors in the sense of `IsTwoFloor`, and the sphere stays on the same floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. Buildings with a sphere and two floors -/

namespace Building

/-- **A building with a sphere has no connected part which consists of trivial cylinders.** -/
theorem HasSphere.noCylPart {α : Building H 3 (δ.δ 0).δ} (h : α.HasSphere) : NoCylPart α := fun W hW hn ⟨x, hx⟩ => by
  by_contra h1
  push Not at h1
  obtain ⟨P, hP⟩ := connInv_of_trivial le_rfl (δ.δ 0).pos (d := α.dom.pieceOf x) fun y hy => h1 y (NodedSurface.mem_of_pieceOf_eq hW (fun a b hab ha => hn a b hab ha) hy.symm hx)
  exact h.no_cyl _ P hP

/-- **A building with a sphere, two floors and standard trivial cylinders is joined from its floors.** The matching may be empty. -/
theorem HasSphere.exists_join {α : Building H 3 (δ.δ 0).δ} (h : α.HasSphere) (ht : α.data.top = 1) (hs : StdCyl α) :
    ∃ (hv : (α.floorBlock (Nat.zero_le _)).data.top = 0) (hu : (α.floorBlock ht.ge).data.top = 0) (M : PMatching (α.floorBlock (Nat.zero_le _)) (α.floorBlock ht.ge)), Nonempty (Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α) :=
  ⟨_, _, exists_join_iso_floorBlock (α := α) (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) ht hs h.no_cyl (Building.Iso.refl _) (Building.Iso.refl _)⟩

/-- A part without trivial cylinders which contains a point of the sphere has the property. -/
theorem HasSphere.of_agree {α γ : Building H 3 (δ.δ 0).δ} (hγ : γ.HasSphere) {i : α.dom.S → γ.dom.S} {s : ℕ} (hi : BuildingData.Agree i α.data γ.data s) (hn : ∀ x, ¬ α.data.IsTrivialCyl x) {x : α.dom.S} (hx : i x ∈ γ.sphereMark) : α.HasSphere := by
  have hk := (δ.δ 0).pos
  refine ⟨⟨_, ((sphereMark_of_agree le_rfl hk hi x).1 hx).2, fun c hc => ?_⟩, fun c P => NoCylPart.connInv_ne (fun W _ _ ⟨y, hy⟩ => ⟨y, hy, hn y⟩) c P⟩
  obtain ⟨y, hy, hyc, -⟩ := exists_sphere_of_partInv le_rfl hk ((connInv_eq_sphereInv_iff le_rfl hk c).1 hc)
  subst hyc
  obtain ⟨z, -, -, hsp, -⟩ := hγ.exists_sphere le_rfl hk
  have h1 : i x ∈ connectedComponent z := (hsp.symm.subset hx).2
  have h2 : i y ∈ connectedComponent z := (hsp.symm.subset ((sphereMark_of_agree le_rfl hk hi y).2 ⟨hy, hc⟩)).2
  have h3 : i y ∈ connectedComponent (i x) := by rw [← connectedComponent_eq h1]; exact h2
  have h4 : y ∈ i ⁻¹' connectedComponent (i x) := h3
  rw [hi.emb.preimage_component] at h4
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  exact (α.isClopen_connSet (α.dom.pieceOf x)).connectedComponent_subset rfl h4

/-- **The sphere of a joined building lies on exactly one of the two floors.** -/
theorem hasSphere_floors {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (h : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).HasSphere) (nv : ∀ x, ¬ v.data.IsTrivialCyl x)
    (nu : ∀ x, ¬ u.data.IsTrivialCyl x) : (v.HasSphere ∨ u.HasSphere) ∧ ¬ (v.HasSphere ∧ u.HasSphere) := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := exists_agree_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
    rcases h4 z hz.1 with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl (h.of_agree h1 nv hz)
    · exact Or.inr (h.of_agree h2 nu hz)
  · obtain ⟨y, hy, -⟩ := b.exists_sphere le_rfl (δ.δ 0).pos
    exact h.notMem_sphereMark a le_rfl (δ.δ 0).pos h1 h2 h3 y ((sphereMark_of_agree le_rfl (δ.δ 0).pos h2 y).2 hy)

end Building

/-! ## 2. Solutions -/

variable [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- **Solutions with a sphere and two floors are joined buildings**: the floors `v`, `u` are solutions without trivial cylinders, and one of them contains the sphere. -/
theorem ConsistentPerturbation.exists_join_of_hasSphere (h : ConsistentPerturbation R 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) (hc : α.HasSphere) :
    ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰 Λ u ∧ (∀ z, ¬ v.data.IsTrivialCyl z) ∧ (∀ z, ¬ u.data.IsTrivialCyl z) ∧
      (v.HasSphere ∨ u.HasSphere) ∧ IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ buildingClass δ α = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by
  have hfl := h.isSolutionFor_iff_floors.1 hα
  obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := hc.exists_join ht hfl.1.stdCyl
  exact ⟨_, _, hv, hu, M, hfl.2 _ _, hfl.2 _ _, not_isTrivialCyl_floorBlock _, not_isTrivialCyl_floorBlock _,
    (hasSphere_floors ((hasSphere_iff_of_iso Φ).2 hc) (not_isTrivialCyl_floorBlock _) (not_isTrivialCyl_floorBlock _)).1, hα.iso ⟨Φ.symm⟩, buildingClass_eq.2 ⟨Φ.symm⟩⟩

/-! ## 3. The cut maps -/

variable {ι : Type} [Fintype ι] {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {e : 𝒥 ≃ Fin (α.data.top + 1)} {O : Set R.S.A.Obj} {bv bu : 𝒥}

/-- The conditions of `CutsOn` hold on smaller neighbourhoods. -/
theorem CutsOn.mono (hO : CutsOn 𝔤 S α e O) {O' : Set R.S.A.Obj} (h1 : O' ⊆ O) (h2 : IsOpen O') (h3 : R.S.A.X.PObj.levelVal 1 x ∈ O') : CutsOn 𝔤 S α e O' :=
  ⟨h2, h3, h1.trans hO.subset, fun y hy => hO.top_eq y (h1 hy), fun y hy => hO.floor y (h1 hy)⟩

/-- **The cut maps carry the solutions of the face near a solution with a sphere to their floors.** Let `N` consist of solutions with two floors near `x`. In a neighbourhood of `x` the points of `N` are joined buildings, `cut_u` and `cut_v` give the upper and the lower floor, and the sphere lies on the upper floor for all of them, or on the lower floor for all of them. -/
theorem CutsOn.exists_isTwoFloor (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (h : ConsistentPerturbation R 𝒰 Λ) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hα : IsSolutionFor 𝒰 Λ α) (hc : α.HasSphere)
    (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) {N : Set R.S.A.Obj} (hd : ∀ y ∈ N, y ∈ O → R.S.A.X.PObj.degIndex y = 1) (hsol : ∀ y ∈ N, y ∈ O → ∃ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ ∧ IsSolutionFor 𝒰 Λ γ) :
    ∃ O' ⊆ O, CutsOn 𝔤 S α e O' ∧ (IsTwoFloor R N O' (𝔤.cut S bu) (𝔤.cut S bv) (fun _ u => u.HasSphere) ∨ IsTwoFloor R N O' (𝔤.cut S bu) (𝔤.cut S bv) (fun v _ => v.HasSphere)) := by
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (degIndex_eq_top hx).trans ht
  -- the floors of the points of the face
  have key : ∀ y ∈ O, R.S.A.X.PObj.degIndex y = 1 → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ → γ.HasSphere →
      ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), R.g y = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).HasSphere ∧
        R.g (𝔤.cut S bu y) = buildingClass δ u ∧ R.g (𝔤.cut S bv y) = buildingClass δ v ∧ (v.HasSphere ∨ u.HasSphere) := fun y hy hdy γ hγ sγ cγ => by
    have hd' := hdy.trans hdx.symm
    have hγt : γ.data.top = 1 := (hO.top_eq y hy hd' γ hγ).trans ht
    obtain ⟨hv, hu, M, ⟨Φ⟩⟩ := cγ.exists_join hγt (h.isSolutionFor_iff_floors.1 sγ).1.stdCyl
    have hj := (hasSphere_iff_of_iso Φ).2 cγ
    have h1 : ∀ (b : 𝒥) (i : ℕ) (_ : (e b).1 = i) (hi' : i ≤ γ.data.top), R.g (𝔤.cut S b y) = buildingClass δ (γ.floorBlock hi') := by
      rintro b _ rfl hi'
      exact hO.floor y hy hd' γ hγ b hi'
    exact ⟨_, _, hv, hu, M, hγ.trans (buildingClass_eq.2 ⟨Φ.symm⟩), hj, h1 bu 1 hbu hγt.ge, h1 bv 0 hbv (Nat.zero_le _), (hasSphere_floors hj (not_isTrivialCyl_floorBlock _) (not_isTrivialCyl_floorBlock _)).1⟩
  -- the buildings with a sphere form an open set
  have ho : IsOpen (R.over (hasSphereSet δ)) := R.isOpen_over isClopen_hasSphereSet.2
  have hcut : ∀ b, IsOpen (O ∩ 𝔤.cut S b ⁻¹' R.over (hasSphereSet δ)) := fun b => ((hS.isScSmoothOn_cut b).continuousOn.mono hO.subset).isOpen_inter_preimage hO.isOpen ho
  have hx1 : R.S.A.X.PObj.levelVal 1 x ∈ R.over (hasSphereSet δ) := show R.g _ ∈ _ from hx ▸ mem_hasSphereSet.2 hc
  obtain ⟨v₀, u₀, -, -, -, -, -, a1, a2, a3⟩ := key _ hO.mem hdx α hx hα hc
  have main : ∀ y ∈ N, y ∈ O → y ∈ R.over (hasSphereSet δ) → ∃ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ ∧ IsSolutionFor 𝒰 Λ γ ∧ γ.HasSphere := fun y hy hyO hys => by
    obtain ⟨γ, h1, h2⟩ := hsol y hy hyO
    exact ⟨γ, h1, h2, mem_hasSphereSet.1 (h1 ▸ (show R.g y ∈ _ from hys))⟩
  rcases a3 with a3 | a3
  · refine ⟨(O ∩ 𝔤.cut S bv ⁻¹' R.over (hasSphereSet δ)) ∩ R.over (hasSphereSet δ), fun y hy => hy.1.1, hO.mono (fun y hy => hy.1.1) ((hcut bv).inter ho) ⟨⟨hO.mem, show R.g _ ∈ _ from a2 ▸ mem_hasSphereSet.2 a3⟩, hx1⟩, Or.inr fun y hy => ?_⟩
    obtain ⟨γ, c1, c2, c3⟩ := main y hy.1 hy.2.1.1 hy.2.2
    obtain ⟨v, u, hv, hu, M, b1, b2, b3, b4, -⟩ := key y hy.2.1.1 (hd y hy.1 hy.2.1.1) γ c1 c2 c3
    exact ⟨v, u, hv, hu, M, b1, b2, b3, b4, mem_hasSphereSet.1 (b4 ▸ (show R.g (𝔤.cut S bv y) ∈ _ from hy.2.1.2))⟩
  · refine ⟨(O ∩ 𝔤.cut S bu ⁻¹' R.over (hasSphereSet δ)) ∩ R.over (hasSphereSet δ), fun y hy => hy.1.1, hO.mono (fun y hy => hy.1.1) ((hcut bu).inter ho) ⟨⟨hO.mem, show R.g _ ∈ _ from a1 ▸ mem_hasSphereSet.2 a3⟩, hx1⟩, Or.inl fun y hy => ?_⟩
    obtain ⟨γ, c1, c2, c3⟩ := main y hy.1 hy.2.1.1 hy.2.2
    obtain ⟨v, u, hv, hu, M, b1, b2, b3, b4, -⟩ := key y hy.2.1.1 (hd y hy.1 hy.2.1.1) γ c1 c2 c3
    exact ⟨v, u, hv, hu, M, b1, b2, b3, b4, mem_hasSphereSet.1 (b3 ▸ (show R.g (𝔤.cut S bu y) ∈ _ from hy.2.1.2))⟩

end SFT
