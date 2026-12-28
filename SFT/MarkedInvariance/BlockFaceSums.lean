import SFT.MarkedInvariance.BlockLocalProduct
import SFT.Marked.RectangleSums
import SFT.Marked.CentreSigns

/-!
# The sum over the faces of the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4.

* `sum_joinFace_of_local`: if the measures of the buildings joined from small sets of floors are products, then the measure of the whole face is the product of the total values. The pairs of floors are covered by countably many disjoint rectangles.
* `SpherePerturbation.upperFace_eq`, `SpherePerturbation.lowerFace_eq`: the measures of the faces, from `UpperLocalProduct` and `LowerLocalProduct`.
* **`SpherePerturbation.blockFaceIdentity`**: the identity between the integrals of the connected curves for `Λ₀` below and for `Λ₁` above the blocks, for each invariant `i` with good ends and each word. It follows from Stokes' theorem (`SpherePerturbation.sum_blockFaces_classes_eq_zero`). The constant spheres with three marked points are left out on both sides.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-! ## 1. From the pairs of solutions to the whole face -/

/-- Countably many of the rectangles around the points of a set cover it. -/
theorem exists_seq_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] {P : Set (X × Y)} {G : Set X → Set Y → Prop} (h0 : G ∅ ∅)
    (h : ∀ p ∈ P, ∃ E F, IsOpen E ∧ IsOpen F ∧ p.1 ∈ E ∧ p.2 ∈ F ∧ G E F) : ∃ (E : ℕ → Set X) (F : ℕ → Set Y), (∀ k, IsOpen (E k) ∧ IsOpen (F k) ∧ G (E k) (F k)) ∧ ∀ p ∈ P, ∃ k, p.1 ∈ E k ∧ p.2 ∈ F k := by
  choose! E F h1 h2 h3 h4 h5 using h
  obtain ⟨t, htP, htc, ht⟩ := countable_cover_nhdsWithin (s := P) (f := fun p => E p ×ˢ F p) fun p hp => mem_nhdsWithin_of_mem_nhds (((h1 p hp).prod (h2 p hp)).mem_nhds ⟨h3 p hp, h4 p hp⟩)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ => ⟨isOpen_empty, isOpen_empty, h0⟩, fun p hp => ?_⟩
    simpa using ht hp
  · obtain ⟨g, rfl⟩ := htc.exists_eq_range hne
    refine ⟨fun k => E (g k), fun k => F (g k), fun k => ⟨h1 _ (htP ⟨k, rfl⟩), h2 _ (htP ⟨k, rfl⟩), h5 _ (htP ⟨k, rfl⟩)⟩, fun p hp => ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (ht hp)
    exact ⟨k, hk⟩

/-- The floors of a joined building are determined up to isomorphism. -/
theorem nonempty_iso_floors {v u v' u' : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {hv' : v'.data.top = 0} {hu' : u'.data.top = 0} {M : PMatching v u} {M' : PMatching v' u'}
    (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (nv' : ∀ x, ¬ v'.data.IsTrivialCyl x) (nu' : ∀ x, ¬ u'.data.IsTrivialCyl x)
    (e : buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M')) :
    buildingClass δ v = buildingClass δ v' ∧ buildingClass δ u = buildingClass δ u' := by
  obtain ⟨φ⟩ := buildingClass_eq.1 e
  obtain ⟨a1⟩ := floorBlock_join_low hv hu M nv
  obtain ⟨a2⟩ := floorBlock_join_low hv' hu' M' nv'
  obtain ⟨b1⟩ := floorBlock_join_upp hv hu M nu
  obtain ⟨b2⟩ := floorBlock_join_upp hv' hu' M' nu'
  obtain ⟨c1⟩ := nonempty_iso_floorBlock_of_iso φ (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨c2⟩ := nonempty_iso_floorBlock_of_iso φ (i := 1) le_rfl le_rfl
  exact ⟨buildingClass_eq.2 ⟨(a1.symm.trans c1).trans a2⟩, buildingClass_eq.2 ⟨(b1.symm.trans c2).trans b2⟩⟩

variable [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 𝒰v 𝒰u : Set (BldSpace δ)} {Λ Λv Λu : FormSpace δ → ℚ≥0}

/-- **The measure of a face from the measures near the pairs of its floors.** `μ B`, `B ∈ ℬ`, are signed measures on the boundaries for the classes `B`; `gv w'`, `gu w'` are signed measures which live on the solutions with one floor in the classes `a`, `a'`. In the open sets `Nv`, `Nu` the floors of a solution with two floors are solutions. -/
theorem sum_joinFace_of_local (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {τ : Type*} {w : List τ} {a a' : BClass H} {m : ℕ} (ℬ : Finset (BClass H))
    (μ : ∀ B : BClass H, @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)))
    {A : Finset (Fin w.length) → ℝ} {c : ℝ} {gv gu : List τ → Set (BldSpace δ) → ℝ}
    (hgv : ∀ w', ∃ (f : @SignedMeasure (BldSpace δ) (borel _)) (I : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] I ∧ I ⊆ interiorSet 𝒰v Λv a ∧ (∀ D, MeasurableSet[borel (BldSpace δ)] D → Disjoint D I → f D = 0) ∧ ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = gv w' K)
    (hgu : ∀ w', ∃ (f : @SignedMeasure (BldSpace δ) (borel _)) (I : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] I ∧ I ⊆ interiorSet 𝒰u Λu a' ∧ (∀ D, MeasurableSet[borel (BldSpace δ)] D → Disjoint D I → f D = 0) ∧ ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = gu w' K)
    {Nv Nu : Set (BldSpace δ)} (oNv : @IsOpen (BldSpace δ) _ Nv) (oNu : @IsOpen (BldSpace δ) _ Nu) (iNv : interiorSet 𝒰v Λv a ⊆ Nv) (iNu : interiorSet 𝒰u Λu a' ⊆ Nu)
    (nv : ∀ v : Building H 3 (δ.δ 0).δ, v.data.top = 0 → v.cls = a → IsSolutionFor 𝒰v Λv v → ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ u : Building H 3 (δ.δ 0).δ, u.data.top = 0 → u.cls = a' → IsSolutionFor 𝒰u Λu u → ∀ x, ¬ u.data.IsTrivialCyl x)
    (hsol : ∀ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), (∀ x, ¬ v.data.IsTrivialCyl x) → (∀ x, ¬ u.data.IsTrivialCyl x) → v.cls = a → u.cls = a' → buildingClass δ v ∈ Nv → buildingClass δ u ∈ Nu →
      IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) → IsSolutionFor 𝒰v Λv v ∧ IsSolutionFor 𝒰u Λu u)
    (hloc : ∀ v₀ u₀ : Building H 3 (δ.δ 0).δ, v₀.data.top = 0 → u₀.data.top = 0 → IsSolutionFor 𝒰v Λv v₀ → IsSolutionFor 𝒰u Λu u₀ → v₀.cls = a → u₀.cls = a' →
      ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v₀), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u₀), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        (∀ B ∈ ℬ, MeasurableSet[R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ B m (floorJoinSet a a' K K'))) ∧
        ∑ B ∈ ℬ, μ B (bdPart R 𝒰 Λ B m (floorJoinSet a a' K K')) = c * splitSum w A (fun w' => gv w' K) fun w' => gu w' K') :
    ∑ B ∈ ℬ, μ B (joinFace R (indexClassPart R 𝒰 B (m + 1 : ℕ)) Λ 𝒰v Λv 𝒰u Λu a a') = c * splitSum w A (fun w' => gv w' univ) fun w' => gu w' univ := by
  classical
  let _ : MeasurableSpace (BldSpace δ) := borel _
  have : BorelSpace (BldSpace δ) := ⟨rfl⟩
  have : SecondCountableTopology (BldSpace δ) := (buildings_polyfold (buildingsData δ)).2.2.1
  choose f I₁ hI₁ hI₁s hf hfe using fun S : Finset (Fin w.length) => hgv (Weyl.restrictWord w S)
  choose g I₂ hI₂ hI₂s hg hge using fun S : Finset (Fin w.length) => hgu (Weyl.restrictWord w Sᶜ)
  -- countably many rectangles
  let G : Set (BldSpace δ) → Set (BldSpace δ) → Prop := fun E F => (E ⊆ Nv ∧ F ⊆ Nu) ∧ ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet K → MeasurableSet K' →
      (∀ B ∈ ℬ, MeasurableSet[R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ B m (floorJoinSet a a' K K'))) ∧
        ∑ B ∈ ℬ, μ B (bdPart R 𝒰 Λ B m (floorJoinSet a a' K K')) = c * splitSum w A (fun w' => gv w' K) fun w' => gu w' K'
  have hG0 : G ∅ ∅ := by
    refine ⟨⟨empty_subset _, empty_subset _⟩, fun K hK K' hK' hmK _ => ?_⟩
    obtain rfl := subset_empty_iff.1 hK
    have h1 : ∀ B, bdPart R 𝒰 Λ B m (floorJoinSet a a' (∅ : Set (BldSpace δ)) K') = ∅ := fun B => eq_empty_of_forall_notMem fun q ⟨v, u, _, _, _, _, _, _, _, _, h2, _⟩ => h2
    refine ⟨fun B _ => by rw [h1]; exact @MeasurableSet.empty _ (R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)), ?_⟩
    rw [Finset.sum_eq_zero fun B _ => by rw [h1]; exact VectorMeasure.empty _, splitSum_zero (Or.inl fun S => by rw [← hfe S _ hmK]; exact VectorMeasure.empty _), mul_zero]
  obtain ⟨E, F, hEF, hcov⟩ := exists_seq_cover (P := interiorSet 𝒰v Λv a ×ˢ interiorSet 𝒰u Λu a') hG0 (by
    rintro ⟨_, _⟩ ⟨⟨v, rfl, hv, hva, hvs⟩, ⟨u, rfl, hu, hua, hus⟩⟩
    obtain ⟨E, hE, F, hF, hEF⟩ := hloc v u hv hu hvs hus hva hua
    exact ⟨interior E ∩ Nv, interior F ∩ Nu, isOpen_interior.inter oNv, isOpen_interior.inter oNu, ⟨mem_interior_iff_mem_nhds.2 hE, iNv ⟨v, rfl, hv, hva, hvs⟩⟩, ⟨mem_interior_iff_mem_nhds.2 hF, iNu ⟨u, rfl, hu, hua, hus⟩⟩,
      ⟨inter_subset_right, inter_subset_right⟩, fun K hK K' hK' => hEF K (hK.trans (inter_subset_left.trans interior_subset)) K' (hK'.trans (inter_subset_left.trans interior_subset))⟩)
  obtain ⟨K, L, hK, hL, hsub, hdis, hKL⟩ := exists_disjoint_rectangles E F (fun k => (hEF k).1.measurableSet) fun k => (hEF k).2.1.measurableSet
  have hpart := fun i => (hEF i.1).2.2.2 (K i) (hsub i).1 (L i) (hsub i).2 (hK i) (hL i)
  -- the face is their disjoint union
  have hface : ∀ B, joinFace R (indexClassPart R 𝒰 B (m + 1 : ℕ)) Λ 𝒰v Λv 𝒰u Λu a a' = ⋃ i, bdPart R 𝒰 Λ B m (floorJoinSet a a' (K i) (L i)) := fun B => by
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro q ⟨y, v, u, hv, hu, M, hyq, hy, sv, su, hva, hua⟩
      obtain ⟨k, hk1, hk2⟩ := hcov (buildingClass δ v, buildingClass δ u) ⟨⟨v, rfl, hv, hva, sv⟩, ⟨u, rfl, hu, hua, su⟩⟩
      obtain ⟨i, hi1, hi2⟩ := hKL k _ _ hk1 hk2
      refine mem_iUnion.2 ⟨i, v, u, hv, hu, M, ?_, nv v hv hva sv, nu u hu hua su, hva, hua, hi1, hi2⟩
      rw [← hyq]; exact hy
    · rintro q ⟨v, u, hv, hu, M, hz, hnv, hnu, hva, hua, h1, h2⟩
      obtain ⟨y, -, hyq⟩ := q.2
      have hy : R.g y = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by rw [← hz, ← hyq]
      obtain ⟨z, hz1, hz2⟩ := q.2
      have hgz : R.g z = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := ((g_eq_iff R).2 (hz2.trans hyq.symm)).trans hy
      obtain ⟨sv, su⟩ := hsol v u hv hu M hnv hnu hva hua ((hEF i.1).2.2.1.1 ((hsub i).1 h1)) ((hEF i.1).2.2.1.2 ((hsub i).2 h2)) (solution_of_mem_classPart hn hR (indexClassPart_subset _) (supp_boundaryTheta_subset _ hz1).2 hgz).2
      exact ⟨y, v, u, hv, hu, M, hyq, hy, sv, su, hva, hua⟩
  have hdisj : ∀ B, Pairwise (Disjoint on fun i => bdPart R 𝒰 Λ B m (floorJoinSet a a' (K i) (L i))) := fun B => by
    refine fun i j hij => disjoint_left.2 ?_
    rintro q ⟨v, u, hv, hu, M, hz, n1, n2, -, -, h1, h2⟩ ⟨v', u', hv', hu', M', hz', n1', n2', -, -, h1', h2'⟩
    obtain ⟨e1, e2⟩ := nonempty_iso_floors n1 n2 n1' n2' (hz.symm.trans hz')
    exact hij (hdis i j _ _ h1 h2 (e1 ▸ h1') (e2 ▸ h2'))
  have h1 : HasSum (fun i => ∑ B ∈ ℬ, μ B (bdPart R 𝒰 Λ B m (floorJoinSet a a' (K i) (L i)))) (∑ B ∈ ℬ, μ B (joinFace R (indexClassPart R 𝒰 B (m + 1 : ℕ)) Λ 𝒰v Λv 𝒰u Λu a a')) :=
    hasSum_sum fun B hB => by
      let _ : MeasurableSpace (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)) := R.S.A.baseEP.bdSigma m (indexClassPart R 𝒰 B (m + 1 : ℕ)) (modelTheta R Λ)
      rw [hface B]
      exact VectorMeasure.hasSum_of_disjoint_iUnion (v := μ B) (fun i => (hpart i).1 B hB) (hdisj B)
  refine h1.unique (HasSum.congr_fun ?_ fun i => (hpart i).2)
  refine (hasSum_sum fun S _ => HasSum.mul_left _ ?_).mul_left c
  have h2 := (f S).hasSum_mul_rectangles (g S) (hI₁ S) (hI₂ S) (hf S) (hg S) hK hL hdis fun x hx y hy => by
    obtain ⟨k, hk1, hk2⟩ := hcov (x, y) ⟨hI₁s S hx, hI₂s S hy⟩
    exact hKL k _ _ hk1 hk2
  rw [hfe S _ MeasurableSet.univ, hge S _ MeasurableSet.univ] at h2
  exact h2.congr_fun fun i => by rw [hfe S _ (hK i), hge S _ (hL i)]

/-! ## 2. The faces of the blocks -/

namespace SpherePerturbation

section Faces

variable {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0}
  (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)

include h h₀ h₁

/-- The floors of a solution `join v u M` do not both have a marked sphere. -/
theorem not_two_spheres {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (hs : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (mv : v.HasSphere) (mu : u.HasSphere) : False := by
  have mj : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).IsMarked := mem_markedSet.1 (h.sub hs.1)
  obtain ⟨g0⟩ := floorBlock_join_low hv hu M (mv.not_isTrivialCyl le_rfl (δ.δ 0).pos hv)
  obtain ⟨g1⟩ := floorBlock_join_upp hv hu M (mu.not_isTrivialCyl le_rfl (δ.δ 0).pos hu)
  have e0 := mj.sphereFloor_eq_of_floorBlock (Nat.zero_le _) ((isMarked_iff_hasSphere le_rfl (δ.δ 0).pos).2 ((hasSphere_iff_of_iso g0).2 mv))
  have e1 := mj.sphereFloor_eq_of_floorBlock (i := 1) le_rfl ((isMarked_iff_hasSphere le_rfl (δ.δ 0).pos).2 ((hasSphere_iff_of_iso g1).2 mu))
  omega

/-- The floors of a solution `join v u M` are solutions, if the sphere lies on the upper floor. -/
theorem floors_of_join_upper {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (hs : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (mu : u.HasSphere) :
    IsSolutionFor 𝒰₀ Λ₀ v ∧ IsSolutionFor 𝒰 Λ u := by
  have g0 := floorBlock_join_low hv hu M nv
  have g1 := floorBlock_join_upp hv hu M (mu.not_isTrivialCyl le_rfl (δ.δ 0).pos hu)
  rcases h.floors_of_solution h₀ h₁ hs rfl with ⟨-, -, s0, s1⟩ | ⟨-, h3, -⟩
  · exact ⟨s0.iso g0, s1.iso g1⟩
  · exact absurd ⟨le_rfl, (hasSphere_iff_of_iso g1.some).2 mu⟩ h3

/-- The floors of a solution `join v u M` are solutions, if the sphere lies on the lower floor. -/
theorem floors_of_join_lower {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (hs : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (mv : v.HasSphere) :
    IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰₁ Λ₁ u := by
  have g0 := floorBlock_join_low hv hu M (mv.not_isTrivialCyl le_rfl (δ.δ 0).pos hv)
  have g1 := floorBlock_join_upp hv hu M nu
  rcases h.floors_of_solution h₀ h₁ hs rfl with ⟨-, ⟨h3, h4⟩, -⟩ | ⟨-, -, s0, s1⟩
  · exact (h.not_two_spheres h₀ h₁ hs mv ((hasSphere_iff_of_iso g1.some).1 h4)).elim
  · exact ⟨s0.iso g0, s1.iso g1⟩

theorem interiorSet_subset_hasSphereSet (a : BClass H) : interiorSet 𝒰 Λ a ⊆ hasSphereSet δ := by
  rintro _ ⟨α, rfl, -, -, hs⟩
  exact markedSet_subset (h.sub hs.1)

/-- A connected curve with the invariant of a constant sphere does not occur next to a block. -/
theorem joinFace_eq_empty (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {V : Set R.S.A.Obj} {B : BClass H} (hV : V ⊆ classPart R 𝒰 B) {a a' : BClass H} :
    (a.inv = sphereInv → joinFace R V Λ 𝒰₀ Λ₀ 𝒰 Λ a a' = ∅) ∧ (a'.inv = sphereInv → joinFace R V Λ 𝒰 Λ 𝒰₁ Λ₁ a a' = ∅) := by
  have key : ∀ {v : Building H 3 (δ.δ 0).δ}, v.cls.inv = sphereInv → v.HasSphere := fun h1 => (isMarked_of_inv ((inv_cls _).symm.trans h1) le_rfl (δ.δ 0).pos).hasSphere le_rfl (δ.δ 0).pos
  have mk : ∀ {v : Building H 3 (δ.δ 0).δ}, IsSolutionFor 𝒰 Λ v → v.HasSphere := fun h1 => (mem_markedSet.1 (h.sub h1.1)).hasSphere le_rfl (δ.δ 0).pos
  have sol : ∀ (q : R.S.A.baseEP.bdOver V (modelTheta R Λ)) {y : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ}, R.S.A.X.π y = q.1 → R.g y = buildingClass δ α → IsSolutionFor 𝒰 Λ α := fun q y α hy hα => by
    obtain ⟨z, hz, hzq⟩ := q.2
    exact (solution_of_mem_classPart hn hR hV (supp_boundaryTheta_subset _ hz).2 (((g_eq_iff R).2 (hzq.trans hy.symm)).trans hα)).2
  refine ⟨fun ha => eq_empty_of_forall_notMem ?_, fun ha => eq_empty_of_forall_notMem ?_⟩
  · rintro q ⟨y, v, u, hv, hu, M, hy, hg, -, su, rfl, -⟩
    exact h.not_two_spheres h₀ h₁ (sol q hy hg) (key ha) (mk su)
  · rintro q ⟨y, v, u, hv, hu, M, hy, hg, sv, -, -, rfl⟩
    exact h.not_two_spheres h₀ h₁ (sol q hy hg) (mk sv) (key ha)

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN 𝔉.orbPar odd ℝ)
  (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (𝒪₀ : ClassOrientations R 𝒰₀ hn hR 𝔉 I.L) (𝒪₁ : ClassOrientations R 𝒰₁ hn hR 𝔉 I.L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i)))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : 0 < k) (i : Invariants H) (w : List τ)

/-- **The measure of the faces with a connected curve for `Λ₀` below the block.** -/
theorem upperFace_eq {a a' : BClass H} (hloc : UpperLocalProduct h h₀ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk i w a a') (ha : a.IsConn) (hi : a.inv ≠ sphereInv) :
    ∑ B ∈ (h.finite_cls i).toFinset, blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w B (joinFace R (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) Λ 𝒰₀ Λ₀ 𝒰 Λ a a') =
      invSign I i * (joinWeight I i a a' : ℝ) * splitSum w (upperCoeff d k w) (fun w' => classMeasure h₀ 𝒪₀ Θ hΘ a w' univ) fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a' w' univ :=
  sum_joinFace_of_local hn hR _ (blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w) (exists_classMeasure h₀ 𝒪₀ Θ hΘ a) (exists_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a') (Nv := univ) (Nu := hasSphereSet δ) isOpen_univ isClopen_hasSphereSet.2 (subset_univ _)
    (h.interiorSet_subset_hasSphereSet h₀ h₁ a') (fun v hv hva _ => not_isTrivialCyl_of_conn hv (hva ▸ ha)) (fun u hu _ su => ((mem_markedSet.1 (h.sub su.1)).hasSphere le_rfl (δ.δ 0).pos).not_isTrivialCyl le_rfl (δ.δ 0).pos hu)
    (fun v u hv hu M nv _ _ _ _ mu hs => h.floors_of_join_upper h₀ h₁ nv hs (mem_hasSphereSet.1 mu)) fun v₀ u₀ hv hu sv su hva hua => hloc v₀ u₀ hv hu sv su hva hua ha hi

/-- **The measure of the faces with a connected curve for `Λ₁` above the block.** -/
theorem lowerFace_eq {a a' : BClass H} (hloc : LowerLocalProduct h h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk i w a a') (ha : a'.IsConn) (hi : a'.inv ≠ sphereInv) :
    ∑ B ∈ (h.finite_cls i).toFinset, blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w B (joinFace R (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) Λ 𝒰 Λ 𝒰₁ Λ₁ a a') =
      invSign I i * (joinWeight I i a a' : ℝ) * splitSum w (lowerCoeff d k w) (fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a w' univ) fun w' => classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ a' w' univ :=
  sum_joinFace_of_local hn hR _ (blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w) (exists_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a) (exists_classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ a') (Nv := hasSphereSet δ) (Nu := univ) isClopen_hasSphereSet.2 isOpen_univ
    (h.interiorSet_subset_hasSphereSet h₀ h₁ a) (subset_univ _) (fun v hv _ sv => ((mem_markedSet.1 (h.sub sv.1)).hasSphere le_rfl (δ.δ 0).pos).not_isTrivialCyl le_rfl (δ.δ 0).pos hv) (fun u hu hua _ => not_isTrivialCyl_of_conn hu (hua ▸ ha))
    (fun v u hv hu M _ nu _ _ mv _ hs => h.floors_of_join_lower h₀ h₁ nu hs (mem_hasSphereSet.1 mv)) fun v₀ u₀ hv hu sv su hva hua => hloc v₀ u₀ hv hu sv su hva hua ha hi

/-! ## 3. The identity -/

open Classical in
/-- **The identity between the integrals of the curves below and above the blocks**, for each invariant `i` of the joined buildings with good ends, and each word. The product formulas near the pairs of solutions are hypotheses.
The integrals over the classes of constant spheres with three marked points are replaced by `0` on both sides. -/
theorem blockFaceIdentity (i1 : GoodEnds 𝔉.orbPar i.2.1) (i2 : GoodEnds 𝔉.orbPar i.2.2) (hcΘ : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0)
    (hup : ∀ a a', UpperLocalProduct h h₀ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk i w a a') (hlow : ∀ a a', LowerLocalProduct h h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk i w a a') :
    (∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (upperCoeff d k w) (fun w' => if p.1.inv = sphereInv then 0 else classMeasure h₀ 𝒪₀ Θ hΘ p.1 w' univ) fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.2 w' univ) +
      ∑ᶠ p : BClass H × BClass H, (joinWeight I i p.1 p.2 : ℝ) * splitSum w (lowerCoeff d k w) (fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.1 w' univ) (fun w' => if p.2.inv = sphereInv then 0 else classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ p.2 w' univ) = 0 := by
  let ℬ := (h.finite_cls i).toFinset
  let μ := blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w
  let fU : BClass H → BClass H × BClass H → ℝ := fun B p => μ B (joinFace R (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) Λ 𝒰₀ Λ₀ 𝒰 Λ p.1 p.2)
  let fL : BClass H → BClass H × BClass H → ℝ := fun B p => μ B (joinFace R (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) Λ 𝒰 Λ 𝒰₁ Λ₁ p.1 p.2)
  let XU : BClass H × BClass H → ℝ := fun p => (joinWeight I i p.1 p.2 : ℝ) * splitSum w (upperCoeff d k w) (fun w' => if p.1.inv = sphereInv then 0 else classMeasure h₀ 𝒪₀ Θ hΘ p.1 w' univ) fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.2 w' univ
  let XL : BClass H × BClass H → ℝ := fun p => (joinWeight I i p.1 p.2 : ℝ) * splitSum w (lowerCoeff d k w) (fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη p.1 w' univ) (fun w' => if p.2.inv = sphereInv then 0 else classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ p.2 w' univ)
  change ∑ᶠ p, XU p + ∑ᶠ p, XL p = 0
  have he : invSign I i ≠ 0 := Rat.cast_ne_zero.2 (ClassIntegrals.endSign_ne_zero_of_oddOnce hN (by rw [I.coe_L _ i1.1]; exact i1.2) (by rw [I.coe_L _ i2.1]; exact i2.2))
  -- Stokes' theorem for each class
  have per : ∀ B ∈ ℬ, ∃ S : Finset (BClass H × BClass H), (∀ p, p.1.IsConn → p ∉ S → fU B p = 0) ∧ (∀ p, p.2.IsConn → p ∉ S → fL B p = 0) ∧ (∑ p ∈ S, ∑ᶠ _ : p.1.IsConn, fU B p) + ∑ p ∈ S, ∑ᶠ _ : p.2.IsConn, fL B p = 0 := fun B hB => by
    obtain ⟨α, -, hi, rfl⟩ := (h.finite_cls i).mem_toFinset.1 hB
    have hB2 : α.cls.1.2.2 = i.2 := (congrArg Prod.snd α.inv_cls).trans (congrArg Prod.snd hi)
    have hok : α.cls.EndsOK 𝔉.orbPar := ⟨by rw [hB2]; exact i1, by rw [hB2]; exact i2⟩
    obtain ⟨S, e1, e2, e3⟩ := h.exists_sum_blockFaces h₀ h₁ hn hR hρ Θ β hΘ hβ η hη w (Nat.add_pos_left hk (wordDeg d w)) subset_rfl (𝒪.isOr α.cls _ hok.1 hok.2) (h.over.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (moduliCompact hn δ) hcΘ hcη
    have e4 : μ α.cls = h.over.boundaryMeasure (Nat.add_pos_left hk (wordDeg d w)) subset_rfl (𝒪.isOr α.cls _ hok.1 hok.2) (h.over.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (sphereBlockClass R hρ Θ β hΘ hβ η hη w) := dif_pos hok
    refine ⟨S, fun p hp hpS => ?_, fun p hp hpS => ?_, ?_⟩
    · change μ _ _ = 0
      rw [e1 p hp hpS]; exact VectorMeasure.empty _
    · change μ _ _ = 0
      rw [e2 p hp hpS]; exact VectorMeasure.empty _
    · simp only [fU, fL, e4]; exact e3
  choose! S e1 e2 e3 using per
  -- the measures of the faces
  have hU : ∀ p, ∑ᶠ _ : p.1.IsConn, ∑ B ∈ ℬ, fU B p = invSign I i * XU p := fun p => by
    by_cases hp : p.1.IsConn
    swap
    · rw [finsum_eq_if, if_neg hp]
      refine (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (splitSum_zero (Or.inl fun S => ?_)))).symm
      split_ifs
      · rfl
      · exact dif_neg fun h3 => hp h3.1
    rw [finsum_eq_if, if_pos hp]
    by_cases hs : p.1.inv = sphereInv
    · refine (Finset.sum_eq_zero fun B _ => ?_).trans (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (splitSum_zero (Or.inl fun S => if_pos hs)))).symm
      change μ _ _ = 0
      rw [(h.joinFace_eq_empty h₀ h₁ hn hR (indexClassPart_subset _)).1 hs]; exact VectorMeasure.empty _
    · refine (h.upperFace_eq h₀ h₁ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk i w (hup p.1 p.2) hp hs).trans ?_
      simp only [XU, if_neg hs]; ring
  have hL : ∀ p, ∑ᶠ _ : p.2.IsConn, ∑ B ∈ ℬ, fL B p = invSign I i * XL p := fun p => by
    by_cases hp : p.2.IsConn
    swap
    · rw [finsum_eq_if, if_neg hp]
      refine (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (splitSum_zero (Or.inr fun S => ?_)))).symm
      split_ifs
      · rfl
      · exact dif_neg fun h3 => hp h3.1
    rw [finsum_eq_if, if_pos hp]
    by_cases hs : p.2.inv = sphereInv
    · refine (Finset.sum_eq_zero fun B _ => ?_).trans (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (splitSum_zero (Or.inr fun S => if_pos hs)))).symm
      change μ _ _ = 0
      rw [(h.joinFace_eq_empty h₀ h₁ hn hR (indexClassPart_subset _)).2 hs]; exact VectorMeasure.empty _
    · refine (h.lowerFace_eq h₀ h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk i w (hlow p.1 p.2) hp hs).trans ?_
      simp only [XL, if_neg hs]; ring
  -- the sum over the classes
  let T := ℬ.biUnion S
  have hsub : ∀ B ∈ ℬ, S B ⊆ T := fun B hB => Finset.subset_biUnion_of_mem S hB
  have zU : ∀ p ∉ T, XU p = 0 := fun p hp => (mul_eq_zero.1 ((hU p).symm.trans (finsum_prop_eq_zero fun hc => Finset.sum_eq_zero fun B hB => e1 B hB p hc fun h1 => hp (hsub B hB h1)))).resolve_left he
  have zL : ∀ p ∉ T, XL p = 0 := fun p hp => (mul_eq_zero.1 ((hL p).symm.trans (finsum_prop_eq_zero fun hc => Finset.sum_eq_zero fun B hB => e2 B hB p hc fun h1 => hp (hsub B hB h1)))).resolve_left he
  rw [finsum_eq_sum_of_support_subset (s := T) XU fun p hp => by_contra fun h1 => hp (zU p h1), finsum_eq_sum_of_support_subset (s := T) XL fun p hp => by_contra fun h1 => hp (zL p h1)]
  refine (mul_eq_zero.1 ?_).resolve_left he
  have comm : ∀ (P : Prop) (f : BClass H → ℝ), (∑ᶠ _ : P, ∑ B ∈ ℬ, f B) = ∑ B ∈ ℬ, ∑ᶠ _ : P, f B := fun P f => by
    by_cases hP : P <;> simp [hP]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun p _ => (hU p).symm.trans (comm _ _), Finset.sum_congr rfl fun p _ => (hL p).symm.trans (comm _ _), Finset.sum_comm, Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [← Finset.sum_subset (hsub B hB), ← Finset.sum_subset (hsub B hB)]
  · exact e3 B hB
  · exact fun p _ h1 => finsum_prop_eq_zero fun hc => e2 B hB p hc h1
  · exact fun p _ h1 => finsum_prop_eq_zero fun hc => e1 B hB p hc h1

end Faces

end SpherePerturbation

end SFT
