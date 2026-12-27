import SFT.Building.DegenerationNecks
import SFT.Building.CompactnessHypothesis
import SFT.Building.FamilyConverge
import SFT.Building.BuildingInvariants

/-!
# The domains of convergent buildings in a family of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Theorem 3.4; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field
theory*, 4.5 and 7.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2.

Let the buildings `B_n` converge to the building `B` in the sense of `GeometricLim`, with domains which degenerate. Here the domains of the `B_n` are written as members of a uniformizing family of the
domain of `B`.

* `eventually_genus`: the arithmetic genera of the pieces are constant, for buildings of a fixed type.
* **`exists_family_of_discs`**: a family with additional points which are outside of given discs.
* **`exists_gluedRep`**: the pieces of the domains of the `B_n` are glued surfaces `(S_{c_n}, j(v_n))` of the family, with `c_n → 0`, `v_n → 0`, and the marked points and punctures correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {ι : Type} {𝒰 : Ultrafilter ι} {I : Type} [Fintype I] {X : I → NodalSurface 0} {𝒟 : ∀ c, SmallDiskStructure (X c)}
  {Z : ι → I → NodalSurface 0} {k : ℕ} {δ₀ : OrbitsStar H → ℝ}

/-! ## 1. The arithmetic genera -/

/-- **The arithmetic genera of the pieces are constant**, along the ultrafilter, for buildings of a fixed type. -/
theorem eventually_genus {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} (hBn : ∀ n, (Bn n).IsBuilding k δ₀) {α : ι → Building H k δ₀}
    (h : ∀ n, Nonempty (Building.Iso (⟨_, Bn n, hBn n⟩ : Building H k δ₀) (α n))) {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} (hτ : ∀ n, (α n).type = τ) (c : I) :
    ∃ a : ℤ, ∀ᶠ n in 𝒰, (Z n c).arithGenus = a := by
  have h1 : ∀ n, (Z n c).arithGenus ∈ τ.1.toFinset := fun n => by
    obtain ⟨f⟩ := h n
    have h2 : τ.1 = (Finset.univ : Finset I).val.map fun c => (Z n c).arithGenus := (congrArg Prod.fst (hτ n)).symm.trans (genera_eq f.φ)
    rw [Multiset.mem_toFinset, h2]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val c)
  have h3 : ∀ᶠ n in 𝒰, ∃ a ∈ (τ.1.toFinset : Set ℤ), (Z n c).arithGenus = a := Eventually.of_forall fun n => ⟨_, h1 n, rfl⟩
  obtain ⟨a, -, ha⟩ := (Ultrafilter.eventually_exists_mem_iff (τ.1.toFinset.finite_toSet)).1 h3
  exact ⟨a, ha⟩

/-! ## 2. The family -/

variable {B : BuildingData H (NodedSurface.sigma X)}

/-- The points of the piece `c` which are marked in the family. -/
theorem marks_eq (P : Set (NodedSurface.sigma X).S) (c : I) : (markedPieces B P c).marks = piecePts (B.free ∪ P) c := Set.ext fun _ => mem_marks_markedPieces

/-- **A family with additional points outside of given discs.** -/
theorem exists_family_of_discs (hB : B.IsBuilding k δ₀) (𝒟 : ∀ c, SmallDiskStructure (X c)) (hfree : ∀ c x z, inc X c z ∈ B.free → z ∉ (𝒟 c).cdisk x 1) :
    ∃ P : Set (NodedSurface.sigma X).S, P.Finite ∧ Nonempty (BuildingFamily B P ∅) ∧ (∀ c x, Disjoint (markedPieces B P c).marks ((𝒟 c).cdisk x 1)) ∧
      ∀ c, (markedPieces B P c).Admissible ∧ (markedPieces B P c).marks.Nonempty ∧ ∀ x, ¬ IsUnstableWith (X c) (markedPieces B P c).marks x := by
  have hfin : B.free.Finite := (hB.finite_neg.union hB.finite_mark).union hB.finite_pos
  have hinj : ∀ c, Injective (inc X c) := fun c => sigma_mk_injective (β := fun c => (X c).S)
  let G : ∀ c, Set (X c).S := fun c => {z | inc X c z ∈ B.free}
  choose m hm μ h h1 h2 h3 using fun c => exists_marks (𝒟 c) (G := G c) (hfin.preimage (hinj c).injOn) fun x => Set.disjoint_left.2 fun z hz hz' => hfree c x z hz hz'
  let P : Set (NodedSurface.sigma X).S := ⋃ c, inc X c '' (range (μ c) \ G c)
  have hPf : P.Finite := finite_iUnion fun c => ((finite_range (μ c)).subset sdiff_subset).image _
  have hPm : ∀ c z, inc X c z ∈ P ↔ z ∈ range (μ c) \ G c := fun c z => by
    refine ⟨fun hz => ?_, fun hz => mem_iUnion.2 ⟨c, mem_image_of_mem _ hz⟩⟩
    obtain ⟨c', z', hz', e⟩ := mem_iUnion.1 hz
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    exact hz'
  have hR : ∀ c, (markedPieces B P c).marks = range (μ c) := fun c => Set.ext fun z => by
    rw [marks_eq]
    change inc X c z ∈ B.free ∨ inc X c z ∈ P ↔ _
    refine (or_congr_right (hPm c z)).trans ⟨fun hz => hz.elim (fun hz => h2 c hz) fun hz => hz.1, fun hz => ?_⟩
    by_cases hG : z ∈ G c
    exacts [Or.inl hG, Or.inr ⟨hz, hG⟩]
  have hPs : Disjoint P B.special := Set.disjoint_left.2 fun ⟨c, z⟩ hz hz' => by
    obtain ⟨⟨i, hi⟩, h5⟩ := (hPm c z).1 hz
    rcases hz' with hz' | hz'
    · exact h5 hz'
    · exact h c i (hi ▸ mem_nodalPts_sigma.1 hz')
  have hst : ∀ c x, ¬ IsUnstableWith (X c) (markedPieces B P c).marks x := fun c x hx => h3 c x (by rw [hR] at hx; exact hx)
  refine ⟨P, hPf, exists_buildingFamily hB hPf hPs (fun c x hx => hst c x ?_) finite_empty, fun c x => ?_, fun c => ⟨admissible_markedPieces hB hPf hPs c, ?_, hst c⟩⟩
  · have e : piecePts (B.special ∪ P) c ∪ (X c).nodalPts = (markedPieces B P c).marks ∪ (X c).nodalPts := Set.ext fun z => by
      rw [marks_eq]
      change ((inc X c z ∈ B.free ∨ inc X c z ∈ _) ∨ inc X c z ∈ P) ∨ _ ↔ (inc X c z ∈ B.free ∨ inc X c z ∈ P) ∨ _
      rw [mem_nodalPts_sigma]
      tauto
    have key : ∀ A A' : Set (X c).S, A ∪ (X c).nodalPts = A' ∪ (X c).nodalPts → IsUnstableWith (X c) A x → IsUnstableWith (X c) A' x := fun A A' e h => by
      unfold IsUnstableWith IsUnstableOn at h ⊢
      rw [← e]; exact h
    exact key _ _ e hx
  · rw [hR]
    exact Set.disjoint_left.2 fun z ⟨i, hi⟩ hz => h1 c x i (hi ▸ hz)
  · rw [hR]; exact ⟨μ c ⟨0, hm c⟩, mem_range_self _⟩

/-! ## 3. The domains are members of the family -/

variable {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {P F₀ : Set (NodedSurface.sigma X).S}

/-- **The pieces of the domains are glued surfaces of the family.** -/
theorem exists_gluedRep (Λ : GeometricLim Φ B Bn) (𝓕 : BuildingFamily B P F₀) {c : I} {a : ℤ} (ha : ∀ᶠ n in 𝒰, (Z n c).arithGenus = a)
    (hPd : ∀ x, Disjoint (markedPieces B P c).marks ((𝒟 c).cdisk x 1)) (hadm : (markedPieces B P c).Admissible) (hne : (markedPieces B P c).marks.Nonempty)
    (hst : ∀ x, ¬ IsUnstableWith (X c) (markedPieces B P c).marks x) :
    ∃ (cc : ι → PlumbingPar (X c)) (v : ι → (𝓕.S.G c).𝔡.E) (ψ : ∀ n, (𝓕.𝔅.𝒟 c).Glued (cc n) → (Z n c).S), Tendsto v 𝒰 (𝓝 0) ∧
      GluedRep (Φ c) (𝓕.𝔅.𝒟 c) cc (fun n => (𝓕.S.G c).𝔡.j (v n)) ψ ∧ ∀ z, inc X c z ∈ B.free → ∀ᶠ n in 𝒰, ψ n ((𝓕.𝔅.𝒟 c).proj (cc n) z) = Λ.tr n c z := by
  let 𝔡 := (𝓕.S.G c).𝔡
  let _ : NormedSpace ℝ 𝔡.E := NormedSpace.restrictScalars ℝ ℂ 𝔡.E
  have _ : FiniteDimensional ℝ 𝔡.E := FiniteDimensional.trans ℝ ℂ 𝔡.E
  have hV : ∀ᶠ v in 𝓝 (0 : 𝔡.E), v ∈ 𝔡.V := 𝔡.isOpen_V.mem_nhds 𝔡.zero_mem
  have hJ : ∀ᶠ v in 𝓝 (0 : 𝔡.E), SmoothJ 𝔡.j v := hV.mono fun v hv => 𝔡.smooth v hv
  have h1 : Represents (X := (markedPieces B P c).X) (markedPieces B P c).Z (ksHalf 𝔡.j hJ.self_of_nhds) :=
    represents_ksHalf (fun V hV h => MarkedSurface.dbar_injective hadm hst _ hV h) _ (𝔡.effective 0 𝔡.zero_mem)
  have h2 : Represents (X := X c) ((markedPieces B P c).marks ∪ nodalPts (X c)) (ksHalf (X := X c) 𝔡.j hJ.self_of_nhds) := ⟨h1.ker, h1.inj, h1.surj⟩
  have hoff : ∀ x, Disjoint (markedPieces B P c).marks ((𝓕.𝔅.𝒟 c).cdisk x 1) := fun x => by
    refine ((𝓕.S.G c).off_marks.mono_left fun y hy => ?_).symm
    rw [𝓕.discs c] at hy
    exact SmallDiskStructure.mem_union.2 ⟨x, hy⟩
  have hag : ∀ᶠ v in 𝓝 (0 : 𝔡.E), (𝓕.𝔅.𝒟 c).AgreesOn (𝔡.j v) := hV.mono fun v hv => by rw [𝓕.discs c]; exact (𝓕.S.G c).agrees v hv
  obtain ⟨cc, v, ψ, k1, k2, k3, k4, k5, k6⟩ := exists_glued_params_of_marks (Φ c) ha hadm.finite hne hPd hst (fun n => Λ.tr n c) (G := {z | inc X c z ∈ B.free}) (fun z hz => Λ.tr_lim c z hz)
    (fun z hz => by rw [marks_eq]; exact Or.inl hz) (𝓕.𝔅.𝒟 c) hoff 𝔡.j 𝔡.j_zero hJ h2 hag
  refine ⟨cc, v, ψ, k2, ⟨k1, ?_, k3, k5, k6⟩, k4⟩
  have h3 := (SmoothJ.continuousAt hJ.self_of_nhds).tendsto.comp k2
  rw [𝔡.j_zero] at h3
  exact h3

end SFT
