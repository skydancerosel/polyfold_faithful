import SFT.Building.NaturalSystem
import SFT.Building.NaturalDiscs
import SFT.Building.BuildingFamily

/-!
# Natural families of domains

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1, 8.4 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

* `scaleChart ρ φ`: the coordinate `φ/ρ`; its closed unit disc is `{|φ| ≤ ρ}`.
* `DiscCompat α S ρ`: every isomorphism between components of the surfaces `α c` maps the natural discs of radius `ρ` at the points of `S` onto natural discs; **`eventually_discCompat`**: this holds for all small `ρ`.
* **`BuildingFamily.IsNat 𝓕 ρ`**: the deformations of the family are natural, and all discs, at the nodal points and at the free punctures, are the natural discs of radius `ρ`, for the set of the special points of the
  building; the natural sections vanish on them.
* **`exists_nat_buildingFamily`**: such families exist, with discs in given neighbourhoods.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Scaled coordinates -/

section Scale

variable {X : NodalSurface 0} {ρ : ℝ} (hρ : 0 < ρ) (φ : OpenPartialHomeomorph X.S ℂ)

theorem scale_ne (hρ : 0 < ρ) : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hρ).ne'

/-- The coordinate `φ/ρ`. -/
def scaleChart : OpenPartialHomeomorph X.S ℂ := φ ≫ₕ (Homeomorph.mulLeft₀ _ (scale_ne hρ)).toOpenPartialHomeomorph

theorem scaleChart_apply (p : X.S) : scaleChart hρ φ p = ((ρ⁻¹ : ℝ) : ℂ) * φ p := rfl

theorem scaleChart_symm (w : ℂ) : (scaleChart hρ φ).symm w = φ.symm (ρ * w) := by
  change φ.symm (((ρ⁻¹ : ℝ) : ℂ)⁻¹ * w) = _
  congr 2; push_cast; rw [inv_inv]

theorem scaleChart_source : (scaleChart hρ φ).source = φ.source := by rw [scaleChart, OpenPartialHomeomorph.trans_source]; simp

theorem mem_scaleChart_target {w : ℂ} : w ∈ (scaleChart hρ φ).target ↔ (ρ * w : ℂ) ∈ φ.target := by
  rw [scaleChart, OpenPartialHomeomorph.trans_target]
  change (True ∧ ((ρ⁻¹ : ℝ) : ℂ)⁻¹ * w ∈ φ.target) ↔ _
  rw [true_and]; push_cast; rw [inv_inv]

theorem scaleChart_image : (scaleChart hρ φ).symm '' closedBall 0 1 = φ.symm '' closedBall 0 ρ := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨ρ * w, ?_, (scaleChart_symm hρ φ w).symm⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  · rintro ⟨w, hw, rfl⟩
    have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    refine ⟨(ρ : ℂ)⁻¹ * w, ?_, by rw [scaleChart_symm, mul_inv_cancel_left₀ h0]⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_one]; exact hw

theorem scaleChart_target (h : closedBall 0 ρ ⊆ φ.target) : closedBall 0 1 ⊆ (scaleChart hρ φ).target := fun w hw => by
  rw [mem_scaleChart_target]
  refine h ?_
  rw [mem_closedBall_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]; nlinarith

theorem scaleChart_hol (h : P1soHolChart X φ) : P1soHolChart X (scaleChart hρ φ) :=
  holChart_comp h (fun z _ => (differentiableAt_id.const_mul _).differentiableWithinAt) fun z _ => by
    have : HasDerivAt (fun z : ℂ => ((ρ⁻¹ : ℝ) : ℂ) * z) (((ρ⁻¹ : ℝ) : ℂ) * 1) z := (hasDerivAt_id z).const_mul _
    change deriv (fun z : ℂ => ((ρ⁻¹ : ℝ) : ℂ) * z) z ≠ 0
    rw [this.deriv, mul_one]; exact scale_ne hρ

end Scale

/-! ## 2. Discs which are mapped onto each other -/

section Compat

variable {L L' : Type}

theorem isoEmb_preimage_Z {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) : (isoEmb g).f ⁻¹' β.Z = α.Z := by
  ext x
  refine ⟨fun hx => ?_, fun hx => g.mapsTo_Z hx⟩
  have h1 := g.symm.mapsTo_Z hx
  rwa [show g.symm.φ ((isoEmb g).f x) = x from g.symm_apply_apply x] at h1

/-- Stability of the components passes to the source of an embedding. -/
theorem isStable_piece_of_emb {β : MarkedSurface L} {β' : MarkedSurface L'} (f : HolEmb β'.X.j β.X.j) (hZ : f.f ⁻¹' β.Z = β'.Z) (h : ∀ C, (piece β C).IsStable) (C' : ConnectedComponents β'.X.S) :
    (piece β' C').IsStable := by
  obtain ⟨C, g, -⟩ := exists_piece_iso f hZ C'
  exact (h C).of_iso g.symm

variable {I : Type}

/-- **The isomorphisms between components map the natural discs of radius `ρ` at the points of `S` onto natural discs.** -/
def DiscCompat (α : I → MarkedSurface L) (S : ∀ c, Set (α c).X.S) (ρ : ℝ) : Prop :=
  ∀ c c' (C : ConnectedComponents (α c).X.S) (C' : ConnectedComponents (α c').X.S) (g : MarkedSurface.Iso (pieceS (α c) (S c) C) (pieceS (α c') (S c') C')) (w : (compX (α c).X C).S),
    (compι (α c).X C).f w ∈ S c → natDisc (α c) (S c) ((compι (α c).X C).f w) ρ ⊆ range (compι (α c).X C).f ∧
      (fun p => (compι (α c').X C').f (g.φ p)) '' ((compι (α c).X C).f ⁻¹' natDisc (α c) (S c) ((compι (α c).X C).f w) ρ) = natDisc (α c') (S c') ((compι (α c').X C').f (g.φ w)) ρ

theorem pieceS_Z {β : MarkedSurface L} {S : Set β.X.S} (hS : S ⊆ β.Z) (C : ConnectedComponents β.X.S) : (pieceS β S C).Z = (compι β.X C).f ⁻¹' β.Z := by
  have h1 : (pieceS β S C).marks = (compι β.X C).f ⁻¹' β.Z := by
    refine Subset.antisymm (iUnion_subset fun b => ?_) fun x hx => mem_iUnion.2 ⟨false, hx⟩
    cases b
    exacts [Subset.rfl, preimage_mono hS]
  have h2 : nodalPts (pieceS β S C).X = ∅ := piece_nodal β C
  rw [MarkedSurface.Z, h1, h2, union_empty]

/-- **It holds for all small radii.** -/
theorem eventually_discCompat [Finite I] {α : I → MarkedSurface L} {S : ∀ c, Set (α c).X.S} (hα : ∀ c, (α c).Admissible) (hS : ∀ c, S c ⊆ (α c).Z) (hc : ∀ c C, (piece (α c) C).IsStable) :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), DiscCompat α S ρ := by
  have hiso : ∀ c c' C C', Finite (MarkedSurface.Iso (pieceS (α c) (S c) C) (pieceS (α c') (S c') C')) := fun c c' C C' => finite_iso (isStable_pieceS (hc c C))
  refine eventually_all.2 fun c => eventually_all.2 fun c' => eventually_all.2 fun C => eventually_all.2 fun C' => eventually_all.2 fun g => ?_
  have hfin : ((compι (α c).X C).f ⁻¹' S c).Finite := ((MarkedSurface.finite_Z (hα c)).subset (hS c)).preimage (compι (α c).X C).inj.injOn
  have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ w ∈ (compι (α c).X C).f ⁻¹' S c, natDisc (α c) (S c) ((compι (α c).X C).f w) ρ ⊆ range (compι (α c).X C).f ∧
      (fun p => (compι (α c').X C').f (g.φ p)) '' ((compι (α c).X C).f ⁻¹' natDisc (α c) (S c) ((compι (α c).X C).f w) ρ) = natDisc (α c') (S c') ((compι (α c').X C').f (g.φ w)) ρ := by
    refine (hfin.eventually_all).2 fun w _ => ?_
    have a1 : (compι (α c).X C).f ⁻¹' (α c).Z = (pieceS (α c) (S c) C).Z := (pieceS_Z (hS c) C).symm
    have hZ' : ((compι (α c').X C').comp (isoEmb g)).f ⁻¹' (α c').Z = (pieceS (α c) (S c) C).Z := by
      rw [← isoEmb_preimage_Z g, pieceS_Z (hS c') C']; rfl
    have hS' : ((compι (α c').X C').comp (isoEmb g)).f ⁻¹' S c' = (compι (α c).X C).f ⁻¹' S c := by
      have h2 := g.2 true
      change g.φ '' ((compι (α c).X C).f ⁻¹' S c) = (compι (α c').X C').f ⁻¹' S c' at h2
      change g.φ ⁻¹' ((compι (α c').X C').f ⁻¹' S c') = _
      rw [← h2]; exact preimage_image_eq _ g.φ.injective
    have hst := isStable_piece_of_emb (β' := pieceS (α c) (S c) C) (compι (α c).X C) a1 (hc c)
    filter_upwards [eventually_image_disc (β' := pieceS (α c) (S c) C) (compι (α c).X C) a1 rfl hst w, eventually_image_disc (β' := pieceS (α c) (S c) C) ((compι (α c').X C').comp (isoEmb g)) hZ' hS' hst w] with ρ b1 b2
    rw [← b1]
    exact ⟨image_subset_range _ _, by rw [preimage_image_eq _ (compι (α c).X C).inj]; exact b2⟩
  exact h1.mono fun ρ h w hw => h w hw

end Compat

/-! ## 3. The family of a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- The natural coordinate at a point of the domain of a building, for the additional points `P`. -/
def natCoord (B : BuildingData H (NodedSurface.sigma Y)) (P : Set (NodedSurface.sigma Y).S) (z : (NodedSurface.sigma Y).S) : OpenPartialHomeomorph (Y z.1).S ℂ :=
  discChart (markedPieces B P z.1) (piecePts B.special z.1) z.2

/-- **A natural family**: the deformations are natural, all discs are the natural discs of radius `ρ`, and the isomorphisms between components map discs onto discs. -/
structure BuildingFamily.IsNat {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  natural : ∀ c, IsNatural (𝓕.S.G c).𝔡
  split : ∀ c, IsSplit (𝓕.S.G c).𝔡
  /-- the coordinate at every nodal point and every puncture -/
  chart : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, 𝓕.𝔅.chart z = sigmaChart z.1 (scaleChart pos (natCoord B P z))
  compat : DiscCompat (markedPieces B P) (piecePts B.special) ρ
  /-- the natural sections vanish on the discs -/
  sec : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ x, (⟨z.1, x⟩ : (NodedSurface.sigma Y).S) ∈ (𝓕.𝔅.chart z).symm '' closedBall 0 1 → ∀ a, (natS (markedPieces B P z.1) a).val x = 0

theorem piecePts_special_subset {P : Set (NodedSurface.sigma Y).S} (c : I) : piecePts B.special c ⊆ (markedPieces B P c).Z := by
  rintro x (h | h)
  · exact Or.inl (mem_marks_markedPieces.2 (Or.inl h))
  · exact Or.inr (mem_nodalPts_sigma.1 h)

/-- The isomorphisms of the marked surfaces preserve the special points. -/
theorem preimage_special {P : Set (NodedSurface.sigma Y).S} {c c' : I} (g : MarkedSurface.Iso (markedPieces B P c) (markedPieces B P c')) : (isoEmb g).f ⁻¹' piecePts B.special c' = piecePts B.special c := by
  have key : ∀ {c c' : I} (g : MarkedSurface.Iso (markedPieces B P c) (markedPieces B P c')), ∀ x ∈ piecePts B.special c, g.φ x ∈ piecePts B.special c' := fun {c c'} g x hx => by
    have h1 : ∀ l, x ∈ (markedPieces B P c).P l → g.φ x ∈ (markedPieces B P c').P l := fun l h => by rw [← g.2 l]; exact mem_image_of_mem _ h
    rcases hx with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (h1 .neg h)))
    · exact Or.inl (Or.inl (Or.inr (h1 .mark h)))
    · exact Or.inl (Or.inr (h1 .pos h))
    · exact Or.inr (mem_nodalPts_sigma.2 (nodalMap g.1 ⟨x, mem_nodalPts_sigma.1 h⟩).2)
  ext x
  refine ⟨fun hx => ?_, fun hx => key g x hx⟩
  have h1 := key g.symm _ hx
  rwa [show g.symm.φ ((isoEmb g).f x) = x from g.symm_apply_apply x] at h1

theorem hasStable_markedPieces {P : Set (NodedSurface.sigma Y).S} (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (c : I) :
    HasStableComponents (markedPieces B P c).X (markedPieces B P c).marks := by
  have h1 : (markedPieces B P c).marks ∪ nodalPts (Y c) = piecePts (B.special ∪ P) c ∪ nodalPts (Y c) := by
    ext x
    refine ⟨fun h => h.elim (fun h => Or.inl ?_) Or.inr, fun h => h.elim (fun h => ?_) Or.inr⟩
    · rcases mem_marks_markedPieces.1 h with h | h
      exacts [Or.inl (Or.inl h), Or.inr h]
    · rcases h with (h | h) | h
      exacts [Or.inl (mem_marks_markedPieces.2 (Or.inl h)), Or.inr (mem_nodalPts_sigma.1 h), Or.inl (mem_marks_markedPieces.2 (Or.inr h))]
  intro x hx
  refine hst c x ?_
  unfold IsUnstableWith IsUnstableOn at hx ⊢
  have h2 : (markedPieces B P c).marks ∪ (markedPieces B P c).X.nodalPts = piecePts (B.special ∪ P) c ∪ (Y c).nodalPts := h1
  rw [← h2]; exact hx

/-- **Natural families exist**, with discs at the punctures and nodal points in given neighbourhoods. -/
theorem exists_nat_buildingFamily {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {P F : Set (NodedSurface.sigma Y).S} (hP : P.Finite) (hPs : Disjoint P B.special)
    (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hF : F.Finite)
    {V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hV : ∀ z, V z ∈ 𝓝 z) :
    ∃ (𝓕 : BuildingFamily B P F) (ρ : ℝ), 𝓕.IsNat ρ ∧ ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := by
  have hα := admissible_markedPieces hB hP hPs
  have hs := isStable_markedPieces hB hP hPs hst
  have hc : ∀ c C, (piece (markedPieces B P c) C).IsStable := fun c C => isStable_piece (hα c) (hasStable_markedPieces hst c) C
  have hiso : ∀ c c', Finite (MarkedSurface.Iso (markedPieces B P c) (markedPieces B P c')) := fun c _ => finite_iso (hs c)
  -- the points which matter, with disjoint neighbourhoods
  let T : Set (NodedSurface.sigma Y).S := B.special ∪ (F ∪ P)
  have hspf : B.special.Finite := (((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union (NodedSurface.sigma Y).finite_nodalPts)
  have hT : T.Finite := hspf.union (hF.union hP)
  obtain ⟨V₁, hV₁, hVd⟩ := hT.t2_separation
  choose U hUo hUZ hU0 using fun c => exists_nhds_natS (hα c) (hc c)
  let N : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S := fun z => V z ∩ V₁ z ∩ {y | y.2 ∈ U y.1}
  have hN : ∀ z ∈ B.special, N z ∈ 𝓝 z := fun z hz =>
    inter_mem (inter_mem (hV z) ((hV₁ z).2.mem_nhds (hV₁ z).1)) (IsOpen.mem_nhds (isOpen_sigma_iff.2 hUo) (hUZ z.1 (piecePts_special_subset z.1 hz)))
  have hNT : ∀ z ∈ T, ∀ y ∈ T, y ∈ N z → y = z := fun z hz y hy h => by
    by_contra hne
    exact disjoint_left.1 (hVd hy hz hne) (hV₁ y).1 h.1.2
  have hNd : ∀ z ∈ T, ∀ y ∈ T, z ≠ y → Disjoint (N z) (N y) := fun z hz y hy hne => (hVd hz hy hne).mono (fun _ h => h.1.2) fun _ h => h.1.2
  -- the radius
  have hr1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z ∈ B.special, closedBall 0 ρ ⊆ (natCoord B P z).target ∧ (natCoord B P z).symm '' closedBall 0 ρ ⊆ (Sigma.mk (β := fun c => (Y c).S) z.1) ⁻¹' N z :=
    (hspf.eventually_all).2 fun z hz => eventually_natDisc (β := markedPieces B P z.1) (S := piecePts B.special z.1) z.2 ((continuous_sigmaMk (σ := fun c => (Y c).S)).continuousAt.preimage_mem_nhds (hN z hz))
  have hr2 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ c c' (g : MarkedSurface.Iso (markedPieces B P c) (markedPieces B P c')) (x : nodalPts (Y c)),
      g.φ '' natDisc (markedPieces B P c) (piecePts B.special c) x.1 ρ = natDisc (markedPieces B P c') (piecePts B.special c') (g.φ x.1) ρ :=
    eventually_all.2 fun c => eventually_all.2 fun c' => eventually_all.2 fun g => by
      have : Finite (nodalPts (Y c)) := (finite_nodalPts (Y c)).to_subtype
      exact eventually_all.2 fun x => eventually_image_disc (isoEmb g) (isoEmb_preimage_Z g) (preimage_special g) (hc c) x.1
  obtain ⟨ρ, ⟨⟨h1, h2⟩, h3⟩, hρ⟩ := (((((hr1.and hr2).and (eventually_discCompat hα piecePts_special_subset hc)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
  have hρ : 0 < ρ := hρ
  let χ : ∀ z : (NodedSurface.sigma Y).S, OpenPartialHomeomorph (Y z.1).S ℂ := fun z => scaleChart hρ (natCoord B P z)
  have hχi : ∀ z ∈ B.special, (sigmaChart z.1 (χ z)).symm '' closedBall 0 1 ⊆ N z := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    rw [sigmaChart_symm]
    exact (h1 z hz).2 (by rw [← scaleChart_image hρ]; exact mem_image_of_mem _ hw)
  have hχh : ∀ z, P1soHolChart (Y z.1) (χ z) := fun z => scaleChart_hol hρ _ ⟨(discChart_hol (β := markedPieces B P z.1) z.2).smooth, (discChart_hol (β := markedPieces B P z.1) z.2).smooth_symm, (discChart_hol (β := markedPieces B P z.1) z.2).holo⟩
  have hχm : ∀ z, z.2 ∈ (χ z).source := fun z => by rw [scaleChart_source]; exact mem_discChart (β := markedPieces B P z.1) z.2
  have hχ0 : ∀ z, χ z z.2 = 0 := fun z =>
    (scaleChart_apply hρ (natCoord B P z) z.2).trans ((congrArg (((ρ⁻¹ : ℝ) : ℂ) * ·) (discChart_zero (β := markedPieces B P z.1) (S := piecePts B.special z.1) z.2)).trans (mul_zero _))
  have hns : ∀ c (x : nodalPts (Y c)), (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.special := fun c x => Or.inr (mem_nodalPts_sigma.2 x.2)
  have hsT : ∀ {z}, z ∈ B.special → z ∈ T := fun h => Or.inl h
  have hinj : ∀ c, Injective fun x : (Y c).S => (⟨c, x⟩ : (NodedSurface.sigma Y).S) := fun c => sigma_mk_injective (β := fun c => (Y c).S)
  -- the discs at the nodal points
  let 𝒟 : ∀ c, SmallDiskStructure (Y c) := fun c =>
    { chart := fun x => χ ⟨c, x.1⟩
      hol := fun x => hχh ⟨c, x.1⟩
      mem := fun x => hχm ⟨c, x.1⟩
      zero := fun x => hχ0 ⟨c, x.1⟩
      target := fun x => scaleChart_target hρ _ (h1 _ (hns c x)).1
      disjoint := fun x y hxy => by
        rw [scaleChart_image, scaleChart_image]
        exact (((hNd _ (hsT (hns c x)) _ (hsT (hns c y)) fun h => hxy (Subtype.ext (hinj c h))).preimage (Sigma.mk c)).mono (h1 _ (hns c x)).2 (h1 _ (hns c y)).2)
      marked := fun _ i => i.elim0 }
  have hcd : ∀ c (x : nodalPts (Y c)), (𝒟 c).cdisk x 1 = natDisc (markedPieces B P c) (piecePts B.special c) x.1 ρ := fun c x => by
    rw [cdisk_eq_image le_rfl]; exact scaleChart_image hρ _
  have hcN : ∀ c (x : nodalPts (Y c)), (𝒟 c).cdisk x 1 ⊆ (Sigma.mk (β := fun c => (Y c).S) c) ⁻¹' N ⟨c, x.1⟩ := fun c x => by rw [hcd]; exact (h1 _ (hns c x)).2
  have hD : ∀ {c c'} (g : MarkedSurface.Iso (markedPieces B P c) (markedPieces B P c')), MapsDisks g.1 (𝒟 c) (𝒟 c') := fun {c c'} g => by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx⟩ := mem_union.1 hp
      exact mem_union.2 ⟨nodalMap g.1 x, (hcd c' _).symm.subset ((h2 c c' g x).subset (mem_image_of_mem _ ((hcd c x).subset hx)))⟩
    · obtain ⟨x, hx⟩ := mem_union.1 hp
      replace hx := (hcd c' x).subset hx
      have e1 : g.φ (nodalMap g.symm.1 x).1 = x.1 := g.apply_symm_apply x.1
      have h4 := (h2 c c' g (nodalMap g.symm.1 x)).trans (congrArg (fun y => natDisc (markedPieces B P c') (piecePts B.special c') y ρ) e1)
      obtain ⟨p', hp', rfl⟩ := h4.symm.subset hx
      exact ⟨p', mem_union.2 ⟨nodalMap g.symm.1 x, (hcd c _).symm.subset hp'⟩, rfl⟩
  have hmN : ∀ c (x : nodalPts (Y c)) (y : (Y c).S), y ∈ (𝒟 c).cdisk x 1 → (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ T → y = x.1 := fun c x y hy hyT =>
    hinj c (hNT _ (hsT (hns c x)) _ hyT (hcN c x hy))
  obtain ⟨S, hS⟩ := exists_natural_system hα hs hc 𝒟 hD (fun c => disjoint_left.2 fun p hp hp' => by
      obtain ⟨x, hx⟩ := mem_union.1 hp
      have h4 : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ T := (mem_marks_markedPieces.1 hp').elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inr h)
      have h5 := hmN c x p hx h4
      exact disjoint_left.1 (hα c).off_nodes hp' (h5 ▸ x.2))
    fun c a p hp => by
      obtain ⟨x, hx⟩ := mem_union.1 hp
      exact hU0 c a p (hcN c x hx).2
  obtain ⟨𝒯, -⟩ := S.exists_familySystem hα hs (W := fun _ => univ) fun _ => univ_mem
  -- all discs
  have hfs : ∀ z ∈ B.neg ∪ B.pos, z ∈ B.special := fun z hz => hz.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h)
  have hmk : ∀ z ∈ B.mark, z ∈ B.special := fun z hz => Or.inl (Or.inl (Or.inr hz))
  have hnm : ∀ c (x : nodalPts (Y c)), Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ N ⟨c, x.1⟩ := fun c x => image_subset_iff.2 (hcN c x)
  let 𝔅 : BuildingDisks B :=
    { 𝒟 := 𝒟
      free := fun z _ => sigmaChart z.1 (χ z)
      free_hol := fun z _ => sigmaChart_isHolChart z.1 _ ((hχh z).isHolChart (hχm z) (hχ0 z))
      free_target := fun z hz => by rw [sigmaChart_target]; exact scaleChart_target hρ _ (h1 z (hfs z hz)).1
      free_disjoint := fun z hz z' hz' hne => (hNd z (hsT (hfs z hz)) z' (hsT (hfs z' hz')) hne).mono (hχi z (hfs z hz)) (hχi z' (hfs z' hz'))
      free_nodal := fun z hz c x => (hNd z (hsT (hfs z hz)) ⟨c, x.1⟩ (hsT (hns c x)) fun h => by
        have h4 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos := h ▸ hz
        exact disjoint_left.1 hB.free_nodal (h4.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)).mono (hχi z (hfs z hz)) (hnm c x)
      free_mark := fun z hz => disjoint_left.2 fun y hy hy' => by
        have h4 := hNT z (hsT (hfs z hz)) y (hsT (hmk y hy')) (hχi z (hfs z hz) hy)
        rw [h4] at hy'
        exact hz.elim (fun h => disjoint_left.1 hB.neg_mark h hy') fun h => disjoint_left.1 hB.mark_pos hy' h
      node_mark := fun c x => disjoint_left.2 fun y hy hy' => by
        have h4 := hNT _ (hsT (hns c x)) y (hsT (hmk y hy')) (hnm c x hy)
        rw [h4] at hy'
        exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inr hy')) (mem_nodalPts_sigma.2 x.2) }
  have hch : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, 𝔅.chart z = sigmaChart z.1 (χ z) := fun z hz => by
    by_cases hf : z ∈ B.neg ∪ B.pos
    · rw [chart_free hf]
    · exact chart_nodal hf ((free_or_nodal hz).resolve_left hf)
  have hps : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, z ∈ B.special := fun z hz => union_subset BuildingData.punct_subset_special subset_union_right hz
  refine ⟨⟨S, 𝒯, 𝔅, fun c => (hS c).2.1, fun c => (hS c).1.symm, fun z hz c x hx v hv => (hS c).2.2.2.2 v hv x fun a => hU0 c a x (hχi z (hfs z hz) hx).2, fun x hx y hy hyx => ?_⟩, ρ,
    ⟨hρ, fun c => (hS c).2.2.2.1, fun c => (hS c).2.2.1, hch, h3, fun z hz x hx a => ?_⟩, fun z hz => ?_⟩
  · rw [hch x hx] at hyx
    exact hNT x (hsT (hps x hx)) y (Or.inr hy) (hχi x (hps x hx) hyx)
  · have h4 : (⟨z.1, x⟩ : (NodedSurface.sigma Y).S) ∈ (sigmaChart z.1 (χ z)).symm '' closedBall 0 1 := hch z hz ▸ hx
    exact hU0 z.1 a x (hχi z (hps z hz) h4).2
  · change (𝔅.chart z).symm '' _ ⊆ _
    rw [hch z hz]
    exact fun y hy => (hχi z (hps z hz) hy).1.1

end SFT
