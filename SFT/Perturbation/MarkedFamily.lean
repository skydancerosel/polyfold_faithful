import SFT.Building.NaturalFamily

/-!
# Natural families for marked data

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Definitions 2.3 and 2.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

The domain of a building without its trivial cylinders, where the ends which were joined by a chain of cylinders are nodal pairs, is a noded surface with punctures and marked points, but in general not the domain of a building. The
construction of the uniformizing families uses only that these points are finitely many and distinct.

* `IsMarkedData`: the punctures and marked points are finitely many, distinct, and not nodal.
* **`IsMarkedData.exists_natFamily`**: the natural families of `exists_nat_buildingFamily` exist for such data.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The punctures and marked points are finitely many, distinct, and not nodal.** Nothing is asked of the maps, the floors and the orbits. -/
structure IsMarkedData {X : NodedSurface} (B : BuildingData H X) : Prop where
  finite_neg : B.neg.Finite
  finite_mark : B.mark.Finite
  finite_pos : B.pos.Finite
  neg_mark : Disjoint B.neg B.mark
  neg_pos : Disjoint B.neg B.pos
  mark_pos : Disjoint B.mark B.pos
  free_nodal : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts

/-- Every building is an example. -/
theorem BuildingData.IsBuilding.isMarkedData {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) : IsMarkedData B :=
  ⟨h.finite_neg, h.finite_mark, h.finite_pos, h.neg_mark, h.neg_pos, h.mark_pos, h.free_nodal⟩

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P : Set (NodedSurface.sigma Y).S}

theorem IsMarkedData.admissible (hB : IsMarkedData B) (hP : P.Finite) (hPs : Disjoint P B.special) (c : I) : (markedPieces B P c).Admissible where
  finite := by
    have h1 : (B.neg ∪ B.mark ∪ B.pos ∪ P).Finite := ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union hP
    exact (h1.preimage (sigma_mk_injective (β := fun c => (Y c).S) (i := c)).injOn).subset fun x hx => mem_marks_markedPieces.1 hx
  disjoint l l' hne := by
    have h1 : Pairwise fun l l' => Disjoint (labelled B P l) (labelled B P l') := by
      have e1 : Disjoint P B.neg := hPs.mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))
      have e2 : Disjoint P B.mark := hPs.mono_right fun x hx => Or.inl (Or.inl (Or.inr hx))
      have e3 : Disjoint P B.pos := hPs.mono_right fun x hx => Or.inl (Or.inr hx)
      intro l l' h
      cases l <;> cases l' <;> first | exact absurd rfl h | skip
      exacts [hB.neg_mark, hB.neg_pos, e1.symm, hB.neg_mark.symm, hB.mark_pos, e2.symm, hB.neg_pos.symm, hB.mark_pos.symm, e3.symm, e1, e2, e3]
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (h1 hne) hx hx'
  off_nodes := disjoint_left.2 fun x hx hx' => by
    have h2 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 hx'
    rcases mem_marks_markedPieces.1 hx with h | h
    · exact disjoint_left.1 hB.free_nodal h h2
    · exact disjoint_left.1 hPs h (Or.inr h2)

theorem IsMarkedData.isStable (hB : IsMarkedData B) (hP : P.Finite) (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (c : I) : (markedPieces B P c).IsStable := by
  refine MarkedSurface.isStable_of_components (hB.admissible hP hPs c) ?_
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

/-- **The families exist**, with discs in given neighbourhoods. -/
theorem IsMarkedData.exists_natFamily (hB : IsMarkedData B) {P F : Set (NodedSurface.sigma Y).S} (hP : P.Finite) (hPs : Disjoint P B.special)
    (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (hF : F.Finite)
    {V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hV : ∀ z, V z ∈ 𝓝 z) :
    ∃ (𝓕 : BuildingFamily B P F) (ρ : ℝ), 𝓕.IsNat ρ ∧ ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := by
  have hα := hB.admissible hP hPs
  have hs := hB.isStable hP hPs hst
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
