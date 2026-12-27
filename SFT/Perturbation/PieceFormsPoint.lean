import SFT.Perturbation.PieceFormsRaw

/-!
# The embeddings of the pieces near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; blueprint for the consistent perturbations, D1.7 (κ4).

Let `Θ_r` be the map of `exists_rawGluing`, from the surface of `B` onto the surface of `p`, and `q` a member of the family of the piece `b` with the parameters which belong to `z = (τ, p)`.

* `PieceInput.disc_inner`: the discs at the nodes of a piece are discs of `B`, with the same coordinate.
* `PieceInput.mem_dom_of_raw`, **`PieceInput.raw_eq_iff`**: on the part of the piece which is used, off small discs at the free punctures, `Θ_r(e_b(y)) = Θ_r(e_b(y'))` if and only if `[y] = [y']` in the surface of `q`.
* **`PieceInput.eventually_piecePt`**: for all `z` near `(τ₀, centre)`, `p` in the domain of the chart, and all such members `q` the map `[y] ↦ Θ_r(e_b(y))` is an embedding as in `PiecePt`.
* **`PieceInput.exists_piecePt_center`**: there is such a point over `(τ₀, centre)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] [Finite K]

namespace PieceInput

/-! ## 1. The discs at the nodes of a piece -/

variable {b : K} {z : Λ × X.Sp 0}

variable (𝔛) in
/-- The discs of the piece. -/
abbrev pieceDiscs (b : K) : EndDiscs (𝔛.fam b).Srf.S (RawEnd (𝔛.C b)) := discsAt (𝔛.𝓕' b).𝔅 RawEnd.pt fun _ z => z

/-- **The discs at the nodes of a piece are discs of `B`, with the same coordinate.** -/
theorem disc_inner (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (x' : Σ c', nodalPts (𝔛.Y' b c')) (y : (𝔛.fam b).Srf.S) :
    (𝔛.e b y ∈ (rawDiscs S Γf z).D (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')) ↔ y ∈ (𝔛.pieceDiscs b).D (.inl x')) ∧
      (y ∈ (𝔛.pieceDiscs b).D (.inl x') → (rawDiscs S Γf z).h (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')) (𝔛.e b y) = (𝔛.pieceDiscs b).h (.inl x') y) := by
  have hr : ∀ ζ : ℂ, ‖ζ‖ < 1 → 𝔛.e b (((𝔛.𝓕' b).𝔅.chart (RawEnd.pt (.inl x' : RawEnd (𝔛.C b)))).symm ζ) = (X.𝓕.𝔅.chart (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')).pt).symm ζ := fun ζ hζ => by
    rw [RawEnd.pt_map]; exact 𝔛.hD b _ (RawEnd.pt_mem _) ζ (mem_closedBall_zero_iff.2 hζ.le)
  have hm : ∀ {y}, y ∈ (𝔛.pieceDiscs b).D (.inl x') ↔ ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ ((𝔛.𝓕' b).𝔅.chart (RawEnd.pt (.inl x' : RawEnd (𝔛.C b)))).symm ζ = y := mem_discsAt_iff RawEnd.pt_mem
  have hm' : ∀ {y}, y ∈ (rawDiscs S Γf z).D (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')) ↔ ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ (X.𝓕.𝔅.chart (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')).pt).symm ζ = y := mem_discsAt_iff RawEnd.pt_mem
  refine ⟨?_, fun hy => ?_⟩
  · rw [hm, hm']
    refine exists_congr fun ζ => and_congr_right fun hζ => ?_
    rw [← hr ζ hζ]; exact (𝔛.hR b).emb.injective.eq_iff
  · obtain ⟨ζ, hζ, rfl⟩ := hm.1 hy
    obtain ⟨i, x, -, h2, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'.2
    have h3 : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨i, x⟩ := h2
    have h1 : (.inl ⟨i, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := ⟨b, x', h3⟩
    have e1 : rawMap Γf D (rawPar S z) (RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x')) ζ = ζ := by rw [h3]; exact h𝔇.inner i x h1 _ (hO i) ζ
    rw [hr ζ hζ]
    refine (discsAt_h (g := rawMap Γf D (rawPar S z)) RawEnd.pt_mem hζ.le).trans (e1.trans ?_)
    exact (discsAt_h (g := fun _ z => z) RawEnd.pt_mem hζ.le).symm

/-- The constants of the pairs inside the piece. -/
theorem rawConst_eq_one {q : (𝔛.fam b).Sp 0} (hd : q.1 ∈ glueDom (𝔛.hC b)) (ha : q.1.2.1 = nodeB S (𝔛.e b) z) (c' : 𝔛.I' b) (x' : nodalPts (𝔛.Y' b c')) (i : X.I) (x : nodalPts (X.Y i)) (h : 𝔛.e b ⟨c', x'.1⟩ = ⟨i, x.1⟩) :
    rawConst S z i (nodeOf x) = (gluePar q.1 c').at' x' := by
  have hm : s((⟨c', x'.1⟩ : (NodedSurface.sigma (𝔛.Y' b)).S), ⟨c', (partner x').1⟩) ∈ (NodedSurface.sigma (𝔛.Y' b)).nodes := mem_nodes_sigma.2 ⟨c', x', rfl, rfl⟩
  have h1 := gluingConst_neckPar (S := S) (z := z) (i := ⟨_, hm⟩) (Sym2.mem_mk_left _ _) h
  refine h1.symm.trans (((GlueReg.of_mem hd).at_eq c' x').trans (congrArg gluingConst ?_)).symm
  exact (hatPar_node q.1 (𝔛.floorNode b ⟨_, hm⟩)).trans (congrFun ha _)

variable {R : ℝ} {q : (𝔛.fam b).Sp 0}

/-- The pairs of the member `q`. -/
abbrev memPairs (q : (𝔛.fam b).Sp 0) : EndPairs (RawEnd (𝔛.C b)) := rawPairs (𝔛.C b) fun c => (gluePar q.1 c).1

theorem mem_pairs_of_raw (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hR : R ≤ 1) (hd : q.1 ∈ glueDom (𝔛.hC b)) (ha : q.1.2.1 = nodeB S (𝔛.e b) z) {y : (𝔛.fam b).Srf.S}
    (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ) : y ∈ (memPairs q).dom (𝔛.pieceDiscs b) 1 univ := by
  refine ⟨mem_univ _, ?_⟩
  rintro _ ⟨x', rfl⟩ h0 h1
  obtain ⟨i, x, h2, h3, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'.2
  have h3' : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨i, x⟩ := h3
  have hc : rawConst S z i (nodeOf x) = (memPairs q).c (.inl x') := rawConst_eq_one hd ha x'.1 x'.2 i x h2
  obtain ⟨g1, g2⟩ := disc_inner (S := S) h𝔇 hO x' y
  have h4 := hy.2 _ ⟨⟨i, x⟩, rfl⟩ (by change rawConst S z i (nodeOf x) ≠ 0; rw [hc]; exact h0) (h3' ▸ g1.2 h1)
  have h5 := g2 h1
  rw [h3'] at h5
  rw [h5] at h4
  change ‖rawConst S z i (nodeOf x)‖ < _ at h4
  rw [hc] at h4
  exact h4.trans_le (mul_le_mul_of_nonneg_right hR (norm_nonneg _))

/-- **The points of the piece which are used for the surface of `p` are used for the surface of `q`.** -/
theorem mem_dom_of_raw (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hR : R ≤ 1) (hd : q.1 ∈ glueDom (𝔛.hC b)) (ha : q.1.2.1 = nodeB S (𝔛.e b) z) {y : (𝔛.fam b).Srf.S}
    (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ) : y ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar q.1) := by
  have h := mem_pairs_of_raw h𝔇 hO hR hd ha hy
  rw [MultiDisks.mem_dom_iff_pt]
  rintro c x w h0 hw rfl
  have hw1 := hw.trans_lt ((gluePar q.1 c).norm_lt x)
  have e1 := symm_rawEnd (𝔛.hC b) (𝔛.𝓕' b).𝔅 x w
  have h2 := h.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ h0 ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨w, hw1, e1⟩)
  have h3 : (𝔛.pieceDiscs b).h (.inl ⟨c, x⟩) ⟨c, ((𝔛.𝓕' b).𝔅.𝒟 c).pt x w⟩ = w :=
    (congrArg ((𝔛.pieceDiscs b).h (.inl ⟨c, x⟩)) e1).symm.trans (discsAt_h (g := fun _ z => z) (e := (.inl ⟨c, x⟩ : RawEnd (𝔛.C b))) RawEnd.pt_mem hw1.le)
  rw [h3, one_mul] at h2
  exact absurd hw (not_le.2 h2)

/-- **The points of the piece are identified in the surface of `p` if and only if they are identified in the surface of `q`.** The points lie in the part which is used, and off the discs of radius `s` at the ends which are not inner ends; the constants are smaller than `s²`. -/
theorem raw_eq_iff (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hR : R ≤ 1) (hd : q.1 ∈ glueDom (𝔛.hC b)) (ha : q.1.2.1 = nodeB S (𝔛.e b) z) {T : Type} {Θr : X.Srf.S → T}
    (G : IsEndGluing R univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θr univ) {s : ℝ} (hs : 0 < s) (hc : ∀ i e, ‖rawConst S z i e‖ < s ^ 2) {y y' : (𝔛.fam b).Srf.S}
    (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ) (hy' : 𝔛.e b y' ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ)
    (hsy : ∀ x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI, 𝔛.e b y ∈ (rawDiscs S Γf z).D x → s ≤ ‖(rawDiscs S Γf z).h x (𝔛.e b y)‖)
    (hsy' : ∀ x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI, 𝔛.e b y' ∈ (rawDiscs S Γf z).D x → s ≤ ‖(rawDiscs S Γf z).h x (𝔛.e b y')‖) :
    Θr (𝔛.e b y) = Θr (𝔛.e b y') ↔ (𝔛.fam b).pr q y = (𝔛.fam b).pr q y' := by
  have G' := isEndGluing_multiProj (𝔛.hC b) (𝔛.𝓕' b).𝔅 (gluePar q.1) ((𝔛.𝓕' b).agrees_parO q)
  have m1 := mem_pairs_of_raw h𝔇 hO hR hd ha hy
  have m2 := mem_pairs_of_raw h𝔇 hO hR hd ha hy'
  refine (G.eq_iff _ hy _ hy').trans (Iff.trans ?_ (G'.eq_iff _ m1 _ m2).symm)
  refine or_congr (𝔛.hR b).emb.injective.eq_iff ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨i, x⟩, rfl⟩, h0, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩
    by_cases hin : (.inl ⟨i, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI
    · obtain ⟨b', x', hx'⟩ := hin
      obtain ⟨i₁, x₁, k2, k3, k4, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
      have k3' : RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl x') = .inl ⟨i₁, x₁⟩ := k3
      obtain ⟨rfl, k5⟩ := Sigma.mk.inj (Sum.inl_injective (hx'.symm.trans k3'))
      obtain rfl := eq_of_heq k5
      -- the end belongs to the piece `b`
      obtain rfl : b' = b := by
        obtain ⟨ζ, hζ, h4⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h1
        have h5 : (X.𝓕.𝔅.chart (RawEnd.pt (.inl ⟨i, x⟩ : RawEnd X.B))).symm ζ = 𝔛.e b' (((𝔛.𝓕' b').𝔅.chart (RawEnd.pt (.inl x' : RawEnd (𝔛.C b')))).symm ζ) := by
          rw [← hx', RawEnd.pt_map]; exact (𝔛.hD b' _ (RawEnd.pt_mem _) ζ (mem_closedBall_zero_iff.2 hζ.le)).symm
        exact congrArg Sigma.fst (𝔛.inj (a₁ := ⟨b', _⟩) (a₂ := ⟨b, y⟩) (h5.symm.trans h4))
      have hcc : rawConst S z i (nodeOf x) = (memPairs q).c (.inl x') := rawConst_eq_one hd ha x'.1 x'.2 i x k2
      obtain ⟨g1, g2⟩ := disc_inner (S := S) h𝔇 hO x' y
      obtain ⟨g3, g4⟩ := disc_inner (S := S) h𝔇 hO ⟨x'.1, partner x'.2⟩ y'
      have k4' : RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl ⟨x'.1, partner x'.2⟩) = .inl ⟨i, partner x⟩ := k4
      rw [hx'] at g1 g2
      rw [k4'] at g3 g4
      have n1 := g1.1 h1
      have n2 := g3.1 h2
      have d1 : ‖(rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b' y)‖ < 1 := h1'.trans_le hR
      have d2 : ‖(rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b' y')‖ < 1 := lt_of_lt_of_le h2' hR
      have h3' : (rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b' y) * (rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b' y') = rawConst S z i (nodeOf x) := h3
      rw [g2 n1] at d1 h3'
      rw [g4 n2] at d2 h3'
      exact ⟨.inl x', ⟨x', rfl⟩, by rw [← hcc]; exact h0, ⟨n1, d1⟩, ⟨n2, d2⟩, h3'.trans hcc⟩
    · exfalso
      have hin' : (.inl ⟨i, partner x⟩ : RawEnd X.B) ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
        rintro ⟨b', x', hx'⟩
        obtain ⟨i₁, x₁, -, k3, k4, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
        have k3' : RawEnd.map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl x') = .inl ⟨i₁, x₁⟩ := k3
        obtain ⟨rfl, k5⟩ := Sigma.mk.inj (Sum.inl_injective (hx'.symm.trans k3'))
        obtain rfl := eq_of_heq k5
        rw [partner_partner] at k4
        exact hin ⟨b', _, k4⟩
      have a1 := hsy _ hin h1
      have a2 := hsy' _ hin' h2
      have a3 : ‖(rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b y)‖ * ‖(rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b y')‖ = ‖rawConst S z i (nodeOf x)‖ := by rw [← norm_mul]; exact congrArg norm h3
      have a4 := hc i (nodeOf x)
      rw [← a3] at a4
      nlinarith [mul_le_mul a1 a2 hs.le (hs.le.trans a1)]
  · rintro ⟨_, ⟨x', rfl⟩, h0, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩
    obtain ⟨i, x, k2, k3, k4, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'.2
    have k3' : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨i, x⟩ := k3
    have k4' : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl ⟨x'.1, partner x'.2⟩) = .inl ⟨i, partner x⟩ := k4
    have hcc : rawConst S z i (nodeOf x) = (memPairs q).c (.inl x') := rawConst_eq_one hd ha x'.1 x'.2 i x k2
    have hcc' : rawConst S z i (nodeOf (partner x)) = rawConst S z i (nodeOf x) := congrArg (rawConst S z i) (nodeOf_partner x)
    obtain ⟨g1, g2⟩ := disc_inner (S := S) h𝔇 hO x' y
    obtain ⟨g3, g4⟩ := disc_inner (S := S) h𝔇 hO ⟨x'.1, partner x'.2⟩ y'
    rw [k3'] at g1 g2
    rw [k4'] at g3 g4
    have n1 := g1.2 h1
    have n2 := g3.2 h2
    have c0 : rawConst S z i (nodeOf x) ≠ 0 := by rw [hcc]; exact h0
    have b1 : ‖rawConst S z i (nodeOf x)‖ < R * ‖(rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b y)‖ := hy.2 _ ⟨⟨i, x⟩, rfl⟩ c0 n1
    have b2 : ‖rawConst S z i (nodeOf (partner x))‖ < R * ‖(rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b y')‖ := hy'.2 _ ⟨⟨i, partner x⟩, rfl⟩ (by change rawConst S z i (nodeOf (partner x)) ≠ 0; rw [hcc']; exact c0) n2
    rw [hcc'] at b2
    have h3' : (rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b y) * (rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b y') = rawConst S z i (nodeOf x) := by
      rw [g2 h1, g4 h2, hcc]; exact h3
    have b3 : ‖(rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b y)‖ * ‖(rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b y')‖ = ‖rawConst S z i (nodeOf x)‖ := by rw [← norm_mul, h3']
    rw [← b3] at b1 b2
    have p1 : 0 < ‖(rawDiscs S Γf z).h (.inl ⟨i, x⟩) (𝔛.e b y)‖ := norm_pos_iff.2 fun h => c0 (by rw [← h3', h, zero_mul])
    have p2 : 0 < ‖(rawDiscs S Γf z).h (.inl ⟨i, partner x⟩) (𝔛.e b y')‖ := norm_pos_iff.2 fun h => c0 (by rw [← h3', h, mul_zero])
    exact ⟨.inl ⟨i, x⟩, ⟨_, rfl⟩, c0, ⟨n1, lt_of_mul_lt_mul_right b2 p2.le⟩, ⟨n2, lt_of_mul_lt_mul_right ((mul_comm _ _).trans_lt b1) p1.le⟩, h3'⟩

/-! ## 2. The ends which are not inner ends -/

/-- The coordinates at the ends are jointly continuous. -/
theorem continuousAt_rawMap (x : RawEnd X.B) (h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c) (ζ : ℂ) :
    ContinuousAt (fun w : (Λ × X.Sp 0) × ℂ => rawMap Γf D (rawPar S w.1) x w.2) ((τ₀, X.center), ζ) := by
  have hp : ∀ c, Tendsto (fun w : (Λ × X.Sp 0) × ℂ => (rawPar S w.1 c, w.2)) (𝓝 ((τ₀, X.center), ζ)) (𝓝 (rawPar S (τ₀, X.center) c, ζ)) := fun c => by
    have h1 := (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c)
    have h2 : rawPar S (τ₀, X.center) c = (τ₀, 0) := tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := rawPar S (τ₀, X.center) c) (f := pure (τ₀, X.center))) (h1.mono_left (pure_le_nhds _)) (by simp [EventuallyEq, eventually_pure])
    rw [h2]
    exact (h1.comp (continuous_fst.tendsto ((τ₀, X.center), ζ))).prodMk_nhds (continuous_snd.tendsto ((τ₀, X.center), ζ))
  rcases x with x | y
  · exact Tendsto.comp (((D x.1).Γ x.2).smooth _ (h0 x.1) ζ).continuousAt.tendsto (hp x.1)
  · exact Tendsto.comp ((Γf y.1.1 y.1.2).smooth _ (h0 y.1.1) ζ).continuousAt.tendsto (hp y.1.1)

/-- **A compact set which does not contain certain ends stays away from them**: the coordinate at these ends is at least `s` on the set, for a fixed `s > 0` and all `z` near `(τ₀, centre)`. -/
theorem exists_end_bound (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c) {C : Set X.Srf.S} (hC : IsCompact C) :
    ∃ s > 0, ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ y ∈ C, ∀ x : RawEnd X.B, x.pt ∉ C → y ∈ (rawDiscs S Γf z).D x → s ≤ ‖(rawDiscs S Γf z).h x y‖ := by
  have hfF : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have key : ∀ᶠ w : (Λ × X.Sp 0) × ℝ in 𝓝 ((τ₀, X.center), (0 : ℝ)), ∀ y ∈ C, ∀ x : RawEnd X.B, x.pt ∉ C → y ∈ (rawDiscs S Γf w.1).D x → w.2 ≤ ‖(rawDiscs S Γf w.1).h x y‖ := by
    refine hC.eventually_forall_of_forall_eventually (P := fun (w : (Λ × X.Sp 0) × ℝ) (y : X.Srf.S) => ∀ x : RawEnd X.B, x.pt ∉ C → y ∈ (rawDiscs S Γf w.1).D x → w.2 ≤ ‖(rawDiscs S Γf w.1).h x y‖) fun y₀ hy₀ => ?_
    refine eventually_all.2 fun x => ?_
    by_cases hxC : x.pt ∈ C
    · exact Eventually.of_forall fun _ h => absurd hxC h
    have hx := RawEnd.pt_mem x
    by_cases hy : y₀ ∈ (X.𝓕.𝔅.chart x.pt).symm '' closedBall 0 1
    · obtain ⟨ζ, hζ, h1⟩ := hy
      have hζt := (X.𝓕.𝔅.isHolChart hx).2 hζ
      have hs : y₀ ∈ (X.𝓕.𝔅.chart x.pt).source := h1 ▸ (X.𝓕.𝔅.chart _).map_target hζt
      have hv : X.𝓕.𝔅.chart x.pt y₀ = ζ := by rw [← h1]; exact (X.𝓕.𝔅.chart _).right_inv hζt
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        have h2 := (X.𝓕.𝔅.chart x.pt).left_inv (X.𝓕.𝔅.isHolChart hx).1.1
        rw [(X.𝓕.𝔅.isHolChart hx).1.2.1, h1] at h2
        exact hxC (h2 ▸ hy₀)
      have hd := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv x
      have hne : rawMap Γf D (rawPar S (τ₀, X.center)) x ζ ≠ 0 := fun h => hζ0 (hd.inj (h.trans hd.zero.symm))
      have k2 : Tendsto (fun w : ((Λ × X.Sp 0) × ℝ) × X.Srf.S => (w.1.1, X.𝓕.𝔅.chart x.pt w.2)) (𝓝 (((τ₀, X.center), (0 : ℝ)), y₀)) (𝓝 ((τ₀, X.center), ζ)) := by
        refine ((continuous_fst.comp continuous_fst).tendsto (((τ₀, X.center), (0 : ℝ)), y₀)).prodMk_nhds ?_
        have := ((X.𝓕.𝔅.chart x.pt).continuousAt hs).tendsto.comp (continuous_snd.tendsto (((τ₀, X.center), (0 : ℝ)), y₀))
        rwa [hv] at this
      have k3 := ((continuousAt_rawMap (Γf := Γf) (S := S) x h0 ζ).tendsto.comp k2).norm
      have k4 : Tendsto (fun w : ((Λ × X.Sp 0) × ℝ) × X.Srf.S => w.1.2) (𝓝 (((τ₀, X.center), (0 : ℝ)), y₀)) (𝓝 0) := (continuous_snd.comp continuous_fst).tendsto (((τ₀, X.center), (0 : ℝ)), y₀)
      filter_upwards [k4.eventually_lt k3 (norm_pos_iff.2 hne)] with w a1 _ _
      exact a1.le
    · have hcl := isClosed_disc (X.𝓕.𝔅.isHolChart hx).2
      filter_upwards [(continuous_snd.tendsto (((τ₀, X.center), (0 : ℝ)), y₀)).eventually (hcl.isOpen_compl.mem_nhds hy)] with w a1 _ a2
      obtain ⟨ζ, hζ, h2⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 a2
      exact (a1 ⟨ζ, mem_closedBall_zero_iff.2 hζ.le, h2⟩).elim
  rw [nhds_prod_eq] at key
  obtain ⟨pa, h1, pb, h2, h3⟩ := eventually_prod_iff.1 key
  obtain ⟨s, h4, h5⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), pb s ∧ s ∈ Ioi 0).exists
  exact ⟨s, h5, h1.mono fun z hz => h3 hz h4⟩

/-! ## 3. The points with weights -/

/-- **The points with weights on the surface of `p`** are the images of those of `B` which are used, and `Θ_r = [·]` there. -/
theorem raw_mem_pts_iff (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hz : X.toFam.Nice z.2)
    (h1 : ∀ y ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos, RawTo S z y y) (h2 : ∀ c (x : nodalPts (X.Y c)), (gluePar z.2.1 c).at' x = 0 → RawTo S z ⟨c, x.1⟩ ⟨c, x.1⟩)
    (h3 : ∀ c (x : nodalPts (X.Y c)), rawConst S z c (nodeOf x) = 0 ↔ (gluePar z.2.1 c).at' x = 0) {Θr : X.Srf.S → (X.toFam.side z.2 hz).S₁.S}
    (G : IsEndGluing R univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θr univ) (hraw : ∀ y y', RawTo S z y y' → Θr y = X.toFam.pr z.2 y')
    {w : X.Srf.S} (hw : w ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ) :
    (Θr w ∈ (X.toFam.side z.2 hz).W₁.pts ↔ w ∈ X.toFam.Wt.pts) ∧ (w ∈ X.toFam.Wt.pts → RawTo S z w w ∧ w ∈ (X.toFam.side z.2 hz).dom) := by
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv
  have hdisc := isDiscs_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) hgm
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) hgm
  have hdom : (X.toFam.side z.2 hz).dom = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) := CenterFam.dom_eq hz
  -- the points with weights which are not glued
  have good : ∀ v : X.Srf.S, v ∈ X.B.neg ∪ X.B.pos ∨ (∃ c, ∃ x : nodalPts (X.Y c), v = ⟨c, x.1⟩ ∧ rawConst S z c (nodeOf x) = 0) → RawTo S z v v ∧ v ∈ (X.toFam.side z.2 hz).dom := by
    rintro v (hv | ⟨c, x, rfl, h0⟩)
    · refine ⟨h1 v (hv.elim (fun h => Or.inl (Or.inl h)) Or.inr), ?_⟩
      rw [hdom]; exact MultiDisks.core_subset_dom (X.𝓕.𝔅.free_subset_core _ (hv.elim (fun h => Or.inl (Or.inl h)) Or.inr))
    · refine ⟨h2 c x ((h3 c x).1 h0), ?_⟩
      rw [hdom]; exact MultiDisks.core_subset_dom (MultiDisks.mem_core_of_at (mem_nodalPts_sigma.2 x.2) ((MultiPar.at_mk _ x).trans ((h3 c x).1 h0)))
  have hcase : ∀ v ∈ X.toFam.Wt.pts, v ∈ X.B.neg ∪ X.B.pos ∨ ∃ c, ∃ x : nodalPts (X.Y c), v = ⟨c, x.1⟩ := fun v hv => by
    rcases BuildingDisks.free_or_nodal ((mem_pts_iff X.hB).1 hv) with h | h
    · exact Or.inl h
    · obtain ⟨c, v⟩ := v; exact Or.inr ⟨c, ⟨v, h⟩, rfl⟩
  -- a nodal point which is used is not glued
  have hnod : ∀ c (x : nodalPts (X.Y c)), (⟨c, x.1⟩ : X.Srf.S) ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → rawConst S z c (nodeOf x) = 0 := fun c x hx => by
    by_contra h0
    have h4 := hx.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ h0 (hcent.1 (.inl ⟨c, x⟩) (mem_univ _))
    have h5 : (rawDiscs S Γf z).h (.inl ⟨c, x⟩) ⟨c, x.1⟩ = 0 := hcent.2 (.inl ⟨c, x⟩) (mem_univ _)
    rw [h5, norm_zero, mul_zero] at h4
    exact absurd h4 (not_lt.2 (norm_nonneg _))
  have fwd : ∀ v ∈ X.toFam.Wt.pts, v ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → RawTo S z v v ∧ v ∈ (X.toFam.side z.2 hz).dom := fun v hv hvd => by
    refine good v ((hcase v hv).imp id ?_)
    rintro ⟨c, x, rfl⟩
    exact ⟨c, x, rfl, hnod c x hvd⟩
  refine ⟨⟨fun hp => ?_, fun hp => ?_⟩, fun hp => fwd w hp hw⟩
  · obtain ⟨w', hw', he⟩ := MultiDisks.exists_rep (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar z.2.1) (X.𝓕.agrees_parO z.2) (Θr w)
    have hd' : w' ∈ (X.toFam.side z.2 hz).dom := by rw [hdom]; exact hw'
    have he' : X.toFam.pr z.2 w' = Θr w := he
    rw [← he'] at hp
    have hp' : w' ∈ X.toFam.Wt.pts := ((X.toFam.side z.2 hz).G.pts w' hd').1 hp
    -- `w'` is the centre of a disc, and is not glued
    obtain ⟨x', hx', hc'⟩ : ∃ x' : RawEnd X.B, x'.pt = w' ∧ (x' ∈ (rawPairs X.B (rawConst S z)).A → (rawPairs X.B (rawConst S z)).c x' = 0) := by
      rcases hcase w' hp' with h | ⟨c, x, rfl⟩
      · exact ⟨.inr ⟨w', h⟩, rfl, fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr⟩
      · refine ⟨.inl ⟨c, x⟩, rfl, fun _ => (h3 c x).2 ?_⟩
        by_contra h0
        have hw2 := (MultiDisks.mem_dom_iff_pt (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar z.2.1)).1 hw'
        refine hw2 c x 0 h0 ((norm_zero).trans_le (norm_nonneg _)) ?_
        exact congrArg (Sigma.mk c) (SmallDiskStructure.pt_zero x).symm
    have hdw' : w' ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ := by
      refine ⟨mem_univ _, fun x hx h0 h4 => absurd ?_ h0⟩
      have h5 : w' ∈ (rawDiscs S Γf z).D x' := hx' ▸ hcent.1 x' (mem_univ _)
      obtain rfl : x = x' := hdisc.disj _ (mem_univ _) _ (mem_univ _) _ h4 h5
      exact hc' hx
    have hww : Θr w = Θr w' := he'.symm.trans (hraw _ _ (fwd w' hp' hdw').1).symm
    rcases (G.eq_iff _ hw _ hdw').1 hww with rfl | ⟨x, hx, h0, -, ⟨h4, -⟩, h6⟩
    · exact hp'
    · exfalso
      have h5 : w' ∈ (rawDiscs S Γf z).D x' := hx' ▸ hcent.1 x' (mem_univ _)
      have h7 : (rawPairs X.B (rawConst S z)).σ x = x' := hdisc.disj _ (mem_univ _) _ (mem_univ _) _ h4 h5
      have h8 : (rawDiscs S Γf z).h x' w' = 0 := by rw [← hx']; exact hcent.2 x' (mem_univ _)
      rw [h7, h8, mul_zero] at h6
      exact h0 h6.symm
  · obtain ⟨a1, a2⟩ := fwd w hp hw
    rw [hraw _ _ a1]
    exact ((X.toFam.side z.2 hz).G.pts w a2).2 hp

/-! ## 4. The embeddings -/

/-- **The embeddings of the pieces exist near the centre.** `V` is an open part of the surface of the piece whose closure contains no free puncture, and `R` is not larger than the radii of the maps `ϑ_c`. For `z = (τ, p)` near `(τ₀, centre)` and every
family of members `q_b` with the parameters belonging to `z` the map `[y] ↦ Θ_r(e_b(y))` is an embedding as in `PiecePt`. -/
theorem eventually_piecePt (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {V : Set (𝔛.fam b).Srf.S} (hV : IsOpen V) (hVf : ∀ y ∈ closure V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos)
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hRS : ∀ c, R ≤ (S c).r) : ∀ᶠ z in 𝓝 (τ₀, X.center), z.2 ∈ X.O → ∀ q : ∀ b, (𝔛.fam b).Sp 0, 𝔛.IsPar S z q → (𝔛.fam b).Nice (q b) →
      ∃ t : 𝔛.PiecePt Γf S b V R, t.z = z ∧ t.q = q b ∧ t.emb.V = (𝔛.fam b).pr t.q '' {y | y ∈ V ∧ 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ} := by
  classical
  have hG := exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ h𝔇.inv hR0 hRS
  have hcomp : CompactSpace (𝔛.fam b).Srf.S := inferInstance
  have hC : IsCompact (𝔛.e b '' closure V) := isClosed_closure.isCompact.image (𝔛.hR b).emb.continuous
  have hxC : ∀ x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI, x.pt ∉ 𝔛.e b '' closure V := by
    rintro x hx ⟨y, hy, h⟩
    exact hVf y hy (exists_free_of_pt 𝔛.hC 𝔛.hR 𝔛.hI X.hB hx h)
  obtain ⟨s, hs, hsb⟩ := exists_end_bound (S := S) h𝔇 hG.self_of_nhds.1 hC
  have hn : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z.2 ∈ X.toFam.O → X.toFam.Nice z.2 := (continuous_snd.tendsto (τ₀, X.center)).eventually X.toFam.eventually_nice
  filter_upwards [hG, hsb, eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (sq_pos_of_pos hs), eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀, eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀,
    𝔛.eventually_intertwines (S := S), hn] with z ⟨hO, Θr, G, hraw, hΘr⟩ a2 a3 a4 a5 a6 a7 a8 hp q hq hnq
  have hz : X.toFam.Nice z.2 := a8 (mem_toFam hp).choose
  let Θr' : X.Srf.S → (X.toFam.side z.2 hz).S₁.S := Θr
  have G' : IsEndGluing R univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θr' univ := G
  have hraw' : ∀ y y', RawTo S z y y' → Θr' y = X.toFam.pr z.2 y' := fun y y' h => h.eq S hraw
  let jM : ∀ c, AlmostComplexStructure E2 (X.Y c).S := fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2
  have hhol : ∀ {y}, y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → Intertwines (sigmaACS jM) (X.toFam.side z.2 hz).S₁.j Θr' y := fun {y} hy => by
    obtain ⟨c, y⟩ := y
    exact intertwines_of_piece (k' := jM) (hΘr c y hy)
  let V' : Set (𝔛.fam b).Srf.S := {y | y ∈ V ∧ 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ}
  have hfF : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  have hT := isTop_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv)
  have hV' : IsOpen V' := hV.inter ((G.isOpen_dom hR0 hR1 isOpen_univ ⟨fun e _ => hT.isOpen e (mem_univ _), fun e _ => hT.isClosed e (mem_univ _), fun e _ => hT.cont e (mem_univ _)⟩).preimage (𝔛.hR b).emb.continuous)
  have hVd : ∀ y ∈ V', y ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1) := fun y hy => mem_dom_of_raw h𝔇 hO hR1 (hq.dom b) (hq.a b) hy.2
  have hVd' : ∀ y ∈ V', y ∈ ((𝔛.fam b).side (q b) hnq).dom := fun y hy => by
    have h : ((𝔛.fam b).side (q b) hnq).dom = MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1) := CenterFam.dom_eq hnq
    rw [h]; exact hVd y hy
  have hfar : ∀ y ∈ V', ∀ x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI, 𝔛.e b y ∈ (rawDiscs S Γf z).D x → s ≤ ‖(rawDiscs S Γf z).h x (𝔛.e b y)‖ := fun y hy x hx h => a2 _ ⟨y, subset_closure hy.1, rfl⟩ x (hxC x hx) h
  have hiff : ∀ y ∈ V', ∀ y' ∈ V', Θr' (𝔛.e b y) = Θr' (𝔛.e b y') ↔ (𝔛.fam b).pr (q b) y = (𝔛.fam b).pr (q b) y' := fun y hy y' hy' =>
    raw_eq_iff h𝔇 hO hR1 (hq.dom b) (hq.a b) G' hs a3 hy.2 hy'.2 (hfar y hy) (hfar y' hy')
  -- the map on the surface of `q_b`
  let Θ : ((𝔛.fam b).side (q b) hnq).S₁.S → (X.toFam.side z.2 hz).S₁.S := fun ζ => if h : ∃ y ∈ V', (𝔛.fam b).pr (q b) y = ζ then Θr' (𝔛.e b h.choose) else Θr' (𝔛.e b (MultiDisks.exists_rep ((𝔛.𝓕' b).agrees_parO (q b)) ζ).choose)
  have hΘ : ∀ y ∈ V', Θ ((𝔛.fam b).pr (q b) y) = Θr' (𝔛.e b y) := fun y hy => by
    have h : ∃ y' ∈ V', (𝔛.fam b).pr (q b) y' = (𝔛.fam b).pr (q b) y := ⟨y, hy, rfl⟩
    exact (dif_pos h).trans ((hiff _ h.choose_spec.1 _ hy).2 h.choose_spec.2)
  have hw : ∀ y ∈ V', (Θr' (𝔛.e b y) ∈ (X.toFam.side z.2 hz).W₁.pts ↔ 𝔛.e b y ∈ X.toFam.Wt.pts) ∧ (𝔛.e b y ∈ X.toFam.Wt.pts → RawTo S z (𝔛.e b y) (𝔛.e b y) ∧ 𝔛.e b y ∈ (X.toFam.side z.2 hz).dom) := fun y hy =>
    raw_mem_pts_iff h𝔇 hO hz a4 a5 a6 G' hraw' hy.2
  have hpe : ∀ y ∈ V', (y ∈ (𝔛.fam b).Wt.pts ↔ 𝔛.e b y ∈ X.toFam.Wt.pts) := fun y hy => by
    have hyf := hVf y (subset_closure hy.1)
    constructor
    · intro h
      rcases BuildingDisks.free_or_nodal ((mem_pts_iff (𝔛.hC b)).1 h) with h | h
      · exact absurd h hyf
      · obtain ⟨c', y⟩ := y
        obtain ⟨i, x, h2, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB (x' := ⟨y, h⟩) (c' := c')
        exact (mem_pts_iff X.hB).2 (h2 ▸ Or.inr (mem_nodalPts_sigma.2 x.2))
    · intro h
      obtain ⟨x, hx⟩ := RawEnd.exists_pt ((mem_pts_iff X.hB).1 h)
      by_cases hin : x ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI
      · obtain ⟨b', x', rfl⟩ := hin
        rw [RawEnd.pt_map] at hx
        have h1 : (⟨b', RawEnd.pt (.inl x' : RawEnd (𝔛.C b'))⟩ : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S) = ⟨b, y⟩ := 𝔛.inj hx
        obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
        obtain rfl := eq_of_heq h1
        exact (mem_pts_iff (𝔛.hC b')).2 (RawEnd.pt_mem _)
      · exact absurd (exists_free_of_pt 𝔛.hC 𝔛.hR 𝔛.hI X.hB hin hx.symm) hyf
  refine ⟨{ z := z, nice := hz, q := q b, nice' := hnq, a := hq.a b, v := hq.v b, emb := { Θ := Θ, V := (𝔛.fam b).pr (q b) '' V', isOpen := ?_, inj := ?_, hol := ?_, pts := ?_, weight := ?_ }, raw := ?_ }, rfl, rfl, rfl⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h := MultiDisks.map_nhds_proj ((𝔛.𝓕' b).agrees_parO (q b)) (hVd y hy)
    have h1 : (𝔛.fam b).pr (q b) '' V' ∈ 𝓝 (MultiDisks.proj (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1) ((𝔛.𝓕' b).agrees_parO (q b)) y) := by
      rw [← h]; exact image_mem_map (hV'.mem_nhds hy)
    exact h1
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [hΘ y hy, hΘ y' hy'] at h
    exact (hiff y hy y' hy').1 h
  · rintro _ ⟨y, hy, rfl⟩
    refine intertwines_of_proj (𝒟' := (𝔛.𝓕' b).𝔅.𝒟) (a' := gluePar (q b).1) (hk := (𝔛.𝓕' b).agrees_parO (q b)) (f := Θ) (hVd y hy) ?_
    have h1 := (hhol hy.2).comp (a7 q hq b y)
    refine h1.congr ?_
    filter_upwards [hV'.mem_nhds hy] with y' hy'
    exact hΘ y' hy'
  · rintro _ ⟨y, hy, rfl⟩
    rw [hΘ y hy, (hw y hy).1, ← hpe y hy]
    exact ((𝔛.fam b).side (q b) hnq).G.pts y (hVd' y hy)
  · rintro _ ⟨y, hy, rfl⟩ hyp k
    have h1 : y ∈ (𝔛.fam b).Wt.pts := (((𝔛.fam b).side (q b) hnq).G.pts y (hVd' y hy)).1 hyp
    have h2 := (hpe y hy).1 h1
    obtain ⟨h3, h4⟩ := (hw y hy).2 h2
    rw [hΘ y hy, hraw' _ _ h3]
    refine ((X.toFam.side z.2 hz).G.weight _ h4 h2 k).trans (Eq.trans ?_ (((𝔛.fam b).side (q b) hnq).G.weight y (hVd' y hy) h1 k).symm)
    exact congrArg (δ.δ k).δ ((𝔛.hR b).orbit y).symm
  · intro y hy hyd y' h
    exact ⟨hVd' y ⟨hy, hyd⟩, ⟨y, ⟨hy, hyd⟩, rfl⟩, (hΘ y ⟨hy, hyd⟩).trans (hraw' _ _ h)⟩

/-- **The members at the centres** have the parameters which belong to `(τ₀, centre)`. -/
theorem isPar_center : 𝔛.IsPar S (τ₀, X.center) fun b => (𝔛.fam b).center where
  a b := by
    funext k
    refine Eq.trans (b := (0 : ℂ)) rfl (Eq.symm ?_)
    change nodeB S (𝔛.e b) (τ₀, X.center) k = 0
    rw [nodeB]
    split_ifs with h
    · have h1 : splitPar X.𝓕 (𝔛.e b (nodeL k)).1 (τ₀, X.center) = (τ₀, 0) := Prod.ext rfl (X.𝓕.famPar_zero X.v₀ _)
      rw [h1]
      exact ((S _).b_eq_zero_iff.self_of_nhds _).2 rfl
    · rfl
  v b := (pieceDef_center (S := S) (lam := 𝔛.lam b) X.v₀).symm
  dom b := (𝔛.fam b).center_dom

/-- **There is an embedding over `(τ₀, centre)`**, with the member at the centre of the family of the piece. -/
theorem exists_piecePt_center (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {V : Set (𝔛.fam b).Srf.S} (hV : IsOpen V) (hVf : ∀ y ∈ closure V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos)
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hRS : ∀ c, R ≤ (S c).r) : ∃ t : 𝔛.PiecePt Γf S b V R, t.z = (τ₀, X.center) ∧ t.q = (𝔛.fam b).center := by
  obtain ⟨t, t1, t2, -⟩ := (eventually_piecePt (S := S) h𝔇 hV hVf hR0 hR1 hRS).self_of_nhds X.center_mem _ isPar_center ((𝔛.fam b).eventually_nice.self_of_nhds (𝔛.fam b).center_mem)
  exact ⟨t, t1, t2⟩

end PieceInput

end SFT.Perturbation
