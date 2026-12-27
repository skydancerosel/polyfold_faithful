import SFT.Perturbation.PieceFormsCut

/-!
# The push-forward of forms, cut off in the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 13; blueprint for the consistent perturbations, D1.7 (κ4).

* `PieceInput.exists_cut`: a cut-off function `μ` on the surface of `B`, which is `1` on the zone for `s₃` and has support in the zone for `s₂ < s₃`.
* **`PieceInput.exists_pushCore`**: for `0 < r₀ ≤ r₁ < r₂ ≤ 1` there are operators `B(z)`, sc-smooth in `z = (τ, p)` near `(τ₀, centre)` for both filtrations, such that `B(z) ζ` is `ζ` at the points of the piece with `|h_x| ≥ r₂` at the free punctures, a multiple of `ζ` at the points with
`|h_x| ≥ r₀`, and `0` off the image of these points.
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

variable {b : K}

/-- A free puncture of a piece is an end which is not an inner end. -/
theorem outer_of_free {y : (𝔛.fam b).Srf.S} (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) {x : RawEnd X.B} (hx : x.pt = 𝔛.e b y) : x ∈ 𝔛.outer := by
  rintro ⟨b', x', rfl⟩
  rw [RawEnd.pt_map] at hx
  have h1 : (⟨b', RawEnd.pt (.inl x' : RawEnd (𝔛.C b'))⟩ : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S) = ⟨b, y⟩ := 𝔛.inj hx
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj h1
  obtain rfl := eq_of_heq h1
  exact Set.disjoint_left.1 (𝔛.hC b').free_nodal (hy.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x'.2.2)

/-- **The cut-off function**: it is `1` near the zone for `s₃`, and its support lies in the zone for `s₂ < s₃`. -/
theorem exists_cut (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) {s₂ s₃ : ℝ} (h2 : 0 < s₂) (h23 : s₂ < s₃) (h3 : s₃ ≤ 1) : ∃ μ : X.Srf.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ ∧
    tsupport μ ⊆ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₂ ∧ (∀ y ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) s₃, ∀ᶠ z in 𝓝 y, μ z = 1) ∧
    (∀ y ∈ tsupport μ, y ∈ X.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1) ∧ ∃ k : X.toFam.Srf.nodes → ℝ, ∀ i β, ∀ᶠ ζ in 𝓝 (0 : ℂ), μ ((X.toFam.Nk.φ (i, β)).symm ζ) = k i := by
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv)
  have c1 := (isOpen_zone' (S := S) (b := b) (A := 𝔛.outer) (z := (τ₀, X.center)) h𝔇 h0 (h23.trans_le h3)).isClosed_compl
  have c2 := isClosed_zone (S := S) (b := b) (A := 𝔛.outer) (z := (τ₀, X.center)) (r := s₃) h𝔇 h0
  have hcomp : CompactSpace X.Srf.S := inferInstance
  obtain ⟨χ, a1, a2, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) c1 c2 (Set.disjoint_left.2 fun w hw hw' => hw (zone_subset_zone' h23 hw'))
  have h4 : ∀ y ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) s₃, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => (eventually_nhdsSet_iff_forall.1 a2) y hy
  have h5 : tsupport χ ⊆ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₂ := fun y hy => by
    by_contra hcon
    exact (notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 a1) y hcon)) hy
  -- the nodal points in the support lie on inner necks
  have key : ∀ y ∈ tsupport χ, y ∈ X.Srf.nodalPts → ∃ (c : X.I) (x : nodalPts (X.Y c)), y = ⟨c, x.1⟩ ∧ (rawDiscs S Γf (τ₀, X.center)).D (.inl ⟨c, x⟩) ⊆ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₃ ∧
      (rawDiscs S Γf (τ₀, X.center)).D (.inl ⟨c, partner x⟩) ⊆ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₃ := fun y hy hyn => ?_
  · have h6 : ∀ y ∈ tsupport χ, y ∈ X.Srf.nodalPts → ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy hyn => by
      obtain ⟨c, x, rfl, k1, -⟩ := key y hy hyn
      exact h4 _ (zone'_subset_zone (k1 (hcent.1 (.inl ⟨c, x⟩) (mem_univ _))))
    refine ⟨χ, χ.contMDiff, h5, h4, h6, ?_⟩
    have ht : ∀ i β, Tendsto (fun ζ : ℂ => (X.toFam.Nk.φ (i, β)).symm ζ) (𝓝 0) (𝓝 (X.toFam.Nk.pt (i, β))) := fun i β => by
      have h7 := (X.toFam.Nk.disk (i, β)).hol
      have h8 := (X.toFam.Nk.φ (i, β)).symm.continuousAt ((X.toFam.Nk.φ (i, β)).map_source h7.1)
      rw [h7.2.1] at h8
      have h9 : (X.toFam.Nk.φ (i, β)).symm 0 = X.toFam.Nk.pt (i, β) := by rw [← h7.2.1]; exact (X.toFam.Nk.φ (i, β)).left_inv h7.1
      rw [ContinuousAt, h9] at h8; exact h8
    refine ⟨fun i => χ (X.toFam.Nk.pt (i, true)), fun i β => ?_⟩
    have hn : ∀ β, X.toFam.Nk.pt (i, β) ∈ X.Srf.nodalPts := fun β => nodePt_nodal X.hB (i, β)
    by_cases hs : ∃ β, X.toFam.Nk.pt (i, β) ∈ tsupport χ
    · obtain ⟨β₀, hβ₀⟩ := hs
      obtain ⟨c, x, q1, k1, k2⟩ := key _ hβ₀ (hn β₀)
      have q2 : X.toFam.Nk.pt (i, !β₀) = ⟨c, (partner x).1⟩ := by
        obtain ⟨c', x', e1, e2⟩ : ∃ c, ∃ x : nodalPts (X.Y c), X.toFam.Nk.pt (i, β₀) = ⟨c, x.1⟩ ∧ X.toFam.Nk.pt (i, !β₀) = ⟨c, (partner x).1⟩ := by
          have h1 := necks_pair X.hB X.𝓕.𝔅 i
          obtain ⟨c, x, h2, h3⟩ := mem_nodes_sigma.1 (h1 ▸ i.2)
          cases β₀
          · exact ⟨c, partner x, h3, h2.trans (congrArg (fun v : nodalPts (X.Y c) => (⟨c, v.1⟩ : X.Srf.S)) (partner_partner x).symm)⟩
          · exact ⟨c, x, h2, h3⟩
        obtain ⟨rfl, h3⟩ := Sigma.mk.inj (q1.symm.trans e1)
        obtain rfl : x = x' := Subtype.ext (eq_of_heq h3)
        exact e2
      have hall : ∀ β, ∀ᶠ z in 𝓝 (X.toFam.Nk.pt (i, β)), χ z = 1 := fun β => by
        rcases Bool.eq_or_eq_not β β₀ with rfl | rfl
        · rw [q1]; exact h4 _ (zone'_subset_zone (k1 (hcent.1 (.inl ⟨c, x⟩) (mem_univ _))))
        · rw [q2]; exact h4 _ (zone'_subset_zone (k2 (hcent.1 (.inl ⟨c, partner x⟩) (mem_univ _))))
      exact ((ht i β).eventually (hall β)).mono fun ζ h => h.trans (show χ (X.toFam.Nk.pt (i, true)) = 1 from (hall true).self_of_nhds).symm
    · push Not at hs
      have hall : ∀ β, ∀ᶠ z in 𝓝 (X.toFam.Nk.pt (i, β)), χ z = 0 := fun β => notMem_tsupport_iff_eventuallyEq.1 (hs β)
      exact ((ht i β).eventually (hall β)).mono fun ζ h => h.trans (show χ (X.toFam.Nk.pt (i, true)) = 0 from (hall true).self_of_nhds).symm
  obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (Or.inr hyn)
  have hd : y ∈ (rawDiscs S Γf (τ₀, X.center)).D x := hx ▸ hcent.1 x (mem_univ _)
  by_cases hxo : x ∈ 𝔛.outer
  · have h6 := (h5 hy).2 x hxo hd
    have h7 : (rawDiscs S Γf (τ₀, X.center)).h x x.pt = 0 := hcent.2 x (mem_univ _)
    rw [← hx, h7, norm_zero] at h6
    exact absurd h6 (not_lt.2 h2.le)
  · obtain ⟨⟨c, x⟩, rfl⟩ : ∃ x' : Σ c, nodalPts (X.Y c), x = .inl x' := by
      obtain ⟨b', x', h2⟩ := not_not.1 hxo
      obtain ⟨c₁, x₁, -, h4, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') X.hB x'.2
      exact ⟨⟨c₁, x₁⟩, h2.symm.trans h4⟩
    obtain ⟨k1, k2⟩ := disc_subset_zone' (S := S) (r := s₃) h𝔇 h0 hxo hd (h5 hy).1
    exact ⟨c, x, hx.symm, k1, k2⟩

/-- **The cut-off function is a function on the glued surface**: for `z` near `(τ₀, centre)` it has the same value at two points `y`, `y'` with `s ≤ R/2 + 1` which are glued. -/
theorem eventually_cut_eq {μ : X.Srf.S → ℝ} {k : X.toFam.Srf.nodes → ℝ} (hk : ∀ i β, ∀ᶠ ζ in 𝓝 (0 : ℂ), μ ((X.toFam.Nk.φ (i, β)).symm ζ) = k i) :
    ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hz : X.toFam.Nice z.2) (y y' : X.Srf.S), y ∈ (X.toFam.side z.2 hz).mid → y' ∈ (X.toFam.side z.2 hz).mid → X.toFam.pr z.2 y = X.toFam.pr z.2 y' → μ y = μ y' := by
  obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i => eventually_all.2 (hk i))
  filter_upwards [eventually_long (X := X) (τ₀ := τ₀) (2 * (1 + |Real.log s| / (2 * Real.pi)) + 2)] with z a3 hz y y' hy hy' hπ
  rcases (X.toFam.side z.2 hz).G.inj y ((X.toFam.side z.2 hz).mid_subset hy) y' ((X.toFam.side z.2 hz).mid_subset hy') hπ with h | ⟨i, hi, β, r, t, s1, s2, p1, p2⟩
  · rw [h]
  have p1' : y = (X.toFam.Nk.φ (i, β)).symm (expPolar (r, t)) := p1
  have p2' : y' = (X.toFam.Nk.φ (i, !β)).symm (expPolar (glLength (hatPar z.2.1 i) - r, glTwist (hatPar z.2.1 i) - t)) := p2
  have hm := lt_of_mem_mid X.toFam.Nk (a := hatPar z.2.1) hi (p2' ▸ hy')
  have hm' := lt_of_mem_mid X.toFam.Nk (a := hatPar z.2.1) hi (p1' ▸ hy)
  have s2' : r < glLength (hatPar z.2.1 i) := s2
  obtain ⟨g1, -, -⟩ := neck_estimate (t := t) (t' := glTwist (hatPar z.2.1 i) - t) hs (a3 i hi) hm s1 s2
  obtain ⟨g2, -, -⟩ := neck_estimate (s := glLength (hatPar z.2.1 i) - r) (t := glTwist (hatPar z.2.1 i) - t) (t' := t) hs (a3 i hi) (by rw [sub_sub_cancel]; exact hm') (sub_pos.2 s2') (sub_lt_self _ s1)
  rw [p1', p2', hs' (by rwa [dist_zero_right]) i β, hs' (by rwa [dist_zero_right]) i (!β)]

/-- **The push-forward of forms from a piece to the building, cut off in the core.** Let `R` be small and `0 < r₀ ≤ r₁ < r₂ ≤ 1`. There are operators `B(z)`, sc-smooth in `z = (τ, p)` near `(τ₀, centre)` for both filtrations, such that for all `z` near `(τ₀, centre)`, every family of members `q`
with the parameters belonging to `z`, every map `Θ` from the surface of `q_b` with `Θ[y] = [y']` whenever `ϑ_z(e_b(y)) = [y']`, and every form `ζ` along `q_b`, read by `v` at the points which are glued to points with `|h_x| ≥ r₁` (for the parameter `(τ₀, centre)`):

* `B(z) v` is `ζ` at the points `[y]` with `|h_x| ≥ r₂` at the free punctures;
* `B(z) v` is a multiple of `ζ` at the points `[y]` with `|h_x| ≥ r₀`;
* `B(z) v` vanishes at the points which do not lie in the image of the points `[y]` with `|h_x| ≥ r₀`.

The points at which `v` has to read `ζ` do not depend on `r₀`. -/
theorem exists_pushCore (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) : ∃ R₀ > 0, R₀ ≤ 1 ∧ ∀ R, 0 < R → R ≤ R₀ → ∀ r₀ r₁ r₂ : ℝ, 0 < r₀ → r₀ ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v),
    ∃ (N : Set (Λ × X.Sp 0)) (B : Λ × X.Sp 0 → ((𝔛.fam b).Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.toFam.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ (τ₀, X.center) ∈ N ∧
      ScFibMap (E := X.𝓕.TSp Λ X.N X.hB) (F := (𝔛.fam b).Wt.cform hJ 2 le_rfl) (F' := X.toFam.Wt.cform hJ 2 le_rfl) N B ∧
      ∀ z ∈ N, z.2 ∈ X.O → ∀ (hz : X.toFam.Nice z.2) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ (hq : (𝔛.fam b).Nice (q b)) (Θ : ((𝔛.fam b).side (q b) hq).S₁.S → (X.toFam.side z.2 hz).S₁.S),
        (∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y', RawTo S z (𝔛.e b y) y' → Θ ((𝔛.fam b).pr (q b) y) = X.toFam.pr z.2 y') →
        ∀ (v : ((𝔛.fam b).Wt.cform hJ 2 le_rfl) 0) (ζ : ((𝔛.fam b).side (q b) hq).S₁.S → E2 →L[ℝ] F), (∀ x w, ζ x (((𝔛.fam b).side (q b) hq).S₁.j.J x w) = -J₀ (ζ x w)) →
          (∀ y ∉ (𝔛.fam b).Wt.pts, y ∈ ((𝔛.fam b).side (q b) hq).mid → (∃ y₁ ∈ ((𝔛.fam b).side (q b) hq).dom, 𝔛.e b y₁ ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) r₁ ∧ (𝔛.fam b).pr (q b) y₁ = (𝔛.fam b).pr (q b) y) → ∀ w, evLin hJ (𝔛.fam b).Wt 2 le_rfl 0 v y (shiftJ (𝔛.fam b).Srf.j ((𝔛.fam b).side (q b) hq).κ y w) = ζ ((𝔛.fam b).pr (q b) y) (((𝔛.fam b).side (q b) hq).Dπ y w)) →
          (∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r₀ → 
            ∃ c : ℝ, (𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r₂ → c = 1) ∧ (c ≠ 0 → ((𝔛.fam b).pr (q b) y ∈ ((𝔛.fam b).side (q b) hq).W₁.pts ↔ Θ ((𝔛.fam b).pr (q b) y) ∈ (X.toFam.side z.2 hz).W₁.pts)) ∧ (∀ y' ∈ (X.toFam.side z.2 hz).mid, X.toFam.pr z.2 y' = Θ ((𝔛.fam b).pr (q b) y) → y' ∉ X.toFam.Wt.pts → ∀ w w', (X.toFam.side z.2 hz).Dπ y' w' = tm ((𝔛.fam b).side (q b) hq).S₁ (X.toFam.side z.2 hz).S₁ Θ ((𝔛.fam b).pr (q b) y) w →
              evLin hJ X.toFam.Wt 2 le_rfl 0 (B z v) y' (shiftJ X.toFam.Srf.j (X.toFam.side z.2 hz).κ y' w') = c • ζ ((𝔛.fam b).pr (q b) y) w)) ∧
          ∀ y' ∈ (X.toFam.side z.2 hz).mid, (∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r₀ → Θ ((𝔛.fam b).pr (q b) y) ≠ X.toFam.pr z.2 y') → evLin hJ X.toFam.Wt 2 le_rfl 0 (B z v) y' = 0 := by
  obtain ⟨R₁, hR₁, hrep⟩ := eventually_rep_mem (S := S) h𝔇 b
  obtain ⟨rS, hrS, hrS'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  refine ⟨min 1 (min R₁ rS), by positivity, min_le_left _ _, fun R hR hRR r₀ r₁ r₂ hr₀ hr₀₁ hr₁₂ hr₂ F _ _ _ J₀ hJ => ?_⟩
  have hR1 : R ≤ 1 := hRR.trans (min_le_left _ _)
  have hRR₁ : R ≤ R₁ := hRR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRS : ∀ c, R ≤ (S c).r := fun c => (hRR.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hrS' c)
  -- the radii between `r₁` and `r₂`
  obtain ⟨s₂, k1, k1'⟩ := exists_between hr₁₂
  obtain ⟨s₃, k2, k2'⟩ := exists_between k1'
  obtain ⟨s₄, k3, k3'⟩ := exists_between k2'
  have hs₂ : 0 < s₂ := (hr₀.trans_le hr₀₁).trans k1
  obtain ⟨μ, m1, m2, m3, m4, k, m5⟩ := exists_cut (S := S) h𝔇 b hs₂ k2 (k2'.le.trans hr₂)
  let V : Set (𝔛.fam b).Srf.S := 𝔛.e b ⁻¹' 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₂
  have hV : IsOpen V := (isOpen_zone' (S := S) h𝔇 h0 (k1'.trans_le hr₂)).preimage (𝔛.hR b).emb.continuous
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' h0 h𝔇.inv)
  have hVf : ∀ y ∈ closure V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos := fun y hy hyf => by
    have h1 : closure V ⊆ 𝔛.e b ⁻¹' 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) s₂ := closure_minimal (preimage_mono zone'_subset_zone) ((isClosed_zone (S := S) h𝔇 h0).preimage (𝔛.hR b).emb.continuous)
    obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (IsRestr_mem (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (Or.inl (mem_punct_of_free hyf)))
    have h2 := (h1 hy).2 x (outer_of_free hyf hx) (hx ▸ hcent.1 x (mem_univ _))
    have h3 : (rawDiscs S Γf (τ₀, X.center)).h x x.pt = 0 := hcent.2 x (mem_univ _)
    rw [← hx, h3, norm_zero] at h2
    exact absurd h2 (not_le.2 hs₂)
  obtain ⟨N₁, B, n1, n2, n3, n4⟩ := exists_pushForms (S := S) h𝔇 hV hVf hR hR1 hRS m1 (fun w hw => by
    obtain ⟨y, hy⟩ := (m2 hw).1
    exact ⟨y, (congrArg (fun v => v ∈ 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) s₂) hy).mpr (m2 hw), hy⟩) m4 hJ
  obtain ⟨N₂, l1, l2, l3⟩ := _root_.mem_nhds_iff.1 (((exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ h𝔇.inv hR hRS).and ((hrep R hRR₁ s₄ s₃ (hs₂.trans k2) k3 (k3'.le.trans hr₂)).and
    ((eventually_zone (S := S) h𝔇 k3').and ((eventually_zone (S := S) h𝔇 (hr₀₁.trans_lt k1)).and ((eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (sq_pos_of_pos hr₀)).and (eventually_cut_eq m5)))))) : ∀ᶠ z in 𝓝 (τ₀, X.center), _)
  have hop : ∀ {O : Set (Λ × X.Sp 0)}, IsOpen O → IsRelOpenInQuadrant (X.𝓕.TSp Λ X.N X.hB) univ O := fun {O} hO => ⟨isPartialQuadrant_univ _, O, hO, (inter_univ _).symm⟩
  have n5 := ScFibMap.mono (E := X.𝓕.TSp Λ X.N X.hB) (F := (𝔛.fam b).Wt.cform hJ 2 le_rfl) (F' := X.toFam.Wt.cform hJ 2 le_rfl) (hop n1) (hop (n1.inter l2)) inter_subset_left n3
  refine ⟨N₁ ∩ N₂, B, n1.inter l2, ⟨n2, l3⟩, n5, ?_⟩
  rintro z ⟨hz1, hz2⟩ hp hz q hq hnq Θ hΘ v ζ hζ hv
  obtain ⟨⟨hO, Θr, G, hraw, -⟩, p1, p2, p3, p4, p5⟩ := l1 hz2
  obtain ⟨o0, o1, o2⟩ := n4 z hz1 hp hz q hq hnq Θ (fun y _ hy => hΘ y hy) v ζ hζ fun y hy hym ⟨y₁, g1, g2, g3⟩ => hv y hy hym ⟨y₁, g2, zone_subset_zone' k1 |>.trans zone'_subset_zone |> fun h => h (zone'_subset_zone g1) , g3⟩
  have hΘr : ∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → Θ ((𝔛.fam b).pr (q b) y) = Θr (𝔛.e b y) := fun y hy => by
    obtain ⟨y', hy'⟩ := exists_rawTo (S := S) z (𝔛.e b y)
    exact (hΘ y hy y' hy').trans (hy'.eq S hraw).symm
  have hVz : ∀ y ∈ V, 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r₀ := fun y hy => (p3 b _).2 (zone'_subset_zone hy)
  refine ⟨fun y hy hyz => ?_, fun y' hy' hno => o2 y' hy' fun y hyV hyd => hno y hyd (hVz y hyV)⟩
  by_cases hex : ∃ y₂ ∈ V, 𝔛.e b y₂ ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ ∧ (𝔛.fam b).pr (q b) y₂ = (𝔛.fam b).pr (q b) y
  · obtain ⟨y₂, g1, g2, g3⟩ := hex
    obtain ⟨y₀, hy₀, he₀⟩ := ((X.toFam.side z.2 hz).G.cover_mid (X.toFam.side z.2 hz).ha).surj (Θ ((𝔛.fam b).pr (q b) y))
    have he₀' : X.toFam.pr z.2 y₀ = Θ ((𝔛.fam b).pr (q b) y) := he₀
    refine ⟨μ y₀, fun h => ?_, fun _ => ?_, fun y' hy' he hyp w w' hw => ?_⟩
    · have h1 : 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) s₄ := (p2 b _).1 h
      have h2 := p1 hz _ h1 hy y₀ hy₀ fun y₂ h => (hΘ y hy y₂ h).symm.trans he₀'.symm
      exact (m3 y₀ (zone'_subset_zone h2)).self_of_nhds
    · rw [← g3]; exact o0 y₂ g1 g2
    · rw [p5 hz y₀ y' hy₀ hy' (he₀'.trans he.symm)]
      rw [← g3] at he hw ⊢
      exact o1 y₂ g1 g2 y' hy' hyp he w w' hw
  · have hz0 : ∀ y' ∈ (X.toFam.side z.2 hz).mid, X.toFam.pr z.2 y' = Θ ((𝔛.fam b).pr (q b) y) → evLin hJ X.toFam.Wt 2 le_rfl 0 (B z v) y' = 0 := fun y' hy' he => o2 y' hy' fun y₂ g1 g2 g3 => by
      refine hex ⟨y₂, g1, g2, ?_⟩
      have h1 : Θr (𝔛.e b y₂) = Θr (𝔛.e b y) := (hΘr y₂ g2).symm.trans ((g3.trans he).trans (hΘr y hy))
      exact (raw_eq_iff h𝔇 hO hR1 (hq.dom b) (hq.a b) G hr₀ p4 g2 hy (hVz y₂ g1).2 hyz.2).1 h1
    refine ⟨0, fun h => ?_, fun h => absurd rfl h, fun y' hy' he _ w w' _ => by rw [hz0 y' hy' he]; simp⟩
    refine absurd ⟨y, ?_, hy, rfl⟩ hex
    exact zone_subset_zone' (k2.trans k3) ((p2 b _).1 h)

end PieceInput

end SFT.Perturbation
