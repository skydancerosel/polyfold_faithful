import SFT.Building.StraightenSplitCont
import SFT.Perturbation.DecompositionContinuousRaw
import SFT.Perturbation.DecompositionSurface

/-!
# The gluing maps of the pieces are continuous, also near the ends which are not paired

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4 and D1.7.

The surface of the member `p` of a chart is glued from the surfaces of the pieces by a map `Θ`, for `z = (τ, p)` near `(τ₀, centre)` (`SurfaceGluing`). Off the ends of the pieces `Θ` is the map `Θ_z` from the surface of the centre. In the discs at the ends which are joined to free punctures through trivial cylinders
`Θ` is given by the representatives `repAll`, which lie on the trivial cylinders if the necks are glued and the point is near the end.

* `eventually_parEnds`: the coordinates at the ends and the constants depend continuously on `z`.
* `eventually_isPairing`: the ends which do not lie on the pieces are paired.
* **`PieceInput.eventually_surfCont`**: `Θ` depends continuously on `z`, at all points of compact sets which contain no nodal points and no paired ends, and which are not punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-! ## 1. The coordinates and the constants -/

/-- The parameters and the constants are continuous near `(τ₀, centre)`. -/
theorem eventually_continuousAt_raw : ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ c, ContinuousAt (fun z => rawPar S z c) z₀ ∧ ∀ e, ContinuousAt (fun z => rawConst S z c e) z₀ := by
  have hg : ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z₀.2.1 ∈ glueOpen X.hB := by
    have h1 : Tendsto (fun z : Λ × X.Sp 0 => z.2.1) (𝓝 (τ₀, X.center)) (𝓝 X.center.1) := (continuous_fst.comp continuous_snd).tendsto (τ₀, X.center)
    exact h1.eventually ((isOpen_glueOpen X.hB).mem_nhds (center_glueReg (𝓕 := X.𝓕) X.v₀).mem)
  filter_upwards [eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually (S c).smooth, hg] with z₀ a1 a2 c
  have hc : ContinuousAt (splitPar (Λ := Λ) X.𝓕 c) z₀ := continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := z₀.1) (p₀ := z₀.2) a2
  have hv : ContinuousAt (S c).v (splitPar X.𝓕 c z₀) := (contDiffAt_snd.comp _ (a1 c)).continuousAt
  have hb : ContinuousAt (S c).b (splitPar X.𝓕 c z₀) := (contDiffAt_fst.comp _ (a1 c)).continuousAt
  refine ⟨continuousAt_fst.prodMk (ContinuousAt.comp (g := (S c).v) hv hc), fun e => ?_⟩
  exact continuous_gluingConst.continuousAt.comp (ContinuousAt.comp (g := fun y => (S c).b y e) ((continuousAt_pi.1 hb) e) hc)

/-- The coordinate changes are continuous in the parameters. -/
theorem continuousAt_rawMap (hO : ∀ c, IsOpen (OΛ c)) {z₀ : Λ × X.Sp 0} (h : ∀ c, rawPar S z₀ c ∈ OΛ c) (hc : ∀ c, ContinuousAt (fun z => rawPar S z c) z₀) (x : RawEnd X.B) (ζ : ℂ) :
    ContinuousAt (fun q : (Λ × X.Sp 0) × ℂ => rawMap Γf D (rawPar S q.1) x q.2) (z₀, ζ) := by
  have h1 : ∀ c, ContinuousAt (fun q : (Λ × X.Sp 0) × ℂ => (rawPar S q.1 c, q.2)) (z₀, ζ) := fun c => (ContinuousAt.comp (g := fun z => rawPar S z c) (f := Prod.fst) (hc c) continuousAt_fst).prodMk continuousAt_snd
  rcases x with x | y
  · exact ContinuousAt.comp (g := ((D x.1).Γ x.2).G) (((D x.1).Γ x.2).smooth _ (h x.1) ζ).continuousAt (h1 x.1)
  · exact ContinuousAt.comp (g := (Γf y.1.1 y.1.2).G) ((Γf y.1.1 y.1.2).smooth _ (h y.1.1) ζ).continuousAt (h1 y.1.1)

variable [CompactSpace Q]

/-- **The discs `|h_x| < ρ` and the constants depend continuously on `z`**, for all `z₀` near `(τ₀, centre)`. -/
theorem eventually_parEnds (hO : ∀ c, IsOpen (OΛ c)) (hinv : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ A : Set (RawEnd X.B), ParEnds univ A (fun z => (rawDiscs S Γf z).scale ρ) (fun z => ((rawPairs X.B (rawConst S z)).scaleBy ρ).c) z₀ := by
  filter_upwards [eventually_continuousAt_raw S, eventually_rawPar_mem S] with z₀ a1 a2 A
  have key : ∀ (x : RawEnd X.B) (p₀ : (NodedSurface.sigma X.Y).S), p₀ ∈ (X.𝓕.𝔅.chart x.pt).source →
      ContinuousAt (fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => rawMap Γf D (rawPar S w.1) x (X.𝓕.𝔅.chart x.pt w.2)) (z₀, p₀) := fun x p₀ hp => by
    have h1 : ContinuousAt (fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => (w.1, X.𝓕.𝔅.chart x.pt w.2)) (z₀, p₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := X.𝓕.𝔅.chart x.pt) (f := Prod.snd) ((X.𝓕.𝔅.chart x.pt).continuousAt hp) continuousAt_snd)
    exact ContinuousAt.comp (g := fun q : (Λ × X.Sp 0) × ℂ => rawMap Γf D (rawPar S q.1) x q.2) (f := fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => (w.1, X.𝓕.𝔅.chart x.pt w.2)) (continuousAt_rawMap S hO a2 (fun c => (a1 c).1) x _) h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x - p₀ - ⟨⟨h1, h2⟩, h3⟩
    have h4 : ContinuousAt (fun w : (Λ × X.Sp 0) × (NodedSurface.sigma X.Y).S => X.𝓕.𝔅.chart x.pt w.2) (z₀, p₀) := ContinuousAt.comp (g := X.𝓕.𝔅.chart x.pt) (f := Prod.snd) ((X.𝓕.𝔅.chart x.pt).continuousAt h1) continuousAt_snd
    filter_upwards [(continuous_snd.tendsto (z₀, p₀)).eventually ((X.𝓕.𝔅.chart x.pt).open_source.mem_nhds h1), h4.norm.eventually_lt_const h2, (key x p₀ h1).norm.eventually_lt_const h3] with w b1 b2 b3
    exact ⟨⟨b1, b2⟩, b3⟩
  · rintro x - p₀ - ⟨⟨h1, -⟩, -⟩
    exact (key x p₀ h1).div_const _
  · rintro x - p₀ - hp κ hκ
    have hx := X.𝓕.𝔅.isHolChart (RawEnd.pt_mem x)
    by_cases h : p₀ ∈ (X.𝓕.𝔅.chart x.pt).symm '' closedBall 0 1
    · obtain ⟨ζ, hζ, rfl⟩ := h
      have hs := (X.𝓕.𝔅.chart x.pt).map_target (hx.2 hζ)
      have e1 := (X.𝓕.𝔅.chart x.pt).right_inv (hx.2 hζ)
      have hm : IsDiscMap (rawMap Γf D (rawPar S z₀) x) := isDiscMap_raw Γf Γf' a2 hinv x
      have h3 : κ * ρ < ‖rawMap Γf D (rawPar S z₀) x (X.𝓕.𝔅.chart x.pt ((X.𝓕.𝔅.chart x.pt).symm ζ))‖ := by
        have h4 : κ * ρ < ρ := by nlinarith
        rw [e1]
        rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h5 | h5
        · exact h4.trans_le (not_lt.1 fun h6 => hp ⟨⟨hs, by rw [e1]; exact h5⟩, by
            change ‖rawMap Γf D (rawPar S z₀) x (X.𝓕.𝔅.chart x.pt ((X.𝓕.𝔅.chart x.pt).symm ζ))‖ < ρ
            rw [e1]; exact h6⟩)
        · rw [hm.bd ζ h5]; exact h4.trans_le hρ1
      filter_upwards [(key x _ hs).norm.eventually_const_lt h3] with w hw _
      change κ < ‖_ / (ρ : ℂ)‖
      rw [norm_div_real hρ, lt_div_iff₀ hρ]; exact hw
    · have hcl : IsClosed ((X.𝓕.𝔅.chart x.pt).symm '' closedBall 0 1) := ((isCompact_closedBall _ _).image_of_continuousOn ((X.𝓕.𝔅.chart x.pt).continuousOn_symm.mono hx.2)).isClosed
      filter_upwards [(continuous_snd.tendsto (z₀, p₀)).eventually (hcl.isOpen_compl.mem_nhds h)] with w hw hw'
      exact absurd ⟨_, mem_closedBall_zero_iff.2 hw'.1.2.le, (X.𝓕.𝔅.chart x.pt).left_inv hw'.1.1⟩ hw
  · rintro (x | x) -
    · exact ((a1 x.1).2 (nodeOf x.2)).div_const _
    · exact continuousAt_const

variable {K : Type} {𝔛 : PieceInput X K}

/-- **The ends which do not lie on the pieces are paired**, with small constants. -/
theorem eventually_isPairing {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).IsPairing (1 / 2) := by
  filter_upwards [eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (show 0 < (1 / 2 * ρ) ^ 2 by positivity)] with z hz
  have h := isPairing_raw (B := X.B) hz
  have hσ : ∀ x ∈ (rawPairs X.B (rawConst S z)).A, x ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI → (rawPairs X.B (rawConst S z)).σ x ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
    rintro _ - ⟨b, x', rfl⟩
    obtain ⟨c, x, -, h2, h3, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'.2
    have h2 : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨c, x⟩ := h2
    exact ⟨b, ⟨x'.1, partner x'.2⟩, h3.trans (by rw [h2]; rfl)⟩
  refine ⟨fun x hx => ⟨h.mem x hx.1, fun h1 => hx.2 ?_⟩, fun x hx => h.invol x hx.1, fun x hx => h.ne x hx.1, fun x hx => congrArg (· / (ρ : ℂ) ^ 2) (h.c_σ x hx.1), fun x hx => ?_⟩
  · have := hσ _ (h.mem x hx.1) h1
    rwa [h.invol x hx.1] at this
  · change ‖_ / (ρ : ℂ) ^ 2‖ < _
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_iff₀ (pow_pos hρ 2), ← mul_pow]
    exact h.c_lt x hx.1

/-! ## 2. The points of the pieces -/

/-- A point of a piece which is neither nodal nor a puncture is mapped to such a point. -/
theorem PieceInput.off_special (𝔛 : PieceInput X K) {b : K} {y : (NodedSurface.sigma (𝔛.Y' b)).S} (h1 : y ∉ (𝔛.C b).punct) (h2 : y ∉ (NodedSurface.sigma (𝔛.Y' b)).nodalPts) : 𝔛.e b y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
  rintro (h | h)
  · exact h1 (((𝔛.hR b).punct y).1 h)
  · rcases ((𝔛.hR b).special y).1 (Or.inr h) with ((h3 | h3) | h3) | h3
    · exact h1 (mem_punct_of_free (Or.inl h3))
    · exact Set.disjoint_left.1 X.hB.free_nodal (Or.inl (Or.inr (((𝔛.hR b).mark y).2 h3))) h
    · exact h1 (mem_punct_of_free (Or.inr h3))
    · exact h2 h3

/-- A point of the disc at an end belongs to the disc of the chart `φ`. -/
theorem IsRawCharts.mem_disc {ρ : ℝ} (hρ : 0 < ρ) {z : Λ × X.Sp 0} {q : ∀ b, (𝔛.fam b).Sp 0} {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ} (hφ : IsRawCharts Γf S ρ z q φ)
    {b : K} {y : (NodedSurface.sigma (𝔛.Y' b)).S} (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) {x : RawEnd X.B} (hx : 𝔛.e b y = x.pt) {q' : (NodedSurface.sigma (𝔛.Y' b)).S} (h : 𝔛.e b q' ∈ ((rawDiscs S Γf z).scale ρ).D x) :
    (⟨b, (𝔛.fam b).pr (q b) q'⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ (endDiscs φ).D ⟨b, (𝔛.fam b).pr (q b) y⟩ := by
  obtain ⟨-, h1, h2⟩ := hφ b y hy x hx
  obtain ⟨h3, h4⟩ := h
  obtain ⟨ζ, h5, h6⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h3
  have h9 : ‖(discsAt X.𝓕.𝔅 RawEnd.pt (rawMap Γf D (rawPar S z))).h x (𝔛.e b q')‖ < ρ := h4
  rw [← h6, discsAt_h RawEnd.pt_mem h5.le] at h9
  have h7 : 𝔛.e b (((𝔛.𝓕' b).𝔅.free y hy).symm ζ) = (X.𝓕.𝔅.chart x.pt).symm ζ := by
    have h8 := 𝔛.hD b y (Or.inl (mem_punct_of_free hy)) ζ (mem_closedBall_zero_iff.2 h5.le)
    rw [chart_free hy, hx] at h8; exact h8
  obtain rfl : ((𝔛.𝓕' b).𝔅.free y hy).symm ζ = q' := (𝔛.hR b).emb.injective (h7.trans h6)
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · change _ ∈ (φ ⟨b, (𝔛.fam b).pr (q b) y⟩).source
    rw [h1]; exact ⟨ζ, h9, rfl⟩
  · change ‖φ ⟨b, (𝔛.fam b).pr (q b) y⟩ _‖ < 1
    rw [h2 ζ h9, norm_div_real hρ, div_lt_one hρ]; exact h9

/-- The free punctures of the pieces which are paired ends. -/
def PieceCyls.pairedAt (𝒞 : PieceCyls 𝔛 Γf S) (b : K) : Set (NodedSurface.sigma (𝔛.Y' b)).S := {y | ∃ x ∈ 𝒞.paired, 𝔛.e b y = x.pt}

/-- **Off the discs at the ends which are not paired `Θ` is `Θ_z`**: compact sets without nodal points and punctures lie in the interior of the part which is used. -/
theorem PieceInput.exists_raw_region {ρ : ℝ} (hρ : 0 < ρ) (hO : ∀ c, IsOpen (OΛ c)) (𝒞 : PieceCyls 𝔛 Γf S) (b : K) {K₁ : Set (NodedSurface.sigma (𝔛.Y' b)).S} (hK₁ : (𝔛.fam b).OffPairs (𝒞.pairedAt S b) K₁) :
    ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y₀ ∈ K₁, (∃ x ∉ 𝒞.paired, ∃ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, 𝔛.e b y = x.pt ∧ 𝔛.e b y₀ ∈ ((rawDiscs S Γf z₀).scale ρ).D x) ∨
      ∀ᶠ w : (Λ × X.Sp 0) × (NodedSurface.sigma (𝔛.Y' b)).S in 𝓝 (z₀, y₀), 𝔛.e b w.2 ∈ (rawPairs X.B (rawConst S w.1)).dom (rawDiscs S Γf w.1) (1 / 2 * ρ) univ := by
  have hfE : Finite (RawEnd X.B) := by
    have : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
    infer_instance
  have hloc : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have hec : Continuous (𝔛.e b) := (𝔛.hR b).emb.emb.continuous
  have h0 := (eventually_rawPar_mem S).self_of_nhds
  -- a small radius
  obtain ⟨κ, hκ, hκ1, hκ'⟩ : ∃ κ > 0, κ ≤ 1 ∧ ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ x : RawEnd X.B, ∀ ζ : ℂ, ‖ζ‖ < κ → ‖rawMap Γf D (rawPar S z) x ζ‖ < ρ := by
    have h1 : ∀ x : RawEnd X.B, ∀ᶠ q : (Λ × X.Sp 0) × ℂ in 𝓝 ((τ₀, X.center), 0), ‖rawMap Γf D (rawPar S q.1) x q.2‖ < ρ := fun x => by
      refine (continuousAt_rawMap S hO h0 (fun c => ((eventually_continuousAt_raw S).self_of_nhds c).1) x 0).norm.eventually_lt_const ?_
      have : rawMap Γf D (rawPar S (τ₀, X.center)) x 0 = 0 := by
        rcases x with x | y
        exacts [((D x.1).Γ x.2).zero _ (h0 _), (Γf y.1.1 y.1.2).zero _ (h0 _)]
      simp only [this, norm_zero]; exact hρ
    obtain ⟨U, hU, V, hV, h2⟩ := mem_nhds_prod_iff.1 (eventually_all.2 h1)
    obtain ⟨κ, hκ, h3⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨min κ 1, lt_min hκ one_pos, min_le_right _ _, Filter.mem_of_superset hU fun z hz x ζ hζ => ?_⟩
    exact h2 (mk_mem_prod hz (h3 (mem_ball_zero_iff.2 (hζ.trans_le (min_le_left _ _))))) x
  -- the rest of the compact set
  let O : Set (NodedSurface.sigma X.Y).S := ⋃ x ∈ {x : RawEnd X.B | x ∉ 𝒞.paired ∧ ∃ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, 𝔛.e b y = x.pt}, (X.𝓕.𝔅.chart x.pt).symm '' ball 0 κ
  have hball : ∀ x : RawEnd X.B, ball (0 : ℂ) κ ⊆ (X.𝓕.𝔅.chart x.pt).target := fun x => (ball_subset_closedBall.trans (closedBall_subset_closedBall hκ1)).trans (X.𝓕.𝔅.isHolChart (RawEnd.pt_mem x)).2
  have hOo : IsOpen O := isOpen_biUnion fun x _ => (X.𝓕.𝔅.chart x.pt).symm.isOpen_image_of_subset_source isOpen_ball (hball x)
  have hZc : IsCompact (𝔛.e b '' K₁ \ O) := (hK₁.1.image hec).diff hOo
  have hZn : 𝔛.e b '' K₁ \ O ⊆ (NodedSurface.sigma X.Y).nodalPtsᶜ := by
    rintro _ ⟨⟨y, hy, rfl⟩, h1⟩ h2
    obtain ⟨h3, h4⟩ := hK₁.2 y hy
    have h5 : y ∈ (𝔛.C b).punct := by_contra fun h => 𝔛.off_special h h3 (Or.inr h2)
    obtain ⟨h6, h7⟩ := h4 h5
    obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (p := 𝔛.e b y) (Or.inr h2)
    refine h1 (mem_iUnion₂.2 ⟨x, ⟨fun h => h7 ⟨x, h, hx.symm⟩, y, h6, hx.symm⟩, 0, mem_ball_self hκ, ?_⟩)
    rw [← hx]
    have h8 := (X.𝓕.𝔅.isHolChart (RawEnd.pt_mem x)).1
    rw [← h8.2.1]; exact (X.𝓕.𝔅.chart x.pt).left_inv h8.1
  obtain ⟨C, hC, hC1, hC2⟩ := exists_compact_between hZc (NodedSurface.sigma X.Y).finite_nodalPts.isClosed.isOpen_compl hZn
  filter_upwards [(eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ hC (fun q hq => hC2 hq) (R := 1 / 2 * ρ) (by positivity)).eventually_nhds, hκ'] with z₀ a1 a2 y₀ hy₀
  by_cases h : 𝔛.e b y₀ ∈ O
  · obtain ⟨x, ⟨h1, y, h2, h3⟩, ζ, hζ, h4⟩ := mem_iUnion₂.1 h
    have hζ' := mem_ball_zero_iff.1 hζ
    refine Or.inl ⟨x, h1, y, h2, h3, (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ'.trans_le hκ1, h4⟩, ?_⟩
    change ‖(discsAt X.𝓕.𝔅 RawEnd.pt (rawMap Γf D (rawPar S z₀))).h x (𝔛.e b y₀)‖ < ρ
    rw [← h4, discsAt_h RawEnd.pt_mem (hζ'.le.trans hκ1)]
    exact a2 x ζ hζ'
  · right
    filter_upwards [(continuous_fst.tendsto (z₀, y₀)).eventually a1, ((hec.comp continuous_snd).tendsto (z₀, y₀)).eventually (isOpen_interior.mem_nhds (hC1 ⟨mem_image_of_mem _ hy₀, h⟩))] with w b1 b2
    exact b1 _ (interior_subset b2)

/-! ## 3. The maps `Θ` -/

/-- Two points which are identified by a pair of ends on the cylinders have the same image under `Θ_z`. -/
theorem SurfaceGluing.eq_of_rel {ρ m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {q : ∀ b, (𝔛.fam b).Sp 0} {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ} (SG : SurfaceGluing Γf S ρ m z hp q φ)
    {p p' : (NodedSurface.sigma X.Y).S} (hp' : p' ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ) (hpd : p ∈ (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).dom ((rawDiscs S Γf z).scale ρ) (1 / 2) univ)
    (h : p = p' ∨ ∃ e ∈ (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).A, (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).Rel ((rawDiscs S Γf z).scale ρ) (1 / 2) e p p') :
    p ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ ∧ SG.Θr p = SG.Θr p' := by
  rcases h with rfl | ⟨e, he, h⟩
  · exact ⟨hp', rfl⟩
  have G := SG.rawGluing.scale (by norm_num) (by norm_num) hρ hρ1
  have hdom := EndPairs.dom_scale (𝔓 := rawPairs X.B (rawConst S z)) (𝔇 := rawDiscs S Γf z) (r := 1 / 2) (U := univ) (by norm_num) (by norm_num) hρ SG.rawGluing.pairs.c_lt
  have h1 : p ∈ ((rawPairs X.B (rawConst S z)).scaleBy ρ).dom ((rawDiscs S Γf z).scale ρ) (1 / 2) univ := ⟨trivial, fun e' he' hc hpe => by
    obtain rfl := G.discs.disj _ he' _ he.1 _ hpe h.2.1.1
    exact hpd.2 e' he hc hpe⟩
  exact ⟨hdom ▸ h1, (G.eq_iff _ h1 _ (hdom.symm ▸ hp')).2 (Or.inr ⟨e, he.1, h⟩)⟩

/-- **The maps `Θ` depend continuously on `z`**: let `K_b` be compact sets which contain no nodal points, and no punctures except free punctures which are not paired ends. For all `z₀` near `(τ₀, centre)` and all families `T_z` which are given by gluings `Θ` of the surfaces of the pieces for `z` near `z₀`,
`T` is continuous at `(z₀, y)`, `y ∈ K_b`, if `y` is not a puncture. -/
theorem PieceInput.eventually_surfCont [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (𝒞 : PieceCyls 𝔛 Γf S) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ𝒞 : ρ ≤ 𝒞.ρ₀) (hr : ∀ c, 1 / 2 * ρ ≤ (S c).r) {K₁ : ∀ b, Set (NodedSurface.sigma (𝔛.Y' b)).S} (hK₁ : ∀ b, (𝔛.fam b).OffPairs (𝒞.pairedAt S b) (K₁ b)) :
    ∀ᶠ z₀ : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z₀.2 ∈ X.O → ∀ T : ∀ (z : Λ × X.Sp 0) (b), (NodedSurface.sigma (𝔛.Y' b)).S → (surf X z.2).S,
      (∀ᶠ z in 𝓝 z₀, ∀ hp : z.2 ∈ X.O, ∃ (m : ℝ) (q : ∀ b, (𝔛.fam b).Sp 0) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ) (SG : SurfaceGluing Γf S ρ m z hp q φ),
        IsRawCharts Γf S ρ z q φ ∧ SG.IsThrough S 𝒞 ∧ ∀ b y, T z b y = SG.Θ ⟨b, (𝔛.fam b).pr (q b) y⟩) →
      ∀ b, ∀ y ∈ K₁ b, y ∉ (𝔛.C b).punct → SurfCont X Prod.snd (fun z => T z b) z₀ y := by
  have hB := X.hB
  have hfE : Finite (RawEnd X.B) := by
    have : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
    infer_instance
  have hyps : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), (∀ c, rawPar S z c ∈ OΛ c) ∧ ((rawDiscs S Γf z).scale ρ).IsDiscs univ univ ∧ ((rawDiscs S Γf z).scale ρ).IsCentre univ RawEnd.pt ∧ (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).IsPairing (1 / 2) ∧
      CylHypFree univ ((rawDiscs S Γf z).scale ρ) (((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) (range Sum.inr) (𝒞.cyl S z ρ) 𝒞.up 𝒞.ℓ 𝒞.l := by
    filter_upwards [eventually_rawPar_mem S, eventually_isPairing S (𝔛 := 𝔛) hρ, 𝒞.hyp] with z h1 h2 h3
    exact ⟨h1, (isDiscs_discsAt RawEnd.pt_mem (RawEnd.pt_injective hB) (isDiscMap_raw Γf Γf' h1 h𝔇.inv)).scale hρ hρ1, (isCentre_discsAt RawEnd.pt_mem (isDiscMap_raw Γf Γf' h1 h𝔇.inv)).scale hρ, h2, h3 _ ρ hρ hρ𝒞⟩
  filter_upwards [hyps.eventually_nhds, eventually_parEnds S h𝔇.isOpen h𝔇.inv hρ hρ1, eventually_rawLift S Γf h𝔇.isOpen hr, eventually_all.2 fun b => PieceInput.exists_raw_region S hρ h𝔇.isOpen 𝒞 b (hK₁ b), 𝒞.cont₁, 𝒞.cont₂] with z₀ a1 a2 a3 a4 a5 a6 hz₀ T hT b y₀ hy₀ hyp
  have hyn := ((hK₁ b).2 y₀ hy₀).1
  have hoff := 𝔛.off_special hyp hyn
  have hec : Continuous (𝔛.e b) := (𝔛.hR b).emb.emb.continuous
  rcases a4 b y₀ hy₀ with ⟨x, hx, y, hy, hyx, hd⟩ | h
  · -- a disc at an end which is not paired
    obtain ⟨b1, b2, b3, b4, b5⟩ := a1.self_of_nhds
    have hxi : x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
      rintro ⟨b', x', rfl⟩
      rw [RawEnd.pt_map] at hyx
      have hj := 𝔛.inj
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (@hj ⟨b', _⟩ ⟨b, y⟩ hyx.symm)
      exact Set.disjoint_left.1 (𝔛.hC b').free_nodal (hy.elim (fun h => Or.inl (Or.inl h)) Or.inr) (eq_of_heq h2 ▸ mem_nodalPts_sigma.2 x'.2.2)
    have hAF : ∀ x : RawEnd X.B, x ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI → x ∈ (range Sum.inl \ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI : Set (RawEnd X.B)) ∪ range Sum.inr := fun x hx => by
      rcases x with x | x
      exacts [Or.inl ⟨⟨x, rfl⟩, hx⟩, Or.inr ⟨x, rfl⟩]
    have hNC : ∀ i ∈ 𝒞.l, ∀ p ∈ 𝒞.C i, ∀ b', p ∉ range (𝔛.e b') := fun i hi p hp => by
      have h1 : p ∈ ⋃ i ∈ 𝒞.l, 𝒞.C i := mem_iUnion₂.2 ⟨i, hi, hp⟩
      rw [𝒞.cover] at h1; exact h1
    have hh0 : ((rawDiscs S Γf z₀).scale ρ).h x (𝔛.e b y₀) ≠ 0 := fun h => by
      have h1 : 𝔛.e b y₀ = x.pt := b2.inj x trivial hd (b3.mem x trivial) (h.trans (b3.zero x trivial).symm)
      exact hyp ((𝔛.hR b).emb.injective (h1.trans hyx.symm) ▸ mem_punct_of_free hy)
    obtain ⟨m, m1, m2, m3, m4⟩ := CylHypFree.exists_cont_rep (w₀ := z₀) (𝔇 := fun z => (rawDiscs S Γf z).scale ρ) (A := range Sum.inl \ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI) (F := range Sum.inr) (σ := (rawPairs X.B (rawConst S z₀)).σ) (c := fun z => ((rawPairs X.B (rawConst S z)).scaleBy ρ).c)
      (r := 1 / 2) (by norm_num) (by norm_num) (C := 𝒞.C) (e₁ := 𝒞.e₁) (e₂ := 𝒞.e₂) (g₁ := 𝒞.g₁) (g₂ := 𝒞.g₂) (s := fun i => 𝒞.s i / ρ) (up := 𝒞.up) (ℓ := 𝒞.ℓ) (K := 𝒞.l) (by
        rw [Set.disjoint_left]; rintro _ ⟨⟨a, rfl⟩, -⟩ ⟨a', h⟩; exact Sum.inr_ne_inl h)
      (a1.mono fun z h => ⟨h.2.1.mono (subset_univ _), h.2.2.2.1, h.2.2.2.2⟩) (fun i hi => (𝒞.clopen i hi).1) (a2 _) (fun i hi t => a5 i hi t) (fun i hi t => a6 i hi t) (hAF x hxi)
      (fun i hi => ⟨fun h => hNC i hi _ ((b5.cyl i hi).sub₁ (h ▸ b3.mem x trivial)) b ⟨y, hyx⟩, fun h => hNC i hi _ ((b5.cyl i hi).sub₂ (h ▸ b3.mem x trivial)) b ⟨y, hyx⟩⟩)
      (fun h => hx ((iff_of_eq (congrArg (x ∈ ·) (EndPairs.paired_congr (𝒵 := 𝒞.cyl S z₀ ρ) (𝒵' := 𝒞.cyl S (τ₀, X.center) 1) (𝔓 := ((rawPairs X.B (rawConst S z₀)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) (𝔓' := (rawPairs X.B fun _ _ => 0).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) rfl rfl rfl rfl _ _))).1 h)) hd hh0
    have hι : ContinuousAt (fun w : (Λ × X.Sp 0) × (NodedSurface.sigma (𝔛.Y' b)).S => (w.1, 𝔛.e b w.2)) (z₀, y₀) := continuousAt_fst.prodMk (hec.continuousAt.comp continuousAt_snd)
    -- the value of `T`
    have key : ∀ᶠ w : (Λ × X.Sp 0) × (NodedSurface.sigma (𝔛.Y' b)).S in 𝓝 (z₀, y₀), w.1.2 ∈ X.O → m (w.1, 𝔛.e b w.2) ∈ (rawPairs X.B (rawConst S w.1)).dom (rawDiscs S Γf w.1) (1 / 2 * ρ) univ ∧
        ∀ s, RawTo S w.1 (m (w.1, 𝔛.e b w.2)) s → T w.1 b w.2 = X.pr w.1.2 s := by
      filter_upwards [hι.eventually m4, hι.eventually ((a2 univ).mem x trivial _ trivial hd), (continuous_fst.tendsto (z₀, y₀)).eventually hT] with w c1 c2 c3 hw
      obtain ⟨m', q, φ, SG, hφ, ⟨d1, d2⟩, d3⟩ := c3 hw
      have hw1 := IsRawCharts.mem_disc S hρ hφ hy hyx c2
      have hwA : (⟨b, (𝔛.fam b).pr (q b) y⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∉ SG.𝔓.A := fun h => hx ((d1 b y hy x hyx).1 h)
      obtain ⟨p', e1, e2, e3⟩ := d2 b y hy x hyx w.2 c2 ⟨trivial, fun u hu _ h => absurd (SG.discs.disj _ (SG.ends hu) _ ⟨b, y, hy, rfl⟩ _ h hw1 ▸ hu) hwA⟩
      obtain ⟨f1, f2⟩ := SG.eq_of_rel S hρ hρ1 e1 c1.1 (c1.2 p' e2)
      exact ⟨f1, fun s hs => (d3 b w.2).trans (e3.trans (f2.symm.trans (SG.raw _ _ hs)))⟩
    have hdom := (key.self_of_nhds hz₀).1
    have hmn : m (z₀, 𝔛.e b y₀) ∉ (NodedSurface.sigma X.Y).nodalPts := fun h => by
      rcases m3 with h1 | h1
      · exact hoff (Or.inr (h1 ▸ h))
      · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 h1
        obtain ⟨x', hx'⟩ := RawEnd.exists_pt (B := X.B) (Or.inr h)
        have h3 : x' ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI := by
          rintro ⟨b', x₁, rfl⟩
          rw [RawEnd.pt_map] at hx'
          exact hNC i hi _ h2 b' ⟨_, hx'⟩
        exact m2 x' (hAF x' h3) (hx' ▸ b3.mem x' trivial) (hx' ▸ b3.zero x' trivial)
    exact surfCont_of_rawLift (S := S) (z := id) (T := fun z => T z b) (m := fun w => m (w.1, 𝔛.e b w.2)) continuousAt_id hz₀ (ContinuousAt.comp (g := m) m1 hι) (key.mono fun w h hw => (h hw).2) (a3 _ hdom hmn)
  · -- off the discs
    refine surfCont_of_rawLift (S := S) (z := id) (T := fun z => T z b) (m := fun w => 𝔛.e b w.2) continuousAt_id hz₀ (hec.continuousAt.comp continuousAt_snd) ?_ (a3 _ h.self_of_nhds fun h => hoff (Or.inr h))
    filter_upwards [h, (continuous_fst.tendsto (z₀, y₀)).eventually hT] with w c1 c2 hw s hs
    obtain ⟨m', q, φ, SG, hφ, -, d3⟩ := c2 hw
    exact (d3 b w.2).trans ((SG.eq b w.2 c1).2.trans (SG.raw _ _ hs))

end SFT.Perturbation
