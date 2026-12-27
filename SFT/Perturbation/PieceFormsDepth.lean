import SFT.Perturbation.PieceFormsCore
import SFT.Perturbation.DecompositionMain

/-!
# The depth in a member of a piece, and the zones

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3, 12.3 and 13; blueprint for the consistent perturbations, D1.7 (κ4).

The surface of `Ψ(p)` is glued from the surfaces of the members `q_b` of the pieces. The coordinate at a free puncture of `q_b` is `φ = h_x/ρ` on `{|h_x| < ρ}`.

* `PieceInput.exists_zoneRep_of_depth`: a point `t` of `q_b` of depth `≤ M` is `[y]` for a point `y` of the piece with `|h_x| ≥ ρ e^{-2πM}`, in the part which is used for the surface of `p`.
* `PieceInput.depth_of_zone`: conversely `[y]` has depth `≤ M` for such points `y`.
* `Decomposition.u_eq`: `u_β = u_α ∘ Θ` at the points of the core.
* **`PieceInput.exists_pieceMaps_par`**: the pieces with their gluings (`exists_pieceMaps`), with the parameters of the members `Q_{L, b}(τ, p)`.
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

/-! ## 1. The maps on the core -/

/-- **`u_β = u_α ∘ Θ` on the core**, off the punctures: the map is straightened only beyond the depth `L`. -/
theorem _root_.SFT.Decomposition.u_eq [HasProperEmbedding E Q] {K : Type} {L : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L d β α) {b : K} {y : (β b).dom.S} (hy : y ∈ D.core b) (hyp : y ∉ (β b).data.punct) :
    (β b).data.u y = α.data.u (D.Θ ⟨b, y⟩) := by
  by_cases h : ∃ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e
  · obtain ⟨⟨b', e⟩, he, h1⟩ := h
    have h2 := hy _ he h1
    obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := h1
    obtain ⟨rfl, hw⟩ := Sigma.mk.inj hw
    obtain rfl := eq_of_heq hw
    have h3 : (endDiscs D.φ).h ⟨b', e⟩ ⟨b', w⟩ = D.φ ⟨b', e⟩ w := dif_pos rfl
    rw [h3] at h2
    have h0 : D.φ ⟨b', e⟩ w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)
    obtain ⟨⟨s, t⟩, hp⟩ := exists_expPolar h0
    have h4 : ‖D.φ ⟨b', e⟩ w‖ = Real.exp (-2 * Real.pi * s) := by rw [← hp, GWMemoir.norm_expPolar]
    rw [h4] at h2 hw2
    have h5 : s ≤ L := by nlinarith [Real.exp_le_exp.1 h2, Real.pi_pos]
    have h6 : 0 < s := by nlinarith [Real.exp_lt_one_iff.1 hw2, Real.pi_pos]
    have h7 : (β b').dom.polar (D.φ ⟨b', e⟩) (s, t) = w := (congrArg (D.φ ⟨b', e⟩).symm hp).trans ((D.φ ⟨b', e⟩).left_inv hw1)
    have h8 := D.map_end _ he s t h6
    rw [stdRho_of_le _ _ _ _ (by change s ≤ L + 1; linarith)] at h8
    have h9 := congrArg Prod.snd h8
    simp only [h7] at h9
    exact h9
  · push Not at h
    exact (D.map b y hyp h).1

/-! ## 2. The depth and the zones -/

section Depth

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  {ρ L M : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S} {q : ∀ b, (𝔛.fam b).Sp 0}
  {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ}

/-- **The points of depth `≤ M`** of the member `q_b` have representatives `y` with `|h_x| ≥ ρ e^{-2πM}` at the ends `x` of the piece, in the part which is used for the surface of `p`. -/
theorem PieceInput.exists_zoneRep_of_depth [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 ≤ L) (hq : 𝔛.IsPar S z q) (hφ : IsRawCharts Γf S ρ z q φ) (hM : 0 ≤ M) (hML : M ≤ L) (b : K)
    {t : ((𝔛.fam b).surf (q b)).S} (ht : ∀ e ∈ rawFree q, (⟨b, t⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ (endDiscs φ).D e → Real.exp (-2 * Real.pi * M) ≤ ‖(endDiscs φ).h e ⟨b, t⟩‖) :
    ∃ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ ∧ 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * M)) ∧ (𝔛.fam b).pr (q b) y = t := by
  obtain ⟨y, h1, -, h3⟩ := 𝔛.exists_rep b V hρ hρ1 hL hq t
  have key : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm ζ = y → ρ * Real.exp (-2 * Real.pi * M) ≤ ‖rawMap Γf D (rawPar S z) x ζ‖ := fun y₀ hy₀ x hx ζ _ hζ => by
    rcases le_or_gt ρ ‖rawMap Γf D (rawPar S z) x ζ‖ with h | h
    · refine le_trans (mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 ?_)) h
      nlinarith [Real.pi_pos]
    obtain ⟨-, a1, a2⟩ := hφ b y₀ hy₀ x hx
    rw [chart_free hy₀] at hζ
    have a3 := a2 ζ h
    rw [hζ, h3] at a3
    have a4 : ‖φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩ t‖ = ‖rawMap Γf D (rawPar S z) x ζ‖ / ρ := by rw [a3, norm_div_real hρ]
    have a5 : t ∈ (φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩).source := by rw [a1]; exact ⟨ζ, h, by rw [hζ, h3]⟩
    have a6 := ht ⟨b, (𝔛.fam b).pr (q b) y₀⟩ ⟨b, y₀, hy₀, rfl⟩ ⟨t, ⟨a5, by rw [a4, div_lt_one hρ]; exact h⟩, rfl⟩
    have a7 : (endDiscs φ).h ⟨b, (𝔛.fam b).pr (q b) y₀⟩ ⟨b, t⟩ = φ ⟨b, (𝔛.fam b).pr (q b) y₀⟩ t := dif_pos rfl
    rw [a7, a4, le_div_iff₀ hρ, mul_comm] at a6
    exact a6
  have hdom : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ := PieceInput.mem_rawDom_piece b h𝔇 V hρ hL hq h1 fun y₀ hy₀ x hx ζ hζ h =>
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) hρ.le).trans (key y₀ hy₀ x hx ζ hζ h)
  refine ⟨y, hdom, ⟨⟨y, rfl⟩, fun x hx hxy => ?_⟩, h3⟩
  obtain ⟨ζ, hζ, h4⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hxy
  have hval : (rawDiscs S Γf z).h x (𝔛.e b y) = rawMap Γf D (rawPar S z) x ζ := h4 ▸ discsAt_h (g := rawMap Γf D (rawPar S z)) RawEnd.pt_mem hζ.le
  obtain ⟨y₀, hy₀⟩ : x.pt ∈ range (𝔛.e b) := by
    have hc := ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((X.𝓕.𝔅.chart x.pt).continuousOn_symm.mono (X.𝓕.𝔅.isHolChart x.pt_mem).2))
    exact hc.subset_isClopen (𝔛.hR b).emb.isClopen_range ⟨𝔛.e b y, ⟨ζ, mem_closedBall_zero_iff.2 hζ.le, h4⟩, y, rfl⟩ (X.𝓕.𝔅.mem_disc x.pt_mem)
  have g1 := exists_free_of_pt 𝔛.hC 𝔛.hR 𝔛.hI X.hB hx hy₀
  rw [hval]
  exact key y₀ g1 x hy₀ ζ hζ.le ((𝔛.hR b).emb.injective ((𝔛.e_symm b (Or.inl (mem_punct_of_free g1)) hy₀ hζ.le).trans h4))

/-- **The points `[y]` with `|h_x(y)| ≥ ρ e^{-2πM}`** at the ends `x` of the piece have depth `≤ M` in the member `q_b`. -/
theorem PieceInput.depth_of_zone [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hq : 𝔛.IsPar S z q) (hφ : IsRawCharts Γf S ρ z q φ) {b : K} {y : (𝔛.fam b).Srf.S}
    (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ) (hyz : 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * M))) :
    ∀ e ∈ rawFree q, (⟨b, (𝔛.fam b).pr (q b) y⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ (endDiscs φ).D e → Real.exp (-2 * Real.pi * M) ≤ ‖(endDiscs φ).h e ⟨b, (𝔛.fam b).pr (q b) y⟩‖ := by
  rintro _ ⟨b', y₀, hy₀, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hw⟩
  obtain ⟨rfl, hw⟩ := Sigma.mk.inj hw
  obtain rfl := eq_of_heq hw
  obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (IsRestr_mem (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (Or.inl (mem_punct_of_free hy₀)))
  obtain ⟨-, a1, a2⟩ := hφ b' y₀ hy₀ x hx.symm
  have hw1' : (𝔛.fam b').pr (q b') y ∈ (φ ⟨b', (𝔛.fam b').pr (q b') y₀⟩).source := hw1
  rw [a1] at hw1'
  obtain ⟨ζ, hζ, hζ'⟩ := hw1'
  have a3 := a2 ζ hζ
  rw [hζ'] at a3
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv x
  have hζ1 : ‖ζ‖ < 1 := by
    obtain ⟨ζ', h1, h2⟩ := hgm.onto _ (hζ.trans_le hρ1)
    exact hgm.inj h2 ▸ h1
  rw [← chart_free hy₀] at hζ'
  -- the point in the disc of `y₀` is `y`
  have hdisc := isDiscs_discsAt (𝔅 := (𝔛.𝓕' b').𝔅) (g := fun _ z => z) (RawEnd.pt_mem (B := 𝔛.C b')) (RawEnd.pt_injective (𝔛.hC b')) fun _ => isDiscMap_id
  obtain ⟨x₀, hx₀⟩ := RawEnd.exists_pt (B := 𝔛.C b') (Or.inl (mem_punct_of_free hy₀))
  have hin : ((𝔛.𝓕' b').𝔅.chart y₀).symm ζ ∈ (𝔛.pieceDiscs b').D x₀ := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ1, by rw [hx₀]⟩
  have hno : ∀ x' : Σ c', nodalPts (𝔛.Y' b' c'), ((𝔛.𝓕' b').𝔅.chart y₀).symm ζ ∉ (𝔛.pieceDiscs b').D (.inl x') := fun x' h => by
    have h1 : x₀ = .inl x' := hdisc.disj _ (mem_univ _) _ (mem_univ _) _ hin h
    rw [h1] at hx₀
    exact Set.disjoint_left.1 (𝔛.hC b').free_nodal (hx₀ ▸ hy₀.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x'.2.2)
  have hyy : ((𝔛.𝓕' b').𝔅.chart y₀).symm ζ = y := by
    have G' := isEndGluing_multiProj (𝔛.hC b') (𝔛.𝓕' b').𝔅 (gluePar (q b').1) ((𝔛.𝓕' b').agrees_parO (q b'))
    rcases (G'.eq_iff _ ⟨mem_univ _, by rintro _ ⟨x', rfl⟩ _ h; exact absurd h (hno x')⟩ _ (mem_pairs_of_raw h𝔇 hO (by linarith) (hq.dom b') (hq.a b') hy)).1 hζ' with h | ⟨_, ⟨x', rfl⟩, -, h, -⟩
    · exact h
    · exact absurd h.1 (hno x')
  have h5 : (X.𝓕.𝔅.chart x.pt).symm ζ = 𝔛.e b' y := by rw [← 𝔛.e_symm b' (Or.inl (mem_punct_of_free hy₀)) hx.symm hζ1.le, hyy]
  have h6 := hyz.2 x (outer_of_free hy₀ hx) ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ1, h5⟩)
  rw [← h5, rawDiscs_symm x hζ1.le] at h6
  have a7 : (endDiscs φ).h ⟨b', (𝔛.fam b').pr (q b') y₀⟩ ⟨b', (𝔛.fam b').pr (q b') y⟩ = φ ⟨b', (𝔛.fam b').pr (q b') y₀⟩ ((𝔛.fam b').pr (q b') y) := dif_pos rfl
  rw [a7, a3, norm_div_real hρ, le_div_iff₀ hρ, mul_comm]
  exact h6

end Depth

/-! ## 3. The pieces with their parameters -/

section Pieces

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {τ₀ : Λ} [CompactSpace Q] [HasProperEmbedding E Q]

variable (𝔛) in
/-- **The pieces with their gluings and parameters.** This is `PieceInput.exists_pieceMaps` with two more conclusions: for `(τ, p)` near `(τ₀, centre)` the members `Q_{L, b}(τ, p)` have the parameters which belong to `(τ, p)`, and these parameters lie in the domains `O_c`. -/
theorem PieceInput.exists_pieceMaps_par [Finite K] [Nonempty Q] {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) {G : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → Λ × ℂ → ℂ} (hG : ∀ b, ∀ y ∈ (𝔛.fam b).B.neg ∪ (𝔛.fam b).B.pos, IsHolFam (G b y) τ₀) :
    ∃ (OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)) (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)
      (𝒞 : PieceCyls 𝔛 Γf S) (Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ), PieceDiscs 𝔛 D Γf Γf' ∧ DiscsRead 𝔛 D Γf G ∧ (∀ f, IsHolFam (Ec f) (τ₀, 0)) ∧ IsEndCoords Γf S Ec ∧
      ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps stdRho X 𝔛.fam R (fun b z q => G b z q + σ) τ₀,
        ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (𝔛.fam b).Y) (NodedSurface.sigma X.Y) (fun b => (𝔛.fam b).B.punct ∪ (NodedSurface.sigma (𝔛.fam b).Y).nodalPts) R, ∀ᶠ L in atTop, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
          𝔛.IsPar S z (fun b => M.Q L b z) ∧ (∀ c, rawPar S z c ∈ OΛ c) ∧ ∀ hp : z.2 ∈ X.O, ∃ (hq : ∀ b, M.Q L b z ∈ (𝔛.fam b).O) (m : ℝ) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (M.Q L b z)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (M.Q L e.1 z)).S ℂ)
            (SG : SurfaceGluing Γf S (Real.exp (-σ)) m z hp (fun b => M.Q L b z) φ), IsRawCharts Γf S (Real.exp (-σ)) z (fun b => M.Q L b z) φ ∧ SG.Carries S Ec ∧ SG.IsThrough S 𝒞 ∧ ∀ d : K → DiscFam δ,
              (∀ b, ∀ y ∈ (𝔛.fam b).B.neg ∪ (𝔛.fam b).B.pos, ∀ h ∈ (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (M.Q L b z) ((𝔛.fam b).pr (M.Q L b z) y), d b ((𝔛.fam b).glued (M.Q L b z) (hq b)) ((𝔛.fam b).pr (M.Q L b z) y) = DiscAt.mk h) →
              (∀ w ∈ rawFree (𝔛 := 𝔛) (fun b => M.Q L b z), ∃ h : ((𝔛.fam w.1).surf (M.Q L w.1 z)).IsHolChart (φ w) w.2, d w.1 ((𝔛.fam w.1).glued (M.Q L w.1 z) (hq w.1)) w.2 = DiscAt.mk (CoordAt.ofChart h)) ∧
              ∃ Dec : Decomposition stdRho L d (fun b => (𝔛.fam b).glued (M.Q L b z) (hq b)) (X.glued z.2 hp), Dec.IsExact (fun b => (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (M.Q L b z)) ∧
                (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Dec.Θ ⟨b, (𝔛.fam b).pr (M.Q L b z) y⟩ = X.pr z.2 s) ∧ (∀ b y, Dec.Θ ⟨b, y⟩ = SG.Θ ⟨b, y⟩) ∧ Dec.𝔓 = SG.𝔓 ∧ Dec.φ = φ := by
  obtain ⟨OΛ, D, Γf, Γf', h0, h𝔇, hread⟩ := 𝔛.exists_pieceDiscs hG
  have S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀ := fun c => (exists_varyGluing (D c) (X.𝓕.T.isUniformizing c) (h𝔇.isOpen c) (h0 c)).some
  obtain ⟨Θ, -, hΘs, -, hΘ, -⟩ := exists_contDiff_change X.isProperEmbedding (stdChoice E Q).isEmb
  have one := fun b => exists_onePieceMap X S (A := idNodes D) (𝔛.lam b) (fun P => stdLoop P.1) Θ Γf Γf' (𝔛.hC b) (𝔛.hR b) (𝔛.hD b) (𝔛.hL b) (fun c x hx => hx x rfl) (h𝔇.nodeOf_mem b) (𝔛.hβ' b) hΘs hΘ h𝔇.isOpen h𝔇.inv (𝔛.h₁ b)
  choose W₀ Q₀ hW₀ core theta near smooth vals using one
  let 𝒞 : PieceCyls 𝔛 Γf S := (PieceInput.exists_pieceCyls S h𝔇).some
  obtain ⟨Ec, hEc, hEc', ρ₁, hρ₁, hρ₁1, hsurf⟩ := PieceInput.eventually_surfaceGluing_ends S h𝔇 𝒞
  obtain ⟨ρ₂, hρ₂, -, hcharts⟩ := exists_rawCharts S h𝔇 hread
  obtain ⟨σ₀, hout⟩ := PieceInput.exists_isOuter S h𝔇 h0
  obtain ⟨rS, hrS, hrS'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  refine ⟨OΛ, D, Γf, Γf', S, 𝒞, Ec, h𝔇, hread, hEc, hEc', ?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (eventually_lt_nhds (lt_min hρ₁ (lt_min hρ₂ hrS))), eventually_ge_atTop σ₀, eventually_ge_atTop 0] with σ hσ1 hσ2 hσ0
  have hρ := Real.exp_pos (-σ)
  have hρ1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hle1 : Real.exp (-σ) ≤ ρ₁ := (hσ1.trans_le (min_le_left _ _)).le
  have hle2 : Real.exp (-σ) ≤ ρ₂ := (hσ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hle3 : ∀ c, 1 / 2 * Real.exp (-σ) ≤ (S c).r := fun c => by
    have h1 := (hσ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le.trans (hrS' c)
    linarith
  have shift : Tendsto (fun L : ℝ => L + σ / (2 * Real.pi)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  -- the gluings and the decompositions
  have dec : ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (𝔛.fam b).Y) (NodedSurface.sigma X.Y) (fun b => (𝔛.fam b).B.punct ∪ (NodedSurface.sigma (𝔛.fam b).Y).nodalPts) R, ∀ᶠ L in atTop, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
      𝔛.IsPar S z (fun b => Q₀ b (L + σ / (2 * Real.pi)) z) ∧ (∀ c, rawPar S z c ∈ OΛ c) ∧ ∀ hp : z.2 ∈ X.O, ∃ (hq : ∀ b, Q₀ b (L + σ / (2 * Real.pi)) z ∈ (𝔛.fam b).O) (m : ℝ) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (Q₀ b (L + σ / (2 * Real.pi)) z)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (Q₀ e.1 (L + σ / (2 * Real.pi)) z)).S ℂ)
        (SG : SurfaceGluing Γf S (Real.exp (-σ)) m z hp (fun b => Q₀ b (L + σ / (2 * Real.pi)) z) φ), IsRawCharts Γf S (Real.exp (-σ)) z (fun b => Q₀ b (L + σ / (2 * Real.pi)) z) φ ∧ SG.Carries S Ec ∧ SG.IsThrough S 𝒞 ∧ ∀ d : K → DiscFam δ,
          (∀ b, ∀ y ∈ (𝔛.fam b).B.neg ∪ (𝔛.fam b).B.pos, ∀ h ∈ (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (Q₀ b (L + σ / (2 * Real.pi)) z) ((𝔛.fam b).pr (Q₀ b (L + σ / (2 * Real.pi)) z) y),
            d b ((𝔛.fam b).glued (Q₀ b (L + σ / (2 * Real.pi)) z) (hq b)) ((𝔛.fam b).pr (Q₀ b (L + σ / (2 * Real.pi)) z) y) = DiscAt.mk h) →
          (∀ w ∈ rawFree (𝔛 := 𝔛) (fun b => Q₀ b (L + σ / (2 * Real.pi)) z), ∃ h : ((𝔛.fam w.1).surf (Q₀ w.1 (L + σ / (2 * Real.pi)) z)).IsHolChart (φ w) w.2, d w.1 ((𝔛.fam w.1).glued (Q₀ w.1 (L + σ / (2 * Real.pi)) z) (hq w.1)) w.2 = DiscAt.mk (CoordAt.ofChart h)) ∧
          ∃ Dec : Decomposition stdRho L d (fun b => (𝔛.fam b).glued (Q₀ b (L + σ / (2 * Real.pi)) z) (hq b)) (X.glued z.2 hp), Dec.IsExact (fun b => (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (Q₀ b (L + σ / (2 * Real.pi)) z)) ∧
            (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, Dec.Θ ⟨b, (𝔛.fam b).pr (Q₀ b (L + σ / (2 * Real.pi)) z) y⟩ = X.pr z.2 s) ∧ (∀ b y, Dec.Θ ⟨b, y⟩ = SG.Θ ⟨b, y⟩) ∧ Dec.𝔓 = SG.𝔓 ∧ Dec.φ = φ := by
    intro 𝒩
    filter_upwards [eventually_gt_atTop 0, shift.eventually (eventually_all.2 vals), eventually_all.2 fun b => shift.eventually (near b _ (𝔛.good b))] with L hL hvals hgood
    choose O hO₀ hO using hvals
    have hm0 : 0 < (1 / 2 * Real.exp (-2 * Real.pi * (L + 4))) ^ 2 := by positivity
    have hm1 : (1 / 2 * Real.exp (-2 * Real.pi * (L + 4))) ^ 2 / 2 ≤ 1 := by
      have h1 : Real.exp (-2 * Real.pi * (L + 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
      have h2 := Real.exp_pos (-2 * Real.pi * (L + 4))
      nlinarith
    have hℓ : Real.exp (-2 * Real.pi * (L + σ / (2 * Real.pi) + 1)) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by
      have h1 : -2 * Real.pi * (L + σ / (2 * Real.pi) + 1) = -σ - 2 * Real.pi * (L + 1) := by field_simp; ring
      rw [h1]; nlinarith [Real.pi_pos])
    have hoff : ∀ b i, ∀ s ∈ 𝔛.e b '' 𝒩.C b i, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
      rintro b i _ ⟨y, hy, rfl⟩ h
      have h1 := 𝒩.off b i y hy
      rcases h with h | h
      · exact h1 (Or.inl (((𝔛.hR b).punct y).1 h))
      · rcases ((𝔛.hR b).special y).1 (Or.inr h) with ((h2 | h2) | h2) | h2
        · exact h1 (Or.inl (mem_punct_of_free (Or.inl h2)))
        · exact Set.disjoint_left.1 X.hB.free_nodal (Or.inl (Or.inr (((𝔛.hR b).mark y).2 h2))) h
        · exact h1 (Or.inl (mem_punct_of_free (Or.inr h2)))
        · exact h1 (Or.inr h2)
    have hcomp : ∀ b i, IsCompact (𝔛.e b '' 𝒩.C b i) := fun b i => (𝒩.compact b i).image (𝔛.hR b).emb.emb.continuous
    filter_upwards [eventually_all.2 fun b => (hO b).isOpen.mem_nhds (hO₀ b), eventually_all.2 hgood, eventually_isMarked (Γf := Γf) (S := S) hρ, hsurf _ hρ hle1 _ (half_pos hm0) hm1, eventually_isValued S h𝔇 hρ hle3 L, hcharts σ hle2, hout σ hσ2,
      eventually_all.2 fun b => eventually_all.2 fun i => eventually_rawTo_dom (S := S) (hcomp b i) (hoff b i) (𝒩.isOpen b i) (by rintro _ ⟨y, hy, rfl⟩; exact 𝒩.mem b i y hy _ (hR b y (𝒩.off b i y hy))),
      eventually_all.2 fun b => eventually_all.2 fun i => eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ (hcomp b i) (fun s hs h => hoff b i s hs (Or.inr h)) (R := 1 / 2 * Real.exp (-σ)) (by positivity), eventually_rawPar_mem S] with z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    let q : ∀ b, (𝔛.fam b).Sp 0 := fun b => Q₀ b (L + σ / (2 * Real.pi)) z
    have M : 𝔛.IsMember Γf Γf' S Θ (L + σ / (2 * Real.pi)) z q := ⟨⟨fun b => (hO b).a z (a1 b), fun b => (hO b).v z (a1 b), fun b => (hO b).dom z (a1 b)⟩, fun b => (hO b).r z (a1 b), fun b y hy hyp => (hO b).glue z (a1 b) _ ((𝔛.𝓕' b).agrees_parO (q b)) y hy hyp⟩
    obtain ⟨φ, hφ, hφG⟩ := a6 q
    refine ⟨M.par, a10, fun hp => ?_⟩
    obtain ⟨SG, hCar, hThr⟩ := a4 hp q M.par φ hφ
    have V := a5 hp SG.Θr SG.raw SG.rawGluing
    have hq : ∀ b, q b ∈ (𝔛.fam b).O := fun b => M.mem_O h𝔇 hΘ V hρ hρ1 hL.le hℓ a7 b (a2 b)
    refine ⟨hq, _, φ, SG, hφ, hCar, hThr, fun d hd => ?_⟩
    have hdφ : ∀ w ∈ rawFree q, ∃ h : ((𝔛.fam w.1).surf (q w.1)).IsHolChart (φ w) w.2, d w.1 ((𝔛.fam w.1).glued (q w.1) (hq w.1)) w.2 = DiscAt.mk (CoordAt.ofChart h) ∧ CoordAt.ofChart h ∈ (𝔛.fam w.1).readDiscs (fun y p => G w.1 y p + σ) z.1 (q w.1) w.2 := by
      rintro w hw
      obtain ⟨h, h1⟩ := hφG w hw
      obtain ⟨b, y, hy, rfl⟩ := hw
      exact ⟨h, hd b y hy _ h1, h1⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨h, h1, -⟩ := hdφ w hw
      exact ⟨h, h1⟩
    obtain ⟨Dec, hex, hDΘ, hD𝔓, hDφ⟩ := PieceInput.exists_decomposition hσ0 hL M h𝔇 hΘ hφ SG V a7 a3 (half_lt_self hm0) hq d (fun b => (𝔛.fam b).readDiscs (fun y p => G b y p + σ) z.1 (q b)) hdφ
    refine ⟨Dec, hex, fun b i y hy => ?_, hDΘ, hD𝔓, hDφ⟩
    obtain ⟨s, hs, -, h1⟩ := a8 b i _ (mem_image_of_mem _ hy)
    exact ⟨s, hs, (hDΘ b _).trans ((SG.eq b y (a9 b i _ (mem_image_of_mem _ hy))).2.trans (SG.raw _ _ h1))⟩
  refine ⟨{
    Q := fun L b => Q₀ b (L + σ / (2 * Real.pi))
    core := fun b K₁ hK₁ => ?_
    near := fun b U hU => shift.eventually (near b U hU)
    smooth := ?_
    decomposition := fun 𝒩 => ?_ }, fun 𝒩 => dec 𝒩⟩
  · obtain ⟨K₀, 𝒲, P, h1, h2, h3, h4, T, hT, h5⟩ := core b K₁ hK₁
    exact ⟨K₀, 𝒲, P, h1, h2, h3, h4, T, hT, shift.eventually h5⟩
  · filter_upwards [shift.eventually (eventually_all.2 smooth)] with L h
    choose W hW hW₀ hWs hWr using h
    have hWo : IsOpen (⋂ b, W b) := isOpen_iInter_of_finite hW
    exact ⟨⋂ b, W b, hWo, mem_iInter.2 hW₀, fun b => ⟨(hWs b).of_subset (isScDomain_pairs X hWo) fun q hq => mem_iInter.1 hq.1 b, fun q hq _ => hWr b q (mem_iInter.1 hq b)⟩⟩
  · filter_upwards [dec 𝒩] with L h
    filter_upwards [h] with z h hp
    obtain ⟨hq, _, _, _, _, _, _, h1⟩ := h.2.2 hp
    refine ⟨hq, fun d hd => ?_⟩
    obtain ⟨-, Dec, h2, h3, -⟩ := h1 d hd
    exact ⟨Dec, h2, h3⟩

end Pieces

end SFT.Perturbation
