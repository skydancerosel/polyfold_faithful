import SFT.Perturbation.DecompositionEnds

/-!
# The values of the maps of the pieces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `IsValued`: the properties of the parameter `z = (τ, p)` which are used; they hold near `(τ₀, centre)` (`eventually_isValued`).
* `PieceInput.mem_rawDom_piece`, `PieceInput.exists_rep`: the points of the surface of a member are represented by points of the piece whose images in the surface of `B` belong to the part which is used, unless they are deep in the disc of a free puncture.
* `PieceInput.pieceVal_off`, `PieceInput.pieceVal_end`: the map of the piece is `u_z` off these discs, and the straightened map on them.
* `PieceInput.mem_O`: the members lie in the domains of the families.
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
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-! ## 1. The parameter -/

variable (Γf) in
/-- **The properties of `z = (τ, p)`** which are used, for the discs of radius `ρ` and the depth `L`. -/
structure IsValued (ρ L : ℝ) (z : Λ × X.Sp 0) (hp : z.2 ∈ X.O) (Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S) : Prop where
  mem : ∀ c, rawPar S z c ∈ OΛ c
  val : ∀ y, splitV X.L X.β S z y = tShift (-gluedShift z.2.1.1 (flo X.hB y)) (gmap X z.2 (Θr y))
  off : ∀ y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ, y ∉ X.B.punct → Θr y ∉ (X.glued z.2 hp).data.punct
  sum : ∀ y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ, sumVal X.L X.β S (idNodes D) z y = splitV X.L X.β S z y
  small : ∀ c ν, ‖rawConst S z c ν‖ < 1 / 2 * ρ * (ρ * Real.exp (-2 * Real.pi * (L + 3)))

theorem eventually_isValued (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {ρ : ℝ} (hρ : 0 < ρ) (hρS : ∀ c, 1 / 2 * ρ ≤ (S c).r) (L : ℝ) : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S),
    IsRaw S z hp Θr → IsEndGluing (1 / 2 * ρ) univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θr univ → IsValued Γf S ρ L z hp Θr := by
  filter_upwards [eventually_all.2 fun c => (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c).eventually ((h𝔇.isOpen c).mem_nhds (by have h := parO_center_mem (S c); rw [h.2] at h; exact h.1)), eventually_splitV_raw S, eventually_raw_notMem Γf S (R := 1 / 2 * ρ) h𝔇, eventually_sumVal (Γf := Γf) S hρS,
    eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (ε := 1 / 2 * ρ * (ρ * Real.exp (-2 * Real.pi * (L + 3)))) (by positivity)] with z a1 a2 a3 a4 a5 hp Θr h1 h2
  exact ⟨a1, fun y => (a2 hp Θr h1 y).2, fun y hy hyp => a3 hp Θr h1 h2 y hy hyp, a4, a5⟩

variable {S} {ρ L : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S}

/-- The value of `u_z` on the part which is used. -/
theorem IsValued.eq (V : IsValued Γf S ρ L z hp Θr) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ) (hyp : y ∉ X.B.punct) :
    splitV X.L X.β S z y = X.L.tgt ((X.glued z.2 hp).data.a (Θr y) + -gluedShift z.2.1.1 (flo X.hB y), (X.glued z.2 hp).data.u (Θr y)) :=
  (V.val y).trans (congrArg (tShift (-gluedShift z.2.1.1 (flo X.hB y))) (splitV_eq (V.off y hy hyp)))

/-- The pairs with constant `≠ 0` are small. -/
theorem IsValued.c_lt (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (x : RawEnd X.B) : ‖(rawPairs X.B (rawConst S z)).c x‖ < 1 / 2 * ρ * (ρ * Real.exp (-2 * Real.pi * (L + 3))) := by
  rcases x with x | x
  · exact V.small _ _
  · change ‖(0 : ℂ)‖ < _; rw [norm_zero]; positivity

/-! ## 2. The points of a piece -/

variable (b : K)

/-- The free punctures of the piece in the discs of the chart. -/
theorem PieceInput.e_symm {y : (NodedSurface.sigma (𝔛.Y' b)).S} (hy : y ∈ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts) {x : RawEnd X.B} (hx : 𝔛.e b y = x.pt) {w : ℂ} (hw : ‖w‖ ≤ 1) : 𝔛.e b (((𝔛.𝓕' b).𝔅.chart y).symm w) = (X.𝓕.𝔅.chart x.pt).symm w :=
  hx ▸ 𝔛.hD b y hy w (mem_closedBall_zero_iff.2 hw)

/-- **The images of the points of a piece belong to the part which is used**, if the points are not in the parts which are removed at the inner nodes, and not deep in the discs of the free punctures. -/
theorem PieceInput.mem_rawDom_piece [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (hL : 0 ≤ L) {q : ∀ b, (𝔛.fam b).Sp 0} (hq : 𝔛.IsPar S z q) {y : (NodedSurface.sigma (𝔛.Y' b)).S}
    (h1 : y ∈ (rawPairs (𝔛.C b) fun c => (gluePar (q b).1 c).1).dom (discsAt (𝔛.𝓕' b).𝔅 RawEnd.pt fun _ z => z) (1 / 2 * ρ) univ)
    (h2 : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm ζ = y → ρ * Real.exp (-2 * Real.pi * (L + 3)) ≤ ‖rawMap Γf D (rawPar S z) x ζ‖) :
    𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ := by
  have hB := X.hB
  refine ⟨mem_univ _, fun x _ h0 hx => ?_⟩
  obtain ⟨ζ, hζ, h3⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hx
  have hval : (rawDiscs S Γf z).h x (𝔛.e b y) = rawMap Γf D (rawPar S z) x ζ := h3 ▸ discsAt_h (g := rawMap Γf D (rawPar S z)) RawEnd.pt_mem hζ.le
  rw [hval]
  -- the centre of the disc lies in the piece
  obtain ⟨y₀, hy₀⟩ : x.pt ∈ range (𝔛.e b) := by
    have hc := ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((X.𝓕.𝔅.chart x.pt).continuousOn_symm.mono (X.𝓕.𝔅.isHolChart x.pt_mem).2))
    exact hc.subset_isClopen (𝔛.hR b).emb.isClopen_range ⟨𝔛.e b y, ⟨ζ, mem_closedBall_zero_iff.2 hζ.le, h3⟩, y, rfl⟩ (X.𝓕.𝔅.mem_disc x.pt_mem)
  by_cases hin : x ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI
  · obtain ⟨b', x', hx'⟩ := id hin
    obtain ⟨i, xi, g1, g2, -⟩ := RawEnd.map_inl (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') hB x'.2
    have g3 : x = .inl ⟨i, xi⟩ := hx'.symm.trans g2
    subst g3
    have g4 : (⟨b, y₀⟩ : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S) = ⟨b', ⟨x'.1, x'.2.1⟩⟩ := 𝔛.inj (hy₀.trans g1.symm)
    obtain ⟨rfl, g5⟩ := Sigma.mk.inj g4
    have g6 : rawMap Γf D (rawPar S z) (.inl ⟨i, xi⟩) ζ = ζ := h𝔇.inner i xi hin _ (V.mem i) ζ
    have g7 : ((𝔛.𝓕' b).𝔅.chart (RawEnd.pt (.inl x' : RawEnd (𝔛.C b)))).symm ζ = y := (𝔛.hR b).emb.injective ((𝔛.e_symm b (y := RawEnd.pt (.inl x' : RawEnd (𝔛.C b))) (x := .inl ⟨i, xi⟩) (RawEnd.pt_mem (.inl x' : RawEnd (𝔛.C b))) g1 hζ.le).trans h3)
    have g8 := PieceInput.rawConst_eq hq b x'.1 x'.2 i xi g1
    have g9 := h1.2 (.inl x') ⟨x', rfl⟩ (fun h => h0 (g8.trans h)) ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ, g7⟩)
    have g10 : (discsAt (𝔛.𝓕' b).𝔅 RawEnd.pt fun _ z => z).h (.inl x') y = ζ := g7 ▸ discsAt_h (g := fun _ z => z) RawEnd.pt_mem hζ.le
    rw [g10] at g9
    rw [g6]
    exact (congrArg norm g8).trans_lt g9
  · have g1 := exists_free_of_pt 𝔛.hC 𝔛.hR 𝔛.hI hB hin hy₀
    have g2 := h2 y₀ g1 x hy₀ ζ hζ.le ((𝔛.hR b).emb.injective ((𝔛.e_symm b (Or.inl (mem_punct_of_free g1)) hy₀ hζ.le).trans h3))
    exact (V.c_lt hρ x).trans_le (mul_le_mul_of_nonneg_left g2 (by positivity))

/-- **The points of the surface of a member** have representatives in the part which is used at the inner nodes. -/
theorem PieceInput.exists_rep (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 ≤ L) {q : ∀ b, (𝔛.fam b).Sp 0} (hq : 𝔛.IsPar S z q) (t : ((𝔛.fam b).surf (q b)).S) :
    ∃ y ∈ (rawPairs (𝔛.C b) fun c => (gluePar (q b).1 c).1).dom (discsAt (𝔛.𝓕' b).𝔅 RawEnd.pt fun _ z => z) (1 / 2 * ρ) univ, y ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1) ∧ (𝔛.fam b).pr (q b) y = t := by
  have G := (isEndGluing_multiProj (𝔛.hC b) (𝔛.𝓕' b).𝔅 (gluePar (q b).1) ((𝔛.𝓕' b).agrees_parO (q b))).shrink le_rfl (r' := 1 / 2 * ρ) (by positivity) (by linarith) (by
    rintro _ ⟨x', rfl⟩
    obtain ⟨i, xi, g1, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'.2
    have g8 := PieceInput.rawConst_eq hq b x'.1 x'.2 i xi g1
    refine (congrArg norm g8).symm.trans_lt ((V.small _ _).trans_le ?_)
    have h1 : Real.exp (-2 * Real.pi * (L + 3)) ≤ 1 / 2 := by
      have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      calc Real.exp (-2 * Real.pi * (L + 3)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    calc 1 / 2 * ρ * (ρ * Real.exp (-2 * Real.pi * (L + 3))) ≤ 1 / 2 * ρ * (ρ * (1 / 2)) := by gcongr
      _ = (1 / 2 * ρ) ^ 2 := by ring)
  obtain ⟨y, hy, h⟩ := (G.onto t).1 (mem_univ _)
  refine ⟨y, hy, MultiDisks.mem_dom_iff_pt.2 fun c x w h0 hw h1 => ?_, h⟩
  have hw1 : ‖w‖ < 1 := hw.trans_lt ((gluePar (q b).1 c).norm_lt x)
  have h2 := symm_rawEnd (𝔛.hC b) (𝔛.𝓕' b).𝔅 x w
  have h3 := hy.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ h0 ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨w, hw1, h2.trans h1.symm⟩)
  have h4 : (discsAt (𝔛.𝓕' b).𝔅 RawEnd.pt fun _ z => z).h (.inl ⟨c, x⟩) y = w := (h2.trans h1.symm) ▸ discsAt_h (e := (.inl ⟨c, x⟩ : RawEnd (𝔛.C b))) (g := fun _ z => z) RawEnd.pt_mem hw1.le
  rw [h4] at h3
  have h5 : 1 / 2 * ρ * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  exact absurd (h3.trans_le h5) (not_lt.2 hw)

/-! ## 3. The values -/

variable [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] {Θ : RN X.N → RN (stdChoice E Q).N}

/-- The values of the straightened map lie in `ℝ × Q`. -/
theorem strVal_mem_range {ℓ : ℝ} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.punct) (hnode : y ∉ X.B.neg ∪ X.B.pos → y.2 ∈ nodalPts (X.Y y.1)) (ζ : ℂ) : ∃ v, strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z y ζ = X.L.tgt v := by
  obtain ⟨c, x⟩ := y
  by_cases h : (⟨c, x⟩ : (NodedSurface.sigma X.Y).S) ∈ X.B.neg ∪ X.B.pos
  · exact ⟨_, dif_pos h⟩
  · exact ⟨_, (dif_neg h).trans (dif_pos (hnode h))⟩

/-- **The map of the piece on the disc of a free puncture**: it is the straightened map, where the coordinate is smaller than `ρ`. -/
theorem PieceInput.pieceVal_end {ℓ : ℝ} {y : (NodedSurface.sigma (𝔛.Y' b)).S} (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) {x : RawEnd X.B} (hx : 𝔛.e b y = x.pt) (hbd : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → ρ ≤ ‖rawMap Γf D (rawPar S z) x (expPolar p)‖) {p : ℝ × ℝ} (hp0 : 0 ≤ p.1)
    (h : ‖rawMap Γf D (rawPar S z) x (expPolar p)‖ < ρ) :
    pieceVal X.L X.β S (idNodes D) (fun P => stdLoop P.1) Θ Γf Γf' (𝔛.𝓕' b).𝔅 (𝔛.e b) ℓ z (((𝔛.𝓕' b).𝔅.chart y).symm (expPolar p)) = strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z x.pt (expPolar p) := by
  refine (freeCorr_polar_eq (𝔅 := (𝔛.𝓕' b).𝔅) ⟨y, hy⟩ hp0 fun h1 => absurd h (not_lt.2 (hbd p hp0 h1))).trans ?_
  exact congrArg (fun u => strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z u (expPolar p)) hx

/-- **The map of the piece is `u_z`** on the part which is used, off the discs of radius `ρ` at the free punctures. -/
theorem PieceInput.pieceVal_off [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) (V : IsValued Γf S ρ L z hp Θr) {ℓ : ℝ} (hℓ : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ρ) {y : (NodedSurface.sigma (𝔛.Y' b)).S} (hyp : y ∉ (𝔛.C b).punct)
    (h1 : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ)
    (h2 : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm ζ = y → ρ ≤ ‖rawMap Γf D (rawPar S z) x ζ‖) :
    pieceVal X.L X.β S (idNodes D) (fun P => stdLoop P.1) Θ Γf Γf' (𝔛.𝓕' b).𝔅 (𝔛.e b) ℓ z y = splitV X.L X.β S z (𝔛.e b y) := by
  by_cases hd : ∀ y₀ : FreePunct (𝔛.C b), y ∉ (𝔛.𝓕' b).𝔅.disc y₀.1
  · exact (freeCorr_of_notMem hd).trans (V.sum _ h1)
  push Not at hd
  obtain ⟨y₀, ζ, hζ, h3⟩ := hd
  have hζ' := mem_closedBall_zero_iff.1 hζ
  have hyp₀ : y₀.1 ∈ (𝔛.C b).punct := y₀.mem_punct
  obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (IsRestr_mem (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (Or.inl hyp₀))
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have h4 := (𝔛.𝓕' b).𝔅.isHolChart (Or.inl hyp₀)
    have h5 : ((𝔛.𝓕' b).𝔅.chart y₀.1).symm 0 = y₀.1 := by
      have h6 := ((𝔛.𝓕' b).𝔅.chart y₀.1).left_inv h4.1.1
      rwa [h4.1.2.1] at h6
    exact hyp (by rw [← h3, h5]; exact hyp₀)
  obtain ⟨p, rfl⟩ := General.exists_expPolar hζ0
  have hp0 : 0 ≤ p.1 := norm_expPolar_le_one_iff.1 hζ'
  have h4 := 𝔛.e_symm b (Or.inl hyp₀) hx.symm hζ'
  have h5 : 𝔛.e b y = (X.𝓕.𝔅.chart x.pt).symm (expPolar p) := h3 ▸ h4
  have h6 := V.eq h1 fun h => hyp (((𝔛.hR b).punct y).1 h)
  have h7 : strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z x.pt (expPolar p) = splitV X.L X.β S z (𝔛.e b y) := by
    have h8 := strVal_eq_splitV (Γf := Γf) (Γf' := Γf') (S := S) (fun P : orbits H => stdLoop P.1) hΘ V.mem h𝔇.inv (ℓ := ℓ) (hx ▸ ((𝔛.hR b).punct _).2 hyp₀) hp0 (hℓ.trans (h2 y₀.1 y₀.2 x hx.symm _ hζ' h3)) (by rw [← h5, h6]; exact ⟨_, rfl⟩)
    rw [h8, ← h5]
  have h9 := freeCorr_polar_eq (𝔅 := (𝔛.𝓕' b).𝔅) (v := fun q => sumVal X.L X.β S (idNodes D) z (𝔛.e b q)) (U := fun y ζ => strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z (𝔛.e b y.1) ζ) y₀ hp0 fun _ => by
    change strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z (𝔛.e b y₀.1) (expPolar p) = sumVal X.L X.β S (idNodes D) z (𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀.1).symm (expPolar p)))
    rw [← hx, h7, h3, V.sum _ h1]
  have h10 : (NodedSurface.sigma (𝔛.Y' b)).polar ((𝔛.𝓕' b).𝔅.chart y₀.1) p = y := h3
  rw [h10] at h9
  refine h9.trans ?_
  change strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' ℓ z (𝔛.e b y₀.1) (expPolar p) = _
  rw [← hx, h7]

end SFT.Perturbation
