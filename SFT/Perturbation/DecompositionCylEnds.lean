import SFT.Perturbation.DecompositionExists
import SFT.Perturbation.DecompositionCarries
import SFT.Perturbation.CylinderKept
import SFT.Perturbation.CoherentDiscsEnds

/-!
# The coordinates at the free punctures of the glued buildings, 2

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 12.3, 13 and 18.

* **`PieceInput.hasPieceEnds`**: the pieces exist, and the images of their coordinates at the free punctures of the glued members are `ζ exp E(…, ζ)` with smooth `E`, holomorphic in `ζ`; on the trivial cylinders of the members they are the coordinates of the cylinders (`HasPieceEnds`).
* **`exists_chart_hasPieceEnds`**: every building is the centre of such a chart.
* `exists_hasPieceEnds_plane`: the plane in the ellipsoid, with one free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

section Final

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)
  [CompactSpace Q] [HasProperEmbedding E Q]

/-- **On the trivial cylinders of the members** the coordinates `ζ exp E_f(z, ζ)` are the coordinates of the cylinders. -/
theorem PieceInput.eventually_hasCylDiscAt [Finite K] (𝔛 : PieceInput X K) (h𝔇 : PieceDiscs 𝔛 D Γf Γf') {Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ} (hEc : IsEndCoords Γf S Ec) :
    ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (e : PtDiscs (X.glued z.2 hp)), (∀ f : FreePunct X.B, Reads X z.2 f.2 e (endExpr Ec z f)) → HasCylDiscAt (X.glued z.2 hp) e := by
  have hfF : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  obtain ⟨G, hG, r₁, hr₁, hcyl⟩ := h𝔇.cyl
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  filter_upwards [eventually_all.2 hEc, eventually_isCylDisc S 𝔛.area hG h𝔇.isOpen h𝔇.inv hr₁ ((eventually_rawPar_mem S).mono fun z hO x hx ζ hζ => hcyl x hx _ hO ζ hζ), exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ h𝔇.inv hr hr'] with z a1 a2 hz hp e he y hy ht
  obtain ⟨-, Θ, -, hraw, -⟩ := hz
  have hΘ : IsRaw S z hp Θ := fun y q' h => h.eq S hraw
  rw [free_glued] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨h, b1, b2⟩ := (a1 ⟨x, hx⟩).2 hp Θ hΘ e (he ⟨x, hx⟩)
  rw [b1]; exact a2 hp Θ hΘ ⟨x, hx⟩ ht h b2

end Final

/-- **The pieces exist, with smooth coordinates at the free punctures of the glued members.** -/
theorem PieceInput.hasPieceEnds {X : ChartData δ} {K : Type} [Finite K] (𝔛 : PieceInput X K) [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) : HasPieceEnds stdRho X 𝔛.fam R := by
  classical
  intro Λ _ _ _ G τ₀ hG
  obtain ⟨OΛ, D, Γf, Γf', S, 𝒞, Ec, h𝔇, -, hEc, hEc', h⟩ := 𝔛.exists_pieceMaps hR hG
  have hcyl := 𝔛.eventually_hasCylDiscAt S h𝔇 hEc'
  refine h.mono fun σ ⟨M, hM⟩ => ⟨M, fun 𝒩 => ?_⟩
  -- the parameters in coordinates
  let 𝓔 : (ParOf X × Λ) ≃L[ℝ] (Fin (Module.finrank ℝ (ParOf X × Λ)) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let A : ∀ c, (Fin (Module.finrank ℝ (ParOf X × Λ)) → ℝ) →L[ℝ] Λ × (X.𝓕.T.F c).Param := fun c =>
    ((ContinuousLinearMap.snd ℝ (ParOf X) Λ).prod ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).Param) c).comp (ContinuousLinearMap.fst ℝ (ParOf X) Λ))).comp 𝓔.symm.toContinuousLinearMap
  have hA : ∀ c (z : Λ × X.Sp 0), A c (𝓔 (X.𝓕.famPar z.2, z.1)) = splitPar X.𝓕 c z := fun c z => by
    change ((𝓔.symm (𝓔 (X.𝓕.famPar z.2, z.1))).2, (𝓔.symm (𝓔 (X.𝓕.famPar z.2, z.1))).1 c) = _
    rw [𝓔.symm_apply_apply]; rfl
  have hA0 : ∀ c, A c (𝓔 (X.𝓕.famPar X.center, τ₀)) = (τ₀, 0) := fun c => (hA c (τ₀, X.center)).trans (Prod.ext rfl (X.𝓕.famPar_zero X.v₀ c))
  let Ez : (NodedSurface.sigma X.Y).S → (Fin (Module.finrank ℝ (ParOf X × Λ)) → ℝ) × ℂ → ℂ := fun z q => if h : z ∈ X.B.neg ∪ X.B.pos then Ec ⟨z, h⟩ (A z.1 q.1, q.2) else 0
  have hEz : ∀ z (h : z ∈ X.B.neg ∪ X.B.pos), Ez z = fun q => Ec ⟨z, h⟩ (A z.1 q.1, q.2) := fun z h => funext fun q => dif_pos h
  filter_upwards [hM 𝒩] with L hL
  refine ⟨_, ∅, {q | q.1 ∈ (univ : Set (ParOf X × Λ))}, fun b _ => 𝓔 b, Ez, core_empty X, levelSmoothOn_param isOpen_univ 𝓔.contDiff.contDiffOn, mem_univ _, fun z hz => ?_, ?_⟩
  · rw [hEz z hz]; exact (hEc ⟨z, hz⟩).comp_clm (A z.1) (hA0 z.1)
  filter_upwards [hL, hcyl] with z h1 h2 hp
  obtain ⟨hq, m, φ, SG, -, hCar, -, h3⟩ := h1 hp
  refine ⟨hq, fun d hd => ?_⟩
  obtain ⟨h4, Dec, h5, h6, h7, h8, -⟩ := h3 d hd
  refine ⟨Dec, h5, h6, fun e he => ?_⟩
  have he' : ∀ f : FreePunct X.B, Reads X z.2 f.2 e (endExpr Ec z f) := fun f => by
    have h9 := he f.1 f.2
    rw [hEz f.1 f.2] at h9
    simp only [hA] at h9
    exact h9
  exact ⟨hCar.carriesDiscs h4 Dec h7 h8 e he', h2 hp e he'⟩

/-- **Every building is the centre of a chart** for which the pieces exist, with smooth coordinates at the free punctures of the glued members. -/
theorem exists_chart_hasPieceEnds [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, Nonempty (Building.Iso (bld X.hB) α) ∧ ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, HasPieceEnds stdRho X 𝔛.fam fun b y s => s = 𝔛.e b y := by
  obtain ⟨X, h1, -, ⟨𝔛⟩⟩ := exists_chart_pieceInput α
  exact ⟨X, h1, 𝔛, 𝔛.hasPieceEnds fun _ _ _ => rfl⟩

open Ellipsoid in
/-- **Example**: the plane in the ellipsoid. It has one piece with one free puncture. -/
theorem exists_hasPieceEnds_plane {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (𝔛 : PieceInput X (bld X.hB).floorPieces), Nonempty (bld X.hB).floorPieces ∧ (X.B.neg ∪ X.B.pos).Nonempty ∧
    HasPieceEnds stdRho X 𝔛.fam fun b y s => s = 𝔛.e b y := by
  have hn := Ellipsoid.isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have : Nonempty S3 := ⟨plane 0⟩
  obtain ⟨X, ⟨f⟩, 𝔛, h⟩ := exists_chart_hasPieceEnds α
  have hp : sp () zeroS ∈ α.data.pos := rfl
  rw [← f.pos] at hp
  obtain ⟨x, hx, -⟩ := hp
  have hx' : x ∈ X.B.neg ∪ X.B.pos := Or.inr hx
  have hc : ¬ X.B.IsTrivialCyl x := fun h => not_isTrivialCyl_plane hb (f.φ.φ x) ((Building.isTrivialCyl_iso f x).2 h)
  obtain ⟨c, -⟩ := exists_pieceSet (α := bld X.hB) hc
  exact ⟨δ, X, 𝔛, ⟨c⟩, ⟨x, hx'⟩, h⟩

end SFT.Perturbation
