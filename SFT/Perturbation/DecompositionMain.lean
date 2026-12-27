import SFT.Perturbation.DecompositionExact
import SFT.Perturbation.DecompositionCoord
import SFT.Perturbation.DiscFamilyScale

/-!
# The pieces of the buildings near the centre of a chart

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* **`PieceInput.exists_pieceDiscs`**: families of discs with the germs `ζ exp G_z(τ, ζ)` at the free punctures of the pieces, germs at the punctures of the trivial cylinders for which these are linear, and the given discs at the other special points.
* `PieceInput.exists_isOuter`: a lower bound for the coordinates on the outer parts of the discs.
* **`PieceInput.exists_pieceMaps`**: the pieces, with one gluing of the surfaces (`SurfaceGluing`) behind all decompositions of a building; it carries the coordinates at the ends (`Carries`) and is given by representatives (`IsThrough`).
* **`PieceInput.hasPieceMaps`**: the pieces exist (`HasPieceMaps`) for all families of coordinates, if the chart and the families of the pieces satisfy `PieceInput`.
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
  {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {τ₀ : Λ}

/-! ## 1. The discs -/

/-- **The coordinates exist**, with the given germs at the free punctures of the pieces. -/
theorem PieceInput.exists_pieceDiscs {G : ∀ b, (NodedSurface.sigma (𝔛.Y' b)).S → Λ × ℂ → ℂ} (hG : ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, IsHolFam (G b y) τ₀) :
    ∃ (OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)) (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)),
      (∀ c, (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ OΛ c) ∧ PieceDiscs 𝔛 D Γf Γf' ∧ DiscsRead 𝔛 D Γf G := by
  classical
  let Fr : (NodedSurface.sigma X.Y).S → Prop := fun s => ∃ b, ∃ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, 𝔛.e b y = s
  let Cy : (NodedSurface.sigma X.Y).S → Prop := fun s => s ∈ X.B.punct ∧ X.B.IsTrivialCyl s
  let Sel : (NodedSurface.sigma X.Y).S → Prop := fun s => Fr s ∨ Cy s
  obtain ⟨Gc, hGc, hGc'⟩ := exists_isCylGerm X.𝓕 X.hB
  have hfin : ∀ c, Finite {x : (X.Y c).S // Sel ⟨c, x⟩} := fun c => by
    refine (Set.Finite.subset (X.hB.finite_punct.preimage (f := fun x : (X.Y c).S => (⟨c, x⟩ : (NodedSurface.sigma X.Y).S)) (sigma_mk_injective (β := fun c => (X.Y c).S)).injOn) ?_).to_subtype
    rintro x (⟨b, y, hy, h⟩ | h)
    · change (⟨c, x⟩ : (NodedSurface.sigma X.Y).S) ∈ X.B.punct
      rw [← h]; exact ((𝔛.hR b).punct y).2 (mem_punct_of_free hy)
    · exact h.1
  let g : ∀ c, {x : (X.Y c).S // Sel ⟨c, x⟩} → (Λ × (X.𝓕.T.F c).𝔡.E) × ℂ → ℂ := fun c x => if h : Fr ⟨c, x.1⟩ then fun q => G h.choose h.choose_spec.choose (q.1.1, q.2) else fun q => Gc c x.1 (q.1.2, q.2)
  have g1 : ∀ c x (h : Fr ⟨c, x.1⟩), g c x = fun q => G h.choose h.choose_spec.choose (q.1.1, q.2) := fun c x h => dif_pos h
  have g2 : ∀ c x, ¬ Fr ⟨c, x.1⟩ → g c x = fun q => Gc c x.1 (q.1.2, q.2) := fun c x h => dif_neg h
  have hg : ∀ c x, IsHolFam (g c x) (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) := fun c x => by
    by_cases h : Fr ⟨c, x.1⟩
    · rw [g1 c x h]; exact (hG _ _ h.choose_spec.choose_spec.1).comp_clm (ContinuousLinearMap.fst ℝ Λ (X.𝓕.T.F c).𝔡.E) rfl
    · rw [g2 c x h]; exact (hGc c x.1).comp_clm (ContinuousLinearMap.snd ℝ Λ (X.𝓕.T.F c).𝔡.E) rfl
  choose OΛ Γ₀ Γ₀' r hO h0 hr h1 h2 using fun c => exists_discFamilies_full (hg c)
  let Γ : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c) := fun c x => if h : Sel ⟨c, x⟩ then Γ₀ c ⟨x, h⟩ else DiscFamily.idFam (OΛ c)
  let Γ' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c) := fun c x => if h : Sel ⟨c, x⟩ then Γ₀' c ⟨x, h⟩ else DiscFamily.idFam (OΛ c)
  have e1 : ∀ c x (h : Sel ⟨c, x⟩), Γ c x = Γ₀ c ⟨x, h⟩ := fun c x h => dif_pos h
  have e1' : ∀ c x (h : Sel ⟨c, x⟩), Γ' c x = Γ₀' c ⟨x, h⟩ := fun c x h => dif_pos h
  have e2 : ∀ c x, ¬ Sel ⟨c, x⟩ → Γ c x = DiscFamily.idFam (OΛ c) := fun c x h => dif_neg h
  have e2' : ∀ c x, ¬ Sel ⟨c, x⟩ → Γ' c x = DiscFamily.idFam (OΛ c) := fun c x h => dif_neg h
  have hinv : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γ c x).G (w, (Γ' c x).G (w, z)) = z ∧ (Γ' c x).G (w, (Γ c x).G (w, z)) = z := fun c x w hw z => by
    by_cases h : Sel ⟨c, x⟩
    · rw [e1 c x h, e1' c x h]; exact h1 c _ w hw z
    · rw [e2 c x h, e2' c x h]; exact ⟨rfl, rfl⟩
  let D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c) := fun c => ⟨fun x => Γ c x.1, fun x => Γ' c x.1, fun x w hw z => (hinv c x.1 w hw z).1, fun x w hw z => (hinv c x.1 w hw z).2⟩
  have hraw : ∀ (x : RawEnd X.B) (w : ∀ c, Λ × (X.𝓕.T.F c).𝔡.E) (z : ℂ), rawMap Γ D w x z = (Γ x.pt.1 x.pt.2).G (w x.pt.1, z) := by
    rintro (x | x) w z <;> rfl
  -- the points of the pieces are determined by their images
  have huniq : ∀ b y b' y', 𝔛.e b y = 𝔛.e b' y' → G b y = G b' y' := fun b y b' y' h => by
    have h3 : (⟨b, y⟩ : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S) = ⟨b', y'⟩ := 𝔛.inj h
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h3
    rw [eq_of_heq h4]
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ c, ρ ≤ r c := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c, ρ ≤ r c := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (hr c)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  refine ⟨OΛ, D, Γ, Γ', h0, ⟨hO, hinv, ?_, Gc, hGc', ρ, hρ, ?_⟩, ?_⟩
  · rintro i x ⟨b', x', hx'⟩ w hw z
    have h3 : 𝔛.e b' ⟨x'.1, x'.2.1⟩ = ⟨i, x.1⟩ := (RawEnd.pt_map (𝔛.hC b') (𝔛.hR b') (𝔛.hI b') (.inl x')).symm.trans (congrArg RawEnd.pt hx')
    have hn : ¬ Sel ⟨i, x.1⟩ := by
      rintro (⟨b, y, hy, h⟩ | h)
      · have h4 : (⟨b, y⟩ : Σ b, (NodedSurface.sigma (𝔛.Y' b)).S) = ⟨b', ⟨x'.1, x'.2.1⟩⟩ := 𝔛.inj (h.trans h3.symm)
        obtain ⟨rfl, h5⟩ := Sigma.mk.inj h4
        obtain rfl := eq_of_heq h5
        exact Set.disjoint_left.1 (𝔛.hC b).free_nodal (hy.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x'.2.2)
      · exact 𝔛.not_cyl b' _ (h3 ▸ h.2)
    change (Γ i x.1).G (w, z) = z
    rw [e2 _ _ hn]; rfl
  · intro x hx w hw ζ hζ
    have hp : Cy ⟨x.pt.1, x.pt.2⟩ := ⟨IsTrivialCyl_punct hx (x.pt_mem.elim (fun h => BuildingData.punct_subset_special h) Or.inr) mem_connectedComponent, hx⟩
    have hf : ¬ Fr ⟨x.pt.1, x.pt.2⟩ := by
      rintro ⟨b, y, -, h⟩
      exact 𝔛.not_cyl b y (h ▸ hx)
    rw [hraw, e1 _ _ (Or.inr hp), h2 _ _ _ (hw _) ζ (hζ.le.trans (hρr _)), g2 _ _ hf]
  · refine ⟨ρ, hρ, fun b y hy x hx τ w hw ζ hζ => ?_⟩
    have hs : Fr ⟨x.pt.1, x.pt.2⟩ := ⟨b, y, hy, hx⟩
    rw [hraw, e1 _ _ (Or.inl hs), h2 _ _ _ (hw _).1 ζ (hζ.trans (hρr _)), g1 _ _ hs]
    change ζ * Complex.exp (G hs.choose hs.choose_spec.choose ((w x.pt.1).1, ζ)) = _
    rw [huniq _ _ b y (hs.choose_spec.choose_spec.2.trans hx.symm), (hw _).2]

/-! ## 2. The outer parts of the discs -/

variable {𝔛} {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)} {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- **The coordinates are bounded from below on the outer parts of the discs.** -/
theorem PieceInput.exists_isOuter (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (h0 : ∀ c, (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ OΛ c) : ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), 𝔛.IsOuter Γf S (Real.exp (-σ)) z := by
  have hfE : Finite (RawEnd X.B) := by
    have : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
    infer_instance
  let _ := Fintype.ofFinite (RawEnd X.B)
  choose W hW hWO hWc using fun c => local_compact_nhds ((h𝔇.isOpen c).mem_nhds (h0 c))
  choose ℓ₀ h using fun x : RawEnd X.B => exists_endCoord_bound (𝓕 := X.𝓕) (D := D) Γf hWc hWO x.pt 1
  refine ⟨2 * Real.pi * (∑ x, |ℓ₀ x| + 1), fun σ hσ => ?_⟩
  filter_upwards [eventually_all.2 fun c => (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c).eventually (hW c)] with z hz b y hy x hx p hp0 hp1
  have h1 : ℓ₀ x ≤ σ / (2 * Real.pi) - 1 := by
    have h2 : |ℓ₀ x| ≤ ∑ x, |ℓ₀ x| := Finset.single_le_sum (f := fun x => |ℓ₀ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h3 : ∑ x, |ℓ₀ x| + 1 ≤ σ / (2 * Real.pi) := (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith [le_abs_self (ℓ₀ x)]
  have h2 := h x _ h1 _ (hz x.pt.1) p hp0 hp1
  rw [endCoord_eq Γf (rawPar S z) x] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  field_simp
  ring

/-! ## 3. The pieces -/

variable [CompactSpace Q] [HasProperEmbedding E Q]

/-- The nodes inside the pieces belong to `idNodes`. -/
theorem PieceDiscs.nodeOf_mem (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) (k : FloorNode (𝔛.C b)) (c : X.I) (x : nodalPts (X.Y c)) (hx : 𝔛.e b (nodeL k) = ⟨c, x.1⟩) : nodeOf x ∈ idNodes D c := by
  have hn : (nodeL k).2 ∈ nodalPts (𝔛.Y' b (nodeL k).1) := mem_nodalPts_sigma.1 ⟨_, node_mem k, Sym2.mem_mk_left _ _⟩
  obtain ⟨i, xi, h1, h2, h3, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB ⟨(nodeL k).2, hn⟩
  have h4 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) = ⟨i, xi.1⟩ := hx.symm.trans h1
  obtain ⟨rfl, h5⟩ := Sigma.mk.inj h4
  obtain rfl : x = xi := Subtype.ext (eq_of_heq h5)
  intro x₁ hx₁ w hw z
  rcases nodeOf_eq_iff.1 hx₁ with rfl | rfl
  · exact h𝔇.inner c _ ⟨b, _, h2⟩ w hw z
  · have h6 := h𝔇.inner c _ ⟨b, _, h3⟩ w hw z
    rwa [partner_partner] at h6

variable (𝔛) in
/-- **The pieces with their gluings.** For all large `σ` there are pieces `M` (`PieceMaps`) such that for every test, for large `L` and for `(τ, p)` near `(τ₀, centre)`, there is one gluing `SG` of the surface of `p` from the surfaces of the members `Q_{L, b}(τ, p)` with the following properties:
it carries the coordinates at the ends to `ζ exp E(…, ζ)`, it is given by representatives in the discs, and for all fields `d_b` with the given coordinates `Ψ(p)` has an exact decomposition with this gluing. The data `D`, `Γf`, `S`, `𝒞`, `E` do not depend on `σ`, on the test, on `L` and on `(τ, p)`. -/
theorem PieceInput.exists_pieceMaps [Finite K] [Nonempty Q] {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) {G : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → Λ × ℂ → ℂ} (hG : ∀ b, ∀ y ∈ (𝔛.fam b).B.neg ∪ (𝔛.fam b).B.pos, IsHolFam (G b y) τ₀) :
    ∃ (OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)) (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)
      (𝒞 : PieceCyls 𝔛 Γf S) (Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ), PieceDiscs 𝔛 D Γf Γf' ∧ DiscsRead 𝔛 D Γf G ∧ (∀ f, IsHolFam (Ec f) (τ₀, 0)) ∧ IsEndCoords Γf S Ec ∧
      ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps stdRho X 𝔛.fam R (fun b z q => G b z q + σ) τ₀,
        ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (𝔛.fam b).Y) (NodedSurface.sigma X.Y) (fun b => (𝔛.fam b).B.punct ∪ (NodedSurface.sigma (𝔛.fam b).Y).nodalPts) R, ∀ᶠ L in atTop, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
          ∀ hp : z.2 ∈ X.O, ∃ (hq : ∀ b, M.Q L b z ∈ (𝔛.fam b).O) (m : ℝ) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (M.Q L b z)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (M.Q L e.1 z)).S ℂ)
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
      ∀ hp : z.2 ∈ X.O, ∃ (hq : ∀ b, Q₀ b (L + σ / (2 * Real.pi)) z ∈ (𝔛.fam b).O) (m : ℝ) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (Q₀ b (L + σ / (2 * Real.pi)) z)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (Q₀ e.1 (L + σ / (2 * Real.pi)) z)).S ℂ)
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
      eventually_all.2 fun b => eventually_all.2 fun i => eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ (hcomp b i) (fun s hs h => hoff b i s hs (Or.inr h)) (R := 1 / 2 * Real.exp (-σ)) (by positivity)] with z a1 a2 a3 a4 a5 a6 a7 a8 a9 hp
    let q : ∀ b, (𝔛.fam b).Sp 0 := fun b => Q₀ b (L + σ / (2 * Real.pi)) z
    have M : 𝔛.IsMember Γf Γf' S Θ (L + σ / (2 * Real.pi)) z q := ⟨⟨fun b => (hO b).a z (a1 b), fun b => (hO b).v z (a1 b), fun b => (hO b).dom z (a1 b)⟩, fun b => (hO b).r z (a1 b), fun b y hy hyp => (hO b).glue z (a1 b) _ ((𝔛.𝓕' b).agrees_parO (q b)) y hy hyp⟩
    obtain ⟨φ, hφ, hφG⟩ := a6 q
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
    obtain ⟨hq, _, _, _, _, _, _, h1⟩ := h hp
    refine ⟨hq, fun d hd => ?_⟩
    obtain ⟨-, Dec, h2, h3, -⟩ := h1 d hd
    exact ⟨Dec, h2, h3⟩

variable (𝔛) in
/-- **The pieces exist**, for all families of coordinates at their free punctures: the maps `Q_L`, and the exact decompositions of the buildings `Ψ(p)`, `p` near the centre, into the members `Q_{L, b}(τ, p)`. -/
theorem PieceInput.hasPieceMaps [Finite K] [Nonempty Q] {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) : HasPieceMaps stdRho X 𝔛.fam R := by
  intro Λ _ _ _ G τ₀ hG
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := 𝔛.exists_pieceMaps hR hG
  exact h.mono fun σ ⟨M, _⟩ => ⟨M⟩

end SFT.Perturbation
