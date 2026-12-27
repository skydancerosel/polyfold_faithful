import SFT.Perturbation.DecompositionRead
import SFT.Perturbation.CylinderGermFamily

/-!
# The glued surfaces are glued from the surfaces of the pieces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `PieceDiscs`: the changes of the coordinates at the nodal points and free punctures of `B`: the identity at the nodes inside the pieces, and germs for which the trivial cylinders are linear (`IsCylGerm`) at their punctures.
* `IsRawCharts`: charts `φ_e` of the members `β_b` at their free punctures with `φ_e = g/ρ`, `g` the given coordinate. `exists_rawCharts`: they exist.
* `SurfaceGluing.Carries`: the gluing carries the coordinates at the free punctures of the members which are not paired to coordinates `ζ exp E(…, ζ)` in the discs of the chart.
* `PieceCyls`: the trivial cylinders between the pieces with their parametrizations, as functions of `(τ, p)`; `PieceInput.exists_pieceCyls`: they exist. `SurfaceGluing.IsThrough`: the ends which are paired do not depend on `(τ, p)`, and in the discs `Θ` is given by the representatives `repAll`.
* **`PieceInput.eventually_surfaceGluing`**, `PieceInput.eventually_surfaceGluing_ends`: near `(τ₀, centre)` the surface of the member `p` of the chart is glued from the surfaces of the members `q_b` of the families of the pieces at their free punctures.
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

theorem _root_.SFT.IsDiscMap.lt_of {g : ℂ → ℂ} (h : IsDiscMap g) {z : ℂ} (hz : ‖g z‖ < 1) : ‖z‖ < 1 := by
  obtain ⟨z', h1, h2⟩ := h.onto _ hz
  rwa [← h.inj h2]

/-- A map on a disjoint union is holomorphic if it is holomorphic on the pieces. -/
theorem intertwines_of_piece {I : Type} [Finite I] {Z : I → NodalSurface 0} {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {k : AlmostComplexStructure E2 M} {f : (NodedSurface.sigma Z).S → M} {b : I} {p : (Z b).S}
    (h : Intertwines (k' b) k (fun p => f ⟨b, p⟩) p) : Intertwines (sigmaACS k') k f ⟨b, p⟩ := by
  obtain ⟨g, g1, g2⟩ := (isEmb_sigmaMk (Z := Z) b).inv p
  refine intertwines_sigma ?_ h
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q : (NodedSurface.sigma Z).S => f ⟨b, g q⟩) ⟨b, p⟩ := by
    have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => f ⟨b, p⟩) (g ⟨b, p⟩) := (g1 p).symm ▸ h.choose_spec.1.mdifferentiableAt
    exact h2.comp _ (g2.mdifferentiableAt (by simp))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isEmb_sigmaMk (Z := Z) b).emb.isOpen_range.mem_nhds ⟨p, rfl⟩]
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun y => f ⟨b, y⟩) (g1 y).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) {τ₀ : Λ} (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) 

/-- **The changes of the coordinates**: `D` at the nodal points and `Γf` at the free punctures. -/
structure PieceDiscs : Prop where
  isOpen : ∀ c, IsOpen (OΛ c)
  inv : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z
  /-- nothing is changed at the nodes inside the pieces -/
  inner : ∀ i (x : nodalPts (X.Y i)), (.inl ⟨i, x⟩ : RawEnd X.B) ∈ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI → ∀ w ∈ OΛ i, ∀ z, ((D i).Γ x).G (w, z) = z
  /-- at the punctures of the trivial cylinders the coordinates have germs for which the cylinders are linear -/
  cyl : ∃ G : ∀ c, (X.Y c).S → (X.𝓕.S.G c).𝔡.E × ℂ → ℂ, IsCylGerm X.𝓕 G ∧ ∃ r > 0, ∀ x : RawEnd X.B, X.B.IsTrivialCyl x.pt → ∀ w : (∀ c, Λ × (X.𝓕.T.F c).𝔡.E), (∀ c, w c ∈ OΛ c) → ∀ ζ : ℂ, ‖ζ‖ < r →
    rawMap Γf D w x ζ = ζ * Complex.exp (G x.pt.1 x.pt.2 ((w x.pt.1).2, ζ))

variable {𝔛 D Γf Γf'} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

variable (Γf) in
/-- **The charts of the members at their free punctures**: `φ_e = g/ρ` on `{|g| < ρ}`. -/
def IsRawCharts (ρ : ℝ) (z : Λ × X.Sp 0) (q : ∀ b, (𝔛.fam b).Sp 0) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ) : Prop :=
  ∀ b y (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt →
    ((𝔛.fam b).surf (q b)).IsHolChart (φ ⟨b, (𝔛.fam b).pr (q b) y⟩) ((𝔛.fam b).pr (q b) y) ∧
    (φ ⟨b, (𝔛.fam b).pr (q b) y⟩).source = {w | ∃ ζ, ‖rawMap Γf D (rawPar S z) x ζ‖ < ρ ∧ (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.free y hy).symm ζ) = w} ∧
    ∀ ζ, ‖rawMap Γf D (rawPar S z) x ζ‖ < ρ → φ ⟨b, (𝔛.fam b).pr (q b) y⟩ ((𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.free y hy).symm ζ)) = rawMap Γf D (rawPar S z) x ζ / ρ

/-- The free punctures of the members. -/
def rawFree (q : ∀ b, (𝔛.fam b).Sp 0) : Set (Σ b, ((𝔛.fam b).surf (q b)).S) := {w | ∃ b, ∃ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, w = ⟨b, (𝔛.fam b).pr (q b) y⟩}

variable (Γf) in
/-- **The surface of `p` is glued from the surfaces of the members `q_b`.** `Θr` is the map from the surface of `B`, and `Θ` the gluing; `m` bounds the constants. -/
structure SurfaceGluing (ρ m : ℝ) (z : Λ × X.Sp 0) (hp : z.2 ∈ X.O) (q : ∀ b, (𝔛.fam b).Sp 0) (φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ) where
  Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S
  raw : IsRaw S z hp Θr
  /-- the surface of `p` is glued from the surface of `B` -/
  rawGluing : IsEndGluing (1 / 2 * ρ) univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θr univ
  𝔓 : EndPairs (Σ b, ((𝔛.fam b).surf (q b)).S)
  Θ : (Σ b, ((𝔛.fam b).surf (q b)).S) → (X.glued z.2 hp).dom.S
  R : Set (X.glued z.2 hp).dom.S
  ends : 𝔓.A ⊆ rawFree q
  discs : (endDiscs φ).IsDiscs univ (rawFree q)
  gluing : IsEndGluing (1 / 2) univ (endDiscs φ) 𝔓 Θ R
  rest : ∀ t ∉ R, (X.glued z.2 hp).data.IsTrivialCyl t
  small : ∀ w, ‖𝔓.c w‖ ≤ m
  eq : ∀ b y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ → (⟨b, (𝔛.fam b).pr (q b) y⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ 𝔓.dom (endDiscs φ) (1 / 2) univ ∧ Θ ⟨b, (𝔛.fam b).pr (q b) y⟩ = Θr (𝔛.e b y)
  hol : ∀ b ζ, (⟨b, ζ⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ 𝔓.dom (endDiscs φ) (1 / 2) univ → Intertwines ((𝔛.fam b).surf (q b)).j (X.glued z.2 hp).dom.j (fun ζ => Θ ⟨b, ζ⟩) ζ
  joined : ∀ w ∈ 𝔓.A, 𝔓.c w = 0 → Θ w ∈ (X.glued z.2 hp).data.punct ∧ CylJoined (X.glued z.2 hp).data (Θ w) (Θ (𝔓.σ w))
  free : ∀ w ∈ rawFree q, w ∉ 𝔓.A → Θ w ∈ (X.glued z.2 hp).data.punct ∧ ∃ x ∈ X.B.neg ∪ X.B.pos, CylJoined (X.glued z.2 hp).data (Θ w) (X.pr z.2 x)
  exists_free : ∀ x ∈ X.B.neg ∪ X.B.pos, (∃ w ∈ rawFree q, w ∉ 𝔓.A ∧ CylJoined (X.glued z.2 hp).data (Θ w) (X.pr z.2 x)) ∨ ∃ x' ∈ X.B.neg ∪ X.B.pos, x' ≠ x ∧ CylJoined (X.glued z.2 hp).data (X.pr z.2 x) (X.pr z.2 x')

/-- **The coordinate at the free puncture `f` of the chart** at the parameter `z = (τ, p)`, as a function of the coordinate of the disc: `ζ exp E((τ, (a, v)), ζ)`. -/
def endExpr (Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ) (z : Λ × X.Sp 0) (f : FreePunct X.B) (ζ : ℂ) : ℂ := ζ * Complex.exp (Ec f (splitPar X.𝓕 f.1.1 z, ζ))

/-- **`Θ` carries the coordinates at the ends which are not paired**: if such an end `w` is mapped to the free puncture `[f]`, then the coordinate `endExpr` at `[f]`, composed with `Θ`, is a multiple of the coordinate `φ_w`. -/
def SurfaceGluing.Carries {ρ m : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {q : ∀ b, (𝔛.fam b).Sp 0} {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ} (SG : SurfaceGluing Γf S ρ m z hp q φ)
    (Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ) : Prop :=
  ∀ f : FreePunct X.B, IsCoord (endExpr Ec z f) ∧ ∀ w ∈ rawFree q, w ∉ SG.𝔓.A → SG.Θ w = X.pr z.2 f.1 → ∀ e : (∀ ζ : (surf X z.2).S, DiscAt (surf X z.2) ζ), Reads X z.2 f.2 e (endExpr Ec z f) →
    ∃ h : CoordAt (surf X z.2) (X.pr z.2 f.1), e (X.pr z.2 f.1) = DiscAt.mk h ∧ ∃ κ : ℂ, ∀ᶠ ζ in 𝓝 w, h.1 (SG.Θ ζ) = κ * (endDiscs φ).h w ζ

variable (Γf) in
/-- **`ζ exp E_f(z, ζ)` is the coordinate `h_f` at the free puncture `f`**, in the disc of the chart, for `z` near `(τ₀, centre)`. -/
def IsEndCoords (Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ) : Prop :=
  ∀ f : FreePunct X.B, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), IsCoord (endExpr Ec z f) ∧ ∀ (hp : z.2 ∈ X.O) (Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θr →
    ∀ e : (∀ ζ : (surf X z.2).S, DiscAt (surf X z.2) ζ), Reads X z.2 f.2 e (endExpr Ec z f) → ∃ h : CoordAt (surf X z.2) (X.pr z.2 f.1), e (X.pr z.2 f.1) = DiscAt.mk h ∧ ∀ᶠ y in 𝓝 f.1, h.1 (Θr y) = rawMap Γf D (rawPar S z) (.inr f) (X.𝓕.𝔅.free f.1 f.2 y)

variable (𝔛 Γf) in
/-- **The trivial cylinders between the pieces**: the components `C_i` which contain no points of the pieces, with their ends, and parametrizations `g₁`, `g₂` from both ends which are holomorphic for the structures `j(z)`, `z = (τ, p)`. Only `g₁`, `g₂` depend on `z`. -/
structure PieceCyls where
  ι : Type
  l : List ι
  up : RawEnd X.B → Prop
  ℓ : RawEnd X.B → ℤ
  C : ι → Set (NodedSurface.sigma X.Y).S
  e₁ : ι → RawEnd X.B
  e₂ : ι → RawEnd X.B
  s : ι → ℂ
  g₁ : Λ × X.Sp 0 → ι → ℂ → (NodedSurface.sigma X.Y).S
  g₂ : Λ × X.Sp 0 → ι → ℂ → (NodedSurface.sigma X.Y).S
  ρ₀ : ℝ
  ρ₀_pos : 0 < ρ₀
  cover : (⋃ i ∈ l, C i) = {y | ∀ b, y ∉ range (𝔛.e b)}
  clopen : ∀ i ∈ l, IsClopen (C i)
  preconn : ∀ i ∈ l, IsPreconnected (C i)
  cont₁ : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ i ∈ l, ∀ t, ContinuousAt (fun q : (Λ × X.Sp 0) × ℂ => g₁ q.1 i q.2) (z, t)
  cont₂ : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ i ∈ l, ∀ t, ContinuousAt (fun q : (Λ × X.Sp 0) × ℂ => g₂ q.1 i q.2) (z, t)
  hol₁ : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ i ∈ l, ∀ t, HolCurve (sigmaACS fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2) (g₁ z i) t
  hol₂ : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ i ∈ l, ∀ t, HolCurve (sigmaACS fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2) (g₂ z i) t
  hyp : ∀ᶠ z in 𝓝 (τ₀, X.center), ∀ (c : ∀ i, (X.Y i).nodes → ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
    CylHypFree univ ((rawDiscs S Γf z).scale ρ) (((rawPairs X.B c).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) (range Sum.inr) ⟨C, e₁, e₂, g₁ z, g₂ z, fun i => s i / ρ⟩ up ℓ l

/-- The cylinders for the discs of radius `ρ`. -/
def PieceCyls.cyl (𝒞 : PieceCyls 𝔛 Γf S) (z : Λ × X.Sp 0) (ρ : ℝ) : CylFamily (NodedSurface.sigma X.Y).S (RawEnd X.B) 𝒞.ι := ⟨𝒞.C, 𝒞.e₁, 𝒞.e₂, 𝒞.g₁ z, 𝒞.g₂ z, fun i => 𝒞.s i / ρ⟩

/-- **The ends of the pieces which are paired**; the constants do not enter. -/
def PieceCyls.paired (𝒞 : PieceCyls 𝔛 Γf S) : Set (RawEnd X.B) := ((rawPairs X.B fun _ _ => 0).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).paired (𝒞.cyl S (τ₀, X.center) 1) (range Sum.inr) 𝒞.l

/-- **The gluing in the discs at the ends of the pieces**: the pairs are those of `𝒞.paired`, and `Θ(q)` is the image under `Θr` of the representative `repAll(q)`, a point of the domain of `Θr`. -/
def SurfaceGluing.IsThrough {ρ m : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {q : ∀ b, (𝔛.fam b).Sp 0} {φ : ∀ e : Σ b, ((𝔛.fam b).surf (q b)).S, OpenPartialHomeomorph ((𝔛.fam e.1).surf (q e.1)).S ℂ} (SG : SurfaceGluing Γf S ρ m z hp q φ) (𝒞 : PieceCyls 𝔛 Γf S) : Prop :=
  (∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y = x.pt → ((⟨b, (𝔛.fam b).pr (q b) y⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ SG.𝔓.A ↔ x ∈ 𝒞.paired)) ∧
  ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y = x.pt → ∀ q', 𝔛.e b q' ∈ ((rawDiscs S Γf z).scale ρ).D x → (⟨b, (𝔛.fam b).pr (q b) q'⟩ : Σ b, ((𝔛.fam b).surf (q b)).S) ∈ SG.𝔓.dom (endDiscs φ) (1 / 2) univ →
    ∃ p' ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ, repAll ((((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)).plus (range Sum.inr)) ((rawDiscs S Γf z).scale ρ).plus (1 / 2) (𝒞.cyl S z ρ).plus 𝒞.l (Sum.inl (𝔛.e b q')) = Sum.inl p' ∧
      SG.Θ ⟨b, (𝔛.fam b).pr (q b) q'⟩ = SG.Θr p'

/-- The parameters of the changes of the coordinates lie in their domains. -/
theorem eventually_rawPar_mem [CompactSpace Q] : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ c, rawPar S z c ∈ OΛ c :=
  eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (Λ := Λ) X.v₀ c).eventually ((S c).mem.mono fun _ h => h.1)

/-- The parameters of the complex structures depend continuously on `z = (τ, p)` near the centre. -/
theorem eventually_continuousAt_rawDef [CompactSpace Q] : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ContinuousAt (fun z : Λ × X.Sp 0 => (fun c => (rawPar S z c).2 : X.𝓕.DefPar)) z := by
  have h1 : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), z.2.1 ∈ glueOpen X.hB := ((continuous_fst.comp continuous_snd).tendsto (τ₀, X.center)).eventually ((isOpen_glueOpen X.hB).mem_nhds (center_glueReg (𝓕 := X.𝓕) X.v₀).mem)
  filter_upwards [h1, eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (Λ := Λ) (τ₀ := τ₀) X.v₀ c).eventually (S c).smooth] with z h2 h3
  exact continuousAt_pi.2 fun c => ContinuousAt.comp (g := fun y => (S c).v y) (f := splitPar X.𝓕 c) (contDiffAt_snd.comp _ (h3 c)).continuousAt (continuousAt_splitPar (𝓕 := X.𝓕) (τ₀ := z.1) (p₀ := z.2) h2)

/-- **The trivial cylinders exist**, for the coordinates of `PieceDiscs`. -/
theorem PieceInput.exists_pieceCyls [CompactSpace Q] [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : Nonempty (PieceCyls 𝔛 Γf S) := by
  obtain ⟨G, hG, r, hr, hcyl⟩ := h𝔇.cyl
  obtain ⟨ι, _, l, up, ℓ, e₁, e₂, g₁, g₂, hp, hcov, hcg, hK⟩ := hG.exists_cylData (hC := 𝔛.hC) (hR := 𝔛.hR) (hI := 𝔛.hI) X.hB 𝔛.cover 𝔛.not_cyl
  obtain ⟨ρ₀, hρ₀, hK⟩ := hK r hr
  have tv := tendsto_rawDef (S := S)
  have hloc : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hcg' := tv.eventually hcg
  have hpar : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ t : ℂ, ContinuousAt (fun q : (Λ × X.Sp 0) × ℂ => ((fun c => (rawPar S q.1 c).2, q.2) : X.𝓕.DefPar × ℂ)) (z, t) := (eventually_continuousAt_rawDef S).mono fun z h t =>
    ContinuousAt.prodMk (ContinuousAt.comp (g := fun z : Λ × X.Sp 0 => (fun c => (rawPar S z c).2 : X.𝓕.DefPar)) (f := Prod.fst) (x := (z, t)) h continuousAt_fst) continuousAt_snd
  exact ⟨{
    ι := ι, l := l, up := up, ℓ := ℓ, C := fun i => connectedComponent (e₁ i).pt, e₁ := e₁, e₂ := e₂, s := fun _ => 1, g₁ := fun z => g₁ fun c => (rawPar S z c).2, g₂ := fun z => g₂ fun c => (rawPar S z c).2, ρ₀ := ρ₀, ρ₀_pos := hρ₀, cover := hcov
    clopen := fun i _ => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, preconn := fun i _ => isPreconnected_connectedComponent
    cont₁ := (hcg'.and hpar).mono fun z h i _ t => ContinuousAt.comp (g := fun q : X.𝓕.DefPar × ℂ => g₁ q.1 i q.2) (f := fun q : (Λ × X.Sp 0) × ℂ => (fun c => (rawPar S q.1 c).2, q.2)) (x := (z, t))
      (h.1 i t).1.2.2 (h.2 t)
    cont₂ := (hcg'.and hpar).mono fun z h i _ t => ContinuousAt.comp (g := fun q : X.𝓕.DefPar × ℂ => g₂ q.1 i q.2) (f := fun q : (Λ × X.Sp 0) × ℂ => (fun c => (rawPar S q.1 c).2, q.2)) (x := (z, t))
      (h.1 i t).2.2.2 (h.2 t)
    hol₁ := hcg'.mono fun z h i _ t => (h i t).1.2.1
    hol₂ := hcg'.mono fun z h i _ t => (h i t).2.2.1
    hyp := by
      filter_upwards [tv.eventually hK, eventually_rawPar_mem S] with z h hO c ρ hρ hρ'
      have h1 := h (rawMap Γf D (rawPar S z)) (fun x hx => ⟨isDiscMap_raw Γf Γf' hO h𝔇.inv x, fun ζ hζ => hcyl x hx _ hO ζ hζ⟩) c ρ hρ hρ'
      simp only [one_div]
      exact h1 }⟩

/-- Every coordinate is given by a family of classes. -/
theorem exists_reads_of {p : X.Sp 0} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.neg ∪ X.B.pos) {k : ℂ → ℂ} (hk : IsCoord k) : ∃ e : (∀ ζ : (surf X p).S, DiscAt (surf X p) ζ), Reads X p hy e k := by
  classical
  obtain ⟨d, hd⟩ := exists_disc (p := p) hy hk
  exact ⟨Function.update (fun _ => DiscAt.mk (Classical.arbitrary _)) _ d, hd _ (Function.update_self _ _ _)⟩

/-- **The gluing exists near `(τ₀, centre)`**, for all small `ρ`, carries the coordinates at the ends, and is given by representatives in the discs. -/
theorem PieceInput.eventually_surfaceGluing_ends [CompactSpace Q] [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (𝒞 : PieceCyls 𝔛 Γf S) : ∃ Ec : ∀ f : FreePunct X.B, (Λ × (X.𝓕.T.F f.1.1).Param) × ℂ → ℂ, (∀ f, IsHolFam (Ec f) (τ₀, 0)) ∧ IsEndCoords Γf S Ec ∧
    ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ m, 0 < m → m ≤ 1 → ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
      ∀ (hp : z.2 ∈ X.O) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ φ, IsRawCharts Γf S ρ z q φ → ∃ SG : SurfaceGluing Γf S ρ m z hp q φ, SG.Carries S Ec ∧ SG.IsThrough S 𝒞 := by
  classical
  have hfF : Finite (FreePunct X.B) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  choose Ec hE1 hE2 using fun f : FreePunct X.B => exists_endCoord (Γf := Γf) S h𝔇.isOpen f
  refine ⟨Ec, hE1, hE2, ?_⟩
  obtain ⟨r₀, hr₀, hhol⟩ := exists_holFun_raw (𝓕 := X.𝓕) S Γf Γf' h𝔇.isOpen h𝔇.inv X.v₀
  obtain ⟨rS, hrS, hrS'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  refine ⟨min 1 (min r₀ (min rS 𝒞.ρ₀)), lt_min one_pos (lt_min hr₀ (lt_min hrS 𝒞.ρ₀_pos)), min_le_left _ _, fun ρ hρ hρm m hm hm1 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρm.trans (min_le_left _ _)
  have hρr : ρ ≤ r₀ := hρm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρS : ρ ≤ rS := hρm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ𝒞 : ρ ≤ 𝒞.ρ₀ := hρm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hrρ : 0 < 1 / 2 * ρ := mul_pos hh hρ
  have hrρ' : 1 / 2 * ρ ≤ ρ := by linarith
  obtain ⟨Z, hZ, hZN, hZr, htriv⟩ := 𝔛.eventually_trivial (S := S)
  have hB := X.hB
  filter_upwards [eventually_all.2 hE2, exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ h𝔇.inv hrρ (fun c => hrρ'.trans (hρS.trans (hrS' c))), hhol, 𝔛.eventually_intertwines (S := S), (𝒞.hol₁.and 𝒞.hol₂).and 𝒞.hyp, htriv,
    eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀, eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (mul_pos hm (pow_pos hρ 2)), eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀,
    eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ hZ.isCompact (fun y hy h => hZN y hy (Or.inr h)) hrρ] with z hEz ⟨hO, Θr, G, hraw, hΘr⟩ a2 a3 ⟨⟨hg₁, hg₂⟩, hK⟩ a5 a6 a7 a8 a9 a10 hp q hq φ hφ
  let g : RawEnd X.B → ℂ → ℂ := rawMap Γf D (rawPar S z)
  let jM : ∀ c, AlmostComplexStructure E2 (X.Y c).S := fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2
  have hgm : ∀ x, IsDiscMap (g x) := isDiscMap_raw Γf Γf' hO h𝔇.inv
  have hRaw : IsRaw S z hp Θr := fun y q' h => h.eq S hraw
  have hB' := ChartData.isBuilding hp
  -- the free punctures
  have hfr : ∀ x ∈ X.B.neg ∪ X.B.pos, Θr x = X.pr z.2 x := fun x hx => hRaw _ _ (a8 x (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  have hfrd : ∀ x ∈ X.B.neg ∪ X.B.pos, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) := fun x hx => MultiDisks.core_subset_dom (CenterFam.free_mem_core (A := X.toFam) hx z.2)
  have hnd : ∀ i (x : nodalPts (X.Y i)), rawConst S z i (nodeOf x) = 0 → Θr ⟨i, x.1⟩ = X.pr z.2 ⟨i, x.1⟩ := fun i x h => hRaw _ _ (a9 i x ((a6 i x).1 h))
  have : Nonempty (PartSurf (fun b => (𝔛.𝓕' b).𝔅) (fun b => gluePar (q b).1) (fun b => (𝔛.𝓕' b).agrees_parO (q b))) := by
    obtain ⟨x, -, hx⟩ := hB.nontrivial 0 (Nat.zero_le _)
    obtain ⟨b₀, y₀, -⟩ := mem_iUnion.1 (𝔛.cover x hx)
    exact ⟨⟨b₀, (𝔛.fam b₀).pr (q b₀) y₀⟩⟩
  -- the charts
  have hraw1 : ∀ b y (hy : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → ∀ ζ : ℂ, ‖ζ‖ < 1 → 𝔛.e b (((𝔛.𝓕' b).𝔅.free y hy).symm ζ) = (X.𝓕.𝔅.chart x.pt).symm ζ := fun b y hy x hx ζ hζ => by
    have h1 := 𝔛.hD b y (Or.inl (mem_punct_of_free hy)) ζ (mem_closedBall_zero_iff.2 hζ.le)
    rw [chart_free hy, hx] at h1; exact h1
  have hDW : ∀ b y (_ : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → (endDiscs φ).D ⟨b, (𝔛.fam b).pr (q b) y⟩ = {w | ∃ q', w = ⟨b, (𝔛.fam b).pr (q b) q'⟩ ∧ 𝔛.e b q' ∈ (discsAt X.𝓕.𝔅 RawEnd.pt g).D x ∧ ‖(discsAt X.𝓕.𝔅 RawEnd.pt g).h x (𝔛.e b q')‖ < ρ} := fun b y hy x hx => by
    obtain ⟨-, h1, h2⟩ := hφ b y hy x hx
    ext w
    constructor
    · rintro ⟨w', ⟨h3, h4⟩, rfl⟩
      rw [h1] at h3
      obtain ⟨ζ, h5, rfl⟩ := h3
      have h6 := (hgm x).lt_of (h5.trans_le hρ1)
      refine ⟨_, rfl, (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, h6, (hraw1 b y hy x hx ζ h6).symm⟩, ?_⟩
      rw [hraw1 b y hy x hx ζ h6, discsAt_h RawEnd.pt_mem h6.le]; exact h5
    · rintro ⟨q', rfl, h3, h4⟩
      obtain ⟨ζ, h5, h6⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h3
      rw [← h6, discsAt_h RawEnd.pt_mem h5.le] at h4
      obtain rfl : ((𝔛.𝓕' b).𝔅.free y hy).symm ζ = q' := (𝔛.hR b).emb.injective ((hraw1 b y hy x hx ζ h5).trans h6)
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · change _ ∈ (φ ⟨b, (𝔛.fam b).pr (q b) y⟩).source
        rw [h1]; exact ⟨ζ, h4, rfl⟩
      · change ‖φ ⟨b, (𝔛.fam b).pr (q b) y⟩ _‖ < 1
        rw [h2 ζ h4, norm_div_real hρ, div_lt_one hρ]; exact h4
  have hhW : ∀ b y (_ : y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) (x : RawEnd X.B), 𝔛.e b y = x.pt → ∀ q', 𝔛.e b q' ∈ (discsAt X.𝓕.𝔅 RawEnd.pt g).D x → ‖(discsAt X.𝓕.𝔅 RawEnd.pt g).h x (𝔛.e b q')‖ < ρ →
      (endDiscs φ).h ⟨b, (𝔛.fam b).pr (q b) y⟩ ⟨b, (𝔛.fam b).pr (q b) q'⟩ = (discsAt X.𝓕.𝔅 RawEnd.pt g).h x (𝔛.e b q') / ρ := fun b y hy x hx q' h3 h4 => by
    obtain ⟨-, h1, h2⟩ := hφ b y hy x hx
    obtain ⟨ζ, h5, h6⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h3
    rw [← h6, discsAt_h RawEnd.pt_mem h5.le] at h4 ⊢
    obtain rfl : ((𝔛.𝓕' b).𝔅.free y hy).symm ζ = q' := (𝔛.hR b).emb.injective ((hraw1 b y hy x hx ζ h5).trans h6)
    exact (endDiscs_h φ ⟨b, (𝔛.fam b).pr (q b) y⟩ _).trans (h2 ζ h4)
  have hK' := hK (rawConst S z) ρ hρ hρ𝒞
  have hdomE : ∀ {y}, y ∈ (rawPairs X.B (rawConst S z)).dom (discsAt X.𝓕.𝔅 RawEnd.pt g) (1 / 2 * ρ) univ → Intertwines (sigmaACS jM) (X.glued z.2 hp).dom.j Θr y := fun {y} hy => by
    obtain ⟨c, y⟩ := y
    exact intertwines_of_piece (k' := jM) (hΘr c y hy)
  have hpu : ∀ {x}, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) → x ∈ X.B.punct → X.pr z.2 x ∈ (X.glued z.2 hp).data.punct := fun {x} h1 h2 => (pr_mem_punct hp h1).2 h2
  have hj₁ : ∀ i (x : nodalPts (X.Y i)), (.inl ⟨i, x⟩ : RawEnd X.B) ∉ innerEnds 𝔛.hC 𝔛.hR 𝔛.hI → rawConst S z i (nodeOf x) = 0 → Θr ⟨i, x.1⟩ ∈ (X.glued z.2 hp).data.punct ∧ CylJoined (X.glued z.2 hp).data (Θr ⟨i, x.1⟩) (Θr ⟨i, (partner x).1⟩) := fun i x hx h0 => by
    have h1 : (gluePar z.2.1).at' (⟨i, x.1⟩ : (NodedSurface.sigma X.Y).S) = 0 := (MultiPar.at_mk _ x).trans ((a6 i x).1 h0)
    have h0' : rawConst S z i (nodeOf (partner x)) = 0 := (congrArg (rawConst S z i) (nodeOf_partner x)).trans h0
    have h1' : (gluePar z.2.1).at' (⟨i, (partner x).1⟩ : (NodedSurface.sigma X.Y).S) = 0 := (MultiPar.at_mk _ (partner x)).trans ((a6 i _).1 h0')
    rw [hnd i x h0, hnd i (partner x) h0']
    refine ⟨hpu (MultiDisks.core_subset_dom (MultiDisks.mem_core_of_at (mem_nodalPts_sigma.2 x.2) h1)) (mem_punct_of_notMem_inner 𝔛.hC 𝔛.hR 𝔛.hI hB 𝔛.cover hx), ?_⟩
    rcases iface_of_notMem_inner 𝔛.hC 𝔛.hR 𝔛.hI hB 𝔛.cover hx with h | h
    · exact CylJoined.of_iface (iface_glued hp h h1)
    · exact (CylJoined.of_iface (iface_glued hp h h1')).symm
  have hjN : ∀ t ∈ Θr '' Z, ∃ b y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (discsAt X.𝓕.𝔅 RawEnd.pt g) (1 / 2 * ρ) univ ∧ Θr (𝔛.e b y) = t := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨b, y', rfl⟩ := mem_iUnion.1 (hZr y hy)
    exact ⟨b, y', a10 _ hy, rfl⟩
  have hjF : ∀ f : FreePunct X.B, Θr f.1 ∈ (X.glued z.2 hp).data.punct := fun f => by rw [hfr _ f.2]; exact hpu (hfrd _ f.2) f.mem_punct
  -- the coordinates at the free punctures
  choose e₀ he₀ using fun f : FreePunct X.B => exists_reads_of (p := z.2) f.2 (hEz f).1
  choose h₀ hh₀ hh₁ using fun f : FreePunct X.B => (hEz f).2 hp Θr hRaw (e₀ f) (he₀ f)
  obtain ⟨𝔓, Θ, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := exists_partGluing 𝔛.hC 𝔛.hR 𝔛.hI (fun b => gluePar (q b).1) (fun b => (𝔛.𝓕' b).agrees_parO (q b)) (𝔅 := X.𝓕.𝔅) (g := g) (c := rawConst S z) 𝔛.inj hB 𝔛.hD
    (by
      rintro x hx ζ -
      obtain ⟨b, x', rfl⟩ := id hx
      obtain ⟨i, x, -, h2, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) hB x'.2
      have h3 : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨i, x⟩ := h2
      rw [h3] at hx ⊢
      exact h𝔇.inner i x hx _ (hO i) ζ)
    hgm (fun b c' x' i x h => PieceInput.rawConst_eq hq b c' x' i x h) hh (by norm_num) hρ hρ1 G (jM := jM) (fun p hp' => hdomE hp') (fun b y => a3 q hq b y)
    (fun x _ p hp' h => a2 x p hp' (h.trans_le (hrρ'.trans hρr))) (𝒵 := 𝒞.cyl S z ρ) hK' 𝒞.cover 𝒞.clopen 𝒞.preconn hg₁ hg₂
    (J := CylJoined (X.glued z.2 hp).data) (cylJoined_equivalence _) (Pu := (X.glued z.2 hp).data.punct) (Tr := {t | (X.glued z.2 hp).data.IsTrivialCyl t}) (Nt := Θr '' Z)
    (fun t t' h1 h2 h3 h4 h5 => cylJoined_of_trivial hB' h1 h2 h3 h4 h5) hj₁ (fun t ht => a5 hp Θr hRaw t fun y hy h => Set.disjoint_left.1 ht h ⟨y, hy, rfl⟩)
    hjN hjF hDW hhW (Ω := fun f t => (h₀ f).1 t / ρ) (fun f => by
      filter_upwards [hh₁ f] with p hp'
      rw [hp', ← chart_free f.2]; rfl)
  refine ⟨{
    Θr := Θr
    raw := hRaw
    rawGluing := G
    𝔓 := 𝔓
    Θ := Θ
    R := R
    ends := c1
    discs := c2
    gluing := c3
    rest := c4
    small := c5 m hm.le hm1 fun i x => (a7 i x).le
    eq := c6
    hol := c7
    joined := c8
    free := fun w hw hA => by
      obtain ⟨h1, f, h2⟩ := c9 w hw hA
      exact ⟨h1, f.1, f.2, hfr _ f.2 ▸ h2⟩
    exists_free := fun x hx => by
      rcases c10 ⟨x, hx⟩ with ⟨w, h1, h2, h3⟩ | ⟨f, h1, h2⟩
      · exact Or.inl ⟨w, h1, h2, hfr _ hx ▸ h3⟩
      · refine Or.inr ⟨f.1, f.2, fun h => h1 (Subtype.ext h), ?_⟩
        rw [← hfr _ hx, ← hfr _ f.2]; exact h2 }, fun f => ⟨(hEz f).1, fun w hw hA hf e he => ?_⟩, fun b y hy x hx => (c12 b y hy x hx).trans ?_, c13⟩
  · obtain ⟨κ, hκ⟩ := c11 w hw hA f (hf.trans (hfr _ f.2).symm)
    refine ⟨h₀ f, (he.unique (he₀ f) ⟨1, one_ne_zero, Eventually.of_forall fun ζ => (one_mul _).symm⟩).trans (hh₀ f), ρ * κ, hκ.mono fun ζ hζ => ?_⟩
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    rw [mul_assoc, ← hζ, mul_div_cancel₀ _ hρC]
  · exact iff_of_eq (congrArg (x ∈ ·) (EndPairs.paired_congr (𝒵 := 𝒞.cyl S z ρ) (𝒵' := 𝒞.cyl S (τ₀, X.center) 1) (𝔓 := ((rawPairs X.B (rawConst S z)).scaleBy ρ).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) (𝔓' := (rawPairs X.B fun _ _ => 0).without (innerEnds 𝔛.hC 𝔛.hR 𝔛.hI)) rfl rfl rfl rfl _ _))

/-- **The gluing exists near `(τ₀, centre)`**, for all small `ρ`. -/
theorem PieceInput.eventually_surfaceGluing [CompactSpace Q] [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ m, 0 < m → m ≤ 1 → ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
    ∀ (hp : z.2 ∈ X.O) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ φ, IsRawCharts Γf S ρ z q φ → Nonempty (SurfaceGluing Γf S ρ m z hp q φ) := by
  obtain ⟨_, _, _, ρ₀, h1, h2, h3⟩ := PieceInput.eventually_surfaceGluing_ends S h𝔇 (PieceInput.exists_pieceCyls S h𝔇).some
  refine ⟨ρ₀, h1, h2, fun ρ a1 a2 m a3 a4 => (h3 ρ a1 a2 m a3 a4).mono fun z h hp q hq φ hφ => ?_⟩
  obtain ⟨SG, -⟩ := h hp q hq φ hφ
  exact ⟨SG⟩

end SFT.Perturbation
