import SFT.Perturbation.DecompositionNear

/-!
# The glued surfaces are glued from the surfaces of the pieces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `PieceDiscs`: the changes of the coordinates at the nodal points and free punctures of `B`: the identity at the nodes inside the pieces and at the punctures of the trivial cylinders.
* `IsRawCharts`: charts `φ_e` of the members `β_b` at their free punctures with `φ_e = g/ρ`, `g` the given coordinate. `exists_rawCharts`: they exist.
* **`PieceInput.eventually_surfaceGluing`**: near `(τ₀, centre)` the surface of the member `p` of the chart is glued from the surfaces of the members `q_b` of the families of the pieces at their free punctures.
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
  /-- nothing is changed on the trivial cylinders -/
  cyl : ∀ x : RawEnd X.B, X.B.IsTrivialCyl x.pt → ∀ w : (∀ c, Λ × (X.𝓕.T.F c).𝔡.E), (∀ c, w c ∈ OΛ c) → ∀ z, rawMap Γf D w x z = z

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

/-- **The gluing exists near `(τ₀, centre)`**, for all small `ρ`. -/
theorem PieceInput.eventually_surfaceGluing [CompactSpace Q] [Finite K] (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ m, 0 < m → m ≤ 1 → ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center),
    ∀ (hp : z.2 ∈ X.O) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ φ, IsRawCharts Γf S ρ z q φ → Nonempty (SurfaceGluing Γf S ρ m z hp q φ) := by
  classical
  obtain ⟨r₀, hr₀, hhol⟩ := exists_holFun_raw (𝓕 := X.𝓕) S Γf Γf' h𝔇.isOpen h𝔇.inv X.v₀
  obtain ⟨rS, hrS, hrS'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  refine ⟨min 1 (min r₀ rS), lt_min one_pos (lt_min hr₀ hrS), min_le_left _ _, fun ρ hρ hρm m hm hm1 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρm.trans (min_le_left _ _)
  have hρr : ρ ≤ r₀ := hρm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρS : ρ ≤ rS := hρm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hrρ : 0 < 1 / 2 * ρ := mul_pos hh hρ
  have hrρ' : 1 / 2 * ρ ≤ ρ := by linarith
  obtain ⟨ι, l, up, ℓ, 𝒵, hcov, hCl, hCc, hg₁, hg₂, hK⟩ := LinearCyls.exists_cylData 𝔛.hC 𝔛.hR 𝔛.hI 𝔛.lin X.hB 𝔛.cover 𝔛.not_cyl
  obtain ⟨Z, hZ, hZN, hZr, htriv⟩ := 𝔛.eventually_trivial (S := S)
  have hB := X.hB
  filter_upwards [exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ h𝔇.inv hrρ (fun c => hrρ'.trans (hρS.trans (hrS' c))), hhol, 𝔛.eventually_intertwines (S := S), (tendsto_rawDef (S := S)).eventually 𝔛.jcyl, htriv,
    eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀, eventually_rawConst_lt (𝓕 := X.𝓕) S X.v₀ (mul_pos hm (pow_pos hρ 2)), eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀,
    eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ hZ.isCompact (fun y hy h => hZN y hy (Or.inr h)) hrρ] with z ⟨hO, Θr, G, hraw, hΘr⟩ a2 a3 a4 a5 a6 a7 a8 a9 a10 hp q hq φ hφ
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
  have hK' := hK g (fun x hx ζ => h𝔇.cyl x hx _ hO ζ) (rawConst S z) ρ hρ hρ1
  have hdomE : ∀ {y}, y ∈ (rawPairs X.B (rawConst S z)).dom (discsAt X.𝓕.𝔅 RawEnd.pt g) (1 / 2 * ρ) univ → Intertwines (sigmaACS jM) (X.glued z.2 hp).dom.j Θr y := fun {y} hy => by
    obtain ⟨c, y⟩ := y
    exact intertwines_of_piece (k' := jM) (hΘr c y hy)
  have hcurve : ∀ (γ : ℂ → (NodedSurface.sigma X.Y).S) (t : ℂ), X.B.IsTrivialCyl (γ t) ∧ HolCurve (NodedSurface.sigma X.Y).j γ t → HolCurve (sigmaACS jM) γ t := by
    rintro γ t ⟨h1, T, h2, h3⟩
    exact ⟨T, h2, fun v => (h3 v).trans (congrArg (fun A : E2 →L[ℝ] E2 => A (T v)) (a4 _ h1)).symm⟩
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
  obtain ⟨𝔓, Θ, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exists_partGluing 𝔛.hC 𝔛.hR 𝔛.hI (fun b => gluePar (q b).1) (fun b => (𝔛.𝓕' b).agrees_parO (q b)) (𝔅 := X.𝓕.𝔅) (g := g) (c := rawConst S z) 𝔛.inj hB 𝔛.hD
    (by
      rintro x hx ζ -
      obtain ⟨b, x', rfl⟩ := id hx
      obtain ⟨i, x, -, h2, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) hB x'.2
      have h3 : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl x') = .inl ⟨i, x⟩ := h2
      rw [h3] at hx ⊢
      exact h𝔇.inner i x hx _ (hO i) ζ)
    hgm (fun b c' x' i x h => PieceInput.rawConst_eq hq b c' x' i x h) hh (by norm_num) hρ hρ1 G (jM := jM) (fun p hp' => hdomE hp') (fun b y => a3 q hq b y)
    (fun x _ p hp' h => a2 x p hp' (h.trans_le (hrρ'.trans hρr))) hK' hcov hCl hCc (fun i hi t => hcurve _ t (hg₁ i hi t)) (fun i hi t => hcurve _ t (hg₂ i hi t))
    (J := CylJoined (X.glued z.2 hp).data) (cylJoined_equivalence _) (Pu := (X.glued z.2 hp).data.punct) (Tr := {t | (X.glued z.2 hp).data.IsTrivialCyl t}) (Nt := Θr '' Z)
    (fun t t' h1 h2 h3 h4 h5 => cylJoined_of_trivial hB' h1 h2 h3 h4 h5) hj₁ (fun t ht => a5 hp Θr hRaw t fun y hy h => Set.disjoint_left.1 ht h ⟨y, hy, rfl⟩)
    hjN hjF hDW hhW
  exact ⟨{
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
        rw [← hfr _ hx, ← hfr _ f.2]; exact h2 }⟩

end SFT.Perturbation
