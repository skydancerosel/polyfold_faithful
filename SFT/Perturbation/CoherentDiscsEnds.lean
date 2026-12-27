import SFT.Perturbation.CoherentDiscsLocal
import SFT.Perturbation.CollarExistsNest
import SFT.Perturbation.DecompositionCoherent

/-!
# The coordinates at the free punctures of the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.C5.

`PieceMaps` gives the pieces of the members `Ψ(x)` of a chart and the gluing maps, for the coordinates `ζ exp G(τ, ζ)` at the free punctures of the pieces. It does not say how the images of these coordinates at the free punctures of `Ψ(x)` depend on `(τ, x)`.

* `PieceMaps.HasEnds`, **`HasPieceEnds`**, a statement: these images are `ζ exp E_z(m((ã, v), τ, ũ), ζ)` in the discs of the chart, with smooth `E_z`, holomorphic in `ζ`, and `m` with `LevelSmoothOn`; on the trivial cylinders of `Ψ(x)` they are the coordinates `w`. It is a hypothesis here. The only example which is proved is one piece without free punctures (`hasPieceEnds_refl`).
* **`exists_localDiscs`**, `hasLocalDiscs_of_hasPieceEnds`: with the parameters `τ = lam((ã, v), ũ)` of the discs `d_b` this gives the local forms `HasLocalDiscs`.
* **`coherentDiscsNear_of_hasPieceEnds`**, `coherentDiscsExist_of_hasPieceEnds`: so the coherent fields of discs exist, if the decompositions near the identity are unique and depend continuously on the building, and the members of the charts of the pieces are straightened.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Coordinates on one member -/

/-- **Coordinates with given expressions `k_z`** in the discs of the chart at all free punctures `z`. -/
theorem exists_ptDiscs {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (k : (NodedSurface.sigma X.Y).S → ℂ → ℂ) : ∃ e : PtDiscs (X.glued p hp), ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), IsCoord (k z) → Reads X p hz e (k z) := by
  classical
  have h1 : ∀ z : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S), ∃ c : DiscAt (surf X p) (X.pr p z.1), ∀ D : ∀ ζ : (surf X p).S, DiscAt (surf X p) ζ, D (X.pr p z.1) = c → IsCoord (k z.1) → Reads X p z.2 D (k z.1) := fun z => by
    by_cases h : IsCoord (k z.1)
    · obtain ⟨c, hc⟩ := exists_disc (p := p) z.2 h
      exact ⟨c, fun D hD _ => hc D hD⟩
    · exact ⟨DiscAt.mk (Classical.arbitrary _), fun _ _ h' => absurd h' h⟩
  choose c hc using h1
  have h2 : ∀ ζ : (surf X p).S, ∃ a : DiscAt (surf X p) ζ, ∀ (z : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S)) (h : X.pr p z.1 = ζ), a = h ▸ c z := fun ζ => by
    by_cases h : ∃ z : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S), X.pr p z.1 = ζ
    · obtain ⟨z₀, rfl⟩ := h
      refine ⟨c z₀, fun z hz => ?_⟩
      obtain rfl : z = z₀ := Subtype.ext (pr_free_injective z.2 z₀.2 hz)
      rfl
    · exact ⟨DiscAt.mk (Classical.arbitrary _), fun z hz => absurd ⟨z, hz⟩ h⟩
  choose e he using h2
  exact ⟨e, fun z hz hk => hc ⟨z, hz⟩ e (he _ ⟨z, hz⟩ rfl) hk⟩

variable [HasProperEmbedding E Q] [CompactSpace Q]

/-! ## 2. The statement -/

/-- **The coordinates at the free punctures of the glued members**, a statement on the pieces `M`. For every test and all large `L` there are functions `m(((ã, v), τ), ũ) ∈ ℝ^k` with `LevelSmoothOn` for a compact part of the core, and `E_z(m, ζ)`, smooth and holomorphic in `ζ`, for the free punctures `z` of the centre. For `(τ, x)` near `(τ₀, centre)` there is a decomposition of `Ψ(x)` as in `PieceMaps.decomposition` with the following properties: `Θ` carries the coordinates of the pieces at the ends which are not paired to the classes of `ζ exp E_z(m, ζ)` in the discs of the chart, and these are the coordinates `w` on the trivial cylinders of `Ψ(x)`.

The functions may depend on the test and on `L`.

*What is open.* The statement is expected if `j(v) = j` on the trivial cylinders of the centre and the discs there are linear. In general a trivial cylinder of `Ψ(x)` can be glued from several cylinders of the centre; that its coordinate `w` depends smoothly on `(a, v)` also at `a = 0` is part of
the hypothesis and is not proved. No example with free punctures is proved. -/
def PieceMaps.HasEnds {ρ : EndStraightening H} {X : ChartData δ} {K : Type} {A : K → CenterFam δ} {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ} {τ₀ : Λ} (M : PieceMaps ρ X A R G τ₀) : Prop :=
  ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (A b).Y) (NodedSurface.sigma X.Y) (fun b => (A b).B.punct ∪ (NodedSurface.sigma (A b).Y).nodalPts) R, ∀ᶠ L in atTop,
    ∃ (k : ℕ) (K₀ : Set (NodedSurface.sigma X.Y).S) (𝒲 : Set ((ParOf X × Λ) × CoreMap X)) (m : ParOf X × Λ → CoreMap X → (Fin k → ℝ)) (Ez : (NodedSurface.sigma X.Y).S → (Fin k → ℝ) × ℂ → ℂ),
      Core X K₀ ∧ LevelSmoothOn K₀ 𝒲 m ∧ ((X.𝓕.famPar X.center, τ₀), uOf X.center) ∈ 𝒲 ∧ (∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (Ez z) (m (X.𝓕.famPar X.center, τ₀) (uOf X.center))) ∧
      ∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ hp : q.2 ∈ X.O, ∃ hq : ∀ b, M.Q L b q ∈ (A b).O, ∀ d : K → DiscFam δ,
        (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, ∀ h ∈ (A b).readDiscs (G b) q.1 (M.Q L b q) ((A b).pr (M.Q L b q) z), d b ((A b).glued (M.Q L b q) (hq b)) ((A b).pr (M.Q L b q) z) = DiscAt.mk h) →
        ∃ D : Decomposition ρ L d (fun b => (A b).glued (M.Q L b q) (hq b)) (X.glued q.2 hp), D.IsExact (fun b => (A b).readDiscs (G b) q.1 (M.Q L b q)) ∧
          (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (A b).pr (M.Q L b q) y⟩ = X.pr q.2 s) ∧
          ∀ e : PtDiscs (X.glued q.2 hp), (∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), Reads X q.2 hz e fun ζ => ζ * Complex.exp (Ez z (m (X.𝓕.famPar q.2, q.1) (uOf q.2), ζ))) →
            D.CarriesDiscs (moved (Building.Iso.refl _) e) ∧ HasCylDiscAt (X.glued q.2 hp) e

/-- **The pieces exist for all coordinates, with smooth coordinates at the free punctures of the glued members**: `HasPieceMaps` with `PieceMaps.HasEnds`. -/
def HasPieceEnds (ρ : EndStraightening H) (X : ChartData δ) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop) : Prop :=
  ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ),
    (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G b z) τ₀) → ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps ρ X A R (fun b z q => G b z q + σ) τ₀, M.HasEnds

theorem HasPieceEnds.hasPieceMaps {ρ : EndStraightening H} {X : ChartData δ} {K : Type} {A : K → CenterFam δ} {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (h : HasPieceEnds ρ X A R) : HasPieceMaps ρ X A R :=
  fun Λ _ _ _ G τ₀ hG => (h Λ G τ₀ hG).mono fun _ ⟨M, _⟩ => ⟨M⟩

/-- **Example**: one piece without free punctures. -/
theorem hasPieceEnds_refl (ρ : EndStraightening H) (X : ChartData δ) (h0 : X.B.neg ∪ X.B.pos = ∅) : HasPieceEnds ρ X (K := Unit) (fun _ => X.toFam) fun _ y s => y = s := fun Λ _ _ _ G τ₀ _ =>
  Eventually.of_forall fun σ => ⟨.refl ρ X h0 (fun b z q => G b z q + σ) τ₀, fun 𝒩 => Eventually.of_forall fun L =>
    ⟨0, ∅, univ, fun _ _ => 0, fun _ _ => 0, core_empty X, levelSmoothOn_const _, mem_univ _, fun z hz => by rw [h0] at hz; exact hz.elim, Eventually.of_forall fun q hp => by
      have h1 : (X.glued q.2 hp).data.neg ∪ (X.glued q.2 hp).data.pos = ∅ := by rw [free_glued, h0, image_empty]; rfl
      refine ⟨fun _ => (mem_toFam hp).choose, fun d _ => ⟨Decomposition.single ρ L (d ()) (X.glued q.2 hp) h1, Decomposition.single_isExact ρ L (d ()) _ h1 _, fun b i y hy => ⟨y, 𝒩.mem b i y hy y rfl, rfl⟩, fun e _ => ⟨fun b ζ hζ => ?_, fun y hy => ?_⟩⟩⟩
      · have hζ : ζ ∈ (X.glued q.2 hp).data.neg ∪ (X.glued q.2 hp).data.pos := hζ
        rw [h1] at hζ; exact hζ.elim
      · rw [h1] at hy; exact hy.elim⟩⟩

/-! ## 3. The local forms for given fields of discs on the pieces -/

attribute [local instance] marksFintype CenterFam.freeFintype

set_option maxHeartbeats 1600000 in
/-- **The local forms.** The data are those of `exists_coherentDecomposition`, with `HasPieceEnds` in place of `HasPieceMaps`. -/
theorem exists_localDiscs (ρ : EndStraightening H) (X : ChartData δ) {K : Type} [Fintype K] (A : K → CenterFam δ) (Xb : K → ChartData δ)
    (Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {V : K → Set (Building H 3 (δ.δ 0).δ)} {d : K → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b)
    {R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (hRo : ∀ b (V : Set (NodedSurface.sigma X.Y).S), IsOpen V → IsOpen {y | ∀ s, R b y s → s ∈ V})
    {R' : ∀ b, (NodedSurface.sigma (Xb b).Y).S → (NodedSurface.sigma X.Y).S → Prop} (hR : ∀ b y₀ y s, (Φ b).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → R b y₀ s → R' b y s) (hM : HasPieceEnds ρ X A R) :
    ∀ᶠ σ : ℝ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) →
      ∀ 𝒩 : NearTest (fun b => NodedSurface.sigma (Xb b).Y) (NodedSurface.sigma X.Y) (fun b => (Xb b).B.punct ∪ (NodedSurface.sigma (Xb b).Y).nodalPts) R', ∀ᶠ L in atTop,
        ∃ e : MemDiscs X, (∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), HasMemForm X X.center hz e) ∧ ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O,
          ∃ (κ : ∀ b, (Xb b).Sp 0) (hq : ∀ b, κ b ∈ (Xb b).O) (β : K → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (κ b) (hq b))), (∀ b, κ b ∈ U b) ∧
            ∃ D : Decomposition ρ L d β (X.glued p hp), D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ (κ b) (hq b))) ∧
              (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (Ψ b).φ.symm.φ ((Xb b).pr (κ b) y)⟩ = X.pr p s) ∧
              D.CarriesDiscs (moved (Building.Iso.refl _) (e p hp)) ∧ HasCylDiscAt (X.glued p hp) (e p hp) := by
  classical
  let C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ b) := fun b => (FamChange.nonempty _ (Φ b)).some
  choose m K₁ 𝒰 l G a1 a2 a3 a4 a5 using fun b => (C b).exists_normForm (d := d b) fun z' hz' => (hd b).form (Xb b) (hV b) z' hz'
  let τ₀ : ∀ b, ∀ i, Fin (m b i) → ℝ := fun b => l b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center)
  let G' : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, ∀ i, Fin (m b i) → ℝ) × ℂ → ℂ := fun b z q => G b z (q.1 b, q.2)
  have hG' : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G' b z) τ₀ := fun b z hz =>
    (a4 b z hz).comp_par (π := fun w : ∀ b, ∀ i, Fin (m b i) → ℝ => w b) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) b).contDiffAt)
  filter_upwards [hM _ G' τ₀ hG'] with σ hσ U hU 𝒩
  obtain ⟨M, hE⟩ := hσ
  obtain ⟨K', 𝒱, lam, Cτ, b1, b2, b3, b4, -, b5⟩ := M.exists_solution a1 a2 a3 fun _ => rfl
  let q : X.Sp 0 → (∀ b, ∀ i, Fin (m b i) → ℝ) × X.Sp 0 := fun p => (lam (X.𝓕.famPar p) (uOf p), p)
  have hq₀ : Tendsto q (𝓝 X.center) (𝓝 (τ₀, X.center)) := by
    have := (b2.contDiffAt le_rfl (Change.isFam_uOf X b1 X.center_mem) b3).continuousAt.tendsto
    rw [b4] at this; exact this.prodMk_nhds tendsto_id
  -- the transitions at the pieces
  have t1 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ hx : x ∈ (A b).O, ∃ (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hx) ((Xb b).glued ((C b).f x) hq)), (C b).Over hx hq Ψ := fun b =>
    (C b).eventually_iso.mono fun x h hx => (h hx).2.2
  have t2 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → ∀ hq : (C b).f x ∈ (Xb b).O, (Xb b).glued ((C b).f x) hq ∈ V b := fun b =>
    eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually ((hd b).near (Xb b) (hV b)))
  have t3 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → (C b).f x ∈ U b := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (hU b))
  -- the test for the families `A_b`
  obtain ⟨𝒩', t4⟩ := FamChange.exists_pullTest C hRo hR 𝒩
  filter_upwards [b5, hE 𝒩', eventually_all.2 fun b => M.near b _ ((t1 b).and ((t2 b).and ((t3 b).and ((a5 b).and (t4 b)))))] with L c1 c2 c4
  obtain ⟨k, K₀, 𝒲, m', Ez, g1, g2, g3, g4, g5⟩ := c2
  -- the local form, with `τ = lam((ã, v), ũ)`
  have hfin : Finite (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) := (X.hB.finite_neg.union X.hB.finite_pos).to_subtype
  let l' : ParOf X → CoreMap X → (Fin k → ℝ) := fun b u => m' (b, lam b u) u
  have l1 : LevelSmoothOn (K₀ ∪ K') {y | y ∈ 𝒱 ∧ ((y.1, lam y.1 y.2), y.2) ∈ 𝒲} l' := (g2.superset subset_union_left).subst (b2.superset subset_union_right)
  have l2 : Core X (K₀ ∪ K') := g1.union b1
  have l3 : (X.𝓕.famPar X.center, uOf X.center) ∈ {y : ParOf X × CoreMap X | y ∈ 𝒱 ∧ ((y.1, lam y.1 y.2), y.2) ∈ 𝒲} := ⟨b3, by
    change ((X.𝓕.famPar X.center, lam (X.𝓕.famPar X.center) (uOf X.center)), uOf X.center) ∈ 𝒲
    rw [b4]; exact g3⟩
  have l4 : ∀ z ∈ X.B.neg ∪ X.B.pos, IsHolFam (Ez z) (l' (X.𝓕.famPar X.center) (uOf X.center)) := fun z hz => by
    change IsHolFam (Ez z) (m' (X.𝓕.famPar X.center, lam (X.𝓕.famPar X.center) (uOf X.center)) (uOf X.center))
    rw [b4]; exact g4 z hz
  have l5 : ∀ᶠ p in 𝓝 X.center, ∀ z : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S), IsCoord fun ζ => ζ * Complex.exp (Ez z.1 (l' (X.𝓕.famPar p) (uOf p), ζ)) := eventually_all.2 fun z => by
    have t : Tendsto (fun p : X.Sp 0 => l' (X.𝓕.famPar p) (uOf p)) (𝓝 X.center) (𝓝 (l' (X.𝓕.famPar X.center) (uOf X.center))) := (l1.contDiffAt le_rfl (Change.isFam_uOf X l2 X.center_mem) l3).continuousAt
    exact (t.eventually (l4 z.1 z.2).analyticAt).mono fun p hp => isCoord_mul_exp (a := 1) one_ne_zero hp (Eventually.of_forall fun ζ => (one_mul _).symm)
  choose e he using fun (p : X.Sp 0) (hp : p ∈ X.O) => exists_ptDiscs hp fun z ζ => ζ * Complex.exp (Ez z (l' (X.𝓕.famPar p) (uOf p), ζ))
  refine ⟨e, fun z hz => ⟨k, K₀ ∪ K', _, l', Ez z, l2, visible_center l2, l1, l3, l4 z hz, ?_⟩, ?_⟩
  · filter_upwards [l5] with p h hp using he p hp z hz (h ⟨z, hz⟩)
  filter_upwards [c1, l5, hq₀.eventually g5, hq₀.eventually (eventually_all.2 c4)] with p e1 h5 e2 e3 hp
  obtain ⟨e1, -⟩ := e1 hp
  obtain ⟨hQ, e2⟩ := e2 hp
  choose hq Ψ hΨ using fun b => (e3 b).1 (hQ b)
  have hsub : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, (A b).readDiscs (fun z q => G' b z q + σ) (q p).1 (M.Q L b (q p)) ((A b).pr (M.Q L b (q p)) z) ⊆ pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ _ (hq b)) ((A b).pr (M.Q L b (q p)) z) :=
    fun b z hz => by
      have := (e3 b).2.2.2.1 (hQ b) (hq b) (Ψ b) (hΨ b) σ z hz
      rw [e1 b] at this; exact this
  have hin : ∀ b, (A b).glued (M.Q L b (q p)) (hQ b) ∈ V b := fun b => (hd b).invariant _ _ ⟨(Ψ b).symm⟩ ((e3 b).2.1 (hQ b) (hq b))
  obtain ⟨D, hD, hD', hD''⟩ := e2 d fun b z hz h hh => mk_of_pullDiscs (hd b).natural (hin b) (Ψ b) (by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz) (fun h' hh' => hh'.1) (hsub b z hz hh)
  obtain ⟨n1, n2⟩ := hD'' (e p hp) fun z hz => he p hp z hz (h5 ⟨z, hz⟩)
  refine ⟨_, hq, _, Ψ, fun b => (e3 b).2.2.1 (hQ b), D, hD.mono fun b x hx => ?_, fun b i y hy => ?_, n1, n2⟩
  · rw [CenterFam.free_glued] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hsub b z hz
  · obtain ⟨j, y₁, f1, f2, f5⟩ := (e3 b).2.2.2.2 (hQ b) (hq b) (Ψ b) (hΨ b) i y hy
    obtain ⟨s, f3, f4⟩ := hD' b j y₁ f1
    exact ⟨s, f5 f3, (congrArg (fun z => D.Θ ⟨b, z⟩) f2).trans f4⟩

/-- **The local forms near `p`**, for fields of discs `d_b` near the pieces of `p`. -/
theorem hasLocalDiscs_of_hasPieceEnds {p : Building H 3 (δ.δ 0).δ} [p.Partition] {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {d : p.floorPieces → DiscFam δ} (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, p.piece b ∈ V b)
    (hM : ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceEnds stdRho X A (famRel Φ ΦA)) :
    HasLocalDiscs p d := by
  intro X Xb Φ Φb hX hXb
  obtain ⟨A, ΦA, hM⟩ := hM X Φ hX
  have h0 : ∀ b y₀ y s, ((ΦA b).symm.trans (Φb b)).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  filter_upwards [exists_localDiscs stdRho X A Xb (fun b => (ΦA b).symm.trans (Φb b)) hd (fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)) (isOpen_famRel Φ ΦA) (R' := pieceRel Φ Φb) h0 hM] with σ hσ U hU 𝒩
  filter_upwards [hσ U hU 𝒩] with L ⟨e, h1, h2⟩
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2] with x h3 hx
  obtain ⟨κ, hq, β, Ψ, a1, D, a2, a3, a4, a5⟩ := h3 hx
  exact ⟨⟨⟨X.glued x hx, Building.Iso.refl _, κ, hq, β, Ψ, D, a1, a2, a3⟩, a4⟩, a5⟩

/-! ## 4. The conclusion -/

section Conclusion

variable {R : CRRep δ}
  (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
  (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
  (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d)
  (hP : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull → ∃ (A : p.floorPieces → CenterFam δ) (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem)), HasPieceEnds stdRho X A (famRel Φ ΦA))
include hU hC hM hP

/-- **Coherent fields of discs near every product of solutions**, from the coordinates at the ends of the glued members (`HasPieceEnds`, which contains `HasPieceMaps`), the uniqueness of the decompositions near the identity, their continuity, and the straightened members. -/
theorem coherentDiscsNear_of_hasPieceEnds {K : Type} [PartKeys δ K] : CoherentDiscsNear δ K R :=
  coherentDiscsNear_of_local hU hC hM fun p _ _ _ hdb hVb => hasLocalDiscs_of_hasPieceEnds hdb hVb (hP p)

/-- **Coherent fields of discs exist** (D1.C5), from the same statements. -/
theorem coherentDiscsExist_of_hasPieceEnds {K : Type} [PartKeys δ K] : CoherentDiscsExist K R := coherentDiscsExist_of_near hU (coherentDiscsNear_of_hasPieceEnds hU hC hM hP)

end Conclusion

end SFT.Perturbation
