import SFT.Perturbation.PieceFormsOneChart
import SFT.Perturbation.DecompositionCoherent
import SFT.Perturbation.DecompositionAllPieces

/-!
# The transport of forms for the discs of given fields

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the consistent perturbations, D1.7 (κ4).

Let `X` be a chart at `p` with families `A_b` at the pieces, and `C_b` the transitions from `A_b` to charts `X_b`. The coordinates of the discs `d_b` in the family `A_b` depend on a parameter `τ`, and for the building `Ψ(x)` the parameter is a function `τ(x)` of level form (`PieceMaps.exists_solution`).
So the maps into the charts of the pieces are `κ_{L, b}(x) = C_b(Q_{L, b}(τ(x), x))`, and operators `B_b(τ, x)` for free parameters `τ` give the operators `B_b(τ(x), x)` for the discs `d_b`.

* `HasFormMaps`: the pieces for free parameters, with operators from the forms over `X_b` to the forms over `X`, sc-smooth in `(τ, x)`.
* **`hasPieceFormsAt_of_formMaps`**: these operators give the transport of forms for all fields of discs `d_b`, for one chart `X`.
* `hasPieceForms_of_formMaps`: `HasPieceForms` for all buildings from `HasFormMaps` for the charts with families at the pieces.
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

attribute [local instance] marksFintype CenterFam.freeFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The pieces for free parameters, with the transport of forms.** For all coordinates `ζ exp(G_z(τ, ζ) + σ)` and all large `σ` there are pieces `M`, such that for all `ℓ`, all tests and all large `L` there are operators `B_b(τ, x)` from the forms over `X_b` to the forms over `X`,
sc-smooth in `(τ, x)` near `(τ₀, centre)`, `r ≥ 0`, for both filtrations. If `Ψ` is an isomorphism over the transition `C_b` from the member `Q_{L, b}(τ, x)` to the member `q_b` of `X_b`, and `D` the decomposition of `Ψ(x)`, then the form of `B_b(τ, x) ξ` is the form of `ξ`,
carried by `Ψ⁻¹` and `Θ` and cut off in the core beyond the depth `ℓ`. A statement. -/
def HasFormMaps (ρ : EndStraightening H) (X : ChartData δ) (DX : X.FormData) {K : Type} (A : K → CenterFam δ) (R : ∀ b, (NodedSurface.sigma (A b).Y).S → (NodedSurface.sigma X.Y).S → Prop) (Xb : K → ChartData δ) (DXb : ∀ b, (Xb b).FormData)
    {Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)} (C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ b)) : Prop :=
  ∀ (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (G : ∀ b, (NodedSurface.sigma (A b).Y).S → Λ × ℂ → ℂ) (τ₀ : Λ), (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G b z) τ₀) →
    ∀ᶠ σ : ℝ in atTop, ∃ M : PieceMaps ρ X A R (fun b z q => G b z q + σ) τ₀, ∀ (ℓ : ℝ) (𝒩 : NearTest (fun b => NodedSurface.sigma (A b).Y) (NodedSurface.sigma X.Y) (fun b => (A b).B.punct ∪ (NodedSurface.sigma (A b).Y).nodalPts) R), ∀ᶠ L in atTop,
      ∃ (W : Set (Λ × X.Sp 0)) (B : ∀ b, Λ × X.Sp 0 → (Xb b).Fm 0 →L[ℝ] X.Fm 0), IsOpen W ∧ (τ₀, X.center) ∈ W ∧
        (∀ b, ScFibMap (E := (ScBanach.const Λ).prod X.Sp) (F := (Xb b).Fm) (F' := X.Fm) (W ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) (B b)) ∧
        ∀ q ∈ W, ∀ hp : q.2 ∈ X.O, ∃ hq : ∀ b, M.Q L b q ∈ (A b).O, ∀ (hq' : ∀ b, (C b).f (M.Q L b q) ∈ (Xb b).O) (Ψ : ∀ b, Building.Iso ((A b).glued (M.Q L b q) (hq b)) ((Xb b).glued ((C b).f (M.Q L b q)) (hq' b))), (∀ b, (C b).Over (hq b) (hq' b) (Ψ b)) →
          ∀ d : K → DiscFam δ, (∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, ∀ h ∈ (A b).readDiscs (fun z q => G b z q + σ) q.1 (M.Q L b q) ((A b).pr (M.Q L b q) z), d b ((A b).glued (M.Q L b q) (hq b)) ((A b).pr (M.Q L b q) z) = DiscAt.mk h) →
            ∃ D : Decomposition ρ L d (fun b => (A b).glued (M.Q L b q) (hq b)) (X.glued q.2 hp), D.IsExact (fun b => (A b).readDiscs (fun z q => G b z q + σ) q.1 (M.Q L b q)) ∧
              (∀ b i, ∀ y ∈ 𝒩.C b i, ∃ s ∈ 𝒩.V b i, D.Θ ⟨b, (A b).pr (M.Q L b q) y⟩ = X.pr q.2 s) ∧
              ∀ (b) (ξ : (Xb b).Fm 0) (hξ : ξ ∈ (DXb b).model.fib ⟨(C b).f (M.Q L b q), hq' b⟩), ∃ h : B b q ξ ∈ DX.model.fib ⟨q.2, hp⟩,
                D.IsPushForm b ℓ ((Ψ b).symm.actCLE ((DXb b).formOf ⟨(C b).f (M.Q L b q), hq' b⟩ ξ hξ)) (DX.formOf ⟨q.2, hp⟩ (B b q ξ) h)

set_option maxHeartbeats 1600000 in
/-- **The transport of forms for the discs `d_b`, for one chart `X` at `p`**, from the operators for free parameters of the discs. -/
theorem hasPieceFormsAt_of_formMaps {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b)
    {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (DX : X.FormData) {A : p.floorPieces → CenterFam δ} (ΦA : ∀ b, Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem))
    (h : ∀ (Xb : p.floorPieces → ChartData δ) (DXb : ∀ b, (Xb b).FormData) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
      ∃ C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem ((ΦA b).symm.trans (Φb b)), HasFormMaps stdRho X DX A (famRel Φ ΦA) Xb DXb C) : HasPieceFormsAt Φ DX db := by
  intro Xb DXb Φb hXb
  obtain ⟨C, hC⟩ := h Xb DXb Φb hXb
  have hV' : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b := fun b => (hd b).invariant _ _ ⟨Φb b⟩ (hV b)
  have hR : ∀ b y₀ y s, ((ΦA b).symm.trans (Φb b)).φ.φ ((A b).pr (A b).center y₀) = (Xb b).pr (Xb b).center y → famRel Φ ΦA b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (ΦA b).φ.symm.φ ((A b).pr (A b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  choose m K₁ 𝒰 l G a1 a2 a3 a4 a5 using fun b => (C b).exists_normForm (d := db b) fun z' hz' => (hd b).form (Xb b) (hV' b) z' hz'
  let τ₀ : ∀ b, ∀ i, Fin (m b i) → ℝ := fun b => l b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center)
  let G' : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, ∀ i, Fin (m b i) → ℝ) × ℂ → ℂ := fun b z q => G b z (q.1 b, q.2)
  have hG' : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G' b z) τ₀ := fun b z hz =>
    (a4 b z hz).comp_par (π := fun w : ∀ b, ∀ i, Fin (m b i) → ℝ => w b) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) b).contDiffAt)
  filter_upwards [hC _ G' τ₀ hG'] with σ hσ
  obtain ⟨M, hM⟩ := hσ
  obtain ⟨K', 𝒱, lam, Cτ, b1, b2, b3, b4, -, b5⟩ := M.exists_solution a1 a2 a3 fun _ => rfl
  let q : X.Sp 0 → (∀ b, ∀ i, Fin (m b i) → ℝ) × X.Sp 0 := fun p => (lam (X.𝓕.famPar p) (uOf p), p)
  have hq₀ : Tendsto q (𝓝 X.center) (𝓝 (τ₀, X.center)) := by
    have := (b2.contDiffAt le_rfl (Change.isFam_uOf X b1 X.center_mem) b3).continuousAt.tendsto
    rw [b4] at this; exact this.prodMk_nhds tendsto_id
  have b3' := X.toFam.eventually_mem b1 b2.dom b3
  -- the transitions at the pieces
  have t1 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ hx : x ∈ (A b).O, ∃ (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hx) ((Xb b).glued ((C b).f x) hq)), (C b).Over hx hq Ψ := fun b =>
    (C b).eventually_iso.mono fun x h hx => (h hx).2.2
  have t2 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → ∀ hq : (C b).f x ∈ (Xb b).O, (Xb b).glued ((C b).f x) hq ∈ V b := fun b =>
    eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually ((hd b).near (Xb b) (hV' b)))
  refine ⟨fun L b p => (C b).f (M.Q L b (q p)), fun ℓ U hU 𝒩 => ?_⟩
  have t3 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → (C b).f x ∈ U b := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (hU b))
  -- the test for the families `A_b`
  obtain ⟨𝒩', t4⟩ := FamChange.exists_pullTest C (isOpen_famRel Φ ΦA) hR 𝒩
  filter_upwards [b5, M.smooth, hM ℓ 𝒩', eventually_all.2 fun b => M.near b _ ((t1 b).and ((t2 b).and ((t3 b).and ((a5 b).and ((show ∀ᶠ x in 𝓝 (A b).center, x ∈ (C b).O from (C b).tr.isOpen.mem_nhds (C b).tr.mem).and (t4 b))))))] with L c1 c2 c3 c4
  obtain ⟨W, w1, w2, w3⟩ := c2
  obtain ⟨W', B, v1, v2, v3, v4⟩ := c3
  obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (c1.and ((hq₀.eventually (v1.mem_nhds v2)).and ((hq₀.eventually (eventually_all.2 c4)).and ((hq₀.eventually (w1.mem_nhds w2)).and (b3'.and
    (((isOpen_glueOpen X.hB).preimage continuous_fst).mem_nhds X.toFam.center_dom.1))))))
  have r1 : IsRelOpenInQuadrant X.Sp {x | ∀ m, 0 ≤ x.1.1 m} (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨X.retr.relOpen.isPartialQuadrant, N, n2, rfl⟩
  have hN : IsScDomain X.Sp (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := r1.isScDomain
  have s1 : IsScSmooth (E := X.Sp) (F := ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ)) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p => lam (X.𝓕.famPar p) (uOf p) :=
    isScSmoothOn_chart X.𝓕 X.L b1.2 b2 hN (fun p hp => (n1 hp.1).2.2.2.2.2) fun p hp => (n1 hp.1).2.2.2.2.1
  have s2 : IsScSmooth (E := X.Sp) (F := (ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ)).prod X.Sp) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) q := IsScSmooth.scPair hN s1 (isScSmooth_id hN)
  have r2 : IsRelOpenInQuadrant ((ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ)).prod X.Sp) {q | ∀ m, 0 ≤ q.2.1.1 m} (W' ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) := by
    have h1 := (isPartialQuadrant_univ (ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ))).prod (X.𝓕.isPartialQuadrant_PSp (N := X.N) (hB := X.hB))
    have e : ((univ : Set (∀ b, ∀ i, Fin (m b i) → ℝ)) ×ˢ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} : Set ((∀ b, ∀ i, Fin (m b i) → ℝ) × X.Sp 0)) = {q | ∀ m, 0 ≤ q.2.1.1 m} := by ext q; exact and_iff_right (mem_univ _)
    rw [← e]
    exact ⟨h1, W', v1, rfl⟩
  refine ⟨N, fun b x => B b (q x), n2, n3, fun b => ⟨?_, ?_⟩, fun x hxN hx => ?_⟩
  · have s3 := IsScSmooth.comp hN (isScDomain_pairs X w1) (w3 b).1 s2 fun p hp => ⟨(n1 hp.1).2.2.2.1, hp.2⟩
    exact IsScSmooth.comp hN ((A b).𝓕.isScDomain_inter (C b).tr.isOpen) (C b).tr.smooth s3 fun p hp => ⟨((n1 hp.1).2.2.1 b).2.2.2.2.1, (w3 b).2 (q p) (n1 hp.1).2.2.2.1 hp.2⟩
  · exact ScFibMap.comp r1 r2 s2 (fun p hp => ⟨(n1 hp.1).2.1, hp.2⟩) (v3 b) (ScFibMap.const r1 (ScOperator.id _))
  · obtain ⟨e1, e2, e3, -⟩ := n1 hxN
    obtain ⟨e1, -⟩ := e1 hx
    obtain ⟨hQ, e2⟩ := v4 _ e2 hx
    choose hq Ψ hΨ using fun b => (e3 b).1 (hQ b)
    have hsub : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, (A b).readDiscs (fun z q => G' b z q + σ) (q x).1 (M.Q L b (q x)) ((A b).pr (M.Q L b (q x)) z) ⊆ pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ _ (hq b)) ((A b).pr (M.Q L b (q x)) z) :=
      fun b z hz => by
        have := (e3 b).2.2.2.1 (hQ b) (hq b) (Ψ b) (hΨ b) σ z hz
        rw [e1 b] at this; exact this
    have hin : ∀ b, (A b).glued (M.Q L b (q x)) (hQ b) ∈ V b := fun b => (hd b).invariant _ _ ⟨(Ψ b).symm⟩ ((e3 b).2.1 (hQ b) (hq b))
    obtain ⟨D, hD, hD', hD''⟩ := e2 hq Ψ hΨ db fun b z hz h hh => mk_of_pullDiscs (hd b).natural (hin b) (Ψ b) (by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz) (fun h' hh' => hh'.1) (hsub b z hz hh)
    refine ⟨hq, _, Ψ, fun b => (e3 b).2.2.1 (hQ b), D, hD.mono fun b y hy => ?_, fun b i y hy => ?_, hD''⟩
    · rw [CenterFam.free_glued] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hsub b z hz
    · obtain ⟨j, y₁, f1, f2, f5⟩ := (e3 b).2.2.2.2.2 (hQ b) (hq b) (Ψ b) (hΨ b) i y hy
      obtain ⟨s, f3, f4⟩ := hD' b j y₁ f1
      exact ⟨s, f5 f3, (congrArg (fun z => D.Θ ⟨b, z⟩) f2).trans f4⟩

/-- **`HasPieceForms` for all buildings**, from the operators for free parameters in the charts with families at the pieces. -/
theorem hasPieceForms_of_formMaps
    (h : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (X : ChartData δ) (DX : X.CRData) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (𝔛 : PieceInput X p.floorPieces) (ΦA : ∀ b, Building.Iso (p.piece b) ((𝔛.fam b).glued (𝔛.fam b).center (𝔛.fam b).center_mem)), X.IsFull →
      (∀ b y s, famRel (A := 𝔛.fam) Φ ΦA b y s ↔ s = 𝔛.e b y) →
        ∀ (Xb : p.floorPieces → ChartData δ) (DXb : ∀ b, (Xb b).FormData) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), (∀ b, (Xb b).IsFull) →
          ∃ C : ∀ b, FamChange (𝔛.fam b) (Xb b) (Xb b).center_mem ((ΦA b).symm.trans (Φb b)), HasFormMaps stdRho X DX.toFormData 𝔛.fam (famRel Φ ΦA) Xb DXb C)
    (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db :=
  hasPieceForms_of_pieceInput (fun p _ _ _ hd hV X DX Φ 𝔛 ΦA hX h1 => hasPieceFormsAt_of_formMaps hd hV Φ DX.toFormData ΦA (h p X DX Φ 𝔛 ΦA hX h1)) p db

end SFT.Perturbation
