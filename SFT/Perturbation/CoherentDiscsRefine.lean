import SFT.Perturbation.CoherentDiscsGlue
import SFT.Perturbation.InductionCollarAt
import SFT.Perturbation.InductionPartGood

/-!
# Other charts at the pieces: the fields of discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.C5.

* `nearGood_piece`: a piece of a product of solutions is a building with one floor, which has good decompositions into itself.
* **`exists_refined_discs`**: an exact decomposition near the identity for charts `X'_b` at the pieces, with a large scale `σ'` and a large depth `L'`, gives one of the same building for the charts `X_b`, the scale `σ` and the depth `L`, near the identity, which carries the same fields of discs. This is `exists_refined` for the fields of discs in place of the values of the collar formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-- **Good decompositions near a part**, which is a building with one floor and one part. -/
theorem nearGood_piece {R : CRRep δ} {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {p : Building H 3 (δ.δ 0).δ} (hpa : DataKeys.Mem a p) (b : (DataKeys.part a p).idx) {t : ℝ} (hs : letI := DataKeys.part a p; (buildingClass δ (p.piece b), t) ∈ (𝒟 (DataKeys.key a p b)).sols) (hg : IsGood R stdRho 𝒟 (DataKeys.key a p b))
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
    (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d) :
    letI := DataKeys.part a p; letI := DataKeys.part (DataKeys.key a p b) (p.piece b)
    (p.piece b).IsWhole ∧ NearGood (p.piece b) (fun _ => (𝒟 (DataKeys.key a p b)).d) (fun _ => (𝒟 (DataKeys.key a p b)).Λ) (𝒟 (DataKeys.key a p b)).Λ (𝒟 (DataKeys.key a p b)).d := by
  letI := DataKeys.part a p
  letI := DataKeys.part (DataKeys.key a p b) (p.piece b)
  have hc : DataKeys.free (δ := δ) (DataKeys.key a p b) := DataKeys.free_key a p hpa b
  have ht : (p.piece b).data.top = 0 := Building.top_pieceBuilding _ _ b
  have hw : (p.piece b).IsWhole := fun b' => (DataKeys.piece_iso _ (p.piece b) (DataKeys.mem_key a p hpa b) hc ht b').2
  have hpl : (p.piece b).IsPlain := Building.isPlain_piece b
  obtain ⟨W, hW, hW'⟩ := hg.disc hc
  have h2 : p.piece b ∈ W := hW' _ ⟨_, hs, rfl⟩
  have h3 : ∀ b', (p.piece b).piece b' ∈ W := fun b' => by
    obtain ⟨f, -⟩ := hw b'
    exact hW.invariant _ _ ⟨f.symm⟩ h2
  exact ⟨hw, nearGood_of (fun _ => hW) h3 hW h2 (hU _ _ _ (fun _ => hW) h3) (hC _ _ _ (fun _ => hW) h3) (isCollarAt_oneFloor (hg.blind hc) hpl hw hs.1 hW h2 fun X hX => hM X hX _) (isCoherentAt_oneFloor (hg.blind hc) hpl hw hs.1 hW h2 fun X hX => hM X hX _)⟩

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))
  {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)}

/-- **Other charts at the pieces, another scale and another depth**, for the fields of discs. The hypotheses are that each part, as a building, is its only part, and that it has good decompositions into itself (`nearGood_piece`). -/
theorem exists_refined_discs [∀ c, (p.piece c).Partition] (hw : ∀ c, (p.piece c).IsWhole) (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hXb : ∀ b, (Xb b).IsFull) {Λb : p.floorPieces → FormSpace δ → ℚ≥0} (hN : ∀ c, NearGood (p.piece c) (fun _ => db c) (fun _ => Λb c) (Λb c) (db c)) :
    ∀ᶠ σ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop,
      ∀ (Xb' : p.floorPieces → ChartData δ) (Φb' : ∀ b, Building.Iso (p.piece b) ((Xb' b).glued (Xb' b).center (Xb' b).center_mem)), ∀ᶠ σ' in atTop,
        ∃ U' : ∀ b, Set ((Xb' b).Sp 0), (∀ b, U' b ∈ 𝓝 (Xb' b).center) ∧ ∃ 𝒩' : PieceTest Φ Φb', ∀ᶠ L' in atTop,
          ∀ (x : X.Sp 0) (hx : x ∈ X.O) (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q' : ∀ b, (Xb' b).Sp 0) (hq' : ∀ b, q' b ∈ (Xb' b).O) (β' : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ' : ∀ b, Building.Iso (β' b) ((Xb' b).glued (q' b) (hq' b)))
            (D' : Decomposition stdRho L' db β' α), (∀ b, q' b ∈ U' b) → D'.IsExact (fun b => pullDiscs (Ψ' b) (normDiscs (Xb' b) (db b) σ' (q' b) (hq' b))) → D'.IsNearId Φ Φb' 𝒩' Ψ₀ Ψ' →
              ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α), (∀ b, q b ∈ U b) ∧
                D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) ∧ D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ ∧ ∀ d₀ : DiscFam δ, D.CarriesDiscs d₀ ↔ D'.CarriesDiscs d₀ := by
  classical
  have ht : ∀ c, (p.piece c).data.top = 0 := fun c => Building.top_pieceBuilding _ _ c
  have hsub : ∀ c (b' b'' : (p.piece c).floorPieces), b' = b'' := fun c => (hw c).subsingleton
  choose f hf using fun c b' => hw c b'
  let κ : (Σ c, (p.piece c).floorPieces) ≃ p.floorPieces := ⟨fun x => x.1, fun c => ⟨c, Classical.arbitrary _⟩, fun x => Sigma.ext rfl (heq_of_eq (hsub _ _ _)), fun _ => rfl⟩
  let Ψp : ∀ c b', Building.Iso ((p.piece c).piece b') ((Xb c).glued (Xb c).center (Xb c).center_mem) := fun c b' => (f c b').trans (Φb c)
  have hVp : ∀ c b', (p.piece c).piece b' ∈ V c := fun c b' => (hdb c).invariant _ _ ⟨(f c b').symm⟩ (hVb c)
  -- the places of the points of the piece in the piece
  have hrel : ∀ c b' (z s : (NodedSurface.sigma (Xb c).Y).S), pieceRel (Xb := fun _ => Xb c) (Φb c) (Ψp c) b' z s → s = z := fun c b' z s h => by
    refine CenterFam.pr_center_injective (A := (Xb c).toFam) (Eq.trans h ?_)
    refine (congrArg (Φb c).φ.φ (hf c b' _).symm).trans ?_
    exact ((f c b').trans (Φb c)).φ.φ_symm_apply _
  filter_upwards [eventually_all.2 fun c => (hN c).eventually_goodAt (Xb := fun _ => Xb c) (Φb c) (Ψp c) (V := fun _ => V c) (fun _ => hdb c) (hVp c) (hXb c) fun _ => hXb c] with σ h1 U hU 𝒩
  -- the tests
  have hG : ∀ c (i : Fin (𝒩.m c)), ∃ T, Core (Xb c) T ∧ 𝒩.C c i ⊆ interior T ∧ T ⊆ {y | ∀ s, pieceRel Φ Φb c y s → s ∈ 𝒩.V c i} := fun c i =>
    exists_core_between (Xb c) ⟨𝒩.compact c i, 𝒩.off c i⟩ (isOpen_famRel (A := fun b => (Xb b).toFam) Φ Φb c _ (𝒩.isOpen c i)) fun y hy s hs => 𝒩.mem c i y hy s hs
  choose T₀ t1 t2 t3 using hG
  let 𝒩₁ : ∀ c, PieceTest (Xb := fun _ => Xb c) (Φb c) (Ψp c) := fun c =>
    ⟨fun _ => 𝒩.m c, fun _ => 𝒩.C c, fun _ i => interior (T₀ c i), fun _ => 𝒩.compact c, fun _ => 𝒩.off c, fun _ _ => isOpen_interior, fun b' i y hy s hs => by rw [hrel c b' y s hs]; exact t2 c i hy⟩
  let 𝒩₂ : PieceTest Φ Φb := ⟨𝒩.m, T₀, 𝒩.V, fun c i => (t1 c i).1, fun c i => (t1 c i).2, 𝒩.isOpen, fun c i y hy s hs => t3 c i hy s hs⟩
  filter_upwards [eventually_all.2 fun c => h1 c (fun _ => U c) (fun _ => hU c) (𝒩₁ c), eventually_gt_atTop 0] with L h2 hL Xb' Φb'
  choose 𝒜 T h2 using h2
  have h3 := fun c => (h2 c).self_of_nhds
  -- the transitions
  let Φ₀ : ∀ b, Building.Iso ((Xb' b).toFam.glued (Xb' b).toFam.center (Xb' b).toFam.center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem) := fun b => (Φb' b).symm.trans (Φb b)
  let Cc : ∀ b, FamChange (Xb' b).toFam (Xb b) (Xb b).center_mem (Φ₀ b) := fun b => (FamChange.nonempty _ (Φ₀ b)).some
  have hVX : ∀ c, (Xb' c).glued (Xb' c).center (Xb' c).center_mem ∈ V c := fun c => (hdb c).invariant _ _ ⟨Φb' c⟩ (hVb c)
  choose a m ha hP using fun c => exists_pieceGood (Cc c) (hdb c) (hVX c) ((Building.isPlain_piece c).iso (Φb' c)) (h3 c).1 ((h3 c).2 (Xb c).center_mem)
  have hσ : ∀ᶠ σ' : ℝ in atTop, ∀ c e, 1 ≤ a c e * Real.exp (σ' - σ) := eventually_all.2 fun c => eventually_all.2 fun e =>
    ((Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-σ) tendsto_id)).const_mul_atTop (ha c e)).eventually_ge_atTop 1
  filter_upwards [hσ] with σ' hσ
  have h0 : ∀ b y₀ y s, (Φ₀ b).φ.φ ((Xb' b).toFam.pr (Xb' b).toFam.center y₀) = (Xb b).pr (Xb b).center y → pieceRel Φ Φb' b y₀ s → pieceRel Φ Φb b y s := fun b y₀ y s h hs => by
    have h1 : (Φb b).φ.symm.φ ((Xb b).pr (Xb b).center y) = (Φb' b).φ.symm.φ ((Xb' b).pr (Xb' b).center y₀) := by rw [← h]; exact (Φb b).φ.symm_φ_apply _
    change X.pr X.center s = Φ.φ.φ (p.pieceIncl b _)
    rw [h1]; exact hs
  obtain ⟨𝒩', h6⟩ := FamChange.exists_pullTest Cc (R := pieceRel Φ Φb') (fun b V hV => isOpen_famRel (A := fun b => (Xb' b).toFam) Φ Φb' b V hV) (R' := pieceRel Φ Φb) h0 𝒩₂
  refine ⟨_, fun c => (hP c).and ((h6 c).and ((hdb c).near (Xb' c) (hVX c))), 𝒩', ?_⟩
  have hL' : ∀ᶠ L' : ℝ in atTop, ∀ c e, m c e * Real.exp (σ' - σ) ≤ Real.exp (2 * Real.pi * (L' - L)) := eventually_all.2 fun c => eventually_all.2 fun e =>
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-L) tendsto_id).const_mul_atTop (mul_pos two_pos Real.pi_pos))).eventually_ge_atTop _
  filter_upwards [hL', eventually_ge_atTop (L + 2)] with L' hL' hLL x hx α Ψ₀ rc hrc y Ψ D' u1 u2 u3
  choose hp hs Fc hFc hpl hGc hcst using fun c => (u1 c).1 (hrc c)
  obtain ⟨q, hq, β, Ψ', D, b1, b2, b3, b4, -⟩ := exists_composed_near (Φ := Φ) (Φb := Φb) (Φc := Φb) (Ψp := Ψp) (Λb := Λb) (Λ' := Λb) (𝒩 := 𝒩) (𝒩₁ := 𝒩₁) κ hL hs hpl hGc hx hx (Building.Iso.refl _) hrc Fc hLL Ψ₀ Ψ u2 hdb
    (fun c => (hdb c).invariant _ _ ⟨Fc c⟩ ((u1 c).2.2 (hrc c))) (fun c e he G hG w hw h' hh' => by
      obtain ⟨k, k1, k2, k3⟩ := hcst c e he G hG σ' w hw h' hh'
      exact ⟨k, (hσ c e).trans k1, k2.trans (hL' c e), k3⟩)
    (fun c b' i z hz => by
      refine ⟨i, hz, fun t ht => ?_⟩
      obtain ⟨j, y₁, e1, e2, e3⟩ := (u1 c).2.1 (hp c) (hs c) (Fc c) (hFc c) i t (interior_subset ht)
      obtain ⟨s, e4, e5⟩ := u3 c j y₁ e1
      exact ⟨s, e3 e4, (congrArg (fun u => Ψ₀.φ.φ (D'.Θ ⟨c, (Ψ c).φ.symm.φ u⟩)) e2).trans e5⟩)
  exact ⟨q, hq, β, Ψ', D, b1, b2, b3, b4⟩

end SFT
