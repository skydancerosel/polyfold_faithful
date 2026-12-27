import SFT.Perturbation.ProductFormulaPart
import SFT.Perturbation.ProductFormulaValues
import SFT.Perturbation.PiecesNumbers
import SFT.Perturbation.CollarExistsPieces
import SFT.Perturbation.InductionStatements

/-!
# The product formula near a product of solutions

Blueprint for the consistent perturbations, D1.11 and D1.12. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `Λ` be given by the collar formula near the product of solutions `p`, and let `α` be near `p`, with pieces `α_c` in the sets `U` of their classes. The pieces are near parts of `p` up to large depths only (`piecesVisiblyNear_numbers`).

1. At the scale `σ` and the depth `L`, chosen for `p` and for the finitely many parts together, `α_c` has an exact decomposition near the identity of its part, and its collar formula has the values of the functor of the class of `α_c` (`eventually_partValue`, `EndBlind.exists_depth`).
2. The union of these decompositions is an exact decomposition of `α` near the identity of `p`, and its collar formula has the value `∏_c Λ_c(α_c, e|_c)`, or `0` if `e` does not vanish on the trivial cylinders (`PieceDecs.isCollarValue_union`).
3. All decompositions near the identity of `p` have the value `Λ(α, e)` (`eventually_valueAt`).

* `exists_goodCenter`, `exists_goodCover`: charts with all properties.
* `eventually_isProductAt`: the product formula at the members `Ψ(x)`, `x` near the centre.
* **`productFormulaNear_of`**: `ProductFormulaNear R`, from the uniqueness of the decompositions near the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData Building Decomposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Charts -/

/-- **A full chart at a building**, for which the areas are constant near the centre. -/
theorem exists_goodCenter (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) : ∃ X : ChartData δ, X.IsFull ∧ X.AreaNear ∧ Nonempty (Building.Iso α (X.glued X.center X.center_mem)) := by
  obtain ⟨y, T, hy, hT, hA⟩ := exists_triv_area R α
  obtain ⟨f⟩ := exists_iso_center T hT hy
  obtain ⟨Φc, -⟩ := T.i.X.exists_isoCenter
  exact ⟨T.i.X, T.i.full, hA, ⟨f.trans Φc⟩⟩

/-- **A cover by parts with such charts.** -/
theorem exists_goodCover {K : Type} [PartKeys δ K] (R : CRRep δ) {a : K} {p : Building H 3 (δ.δ 0).δ} (hcyl : p.CylHolomorphic) {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) :
    ∃ 𝒞 : PartCover Φ a, ∀ i, (𝒞.Xc i).AreaNear := by
  obtain ⟨𝒞, -⟩ := exists_partCover Φ a hcyl (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  choose Xc h1 h2 h4 using fun i => exists_goodCenter R (𝒞.P i).y
  exact ⟨⟨𝒞.ι, 𝒞.fin, 𝒞.P, 𝒞.fits, 𝒞.all, Xc, h1, fun i => (h4 i).some, fun _ => univ, fun _ => univ_mem, fun _ => NearTest.empty _ _ _ _⟩, h2⟩

/-! ## 2. The product formula in a chart -/

/-- **The product formula at the members near the centre.** -/
theorem eventually_isProductAt {K : Type} [PartKeys δ K] {R : CRRep δ} (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ), UniqueNearId p db)
    (hc : ModuliCompact δ) {𝒟 : K → ClassData δ} {a : K} (h𝒟 : EarlierGood R stdRho 𝒟 a) {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a)
    {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 a p Λ) {X : ChartData δ} (hX : X.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, (DataKeys.free (δ := δ) a → 1 ≤ (X.glued x hx).data.top) → letI := DataKeys.part a (X.glued x hx); (∀ c, buildingClass δ ((X.glued x hx).piece c) ∈ (𝒟 (DataKeys.key a (X.glued x hx) c)).U) →
      ∀ e : (X.glued x hx).Forms, IsProductAt (Λ (formClass (X.glued x hx) e)) (fun c => (𝒟 (DataKeys.key a (X.glued x hx) c)).Λ) e := by
  classical
  letI Ip : p.Partition := DataKeys.part a p
  obtain ⟨hpa, -, hcyl, hsol⟩ := mem_prodSols.1 hp
  have hgood : ∀ b : p.floorPieces, IsGood R stdRho 𝒟 (DataKeys.key a p b) := fun b => (h𝒟.isGood_piece hc hp b).2.2
  have hconn : ∀ b : p.floorPieces, DataKeys.free (δ := δ) (DataKeys.key a p b) := fun b => DataKeys.free_key a p hpa b
  obtain ⟨Vb, hdb, hVb⟩ := exists_pieceFields hpa hsol hgood
  have hpl : ∀ b, (p.piece b).IsPlain := fun b => Building.isPlain_piece b
  -- the charts
  choose Xb hXb _ hΦb using fun b => exists_goodCenter R (p.piece b)
  let Φb := fun b => (hΦb b).some
  have hS : ∀ b, HasStraightCollar (Xb b) (𝒟 (DataKeys.key a p b)).d (𝒟 (DataKeys.key a p b)).Λ := fun b =>
    ((hgood b).blind (hconn b)).exists_oneFloor (hXb b) (by rw [← buildingClass_eq.2 ⟨Φb b⟩]; exact (hsol b).1) (mem_plainSet.1 (buildingClass_eq.2 ⟨Φb b⟩ ▸ mem_plainSet.2 (hpl b))) (hdb b) ((hdb b).invariant _ _ ⟨Φb b⟩ (hVb b)) (hasStraightMembers (Xb b) _)
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_goodCover R (a := a) hcyl Φ
  have := 𝒞₀.fin
  -- the pieces of the parts
  have hmP : ∀ i, DataKeys.Mem (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y := fun i => PartKeys.mem_partKey a p _ hpa (𝒞₀.fits i)
  letI IP : ∀ i, (𝒞₀.P i).y.Partition := fun i => DataKeys.part (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y
  choose f hfi hfr hΨ using fun i => PartKeys.pieces a p (𝒞₀.P i) hpa (𝒞₀.fits i)
  have hcls : ∀ i b', DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b' = DataKeys.key a p (f i b') := fun i b' => (hΨ i b').1
  choose Ψ hf using fun i b' => (hΨ i b').2
  let Good : 𝒞₀.ι → Prop := fun i => DataKeys.free (δ := δ) (PartKeys.partKey a p (𝒞₀.P i)) ∧ IsGood R stdRho 𝒟 (PartKeys.partKey a p (𝒞₀.P i))
  have hcol : ∀ i, Good i → IsCollarAt stdRho (𝒞₀.P i).y (fun b' => (𝒟 (DataKeys.key a p (f i b'))).d) (fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ) (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).Λ := fun i hi => by
    have h1 : ∀ b' : (𝒞₀.P i).y.floorPieces, (buildingClass δ ((𝒞₀.P i).y.piece b'), t) ∈ (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).sols := fun b' => by
      rw [hcls i b', buildingClass_eq.2 ⟨Ψ i b'⟩]; exact hsol _
    have h3 := isCollarAt_part hi.2 hi.1 (hmP i) ((𝒞₀.P i).cylHolomorphic hcyl) h1
    have e1 : (fun b' => (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).d) = fun b' => (𝒟 (DataKeys.key a p (f i b'))).d := funext fun b' => by rw [hcls i b']
    have e2 : (fun b' => (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).Λ) = fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ := funext fun b' => by rw [hcls i b']
    rwa [e1, e2] at h3
  have hVp : ∀ i b', (𝒞₀.P i).y.piece b' ∈ Vb (f i b') := fun i b' => (hdb (f i b')).invariant _ _ ⟨(Ψ i b').symm⟩ (hVb _)
  -- the scale `σ`, and the neighbourhoods and the test at `p`
  obtain ⟨σ, h1, U, hUn, 𝒩, h2⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : Good i =>
    eventually_partValue (Xb := fun b' => Xb (f i b')) (db := fun b' => (𝒟 (DataKeys.key a p (f i b'))).d) (V := fun b' => Vb (f i b')) (h𝒞₀ i) (𝒞₀.full i) (fun b' => hXb _) (𝒞₀.Φc i) (fun b' => (Ψ i b').trans (Φb (f i b'))) (fun b' => hdb _) (hVp i) (fun b' => hS _) (hU _ _) (hcol i hi)).and (eventually_valueAt Φ Φb hdb hVb (hU p _) hΛ hX hXb)).exists
  -- the tests at the parts
  choose 𝒩₁ 𝒩₂ T₂ _ ht2 using fun i => exists_middleTests (Φb := Φb) (𝒞₀.Φc i) (Ψ i) (hf i) 𝒩
  -- the depth `L`
  obtain ⟨L, h3, h4, hL⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : Good i => h1 i hi (fun b' => U (f i b')) (fun b' => hUn _) (𝒩₁ i)).and (h2.and (eventually_gt_atTop 0))).exists
  -- the depths `ℓ_i`, and the neighbourhoods at the parts
  let P₀ : ∀ i, ℝ → (𝒞₀.Xc i).Sp 0 → Prop := fun i ℓ r => Good i → ∀ (hr : r ∈ (𝒞₀.Xc i).O) (γ : Building H 3 (δ.δ 0).δ) (e : ((𝒞₀.Xc i).glued r hr).dom.Iso γ.dom), γ.IsPlain → ((𝒞₀.Xc i).glued r hr).IsPlain → buildingClass δ γ ∈ (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).U →
    BuildingData.AgreesAlong e ((𝒞₀.Xc i).glued r hr).data γ.data (ChartData.hidden r ℓ) →
      ∃ (q : ∀ b', (Xb (f i b')).Sp 0) (hq : ∀ b', q b' ∈ (Xb (f i b')).O), (∀ b', q b' ∈ U (f i b')) ∧ ∃ D : Decomposition stdRho L (fun b' => (𝒟 (DataKeys.key a p (f i b'))).d) (fun b' => (Xb (f i b')).glued (q b') (hq b')) γ, D.IsExact (fun b' => normDiscs (Xb (f i b')) (𝒟 (DataKeys.key a p (f i b'))).d σ (q b') (hq b')) ∧
        (∀ b' j, ∀ z ∈ (𝒩₁ i).C b' j, (⟨b', (Xb (f i b')).pr (q b') z⟩ : Σ b', ((Xb (f i b')).glued (q b') (hq b')).dom.S) ∈ D.shallow (L + 4) ∧ ∃ s ∈ (𝒩₁ i).V b' j, D.Θ ⟨b', (Xb (f i b')).pr (q b') z⟩ = e.φ ((𝒞₀.Xc i).pr r s)) ∧
        ∀ θ : γ.Forms, D.IsCollarValue (fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ) θ ((𝒟 (PartKeys.partKey a p (𝒞₀.P i))).Λ (formClass γ θ))
  have hP₀ : ∀ i, ∃ ℓ, ∀ᶠ r in 𝓝 (𝒞₀.Xc i).center, P₀ i ℓ r := fun i => by
    by_cases hi : Good i
    · obtain ⟨ℓ₁, k1⟩ := h3 i hi
      obtain ⟨ℓ₂, k2⟩ := (hi.2.blind hi.1).exists_depth hi.2.sub_class (𝒞₀.full i) ((cls_eq_of_iso (𝒞₀.Φc i)).trans (DataKeys.cls_eq _ _ (hmP i)))
      refine ⟨max ℓ₁ ℓ₂, ?_⟩
      filter_upwards [k1, k2] with r k1 k2 _ hr γ e hγ hrp hγU hag
      exact k1 hr γ e hγ hrp (hag.mono (hidden_anti r (le_max_left _ _))) (k2 hr γ hγU e (hag.mono (hidden_anti r (le_max_right _ _))))
    · exact ⟨0, Eventually.of_forall fun _ h => absurd h hi⟩
  choose ℓ hℓ using hP₀
  obtain ⟨M, hM⟩ := (finite_range ℓ).bddAbove
  let 𝒞 : PartCover Φ a := { 𝒞₀ with U := fun i => {r | P₀ i (ℓ i) r ∧ ∀ hr : r ∈ (𝒞₀.Xc i).O, DataKeys.Mem (PartKeys.partKey a p (𝒞₀.P i)) ((𝒞₀.Xc i).glued r hr)}, mem_U := fun i => (hℓ i).and ((𝒞₀.full i).eventually_mem (𝒞₀.Φc i) (hmP i)), 𝒩 := 𝒩₂ }
  filter_upwards [piecesVisiblyNear_numbers hpa hcyl hX 𝒞 M, h4, hX.eventually_mem Φ hpa] with x hall hval hxa hx htop
  letI Iq : (X.glued x hx).Partition := DataKeys.part a (X.glued x hx)
  intro hpU e
  have hxa : DataKeys.Mem a (X.glued x hx) := hxa hx
  -- the pieces of `Ψ(x)`
  obtain ⟨i, hvis, huniq⟩ := hall hx
  have hne : ∀ c, ¬ DataKeys.IsEmpty (δ := δ) (DataKeys.key a (X.glued x hx) c) := fun c => h𝒟.notMem_empty ⟨_, hpU c⟩
  have hdec : ∀ c, DataKeys.key a (X.glued x hx) c = PartKeys.partKey a p (𝒞₀.P (i c)) ∧ ∃ (q : ∀ b', (Xb (f (i c) b')).Sp 0) (hq : ∀ b', q b' ∈ (Xb (f (i c) b')).O), (∀ b', q b' ∈ U (f (i c) b')) ∧
      ∃ D : Decomposition stdRho L (fun b' => (𝒟 (DataKeys.key a p (f (i c) b'))).d) (fun b' => (Xb (f (i c) b')).glued (q b') (hq b')) ((X.glued x hx).piece c), D.IsExact (fun b' => normDiscs (Xb (f (i c) b')) (𝒟 (DataKeys.key a p (f (i c) b'))).d σ (q b') (hq b')) ∧
        (∀ b' j, ∀ z ∈ 𝒩.C (f (i c) b') j, (⟨b', (Xb (f (i c) b')).pr (q b') z⟩ : Σ b', ((Xb (f (i c) b')).glued (q b') (hq b')).dom.S) ∈ D.shallow (L + 4) ∧
          ∃ s ∈ 𝒩.V (f (i c) b') j, (X.glued x hx).pieceIncl c (D.Θ ⟨b', (Xb (f (i c) b')).pr (q b') z⟩) = X.pr x s) ∧
        ∀ θ : ((X.glued x hx).piece c).Forms, D.IsCollarValue (fun b' => (𝒟 (DataKeys.key a p (f (i c) b'))).Λ) θ ((𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).Λ (formClass ((X.glued x hx).piece c) θ)) := fun c => by
    obtain ⟨⟨⟨r, hr, g, hrU, hag, hcomp⟩, hnum⟩, hside⟩ := hvis c
    have k1 : ((X.glued x hx).piece c).type = (𝒞₀.P (i c)).y.type := by
      refine (Building.type_eq_of_agrees hag).trans ?_
      have k2 : ((𝒞₀.Xc (i c)).glued r hr).type = ((𝒞₀.Xc (i c)).glued (𝒞₀.Xc (i c)).center (𝒞₀.Xc (i c)).center_mem).type := by
        rw [ChartData.type_glued, ChartData.type_glued]
      exact k2.trans (Building.type_iso (𝒞₀.Φc (i c)) le_rfl (δ.δ 0).pos (δ.δ 0).lt)
    have k3 : DataKeys.key a (X.glued x hx) c = PartKeys.partKey a p (𝒞₀.P (i c)) := PartKeys.key_eq a _ c p _ hxa hpa (𝒞₀.fits _) hside (Prod.ext k1 (congrArg Prod.fst hnum))
    have k4 : ((X.glued x hx).piece c).IsPlain := Building.isPlain_piece c
    have hgi : Good (i c) := ⟨k3 ▸ DataKeys.free_key a _ hxa c, k3 ▸ h𝒟.2 _ (hne c) (DataKeys.key_lt' hc hxa htop hne c)⟩
    have k6 : ((𝒞₀.Xc (i c)).glued r hr).IsPlain := by
      have ht : ((𝒞₀.Xc (i c)).glued r hr).data.top = 0 := by
        obtain ⟨x, h1, -⟩ := ((𝒞₀.Xc (i c)).glued r hr).isBuilding.nontrivial _ le_rfl
        refine Nat.le_zero.1 (h1.symm.trans_le ((hag.floor x).symm.trans_le ?_))
        exact (((X.glued _ hx).piece c).isBuilding.floor_le _).trans (top_pieceBuilding _ _ c).le
      exact ⟨ht, DataKeys.not_isTrivialCyl _ _ (hrU.2 hr) hgi.1 ht⟩
    have k5 : buildingClass δ ((X.glued x hx).piece c) ∈ (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).U := k3 ▸ hpU c
    obtain ⟨q, hq, a1, D, a2, a3, a4⟩ := (show P₀ (i c) (ℓ (i c)) r from hrU.1) hgi hr _ g k4 k6 k5 (hag.mono (hidden_anti r (hM ⟨i c, rfl⟩)))
    refine ⟨k3, q, hq, a1, D, a2, fun b' j z hz => ?_, a4⟩
    obtain ⟨j₁, j₂, m1, m2, m3⟩ := ht2 (i c) b' j
    obtain ⟨n1, s, n2, n3⟩ := a3 b' j₁ z (m1 ▸ hz)
    obtain ⟨s', n4, n5⟩ := hcomp j₂ s (m2 n2)
    exact ⟨n1, s', m3 n4, (congrArg _ n3).trans n5⟩
  choose hcq q hq hqU D hD hDN hDv using hdec
  -- the union
  obtain ⟨P, rfl, hPN⟩ := PieceDecs.exists_of D hD isStraightening_stdRho hL
  let κ : (Σ c, (𝒞₀.P (i c)).y.floorPieces) ≃ p.floorPieces := Equiv.ofBijective _ (PartData.exists_equiv (fun c => 𝒞₀.P (i c)) huniq (f := fun c => f (i c)) (fun c => hfi (i c)) fun c => hfr (i c))
  have hex : P.union.IsExact fun k => pullDiscs (Building.Iso.refl ((Xb (κ k)).glued (q k.1 k.2) (hq k.1 k.2))) (normDiscs (Xb (κ k)) (𝒟 (DataKeys.key a p (κ k))).d σ (q k.1 k.2) (hq k.1 k.2)) := by
    refine P.union_isExact.mono fun k z _ w hw => ?_
    have hw : w ∈ P.Ninn k.1 k.2 z := hw
    rw [hPN] at hw
    exact ⟨w, hw, Eventually.of_forall fun _ => rfl⟩
  have hv := PieceDecs.isCollarValue_union (P := P) (Λ := fun c b' => (𝒟 (DataKeys.key a p (f (i c) b'))).Λ) (e := e) (v := fun c => (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).Λ (formClass ((X.glued x hx).piece c) ((X.glued x hx).resForm c e))) fun c => hDv c _
  obtain ⟨q', hq', β', Ψ', D', b1, b2, b3, b4⟩ := exists_renamed_pieces κ (Xb := Xb) (db := fun b => (𝒟 (DataKeys.key a p b)).d) (σ := σ) (q := fun k => q k.1 k.2) (hq := fun k => hq k.1 k.2) (fun k => Building.Iso.refl _) (D := P.union) hex
  have hnear : D'.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ' := fun b j z hz => by
    refine b3 (fun b z u => ∀ j, z ∈ 𝒩.C b j → ∃ s ∈ 𝒩.V b j, u = X.pr x s) (fun k z j hz => ?_) b z j hz
    obtain ⟨k1, s, k2, k3⟩ := hDN k.1 k.2 j z hz
    exact ⟨s, k2, (PieceDecs.Θ_shallow (P := P) (c := k.1) (p := ⟨k.2, (Xb (f (i k.1) k.2)).pr (q k.1 k.2) z⟩) k1).trans k3⟩
  have k1 := hval hx _ (Building.Iso.refl _) q' hq' β' Ψ' D' (b2 U fun k => hqU k.1 k.2) b1 hnear e
  have k2 := (D'.existsUnique_collarValue _ e).unique k1 (b4 (fun b => (𝒟 (DataKeys.key a p b)).Λ) e _ hv)
  unfold IsProductAt
  rw [k2]
  simp only [hcq]

/-! ## 3. The statement -/

/-- **D1.11, D1.12**: the product formula near a product of solutions. The hypothesis `hU`: exact decompositions near the identity are unique up to isomorphisms. -/
theorem productFormulaNear_of {K : Type} [PartKeys δ K] {R : CRRep δ} (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ), UniqueNearId p db) : ProductFormulaNear K R := by
  intro hc 𝒟 a h𝒟 p t hp Λ hΛ
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  obtain ⟨V, hV, hpV, h⟩ := exists_open_member hX Φ ((eventually_isProductAt hU hc h𝒟 hp hΛ hX Φ).and (hX.eventually_mem Φ (mem_prodSols.1 hp).1))
  refine ⟨V, hV, hpV, fun α hα htop hpU e => ?_⟩
  obtain ⟨x, hxN, hx, ⟨F⟩⟩ := h α hα
  have hαa : DataKeys.Mem a α := (hxN.2 hx).iso F.symm
  refine isProductAt_of_iso hαa F (hxN.1 hx (fun h => (htop h).trans_eq F.top.symm) (fun c' => ?_) _)
  letI := DataKeys.part a α
  letI := DataKeys.part a (X.glued x hx)
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv F (DataKeys.carries a α _ hαa F)
  obtain ⟨c, rfl⟩ := hκ.2 c'
  obtain ⟨g, hg⟩ := hg c
  rw [DataKeys.key_iso a α _ hαa F c (κ c) g hg, ← buildingClass_eq.2 ⟨g⟩]
  exact hpU c

end SFT
