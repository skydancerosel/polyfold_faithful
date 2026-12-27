import SFT.Perturbation.CoherentDiscsGlue
import SFT.Perturbation.InductionPropagates

/-!
# The coherence near the products of solutions near `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C5, D1.7.

* `DiscsAt`: all decompositions near the identity of the building at `x` carry the field `d`, and `d` is the coordinate `w` on its trivial cylinders. **`eventually_discsAt`**: this holds near `p`, if `d` is coherent near `p`.
* `HasDiscsNear`, a statement: at one large scale and one large depth there is a field of discs near `p` which is carried by all decompositions near the identity. It holds if there is a coherent field near `p` (`hasDiscsNear_of_isCoherentAt`).
* **`coherentPropagates_of`**: then this field is coherent near `p` and near all products of solutions `q` near `p`.
* **`coherentDiscsNear_of_hasDiscsNear`**: this gives `CoherentDiscsNear`, hence `CoherentDiscsExist` by `coherentDiscsExist_of_near`.

The proof is that of `collarPropagates_of`: the decompositions of the buildings near `q` are composed with those of their pieces. The composition carries the same fields as the outer decomposition.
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

section DiscsAt

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))
  (db : p.floorPieces → DiscFam δ) (d : DiscFam δ)

/-- **All decompositions near the identity of the building at `x` carry the field `d`**, and `d` is the coordinate `w` on the trivial cylinders. -/
def DiscsAt (σ : ℝ) (U : ∀ b, Set ((Xb b).Sp 0)) (𝒩 : PieceTest Φ Φb) (L : ℝ) (x : X.Sp 0) : Prop :=
  ∀ hx : x ∈ X.O, ∀ (α : Building H 3 (δ.δ 0).δ) (Ψ₀ : Building.Iso α (X.glued x hx)) (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : p.floorPieces → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (D : Decomposition stdRho L db β α),
    (∀ b, q b ∈ U b) → D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 Ψ₀ Ψ → D.CarriesDiscs d ∧ ∀ y ∈ α.data.neg ∪ α.data.pos, α.data.IsTrivialCyl y → IsCylDisc α y (d α y)

variable {db d}

/-- **This holds near `p`**, if the decompositions near the identity are unique, with the names of the ends, and `d` is coherent near `p`. -/
theorem eventually_discsAt {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueEndsNearId p db) {W : Set (Building H 3 (δ.δ 0).δ)} (hd : IsDiscField W d) (hW : p ∈ W) (hco : IsCoherentAt stdRho p db d)
    (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull) :
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, DiscsAt Φ Φb db d σ U 𝒩 L x := by
  filter_upwards [hU V hdb hVb X Xb Φ Φb hX hXb, hco X Xb Φ Φb hX hXb] with σ ⟨U, hUn, 𝒩, a1⟩ a2
  refine ⟨U, hUn, 𝒩, ?_⟩
  filter_upwards [a1, a2 U hUn 𝒩, eventually_gt_atTop 0] with L b1 b2 hL
  filter_upwards [b1, b2, hd.near X (hd.invariant _ _ ⟨Φ⟩ hW)] with x c1 c2 w1 hx α' Ψ₀' q' hq' β' Ψ' D' f1 f2 f3
  obtain ⟨α, Ψ₀, q, hq, β, Ψ, e1, D, e2, e3, e4, e5⟩ := c2 hx
  obtain ⟨F, T, g1, g2, g3⟩ := c1 hx α Ψ₀ q hq β Ψ D α' Ψ₀' q' hq' β' Ψ' D' e1 f1 e2 f2 e3 f3
  have hα' : α' ∈ W := hd.invariant _ _ ⟨Ψ₀'.symm⟩ (w1 hx)
  refine ⟨T.carriesDiscs hL (fun e he h => ?_) hd.natural hα' e4, fun y hy hc => ?_⟩
  · obtain ⟨⟨⟨b, z⟩, hz⟩, rfl⟩ := exists_endAt Ψ he
    intro h'
    have h3 := g1 ⟨b, z⟩ hz
    refine h ?_
    change (⟨b, (F b).φ (pieceAt Ψ b z).2⟩ : Σ b, (β' b).dom.S) ∈ D'.𝔓.A
    rw [show (F b).φ (pieceAt Ψ b z).2 = (pieceAt Ψ' b z).2 from h3]
    exact (g3.mem ⟨b, z⟩ hz).2 ((g2.mem ⟨b, z⟩ hz).1 h')
  · let G : Building.Iso α' α := Ψ₀'.trans Ψ₀.symm
    rw [← hd.natural _ _ G hα' y hy]
    exact (e5 _ ((G.mem_free y).2 hy) ((Building.isTrivialCyl_iso G y).2 hc)).pull G

end DiscsAt

/-- **The coherence at isomorphic buildings.** -/
theorem IsCoherent.iso {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {q q' : Building H 3 (δ.δ 0).δ} {d : DiscFam δ} (hq' : DataKeys.Mem a q') (h : IsCoherent stdRho 𝒟 a q' d) (f : Building.Iso q' q) : IsCoherent stdRho 𝒟 a q d := by
  letI Iq : q.Partition := DataKeys.part a q
  letI Iq' : q'.Partition := DataKeys.part a q'
  obtain ⟨κ₀, hκ, hg⟩ := Building.exists_partsEquiv f (DataKeys.carries a q' q hq' f)
  choose g hg using hg
  let κ : q'.floorPieces ≃ q.floorPieces := Equiv.ofBijective κ₀ hκ
  have hcls : ∀ c, DataKeys.key a q' c = DataKeys.key a q (κ c) := fun c => (DataKeys.key_iso a q' q hq' f c (κ₀ c) (g c) (hg c)).symm
  have h' : IsCoherentAt stdRho q' (fun c => (𝒟 (DataKeys.key a q (κ c))).d) d := by
    have e1 : (fun c => (𝒟 (DataKeys.key a q' c)).d) = fun c => (𝒟 (DataKeys.key a q (κ c))).d := funext fun c => by rw [hcls c]
    have h1 : IsCoherentAt stdRho q' (fun c => (𝒟 (DataKeys.key a q' c)).d) d := h
    rwa [e1] at h1
  intro X Xb Φ Φb hX hXb
  filter_upwards [h' X (fun c => Xb (κ c)) (f.trans Φ) (fun c => (g c).trans (Φb (κ c))) hX fun c => hXb _] with σ h1 U hU 𝒩
  let 𝒩' : PieceTest (Xb := fun c => Xb (κ c)) (f.trans Φ) (fun c => (g c).trans (Φb (κ c))) :=
    { m := fun c => 𝒩.m (κ c)
      C := fun c => 𝒩.C (κ c)
      V := fun c => 𝒩.V (κ c)
      compact := fun c => 𝒩.compact _
      off := fun c => 𝒩.off _
      isOpen := fun c => 𝒩.isOpen _
      mem := fun c j y hy s hs => 𝒩.mem (κ c) j y hy s (by
        refine Eq.trans hs (congrArg Φ.φ.φ ?_)
        refine (hg c _).symm.trans (congrArg (q.pieceIncl (κ c)) ?_)
        exact (g c).φ.φ_symm_apply _) }
  filter_upwards [h1 (fun c => U (κ c)) (fun c => hU _) 𝒩'] with L h2
  filter_upwards [h2] with x h3 hx
  obtain ⟨α, Ψ₀, r, hr, β, Ψ, a1, D, a2, a3, a4⟩ := h3 hx
  obtain ⟨r', hr', β', Ψ', D', b1, b2, b3, b4, -⟩ := Decomposition.exists_renamed_ends κ (Xb := Xb) (db := fun b => (𝒟 (DataKeys.key a q b)).d) Ψ a2
  refine ⟨α, Ψ₀, r', hr', β', Ψ', b2 U a1, D', b1, fun b j z hz => ?_, (b4 d).2 a4.1, a4.2⟩
  exact b3 (fun b _ z u _ => ∀ j, z ∈ 𝒩.C b j → ∃ s ∈ 𝒩.V b j, Ψ₀.φ.φ u = X.pr x s) (fun c z j hz => a3 c j z hz) b z j hz

/-- **Fields of discs near `p` at one scale and one depth**, a statement: for charts at `p` and at the pieces, large `σ` and large `L` there is a field of discs near `p` which is carried by all decompositions near the identity at `σ`, `L`. The field may depend on `σ` and `L`. -/
def HasDiscsNear (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : Prop :=
  ∀ (X : ChartData δ) (Xb : p.floorPieces → ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)), X.IsFull → (∀ b, (Xb b).IsFull) →
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∃ (W : Set (Building H 3 (δ.δ 0).δ)) (d : DiscFam δ), IsDiscField W d ∧ p ∈ W ∧ ∀ᶠ x in 𝓝 X.center, DiscsAt Φ Φb db d σ U 𝒩 L x

/-- A field which is coherent near `p` has this property at all scales and depths. -/
theorem hasDiscsNear_of_isCoherentAt {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hdb : ∀ b, IsDiscField (V b) (db b)) (hVb : ∀ b, p.piece b ∈ V b) (hU : UniqueEndsNearId p db) {W : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ}
    (hd : IsDiscField W d) (hW : p ∈ W) (hco : IsCoherentAt stdRho p db d) : HasDiscsNear p db := by
  intro X Xb Φ Φb hX hXb
  filter_upwards [eventually_discsAt Φ Φb hdb hVb hU hd hW hco hX hXb] with σ ⟨U, h1, 𝒩, h2⟩
  exact ⟨U, h1, 𝒩, h2.mono fun L h => ⟨W, d, hd, hW, h⟩⟩

/-- **The coherence at the products of solutions near `p`**, from the uniqueness and the existence of the decompositions near the identity: there is a field of discs near `p` which is coherent near `p` and near all products of solutions near `p`. It is sufficient to know the field at one large scale and one large depth. -/
theorem coherentPropagates_of {K : Type} [PartKeys δ K] {R : CRRep δ} (hc : ModuliCompact δ)
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
    (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d) :
    ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → (letI := DataKeys.part a p; HasDiscsNear p (fun b => (𝒟 (DataKeys.key a p b)).d)) →
      ∃ (W₀ : Set (Building H 3 (δ.δ 0).δ)) (d₀ : DiscFam δ), IsDiscField W₀ d₀ ∧ p ∈ W₀ ∧ ∃ V : Set (BldSpace δ), IsOpen V ∧ buildingClass δ p ∈ V ∧ ∀ (q : Building H 3 (δ.δ 0).δ) (s : ℝ), (buildingClass δ q, s) ∈ prodSols 𝒟 a → buildingClass δ q ∈ V → IsCoherent stdRho 𝒟 a q d₀ := by
  intro 𝒟 a h𝒟 p t hp hD
  letI Ip : p.Partition := DataKeys.part a p
  obtain ⟨hpa, -, hcyl, hsol⟩ := mem_prodSols.1 hp
  have hgood : ∀ b : p.floorPieces, IsGood R stdRho 𝒟 (DataKeys.key a p b) := fun b => (h𝒟.isGood_piece hc hp b).2.2
  obtain ⟨Vb, hdb, hVb⟩ := exists_pieceFields hpa hsol hgood
  -- the charts
  obtain ⟨X, hX, ⟨Φ⟩⟩ := SFT.Perturbation.exists_center p
  choose Xb hXb hΦb using fun b => SFT.Perturbation.exists_center (p.piece b)
  let Φb := fun b => (hΦb b).some
  obtain ⟨𝒞₀, -⟩ := exists_partCover Φ a hcyl (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  have := 𝒞₀.fin
  -- the pieces of the parts
  have hmP : ∀ i, DataKeys.Mem (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y := fun i => PartKeys.mem_partKey a p _ hpa (𝒞₀.fits i)
  letI IP : ∀ i, (𝒞₀.P i).y.Partition := fun i => DataKeys.part (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y
  choose f hfi hfr hΨ using fun i => PartKeys.pieces a p (𝒞₀.P i) hpa (𝒞₀.fits i)
  have hcls : ∀ i b', DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b' = DataKeys.key a p (f i b') := fun i b' => (hΨ i b').1
  choose Ψ hf using fun i b' => (hΨ i b').2
  let Good : 𝒞₀.ι → Prop := fun i => DataKeys.free (δ := δ) (PartKeys.partKey a p (𝒞₀.P i)) ∧ IsGood R stdRho 𝒟 (PartKeys.partKey a p (𝒞₀.P i))
  have hnear : ∀ i, Good i → NearGood (𝒞₀.P i).y (fun b' => (𝒟 (DataKeys.key a p (f i b'))).d) (fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ) (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).Λ (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).d := fun i hi => by
    have h1 : ∀ b' : (𝒞₀.P i).y.floorPieces, (buildingClass δ ((𝒞₀.P i).y.piece b'), t) ∈ (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).sols := fun b' => by
      rw [hcls i b', buildingClass_eq.2 ⟨Ψ i b'⟩]; exact hsol _
    have h2 : ∀ b' : (𝒞₀.P i).y.floorPieces, IsGood R stdRho 𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b') := fun b' => by rw [hcls i b']; exact hgood _
    obtain ⟨W, w1, w2⟩ := exists_pieceFields (hmP i) h1 h2
    have h3 := nearGood_part hi.2 hi.1 (hmP i) ((𝒞₀.P i).cylHolomorphic hcyl) h1 h2 (hU _ _ W w1 w2) (hC _ _ W w1 w2) fun X hX => hM X hX _
    have e1 : (fun b' => (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).d) = fun b' => (𝒟 (DataKeys.key a p (f i b'))).d := funext fun b' => by rw [hcls i b']
    have e2 : (fun b' => (𝒟 (DataKeys.key (PartKeys.partKey a p (𝒞₀.P i)) (𝒞₀.P i).y b')).Λ) = fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ := funext fun b' => by rw [hcls i b']
    rwa [e1, e2] at h3
  -- the scale `σ`, and the neighbourhoods and the test at `p`
  obtain ⟨σ, h1, U, hUn, 𝒩, h2⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : Good i => (hnear i hi).eventually_goodAt (𝒞₀.Φc i) (fun b' => (Ψ i b').trans (Φb (f i b'))) (V := fun b' => {y | y ∈ Vb (f i b')}) (fun b' => hdb _)
    (fun b' => (hdb (f i b')).invariant _ _ ⟨(Ψ i b').symm⟩ (hVb _)) (𝒞₀.full i) fun b' => hXb _).and (hD X Xb Φ Φb hX hXb)).exists
  -- the tests at the parts
  choose 𝒩₁ 𝒩₂ T₂ ht1 ht2 using fun i => exists_middleTests (Φb := Φb) (𝒞₀.Φc i) (Ψ i) (hf i) 𝒩
  -- the depth `L`
  obtain ⟨L, h3, h4, hL⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : Good i => h1 i hi (fun b' => U (f i b')) (fun b' => hUn _) (𝒩₁ i)).and (h2.and (eventually_gt_atTop 0))).exists
  obtain ⟨W₀, d₀, hd₀, hpW₀, h4⟩ := h4
  choose 𝒜 T hGT using h3
  -- the neighbourhoods at the parts
  let P₀ : ∀ i, (𝒞₀.Xc i).Sp 0 → Prop := fun i s => (∀ hi : Good i, (∀ᶠ x in 𝓝 s, GoodAt (𝒞₀.Φc i) (fun b' => (Ψ i b').trans (Φb (f i b'))) (fun b' => (𝒟 (DataKeys.key a p (f i b'))).d) (fun b' => (𝒟 (DataKeys.key a p (f i b'))).Λ) (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).Λ (𝒟 (PartKeys.partKey a p (𝒞₀.P i))).d σ (fun b' => U (f i b')) (𝒩₁ i) L (𝒜 i hi) (T i hi) x) ∧
      (s ∈ (𝒞₀.Xc i).O → ∀ e : chartEnds fun b' => Xb (f i b'), e.1 ∉ 𝒜 i hi → ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ≠ 0 → SurfCont (𝒞₀.Xc i) id (fun x => T i hi x e.1.1) s (((Xb (f i e.1.1)).𝓕.𝔅.free e.1.2 (chartEnds_mem e)).symm ζ))) ∧
    (∀ hs : s ∈ (𝒞₀.Xc i).O, buildingClass δ ((𝒞₀.Xc i).glued s hs) ∈ DataKeys.memSet (δ := δ) (PartKeys.partKey a p (𝒞₀.P i))) ∧ (s ∈ (𝒞₀.Xc i).O → ∀ j, ∀ z ∈ (𝒩₂ i).C () j, z ∈ MultiDisks.dom (𝒞₀.Xc i).𝓕.𝔅.𝒟 (gluePar s.1))
  have hP₀ : ∀ i, {s | P₀ i s} ∈ 𝓝 (𝒞₀.Xc i).center := fun i => by
    have k1 : buildingClass δ (bld (𝒞₀.Xc i).hB) ∈ DataKeys.memSet (δ := δ) (PartKeys.partKey a p (𝒞₀.P i)) := by
      obtain ⟨Φ', -⟩ := (𝒞₀.Xc i).exists_isoCenter
      exact (DataKeys.mem_memSet _ _).2 ((hmP i).iso ((𝒞₀.Φc i).trans Φ'.symm))
    filter_upwards [eventually_all.2 fun hi => hGT i hi, (𝒞₀.full i).eventually_class_mem (DataKeys.isClopen_memSet (δ := δ) _).isOpen k1, eventually_all.2 fun j => visible_center (K := (𝒩₂ i).C () j) ⟨(𝒩₂ i).compact () j, (𝒩₂ i).off () j⟩] with s s1 s2 s3
    exact ⟨s1, s2, fun hs j z hz => (s3 j hs z hz).1⟩
  let 𝒞 : PartCover Φ a := { 𝒞₀ with U := fun i => {s | P₀ i s}, mem_U := hP₀, 𝒩 := 𝒩₂ }
  -- the neighbourhood of `p`
  have hN : ∀ᶠ x in 𝓝 X.center, (∀ hx : x ∈ X.O, (∃ s, (buildingClass δ (X.glued x hx), s) ∈ prodSols 𝒟 a) → letI := DataKeys.part a (X.glued x hx); 𝒞.AllNear hx fun i c => 𝒞.StronglyNear i hx c) ∧
      (∀ᶠ x' in 𝓝 x, DiscsAt Φ Φb (fun b => (𝒟 (DataKeys.key a p b)).d) d₀ σ U 𝒩 L x') ∧ (x ∈ X.O → ∀ i j, ∀ z ∈ T₂ i j, z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
    filter_upwards [piecesNearOfSolutions R hc 𝒟 a h𝒟 p t hp X Φ hX 𝒞, eventually_eventually_nhds.2 h4, eventually_all.2 fun i => eventually_all.2 fun j => visible_center (ht1 i j).1] with x x1 x2 x3
    exact ⟨x1, x2, fun hx i j z hz => (x3 i j hx z hz).1⟩
  obtain ⟨V, hV, hpV, hV'⟩ := exists_open_member hX Φ hN
  refine ⟨W₀, d₀, hd₀, hpW₀, V, hV, hpV, fun q s hq hqV => ?_⟩
  obtain ⟨x₀, ⟨hall, hval, hdom⟩, hx₀, ⟨F⟩⟩ := hV' q hqV
  refine IsCoherent.iso ((mem_prodSols.1 hq).1.iso F) ?_ F.symm
  have hq₀ : (buildingClass δ (X.glued x₀ hx₀), s) ∈ prodSols 𝒟 a := by rw [← buildingClass_eq.2 ⟨F⟩]; exact hq
  have hqa : DataKeys.Mem a (X.glued x₀ hx₀) := (mem_prodSols.1 hq₀).1
  -- the pieces of `q`
  letI Iq : (X.glued x₀ hx₀).Partition := DataKeys.part a (X.glued x₀ hx₀)
  obtain ⟨i, hstr₀, huniq⟩ := hall hx₀ ⟨s, hq₀⟩
  have hside : ∀ c, PartKeys.Side a (X.glued x₀ hx₀) c p (𝒞₀.P (i c)) := fun c => (hstr₀ c).2
  have hstr : ∀ c, 𝒞.StronglyNear (i c) hx₀ c := fun c => (hstr₀ c).1
  choose ρ hρ Θ hρU hcomp using hstr
  have hcq : ∀ c, DataKeys.key a (X.glued x₀ hx₀) c = PartKeys.partKey a p (𝒞₀.P (i c)) := fun c =>
    PartKeys.key_eq a _ c p _ hqa hpa (𝒞₀.fits _) (hside c) ((cls_eq_of_iso (Θ c)).trans ((DataKeys.cls_eq _ _ ((DataKeys.mem_memSet _ _).1 ((hρU c).2.1 (hρ c)))).trans (DataKeys.cls_eq _ _ (hmP _)).symm))
  have hGood : ∀ c, Good (i c) := fun c => ⟨hcq c ▸ DataKeys.free_key a _ hqa c, hcq c ▸ (h𝒟.isGood_piece hc hq₀ c).2.2⟩
  let κ : (Σ c, (𝒞₀.P (i c)).y.floorPieces) ≃ p.floorPieces := Equiv.ofBijective _ (PartData.exists_equiv (fun c => 𝒞₀.P (i c)) huniq (f := fun c => f (i c)) (fun c => hfi (i c)) fun c => hfr (i c))
  -- the fields of discs
  have hdisc : ∀ c, ∃ W, IsDiscField W (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).d ∧ (X.glued x₀ hx₀).piece c ∈ W := fun c => by
    obtain ⟨W, w1, w2⟩ := (hGood c).2.disc (hGood c).1
    exact ⟨W, w1, w2 _ ⟨_, hcq c ▸ (mem_prodSols.1 hq₀).2.2.2 c, rfl⟩⟩
  choose W hW hWq using hdisc
  have e1 : (fun c => (𝒟 (DataKeys.key a (X.glued x₀ hx₀) c)).d) = fun c => (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).d := funext fun c => by rw [hcq c]
  unfold IsCoherent
  rw [e1]
  intro Z Zc Φq Φqc hZ hZc
  have hKV : ∀ c j, ∀ z ∈ (𝒩₂ (i c)).C () j, ∃ s ∈ (𝒩₂ (i c)).V () j, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1) ∧ (X.glued x₀ hx₀).pieceIncl c ((Θ c).φ.φ ((𝒞₀.Xc (i c)).pr (ρ c) z)) = X.pr x₀ s := fun c j z hz => by
    obtain ⟨s, s1, s2⟩ := hcomp c j z hz
    exact ⟨s, s1, hdom hx₀ (i c) j s ((ht1 (i c) j).2 s1), s2⟩
  have hcp := exists_composition (Φ := Φ) (Φb := Φb) (db := fun b => (𝒟 (DataKeys.key a p b)).d) (Λb := fun b => (𝒟 (DataKeys.key a p b)).Λ) hx₀ κ (A := fun c => 𝒞₀.Xc (i c)) (Φc := fun c => 𝒞₀.Φc (i c)) (Ψp := fun c b' => (Ψ (i c) b').trans (Φb (f (i c) b')))
    hW hWq (Λ' := fun c => (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).Λ) hL (𝒩 := 𝒩) (𝒩₁ := fun c => 𝒩₁ (i c)) (𝒜 := fun c => 𝒜 (i c) (hGood c)) (T := fun c => T (i c) (hGood c)) (ρ := ρ) (hρ := hρ) Θ (fun c => ((hρU c).1 (hGood c)).1) (fun c => ((hρU c).1 (hGood c)).2 (hρ c))
    (K := fun c => (𝒩₂ (i c)).C ()) (V := fun c => (𝒩₂ (i c)).V ()) (fun c j => ⟨(𝒩₂ (i c)).compact () j, (𝒩₂ (i c)).off () j⟩) (fun c => (hρU c).2.2 (hρ c)) (fun c j => (𝒩₂ (i c)).isOpen () j)
    hKV (fun c => ht2 (i c)) hval Z Zc Φq Φqc
  filter_upwards [(hC _ _ W hW hWq).toId Z Zc Φq Φqc hZ hZc, hcp] with σ' k1 k2 U' hU' 𝒩'
  obtain ⟨Uo, hUo, 𝒩o, k2⟩ := k2
  filter_upwards [k1 (fun c => U' c ∩ Uo c) (fun c => inter_mem (hU' c) (hUo c)) (𝒩'.union 𝒩o), k2] with L' k1 k2
  filter_upwards [k1, k2] with r k1 k2 hr
  obtain ⟨α, Ψ₀, rc, hrc, y, Ψ', u1, D', u2, u3, -⟩ := k1 hr
  obtain ⟨x, hx, hxO, F', q', hq', β', Ψ'', D'', w1, w2, w3, w4, -⟩ := k2 hr α Ψ₀ rc hrc y Ψ' D' (fun c => (u1 c).2) u2 u3.right
  obtain ⟨k3, k4⟩ := hx hxO α (Ψ₀.trans F') q' hq' β' Ψ'' D'' w1 w2 w3
  exact ⟨α, Ψ₀, rc, hrc, y, Ψ', fun c => (u1 c).1, D', u2, u3.left, (w4 d₀).1 k3, k4⟩

/-- **Coherent fields near every product of solutions**: `CoherentDiscsNear`, from the fields at one scale and one depth. -/
theorem coherentDiscsNear_of_hasDiscsNear {K : Type} [PartKeys δ K] {R : CRRep δ}
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
    (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d) 
    (hA : ModuliCompact δ → ∀ (𝒟 : K → ClassData δ) (a : K), EarlierGood R stdRho 𝒟 a → DataKeys.free (δ := δ) a → ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → letI := DataKeys.part a p; HasDiscsNear p fun b => (𝒟 (DataKeys.key a p b)).d) : CoherentDiscsNear δ K R := by
  intro hc 𝒟 a h𝒟 ha p t hp
  obtain ⟨W, d, hd, hpW, V, hV, hpV, h⟩ := coherentPropagates_of hc hU hC hM 𝒟 a h𝒟 p t hp (hA hc 𝒟 a h𝒟 ha p t hp)
  have h1 : IsLevelOpen {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ V} := by
    have h2 := isLevelOpen_preimage_orb (a := R) (hV.preimage R.S.γ.continuous)
    have e : orb R ⁻¹' (R.S.γ ⁻¹' V) = {α : Building H 3 (δ.δ 0).δ | buildingClass δ α ∈ V} := by
      ext α; change R.S.γ (orb R α) ∈ V ↔ _; rw [γ_orb]; exact Iff.rfl
    rwa [e] at h2
  exact ⟨W ∩ {α | buildingClass δ α ∈ V}, d, hd.mono ⟨fun α β f hα => ⟨hd.invariant α β f hα.1, h1.invariant α β f hα.2⟩, fun X hX => ((hd.near X hX.1).and (h1.near X hX.2)).mono fun x hx hO => ⟨hx.1 hO, hx.2 hO⟩⟩ inter_subset_left, ⟨hpW, hpV⟩,
    fun q hq s hs => h q s hs hq.2⟩

end SFT
