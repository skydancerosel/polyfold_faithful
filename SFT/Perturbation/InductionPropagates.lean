import SFT.Perturbation.InductionCollarAt
import SFT.Perturbation.InductionPartGood
import SFT.Perturbation.InductionCollarIso
import SFT.Perturbation.PiecesNearSolutions

/-!
# The collar formula near the products of solutions near `p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

**`collarPropagates_of`**: a functor `Λ` which is given by the collar formula near a product of solutions `p` is given by the collar formula near all products of solutions `q` near `p` (`CollarPropagates`).

The proof: the pieces `q_c` are near parts `p|_c` of `p` (`piecesNearOfSolutions`). Near `p|_c` the functor `Λ_c` is given by the collar formula with the pieces of `p` in `p|_c`: this is the condition (I3) for the class of `q_c`, or the end-blindness if `p|_c` has one floor (`nearGood_part`). The decompositions of the buildings near `q` are composed with those of their pieces (`exists_composition`), and near `p` all decompositions near the identity give the value of `Λ`.

*Hypotheses*, for all buildings and all fields of discs near the pieces: the uniqueness of the decompositions near the identity (`UniqueEndsNearId`); their existence, with continuous dependence on the point (`NearDecompositionCont`); and the straightened members (`HasStraightMembers`).

*Order of choice*: charts at `p`, at its pieces and at its parts; `σ`; the neighbourhoods and the test of the uniqueness at `p`; the tests at the parts; `L`; the neighbourhoods at the parts; the neighbourhood of `p`.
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

/-- **The pieces of the parts, for parts which are near the pieces of one building**, are all pieces of `p`, each once. -/
theorem PartData.exists_equiv {p : Building H 3 (δ.δ 0).δ} [p.Partition] {C : Type} (P : C → PartData p) [∀ c, (P c).y.Partition] (hP : ∀ b : p.floorPieces, ∃! c, Building.pieceSet b ⊆ (P c).W) {f : ∀ c, (P c).y.floorPieces → p.floorPieces} (hf : ∀ c, Injective (f c)) (hr : ∀ c, Set.range (f c) = {b | Building.pieceSet b ⊆ (P c).W}) :
    Bijective fun k : Σ c, (P c).y.floorPieces => f k.1 k.2 := by
  have h1 : ∀ c b', Building.pieceSet (f c b') ⊆ (P c).W := fun c b' => (hr c).subset ⟨b', rfl⟩
  refine ⟨?_, fun b => ?_⟩
  · rintro ⟨c, b₁⟩ ⟨c', b₂⟩ h
    change f c b₁ = f c' b₂ at h
    obtain rfl : c = c' := (hP (f c b₁)).unique (h1 c b₁) (h ▸ h1 c' b₂)
    rw [hf c h]
  · obtain ⟨c, hc, -⟩ := hP b
    obtain ⟨b', hb'⟩ := (hr c).superset hc
    exact ⟨⟨c, b'⟩, hb'⟩

/-- **D1.7**, from the uniqueness and the existence of the decompositions near the identity. -/
theorem collarPropagates_of {K : Type} [PartKeys δ K] {R : CRRep δ}
    (hU : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → UniqueEndsNearId p db)
    (hC : ∀ (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) (V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)), (∀ b, IsDiscField (V b) (db b)) → (∀ b, p.piece b ∈ V b) → NearDecompositionCont stdRho p db)
    (hM : ∀ X : ChartData δ, X.IsFull → ∀ d : DiscFam δ, HasStraightMembers X d) : CollarPropagates K R := by
  intro hc 𝒟 a h𝒟 p t hp Λ hΛ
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
    (fun b' => (hdb (f i b')).invariant _ _ ⟨(Ψ i b').symm⟩ (hVb _)) (𝒞₀.full i) fun b' => hXb _).and (eventually_valueAt Φ Φb hdb hVb (hU p _ Vb hdb hVb).uniqueNearId hΛ hX hXb)).exists
  -- the tests at the parts
  choose 𝒩₁ 𝒩₂ T₂ ht1 ht2 using fun i => exists_middleTests (Φb := Φb) (𝒞₀.Φc i) (Ψ i) (hf i) 𝒩
  -- the depth `L`
  obtain ⟨L, h3, h4, hL⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi : Good i => h1 i hi (fun b' => U (f i b')) (fun b' => hUn _) (𝒩₁ i)).and (h2.and (eventually_gt_atTop 0))).exists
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
      (∀ᶠ x' in 𝓝 x, ValueAt Φ Φb (fun b => (𝒟 (DataKeys.key a p b)).d) (fun b => (𝒟 (DataKeys.key a p b)).Λ) Λ σ U 𝒩 L x') ∧ (x ∈ X.O → ∀ i j, ∀ z ∈ T₂ i j, z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
    filter_upwards [piecesNearOfSolutions R hc 𝒟 a h𝒟 p t hp X Φ hX 𝒞, eventually_eventually_nhds.2 h4, eventually_all.2 fun i => eventually_all.2 fun j => visible_center (ht1 i j).1] with x x1 x2 x3
    exact ⟨x1, x2, fun hx i j z hz => (x3 i j hx z hz).1⟩
  obtain ⟨V, hV, hpV, hV'⟩ := exists_open_member hX Φ hN
  refine ⟨V, hV, hpV, fun q s hq hqV => ?_⟩
  obtain ⟨x₀, ⟨hall, hval, hdom⟩, hx₀, ⟨F⟩⟩ := hV' q hqV
  refine IsCollar.iso ((mem_prodSols.1 hq).1.iso F) ?_ F.symm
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
  have e2 : (fun c => (𝒟 (DataKeys.key a (X.glued x₀ hx₀) c)).Λ) = fun c => (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).Λ := funext fun c => by rw [hcq c]
  unfold IsCollar
  rw [e1, e2]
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
  refine ⟨α, Ψ₀, rc, hrc, y, Ψ', fun c => (u1 c).1, D', u2, u3.left, fun e => ?_⟩
  obtain ⟨x, hx, hxO, F', q', hq', β', Ψ'', D'', w1, w2, w3, -, w4⟩ := k2 hr α Ψ₀ rc hrc y Ψ' D' (fun c => (u1 c).2) u2 u3.right
  obtain ⟨v, hv, -⟩ := D'.existsUnique_collarValue (fun c => (𝒟 (PartKeys.partKey a p (𝒞₀.P (i c)))).Λ) e
  have k3 := hx hxO α (Ψ₀.trans F') q' hq' β' Ψ'' D'' w1 w2 w3 e
  have k4 : Λ (formClass α e) = v := (D''.existsUnique_collarValue _ e).unique k3 (w4 e v hv)
  rwa [k4]

end SFT
