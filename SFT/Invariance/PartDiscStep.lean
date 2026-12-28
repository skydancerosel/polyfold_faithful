import SFT.Invariance.PartStepBlock
import SFT.Invariance.PartsNearOver
import SFT.Perturbation.CoherentDiscsPropagate
import SFT.Perturbation.UniqueSurfacesFinal

/-!
# The discs at a part of the members near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `P` be a part of `p`, and let `D` be an exact decomposition of the member `Ψ(x)` of a chart at `p`, near the identity. For a part `S` of `Ψ(x)` which lies over `P` and which is isomorphic to a member of a chart at `P.y` near the centre, the restriction of `D` to `S` is near the identity, too. If the field of discs of the key of `P.y` is coherent near `P.y`, then the restriction carries this field.

* **`exists_partDiscStep`**: the restriction carries the field.
* `isCoherentAt_part`: the coherence near a connected part whose pieces are solutions, for one floor or several.
* **`exists_blockDiscStep`**: the discs at the parts `S` with a marked sphere are those at the ends of `Ψ(x)`, for the data of the recursion.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {P : PartData p} [P.y.Partition] {f : P.y.floorPieces → p.floorPieces} (hf : P.PieceOver f) (U : ∀ b, CompCharts (p.piece b))

/-- **The restrictions to the parts over `P` carry the field `dP`**, for one scale `σ`. -/
def DiscStepAt {X Y : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)) (db : p.floorPieces → DiscFam δ) (d' : P.y.floorPieces → DiscFam δ) (dP : DiscFam δ) (σ : ℝ) : Prop :=
    ∃ Ub : ∀ b, Set ((U b).X.Sp 0), (∀ b, Ub b ∈ 𝓝 (U b).X.center) ∧ ∃ 𝒩₂ : PieceTest (Xb := fun b => (U b).X) Φ fun b => (U b).Φ, ∀ᶠ L in atTop, ∃ U₁ ∈ 𝓝 Y.center, ∃ (𝒩₁ : PartTest Φ P Ψ), ∀ᶠ x in 𝓝 X.center,
      ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (hS : (X.glued x hx).data.IsPart S 0 0) (r : Y.Sp 0) (hr : r ∈ Y.O) (G : Building.Iso (Y.glued r hr) (Building.part hS)), r ∈ U₁ → (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ P) →
        (∀ j, ∀ z ∈ 𝒩₁.C () j, ∃ s ∈ 𝒩₁.V () j, Building.partIncl hS (G.φ.φ (Y.pr r z)) = X.pr x s) → ∀ (hα : (X.glued x hx).IsPlain) (q : ∀ b, (U b).X.Sp 0) (hq : ∀ b, q b ∈ (U b).X.O) (hβ : ∀ b, ((U b).X.glued (q b) (hq b)).IsPlain) (D : Decomposition stdRho L db (fun b => (U b).X.glued (q b) (hq b)) (X.glued x hx))
          (hD : D.IsExact fun b => normDiscs (U b).X (db b) σ (q b) (hq b)) (hL : 0 < L), (∀ b, q b ∈ Ub b) → D.IsNearId Φ (fun b => (U b).Φ) 𝒩₂ (Building.Iso.refl _) (fun _ => Building.Iso.refl _) →
            (∀ b, ∀ s ∈ MultiDisks.dom (U b).X.𝓕.𝔅.𝒟 (gluePar (q b).1), (⟨b, (U b).X.pr (q b) s⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → (D.Θ ⟨b, (U b).X.pr (q b) s⟩ ∈ S ↔ ptAt (fun b => (U b).Φ) b s ∈ P.W)) →
              ∃ (P' : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k}) (hd : P'.Discs d'), (P'.restr hβ isStraightening_stdRho hα hd hD hL).CarriesDiscs dP

variable {X Y : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)}

variable {Ψc : ∀ k, Building.Iso (P.y.piece k) ((hf.Y U k).glued (hf.Y U k).center (hf.Y U k).center_mem)}
  (hΨ : ∀ k z, P.ε (P.y.pieceIncl k ((Ψc k).φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z))) = ptAt (fun b => (U b).Φ) (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z))

include hΨ in
/-- **The discs at the parts over `P`.** The part `S` of `Ψ(x)` is identified with a member of a chart at `P.y` by an isomorphism `G`. If all decompositions near the identity of the buildings near `P.y` carry the field `dP`, then the restriction of `D` to `S` carries `dP`. -/
theorem exists_partDiscStep {db : p.floorPieces → DiscFam δ} {d' : P.y.floorPieces → DiscFam δ} {dP : DiscFam δ} {V' : P.y.floorPieces → Set (Building H 3 (δ.δ 0).δ)}
    (hd' : ∀ k, Natural (V' k) (d' k))
    (hdb : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k ∧
      ∀ z ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos, DiscAlong (Building.partIncl hW) z (d' k (Building.part hW) z) (db (f k) ((U (f k)).X.glued q hq) (Building.partIncl hW z)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hrat : ∀ b, ∀ᶠ q in 𝓝 (U b).X.center, ∀ z (hz : z ∈ (U b).X.B.neg ∪ (U b).X.B.pos), IsRatio (U b).X (db b) σ hz q)
    (hval : ∃ U' : ∀ k, Set ((hf.Y U k).Sp 0), (∀ k, U' k ∈ 𝓝 (hf.Y U k).center) ∧ ∃ 𝒩' : PieceTest Ψ Ψc, ∀ᶠ L in atTop, ∀ᶠ r in 𝓝 Y.center, DiscsAt Ψ Ψc d' dP σ U' 𝒩' L r) :
    DiscStepAt hf U Φ Ψ db d' dP σ := by
  classical
  obtain ⟨U', hU', 𝒩', hV⟩ := hval
  obtain ⟨𝒩₂, U₁, hU₁, 𝒩₁, hB⟩ := exists_partNear hf U Φ Ψ hΨ 𝒩'
  -- the points of the test have small depth
  have hci : ∀ k, Continuous ((U (f k)).incl _ (hf.T_nonempty U k)) := fun k => ((U (f k)).F.part _ (hf.T_nonempty U k)).agree.emb.emb.continuous
  have hcore : ∀ k i, Core (U (f k)).X ((U (f k)).incl _ (hf.T_nonempty U k) '' 𝒩'.C k i) := fun k i => ⟨(𝒩'.compact k i).image (hci k), by
    rintro _ ⟨z, hz, rfl⟩ h
    exact 𝒩'.off k i z hz ((U (f k)).of_incl_special (hf.T_nonempty U k) h)⟩
  choose M hM using fun k i => exists_core_shallow_of_ratio (d := db (f k)) (hcore k i)
  -- the neighbourhoods
  have hdom : ∀ k, {q' : (hf.Y U k).Sp 0 | ∀ i, ∀ z ∈ 𝒩'.C k i, z ∈ MultiDisks.dom (hf.Y U k).𝓕.𝔅.𝒟 (gluePar q'.1)} ∈ 𝓝 (hf.Y U k).center := fun k => by
    filter_upwards [eventually_all.2 fun i => visible_center' (X := hf.Y U k) ⟨𝒩'.compact k i, 𝒩'.off k i⟩] with q' h i z hz using (h i z hz).1
  obtain ⟨Ub, hUb, hUb'⟩ := exists_nhds_pull (f := f) (c := fun b => (U b).X.center) fun k => ((U (f k)).eventually_member (hf.T_nonempty U k) (inter_mem (hU' k) (hdom k))).and ((hdb k).and (eventually_all.2 fun i => hM k i σ hσ (hrat (f k))))
  refine ⟨Ub, hUb, 𝒩₂, ?_⟩
  filter_upwards [hV, eventually_all.2 fun k => eventually_all.2 fun i => eventually_ge_atTop (M k i - 4)] with L hVL hLM
  refine ⟨_, inter_mem hU₁ hVL, 𝒩₁, ?_⟩
  filter_upwards [hB] with x hBx hx S hS r hr G hrU hmem hG hα q hq hβ D hD hL hqU hnear hover
  obtain ⟨r1, r3⟩ := hrU
  have v1 : IsVisibleAlong Φ P Ψ 𝒩₁ 0 hx hS hr G.φ := ⟨hmem, G.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt _, hG⟩
  -- the parts of the buildings of `D`
  choose q' hq' PI hW Ψ' m1 m2 using fun k => (hUb' q hqU k).1 (hq (f k))
  have hdisc := fun k => (hUb' q hqU k).2.1 (hq (f k)) (hW k)
  let P' : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k} := exists_partOf hf U D hS hover hW
  have hd : P'.Discs d' := fun k z hz => (hdisc k).2 z hz
  refine ⟨P', hd, ?_⟩
  have hE := P'.restr_isExact hβ isStraightening_stdRho hα hd hD hL
  refine (r3 hr _ G.symm q' (fun k => (PI k).hq) P'.bld Ψ' (P'.restr hβ isStraightening_stdRho hα hd hD hL) (fun k => (hq' k).1) (hE.mono fun k z hz h ⟨h', a1, a2⟩ => m2 k (hd' k) (hdisc k).1 σ z hz ((hdisc k).2 z hz) h h' a1 a2) fun k i z hz => ?_).1
  -- near the identity
  have hz' := (hq' k).2 i z hz
  have g1 : Building.partIncl (hW k) ((Ψ' k).φ.symm.φ ((hf.Y U k).pr (q' k) z)) = (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z) := m1 k z hz'
  have g2 : (⟨f k, (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z)⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) := by
    have h1 := (hUb' q hqU k).2.2 i (hq (f k)) D _ hD (f k) (Building.Iso.refl _) (fun x h' hh => ⟨h', hh, Eventually.of_forall fun _ => rfl⟩) _ ⟨z, hz, rfl⟩
    exact fun e he hp => lt_of_le_of_lt (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hLM k i])) (h1 e he hp)
  refine hBx hx S 0 hS r hr G.φ 0 r1 v1 (fun b y => D.Θ ⟨b, (U b).X.pr (q b) y⟩) (fun b i y hy => hnear b i y hy) k i z hz _ ?_
  have g3 : P'.j ⟨k, (Ψ' k).φ.symm.φ ((hf.Y U k).pr (q' k) z)⟩ = ⟨f k, (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z)⟩ := congrArg (Sigma.mk (f k)) g1
  refine (congrArg _ (G.φ.φ.apply_symm_apply _)).trans ((P'.incl_restr hβ isStraightening_stdRho hα hd hD hL ?_).trans (congrArg D.Θ g3))
  rw [g3]; exact hD.shallow_dom hL g2


section Coherent

/-- **The field of discs is coherent near a connected part** whose pieces are solutions: for one floor the decomposition is an isomorphism, for several floors it is part of the induction hypothesis. -/
theorem isCoherentAt_part {R : CRRep δ} {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K} {y : Building H 3 (δ.δ 0).δ} {t : ℝ} (hy : IsGood R stdRho 𝒟 a) (hc : DataKeys.free (δ := δ) a) (ha : DataKeys.Mem a y) (hcyl : y.CylHolomorphic)
    (hp : letI := DataKeys.part a y; ∀ b : y.floorPieces, (buildingClass δ (y.piece b), t) ∈ (𝒟 (DataKeys.key a y b)).sols) :
    letI := DataKeys.part a y; IsCoherentAt stdRho y (fun b => (𝒟 (DataKeys.key a y b)).d) (𝒟 a).d := by
  let _ := DataKeys.part a y
  by_cases ht : y.data.top = 0
  · obtain ⟨W, hW, hW'⟩ := hy.disc hc
    have e1 : ∀ b, DataKeys.key a y b = a := fun b => (DataKeys.piece_iso a y ha hc ht b).1
    have hw : y.IsWhole := fun b => (DataKeys.piece_iso a y ha hc ht b).2
    have hpl : y.IsPlain := ⟨ht, DataKeys.not_isTrivialCyl a y ha hc ht⟩
    let b₀ : y.floorPieces := Classical.arbitrary _
    obtain ⟨f, -⟩ := hw b₀
    have h1 : (buildingClass δ y, t) ∈ (𝒟 a).sols := by
      have h := hp b₀
      rwa [e1 b₀, buildingClass_eq.2 ⟨f⟩] at h
    have e2 : (fun b : y.floorPieces => (𝒟 (DataKeys.key a y b)).d) = fun _ => (𝒟 a).d := funext fun b => by rw [e1 b]
    rw [e2]
    exact isCoherentAt_oneFloor (hy.blind hc) hpl hw h1.1 hW (hW' _ ⟨_, h1, rfl⟩) fun X _ => hasStraightMembers X _
  · exact hy.coherent hc y t (mem_prodSols.2 ⟨ha, fun _ => Nat.one_le_iff_ne_zero.2 ht, hcyl, hp⟩)

end Coherent

section Main

attribute [local instance] markedDataKeys

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ} (hc : ModuliCompact δ) {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b)
  {p : Building H 3 (δ.δ 0).δ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H))
include hc h𝒟 hinv hp

set_option maxHeartbeats 1600000 in
/-- **The discs at the parts over `P`**, for the data of the recursion: the restriction of an exact decomposition of `Ψ(x)` near the identity carries the field of discs of the key of `P.y`. -/
theorem exists_blockDiscStep (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) (hy : P.y.IsMarked) (hlt : DataKeys.Lt δ ((.block, P.y.cls) : Position × BClass H) (.block, b)) {X Y : ChartData δ} (hY : Y.IsFull) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)) :
    letI := p.blockPartition; letI := P.y.blockPartition
    ∀ U : ∀ b, CompCharts (p.piece b), ∃ (f : P.y.floorPieces → p.floorPieces) (hf : P.PieceOver f) (d' : P.y.floorPieces → DiscFam δ),
      ∀ᶠ σ in atTop, DiscStepAt hf U Φ Ψ (fun b' => (𝒟 ((markedDataKeys δ).key ((.block, b) : Position × BClass H) p b')).d) d' (𝒟 (.block, P.y.cls)).d σ := by
  let _ := p.blockPartition
  let _ := P.y.blockPartition
  intro U
  obtain ⟨k1, -, k3, k4⟩ := mem_prodSols.1 hp
  have hm : p.IsMarked := k1.1 rfl
  obtain ⟨f, hf, f0, fpos, f1⟩ := P.exists_pieceOver hm hP hy
  -- the data at `P.y`
  obtain ⟨hE, hs⟩ := key_of_partData hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hp P hP hy
  have hs := hs hlt
  have hg := h𝒟.2 _ hE hlt
  have hM : (markedDataKeys δ).Mem ((.block, P.y.cls) : Position × BClass H) P.y := ⟨fun _ => hy, rfl⟩
  have hcyl := cylHolomorphic_of_mem_sols hg hs
  let κ : P.y.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, P.y.cls) : Position × BClass H) P.y k
  have hps : ∀ k, (buildingClass δ (P.y.piece k), t) ∈ (𝒟 (κ k)).sols := by
    rcases top_eq_zero_or_mem_prodSols hg hs with ⟨h1, h2⟩ | h1
    · intro k
      obtain ⟨h3, g, -⟩ := (markedDataKeys δ).piece_iso _ P.y hM h1 h2 k
      rw [show κ k = _ from h3, show buildingClass δ (P.y.piece k) = buildingClass δ P.y from buildingClass_eq.2 ⟨g⟩]
      exact hs
    · exact (mem_prodSols.1 h1).2.2.2
  have hne : ∀ k, ¬ (markedDataKeys δ).IsEmpty (κ k) := fun k => h𝒟.notMem_empty ⟨_, (hps k).1⟩
  have hltk : ∀ k, DataKeys.Lt δ (κ k) (.block, b) := fun k => by
    rcases (markedDataKeys δ).key_lt _ P.y hM ((markedDataKeys δ).ht_lt_top hc _) hne k with h5 | ⟨-, -, h5⟩
    · exact DataKeys.Lt.trans h5 hlt
    · rw [show κ k = _ from h5]; exact hlt
  have hgk : ∀ k, IsGood R stdRho 𝒟 (κ k) := fun k => h𝒟.2 _ (hne k) (hltk k)
  choose V' hV' hV'' using fun k => (hgk k).disc ((markedDataKeys δ).free_key _ P.y hM k)
  have hV2 : ∀ k, P.y.piece k ∈ V' k := fun k => hV'' k _ ⟨_, hps k, rfl⟩
  have hco := isCoherentAt_part hg (Or.inl rfl) hM hcyl hps
  obtain ⟨W, hW, hW'⟩ := hg.disc (Or.inl rfl)
  obtain ⟨Ψc, hΨ⟩ := hf.exists_pieceIso U
  -- the data at `p`
  let κp : p.floorPieces → Position × BClass H := fun k => (markedDataKeys δ).key ((.block, b) : Position × BClass H) p k
  have hgp : ∀ k, IsGood R stdRho 𝒟 (κp k) := fun k => (h𝒟.isGood_piece hc hp k).2.2
  choose Vp hVp hVp' using fun k => (hgp k).disc ((markedDataKeys δ).free_key _ p k1 k)
  have hVp2 : ∀ k, p.piece k ∈ Vp k := fun k => hVp' k _ ⟨_, k4 k, rfl⟩
  have hκ : ∀ k, k ≠ none → κ k = κp (f k) := fun k hk => by
    obtain ⟨g, -⟩ := hf.exists_iso k
    obtain ⟨g', -⟩ := exists_iso_part (hf.isPart k) (f1 k hk).2.1
    exact Prod.ext (fpos k) (cls_eq_of_iso (g.trans g')).symm
  have hfn : ∀ k, f k ≠ none → k ≠ none := fun k h1 h2 => h1 (h2 ▸ f0)
  -- the blocks
  have hκ0 : κ none = (.block, (P.y.piece (none : P.y.blockPartition.idx)).cls) := key_none' P.y _
  have hκp0 : κp (f none) = (.block, (p.piece (f none)).cls) := (show ∀ b', b' = none → κp b' = (.block, (p.piece b').cls) by rintro _ rfl; exact key_none' p _) _ f0
  have m1 : (P.y.piece (none : P.y.blockPartition.idx)).IsMarked := ((markedDataKeys δ).mem_key _ P.y hM none).1 (congrArg Prod.fst hκ0)
  have m2 : (p.piece (f none)).IsMarked := ((markedDataKeys δ).mem_key _ p k1 (f none)).1 (congrArg Prod.fst hκp0)
  obtain ⟨N₁, a1, a2, a3⟩ := exists_nhds_isBlockNear_of_sols hc h𝒟 hinv m1 (Building.isPlain_piece _).top (hκ0 ▸ hltk none) (hκ0 ▸ hps none)
  have e1 : DataKeys.Lt δ (κp (f none)) (.block, b) := (h𝒟.isGood_piece hc hp (f none)).2.1
  have e2 : (buildingClass δ (p.piece (f none)), t) ∈ (𝒟 (κp (f none))).sols := k4 (f none)
  rw [hκp0] at e1 e2
  obtain ⟨N₂, b1, b2, b3⟩ := exists_nhds_isBlockNear_of_sols hc h𝒟 hinv m2 (Building.isPlain_piece _).top e1 e2
  have hVo := fun k => isOpen_buildingClass_image R (hV' k).toIsLevelOpen
  have key : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k := fun k => by
    filter_upwards [(U (f k)).eventually_part_mem (hf.T_nonempty U k) (Ψc k) (hVo k).1 (mem_image_of_mem _ (hV2 k))] with q h hq hW using ((hVo k).2 _).1 (h hq hW)
  have key1 := (U (f none)).eventually_part_mem (hf.T_nonempty U none) (Ψc none) a1 a2
  have hdb : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k ∧
      ∀ z ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos, DiscAlong (Building.partIncl hW) z ((𝒟 (κ k)).d (Building.part hW) z) ((𝒟 (κp (f k))).d ((U (f k)).X.glued q hq) (Building.partIncl hW z)) := fun k => by
    by_cases hk : k = none
    · subst hk
      filter_upwards [key none, key1, (U (f none)).eventually_mem b1 b2] with q h1 h2 h3 hq hW
      obtain ⟨u1, u2, u3⟩ := a3 _ (h2 hq hW)
      obtain ⟨w1, w2, w3⟩ := b3 _ (h3 hq)
      refine ⟨h1 hq hW, ?_⟩
      rw [hκ0, hκp0]
      exact fun z hz => w3.discAlong hW (w1.mark_subset_part hW u1) u1 u2 u3 hz
    · filter_upwards [key k] with q h1 hq hW
      rw [← hκ k hk]
      exact ⟨h1 hq hW, fun z hz => discAlong_univ (hV' k).natural hW (hf.T_eq_univ U (f1 k hk).2.1 hq) (h1 hq hW) hz⟩
  refine ⟨f, hf, fun k => (𝒟 (κ k)).d, ?_⟩
  filter_upwards [eventually_discsAt Ψ Ψc hV' hV2 (uniqueEndsNearId P.y _) hW (hW' _ ⟨_, hs, rfl⟩) hco hY fun k => (U (f k)).fullT _ _, eventually_ge_atTop 0,
    eventually_all.2 fun b' => eventually_isRatio (U b').X (hVp b') ((hVp b').invariant _ _ ⟨(U b').Φ⟩ (hVp2 b'))] with σ h1 h2 h3
  exact exists_partDiscStep hf U hΨ (fun k => (hV' k).natural) hdb h2 h3 h1

end Main

end SFT
