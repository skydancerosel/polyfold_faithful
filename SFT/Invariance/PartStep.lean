import SFT.Invariance.PartNear
import SFT.Invariance.CarriedPart
import SFT.Invariance.DecompositionPartValue
import SFT.Invariance.BlockInvariants
import SFT.Perturbation.InductionGoodAt
import SFT.Perturbation.ProductFormulaPart

/-!
# The collar formula at a part of the members near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `P` be a part of `p`, and let `D` be an exact decomposition of the member `Ψ(x)` of a chart at `p`, near the identity. For a part `S` of `Ψ(x)` which lies over `P` the restriction of `D` to `S` is a decomposition of `S` into members of charts at the pieces of `P.y`.

* `exists_partOf`: the points of `D` over `S`.
* **`exists_partStep`**: the value of `Λ` at `S` is given by the collar formula for the restriction of `D`, if this holds near `P.y`.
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

/-- Neighbourhoods for the pieces `f(k)` give neighbourhoods for all pieces. -/
theorem exists_nhds_pull {K K' : Type} [Finite K'] {A : K → Type} [∀ b, TopologicalSpace (A b)] {c : ∀ b, A b} {f : K' → K} {W : ∀ k, Set (A (f k))} (hW : ∀ k, W k ∈ 𝓝 (c (f k))) :
    ∃ Ub : ∀ b, Set (A b), (∀ b, Ub b ∈ 𝓝 (c b)) ∧ ∀ q : ∀ b, A b, (∀ b, q b ∈ Ub b) → ∀ k, q (f k) ∈ W k := by
  refine ⟨fun b => ⋂ k, {a | ∀ h : b = f k, h ▸ a ∈ W k}, fun b => iInter_mem.2 fun k => ?_, fun q hq k => mem_iInter.1 (hq (f k)) k rfl⟩
  by_cases h : b = f k
  · subst h
    filter_upwards [hW k] with a ha _ using ha
  · exact univ_mem' fun a h' => absurd h' h

variable {X Y : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)}

/-- **The points of the decomposition over `S`** are those of the components of the pieces `f(k)` in `P`. -/
theorem exists_partOf {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (U b).X.Sp 0} {hq : ∀ b, q b ∈ (U b).X.O} {ρ : EndStraightening H} {L : ℝ} {db : p.floorPieces → DiscFam δ} (D : Decomposition ρ L db (fun b => (U b).X.glued (q b) (hq b)) (X.glued x hx))
    {S : Set (X.glued x hx).dom.S} (hS : (X.glued x hx).data.IsPart S 0 0)
    (hover : ∀ b, ∀ s ∈ MultiDisks.dom (U b).X.𝓕.𝔅.𝒟 (gluePar (q b).1), (⟨b, (U b).X.pr (q b) s⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → (D.Θ ⟨b, (U b).X.pr (q b) s⟩ ∈ S ↔ ptAt (fun b => (U b).Φ) b s ∈ P.W))
    (hW : ∀ k, ((U (f k)).X.glued (q (f k)) (hq (f k))).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0) : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k} := by
  refine ⟨hS, hf.inj, hW, ?_⟩
  rintro ⟨b, y⟩ hy
  obtain ⟨s, hs, rfl⟩ := ChartData.exists_pr (X := (U b).X) (q b) y
  refine (hover b s hs hy).trans ?_
  have h1 : ptAt (fun b => (U b).Φ) b s = p.pieceIncl b ((readIso (U b).Φ).φ.φ s) := congrArg (p.pieceIncl b) (ptAt_symm_eq (U b).Φ s)
  rw [h1]
  constructor
  · intro h
    obtain ⟨k, -, rfl, -⟩ := hf.exists_mem b _ ((p.dom.range_incl _).subset ⟨_, rfl⟩) h
    exact ⟨k, _, ((U (f k)).mem_iff (hf.isPart k) (Building.isPlain_piece (f k)).top s).1 h, rfl⟩
  · rintro ⟨k, y, hy', h⟩
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h2
    exact ((U (f k)).mem_iff (hf.isPart k) (Building.isPlain_piece (f k)).top s).2 hy'

variable {Ψc : ∀ k, Building.Iso (P.y.piece k) ((hf.Y U k).glued (hf.Y U k).center (hf.Y U k).center_mem)}
  (hΨ : ∀ k z, P.ε (P.y.pieceIncl k ((Ψc k).φ.symm.φ ((hf.Y U k).pr (hf.Y U k).center z))) = ptAt (fun b => (U b).Φ) (f k) ((U (f k)).incl _ (hf.T_nonempty U k) z))

include hΨ in
/-- **The collar formula at the parts over `P`.** -/
theorem exists_partStep {db : p.floorPieces → DiscFam δ} {d' : P.y.floorPieces → DiscFam δ} {Λ' : P.y.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0} {O : Set (BldSpace δ)} {V' : P.y.floorPieces → Set (Building H 3 (δ.δ 0).δ)} (hm : P.y.IsMarked) (hY : Y.IsFull)
    (hd' : ∀ k, Natural (V' k) (d' k))
    (hdb : ∀ k, ∀ᶠ q in 𝓝 (U (f k)).X.center, ∀ (hq : q ∈ (U (f k)).X.O) (hW : ((U (f k)).X.glued q hq).data.IsPart {ζ | ζ.1 ∈ hf.T U k} 0 0), Building.part hW ∈ V' k ∧
      ∀ z ∈ (Building.part hW).data.neg ∪ (Building.part hW).data.pos, DiscAlong (Building.partIncl hW) z (d' k (Building.part hW) z) (db (f k) ((U (f k)).X.glued q hq) (Building.partIncl hW z)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hrat : ∀ b, ∀ᶠ q in 𝓝 (U b).X.center, ∀ z (hz : z ∈ (U b).X.B.neg ∪ (U b).X.B.pos), IsRatio (U b).X (db b) σ hz q)
    (hval : ∃ U' : ∀ k, Set ((hf.Y U k).Sp 0), (∀ k, U' k ∈ 𝓝 (hf.Y U k).center) ∧ ∃ 𝒩' : PieceTest Ψ Ψc, ∀ᶠ L in atTop, ∀ᶠ r in 𝓝 Y.center, ValueAt Ψ Ψc d' Λ' Λ σ U' 𝒩' L r)
    (hdepth : ∃ ℓ : ℝ, ∀ᶠ r in 𝓝 Y.center, ∀ (hr : r ∈ Y.O) (γ : Building H 3 (δ.δ 0).δ), buildingClass δ γ ∈ O → ∀ e : (Y.glued r hr).dom.Iso γ.dom, BuildingData.AgreesAlong e (Y.glued r hr).data γ.data (ChartData.hidden r ℓ) → SameAlong Λ e) :
    ∃ Ub : ∀ b, Set ((U b).X.Sp 0), (∀ b, Ub b ∈ 𝓝 (U b).X.center) ∧ ∃ 𝒩₂ : PieceTest (Xb := fun b => (U b).X) Φ fun b => (U b).Φ, ∀ᶠ L in atTop, ∀ ℓ : ℝ, ∃ U₁ ∈ 𝓝 Y.center, ∃ (𝒩₁ : PartTest Φ P Ψ) (ℓ₁ : ℝ), ∀ ℓ' ≥ ℓ₁, ∀ᶠ x in 𝓝 X.center,
      ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (hS : (X.glued x hx).data.IsPart S 0 0) (r : Y.Sp 0) (hr : r ∈ Y.O) (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom), r ∈ U₁ → IsVisibleAlong Φ P Ψ 𝒩₁ ℓ' hx hS hr e →
        buildingClass δ (Building.part hS) ∈ O → ∀ (hα : (X.glued x hx).IsPlain) (q : ∀ b, (U b).X.Sp 0) (hq : ∀ b, q b ∈ (U b).X.O) (hβ : ∀ b, ((U b).X.glued (q b) (hq b)).IsPlain) (D : Decomposition stdRho L db (fun b => (U b).X.glued (q b) (hq b)) (X.glued x hx))
          (hD : D.IsExact fun b => normDiscs (U b).X (db b) σ (q b) (hq b)) (hL : 0 < L), (∀ b, q b ∈ Ub b) → D.IsNearId Φ (fun b => (U b).Φ) 𝒩₂ (Building.Iso.refl _) (fun _ => Building.Iso.refl _) → (∀ y ∈ D.shallow (L + 4), D.Θ y ∉ hiddenT x ℓ) →
            (∀ b, ∀ s ∈ MultiDisks.dom (U b).X.𝓕.𝔅.𝒟 (gluePar (q b).1), (⟨b, (U b).X.pr (q b) s⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) → (D.Θ ⟨b, (U b).X.pr (q b) s⟩ ∈ S ↔ ptAt (fun b => (U b).Φ) b s ∈ P.W)) →
              ∃ (P' : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k}) (hd : P'.Discs d'), ∀ θ : (Building.part hS).Forms, (P'.restr hβ isStraightening_stdRho hα hd hD hL).IsCollarValue Λ' θ (Λ (formClass (Building.part hS) θ)) := by
  classical
  obtain ⟨U', hU', 𝒩', hV⟩ := hval
  obtain ⟨ℓd, hℓd⟩ := hdepth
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
  filter_upwards [hV, eventually_all.2 fun k => eventually_all.2 fun i => eventually_ge_atTop (M k i - 4)] with L hVL hLM ℓ
  obtain ⟨U₂, hU₂, 𝒩₃, ℓ₁, hH⟩ := exists_hidden_subset Φ P Ψ ℓ
  have hmark : ∀ᶠ r in 𝓝 Y.center, ∀ hr : r ∈ Y.O, (Y.glued r hr).IsMarked := by
    filter_upwards [hY.eventually_class_mem ((markedDataKeys δ).isClopen_memSet ((.block, P.y.cls) : Position × BClass H)).isOpen (by
      obtain ⟨Θ, -⟩ := Y.exists_isoCenter
      have h1 : buildingClass δ P.y ∈ (markedDataKeys δ).memSet ((.block, P.y.cls) : Position × BClass H) := ((markedDataKeys δ).mem_memSet _ _).2 ⟨fun _ => hm, rfl⟩
      exact (buildingClass_eq.2 ⟨Ψ.trans Θ.symm⟩ : buildingClass δ P.y = _) ▸ h1)] with r h hr
    exact (((markedDataKeys δ).mem_memSet _ _).1 (h hr)).1 rfl
  obtain ⟨𝒩₄, h𝒩₄⟩ := IsVisibleAlong.exists_union (Φ := Φ) (P := P) (Ψ := Ψ) (ι := Bool) fun t => cond t 𝒩₁ 𝒩₃
  refine ⟨_, inter_mem (inter_mem hU₁ hU₂) (inter_mem hVL (inter_mem hℓd hmark)), 𝒩₄, max ℓ₁ ℓd, fun ℓ' hℓ' => ?_⟩
  filter_upwards [hB, hH ℓ' ((le_max_left _ _).trans hℓ')] with x hBx hHx hx S hS r hr e hrU hvis hSO hα q hq hβ D hD hL hqU hnear hvisD hover
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hrU
  have v1 := h𝒩₄ hvis true
  have v2 := h𝒩₄ hvis false
  -- the parts of the buildings of `D`
  choose q' hq' PI hW Ψ' m1 m2 using fun k => (hUb' q hqU k).1 (hq (f k))
  have hdisc := fun k => (hUb' q hqU k).2.1 (hq (f k)) (hW k)
  let P' : D.PartOf S f fun k => {ζ | ζ.1 ∈ hf.T U k} := exists_partOf hf U D hS hover hW
  have hd : P'.Discs d' := fun k z hz => (hdisc k).2 z hz
  refine ⟨P', hd, ?_⟩
  have hE := P'.restr_isExact hβ isStraightening_stdRho hα hd hD hL
  have hγ : (Building.part hS).IsPlain := hα.part hS
  have hYr : (Y.glued r hr).IsPlain := by
    have h1 : (Y.glued r hr).data.top = 0 := by
      obtain ⟨z, hz, -⟩ := (Y.glued r hr).isBuilding.nontrivial (Y.glued r hr).data.top le_rfl
      rw [← hz, ← hvis.agrees.floor z]
      exact Nat.le_zero.1 (((Building.part hS).isBuilding.floor_le _).trans hγ.top.le)
    exact ⟨h1, (r5 hr).not_isTrivialCyl le_rfl (δ.δ 0).pos h1⟩
  have hag : BuildingData.AgreesAlong e (Y.glued r hr).data (Building.part hS).data (ChartData.hidden r ℓ') := hvis.agrees
  have hav : ∀ y ∈ (P'.restr hβ isStraightening_stdRho hα hd hD hL).shallow (L + 4), ∀ ζ ∈ ChartData.hidden r ℓ', e.φ ζ ≠ (P'.restr hβ isStraightening_stdRho hα hd hD hL).Θ y := fun y hy ζ hζ h => by
    have hy' := (P'.mem_restr_shallow hβ isStraightening_stdRho hα hd hD hL).1 hy
    have h1 := hHx hx S 0 hS r hr e r2 v2 ζ hζ
    refine hvisD _ hy' ?_
    rw [← P'.incl_restr hβ isStraightening_stdRho hα hd hD hL (hD.shallow_dom hL hy'), ← h]
    exact h1
  obtain ⟨D', c1, c2, -, c4⟩ := Decomposition.exists_carried hL hE hγ hr hYr e hag hav
  refine c4 Λ (r4 hr (Building.part hS) hSO e (hag.mono (hidden_anti r ((le_max_right _ _).trans hℓ')))) Λ' ?_
  refine r3 hr _ (Building.Iso.refl _) q' (fun k => (PI k).hq) P'.bld Ψ' D' (fun k => (hq' k).1) (c1.mono fun k z hz h ⟨h', a1, a2⟩ => m2 k (hd' k) (hdisc k).1 σ z hz ((hdisc k).2 z hz) h h' a1 a2) fun k i z hz => ?_
  -- near the identity
  have hz' := (hq' k).2 i z hz
  have g1 : Building.partIncl (hW k) ((Ψ' k).φ.symm.φ ((hf.Y U k).pr (q' k) z)) = (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z) := m1 k z hz'
  have g2 : (⟨f k, (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z)⟩ : Σ b, ((U b).X.glued (q b) (hq b)).dom.S) ∈ D.shallow (L + 4) := by
    have h1 := (hUb' q hqU k).2.2 i (hq (f k)) D _ hD (f k) (Building.Iso.refl _) (fun x h' hh => ⟨h', hh, Eventually.of_forall fun _ => rfl⟩) _ ⟨z, hz, rfl⟩
    exact fun e he hp => lt_of_le_of_lt (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hLM k i])) (h1 e he hp)
  refine hBx hx S 0 hS r hr e ℓ' r1 v1 (fun b y => D.Θ ⟨b, (U b).X.pr (q b) y⟩) (fun b i y hy => hnear b i y hy) k i z hz _ ?_
  have g3 : P'.j ⟨k, (Ψ' k).φ.symm.φ ((hf.Y U k).pr (q' k) z)⟩ = ⟨f k, (U (f k)).X.pr (q (f k)) ((U (f k)).incl _ (hf.T_nonempty U k) z)⟩ := congrArg (Sigma.mk (f k)) g1
  refine (congrArg _ (c2 _)).trans ((P'.incl_restr hβ isStraightening_stdRho hα hd hD hL ?_).trans (congrArg D.Θ g3))
  rw [g3]; exact hD.shallow_dom hL g2

end SFT
