/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PiecesNearPart
import SFT.Building.FamConvLimit

/-!
# The pieces of a building near `B` are members of the family of the piece

Source: Y. Eliashberg, A. Givental, H. Hofer, *Introduction to symplectic field theory* (2000), 1.6; F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in symplectic field theory* (2003), 9.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.

* `IsPieceAt.bld`: the piece over `W` of the member with parameter `p`;
* **`exists_piece_conv`**: if the member with parameter `p` is holomorphic off the core at the depth `ℓ₀` and on the trivial cylinders of `B`, and `p` is near the centre, then its piece over `W` is a member of the family of the piece with a parameter near the centre.
  The isomorphism maps `[y]` to `[ε y]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {P₀ F₀ : Set (NodedSurface.sigma Y).S} {P₀' F₀' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P₀ F₀} {𝓕' : BuildingFamily B' P₀' F₀'}
  {L : BaseLoops B N} {L' : BaseLoops B' N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {v₀' : (ZSp δ hB' N) 0}
  {W : Set (NodedSurface.sigma Y).S} {lo hi : ℕ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The piece over `W`** of the member with parameter `p`. -/
def IsPieceAt.bld {p : (𝓕.PSp N hB) 0} (h : IsPieceAt 𝓕 L β W lo hi p) : Building H 3 (δ.δ 0).δ := ⟨_, _, h.isPart.isBuilding h.isBuilding le_rfl (δ.δ 0).pos⟩

/-- The punctures of a part are its points which are punctures. -/
theorem _root_.SFT.BuildingData.IsPart.punct_iff {X : NodedSurface} {D : BuildingData H X} {W : Set X.S} {l h k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hp : D.IsPart W l h) (hD : D.IsBuilding k δ₁) (y : (X.clopen hp.clopen).S) :
    X.incl hp.clopen y ∈ D.punct ↔ y ∈ (D.restrict hp.clopen l h).punct := or_congr ((hp.isRestr hD).posAll y) ((hp.isRestr hD).negAll y)

namespace FamConv

variable {ι : Type} {l : Filter ι} {αs ys : ι → Building H 3 (δ.δ 0).δ}

/-- **`Φ` embeds the surface of `𝓕'` in the surface of `𝓕`**, and `(a ∘ Φ - D, u ∘ Φ)` is the piece over `W` of the member with parameter `p`, by an isomorphism which maps `[y]` to `[ε y]`. -/
def PieceLink (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β v₀' l ys) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (i : ι) {p : (𝓕.PSp N hB) 0} (hq : IsPieceAt 𝓕 L β W lo hi p) (D : ℝ) (Φ : (C'.srf i).S → (C.srf i).S) : Prop :=
  IsLink C C' ε i Φ ∧ ∃ (hbd : (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ ζ) - D) (fun ζ => C.u' i (Φ ζ))).IsBuilding 3 (δ.δ 0).δ)
    (F : Building.Iso (⟨_, _, hbd⟩ : Building H 3 (δ.δ 0).δ) hq.bld), ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) →
      (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).incl hq.isPart.clopen (F.φ.φ (𝓕'.prP (C'.pp i) y)) = 𝓕.prP p (ε y)

/-- **One step**: the isomorphism of the domains gives the embedding `Φ` of the surface of `𝓕'` in the surface of `𝓕`, and the piece with the maps `(a ∘ Φ - D, u ∘ Φ)`. -/
theorem exists_piece_link (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β v₀' l ys) (i : ι) {p : (𝓕.PSp N hB) 0} {p' : (𝓕'.PSp N hB') 0} (hpg : p.1 ∈ glueDom hB) (hq : IsPieceAt 𝓕 L β W lo hi p)
    (gC : gluePar (C.pp i).1 = gluePar p.1) (gC' : gluePar (C'.pp i).1 = gluePar p'.1)
    (vC : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 q = (C.a' i (𝓕.prP (C.pp i) q), L.emb (C.u' i (𝓕.prP (C.pp i) q))))
    (tC : ∀ hb₀ : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕.prP (C.pp i) y) = 𝓕.prP p y)
    (tC' : ∀ hb₀ : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ, ∃ (hb : (𝓕'.gluedData (C'.pp i) (C'.a' i) (C'.u' i)).IsBuilding 3 (δ.δ 0).δ)
      (Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩), ∀ y, Θ.φ.φ (𝓕'.prP (C'.pp i) y) = 𝓕'.prP p' y)
    {ℓ : ℝ} (hA : PieceAgrees 𝓕 𝓕' L L' β W lo hi ε p p' ℓ) (D : ℝ) :
    ∃ Φ : (C'.srf i).S → (C.srf i).S, PieceLink C C' ε i hq D Φ := by
  obtain ⟨-, -, hbp', hA⟩ := hA
  obtain ⟨e, he, hpr⟩ := hA hq.isPart.clopen
  obtain ⟨hb, Θ, hΘ⟩ := tC hq.isBuilding
  obtain ⟨hb', Θ', hΘ'⟩ := tC' hbp'
  let X := MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)
  let F₀ : (C'.srf i).Iso (X.clopen hq.isPart.clopen) := Θ'.φ.trans e
  let Φ : (C'.srf i).S → (C.srf i).S := fun ζ => Θ.φ.symm.φ (X.incl hq.isPart.clopen (F₀.φ ζ))
  have hF : ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) → X.incl hq.isPart.clopen (F₀.φ (𝓕'.prP (C'.pp i) y)) = 𝓕.prP p (ε y) := fun y hy hy' => by
    rw [gC'] at hy
    rw [gC] at hy'
    refine Eq.trans (congrArg (fun z => X.incl hq.isPart.clopen (e.φ z)) (hΘ' y)) (hpr y hy hy')
  have hs : ∀ y, Θ.φ.symm.φ (𝓕.prP p y) = 𝓕.prP (C.pp i) y := fun y => by
    rw [← hΘ y]; exact Θ.φ.φ.symm_apply_apply _
  have h0 := ((Θ'.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅).trans he)
  -- the maps
  have hmap : ∀ ζ, ζ ∉ (𝓕'.gluedData (C'.pp i) (C'.a' i) (C'.u' i)).punct →
      (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).a (X.incl hq.isPart.clopen (F₀.φ ζ)) = C.a' i (Φ ζ) ∧ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u (X.incl hq.isPart.clopen (F₀.φ ζ)) = C.u' i (Φ ζ) := fun ζ hζ => by
    have h1 : X.incl hq.isPart.clopen (F₀.φ ζ) ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct := fun h => hζ ((h0.punct ζ).1 ((hq.isPart.punct_iff hq.isBuilding _).1 h))
    obtain ⟨q, hqd, hqe⟩ := MultiDisks.exists_rep (𝓕.agrees_parO p) (X.incl hq.isPart.clopen (F₀.φ ζ))
    have h2 : q ∉ B.punct := fun h => h1 ((glueBuilding_punct (𝓕.agrees_parO p) hpg).ge ⟨q, ⟨h, hqd⟩, hqe⟩)
    have h3 := vC q hqd h2
    have h4 : Φ ζ = 𝓕.prP (C.pp i) q := by
      change Θ.φ.symm.φ (X.incl hq.isPart.clopen (F₀.φ ζ)) = _
      rw [← hqe]; exact hs q
    have h5 : glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (X.incl hq.isPart.clopen (F₀.φ ζ)) = (C.a' i (Φ ζ), L.emb (C.u' i (Φ ζ))) := by
      rw [h4]; exact (congrArg (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1) hqe).symm.trans h3
    exact ⟨congrArg Prod.fst h5, glueQ_eq _ (congrArg Prod.snd h5)⟩
  have hag : AgreesAlong F₀ (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ ζ) - D) (fun ζ => C.u' i (Φ ζ))) ((glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).restrict hq.isPart.clopen (floorIndex p.1.1 lo) (floorIndex p.1.1 hi)) ∅ :=
    { neg := h0.neg, mark := h0.mark, pos := h0.pos, floor := h0.floor, orbit := h0.orbit, angle := h0.angle
      comm_u := fun x hx _ => (hmap x hx).2
      comm_a := ⟨fun _ => D, fun x hx _ => (hmap x hx).1.trans (sub_add_cancel _ _).symm⟩ }
  have hbR := hq.isPart.isBuilding hq.isBuilding le_rfl (δ.δ 0).pos
  have htop : (𝓕'.gluedData (C'.pp i) (C'.a' i) (C'.u' i)).top = ((glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).restrict hq.isPart.clopen (floorIndex p.1.1 lo) (floorIndex p.1.1 hi)).top := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, -⟩ := hb'.nontrivial _ le_rfl
      rw [← hx, ← h0.floor]; exact hbR.floor_le _
    · obtain ⟨x, hx, -⟩ := hbR.nontrivial _ le_rfl
      obtain ⟨x, rfl⟩ := F₀.surjective x
      rw [← hx, h0.floor]; exact hb'.floor_le _
  have hbd := (hbR.pull F₀ le_rfl (δ.δ 0).pos).congr (fun o => ((δ.δ 0).pos o).le) hag.rel.symm (funext fun x => (hag.orbit x).symm) htop
  refine ⟨Φ, ⟨?_, fun y hy hy' => ?_⟩, hbd, Building.Iso.ofRel (α := ⟨_, _, hbd⟩) (β := hq.bld) F₀ hag.rel, hF⟩
  · exact (NodedSurface.isEmb_iso Θ.φ.symm).comp ((NodedSurface.isEmb_incl X hq.isPart.clopen).comp (NodedSurface.isEmb_iso F₀))
  · change Θ.φ.symm.φ (X.incl hq.isPart.clopen (F₀.φ (𝓕'.prP (C'.pp i) y))) = _
    rw [hF y hy hy']; exact hs _

end FamConv

/-- The sum of the shifts over glued interfaces: the heights of the floors of `W` and of the piece differ by one number. -/
theorem _root_.SFT.KeptFloors.exists_shift {K : ℕ → Prop} {l h t : ℕ} {f : ℕ → ℕ} (F : KeptFloors K l h t f) {n : ℕ} {r : Fin n → ℝ} (G : GluedNextTo K l h r) (hn : h ≤ n) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1)
    (hg : ∀ m : Fin n, l ≤ m → (m : ℕ) < h → r m ≠ 0) : (∀ m : Fin t, chainPar r (f m) (f (m + 1)) ≠ 0) ∧
      ∃ D : ℝ, ∀ (m : ℕ) (hm : m ≤ t) (hf : f m < n + 1), gluedShift r ⟨f m, hf⟩ = gluedShift (fun i : Fin t => chainPar r (f i) (f (i + 1))) ⟨m, by omega⟩ + D := by
  have h2 : ∀ m : Fin t, chainPar r (f m) (f (m + 1)) ≠ 0 := fun m => (KeptFloors.chainPar_ne_iff h0 h1).2 fun i h3 h4 =>
    hg i ((F.le_of m m.2.le).1.trans h3) (h4.trans_le (F.le_of (m + 1) m.2).2)
  refine ⟨h2, gluedShift r ⟨f 0, by have := (F.le_of 0 (Nat.zero_le _)).2; omega⟩ - gluedShift (fun i : Fin t => chainPar r (f i) (f (i + 1))) ⟨0, by omega⟩, fun m hm hf => ?_⟩
  have h3 := F.gluedShift_eq G hn h0 h1 (Nat.zero_le m) hm (floorIndex_eq_of_ne (Nat.zero_le m) fun i _ _ => h2 i).symm
  exact (sub_eq_iff_eq_add.1 h3).trans (add_comm _ _)

/-- **The pieces of the members near the centre of a natural family.** Let `W` be a range of floors of `B` and `B'` the building of the floors of `W` which are not removed. There are neighbourhoods `V z`, such that for every natural family `𝓕` at `B` with discs in the sets `V z` there is a family `𝓕'` at `B'`, with the following property. If the member of `𝓕` with parameter `p` near the centre is holomorphic off the core at the depth `ℓ₀` and on the trivial cylinders of `B`, and all interfaces between the floors of `W` are glued, then the piece over `W` is a member of `𝓕'` with a parameter near the centre, by an isomorphism which maps `[y]` to `[ε y]`. -/
theorem exists_piece_conv [CompactSpace Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (hW : B.IsRange W lo hi) (hh : hi ≤ B.top) (hD : IsDrop B W hi B' ε)
    (hO : ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {ρ : ℝ} (_ : 𝓕.IsNat ρ) (_ : OneOnCyl B P)
      (_ : P.Finite) (_ : Disjoint P B.special) (_ : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
      {N : ℕ} (L : BaseLoops B N) (_ : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (_ : TargetProj L) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
      ∃ (𝓕' : BuildingFamily B' (ε ⁻¹' P) (ε ⁻¹' F)) (L' : BaseLoops B' N) (v₀' : (ZSp δ hB' N) 0), (∀ c', IsNatural (𝓕'.S.G c').𝔡 ∧ IsSplit (𝓕'.S.G c').𝔡) ∧ DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε ∧ LoopRestr L' L ε ∧ IsCenter 𝓕'.𝔅 L' v₀' ∧
        ∀ ℓ₀ : ℝ, 0 ≤ ℓ₀ → ∀ U' ∈ 𝓝 (𝓕'.pZero N hB' v₀'), ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ hq : IsPieceAt 𝓕 L β W lo hi p, (∀ m : Fin B.top, lo ≤ m → (m : ℕ) < hi → p.1.1 m ≠ 0) → (∃ α, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ p α) →
          ∃ p' ∈ U', (∀ m, 0 ≤ p'.1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ,
            (∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).punct, (glueMap β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1 ζ).2 ∈ range L'.emb) ∧
            ∃ F : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) hq.bld, ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) →
              (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).incl hq.isPart.clopen (F.φ.φ (𝓕'.prP p' y)) = 𝓕.prP p (ε y) := by
  classical
  obtain ⟨V, hV, key⟩ := exists_piece_near hB hB' hW hh hD hO
  refine ⟨V, hV, ?_⟩
  intro P F 𝓕 ρ h𝓕 h1 hPf hPs hst hdisc N L hγL R β hβ v₀ hv
  obtain ⟨𝓕', L', v₀', hnat, hDi, hLr, hv', f, KF, hf, hg⟩ := key 𝓕 h𝓕 h1 hPf hPs hst hdisc L hγL R hβ hv
  refine ⟨𝓕', L', v₀', hnat, hDi, hLr, hv', fun ℓ₀ hℓ U' hU' => ?_⟩
  obtain ⟨g, hgt, hgA⟩ := hg 2 zero_le_two
  let S : Set ((𝓕.PSp N hB) 0) := {p | IsPieceAt 𝓕 L β W lo hi p ∧ (∀ m : Fin B.top, lo ≤ m → (m : ℕ) < hi → p.1.1 m ≠ 0) ∧ ∃ α, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ p α}
  let l : Filter ((𝓕.PSp N hB) 0) := 𝓝[S] (𝓕.pZero N hB v₀)
  suffices h : ∀ᶠ p in l, ∀ hq : IsPieceAt 𝓕 L β W lo hi p, ∃ p' ∈ U', (∀ m, 0 ≤ p'.1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).punct, (glueMap β 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1 ζ).2 ∈ range L'.emb) ∧
      ∃ F : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) hq.bld, ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) →
        (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).incl hq.isPart.clopen (F.φ.φ (𝓕'.prP p' y)) = 𝓕.prP p (ε y) by
    filter_upwards [eventually_nhdsWithin_iff.1 h] with p h hq h2 h3 using h ⟨hq, h2, h3⟩ hq
  rcases l.eq_or_neBot with hl | hl
  · rw [hl]; exact eventually_bot
  have hS : ∀ᶠ p in l, p ∈ S := self_mem_nhdsWithin
  have hpt : Tendsto (fun p => p) l (𝓝 (𝓕.pZero N hB v₀)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : l ≤ 𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] (𝓕.pZero N hB v₀) := nhdsWithin_mono _ fun p hp => hp.1.nonneg
  have hA := (hgA.filter_mono hsub).and hS
  replace hgt := hgt.mono_left hsub
  -- the buildings
  let αs : (𝓕.PSp N hB) 0 → Building H 3 (δ.δ 0).δ := fun p => if h : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ then ⟨_, _, h⟩ else bld hB
  let ys : (𝓕.PSp N hB) 0 → Building H 3 (δ.δ 0).δ := fun p => if h : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO (g p)) (g p).1).IsBuilding 3 (δ.δ 0).δ then ⟨_, _, h⟩ else bld hB
  have hαs : ∀ p (h : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ), αs p = ⟨_, _, h⟩ := fun p h => dif_pos h
  have hys : ∀ p (h : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO (g p)) (g p).1).IsBuilding 3 (δ.δ 0).δ), ys p = ⟨_, _, h⟩ := fun p h => dif_pos h
  obtain ⟨C, hCr, hCv, hCi⟩ := FamConv.exists_of_params (αs := αs) (p := fun p => p) hβ hpt (by
    filter_upwards [hS] with p hp
    exact ⟨hp.1.nonneg, hp.1.isBuilding, hp.1.value, by rw [hαs p hp.1.isBuilding]; exact ⟨Building.Iso.refl _⟩⟩)
  obtain ⟨C', hCr', hCv', hCi'⟩ := FamConv.exists_of_params (αs := ys) (p := g) hβ hgt (by
    filter_upwards [hA] with p ⟨hp, hp'⟩
    obtain ⟨⟨a1, a2, a3, -⟩, -⟩ := hp hp'.1
    exact ⟨a1, a3, a2, by rw [hys p a3]; exact ⟨Building.Iso.refl _⟩⟩)
  -- holomorphic off the cores and on the trivial cylinders
  have hh' : HolCyl B J := by
    let αs' : (𝓕.PSp N hB) 0 → Building H 3 (δ.δ 0).δ := fun p => if h : ∃ α, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ p α then h.choose else bld hB
    refine holCyl_of_gluedHolOff (αs := αs') hβ hv hℓ hpt ?_
    filter_upwards [hS] with p hp
    rw [show αs' p = hp.2.2.choose from dif_pos hp.2.2]; exact hp.2.2.choose_spec
  have hol : C.HolOff (cylSet B) ℓ₀ := by
    filter_upwards [hS, hCi] with p ⟨_, _, α, _, hb, _, Ψ, hΨ⟩ h ζ k1 k2 k3 v
    obtain ⟨hbC, Θ, hΘ⟩ := h hb
    refine ((Θ.trans Ψ).holAt_iff ζ).1 (hΨ _ fun y hy e => k3 ⟨y, hy, Θ.φ.φ.injective ?_⟩) k1 k2 v
    exact (hΘ y).trans (Ψ.φ.φ.injective e)
  have hOd : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝓕.𝔅 p q := fun q p hq hk hp => h𝓕.isOrbitCylDiscs hB hp (hO q p hq hk hp)
  have hR := hD.isRestr hW hB hB'
  have hr1 : ∀ᶠ p in l, ∀ m : Fin B.top, p.1.1 m < 1 :=
    eventually_all.2 fun m => ((((continuous_apply m).comp (continuous_fst.comp continuous_fst)).tendsto (𝓕.pZero N hB v₀)).comp hpt).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hgl : ∀ᶠ p in l, p.1 ∈ glueDom hB := by
    filter_upwards [hS, hpt.eventually (((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds (mem_glueDom_of_zero rfl rfl).1)] with p hp h2 using ⟨h2, hp.1.nonneg⟩
  -- the heights
  have hsh : ∀ᶠ p in l, (∀ m : Fin B'.top, chainPar p.1.1 (f m) (f (m + 1)) ≠ 0) ∧ ∃ D : ℝ, ∀ (m : ℕ) (hm : m ≤ B'.top) (hf : f m < B.top + 1),
      gluedShift p.1.1 ⟨f m, hf⟩ = gluedShift (fun i : Fin B'.top => chainPar p.1.1 (f i) (f (i + 1))) ⟨m, by omega⟩ + D := by
    filter_upwards [hS, hr1] with p hp h2 using KF.exists_shift hp.1.next hh hp.1.nonneg h2 hp.2.1
  let D : (𝓕.PSp N hB) 0 → ℝ := fun p => if h : ∃ D : ℝ, ∀ (m : ℕ) (hm : m ≤ B'.top) (hf : f m < B.top + 1), gluedShift p.1.1 ⟨f m, hf⟩ = gluedShift (fun i : Fin B'.top => chainPar p.1.1 (f i) (f (i + 1))) ⟨m, by omega⟩ + D then h.choose else 0
  have hrC' : ∀ᶠ p in l, C'.r p = fun m : Fin B'.top => chainPar p.1.1 (f m) (f (m + 1)) := by
    filter_upwards [hA] with p ⟨hp, hp'⟩
    exact (hCr' p).1.trans (hp hp'.1).2.1
  have hd : ∀ᶠ p in l, ∀ y, gluedShift (C.r p) (flo hB (ε y)) = gluedShift (C'.r p) (flo hB' y) + D p := by
    filter_upwards [hsh, hrC'] with p ⟨_, h⟩ h2 y
    have h3 : D p = h.choose := dif_pos h
    have h4 := h.choose_spec (B'.floor y) (hB'.floor_le y) (by have := hB.floor_le (ε y); rw [hf] at this; omega)
    rw [(hCr p).1, h2, h3]
    refine Eq.trans (congrArg _ (Fin.ext ?_)) h4
    exact hf y
  -- the embeddings
  have hx₀ : Nonempty (NodedSurface.sigma Y).S := let ⟨x, _⟩ := hB.nontrivial 0 (Nat.zero_le _); ⟨x⟩
  have hlink : ∀ᶠ p in l, ∃ (hq : IsPieceAt 𝓕 L β W lo hi p) (Φ : (C'.srf p).S → (C.srf p).S), FamConv.PieceLink C C' ε p hq (D p) Φ := by
    filter_upwards [hA, hCv, hCi, hCi', hgl] with p ⟨h2, h3⟩ h4 h5 h6 h7
    exact ⟨h3.1, FamConv.exists_piece_link C C' p h7 h3.1 (hCr p).2 (hCr' p).2 h4 h5 h6 (h2 h3.1).1 (D p)⟩
  have hch : ∀ p, ∃ Φ : (C'.srf p).S → (C.srf p).S, (∃ (hq : IsPieceAt 𝓕 L β W lo hi p) (Φ : (C'.srf p).S → (C.srf p).S), FamConv.PieceLink C C' ε p hq (D p) Φ) →
      ∃ hq : IsPieceAt 𝓕 L β W lo hi p, FamConv.PieceLink C C' ε p hq (D p) Φ := fun p => by
    by_cases h : ∃ (hq : IsPieceAt 𝓕 L β W lo hi p) (Φ : (C'.srf p).S → (C.srf p).S), FamConv.PieceLink C C' ε p hq (D p) Φ
    · obtain ⟨hq, Φ, h2⟩ := h; exact ⟨Φ, fun _ => ⟨hq, h2⟩⟩
    · exact ⟨fun _ => 𝓕.prP (C.pp p) hx₀.some, fun h' => absurd h' h⟩
  choose Φ hch using hch
  have hΦ := hlink.mono hch
  -- equal maps off the discs of depth 2
  have hsame : ∀ᶠ p in l, ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp p).1), (∀ z ∈ B'.punct, y ∉ (𝓕'.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2))) →
      C.a' p (Φ p (𝓕'.prP (C'.pp p) y)) - D p = C'.a' p (𝓕'.prP (C'.pp p) y) ∧ C.u' p (Φ p (𝓕'.prP (C'.pp p) y)) = C'.u' p (𝓕'.prP (C'.pp p) y) := by
    filter_upwards [hA, hCv, hCv', hΦ, hd, hrC'] with p ⟨h2, h3⟩ h4 h5 ⟨_, h6, _⟩ h7 h8 y hy hyd
    rw [(hCr' p).2] at hy
    have hyp : y ∉ B'.punct := fun h => hyd y h ⟨0, by simp [Real.exp_nonneg], by
      have h9 := chart_hol (𝔅 := 𝓕'.𝔅) y
      rw [← h9.2.1, (𝓕'.𝔅.chart y).left_inv h9.1]⟩
    have hyq : y ∉ discPart 𝓕'.𝔅.chart B'.punct 2 := fun ⟨z, hz, h9, h10⟩ => hyd z hz ⟨_, mem_closedBall_zero_iff.2 h10.le, (𝓕'.𝔅.chart z).left_inv h9⟩
    obtain ⟨e0, e1, e2⟩ := (h2 h3.1).2.2 y hy hyp hyq
    have h11 : ε y ∉ B.punct := fun h => hyp (h.elim (fun h => .inl ((hR.posAll y).1 h)) fun h => .inr ((hR.negAll y).1 h))
    have h12 := h4 _ e0 h11
    have h13 := h5 _ hy hyp
    have h14 := h6.proj y (by rw [(hCr' p).2]; exact hy) (by rw [(hCr p).2]; exact e0)
    have h15 := h7 y
    rw [(hCr p).1, (hCr' p).1] at h15
    rw [h14]
    rw [h12, h13] at e1 e2
    refine ⟨?_, ?_⟩
    · change C.a' p _ = C'.a' p _ + _ at e2
      rw [e2, h15]; ring
    · have h16 : L.emb _ = L'.emb _ := e1
      rw [hLr.emb] at h16
      exact L.embedding.injective h16
  have hpos : ∀ᶠ p in l, ∀ z', 0 < C'.rr z' p := by
    filter_upwards [hsh, hrC', C'.r_nonneg] with p ⟨h2, _⟩ h3 h4 z'
    refine lt_of_le_of_ne (h4 _) fun h => h2 (ifaceIdx hB' z') ?_
    have h5 : C'.r p (ifaceIdx hB' z') = 0 := h.symm
    rwa [h3] at h5
  have hcut : ∀ᶠ p in l, ∀ m : Fin B.top, (m : ℕ) + 1 = lo ∨ (m : ℕ) = hi → C.r p m = 0 := by
    filter_upwards [hS] with p hp m hm
    rw [(hCr p).1]; exact hp.1.next.cut m hm
  obtain ⟨p', hp', hfin⟩ := FamConv.pieces_converge (Φ := Φ) (D := D) hn hβ h𝓕 h1 hv hv' hh' hγL hℓ hol hR hDi hLr (hΦ.mono fun p h => h.choose_spec.1) hpos hd
    (fun z' => FamConv.hasChain C C' hv hD hOd hf (by
      filter_upwards [hrC'] with p h m
      rw [h, (hCr p).1]) z')
    (fun y' => FamConv.hasEnd C hB' hv hW hD hOd hcut KF hf y') hsame (hΦ.mono fun p h => h.choose_spec.2.choose)
  filter_upwards [hp'.eventually hU', hfin, hΦ] with p h2 ⟨a1, hb, a2, a3, a4⟩ ⟨hq, _, hbd, G, hG⟩ hq'
  obtain ⟨Θ, hΘ⟩ := a4 hbd
  refine ⟨p' p, h2, a1, hb, a2, Θ.trans G, fun y hy hy' => ?_⟩
  refine Eq.trans (congrArg (fun z => (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).incl hq.isPart.clopen (G.φ.φ z)) (hΘ y)) (hG y (a3 ▸ hy) ?_)
  rw [(hCr p).2]; exact hy'

end SFT
