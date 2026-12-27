import SFT.Perturbation.PieceLimitsFree
import SFT.Perturbation.PieceLimitsLocal
import SFT.Building.DropCylinderInterface
import SFT.Building.DropCylinderDrop

/-!
# The glued surface of a building as a gluing at pairs of ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7 and 8; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

The surface which is glued from the domain `S` of a building with the plumbing parameters `a` is the gluing of `S` at the nodal pairs in the sense of `SFT/Building/StraightenSplitEnds.lean`.

* `Ends B`: the punctures and the nodal points; `BuildingDisks.ends`, `endPairs B a`: the discs and the nodal pairs with a constant `a ≠ 0`.
* **`isEndGluing_proj`**: the projection `S° → S_a` is the gluing; `isTop_ends`, `isGoodMap_proj`: the discs, and the projection as a holomorphic map.
* `IsEndGluing.pullback`: a gluing of a part of `S`, read on a surface `S'` which is mapped bijectively to this part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface BuildingDisks

/-! ## 1. Pull-back -/

/-- **A gluing of the part `U` of `S`, read on `S'`**, `ι : S' → S` injective with the image `U`; the ends of `S'` correspond to the ends of `U` which are glued. -/
theorem IsEndGluing.pullback {S S' T E E' : Type} {r : ℝ} {U : Set S} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} (H : IsEndGluing r U 𝔇 𝔓 Θ R) {ι : S' → S} (hι : Injective ι) (hr : range ι = U)
    {𝔇' : EndDiscs S' E'} {𝔓' : EndPairs E'} (ε : E' → E) (hε : InjOn ε 𝔓'.A) (hA : ∀ e, e ∈ 𝔓.A ↔ ∃ e' ∈ 𝔓'.A, ε e' = e) (hA' : ∀ e' ∈ 𝔓'.A, 𝔓'.σ e' ∈ 𝔓'.A) (hσ : ∀ e' ∈ 𝔓'.A, 𝔓.σ (ε e') = ε (𝔓'.σ e'))
    (hc : ∀ e' ∈ 𝔓'.A, 𝔓.c (ε e') = 𝔓'.c e') (hD : ∀ e' ∈ 𝔓'.A, ∀ p, p ∈ 𝔇'.D e' ↔ ι p ∈ 𝔇.D (ε e')) (hh : ∀ e' ∈ 𝔓'.A, ∀ p ∈ 𝔇'.D e', 𝔇'.h e' p = 𝔇.h (ε e') (ι p)) :
    IsEndGluing r univ 𝔇' 𝔓' (fun p => Θ (ι p)) R := by
  have hm : ∀ e' ∈ 𝔓'.A, ε e' ∈ 𝔓.A := fun e' he => (hA _).2 ⟨e', he, rfl⟩
  have hP := H.pairs
  have hdom : ∀ p, p ∈ 𝔓'.dom 𝔇' r univ ↔ ι p ∈ 𝔓.dom 𝔇 r U := fun p => by
    refine ⟨fun h => ⟨hr ▸ mem_range_self p, fun e he hce hpe => ?_⟩, fun h => ⟨mem_univ _, fun e' he hce hpe => ?_⟩⟩
    · obtain ⟨e', he', rfl⟩ := (hA e).1 he
      have h1 := (hD e' he' p).2 hpe
      rw [hc e' he', ← hh e' he' p h1]
      exact h.2 e' he' (by rwa [← hc e' he']) h1
    · rw [← hc e' he, hh e' he p hpe]
      exact h.2 _ (hm e' he) (by rwa [hc e' he]) ((hD e' he p).1 hpe)
  refine ⟨⟨fun _ _ => subset_univ _, fun e he p hp => ?_, fun e he z hz => ?_, fun e he p hp q hq h => ?_, fun e he e' he' p hp hp' => ?_⟩, ⟨hA', fun e he => ?_, fun e he h => ?_, fun e he => ?_, fun e he => ?_⟩, fun t => ?_, fun p hp q hq => ?_⟩
  · rw [hh e he p hp]; exact H.discs.lt _ (hm e he) _ ((hD e he p).1 hp)
  · obtain ⟨p, hp, h1⟩ := H.discs.onto _ (hm e he) z hz
    obtain ⟨p, rfl⟩ : p ∈ range ι := hr ▸ H.discs.sub _ (hm e he) hp
    have h2 := (hD e he p).2 hp
    exact ⟨p, h2, by rw [hh e he p h2, h1]⟩
  · rw [hh e he p hp, hh e he q hq] at h
    exact hι (H.discs.inj _ (hm e he) ((hD e he p).1 hp) ((hD e he q).1 hq) h)
  · exact hε he he' (H.discs.disj _ (hm e he) _ (hm e' he') _ ((hD e he p).1 hp) ((hD e' he' p).1 hp'))
  · refine hε (hA' _ (hA' e he)) he ?_
    rw [← hσ _ (hA' e he), ← hσ e he, hP.invol _ (hm e he)]
  · exact hP.ne _ (hm e he) (by rw [hσ e he, h])
  · rw [← hc _ (hA' e he), ← hσ e he, hP.c_σ _ (hm e he), hc e he]
  · rw [← hc e he]; exact hP.c_lt _ (hm e he)
  · rw [H.onto t]
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨p, rfl⟩ : p ∈ range ι := hr ▸ hp.1
      exact ⟨p, (hdom p).2 hp, h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨ι p, (hdom p).1 hp, h⟩
  · rw [H.eq_iff _ ((hdom p).1 hp) _ ((hdom q).1 hq)]
    refine or_congr hι.eq_iff ⟨?_, ?_⟩
    · rintro ⟨e, he, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
      obtain ⟨e', he', rfl⟩ := (hA e).1 he
      rw [hσ e' he'] at h4 h5 h6
      have a1 := (hD e' he' p).2 h2
      have a2 := (hD _ (hA' e' he') q).2 h4
      exact ⟨e', he', by rwa [← hc e' he'], ⟨a1, by rwa [hh e' he' p a1]⟩, ⟨a2, by rwa [hh _ (hA' e' he') q a2]⟩, by rw [hh e' he' p a1, hh _ (hA' e' he') q a2, h6, hc e' he']⟩
    · rintro ⟨e', he', h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
      rw [hh e' he' p h2] at h3 h6
      rw [hh _ (hA' e' he') q h4] at h5 h6
      exact ⟨ε e', hm e' he', by rwa [hc e' he'], ⟨(hD e' he' p).1 h2, h3⟩, ⟨by rw [hσ e' he']; exact (hD _ (hA' e' he') q).1 h4, by rw [hσ e' he']; exact h5⟩, by rw [hσ e' he', h6, hc e' he']⟩

/-! ## 2. The ends of a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0}

/-- **The ends**: the punctures and the nodal points. -/
abbrev Ends (B : BuildingData H (NodedSurface.sigma Y)) : Type := {z : (NodedSurface.sigma Y).S // z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts}

variable {B : BuildingData H (NodedSurface.sigma Y)}

/-- The open unit discs with their coordinates. -/
def BuildingDisks.ends (𝔅 : BuildingDisks B) : EndDiscs (NodedSurface.sigma Y).S (Ends B) :=
  ⟨fun z => {p | p ∈ (𝔅.chart z.1).source ∧ ‖𝔅.chart z.1 p‖ < 1}, fun z p => 𝔅.chart z.1 p⟩

theorem nodePartner_mem (z : (NodedSurface.sigma Y).S) (h : z.2 ∈ nodalPts (Y z.1)) : s(z, (⟨z.1, (partner ⟨z.2, h⟩).1⟩ : (NodedSurface.sigma Y).S)) ∈ (NodedSurface.sigma Y).nodes :=
  mem_nodes_sigma.2 ⟨z.1, ⟨z.2, h⟩, rfl, rfl⟩

open Classical in
/-- **The nodal pairs in `W` which are glued, with the constants `a`.** -/
def endPairs (B : BuildingData H (NodedSurface.sigma Y)) (a : MultiPar Y) (W : Set (NodedSurface.sigma Y).S) : EndPairs (Ends B) where
  A := {z | z.1 ∈ (NodedSurface.sigma Y).nodalPts ∧ a.at' z.1 ≠ 0 ∧ z.1 ∈ W}
  σ z := if h : z.1.2 ∈ nodalPts (Y z.1.1) then ⟨⟨z.1.1, (partner ⟨z.1.2, h⟩).1⟩, Or.inr (nodal_piece.2 (partner _).2)⟩ else z
  c z := a.at' z.1

/-- **An open and closed part `W` of the surface**, such that a glued pair has both or none of its points in `W`. -/
structure GluePart (a : MultiPar Y) (W : Set (NodedSurface.sigma Y).S) : Prop where
  clopen : IsClopen W
  mem : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → a.at' z ≠ 0 → z ∈ W → z' ∈ W

theorem gluePart_univ (a : MultiPar Y) : GluePart a univ := ⟨isClopen_univ, fun _ _ _ _ _ => mem_univ _⟩

variable {𝔅 : BuildingDisks B} {a : MultiPar Y} {W : Set (NodedSurface.sigma Y).S}

theorem mem_endPairs {z : Ends B} : z ∈ (endPairs B a W).A ↔ z.1 ∈ (NodedSurface.sigma Y).nodalPts ∧ a.at' z.1 ≠ 0 ∧ z.1 ∈ W := Iff.rfl

theorem endPairs_σ_mk {c : I} (x : nodalPts (Y c)) (h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : ((endPairs B a W).σ ⟨⟨c, x.1⟩, h⟩).1 = ⟨c, (partner x).1⟩ := by
  have : (endPairs B a W).σ ⟨⟨c, x.1⟩, h⟩ = ⟨⟨c, (partner x).1⟩, Or.inr (nodal_piece.2 (partner x).2)⟩ := dif_pos x.2
  rw [this]

/-- The partner of an end is the other point of the nodal pair. -/
theorem endPairs_σ_eq {z z' : Ends B} (h : s(z.1, z'.1) ∈ (NodedSurface.sigma Y).nodes) : (endPairs B a W).σ z = z' := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨z', hz'⟩ := z'
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h
  exact Subtype.ext (endPairs_σ_mk x hz)

theorem endPairs_mem_nodes {z : Ends B} (h : z ∈ (endPairs B a W).A) : s(z.1, ((endPairs B a W).σ z).1) ∈ (NodedSurface.sigma Y).nodes := by
  obtain ⟨⟨c, z⟩, hz⟩ := z
  have hx : z ∈ nodalPts (Y c) := nodal_piece.1 h.1
  rw [endPairs_σ_mk ⟨z, hx⟩ hz]
  exact mem_nodes_sigma.2 ⟨c, ⟨z, hx⟩, rfl, rfl⟩

section Gluing

variable {κ : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ)
include hB

/-- The disc at a nodal point. -/
theorem ends_mk {c : I} (x : nodalPts (Y c)) (h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (c' : I) (p : (Y c').S) :
    (⟨c', p⟩ : (NodedSurface.sigma Y).S) ∈ 𝔅.ends.D ⟨⟨c, x.1⟩, h⟩ ↔ ∃ e : c = c', p ∈ (𝔅.𝒟 c').disk (e ▸ x) 1 := by
  have ny : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
  have hf : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h => disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) ny
  change (⟨c', p⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart ⟨c, x.1⟩).source ∧ ‖𝔅.chart ⟨c, x.1⟩ ⟨c', p⟩‖ < 1 ↔ _
  rw [chart_nodal' x hf, sigmaChart_source]
  constructor
  · rintro ⟨⟨q, hq, h1⟩, h2⟩
    obtain rfl : c = c' := congrArg Sigma.fst h1
    obtain rfl : q = p := sigma_mk_injective (β := fun c => (Y c).S) h1
    rw [sigmaChart_apply] at h2
    exact ⟨rfl, hq, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨⟨p, h1, rfl⟩, by rw [sigmaChart_apply]; exact h2⟩

theorem ends_mk_iff {c : I} (x : nodalPts (Y c)) (h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (p : (Y c).S) :
    (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∈ 𝔅.ends.D ⟨⟨c, x.1⟩, h⟩ ↔ p ∈ (𝔅.𝒟 c).disk x 1 :=
  (ends_mk hB x h c p).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

theorem ends_h {c : I} (x : nodalPts (Y c)) (h : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (p : (Y c).S) : 𝔅.ends.h ⟨⟨c, x.1⟩, h⟩ ⟨c, p⟩ = (𝔅.𝒟 c).chart x p := by
  have ny : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
  have hf : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h => disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) ny
  change 𝔅.chart ⟨c, x.1⟩ ⟨c, p⟩ = _
  rw [chart_nodal' x hf, sigmaChart_apply]

omit hB in
theorem mem_ends_symm {z : Ends B} {p : (NodedSurface.sigma Y).S} : p ∈ 𝔅.ends.D z ↔ ∃ w : ℂ, ‖w‖ < 1 ∧ (𝔅.chart z.1).symm w = p := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, (𝔅.chart z.1).left_inv h1⟩
  · rintro ⟨w, hw, rfl⟩
    have ht := (𝔅.isHolChart z.2).2 (mem_closedBall_zero_iff.2 hw.le)
    exact ⟨(𝔅.chart z.1).map_target ht, by rwa [(𝔅.chart z.1).right_inv ht]⟩

omit hB in
theorem ends_h_symm (z : Ends B) {w : ℂ} (hw : ‖w‖ ≤ 1) : 𝔅.ends.h z ((𝔅.chart z.1).symm w) = w := (𝔅.chart z.1).right_inv ((𝔅.isHolChart z.2).2 (mem_closedBall_zero_iff.2 hw))

omit hB in
/-- The disc at an end lies in `W` if one of its points does. -/
theorem mem_disc_iff (hW : IsClopen W) {e : Ends B} {y : (NodedSurface.sigma Y).S} (h : y ∈ 𝔅.ends.D e) : y ∈ W ↔ e.1 ∈ W := by
  have h1 : IsPreconnected ((𝔅.chart e.1).symm '' closedBall 0 1) := (convex_closedBall _ _).isPreconnected.image _ ((𝔅.chart e.1).continuousOn_symm.mono (𝔅.isHolChart e.2).2)
  obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 h
  have h2 : (𝔅.chart e.1).symm w ∈ (𝔅.chart e.1).symm '' closedBall 0 1 := ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩
  exact ⟨fun h3 => h1.subset_isClopen hW ⟨_, h2, h3⟩ (𝔅.mem_disc e.2), fun h3 => h1.subset_isClopen hW ⟨_, 𝔅.mem_disc e.2, h3⟩ h2⟩

omit hB in
theorem isDiscs_ends (hW : IsClopen W) (A : Set (Ends B)) (hA : ∀ e ∈ A, e.1 ∈ W) : 𝔅.ends.IsDiscs W A where
  sub e he _ hp := (mem_disc_iff hW hp).2 (hA e he)
  lt _ _ _ hp := hp.2
  onto e _ z hz := ⟨_, mem_ends_symm.2 ⟨z, hz, rfl⟩, ends_h_symm e hz.le⟩
  inj e _ _ hp _ hq h := (𝔅.chart e.1).injOn hp.1 hq.1 h
  disj e _ e' _ p hp hp' := by
    obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hp
    obtain ⟨w', hw', h⟩ := mem_ends_symm.1 hp'
    by_contra hne
    exact disjoint_left.1 (𝔅.disjoint_disc e.2 e'.2 fun h => hne (Subtype.ext h)) ⟨w, mem_closedBall_zero_iff.2 hw.le, rfl⟩ ⟨w', mem_closedBall_zero_iff.2 hw'.le, h⟩

omit hB in
theorem isTop_ends (A : Set (Ends B)) : 𝔅.ends.IsTop A where
  isOpen e _ := by
    have h1 := (𝔅.chart e.1).continuousOn.norm.isOpen_inter_preimage (𝔅.chart e.1).open_source isOpen_Iio (t := Iio 1)
    exact h1
  isClosed e _ ρ hρ := by
    have h1 : {p | p ∈ 𝔅.ends.D e ∧ ‖𝔅.ends.h e p‖ ≤ ρ} = (𝔅.chart e.1).symm '' closedBall 0 ρ := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, mem_closedBall_zero_iff.2 h2, (𝔅.chart e.1).left_inv h1.1⟩
      · rintro ⟨w, hw, rfl⟩
        have h2 := mem_closedBall_zero_iff.1 hw
        exact ⟨mem_ends_symm.2 ⟨w, h2.trans_lt hρ, rfl⟩, by rwa [ends_h_symm e (h2.trans hρ.le)]⟩
    rw [h1]
    exact ((isCompact_closedBall _ _).image_of_continuousOn ((𝔅.chart e.1).continuousOn_symm.mono fun w hw => (𝔅.isHolChart e.2).2 (closedBall_subset_closedBall hρ.le hw))).isClosed
  cont e _ := (𝔅.chart e.1).continuousOn.mono fun _ h => h.1

theorem isPairing_endPairs (hW : GluePart a W) : (endPairs B a W).IsPairing 1 where
  mem _ he := ⟨⟨_, endPairs_mem_nodes he, Sym2.mem_mk_right _ _⟩, by rw [← a.at_eq_of_mem_nodes (endPairs_mem_nodes he)]; exact he.2.1, hW.mem _ _ (endPairs_mem_nodes he) he.2.1 he.2.2⟩
  invol e he := endPairs_σ_eq (by rw [Sym2.eq_swap]; exact endPairs_mem_nodes he)
  ne e he h := (NodedSurface.sigma Y).not_diag _ (endPairs_mem_nodes (a := a) (W := W) he) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  c_σ e he := (a.at_eq_of_mem_nodes (endPairs_mem_nodes he)).symm
  c_lt e he := by
    obtain ⟨⟨c, z⟩, hz⟩ := e
    rw [one_pow]
    exact (congrArg norm (a.at_mk ⟨z, nodal_piece.1 he.1⟩)).trans_lt ((a c).norm_lt _)

theorem dom_ends (hW : GluePart a W) : (endPairs B a W).dom 𝔅.ends 1 W = W ∩ MultiDisks.dom 𝔅.𝒟 a := by
  ext ⟨c, p⟩
  constructor
  · refine fun h => ⟨h.1, fun x hx hp => ?_⟩
    have ny : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
    have hx' : a.at' ⟨c, x.1⟩ ≠ 0 := by rwa [a.at_mk x]
    have hpD := (ends_mk_iff (𝔅 := 𝔅) hB x (Or.inr ny) p).2 (cdisk_subset_disk ((a c).norm_lt x) hp)
    have h1 := h.2 ⟨⟨c, x.1⟩, Or.inr ny⟩ ⟨ny, hx', (mem_disc_iff hW.clopen hpD).1 h.1⟩ hx' hpD
    rw [one_mul, ends_h hB x (Or.inr ny) p] at h1
    refine absurd h1 (not_lt.2 ?_)
    change _ ≤ ‖a.at' _‖
    rw [a.at_mk x]; exact hp.2
  · refine fun ⟨hpW, h⟩ => ⟨hpW, fun e he hc hp => ?_⟩
    obtain ⟨⟨c', z⟩, hz⟩ := e
    have hx : z ∈ nodalPts (Y c') := nodal_piece.1 he.1
    obtain ⟨rfl, h1⟩ := (ends_mk hB ⟨z, hx⟩ hz c p).1 hp
    have h2 : (a c').at' ⟨z, hx⟩ ≠ 0 := by rw [← a.at_mk ⟨z, hx⟩]; exact hc
    rw [one_mul, ends_h hB ⟨z, hx⟩ hz p]
    change ‖a.at' _‖ < _
    rw [a.at_mk ⟨z, hx⟩]
    exact not_le.1 fun h3 => h ⟨z, hx⟩ h2 ⟨h1.1, h3⟩

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

/-- **The projection to the glued surface is the gluing at the nodal pairs.** -/
theorem isEndGluing_proj (hW : GluePart a W) : IsEndGluing 1 W 𝔅.ends (endPairs B a W) (MultiDisks.proj 𝔅.𝒟 a hk) (MultiDisks.proj 𝔅.𝒟 a hk '' (W ∩ MultiDisks.dom 𝔅.𝒟 a)) := by
  refine ⟨isDiscs_ends hW.clopen _ fun _ he => he.2.2, isPairing_endPairs hB hW, fun t => ?_, fun p hp q hq => ?_⟩
  · rw [dom_ends hB hW]; exact Iff.rfl
  · rw [dom_ends hB hW] at hp hq
    have hpW := hp.1
    replace hp := hp.2
    replace hq := hq.2
    rw [MultiDisks.proj_eq_iff hk hp hq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨c, x, p, q, rfl, rfl, h1, h2, h3, h4⟩
      have ny : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
      have ny' : (⟨c, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 (partner x).2
      have e1 : (endPairs B a W).σ ⟨⟨c, x.1⟩, Or.inr ny⟩ = ⟨⟨c, (partner x).1⟩, Or.inr ny'⟩ := Subtype.ext (endPairs_σ_mk x _)
      have e2 : (endPairs B a W).c ⟨⟨c, x.1⟩, Or.inr ny⟩ = (a c).at' x := a.at_mk x
      have m1 := (ends_mk_iff hB (𝔅 := 𝔅) x (Or.inr ny) p).2 h2
      have m2 := (ends_mk_iff hB (𝔅 := 𝔅) (partner x) (Or.inr ny') q).2 h3
      refine ⟨⟨⟨c, x.1⟩, Or.inr ny⟩, ⟨ny, e2.trans_ne h1, (mem_disc_iff hW.clopen m1).1 hpW⟩, by rwa [e2], ⟨m1, m1.2⟩, by rw [e1]; exact ⟨m2, m2.2⟩, ?_⟩
      rw [e1, e2]
      exact (congrArg₂ (· * ·) (ends_h hB x (Or.inr ny) p) (ends_h hB (partner x) (Or.inr ny') q)).trans h4
    · rintro ⟨⟨⟨c, z⟩, hz⟩, he, h1, ⟨h2, -⟩, ⟨h3, -⟩, h4⟩
      have hx : z ∈ nodalPts (Y c) := nodal_piece.1 he.1
      have ny' : (⟨c, (partner ⟨z, hx⟩).1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 (partner _).2
      have e1 : (endPairs B a W).σ ⟨⟨c, z⟩, hz⟩ = ⟨⟨c, (partner ⟨z, hx⟩).1⟩, Or.inr ny'⟩ := Subtype.ext (endPairs_σ_mk ⟨z, hx⟩ _)
      have e2 : (endPairs B a W).c ⟨⟨c, z⟩, hz⟩ = (a c).at' ⟨z, hx⟩ := a.at_mk ⟨z, hx⟩
      rw [e2] at h1 h4
      rw [e1] at h3 h4
      obtain ⟨c₁, p⟩ := p
      obtain ⟨c₂, q⟩ := q
      obtain ⟨rfl, h5⟩ := (ends_mk hB ⟨z, hx⟩ hz c₁ p).1 h2
      obtain ⟨rfl, h6⟩ := (ends_mk hB (partner ⟨z, hx⟩) (Or.inr ny') c₂ q).1 h3
      rw [ends_h hB ⟨z, hx⟩ hz p, ends_h hB (partner ⟨z, hx⟩) (Or.inr ny') q] at h4
      exact ⟨c, ⟨z, hx⟩, p, q, rfl, rfl, h1, h5, h6, h4⟩

/-- `[W]` is saturated. -/
theorem mem_of_proj_eq (hW : GluePart a W) {p q : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.dom 𝔅.𝒟 a) (hq : q ∈ MultiDisks.dom 𝔅.𝒟 a) (h : MultiDisks.proj 𝔅.𝒟 a hk p = MultiDisks.proj 𝔅.𝒟 a hk q) (hpW : p ∈ W) : q ∈ W := by
  have h0 := gluePart_univ a
  have hu := dom_ends (𝔅 := 𝔅) hB h0
  rw [univ_inter] at hu
  rcases ((isEndGluing_proj hB hk h0).eq_iff p (hu ▸ hp) q (hu ▸ hq)).1 h with rfl | ⟨e, he, h1, ⟨h2, -⟩, ⟨h3, -⟩, -⟩
  · exact hpW
  · exact (mem_disc_iff hW.clopen h3).2 (hW.mem _ _ (endPairs_mem_nodes he) he.2.1 ((mem_disc_iff hW.clopen h2).1 hpW))

omit hB in
theorem image_proj_univ : MultiDisks.proj 𝔅.𝒟 a hk '' (univ ∩ MultiDisks.dom 𝔅.𝒟 a) = univ := eq_univ_of_forall fun t => by
  obtain ⟨p, hp, h⟩ := MultiDisks.exists_rep hk t
  exact ⟨p, ⟨mem_univ p, hp⟩, h⟩

omit hB in
/-- The projection is a good map. -/
theorem isGoodMap_proj {p : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.dom 𝔅.𝒟 a) : IsGoodMap (MultiDisks.withK k).j (MultiDisks.glued 𝔅.𝒟 a hk).j (MultiDisks.proj 𝔅.𝒟 a hk) p :=
  ⟨MultiDisks.contMDiffAt_proj hk hp, ⟨MultiDisks.D 𝔅.𝒟 a hk p, (MultiDisks.mdifferentiableAt_proj hk hp).hasMFDerivAt, fun v => MultiDisks.D_J hk hp v⟩, fun _ => by
    obtain ⟨g, h1, h2, h3, h4⟩ := MultiDisks.exists_local_inverse hk hp
    exact ⟨g, h1, h2, h3, h4.mono fun _ h => h.2⟩⟩

/-- The coordinates at the nodal points are holomorphic for `k` on the open unit discs. -/
theorem exists_chart_withK {z : Ends B} (hz : z ∈ (endPairs B a W).A) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) : ∃ φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ, φ.source = 𝔅.ends.D z ∧ (∀ p, φ p = 𝔅.ends.h z p) ∧ (MultiDisks.withK k).IsHolChart φ z.1 := by
  have : Nonempty (NodedSurface.sigma Y).S := ⟨z.1⟩
  have ho := (isTop_ends (𝔅 := 𝔅) {z}).isOpen z rfl
  have h0 := (𝔅.isHolChart z.2).1
  have hs : ((𝔅.chart z.1).restrOpen _ ho).source = 𝔅.ends.D z := ((𝔅.chart z.1).restrOpen_source _ ho).trans (inter_eq_right.2 fun p (hp : p ∈ 𝔅.ends.D z) => hp.1)
  have h1 : (NodedSurface.sigma Y).IsHolChart ((𝔅.chart z.1).restrOpen _ ho) z.1 :=
    ⟨by rw [hs]; exact ⟨h0.1, by rw [h0.2.1, norm_zero]; exact one_pos⟩, h0.2.1, fun y hy => h0.2.2 y (hs ▸ hy : y ∈ 𝔅.ends.D z).1⟩
  refine ⟨_, hs, fun _ => rfl, MultiDisks.isHolChart_withK h1 fun p hp => ?_⟩
  rw [hs] at hp
  obtain ⟨⟨c, z⟩, hz'⟩ := z
  obtain ⟨c', p⟩ := p
  obtain ⟨rfl, h2⟩ := (ends_mk hB ⟨z, nodal_piece.1 hz.1⟩ hz' c' p).1 hp
  exact hk c _ p (disk_subset_cdisk _ _ h2)

end Gluing

end SFT
