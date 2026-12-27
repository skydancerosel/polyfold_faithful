import SFT.Invariance.FacePathGerm
import SFT.Invariance.IfaceAngle
import SFT.Invariance.MatchingWords
import SFT.Orientation.LimitDeco

/-!
# The matching of the floors near a building with two floors

Eliashberg–Givental–Hofer, Introduction to Symplectic Field Theory (math/0010059), 1.6–1.8; Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14.

Let the building at the centre of a chart have two floors with the parts `b_v` (below) and `b_u` (above), let `p` be a point of the chart with `r = 0`, and let `q_b` be the points of the charts at the parts which belong to `p`.

* `FaceSetup.Near`: `p` and the points `q_b` belong together. **`FaceSetup.near_germ`**: this holds along the germ of the variations with `r = 0`.
* **`FaceSetup.Near.exists_joined'`**: the building over `p` is joined from the buildings over `q_{b_v}`, `q_{b_u}`, if its trivial cylinders are standard.
* **`FaceSetup.Near.joins_iff`**, **`FaceSetup.Near.mem_angle_iff`**: the matched pairs are the interface pairs at the centre, and the angles are given by the parameters `ϑ` of `p`.
* **`FaceSetup.Near.turn_add`**, **`FaceSetup.Near.fits_iff`**: the rotations of the rays at a matched pair add up to the change of `-ϑ`; hence decorations fit over `p` if and only if they fit at the centre.
* **`FaceSetup.Near.exists_matching`**: the matching over a second point, with the same sign and the same orbits at the free ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building StrongBundle MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Finite 𝒥] {F : FaceSetup a x 𝒥}

/-- The end of `B` at the image of a free puncture of the part `b`. -/
abbrev endAt (F : FaceSetup a x 𝒥) (b : 𝒥) (z : FreePunct (F.𝔓.C b)) : PEnd F.B := (F.𝔮 b).hR.pEnd (.inr (.inr z))

/-- **`q` are the points of the charts at the parts which belong to the point `p`** of the chart at the building. -/
structure Near (F : FaceSetup a x 𝒥) (p : F.X.O) (q : ∀ b, (F.Xb b).O) : Prop where
  r : ∀ m, p.1.1.1 m = 0
  area : SameAreas (F.D.𝓕.agrees_parO p.1) H F.B.u (F.X.glued p.1 p.2).data.u
  piece : ∀ b, (F.𝔮 b).IsPieceAt F.S (F.S' b) p.1 (q b).1
  phase : ∀ b z, (F.Xb b).phaseAt z (q b).1 = (F.endAt b z).phase (ZSp.par p.1.1.2.2)
  glue : ∀ b, gluePar (q b).1.1 = gluePar ((F.𝔮 b).res p.1).1

/-- The phases at the free punctures do not change under the retraction and are those of `B`. -/
theorem phase_retr (b : 𝒥) (p : F.X.Sp 0) (z : FreePunct (F.𝔓.C b)) : (F.Xb b).phaseAt z ((F.Xb b).retr ((F.𝔮 b).res p)) = (F.endAt b z).phase (ZSp.par p.1.2.2) :=
  (ChartData.phaseAt_retr (X := F.Xb b) z _).trans rfl

theorem phase_center (b : 𝒥) (z : FreePunct (F.𝔓.C b)) : (F.Xb b).phaseAt z (F.Xb b).center = (F.endAt b z).phase (ZSp.par F.X.center.1.2.2) := by
  rw [← (F.𝔮 b).res_center F.S (F.S' b)]
  rfl

theorem near_germ {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)) {w : F.X.Var 0} (hw : w ∈ U) :
    F.Near (F.T.pt ((F.germ G Λ).pt w)) fun b => (F.Tb b).pt ((F.germ G Λ).ptb b w) where
  r := pt_r G Λ hw
  area := areas_germ G Λ hw
  piece b := isPieceAt_germ G Λ b hw
  phase b z := by
    have h1 : ((F.Tb b).pt ((F.germ G Λ).ptb b w)).1 = (F.Xb b).retr ((F.𝔮 b).res (F.T.pt ((F.germ G Λ).pt w)).1) := by rw [ptb_ptb G Λ b hw, pt_pt G Λ hw]; rfl
    exact (congrArg ((F.Xb b).phaseAt z) h1).trans (phase_retr b _ z)
  glue b := by
    have h1 : ((F.Tb b).pt ((F.germ G Λ).ptb b w)).1 = (F.Xb b).retr ((F.𝔮 b).res (F.T.pt ((F.germ G Λ).pt w)).1) := by rw [ptb_ptb G Λ b hw, pt_pt G Λ hw]; rfl
    exact gluePar_floor (hC := (F.Xb b).hB) (F.𝔮 b).top ((congrArg (fun q : (F.Xb b).Sp 0 => q.1.2.1) h1).trans rfl)

variable {p p₁ : F.X.O} {q q₁ : ∀ b, (F.Xb b).O} (N : F.Near p q) (N₁ : F.Near p₁ q₁)
include N

/-- The image of a part is a floor without its trivial cylinders. -/
theorem Near.image_piece (hi : Injective F.𝔓.i) (b : 𝒥) : ChartData.pr (X := F.X) p.1 '' (range (F.𝔓.e b) ∩ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1.1)) = (F.X.glued p.1 p.2).floorPart (F.𝔓.i b) := by
  have hr : p.1.1.1 = 0 := funext N.r
  have hfl : ∀ y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1.1), (F.X.glued p.1 p.2).data.floor (ChartData.pr (X := F.X) p.1 y) = F.B.floor y := fun y hy => by
    have h1 : (F.X.glued p.1 p.2).data.floor (ChartData.pr (X := F.X) p.1 y) = floorIndex p.1.1.1 (F.B.floor y) := glueBuilding_floor _ (ChartData.mem_glueDom p.2) hy
    rw [h1, hr]
    exact floorIndex_const_zero (F.hB.floor_le _)
  ext ζ
  constructor
  · rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
    exact ⟨(hfl _ hy).trans (F.𝔓.floor b y), fun h => (F.𝔓.not_cyl b y).2 (trivial_of_pr p.2 N.area hy h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := F.X.exists_pr p.1 ζ
    obtain ⟨b', y', rfl⟩ := F.𝔓.cover y fun h => h2 (trivial_pr p.2 N.area N.r h)
    have h3 := (F.𝔓.floor b' y').symm.trans ((hfl _ hy).symm.trans h1)
    obtain rfl := hi (Fin.ext h3)
    exact ⟨_, ⟨⟨y', rfl⟩, hy⟩, rfl⟩

/-- **The floor of the building over `p` is the building over the point `q_b`.** -/
theorem Near.exists_floorIso (hi : Injective F.𝔓.i) (b : 𝒥) (hs : (F.𝔓.i b).1 ≤ (F.X.glued p.1 p.2).data.top) :
    ∃ φ : ((F.X.glued p.1 p.2).floorBlock hs).Iso ((F.Xb b).glued (q b).1 (q b).2), ∀ ζ, ∀ y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar ((F.𝔮 b).res p.1).1),
      Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart hs) ζ = ChartData.pr (X := F.X) p.1 (F.𝔓.e b y) → φ.φ.φ ζ = ChartData.pr (X := F.Xb b) (q b).1 y := by
  obtain ⟨hp, hq, l, hW, Φ, hΦ⟩ := N.piece b
  have hset := N.image_piece hi b
  have hrg : range (Building.partIncl hW) = range (Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart hs)) := by
    exact ((F.X.glued p.1 p.2).dom.range_incl hW.clopen).trans (hset.trans ((F.X.glued p.1 p.2).dom.range_incl ((F.X.glued p.1 p.2).isPart_floorPart hs).clopen).symm)
  have hl : l = F.𝔓.i b := by
    obtain ⟨ζ, hζ⟩ := (F.X.glued p.1 p.2).isBuilding.nontrivial _ hs
    have h1 : ζ ∈ (F.X.glued p.1 p.2).floorPart (F.𝔓.i b) := hζ
    have h2 := hset.superset h1
    exact le_antisymm ((hW.floor_ge ζ h2).trans h1.1.le) (h1.1.symm.le.trans (hW.floor_le ζ h2))
  subst hl
  let κ := isoOfAgree (Building.agree_part ((F.X.glued p.1 p.2).isPart_floorPart hs)) (Building.agree_part hW) (Iso.refl _) (image_univ.trans hrg.symm)
  refine ⟨κ.trans Φ, fun ζ y hy h => hΦ (κ.φ.φ ζ) y hy ?_⟩
  exact (isoOfAgree_apply (Building.agree_part ((F.X.glued p.1 p.2).isPart_floorPart hs)) (Building.agree_part hW) (Iso.refl _) (image_univ.trans hrg.symm) ζ).trans h

omit N in
theorem top_glued (b : 𝒥) (q : (F.Xb b).O) : ((F.Xb b).glued q.1 q.2).data.top = 0 := by
  have h1 : (F.𝔓.C b).top = 0 := (F.𝔮 b).top
  have : IsEmpty (Fin (F.Xb b).B.top) := ⟨fun m => absurd m.2 (by change ¬ m.1 < (F.𝔓.C b).top; omega)⟩
  rw [ChartData.glued_top q.2, Finset.univ_eq_empty]
  rfl

variable {bv bu : 𝒥} (hne : bu ≠ bv) (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1)

omit N in
/-- **The building over `p` is joined by `M` from the buildings over `q_{bv}`, `q_{bu}`**, compatibly with the embeddings of the parts in `B`. -/
def Joined (p : F.X.O) (q : ∀ b, (F.Xb b).O) (bv bu : 𝒥) (M : PMatching ((F.Xb bv).glued (q bv).1 (q bv).2) ((F.Xb bu).glued (q bu).1 (q bu).2)) : Prop :=
  ∃ Φ : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_glued bv (q bv)) (top_glued bu (q bu)) M) (F.X.glued p.1 p.2),
    (∀ y ∈ MultiDisks.dom (F.𝔮 bv).D'.𝓕.𝔅.𝒟 (gluePar (q bv).1.1), inLow Φ (ChartData.pr (X := F.Xb bv) (q bv).1 y) = ChartData.pr (X := F.X) p.1 (F.𝔓.e bv y)) ∧
    ∀ y ∈ MultiDisks.dom (F.𝔮 bu).D'.𝓕.𝔅.𝒟 (gluePar (q bu).1.1), inUpp Φ (ChartData.pr (X := F.Xb bu) (q bu).1 y) = ChartData.pr (X := F.X) p.1 (F.𝔓.e bu y)

theorem Near.mem_dom_iff (b : 𝒥) (y) : F.𝔓.e b y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1.1) ↔ y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar (q b).1.1) := by
  exact (((F.𝔮 b).glueEmb (ChartData.mem_glueDom p.2) N.r).mem_dom_iff y).trans (Iff.of_eq (congrArg (fun a => y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 a) (N.glue b).symm))

/-- The building over `q_b` has no trivial cylinder. -/
theorem Near.notTrivial (b : 𝒥) (z) : ¬ ((F.Xb b).glued (q b).1 (q b).2).data.IsTrivialCyl z := by
  obtain ⟨hp, hq, l, hW, Φ, -⟩ := N.piece b
  intro hz
  obtain ⟨ζ, rfl⟩ := Φ.φ.φ.surjective z
  have h1 := ((Building.agree_part hW).isTrivialCyl_iff (F.X.glued p.1 hp).isBuilding.floor_node ζ).1 ((isTrivialCyl_iso Φ ζ).1 hz)
  obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, h2⟩ := ((F.X.glued p.1 hp).dom.range_incl hW.clopen).subset ⟨ζ, rfl⟩
  exact (F.𝔓.not_cyl b y).2 (trivial_of_pr p.2 N.area hy (by rw [show ChartData.pr (X := F.X) p.1 (F.𝔓.e b y) = _ from h2]; exact h1))

include iv iu in
/-- **A building over `p` which is joined from `v` and `u` is joined from the buildings over the parts.** -/
theorem Near.exists_joined (hi : Injective F.𝔓.i) {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) {M : PMatching v u}
    (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.X.glued p.1 p.2)) :
    ∃ (f : Building.Iso v ((F.Xb bv).glued (q bv).1 (q bv).2)) (g : Building.Iso u ((F.Xb bu).glued (q bu).1 (q bu).2)) (M' : _), IsPMap f g M M' ∧ F.Joined p q bv bu M' := by
  have ht : (F.X.glued p.1 p.2).data.top = 1 := Φ.top.trans rfl
  have sv : (F.𝔓.i bv).1 ≤ (F.X.glued p.1 p.2).data.top := by omega
  have su : (F.𝔓.i bu).1 ≤ (F.X.glued p.1 p.2).data.top := by omega
  obtain ⟨φ, hφ⟩ := N.exists_floorIso hi bv sv
  obtain ⟨ψ, hψ⟩ := N.exists_floorIso hi bu su
  have rg : ∀ {s : ℕ} (hs : s ≤ (F.X.glued p.1 p.2).data.top), range (Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart hs)) = (F.X.glued p.1 p.2).floorPart s := fun hs => (F.X.glued p.1 p.2).dom.range_incl _
  have av := Eq.mp (congrArg (BuildingData.Agree _ _ _) iv) (Building.agree_part ((F.X.glued p.1 p.2).isPart_floorPart sv))
  have au := Eq.mp (congrArg (BuildingData.Agree _ _ _) iu) (Building.agree_part ((F.X.glued p.1 p.2).isPart_floorPart su))
  obtain ⟨f, g, M', Φ', h1, h2, h3⟩ := exists_join_of_iso Φ (i := Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart sv)) (j := Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart su)) av au
    ((rg sv).trans ((congrArg (F.X.glued p.1 p.2).floorPart iv).trans (range_inLow nv Φ).symm)) ((rg su).trans ((congrArg (F.X.glued p.1 p.2).floorPart iu).trans (range_inUpp nu Φ).symm)) φ ψ (top_glued bv (q bv)) (top_glued bu (q bu))
  have key : ∀ (b : 𝒥) (hs : (F.𝔓.i b).1 ≤ (F.X.glued p.1 p.2).data.top), ∀ y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar (q b).1.1), ∃ ζ, Building.partIncl ((F.X.glued p.1 p.2).isPart_floorPart hs) ζ = ChartData.pr (X := F.X) p.1 (F.𝔓.e b y) := fun b hs y hy => by
    have h4 : ChartData.pr (X := F.X) p.1 (F.𝔓.e b y) ∈ (F.X.glued p.1 p.2).floorPart (F.𝔓.i b) := N.image_piece hi b ▸ ⟨_, ⟨⟨y, rfl⟩, (N.mem_dom_iff b y).2 hy⟩, rfl⟩
    exact (rg hs).symm.subset h4
  refine ⟨f, g, M', h1, Φ', fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨ζ, hζ⟩ := key bv sv y hy
    exact (congrArg (inLow Φ') (hφ ζ y (N.glue bv ▸ hy) hζ).symm).trans ((h2 ζ).trans hζ)
  · obtain ⟨ζ, hζ⟩ := key bu su y hy
    exact (congrArg (inUpp Φ') (hψ ζ y (N.glue bu ▸ hy) hζ).symm).trans ((h3 ζ).trans hζ)

/-- **The building over `p` is joined from the buildings over the parts.** -/
theorem Near.exists_joined' (hi : Injective F.𝔓.i) (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (h1 : F.B.top = 1) (hc : NoCylPart (_root_.SFT.bld F.hB)) (hh : (F.X.glued p.1 p.2).CylHolomorphic) : ∃ M, F.Joined p q bv bu M := by
  have ht : (F.X.glued p.1 p.2).data.top = 1 := by
    have h2 : (F.X.glued p.1 p.2).data.top = floorIndex p.1.1.1 F.B.top := rfl
    rw [h2, show p.1.1.1 = 0 from funext N.r]
    exact (floorIndex_const_zero le_rfl).trans h1
  have nv : ∀ s (hs : s ≤ (F.X.glued p.1 p.2).data.top), ∀ z, ¬ ((F.X.glued p.1 p.2).floorBlock hs).data.IsTrivialCyl z := fun s hs z hz =>
    (((F.X.glued p.1 p.2).dom.range_incl ((F.X.glued p.1 p.2).isPart_floorPart hs).clopen).subset ⟨z, rfl⟩).2 (((Building.agree_part ((F.X.glued p.1 p.2).isPart_floorPart hs)).isTrivialCyl_iff (F.X.glued p.1 p.2).isBuilding.floor_node z).1 hz)
  obtain ⟨M, ⟨Φ⟩⟩ := exists_join_iso_floorBlock (α := F.X.glued p.1 p.2) rfl rfl ht hh.stdCyl (noCylPart_glued (X := F.X) hc p.2 N.r N.area).connInv_ne (Building.Iso.refl _) (Building.Iso.refl _)
  obtain ⟨-, -, M', -, h⟩ := N.exists_joined iv iu hi (nv _ _) (nv _ _) Φ
  exact ⟨M', h⟩

/-! ### The matched pairs -/

omit N in
theorem iface_ends (b : 𝒥) {y : (NodedSurface.sigma (F.Xb b).Y).S} : (F.𝔓.e b y ∈ F.B.posAll → y ∈ (F.𝔓.C b).pos) ∧ (F.𝔓.e b y ∈ F.B.negAll → y ∈ (F.𝔓.C b).neg) := by
  have hE := isEmpty_ifacePair (F.Xb b).hB (F.𝔮 b).top
  constructor
  · intro h
    rcases ((F.𝔮 b).hR.posAll y).1 h with h | ⟨z, hz⟩
    · exact h
    · exact hE.elim ⟨(y, z), hz⟩
  · intro h
    rcases ((F.𝔮 b).hR.negAll y).1 h with h | ⟨z, hz⟩
    · exact h
    · exact hE.elim ⟨(z, y), hz⟩

omit N in
theorem free_dom (b : 𝒥) (q : (F.Xb b).O) {y : (NodedSurface.sigma (F.Xb b).Y).S} (hy : y ∈ (F.𝔓.C b).neg ∪ (F.𝔓.C b).pos) : y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar q.1.1) := free_mem_dom (X := F.Xb b) q.1 (ChartData.free_sub hy)

/-- **The matched pairs are the interface pairs of `B`.** -/
theorem Near.joins_iff {M} (hM : F.Joined p q bv bu M) {s : (NodedSurface.sigma (F.Xb bv).Y).S} {t : (NodedSurface.sigma (F.Xb bu).Y).S} (hs : s ∈ (F.𝔓.C bv).neg ∪ (F.𝔓.C bv).pos) (ht : t ∈ (F.𝔓.C bu).neg ∪ (F.𝔓.C bu).pos) :
    M.Joins (ChartData.pr (X := F.Xb bv) (q bv).1 s) (ChartData.pr (X := F.Xb bu) (q bu).1 t) ↔ F.B.IsIface (F.𝔓.e bv s) (F.𝔓.e bu t) := by
  obtain ⟨Φ, h1, h2⟩ := hM
  have es := h1 s (free_dom bv _ hs)
  have et := h2 t (free_dom bu _ ht)
  have ps : F.𝔓.e bv s ∈ F.B.punct := ((F.𝔮 bv).hR.punct s).2 (hs.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  have pt : F.𝔓.e bu t ∈ F.B.punct := ((F.𝔮 bu).hR.punct t).2 (ht.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))
  refine Iff.trans ?_ (ChartData.glued_isIface_iff (X := F.X) p.2 N.r ps pt)
  have key : ∀ (z : ((F.Xb bv).glued (q bv).1 (q bv).2).data.pos) (y : ((F.Xb bu).glued (q bu).1 (q bu).2).data.neg), (∃ h : z ∈ M.dom, M.e ⟨z, h⟩ = y) ↔ (F.X.glued p.1 p.2).data.IsIface (inLow Φ z.1) (inUpp Φ y.1) := fun z y => matched_iff Φ z y
  constructor
  · rintro ⟨z, hz, hy⟩
    have h3 := (key z.1 (M.e z)).1 ⟨z.2, rfl⟩
    rw [hz, hy, es, et] at h3
    exact h3
  · intro h
    have h' := (ChartData.glued_isIface_iff (X := F.X) p.2 N.r ps pt).1 h
    have s1 := (iface_ends bv).1 (Or.inr ⟨_, h'⟩)
    have t1 := (iface_ends bu).2 (Or.inr ⟨_, h'⟩)
    have h3 := (key ⟨ChartData.pr (X := F.Xb bv) (q bv).1 s, mem_image_of_mem _ s1⟩ ⟨ChartData.pr (X := F.Xb bu) (q bu).1 t, mem_image_of_mem _ t1⟩).2 (by rw [es, et]; exact h)
    obtain ⟨h4, h5⟩ := h3
    exact ⟨⟨_, h4⟩, rfl, congrArg Subtype.val h5⟩

omit N in
theorem tm_joined {b : 𝒥} {ι : ((F.Xb b).glued (q b).1 (q b).2).dom.S → (F.X.glued p.1 p.2).dom.S} (hι : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι)
    (h : ∀ y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar (q b).1.1), ι (ChartData.pr (X := F.Xb b) (q b).1 y) = ChartData.pr (X := F.X) p.1 (F.𝔓.e b y)) (hd : ∀ y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar (q b).1.1), F.𝔓.e b y ∈ MultiDisks.dom F.D.𝓕.𝔅.𝒟 (gluePar p.1.1))
    {y : (NodedSurface.sigma (F.Xb b).Y).S} (hy : y ∈ MultiDisks.dom (F.𝔮 b).D'.𝓕.𝔅.𝒟 (gluePar (q b).1.1)) (w : E2) :
    tm ((F.Xb b).glued (q b).1 (q b).2).dom (F.X.glued p.1 p.2).dom ι (ChartData.pr (X := F.Xb b) (q b).1 y) (ChartData.prD (X := F.Xb b) (q b).1 y w) =
      ChartData.prD (X := F.X) p.1 (F.𝔓.e b y) (tm (NodedSurface.sigma (F.Xb b).Y) (NodedSurface.sigma F.X.Y) (F.𝔓.e b) y w) :=
  tm_square (A := NodedSurface.sigma (F.Xb b).Y) (A' := ((F.Xb b).glued (q b).1 (q b).2).dom) (P := (F.X.glued p.1 p.2).dom) (Z := NodedSurface.sigma F.X.Y) (Z' := (F.X.glued p.1 p.2).dom) (i := id) (MultiDisks.mdifferentiableAt_proj _ hy) (hι _)
    (hasMFDerivAt_id _) ((F.𝔮 b).hR.emb.mdiff y) (MultiDisks.mdifferentiableAt_proj _ (hd y hy)) (Filter.eventually_of_mem (MultiDisks.isOpen_dom.mem_nhds hy) h) w

/-- The direction of a ray at the end `y` of the part `b`, in the coordinate of the chart. -/
def dir (F : FaceSetup a x 𝒥) (b : 𝒥) (y : (NodedSurface.sigma (F.Xb b).Y).S) (w : E2) : ℂ := (NodedSurface.sigma (F.Xb b).Y).dφ ((F.Xb b).𝓕.𝔅.chart y) y w

omit N in
theorem dir_eq {b : 𝒥} {y : (NodedSurface.sigma (F.Xb b).Y).S} (hy : y ∈ (F.𝔓.C b).neg ∪ (F.𝔓.C b).pos) (w : E2) : F.dir b y w = (NodedSurface.sigma F.X.Y).dφ (F.X.𝓕.𝔅.chart (F.𝔓.e b y)) (F.𝔓.e b y) (tm (NodedSurface.sigma (F.Xb b).Y) (NodedSurface.sigma F.X.Y) (F.𝔓.e b) y w) :=
  (F.𝔮 b).hR.dφ_chart (F.𝔮 b).restr.disc (F.Xb b).hB (Or.inl (hy.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))) w

/-- **The angles of the matching** in the coordinates of the charts at the parts. -/
theorem Near.mem_angle_iff {M} (hM : F.Joined p q bv bu M) (z : M.dom) {s : (NodedSurface.sigma (F.Xb bv).Y).S} {t : (NodedSurface.sigma (F.Xb bu).Y).S} (hs : s ∈ (F.𝔓.C bv).neg ∪ (F.𝔓.C bv).pos) (ht : t ∈ (F.𝔓.C bu).neg ∪ (F.𝔓.C bu).pos)
    (hz : z.1.1 = ChartData.pr (X := F.Xb bv) (q bv).1 s) (hz' : (M.e z).1 = ChartData.pr (X := F.Xb bu) (q bu).1 t) (hst : F.B.IsIface (F.𝔓.e bv s) (F.𝔓.e bu t)) (w₁ w₂ : E2) :
    (ChartData.prD (X := F.Xb bv) (q bv).1 s w₁, ChartData.prD (X := F.Xb bu) (q bu).1 t w₂) ∈ M.angle z ↔
      ∃ r : ℝ, 0 < r ∧ F.dir bv s w₁ * F.dir bu t w₂ = r * Complex.exp (-2 * Real.pi * ((ZSp.par p.1.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 * Complex.I) := by
  obtain ⟨Φ, h1, h2⟩ := hM
  have es := h1 s (free_dom bv _ hs)
  have et := h2 t (free_dom bu _ ht)
  have k1 := tm_joined (hι := fun y => ((NodedSurface.isEmb_iso Φ.φ).mdiff _).comp y ((agree_joinLow _ _ M).emb.mdiff y)) h1 (fun y hy => (N.mem_dom_iff bv y).2 hy) (free_dom bv _ hs) w₁
  have k2 := tm_joined (hι := fun y => ((NodedSurface.isEmb_iso Φ.φ).mdiff _).comp y ((agree_joinUpp _ _ M).emb.mdiff y)) h2 (fun y hy => (N.mem_dom_iff bu y).2 hy) (free_dom bu _ ht) w₂
  rw [Building.mem_angle_iff Φ z, hz, hz', es, et]
  erw [k1, k2]
  refine (ChartData.mem_angle_glued (X := F.X) p.2 N.r ⟨(_, _), hst⟩ _ _).trans ?_
  rw [dir_eq hs, dir_eq ht]

/-! ### The phases -/

omit N in
theorem covOf_endAt (b : 𝒥) (y) : covOf F.B (F.𝔓.e b y) = covOf (F.𝔓.C b) y := (perOf_congr ((F.𝔮 b).hR.orbit y).symm).2

/-- **The turns at a matched pair**: their sum is `-(ϑ_p - ϑ_{p₀})`, `ϑ` the angle at the interface pair and `p₀` the centre. -/
theorem Near.turn_add {s : (NodedSurface.sigma (F.Xb bv).Y).S} {t : (NodedSurface.sigma (F.Xb bu).Y).S} (hs : s ∈ (F.𝔓.C bv).neg ∪ (F.𝔓.C bv).pos) (ht : t ∈ (F.𝔓.C bu).neg ∪ (F.𝔓.C bu).pos) (hst : F.B.IsIface (F.𝔓.e bv s) (F.𝔓.e bu t)) :
    (F.Xb bv).turn (q bv).1 s + (F.Xb bu).turn (q bu).1 t = -(((ZSp.par p.1.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 - ((ZSp.par F.X.center.1.2.2).1 ⟨(_, _), hst⟩).2.2.2) := by
  let z₀ : IfacePair F.B := ⟨(_, _), hst⟩
  have a1 : F.endAt bv ⟨s, hs⟩ = .inl z₀ := PEnd.pt_injective F.hB ((F.𝔮 bv).hR.pt_pEnd _)
  have a2 : F.endAt bu ⟨t, ht⟩ = .inr (.inl z₀) := PEnd.pt_injective F.hB ((F.𝔮 bu).hR.pt_pEnd _)
  have g1 : (F.Xb bv).sgnAt ⟨s, hs⟩ = 1 := ((F.𝔮 bv).hR.sgn_pEnd (F.Xb bv).hB F.hB (.inr (.inr ⟨s, hs⟩))).symm.trans (congrArg PEnd.sgn a1)
  have g2 : (F.Xb bu).sgnAt ⟨t, ht⟩ = -1 := ((F.𝔮 bu).hR.sgn_pEnd (F.Xb bu).hB F.hB (.inr (.inr ⟨t, ht⟩))).symm.trans (congrArg PEnd.sgn a2)
  have t1 := (F.Xb bv).turn_eq (q bv).1 ⟨s, hs⟩
  have t2 := (F.Xb bu).turn_eq (q bu).1 ⟨t, ht⟩
  have b1 : (F.Xb bv).phaseAt ⟨s, hs⟩ (q bv).1 = PEnd.phase (.inl z₀) (ZSp.par p.1.1.2.2) := (N.phase bv ⟨s, hs⟩).trans (congrArg (fun a : PEnd F.B => a.phase _) a1)
  have b2 : (F.Xb bu).phaseAt ⟨t, ht⟩ (q bu).1 = PEnd.phase (.inr (.inl z₀)) (ZSp.par p.1.1.2.2) := (N.phase bu ⟨t, ht⟩).trans (congrArg (fun a : PEnd F.B => a.phase _) a2)
  have b3 : (F.Xb bv).phaseAt ⟨s, hs⟩ (F.Xb bv).center = PEnd.phase (.inl z₀) (ZSp.par F.X.center.1.2.2) := (phase_center bv ⟨s, hs⟩).trans (congrArg (fun a : PEnd F.B => a.phase _) a1)
  have b4 : (F.Xb bu).phaseAt ⟨t, ht⟩ (F.Xb bu).center = PEnd.phase (.inr (.inl z₀)) (ZSp.par F.X.center.1.2.2) := (phase_center bu ⟨t, ht⟩).trans (congrArg (fun a : PEnd F.B => a.phase _) a2)
  rw [b1, b3, g1] at t1
  rw [b2, b4, g2] at t2
  have c1 : covOf (F.Xb bv).B s = covOf F.B z₀.1.1 := (covOf_endAt bv s).symm
  have c2 : covOf (F.Xb bu).B t = covOf F.B z₀.1.1 := (covOf_endAt bu t).symm.trans (perOf_congr (F.hB.orbit_iface _ _ hst).symm).2
  rw [c1] at t1
  rw [c2] at t2
  have hc : (covOf F.B z₀.1.1 : ℝ) ≠ 0 := by
    rw [covOf]
    cases F.B.orbit z₀.1.1 with
    | none => simp
    | some P => exact Nat.cast_ne_zero.2 (by have := P.1.one_le; change P.1.k ≠ 0; omega)
  refine (congrArg₂ (· + ·) t1 t2).trans ?_
  change 1 * (((ZSp.par p.1.1.2.2).1 z₀).2.2.1 - ((ZSp.par F.X.center.1.2.2).1 z₀).2.2.1) / (covOf F.B z₀.1.1 : ℝ) +
    -1 * (((ZSp.par p.1.1.2.2).1 z₀).2.2.1 + covOf F.B z₀.1.1 * ((ZSp.par p.1.1.2.2).1 z₀).2.2.2 - (((ZSp.par F.X.center.1.2.2).1 z₀).2.2.1 + covOf F.B z₀.1.1 * ((ZSp.par F.X.center.1.2.2).1 z₀).2.2.2)) / (covOf F.B z₀.1.1 : ℝ) =
    -(((ZSp.par p.1.1.2.2).1 z₀).2.2.2 - ((ZSp.par F.X.center.1.2.2).1 z₀).2.2.2)
  field_simp
  ring

omit N in
theorem dir_smul_rot {b : 𝒥} {y : (NodedSurface.sigma (F.Xb b).Y).S} (hy : y ∈ (F.𝔓.C b).neg ∪ (F.𝔓.C b).pos) (c θ : ℝ) (w : E2) : F.dir b y (c • (NodedSurface.sigma (F.Xb b).Y).rot y θ w) = c * (Complex.exp (2 * Real.pi * θ * Complex.I) * F.dir b y w) := by
  rw [dir, map_smul, ((F.Xb b).𝓕.𝔅.isHolChart (Or.inl (hy.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)))).1.dφ_rot, Complex.real_smul]
  rfl

/-- **Decorations fit if and only if the directions at the centre fit**: the condition does not depend on the point `p`. -/
theorem Near.fits_iff {M} (hM : F.Joined p q bv bu M) {e₀ : NumDeco bp (_root_.SFT.bld (F.Xb bv).hB)} {e₀' : NumDeco bp (_root_.SFT.bld (F.Xb bu).hB)} {e : NumDeco bp ((F.Xb bv).glued (q bv).1 (q bv).2)} {e' : NumDeco bp ((F.Xb bu).glued (q bu).1 (q bu).2)}
    (h : (decoMap bp (q bv).2).Rel e₀ e) (h' : (decoMap bp (q bu).2).Rel e₀' e') :
    Fits M e.toDeco e'.toDeco ↔ ∀ (s : (NodedSurface.sigma (F.Xb bv).Y).S) (t : (NodedSurface.sigma (F.Xb bu).Y).S) (hst : F.B.IsIface (F.𝔓.e bv s) (F.𝔓.e bu t)),
      ∃ r : ℝ, 0 < r ∧ F.dir bv s (e₀.ray s) * F.dir bu t (e₀'.ray t) = r * Complex.exp (-2 * Real.pi * ((ZSp.par F.X.center.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 * Complex.I) := by
  have key : ∀ (s : (NodedSurface.sigma (F.Xb bv).Y).S) (t : (NodedSurface.sigma (F.Xb bu).Y).S) (hst : F.B.IsIface (F.𝔓.e bv s) (F.𝔓.e bu t)) (z : M.dom) (_ : z.1.1 = ChartData.pr (X := F.Xb bv) (q bv).1 s) (_ : (M.e z).1 = ChartData.pr (X := F.Xb bu) (q bu).1 t),
      (e.ray z.1.1, e'.ray (M.e z).1) ∈ M.angle z ↔ ∃ r : ℝ, 0 < r ∧ F.dir bv s (e₀.ray s) * F.dir bu t (e₀'.ray t) = r * Complex.exp (-2 * Real.pi * ((ZSp.par F.X.center.1.2.2).1 ⟨(_, _), hst⟩).2.2.2 * Complex.I) := fun s t hst z hz hz' => by
    have hs : s ∈ (F.𝔓.C bv).neg ∪ (F.𝔓.C bv).pos := Or.inr ((iface_ends bv).1 (Or.inr ⟨_, hst⟩))
    have ht : t ∈ (F.𝔓.C bu).neg ∪ (F.𝔓.C bu).pos := Or.inl ((iface_ends bu).2 (Or.inr ⟨_, hst⟩))
    obtain ⟨c, hc, h1⟩ := h.2.2.2 s hs.symm
    obtain ⟨c', hc', h2⟩ := h'.2.2.2 t ht.symm
    have h3 : e.ray z.1.1 = ChartData.prD (X := F.Xb bv) (q bv).1 s (c • (NodedSurface.sigma (F.Xb bv).Y).rot s ((F.Xb bv).turn (q bv).1 s) (e₀.ray s)) := by rw [hz, map_smul]; exact h1
    have h4 : e'.ray (M.e z).1 = ChartData.prD (X := F.Xb bu) (q bu).1 t (c' • (NodedSurface.sigma (F.Xb bu).Y).rot t ((F.Xb bu).turn (q bu).1 t) (e₀'.ray t)) := by rw [hz', map_smul]; exact h2
    rw [h3, h4]
    refine (N.mem_angle_iff hM z hs ht hz hz' hst _ _).trans ?_
    rw [dir_smul_rot hs, dir_smul_rot ht]
    have h5 := N.turn_add hs ht hst
    set A := F.dir bv s (e₀.ray s)
    set A' := F.dir bu t (e₀'.ray t)
    set θ := (F.Xb bv).turn (q bv).1 s
    set θ' := (F.Xb bu).turn (q bu).1 t
    set a := ((ZSp.par p.1.1.2.2).1 ⟨(_, _), hst⟩).2.2.2
    set a₀ := ((ZSp.par F.X.center.1.2.2).1 ⟨(_, _), hst⟩).2.2.2
    have h6 : Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * θ' * Complex.I) * Complex.exp (-2 * Real.pi * a₀ * Complex.I) = Complex.exp (-2 * Real.pi * a * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h7 : (θ : ℂ) + θ' = -(a - a₀) := by exact_mod_cast h5
      linear_combination (2 * Real.pi * Complex.I) * h7
    have n1 := Complex.exp_ne_zero (2 * Real.pi * θ * Complex.I)
    have n2 := Complex.exp_ne_zero (2 * Real.pi * θ' * Complex.I)
    have nc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have nc' : (c' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc'.ne'
    constructor
    · rintro ⟨r, hr, h8⟩
      refine ⟨r / (c * c'), div_pos hr (mul_pos hc hc'), ?_⟩
      rw [← h6] at h8
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero nc nc')]
      refine mul_left_cancel₀ (mul_ne_zero n1 n2) ?_
      linear_combination h8
    · rintro ⟨r, hr, h8⟩
      refine ⟨c * c' * r, mul_pos (mul_pos hc hc') hr, ?_⟩
      rw [← h6]
      push_cast
      linear_combination (c * c' * Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * θ' * Complex.I)) * h8
  constructor
  · intro hf s t hst
    have hs : s ∈ (F.𝔓.C bv).neg ∪ (F.𝔓.C bv).pos := Or.inr ((iface_ends bv).1 (Or.inr ⟨_, hst⟩))
    have ht : t ∈ (F.𝔓.C bu).neg ∪ (F.𝔓.C bu).pos := Or.inl ((iface_ends bu).2 (Or.inr ⟨_, hst⟩))
    obtain ⟨z, hz, hz'⟩ := (N.joins_iff hM hs ht).2 hst
    exact (key s t hst z hz hz').1 (hf z)
  · intro hf z
    obtain ⟨s, hs, hz⟩ : ∃ s ∈ (F.𝔓.C bv).pos, ChartData.pr (X := F.Xb bv) (q bv).1 s = z.1.1 := z.1.2
    obtain ⟨t, ht, hz'⟩ : ∃ t ∈ (F.𝔓.C bu).neg, ChartData.pr (X := F.Xb bu) (q bu).1 t = (M.e z).1 := (M.e z).2
    have hst := (N.joins_iff hM (Or.inr hs) (Or.inl ht)).1 ⟨z, hz.symm, hz'.symm⟩
    exact (key s t hst z hz.symm hz'.symm).2 (hf s t hst)

/-! ### The indices -/

/-- The free punctures of the part `b`. -/
abbrev Ends (F : FaceSetup a x 𝒥) (b : 𝒥) : Type := {y : (_root_.SFT.bld (F.Xb b).hB).dom.S // (_root_.SFT.bld (F.Xb b).hB).IsFree y}

/-- The images of the free punctures in the building over `q`. -/
def endPt (F : FaceSetup a x 𝒥) (b : 𝒥) (q : (F.Xb b).O) (y : F.Ends b) : ((F.Xb b).glued q.1 q.2).dom.S := ChartData.pr (X := F.Xb b) q.1 y.1

omit N in
theorem exists_lists (b : 𝒥) (e₀ : NumDeco bp (_root_.SFT.bld (F.Xb b).hB)) : ∃ lP lN : List (F.Ends b), ∀ (q : (F.Xb b).O) (e : NumDeco bp ((F.Xb b).glued q.1 q.2)), (decoMap bp q.2).Rel e₀ e → e.P = lP.map (F.endPt b q) ∧ e.N = lN.map (F.endPt b q) := by
  have key : ∀ l : List (_root_.SFT.bld (F.Xb b).hB).dom.S, (∀ y ∈ l, (_root_.SFT.bld (F.Xb b).hB).IsFree y) → ∃ l' : List (F.Ends b), l'.map Subtype.val = l := fun l hl => by
    lift l to List (F.Ends b) using hl
    exact ⟨l, rfl⟩
  obtain ⟨lP, hP⟩ := key e₀.P fun y hy => Or.inl ((e₀.memP y).1 hy)
  obtain ⟨lN, hN⟩ := key e₀.N fun y hy => Or.inr ((e₀.memN y).1 hy)
  refine ⟨lP, lN, fun q e h => ⟨?_, ?_⟩⟩
  · rw [h.2.1, ← hP, List.map_map]; rfl
  · rw [h.1, ← hN, List.map_map]; rfl

/-- **The decorations over `q` are indexed by the ends of the parts**, and the pairs of the matching by the interface pairs of `B`. -/
theorem Near.endIndex {M} (hM : F.Joined p q bv bu M) {e : NumDeco bp ((F.Xb bv).glued (q bv).1 (q bv).2)} {e' : NumDeco bp ((F.Xb bu).glued (q bu).1 (q bu).2)} {lP lN : List (F.Ends bv)} {lP' lN' : List (F.Ends bu)}
    (h : e.P = lP.map (F.endPt bv (q bv)) ∧ e.N = lN.map (F.endPt bv (q bv))) (h' : e'.P = lP'.map (F.endPt bu (q bu)) ∧ e'.N = lN'.map (F.endPt bu (q bu))) :
    EndIndex M e.toDeco e'.toDeco (F.endPt bv (q bv)) (F.endPt bu (q bu)) (fun s t => F.B.IsIface (F.𝔓.e bv s.1) (F.𝔓.e bu t.1)) lP lN lP' lN' where
  injf s s' hs := Subtype.ext ((decoMap bp (q bv).2).injFree s.2 s'.2 hs)
  injg s s' hs := Subtype.ext ((decoMap bp (q bu).2).injFree s.2 s'.2 hs)
  P := h.1
  N := h.2
  P' := h'.1
  N' := h'.2
  joins s t := (N.joins_iff hM s.2.symm t.2.symm).symm

omit N in
theorem orbit_endPt (b : 𝒥) (q : (F.Xb b).O) (y : F.Ends b) : ((F.Xb b).glued q.1 q.2).data.orbit (F.endPt b q y) = (F.𝔓.C b).orbit y.1 := (ChartData.glued_orbit q.2 (free_dom b q y.2.symm))

/-- **The matching at a neighbouring point.** Let the building over `p` be joined by `M` from the buildings over `q_{bv}`, `q_{bu}`, with fitting decorations, and let the points `p₁`, `q₁` belong together as well. If the trivial cylinders over `p₁` are standard, the building over `p₁` is joined by some
`M₁`; the decorations which belong to the given ones fit, and the sign and the free ends are the same. -/
theorem Near.exists_matching (N₁ : F.Near p₁ q₁) (hi : Injective F.𝔓.i) (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (h1 : F.B.top = 1) (hc : NoCylPart (_root_.SFT.bld F.hB)) (hh : (F.X.glued p₁.1 p₁.2).CylHolomorphic)
    {M} (hM : F.Joined p q bv bu M) {e₀ : NumDeco bp (_root_.SFT.bld (F.Xb bv).hB)} {e₀' : NumDeco bp (_root_.SFT.bld (F.Xb bu).hB)} {e : NumDeco bp ((F.Xb bv).glued (q bv).1 (q bv).2)} {e' : NumDeco bp ((F.Xb bu).glued (q bu).1 (q bu).2)}
    {e₁ : NumDeco bp ((F.Xb bv).glued (q₁ bv).1 (q₁ bv).2)} {e₁' : NumDeco bp ((F.Xb bu).glued (q₁ bu).1 (q₁ bu).2)}
    (h : (decoMap bp (q bv).2).Rel e₀ e) (h' : (decoMap bp (q bu).2).Rel e₀' e') (k : (decoMap bp (q₁ bv).2).Rel e₀ e₁) (k' : (decoMap bp (q₁ bu).2).Rel e₀' e₁') (hf : Fits M e.toDeco e'.toDeco) :
    ∃ M₁, F.Joined p₁ q₁ bv bu M₁ ∧ Fits M₁ e₁.toDeco e₁'.toDeco ∧ (∀ par, faceSign M₁ e₁.toDeco e₁'.toDeco par = faceSign M e.toDeco e'.toDeco par) ∧
      (freeNeg M₁ e₁'.toDeco).map ((F.Xb bu).glued (q₁ bu).1 (q₁ bu).2).data.orbit = (freeNeg M e'.toDeco).map ((F.Xb bu).glued (q bu).1 (q bu).2).data.orbit ∧
      e₁.N.map ((F.Xb bv).glued (q₁ bv).1 (q₁ bv).2).data.orbit = e.N.map ((F.Xb bv).glued (q bv).1 (q bv).2).data.orbit ∧
      e₁'.P.map ((F.Xb bu).glued (q₁ bu).1 (q₁ bu).2).data.orbit = e'.P.map ((F.Xb bu).glued (q bu).1 (q bu).2).data.orbit ∧
      (freePos M₁ e₁.toDeco).map ((F.Xb bv).glued (q₁ bv).1 (q₁ bv).2).data.orbit = (freePos M e.toDeco).map ((F.Xb bv).glued (q bv).1 (q bv).2).data.orbit := by
  obtain ⟨M₁, hM₁⟩ := N₁.exists_joined' hi iv iu h1 hc hh
  obtain ⟨lP, lN, hl⟩ := exists_lists bv e₀
  obtain ⟨lP', lN', hl'⟩ := exists_lists bu e₀'
  have i0 := N.endIndex hM (hl _ _ h) (hl' _ _ h')
  have i1 := N₁.endIndex hM₁ (hl _ _ k) (hl' _ _ k')
  exact ⟨M₁, hM₁, (N₁.fits_iff hM₁ k k').2 ((N.fits_iff hM h h').1 hf), i0.congr i1 (fun s => (orbit_endPt bv _ s).trans (orbit_endPt bv _ s).symm) fun t => (orbit_endPt bu _ t).trans (orbit_endPt bu _ t).symm⟩

end FaceSetup


end SFT
