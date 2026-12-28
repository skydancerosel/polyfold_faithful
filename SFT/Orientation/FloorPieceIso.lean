import SFT.Invariance.FaceMatching

/-!
# The isomorphisms of the floors with the pieces, induced by the joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6–1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14.

Let the building at the centre of a chart be isomorphic by `Φ` to the building joined from `v` (below) and `u` (above), and let the pieces `b_v`, `b_u` of the chart be its two floors. An arbitrary isomorphism of `v` with the piece `b_v` differs from `Φ` by an automorphism of `v`, which may change an orientation. The isomorphism which is used is the one induced by `Φ`.

* `PieceSystem.range_e`: the image of the piece `b` is the floor `i b` without its trivial cylinders, if `i` is injective.
* **`PieceSystem.exists_isoLow`**, **`PieceSystem.exists_isoUpp`**: the isomorphism `g` with `e_b (g z) = Φ z` on the floor. It is unique (`PieceSystem.iso_unique`).
* `ChartData.exists_isoCenter_of_eq`: the building at the centre is the one over a point with the centre as value, by `y ↦ pr y`.
* **`FaceSetup.exists_floorIsos`**: the isomorphisms `f_v`, `f_u` onto the buildings over `x_{b_v}`, `x_{b_u}`, with `f_v z = pr (g_v z)` and `e_{b_v} (g_v z) = Φ z`.

The floors have no trivial cylinders. The set of matched pairs may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The pieces -/

namespace PieceSystem

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝒥 : Type} (𝔓 : PieceSystem hB 𝒥)
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- **The image of a piece is its floor**, without the trivial cylinders. -/
theorem range_e (hi : Injective 𝔓.i) (b : 𝒥) : range (𝔓.e b) = (_root_.SFT.bld hB).floorPart (𝔓.i b) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨𝔓.floor b y, (𝔓.not_cyl b y).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b', y, rfl⟩ := 𝔓.cover x h2
    obtain rfl : b' = b := hi (Fin.ext ((𝔓.floor b' y).symm.trans h1))
    exact ⟨y, rfl⟩

/-- An isomorphism onto a piece is determined by its composition with the embedding. -/
theorem iso_unique {b : 𝒥} {g g' : Building.Iso v (_root_.SFT.bld (𝔓.hC b))} (h : ∀ z, 𝔓.e b (g.φ.φ z) = 𝔓.e b (g'.φ.φ z)) : g = g' :=
  Building.Iso.ext (NodedSurface.Iso.ext fun z => (𝔓.agree b).emb.injective (h z))

/-- **The lower floor and its piece**: the isomorphism induced by `Φ`. -/
theorem exists_isoLow (hi : Injective 𝔓.i) {bv : 𝒥} (iv : (𝔓.i bv).1 = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (_root_.SFT.bld hB)) :
    ∃ g : Building.Iso v (_root_.SFT.bld (𝔓.hC bv)), ∀ z, 𝔓.e bv (g.φ.φ z) = inLow Φ z := by
  have h2 : BuildingData.Agree (𝔓.e bv) (_root_.SFT.bld (𝔓.hC bv)).data (_root_.SFT.bld hB).data 0 := by
    have h := 𝔓.agree bv
    rwa [iv] at h
  have hr : range (inLow Φ) = range (𝔓.e bv) := (range_inLow nv Φ).trans ((𝔓.range_e hi bv).trans (by rw [iv])).symm
  exact ⟨isoOfAgree (agree_joinLow hv hu M) h2 Φ (image_univ.trans hr), isoOfAgree_apply (agree_joinLow hv hu M) h2 Φ (image_univ.trans hr)⟩

/-- **The upper floor and its piece.** -/
theorem exists_isoUpp (hi : Injective 𝔓.i) {bu : 𝒥} (iu : (𝔓.i bu).1 = 1) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (_root_.SFT.bld hB)) :
    ∃ g : Building.Iso u (_root_.SFT.bld (𝔓.hC bu)), ∀ z, 𝔓.e bu (g.φ.φ z) = inUpp Φ z := by
  have h2 : BuildingData.Agree (𝔓.e bu) (_root_.SFT.bld (𝔓.hC bu)).data (_root_.SFT.bld hB).data 1 := by
    have h := 𝔓.agree bu
    rwa [iu] at h
  have hr : range (inUpp Φ) = range (𝔓.e bu) := (range_inUpp nu Φ).trans ((𝔓.range_e hi bu).trans (by rw [iu])).symm
  exact ⟨isoOfAgree (agree_joinUpp hv hu M) h2 Φ (image_univ.trans hr), isoOfAgree_apply (agree_joinUpp hv hu M) h2 Φ (image_univ.trans hr)⟩

end PieceSystem

/-! ## 2. The buildings over the points of the charts -/

/-- **The building at the centre and the one over a point `p` with the centre as value**, by `y ↦ pr y`. -/
theorem ChartData.exists_isoCenter_of_eq (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) (h : p = X.center) : ∃ c : Building.Iso (_root_.SFT.bld X.hB) (X.glued p hp), ∀ y, c.φ.φ y = ChartData.pr p y := by
  subst h
  exact X.exists_isoCenter

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} (F : FaceSetup a x 𝒥) {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- **The isomorphisms of the floors**: `f_v` is `Φ` on the lower floor, read in the piece `b_v`, and `f_u` is `Φ` on the upper floor, read in the piece `b_u`. -/
theorem FaceSetup.exists_floorIsos (hi : Injective F.𝔓.i) {bv bu : 𝒥} (iv : (F.𝔓.i bv).1 = 0) (iu : (F.𝔓.i bu).1 = 1) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (_root_.SFT.bld F.X.hB)) :
    ∃ (gv : Building.Iso v (_root_.SFT.bld (F.𝔓.hC bv))) (gu : Building.Iso u (_root_.SFT.bld (F.𝔓.hC bu)))
      (fv : Building.Iso v ((F.Tb bv).bld (a.S.A.X.PObj.levelVal 1 (F.xb bv)))) (fu : Building.Iso u ((F.Tb bu).bld (a.S.A.X.PObj.levelVal 1 (F.xb bu)))),
      (∀ z, F.𝔓.e bv (gv.φ.φ z) = inLow Φ z) ∧ (∀ z, F.𝔓.e bu (gu.φ.φ z) = inUpp Φ z) ∧
      (∀ z, fv.φ.φ z = ChartData.pr (X := F.Xb bv) ((F.Tb bv).pt (a.S.A.X.PObj.levelVal 1 (F.xb bv))).1 (gv.φ.φ z)) ∧ ∀ z, fu.φ.φ z = ChartData.pr (X := F.Xb bu) ((F.Tb bu).pt (a.S.A.X.PObj.levelVal 1 (F.xb bu))).1 (gu.φ.φ z) := by
  obtain ⟨gv, h1⟩ := F.𝔓.exists_isoLow hi iv nv Φ
  obtain ⟨gu, h2⟩ := F.𝔓.exists_isoUpp hi iu nu Φ
  obtain ⟨cv, h3⟩ := (F.Xb bv).exists_isoCenter_of_eq ((F.Tb bv).pt (a.S.A.X.PObj.levelVal 1 (F.xb bv))).2 (congrArg Subtype.val (F.ptb_center bv))
  obtain ⟨cu, h4⟩ := (F.Xb bu).exists_isoCenter_of_eq ((F.Tb bu).pt (a.S.A.X.PObj.levelVal 1 (F.xb bu))).2 (congrArg Subtype.val (F.ptb_center bu))
  exact ⟨gv, gu, gv.trans cv, gu.trans cu, h1, h2, fun z => h3 _, fun z => h4 _⟩

end SFT
