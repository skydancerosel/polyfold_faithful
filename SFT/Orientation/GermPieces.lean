import SFT.Orientation.GermSetup
import SFT.Orientation.BreakDeco
import SFT.Orientation.FloorIsoOwn

/-!
# The choices at the two floors over the pieces of one system of charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `𝔰` be the choices `GermSetup` at `x`: one system `F` of compatible charts whose parts `b_v`, `b_u` are the two floors, and the isomorphism `Φ` of the joined building with the centre of the chart.

* `CentreSetup.withT`: the choices `S` at an object with `S.T = T`, written with `T` as their trivialization. They are equal to `S` (`CentreSetup.withT_eq`), and their trivialization is `T` by definition.
* `CentreSetup.isCentreIso_self`: the isomorphism of the centre in the chart of `S` itself is `y ↦ pr y`.
* `GermPieces 𝔰`: the isomorphisms `g_v`, `g_u` of the floors with the pieces which are given by `Φ`, the isomorphisms `y ↦ pr y` of the centres, and choices at the objects of the pieces in the charts `F.Tb b` with the decorations `f_v d` and `f_u d'`. **`GermSetup.nonempty_germPieces`**: they exist.
* `GermPieces.fv`, `fu`, `Sv`, `Su`: the isomorphisms with the buildings over the objects of the pieces, and the choices there. `isCentreIso_low`, `isCentreIso_upp`, `deco_low`, `deco_upp`, `mem_low`, `mem_upp` are the hypotheses of `Building.IsJoinDeco.exists_inputs`.
* **`GermPieces.isFloorIso_low`**, **`GermPieces.isFloorIso_upp`**: `f_v`, `f_u` belong to the own germ and to `Φ`.
* **`GermPieces.e_low`**, **`GermPieces.e_upp`**: an isomorphism `ε` of the curves of a floor with the surface of the piece which lies over `f_v`, `f_u` in the sense of `exists_inputs` is the inverse of the embedding `e_b` of the piece.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT
open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

/-! ## 1. Choices with a given trivialization -/

section WithT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

/-- **The choices `S` with `S.T = T`, written with `T` as their trivialization.** -/
@[reducible] def CentreSetup.withT (S : CentreSetup a 𝔉 bp hx) {T : ChartTriv a x} (h : S.T = T) : CentreSetup a 𝔉 bp hx where
  T := T
  centred := by subst h; exact S.centred
  top_eq := by subst h; exact S.top_eq
  top := by subst h; exact S.top
  node := by subst h; exact S.node
  iface := by subst h; exact S.iface
  𝒜 := by subst h; exact S.𝒜
  h := by subst h; exact S.h
  level := by subst h; exact S.level
  C := by subst h; exact S.C
  link := by subst h; exact S.link
  Fc := by subst h; exact S.Fc
  f := by subst h; exact S.f
  W := by subst h; exact S.W
  s₂ := by subst h; exact S.s₂
  filled := by subst h; exact S.filled
  M := by subst h; exact S.M
  M_g := by subst h; exact S.M_g
  M_A := by subst h; exact S.M_A
  M_cen := by subst h; exact S.M_cen
  M_inv := by subst h; exact S.M_inv
  M_Bc := by subst h; exact S.M_Bc
  D₀ := by subst h; exact S.D₀
  cut := by subst h; exact S.cut
  X₁ := by subst h; exact S.X₁
  i₁ := by subst h; exact S.i₁
  i₂ := by subst h; exact S.i₂
  i₃ := by subst h; exact S.i₃
  c := by subst h; exact S.c
  d := by subst h; exact S.d
  𝒪 := by subst h; exact S.𝒪
  uses := by subst h; exact S.uses
  marked := by subst h; exact S.marked
  l := by subst h; exact S.l
  order := by subst h; exact S.order
  nodup := by subst h; exact S.nodup
  all := by subst h; exact S.all

/-- These are the same choices. -/
theorem CentreSetup.withT_eq (S : CentreSetup a 𝔉 bp hx) {T : ChartTriv a x} (h : S.T = T) : S.withT h = S := by
  subst h; rfl

/-- **The isomorphism of the centre in the chart of `S` itself** is `y ↦ pr y`. -/
theorem CentreSetup.isCentreIso_self (S : CentreSetup a 𝔉 bp hx) {G : Building.Iso (bld S.T.i.X.hB) (S.T.bld x)} (hG : ∀ y, G.φ.φ y = ChartData.pr (S.T.pt x).1 y) : S.IsCentreIso S.T S.T.mem G := fun y =>
  (hG y).trans (congrArg (fun g : Building.Iso (S.T.bld x) (S.T.bld x) => g.φ.φ (ChartData.pr (S.T.pt x).1 y)) (ChartTriv.morIso_unit S.T.mem)).symm

end WithT

/-! ## 2. The choices over the pieces -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}
  {x : R.S.A.X.PObj.Level 1} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u}

/-- **The choices at the two floors over the pieces of the system `𝔰`.** `g_v`, `g_u` are the isomorphisms of `v`, `u` with the pieces which are given by `Φ`; `c₀`, `c_v`, `c_u` are the isomorphisms `y ↦ pr y` of the centres of the charts with the buildings over `x`, `x_{b_v}`, `x_{b_u}`; and `S_v`, `S_u` are choices at `x_{b_v}`, `x_{b_u}` in the charts of the pieces, with the decorations `f_v d`, `f_u d'` for `f_v = c_v g_v`, `f_u = c_u g_u`. -/
structure GermPieces (𝔰 : GermSetup x 𝔉 hv hu M d d') where
  c₀ : Building.Iso (bld 𝔰.F.X.hB) (𝔰.F.T.bld (R.S.A.X.PObj.levelVal 1 x))
  c₀_pr : ∀ y, c₀.φ.φ y = ChartData.pr (X := 𝔰.F.X) (𝔰.F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 y
  gv : Building.Iso v (bld (𝔰.F.𝔓.hC 𝔰.bv))
  gu : Building.Iso u (bld (𝔰.F.𝔓.hC 𝔰.bu))
  gv_e : ∀ z, 𝔰.F.𝔓.e 𝔰.bv (gv.φ.φ z) = inLow 𝔰.𝔠.Φ z
  gu_e : ∀ z, 𝔰.F.𝔓.e 𝔰.bu (gu.φ.φ z) = inUpp 𝔰.𝔠.Φ z
  cv : Building.Iso (bld (𝔰.F.𝔓.hC 𝔰.bv)) ((𝔰.F.Tb 𝔰.bv).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv)))
  cu : Building.Iso (bld (𝔰.F.𝔓.hC 𝔰.bu)) ((𝔰.F.Tb 𝔰.bu).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu)))
  cv_pr : ∀ y, cv.φ.φ y = ChartData.pr (X := 𝔰.F.Xb 𝔰.bv) ((𝔰.F.Tb 𝔰.bv).pt (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv))).1 y
  cu_pr : ∀ y, cu.φ.φ y = ChartData.pr (X := 𝔰.F.Xb 𝔰.bu) ((𝔰.F.Tb 𝔰.bu).pt (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu))).1 y
  Sv₀ : CentreSetup R 𝔉 bp (𝔰.xb_mem_smoothSet 𝔰.bv)
  Su₀ : CentreSetup R 𝔉 bp (𝔰.xb_mem_smoothSet 𝔰.bu)
  Tv : Sv₀.T = 𝔰.F.Tb 𝔰.bv
  Tu : Su₀.T = 𝔰.F.Tb 𝔰.bu
  dv : Sv₀.deco = (ModelDeco.inTriv (𝔰.F.Tb 𝔰.bv) (𝔰.F.Tb 𝔰.bv).mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (gv.trans cv) d.num.cls)
  du : Su₀.deco = (ModelDeco.inTriv (𝔰.F.Tb 𝔰.bu) (𝔰.F.Tb 𝔰.bu).mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (gu.trans cu) d'.num.cls)
  mem_low : R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv) ∈ floorSet R
  mem_upp : R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu) ∈ floorSet R

/-- **The choices over the pieces exist** for every system `𝔰`, if the floors have no trivial cylinders and no nodes. -/
theorem GermSetup.nonempty_germPieces (𝔰 : GermSetup x 𝔉 hv hu M d d') (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) (nv' : ∀ z, ¬ v.data.IsTrivialCyl z) (nu' : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) : Nonempty (GermPieces 𝔰) := by
  obtain ⟨gv, h1⟩ := 𝔰.F.𝔓.exists_isoLow 𝔰.injective_i 𝔰.low nv' 𝔰.𝔠.Φ
  obtain ⟨gu, h2⟩ := 𝔰.F.𝔓.exists_isoUpp 𝔰.injective_i 𝔰.upp nu' 𝔰.𝔠.Φ
  obtain ⟨c₀, h0⟩ := 𝔰.F.X.exists_isoCenter_of_eq (𝔰.F.T.pt (R.S.A.X.PObj.levelVal 1 x)).2 (congrArg Subtype.val 𝔰.F.pt_center)
  obtain ⟨cv, h3⟩ := (𝔰.F.Xb 𝔰.bv).exists_isoCenter_of_eq ((𝔰.F.Tb 𝔰.bv).pt (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv))).2 (congrArg Subtype.val (𝔰.F.ptb_center 𝔰.bv))
  obtain ⟨cu, h4⟩ := (𝔰.F.Xb 𝔰.bu).exists_isoCenter_of_eq ((𝔰.F.Tb 𝔰.bu).pt (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu))).2 (congrArg Subtype.val (𝔰.F.ptb_center 𝔰.bu))
  obtain ⟨m1, Sv, a1, a2, -⟩ := nv.exists_centreSetup (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) d (𝔰.F.Tb 𝔰.bv) (congrArg Subtype.val (𝔰.F.ptb_center 𝔰.bv)) (gv.trans cv) (𝔰.xb_mem_smoothSet 𝔰.bv)
  obtain ⟨m2, Su, b1, b2, -⟩ := nu.exists_centreSetup (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) d' (𝔰.F.Tb 𝔰.bu) (congrArg Subtype.val (𝔰.F.ptb_center 𝔰.bu)) (gu.trans cu) (𝔰.xb_mem_smoothSet 𝔰.bu)
  exact ⟨⟨c₀, h0, gv, gu, h1, h2, cv, cu, h3, h4, Sv, Su, a1, b1, a2, b2, m1, m2⟩⟩

namespace GermPieces

variable {𝔰 : GermSetup x 𝔉 hv hu M d d'} (𝔭 : GermPieces 𝔰)

/-- The isomorphism `f_v` of the lower floor with the building over `x_{b_v}`. -/
abbrev fv : Building.Iso v ((𝔰.F.Tb 𝔰.bv).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv))) := 𝔭.gv.trans 𝔭.cv

/-- The isomorphism `f_u` of the upper floor with the building over `x_{b_u}`. -/
abbrev fu : Building.Iso u ((𝔰.F.Tb 𝔰.bu).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu))) := 𝔭.gu.trans 𝔭.cu

/-- The choices at `x_{b_v}`. Their trivialization is `F.Tb b_v` by definition. -/
abbrev Sv : CentreSetup R 𝔉 bp (𝔰.xb_mem_smoothSet 𝔰.bv) := 𝔭.Sv₀.withT 𝔭.Tv

/-- The choices at `x_{b_u}`. Their trivialization is `F.Tb b_u` by definition. -/
abbrev Su : CentreSetup R 𝔉 bp (𝔰.xb_mem_smoothSet 𝔰.bu) := 𝔭.Su₀.withT 𝔭.Tu

theorem Sv_T : 𝔭.Sv.T = 𝔰.F.Tb 𝔰.bv := rfl

theorem Su_T : 𝔭.Su.T = 𝔰.F.Tb 𝔰.bu := rfl

/-- The decoration of `S_v` is `f_v d`. -/
theorem deco_low : 𝔭.Sv.deco = (ModelDeco.inTriv (𝔰.F.Tb 𝔰.bv) (𝔰.F.Tb 𝔰.bv).mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔭.fv d.num.cls) :=
  (congrArg CentreSetup.deco (𝔭.Sv₀.withT_eq 𝔭.Tv)).trans 𝔭.dv

/-- The decoration of `S_u` is `f_u d'`. -/
theorem deco_upp : 𝔭.Su.deco = (ModelDeco.inTriv (𝔰.F.Tb 𝔰.bu) (𝔰.F.Tb 𝔰.bu).mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt 𝔭.fu d'.num.cls) :=
  (congrArg CentreSetup.deco (𝔭.Su₀.withT_eq 𝔭.Tu)).trans 𝔭.du

/-- `c_v` is the isomorphism of the centre for `S_v`. -/
theorem isCentreIso_low : 𝔭.Sv.IsCentreIso (𝔰.F.Tb 𝔰.bv) (𝔰.F.Tb 𝔰.bv).mem 𝔭.cv := 𝔭.Sv.isCentreIso_self 𝔭.cv_pr

/-- `c_u` is the isomorphism of the centre for `S_u`. -/
theorem isCentreIso_upp : 𝔭.Su.IsCentreIso (𝔰.F.Tb 𝔰.bu) (𝔰.F.Tb 𝔰.bu).mem 𝔭.cu := 𝔭.Su.isCentreIso_self 𝔭.cu_pr

/-! ## 3. The isomorphisms of the floors belong to the own germ -/

section Own

variable (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)

/-- **`f_v` belongs to the own germ and to `Φ`.** -/
theorem isFloorIso_low : IsFloorIso 𝔰.F.T (𝔰.F.Tb 𝔰.bv) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv)) 0 (VarGermRel (𝔰.own ha hs).toVarGerm 𝔰.bv) (inLow (𝔰.𝔠.Φ.trans 𝔭.c₀)) 𝔭.fv := by
  rw [𝔰.own_toVarGerm ha hs]
  exact FaceSetup.isFloorIso_low 𝔰.G 𝔰.Λ 𝔰.u₀_mem 𝔰.u₀_smooth 𝔰.pt_u₀ 𝔰.ptb_u₀ 𝔰.𝔠.Φ 𝔭.c₀ 𝔭.c₀_pr 𝔰.u₀_eq 𝔰.injective_i 𝔰.low 𝔭.gv 𝔭.gv_e 𝔭.fv fun z => 𝔭.cv_pr _

/-- **`f_u` belongs to the own germ and to `Φ`.** -/
theorem isFloorIso_upp : IsFloorIso 𝔰.F.T (𝔰.F.Tb 𝔰.bu) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu)) 1 (VarGermRel (𝔰.own ha hs).toVarGerm 𝔰.bu) (inUpp (𝔰.𝔠.Φ.trans 𝔭.c₀)) 𝔭.fu := by
  rw [𝔰.own_toVarGerm ha hs]
  exact FaceSetup.isFloorIso_upp 𝔰.G 𝔰.Λ 𝔰.u₀_mem 𝔰.u₀_smooth 𝔰.pt_u₀ 𝔰.ptb_u₀ 𝔰.𝔠.Φ 𝔭.c₀ 𝔭.c₀_pr 𝔰.u₀_eq 𝔰.injective_i 𝔰.upp 𝔭.gu 𝔭.gu_e 𝔭.fu fun z => 𝔭.cu_pr _

end Own

/-! ## 4. The isomorphisms of the curves lie over the embeddings of the pieces -/

/-- **The lower floor**: an isomorphism `ε` of the curves of the floor with the surface of the piece which lies over `f_v` followed by the inverse of `c_v`, as in `Building.IsJoinDeco.exists_inputs`, satisfies `e_{b_v} (ε z) = z`. -/
theorem e_low (ε : ((𝔰.F.T.i.X.partLev false).cylPart.surf true).Iso 𝔭.Sv.T.i.X.Srf)
    (h : ∀ y z, ε.φ z = (𝔭.fv.trans 𝔭.cv.symm).φ.φ y → 𝔰.𝔠.Φ.φ.φ (Building.joinLow hv hu M y) = 𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) (z : ((𝔰.F.T.i.X.partLev false).cylPart.surf true).S) :
    𝔰.F.𝔓.e 𝔰.bv (ε.φ z) = 𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z) := by
  have h1 : 𝔭.gv.φ.φ (𝔭.gv.φ.φ.symm (ε.φ z)) = ε.φ z := 𝔭.gv.φ.φ.apply_symm_apply _
  have h2 : (𝔭.fv.trans 𝔭.cv.symm).φ.φ (𝔭.gv.φ.φ.symm (ε.φ z)) = 𝔭.gv.φ.φ (𝔭.gv.φ.φ.symm (ε.φ z)) := 𝔭.cv.φ.φ.symm_apply_apply _
  exact (congrArg (𝔰.F.𝔓.e 𝔰.bv) h1.symm).trans ((𝔭.gv_e _).trans (h _ z (h2.trans h1).symm))

/-- **The upper floor**: an isomorphism `ε` of the curves of the floor with the surface of the piece which lies over `f_u` followed by the inverse of `c_u`, as in `Building.IsJoinDeco.exists_inputs`, satisfies `e_{b_u} (ε z) = z`. -/
theorem e_upp (ε : ((𝔰.F.T.i.X.partLev true).cylPart.surf true).Iso 𝔭.Su.T.i.X.Srf)
    (h : ∀ y z, ε.φ z = (𝔭.fu.trans 𝔭.cu.symm).φ.φ y → 𝔰.𝔠.Φ.φ.φ (Building.joinUpp hv hu M y) = 𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) (z : ((𝔰.F.T.i.X.partLev true).cylPart.surf true).S) :
    𝔰.F.𝔓.e 𝔰.bu (ε.φ z) = 𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z) := by
  have h1 : 𝔭.gu.φ.φ (𝔭.gu.φ.φ.symm (ε.φ z)) = ε.φ z := 𝔭.gu.φ.φ.apply_symm_apply _
  have h2 : (𝔭.fu.trans 𝔭.cu.symm).φ.φ (𝔭.gu.φ.φ.symm (ε.φ z)) = 𝔭.gu.φ.φ (𝔭.gu.φ.φ.symm (ε.φ z)) := 𝔭.cu.φ.φ.symm_apply_apply _
  exact (congrArg (𝔰.F.𝔓.e 𝔰.bu) h1.symm).trans ((𝔭.gu_e _).trans (h _ z (h2.trans h1).symm))

end GermPieces

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["withT", "withT_eq", "isCentreIso_self", "GermPieces", "mk", "rec", "recOn", "casesOn", "nonempty_germPieces", "isFloorIso_low", "isFloorIso_upp", "e_low", "e_upp", "deco_low", "deco_upp", "isCentreIso_low", "isCentreIso_upp"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
