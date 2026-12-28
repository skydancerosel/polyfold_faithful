import SFT.Orientation.GermChart
import SFT.Orientation.CentreIsoOf
import SFT.Orientation.FloorIsoGerm
import SFT.Orientation.PointOrientation

/-!
# The decorations and orientations at a joined building and at its floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The sign rule at a joined building is computed in a chart centred at `x`, with the decoration `e₀` of the building at the centre; the orientation `limDeco` is stated for the building over `x` in an arbitrary trivialization. At the two floors it is the orientation of some choices in a chart centred at the floor.

* **`GermChart.exists_deco`**: the decoration `e₀` is carried to one of the building over `x` in every trivialization `T`; its orbits at the free ends are those of `d'` and `d` in the order of the sign rule, and `limDeco` at `T` is the orientation `decoOrx` in the chart at the centre. Neither the decoration nor the isomorphism depends on anything but `T` and the choices `𝔠`.
* **`Building.IsSmoothFloor.exists_centreSetup`**: in every chart centred at an object over a building `v` with one floor and no nodes there are choices with the decoration `f_v d`, and their orientation is the one of `limDeco`. `exists_centreSetup_triv`: the same for a decoration which is read in another trivialization.
* `trivIso_trans_trivIso`: the transition between two trivializations and back is the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface Building EndSystem ChartData SFT.Orientation Filler SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
variable [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

/-- The transition from `T` to `T'` and back is the identity. -/
theorem trivIso_trans_trivIso {x : R.S.A.X.PObj.Level 1} (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {β : Building H 3 (δ.δ 0).δ} (Ψ : Building.Iso β (T.bld (R.S.A.X.PObj.levelVal 1 x))) : (Ψ.trans (trivIso T T')).trans (trivIso T' T) = Ψ := by
  have h := ChartTriv.morIso_comp (T := T) (T' := T') (T'' := T) (φ := R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (ψ := R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (h1 := R.S.A.X.src_unit _) (h2 := R.S.A.X.tgt_unit _) (hy := T.mem) (hy' := T'.mem) (hy'' := T.mem) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _)
    ((R.S.A.X.src_comp _ _ ((R.S.A.X.src_unit _).trans (R.S.A.X.tgt_unit _).symm)).trans (R.S.A.X.src_unit _)) ((R.S.A.X.tgt_comp _ _ ((R.S.A.X.src_unit _).trans (R.S.A.X.tgt_unit _).symm)).trans (R.S.A.X.tgt_unit _))
  have h1 : ∀ (φ : R.S.A.Mor) (hφ : φ = R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (k1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (k2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x), ChartTriv.morIso (T := T) (T' := T) φ k1 k2 T.mem T.mem = Building.Iso.refl _ := by
    rintro φ rfl k1 k2; exact ChartTriv.morIso_unit T.mem
  have h2 : (trivIso T T').trans (trivIso T' T) = Building.Iso.refl _ := h.symm.trans (h1 _ (GroupoidStr.comp_unit_of_eq (G := R.S.A.X.toGroupoidStr) (R.S.A.X.src_unit _)) _ _)
  exact (congrArg Ψ.trans h2 : Ψ.trans ((trivIso T T').trans (trivIso T' T)) = _)

set_option maxHeartbeats 4000000 in
/-- **The decoration of the joined building in every trivialization.** Let `𝔠` be the choices in the chart `T₀` centred at `x`, with the isomorphism `Φ` of the joined building with the centre and its decoration `e₀`, and let `T` be any trivialization at `x`. `G₀` is the isomorphism `y ↦ pr y` of the centre with the building over `x` in `T₀`, `e₁` the image of `e₀`, and `g` the change of the trivialization. Then `g(e₁)` has at the free ends the orbits of the sign rule, and
`limDeco` for `g(e₁)` in `T` is `decoOrx` for `e₁` in `T₀`. -/
theorem GermChart.exists_deco {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
    (𝔠 : GermChart T₀ 𝔉 hv hu M d d') (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ (G₀ : Building.Iso (bld T₀.i.X.hB) (T₀.bld (R.S.A.X.PObj.levelVal 1 x))) (e₁ : NumDeco bp (T₀.bld (R.S.A.X.PObj.levelVal 1 x))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      (∀ y, G₀.φ.φ y = ChartData.pr (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).1 y) ∧ (decoMap bp (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔠.e₀.num e₁ ∧ e₁.toDeco = 𝔠.e₀.map G₀ ∧
        e = e₁.toDeco.map (trivIso T₀ T) ∧
        e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        ∀ hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet, limDeco hd hX hF hft hsec hn hb x T e hys = decoOrx hd hX hF hft hsec hn hb T₀ T₀.mem hys e₁ := by
  obtain ⟨G₀, h1, h2⟩ := exists_iso_transport_pr (bp := bp) T₀.i.X (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).2 𝔠.centred
  obtain ⟨e₁, h3, h4⟩ := exists_mapNum G₀ 𝔠.e₀.num
  let g := trivIso T₀ T
  obtain ⟨e₂, h5, h6⟩ := exists_mapNum g e₁
  have hrel : (decoMap bp (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔠.e₀.num e₁ := (DecoMap.map_mk_iff _).1 ((h2 _).symm.trans h4)
  -- the orbits are those of `e₀`
  have horb : ∀ {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (l : List α.dom.S), (l.map f.φ.φ).map β.data.orbit = l.map α.data.orbit := fun f l =>
    (List.map_map ..).trans (List.map_congr_left fun z _ => Building.Iso.orbit f le_rfl (δ.δ 0).pos (δ.δ 0).lt z)
  refine ⟨G₀, e₁, e₁.toDeco.map g, h1, hrel, h3, rfl, ?_, ?_, fun hys => ?_⟩
  · refine (horb g e₁.toDeco.N).trans ?_
    rw [h3]
    exact (horb G₀ 𝔠.e₀.N).trans 𝔠.join.map_orbit_N
  · refine (horb g e₁.toDeco.P).trans ?_
    rw [h3]
    exact (horb G₀ 𝔠.e₀.P).trans 𝔠.join.map_orbit_P
  · rw [← h5, limDeco_eq_decoOrx (centreContinuous_all hd hX hF hft hsec hn hb)]
    exact (decoOrx_triv (centreContinuous_all hd hX hF hft hsec hn hb) T₀.mem T.mem hys h6).symm

set_option maxHeartbeats 1600000 in
/-- **The choices exist in a given chart**: `CentreSetup.exists_setup_chart` with the statement that the chart of `S` is `T`. The conditions on `T` are that it is centred at `x`, and that the building at its centre has one floor, no nodes, and all levels. -/
theorem CentreSetup.exists_setup_eq {x : R.S.A.Obj} {hx : x ∈ R.S.A.X.PObj.smoothSet} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (T : ChartTriv R x) (hc : (T.pt x).1 = T.i.X.center) (hP : (bld T.i.X.hB).IsSmoothFloor) (hl : ∀ m, (bld T.i.X.hB).IsLevel δ m) (e : NumDeco bp (bld T.i.X.hB)) :
    ∃ S : CentreSetup R 𝔉 bp hx, S.T = T ∧ HEq S.d e ∧ S.deco = (ModelDeco.inTriv T T.mem).symm (ChartData.transport bp (T.pt x).2 e.cls) := by
  have i1 := isEmpty_top hP
  have i2 := isEmpty_floorNode hP
  have i3 := isEmpty_iface_of_smooth hP
  have h := isSmoothCylMap hl
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨C, hL⟩ := SFT.Filler.exists_secCoord_near hn T.i.X 𝒜 h hl
  obtain ⟨Fc⟩ := SFT.Filler.exists_fibreChange (C := C) (rest_smooth hl)
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc T.i.D
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := ChartTriv.exists_centreParam T.mem hx hc C Fc
  obtain ⟨D₀, hD, X₁, _, _, _, ⟨c⟩⟩ := T.i.X.exists_centreCut (𝒜 := 𝒜) h
  obtain ⟨𝒪, hU, hm⟩ := T.i.X.exists_centreEnds hb hP.1 hl e.toDeco
  obtain ⟨l, l1, l2, l3⟩ := exists_isEndOrder e.toDeco hP.1
  exact ⟨⟨T, hc, hP.1, 𝒜, h, hl, C, hL, Fc, f, W, s₂, hf, M, m1, m2, m3, m4, m5, D₀, hD, X₁, c, e, 𝒪, hU, hm, l, l1, l2, l3⟩, rfl, HEq.rfl, rfl⟩

/-- **The choices at a floor, in a given chart.** Let `T` be a trivialization at the smooth object `x` whose chart is centred at `x`, let the building over `x` be isomorphic to `v` by `f_v`, and let `v` have one floor and no nodes. Then `x` is in the set `floorSet`, and there are choices `S` in the chart `T` with the decoration `f_v d`; their orientation is `limDeco` for `f_v d`. The only condition on `T` is `hc`. -/
theorem Building.IsSmoothFloor.exists_centreSetup {v : Building H 3 (δ.δ 0).δ} (nv : v.IsSmoothFloor) (d : Deco bp v) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T.i.X.center)
    (fv : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    R.S.A.X.PObj.levelVal 1 x ∈ floorSet R ∧ ∃ S : CentreSetup R 𝔉 bp hys, S.T = T ∧ S.deco = (ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls) ∧
      S.or hd hF hsec = limDeco hd hX hF hft hsec hn hb x T (d.map fv) hys := by
  have h : R.S.A.X.PObj.levelVal 1 x ∈ floorSet R := (mem_floorSet_iff T T.mem).2 (fv.isSmoothFloor nv)
  obtain ⟨g⟩ := ChartTriv.nonempty_iso_centre hc
  obtain ⟨e, he⟩ := ((ChartData.transport bp (T.pt (R.S.A.X.PObj.levelVal 1 x)).2).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls)).exists_rep
  obtain ⟨S, hT, -, hS⟩ := CentreSetup.exists_setup_eq (hx := hys) hn hb T hc (g.isSmoothFloor (fv.isSmoothFloor nv)) (fun m => g.isLevel_near (T.isLevel_of_smooth T.mem hys m)) e
  have hS' : S.deco = (ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls) := hS.trans (congrArg (ModelDeco.inTriv T T.mem).symm ((congrArg (ChartData.transport bp (T.pt (R.S.A.X.PObj.levelVal 1 x)).2) he).trans (Equiv.apply_symm_apply _ _)))
  exact ⟨h, S, hT, hS', S.or_eq_limDeco (centreContinuous_all hd hX hF hft hsec hn hb) h T fv d.num hS'⟩

/-- **The choices at a floor, in every trivialization.** Let `T` be any trivialization at the smooth object `x` and `f_v` an isomorphism of `v` with the building over `x` in `T`, and let the chart of `T'` be centred at `x`. Then there are choices `S` in the chart `T'` with the decoration `f_v d`, read in `T`, which is `f_v' d` in `T'` for `f_v' = (T → T') ∘ f_v`; their orientation is `limDeco` for `f_v d` in `T`. -/
theorem Building.IsSmoothFloor.exists_centreSetup_triv {v : Building H 3 (δ.δ 0).δ} (nv : v.IsSmoothFloor) (d : Deco bp v) {x : R.S.A.X.PObj.Level 1} (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T'.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T'.i.X.center)
    (fv : Building.Iso v (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    R.S.A.X.PObj.levelVal 1 x ∈ floorSet R ∧ ∃ S : CentreSetup R 𝔉 bp hys, S.T = T' ∧ S.deco = (ModelDeco.inTriv T' T'.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (fv.trans (trivIso T T')) d.num.cls) ∧
      S.deco = (ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls) ∧ S.or hd hF hsec = limDeco hd hX hF hft hsec hn hb x T (d.map fv) hys := by
  obtain ⟨h, S, h1, h2, -⟩ := nv.exists_centreSetup (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) d T' hc (fv.trans (trivIso T T')) hys
  have key : (ModelDeco.inTriv T' T'.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (fv.trans (trivIso T T')) d.num.cls) = (ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls) := by
    have h3 := ModelDeco.inTriv_act (bp := bp) (R.S.A.X.src_unit (R.S.A.X.PObj.levelVal 1 x)) (R.S.A.X.tgt_unit _) T T' T.mem T'.mem ((ModelDeco.inTriv T T.mem).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls))
    rw [ModelDeco.act_unit, Equiv.apply_symm_apply] at h3
    rw [Equiv.symm_apply_eq, h3]
    exact DecoClass.mapIso_trans _ _ _ _ _ _
  exact ⟨h, S, h1, h2, h2.trans key, S.or_eq_limDeco (centreContinuous_all hd hX hF hft hsec hn hb) h T fv d.num (h2.trans key)⟩

end SFT
