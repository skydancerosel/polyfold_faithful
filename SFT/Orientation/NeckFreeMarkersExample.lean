import SFT.Orientation.NeckFreeMarkers
import SFT.Orientation.NeckChartStackExample
import SFT.Orientation.TransportExists
import SFT.Invariance.JoinFloors
import SFT.Invariance.BlockJoin
import SFT.Hamiltonian.Hamiltonian

/-!
# The markers of a glued building: existence of the data, and an example

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9.

* **`exists_angle_glued`**: in every chart centred at a smooth building without nodes, whose parametrizations of the orbits begin at the base points, and for every decoration of the building there are a glued map, an object with one floor over it, a choice in a chart centred at this object and coordinates of the building, to which `CentreSetup.angle_glued` applies.
* `stdCyl_sepFloors`, `noCylPart_sepFloors`: the trivial cylinder of `sepFloors` is standard, and no connected part consists of trivial cylinders.
* **`exists_orbitData_join_ellipsoid`**: over an ellipsoid with an irrational parameter, a building with two floors, the isomorphism with the building joined from its floors, a decoration which belongs to fitting decorations of the floors, and coordinates which are adapted to it at all punctures.
* **`exists_centred_ellipsoid`**: an example for the hypotheses of `exists_angle_glued`, with an interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

noncomputable section

namespace SFT

open SFT.Orientation Building
open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The data exist in every chart -/

section Chart

open Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ : a.S.A.Obj} {T : ChartTriv a x₀}

/-- **An object over a point `P(r, a, v₀)` of the chart**, for positive `(r, a)`: it is smooth and has one floor and no nodes. -/
theorem exists_obj_cen {w : GlPar T.i.X} (hw : w.Pos) (hp : T.i.X.retr.toFun (cenP T.i.X w) ∈ T.i.X.O) (hV : (ULift.up ⟨_, hp⟩ : T.i.X.Space) ∈ T.V') (hl : ∀ m, (glued _ hp).IsLevel δ m) :
    ∃ y ∈ a.S.A.X.PObj.smoothSet, y ∈ T.V ∧ y ∈ floorSet a ∧ (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w) := by
  have e : T.ψ (T.ψinv (ULift.up ⟨_, hp⟩)) = ULift.up ⟨_, hp⟩ := T.iso.base.right_inv _ hV
  have hyV : T.ψinv (ULift.up ⟨_, hp⟩) ∈ T.V := T.iso.base.symm.mapsTo hV
  have e1 : (T.pt (T.ψinv (ULift.up ⟨_, hp⟩))).1 = T.i.X.retr.toFun (cenP T.i.X w) := congrArg (fun q => q.down.1) e
  refine ⟨_, mem_iInter.2 fun m => T.iso.base.symm.isScSmoothOn.mapsTo_levelSet m ⟨hV, (mem_levelSet_iff_isLevel 𝒬 h𝒞 T.i _ m).2 (hl m)⟩, hyV, (mem_floorSet_iff T hyV).2 ((isSmoothFloor_glued_iff (T.pt _).2).2 ?_), e1⟩
  rw [e1, retr_cen]
  exact ⟨fun m => (hw.1 m).ne', fun c h => (hw.2 c).1.ne' (by rw [show w.2 c = 0 from h]; rfl)⟩

set_option maxHeartbeats 3200000 in
-- the statement contains the operators of the glued surface and of a chart centred at it
/-- **The data of `CentreSetup.angle_glued` exist**, in every chart `T` centred at a smooth object whose building has no nodes inside the floors and whose parametrizations of the orbits begin at the base points of `𝔉`, for every decoration `e₀` of the building and every choice `j` of the integers at the pairs. -/
theorem exists_angle_glued (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hc : (T.pt x₀).1 = T.i.X.center) (hxs : x₀ ∈ a.S.A.X.PObj.smoothSet) [IsEmpty (FloorNode T.i.X.B)] (hX : IsBasedAt T.i.X 𝔉) (e₀ : NumDeco bp (bld T.i.X.hB)) (j : IfacePair T.i.X.B → ℤ)
    {M : ℕ} (ι : Fin M ≃ Pr T.i.X.B) :
    ∃ (𝒜' : Ambient J (emC T.i.X.L)) (h₀ : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u) (μ : Marking T.i.X) (𝒪 : OrbitData (endSystem δ T.i.X.hB).free J T.i.X.B.a T.i.X.B.u) (F : ∀ j, PairFrameAt 𝒜' h₀ j) (κ : Type) (𝒢 : GluedMaps (agrees_cen T.i.X) κ) (t : κ)
      (al : SurfLoc (mapBundle 𝒜' h₀.free) (mapBundle 𝒜' (𝒢.smooth t)) (mapTerm 𝒜' T.i.X.B.a T.i.X.B.u) (mapTerm 𝒜' (𝒢.a' t) (𝒢.u' t))) (N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF ι F) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R ι t))
      (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V) (S : CentreSetup a 𝔉 bp hy) (e : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf) (r : ℝ) (hS : (𝒢.mapOn t).IsoTo S.T.i.X e r),
      μ.j = j ∧ μ.IsOf 𝔉 ∧ 𝒪.Uses 𝔉 0 ∧ IsPairData μ 𝒪 ∧ IsMarked μ F ∧ y ∈ floorSet a ∧ S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls) ∧
      (∀ i, Angle (al.τ.trans (𝒪.φ (N.allEnds.f i))) ((hS.pull 𝒜' (𝒢.smooth t) S.h S.𝒪).φ i) 0) ∧
        ∃ l : List (𝒢.W' t).Γ, l.Nodup ∧ (∀ i, i ∈ l) ∧ S.l.map Subtype.val = l.map (fun i => e.φ i.1) ∧ l.map (fun i => (N.allEnds.f i).1) = e₀.toDeco.ends := by
  have hB := ChartTriv.isBuilding_centre hc hxs
  have h₀ : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u := isSmoothCylMap (α := SFT.bld T.i.X.hB) hB
  obtain ⟨𝒜'⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨μ, hμ, hμ'⟩ := exists_marking_frames hX j
  obtain ⟨𝒪, hU, hpd, hm⟩ := exists_orbitData_deco hB hb hμ' e₀.toDeco
  have : Nonempty (NodedSurface.sigma T.i.X.Y).S := by
    obtain ⟨z, -, -⟩ := T.i.X.hB.nontrivial 0 (Nat.zero_le _)
    exact ⟨z⟩
  obtain ⟨F, -, hF, κ, w, 𝒢, -, -, hne, hw, -, al, N, -, hτ, -⟩ := exists_necks_chart T.i.X (𝒜 := 𝒜') (h := h₀) μ hB ι
  obtain ⟨𝒱₀, h𝒱, hV⟩ := T.exists_nhds_domain hc
  obtain ⟨t, ht⟩ := hne.nonempty_of_mem (preimage_mem_comap (eventually_retr_cen h𝒱))
  obtain ⟨hwp, -, hp, h1, hl⟩ := hw t
  obtain ⟨y, hy, hyT, hyf, e1⟩ := exists_obj_cen hwp hp (hV _ (ht fun m => (hwp.1 m).le).2.1) hl
  have key : ∀ (p : T.i.X.Sp 0) (hp' : p ∈ T.i.X.O), p = T.i.X.retr.toFun (cenP T.i.X (w t)) → 𝒢.mapOn t = chartMap hp' := by
    rintro p hp' rfl; exact h1
  have h2 := key _ (T.pt y).2 e1
  obtain ⟨S, Φ₀, hΦ, hd, e, r, hS, hl'⟩ := exists_centreSetup_glued hn hb hy hyT hyf h2 e₀
  exact ⟨𝒜', h₀, μ, 𝒪, F, κ, 𝒢, t, al t, N t, y, hy, hyT, S, e, r, hS, hμ, hμ', hU, hpd, hF, hyf, hd, S.angle_glued hΦ hd h2 e1 hS hl' hm (hτ t).2⟩

end Chart

/-! ## 2. A building joined from its floors -/

section Tower

variable {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps)

/-- The building of `sepFloors`. -/
def sepB (δ : WeightSequence J) : Building H 3 (δ.δ 0).δ := ⟨towerSurface 1, sepFloors q₀ hγ, isBuilding_sepFloors q₀ hγ le_rfl _⟩

/-- The coordinates `ζ`, `1/ζ` on the cylinder of the floor `i`. -/
theorem isCylCoord_cp {m : ℕ} (i : Fin (m + 1)) : (towerSurface m).IsCylCoord (cp i zeroS) (cp i inftyS) (liftChart (I := TowerIndex m) (i, false) zetaS) (liftChart (I := TowerIndex m) (i, false) etaS) where
  pos := (isPolar_zeta (I := TowerIndex m) (i, false) 0).1
  neg := (isPolar_eta (I := TowerIndex m) (i, false) 0).1
  target := by rw [liftChart_target, zetaS_target]
  target' := by rw [liftChart_target, etaS_target]
  source := by
    refine Eq.trans ?_ (congrArg (· \ {cp i inftyS}) (component_sp (I := TowerIndex m) (i, false) zeroS).symm)
    ext y
    rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, rfl⟩, fun e2 => mem_zetaS_source.1 hr (sp_inj.1 e2).2⟩
    · rintro ⟨⟨q, rfl⟩, h⟩
      exact ⟨q, mem_zetaS_source.2 fun e => h (by rw [e]; rfl), rfl⟩
  inv w hw := (liftChart_symm (I := TowerIndex m) (i, false) etaS w).trans ((congrArg (sp (I := TowerIndex m) (i, false)) (eta_symm hw)).trans (liftChart_symm (I := TowerIndex m) (i, false) zetaS w⁻¹).symm)

/-- The trivial cylinder of `sepFloors` is standard. -/
theorem stdCyl_sepFloors : StdCyl (sepB (J := J) q₀ hγ δ) := fun x hx => by
  obtain ⟨i, p, hp⟩ := tower_surj x
  have h0 : x = cp 0 p := by
    rcases hp with rfl | rfl
    · rw [(isTrivialCyl_sepFloors q₀ hγ i p).1 hx]
    · exact absurd ((BuildingData.isTrivialCyl_addMarks (disjoint_sepMarks q₀ hγ) _).1 hx).1 (not_isTrivialCyl_tower q₀ 1 hγ i p)
  obtain ⟨κ, h1, h2, h3, h4⟩ := (isCylCoord_cp (m := 1) 0).exists_emb
  have h5 : ∀ q : ℝ × ℝ, κ (CylEnd.pt q) = cp 0 (zetaS.symm (expPolar q)) := fun q => (h4 q).trans (polar_zeta (I := TowerIndex 1) (0, false) q)
  have hz : ∀ q : ℝ × ℝ, zetaS (zetaS.symm (expPolar q)) = expPolar q := fun q => zetaS.right_inv (by rw [zetaS_target]; exact mem_univ _)
  refine ⟨P, γ, hγ, 0, κ, ⟨h1, ?_, ?_, ?_, ?_, fun q => ?_, fun q => ?_⟩, ?_⟩
  · rw [h2]; exact Or.inr ⟨_, isIface_sepFloors q₀ hγ⟩
  · rw [h3]; exact Or.inl rfl
  · rw [h2]; exact tower_orbit P γ q₀ 1 ((tower_punct P γ q₀ 1 _).2 ⟨0, Or.inl rfl⟩)
  · rw [h3]; exact tower_orbit P γ q₀ 1 ((tower_punct P γ q₀ 1 _).2 ⟨0, Or.inr rfl⟩)
  · rw [h5, add_zero, CylEnd.cylA_pt]
    change P.1.T * (cyl (zetaS (zetaS.symm (expPolar q)))).1 = _
    rw [hz, cyl_expPolar_fst]
  · rw [h5, CylEnd.cylU_pt]
    change coverCurve γ P.1.k (cyl (zetaS (zetaS.symm (expPolar q)))).2 = _
    rw [hz, per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _)]
  · rw [h0]
    by_cases hi : p = inftyS
    · exact ⟨_, hi ▸ h3⟩
    by_cases h6 : p = zeroS
    · exact ⟨_, h6 ▸ h2⟩
    have hs : p ∈ zetaS.source := mem_zetaS_source.2 hi
    have h7 : zetaS p ≠ 0 := fun h => h6 (by rw [← zetaS.left_inv hs, h, ← zetaS_zeroS, zetaS.left_inv zeroS_mem_zetaS])
    refine ⟨CylEnd.pt (cyl (zetaS p)), ?_⟩
    rw [h5, expPolar_cyl h7, zetaS.left_inv hs]

/-- No connected part of `sepFloors` consists of trivial cylinders: the trivial cylinder is joined to the cylinder with the marked point. -/
theorem noCylPart_sepFloors : NoCylPart (sepB (J := J) q₀ hγ δ) := fun W hW hn ⟨x, hx⟩ => by
  obtain ⟨i, p, rfl | rfl⟩ := tower_surj x
  · by_cases hi : i = 0
    · subst hi
      have h1 : cp 0 zeroS ∈ W := hW.connectedComponent_subset hx ((component_sp (I := TowerIndex 1) (0, false) p).superset ⟨_, rfl⟩)
      exact ⟨_, hn _ _ (isIface_sepFloors q₀ hγ).1 h1, fun h => absurd ((isTrivialCyl_sepFloors q₀ hγ 1 _).1 h) (by decide)⟩
    · exact ⟨_, hx, fun h => hi ((isTrivialCyl_sepFloors q₀ hγ i p).1 h)⟩
  · exact ⟨_, hx, fun h => not_isTrivialCyl_tower q₀ 1 hγ i p ((BuildingData.isTrivialCyl_addMarks (disjoint_sepMarks q₀ hγ) _).1 h).1⟩

/-- **`sepFloors` is joined from its floors.** -/
theorem exists_join_sepFloors [CompactSpace Q] : ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (Mb : PMatching v u), Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu Mb) (sepB (J := J) q₀ hγ δ)) := by
  have ht : (sepB (J := J) q₀ hγ δ).data.top = 1 := rfl
  obtain ⟨Mb, h⟩ := exists_join_iso_floorBlock (α := sepB (J := J) q₀ hγ δ) (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) ht (stdCyl_sepFloors q₀ hγ) (fun c P => (noCylPart_sepFloors q₀ hγ).connInv_ne c P) (Building.Iso.refl _) (Building.Iso.refl _)
  exact ⟨_, _, _, _, Mb, h⟩

end Tower

open Ellipsoid in
set_option maxHeartbeats 1600000 in
-- the statement contains the end systems of a chart over the ellipsoid
/-- **An example for `exists_orbitData_join`**, with two floors and an interface pair. -/
theorem exists_orbitData_join_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (𝔉 : OrbitFrames (d.δ 0) (2 + 0)) (X : ChartData d) (v u : Building (ellSH hb) 3 (d.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (Mb : PMatching v u) (f : Building.Iso (join le_rfl (d.δ 0).pos (d.δ 0).lt hv hu Mb) (bld X.hB))
      (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u) (e : Deco 𝔉.basePoint (bld X.hB)), X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ Fits Mb dv du ∧ IsJoinDeco f dv du e ∧ ∃ (_ : IsEmpty (FloorNode X.B)) (μ : Marking X) (𝒪 : OrbitData (endSystem d X.hB).free (ellCJ hb) X.B.a X.B.u),
        μ.IsOf 𝔉 ∧ 𝒪.Uses 𝔉 0 ∧ IsPairData μ 𝒪 ∧ 𝒪.Marked e.ray := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨𝔉⟩ := OrbitFrames.exists_orbitFrames (d.δ 0) (2 + 0)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := sepB (γ.1 0) hγ d
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_sepFloors (γ.1 0) hγ (by omega) (d.δ m).δ
  obtain ⟨ℓ, hℓ⟩ := exists_loops_at 𝔉.isBase_basePoint
  obtain ⟨X, -, ⟨f⟩, h2, -, -, hL⟩ := Building.exists_nat_chartData_area_loops ℓ d α GWMemoir.Neck.isCutoff_stdCutoff
  have hB : ∀ m, X.B.IsBuilding (2 + m + 1) (d.δ m).δ := fun m => f.symm.isLevel_near (hl m)
  obtain ⟨z, hz⟩ := f.φ.φ.surjective (cp 0 zeroS)
  obtain ⟨z', hz'⟩ := f.φ.φ.surjective (cp 1 inftyS)
  have hz1 : X.B.IsIface z z' := (f.isIface_iff z z').1 ((congrArg₂ α.data.IsIface hz hz').mpr (isIface_sepFloors (γ.1 0) hγ))
  have hE : IsEmpty (FloorNode X.B) := ⟨fun e => by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩
    obtain ⟨y, hy⟩ := X.hB.exists_isNode (e.2.2 x hx) ⟨e.1, e.2.1, hx⟩
    exact not_isNode_sepFloors (γ.1 0) hγ _ _ (by rwa [BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor] : α.data.IsNode (f.φ.φ x) (f.φ.φ y))⟩
  have hbs : IsBasedAt X 𝔉 := fun z P hP => (congrFun (hL z P hP) 0).trans (hℓ P)
  obtain ⟨v, u, hv, hu, Mb, ⟨Φ⟩⟩ := exists_join_sepFloors (J := ellCJ hb) (δ := d) (γ.1 0) hγ
  obtain ⟨dv⟩ := nonempty_numDeco le_rfl (d.δ 0).pos (d.δ 0).lt 𝔉.isBase_basePoint v
  obtain ⟨du⟩ := nonempty_numDeco le_rfl (d.δ 0).pos (d.δ 0).lt 𝔉.isBase_basePoint u
  have hfit := RigidCount.fits_fitTo dv.toDeco du.toDeco Mb
  obtain ⟨e, he⟩ := exists_isJoinDeco (Φ.trans f.symm) hfit
  exact ⟨d, 𝔉, X, v, u, hv, hu, Mb, Φ.trans f.symm, dv.toDeco, _, e, h2, ⟨⟨(z, z'), hz1⟩⟩, hfit, he, hE, exists_orbitData_join hB hbs 𝔉.isBased_basePoint he⟩

open Ellipsoid in
set_option maxHeartbeats 1600000 in
-- the statement contains the data of the polyfold bundle over the ellipsoid
/-- **An example for the hypotheses of `exists_angle_glued`**, with two floors and an interface pair. -/
theorem exists_centred_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (𝔉 : OrbitFrames (d.δ 0) (2 + 0)) (R : CRRep d) (_ : ⟦R⟧ = dbarJ (buildingsData d) holdsForSmall_true fibreTransitions) (x : R.S.A.Obj) (T : ChartTriv R x),
      𝔉.IsBased 𝔉.basePoint ∧ (T.pt x).1 = T.i.X.center ∧ x ∈ R.S.A.X.PObj.smoothSet ∧ IsEmpty (FloorNode T.i.X.B) ∧ IsBasedAt T.i.X 𝔉 ∧ Nonempty (NumDeco 𝔉.basePoint (bld T.i.X.hB)) ∧ T.i.X.B.top = 1 ∧ Nonempty (IfacePair T.i.X.B) := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨𝔉⟩ := OrbitFrames.exists_orbitFrames (d.δ 0) (2 + 0)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := sepB (γ.1 0) hγ d
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_sepFloors (γ.1 0) hγ (by omega) (d.δ m).δ
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData d) holdsForSmall_true fibreTransitions)
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass d α)
  obtain ⟨T, hT, -, -, hL⟩ := exists_triv_loops_at (a := R) 𝔉.isBase_basePoint x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) hT
  obtain ⟨g⟩ := ChartTriv.nonempty_iso_centre hc
  obtain ⟨g'⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  let f : Building.Iso (bld T.i.X.hB) α := g.symm.trans g'
  obtain ⟨z, hz⟩ := f.φ.φ.surjective (cp 0 zeroS)
  obtain ⟨z', hz'⟩ := f.φ.φ.surjective (cp 1 inftyS)
  refine ⟨d, 𝔉, R, hR, x, T, 𝔉.isBased_basePoint, hc, mem_smoothSet_of_isLevel hl hx, ⟨fun e => ?_⟩, hL, nonempty_numDeco le_rfl (d.δ 0).pos (d.δ 0).lt 𝔉.isBase_basePoint _, f.top.symm, ⟨⟨(z, z'), (f.isIface_iff z z').1 ((congrArg₂ α.data.IsIface hz hz').mpr (isIface_sepFloors (γ.1 0) hγ))⟩⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩
  obtain ⟨y, hy⟩ := T.i.X.hB.exists_isNode (e.2.2 x hx) ⟨e.1, e.2.1, hx⟩
  exact not_isNode_sepFloors (γ.1 0) hγ _ _ (by rwa [BuildingData.IsNode, f.φ.mem_nodes_iff, f.floor, f.floor] : α.data.IsNode (f.φ.φ x) (f.φ.φ y))

end SFT
