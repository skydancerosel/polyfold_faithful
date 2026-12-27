import SFT.Orientation.PointRead
import SFT.Orientation.LimitDeco
import SFT.Building.FacesArea

/-!
# The orientations of `∂̄_J̃` at buildings with one floor and no nodes are continuous

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4 and Lecture 11.1.

* `exists_triv_area_at`, `CentreSetup.exists_setup_area`: a chart centred at a given object, with constant areas of the parts near the centre, and the choices in it.
* `CentreSetup.HasPointOr`: near the centre there is an orientation `θ` along the linearizations of the filled section, and the gluing maps `Λ_p`, `Γ_p` carry it to the orientations of the operators of the floors at the points `p`.
* **`centreContinuous`**: if this holds for the choices at all smooth objects, then `z ↦ centreOrx(z, T_z d)` is continuous near each smooth object whose building has one floor and no nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-! ## 1. Charts with constant areas -/

variable (a) in
/-- **A chart centred at a given object** which trivializes the bundle, with constant areas of the parts near the centre. -/
theorem exists_triv_area_at (y : a.S.A.Obj) : ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ T.i.X.AreaNear := by
  obtain ⟨α, hy⟩ := exists_building (a := a) y
  obtain ⟨X₀, -, ⟨e⟩, -, hA⟩ := Building.exists_chartData_area δ α Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (h𝒞.and holdsForSmall_crData) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨h3, ⟨D⟩⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ 𝒞 := ⟨X₀.withU U a1 a2 a3 a4, hX, h3, D⟩
  have hAi : i.X.AreaNear := hA.withU a1 a2 a3 a4
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h4 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h5, ⟨e'⟩⟩ := hy
    exact h5.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h4
  refine ⟨T, ?_, hT ▸ hAi⟩
  have h5 := T.zcls_eq T.mem
  revert h5
  generalize T.ψ y = p
  revert p
  rw [hT]
  intro p h5
  obtain ⟨g, hg⟩ := clsAt_eq (h4.symm.trans h5)
  rw [← hg]; exact smul_centerPt _ g

namespace CentreSetup

/-- **The choices in a chart with constant areas near the centre.** -/
theorem exists_setup_area {x : a.S.A.Obj} (hx : x ∈ a.S.A.X.PObj.smoothSet) (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (d : ModelDeco a bp x) :
    ∃ S : CentreSetup a 𝔉 bp hx, S.deco = d ∧ S.T.i.X.AreaNear := by
  obtain ⟨T, hT, hA⟩ := exists_triv_area_at a x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) hT
  have key : ∀ (p : T.i.X.Sp 0) (hp : p ∈ T.i.X.O), p = T.i.X.center → Nonempty (Building.Iso (glued p hp) (bld T.i.X.hB)) := by
    rintro p hp rfl
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    exact ⟨Φ.symm⟩
  obtain ⟨g⟩ := key _ (T.pt x).2 hc
  have hP : (bld T.i.X.hB).IsSmoothFloor := g.isSmoothFloor ((ChartTriv.morIso (T := modelTriv a x) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) (modelTriv a x).mem T.mem).isSmoothFloor hp)
  have hl : ∀ m, (bld T.i.X.hB).IsLevel δ m := fun m => g.isLevel_near (T.isLevel_of_smooth T.mem hx m)
  obtain ⟨e, he⟩ := ((transport bp (T.pt x).2).symm (ModelDeco.inTriv T T.mem d)).exists_rep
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
  refine ⟨⟨T, hc, hP.1, 𝒜, h, hl, C, hL, Fc, f, W, s₂, hf, M, m1, m2, m3, m4, m5, D₀, hD, X₁, c, e, 𝒪, hU, hm, l, l1, l2, l3⟩, ?_, hA⟩
  change (ModelDeco.inTriv T T.mem).symm (transport bp (T.pt x).2 e.cls) = d
  rw [he, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-! ## 2. The orientation along the linearizations -/

variable {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **Near the centre the orientations of the operators of the floors fit together**: there is an orientation `θ` along the linearizations `Df (z)` of the filled section at the smooth points `z` near the centre, and at each point `p` there are choices for which the maps `Λ_p`, `Γ_p` carry `θ` to the
orientation of the operator of the floor at `p`. -/
def HasPointOr : Prop :=
  ∃ (W₀ : Set ((KSrc S.T.i.X S.𝒜 S.h) 0)) (_ : IsOpen W₀) (_ : kcen S.T.i.X S.𝒜 S.h ∈ W₀) (hO : ∀ p ∈ W₀, S.pt p ∈ S.T.i.X.O)
    (D : S.SmPts W₀ → FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) (((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0)) (_ : Continuous D) (_ : ∀ z, (D z).1 = fderiv ℝ S.f z.base) (θ : ∀ z, Or (D z)),
    IsOrn D θ ∧ ∀ z, ∃ (d : PtChoice (hO _ z.2.1) S.𝒜 𝔉 S.d.ray S.l) (Λ : _) (Γ : _), IsDerPt d Λ ∧ IsFibrePt d Γ ∧ ∃ hn : Orientation.Near Λ Γ (D z) d.op, glue hn (θ z) = d.or S.nodup S.all

theorem pt_kcen : S.pt (kcen S.T.i.X S.𝒜 S.h) = S.T.i.X.center := by
  rw [← S.g_eq, ← S.M_cen]; exact S.M.g_cen.trans S.centred

/-- The parameter of `x` is the centre. -/
theorem proj_centre : projK (S.C.inv S.T.i.X.center) = kcen S.T.i.X S.𝒜 S.h := by
  have h1 := S.M.inv_g _ S.M.cen_mem
  rw [S.M_cen, S.M_inv, S.g_eq, S.pt_kcen] at h1
  exact h1

/-- Near the centre the parts of the buildings have the areas of the parts at the centre. -/
theorem exists_isOpen_area (hA : S.T.i.X.AreaNear) : ∃ V : Set (S.Src 0), IsOpen V ∧ kcen S.T.i.X S.𝒜 S.h ∈ V ∧ V ⊆ S.M.W ∧ ∀ p ∈ V, ∀ hp : S.pt p ∈ S.T.i.X.O, SameAreas (S.T.i.X.𝓕.agrees_parO (S.pt p)) H S.T.i.X.B.u (S.T.i.X.glued (S.pt p) hp).data.u := by
  obtain ⟨V, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 hA
  have hc : ContinuousOn (fun p => S.pt p) S.M.W := (S.M.smooth_g.isSc1.isSc0.continuousOn_base).congr fun p _ => (S.g_eq p).symm
  refine ⟨S.M.W ∩ (fun p => S.pt p) ⁻¹' V, hc.isOpen_inter_preimage S.isOpen_MW h2, ⟨by rw [← S.M_cen]; exact S.M.cen_mem, ?_⟩, inter_subset_left, fun p hp => h1 _ hp.2⟩
  change S.pt _ ∈ V
  rw [S.pt_kcen]; exact h3

/-- All buildings of the chart have one floor and no nodes. -/
theorem mem_floorSet {z : a.S.A.Obj} (hz : z ∈ S.T.V) : z ∈ floorSet a := (mem_floorSet_iff_unbroken S.T hz).2 ⟨fun m => isEmptyElim m, fun e => isEmptyElim e⟩

end CentreSetup

/-! ## 3. The continuity -/

variable (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

variable (a) in
/-- The space of the objects admits sc-smooth bump functions. -/
theorem admitsBumpFunctions_obj : a.S.A.X.PObj.AdmitsBumpFunctions :=
  (((crBundle 𝒬 h𝒞 H₃).polyfold.definition_16_1_5_one).1 (admitsBumpFunctions_crBundle _ _ _) _ (congrArg StrongPolyfoldBundle.polyfold a.hS))

open Classical in
/-- **The orientations `centreOrx (z, T_z d)` are continuous in `z`**, near each smooth object whose building has one floor and no nodes. -/
theorem centreContinuous (hB : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet) (S : CentreSetup a 𝔉 bp hy), S.T.i.X.AreaNear → S.HasPointOr) : CentreContinuous hd hX hF hft hsec hn hb := by
  intro y hG hy d
  obtain ⟨S, hS, hA⟩ := CentreSetup.exists_setup_area hy hn hb hG d
  obtain ⟨𝓣, ⟨s1, s2, s3, s4, s5, s6⟩, S₀, o1, o2, o3, o4, o5, o6, o7⟩ := S.T.exists_fullChart S.T.mem S.centred S.C S.Fc S.filled S.level S.top_eq hd hF.2.isScSmooth
  obtain ⟨W₀, w1, w2, hO, D, hD, hDe, θ, hθ, hP⟩ := hB y hy S hA
  obtain ⟨V, v1, v2, v3, v4⟩ := S.exists_isOpen_area hA
  let S₁ : Set (S.Src 0) := S₀ ∩ (W₀ ∩ V)
  have hS₁ : IsOpen S₁ := o1.inter (w1.inter v1)
  let ι : SmoothPts (KSrc S.T.i.X S.𝒜 S.h) S₁ → S.SmPts W₀ := fun z => ⟨z.1, z.2.1.2.1, z.2.2⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hθ₁ : IsOrn (fun z => D (ι z)) (fun z => θ (ι z)) := hθ.comp hι
  let N : Set a.S.A.Obj := 𝓣.V ∩ 𝓣.par ⁻¹' S₁
  have hN : N ⊆ S.T.V := fun z hz => s3 hz.1
  let o' : ∀ z (hz : z ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 z hz := fun z hz =>
    if h : z ∈ N then centreOrx hd hF hsec hz hn hb (S.mem_floorSet (hN h)) (ModelDeco.loc S.T S.T.mem d (hN h)) else (orxLocEquiv hft hsec z hz).symm (exists_two_orxLoc hft hz).choose
  have hpar : 𝓣.par y = kcen S.T.i.X S.𝒜 S.h := by rw [s4 y s2, S.centred, S.proj_centre]
  refine ⟨y, S.T, S.T.mem, N, hN, o', ⟨s2, ?_⟩, fun z hz _ hs => dif_pos hz, ?_⟩
  · change 𝓣.par y ∈ S₁
    rw [hpar]; exact ⟨o2, w2, v2⟩
  have p1 := paracompactSpace_rn_prod a.S.A.X.PObj
  have p2 := paracompactSpace_rn_pullback a.S.A.B
  have p3 := paracompactSpace_rn_rn_prod a.S.A.X.PObj
  have p4 := paracompactSpace_rn_rn_pullback a.S.A.B
  refine 𝓣.isContOn_of_isReadBy hX (admitsBumpFunctions_obj a) hft hsec hS₁ (fun u hu => o3 hu.1) (fun z => D (ι z)) (hD.comp hι) (fun z => (hDe (ι z)).trans (o7 z.1 z.2.1.1).symm) (fun z => θ (ι z)) hθ₁ fun z hz hs ζ hζ => ?_
  have hzV : z ∈ 𝓣.V := 𝓣.chart_source ▸ hz
  have hzN : z ∈ N := ⟨hzV, by change 𝓣.par z ∈ S₁; rw [← hζ]; exact ζ.2.1⟩
  obtain ⟨S', e1, e2⟩ := isCentreOr_centreOrx hd hF hsec hs hn hb (S.mem_floorSet (hN hzN)) (ModelDeco.loc S.T S.T.mem d (hN hzN))
  have e3 : o' z hs = S'.or hd hF hsec := (dif_pos hzN).trans e2.symm
  obtain ⟨d', Λ, Γ, h1, h2, h3, h4⟩ := hP (ι ζ)
  rw [e3]
  exact CentreSetup.isReadBy_or 𝓣 hz hd hF hsec (hN hzN) s5 s6 (z := ζ.1) rfl hζ (v3 ζ.2.1.2.2) (v4 _ ζ.2.1.2.2 _) (by rw [e1, hS]) d' h1 h2 h3 h4

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_triv_area_at", "exists_setup_area", "pt_kcen", "proj_centre", "exists_isOpen_area", "mem_floorSet", "admitsBumpFunctions_obj", "centreContinuous"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
