import SFT.Orientation.NeckReadGerm
import SFT.Orientation.NeckInputAt
import SFT.Orientation.NeckNearGerm
import SFT.Orientation.NeckPoints
import SFT.Orientation.GermCoord
import SFT.Orientation.GermConstsInputs
import SFT.Orientation.FaceChoices
import SFT.Orientation.KernelTerm
import SFT.Orientation.KernelFill

/-!
# The sign of the necks at a floor germ

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

* **`GermConsts.eventually_neckInput`**: `CentreSetup.NeckInput` for all small parameters of the necks, at every point over the glued maps, for the common choices at a floor germ. The data at the building are those of `GermConsts.eventually_centreData`, the reading of the orientation is `GermConsts.exists_read_glued`, and the comparison at the point is `CentreSetup.NearFaceCon.neckInput_at`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

section Final

open SmallDiskStructure BuildingFamily Perturbation Weyl

variable {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜}
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}
  [DecidableEq (Pr T.i.X.B)] {hX : a.S.A.X.PObj.IsTame} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab ((KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0) A₀ B₀} {h𝒮 : 𝒮.Good 𝔣.L}
  {yv : GlPar T.i.X → (KSrc T.i.X 𝔣.𝒜 𝔠.map) 2} {N : Set a.S.A.Obj}

set_option maxHeartbeats 12800000 in
-- the statement contains the spaces of sections and forms at the building, at the glued surface and at the chart centred at it
/-- **The sign of the necks at a floor germ.** All data are the choices at the building: `𝔨` the constants of the necks on the floors, `σ` the stabilization of the centre, `𝔤` the family of glued maps and `yv` the coordinates of their points. The orders `l i` are the words of the two floors in the letters `φ` of the joined building. For all small parameters, at every point `𝔭` over the glued map, `NeckInput` holds with an exponent `m` of the sign of the joined building, for the path along the necks. -/
theorem GermConsts.eventually_neckInput (𝔨 : GermConsts 𝔩 𝔫 hl hl') (σ : GermStab 𝔫) (𝔤 : GermGlued 𝔫) (hR : 𝔫.Reads 𝔤.w 𝔤.𝒟) (hy : 𝔣.IsCenCoord yv)
    {φ : CylLetter (v.dom.S ⊕ u.dom.S) → T.i.X.Srf.S} (hφ : IsLetters 𝔠.Φ d d' φ) (he : (freeWord M d d').map φ = 𝔠.e₀.ends)
    (hlu : (l true).map (fun y => T.i.X.floorPart.val true y.1) = (uppWord M d d').map φ) (hll : (l false).map (fun y => T.i.X.floorPart.val false y.1) = (lowWord M d d').map φ) :
    ∀ᶠ k in comap 𝔤.w (𝓝 0), ∀ (𝔭 : GermPoint 𝔣 hX hft hsec 𝒮 h𝒮 𝔤.w 𝔤.𝒢 yv N k) (hA : (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))).IsFredholm) (P : PathNear 𝔭.fd.totA 𝔭.fd.totG 𝔣.L (SFT.Orientation.prodOp (𝔭.fd.resOp hA) 𝔭.fd.isoOp)),
      (∀ s, (P.path s).1 = 𝔣.necks.path 𝔣.L.1 (𝔭.z (pt1 𝔭.t)) (dShift 𝔣.f 𝔣.Fch.r 𝔣.Fch.𝓜 (𝔭.z (pt1 𝔭.t))) s) →
      ∀ (hW : (endSystem δ 𝔭.S.T.i.X.hB).pts ⊆ 𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) {k₁ : ℕ} (𝒱 : DomainVar 𝔭.S.T.i.X.Srf.j (𝔭.S.T.i.X.B.special ∪ range (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (EuclideanSpace ℝ (Fin k₁)))
        {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] (c : ConstraintCut ((𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0).conV 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k₁))) X₁)
        (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt (𝔭.γ (pt1 𝔭.t))).1) 𝔭.S.𝒜 𝔭.S.h 𝔭.S.D₀ (le_refl 2) 0 (𝔭.S.glCon 𝔭.C 𝔭.cyl T.i.X.keptF_subset T.i.X.lev_keptF 0) (𝔭.S.glFree 𝔭.C T.i.X.cylF T.i.X.cylF_subset)) X₂),
        ∃ m, IsFaceExp M d d' (bld T.i.X.hB) φ 𝔉.orbPar m ∧ 𝔭.S.NeckInput (C := 𝔭.C) (hc := 𝔭.cyl) (j := 0) (hW := hW) (p := fun _ => False) 𝒱 c c' (CentreSetup.faceTan 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.hyN 𝔭.fd 𝔭.fd_p) (𝔨.s true) (𝔨.s false) (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) (twoFloorsF 𝔣.𝒜 𝔠.map)
          (β := (ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.fibre.trans ((ChartTriv.faceData 𝔣.Fch 𝔣.hV 𝔭.hyT 𝔭.smooth 𝔭.hyN).param.codEq 𝔭.fd 𝔭.fd_q)) P 𝔭.fd.isIso_isoOp (cstsOr 𝔫.loops_eq 𝔫.zero_notMem) (FloorConsts.partOr 𝔨 true) (FloorConsts.partOr 𝔨 false) m := by
  classical
  let _ : ∀ t, Fintype (𝔤.𝒢.W' t).Γ := fun t => (𝔤.𝒢.W' t).finite.fintype
  -- the two floors
  have ht : 0 < T.i.X.B.top := by have := 𝔠.top; omega
  let l₀ : Fin T.i.X.B.top := ⟨0, ht⟩
  obtain ⟨hu', hl₀⟩ := T.i.X.isUpper_succ_castSucc 𝔠.top l₀
  have hgc : ∀ η : (NodedSurface.sigma T.i.X.Y).S → ℝ × (Fin T.i.X.N → ℝ), (∑ i, σ.gc i (η (σ.z₀ i))).2 = T.i.X.centCond 𝔣.𝒜 l₀.succ l₀.castSucc T.i.X.upperPt η := by
    have e1 : σ.ju = l₀.succ := congrArg Subtype.val (Subsingleton.elim (⟨_, σ.upper⟩ : {j // T.i.X.isUpper j = true}) ⟨_, hu'⟩)
    have e2 : σ.jv = l₀.castSucc := congrArg Subtype.val (Subsingleton.elim (⟨_, σ.lower⟩ : {j // T.i.X.isUpper j = false}) ⟨_, hl₀⟩)
    rw [← e1, ← e2]; exact σ.cond
  refine (𝔣.exists_floorOp_zero (cxData T.i.D.toFormData 𝔣.𝒜)).elim fun T₀ hT₀ => ?_
  refine (𝔨.exists_read_glued σ 𝔤 hR hφ he hlu hll).elim fun hS K => ?_
  refine (𝔨.exists_centreSplit σ.π_eq hu' hl₀ hgc).elim fun n₀ H => H.elim fun 𝔰 hB' => ?_
  have K2 := 𝔨.eventually_centreData (gc := σ.gc) T.i.D.toFormData hT₀ 𝔰 hB' hS σ.notMem_pts (hy.tendsto_comp 𝔤.pos) (hy.eventually_smooth 𝔤.pos) (hy.eventually_rayPts 𝔤.pos)
  have K3 := (hR σ.𝒮 σ.good σ.caps σ.pts σ.π_eq).2 𝔣.Fch 𝔣.small 𝔣.low (v := fun k => (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (𝔤.w k))) ((hy.eventually_par 𝔤.pos).mono fun _ h => h.1) ((hy.eventually_par 𝔤.pos).mono fun _ h => h.2)
  have K4 := 𝔣.Fch.eventually_cenFacts 𝔤.pos_param 𝔣.small 𝔣.low (v := fun k => (KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (𝔤.w k))) ((hy.eventually_par 𝔤.pos).mono fun _ h => h.1) ((hy.eventually_par 𝔤.pos).mono fun _ h => h.2)
  have K5 : ∀ᶠ k in comap 𝔤.w (𝓝 0), projK (𝔣.C.inv (T.i.X.retr.toFun (cenP T.i.X (𝔤.w k)))) = kcen T.i.X 𝔣.𝒜 𝔠.map + (KSrc T.i.X 𝔣.𝒜 𝔠.map).toBase 1 ((KSrc T.i.X 𝔣.𝒜 𝔠.map).incl 1 (yv (𝔤.w k))) :=
    ((GermFace.IsCenCoord.tendsto_par 𝔤.pos).eventually hy.near).mono fun _ h => h.2.2.1
  have K6 := GluedMaps.eventually_long (e := 𝔫.e) 𝔤.pos_param σ.r₀
  refine ((K.and K2).and ((K3.and K4).and (K5.and K6))).mono fun k H₀ => ?_
  obtain ⟨⟨K, K2⟩, ⟨K3, K4⟩, K5, K6⟩ := H₀
  intro 𝔭 hA P hP hW k₁ 𝒱 X₁ X₂ _ _ _ _ _ _ c c'
  kernel_rw K2 := K2 with 𝔭.coord
  kernel_rw K3 := K3 with 𝔭.coord
  kernel_rw K5 := K5 with 𝔭.coord
  kernel_rw K5 := K5 with 𝔭.point.symm
  kernel_rw K4 := K4 with 𝔭.coord
  have K4 := K4 𝔭.point
  let _ : Fintype (𝔤.𝒢.mapOn k).2.1.Γ := (𝔤.𝒢.W' k).finite.fintype
  let _ : DecidableEq (𝔤.𝒢.mapOn k).2.1.Γ := fun a b => Classical.propDecidable (a = b)
  have hτ := (𝔭.S.angle_glued 𝔭.isId 𝔭.deco 𝔭.mapOn 𝔭.point 𝔭.isoTo 𝔭.g_pr (fun x _ => 𝔠.marked x) (𝔤.al_symm k) (N := 𝔤.N k))
  refine hτ.2.elim fun l' hl'' => ?_
  have hread := K (𝔭.isoTo.uses 𝔣.𝒜 (𝔤.𝒢.smooth k) 𝔭.S.h 𝔭.S.uses) hτ.1 hl''.1 hl''.2.1 hl''.2.2.2
  have K2 := K2 _ rfl
  ex_intro K2 with g₁ H
  have H' := H.2
  ex_intro H' with Pt kP H''
  obtain ⟨-, -, -, K4d⟩ := id K4
  kernel_fill CentreSetup.NearFaceCon.neckInput_at with (S := 𝔭.S) (T := T) (𝒜 := 𝔣.𝒜) (h := 𝔠.map) (Fch := 𝔣.Fch) (hV := 𝔣.hV) (hyT := 𝔭.hyT) (hyN := 𝔭.hyN) (hv := K5) (C := 𝔭.C) (hI := 𝔭.isId) (hf := 𝔣.smooth_add) (hfs := 𝔣.eq_sec) (D₁ := T.i.D.toFormData) (d := 𝔭.fd) (hp := 𝔭.fd_p) (hq := 𝔭.fd_q)
    (𝒢 := 𝔤.𝒢) (e := 𝔫.e) (F₀ := 𝔫.F) (hB := 𝔠.level) (hM := 𝔤.hM) (lam := 𝔫.lam) (b₀ := 𝔫.b₀) (c₀ := 𝔫.c₀) (ho := 𝔤.ends) (al := 𝔤.al) (N₀ := 𝔤.N) (β' := 𝔤.β) (hβ := 𝔤.isCst) (T₁ := 𝔤.T₁) (T₂ := 𝔤.T₂) (h₁ := 𝔤.glueS) (h₂ := 𝔤.glueF) (nr := 𝔤.near)
    (l := l₀) (𝒮 := σ.𝒮) (r₀ := σ.r₀) (z₀ := σ.z₀) (gc := σ.gc) (gc' := σ.gc) (t := k) (hz₀ := σ.pts) (hgc := hgc) (hr := K3) (hal := And.intro (𝔤.al_target k) (𝔤.al_symm k)) (hR := K6) (hS := 𝔭.mapOn) (hx := K4.1) (hr0 := K4.2.1) (hu := K4.2.2.1) (hcen := @K4d) (hiso := 𝔭.isoTo) (hl := 𝔭.g_pr) (hF := 𝔭.near l₀.castSucc)
    (R₂ := FloorConsts.rowPart 𝔨 true) (R₁ := FloorConsts.rowPart 𝔨 false) (s₂ := 𝔨.s true) (s₁ := 𝔨.s false) (s := 𝔩.coords) (sF := twoFloorsF 𝔣.𝒜 𝔠.map) (T₀ := T₀) (Pm := fun m => IsFaceExp M d d' (bld T.i.X.hB) φ 𝔉.orbPar m) (h₀ := 𝔭.fd.isIso_isoOp) (𝔰 := 𝔰) (M := P) (P := Pt) (𝒮' := centreStab 𝔨.α σ.𝒮) (h𝒮 := hS) (hB' := hB') (g₁ := g₁) (k := kP) (hP := H''.1) (hP1 := H''.2.1) (hϖ := H.1) (hsm := 𝔤.𝒢.smooth k) (l' := l') (hn := hl''.1) (hn' := hl''.2.1) (hlist := hl''.2.2.1) (hread := hread)
  case hp0 => exact fun _ h => h
  case hE => exact fun u hu => 𝔨.isEq_common hu
  case hs0 => exact fun u => 𝔩.coords_symm_fst u l₀
  case hs1 => exact 𝔩.coords_symm_one l₀
  case hT => exact fun u hu => 𝔨.matchOp_common T.i.D.toFormData hT₀ hu
  case hPM => exact fun s => H''.2.2 P.path hP s
  case hcF => exact fun x => valE_symm_centreStab 𝔨.α σ.𝒮 x
  case hcom => exact fun u hu => 𝔨.centreStab_common σ.π_eq σ.notMem_pts hu
  case hϖ0 => kernel_rfl
  case h𝒮₀ => kernel_rfl

end Final

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "eventually_neckInput"
