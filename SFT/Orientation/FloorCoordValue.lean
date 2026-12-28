import SFT.Orientation.FloorCoordVar
import SFT.Orientation.FloorCoordGerm
import SFT.Orientation.GermPath
import SFT.Orientation.ChangeDeriv
import SFT.Orientation.CentreZ
import SFT.Hamiltonian.ConstVarValue

/-!
# The values of the operators of the two floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Let `X` be a chart centred at a building with two floors, `e` a vector of variables at the centre with the field `ξ` and the variation `A` of the domain, and `D ξ` the linearized Cauchy–Riemann operator at the maps of the building.

* `ChartData.aP_linV_defR`: at a point where the form of `∂̄_J̃` vanishes the derivative of the section, in the coordinates of the embedding, has the value `D ξ + ½ J̃ ∘ T(a,u) ∘ A`.
* **`ChartData.twoFloorsF_eq_op`**: a form with the values `D ξ + ½ J̃ ∘ T(a,u) ∘ A` at all points is, on the two floors, the pair of the values of the operators of the floors at the coordinates of `e`.
* `ChartTriv.evM_fibX`: the values of the coordinates of the fibre at the centre.
* `FaceSetup.fld_part`, **`FaceSetup.cr_part`**: a direction which does not change a part of the building has over this part a constant field in the direction `∂_a` and no variation of the domain, and there `D ξ + ½ J̃ ∘ T(a,u) ∘ A = 0`. The map need not be holomorphic on the part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization
open Perturbation.Change (linV)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Centre

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

namespace ChartData

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-- The field of a direction which corresponds to a vector of variables is tangent. -/
theorem aP_fldA_tanB (C : SecCoord X 𝒜 h) (e : (KSrc X 𝒜 h) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) :
    𝒜.aP (emC X.L (X.B.u y)) (fldA X.𝓕.𝔅 X.L X.v₀ (C.tanB e).1.2.2 y) = fldA X.𝓕.𝔅 X.L X.v₀ (C.tanB e).1.2.2 y := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  rw [fldA_tanB C hy e, dTot_apply]
  obtain ⟨v, hv⟩ := totD_tan C hyp (kcen X 𝒜 h) e
  have h1 : totD C (kcen X 𝒜 h) e y = Fredholm.Ambient.tv (emC X.L) (X.B.u y) (totD C (kcen X 𝒜 h) e y).1 v := Prod.ext rfl hv
  rw [h1]; exact 𝒜.aP_tv _ _

/-- **The value of the linearized section at a holomorphic point** is the one of the operator on the field and the variation of the domain. -/
theorem aP_linV_defR (hs : SmoothJ X.strJ 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (h0 : (bld X.hB).crSection δ y = 0)
    {ξ : X.Srf.S → ℝ × (Fin X.N → ℝ)} (hP : 𝒜.aP (emC X.L (X.B.u y)) (ξ y) = ξ y) (η : X.𝓕.DefPar) (v : E2) :
    𝒜.aP (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 ξ y v + X.defR 𝒜 y v η)) =
      (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) ξ y v + varForm 𝒜 X.B.a X.B.u (X.𝓕.domainVar.A η).val y v := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have e1 := d_glW_center (X := X) hyp
  have e2 : (glW X X.center y).2 = emC X.L (X.B.u y) := congrArg Prod.snd (glW_center_eq hyp)
  have hol := fun v => ambMap_holo 𝒜 h hy h0 v
  have h1 := linA_eq_cr 𝒜 h hy hP v (hol v)
  have h2 : varForm 𝒜 X.B.a X.B.u (X.𝓕.domainVar.A η).val y = varPre 𝒜 X.B.a X.B.u (X.𝓕.domainVar.A η).val y := by
    refine varForm_of_hol 𝒜 X.B.a X.B.u ((X.𝓕.domainVar.A η).anti y) fun v => ?_
    have h3 := hol (X.Srf.j.J y v)
    have h4 : X.Srf.j.J y (X.Srf.j.J y v) = -v := GWMemoir.General.J_J X.Srf.j y v
    rw [show (NodedSurface.sigma X.Y).j.J y ((X.Srf.j.J y v)) = -v from h4, map_neg, map_neg] at h3
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h3)
  rw [h2, smul_add, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [linV, e1, e2]; exact h1
  · have h5 : (X.𝓕.domainVar.A η).val y = (fderiv ℝ (fun η : X.VS => (X.strJ η).J y) 0 : X.VS →L[ℝ] E2 →L[ℝ] E2) η := domainVar_val_strJ hs η y
    rw [map_smul, defR, varPre, h5, e1, e2]
    exact congrArg ((1 / 2 : ℝ) • ·) (𝒜.aP_aK _)

variable [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (pt : ∀ i, (X.floorPart.surf i).S)
  {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart)
  {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode X.B)] (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1)

set_option maxHeartbeats 1600000 in
/-- **A form with the values of the operator on the field and the variation of `e`** is, on the two floors, the pair of the values of the operators of the floors at the coordinates of `e`. -/
theorem twoFloorsF_eq_op (C : SecCoord X 𝒜 h) {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (hN : ∀ q, N (N q) = 0) (hNp : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0)
    (hNd : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2) (e : (KSrc X 𝒜 h) 0)
    (η : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0)
    (hη : ∀ y ∉ (endSystem δ X.hB).pts, ∀ v, evM 𝒜 h y η v = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fldA X.𝓕.𝔅 X.L X.v₀ (C.tanB e).1.2.2) y v + varForm 𝒜 X.B.a X.B.u (𝒲.A e.2).val y v) :
    (twoFloorsF 𝒜 h η).2.1 = (partSplit ho pt hs true b₂).op.1 (floorS ho pt hs c₀ b₂ b₁ hD ht hN e).2.1 ∧ (twoFloorsF 𝒜 h η).2.2 = (partSplit ho pt hs false b₁).op.1 (floorS ho pt hs c₀ b₂ b₁ hD ht hN e).2.2 := by
  have h1 : η = plusOp (varCol 𝒜 h ho D₀ (le_refl 2) 0 𝒲 pts_subset_markedB) (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0) (X.lamOp 𝒜 h (e + N e)) := (mapBundle 𝒜 h).ev_inj fun y => by
    by_cases hy : y ∈ (endSystem δ X.hB).pts
    · rw [ev_of_pt hy, ev_of_pt hy]
    refine ContinuousLinearMap.ext fun v => (hη y hy v).trans ?_
    refine Eq.trans ?_ (congrArg (fun L : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => L v) (plusOp_varCol 𝒜 h ho D₀ (le_refl 2) 0 𝒲 pts_subset_markedB _ _ _ y).symm)
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (fun L : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => L v) (congrFun (cr_congr_off fun z hz => ?_) y)
      exact (fldA_tanB C hz e).trans (hNd e z hz)
    · exact congrArg (fun e' => varForm 𝒜 X.B.a X.B.u (𝒲.A e').val y v) (unip_components hNp e).2.symm
  have h2 := pairS_partsOf ho pt hs c₀ b₂ b₁ hD (e + N e)
  have h3 := op_pairS 𝒜 h ho D₀ (le_refl 2) 0 X.floorPart pt 𝒲 (DomainVar.partE hs) (DomainVar.partE_val _) pts_subset_markedB (b₂.incl ((twoPartsIso ho pt hs c₀ b₂ b₁ (bldIso c₀ hD (e + N e)).2).1 : Y₂), b₁.incl ((twoPartsIso ho pt hs c₀ b₂ b₁ (bldIso c₀ hD (e + N e)).2).2 : Y₁))
  have h4 := (ContinuousLinearEquiv.symm_apply_eq _).2 (h1.trans ((congrArg (plusOp (varCol 𝒜 h ho D₀ (le_refl 2) 0 𝒲 pts_subset_markedB) (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0)) h2).symm.trans h3.symm))
  exact ⟨(congrArg Prod.fst h4).trans (floorSplit_op_apply _ _ _ _ _ _ _ _ _ _ _).symm, (congrArg Prod.snd h4).trans (floorSplit_op_apply _ _ _ _ _ _ _ _ _ _ _).symm⟩

end ChartData
end Centre
section Values

attribute [local instance] fintypeFreeX

section Value

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hc : (T.pt x).1 = T.i.X.center) (hxs : x ∈ a.S.A.X.PObj.smoothSet) [IsEmpty (FloorNode T.i.X.B)]

set_option maxHeartbeats 1600000 in
/-- **The values of the coordinates of the fibre** at the centre: the first component of the form in the coordinates of the embedding. -/
theorem ChartTriv.evM_fibX (k : ↥(T.centrePt T.mem hxs).K) {y : T.i.X.Srf.S} (hy : y ∉ (endSystem δ T.i.X.hB).pts) (v : E2) :
    evM 𝒜 h y (ChartTriv.fibX Fch hV hc hxs k) v = (crdL T.i.X.N (evF 0 y (show T.i.X.Fm 0 from (k.1 : (T.centrePt T.mem hxs).c.F 0)) v)).1 := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN T.i.X.N) T.i.X.L.emb := T.i.D.proper.contMDiff.mdifferentiable (by simp)
  have hyp : y ∉ T.i.X.B.punct := fun h1 => hy ((mem_pts_iff T.i.X.hB).2 (Or.inl h1))
  have hk0 := T.mem_fib T.mem hxs k
  have hp : (T.ψ x).down = (⟨T.i.X.center, T.i.X.center_mem⟩ : T.i.X.O) := Subtype.ext hc
  rw [hp] at hk0
  let k' : T.i.X.Fm.levelSub (T.i.D.model.fib ⟨T.i.X.center, T.i.X.center_mem⟩) 0 := ⟨_, hk0⟩
  have h1 : ChartTriv.fibX Fch hV hc hxs k = Fc.A T.i.X.center k'.1 := by
    have h2 : C.fwd (inclK (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (centreParam Fch hV hc hxs).cen)) = T.i.X.center := by
      have h3 : (centreParam Fch hV hc hxs).cen = 0 := centre_z Fch hV hc hxs
      rw [h3, map_zero, add_zero, inclK_kcen C, C.fwd_cen]
    exact congrArg (fun q => Fc.A q k'.1) h2
  rw [h1]
  refine (value_centre Fc T.i.D k' hy v).trans ?_
  set om := T.i.D.fibreEquiv₀ ⟨T.i.X.center, T.i.X.center_mem⟩ (m := 0) (Nat.zero_le 1) k' with hom
  have hym := mid_centre T.i.X y hy
  have h6 := T.i.D.fibreEquiv_apply ⟨T.i.X.center, T.i.X.center_mem⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k' hym v
  have hu0 := u_centre T.i.X hyp
  have h7 : evF 0 y k'.1 v = embC T.i.X.L.emb J.Jtilde (T.i.X.B.u y) (om.1 (ChartData.pr T.i.X.center y) (MultiDisks.D T.i.X.𝓕.𝔅.𝒟 (gluePar T.i.X.center.1) (T.i.X.𝓕.agrees_parO T.i.X.center) y v)) := by
    rw [← hu0]; exact (congrArg (evF 0 y k'.1) (SFT.Perturbation.Change.chP_center y v).symm).trans h6.symm
  have h8 : (crdL T.i.X.N (evF 0 y k'.1 v)).1 = _ := congrArg (fun z => (crdL T.i.X.N z).1) h7
  refine Eq.trans ?_ h8.symm
  rw [crdL_embC hφ 𝒜]
  exact (𝒜.aP_tv _ _).symm

end Value

section Piece

namespace FaceSetup

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (b : 𝒥) [IsEmpty (FloorNode (F.𝔓.C b))]

include G in
/-- **A direction which does not change the part** has over this part a constant field in the direction `∂_a`, and it does not change the complex structure there. -/
theorem fld_part {w : F.X.Var 0} (hw : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w = 0) :
    (∃ r : ℝ, ∀ y ∉ (F.𝔓.C b).punct, fldA F.X.𝓕.𝔅 F.X.L F.X.v₀ (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).1.2.2 (F.𝔓.e b y) = (r, 0)) ∧
      ∀ y, (F.X.𝓕.domainVar.A (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).2).val (F.𝔓.e b y) = 0 := by
  obtain ⟨⟨c, h1⟩, h2⟩ := exists_dgb G b w
  rw [hw] at h1 h2
  refine ⟨⟨-c, fun y hy => ?_⟩, fun y => ?_⟩
  · have h3 := h1 y hy
    have h4 : derMap (F.Xb b).𝓕.𝔅 (F.Xb b).L (F.Xb b).v₀ y ((0 : (F.Xb b).Sp 0)).1.2.2 = 0 := map_zero _
    rw [h4] at h3
    have h5 := eq_neg_of_add_eq_zero_left h3.symm
    refine (congrArg (cvT F.X.N).symm h5).trans ?_
    refine (cvT F.X.N).symm_apply_eq.2 ?_
    rw [cvT_apply]
    exact Prod.ext rfl ((neg_zero (G := RN F.X.N)).trans (map_zero (crdN F.X.N).symm).symm)
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v', rfl⟩ := (F.𝔓.hR b).emb.tm_surjective y v
    refine ((F.𝔮 b).domainVar_lam _ y v').symm.trans ?_
    have h6 : (F.𝔮 b).lam (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).2 = 0 := h2.symm
    rw [h6, map_zero]
    exact map_zero _

include G in
/-- The operator on the field and the variation of such a direction is `0` over the part. -/
theorem cr_part {w : F.X.Var 0} (hw : scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w = 0) {𝒜 : Ambient J (emC F.X.L)} (h : (endSystem δ F.X.hB).IsSmoothCylMap J.Jtilde F.X.B.a F.X.B.u)
    {y : F.X.Srf.S} (hy : y ∉ (endSystem δ F.X.hB).pts) (hb : y ∈ range (F.𝔓.e b)) (v : E2) :
    (mapBundle 𝒜 h).cr (mapTerm 𝒜 F.X.B.a F.X.B.u) (fldA F.X.𝓕.𝔅 F.X.L F.X.v₀ (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).1.2.2) y v +
      varForm 𝒜 F.X.B.a F.X.B.u (F.X.𝓕.domainVar.A (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).2).val y v = 0 := by
  obtain ⟨⟨r, h1⟩, h2⟩ := fld_part G b hw
  obtain ⟨y', rfl⟩ := hb
  have hn : ∀ᶠ z in 𝓝 (F.𝔓.e b y'), fldA F.X.𝓕.𝔅 F.X.L F.X.v₀ (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).1.2.2 z = (r, 0) := by
    filter_upwards [(F.𝔓.hR b).emb.emb.isOpen_range.mem_nhds (mem_range_self y'), EndSystem.eventually_notMem hy] with z hz hz'
    obtain ⟨z', rfl⟩ := hz
    exact h1 z' fun h3 => hz' ((mem_pts_iff F.X.hB).2 (Or.inl (((F.𝔓.hR b).punct z').2 h3)))
  have hd : F.X.Srf.d (fldA F.X.𝓕.𝔅 F.X.L F.X.v₀ (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w).1.2.2) (F.𝔓.e b y') = 0 := (Filter.EventuallyEq.mfderiv_eq hn).trans mfderiv_const
  have hv := congrArg (fun L : E2 →L[ℝ] ℝ × (Fin F.X.N → ℝ) => L v) (varForm_zero 𝒜 F.X.B.a F.X.B.u (h2 y'))
  refine (congrArg₂ (· + ·) (cr_apply_off 𝒜 h _ hy v) hv).trans ?_
  rw [hd, hn.self_of_nhds]
  simp only [_root_.zero_apply, map_zero, add_zero, smul_zero, Ambient.zB, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, zA_one, sub_zero]

end FaceSetup

end Piece
end Values

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["aP_fldA_tanB", "aP_linV_defR", "twoFloorsF_eq_op", "evM_fibX", "fld_part", "cr_part"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
