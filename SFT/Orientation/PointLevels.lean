import SFT.Orientation.PointSections

/-!
# The constraints and the levels at a point near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and §3.1.

`S` are the choices in a chart centred at a smooth object, `p` is a point near the centre, and `d` are choices at `p`. A section `s` along the building at the centre and a section `s'` along the building at `p` are related if `s'(y) = D F(arg_p(y)) s(y)`, the derivative at `p` of the map of the chart.

* `ChartData.trL_tan_ext`: on the tangent vectors the equation of a constraint is the derivative of a smooth function on the ambient space.
* `CentreSetup.conLev`: the constraints and the levels at `p` as functions of the section at the centre.
* **`CentreSetup.eventually_conLev`**: near the centre there is a linear map `g` of `∏ N_z × ℝ^I` with `‖g - 1‖ < 1` such that `(e_p, ℓ_p) (v, (k', s')) = g ((e, ℓ) (v, (k, s)))` for all related sections `s`, `s'`, all variations `v` and all constants `k`, `k'`: as the cut-off functions vanish at the anchors and at the additional points, the constants do not enter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-- `D F(z)` keeps the component in `ℝ`. -/
theorem Orientation.addD_fst {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {P : Type} [Fintype P] (F : FibreAdd E Φ P) (z : (P → ℝ) × (ι → ℝ) × (ι → ℝ)) (v : ℝ × (ι → ℝ)) : (addD F z v).1 = v.1 := by rw [addD_apply]

namespace ChartData

variable {X : ChartData δ} (𝒜 : Ambient J (emC X.L))

/-- The equation of the constraint at `z` as a function on the ambient space. -/
def conG (z : X.K.pts) : (Fin X.N → ℝ) → RN (X.K.type z).d := (exists_conExt 𝒜 z).choose

theorem contDiff_conG (z : X.K.pts) : ContDiff ℝ ∞ (conG 𝒜 z) := (exists_conExt 𝒜 z).choose_spec.1

/-- **On tangent vectors** `trL` is the derivative of `conG`. -/
theorem trL_tan_ext (z : X.K.pts) (q : Q) (e : E) : trL 𝒜.emb (X.K.type z).H q (tanMap E (emC X.L) q e) = fderiv ℝ (conG 𝒜 z) (emC X.L q) (tanMap E (emC X.L) q e) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) q (tanMap E (emC X.L) q) := (𝒜.emb.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin X.N → ℝ) 𝓘(ℝ, RN (X.K.type z).d) (conG 𝒜 z) (emC X.L q) (fderiv ℝ (conG 𝒜 z) (emC X.L q)) := (((contDiff_conG 𝒜 z).differentiable (by simp)) _).hasFDerivAt.hasMFDerivAt
  have h3 := h2.comp q h1
  have h4 : conG 𝒜 z ∘ emC X.L = (X.K.type z).H.h := funext fun q => (exists_conExt 𝒜 z).choose_spec.2 q
  rw [h4] at h3
  have h5 := hasMFDerivAt_unique ((X.K.type z).H.hasMFDerivAt q) h3
  rw [trL_tan]
  exact congrArg (fun T : E →L[ℝ] RN (X.K.type z).d => T e) h5

/-- The same for the elements of the fibre of the bundle. -/
theorem trL_fibre (z : X.K.pts) (q : Q) {w : ℝ × (Fin X.N → ℝ)} (hw : 𝒜.aP (emC X.L q) w = w) : trL 𝒜.emb (X.K.type z).H q w.2 = fderiv ℝ (conG 𝒜 z) (emC X.L q) w.2 := by
  obtain ⟨r, e, rfl⟩ := 𝒜.exists_tv_of hw
  exact trL_tan_ext 𝒜 z q e

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The space of the values of the constraints and of the levels. -/
abbrev CLSp : Type := (∀ z : S.T.i.X.K.pts, RN (S.T.i.X.K.type z).d × (Fin (levN S.T.i.X z) → ℝ)) × (Fin (S.T.i.X.B.top + 1) → ℝ)

/-- The value of a section at `y`. -/
abbrev evS (y : S.T.i.X.Srf.S) : (SecX S.T.i.X S.𝒜 S.h) 0 →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ) := sev (isMatched_mapBundle S.𝒜 S.h) (Nat.le_succ 2) 0 y

/-- The level of a section on the floor `i`. -/
def lvS (i : Fin (S.T.i.X.B.top + 1)) : (SecX S.T.i.X S.𝒜 S.h) 0 →L[ℝ] ℝ := ((S.T.i.X.A.Υ i).card : ℝ)⁻¹ • ∑ y ∈ S.T.i.X.A.Υ i, .fst ℝ ℝ (Fin S.T.i.X.N → ℝ) ∘L S.evS y

theorem lvS_apply (i : Fin (S.T.i.X.B.top + 1)) (s : (SecX S.T.i.X S.𝒜 S.h) 0) : S.lvS i s = S.T.i.X.floorLev.lvl (fun y => S.evS y s) i := by
  rw [lvS, _root_.smul_apply, sum_apply]; rfl

/-- The derivative of the constraint at `z` along `D F(arg_p(z))`. -/
def conArg (z : S.T.i.X.K.pts) (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : ℝ × (Fin S.T.i.X.N → ℝ) →L[ℝ] RN (S.T.i.X.K.type z).d :=
  fderiv ℝ (conG S.𝒜 z) (S.C.S.F.e (S.arg p z)) ∘L .snd ℝ ℝ (Fin S.T.i.X.N → ℝ) ∘L addD S.C.S.F (S.arg p z)

/-- **The constraints and the levels at `p`**, as functions of the section at the centre. -/
def conLev (p : (KSrc S.T.i.X S.𝒜 S.h) 0) : (SecX S.T.i.X S.𝒜 S.h) 0 →L[ℝ] S.CLSp :=
  (ContinuousLinearMap.pi fun z => (S.conArg z p ∘L S.evS z).prod (ContinuousLinearMap.pi fun _ => .fst ℝ ℝ (Fin S.T.i.X.N → ℝ) ∘L S.evS z - S.lvS (S.T.i.X.floorLev.fl z))).prod (ContinuousLinearMap.pi S.lvS)

/-- The values of the constraints and of the levels at the centre. -/
abbrev clC (w : DomX S.T.i.X S.𝒜 S.h) : S.CLSp := ((S.T.i.X.pointCon S.𝒜).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar w, S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) w.2)

variable {S} in
/-- The values of the constraints and of the levels at `p`. -/
abbrev clP {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (w : S.T.i.X.𝓕.DefPar × Dom ((S.T.i.X.ptEnds (S.pt p).2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 d.h) (le_refl 2)) : S.CLSp :=
  ((pointConAt hp S.𝒜).conV S.𝒜 d.h d.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar w, (S.T.i.X.floorLevAt (S.pt p).2).lev 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) w.2)

/-! ## 1. The formulas for the constraints and the levels -/

theorem arg_kcen {y : S.T.i.X.Srf.S} (hy : y ∉ S.T.i.X.B.punct) : S.arg (kcen S.T.i.X S.𝒜 S.h) y = (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), 0) := by
  have h1 : S.ξL (kcen S.T.i.X S.𝒜 S.h) = SecSp.cen S.𝒜 S.h S.T.i.X.v₀ := congrArg (fun q => q.1.2.2) (inclK_kcen S.C)
  have h2 : S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (ZSp.par S.T.i.X.v₀) y) = 0 := congrArg Prod.snd (S.C.D.fld_zero S.𝒜 hy)
  rw [arg, h1, SecSp.par_cen, SecSp.val_cen, h2]
  exact congrArg (fun w => (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), w)) (add_zero _)

theorem con_notMem_punct (z : S.T.i.X.K.pts) : z.1 ∉ S.T.i.X.B.punct := fun h => con_notMem_pts z.2 ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))

/-- At the centre `conLev` gives the constraints and the levels of the centre; the variations and the constants do not enter. -/
theorem conLev_kcen (w : DomX S.T.i.X S.𝒜 S.h) : S.conLev (kcen S.T.i.X S.𝒜 S.h) w.2.2 = S.clC w := by
  have e1 : ∀ i, S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) w.2 i = S.lvS i w.2.2 := fun i => by
    rw [FloorLevels.lev_apply, lvS_apply]
    exact S.T.i.X.floorLev.lvl_congr fun y hy => fullEv_condPts S.cut w.2 (Or.inl ⟨i, hy⟩)
  refine Prod.ext (funext fun z => ?_) (funext fun i => (e1 i).symm)
  have e2 := fullEv_condPts S.cut w.2 (Or.inr z.2)
  have e3 : S.𝒜.aP (emC S.T.i.X.L (S.T.i.X.B.u z)) (S.evS z w.2.2) = S.evS z w.2.2 := sev_proj (isMatched_mapBundle S.𝒜 S.h) w.2.2 z
  have e4 : S.conArg z (kcen S.T.i.X S.𝒜 S.h) (S.evS z w.2.2) = trL S.𝒜.emb (S.T.i.X.K.type z).H (S.T.i.X.B.u z) (S.evS z w.2.2).2 := by
    rw [trL_fibre S.𝒜 z _ e3]
    change fderiv ℝ (conG S.𝒜 z) (S.C.S.F.e (S.arg (kcen S.T.i.X S.𝒜 S.h) z)) (addD S.C.S.F (S.arg (kcen S.T.i.X S.𝒜 S.h) z) (S.evS z w.2.2)).2 = _
    have e5 := addD_zero S.𝒜 S.C.S.F (S.C.S.χ z) (S.T.i.X.B.u z) (S.evS z w.2.2)
    rw [e3] at e5
    rw [S.arg_kcen (S.con_notMem_punct z), S.C.S.F.zero, e5]
  have e6 : (S.T.i.X.pointCon S.𝒜).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar w z =
      (trL S.𝒜.emb (S.T.i.X.K.type z).H (S.T.i.X.B.u z) ((fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (z : S.T.i.X.Srf.S) w.2).2 - 0),
        fun _ => (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (z : S.T.i.X.Srf.S) w.2).1 - S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) w.2 (S.T.i.X.floorLev.fl z)) := rfl
  refine Eq.trans ?_ e6.symm
  rw [sub_zero, e2, e1]
  exact Prod.ext e4 rfl

set_option maxHeartbeats 1000000 in
/-- **The constraints and the levels at `p`** of an element with the values `D F(arg_p(y)) s(y)` at the anchors and at the additional points. -/
theorem eventually_clP : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) (s : (SecX S.T.i.X S.𝒜 S.h) 0)
    (w : S.T.i.X.𝓕.DefPar × Dom ((S.T.i.X.ptEnds (S.pt p).2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 d.h) (le_refl 2)),
    (∀ y ∈ S.T.i.X.condPts, fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y w.2 = addD S.C.S.F (S.arg p y) (S.evS y s)) → clP d w = S.conLev p s := by
  filter_upwards [S.eventually_uAt] with p hu hp d s w hw
  have e1 : ∀ i, (S.T.i.X.floorLevAt (S.pt p).2).lev 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) w.2 i = S.lvS i s := fun i => by
    rw [FloorLevels.lev_apply, lvS_apply]
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    exact (congrArg Prod.fst (hw y (Or.inl ⟨i, hy⟩))).trans (addD_fst S.C.S.F (S.arg p y) (S.evS y s))
  refine Prod.ext (funext fun z => ?_) (funext e1)
  have e2 := hw z (Or.inr z.2)
  have e3 : S.𝒜.aP (emC S.T.i.X.L (uAt hp z)) (addD S.C.S.F (S.arg p z) (S.evS z s)) = addD S.C.S.F (S.arg p z) (S.evS z s) := by
    rw [← e2]; exact aP_fullEv S.𝒜 d.h (le_refl 2) 0 d.D₀ w.2 (con_notMem_pts z.2)
  have e4 : trL S.𝒜.emb (S.T.i.X.K.type z).H (uAt hp z) (addD S.C.S.F (S.arg p z) (S.evS z s)).2 = S.conArg z p (S.evS z s) := by
    rw [trL_fibre S.𝒜 z _ e3, hu hp z (con_notMem_pts z.2), S.coreW_arg]; rfl
  have e6 : (pointConAt hp S.𝒜).conV S.𝒜 d.h d.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar w z =
      (trL S.𝒜.emb (S.T.i.X.K.type z).H (uAt hp z) ((fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) (z : S.T.i.X.Srf.S) w.2).2 - 0),
        fun _ => (fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) (z : S.T.i.X.Srf.S) w.2).1 - (S.T.i.X.floorLevAt (S.pt p).2).lev 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) w.2 (S.T.i.X.floorLev.fl z)) := rfl
  refine e6.trans ?_
  rw [sub_zero, e2, e1, e4]
  refine Prod.ext rfl (funext fun _ => ?_)
  change (addD S.C.S.F (S.arg p z) (S.evS z s)).1 - _ = (S.evS z s).1 - _
  rw [addD_fst]; rfl

/-! ## 2. The constraints and the levels near the centre -/

/-- The constraints and the levels are onto on the sections. -/
theorem conLev_surjective : Surjective (S.conLev (kcen S.T.i.X S.𝒜 S.h)) := fun x => by
  obtain ⟨w, hw⟩ := PointCon.conV_surjective (V := S.T.i.X.𝓕.DefPar) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.T.i.X.pointCon S.𝒜) (pointCon_isTransversal S.T.i.X S.𝒜 S.h) x.1
  set t := x.2 - S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) w.2 with ht
  refine ⟨(w + (0, floorShiftMap S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.floorLev t)).2.2, ?_⟩
  rw [S.conLev_kcen]
  refine Prod.ext ?_ ?_
  · change (S.T.i.X.pointCon S.𝒜).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.DefPar (w + _) = _
    rw [map_add, conV_shift, add_zero, hw]
  · change S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (w.2 + _) = _
    rw [map_add, lev_floorShift, ht, add_sub_cancel]

theorem continuous_ξL : Continuous S.ξL :=
  (kerIncl S.T.i.X S.𝒜 S.h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))

/-- The arguments depend continuously on the point. -/
theorem continuous_arg {y : S.T.i.X.Srf.S} (hy : y ∉ S.T.i.X.B.punct) : Continuous fun p => S.arg p y := by
  have h1 : Continuous fun p => SecSp.val (S.ξL p) y := (SecSp.valL S.𝒜 S.h y).continuous.comp S.continuous_ξL
  have h2 : Continuous fun p => (S.C.D.fld S.𝒜 (SecSp.par (S.ξL p)) y).2 := continuous_snd.comp ((S.C.D.contDiff_fld S.𝒜 hy).continuous.comp (continuous_fst.comp S.continuous_ξL))
  exact continuous_const.prodMk (continuous_const.prodMk (h2.add (continuous_snd.comp h1)))

/-- The constraints and the levels of a section depend continuously on the point. -/
theorem continuous_conLev (s : (SecX S.T.i.X S.𝒜 S.h) 0) : Continuous fun p => S.conLev p s := by
  refine (continuous_pi fun z => Continuous.prodMk ?_ continuous_const).prodMk continuous_const
  have h1 := S.continuous_arg (S.con_notMem_punct z)
  have h2 : Continuous fun p => fderiv ℝ (conG S.𝒜 z) (S.C.S.F.e (S.arg p z)) := ((contDiff_conG S.𝒜 z).continuous_fderiv (by simp)).comp (S.C.S.F.smooth.continuous.comp h1)
  have h3 : Continuous fun p => addD S.C.S.F (S.arg p z) (S.evS z s) := ((contDiff_addD S.C.S.F).continuous.comp h1).clm_apply continuous_const
  exact h2.clm_apply (continuous_snd.comp h3)

set_option maxHeartbeats 1000000 in
/-- **Sections which satisfy the conditions at the centre** satisfy them at `p`, after `D F(arg_p)`. -/
theorem eventually_conLev_zero : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm}, IsDerPt d Λ →
    ∀ s, S.conLev (kcen S.T.i.X S.𝒜 S.h) s = 0 → S.conLev p s = 0 := by
  have := S.node; have := S.top
  filter_upwards [S.eventually_fullEv, S.eventually_clP] with p h1 h2 hp d Λ hΛ s hs
  have h3 : S.clC (0, (0, s)) = 0 := (S.conLev_kcen (0, (0, s))).symm.trans hs
  obtain ⟨q, hq⟩ := mem_range_lamOp.2 ((cond_iff S.cut (0, (0, s))).1 ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩)
  rw [lamOp_apply] at hq
  have h4 : SecSp.par (S.ξL q) = 0 := S.T.i.X.constEquiv.map_eq_zero_iff.1 (congrArg (fun w => w.2.1) hq)
  have h5 : SecSp.sect (S.ξL q) = s := congrArg (fun w => w.2.2) hq
  have h6 : ∀ y, S.vel p q y = S.evS y s := fun y => by
    rw [vel, h4, map_zero, zero_add, SecSp.val, h5]
  rw [← h2 d s (d.c.incl (Λ q : d.X₁)) fun y hy => by rw [h1 d hΛ q y (condPts_notMem _ hy), h6]]
  exact Prod.ext (d.c.e_incl _) (Λ q).2

set_option maxHeartbeats 1000000 in
/-- **The constraints and the levels at the points near the centre.** For every `p` near the centre and all choices `d` at `p` there is `g` with `‖g - 1‖ < 1`, which takes the constraints and the levels of the sections `s` at the centre to those of the sections `s'(y) = D F(arg_p(y)) s(y)` at `p`. -/
theorem eventually_conLev : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∃ g : S.CLSp →L[ℝ] S.CLSp, ‖g - ContinuousLinearMap.id ℝ S.CLSp‖ < 1 ∧
    ∀ {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l) {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm}, IsDerPt d Λ →
      ∀ (s : (SecX S.T.i.X S.𝒜 S.h) 0) (s' : (sec (isMatched_mapBundle S.𝒜 d.h) 3 (Nat.le_succ 2)) 0),
        (∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) (Nat.le_succ 2) 0 y s' = addD S.C.S.F (S.arg p y) (sev (isMatched_mapBundle S.𝒜 S.h) (Nat.le_succ 2) 0 y s)) →
        ∀ v k k', clP d (v, (k', s')) = g (S.clC (v, (k, s))) := by
  let c := kcen S.T.i.X S.𝒜 S.h
  obtain ⟨R₀, hR₀⟩ := ((S.conLev c : (SecX S.T.i.X S.𝒜 S.h) 0 →L[ℝ] S.CLSp) : (SecX S.T.i.X S.𝒜 S.h) 0 →ₗ[ℝ] S.CLSp).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 S.conLev_surjective)
  let R : S.CLSp →L[ℝ] (SecX S.T.i.X S.𝒜 S.h) 0 := LinearMap.toContinuousLinearMap R₀
  have hR : ∀ x, S.conLev c (R x) = x := fun x => LinearMap.congr_fun hR₀ x
  have hc : Continuous fun p => S.conLev p ∘L R := continuous_clm_apply.2 fun x => S.continuous_conLev (R x)
  have h0 : S.conLev c ∘L R = ContinuousLinearMap.id ℝ S.CLSp := ContinuousLinearMap.ext hR
  have h1 : ∀ᶠ p in 𝓝 c, ‖S.conLev p ∘L R - ContinuousLinearMap.id ℝ S.CLSp‖ < 1 := by
    have h2 : Continuous fun p => ‖S.conLev p ∘L R - ContinuousLinearMap.id ℝ S.CLSp‖ := (hc.sub continuous_const).norm
    exact h2.continuousAt.eventually (gt_mem_nhds (by change ‖S.conLev c ∘L R - _‖ < 1; rw [h0, sub_self, norm_zero]; exact one_pos))
  filter_upwards [h1, S.eventually_conLev_zero, S.eventually_clP] with p a1 a2 a3
  refine ⟨_, a1, fun d Λ hΛ s s' hs v k k' => ?_⟩
  have b1 : clP d (v, (k', s')) = S.conLev p s := a3 d s _ fun y hy =>
    (congrArg₂ (· + ·) (hs y (condPts_notMem _ hy)) (CutVanishes.fields_eq_zero (S := S.T.i.X.condPts) S.𝒜 d.h d.cut k' hy)).trans (add_zero _)
  have b2 : S.clC (v, (k, s)) = S.conLev c s := (S.conLev_kcen (v, (k, s))).symm
  have b3 := a2 d hΛ (s - R (S.conLev c s)) (by rw [map_sub, hR, sub_self])
  rw [map_sub, sub_eq_zero] at b3
  rw [b1, b2, b3]; rfl

end CentreSetup

end SFT
