import GWMemoir.General.JFamilyGluingLocal
import GWMemoir.General.JFamilyLinearizations
import GWMemoir.General.FredholmCRSectionPoint

/-!
# The pull-back to `ℝ × O` of a strong bundle over a retract

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 with the paragraph after Remark 1.13; HWZ, *Polyfold
and Fredholm Theory* (2021), Propositions 2.3.1, 2.6.8 and Definition 2.6.5.

Let `O ⊆ E` be the image of a retraction `r` and `K → O` the strong bundle of the vectors `ξ` with `P_a ξ = ξ`.  Let `T = ℝ × E`, where the
coordinate `t` may stand at any place (`ParameterLine`).  Then `ℝ × O` is the image in `T` of the retraction `(t, p) ↦ (t, r(p))`, and
the pull-back of `K` along the projection `ℝ × O → O` is the strong bundle over this retract with the same projections `P_a`.

## Main definitions and results

* `ParameterLine.joinOp`, `ParameterLine.coordOp`: the sc-operators `(t, p) ↦ (t, p)`, `ℝ ⊕ E → T`, and `T → ℝ`;
* `ParameterLine.lineSet`, `ParameterLine.lineBase`: the retract and its retraction;
* `ParameterLine.scDeriv_lineBase_eq_zero_iff`: the kernel of the linearization of this retraction;
* **`ParameterLine.lineIso`**: the strong bundle isomorphism;
* `ParameterLine.prop_4_7_section_of_line`, **`ParameterLine.chartProps_of_line`**: Propositions 4.7 and 4.8 for a section
  `(t, q) ↦ (q, g(t, q))` over `ℝ × O` follow from those for the section `x ↦ (x, g(x))` over the retract in `T`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Topology ContDiff
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.StrongBundle

noncomputable section

namespace GWMemoir.General

namespace ParameterLine

/-! ## 1. The operators -/

section Operators

variable {E T : ScBanach} (L : ParameterLine E T)

/-- **The sc-operator `ℝ ⊕ E → T`**, `(t, p) ↦ (t, p)`. -/
def joinOp : ScOperator ((rnSc 1).prod E) T where
  lvl n := ((ContinuousLinearMap.toSpanSingleton ℝ (ncMap_lift L.dir_smooth n)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (E n)))) +
    (L.sec n).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (E n))
  incl_comm n x := by
    change T.incl n (x.1 0 • ncMap_lift L.dir_smooth (n + 1) + L.sec (n + 1) x.2) =
      x.1 0 • ncMap_lift L.dir_smooth n + L.sec n (E.incl n x.2)
    rw [map_add, map_smul, ncMap_incl_lift, L.sec.incl_comm]

lemma joinOp_apply (x : (Fin 1 → ℝ) × E 0) : L.joinOp 0 x = x.1 0 • L.dir + L.sec 0 x.2 := by
  have h : ncMap_lift L.dir_smooth 0 = L.dir := ncMap_toBase_lift L.dir_smooth 0
  change x.1 0 • ncMap_lift L.dir_smooth 0 + L.sec 0 x.2 = _
  rw [h]

/-- **The coordinate `t`** as an sc-operator `T → ℝ`. -/
def coordOp : ScOperator T (rnSc 1) where
  lvl n := ContinuousLinearMap.pi fun _ => L.coord.comp (T.toBase n)
  incl_comm _ _ := rfl

lemma coordOp_apply (x : T 0) (i : Fin 1) : L.coordOp 0 x i = L.coord x := rfl

lemma proj_joinOp (x : (Fin 1 → ℝ) × E 0) : L.proj 0 (L.joinOp 0 x) = x.2 := by
  rw [joinOp_apply, map_add, map_smul, L.proj_dir, smul_zero, zero_add, L.proj_sec]

lemma coord_joinOp (x : (Fin 1 → ℝ) × E 0) : L.coord (L.joinOp 0 x) = x.1 0 := by
  rw [joinOp_apply, map_add, map_smul, L.coord_dir, L.coord_sec, smul_eq_mul, mul_one, add_zero]

lemma joinOp_coord_proj (x : T 0) : L.joinOp 0 (L.coordOp 0 x, L.proj 0 x) = x := by
  rw [joinOp_apply, add_comm]; exact (L.decomp x).symm

/-- The operator `(t, p, ξ) ↦ ((t, p), ξ)`, `(ℝ ⊕ E) ⊕ X → T ⊕ X`. -/
def joinTotalOp (X : ScBanach) : ScOperator (((rnSc 1).prod E).prod X) (T.prod X) where
  lvl n := (L.joinOp n).prodMap (ContinuousLinearMap.id ℝ (X n))
  incl_comm n x := Prod.ext (L.joinOp.incl_comm n x.1) rfl

lemma joinTotalOp_apply {X : ScBanach} (x : ((Fin 1 → ℝ) × E 0) × X 0) : L.joinTotalOp X 0 x = (L.joinOp 0 x.1, x.2) := rfl

end Operators

/-! ## 2. The retract -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W WT : ScBanach}
  (L : ParameterLine (parDom V W) (parDom V WT)) (hL : ∀ x : (parDom V WT) 0, (L.proj 0 x).1 = x.1)
  {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} (D : P1BgBase O Φ)

/-- **The set `ℝ × O`** in `T`. -/
def lineSet (O : Set ((parDom V W) 0)) : Set ((parDom V WT) 0) := L.proj 0 ⁻¹' O

lemma joinOp_mem_lineSet {x : (Fin 1 → ℝ) × (parDom V W) 0} (hx : x.2 ∈ O) : L.joinOp 0 x ∈ L.lineSet O := by
  change L.proj 0 _ ∈ O; rwa [proj_joinOp]

/-- The retraction `(t, p) ↦ (t, r(p))`. -/
def lineRetraction : ScRetraction (parDom V WT) (univ ×ˢ univ) where
  U := L.proj 0 ⁻¹' D.r.U
  toFun x := L.joinOp 0 (L.coordOp 0 x, D.r (L.proj 0 x))
  relOpen := by
    rw [univ_prod_univ]
    exact relOpen_of_isOpen (D.isOpen.preimage (L.proj 0).continuous)
  mapsTo x hx := by change L.proj 0 (L.joinOp 0 _) ∈ D.r.U; rw [proj_joinOp]; exact D.r.mapsTo hx
  isScSmooth := by
    have hd : IsScDomain (parDom V WT) (L.proj 0 ⁻¹' D.r.U) :=
      (relOpen_of_isOpen (D.isOpen.preimage (L.proj 0).continuous)).isScDomain
    have h1 : IsScSmooth (L.proj 0 ⁻¹' D.r.U) (D.r ∘ L.proj 0) :=
      IsScSmooth.comp hd D.r.isScDomain D.r.isScSmooth (L.proj.isScSmooth hd) fun _ hx => hx
    exact IsScSmooth.comp hd (isScDomain_univ _) (L.joinOp.isScSmooth (isScDomain_univ _))
      ((L.coordOp.isScSmooth hd).scPair hd h1) fun _ _ => mem_univ _
  idem x hx := by
    rw [proj_joinOp, D.r.idem _ hx]
    refine congrArg (L.joinOp 0) (Prod.ext (funext fun i => ?_) rfl)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact L.coord_joinOp _

lemma lineRetraction_apply (x : (parDom V WT) 0) : L.lineRetraction D x = L.joinOp 0 (L.coordOp 0 x, D.r (L.proj 0 x)) := rfl

/-- **The retraction onto `ℝ × O`**, which keeps the parameter `a ∈ V`. -/
def lineBase : P1BgBase (L.lineSet O) Φ where
  r := L.lineRetraction D
  retract_eq := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact L.joinOp_mem_lineSet (p1bg_r_mem_O D hy)
    · intro hx
      refine ⟨x, p1bg_mem_O_U D hx, ?_⟩
      rw [lineRetraction_apply, p1bg_r_eq_self D hx, joinOp_coord_proj]
  isOpen := D.isOpen.preimage (L.proj 0).continuous
  fst x hx := by
    rw [← hL, lineRetraction_apply, proj_joinOp, D.fst _ hx, hL]
  rad x hx := by rw [← hL]; exact D.rad _ hx

include D hL in
lemma isScRetract_lineSet : IsScRetract (parDom V WT) (univ ×ˢ univ) (L.lineSet O) :=
  ⟨(L.lineBase hL D).r, (L.lineBase hL D).retract_eq⟩

include hL in
/-- **The kernel of the linearization of the retraction** `(t, p) ↦ (t, r(p))` consists of the vectors `(0, h)` with `Dr(p) h = 0`. -/
theorem scDeriv_lineBase_eq_zero_iff {x : (parDom V WT) 1} (hx : x ∈ (parDom V WT).lvlSet (L.lineBase hL D).r.U 1)
    (hx' : L.proj 1 x ∈ (parDom V W).lvlSet D.r.U 1) (w : (parDom V WT) 0) :
    scDeriv (L.lineBase hL D).r.U (L.lineBase hL D).r x w = 0 ↔
      L.coord w = 0 ∧ scDeriv D.r.U D.r (L.proj 1 x) (L.proj 0 w) = 0 := by
  let T : (parDom V WT) 0 →L[ℝ] (parDom V WT) 0 := (L.joinOp 0).comp
    ((L.coordOp 0).prod ((scDeriv D.r.U D.r (L.proj 1 x)).comp (L.proj 0)))
  have h1 : scDeriv (L.lineBase hL D).r.U (L.lineBase hL D).r x = T := by
    refine p1ncd_scDeriv_eq (L.lineBase hL D).isOpen (L.lineBase hL D).r.isScSmooth.isSc1 hx ?_
    have k1 := (p1ncd_hasFDerivAt D.isOpen D.r.isScSmooth.isSc1 hx').comp x (L.proj 1).hasFDerivAt
    have k2 := ((L.coordOp 0).comp ((parDom V WT).toBase 1)).hasFDerivAt (x := x)
    have k3 := (L.joinOp 0).hasFDerivAt.comp x (k2.prodMk k1)
    refine (k3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · change L.joinOp 0 (L.coordOp 0 _, D.r (L.proj 0 ((parDom V WT).toBase 1 y))) = _
      rw [← L.proj.toBase_comm]; rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      change L.joinOp 0 (_, scDeriv D.r.U D.r (L.proj 1 x) ((parDom V W).toBase 1 (L.proj 1 v))) =
        L.joinOp 0 (_, scDeriv D.r.U D.r (L.proj 1 x) (L.proj 0 ((parDom V WT).toBase 1 v)))
      rw [L.proj.toBase_comm]; rfl
  rw [h1]
  change L.joinOp 0 (L.coordOp 0 w, scDeriv D.r.U D.r (L.proj 1 x) (L.proj 0 w)) = 0 ↔ _
  constructor
  · intro h
    have e1 := congrArg L.coord h
    have e2 := congrArg (L.proj 0) h
    rw [coord_joinOp, map_zero] at e1
    rw [proj_joinOp, map_zero] at e2
    exact ⟨e1, e2⟩
  · rintro ⟨e1, e2⟩
    rw [e2, joinOp_apply, map_zero, add_zero]
    change L.coord w • L.dir = 0
    rw [e1, zero_smul]

/-! ## 3. The isomorphism -/

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O)
  (hOT : IsScRetract (parDom V WT) (univ ×ˢ univ) (L.lineSet O)) (oT : L.lineSet O) (DT : P1BgBase (L.lineSet O) Φ)

/-- The projection `(t, q) ↦ q`. -/
def lineSnd (x : ULift.{1} (L.lineSet O)) : ULift.{1} O := ULift.up ⟨L.proj 0 x.down.1, x.down.2⟩

/-- The map `ℝ × O → T`. -/
def lineJoin (z : (Fin 1 → ℝ) × ULift.{1} O) : ULift.{1} (L.lineSet O) :=
  ULift.up ⟨L.joinOp 0 (z.1, z.2.down.1), L.joinOp_mem_lineSet z.2.down.2⟩

/-- Its inverse. -/
def lineSplit (x : ULift.{1} (L.lineSet O)) : (Fin 1 → ℝ) × ULift.{1} O := (L.coordOp 0 x.down.1, L.lineSnd x)

lemma lineSplit_lineJoin (z : (Fin 1 → ℝ) × ULift.{1} O) : L.lineSplit (L.lineJoin z) = z := by
  refine Prod.ext (funext fun i => ?_) (ULift.ext _ _ (Subtype.ext (L.proj_joinOp _)))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact L.coord_joinOp _

lemma lineJoin_lineSplit (x : ULift.{1} (L.lineSet O)) : L.lineJoin (L.lineSplit x) = x :=
  ULift.ext _ _ (Subtype.ext (L.joinOp_coord_proj _))

variable [ParacompactSpace ((Fin 1 → ℝ) × ULift.{1} O)]

private lemma smooth_lineSnd : (saUPolyR hOT oT).IsScSmoothMap (saUPolyR hO o₀) L.lineSnd :=
  saC_isScSmoothOn_retract hOT oT hO o₀ isOpen_univ (isScDomain_univ _) (L.proj.isScSmooth (isScDomain_univ _))
    (fun _ _ => mem_univ _) fun _ _ => rfl

private lemma smooth_coord : (saUPolyR hOT oT).IsScSmoothMap (rnPolyfold 1) fun x => L.coordOp 0 x.down.1 := by
  refine p1bt4_ofCharts isOpen_univ fun x _ => ⟨saURetractChart hOT oT, rnChart 1 0, univ,
    (saUPolyR hOT oT).isChart_of_mem (mem_singleton _), isChart_rnChart 0, isOpen_univ, mem_univ _, fun _ _ => ⟨mem_univ _, mem_univ _⟩,
    fun _ _ => mem_univ _, ?_⟩
  refine (L.coordOp.isScSmoothRetractMap ((saURetractChart hOT oT).isScRetract_image (fun _ _ => mem_univ _) isOpen_univ)
    (fun _ _ => mem_univ _)).congr ?_
  rintro _ ⟨y, -, rfl⟩
  have h := (saURetractChart hOT oT).symm_apply_apply (x := y) (mem_univ _)
  change L.coordOp 0 y.down.1 = L.coordOp 0 ((saURetractChart hOT oT).symm ((saURetractChart hOT oT) y)).down.1 - 0
  rw [h, sub_zero]

/-- **`ℝ × O` is the retract in `T`.** -/
theorem isScDiffeoOn_line : (saUPolyR hOT oT).IsScDiffeoOn ((rnPolyfold 1).prod (saUPolyR hO o₀)) L.lineSplit L.lineJoin univ univ where
  isScSmoothOn := MPolyfold.IsScSmoothOn.prodMk (L.smooth_coord hOT oT) (L.smooth_lineSnd hO o₀ hOT oT)
  isScSmoothOn_inv := by
    refine p1bt4_ofCharts isOpen_univ fun x _ => ⟨(rnChart 1 0).prod (saURetractChart hO o₀), saURetractChart hOT oT, univ,
      MPolyfold.IsChart.prod (isChart_rnChart 0) ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _)),
      (saUPolyR hOT oT).isChart_of_mem (mem_singleton _), isOpen_univ, mem_univ _, fun _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩,
      fun _ _ => mem_univ _, ?_⟩
    refine (L.joinOp.isScSmoothRetractMap (((rnChart 1 0).prod (saURetractChart hO o₀)).isScRetract_image
      (fun _ _ => ⟨mem_univ _, mem_univ _⟩) isOpen_univ) ?_).congr ?_
    · rintro _ ⟨y, -, rfl⟩; exact L.joinOp_mem_lineSet y.2.down.2
    · rintro _ ⟨y, -, rfl⟩
      have h := ((rnChart 1 0).prod (saURetractChart hO o₀)).symm_apply_apply (x := y) ⟨mem_univ _, mem_univ _⟩
      change L.joinOp 0 (y.1 - 0, y.2.down.1) =
        (L.lineJoin (((rnChart 1 0).prod (saURetractChart hO o₀)).symm (((rnChart 1 0).prod (saURetractChart hO o₀)) y))).down.1
      rw [h, sub_zero]; rfl
  mapsTo _ _ := mem_univ _
  mapsTo_inv _ _ := mem_univ _
  left_inv x _ := L.lineJoin_lineSplit x
  right_inv z _ := L.lineSplit_lineJoin z

variable [ParacompactSpace (pullbackSpace (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O))]

/-- The total map `((t, q), ξ) ↦ (q, ξ)`. -/
def lineFib (k : P1bgY (O := L.lineSet O) Φ) : P1bgY (O := O) Φ :=
  ULift.up ⟨(L.proj 0 k.down.1.1, k.down.1.2), k.down.2.1, by
    have h := k.down.2.2
    change Φ.P (L.proj 0 k.down.1.1).1 0 k.down.1.2 = k.down.1.2
    rw [hL]; exact h⟩

/-- The total map to the pull-back. -/
def lineTotal (k : P1bgY (O := L.lineSet O) Φ) :
    pullbackSpace (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) :=
  ⟨(L.lineSplit (p1bgP Φ k), L.lineFib hL k), rfl⟩

/-- Its inverse. -/
def lineTotalInv (w : pullbackSpace (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O)) :
    P1bgY (O := L.lineSet O) Φ :=
  ULift.up ⟨(L.joinOp 0 (w.1.1.1, w.1.1.2.down.1), w.1.2.down.1.2), L.joinOp_mem_lineSet w.1.1.2.down.2, by
    have h := w.1.2.down.2.2
    have e : w.1.2.down.1.1 = w.1.1.2.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) w.2
    change Φ.P (L.joinOp 0 (w.1.1.1, w.1.1.2.down.1)).1 0 w.1.2.down.1.2 = w.1.2.down.1.2
    rw [← hL, proj_joinOp, ← e]; exact h⟩

lemma lineTotalInv_lineTotal (k : P1bgY (O := L.lineSet O) Φ) : L.lineTotalInv hL (L.lineTotal hL k) = k :=
  ULift.ext _ _ (Subtype.ext (Prod.ext (L.joinOp_coord_proj _) rfl))

lemma lineTotal_lineTotalInv (w : pullbackSpace (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O)) :
    L.lineTotal hL (L.lineTotalInv hL w) = w := by
  have e : w.1.2.down.1.1 = w.1.1.2.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) w.2
  refine Subtype.ext (Prod.ext (L.lineSplit_lineJoin w.1.1) (ULift.ext _ _ (Subtype.ext (Prod.ext ?_ rfl))))
  exact (L.proj_joinOp _).trans e.symm

lemma isStrongBundleMap_lineFib :
    (p1bgBundle hOT oT DT).IsStrongBundleMap (p1bgBundle hO o₀ D) L.lineSnd (L.lineFib hL) :=
  isStrongBundleMap_of_fibreMaps hOT oT DT hO o₀ D (L.smooth_lineSnd hO o₀ hOT oT)
    (A := fun _ => (ScOperator.id Φ.X) 0) (p1BvFib_const _) fun _ => rfl

/-- The pull-back of `K` along `ℝ × O → O`. -/
abbrev linePull : StrongBundle ((rnPolyfold 1).prod (saUPolyR hO o₀))
    (pullbackProj (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O)) :=
  (p1bgBundle hO o₀ D).pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) (saUPolyR hO o₀))

lemma lineTotal_mem {k : P1bgY (O := L.lineSet O) Φ} (hk : k ∈ (p1bgBundle hOT oT DT).oneSet) :
    L.lineTotal hL k ∈ (linePull D hO o₀).oneSet :=
  ((p1bgBundle hO o₀ D).mem_oneSet_pullback_iff _ _).2 ((L.isStrongBundleMap_lineFib hL D hO o₀ hOT oT DT).mapsTo_oneSet hk)

lemma lineTotalInv_mem {w : pullbackSpace (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O)}
    (hw : w ∈ (linePull D hO o₀).oneSet) : L.lineTotalInv hL w ∈ (p1bgBundle hOT oT DT).oneSet :=
  (p1bt4_memN hOT oT DT).2 ((p1bt4_memN hO o₀ D).1 (((p1bgBundle hO o₀ D).mem_oneSet_pullback_iff _ _).1 hw))

private lemma smooth_inv_zero : (linePull D hO o₀).toMPolyfold0.IsScSmoothMap (p1bgBundle hOT oT DT).toMPolyfold0 (L.lineTotalInv hL) := by
  refine p1bt4_ofCharts isOpen_univ fun w _ => ?_
  let d : PullbackChartData (saUPolyR hO o₀) (p1bgP (O := O) Φ) ((rnPolyfold 1).prod (saUPolyR hO o₀)) Prod.snd :=
    PullbackChartData.ofProd (p1bgChart hO o₀ D) 0
  have hmem : d.toChart w ∈ (linePull D hO o₀).atlas.charts :=
    (p1bgBundle hO o₀ D).toChart_mem_pullback_atlas _ (d := d) (mem_singleton _) w
  have hs : ∀ z, z ∈ ((d.toChart w).toMChart (linePull D hO o₀).continuous).source := fun z => ⟨mem_univ _, mem_univ _⟩
  refine ⟨(d.toChart w).toMChart (linePull D hO o₀).continuous, (p1bgChart hOT oT DT).toMChart (p1bgBundle hOT oT DT).continuous, univ,
    (linePull D hO o₀).isChart_toMChart hmem, (p1bgBundle hOT oT DT).isChart_toMChart (mem_singleton _), isOpen_univ, mem_univ _,
    fun z _ => ⟨mem_univ _, hs z⟩, fun _ _ => mem_univ _, ?_⟩
  have key : ∀ z, L.joinTotalOp Φ.X 0 (((d.toChart w).toMChart (linePull D hO o₀).continuous) z) =
      ((p1bgChart hOT oT DT).toMChart (p1bgBundle hOT oT DT).continuous) (L.lineTotalInv hL z) := fun z => by
    change (L.joinOp 0 (z.1.1.1 - 0, z.1.1.2.down.1), z.1.2.down.1.2) = (L.joinOp 0 (z.1.1.1, z.1.1.2.down.1), z.1.2.down.1.2)
    rw [sub_zero]
  refine ((L.joinTotalOp Φ.X).isScSmoothRetractMap (((d.toChart w).toMChart (linePull D hO o₀).continuous).isScRetract_image
    (fun z _ => hs z) isOpen_univ) ?_).congr ?_
  · rintro _ ⟨z, -, rfl⟩
    rw [key]
    exact ((p1bgChart hOT oT DT).toMChart (p1bgBundle hOT oT DT).continuous).mapsTo_model _ (mem_univ _)
  · rintro _ ⟨z, -, rfl⟩
    rw [key, comp_apply, comp_apply, MChart.symm_apply_apply _ (hs z)]

/-- The map on the levels `[1]`. -/
def lineOne (y : (p1bgBundle hOT oT DT).One) : (linePull D hO o₀).One :=
  (linePull D hO o₀).oneMk _ (L.lineTotal_mem hL D hO o₀ hOT oT DT ((p1bgBundle hOT oT DT).oneVal_mem y))

/-- Its inverse. -/
def lineOneInv (y : (linePull D hO o₀).One) : (p1bgBundle hOT oT DT).One :=
  (p1bgBundle hOT oT DT).oneMk _ (L.lineTotalInv_mem hL D hO o₀ hOT oT DT ((linePull D hO o₀).oneVal_mem y))

private lemma smooth_inv_one :
    (linePull D hO o₀).toMPolyfold1.IsScSmoothMap (p1bgBundle hOT oT DT).toMPolyfold1 (L.lineOneInv hL D hO o₀ hOT oT DT) := by
  refine p1bt4_ofCharts isOpen_univ fun w _ => ?_
  let d : PullbackChartData (saUPolyR hO o₀) (p1bgP (O := O) Φ) ((rnPolyfold 1).prod (saUPolyR hO o₀)) Prod.snd :=
    PullbackChartData.ofProd (p1bgChart hO o₀ D) 0
  have hmem : d.toChart ((linePull D hO o₀).oneVal w) ∈ (linePull D hO o₀).atlas.charts :=
    (p1bgBundle hO o₀ D).toChart_mem_pullback_atlas _ (d := d) (mem_singleton _) _
  have hs : ∀ z, z ∈ (oneChart hmem w).source := fun z => ⟨mem_univ _, mem_univ _⟩
  have hsT : p1bgChart hOT oT DT ∈ (p1bgBundle hOT oT DT).atlas.charts := mem_singleton _
  refine ⟨oneChart hmem w, oneChart hsT (L.lineOneInv hL D hO o₀ hOT oT DT w), univ,
    (linePull D hO o₀).isChart_oneChart hmem w, (p1bgBundle hOT oT DT).isChart_oneChart hsT _, isOpen_univ, mem_univ _,
    fun z _ => ⟨mem_univ _, hs z⟩, fun _ _ => mem_univ _, ?_⟩
  have key : ∀ z, L.joinTotalOp Φ.X.shift 0 (oneChart hmem w z) =
      oneChart hsT (L.lineOneInv hL D hO o₀ hOT oT DT w) (L.lineOneInv hL D hO o₀ hOT oT DT z) := fun z => by
    refine Prod.ext ?_ rfl
    change L.joinOp 0 (((linePull D hO o₀).oneVal z).1.1.1 - 0, ((linePull D hO o₀).oneVal z).1.1.2.down.1) =
      L.joinOp 0 (((linePull D hO o₀).oneVal z).1.1.1, ((linePull D hO o₀).oneVal z).1.1.2.down.1)
    rw [sub_zero]
  refine ((L.joinTotalOp Φ.X.shift).isScSmoothRetractMap ((oneChart hmem w).isScRetract_image (fun z _ => hs z) isOpen_univ) ?_).congr ?_
  · rintro _ ⟨z, -, rfl⟩
    rw [key]
    exact (oneChart hsT _).mapsTo_model _ (mem_univ _)
  · rintro _ ⟨z, -, rfl⟩
    rw [key, comp_apply, comp_apply, MChart.symm_apply_apply _ (hs z)]

/-- **The strong bundle over the retract `ℝ × O` in `T` is the pull-back of `K`** along the projection `ℝ × O → O`. -/
def lineIso : LocalIso (p1bgBundle hOT oT DT) (linePull D hO o₀) univ univ where
  ϕ := L.lineSplit
  g := L.lineJoin
  Φ := L.lineTotal hL
  Ψ := L.lineTotalInv hL
  Φ₁ := L.lineOne hL D hO o₀ hOT oT DT
  Ψ₁ := L.lineOneInv hL D hO o₀ hOT oT DT
  base := L.isScDiffeoOn_line hO o₀ hOT oT
  zero :=
    { isScSmoothOn := (p1bgBundle hO o₀ D).isScSmoothMap_to_pullback _
        (((L.isScDiffeoOn_line hO o₀ hOT oT).isScSmoothOn).comp (p1bgBundle hOT oT DT).isScSmoothMap_proj (mapsTo_univ _ _))
        (L.isStrongBundleMap_lineFib hL D hO o₀ hOT oT DT).isScSmoothMap
      isScSmoothOn_inv := L.smooth_inv_zero hL D hO o₀ hOT oT DT
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      left_inv := fun k _ => L.lineTotalInv_lineTotal hL k
      right_inv := fun w _ => L.lineTotal_lineTotalInv hL w }
  one :=
    { isScSmoothOn := (p1bgBundle hO o₀ D).isScSmoothMap_to_pullback_one _
        (((L.isScDiffeoOn_line hO o₀ hOT oT).isScSmoothOn).comp (p1bgBundle hOT oT DT).isScSmoothMap_proj1 (mapsTo_univ _ _))
        (L.isStrongBundleMap_lineFib hL D hO o₀ hOT oT DT).isScSmoothMap_one
      isScSmoothOn_inv := L.smooth_inv_one hL D hO o₀ hOT oT DT
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      left_inv := fun k _ => StrongBundle.oneVal_injective _ (L.lineTotalInv_lineTotal hL _)
      right_inv := fun w _ => StrongBundle.oneVal_injective _ (L.lineTotal_lineTotalInv hL _) }
  covers _ _ := rfl
  oneVal_Φ₁ _ _ := rfl
  fiber_linear x x' _ hx' := by
    subst hx'
    have h := (L.isStrongBundleMap_lineFib hL D hO o₀ hOT oT DT).fiber_linear x
    constructor
    · intro a b
      apply (pullbackFiberEquiv (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) _).injective
      rw [pullbackFiberEquiv_add]
      exact h.map_add a b
    · intro c a
      apply (pullbackFiberEquiv (p1bgP (O := O) Φ) (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) _).injective
      rw [pullbackFiberEquiv_smul]
      exact h.map_smul c a

/-! ## 4. Propositions 4.7 and 4.8 -/

variable {g : (parDom V WT) 0 → Φ.X 0} (hgK : ∀ x ∈ L.lineSet O, Φ.P x.1 0 (g x) = g x)
  {f : (Fin 1 → ℝ) × ULift.{1} O → P1bgY (O := O) Φ} (hf : ∀ z, p1bgP Φ (f z) = z.2)
  (hfg : ∀ z, (f z).down.1.2 = g (L.joinOp 0 (z.1, z.2.down.1)))

include hf hfg in
lemma lineTotal_section (x : ULift.{1} (L.lineSet O)) :
    L.lineTotal hL (p1bgSec hgK x) = pullbackLift (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) f hf (L.lineSplit x) := by
  refine Subtype.ext (Prod.ext rfl (ULift.ext _ _ (Subtype.ext (Prod.ext ?_ ?_))))
  · exact (congrArg (fun z : ULift.{1} O => z.down.1) (hf (L.lineSplit x))).symm
  · refine Eq.trans ?_ (hfg (L.lineSplit x)).symm
    exact congrArg g (L.joinOp_coord_proj x.down.1).symm

include hL hfg in
/-- **Proposition 4.7 over `ℝ × O`.** -/
theorem prop_4_7_section_of_line (h : Prop_4_7_section (p1bgBundle hOT oT DT) (p1bgSec hgK)) :
    Prop_4_7_section (linePull D hO o₀) (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) f hf) := by
  let M := L.lineIso hL D hO o₀ hOT oT DT
  have hsec : IsSection (p1bgP (O := L.lineSet O) Φ) (p1bgSec hgK) := fun _ => rfl
  refine g2c_47_of_local (isSection_pullbackLift hf) fun x => ⟨univ, univ, M.symm, p1bgSec hgK, mem_univ _, ?_, h⟩
  exact g2c_eqOn_of_comm M.symm (isSection_pullbackLift hf)
    (g2c_comm_symm M hsec fun x _ => L.lineTotal_section hL hgK hf hfg x)

include hL hfg in
/-- **Proposition 4.8 over `ℝ × O`**: the chart data at `(t, q)` are those of the section over the retract in `T`. -/
theorem chartProps_of_line (z : (Fin 1 → ℝ) × ULift.{1} O)
    (h : ChartProps (B := p1bgBundle hOT oT DT) (p1bgSec hgK) (L.lineJoin z)) :
    ChartProps (B := linePull D hO o₀) (pullbackLift (Prod.snd : (Fin 1 → ℝ) × ULift.{1} O → ULift.{1} O) f hf) z := by
  let M := L.lineIso hL D hO o₀ hOT oT DT
  have hsec : IsSection (p1bgP (O := L.lineSet O) Φ) (p1bgSec hgK) := fun _ => rfl
  exact g2c_chartProps_iso M.symm (g2c_eqOn_of_comm M.symm (isSection_pullbackLift hf)
    (g2c_comm_symm M hsec fun x _ => L.lineTotal_section hL hgK hf hfg x)) hsec (mem_univ _) h

end ParameterLine

end GWMemoir.General
