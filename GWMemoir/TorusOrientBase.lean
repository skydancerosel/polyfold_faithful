import GWMemoir.TorusChartProps
import Polyfold.Examples.SignDimZeroPush
import Polyfold.Examples.OrbifoldSquareInfPaths
import Polyfold.Chapter6.ChartOrientationSpace
import Polyfold.Chapter6.EndTangentOrientation

/-!
# An orientation of `x ↦ (x, T₀ x)` for an onto sc-Fredholm operator

For an sc-Fredholm `T : E → F` with `T₀` onto, the section `f(x) = (x, T₀ x)` of `E₀ ◁ F` has
linearization `T₀` at every point, read in the one chart of the bundle.  For a ray `θ` of
`Λ^max ker T₀`, `orientθ T … θ` is the orientation of `DET(f, y)` which induces `θ` on
`ker T₀` at each smooth point `y` (2021 pp. 701–702).

* `push_orθ`: along the straight segment between two smooth points, with the constant sections
  `x ↦ (x, −T₀ γ(t))` and the constant stabilized kernels `ker T₀ × {0}`, the push-forward
  (2021 p. 224) carries `θ` to `θ`.
* `isSectionOrientation_orientθ`: `orientθ` is an orientation of `f` (Definition 6.6.16,
  2021 p. 225).  The neighbourhoods are those of Theorem 6.6.11 for a chart over the whole base
  (`theorem_6_6_11_of_chart`, no bump functions), cut down to balls; push-forwards in another
  chart are compared through `IsPush.transfer`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

namespace TorusOrient

variable {E F : ScBanach}

/-- The points of `E₀`, the base of `E₀ ◁ F`. -/
abbrev Xb (E : ScBanach) : Type := ↥(univ : Set (E 0))

/-- The base `E₀` of `E₀ ◁ F`, relatively open in itself. -/
theorem hU : IsRelOpenInQuadrant E (univ : Set (E 0)) univ := relOpen_of_isOpen (E := E) isOpen_univ

example : (iaBundle E F) = LocalBundle.bundle F (hU (E := E)) lmPt := rfl

/-- The one chart of `E₀ ◁ F`. -/
abbrev ch : StrongBundleChart (LocalBundle.basePolyfold (hU (E := E)) lmPt)
    (LocalBundle.proj (E := E) (U := univ) (F := F)) :=
  LocalBundle.chart hU lmPt

theorem ch_mem : (ch (E := E) (F := F)) ∈ (iaBundle E F).atlas.charts := mem_singleton _

theorem isChart_ch : (iaBundle E F).IsChart (ch (E := E) (F := F)) :=
  LocalBundle.isChart_chart hU lmPt

theorem ch_source : (ch (E := E) (F := F)).φ.source = univ := rfl

theorem memCh (y : Xb E) : y ∈ (ch (E := E) (F := F)).φ.source := by
  rw [ch_source]
  exact mem_univ y

example : (ch (E := E) (F := F)).φ.model.E = E := rfl
example : (ch (E := E) (F := F)).F = F := rfl

theorem hch : ∃ c ∈ (iaBundle E F).atlas.charts, c.φ.source = univ :=
  ⟨ch, ch_mem, ch_source⟩

/-- `E₀` is tame. -/
theorem isTame_base : (LocalBundle.basePolyfold (hU (E := E)) lmPt).IsTame :=
  (LocalBundle.basePolyfold (hU (E := E)) lmPt).isTame_of_forall_exists_chart fun _ =>
    ⟨retractChart hU.isScRetract lmPt, isChart_retractChart hU.isScRetract lmPt, mem_univ _,
      ⟨ScRetraction.id hU, image_id _, ScRetraction.id_isTame hU⟩⟩

/-- `E₀ ◁ F` has sc⁺-sections through its smooth points. -/
theorem hsec : (iaBundle E F).HasScPlusSectionsThrough :=
  StrongBundle.hasScPlusSectionsThrough_of_chart ch_mem ch_source

/-- Every chart of the atlas is the one chart. -/
theorem eq_ch_of_mem {c} (hc : c ∈ (iaBundle E F).atlas.charts) : c = ch :=
  mem_singleton_iff.1 hc

theorem orChart_eq (x : (univ : Set (E 0))) : orChart (iaBundle E F) x = ch :=
  eq_ch_of_mem ((iaBundle E F).exists_chart_mem x).choose_spec.1

/-! ### Chart points of the one chart -/

/-- Two chart points at `x` in the one chart are equal. -/
theorem chartPoint_eq {x : (univ : Set (E 0))} (p p' : ChartPoint (iaBundle E F) x)
    (hp : p.c = ch) (hp' : p'.c = ch) : p = p' := by
  obtain ⟨c, hc, hx, z, hz⟩ := p
  obtain ⟨c', hc', hx', z', hz'⟩ := p'
  dsimp only at hp hp'
  subst hp hp'
  have : z = z' := (ScScale.toBase_injective _ 1) (hz.trans hz'.symm)
  subst this
  rfl

/-- A property of orientations read at a chart point is carried by `orTransfer` to an equal chart
point. -/
theorem orTransfer_of_eq {f : Xb E → Xb E × F 0}
    (hf : (iaBundle E F).IsScFredholmSection f) {x : (univ : Set (E 0))}
    (hs : x ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    {p p' : ChartPoint (iaBundle E F) x} (h : p = p') (Q : ∀ q : ChartPoint (iaBundle E F) x,
      q.Or f hf → Prop) (o : p.Or f hf) : Q p o ↔ Q p' (p.orTransfer p' hf hs o) := by
  subst h
  rw [ChartPoint.orTransfer_self]
  rfl

/-! ### Constant sections and the section `x ↦ (x, T₀ x)` -/

/-- The constant section `x ↦ (x, v)`. -/
abbrev cst (v : F 0) : Xb E → Xb E × F 0 := LocalBundle.sec fun _ => v

/-- **The constant section through a smooth point is an sc⁺-section.** -/
theorem isScPlusSection_cst {v : F 0} (hv : v ∈ F.smooth) :
    (iaBundle E F).IsScPlusSection (cst (E := E) v) := by
  classical
  refine ⟨LocalBundle.isSection_sec _, ?_⟩
  intro c hc
  obtain rfl : c = ch := mem_singleton_iff.1 hc
  have hv1 : v ∈ range (F.toBase 1) := (F.mem_smooth_iff.1 hv) 1
  refine ⟨fun x _ => hv1, ?_⟩
  have hdom := (hU (E := E)).isScDomain
  have hrep : ∀ u : E 0, StrongBundle.localRepOne (ch (E := E) (F := F)) (cst v) u =
      (u, Function.invFun (F.toBase 1) v) := by
    intro u
    have h1 : ((LocalBundle.baseChart (hU (E := E)) lmPt).toPartialEquiv.symm u : E 0) = u :=
      (LocalBundle.baseChart (hU (E := E)) lmPt).toPartialEquiv.right_inv (mem_univ u)
    exact Prod.ext h1 rfl
  refine (isScSmoothRetractMap_iff_exists (hU (E := E)).isScRetract).2
    ⟨fun u _ => ?_, ScRetraction.id hU, image_id _, ?_⟩
  · change (_, _) ∈ (ch (E := E) (F := F)).R '' ((ch (E := E) (F := F)).U ×ˢ univ)
    exact ⟨_, ⟨mem_univ _, mem_univ _⟩, rfl⟩
  · have hc2 : IsScSmooth (E := E) (F := F.shift) (univ : Set (E 0))
        (fun _ => Function.invFun (F.toBase 1) v) :=
      isScSmooth_const_of_smooth hdom (by rw [Function.invFun_eq hv1]; exact hv)
    exact (IsScSmooth.scPair hdom (isScSmooth_id hdom) hc2).congr hdom
      fun u _ => (hrep u).symm

theorem principal_sec (k : E 0 → F 0) (u : E 0) :
    (ch (E := E) (F := F)).principal (LocalBundle.sec (U := univ) k) u = k u := by
  change k ((ch (E := E) (F := F)).φ.symm u : E 0) = k u
  rw [show ((ch (E := E) (F := F)).φ.symm u : E 0) = u from
    (ch (E := E) (F := F)).φ.apply_symm_apply (mem_univ u)]

/-- In the one chart the principal part of `x ↦ (x, k(x) + v)` is `u ↦ k(u) + v`. -/
theorem principal_sec_add_cst (k : E 0 → F 0) (v : F 0) (u : E 0) :
    (ch (E := E) (F := F)).principal (sectionAdd (LocalBundle.proj (E := E) (U := univ) (F := F))
      (LocalBundle.sec k) (cst v)) u = k u + v := by
  rw [(ch (E := E) (F := F)).principal_sectionAdd (LocalBundle.isSection_sec _)
    (LocalBundle.isSection_sec _) (mem_univ u), principal_sec, principal_sec]
  rfl

/-! ### The linearization of `x ↦ (x, T₀ x)` in the one chart -/

theorem r_ch : r (ch (E := E) (F := F)).R = id := funext fun _ => rfl

/-- `T_zO = E₀` in the one chart. -/
theorem mem_T_ch {x : Xb E} (hx : x ∈ (ch (E := E) (F := F)).φ.source) (z : (ch (E := E)
    (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ x) (v : E 0) :
    v ∈ (chartPt ch isChart_ch hx z hz).T := by
  have hdom := (hU (E := E)).isScDomain
  have hzU : z ∈ E.lvlSet (univ : Set (E 0)) 1 := mem_univ _
  have hDr : scDeriv (ch (E := E) (F := F)).U (r (ch (E := E) (F := F)).R) z =
      ContinuousLinearMap.id ℝ (E 0) := by
    rw [r_ch]
    exact scDeriv_eq_of_hasFDerivAt hU (isScSmooth_id hdom 1).isSc1 hzU (hasFDerivAt_id _)
  exact ⟨v, by rw [hDr]; rfl⟩

variable (T : ScOperator E F)

/-- **In the one chart, the linearization of `x ↦ (x, T₀ x + v)` at every point is `T₀`.** -/
theorem linAt_ch {v : F 0} (hv : v ∈ F.smooth) (z : (ch (E := E) (F := F)).φ.model.E 1) (w) :
    linAt (ch (E := E) (F := F)).U (ch (E := E) (F := F)).R ((ch (E := E) (F := F)).principal
      (sectionAdd (LocalBundle.proj (E := E) (U := univ) (F := F)) (LocalBundle.sec (T 0))
        (cst v))) z w = T 0 (w : (ch (E := E) (F := F)).φ.model.E 0) := by
  have hdom := (hU (E := E)).isScDomain
  have hzU : z ∈ E.lvlSet (univ : Set (E 0)) 1 := mem_univ _
  have hg : (ch (E := E) (F := F)).principal (sectionAdd (LocalBundle.proj (E := E) (U := univ)
      (F := F)) (LocalBundle.sec (T 0)) (cst v)) ∘ r (ch (E := E) (F := F)).R =
      fun u => T 0 u + v := by
    rw [r_ch]
    funext u
    exact principal_sec_add_cst (T 0) v u
  have hsm : IsScSmooth (univ : Set (E 0)) fun u => T 0 u + v :=
    IsScSmooth.add hdom (T.isScSmooth hdom) (isScSmooth_const_of_mem_smooth hdom hv)
  have key : scDeriv (ch (E := E) (F := F)).U ((ch (E := E) (F := F)).principal (sectionAdd
      (LocalBundle.proj (E := E) (U := univ) (F := F)) (LocalBundle.sec (T 0)) (cst v)) ∘
        r (ch (E := E) (F := F)).R) z = T 0 := by
    have h := scDeriv_eq_of_hasFDerivAt hU (hsm 1).isSc1 hzU ((T 0).hasFDerivAt.add_const v)
    rw [← hg] at h
    exact h
  rw [linAt_apply]
  exact congrArg (fun D : (ch (E := E) (F := F)).φ.model.E 0 →L[ℝ] (ch (E := E) (F := F)).F 0 =>
    D (w : (ch (E := E) (F := F)).φ.model.E 0)) key

/-- `T₀` maps smooth points to smooth points. -/
theorem map_smooth {x : E 0} (hx : x ∈ E.smooth) : T 0 x ∈ F.smooth :=
  F.mem_smooth_iff.2 fun m => by
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hx m
    exact ⟨T m y, by rw [T.toBase_comm, hy]⟩

/-- `(x, T₀ x + v) = 0` iff `T₀ x + v = 0`. -/
theorem isZeroAt_cst_iff (v : F 0) (x : Xb E) :
    IsZeroAt (LocalBundle.proj (E := E) (U := univ) (F := F))
      (sectionAdd (LocalBundle.proj (E := E) (U := univ) (F := F)) (LocalBundle.sec (T 0))
        (cst v)) x ↔ T 0 x + v = 0 := by
  rw [(ch (E := E) (F := F)).isZeroAt_iff ((LocalBundle.isSection_sec _).sectionAdd
    (LocalBundle.isSection_sec _)) (mem_univ x)]
  exact Iff.of_eq (congrArg (· = 0) (principal_sec_add_cst (T 0) v _))

theorem isZeroAt_cst_neg (x : Xb E) :
    IsZeroAt (LocalBundle.proj (E := E) (U := univ) (F := F))
      (sectionAdd (LocalBundle.proj (E := E) (U := univ) (F := F)) (LocalBundle.sec (T 0))
        (cst (-(T 0 x)))) x :=
  (isZeroAt_cst_iff T _ x).2 (add_neg_cancel _)

/-! ### The straight segment and the constant sections along it -/

/-- The segment `t ↦ x₀ + t (x₁ − x₀)`. -/
def seg (x₀ x₁ : E 0) (q : Fin 1 → ℝ) : Xb E := ⟨x₀ + q 0 • (x₁ - x₀), mem_univ _⟩

theorem coe_seg (x₀ x₁ : E 0) (q : Fin 1 → ℝ) : (seg x₀ x₁ q : E 0) = x₀ + q 0 • (x₁ - x₀) := rfl

theorem seg_zero (x₀ x₁ : E 0) : (seg x₀ x₁ (pt1 0) : E 0) = x₀ := by
  simp [coe_seg, pt1]

theorem seg_one (x₀ x₁ : E 0) : (seg x₀ x₁ (pt1 1) : E 0) = x₁ := by
  simp [coe_seg, pt1]

/-- **The segment between two smooth points is an sc-smooth path.** -/
theorem isScSmoothMap_seg {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) :
    (rnPolyfold 1).IsScSmoothMap (LocalBundle.basePolyfold (hU (E := E)) lmPt) (seg x₀ x₁) := by
  refine (Examples.OrbifoldSquareInf.isScSmoothMap_rn_base_iff hU lmPt).2 ?_
  have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
  have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ fun q : Fin 1 → ℝ => q 0 :=
    Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff (contDiff_apply ℝ ℝ 0)
  have hsub : x₁ - x₀ ∈ E.smooth := E.smooth.sub_mem h₁ h₀
  exact IsScSmooth.add hd (isScSmooth_const_of_mem_smooth hd h₀)
    (IsScSmooth.smul hd hq (isScSmooth_const_of_mem_smooth hd hsub))

/-- The values `−T₀ x₀`, `−T₀(x₁ − x₀)`. -/
def segVal (x₀ x₁ : E 0) : Fin 2 → F 0 := ![-(T 0 x₀), -(T 0 (x₁ - x₀))]

theorem segVal_smooth {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) (i : Fin 2) :
    segVal T x₀ x₁ i ∈ F.smooth := by
  fin_cases i
  · exact (F.smooth).neg_mem (map_smooth T h₀)
  · exact (F.smooth).neg_mem (map_smooth T (E.smooth.sub_mem h₁ h₀))

/-- The two constant sections `x ↦ (x, −T₀ x₀)`, `x ↦ (x, −T₀(x₁ − x₀))`. -/
def segSec (x₀ x₁ : E 0) (i : Fin 2) : Xb E → Xb E × F 0 := cst (segVal T x₀ x₁ i)

theorem isSection_segSec (x₀ x₁ : E 0) (i : Fin 2) :
    IsSection (LocalBundle.proj (E := E) (U := univ) (F := F)) (segSec T x₀ x₁ i) :=
  LocalBundle.isSection_sec _

theorem isScPlusSection_segSec {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) (i : Fin 2) :
    (iaBundle E F).IsScPlusSection (segSec T x₀ x₁ i) :=
  isScPlusSection_cst (segVal_smooth T h₀ h₁ i)

/-- The coefficients `t ↦ (1, t)`. -/
def segCoef (q : Fin 1 → ℝ) : Fin 2 → ℝ := ![1, q 0]

theorem contDiff_segCoef : ContDiff ℝ ∞ segCoef := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ 0

/-- **The section `(t, x) ↦ (x, −T₀(x₀ + t(x₁ − x₀)))` of the pull-back bundle over `ℝ × E₀`.** -/
def segFam (x₀ x₁ : E 0) :
    (Fin 1 → ℝ) × Xb E → pullbackSpace (LocalBundle.proj (E := E) (U := univ) (F := F))
      (Prod.snd : (Fin 1 → ℝ) × Xb E → Xb E) :=
  reparamSection segCoef (paramComb (segSec T x₀ x₁) (isSection_segSec T x₀ x₁))
    (isSection_pullbackLift _)

/-- **The slices of `segFam` are the constant sections `x ↦ (x, −T₀ γ(t))`.** -/
theorem pullbackSlice_segFam (x₀ x₁ : E 0) (q : Fin 1 → ℝ) :
    pullbackSlice (segFam T x₀ x₁) q = cst (-(T 0 (seg x₀ x₁ q : E 0))) := by
  funext x
  set w := fiberComb (segSec T x₀ x₁) (isSection_segSec T x₀ x₁) (segCoef q, x)
    with hw
  change (w : Xb E × F 0) = (x, -(T 0 (seg x₀ x₁ q : E 0)))
  have hx : (w : Xb E × F 0).1 = x := w.2
  have h2 : (LocalBundle.fibEquiv x) w = -(T 0 (seg x₀ x₁ q : E 0)) := by
    let Lx : (LocalBundle.proj (E := E) (U := univ) (F := F) ⁻¹' {x}) →ₗ[ℝ] F 0 :=
      IsLinearMap.mk' _ (LocalBundle.isLinearMap_fibEquiv x)
    have hL : (LocalBundle.fibEquiv x) w = Lx w := rfl
    rw [hL, hw, fiberComb, map_sum]
    simp only [map_smul, Fin.sum_univ_two]
    change segCoef q 0 • segVal T x₀ x₁ 0 + segCoef q 1 • segVal T x₀ x₁ 1 = _
    simp only [segCoef, segVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, coe_seg, map_add, map_smul, neg_add, smul_neg]
  exact Prod.ext hx h2

/-! ### The kernel `ker T₀` and the orientations read through it -/

/-- `ker T₀ ⊆ E₀`. -/
abbrev kerT : Submodule ℝ ((ch (E := E) (F := F)).φ.model.E 0) :=
  LinearMap.ker ((T 0 : E 0 →L[ℝ] F 0) : E 0 →ₗ[ℝ] F 0)

/-- **A linearization with the values of `T₀` is onto with kernel `ker T₀`**, at every chart
point of the one chart, for `T₀` onto. -/
theorem stab_spec (hTs : Surjective (T 0)) {x : Xb E} (hx : x ∈ (ch (E := E) (F := F)).φ.source)
    (z : (ch (E := E) (F := F)).φ.model.E 1) (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z =
        (ch (E := E) (F := F)).φ x)
    (L : ↥(chartPt ch isChart_ch hx z hz).T →L[ℝ] ↥(chartPt ch isChart_ch hx z hz).K)
    (hL : ∀ w, (L w : (ch (E := E) (F := F)).F 0) =
      T 0 (w : (ch (E := E) (F := F)).φ.model.E 0)) :
    Surjective L ∧ (LinearMap.ker (L : ↥(chartPt ch isChart_ch hx z hz).T →ₗ[ℝ]
      ↥(chartPt ch isChart_ch hx z hz).K)).map
      ((chartPt ch isChart_ch hx z hz).T.subtypeL : ↥(chartPt ch isChart_ch hx z hz).T →ₗ[ℝ]
        (ch (E := E) (F := F)).φ.model.E 0) = kerT T := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hTs (k : (ch (E := E) (F := F)).F 0)
    exact ⟨⟨u, mem_T_ch hx z hz u⟩, Subtype.ext ((hL _).trans hu)⟩
  · ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : ((L w : _) : (ch (E := E) (F := F)).F 0) = 0 := congrArg Subtype.val hw
      rw [hL] at h
      exact h
    · intro hv
      exact ⟨⟨v, mem_T_ch hx z hz v⟩, Subtype.ext ((hL _).trans hv), rfl⟩

theorem negT_smooth {y : Xb E}
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet) :
    -(T 0 (y : E 0)) ∈ F.smooth :=
  F.smooth.neg_mem (map_smooth T ((LocalBundle.mem_smoothSet_iff hU lmPt).1 hs))

variable (hf : (iaBundle E F).IsScFredholmSection (LocalBundle.sec (T 0)))
  (hTs : Surjective (T 0))

/-- The linearization `(f − f(y))'(y)` read at a chart point of the one chart. -/
abbrev linθ {y : Xb E} (hy : y ∈ (ch (E := E) (F := F)).φ.source) (z : (ch (E := E)
    (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ y)
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet) :=
  (chartPt ch isChart_ch hy z hz).stabT hf (isScPlusSection_cst (negT_smooth T hs))
    (isZeroAt_cst_neg T y)

theorem coe_linθ {y : Xb E} (hy : y ∈ (ch (E := E) (F := F)).φ.source) (z : (ch (E := E)
    (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ y)
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet) (w) :
    (linθ T hf hy z hz hs w : (ch (E := E) (F := F)).F 0) =
      T 0 (w : (ch (E := E) (F := F)).φ.model.E 0) := by
  rw [ChartPoint.coe_stabT]
  exact linAt_ch T (negT_smooth T hs) z _

/-- **The orientation of `DET(f, y)` through a ray `θ` of `Λ^max ker T₀`** (2021 pp. 701–702:
`Λ^max ker L ≅ det L` for `L` onto), read at a chart point of the one chart. -/
def orθ (θ : Module.Ray ℝ (maxPow (kerT T))) {y : Xb E}
    (hy : y ∈ (ch (E := E) (F := F)).φ.source) (z : (ch (E := E) (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ y)
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet) :
    (chartPt ch isChart_ch hy z hz).Or (LocalBundle.sec (T 0)) hf :=
  ((chartPt ch isChart_ch hy z hz).orKerEquiv hf
    ((chartPt ch isChart_ch hy z hz).stabT_mem_linSet hf _ _ hs)
    (stab_spec T hTs hy z hz _ (coe_linθ T hf hy z hz hs)).1
    (stab_spec T hTs hy z hz _ (coe_linθ T hf hy z hz hs)).2).symm θ

/-- **`orθ θ` induces `θ` on `ker T₀` through every linearization with the values of `T₀`.** -/
theorem orKer_orθ (θ : Module.Ray ℝ (maxPow (kerT T))) {y : Xb E}
    (hy : y ∈ (ch (E := E) (F := F)).φ.source) (z : (ch (E := E) (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ y)
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    {L : ↥(chartPt ch isChart_ch hy z hz).T →L[ℝ] ↥(chartPt ch isChart_ch hy z hz).K}
    (hLm : L ∈ (chartPt ch isChart_ch hy z hz).linSet (LocalBundle.sec (T 0)))
    (hL : ∀ w, (L w : (ch (E := E) (F := F)).F 0) =
      T 0 (w : (ch (E := E) (F := F)).φ.model.E 0))
    (hLs : Surjective L)
    (hN : (LinearMap.ker (L : ↥(chartPt ch isChart_ch hy z hz).T →ₗ[ℝ]
      ↥(chartPt ch isChart_ch hy z hz).K)).map
      ((chartPt ch isChart_ch hy z hz).T.subtypeL : ↥(chartPt ch isChart_ch hy z hz).T →ₗ[ℝ]
        (ch (E := E) (F := F)).φ.model.E 0) = kerT T) :
    (chartPt ch isChart_ch hy z hz).orKer (orθ T hf hTs θ hy z hz hs) hLm hLs hN = θ := by
  have hLe : L = linθ T hf hy z hz hs :=
    ContinuousLinearMap.ext fun w => Subtype.ext ((hL w).trans (coe_linθ T hf hy z hz hs w).symm)
  subst hLe
  exact ((chartPt ch isChart_ch hy z hz).orKerEquiv hf hLm hLs hN).apply_symm_apply θ

include hf hTs in
/-- `ker T₀` is finite-dimensional. -/
theorem finiteDimensional_kerT : FiniteDimensional ℝ (kerT T) := by
  have hs : (⟨0, mem_univ _⟩ : Xb E) ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet :=
    (LocalBundle.mem_smoothSet_iff hU lmPt).2 E.smooth.zero_mem
  obtain ⟨z, hz⟩ := exists_lift_of_smooth (ch (E := E) (F := F)) (memCh _) hs
  exact (chartPt ch isChart_ch (memCh _) z hz).finiteDimensional_of_mem_linSet hf
    ((chartPt ch isChart_ch (memCh _) z hz).stabT_mem_linSet hf _ _ hs)
    (stab_spec T hTs (memCh _) z hz _ (coe_linθ T hf (memCh _) z hz hs)).2

/-! ### Stabilized kernels along the segment -/

instance (n : ℕ) : ParacompactSpace ((Fin n → ℝ) × Xb E) := inferInstance

instance (n : ℕ) : ParacompactSpace (pullbackSpace (LocalBundle.proj (E := E) (U := univ) (F := F))
    (Prod.snd : (Fin n → ℝ) × Xb E → Xb E)) :=
  paracompactSpace_rn_pullback (iaBundle E F) n

instance (k n : ℕ) : ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × Xb E)) := inferInstance

instance (k n : ℕ) : ParacompactSpace (pullbackSpace
    (pullbackProj (LocalBundle.proj (E := E) (U := univ) (F := F))
      (Prod.snd : (Fin n → ℝ) × Xb E → Xb E))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × Xb E) → (Fin n → ℝ) × Xb E)) :=
  paracompactSpace_rn_rn_pullback (iaBundle E F) k n

omit hf hTs in
/-- **`segFam` is an sc⁺-section of the pull-back bundle.** -/
theorem isScPlusSection_segFam {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) :
    ((iaBundle E F).pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1)
      (LocalBundle.basePolyfold (hU (E := E)) lmPt))).IsScPlusSection (segFam T x₀ x₁) :=
  (StrongBundle.isScPlusSection_paramComb (B := iaBundle E F)
    (isScPlusSection_segSec T h₀ h₁)).reparamSmooth contDiff_segCoef

/-- `ker T₀ × {0} ⊆ E₀ × ℝ⁰`. -/
abbrev L0 : Submodule ℝ ((ch (E := E) (F := F)).φ.model.E 0 × (Fin 0 → ℝ)) :=
  (kerT T).map (ContinuousLinearMap.inl ℝ ((ch (E := E) (F := F)).φ.model.E 0) (Fin 0 → ℝ) :
    (ch (E := E) (F := F)).φ.model.E 0 →ₗ[ℝ] (ch (E := E) (F := F)).φ.model.E 0 × (Fin 0 → ℝ))

/-- The constant family `ker T₀ × {0}` over `[0, 1]`. -/
def segΛ [FiniteDimensional ℝ (kerT T)] :
    SubspaceFamily (Icc (0 : Fin 1 → ℝ) 1) ((ch (E := E) (F := F)).φ.model.E 0 × (Fin 0 → ℝ)) :=
  (SubspaceFamily.constUnit (L0 T)).comp (ContinuousMap.const _ PUnit.unit)

/-- No stabilizing sections. -/
abbrev noSec : Fin 0 → (Fin 1 → ℝ) × Xb E →
    pullbackSpace (LocalBundle.proj (E := E) (U := univ) (F := F))
      (Prod.snd : (Fin 1 → ℝ) × Xb E → Xb E) := fun i => Fin.elim0 i

include hTs in
/-- **The slices of `segFam` along the segment have the stabilized kernels `ker T₀ × {0}`.** -/
theorem isStabKernels_seg [hK : FiniteDimensional ℝ (kerT T)] {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth)
    (h₁ : x₁ ∈ E.smooth) :
    IsStabKernels (LocalBundle.sec (T 0)) (ch (E := E) (F := F)) isChart_ch
      (fun q : Icc (0 : Fin 1 → ℝ) 1 => seg x₀ x₁ q) (fun _ => memCh _)
      (fun q => pullbackSlice (segFam T x₀ x₁) q) (fun i q => pullbackSlice (noSec i) q)
      (@segΛ E F T hK) where
  isScPlusSection q := (isScPlusSection_segFam T h₀ h₁).pullbackSlice q
  zero q := by
    rw [pullbackSlice_segFam]
    exact isZeroAt_cst_neg T _
  isSection i _ := i.elim0
  exists_lift q := exists_lift_of_smooth _ (memCh _)
    (mem_smoothSet_of_isScSmoothMap (isScSmoothMap_seg h₀ h₁) q)
  spec q x hq hxc z hz L hL φ _ := by
    subst hq
    have hsm : -(T 0 (seg x₀ x₁ q : E 0)) ∈ F.smooth :=
      negT_smooth T (mem_smoothSet_of_isScSmoothMap (isScSmoothMap_seg h₀ h₁) q)
    have hL' : ∀ w, (L w : (ch (E := E) (F := F)).F 0) =
        T 0 (w : (ch (E := E) (F := F)).φ.model.E 0) := fun w => by
      rw [hL w, pullbackSlice_segFam]
      exact linAt_ch T hsm z _
    obtain ⟨hLs, hN⟩ := stab_spec T hTs hxc z hz L hL'
    refine ⟨fun w => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hLs w
      exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero, hv]⟩
    · rw [map_ker_coprod_fin_zero, hN]
      rfl

include hTs in
/-- **`orθ θ` read in `λ(ker T₀ × {0})` is `θ`**, at every point of the segment. -/
theorem orRay_orθ [hK : FiniteDimensional ℝ (kerT T)] (θ : Module.Ray ℝ (maxPow (kerT T)))
    {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) (q : Icc (0 : Fin 1 → ℝ) 1)
    {y : Xb E} (hq : seg x₀ x₁ q = y)
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    (z : (ch (E := E) (F := F)).φ.model.E 1)
    (hz : (ch (E := E) (F := F)).φ.model.E.toBase 1 z = (ch (E := E) (F := F)).φ y) :
    (isStabKernels_seg T hTs h₀ h₁).orRay hf q hq hs z hz (orθ T hf hTs θ (memCh y) z hz hs) =
      Module.Ray.map (maxPowEquiv (inlEquiv (L := (@segΛ E F T hK).L q) rfl)) θ := by
  subst hq
  have hΛ := isStabKernels_seg T hTs h₀ h₁
  let p := chartPt (ch (E := E) (F := F)) isChart_ch (memCh (seg x₀ x₁ q)) z hz
  have h0' := hΛ.zero q
  have hTm := p.stabT_mem_linSet hf (hΛ.isScPlusSection q) h0' hs
  have hsq := hΛ.spec q rfl (memCh _) z hz (p.stabT hf (hΛ.isScPlusSection q) h0')
    (fun _ => rfl) (p.stabPhi (fun i => pullbackSlice (noSec i) q) (fun i => hΛ.isSection i q))
    (fun μ => ChartPoint.coe_stabPhi _ _ _ μ)
  have hsm := negT_smooth T hs
  have hval : ∀ w, (p.stabT hf (hΛ.isScPlusSection q) h0' w : (ch (E := E) (F := F)).F 0) =
      T 0 (w : (ch (E := E) (F := F)).φ.model.E 0) := fun w => by
    rw [ChartPoint.coe_stabT, pullbackSlice_segFam]
    exact linAt_ch T hsm z _
  have hss := stab_spec T hTs (memCh (seg x₀ x₁ q)) z hz
    (p.stabT hf (hΛ.isScPlusSection q) h0') hval
  have : FiniteDimensional ℝ ((@segΛ E F T hK).L q) := (@segΛ E F T hK).finiteDimensional q
  let o := orθ T hf hTs θ (memCh (seg x₀ x₁ q)) z hz hs
  have h1 : hΛ.orRay hf q rfl hs z hz =
      ((ChartPoint.orEquivRay _ hf hTm).trans (MulAction.toPerm (stabSign
        (p.stabT hf (hΛ.isScPlusSection q) h0')))).trans
      (stabRayEquiv (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hsq.1
        (kerEquivMap p.T.subtypeL Subtype.val_injective hsq.2)) := rfl
  have h2 := stabRayEquiv_eq_surjRay (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hss.1 hsq.1
    p.T.subtypeL Subtype.val_injective hsq.2 hss.2 (inlEquiv (L := (@segΛ E F T hK).L q) rfl)
    (fun _ => rfl) (p.orEquivRay hf hTm o)
  have h3 : hΛ.orRay hf q rfl hs z hz o = Module.Ray.map
      (maxPowEquiv (inlEquiv (L := (@segΛ E F T hK).L q) rfl)) (p.orKer o hTm hss.1 hss.2) := by
    refine (DFunLike.congr_fun h1 o).trans ?_
    refine (Equiv.trans_apply _ _ o).trans ?_
    refine (congrArg _ (Equiv.trans_apply _ _ o)).trans ?_
    refine (congrArg _ (MulAction.toPerm_apply _ _)).trans ?_
    exact h2
  exact h3.trans (orKer_orθ T hf hTs θ _ z hz hs hTm hval hss.1 hss.2 ▸ rfl)

include hTs in
/-- **The push-forward along the segment carries `orθ θ` to `orθ θ`** (`push_eq_orRay`; the
continuation in the constant family `ker T₀ × {0}` is the identity). -/
theorem push_orθ [hK : FiniteDimensional ℝ (kerT T)] (θ : Module.Ray ℝ (maxPow (kerT T)))
    {x₀ x₁ : E 0} (h₀ : x₀ ∈ E.smooth) (h₁ : x₁ ∈ E.smooth) (a b : Icc (0 : Fin 1 → ℝ) 1)
    {y₀ y₁ : Xb E} (ha : seg x₀ x₁ a = y₀) (hb : seg x₀ x₁ b = y₁)
    (hs₀ : y₀ ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    (hs₁ : y₁ ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    (z₀ : (ch (E := E) (F := F)).φ.model.E 1)
    (hz₀ : (ch (E := E) (F := F)).φ.model.E.toBase 1 z₀ = (ch (E := E) (F := F)).φ y₀)
    (z₁ : (ch (E := E) (F := F)).φ.model.E 1)
    (hz₁ : (ch (E := E) (F := F)).φ.model.E.toBase 1 z₁ = (ch (E := E) (F := F)).φ y₁) :
    (isStabKernels_seg T hTs h₀ h₁).push hf a b ha hb hs₀ hs₁ z₀ hz₀ z₁ hz₁
      (orθ T hf hTs θ (memCh y₀) z₀ hz₀ hs₀) = orθ T hf hTs θ (memCh y₁) z₁ hz₁ hs₁ := by
  rw [IsStabKernels.push_eq_orRay]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  rw [SubspaceFamily.contEquiv_apply]
  rw [orRay_orθ T hf hTs θ h₀ h₁ a ha hs₀ z₀ hz₀]
  refine Eq.trans ?_ (orRay_orθ T hf hTs θ h₀ h₁ b hb hs₁ z₁ hz₁).symm
  exact (SubspaceFamily.cont_comp _ _ a b _).trans (SubspaceFamily.cont_self _ _ _)

/-! ### The orientation `y ↦ o_θ(y)` and Definition 6.6.16 -/

/-- **The orientation `o_θ` of `x ↦ (x, T₀ x)`**: at each smooth point `y`, the orientation of
`DET(f, y)` which induces `θ` on `ker (f − f(y))'(y) = ker T₀` (2021 pp. 701–702). -/
def orientθ (θ : Module.Ray ℝ (maxPow (kerT T))) :
    ∀ y (hy : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet),
      Orx (B := iaBundle E F) (LocalBundle.sec (T 0)) hf y hy :=
  fun y hs => (toChartOr hf hs (ch (E := E) (F := F)) isChart_ch (memCh y)).symm
    (orθ T hf hTs θ (memCh y) (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y) hs).choose
      (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y) hs).choose_spec hs)

theorem toChartOr_orientθ (θ : Module.Ray ℝ (maxPow (kerT T))) {y : Xb E}
    (hs : y ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet)
    {c : StrongBundleChart (LocalBundle.basePolyfold (hU (E := E)) lmPt)
      (LocalBundle.proj (E := E) (U := univ) (F := F))} (hc : (iaBundle E F).IsChart c)
    (hyc : y ∈ c.φ.source) :
    toChartOr hf hs c hc hyc (orientθ T hf hTs θ y hs) =
      (chartPtOf ch isChart_ch (memCh y) hs).orTransfer (chartPtOf c hc hyc hs) hf hs
        (orθ T hf hTs θ (memCh y) (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y) hs).choose
          (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y) hs).choose_spec hs) := by
  rw [toChartOr_eq_orTransfer hf hs _ isChart_ch hc (memCh y) hyc, orientθ]
  exact congrArg _ ((toChartOr hf hs (ch (E := E) (F := F)) isChart_ch
      (memCh y)).apply_symm_apply _)

/-- The segment between two points of a ball stays in the ball. -/
theorem seg_mem_ball {x y₁ y₂ : Xb E} {ε : ℝ} (h₁ : y₁ ∈ Metric.ball x ε)
    (h₂ : y₂ ∈ Metric.ball x ε) {q : Fin 1 → ℝ} (hq : q ∈ Icc (0 : Fin 1 → ℝ) 1) :
    seg (y₁ : E 0) y₂ q ∈ Metric.ball x ε := by
  have h₁' : (y₁ : E 0) ∈ Metric.ball (x : E 0) ε := h₁
  have h₂' : (y₂ : E 0) ∈ Metric.ball (x : E 0) ε := h₂
  exact (convex_ball (x : E 0) ε).add_smul_sub_mem h₁' h₂' ⟨hq.1 0, hq.2 0⟩

omit hf in
/-- **Every smooth point has an orientable neighbourhood over which `o_θ` is a continuous
orientation** (Definition 6.6.15; the neighbourhood of Theorem 6.6.11 for the one chart, cut down
to a ball, where the straight segments give the push-forwards). -/
theorem exists_isContinuousOrientation
    (hft : (iaBundle E F).IsScFredholmSectionTame (LocalBundle.sec (T 0)))
    (θ : Module.Ray ℝ (maxPow (kerT T))) (x : Xb E)
    (hx : x ∈ (LocalBundle.basePolyfold (hU (E := E)) lmPt).smoothSet) :
    ∃ (c : StrongBundleChart (LocalBundle.basePolyfold (hU (E := E)) lmPt)
      (LocalBundle.proj (E := E) (U := univ) (F := F))) (hc : (iaBundle E F).IsChart c)
      (U V : Set (Xb E))
      (hN : IsOrientableNbhd (LocalBundle.sec (T 0)) hft.toIsScFredholmSection c hc U V x),
      IsContinuousOrientation (LocalBundle.sec (T 0)) hft.toIsScFredholmSection c hc
        hN.hasLocalPropagation.subset hN.subset
        (restrictOr (orientθ T hft.toIsScFredholmSection hTs θ) hN) := by
  have hf := hft.toIsScFredholmSection
  have := finiteDimensional_kerT T hf hTs
  obtain ⟨c, hc, U, hUo, hxU, hUp⟩ := theorem_6_6_11_of_chart isTame_base hch hft hx
  obtain ⟨V', hV'o, hxV', hV'U, hpath⟩ := exists_nhds_scPath hc hUo hUp.subset hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
  let hN : IsOrientableNbhd (LocalBundle.sec (T 0)) hf c hc U (V' ∩ Metric.ball x ε) x :=
    ⟨hUp, hUo, hV'o.inter Metric.isOpen_ball, inter_subset_left.trans hV'U,
      ⟨hxV', Metric.mem_ball_self hε⟩,
      fun y₁ hy₁ y₂ hy₂ hs₁ hs₂ => hpath y₁ hy₁.1 y₂ hy₂.1 hs₁ hs₂⟩
  refine ⟨c, hc, U, V' ∩ Metric.ball x ε, hN, ?_⟩
  intro γ hγs hγ y₁ y₂ hy₁ hy₂ hs₁ hs₂ h₀ h₁ e he
  have hE₁ : (y₁ : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hs₁
  have hE₂ : (y₂ : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hs₂
  have hσs := isScSmoothMap_seg hE₁ hE₂
  have hσ0 : seg (y₁ : E 0) y₂ (pt1 0) = y₁ := Subtype.ext (seg_zero _ _)
  have hσ1 : seg (y₁ : E 0) y₂ (pt1 1) = y₂ := Subtype.ext (seg_one _ _)
  have hσU : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, seg (y₁ : E 0) y₂ q ∈ U := fun q hq =>
    hball (seg_mem_ball hy₁.2 hy₂.2 hq)
  have hS := isScPlusSection_segFam T hE₁ hE₂
  -- the push-forward along the segment in the one chart
  have hpush : IsPush (LocalBundle.sec (T 0)) hf ch isChart_ch (seg (y₁ : E 0) y₂)
      (fun q _ => memCh _) hσ0 hσ1 (memCh y₁) (memCh y₂) hs₁ hs₂
      ((isStabKernels_seg T hTs hE₁ hE₂).push hf
        ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩
        ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩ hσ0 hσ1 hs₁ hs₂
        (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₁) hs₁).choose
        (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₁) hs₁).choose_spec
        (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₂) hs₂).choose
        (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₂) hs₂).choose_spec) := by
    refine ⟨segFam T y₁ y₂, hS, Eventually.of_forall fun q => ?_, 0, noSec,
      fun i => i.elim0, segΛ T, isStabKernels_seg T hTs hE₁ hE₂, rfl⟩
    rw [isZeroAt_pullback_iff_pullbackSlice ((isSection_pullbackLift _).sectionAdd hS.1),
      pullbackSlice_sectionAdd_paramLift hf.isScSmooth.1 hS.1, pullbackSlice_segFam]
    exact isZeroAt_cst_neg T _
  have hpush' := IsPush.transfer isChart_ch hc hσs (fun q _ => memCh _)
    (fun q hq => hUp.subset (hσU q hq)) hσ0 hσ1 (memCh y₁) (memCh y₂)
    (hUp.subset (hN.subset hy₁)) (hUp.subset (hN.subset hy₂)) hs₁ hs₂ hpush
  have heq := hUp.eq γ _ hγs hσs hγ hσU h₀ h₁ hσ0 hσ1 _ _ hs₁ hs₂ e _ he hpush'
  subst heq
  have k₁ := toChartOr_orientθ T hf hTs θ hs₁ hc (hUp.subset (hN.subset hy₁))
  have k₂ := toChartOr_orientθ T hf hTs θ hs₂ hc (hUp.subset (hN.subset hy₂))
  have kp := push_orθ T hf hTs θ hE₁ hE₂ ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩
    ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩ hσ0 hσ1 hs₁ hs₂
    (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₁) hs₁).choose
    (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₁) hs₁).choose_spec
    (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₂) hs₂).choose
    (exists_lift_of_smooth (ch (E := E) (F := F)) (memCh y₂) hs₂).choose_spec
  refine (congrArg _ k₁).trans (Eq.trans ?_ k₂.symm)
  exact congrArg ((chartPtOf ch isChart_ch (memCh y₂) hs₂).orTransfer
    (chartPtOf c hc (hUp.subset (hN.subset hy₂)) hs₂) hf hs₂)
    ((congrArg _ (Equiv.symm_apply_apply _ _)).trans kp)

/-- **`o_θ` is an orientation of `x ↦ (x, T₀ x)`** (Definition 6.6.16, 2021 p. 225), for `T`
sc-Fredholm with `T₀` onto (Theorem 6.6.17 through `isSectionOrientation_iff_of_chart`). -/
theorem isSectionOrientation_orientθ
    (hft : (iaBundle E F).IsScFredholmSectionTame (LocalBundle.sec (T 0)))
    (θ : Module.Ray ℝ (maxPow (kerT T))) :
    IsSectionOrientation (LocalBundle.sec (T 0)) hft.toIsScFredholmSection
      (orientθ T hft.toIsScFredholmSection hTs θ) :=
  (isSectionOrientation_iff_of_chart isTame_base hch hft hsec _).2 fun _ _ a =>
    orFunctorMapOfChart_apply_eq_of_local isTame_base hch hft hsec _
      (fun x hx => exists_isContinuousOrientation T hTs hft θ x hx) a

end TorusOrient

end GWMemoir
