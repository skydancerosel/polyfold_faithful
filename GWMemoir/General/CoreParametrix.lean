import GWMemoir.General.CoreParametrixAbstract
import GWMemoir.General.CoreParametrixSmall
import GWMemoir.General.GluedLinearAssembly
import GWMemoir.General.RegularityMaps

/-!
# The parametrix on the part of the surface away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5.  Let `T_p` be a family
of sc-operators from the sections along `u` to the forms along `u` which on the part `s < 7` of the
necks and off the necks is the derivative of the Cauchy–Riemann section, for the structure `j(v(p))`,
at the section `k(p)`.  Let `p₀` be a point for which `k(p₀)` is smooth off the nodal points; it may be
different from `0`, also at the nodal points, and `j(v(p₀))` may be different from `j`.  Then on every
level the family `T_p` has the parametrix required on the core, `CoreParametrix`.

* `contMDiffAt_of_classes`: a function of all classes is smooth.
* `eventually_deep`: the points near a point with `s > 6`.
* `isCoreSection_cut`: a section of all classes, multiplied with a cut-off function.
* **`IsCentre.IsCoreFamily`**: the two conditions on the family `T_p`.
* **`IsCentre.exists_coreParametrix`**: the theorem.

The conditions on `p₀` do not depend on the level: `k(p₀)` is of all classes, `Γ` and the derivative of
`exp` along the fibre are invertible at `t k(p₀)`, `0 ≤ t ≤ 1`; both hold if the values of `k(p₀)` are in
a neighbourhood of the zero section which is star-shaped in the fibres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}

/-! ## 1. Functions of all classes -/

/-- A family of linear maps is of class `C^n` if its values at the fixed vectors are. -/
private lemma contDiffAt_clm_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V → V →L[ℝ] E} {n : ℕ} {w : V} (h : ∀ v, ContDiffAt ℝ n (fun x => T x v) w) :
    ContDiffAt ℝ n T w := by
  set b := Module.finBasis ℝ V
  have e : T = fun x => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (T x (b i)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [e]
  refine ContDiffAt.sum fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ V E
    (LinearMap.toContinuousLinearMap (b.coord i))).contDiff.contDiffAt).comp w (h (b i))

/-- A map of class `H^{n + 2}` near a point is of class `C^n` there. -/
private lemma contDiffAt_of_class {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : (ℝ × ℝ) ≃L[ℝ] V) (n : ℕ) {g : V → E} {w : V} (hgc : ∀ᶠ x in 𝓝 w, ContinuousAt g x)
    (h : SobInvAt L (n + 2) g w) : ContDiffAt ℝ n g w := by
  have hon : ContinuousOn g {x | ContinuousAt g x} := fun x hx => ContinuousAt.continuousWithinAt hx
  induction n generalizing g with
  | zero => exact contDiffAt_zero.2 ⟨_, hgc, hon⟩
  | succ n ih =>
    have h1 : ContDiffAt ℝ 1 g w := areaH_contDiffAt_of_sobInvAt L (by omega) hgc hon h
    have h2 := h1.eventually (by simp)
    have h3 : ∀ v, ContDiffAt ℝ n (fun x => fderiv ℝ g x v) w := fun v => by
      have h4 : ∀ᶠ x in 𝓝 w, ContinuousAt (fun x => fderiv ℝ g x v) x := by
        filter_upwards [h2] with x hx
        exact ((hx.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
      exact ih h4 (g2b_fd (L := L) (k := n + 2) (by omega) (O := {x | ContinuousAt g x}) hgc hon h v)
        fun x hx => ContinuousAt.continuousWithinAt hx
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ g, ⟨_, h2, fun x hx =>
      (ContDiffAt.differentiableAt (n := 1) hx (by simp)).hasFDerivAt⟩, contDiffAt_clm_apply h3⟩

/-- **A function on a surface which is of class `H^k_loc` near a point for all `k` is smooth** there. -/
theorem contMDiffAt_of_classes {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {f : M → E} {x : M} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ k : ℕ, ∃ k' ≥ k, SobInvHloc k' f x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have h1 : ContDiffAt ℝ ∞ (f ∘ κ.symm) (κ x) := by
    refine contDiffAt_infty.2 fun n => ?_
    obtain ⟨k', hk, h2⟩ := h (n + 2)
    refine contDiffAt_of_class sobInv_LE2 n ?_ (p1wi_mono hk h2)
    have ht : Tendsto κ.symm (𝓝 (κ x)) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    filter_upwards [ht.eventually hf, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hy'
    exact hy.comp (continuousAt_extChartAt_symm'' hy')
  have h2 := h1.contMDiffAt.comp x (contMDiffAt_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  exact congrArg f (κ.left_inv hy).symm

/-! ## 2. The cut-off function `1 - τ` -/

/-- Near a point of a neck with `s > 6` there are only points with `s > 6` and the nodal point. -/
lemma eventually_deep {x : nodalPts X} {q : ℝ × ℝ} (hq : 6 < q.1) :
    ∀ᶠ z in 𝓝 (A.neckPt x q), z = x.1 ∨ ∃ p : ℝ × ℝ, 6 < p.1 ∧ z = A.neckPt x p := by
  have h0 : (0 : ℝ) ≤ q.1 := by linarith
  have hs := A.neckPt_mem (x := x) h0
  have h1 : A.neck x (A.neckPt x q) = expPolar q := (A.neck x).right_inv (A.mem_neck_target h0)
  have h2 : ‖A.neck x (A.neckPt x q)‖ < Real.exp (-(2 * Real.pi) * 6) := by
    rw [h1, norm_expPolar]
    refine Real.exp_lt_exp.2 ?_
    nlinarith [Real.pi_pos]
  filter_upwards [(A.neck x).open_source.mem_nhds hs,
    ((A.neck x).continuousAt hs).norm.eventually_lt_const h2] with z hz hz'
  by_cases hzx : z = x.1
  · exact Or.inl hzx
  · obtain ⟨p, hp, he, -⟩ := A.eq_neckPt hz hzx
    refine Or.inr ⟨p, ?_, hp.symm⟩
    rw [← he, norm_expPolar] at hz'
    have h3 := Real.exp_lt_exp.1 hz'
    nlinarith [Real.pi_pos]

lemma neckSum_deep (hD : A.DisjointNecks) {x : nodalPts X} {q : ℝ × ℝ} (hq : 6 < q.1) :
    ∀ᶠ z in 𝓝 (A.neckPt x q), A.neckSum (cutAt 5) z = 1 := by
  filter_upwards [eventually_deep (A := A) (x := x) hq] with z hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · exact neckSum_node hD theta5
  · rw [neckSum_pt hD theta5 (by linarith)]; exact cutAt_one (by linarith)

/-! ## 3. The section at which the operator is frozen -/

/-- A section of all classes, multiplied with a cut-off function with support off the nodal points. -/
theorem isCoreSection_cut {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ δ n)
    (h1 : ∀ n, δ n < 2 * Real.pi) {k : Section E X} (hk : ∀ n, SecClass (3 + n) (δ n) u k)
    (hO : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, vecAt u (t • k) y ∈ transportUnits L J ∧
      IsUnit (L.dex (u y) (t • k y))) {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hχn : ∀ y ∈ nodalPts X, y ∉ tsupport χ) :
    IsCoreSection J L u fun y => χ y • k y where
  smooth y := by
    refine ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _, ?_⟩
    have hs : ∀ᶠ z in 𝓝 y, u z ∈ (chartAt E (u y)).source :=
      eventually_source hu.continuous (mem_chart_source E _)
    by_cases hy : y ∈ nodalPts X
    · refine contMDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (hχn y hy)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz]
      exact (congrArg _ (zero_smul ℝ _)).trans (map_zero _)
    · have h2 : ∀ n z, z ∉ nodalPts X → u z ∈ (chartAt E (u y)).source →
          SobInvHloc (3 + n) (secRead u (chartAt E (u y)) k) z := fun n z hz hzs =>
        ((hk n).read (by omega) (MapClass.of_contMDiff hu (by omega) (h0 n) (h1 n))
          (chartAt_mem (u y)) hzs).off hz
      have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (secRead u (chartAt E (u y)) k) y := by
        refine contMDiffAt_of_classes ?_ fun n => ⟨3 + n, by omega, h2 n y hy (mem_chart_source E _)⟩
        filter_upwards [hs, (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hy] with z hz hzn
        exact SobInvHloc.continuousAt (h2 0 z hzn hz)
      exact ((hχ y).smul h3).congr_of_eventuallyEq
        (Eventually.of_forall fun z => map_smul (rd (chartAt E (u y)) (u z)) (χ z) (k z))
  units y := (hO y _ (hχI y)).1
  dex y := (hO y _ (hχI y)).2
  node y hy := by rw [image_eq_zero_of_notMem_tsupport (hχn y hy), zero_smul]

/-! ## 4. The theorem -/

namespace IsCentre

variable {δ : ℕ → ℝ} (h : IsCentre A δ) (n : ℕ) {J : AlmostComplexStructure E Q}
  {L : LocalAddition E Q} {P : Type*} [TopologicalSpace P] {p₀ : P}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {j : W → AlmostComplexStructure E2 X.S} {v : P → W} {k : P → h.sections n}
  {T : P → ScOperator h.sections (h.forms (ComplexAlong.of J h.smooth))}

variable (J L j v k T p₀) in
/-- **The conditions on the family `T_p`** near `p₀`: off the necks and on their part `s < 7` it is the
derivative of the Cauchy–Riemann section for the structure `j(v(p))` at the section `k(p)`; and
`T_p ζ` vanishes on the part `s > 6` of the necks if `ζ` vanishes there. -/
structure IsCoreFamily : Prop where
  core : ∀ᶠ p in 𝓝 p₀, ∀ (ζ : h.sections 0) (y : X.S),
    (A.OffNecks y ∨ ∃ x q, 0 < q.1 ∧ q.1 < 7 ∧ y = A.neckPt x q) →
      h.form (ComplexAlong.of J h.smooth) (T p 0 ζ) y =
        crDer u J L (j (v p)) (h.secL n (k p)) (h.sec ζ) y
  off : ∀ᶠ p in 𝓝 p₀, ∀ ζ : h.sections 0, (∀ y ∈ nodalPts X, h.sec ζ y = 0) →
    (∀ x q, 6 < q.1 → h.sec ζ (A.neckPt x q) = 0) →
      ∀ x q, 6 < q.1 → h.form (ComplexAlong.of J h.smooth) (T p 0 ζ) (A.neckPt x q) = 0

/-- **The parametrix on the core**, at every level: for a family `T_p` which on the core is the
derivative of the Cauchy–Riemann section at `(j(v(p)), k(p))`, with `v` continuous at `p₀` and `k`
continuous at `p₀` as a map to level `n`, and a point `p₀` for which `k(p₀)` is of all classes. -/
theorem exists_coreParametrix (hD : A.DisjointNecks)
    {C : CutPair h.sections (h.forms (ComplexAlong.of J h.smooth))} (hC : h.IsCutPair C)
    (hT : h.IsCoreFamily n J L p₀ j v k T) (hv : ContinuousAt v p₀) (hk : ContinuousAt k p₀)
    (hj : ∀ᶠ w in 𝓝 (v p₀), SmoothJ j w ∧ ∀ y, IsUnit (deltaMap X (j w) y))
    (hj₀ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, (j (v p₀)).J z = X.j.J z)
    (hk₀ : ∀ i, SecClass (3 + i) (δ i) u (h.secL n (k p₀)))
    (hO : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, vecAt u (t • h.secL n (k p₀)) y ∈ transportUnits L J ∧
      IsUnit (L.dex (u y) (t • h.secL n (k p₀) y))) :
    Nonempty (CoreParametrix T p₀ n C) := by
  set τ : X.S → ℝ := A.neckSum (cutAt 5) with hτ
  set ρ : X.S → ℝ := fun y => 1 - τ y with hρd
  have hτs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ τ := contMDiff_neckSum theta5
  have hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_const.sub hτs
  have hρn : ∀ y ∈ nodalPts X, y ∉ tsupport ρ := fun y hy hy' => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy'
    filter_upwards [neckSum_near hD theta5 y hy] with z hz
    exact sub_eq_zero.2 hz.symm
  -- the section at which the operator is frozen
  have hdisj : Disjoint (nodalPts X) (tsupport ρ) := disjoint_left.2 hρn
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2)
    (n := (⊤ : ℕ∞)) (finite_nodalPts X).isClosed (isClosed_tsupport ρ) hdisj
  have hχn : ∀ y ∈ nodalPts X, y ∉ tsupport χ := fun y hy hy' =>
    notMem_tsupport_iff_eventuallyEq.2 (hχ0.filter_mono (nhds_le_nhdsSet hy)) hy'
  have hcore : IsCoreSection J L u fun y => χ y • h.secL n (k p₀) y :=
    isCoreSection_cut h.smooth h.nonneg h.lt hk₀ hO χ.contMDiff hχI hχn
  obtain ⟨D, hDf, hDv, hDc⟩ := exists_opDer h hj₀ (hj.self_of_nhds.2) hcore
  -- the family of the operators on the core
  obtain ⟨B, hB, hBv⟩ := h.exists_opFamily (J := J) (L := L) n hv hk hj hρ hρn fun y _ => by
    have := (hO y 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [one_smul] at this
  have hsec : ∀ x : h.sections n, h.secL n (x - C.τE n x) = fun z => ρ z • h.secL n x z :=
    fun x => funext fun z => by
      have h1 : (h.secL n (C.τE n x) z : E) = τ z • h.secL n x z := by
        rw [secL_apply, C.τE.toBase_comm, hC.τE]; rfl
      rw [map_sub]
      change (h.secL n x z : E) - h.secL n (C.τE n x) z = (1 - τ z) • h.secL n x z
      rw [h1, sub_smul, one_smul]
  -- off the support of `ρ` the derivative vanishes
  have hoff : ∀ (κ : AlmostComplexStructure E2 X.S) (K : Section E X) (x : h.sections n) (y : X.S),
      (∀ᶠ z in 𝓝 y, τ z = 1) → crDer u J L κ K (fun z => ρ z • h.secL n x z) y = 0 :=
    fun κ K x y hy => crDer_zero (hy.mono fun z hz => by
      simp only [hρd, hz, sub_self]; exact zero_smul ℝ _)
  -- `T_p` on the core
  have hTB : ∀ᶠ p in 𝓝 p₀, ∀ x, T p n (x - C.τE n x) = B p x := by
    filter_upwards [hT.core, hT.off, hBv] with p h1 h2 h3 x
    refine h.formL_injective (JJ := ComplexAlong.of J h.smooth) n (funext fun y => ?_)
    rw [h3, formL_apply, (T p).toBase_comm]
    have e : h.sec (h.sections.toBase n (x - C.τE n x)) = fun z => ρ z • h.secL n x z := hsec x
    rcases A.cases_neck y with ⟨x', rfl⟩ | ⟨x', q, hq, rfl⟩ | hy
    · rw [(h.isForm_form _).node x'.1 x'.2, crDer_node x'.2]
    · rcases le_or_gt q.1 6 with hq6 | hq6
      · rw [h1 _ _ (Or.inr ⟨x', q, hq, by linarith, rfl⟩), e]
      · rw [hoff _ _ _ _ (neckSum_deep hD hq6)]
        refine h2 _ (fun z hz => ?_) (fun x'' q' hq' => ?_) x' q hq6
        · rw [e]
          change ρ z • h.secL n x z = 0
          rw [image_eq_zero_of_notMem_tsupport (hρn z hz)]; exact zero_smul ℝ _
        · rw [e]
          change ρ _ • h.secL n x _ = 0
          simp only [hρd, (neckSum_deep hD hq').self_of_nhds, hτ, sub_self]
          exact zero_smul ℝ _
    · rw [h1 _ _ (Or.inl hy), e]
  -- the frozen operator on the core
  have hDB : ∀ x, D n (x - C.τE n x) = B p₀ x := fun x => by
    refine h.formL_injective (JJ := ComplexAlong.of J h.smooth) n (funext fun y => ?_)
    rw [hBv.self_of_nhds, formL_apply, D.toBase_comm, hDv]
    have e : h.sec (h.sections.toBase n (x - C.τE n x)) = fun z => ρ z • h.secL n x z := hsec x
    rw [e]
    by_cases hy : y ∈ tsupport ρ
    · refine crDer_germ ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hy)] with z hz
      rw [hz]; exact one_smul ℝ _
    · have h1 : ∀ᶠ z in 𝓝 y, τ z = 1 := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy] with z hz
        exact (sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := ρ) hz)).symm
      rw [hoff _ _ _ _ h1, hoff _ _ _ _ h1]
  refine exists_coreParametrix_of_fredholm hDf (fun x => ?_) (S := fun p => B p - B p₀) ?_ ?_
  · -- the commutator
    have h1 := hDc τ hτs n (h.secL n x) (h.secClass_secL n x)
    have e : (fun y => crDer u J L (j (v p₀)) (fun y => χ y • h.secL n (k p₀) y)
          (fun z => τ z • h.secL n x z) y - τ y • crDer u J L (j (v p₀))
            (fun y => χ y • h.secL n (k p₀) y) (h.secL n x) y) =
        h.formL (ComplexAlong.of J h.smooth) n (D n (C.τE n x) - C.τF n (D n x)) := funext fun y => by
      rw [map_sub]
      have h2 : h.formL (ComplexAlong.of J h.smooth) n (D n (C.τE n x)) y = crDer u J L (j (v p₀))
          (fun y => χ y • h.secL n (k p₀) y) (fun z => τ z • h.secL n x z) y := by
        rw [formL_apply, D.toBase_comm, hDv, C.τE.toBase_comm]
        congr 1
        funext z; exact hC.τE _ z
      have h3 : h.formL (ComplexAlong.of J h.smooth) n (C.τF n (D n x)) y = τ y • crDer u J L (j (v p₀))
          (fun y => χ y • h.secL n (k p₀) y) (h.secL n x) y := by
        rw [formL_apply, C.τF.toBase_comm, hC.τF, D.toBase_comm, hDv]; rfl
      change _ = h.formL (ComplexAlong.of J h.smooth) n (D n (C.τE n x)) y - h.formL (ComplexAlong.of J h.smooth) n (C.τF n (D n x)) y
      rw [h2, h3]
    rw [e, show 3 + n = 2 + (n + 1) by omega] at h1
    obtain ⟨w, hw⟩ := h.exists_formL_eq (n + 1) (h.isForm_form _) h1
    refine ⟨w, h.formL_injective (JJ := ComplexAlong.of J h.smooth) n ?_⟩
    exact (show _ = h.formL (ComplexAlong.of J h.smooth) (n + 1) w from rfl).trans hw
  · filter_upwards [hTB] with p hp x
    rw [hp, hDB]
    simp only [sub_apply]; abel
  · exact tendsto_iff_norm_sub_tendsto_zero.1 hB

end IsCentre

end GWMemoir.General
