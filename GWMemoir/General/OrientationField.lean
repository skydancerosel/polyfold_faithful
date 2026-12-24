import GWMemoir.General.OrientationFullCharts
import GWMemoir.General.OrientationSection
import GWMemoir.General.OrientationChartPoint

/-!
# Fields of complex structures in a chart, and the continuity of the complex orientation

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 1.12 and Appendix 5.11; 2021 book, Definitions 6.6.12, 6.6.16 and 12.5.4.

The linearizations of the Cauchy–Riemann section at the points `z ∈ E₁` near a stable map on a surface without
nodes depend continuously on `z`, in the operator norm of `L(E₀, F₀)`.  Here the continuity of the complex
orientation is derived from this property, with the sc-derivative in place of a classical derivative on `E₀`.

* `scDeriv_add_affine`: the sc-derivative of `f + ` an affine map;
* `LinearizationPath`, **`LinearizationPath.all`**: along a path of smooth points with complex linear operators,
  a continuous orientation is the complex one everywhere or nowhere;
* `ComplexField`: complex structures of `E₀` and `F₀`, continuous on level `1`, for which the linearizations are
  complex linear up to sc⁺-operators; **`exists_isContOrOn_field`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

/-- **The sc-derivative of `f + ` an affine map.** -/
theorem scDeriv_add_affine {E F : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) {f g : E 0 → F 0}
    (hf : IsSc1 U f) (hg : IsSc1 U g) {z : E 1} (hz : z ∈ E.lvlSet U 1) {c : F 0} {D₀ : E 0 →L[ℝ] F 0}
    (h : ∀ᶠ u in 𝓝[U] (E.toBase 1 z), g u = f u - c + D₀ (u - E.toBase 1 z)) :
    scDeriv U g z = scDeriv U f z + D₀ := by
  refine ContinuousLinearMap.ext_of_comp_toBase_one (E := E)
    ((hU.isScDomain.uniqueDiffWithinAt 1 z hz).eq (hg.isSc1With_scDeriv.hasFDerivWithinAt z hz) ?_)
  have h1 := ((hf.isSc1With_scDeriv.hasFDerivWithinAt z hz).sub_const c).add
    ((D₀.comp (E.toBase 1)).hasFDerivWithinAt.comp z ((hasFDerivWithinAt_id z (E.lvlSet U 1)).sub_const z)
      (mapsTo_univ _ _))
  have ht : Tendsto (E.toBase 1) (𝓝[E.lvlSet U 1] z) (𝓝[U] (E.toBase 1 z)) :=
    tendsto_nhdsWithin_iff.2 ⟨(E.toBase 1).continuous.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ h => h⟩
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq ((ht.eventually h).mono fun u hu => ?_) ?_
  · rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.add_comp]
  · change g (E.toBase 1 u) = f (E.toBase 1 u) - c + D₀ (E.toBase 1 (u - z))
    rw [map_sub]; exact hu
  · change g (E.toBase 1 z) = f (E.toBase 1 z) - c + D₀ (E.toBase 1 (z - z))
    rw [map_sub]; exact h.self_of_nhdsWithin hz

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-! ## 1. Paths -/

/-- **A path in a chart with full fibres, with complex linear operators in `Lin(f, y_s)`.**  The operators
need not be onto. -/
structure LinearizationPath (c : StrongBundleChart PX P) (f : X → Y) (y : ℝ → X) where
  full : P1olFull c
  smooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
    (rnPolyfold 1).IsScSmoothMap PX fun a : Fin 1 → ℝ => y (g (a 0))
  cont : Continuous y
  source : ∀ s, y s ∈ c.φ.source
  /-- The sc-derivative of the principal part of `f` at `y_s`. -/
  Bf : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  deriv : ∀ s z, c.φ.model.E.toBase 1 z = c.φ (y s) → scDeriv c.U (c.principal f ∘ r c.R) z = Bf s
  Bf_cont : Continuous Bf
  /-- The complex linear operators. -/
  L : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  L_cont : Continuous L
  /-- `L_s - Df(y_s)`. -/
  A : ℝ → ScOperator c.φ.model.E c.F.shift
  L_eq : ∀ s v, L s v = Bf s v + c.F.toBase 1 (A s 0 v)
  /-- The complex structures of `E₀`. -/
  J : ℝ → c.φ.model.E 0 →L[ℝ] c.φ.model.E 0
  J_cont : Continuous J
  J_sq : ∀ s v, J s (J s v) = -v
  /-- The complex structures of `F₀`. -/
  I : ℝ → c.F 0 →L[ℝ] c.F 0
  I_cont : Continuous I
  I_sq : ∀ s v, I s (I s v) = -v
  lin : ∀ s v, L s (J s v) = I s (L s v)

namespace LinearizationPath

variable {f : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (D : LinearizationPath c f y)
  (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
include D

theorem smoothSet (s : ℝ) : y s ∈ PX.smoothSet :=
  mem_smoothSet_of_isScSmoothMap (D.smooth (fun _ => s) contDiff_const) 0

/-- The chart point at `y_s`. -/
abbrev pt (s : ℝ) : ChartPoint B (y s) := chartPtOf c hc (D.source s) (D.smoothSet s)

theorem pt_T (s : ℝ) (v : c.φ.model.E 0) : v ∈ (D.pt hc s).T :=
  p1ol_full_pT (D.pt hc s) D.full v

theorem pt_K (s : ℝ) (k : c.F 0) : k ∈ (D.pt hc s).K :=
  p1ol_full_pK (D.pt hc s) D.full k

/-- An operator `E₀ → F₀` between `T_{y_s}X` and the fibre. -/
def op (s : ℝ) (M : c.φ.model.E 0 →L[ℝ] c.F 0) : ↥(D.pt hc s).T →L[ℝ] ↥(D.pt hc s).K :=
  p1okRD (D.pt hc s) (D.pt_K hc s) M

theorem op_coe (s : ℝ) (M) (v) : (D.op hc s M v).1 = M v.1 := rfl

/-- `J_s` on `T_{y_s}X`. -/
def JT (s : ℝ) : ↥(D.pt hc s).T →L[ℝ] ↥(D.pt hc s).T := p1okRT (D.pt hc s) (D.pt_T hc s) (D.J s)

/-- `I_s` on the fibre over `y_s`. -/
def JK (s : ℝ) : ↥(D.pt hc s).K →L[ℝ] ↥(D.pt hc s).K := p1okRK (D.pt hc s) (D.pt_K hc s) (D.I s)

theorem JT_sq (s : ℝ) (v) : D.JT hc s (D.JT hc s v) = -v := p1okRT_sq _ _ (D.J_sq s) v

theorem JK_sq (s : ℝ) (v) : D.JK hc s (D.JK hc s v) = -v := p1okRK_sq _ _ (D.I_sq s) v

include hf hsec in
/-- `Df(y_s) + A` belongs to `Lin(f, y_s)` for `A` an sc⁺-operator. -/
theorem op_mem (s : ℝ) (A : ScOperator c.φ.model.E c.F.shift) {M : c.φ.model.E 0 →L[ℝ] c.F 0}
    (hM : ∀ v, M v = D.Bf s v + c.F.toBase 1 (A 0 v)) :
    D.op hc s M ∈ (D.pt hc s).linSet f := by
  refine p1ok_mem_linSet (D.pt hc s) hf (D.smoothSet s) hsec (D := A 0) A.isScOperator fun v => ?_
  exact (hM v.1).trans (congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => T v.1 + c.F.toBase 1 (A 0 v.1))
    (D.deriv s _ (D.pt hc s).toBase_z).symm)

theorem op_lin (s : ℝ) (v) : D.op hc s (D.L s) (D.JT hc s v) = D.JK hc s (D.op hc s (D.L s) v) :=
  Subtype.ext (D.lin s v.1)

include hf hsec in
theorem ex (s : ℝ) : ∃ T ∈ (D.pt hc s).linSet f, ∀ v, T (D.JT hc s v) = D.JK hc s (T v) :=
  ⟨_, D.op_mem hc hf hsec s (D.A s) (D.L_eq s), D.op_lin hc s⟩

/-- **The orientation `o` at `y_s` is the complex orientation** for `J_s`, `I_s`. -/
def Cx (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) (s : ℝ) : Prop :=
  toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s) (D.smoothSet s)) =
    p1ohOr (D.pt hc s) hf (D.JT_sq hc s) (D.JK_sq hc s) (D.ex hc hf hsec s)

section Near

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)

include hc in
set_option maxHeartbeats 1600000 in -- the chart points along the path are unfolded
/-- **Near `s₀` a continuous orientation is the complex one at `y_s` iff it is at `y_{s₀}`.** -/
theorem near {U : Set X} {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hx}
    (ho : IsContOrOn (orLocalTransport hX hbump hft hsec) U o) (hU : ∀ s, y s ∈ U) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, (D.Cx hc hft.toIsScFredholmSection hsec o s₀ ↔
      D.Cx hc hft.toIsScFredholmSection hsec o s) := by
  have hf := hft.toIsScFredholmSection
  have hs := D.smoothSet
  have hLm := fun s => D.op_mem hc hf hsec s (D.A s) (D.L_eq s)
  have hLF : ∀ s, (D.L s).IsFredholm := fun s =>
    isFredholm_of_full (D.pt hc s) D.full hf (hLm s) fun _ => rfl
  -- the stabilization and the ball of operators
  obtain ⟨k, w, φ, hw, hφ, hφ₀⟩ := exists_smooth_stabilization (hLF s₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_isFredholm (hLF s₀)).and (eventually_surjective_coprod (hLF s₀) hφ₀))
  let C : Set (c.φ.model.E 0 →L[ℝ] c.F 0) := ball (D.L s₀) ε
  have hC : ∀ T ∈ C, T.IsFredholm := fun T hT => (hball T hT).1
  have hCc : Convex ℝ C := convex_ball _ _
  have hL₀C : D.L s₀ ∈ C := mem_ball_self hε
  have : ContractibleSpace C := hCc.contractibleSpace ⟨_, hL₀C⟩
  have : LocallyPathConnectedSpace C := hCc.locallyPathConnectedSpace
  obtain ⟨θ, hθ⟩ := exists_lineOrientation_apply_eq (L := DetOn C hC) ⟨D.L s₀, hL₀C⟩
    (p1ohDet (D.J_sq s₀) (D.I_sq s₀) (hLF s₀) (D.lin s₀))
  have hcx := eventually_complexValue_iff θ hL₀C (ball_mem_nhds _ hε) (D.J_sq s₀) (D.I_sq s₀)
    (D.lin s₀)
  -- the good neighbourhood
  obtain ⟨W, hG, hxW⟩ := (orLocalTransport hX hbump hft hsec).exists_good _ (hs s₀)
  have hWo := (orLocalTransport hX hbump hft hsec).isOpen hG
  have hoW : IsContOrOn (orLocalTransport hX hbump hft hsec) (U ∩ W) o :=
    ho.mono_or (ho.1.inter hWo) inter_subset_left
  have hIC := p1g_isContinuousOrientation hX hbump hft hsec hoW inter_subset_right hG hc
  -- the radius in `s`
  have e1 : ∀ᶠ s in 𝓝 s₀, y s ∈ W := D.cont.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
  have e2 := Metric.tendsto_nhds.1 (D.Bf_cont.continuousAt (x := s₀)) ε hε
  have e3 := Metric.tendsto_nhds.1 (D.L_cont.continuousAt (x := s₀)) ε hε
  have e4 := ((D.L_cont.prodMk (D.J_cont.prodMk D.I_cont)).tendsto s₀).eventually hcx
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  filter_upwards [ball_mem_nhds s₀ hη] with s hsη
  have hst : ∀ t, dist (s₀ + AffOrient.bet t * (s - s₀)) s₀ < η := fun t => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (mem_ball_iff_norm.1 hsη)
    rw [Real.norm_eq_abs, abs_of_nonneg (AffOrient.bet_mem t).1]
    exact (AffOrient.bet_mem t).2
  let g : ℝ → ℝ := fun t => s₀ + AffOrient.bet t * (s - s₀)
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add (AffOrient.contDiff_bet.mul contDiff_const)
  let ψ : (Fin 1 → ℝ) → X := fun a => y (g (a 0))
  have hψ := D.smooth g hgs
  have hψV : ∀ a, ψ a ∈ U ∩ W ∩ c.φ.source := fun a =>
    ⟨⟨hU _, (hall (hst (a 0))).1⟩, D.source _⟩
  -- the bump function and the sections
  let KK : Set X := (fun t : ℝ => y (s₀ + t * (s - s₀))) '' Icc 0 1
  have hKK : IsCompact KK := isCompact_Icc.image
    (D.cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hψK : ∀ a, ψ a ∈ KK := fun a => ⟨AffOrient.bet (a 0), AffOrient.bet_mem _, rfl⟩
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hKK c.φ.isOpen_source
    (by rintro _ ⟨t, -, rfl⟩; exact D.source _)
  obtain ⟨S, hS, hv⟩ := p1ok_exists_section (B := B) (n := 1) hf.isScSmooth hψ hc
    (p1ol_full_K D.full) (fun a => D.source _) (D.A s₀) hβ hβs
  choose σ hσ hσv using fun i => exists_constant_section hc D.full (hw i) hβ hβs
  have hβa : ∀ a, ∀ᶠ y' in 𝓝 (ψ a), β y' = 1 := fun a =>
    hβ1.filter_mono (nhds_le_nhdsSet (hψK a))
  have hS0 : ∀ a, IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S a)) (ψ a) := fun a => by
    have hsec := hf.isScSmooth.1.sectionAdd (hS.1.pullbackSlice a)
    refine (c.isZeroAt_iff hsec (D.source _)).2
      ((hv a _ (D.source _) (hβa a).self_of_nhds).trans ?_)
    rw [sub_self, sub_self, zero_add, map_zero, map_zero]
  let Ba : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] c.F 0 := fun a =>
    D.Bf (g (a 0)) + D.L s₀ - D.Bf s₀
  have hBa : ∀ a, Ba a ∈ C := fun a => p1ok_add_sub_mem_ball (hall (hst (a 0))).2.1
  have hBv : ∀ a v, Ba a v = D.Bf (g (a 0)) v + c.F.toBase 1 (D.A s₀ 0 v) := fun a v => by
    change D.Bf (g (a 0)) v + D.L s₀ v - D.Bf s₀ v = _
    rw [D.L_eq s₀ v]; abel
  have hBc : Continuous Ba := ((D.Bf_cont.comp (hgs.continuous.comp (continuous_apply 0))).add
    continuous_const).sub continuous_const
  have hTl : ∀ a, ∀ T, P1okLin (D.pt hc (g (a 0))) (sectionAdd P f (Polyfold.pullbackSlice S a)) T ↔
      ∀ v, (T v).1 = Ba a v.1 := fun a T => by
    let u₀ : c.φ.model.E 0 := c.φ (ψ a)
    let D₀ : c.φ.model.E 0 →L[ℝ] c.F 0 := (c.F.toBase 1).comp (D.A s₀ 0)
    have hSa := hf.isScSmooth.sectionAdd (hS.pullbackSlice a)
    let q := D.pt hc (g (a 0))
    have hUO : c.φ.model.O = c.U := p1ol_full_O D.full
    have hu₀ : u₀ ∈ c.φ.model.O := c.φ.mapsTo_model _ (D.source _)
    have hcs : ContinuousWithinAt c.φ.symm c.φ.model.O u₀ := c.φ.continuousOn_invFun u₀ hu₀
    have h3 : c.φ.symm u₀ = ψ a := c.φ.symm_apply_apply (D.source _)
    have hev : ∀ᶠ u in 𝓝[c.U] u₀, β (c.φ.symm u) = 1 := by
      rw [← hUO]
      exact hcs.eventually (by rw [h3]; exact hβa a)
    have key : scDeriv c.U (c.principal (sectionAdd P f (Polyfold.pullbackSlice S a)) ∘ r c.R) q.z =
        scDeriv c.U (c.principal f ∘ r c.R) q.z + D₀ := by
      refine scDeriv_add_affine c.relOpen (hf.isScSmooth.isSc1_principal_comp_r hc)
        (hSa.isSc1_principal_comp_r hc) q.mem_U (c := c.principal f u₀) ?_
      rw [show c.φ.model.E.toBase 1 q.z = u₀ from q.toBase_z]
      filter_upwards [hev, self_mem_nhdsWithin] with u hu huU
      have huO : u ∈ c.φ.model.O := hUO ▸ huU
      have h4 := hv a (c.φ.symm u) (c.φ.symm_mapsTo huO) hu
      have h5 : c.φ (c.φ.symm u) = u := c.φ.apply_symm_apply huO
      rw [h5] at h4
      rw [comp_apply, comp_apply, p1ol_full_r D.full huU]
      exact h4
    refine forall_congr' fun v => Eq.congr_right ?_
    refine (congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => T v.1) key).trans ?_
    exact (congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => (T + D₀) v.1) (D.deriv _ _ q.toBase_z)).trans
      (hBv a v.1).symm
  -- transport along `ψ`
  have hBm : ∀ a, D.op hc (g (a 0)) (Ba a) ∈ (D.pt hc (g (a 0))).linSet f := fun a =>
    D.op_mem hc hf hsec _ (D.A s₀) (hBv a)
  have key := fullRead_path hf D.full (hUc := inter_subset_right) (hVU := subset_rfl) hIC hψ hψV
    (fun a => hs _) hS hS0 hBc (fun a T hT => (hTl a T).1 hT) hσ (w := w)
    (fun i a => hσv i _ (D.source _) (hβa a).self_of_nhds) hφ (fun a => (hball _ (hBa a)).2) θ hBa
    (T₀ := D.op hc (g (pt1 0 0)) (Ba (pt1 0))) (T₁ := D.op hc (g (pt1 1 0)) (Ba (pt1 1)))
    ((hTl (pt1 0) _).2 fun _ => rfl) ((hTl (pt1 1) _).2 fun _ => rfl) (hBm _) (hBm _)
  have hend0 : ∀ s', dist s' s₀ < η → ∀ M (hM : M ∈ C) (hMm : D.op hc s' M ∈ (D.pt hc s').linSet f),
      (fullRead (D.pt hc s') D.full (toChartOr hf (hs s') c hc (D.source s') (o (y s') (hs s')))
        hMm (M := M) (fun _ => rfl) = θ ⟨M, hM⟩ ↔ D.Cx hc hf hsec o s') := fun s' hs' M hM hMm => by
    have hLb : D.L s' ∈ C := (hall hs').2.2.1
    have h1 := ((hall hs').2.2.2 hLb (D.J_sq s') (D.I_sq s') (D.lin s')).1 hθ
    refine (fullRead_iff (D.pt hc s') D.full _ hCc θ hMm (hLm s') (fun _ => rfl) (fun _ => rfl) hM
      hLb).trans (Iff.trans (Eq.congr_right h1) ?_)
    exact (eq_p1ohOr_iff_fullRead (D.pt hc s') D.full _ (D.JT_sq hc s') (D.JK_sq hc s')
      (D.ex hc hf hsec s') (hLm s') (D.op_lin hc s') (fun _ => rfl) (D.J_sq s') (D.I_sq s')
      (fun _ => rfl) (fun _ => rfl) (hLF s') (D.lin s')).symm
  have hend := fun a : Fin 1 → ℝ => hend0 (g (a 0)) (hst (a 0)) (Ba a) (hBa a) (hBm a)
  have h0' : g (pt1 0 0) = s₀ := by
    change s₀ + AffOrient.bet 0 * (s - s₀) = _
    rw [AffOrient.bet_zero, zero_mul, add_zero]
  have h1' : g (pt1 1 0) = s := by
    change s₀ + AffOrient.bet 1 * (s - s₀) = _
    rw [AffOrient.bet_one, one_mul, add_sub_cancel]
  have := (hend (pt1 0)).symm.trans (key.trans (hend (pt1 1)))
  rwa [h0', h1'] at this

include hc in
/-- **Along the path a continuous orientation is the complex one everywhere or nowhere.** -/
theorem all {U : Set X} {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hx}
    (ho : IsContOrOn (orLocalTransport hX hbump hft hsec) U o) (hU : ∀ s, y s ∈ U) (s₀ s₁ : ℝ) :
    D.Cx hc hft.toIsScFredholmSection hsec o s₀ ↔ D.Cx hc hft.toIsScFredholmSection hsec o s₁ := by
  have h : IsLocallyConstant fun s : ℝ => D.Cx hc hft.toIsScFredholmSection hsec o s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s => by
      filter_upwards [D.near hc hsec hX hbump hft ho hU s] with s' h'
      exact (propext h').symm
  exact iff_of_eq (h.apply_eq_of_preconnectedSpace s₀ s₁)

end Near

end LinearizationPath


/-- The multiple `c A` of an sc-operator. -/
private def scaleOp {E F : ScBanach} (c : ℝ) (A : ScOperator E F) : ScOperator E F where
  lvl m := c • A m
  incl_comm m x := by rw [smul_apply, smul_apply, map_smul, A.incl_comm]

/-! ## 2. Fields of complex structures in a chart -/

/-- **Complex structures `J_z` of `E₀` and `I_z` of `F₀`, `z ∈ S ∩ E₁`, adapted to `f`**: they and the
linearizations of `f` depend continuously on `z ∈ E₁` in the operator norm, and `Df(z) + I_z Df(z) J_z` is an
sc⁺-operator at the smooth points. -/
structure ComplexField (c : StrongBundleChart PX P) (f : X → Y) (S : Set (c.φ.model.E 0)) where
  full : P1olFull c
  isOpen : IsOpen S
  subset : S ⊆ c.U
  deriv_cont : ContinuousOn (scDeriv c.U (c.principal f ∘ r c.R)) (c.φ.model.E.lvlSet S 1)
  /-- The complex structures of `E₀`. -/
  J : c.φ.model.E 1 → c.φ.model.E 0 →L[ℝ] c.φ.model.E 0
  J_cont : ContinuousOn J (c.φ.model.E.lvlSet S 1)
  J_sq : ∀ z ∈ c.φ.model.E.lvlSet S 1, ∀ v, J z (J z v) = -v
  /-- The complex structures of `F₀`. -/
  I : c.φ.model.E 1 → c.F 0 →L[ℝ] c.F 0
  I_cont : ContinuousOn I (c.φ.model.E.lvlSet S 1)
  I_sq : ∀ z ∈ c.φ.model.E.lvlSet S 1, ∀ v, I z (I z v) = -v
  plus : ∀ z ∈ c.φ.model.E.lvlSet S 1, c.φ.model.E.toBase 1 z ∈ c.φ.model.E.smooth →
    ∃ A : ScOperator c.φ.model.E c.F.shift, ∀ v, c.F.toBase 1 (A 0 v) =
      scDeriv c.U (c.principal f ∘ r c.R) z v + I z (scDeriv c.U (c.principal f ∘ r c.R) z (J z v))

namespace ComplexField

variable {c : StrongBundleChart PX P} {f : X → Y} {S : Set (c.φ.model.E 0)} (D : ComplexField c f S)

omit D in
/-- The points of the segment. -/
def seg (z₁ z₂ : c.φ.model.E 1) (s : ℝ) : c.φ.model.E 1 := z₁ + AffOrient.bet s • (z₂ - z₁)

omit D in
theorem continuous_seg (z₁ z₂ : c.φ.model.E 1) : Continuous (seg z₁ z₂) :=
  continuous_const.add (AffOrient.contDiff_bet.continuous.smul continuous_const)

omit D in
theorem toBase_seg (z₁ z₂ : c.φ.model.E 1) (s : ℝ) : c.φ.model.E.toBase 1 (seg z₁ z₂ s) =
    c.φ.model.E.toBase 1 z₁ + AffOrient.bet s • (c.φ.model.E.toBase 1 z₂ - c.φ.model.E.toBase 1 z₁) := by
  rw [seg, map_add, map_smul, map_sub]

/-- The complex linear part of the linearization at `z`. -/
def lin (z : c.φ.model.E 1) : c.φ.model.E 0 →L[ℝ] c.F 0 :=
  (1 / 2 : ℝ) • (scDeriv c.U (c.principal f ∘ r c.R) z -
    (D.I z).comp ((scDeriv c.U (c.principal f ∘ r c.R) z).comp (D.J z)))

theorem lin_J {z : c.φ.model.E 1} (hz : z ∈ c.φ.model.E.lvlSet S 1) (v : c.φ.model.E 0) :
    D.lin z (D.J z v) = D.I z (D.lin z v) := by
  simp only [lin, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul, map_sub, D.J_sq z hz,
    D.I_sq z hz, map_neg]
  congr 1; abel

private lemma lin_aux {z : c.φ.model.E 1} (D : ComplexField c f S) (A : ScOperator c.φ.model.E c.F.shift)
    (hA : ∀ v, c.F.toBase 1 (A 0 v) = scDeriv c.U (c.principal f ∘ r c.R) z v +
      D.I z (scDeriv c.U (c.principal f ∘ r c.R) z (D.J z v))) (v : c.φ.model.E 0) :
    D.lin z v = scDeriv c.U (c.principal f ∘ r c.R) z v + c.F.toBase 1 (scaleOp (-(1 / 2 : ℝ)) A 0 v) := by
  change _ = _ + c.F.toBase 1 ((-(1 / 2 : ℝ)) • A 0 v)
  rw [map_smul, hA]
  simp only [lin, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]
  module

include D in
theorem subset_O : S ⊆ c.φ.model.O := (p1ol_full_O D.full).symm ▸ D.subset

/-- **The segment between two smooth points as a path.** -/
def path (hc : PX.IsChart c.φ) {z₁ z₂ : c.φ.model.E 1} (s₁ : c.φ.model.E.toBase 1 z₁ ∈ c.φ.model.E.smooth)
    (s₂ : c.φ.model.E.toBase 1 z₂ ∈ c.φ.model.E.smooth) (hS : ∀ s, c.φ.model.E.toBase 1 (seg z₁ z₂ s) ∈ S) :
    LinearizationPath c f fun s => c.φ.symm (c.φ.model.E.toBase 1 (seg z₁ z₂ s)) :=
  have hsm : ∀ s, c.φ.model.E.toBase 1 (seg z₁ z₂ s) ∈ c.φ.model.E.smooth := fun s => by
    rw [toBase_seg]
    exact c.φ.model.E.smooth.add_mem s₁ (c.φ.model.E.smooth.smul_mem _ (c.φ.model.E.smooth.sub_mem s₂ s₁))
  have he : ∀ s, c.φ (c.φ.symm (c.φ.model.E.toBase 1 (seg z₁ z₂ s))) = c.φ.model.E.toBase 1 (seg z₁ z₂ s) :=
    fun s => c.φ.apply_symm_apply (D.subset_O (hS s))
  have hct := continuous_seg z₁ z₂
  { full := D.full
    smooth := fun g hg => by
      have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
      have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ
          fun a : Fin 1 → ℝ => AffOrient.bet (g (a 0)) :=
        Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff
          ((AffOrient.contDiff_bet.comp hg).comp (contDiff_apply ℝ ℝ 0))
      simp only [toBase_seg]
      exact isScSmoothMap_rn_chart_symm hc (IsScSmooth.add hd
        (isScSmooth_const_of_mem_smooth hd s₁) (IsScSmooth.smul hd hq
          (isScSmooth_const_of_mem_smooth hd (c.φ.model.E.smooth.sub_mem s₂ s₁))))
          fun a => by rw [← toBase_seg]; exact D.subset_O (hS _)
    cont := c.φ.continuousOn_invFun.comp_continuous ((c.φ.model.E.toBase 1).continuous.comp hct) fun s =>
      D.subset_O (hS s)
    source := fun s => c.φ.symm_mapsTo (D.subset_O (hS s))
    Bf := fun s => scDeriv c.U (c.principal f ∘ r c.R) (seg z₁ z₂ s)
    deriv := fun s z h => by
      rw [c.φ.model.E.toBase_injective 1 (h.trans (he s))]
    Bf_cont := D.deriv_cont.comp_continuous hct hS
    L := fun s => D.lin (seg z₁ z₂ s)
    L_cont := by
      have h1 := D.deriv_cont.comp_continuous hct hS
      exact Continuous.const_smul (h1.sub ((D.I_cont.comp_continuous hct hS).clm_comp
        (h1.clm_comp (D.J_cont.comp_continuous hct hS)))) (1 / 2 : ℝ)
    A := fun s => scaleOp (-(1 / 2 : ℝ)) (D.plus _ (hS s) (hsm s)).choose
    L_eq := fun s v => lin_aux D _ (D.plus _ (hS s) (hsm s)).choose_spec v
    J := fun s => D.J (seg z₁ z₂ s)
    J_cont := D.J_cont.comp_continuous hct hS
    J_sq := fun s => D.J_sq _ (hS s)
    I := fun s => D.I (seg z₁ z₂ s)
    I_cont := D.I_cont.comp_continuous hct hS
    I_sq := fun s => D.I_sq _ (hS s)
    lin := fun s v => D.lin_J (hS s) v }

section At

variable (hc : B.IsChart c) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) (hyS : c.φ y ∈ S)

include hyS in
theorem z_mem : p1okZ c hy hs ∈ c.φ.model.E.lvlSet S 1 := by
  have h : c.φ.model.E.toBase 1 (p1okZ c hy hs) ∈ S := by rw [p1okZ_spec]; exact hyS
  exact h

/-- `J` on `T_yX`, read in the chart. -/
def JT : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).T :=
  p1okRT (chartPtOf c hc hy hs) (p1ol_full_pT (chartPtOf c hc hy hs) D.full) (D.J (p1okZ c hy hs))

/-- `I` on the fibre over `y`, read in the chart. -/
def JK : ↥(chartPtOf c hc hy hs).K →L[ℝ] ↥(chartPtOf c hc hy hs).K :=
  p1okRK (chartPtOf c hc hy hs) (p1ol_full_pK (chartPtOf c hc hy hs) D.full) (D.I (p1okZ c hy hs))

include hyS in
theorem JT_sq (v) : D.JT hc hy hs (D.JT hc hy hs v) = -v := p1okRT_sq _ _ (D.J_sq _ (z_mem hy hs hyS)) v

include hyS in
theorem JK_sq (v) : D.JK hc hy hs (D.JK hc hy hs v) = -v := p1okRK_sq _ _ (D.I_sq _ (z_mem hy hs hyS)) v

theorem lin_mem (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hyS : c.φ y ∈ S) :
    p1okRD (chartPtOf c hc hy hs) (p1ol_full_pK (chartPtOf c hc hy hs) D.full)
      (D.lin (p1okZ c hy hs)) ∈ (chartPtOf c hc hy hs).linSet f := by
  have hsm : c.φ.model.E.toBase 1 (p1okZ c hy hs) ∈ c.φ.model.E.smooth :=
    have h : c.φ.model.E.toBase 1 (p1okZ c hy hs) ∈ c.φ.model.E.smooth := by
      rw [p1okZ_spec]; exact (MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs
    h
  obtain ⟨A, hA⟩ := D.plus _ (z_mem hy hs hyS) hsm
  refine p1ok_mem_linSet (chartPtOf c hc hy hs) hf hs hsec (D := scaleOp (-(1 / 2 : ℝ)) A 0)
    (scaleOp (-(1 / 2 : ℝ)) A).isScOperator fun v => ?_
  exact lin_aux D A hA v.1

theorem ex (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hyS : c.φ y ∈ S) :
    ∃ T ∈ (chartPtOf c hc hy hs).linSet f, ∀ v, T (D.JT hc hy hs v) = D.JK hc hy hs (T v) :=
  ⟨_, D.lin_mem hc hy hs hf hsec hyS, fun v => Subtype.ext (D.lin_J (z_mem hy hs hyS) v.1)⟩

/-- **The structures at `y` are adapted to `f`.** -/
theorem isPointComplex (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hyS : c.φ y ∈ S)
    (hsm : ∀ v ∈ c.φ.model.E.smooth, D.J (p1okZ c hy hs) v ∈ c.φ.model.E.smooth) :
    IsPointComplex f (chartPtOf c hc hy hs) (D.JT hc hy hs) (D.JK hc hy hs) where
  T_sq := D.JT_sq hc hy hs hyS
  K_sq := D.JK_sq hc hy hs hyS
  smooth v hv := hsm _ hv
  lin := by
    refine ⟨_, D.lin_mem hc hy hs hf hsec hyS, ?_⟩
    have aux : ∀ v, D.lin (p1okZ c hy hs) v + D.I (p1okZ c hy hs) (D.lin (p1okZ c hy hs)
        (D.J (p1okZ c hy hs) v)) = 0 := fun v => by
      have h := z_mem hy hs hyS
      rw [D.lin_J h, D.I_sq _ h, add_neg_cancel]
    refine (chartPtOf c hc hy hs).isScPlusOp_of_shift ((chartPtOf c hc hy hs).isScSubspace_T hs)
      ((chartPtOf c hc hy hs).isScSubspace_K hs) (D := 0) (fun m => ⟨0, fun x => by simp⟩)
      (fun _ _ => p1ol_full_pK (chartPtOf c hc hy hs) D.full _) fun v => ?_
    refine Eq.trans ?_ (map_zero (c.F.toBase 1)).symm
    exact aux v.1

/-- **The orientation `o` at `y` is the complex one** for the structures of the field. -/
def IsComplexAt (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (hyS : c.φ y ∈ S)
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) : Prop :=
  toChartOr hf hs c hc hy (o y hs) =
    p1ohOr (chartPtOf c hc hy hs) hf (D.JT_sq hc hy hs hyS) (D.JK_sq hc hy hs hyS) (D.ex hc hy hs hf hsec hyS)

theorem cx_path_iff (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) {z₁ z₂ : c.φ.model.E 1}
    (s₁ : c.φ.model.E.toBase 1 z₁ ∈ c.φ.model.E.smooth) (s₂ : c.φ.model.E.toBase 1 z₂ ∈ c.φ.model.E.smooth)
    (hS : ∀ s, c.φ.model.E.toBase 1 (seg z₁ z₂ s) ∈ S) (s : ℝ)
    (e : c.φ.symm (c.φ.model.E.toBase 1 (seg z₁ z₂ s)) = y) :
    (D.path c.isChart s₁ s₂ hS).Cx hc hf hsec o s ↔ D.IsComplexAt hc hy hs hf hsec hyS o := by
  subst e
  have e1 : p1okZ c hy hs = seg z₁ z₂ s := c.φ.model.E.toBase_injective 1
    ((p1okZ_spec c hy hs).trans (c.φ.apply_symm_apply (D.subset_O (hS s))))
  refine Eq.congr_right (p1ol_or_congr _ hf (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
    (ContinuousLinearMap.ext fun v => Subtype.ext ?_) _ _ _ _ _ _)
  · exact congrArg (fun z => D.J z v.1) e1.symm
  · exact congrArg (fun z => D.I z v.1) e1.symm

end At

/-- **The complex orientation near a smooth point is continuous.** -/
theorem exists_isContOrOn [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
    (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions)
    (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
    (hc : B.IsChart c) {x₀ : X} (hx₀ : x₀ ∈ c.φ.source) (hs₀ : x₀ ∈ PX.smoothSet) (hxS : c.φ x₀ ∈ S) :
    ∃ U : Set X, x₀ ∈ U ∧ ∃ hUS : ∀ y ∈ U, y ∈ c.φ.source ∧ c.φ y ∈ S,
      ∃ o : ∀ y (hs : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hs,
        IsContOrOn (orLocalTransport hX hbump hft hsec) U o ∧
        ∀ (y : X) (hyU : y ∈ U) (hs : y ∈ PX.smoothSet),
          D.IsComplexAt hc (hUS y hyU).1 hs hft.toIsScFredholmSection hsec (hUS y hyU).2 o := by
  have hf := hft.toIsScFredholmSection
  let p₀ := (toChartOr hf hs₀ c hc hx₀).symm (p1ohOr (chartPtOf c hc hx₀ hs₀) hf (D.JT_sq hc hx₀ hs₀ hxS)
    (D.JK_sq hc hx₀ hs₀ hxS) (D.ex hc hx₀ hs₀ hf hsec hxS))
  obtain ⟨U₁, o, ho, -, hp⟩ := _root_.Polyfold.exists_isContOrOn (orLocalTransport hX hbump hft hsec)
    (⟨PX.smoothMk x₀ hs₀, p₀⟩ : OrSpace f hf)
  have hx₁ : x₀ ∈ U₁ := hp.1
  have ho₀ : p₀ = o x₀ hs₀ := hp.2
  have hO : c.φ x₀ ∈ c.φ.model.O := c.φ.mapsTo_model _ hx₀
  have hcs : ContinuousAt c.φ.symm (c.φ x₀) := by
    have h1 : ContinuousWithinAt c.φ.symm c.φ.model.O (c.φ x₀) := c.φ.continuousOn_invFun _ hO
    exact h1.continuousAt (Filter.mem_of_superset (D.isOpen.mem_nhds hxS) D.subset_O)
  have e₀ : c.φ.symm (c.φ x₀) = x₀ := c.φ.symm_apply_apply hx₀
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hcs.preimage_mem_nhds (by rw [e₀]; exact ho.1.mem_nhds hx₁)) (D.isOpen.mem_nhds hxS))
  have hball : IsOpen (c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) r) :=
    c.φ.continuousOn_toFun.isOpen_inter_preimage c.φ.isOpen_source isOpen_ball
  have hsub : c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) r ⊆ U₁ := fun y hy => by
    have h1 := (hrU hy.2).1
    have h2 : c.φ.symm (c.φ y) = y := c.φ.symm_apply_apply hy.1
    rw [mem_preimage, h2] at h1
    exact h1
  refine ⟨c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) r, ⟨hx₀, mem_ball_self hr⟩,
    fun y hy => ⟨hy.1, (hrU hy.2).2⟩, o, ho.mono_or hball hsub, fun y hyU hs => ?_⟩
  set z₀ := p1okZ c hx₀ hs₀
  set z₁ := p1okZ c hyU.1 hs
  have hz₀ : c.φ.model.E.toBase 1 z₀ = c.φ x₀ := p1okZ_spec c hx₀ hs₀
  have hz₁ : c.φ.model.E.toBase 1 z₁ = c.φ y := p1okZ_spec c hyU.1 hs
  have hsg : ∀ s, c.φ.model.E.toBase 1 (seg z₀ z₁ s) ∈ ball (c.φ x₀) r := fun s => by
    rw [toBase_seg, hz₀, hz₁]
    exact (convex_ball _ _).add_smul_sub_mem (mem_ball_self hr) hyU.2 (AffOrient.bet_mem s)
  have hS : ∀ s, c.φ.model.E.toBase 1 (seg z₀ z₁ s) ∈ S := fun s => (hrU (hsg s)).2
  have hg0 : c.φ.symm (c.φ.model.E.toBase 1 (seg z₀ z₁ 0)) = x₀ := by
    rw [toBase_seg, AffOrient.bet_zero, zero_smul, add_zero, hz₀, e₀]
  have hg1 : c.φ.symm (c.φ.model.E.toBase 1 (seg z₀ z₁ 1)) = y := by
    rw [toBase_seg, AffOrient.bet_one, one_smul, add_sub_cancel, hz₁]; exact c.φ.symm_apply_apply hyU.1
  have s₀ : c.φ.model.E.toBase 1 z₀ ∈ c.φ.model.E.smooth := by
    rw [hz₀]; exact (MPolyfold.mem_smoothSet_iff c.isChart hx₀).1 hs₀
  have s₁ : c.φ.model.E.toBase 1 z₁ ∈ c.φ.model.E.smooth := by
    rw [hz₁]; exact (MPolyfold.mem_smoothSet_iff c.isChart hyU.1).1 hs
  refine (D.cx_path_iff hc hyU.1 hs (hrU hyU.2).2 hf hsec o s₀ s₁ hS 1 hg1).1
    (((D.path c.isChart s₀ s₁ hS).all hc hsec hX hbump hft ho (fun s => (hrU (hsg s)).1) 0 1).1
      ((D.cx_path_iff hc hx₀ hs₀ hxS hf hsec o s₀ s₁ hS 0 hg0).2 ?_))
  exact (congrArg _ ho₀.symm).trans ((toChartOr hf hs₀ c hc hx₀).apply_symm_apply _)

end ComplexField

end GWMemoir.General
