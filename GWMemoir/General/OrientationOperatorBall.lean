import GWMemoir.General.OrientationFullCharts
import GWMemoir.General.OrientationSection

/-!
# Continuity of the complex orientation of the Cauchy–Riemann section

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Theorem 1.12 and Appendix 5.11; 2021 book, Definitions 6.6.12, 6.6.16 and 12.5.4.

At the stable maps on surfaces without nodes the orientation of `DET(∂̄_J, ·)` is the complex one.  This file
shows that it is continuous there.  The linearizations are not assumed to be onto, and the complex structures
may vary with the point.

* `OperatorPath`: along a path in a chart with full fibres, complex linear operators which differ from the
  linearizations by sc⁺-operators; **`OperatorPath.near`**, **`OperatorPath.all`**: a continuous orientation is
  the complex one everywhere on the path or nowhere;
* `OperatorBall`: such operators over a ball of the chart; `ReadsBall`; **`exists_isContOrOn_ball`**: near the
  centre the complex orientation is a continuous orientation;
* `ComplexData.HasBallAt`; **`ComplexData.isContinuousOver_of_ball`**: the complex orientations over an open set
  `R` are continuous when there are such operators at each smooth point of `R`;
* **`ComplexData.exists_orientationRep_of_ball`**: if moreover the complement of `R` is thin, the section has an
  orientation in the sense of Definition 12.5.4, over the whole space.  At the maps on noded surfaces nothing has
  to be verified.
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

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **A path in a chart with full fibres, with complex linear operators in `Lin(f, y_s)`.**  The operators
need not be onto. -/
structure OperatorPath (c : StrongBundleChart PX P) (f : X → Y) (y : ℝ → X) where
  full : P1olFull c
  smooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
    (rnPolyfold 1).IsScSmoothMap PX fun a : Fin 1 → ℝ => y (g (a 0))
  cont : Continuous y
  source : ∀ s, y s ∈ c.φ.source
  /-- The classical map which agrees with the principal part of `f` near the path. -/
  G : c.φ.model.E 0 → c.F 0
  principal : ∀ s, ∀ᶠ u in 𝓝[c.U] (c.φ (y s)), c.principal f u = G u
  /-- Its derivative at `y_s`. -/
  Bf : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  deriv : ∀ s, HasFDerivAt G (Bf s) (c.φ (y s))
  Bf_cont : Continuous Bf
  /-- The complex linear operators. -/
  L : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  L_cont : Continuous L
  /-- `L_s - DG(y_s)`. -/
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

namespace OperatorPath

variable {f : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (D : OperatorPath c f y)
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
/-- `DG(y_s) + A` belongs to `Lin(f, y_s)` for `A` an sc⁺-operator. -/
theorem op_mem (s : ℝ) (A : ScOperator c.φ.model.E c.F.shift) {M : c.φ.model.E 0 →L[ℝ] c.F 0}
    (hM : ∀ v, M v = D.Bf s v + c.F.toBase 1 (A 0 v)) :
    D.op hc s M ∈ (D.pt hc s).linSet f := by
  refine p1ok_mem_linSet (D.pt hc s) hf (D.smoothSet s) hsec (D := A 0) A.isScOperator fun v => ?_
  rw [p1ol_full_scDeriv (D.pt hc s) D.full hf.isScSmooth (D.deriv s) (D.principal s)]
  exact hM v.1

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
    have hFe : HasFDerivAt (fun u => D.G u - D.G u₀ + D₀ (u - u₀)) (Ba a) u₀ := by
      have h1 := ((D.deriv (g (a 0))).sub_const (D.G u₀)).add
        (HasFDerivAt.comp (g := D₀) (f := fun u => u - u₀) u₀ D₀.hasFDerivAt
          ((hasFDerivAt_id u₀).sub_const u₀))
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      exact (hBv a v).symm
    refine p1ol_full_lin_iff (D.pt hc (g (a 0))) D.full hSa hFe ?_ T
    have hUO : c.φ.model.O = c.U := p1ol_full_O D.full
    have hu₀ : u₀ ∈ c.φ.model.O := c.φ.mapsTo_model _ (D.source _)
    have hcs : ContinuousWithinAt c.φ.symm c.φ.model.O u₀ := c.φ.continuousOn_invFun u₀ hu₀
    have h3 : c.φ.symm u₀ = ψ a := c.φ.symm_apply_apply (D.source _)
    have hev : ∀ᶠ u in 𝓝[c.U] u₀, β (c.φ.symm u) = 1 := by
      rw [← hUO]
      exact hcs.eventually (by rw [h3]; exact hβa a)
    filter_upwards [hev, self_mem_nhdsWithin, D.principal (g (a 0))] with u hu huU hpu
    have huO : u ∈ c.φ.model.O := hUO ▸ huU
    have h4 := hv a (c.φ.symm u) (c.φ.symm_mapsTo huO) hu
    have h5 : c.φ (c.φ.symm u) = u := c.φ.apply_symm_apply huO
    rw [h5, hpu, (D.principal (g (a 0))).self_of_nhdsWithin (hUO ▸ hu₀)] at h4
    exact h4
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

end OperatorPath

/-! ## 2. Operators over a ball of a chart -/

/-- **Complex linear operators in `Lin(f, ·)` over a ball of a chart with full fibres.**  The
operators need not be onto. -/
structure OperatorBall (c : StrongBundleChart PX P) (f : X → Y) (u₀ : c.φ.model.E 0) (ρ : ℝ) where
  full : P1olFull c
  ball_sub : ball u₀ ρ ⊆ c.U
  /-- The principal part of `f`, as a classical map. -/
  G : c.φ.model.E 0 → c.F 0
  principal : ∀ u ∈ ball u₀ ρ, c.principal f u = G u
  /-- Its derivative. -/
  G' : c.φ.model.E 0 → c.φ.model.E 0 →L[ℝ] c.F 0
  deriv : ∀ u ∈ ball u₀ ρ, HasFDerivAt G (G' u) u
  deriv_cont : ContinuousOn G' (ball u₀ ρ)
  /-- The complex linear operators. -/
  L : c.φ.model.E 0 → c.φ.model.E 0 →L[ℝ] c.F 0
  L_eq : ∀ u ∈ ball u₀ ρ, u ∈ c.φ.model.E.smooth → ∃ A : ScOperator c.φ.model.E c.F.shift,
    ∀ v, L u v = G' u v + c.F.toBase 1 (A 0 v)
  /-- The complex structures of `E₀`. -/
  J : c.φ.model.E 0 → c.φ.model.E 0 →L[ℝ] c.φ.model.E 0
  J_sq : ∀ u ∈ ball u₀ ρ, u ∈ c.φ.model.E.smooth → ∀ v, J u (J u v) = -v
  /-- The complex structures of `F₀`. -/
  I : c.φ.model.E 0 → c.F 0 →L[ℝ] c.F 0
  I_sq : ∀ u ∈ ball u₀ ρ, u ∈ c.φ.model.E.smooth → ∀ v, I u (I u v) = -v
  lin : ∀ u ∈ ball u₀ ρ, u ∈ c.φ.model.E.smooth → ∀ v, L u (J u v) = I u (L u v)
  L_seg : ∀ u₁ ∈ ball u₀ ρ, u₁ ∈ c.φ.model.E.smooth → ∀ u₂ ∈ ball u₀ ρ, u₂ ∈ c.φ.model.E.smooth →
    Continuous fun s : ℝ => L (u₁ + AffOrient.bet s • (u₂ - u₁))
  J_seg : ∀ u₁ ∈ ball u₀ ρ, u₁ ∈ c.φ.model.E.smooth → ∀ u₂ ∈ ball u₀ ρ, u₂ ∈ c.φ.model.E.smooth →
    Continuous fun s : ℝ => J (u₁ + AffOrient.bet s • (u₂ - u₁))
  I_seg : ∀ u₁ ∈ ball u₀ ρ, u₁ ∈ c.φ.model.E.smooth → ∀ u₂ ∈ ball u₀ ρ, u₂ ∈ c.φ.model.E.smooth →
    Continuous fun s : ℝ => I (u₁ + AffOrient.bet s • (u₂ - u₁))

namespace OperatorBall

variable {c : StrongBundleChart PX P} {f : X → Y} {u₀ : c.φ.model.E 0} {ρ : ℝ}
  (D : OperatorBall c f u₀ ρ) {u₁ u₂ : c.φ.model.E 0} (h₁ : u₁ ∈ ball u₀ ρ)
  (s₁ : u₁ ∈ c.φ.model.E.smooth) (h₂ : u₂ ∈ ball u₀ ρ) (s₂ : u₂ ∈ c.φ.model.E.smooth)

omit D in
/-- The points of the segment. -/
def sg (u₁ u₂ : c.φ.model.E 0) (s : ℝ) : c.φ.model.E 0 := u₁ + AffOrient.bet s • (u₂ - u₁)

omit D in
theorem sg_mem {ρ' : ℝ} (h₁ : u₁ ∈ ball u₀ ρ') (h₂ : u₂ ∈ ball u₀ ρ') (s : ℝ) :
    sg u₁ u₂ s ∈ ball u₀ ρ' :=
  (convex_ball u₀ ρ').add_smul_sub_mem h₁ h₂ (AffOrient.bet_mem s)

omit D in
include s₁ s₂ in
theorem sg_smooth (s : ℝ) : sg u₁ u₂ s ∈ c.φ.model.E.smooth :=
  c.φ.model.E.smooth.add_mem s₁ (c.φ.model.E.smooth.smul_mem _ (c.φ.model.E.smooth.sub_mem s₂ s₁))

omit D in
theorem sg_cont : Continuous (sg (c := c) u₁ u₂) :=
  continuous_const.add (AffOrient.contDiff_bet.continuous.smul continuous_const)

include D in
theorem ball_O : ball u₀ ρ ⊆ c.φ.model.O := (p1ol_full_O D.full).symm ▸ D.ball_sub

/-- **The segment from `u₁` to `u₂` as a path `OperatorPath`.** -/
def path (hc : PX.IsChart c.φ) : OperatorPath c f fun s => c.φ.symm (sg u₁ u₂ s) where
  full := D.full
  smooth g hg := by
    have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
    have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ
        fun a : Fin 1 → ℝ => AffOrient.bet (g (a 0)) :=
      Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff
        ((AffOrient.contDiff_bet.comp hg).comp (contDiff_apply ℝ ℝ 0))
    exact isScSmoothMap_rn_chart_symm hc (IsScSmooth.add hd
      (isScSmooth_const_of_mem_smooth hd s₁) (IsScSmooth.smul hd hq
        (isScSmooth_const_of_mem_smooth hd (c.φ.model.E.smooth.sub_mem s₂ s₁))))
        fun a => D.ball_O (sg_mem h₁ h₂ _)
  cont := c.φ.continuousOn_invFun.comp_continuous sg_cont fun s =>
    D.ball_O (sg_mem h₁ h₂ s)
  source s := c.φ.symm_mapsTo (D.ball_O (sg_mem h₁ h₂ s))
  G := D.G
  principal s := by
    have e : c.φ (c.φ.symm (sg u₁ u₂ s)) = sg u₁ u₂ s :=
      c.φ.apply_symm_apply (D.ball_O (sg_mem h₁ h₂ s))
    rw [e]
    exact mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (sg_mem h₁ h₂ s)) D.principal)
  Bf s := D.G' (sg u₁ u₂ s)
  deriv s := by
    have e : c.φ (c.φ.symm (sg u₁ u₂ s)) = sg u₁ u₂ s :=
      c.φ.apply_symm_apply (D.ball_O (sg_mem h₁ h₂ s))
    rw [e]
    exact D.deriv _ (sg_mem h₁ h₂ s)
  Bf_cont := D.deriv_cont.comp_continuous sg_cont (sg_mem h₁ h₂)
  L s := D.L (sg u₁ u₂ s)
  L_cont := D.L_seg _ h₁ s₁ _ h₂ s₂
  A s := (D.L_eq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)).choose
  L_eq s := (D.L_eq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)).choose_spec
  J s := D.J (sg u₁ u₂ s)
  J_cont := D.J_seg _ h₁ s₁ _ h₂ s₂
  J_sq s := D.J_sq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)
  I s := D.I (sg u₁ u₂ s)
  I_cont := D.I_seg _ h₁ s₁ _ h₂ s₂
  I_sq s := D.I_sq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)
  lin s := D.lin _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)

end OperatorBall

/-- **The structures over `y`**, given at the point `p` and read in the chart `c`, are `J_y`, `I_y`
of the data `D`. -/
def ReadsBall {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y} {u₀ : c.φ.model.E 0}
    {ρ : ℝ} (D : OperatorBall c f u₀ ρ) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (p : ChartPoint B y) (JT : ↥p.T →L[ℝ] ↥p.T) (JK : ↥p.K →L[ℝ] ↥p.K) : Prop :=
  (∀ v v' : ↥(chartPtOf c hc hy hs).T, v'.1 = D.J (c.φ y) v.1 →
    JT ((chartPtOf c hc hy hs).transferT p v) = (chartPtOf c hc hy hs).transferT p v') ∧
  ∀ k k' : ↥(chartPtOf c hc hy hs).K, k'.1 = D.I (c.φ y) k.1 →
    JK ((chartPtOf c hc hy hs).transferK p k) = (chartPtOf c hc hy hs).transferK p k'

/-- **The complex orientation at a point of the segment, read in the chart.** -/
theorem cx_iff_of_ball {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y}
    {u₀ : c.φ.model.E 0} {ρ : ℝ} (D : OperatorBall c f u₀ ρ) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {u₁ u₂ : c.φ.model.E 0} (h₁ : u₁ ∈ ball u₀ ρ)
    (s₁ : u₁ ∈ c.φ.model.E.smooth) (h₂ : u₂ ∈ ball u₀ ρ) (s₂ : u₂ ∈ c.φ.model.E.smooth) (s : ℝ)
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) {y : X}
    (e : c.φ.symm (OperatorBall.sg u₁ u₂ s) = y) (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    {JT : ↥(p1olPt B y hs).T →L[ℝ] ↥(p1olPt B y hs).T}
    {JK : ↥(p1olPt B y hs).K →L[ℝ] ↥(p1olPt B y hs).K}
    (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k)
    (h : ∃ T ∈ (p1olPt B y hs).linSet f, ∀ v, T (JT v) = JK (T v))
    (hr : ReadsBall hc D hy hs (p1olPt B y hs) JT JK) :
    (D.path h₁ s₁ h₂ s₂ c.isChart).Cx hc hf hsec o s ↔
      o y hs = p1ohOr (p1olPt B y hs) hf hJT hJK h := by
  subst e
  have e1 : c.φ (c.φ.symm (OperatorBall.sg u₁ u₂ s)) = OperatorBall.sg u₁ u₂ s :=
    c.φ.apply_symm_apply (D.ball_O (OperatorBall.sg_mem h₁ h₂ s))
  have h2 := p1ol_orTransfer_eq _ (chartPtOf c hc hy hs) hf hs hJT hJK
    ((D.path h₁ s₁ h₂ s₂ c.isChart).JT_sq hc s) ((D.path h₁ s₁ h₂ s₂ c.isChart).JK_sq hc s) h
    ((D.path h₁ s₁ h₂ s₂ c.isChart).ex hc hf hsec s)
    (fun v => hr.1 v _ (by rw [e1]; rfl)) (fun k => hr.2 k _ (by rw [e1]; rfl))
  refine Iff.trans ?_ (ChartPoint.orTransfer _ (chartPtOf c hc hy hs) hf hs).apply_eq_iff_eq
  exact Eq.congr_right h2.symm

/-- The complex linear operators at a smooth point of the ball. -/
theorem OperatorBall.ex_at {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y}
    {u₀ : c.φ.model.E 0} {ρ : ℝ} (D : OperatorBall c f u₀ ρ) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (hb : c.φ y ∈ ball u₀ ρ)
    {JT : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).T}
    {JK : ↥(chartPtOf c hc hy hs).K →L[ℝ] ↥(chartPtOf c hc hy hs).K}
    (hT : ∀ v, (JT v).1 = D.J (c.φ y) v.1) (hK : ∀ k, (JK k).1 = D.I (c.φ y) k.1) :
    ∃ T ∈ (chartPtOf c hc hy hs).linSet f, ∀ v, T (JT v) = JK (T v) := by
  have hu : c.φ y ∈ c.φ.model.E.smooth := (MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs
  have hsg : OperatorBall.sg (c := c) (c.φ y) (c.φ y) 0 = c.φ y := by
    rw [OperatorBall.sg, sub_self, smul_zero, add_zero]
  have e : c.φ.symm (OperatorBall.sg (c.φ y) (c.φ y) 0) = y := by
    rw [hsg]; exact c.φ.symm_apply_apply hy
  have key : ∀ (y' : X) (hy' : y' ∈ c.φ.source) (hs' : y' ∈ PX.smoothSet)
      (_ : c.φ.symm (OperatorBall.sg (c.φ y) (c.φ y) 0) = y'),
      ∃ T ∈ (chartPtOf c hc hy' hs').linSet f, ∀ v, (T v).1 = D.L (c.φ y) v.1 := by
    rintro _ hy' hs' rfl
    exact ⟨_, (D.path hb hu hb hu c.isChart).op_mem hc hf hsec 0 _
      ((D.path hb hu hb hu c.isChart).L_eq 0), fun v => congrArg (fun u => D.L u v.1) hsg⟩
  obtain ⟨T, hTm, hT'⟩ := key y hy hs e
  refine ⟨T, hTm, fun v => Subtype.ext ?_⟩
  exact (hT' _).trans ((congrArg (D.L (c.φ y)) (hT v)).trans ((D.lin _ hb hu v.1).trans
    ((congrArg (D.I (c.φ y)) (hT' v)).symm.trans (hK _).symm)))

/-- **The complex orientation near a smooth point is continuous**: with complex linear operators over
a ball of a chart at `x₀`, there is a continuous orientation over a neighbourhood of `x₀` which at
every smooth point is the complex orientation for the structures read in the chart. -/
theorem exists_isContOrOn_ball [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
    (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) {f : X → Y}
    (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
    {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X} (hx₀ : x₀ ∈ c.φ.source)
    (hs₀ : x₀ ∈ PX.smoothSet) {ρ : ℝ} (hρ : 0 < ρ) (D : OperatorBall c f (c.φ x₀) ρ) :
    ∃ U : Set X, x₀ ∈ U ∧ U ⊆ c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) ρ ∧
      ∃ o : ∀ y (hs : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hs,
        IsContOrOn (orLocalTransport hX hbump hft hsec) U o ∧
        ∀ (y : X) (_ : y ∈ U) (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
          (JT : ↥(p1olPt B y hs).T →L[ℝ] ↥(p1olPt B y hs).T)
          (JK : ↥(p1olPt B y hs).K →L[ℝ] ↥(p1olPt B y hs).K) (hJT : ∀ v, JT (JT v) = -v)
          (hJK : ∀ k, JK (JK k) = -k) h, ReadsBall hc D hy hs (p1olPt B y hs) JT JK →
          o y hs = p1ohOr (p1olPt B y hs) hft.toIsScFredholmSection hJT hJK h := by
  have hf := hft.toIsScFredholmSection
  have hb₀ : c.φ x₀ ∈ ball (c.φ x₀) ρ := mem_ball_self hρ
  have hsm : ∀ {y}, y ∈ c.φ.source → y ∈ PX.smoothSet → c.φ y ∈ c.φ.model.E.smooth :=
    fun hy hs => (MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs
  -- the value at `x₀`
  let q := chartPtOf c hc hx₀ hs₀
  let p := p1olPt B x₀ hs₀
  let JT₀ := p1okRT q (p1ol_full_pT q D.full) (D.J (c.φ x₀))
  let JK₀ := p1okRK q (p1ol_full_pK q D.full) (D.I (c.φ x₀))
  have sT : ∀ v, JT₀ (JT₀ v) = -v := p1okRT_sq _ _ (D.J_sq _ hb₀ (hsm hx₀ hs₀))
  have sK : ∀ v, JK₀ (JK₀ v) = -v := p1okRK_sq _ _ (D.I_sq _ hb₀ (hsm hx₀ hs₀))
  obtain ⟨T, hT, hTJ⟩ := D.ex_at hc hf hsec hx₀ hs₀ hb₀ (JT := JT₀) (JK := JK₀) (fun _ => rfl)
    fun _ => rfl
  have hex := p1ok_transfer_mem q p hf hs₀ hT hTJ
  have hr₀ : ReadsBall hc D hx₀ hs₀ p (p1ohCj (q.transferT p) JT₀) (p1ohCj (q.transferK p) JK₀) :=
    ⟨fun v v' h => (p1ohCj_apply _ _ v).trans (congrArg _ (Subtype.ext h.symm)),
      fun v v' h => (p1ohCj_apply _ _ v).trans (congrArg _ (Subtype.ext h.symm))⟩
  obtain ⟨U₁, o, ho, -, hp⟩ := exists_isContOrOn (orLocalTransport hX hbump hft hsec)
    (⟨PX.smoothMk x₀ hs₀, p1ohOr p hf (p1ohCj_sq _ sT) (p1ohCj_sq _ sK) hex⟩ : OrSpace f hf)
  have hx₁ : x₀ ∈ U₁ := hp.1
  have ho₀ : p1ohOr p hf (p1ohCj_sq _ sT) (p1ohCj_sq _ sK) hex = o x₀ hs₀ := hp.2
  -- a ball in `U₁`
  have hO : c.φ x₀ ∈ c.φ.model.O := c.φ.mapsTo_model _ hx₀
  have hcs : ContinuousAt c.φ.symm (c.φ x₀) := by
    have h1 : ContinuousWithinAt c.φ.symm c.φ.model.O (c.φ x₀) := c.φ.continuousOn_invFun _ hO
    exact h1.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hb₀) D.ball_O)
  have e₀ : c.φ.symm (c.φ x₀) = x₀ := c.φ.symm_apply_apply hx₀
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (hcs.preimage_mem_nhds (by rw [e₀]; exact ho.1.mem_nhds hx₁))
  have hball : IsOpen (c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) (min r ρ)) :=
    c.φ.continuousOn_toFun.isOpen_inter_preimage c.φ.isOpen_source isOpen_ball
  have hsub : c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) (min r ρ) ⊆ U₁ := fun y hy => by
    have h1 := hrU (ball_subset_ball (min_le_left _ _) hy.2)
    have h2 : c.φ.symm (c.φ y) = y := c.φ.symm_apply_apply hy.1
    rw [mem_preimage, h2] at h1
    exact h1
  refine ⟨c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) (min r ρ),
    ⟨hx₀, mem_ball_self (lt_min hr hρ)⟩,
    fun y hy => ⟨hy.1, ball_subset_ball (min_le_right _ _) hy.2⟩, o, ho.mono_or hball hsub, ?_⟩
  intro y hyU hy hs JT JK hJT hJK h hrd
  have hy2 : c.φ y ∈ ball (c.φ x₀) ρ := ball_subset_ball (min_le_right _ _) hyU.2
  have hg0 : c.φ.symm (OperatorBall.sg (c.φ x₀) (c.φ y) 0) = x₀ := by
    rw [OperatorBall.sg, AffOrient.bet_zero, zero_smul, add_zero]; exact e₀
  have hg1 : c.φ.symm (OperatorBall.sg (c.φ x₀) (c.φ y) 1) = y := by
    rw [OperatorBall.sg, AffOrient.bet_one, one_smul, add_sub_cancel]; exact c.φ.symm_apply_apply hy
  have hU1 : ∀ s, c.φ.symm (OperatorBall.sg (c.φ x₀) (c.φ y) s) ∈ U₁ := fun s =>
    hrU (ball_subset_ball (min_le_left _ _)
      (OperatorBall.sg_mem (mem_ball_self (lt_min hr hρ)) hyU.2 s))
  have k0 := cx_iff_of_ball hc D hf hsec hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) 0 o hg0 hx₀ hs₀
    (p1ohCj_sq _ sT) (p1ohCj_sq _ sK) hex hr₀
  have k1 := cx_iff_of_ball hc D hf hsec hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) 1 o hg1 hy hs hJT hJK h hrd
  exact k1.1 (((D.path hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) c.isChart).all hc hsec hX hbump hft ho hU1
    0 1).1 (k0.2 ho₀.symm))


/-! ## 3. Continuity over the maps on surfaces without nodes -/

section Family

open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

section Local

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}

/-- **Local data for complex structures at a smooth point `x₀`**: complex linear operators over a ball of a
chart with full fibres at `x₀`, whose complex structures are the given ones read in the chart. -/
def ComplexData.HasBallAt {R : Set Obj} (J : ComplexData E f R) (x₀ : Obj) : Prop :=
  ∃ (c : StrongBundleChart X.PObj P) (hc : B.IsChart c) (ρ : ℝ) (D : OperatorBall c f (c.φ x₀) ρ),
    x₀ ∈ c.φ.source ∧ 0 < ρ ∧ ∀ (y : Obj) (hy : y ∈ c.φ.source) (hs : y ∈ X.PObj.smoothSet),
      c.φ y ∈ ball (c.φ x₀) ρ → y ∈ R →
        ReadsBall hc D hy hs (orPt B y hs) (J.JT y hs) (J.JK y hs)

end Local

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {s : FredholmSection c}

/-- **The complex orientations over `R` are continuous** when at each smooth point of `R` there are complex
linear operators over a ball of a chart with full fibres. -/
theorem ComplexData.isContinuousOver_of_ball (a : SectionRep c) (hX : a.S.A.X.PObj.IsTame)
    (hb : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {R : Set a.S.A.Obj} (hR : IsOpen R)
    (J : ComplexData a.S.A.E a.F R)
    (hl : ∀ x ∈ R, x ∈ a.S.A.X.PObj.smoothSet → J.HasBallAt x) :
    J.IsContinuousOver a hX hb hft hF := by
  have := paracompactSpace_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_pullback a.S.A.B
  have := paracompactSpace_rn_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback a.S.A.B
  intro o ho
  refine isContOrOn_of_local_or hR fun x hx hxs => ?_
  obtain ⟨c', hc', ρ, D, hx₀, hρ, hr⟩ := hl x hx hxs
  obtain ⟨U, hxU, hUs, o', ho', he⟩ := exists_isContOrOn_ball hX hb hft
    hb.hasScPlusSectionsThrough hc' hx₀ hxs hρ D
  refine ⟨U ∩ R, ⟨hxU, hx⟩, ?_⟩
  refine (ho'.mono_or (ho'.1.inter hR) inter_subset_left).congr_or fun y hy hs => ?_
  have h := J.exists_linear y hs hy.2
  exact (he y hy.1 (hUs hy.1).1 hs _ _ (J.JT_sq y hs hy.2) (J.JK_sq y hs hy.2) h
    (hr y (hUs hy.1).1 hs (hUs hy.1).2 hy.2)).trans (ho y hs hy.2).symm

/-- **The orientation of the section** from complex structures over a set with thin complement and complex
linear operators in charts with full fibres at its points. -/
theorem ComplexData.exists_orientationRep_of_ball (a : SectionRep c) (ha : ⟦a⟧ = s.1)
    (hX : a.S.A.X.PObj.IsTame) (hb : a.S.A.X.PObj.AdmitsBumpFunctions)
    (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F)
    {R : Set a.S.A.Obj} (hR : P1ohThin R) (J : ComplexData a.S.A.E a.F R)
    (hl : ∀ x ∈ R, x ∈ a.S.A.X.PObj.smoothSet → J.HasBallAt x) :
    ∃ O : OrientationRep s, O.a = a :=
  J.exists_orientationRep a ha hX hb hft hF hR
    (J.isContinuousOver_of_ball a hX hb hft hF hR.isOpen hl)

end Family

end GWMemoir.General
