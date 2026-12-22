import GWMemoir.P1Ori36

/-!
# The complex orientation is continuous along paths in a chart with full fibres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021 book,
Definition 6.6.12, Theorem 6.6.13 and Definition 6.6.16 (orientations of a section and their
transport along sc-smooth paths).

Let `c` be a strong bundle chart with full fibres and `y_s` a path in its domain, along which
the principal part of `f` agrees with a classically differentiable map `G` with `DG(y_s)`
continuous in `s` for the operator norm.  Let `L_s = DG(y_s) + (sc⁺)` be onto, continuous in `s`, and
complex linear for complex structures `J_s` of `E₀`, continuous in `s`, and `I_s` of `F₀`
(`P1olPath`).

* `P1olPath.Cx`: the orientation `o` at `y_s` is the complex orientation for `J_s`, `I_s`;
* **`P1olPath.near`**, **`P1olPath.all`**: for a continuous orientation `o` this holds for all `s` or
  for no `s`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **A path in a chart with full fibres, with complex linear operators in `Lin(f, y_s)`.** -/
structure P1olPath (c : StrongBundleChart PX P) (f : X → Y) (y : ℝ → X) where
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
  L_surj : ∀ s, Surjective (L s)
  /-- `L_s - DG(y_s)`. -/
  A : ℝ → ScOperator c.φ.model.E c.F.shift
  L_eq : ∀ s v, L s v = Bf s v + c.F.toBase 1 (A s 0 v)
  /-- The complex structures of `E₀`. -/
  J : ℝ → c.φ.model.E 0 →L[ℝ] c.φ.model.E 0
  J_cont : Continuous J
  J_sq : ∀ s v, J s (J s v) = -v
  /-- The complex structures of `F₀`. -/
  I : ℝ → c.F 0 →L[ℝ] c.F 0
  I_sq : ∀ s v, I s (I s v) = -v
  lin : ∀ s v, L s (J s v) = I s (L s v)

namespace P1olPath

variable {c : StrongBundleChart PX P} {f : X → Y} {y : ℝ → X} (D : P1olPath c f y)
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

omit D in
theorem _root_.GWMemoir.p1ol_complT {x : X} (p : ChartPoint B x) : CompleteSpace ↥p.T :=
  inferInstance

omit D in
theorem _root_.GWMemoir.p1ol_complK {x : X} (p : ChartPoint B x) : CompleteSpace ↥p.K :=
  inferInstance

omit D in
theorem ker_op {S : Submodule ℝ (c.φ.model.E 0)} {S' : Submodule ℝ (c.F 0)} (hS : ∀ v, v ∈ S)
    {T : S →L[ℝ] S'} (hT : T.IsFredholm) {M : c.φ.model.E 0 →L[ℝ] c.F 0}
    (hTM : ∀ v, (T v).1 = M v.1) : FiniteDimensional ℝ (LinearMap.ker
      (M : c.φ.model.E 0 →ₗ[ℝ] c.F 0)) := by
  have := hT.finite_ker
  rw [← p1ol_ker_sub hS hTM]
  infer_instance

section Near

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)

omit hf in
/-- **The frame at one parameter.**  In the situation of `p1ol_cx_near` at `L_{s₀}`: if
`M = DG(y_s) + A` and `L_s` lie in the ball, then `o(M)` is the ray of the frame of `ker M` exactly
when `o` is the complex orientation at `y_s`. -/
theorem frame_iff (hf : B.IsScFredholmSection f) {K : Submodule ℝ (c.φ.model.E 0)}
    {R : c.φ.model.E 0 →L[ℝ] K} {m : ℕ} {b : Fin m → K} (hb : LinearIndependent ℝ b)
    (hm : m = finrank ℝ K) {L₀ : c.φ.model.E 0 →L[ℝ] c.F 0} {ε : ℝ}
    (hinv : ∀ M ∈ ball L₀ ε, (M.prod R).IsInvertible) (s : ℝ)
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) (hLs : D.L s ∈ ball L₀ ε)
    (hcx : P1olRdP (D.pt hc s) hf (fun k => p1olW R (D.L s) (b k))
        (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s) (D.smoothSet s)))
        (D.op hc s (D.L s)) ↔ D.Cx hc hf hsec o s)
    {M : c.φ.model.E 0 →L[ℝ] c.F 0} (hMb : M ∈ ball L₀ ε)
    (hMm : D.op hc s M ∈ (D.pt hc s).linSet f) :
    P1olRdP (D.pt hc s) hf (fun k => p1olW R M (b k))
        (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s) (D.smoothSet s)))
        (D.op hc s M) ↔ D.Cx hc hf hsec o s := by
  refine Iff.trans ?_ hcx
  let N : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0 := fun t => M + t • (D.L s - M)
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, N t ∈ ball L₀ ε := fun t ht =>
    (convex_ball L₀ ε).add_smul_sub_mem hMb hLs ht
  have hNc : Continuous N := continuous_const.add (continuous_id.smul continuous_const)
  have hop : ∀ t, D.op hc s (N t) = D.op hc s M + t • (D.op hc s (D.L s) - D.op hc s M) :=
    fun t => ContinuousLinearMap.ext fun v => Subtype.ext rfl
  let u : Fin m → ℝ → ↥(D.pt hc s).T := fun k t => ⟨p1olW R (N t) (b k), D.pt_T hc s _⟩
  have key := p1ol_seg_iff (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s)
      (D.smoothSet s))) (D.pt hc s).T.subtypeL Subtype.val_injective
    (fun t => D.op hc s (N t)) ?_ (fun t ht => ?_) (fun t ht => ?_) u (fun k => ?_)
    (fun t ht k => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · have e0 : N 0 = M := by simp only [N, zero_smul, add_zero]
    have e1 : N 1 = D.L s := by simp only [N, one_smul, add_sub_cancel]
    have h0 : ∀ M', N 0 = M' → (P1olRd (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s)
        (D.smoothSet s))) (D.pt hc s).T.subtypeL Subtype.val_injective
        (fun k => (D.pt hc s).T.subtypeL (u k 0)) (D.op hc s (N 0)) ↔
        P1olRdP (D.pt hc s) hf (fun k => p1olW R M' (b k)) (toChartOr hf (D.smoothSet s) c hc
          (D.source s) (o (y s) (D.smoothSet s))) (D.op hc s M')) := by
      rintro _ rfl; exact Iff.rfl
    have h1 : ∀ M', N 1 = M' → (P1olRd (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s)
        (D.smoothSet s))) (D.pt hc s).T.subtypeL Subtype.val_injective
        (fun k => (D.pt hc s).T.subtypeL (u k 1)) (D.op hc s (N 1)) ↔
        P1olRdP (D.pt hc s) hf (fun k => p1olW R M' (b k)) (toChartOr hf (D.smoothSet s) c hc
          (D.source s) (o (y s) (D.smoothSet s))) (D.op hc s M')) := by
      rintro _ rfl; exact Iff.rfl
    exact (h0 M e0).symm.trans (key.trans (h1 _ e1))
  · have : (fun t => D.op hc s (N t)) = fun t => D.op hc s M + t • (D.op hc s (D.L s) -
      D.op hc s M) := funext hop
    rw [this]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  · rw [hop]
    exact ((D.pt hc s).convex_linSet hf).add_smul_sub_mem hMm
      (D.op_mem hc hf hsec s (D.A s) (D.L_eq s)) ht
  · intro k
    obtain ⟨v, hv⟩ := p1ol_surj (hinv _ (hN t ht)) k.1
    exact ⟨⟨v, D.pt_T hc s v⟩, Subtype.ext hv⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun t => (N t, b k)) (x := t)
      (p1olW_continuousAt (hinv _ (hN t ht)) (b k)) (hNc.prodMk continuous_const).continuousAt
  · exact Subtype.ext (p1olW_ker (hinv _ (hN t ht)) (b k))
  · exact LinearIndependent.of_comp (D.pt hc s).T.subtype (p1olW_li (hinv _ (hN t ht)) hb)
  · refine hm.trans ((p1ol_finrank_ker (hinv _ (hN t ht))).symm.trans ?_)
    have h2 := p1ol_ker_sub (D.pt_T hc s) (T := D.op hc s (N t)) (L := N t) (fun _ => rfl)
    exact (congrArg (fun S : Submodule ℝ (c.φ.model.E 0) => finrank ℝ S) h2).symm.trans
      (Submodule.finrank_map_subtype_eq _ _)

include hc in
set_option maxHeartbeats 1000000 in -- the chart points along the path are unfolded
/-- **Near `s₀` a continuous orientation is the complex one at `y_s` iff it is at `y_{s₀}`.** -/
theorem near {U : Set X} {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hx}
    (ho : IsContOrOn (orLocalTransport hX hbump hft hsec) U o) (hU : ∀ s, y s ∈ U) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, (D.Cx hc hft.toIsScFredholmSection hsec o s₀ ↔
      D.Cx hc hft.toIsScFredholmSection hsec o s) := by
  have hf := hft.toIsScFredholmSection
  have hs := D.smoothSet
  have hLm := fun s => D.op_mem hc hf hsec s (D.A s) (D.L_eq s)
  have hfd : FiniteDimensional ℝ (LinearMap.ker (D.L s₀ : c.φ.model.E 0 →ₗ[ℝ] c.F 0)) :=
    ker_op (D.pt_T hc s₀) ((D.pt hc s₀).isFredholm_of_mem_linSet hf _ (hLm s₀)) fun _ => rfl
  obtain ⟨R, hR, hRi⟩ := p1ol_exists_P (D.L_surj s₀)
  obtain ⟨m, b, hb, hm, ε, hε, hinv, hcx⟩ := p1ol_cx_near (D.J_sq s₀) (D.lin s₀) hR hRi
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
  have e4 := Metric.tendsto_nhds.1 (D.J_cont.continuousAt (x := s₀)) ε hε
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
  -- the bump function and the sc⁺-section
  let KK : Set X := (fun t : ℝ => y (s₀ + t * (s - s₀))) '' Icc 0 1
  have hKK : IsCompact KK := isCompact_Icc.image
    (D.cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hψK : ∀ a, ψ a ∈ KK := fun a => ⟨AffOrient.bet (a 0), AffOrient.bet_mem _, rfl⟩
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hKK c.φ.isOpen_source
    (by rintro _ ⟨t, -, rfl⟩; exact D.source _)
  obtain ⟨S, hS, hv⟩ := p1ok_exists_section (B := B) (n := 1) hf.isScSmooth hψ hc
    (p1ol_full_K D.full) (fun a => D.source _) (D.A s₀) hβ hβs
  have hβa : ∀ a, ∀ᶠ y' in 𝓝 (ψ a), β y' = 1 := fun a =>
    hβ1.filter_mono (nhds_le_nhdsSet (hψK a))
  have hS0 : ∀ a, IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S a)) (ψ a) := fun a => by
    have hsec := hf.isScSmooth.1.sectionAdd (hS.1.pullbackSlice a)
    refine (c.isZeroAt_iff hsec (D.source _)).2
      ((hv a _ (D.source _) (hβa a).self_of_nhds).trans ?_)
    rw [sub_self, sub_self, zero_add, map_zero, map_zero]
  let Ba : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] c.F 0 := fun a =>
    D.Bf (g (a 0)) + D.L s₀ - D.Bf s₀
  have hBa : ∀ a, Ba a ∈ ball (D.L s₀) ε := fun a => p1ok_add_sub_mem_ball (hall (hst (a 0))).2.1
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
  have hWc : ∀ k, Continuous fun a : Fin 1 → ℝ => p1olW R (Ba a) (b k) := fun k =>
    continuous_iff_continuousAt.2 fun a => ContinuousAt.comp (f := fun a => (Ba a, b k)) (x := a)
      (p1olW_continuousAt (hinv _ (hBa a)) (b k)) (hBc.prodMk continuous_const).continuousAt
  have key := p1olRd_path hf (hUc := inter_subset_right) (hVU := subset_rfl) hIC hψ hψV
    (fun a => hs _) hS hS0 (N := fun a => LinearMap.ker (Ba a : c.φ.model.E 0 →ₗ[ℝ] c.F 0))
    (v := fun k a => p1olW R (Ba a) (b k)) hWc (fun a k => p1olW_ker (hinv _ (hBa a)) (b k))
    (fun a => p1olW_li (hinv _ (hBa a)) hb)
    (fun a => hm.trans (p1ol_finrank_ker (hinv _ (hBa a))).symm)
    (fun a => p1ol_ker_fd (hinv _ (hBa a)))
    (fun a _ T hT => ⟨fun k => by
      obtain ⟨v, hv'⟩ := p1ol_surj (hinv _ (hBa a)) k.1
      exact ⟨⟨v, D.pt_T hc _ v⟩, Subtype.ext (((hTl a T).1 hT _).trans hv')⟩,
      p1ol_ker_sub (D.pt_T hc _) ((hTl a T).1 hT)⟩)
    (T₀ := D.op hc (g (pt1 0 0)) (Ba (pt1 0))) (T₁ := D.op hc (g (pt1 1 0)) (Ba (pt1 1)))
    ((hTl (pt1 0) _).2 fun _ => rfl) ((hTl (pt1 1) _).2 fun _ => rfl)
  have hend0 : ∀ s', dist s' s₀ < η → ∀ M ∈ ball (D.L s₀) ε,
      (∀ v, M v = D.Bf s' v + c.F.toBase 1 (D.A s₀ 0 v)) →
      (P1olRdP (D.pt hc s') hf (fun k => p1olW R M (b k))
        (toChartOr hf (hs s') c hc (D.source s') (o (y s') (hs s'))) (D.op hc s' M) ↔
          D.Cx hc hf hsec o s') := fun s' hs' M hM hMv => by
    have hLb : D.L s' ∈ ball (D.L s₀) ε := (hall hs').2.2.1
    refine D.frame_iff hc hsec hf hb hm hinv s' o hLb ?_ hM
      (D.op_mem hc hf hsec s' (D.A s₀) hMv)
    have i1 : CompleteSpace ↥(D.pt hc s').T := p1ol_complT _
    have i2 : CompleteSpace ↥(D.pt hc s').K := p1ol_complK _
    refine (@hcx _ hLb _ (hall hs').2.2.2 (D.pt hc s').T (D.pt hc s').K i1 i2 (D.pt_T hc s')
      (D.op hc s' (D.L s')) (fun _ => rfl) (fun k => ?_) (D.JT hc s') (fun _ => rfl) (D.JK hc s')
      (D.JT_sq hc s') (D.JK_sq hc s') (D.op_lin hc s') _ _ _ (hLm s')).trans ?_
    · obtain ⟨v, hv'⟩ := D.L_surj s' k.1
      exact ⟨⟨v, D.pt_T hc s' v⟩, Subtype.ext hv'⟩
    · exact (p1ohOr_eq_iff (D.pt hc s') hf (D.JT_sq hc s') (D.JK_sq hc s') (D.ex hc hf hsec s')
        (hLm s') (D.op_lin hc s') _).symm
  have hend := fun a : Fin 1 → ℝ => hend0 (g (a 0)) (hst (a 0)) (Ba a) (hBa a) (hBv a)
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

end P1olPath

end GWMemoir
