import GWMemoir.General.OrientationField

/-!
# Orientations along a path of points and of operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.11; 2021 book, §6.6 (Lemma 6.6.5, Definition 6.6.12,
Theorem 6.6.13).

Let `y_s` be a path of smooth points in a chart with full fibres and `L_s ∈ Lin(f, y_s)` operators `E₀ → F₀` which depend
continuously on `s` in the operator norm.  A continuous orientation of the section `f`, read at `L_s`, is then compared with an
orientation `θ` of the determinants of the Fredholm operators near `L_{s₀}`: the two agree at `L_s` for `s` near `s₀` if and only if
they agree at `L_{s₀}`.

## Main results

* `OperatorLine`: the points and the operators; `OperatorLine.read`: an orientation read at `L_s`.
* **`OperatorLine.eventually_read_iff`**: the comparison with an orientation of the determinants.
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

/-- **A path of smooth points in a chart with full fibres, with operators `L_s ∈ Lin(f, y_s)`.** -/
structure OperatorLine (c : StrongBundleChart PX P) (f : X → Y) (y : ℝ → X) where
  full : P1olFull c
  smooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
    (rnPolyfold 1).IsScSmoothMap PX fun a : Fin 1 → ℝ => y (g (a 0))
  cont : Continuous y
  source : ∀ s, y s ∈ c.φ.source
  /-- The sc-derivative of the principal part of `f` at `y_s`. -/
  Bf : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  deriv : ∀ s z, c.φ.model.E.toBase 1 z = c.φ (y s) → scDeriv c.U (c.principal f ∘ r c.R) z = Bf s
  Bf_cont : Continuous Bf
  /-- The operators. -/
  L : ℝ → c.φ.model.E 0 →L[ℝ] c.F 0
  L_cont : Continuous L
  /-- `L_s - Df(y_s)`. -/
  A : ℝ → ScOperator c.φ.model.E c.F.shift
  L_eq : ∀ s v, L s v = Bf s v + c.F.toBase 1 (A s 0 v)

namespace OperatorLine

variable {f : X → Y} {c : StrongBundleChart PX P} {y : ℝ → X} (D : OperatorLine c f y)
  (hc : B.IsChart c) (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
include D

theorem smoothSet (s : ℝ) : y s ∈ PX.smoothSet :=
  mem_smoothSet_of_isScSmoothMap (D.smooth (fun _ => s) contDiff_const) 0

/-- The chart point at `y_s`. -/
abbrev pt (s : ℝ) : ChartPoint B (y s) := chartPtOf c hc (D.source s) (D.smoothSet s)

/-- An operator `E₀ → F₀` between `T_{y_s}X` and the fibre. -/
def op (s : ℝ) (M : c.φ.model.E 0 →L[ℝ] c.F 0) : ↥(D.pt hc s).T →L[ℝ] ↥(D.pt hc s).K :=
  p1okRD (D.pt hc s) (fun k => p1ol_full_pK (D.pt hc s) D.full k) M

theorem op_coe (s : ℝ) (M) (v) : (D.op hc s M v).1 = M v.1 := rfl

include hf hsec in
/-- `Df(y_s) + A` belongs to `Lin(f, y_s)` for `A` an sc⁺-operator. -/
theorem op_mem (s : ℝ) (A : ScOperator c.φ.model.E c.F.shift) {M : c.φ.model.E 0 →L[ℝ] c.F 0}
    (hM : ∀ v, M v = D.Bf s v + c.F.toBase 1 (A 0 v)) :
    D.op hc s M ∈ (D.pt hc s).linSet f := by
  refine p1ok_mem_linSet (D.pt hc s) hf (D.smoothSet s) hsec (D := A 0) A.isScOperator fun v => ?_
  exact (hM v.1).trans (congrArg (fun T : c.φ.model.E 0 →L[ℝ] c.F 0 => T v.1 + c.F.toBase 1 (A 0 v.1))
    (D.deriv s _ (D.pt hc s).toBase_z).symm)

/-- **The orientation `o`, read at the operator `L_s`.** -/
def read (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) (s : ℝ) : Module.Ray ℝ (fredholmDet (D.L s)) :=
  fullRead (D.pt hc s) D.full (toChartOr hf (D.smoothSet s) c hc (D.source s) (o (y s) (D.smoothSet s)))
    (D.op_mem hc hf hsec s (D.A s) (D.L_eq s)) (M := D.L s) fun _ => rfl

include hc hf hsec in
theorem isFredholm (s : ℝ) : (D.L s).IsFredholm :=
  isFredholm_of_full (D.pt hc s) D.full hf (D.op_mem hc hf hsec s (D.A s) (D.L_eq s)) fun _ => rfl

section Near

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
  (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)

set_option maxHeartbeats 1600000 in -- the chart points along the path are unfolded
/-- **The comparison of a continuous orientation with an orientation `θ` of the determinants near `L_{s₀}`**: they agree at `L_s`,
`s` near `s₀`, if and only if they agree at `L_{s₀}`. -/
theorem eventually_read_iff (s₀ : ℝ) : ∃ ε > 0, ∃ hC : ∀ T ∈ ball (D.L s₀) ε, T.IsFredholm,
    ∀ θ : LineOrientation (DetOn (ball (D.L s₀) ε) hC), ∀ {U : Set X}
      {o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection x hx},
      IsContOrOn (orLocalTransport hX hbump hft hsec) U o → (∀ s, y s ∈ U) →
      ∀ᶠ s in 𝓝 s₀, ∃ (h₀ : D.L s₀ ∈ ball (D.L s₀) ε) (h : D.L s ∈ ball (D.L s₀) ε),
        (D.read hc hft.toIsScFredholmSection hsec o s₀ = θ ⟨D.L s₀, h₀⟩ ↔
          D.read hc hft.toIsScFredholmSection hsec o s = θ ⟨D.L s, h⟩) := by
  have hf := hft.toIsScFredholmSection
  have hs := D.smoothSet
  have hLm := fun s => D.op_mem hc hf hsec s (D.A s) (D.L_eq s)
  have hLF : ∀ s, (D.L s).IsFredholm := D.isFredholm hc hf hsec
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
  refine ⟨ε, hε, hC, fun θ U o ho hU => ?_⟩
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
  obtain ⟨η, hη, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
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
  have hend0 : ∀ s', dist s' s₀ < η → ∀ M (hM : M ∈ C) (hMm : D.op hc s' M ∈ (D.pt hc s').linSet f) (hLb : D.L s' ∈ C),
      (fullRead (D.pt hc s') D.full (toChartOr hf (hs s') c hc (D.source s') (o (y s') (hs s')))
        hMm (M := M) (fun _ => rfl) = θ ⟨M, hM⟩ ↔ D.read hc hf hsec o s' = θ ⟨D.L s', hLb⟩) := fun s' _ M hM hMm hLb =>
    fullRead_iff (D.pt hc s') D.full _ hCc θ hMm (hLm s') (fun _ => rfl) (fun _ => rfl) hM hLb
  have hend := fun a : Fin 1 → ℝ => hend0 (g (a 0)) (hst (a 0)) (Ba a) (hBa a) (hBm a) (hall (hst (a 0))).2.2
  have h0' : g (pt1 0 0) = s₀ := by
    change s₀ + AffOrient.bet 0 * (s - s₀) = _
    rw [AffOrient.bet_zero, zero_mul, add_zero]
  have h1' : g (pt1 1 0) = s := by
    change s₀ + AffOrient.bet 1 * (s - s₀) = _
    rw [AffOrient.bet_one, one_mul, add_sub_cancel]
  have hr : ∀ {s₁ s₂ : ℝ} (e : s₁ = s₂) (h₁ : D.L s₁ ∈ C) (h₂ : D.L s₂ ∈ C),
      (D.read hc hf hsec o s₁ = θ ⟨D.L s₁, h₁⟩ ↔ D.read hc hf hsec o s₂ = θ ⟨D.L s₂, h₂⟩) := by
    rintro s₁ _ rfl _ _; exact Iff.rfl
  have := (hend (pt1 0)).symm.trans (key.trans (hend (pt1 1)))
  exact ⟨hL₀C, (hall (mem_ball.1 hsη)).2.2, (hr h0'.symm _ _).trans (this.trans (hr h1' _ _))⟩

end Near

end OperatorLine

end GWMemoir.General
