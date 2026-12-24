import GWMemoir.G2F3

/-!
# The natural orientation at the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101: the
natural orientation); 2021 book, Definitions 6.4.1, 6.4.2, 6.6.16.

**The convention.**  For a linear Fredholm operator `D : T → K` the determinant is
`det(D) = λ(ker D) ⊗ λ*(coker D)`, `λ` the top exterior power (Definitions 6.4.1, 6.4.2).  When `T`,
`K` have complex structures and `D` is complex linear, the complex orientation of `det(D)` is the
ray of `(a₁ ∧ i a₁ ∧ … ∧ a_n ∧ i a_n) ⊗ (d₁ ∧ i d₁ ∧ … ∧ d_l ∧ i d_l)*` for complex bases `a` of
`ker D` and `d` of `coker D` (`p1ordDet`, `p1ordDet_eq`, `p1ohRay`).

* `g2f_cx_read`: a complex orientation (`P1zbCx`) at the centre of local data `P1olMd`, read in the
  chart, at a complex linear `D` which is the derivative of the principal part.
* **`g2fCx_const`**: at a point `(τ, e)`, `e` a constant, the derivative of `(τ, w) ↦ D_τ w` is
  `D(δτ, δw) = D_τ δw`.  It is complex linear for `i ⊕ J` and `J`, with kernel `ℂ ⊕ E` and cokernel
  `E` (`g2b_op_eq_zero_iff`, `g2b_cokEquiv`), and the natural orientation is the complex orientation
  of `det(D)`.
* **`G2fCxAt`**: this statement as a property of an orientation at `(τ, e)`;
  `G2fCxAt.unique`: exactly one orientation has it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongBundle Polyfold.StrongRetr
  Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

/-! ## 1. Reading a complex orientation in a chart -/

section Abs

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type} {j : V → V → V} {T : S → X → V} {J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})}

/-- The value of an orientation given by an equation. -/
theorem g2f_or_val {x : X} {p : ChartPoint B x} {hf : B.IsScFredholmSection f} {a b : p.Or f hf}
    (h : a = b) {D : ↥p.T →L[ℝ] ↥p.K} {hD : D ∈ p.linSet f} {r : Module.Ray ℝ (fredholmDet D)}
    (hb : b ⟨D, hD⟩ = r) : a ⟨D, hD⟩ = r := by
  subst h
  exact hb

/-- An orientation at a point is determined by its value, in one chart, at one linearization. -/
theorem g2f_or_unique {hf : B.IsScFredholmSection f} {x : X} {hs : x ∈ PX.smoothSet}
    {c : StrongBundleChart PX P} {hc : B.IsChart c} {hx : x ∈ c.φ.source} {o o' : Orx f hf x hs}
    {D : ↥(chartPtOf c hc hx hs).T →L[ℝ] ↥(chartPtOf c hc hx hs).K}
    {hD : D ∈ (chartPtOf c hc hx hs).linSet f} {r : Module.Ray ℝ (fredholmDet D)}
    (h : toChartOr hf hs c hc hx o ⟨D, hD⟩ = r) (h' : toChartOr hf hs c hc hx o' ⟨D, hD⟩ = r) :
    o = o' :=
  (toChartOr hf hs c hc hx).injective
    (((chartPtOf c hc hx hs).orEquivRay hf hD).injective (h.trans h'.symm))

/-- The point `x₀` in the chart of local data. -/
abbrev g2fPt {x₀ : X} (M : P1olMd B f j T (fun x v => J x v) x₀) (hs : x₀ ∈ PX.smoothSet) :
    ChartPoint B x₀ := chartPtOf M.c M.hc M.mem hs

variable {x₀ : X} (M : P1olMd B f j T (fun x v => J x v) x₀) (hs : x₀ ∈ PX.smoothSet)

/-- The complex structure of `T_{x₀}X`, read in the chart. -/
def g2fJT : ↥(g2fPt M hs).T →L[ℝ] ↥(g2fPt M hs).T :=
  p1okRT (g2fPt M hs) (p1ol_full_pT (g2fPt M hs) M.D.full) (M.D.J (M.c.φ x₀))

/-- The complex structure of the fibre over `x₀`, read in the chart. -/
def g2fJK : ↥(g2fPt M hs).K →L[ℝ] ↥(g2fPt M hs).K :=
  p1okRK (g2fPt M hs) (p1ol_full_pK (g2fPt M hs) M.D.full) (M.D.I (M.c.φ x₀))

/-- An operator `E₀ → F₀` between `T_{x₀}X` and the fibre. -/
def g2fDT (D₀ : M.c.φ.model.E 0 →L[ℝ] M.c.F 0) : ↥(g2fPt M hs).T →L[ℝ] ↥(g2fPt M hs).K :=
  p1okRD (g2fPt M hs) (p1ol_full_pK (g2fPt M hs) M.D.full) D₀

theorem g2fJT_val (v) : (g2fJT M hs v).1 = M.D.J (M.c.φ x₀) v.1 := rfl

theorem g2fJK_val (k) : (g2fJK M hs k).1 = M.D.I (M.c.φ x₀) k.1 := rfl

theorem g2fDT_val (D₀ : M.c.φ.model.E 0 →L[ℝ] M.c.F 0) (v) : (g2fDT M hs D₀ v).1 = D₀ v.1 := rfl

theorem g2f_ctr_smooth (M : P1olMd B f j T (fun x v => J x v) x₀) (hs : x₀ ∈ PX.smoothSet) :
    M.c.φ x₀ ∈ M.c.φ.model.E.smooth :=
  (MPolyfold.mem_smoothSet_iff M.c.isChart M.mem).1 hs

theorem g2fJT_sq (v) : g2fJT M hs (g2fJT M hs v) = -v :=
  p1okRT_sq _ _ (M.D.J_sq _ (mem_ball_self M.ρ_pos) (g2f_ctr_smooth M hs)) v

theorem g2fJK_sq (v) : g2fJK M hs (g2fJK M hs v) = -v :=
  p1okRK_sq _ _ (M.D.I_sq _ (mem_ball_self M.ρ_pos) (g2f_ctr_smooth M hs)) v

/-- The derivative of the principal part belongs to `Lin(f, x₀)`. -/
theorem g2fDT_mem (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    (D₀ : M.c.φ.model.E 0 →L[ℝ] M.c.F 0) (hD₀ : ∀ v, D₀ v = M.D.G' (M.c.φ x₀) v) :
    g2fDT M hs D₀ ∈ (g2fPt M hs).linSet f := by
  have hb : M.c.φ x₀ ∈ ball (M.c.φ x₀) M.ρ := mem_ball_self M.ρ_pos
  refine p1ok_mem_linSet (g2fPt M hs) hf hs hsec (D := 0) (fun m => ⟨0, fun x => map_zero _⟩)
    fun v => ?_
  have h1 := p1ol_full_scDeriv (g2fPt M hs) M.D.full hf.isScSmooth (M.D.deriv _ hb)
    (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hb)
      M.D.principal))
  have h2 : M.c.F.toBase 1 ((0 : M.c.φ.model.E 0 →L[ℝ] M.c.F.shift 0) v.1) = 0 :=
    (M.c.F.toBase 1).map_zero
  exact (hD₀ v.1).trans ((add_zero _).symm.trans (congrArg₂ (· + ·)
    (congrArg (fun A : M.c.φ.model.E 0 →L[ℝ] M.c.F 0 => A v.1) h1).symm h2.symm))

/-- **A complex orientation at the centre of local data, read in the chart.** -/
theorem g2f_cx_chart (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {o : Orx f hf x₀ hs} (ho : P1zbCx hf j T J x₀ hs o)
    (h' : ∃ D ∈ (g2fPt M hs).linSet f, ∀ v, D (g2fJT M hs v) = g2fJK M hs (D v)) :
    toChartOr hf hs M.c M.hc M.mem o =
      p1ohOr (g2fPt M hs) hf (g2fJT_sq M hs) (g2fJK_sq M hs) h' := by
  obtain ⟨JT, hE, hJT, hJK, h, hr⟩ := M.exists_str hf hsec M.mem hs (mem_ball_self M.ρ_pos)
  obtain ⟨JT', hE', hJT', hJK', h1, rfl⟩ := ho
  obtain rfl := hE.unique hE'
  exact p1ol_orTransfer_eq (p1olPt B x₀ hs) (g2fPt M hs) hf hs hJT hJK (g2fJT_sq M hs)
    (g2fJK_sq M hs) h h' (fun v => hr.1 v (g2fJT M hs v) rfl)
    fun k => hr.2 k (g2fJK M hs k) rfl

/-- **The same at the derivative `D₀` of the principal part**, when it is complex linear: the
orientation is the complex orientation of `det(D₀)`. -/
theorem g2f_cx_read (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    {o : Orx f hf x₀ hs} (ho : P1zbCx hf j T J x₀ hs o)
    (D₀ : M.c.φ.model.E 0 →L[ℝ] M.c.F 0) (hD₀ : ∀ v, D₀ v = M.D.G' (M.c.φ x₀) v)
    (hDJ : ∀ v, g2fDT M hs D₀ (g2fJT M hs v) = g2fJK M hs (g2fDT M hs D₀ v)) :
    toChartOr hf hs M.c M.hc M.mem o ⟨g2fDT M hs D₀, g2fDT_mem M hs hf hsec D₀ hD₀⟩ =
      p1ohRay (g2fPt M hs) hf (g2fJT_sq M hs) (g2fJK_sq M hs)
        (g2fDT_mem M hs hf hsec D₀ hD₀) hDJ := by
  have h' : ∃ D ∈ (g2fPt M hs).linSet f, ∀ v, D (g2fJT M hs v) = g2fJK M hs (D v) :=
    ⟨g2fDT M hs D₀, g2fDT_mem M hs hf hsec D₀ hD₀, hDJ⟩
  exact g2f_or_val (g2f_cx_chart M hs hf hsec ho h')
    (p1ohOr_apply (g2fPt M hs) hf (g2fJT_sq M hs) (g2fJK_sq M hs) h' _ hDJ)

end Abs

/-! ## 2. The points `(τ, e)` -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

/-- The operator `(δτ, δw) ↦ D_τ δw`. -/
def g2fD0 (J : E →L[ℝ] E) (τ : ℂ) : (parDom ℂ Y) 0 →L[ℝ] Z 0 :=
  (g2b_op hY hZ J τ 0).comp (ContinuousLinearMap.snd ℝ ℂ (Y 0))

theorem g2fD0_apply (τ : ℂ) (v : (parDom ℂ Y) 0) :
    g2fD0 hY hZ J τ v = g2b_op hY hZ J τ 0 v.2 := rfl

/-- It is complex linear. -/
theorem g2fD0_J (τ : ℂ) (b : ℂ) (h : Y 0) :
    g2fD0 hY hZ J τ (b, g2fPost hY J 0 h) = g2fPost hZ J 0 (g2fD0 hY hZ J τ (b, h)) := by
  refine hZ.inj (funext fun t => ?_)
  have h1 := g2b_op_rd hY hZ J τ 0
  simp only [Z.toBase_zero, Y.toBase_zero] at h1
  rw [g2fPost_rd, g2fD0_apply, g2fD0_apply]
  dsimp only
  rw [h1, h1, show R (g2fPost hY J 0 h) = fun t => J (R h t) from funext (g2fPost_rd hY J h)]
  exact g2b_dbar_clm τ (J := J) J (fun _ => rfl) (hY.c1 le_rfl h) t

/-- **At a constant map the linearization is `(δτ, δw) ↦ D_τ δw`.** -/
theorem g2fD0_deriv {x : ℂ × Y 0} (hx : 0 < x.1.re) {e : E} (he : R x.2 = fun _ => e)
    (v : ℂ × Y 0) :
    fderiv ℝ (fun u : ℂ × Y 0 => g2b_op hY hZ J (x.1 + u.1) 0 (x.2 + u.2)) 0 v =
      g2b_op hY hZ J x.1 0 v.2 := by
  have h0 : ∀ a : ℝ × ℝ, g2b_DO hY hZ (ContinuousLinearMap.id ℝ E) a 0 x.2 = 0 := fun a => by
    refine hZ.inj ?_
    have h1 := g2b_DO_rd hY hZ (ContinuousLinearMap.id ℝ E) a 0 x.2
    rw [Z.toBase_zero, Y.toBase_zero, he] at h1
    rw [h1, map_zero, g2b_D_const]
    rfl
  have h := g2fG_deriv hY hZ J (x₀ := x) (u := 0) (by simpa using hx) v
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at h
  rw [h, h0, h0, smul_zero, smul_zero, add_zero, add_zero]

variable {x : g2b_dom Y} (he : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)

local notation "MD" => g2fMd hY hZ hJ u₀ he

/-- The chart of the local data is `y ↦ y - x`, with fibre `Z`. -/
theorem g2fMd_c : (MD).c = g2b_chart u₀ Z he := rfl

/-- The complex structure of `ℂ × Y` is `i ⊕ (w ↦ J ∘ w)`. -/
theorem g2fMd_J (u v : ℂ × Y 0) :
    (MD).D.J u v = ((Complex.I * v.1, g2fPost hY J 0 v.2) : ℂ × Y 0) := rfl

/-- The complex structure of the fibre is `ξ ↦ J ∘ ξ`. -/
theorem g2fMd_I (u : ℂ × Y 0) (ξ : Z 0) : (MD).D.I u ξ = g2fPost hZ J 0 ξ := rfl

/-- The derivative of the principal part at the centre, for a constant map. -/
theorem g2fMd_deriv {e : E} (hx : R x.1.2 = fun _ => e) (v : (parDom ℂ Y) 0) :
    g2fD0 hY hZ J x.1.1 v = (MD).D.G' ((MD).c.φ x) v := by
  have e0 : ((g2b_chart u₀ Z he).φ x : (parDom ℂ Y) 0) = 0 := g2b_chart_self u₀ he
  refine (g2fD0_deriv hY hZ x.2 hx v).symm.trans ?_
  exact congrArg (fun u => fderiv ℝ (g2b_loc hY hZ J x) u v) e0.symm

/-- The linearization is complex linear, read in the chart. -/
theorem g2fMd_lin (hs : x ∈ (PB).smoothSet) (v) :
    g2fDT (MD) hs (g2fD0 hY hZ J x.1.1) (g2fJT (MD) hs v) =
      g2fJK (MD) hs (g2fDT (MD) hs (g2fD0 hY hZ J x.1.1) v) :=
  Subtype.ext (g2fD0_J hY hZ x.1.1 v.1.1 v.1.2)

/-- **The complex value at a constant map.**  An orientation `o` at the smooth point `x = (τ, e)`,
`e` a constant map, read in the chart `y ↦ y - x`, is at the linearization `D(δτ, δw) = D_τ δw` the
complex orientation of `det(D) = λ(ker D) ⊗ λ*(coker D)`, for the structures `i ⊕ J` (`g2fMd_J`)
and `J` (`g2fMd_I`). -/
def G2fCxV (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) (o : Orx SEC hf x hs) {e : E} (hx : R x.1.2 = fun _ => e) : Prop :=
  toChartOr hf hs (MD).c (MD).hc (MD).mem o
      ⟨g2fDT (MD) hs (g2fD0 hY hZ J x.1.1), g2fDT_mem (MD) hs hf hsec _
        (g2fMd_deriv hY hZ hJ u₀ he hx)⟩ =
    p1ohRay (g2fPt (MD) hs) hf (g2fJT_sq (MD) hs) (g2fJK_sq (MD) hs)
      (g2fDT_mem (MD) hs hf hsec _ (g2fMd_deriv hY hZ hJ u₀ he hx))
      (g2fMd_lin hY hZ hJ u₀ he hs)

/-- **The natural orientation at the constant maps is the complex one.** -/
theorem g2fCx_const (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) {o : Orx SEC hf x hs}
    (ho : P1zbCx (B := BB) hf (g2fj J) (g2fT R) (g2fJF hZ J) x hs o) {e : E}
    (hx : R x.1.2 = fun _ => e) : G2fCxV hY hZ hJ u₀ he hf hsec hs o hx :=
  g2f_cx_read (MD) hs hf hsec ho (g2fD0 hY hZ J x.1.1) (g2fMd_deriv hY hZ hJ u₀ he hx)
    (g2fMd_lin hY hZ hJ u₀ he hs)

/-- `x` is a smooth point `(τ, e)`, `e` a constant map, and `o` is the complex orientation there. -/
def G2fCxAt (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) (o : Orx SEC hf x hs) : Prop :=
  ∃ (h : (x : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth) (e : E) (hx : R x.1.2 = fun _ => e),
    G2fCxV hY hZ hJ u₀ h hf hsec hs o hx

theorem g2fCxAt_of (hf : (BB).IsScFredholmSection SEC) (hsec : (BB).HasScPlusSectionsThrough)
    (hs : x ∈ (PB).smoothSet) {o : Orx SEC hf x hs}
    (ho : P1zbCx (B := BB) hf (g2fj J) (g2fT R) (g2fJF hZ J) x hs o)
    (hx : ∃ e : E, R x.1.2 = fun _ => e) : G2fCxAt hY hZ hJ u₀ hf hsec hs o :=
  hx.elim fun e hx => ⟨g2b_smooth_of u₀ x hs, e, hx, g2fCx_const hY hZ hJ u₀ _ hf hsec hs ho hx⟩

/-- **There is only one complex orientation at a constant map.** -/
theorem G2fCxAt.unique {hf : (BB).IsScFredholmSection SEC}
    {hsec : (BB).HasScPlusSectionsThrough} {hs : x ∈ (PB).smoothSet} {o o' : Orx SEC hf x hs}
    (h : G2fCxAt hY hZ hJ u₀ hf hsec hs o) (h' : G2fCxAt hY hZ hJ u₀ hf hsec hs o') : o = o' := by
  obtain ⟨h1, e, hx, h2⟩ := h
  obtain ⟨h1', e', hx', h2'⟩ := h'
  obtain rfl : e = e' := congrFun (hx.symm.trans hx') 0
  exact g2f_or_unique h2 h2'

end Const

end GWMemoir
