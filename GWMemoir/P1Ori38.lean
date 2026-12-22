import GWMemoir.P1Ori37

/-!
# Continuity of the complex orientation from data in one chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021 book,
Definition 6.6.16.

* `P1olLocal c f u₀ ρ`: over the ball `|u - u₀| < ρ` of a chart `c` with full fibres the principal
  part of `f` is a `C¹`-map `G` in the classical sense, and at the smooth points `u` of the ball there
  are operators `L_u = DG(u) + (sc⁺)` which are onto and complex linear for complex structures `J_u`,
  `I_u`; `L_u` and `J_u` are continuous along segments between smooth points;
* `P1olLocal.path`: the segments, as paths `P1olPath`;
* `P1olLoc 𝒦 x₀`: such data exist in a chart at `x₀`, and `J_u`, `I_u` are the structures of `𝒦` read in
  the chart;
* **`p1ol_contG`**: then near the smooth point `x₀` the complex orientation for `𝒦` is a continuous
  orientation;
* **`p1ol_nodal_of_loc`**: `P1okNodal 𝒥` from `𝒦` with `P1olAgree 𝒥 𝒦` and `P1olLoc 𝒦 x` at the smooth
  glued points `x` of the nodal charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

section Loc

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **Complex linear operators in `Lin(f, ·)` over a ball of a chart with full fibres.** -/
structure P1olLocal (c : StrongBundleChart PX P) (f : X → Y) (u₀ : c.φ.model.E 0) (ρ : ℝ) where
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
  L_surj : ∀ u ∈ ball u₀ ρ, u ∈ c.φ.model.E.smooth → Surjective (L u)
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

namespace P1olLocal

variable {c : StrongBundleChart PX P} {f : X → Y} {u₀ : c.φ.model.E 0} {ρ : ℝ}
  (D : P1olLocal c f u₀ ρ) {u₁ u₂ : c.φ.model.E 0} (h₁ : u₁ ∈ ball u₀ ρ)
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

/-- **The segment from `u₁` to `u₂` as a path `P1olPath`.** -/
def path (hc : PX.IsChart c.φ) : P1olPath c f fun s => c.φ.symm (sg u₁ u₂ s) where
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
  L_surj s := D.L_surj _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)
  A s := (D.L_eq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)).choose
  L_eq s := (D.L_eq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)).choose_spec
  J s := D.J (sg u₁ u₂ s)
  J_cont := D.J_seg _ h₁ s₁ _ h₂ s₂
  J_sq s := D.J_sq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)
  I s := D.I (sg u₁ u₂ s)
  I_sq s := D.I_sq _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)
  lin s := D.lin _ (sg_mem h₁ h₂ s) (sg_smooth s₁ s₂ s)

end P1olLocal

/-- **The complex orientation in another chart point**, the structures given in both. -/
theorem p1ol_orTransfer_eq {f : X → Y} {y : X} (p q : ChartPoint B y)
    (hf : B.IsScFredholmSection f) (hs : y ∈ PX.smoothSet) {JT : ↥p.T →L[ℝ] ↥p.T}
    {JK : ↥p.K →L[ℝ] ↥p.K} {JT' : ↥q.T →L[ℝ] ↥q.T} {JK' : ↥q.K →L[ℝ] ↥q.K}
    (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k) (hJT' : ∀ v, JT' (JT' v) = -v)
    (hJK' : ∀ k, JK' (JK' k) = -k) (h : ∃ T ∈ p.linSet f, ∀ v, T (JT v) = JK (T v))
    (h' : ∃ T ∈ q.linSet f, ∀ v, T (JT' v) = JK' (T v))
    (hT : ∀ v, JT (q.transferT p v) = q.transferT p (JT' v))
    (hK : ∀ k, JK (q.transferK p k) = q.transferK p (JK' k)) :
    p.orTransfer q hf hs (p1ohOr p hf hJT hJK h) = p1ohOr q hf hJT' hJK' h' := by
  have eT : p1ohCj (p.transferT q) JT = JT' := ContinuousLinearMap.ext fun v =>
    (p.transferT q).symm.injective ((((p.transferT q).symm_apply_apply _).trans (hT v)))
  have eK : p1ohCj (p.transferK q) JK = JK' := ContinuousLinearMap.ext fun v =>
    (p.transferK q).symm.injective ((((p.transferK q).symm_apply_apply _).trans (hK v)))
  obtain ⟨T, hT, hTJ⟩ := id h
  exact (p1ok_or_transfer p q hf hs hJT hJK h (p1ok_transfer_mem p q hf hs hT hTJ)).trans
    (p1ol_or_congr q hf eT eK _ _ _ _ _ _)

/-- **The structures over `y`**, given at the point `p` and read in the chart `c`, are `J_y`, `I_y`
of the data `D`. -/
def P1olRead {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y} {u₀ : c.φ.model.E 0}
    {ρ : ℝ} (D : P1olLocal c f u₀ ρ) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (p : ChartPoint B y) (JT : ↥p.T →L[ℝ] ↥p.T) (JK : ↥p.K →L[ℝ] ↥p.K) : Prop :=
  (∀ v v' : ↥(chartPtOf c hc hy hs).T, v'.1 = D.J (c.φ y) v.1 →
    JT ((chartPtOf c hc hy hs).transferT p v) = (chartPtOf c hc hy hs).transferT p v') ∧
  ∀ k k' : ↥(chartPtOf c hc hy hs).K, k'.1 = D.I (c.φ y) k.1 →
    JK ((chartPtOf c hc hy hs).transferK p k) = (chartPtOf c hc hy hs).transferK p k'

variable (B) in
/-- The chart point at `y` in the chosen chart. -/
abbrev p1olPt (y : X) (hs : y ∈ PX.smoothSet) : ChartPoint B y :=
  chartPtOf (orChart B y) (isChart_orChart y) (mem_orChart y) hs

/-- **The complex orientation at a point of the segment, read in the chart.** -/
theorem p1ol_cx_iff {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y}
    {u₀ : c.φ.model.E 0} {ρ : ℝ} (D : P1olLocal c f u₀ ρ) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {u₁ u₂ : c.φ.model.E 0} (h₁ : u₁ ∈ ball u₀ ρ)
    (s₁ : u₁ ∈ c.φ.model.E.smooth) (h₂ : u₂ ∈ ball u₀ ρ) (s₂ : u₂ ∈ c.φ.model.E.smooth) (s : ℝ)
    (o : ∀ x (hx : x ∈ PX.smoothSet), Orx f hf x hx) {y : X}
    (e : c.φ.symm (P1olLocal.sg u₁ u₂ s) = y) (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    {JT : ↥(p1olPt B y hs).T →L[ℝ] ↥(p1olPt B y hs).T}
    {JK : ↥(p1olPt B y hs).K →L[ℝ] ↥(p1olPt B y hs).K}
    (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k)
    (h : ∃ T ∈ (p1olPt B y hs).linSet f, ∀ v, T (JT v) = JK (T v))
    (hr : P1olRead hc D hy hs (p1olPt B y hs) JT JK) :
    (D.path h₁ s₁ h₂ s₂ c.isChart).Cx hc hf hsec o s ↔
      o y hs = p1ohOr (p1olPt B y hs) hf hJT hJK h := by
  subst e
  have e1 : c.φ (c.φ.symm (P1olLocal.sg u₁ u₂ s)) = P1olLocal.sg u₁ u₂ s :=
    c.φ.apply_symm_apply (D.ball_O (P1olLocal.sg_mem h₁ h₂ s))
  have h2 := p1ol_orTransfer_eq _ (chartPtOf c hc hy hs) hf hs hJT hJK
    ((D.path h₁ s₁ h₂ s₂ c.isChart).JT_sq hc s) ((D.path h₁ s₁ h₂ s₂ c.isChart).JK_sq hc s) h
    ((D.path h₁ s₁ h₂ s₂ c.isChart).ex hc hf hsec s)
    (fun v => hr.1 v _ (by rw [e1]; rfl)) (fun k => hr.2 k _ (by rw [e1]; rfl))
  refine Iff.trans ?_ (ChartPoint.orTransfer _ (chartPtOf c hc hy hs) hf hs).apply_eq_iff_eq
  exact Eq.congr_right h2.symm

/-- The complex linear operators at a smooth point of the ball. -/
theorem P1olLocal.ex_at {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y}
    {u₀ : c.φ.model.E 0} {ρ : ℝ} (D : P1olLocal c f u₀ ρ) (hf : B.IsScFredholmSection f)
    (hsec : B.HasScPlusSectionsThrough) {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
    (hb : c.φ y ∈ ball u₀ ρ)
    {JT : ↥(chartPtOf c hc hy hs).T →L[ℝ] ↥(chartPtOf c hc hy hs).T}
    {JK : ↥(chartPtOf c hc hy hs).K →L[ℝ] ↥(chartPtOf c hc hy hs).K}
    (hT : ∀ v, (JT v).1 = D.J (c.φ y) v.1) (hK : ∀ k, (JK k).1 = D.I (c.φ y) k.1) :
    ∃ T ∈ (chartPtOf c hc hy hs).linSet f, ∀ v, T (JT v) = JK (T v) := by
  have hu : c.φ y ∈ c.φ.model.E.smooth := (MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs
  have hsg : P1olLocal.sg (c := c) (c.φ y) (c.φ y) 0 = c.φ y := by
    rw [P1olLocal.sg, sub_self, smul_zero, add_zero]
  have e : c.φ.symm (P1olLocal.sg (c.φ y) (c.φ y) 0) = y := by
    rw [hsg]; exact c.φ.symm_apply_apply hy
  have key : ∀ (y' : X) (hy' : y' ∈ c.φ.source) (hs' : y' ∈ PX.smoothSet)
      (_ : c.φ.symm (P1olLocal.sg (c.φ y) (c.φ y) 0) = y'),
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
theorem p1ol_local [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
    [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
      (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
    (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) {f : X → Y}
    (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
    {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X} (hx₀ : x₀ ∈ c.φ.source)
    (hs₀ : x₀ ∈ PX.smoothSet) {ρ : ℝ} (hρ : 0 < ρ) (D : P1olLocal c f (c.φ x₀) ρ) :
    ∃ U : Set X, x₀ ∈ U ∧ U ⊆ c.φ.source ∩ c.φ ⁻¹' ball (c.φ x₀) ρ ∧
      ∃ o : ∀ y (hs : y ∈ PX.smoothSet), Orx f hft.toIsScFredholmSection y hs,
        IsContOrOn (orLocalTransport hX hbump hft hsec) U o ∧
        ∀ (y : X) (_ : y ∈ U) (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet)
          (JT : ↥(p1olPt B y hs).T →L[ℝ] ↥(p1olPt B y hs).T)
          (JK : ↥(p1olPt B y hs).K →L[ℝ] ↥(p1olPt B y hs).K) (hJT : ∀ v, JT (JT v) = -v)
          (hJK : ∀ k, JK (JK k) = -k) h, P1olRead hc D hy hs (p1olPt B y hs) JT JK →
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
  have hr₀ : P1olRead hc D hx₀ hs₀ p (p1ohCj (q.transferT p) JT₀) (p1ohCj (q.transferK p) JK₀) :=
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
  have hg0 : c.φ.symm (P1olLocal.sg (c.φ x₀) (c.φ y) 0) = x₀ := by
    rw [P1olLocal.sg, AffOrient.bet_zero, zero_smul, add_zero]; exact e₀
  have hg1 : c.φ.symm (P1olLocal.sg (c.φ x₀) (c.φ y) 1) = y := by
    rw [P1olLocal.sg, AffOrient.bet_one, one_smul, add_sub_cancel]; exact c.φ.symm_apply_apply hy
  have hU1 : ∀ s, c.φ.symm (P1olLocal.sg (c.φ x₀) (c.φ y) s) ∈ U₁ := fun s =>
    hrU (ball_subset_ball (min_le_left _ _)
      (P1olLocal.sg_mem (mem_ball_self (lt_min hr hρ)) hyU.2 s))
  have k0 := p1ol_cx_iff hc D hf hsec hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) 0 o hg0 hx₀ hs₀
    (p1ohCj_sq _ sT) (p1ohCj_sq _ sK) hex hr₀
  have k1 := p1ol_cx_iff hc D hf hsec hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) 1 o hg1 hy hs hJT hJK h hrd
  exact k1.1 (((D.path hb₀ (hsm hx₀ hs₀) hy2 (hsm hy hs) c.isChart).all hc hsec hX hbump hft ho hU1
    0 1).1 (k0.2 ho₀.symm))

end Loc

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}

/-- **Local data for `𝒦` at a smooth point `x₀`**: complex linear operators over a ball of a chart
with full fibres at `x₀`, whose complex structures are those of `𝒦` read in the chart. -/
def P1olLoc {R : Set Obj} (𝒦 : P1ohCxStr E f R) (x₀ : Obj) : Prop :=
  ∃ (c : StrongBundleChart X.PObj P) (hc : B.IsChart c) (ρ : ℝ) (D : P1olLocal c f (c.φ x₀) ρ),
    x₀ ∈ c.φ.source ∧ 0 < ρ ∧ ∀ (y : Obj) (hy : y ∈ c.φ.source) (hs : y ∈ X.PObj.smoothSet),
      c.φ y ∈ ball (c.φ x₀) ρ → y ∈ R →
        P1olRead hc D hy hs (orPt B y hs) (𝒦.JT y hs) (𝒦.JK y hs)

/-- **Continuity from the local data.** -/
theorem p1ol_contG {R : Set Obj} (hF : E.IsScFredholmSectionFunctor f) (hX : X.PObj.IsTame)
    (hbump : X.PObj.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)
    (𝒦 : P1ohCxStr E f R) {x₀ : Obj} (hs₀ : x₀ ∈ X.PObj.smoothSet) (h : P1olLoc 𝒦 x₀) :
    P1olContG hF (p1onL hX hbump hft) 𝒦 x₀ := by
  have := paracompactSpace_rn_prod X.PObj
  have := paracompactSpace_rn_pullback B
  have := paracompactSpace_rn_rn_prod X.PObj
  have := paracompactSpace_rn_rn_pullback B
  obtain ⟨c, hc, ρ, D, hx₀, hρ, hr⟩ := h
  obtain ⟨U, hxU, hUs, o, ho, he⟩ := p1ol_local hX hbump hft hbump.hasScPlusSectionsThrough hc hx₀
    hs₀ hρ D
  exact ⟨U, hxU, o, ho, fun y hyU hyR hs h' => he y hyU (hUs hyU).1 hs _ _ _ _ h'
    (hr y (hUs hyU).1 hs (hUs hyU).2 hyR)⟩

end Ep

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

/-- **The orientation over the glued points from local data**: if `𝒦` extends `𝒥` and at every
smooth glued point of the nodal charts there are complex linear operators over a ball of a chart
with full fibres, for the structures of `𝒦`, then `P1okNodal 𝒥`. -/
theorem p1ol_nodal_of_loc (𝒥 : P1okCxT D In h322 N hT k' δ') (𝒦 : P1olCxT D In h322 N hT k' δ')
    (ha : P1olAgree D In h322 N hT k' δ' 𝒥 𝒦)
    (hl : ∀ x ∈ p1ohR D In h322 N hT ∩ (p1okSm D In h322 N hT)ᶜ,
      x ∈ (p1ohMX D In h322 N hT).X.PObj.smoothSet → P1olLoc 𝒦 x) :
    P1okNodal D In h322 N hT k' δ' 𝒥 :=
  p1ol_nodal_of D In h322 N hT k' δ' 𝒥 𝒦 ha fun x hx hs =>
    p1ol_contG _ (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
      (p1ori_fredholmTame D In h322 N hT k' δ') 𝒦 hs (hl x hx hs)

end Model

end GWMemoir
