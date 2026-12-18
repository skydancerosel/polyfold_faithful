import GWMemoir.P1NSmInv8

/-!
# The gluing parameter of the inverse chart map on the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

## The stabilization point on the overlap

At a point `q = (a, η)` of the overlap, `τ(q) = (p, ξ)` with `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W(a)}`
(`p1nst_tau_spec`).  The point `y*(a) = M_{W(a)}⁻¹(-e₂)` (`GWMemoir.P1NSmInv8`) is mapped by
`M_{W(a)}` to `-e₂ = M_{c(a)}(e₁)`, and `u_q(-e₂) = M_c(G(e₁)) = M_c(ex(e₁, η(e₁))) = M_c(e₁)`
since the gluing is the identity away from the neck (`p1ns_gl_far`) and `η(e₁) = 0` on
`E_{u₀}` (`p1NEta_spec`).  So (**`p1nst_sharp_Ys`**)

  `M_p(ex_id(ξ)(y*(a))) = M_c(e₁)`:

`y*(a)` is the point `y♯` of the smooth chart for `t = M_c(e₁)`, and in the chart coordinates of
`Conf₃` and of a disc (`p1nst_Gv_Ys`) it solves the equation of `GWMemoir.P1NSmInv6`.

## Discs with open cores

The equation for `y♯` is solved near a point of the *open* core `ball(ψ_z(z), ε/4)` of a disc
(`GWMemoir.P1NSmInv7`).  The axioms of a section atlas only ask that the closed cores cover.
`P1OpenCores A`: every point of `S²` lies in the open core of a disc of `A`;
**`exists_atlas_openCores`**: `sphere3` has an atlas of sections at `u = id` with the discs in the
charts (`DiscsInCharts`) and with open cores covering `S²` (the construction of
`exists_sectionAtlas_discsInCharts`).

## The gluing parameter near a point of the overlap

**`p1nst_exists_aOf`**: let `r' ≤ p1nsiRad` (the radius of `GWMemoir.P1NSmInv5`) and let the
atlas of the smooth chart have open cores.  For every point `q₀` of the overlap there are an
open set `O` of `(ℝ²)³ ⊕ H₀` around the chart point `x(q₀) = (ψ_{p₀}(p₀), ξ₀)` of `τ(q₀)`, an
open `S ∋ a₀` in `0 < |a| < 1/2` and `α : O → ℂ`, sc-smooth, such that

* `α(x(q₀)) = a₀`, and `y*(α(x))` is the point `y♯(x)` for every `x ∈ O`;
* `α(x(q)) = a_q` for every `q` of the overlap with `x(q) ∈ O`, `a_q ∈ S` and `y*(a_q)` in the
  parameter ball of the disc (the `ℂ`-component of the inverse of `τ`).

## Witness

`p1nst_aOf_hyp_witness`: the radius `min(p1SmRad, p1nsiRad)` satisfies the radius hypotheses,
and `exists_atlas_openCores` gives the atlas.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (famDom IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. Atlases with open cores -/

section Cores

/-- **The open cores of the discs cover `S²`**: every point lies in the chart at the centre of a
disc, at distance `< ε/4` from the centre in that chart. -/
def P1OpenCores (A : SectionAtlas (E := E2) sphere3 ncMU) : Prop :=
  ∀ y : S2, ∃ i, y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source ∧
    extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) y ∈ p1nsiBall (A := A) i

/-- **`sphere3` has an atlas of sections at `u = id` with the discs in the charts and open cores
covering `S²`.** -/
theorem exists_atlas_openCores :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧ P1OpenCores A := by
  have hu : Continuous ncMU := contMDiff_ncMU.continuous
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : (fun w => ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹'
        (extChartAt 𝓘(ℝ, E2) (ncMU z)).source ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hu.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (ncMU z)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => hball _ _ (hplace _ p (by linarith))
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (by
      simp only [KP, mem_ofPred_eq] at hp; linarith))).2, fun y => ?_⟩
  · obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨hys, hyb⟩ := hyz
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
    have hεz := hε z
    have hwn : ‖w‖ < 1 / 4 := by
      rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
      rw [mem_preimage, Metric.mem_ball] at hyb
      rw [inv_mul_lt_iff₀ hεz]; linarith
    refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
    · have h := norm_sq_single_add_single (w 0) (w 1)
      rw [single_add_single_eq] at h
      simp only [add_sub_cancel_right]
      nlinarith [norm_nonneg w]
    · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
        rw [NodalSurface.place]
        simp only [add_sub_cancel_right]
        rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
          add_sub_cancel]
      rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]
  · obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨hys, hyb⟩ := hyz
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_, ?_⟩
    · change y ∈ (extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1).source
      rw [Equiv.symm_apply_apply]
      exact hys
    · change extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1 y ∈
        ball (extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1
          (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1)
          (ε (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1 / 4)
      rw [Equiv.symm_apply_apply]
      exact hyb

end Cores

/-! ## 2. The stabilization point on the overlap -/

section Tau

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The height of `e₁` is `0`. -/
lemma p1nsHt_pt1 : p1nsHt (pt 1) = 0 := by
  rw [p1nsHt_eq]
  simp [pt]

/-- **On the overlap the stabilization point is read at `y*(a)`**: for `q = (a, η)` in the
overlap and `τ(q) = (p, ξ)`, `0 < |a| < 1/2` and `M_p(ex_id(ξ)(y*(a))) = M_c(e₁)`. -/
theorem p1nst_sharp_Ys {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    q.down.1.1 ∈ t4kΛ ∧
      p1Mob (p1nstTau (ΦN) (Φs) q).1
        (p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1)
          (p1nsiYs s q.down.1.1)) = p1Mob c (pt 1) := by
  obtain ⟨ha0, -, hex⟩ := p1nst_tau_spec s h hS h1 hN hr' hrR' h₂ hq
  have ha : q.down.1.1 ∈ t4kΛ := ⟨ha0, p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ q.down⟩
  refine ⟨ha, ?_⟩
  rw [hex, p1nstNorm, p1Mob_p1MobInv]
  have hW : p1nstWx s q.down ha0 = p1nsW s q.down.1.1 := (p1nsW_eq s ha).symm
  rw [hW, p1nsW_Ys]
  change p1Mob c (p1NGl β q.down.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD q.down.1.2))
    (nodeSa_mobInv (nodeSa_c q.down.1.1) (-pt 2))) = _
  rw [p1nsi_mobInv_neg ha, p1ns_gl_far hβ ha _ (by rw [p1nsHt_pt1]; norm_num)]
  congr 1
  change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)),
    p1NEta hA δ h0 hmono hD q.down.1.2 (Sum.inl (pt 1))⟩ = pt 1
  rw [(p1NEta_spec hA δ h0 hmono hD q.down.1.2).2.2.2]
  exact p1NLoc.ex_zero _

/-- **The chart point of `τ(q)`** at `p₀`: `x(q) = (ψ_{p₀}(p), ξ)` in `(ℝ²)³ ⊕ H₀`. -/
def p1nstX (p₀ : p1Conf3) (z : (Φs).O) :
    ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0 :=
  (extChartAt p1I3 p₀ z.1, p1ssXi hAs δs h0s hmonos z)

/-- **On the overlap, `y*(a)` solves the equation for `y♯` in chart coordinates**, with
`t = M_c(e₁)`. -/
theorem p1nst_Gv_Ys {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) (i : Fin As.nd) (p₀ : p1Conf3)
    (hp : (p1nstTau (ΦN) (Φs) q).1 ∈ (extChartAt p1I3 p₀).source)
    (hy : p1nsiYs s q.down.1.1 ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source) :
    p1nsiGv hAs δs h0s hmonos i (p1nsiQ i) 0 p₀
      (p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦN) (Φs) q),
        extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s q.down.1.1)) = p1Mob c (pt 1) := by
  rw [p1nsiGv_chart hAs δs h0s hmonos i p₀ _ hy]
  have e : p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau (ΦN) (Φs) q).1) = (p1nstTau (ΦN) (Φs) q).1 :=
    (extChartAt p1I3 p₀).left_inv hp
  change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau (ΦN) (Φs) q).1)) _ = _
  rw [e]
  exact (p1nst_sharp_Ys s h hS h1 hN hr' hrR' h₂ hq).2

/-! ## 3. The gluing parameter near a point of the overlap -/

/-- **The `ℂ`-component of the inverse of `τ` near a point of the overlap**: for `r' ≤ p1nsiRad`
and an atlas of the smooth chart with open cores, near every `q₀` of the overlap there are a
disc `i`, an open set `O` around the chart point `x(q₀)` of `τ(q₀)` (at `p₀ = τ(q₀).1`), an open
`S ∋ a₀` in `0 < |a| < 1/2` and an sc-smooth `α` on `O` with `α(x(q₀)) = a₀`, such that
`y*(α(x))` solves the equation for `y♯` at every `x ∈ O`, and `α(x(q)) = a_q` for every `q` of
the overlap with `x(q) ∈ O`, `a_q ∈ S`, `τ(q).1` in the chart at `p₀` and `y*(a_q)` in the
parameter ball of the disc. -/
theorem p1nst_exists_aOf (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) :
    ∃ (i : Fin As.nd) (O : Set (((ScBanach.const (E2 × E2 × E2)).prod
        (p1H0 hAs δs h0s hmonos)) 0)) (S : Set ℂ)
      (α : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0 →
        (ScBanach.const ℂ) 0),
      IsOpen O ∧ p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1
          (p1nstTau (ΦN) (Φs) q₀) ∈ O ∧
      IsOpen S ∧ q₀.down.1.1 ∈ S ∧ S ⊆ t4kΛ ∧
      α (p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q₀)) =
        q₀.down.1.1 ∧
      (∀ x ∈ O, α x ∈ S ∧
        p1nsiYs s (α x) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source ∧
        extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s (α x)) ∈
          p1nsiL1 (A := As) i (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))
            (p1nsiYs s q₀.down.1.1)) ∧
        p1nsiGv hAs δs h0s hmonos i (p1nsiQ i) 0 (p1nstTau (ΦN) (Φs) q₀).1
          (x, extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s (α x))) = p1Mob c (pt 1)) ∧
      (∀ q ∈ p1nstV (ΦN) (Φs),
        p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q) ∈ O →
        q.down.1.1 ∈ S →
        (p1nstTau (ΦN) (Φs) q).1 ∈ (extChartAt p1I3 (p1nstTau (ΦN) (Φs) q₀).1).source →
        p1nsiYs s q.down.1.1 ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source →
        extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1nsiYs s q.down.1.1) ∈
          p1nsiL1 (A := As) i (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))
            (p1nsiYs s q₀.down.1.1)) →
        α (p1nstX hr' hrR' h₂ (p1nstTau (ΦN) (Φs) q₀).1 (p1nstTau (ΦN) (Φs) q)) =
          q.down.1.1) ∧
      IsScSmooth (F := ScBanach.const ℂ) O α := by
  set p₀ := (p1nstTau (ΦN) (Φs) q₀).1
  have ha₀ := (p1nst_sharp_Ys s h hS h1 hN hr' hrR' h₂ hq₀).1
  obtain ⟨i, hys, hyb⟩ := hcov (p1nsiYs s q₀.down.1.1)
  set x₀ := p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦN) (Φs) q₀)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos :=
    (p1ss_xi_lt (p1nstTau (ΦN) (Φs) q₀)).trans_le hrad
  have hsol := p1nst_Gv_Ys s h hS h1 hN hr' hrR' h₂ hq₀ i p₀ (mem_extChartAt_source p₀) hys
  obtain ⟨O, S, α, hO, hx₀O, hSo, ha₀S, hSΛ, hαx₀, hsolα, huα, hsm⟩ :=
    p1nsi_exists_aOf hAs δs h0s hmonos s ha₀ i (p1Mob c (pt 1)) p₀ hx₀t hx₀r hys hyb hsol
  refine ⟨i, O, S, α, hO, hx₀O, hSo, ha₀S, hSΛ, hαx₀, hsolα, ?_, hsm⟩
  intro q hq hxq haS hpq hyq hlq
  exact huα _ hxq _ haS hyq hlq (p1nst_Gv_Ys s h hS h1 hN hr' hrR' h₂ hq i p₀ hpq hyq)

end Tau

/-! ## 4. Witness -/

section Witness

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **Witness for the radius hypotheses of `p1nst_exists_aOf`**: `r' = min(p1SmRad, p1nsiRad)`
is positive, at most `p1SmRad` and at most `p1nsiRad`. -/
theorem p1nst_aOf_hyp_witness :
    0 < min (p1SmRad hAs δs h0s hmonos) (p1nsiRad hAs δs h0s hmonos) ∧
      min (p1SmRad hAs δs h0s hmonos) (p1nsiRad hAs δs h0s hmonos) ≤ p1SmRad hAs δs h0s hmonos ∧
      min (p1SmRad hAs δs h0s hmonos) (p1nsiRad hAs δs h0s hmonos) ≤
        p1nsiRad hAs δs h0s hmonos :=
  ⟨lt_min (p1SmRad_pos hAs δs h0s hmonos) (p1nsiRad_pos hAs δs h0s hmonos), min_le_left _ _,
    min_le_right _ _⟩

end Witness

end GWMemoir
