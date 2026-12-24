import GWMemoir.General.LiftedFormReadings

/-!
# The glued forms depend sc-smoothly on the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.4, the hat gluing (2.18), and
Section 3.6, formula (3.9).  Let `ξ(z)` be a family of `(0,1)`-forms along `u` which is sc-smooth near every
point of `S` which is not nodal, and `a(z)` a family of gluing parameters.  The forms `⊕̂_{a(z)} ξ(z)` along the
glued maps `⊕_{a(z)} u`, pulled back to `S°`, are sc-smooth near every point which is not nodal.

* `SurfFormAt.value`: the values of a sc-smooth family of forms on a coordinate field;
* `ScFormAt.compSurf`: the composition of a function on a surface with a smooth family of maps;
* **`surfFormAt_glueForm`**: the family of the glued forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart

private instance finrankE2 : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {x₀ : X 0} {y₀ : S.S}

/-! ## 1. Values of forms -/

/-- **The values of a sc-smooth family of forms** on the vector with the coordinate `c(θ(x), y)`, read in a
chart `ψ` of `Q`. -/
theorem SurfFormAt.value (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {w : X 0 → S.S → Q} {Ξ : X 0 → S.S → E2 →L[ℝ] E}
    (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀) {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε}
    (hw : SurfScAt (A := E2) (E := E) ε e0 emono w x₀ y₀) {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N')
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {κ : OpenPartialHomeomorph S.S ℂ}
    (hκ : P1soHolChart S κ) (hy₀ : y₀ ∈ κ.source) {c : P × S.S → ℂ}
    (hc : ∀ᶠ y in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ c y)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hs : w x₀ y₀ ∈ ψ.source) :
    ScFormAt k δ h0 hmono (fun x z => rd ψ (w x (ofPlane (A := E2) y₀ z)) (Ξ x (ofPlane (A := E2) y₀ z)
      (Dsymm κ (κ (ofPlane (A := E2) y₀ z)) (c (θ x, ofPlane (A := E2) y₀ z))))) x₀
      (toPlane (A := E2) y₀ y₀) := by
  set q₀ := w x₀ y₀ with hq₀
  set ψ₀ := chartAt E q₀ with hψ₀
  have hψ₀m : ψ₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q₀
  have hq₀s : q₀ ∈ ψ₀.source := mem_chart_source E q₀
  let vec : P × ℂ → ℂ := fun v => fderiv ℝ (fun t => toPlane (A := E2) y₀ (κ.symm t))
    (κ (ofPlane (A := E2) y₀ v.2)) (c (v.1, ofPlane (A := E2) y₀ v.2))
  let Φ : (P × ℂ) × E → (ℂ →L[ℝ] E) →L[ℝ] E := fun v =>
    (chg ψ₀ ψ v.2).comp (ContinuousLinearMap.apply ℝ E (vec v.1))
  have hκr : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), ofPlane (A := E2) y₀ z ∈ κ.source :=
    (tendsto_ofPlane (A := E2) y₀).eventually (κ.open_source.mem_nhds hy₀)
  have hto := (tendsto_ofPlane (A := E2) y₀).eventually (contMDiffAt_toPlane (A := E2) y₀)
  have hvec : ∀ᶠ v in 𝓝 (θ x₀, toPlane (A := E2) y₀ y₀), ContDiffAt ℝ ∞ vec v := by
    have t2 : Tendsto (fun v : P × ℂ => v.2) (𝓝 (θ x₀, toPlane (A := E2) y₀ y₀))
      (𝓝 (toPlane (A := E2) y₀ y₀)) := continuousAt_snd
    filter_upwards [contDiffAt_read_pair (A₁ := E2) hc, t2.eventually hκr, t2.eventually hto,
      t2.eventually (contMDiffAt_ofPlane (A := E2) y₀)] with v g1 g2 g3 g4
    have a1 : ContDiffAt ℝ ∞ (fun z => κ (ofPlane (A := E2) y₀ z)) v.2 :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := κ) v.2 (hκ.smooth _ g2) g4)
    have a2 : ContDiffAt ℝ ∞ (fun t => toPlane (A := E2) y₀ (κ.symm t)) (κ (ofPlane (A := E2) y₀ v.2)) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := toPlane (A := E2) y₀)
        (κ (ofPlane (A := E2) y₀ v.2)) ?_ (hκ.smooth_symm _ (κ.map_source g2)))
      rw [κ.left_inv g2]; exact g3
    have a3 : ContDiffAt ℝ ∞ (fun v : P × ℂ => fderiv ℝ (fun t => toPlane (A := E2) y₀ (κ.symm t))
        (κ (ofPlane (A := E2) y₀ v.2))) v :=
      ContDiffAt.comp (g := fun z => fderiv ℝ (fun t => toPlane (A := E2) y₀ (κ.symm t))
        (κ (ofPlane (A := E2) y₀ z))) v (ContDiffAt.comp v.2 (a2.fderiv_right (by simp)) a1) contDiffAt_snd
    exact a3.clm_apply g1
  have hΦ : ∀ᶠ v in 𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀), ContDiffAt ℝ ∞ Φ v := by
    have t1 : Tendsto (fun v : (P × ℂ) × E => v.1) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀))
      (𝓝 (θ x₀, toPlane (A := E2) y₀ y₀)) := continuousAt_fst
    have t3 : Tendsto (fun v : (P × ℂ) × E => v.2) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀))
      (𝓝 (ψ₀ q₀)) := continuousAt_snd
    have n2 : ∀ᶠ e in 𝓝 (ψ₀ q₀), e ∈ ψ₀.target ∧ ψ₀.symm e ∈ ψ.source := by
      refine Filter.Eventually.and (ψ₀.open_target.mem_nhds (ψ₀.map_source hq₀s))
        ((ψ₀.continuousAt_symm (ψ₀.map_source hq₀s)).eventually (ψ.open_source.mem_nhds ?_))
      rwa [ψ₀.left_inv hq₀s]
    filter_upwards [t1.eventually hvec, t3.eventually n2] with v g1 g4
    have d1 : ContDiffAt ℝ ∞ (fun v : (P × ℂ) × E => chg ψ₀ ψ v.2) v :=
      ContDiffAt.comp v (contDiffAt_chg hψ₀m hψ g4.1 g4.2) contDiffAt_snd
    exact d1.clm_comp ((ContinuousLinearMap.apply ℝ E).contDiff.contDiffAt.comp v
      (ContDiffAt.comp v g1 contDiffAt_fst))
  have k2 := hF.2.mulSmooth hk2 hk3 hw.2 hN' hx₀ hθ (Φ := Φ) (by
    have e : extChartAt 𝓘(ℝ, E) (w x₀ y₀) (w x₀ (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀))) = ψ₀ q₀ := by
      rw [ofPlane_toPlane_self]; rfl
    rw [e]; exact hΦ)
  refine k2.congr ?_
  have hz := tendsto_pair_ofPlane (A₁ := E2) x₀ y₀
  have hz2 : Tendsto (fun v : X 0 × ℂ => v.2) (𝓝 (x₀, toPlane (A := E2) y₀ y₀))
    (𝓝 (toPlane (A := E2) y₀ y₀)) := continuousAt_snd
  have c1 := (Tendsto.comp hw.1 hz).eventually ((ψ₀.open_source.inter ψ.open_source).mem_nhds ⟨hq₀s, hs⟩)
  filter_upwards [c1, hz2.eventually hκr, hz2.eventually hto, hz2.eventually
    ((tendsto_ofPlane (A := E2) y₀).eventually (eventually_dOf_dTo (A := E2) y₀)),
    hz2.eventually (eventually_toPlane_ofPlane (A := E2) y₀)] with v h1 h2 h3 h4 h5
  obtain ⟨h1, h1'⟩ : w v.1 (ofPlane (A := E2) y₀ v.2) ∈ ψ₀.source ∧
    w v.1 (ofPlane (A := E2) y₀ v.2) ∈ ψ.source := h1
  set y := ofPlane (A := E2) y₀ v.2 with hy
  have e1 : vec (θ v.1, v.2) = dTo (A := E2) y₀ y (Dsymm κ (κ y) (c (θ v.1, y))) := by
    have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (toPlane (A := E2) y₀) (κ.symm (κ y)) := by
      rw [κ.left_inv h2]; exact h3.mdifferentiableAt (by simp)
    have a2 := mfderiv_comp (κ y) a1 ((hκ.smooth_symm _ (κ.map_source h2)).mdifferentiableAt (by simp))
    rw [κ.left_inv h2] at a2
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (c (θ v.1, y))) (mfderiv_eq_fderiv.symm.trans a2)
  have e2 : dOf (A := E2) y₀ v.2 (vec (θ v.1, v.2)) = Dsymm κ (κ y) (c (θ v.1, y)) := by
    rw [e1]
    have := congrArg (fun L : E2 →L[ℝ] E2 => L (Dsymm κ (κ y) (c (θ v.1, y)))) h4
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rwa [h5] at this
  change chg ψ₀ ψ (ψ₀ (w v.1 y)) (surfRead (w v.1) (Ξ v.1) (w x₀ y₀) y₀ v.2 (vec (θ v.1, v.2))) = _
  simp only [surfRead, ContinuousLinearMap.comp_apply]
  rw [e2, ← hy]
  exact (rd_trans hψ₀m hψ h1 h1' _).symm

/-- **The composition with a smooth family of local diffeomorphisms of surfaces.** -/
theorem ScFormAt.compSurf {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : X 0 → S.S → V} {N' : Set (X 0)} (hN' : IsOpen N')
    (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {G : P × S.S → S.S}
    (hF : ScFormAt k δ h0 hmono (fun x z => F x (ofPlane (A := E2) (G (θ x₀, y₀)) z)) x₀
      (toPlane (A := E2) (G (θ x₀, y₀)) (G (θ x₀, y₀))))
    (hG : ∀ᶠ y in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G y)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ x₀, y)) y₀)) :
    ScFormAt k δ h0 hmono (fun x z => F x (G (θ x, ofPlane (A := E2) y₀ z))) x₀ (toPlane (A := E2) y₀ y₀) := by
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)
  have hpc : ContinuousAt (fun y : X 0 × S.S => ((θ y.1, y.2) : P × S.S)) (x₀, y₀) :=
    (hθc.comp (x := (x₀, y₀)) continuousAt_fst).prodMk continuousAt_snd
  have hGc : ContinuousAt (fun y : X 0 × S.S => G (θ y.1, y.2)) (x₀, y₀) :=
    ContinuousAt.comp (g := G) (f := fun y : X 0 × S.S => ((θ y.1, y.2) : P × S.S))
      hG.self_of_nhds.continuousAt hpc
  set y₁ := G (θ x₀, y₀) with hy₁
  have hinj' : Function.Injective (fderiv ℝ (fun z => toPlane (A := E2) y₁
      (G (θ x₀, ofPlane (A := E2) y₀ z))) (toPlane (A := E2) y₀ y₀)) := by
    have h1 := (fderiv_read_map (A := E2) hG).self_of_nhds
    dsimp only at h1
    rw [ofPlane_toPlane_self] at h1
    rw [h1]
    exact (injective_mfderiv_toPlane (A := E2) y₁).comp (hinj.comp (injective_mfderiv_ofPlane (A := E2) y₀))
  refine (hF.comp (z₀ := toPlane (A := E2) y₀ y₀) hN' hx₀ hθ
    (G := fun w : P × ℂ => toPlane (A := E2) y₁ (G (w.1, ofPlane (A := E2) y₀ w.2)))
    (contDiffAt_read_map hG) (by rw [ofPlane_toPlane_self]) hinj').congr ?_
  filter_upwards [(Tendsto.comp hGc (tendsto_pair_ofPlane (A₁ := E2) x₀ y₀)).eventually
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₁)] with v h1
  have e1 : ofPlane (A := E2) y₁ (toPlane (A := E2) y₁ (G (θ v.1, ofPlane (A := E2) y₀ v.2))) =
      G (θ v.1, ofPlane (A := E2) y₀ v.2) := ofPlane_toPlane h1
  simp only [e1]

/-! ## 2. The glued forms -/

section Glued

open SmallDiskStructure

variable {u : S.S → Q} {A : HolAtlas (E := E) S u} {𝒟 : SmallDiskStructure S} {β : ℝ → ℝ}

private lemma contDiffAt_weight_joint (hβ : IsCutoff β) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => weight β q.1 q.2) (w, z) :=
  hβ.smooth.contDiffAt.comp (w, z) (((contDiffAt_radius hz).comp (w, z) contDiffAt_snd).sub
    (((contDiffAt_radius hw).comp (w, z) contDiffAt_fst).div_const _))

section Geometry

variable {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : X 0 → P}
  (hθ : IsScSmooth (F := ScBanach.const P) N θ) {C : P → (S.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
  {c : X 0 → PlumbingPar S} (hc : ∀ z ∈ N, (c z).1 = C (θ z)) {p₀ : S.S}

include hN hx₀ hθ hC hc in
/-- The points near a point of `S°` which is not nodal stay in the domains `S°` of nearby parameters. -/
theorem eventually_mem_dom_family (hp : p₀ ∈ 𝒟.dom (c x₀)) (hn : p₀ ∉ nodalPts S) :
    ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.2 ∈ 𝒟.dom (c w.1) := by
  have h1 : ∀ x : nodalPts S, ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), (c w.1).at' x ≠ 0 →
      w.2 ∉ 𝒟.cdisk x ‖(c w.1).at' x‖ := fun x => by
    have hcx := continuousAt_plumbing hN hx₀ hθ hC hc x
    by_cases hx : p₀ ∈ 𝒟.cdisk x ‖(c x₀).at' x‖
    · have h0x : (c x₀).at' x = 0 := by
        by_contra h0; exact hp x h0 hx
      have h2 : ‖𝒟.chart x p₀‖ ≤ 0 := by simpa [h0x] using hx.2
      exact absurd (by
        rw [(𝒟.chart x).injOn hx.1 (𝒟.mem x) ((norm_le_zero_iff.1 h2).trans (𝒟.zero x).symm)]
        exact x.2) hn
    · obtain ⟨r, h2, h3, h4⟩ : ∃ r, ‖(c x₀).at' x‖ < r ∧ r < 1 ∧ p₀ ∉ 𝒟.cdisk x r := by
        by_cases hs : p₀ ∈ (𝒟.chart x).source
        · have h5 : ‖(c x₀).at' x‖ < ‖𝒟.chart x p₀‖ := not_le.1 fun h6 => hx ⟨hs, h6⟩
          obtain ⟨r, h6, h7⟩ := exists_between (lt_min h5 ((c x₀).norm_lt x))
          exact ⟨r, h6, h7.trans_le (min_le_right _ _), fun h8 =>
            absurd h8.2 (not_le.2 (h7.trans_le (min_le_left _ _)))⟩
        · obtain ⟨r, h6, h7⟩ := exists_between ((c x₀).norm_lt x)
          exact ⟨r, h6, h7, fun h8 => hs h8.1⟩
      have e1 : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), ‖(c w.1).at' x‖ < r :=
        (continuousAt_fst (p := (x₀, p₀))).eventually (hcx.norm.eventually_lt continuousAt_const h2)
      have e2 : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.2 ∉ 𝒟.cdisk x r :=
        (continuousAt_snd (p := (x₀, p₀))).eventually
          ((isClosed_cdisk x h3.le).isOpen_compl.mem_nhds h4)
      filter_upwards [e1, e2] with w h5 h6 _ h7
      exact h6 ⟨h7.1, h7.2.trans h5.le⟩
  filter_upwards [eventually_all.2 h1] with w hw
  exact fun x h0 => hw x h0

include hN hx₀ hθ hC hc in
/-- **The identification of the discs at a nodal pair and the weight `β_a`** depend smoothly on the
parameters. -/
theorem exists_neck_transition (hβ : IsCutoff β) {x : nodalPts S} (h0x : (c x₀).at' x ≠ 0)
    (hx : p₀ ∈ 𝒟.disk x 1) (hp : p₀ ∈ 𝒟.dom (c x₀)) : ∃ (G : P × S.S → S.S) (wt : P × S.S → ℝ),
      (∀ z ∈ N, ∀ p, G (θ z, p) = 𝒟.trans (c z) x p) ∧
      (∀ z ∈ N, ∀ p, wt (θ z, p) = weight β ((c z).at' x) (𝒟.chart x p)) ∧
      (∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G w) ∧
      Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => G (θ x₀, p)) p₀) ∧
      ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ wt w := by
  have hR := relAt_of_mem_dom hp h0x hx
  have e0 : C (θ x₀) = (c x₀).1 := (hc x₀ hx₀).symm
  have hcθ : ContinuousAt (fun w : P × S.S => C w.1 (nodeOf x)) (θ x₀, p₀) :=
    ((continuous_apply (nodeOf x)).comp (hC.continuous.comp continuous_fst)).continuousAt
  have hch : ContinuousAt (fun w : P × S.S => 𝒟.chart x w.2) (θ x₀, p₀) :=
    ContinuousAt.comp (g := 𝒟.chart x) (contMDiffAt_chart hx.1).continuousAt continuousAt_snd
  have hnear : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p₀), ∃ c' : PlumbingPar S, c'.1 = C w.1 ∧
      𝒟.RelAt c' x w.2 (𝒟.trans c' x w.2) := by
    have h1 : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p₀), ∀ e, ‖C w.1 e‖ < 1 := eventually_all.2 fun e => by
      have h2 : ContinuousAt (fun w : P × S.S => ‖C w.1 e‖) (θ x₀, p₀) :=
        ((continuous_apply e).comp (hC.continuous.comp continuous_fst)).norm.continuousAt
      exact h2.eventually_lt continuousAt_const (by
        change ‖C (θ x₀) e‖ < 1; rw [e0]; exact (c x₀).2 e)
    have h2 : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p₀), C w.1 (nodeOf x) ≠ 0 := hcθ.eventually_ne (by
      change C (θ x₀) (nodeOf x) ≠ 0; rw [e0]; exact h0x)
    have h3 : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p₀), ‖C w.1 (nodeOf x)‖ < ‖𝒟.chart x w.2‖ :=
      hcθ.norm.eventually_lt hch.norm (by
        change ‖C (θ x₀) (nodeOf x)‖ < ‖𝒟.chart x p₀‖; rw [e0]; exact hR.lt_norm)
    have h4 : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p₀), w.2 ∈ 𝒟.disk x 1 :=
      continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
    filter_upwards [h1, h2, h3, h4] with w h1 h2 h3 h4
    exact ⟨⟨C w.1, h1⟩, rfl, relAt_trans (c := ⟨C w.1, h1⟩) h2 h4 h3⟩
  let G : P × S.S → S.S := fun w => 𝒟.pt (partner x) (C w.1 (nodeOf x) / 𝒟.chart x w.2)
  have hGt : ∀ z ∈ N, ∀ p, G (θ z, p) = 𝒟.trans (c z) x p := fun z hz p => by
    change 𝒟.pt (partner x) (C (θ z) (nodeOf x) / _) = _
    rw [← hc z hz]; rfl
  have hG : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    exact contMDiffAt_trans_family hC.contDiffAt h1 h2
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => G (θ x₀, p)) p₀) := by
    have e : (fun p => G (θ x₀, p)) = 𝒟.trans (c x₀) x := funext fun p => hGt x₀ hx₀ p
    rw [e]
    have h1 := mfderiv_comp p₀ ((contMDiffAt_trans hR.symm).mdifferentiableAt (by simp))
      ((contMDiffAt_trans hR).mdifferentiableAt (by simp))
    have h2 : 𝒟.trans (c x₀) (partner x) ∘ 𝒟.trans (c x₀) x =ᶠ[𝓝 p₀] id := by
      filter_upwards [eventually_relAt_trans hR] with p h1
      exact h1.symm.eq_trans.symm
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    have e : ∀ v : E2, v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) (partner x))
        (𝒟.trans (c x₀) x p₀)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) x) p₀ v) :=
      fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
    intro v w hvw
    exact (e v).trans ((congrArg _ hvw).trans (e w).symm)
  let wt : P × S.S → ℝ := fun w => weight β (C w.1 (nodeOf x)) (𝒟.chart x w.2)
  have hwt : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ wt w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    have a1 : C w.1 (nodeOf x) ≠ 0 := by rw [← h1]; exact h2.1
    have a2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × S.S => C w.1 (nodeOf x)) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (g := fun w => C w (nodeOf x)) w
        (contDiff_pi.1 hC _).contMDiff.contMDiffAt contMDiffAt_fst
    have a3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × S.S => 𝒟.chart x w.2) w :=
      ContMDiffAt.comp w (contMDiffAt_chart h2.2.1.1) contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => weight β q.1 q.2)
      (f := fun w : P × S.S => (C w.1 (nodeOf x), 𝒟.chart x w.2)) w
      (contDiffAt_weight_joint hβ a1 h2.chart_ne_zero).contMDiffAt (a2.prodMk_space a3)
  refine ⟨G, wt, hGt, fun z hz p => ?_, hG, hinj, hwt⟩
  change weight β (C (θ z) (nodeOf x)) _ = _
  rw [← hc z hz]; rfl

end Geometry

/-- **The glued forms depend sc-smoothly on the parameters.**  The forms `⊕̂_{a(z)} ξ(z)` along the maps
`⊕_{a(z)} u`, pulled back to `S°`, are sc-smooth near every point of `S°` which is not nodal. -/
theorem surfFormAt_glueForm (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (J : AlmostComplexStructure E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {C : P → (S.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
    {a : X 0 → GluingPar S} (hc : ∀ z ∈ N, (a z).toPlumbing.1 = C (θ z)) {ξ : X 0 → Form E S}
    (hξf : ∀ z ∈ N, IsForm (ComplexAlong.of J hu) (ξ z))
    (hξ : ∀ y ∉ nodalPts S, SurfFormAt k δ h0 hmono (fun _ => u) ξ x₀ y) {p₀ : S.S}
    (hp : p₀ ∈ 𝒟.dom (a x₀).toPlumbing) (hn : p₀ ∉ nodalPts S) :
    SurfFormAt k δ h0 hmono
      (fun z p => 𝒟.gluedMap (a z).toPlumbing β A.neckQ u (𝒟.proj (a z).toPlumbing p))
      (fun z p => 𝒟.pullForm (a z).toPlumbing (SmallDiskStructure.glueForm (ComplexAlong.of (X := 𝒟.glue (a z) S.j agreesOn_j) J
        (contMDiff_gluedMap_of h hβ hu)) (ξ z)) p) x₀ p₀ := by
  have hcL := longNecks_toPlumbing (a x₀)
  have hNx : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.1 ∈ N := continuousAt_fst.eventually (hN.mem_nhds hx₀)
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hx₀)
  have hconst : ∀ y : S.S, SurfScAt (A := E2) (E := E) δ h0 hmono (fun _ : X 0 => u) x₀ y := fun y =>
    surfScAt_const (Φ := fun w : P × S.S => u w.2) hN hx₀ hθ (Eventually.of_forall fun w =>
      ContMDiffAt.comp w hu.contMDiffAt contMDiffAt_snd)
  have hdom := eventually_mem_dom_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hp hn
  -- the glued maps
  have hw : SurfScAt (A := E2) (E := E) δ h0 hmono
      (fun z p => 𝒟.gluedMap (a z).toPlumbing β A.neckQ u (𝒟.proj (a z).toPlumbing p)) x₀ p₀ := by
    refine (surfScAt_preGlue (F := fun _ => u) (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hcL hβ
      (fun _ _ => h.glueCharts) (fun y _ => hconst y) hp hn).congr ?_
    filter_upwards [hdom] with w h1
    exact (gluedMap_proj hβ h.glueCharts h1).symm
  have hfa : ∀ z, FitsAlong (a := a z) (ComplexAlong.of J hu) _ (ComplexAlong.of
      (X := 𝒟.glue (a z) S.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) := fun z =>
    fitsAlong_of J hu (contMDiff_gluedMap_of h hβ hu)
  by_cases hcase : ∀ x, (a x₀).toPlumbing.at' x ≠ 0 → p₀ ∉ 𝒟.disk x 1
  · -- off the glued discs
    refine (hξ p₀ hn).congr ?_
    filter_upwards [hNx, hdom, eventually_radius_le_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hcL
      hcase hn] with w h1 h2 h3
    have h4 : ∀ x, (a w.1).toPlumbing.at' x ≠ 0 → w.2 ∈ 𝒟.disk x 1 →
        (logE (𝒟.chart x w.2)).1 ≤ HolAtlas.lenAt (a w.1).1 x / 2 - 1 := fun x h0 hx => by
      have h5 := h3 x h0 hx
      rwa [radius_at h0, radius_eq_logE (relAt_of_mem_dom h2 h0 hx).chart_ne_zero] at h5
    refine ⟨(gluedMap_near h hβ h2 h4).symm, ?_⟩
    rw [SmallDiskStructure.glueForm, pullForm_descForm_near h hβ (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks (a w.1).2
      hu hS (hξf _ h1)) (hfa _) h2 h4]
    exact (HolAtlas.liftForm_hatTotalGlue_near h hβ (hξf _ h1).anti h2 h4).symm
  -- on a glued disc
  push Not at hcase
  obtain ⟨x, h0x, hx⟩ := hcase
  have hR := relAt_of_mem_dom hp h0x hx
  have ht : 𝒟.trans (a x₀).toPlumbing x p₀ ∉ nodalPts S :=
    nodal_notMem_disk hR.symm.1 hR.symm.mem_dom hR.symm.2.1
  obtain ⟨G, wt, hGt, hwtt, hG, hinj, hwt⟩ := exists_neck_transition (c := fun z => (a z).toPlumbing) hN hx₀ hθ
    hC hc hβ h0x hx hp
  -- the values on `∂_s`
  have hcoef : ∀ (y : nodalPts S) {p : S.S}, p ∈ (𝒟.chart y).source →
      ∀ᶠ w : P × S.S in 𝓝 (θ x₀, p), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
        (fun w : P × S.S => -2 * Real.pi * 𝒟.chart y w.2) w := fun y p hy => by
    have t : Tendsto (fun w : P × S.S => w.2) (𝓝 (θ x₀, p)) (𝓝 p) := continuousAt_snd
    filter_upwards [t.eventually ((𝒟.chart y).open_source.mem_nhds hy)] with w h1
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun z : ℂ => -2 * (Real.pi : ℂ) * z) w
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
      (ContMDiffAt.comp w (contMDiffAt_chart h1) contMDiffAt_snd)
  have hval : ∀ (y : nodalPts S) {p : S.S}, p ∈ 𝒟.disk y 1 → p ∉ nodalPts S →
      ScFormAt k δ h0 hmono (fun z t => A.nval (ξ z) y (ofPlane (A := E2) p t)) x₀ (toPlane (A := E2) p p) :=
    fun y p hy hpn => by
      have k1 := (hξ p hpn).value hk2 hk3 (hconst p) hN hx₀ hθ (𝒟.hol y) hy.1 (hcoef y hy.1) (A.neckQ_mem y)
        (A.neck_image y p (by rw [h.neck]; exact hy.1))
      refine k1.congr (Eventually.of_forall fun v => ?_)
      simp only [HolAtlas.nval, dsVal, h.neck]
  have v1 := hval x hx hn
  have v2 := (hval (partner x) (p := G (θ x₀, p₀)) (by rw [hGt x₀ hx₀]; exact hR.symm.2.1)
    (by rw [hGt x₀ hx₀]; exact ht)).compSurf (F := fun z p => A.nval (ξ z) (partner x) p) hN hx₀ hθ hG hinj
  -- the weights
  have hwr := contDiffAt_read_pair (A₁ := E2) hwt
  have hB : ScAt δ h0 hmono (fun (_ : X 0) (_ : ℂ) => (0 : ℝ)) x₀ (toPlane (A := E2) p₀ p₀) :=
    scAt_const hN hx₀ hθ (Φ := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
  have t1 : Tendsto (fun v : (P × ℂ) × ℝ => v.1) (𝓝 ((θ x₀, toPlane (A := E2) p₀ p₀), (0 : ℝ)))
    (𝓝 (θ x₀, toPlane (A := E2) p₀ p₀)) := continuousAt_fst
  have w1 := v1.mulSmooth hk2 hk3 hB hN hx₀ hθ (Φ := fun v : (P × ℂ) × ℝ =>
      wt (v.1.1, ofPlane (A := E2) p₀ v.1.2) • ContinuousLinearMap.id ℝ E) (by
    filter_upwards [t1.eventually hwr] with v hv
    exact (ContDiffAt.comp (g := fun w : P × ℂ => wt (w.1, ofPlane (A := E2) p₀ w.2)) v hv
      contDiffAt_fst).smul contDiffAt_const)
  have w2 := v2.mulSmooth hk2 hk3 hB hN hx₀ hθ (Φ := fun v : (P × ℂ) × ℝ =>
      (wt (v.1.1, ofPlane (A := E2) p₀ v.1.2) - 1) • ContinuousLinearMap.id ℝ E) (by
    filter_upwards [t1.eventually hwr] with v hv
    exact ((ContDiffAt.comp (g := fun w : P × ℂ => wt (w.1, ofPlane (A := E2) p₀ w.2)) v hv
      contDiffAt_fst).sub contDiffAt_const).smul contDiffAt_const)
  have hms : 𝒟.gluedMap (a x₀).toPlumbing β A.neckQ u (𝒟.proj (a x₀).toPlumbing p₀) ∈ (A.neckQ x).source :=
    gluedMap_mem_source h hβ h0x hp hx
  have k1 := surfFormAt_antiExt hk2 hk3 J hw hN hx₀ hθ (𝒟.hol x) hx.1
    (c := fun w : P × S.S => -2 * Real.pi * 𝒟.chart x w.2) (hcoef x hx.1)
    (mul_ne_zero neg_two_pi_ne_zero hR.chart_ne_zero) (A.neckQ_mem x) hms
    (V := fun z p => wt (θ z, p) • A.nval (ξ z) x p + (wt (θ z, p) - 1) • A.nval (ξ z) (partner x) (G (θ z, p)))
    (w1.add w2)
  refine k1.congr ?_
  have h0' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), (a w.1).toPlumbing.at' x ≠ 0 :=
    (continuousAt_fst (p := (x₀, p₀))).eventually
      ((continuousAt_plumbing hN hx₀ hθ hC hc x).eventually_ne h0x)
  have h1' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.2 ∈ 𝒟.disk x 1 :=
    continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
  filter_upwards [hNx, h0', h1', hdom] with w h1 h2 h3 h4
  refine ⟨rfl, ?_⟩
  have hr := relAt_of_mem_dom h4 h2 h3
  rw [SmallDiskStructure.glueForm, pullForm_descForm (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks (a w.1).2
      hu hS (hξf _ h1)) h4, preForm_of_mem h2 h3, hr.hatTotalGlue_read h, ← hGt _ h1]
  rw [← hwtt _ h1]
  have e2 : (1 - wt (θ w.1, w.2)) • -A.nval (ξ w.1) (partner x) (G (θ w.1, w.2)) =
      (wt (θ w.1, w.2) - 1) • A.nval (ξ w.1) (partner x) (G (θ w.1, w.2)) := by
    rw [smul_neg, ← neg_smul, neg_sub]
  rw [e2]
  rfl

end Glued

end GWMemoir.General
