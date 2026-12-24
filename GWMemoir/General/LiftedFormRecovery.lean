import GWMemoir.General.LiftedFormGluing

/-!
# A form is recovered from the glued form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.4 and the proof of Proposition 3.39.
A form `ξ` along `u` with `⊖̂_a ξ = 0`, that is `ρ_a ξ = ξ`, is determined by `⊕̂_a ξ`: on the core the two agree,
and in the neck at `x` the value of `ξ` on `∂_s` is `(β_a/γ_a) ⊕̂_a ξ`.

* `pullForm_descForm_value`: the value on `∂_s` of a form over `S_a` with given restrictions;
* `scFormAt_zero`: the zero function;
* **`surfFormAt_of_glueForm`**: if the forms `⊕̂_{a(z)} ξ(z)` are sc-smooth near every point of `S°` which is not
  nodal and `ρ_{a(z)} ξ(z) = ξ(z)`, then the forms `ξ(z)` are sc-smooth near every point of `S` which is not
  nodal.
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

private instance finrankE2'' : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {x₀ : X 0} {y₀ : S.S}

/-! ## 1. The zero form -/

/-- The zero function is sc-smooth near every point. -/
lemma scFormAt_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (z₀ : ℂ) :
    ScFormAt k δ h0 hmono (fun (_ : X 0) (_ : ℂ) => (0 : V)) x₀ z₀ := by
  refine ⟨univ, 1, mem_univ _, isOpen_univ, one_pos, fun ℓ => ?_⟩
  let T : ScOperator X (Zs δ h0 hmono k) := ⟨fun _ => 0, fun _ _ => by simp⟩
  refine ⟨fun x => T 0 x, T.isScSmooth (isScDomain_univ _), fun x _ => ?_⟩
  have h1 : valCLM (k + 0) (δ_nonneg δ h0 hmono 0) (T 0 x) = 0 := map_zero _
  rw [HasVal, h1]
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 cyl] with p hp
  rw [hp]; simp

open SmallDiskStructure

variable {u : S.S → Q} {A : HolAtlas (E := E) S u} {𝒟 : SmallDiskStructure S} {β : ℝ → ℝ}

/-! ## 2. The values of the glued forms -/

/-- **The value on `∂_s` of a form over `S_a` with the restrictions `ζ`** is `ζ_x(s, t)`. -/
theorem SmallDiskStructure.pullForm_descForm_value {a : GluingPar S} {JJ : ComplexAlong (E := E) u}
    {JW : ComplexAlong (E := E) (X := 𝒟.glue a S.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u)}
    {ζ : Form E S × (nodalPts S → ℝ × ℝ → E)} (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (hζ : A.IsGluedForm JJ a.1 ζ) {x : nodalPts S} (h0x : a.toPlumbing.at' x ≠ 0) {p : S.S}
    (hp : p ∈ 𝒟.dom a.toPlumbing) (hx : p ∈ 𝒟.disk x 1) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (𝒟.pullForm a.toPlumbing (descForm JW ζ) p
        (Dsymm (𝒟.chart x) (𝒟.chart x p) (-2 * Real.pi * 𝒟.chart x p))) = ζ.2 x (logE (𝒟.chart x p)) := by
  have hr := relAt_of_mem_dom hp h0x hx
  rw [pullForm_descForm hζ hp, preForm_of_mem h0x hx]
  have hw : (-2 * Real.pi * 𝒟.chart x p : ℂ) ≠ 0 := mul_ne_zero neg_two_pi_ne_zero hr.chart_ne_zero
  have h1 : S.areaMD (𝒟.chart x) p (Dsymm (𝒟.chart x) (𝒟.chart x p) (-2 * Real.pi * 𝒟.chart x p)) =
      -2 * Real.pi * 𝒟.chart x p := by
    have := (𝒟.hol x).D_Dsymm ((𝒟.chart x).map_source hx.1) (-2 * Real.pi * 𝒟.chart x p)
    rwa [(𝒟.chart x).left_inv hx.1] at this
  rw [antiExt_apply, h1, inv_mul_cancel₀ hw, cmat_one]
  exact rd_rdInv (A.neckQ_mem x) (gluedMap_mem_source h hβ h0x hp hx) _

section Fixed

variable {a : GluingPar S} {JJ : ComplexAlong (E := E) u} {ξ : Form E S} {x : nodalPts S} {p : S.S}

/-- For `ρ_a ξ = ξ` the value of `ξ` on `∂_s` in the neck at `x` is `(β_a/γ_a) ⊕̂_a ξ`. -/
theorem SmallDiskStructure.nval_of_fixed (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated) (hξ : IsForm JJ ξ)
    (hfix : A.hatUnglue JJ β a.1 (A.hatTotalGlue β a.1 ξ) = ξ) (h0x : a.toPlumbing.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hpx : p ≠ x.1) :
    A.nval ξ x p = F3 (weight β (a.toPlumbing.at' x) (𝒟.chart x p)) •
      stripExt (lenAt a.1 x) ((A.hatTotalGlue β a.1 ξ).2 x) (logE (𝒟.chart x p)) := by
  have hz : p ∈ A.deep x 0 := by rw [h.deep_zero]; exact disk_subset_cdisk _ _ hx
  have hne : 𝒟.chart x p ≠ 0 := by
    have := neck_ne_zero (A := A) hz.1 hpx
    rwa [h.neck] at this
  have h1 := nval_hatUnglue (JJ := JJ) h.disjointNecks a.2 hβ
    (isGluedForm_hatTotalGlue hβ h.disjointNecks a.2 hu hS hξ) (at_ne_zero_iff.1 h0x) hz hpx
  rw [hfix, h.neck] at h1
  rw [h1, hatUnglueNeck, unglueVal, smul_zero, zero_add, weight_eq_βa β h0x hne]

/-- Far in the neck, for `s ≥ R/2 + 1`, a form with `ρ_a ξ = ξ` vanishes. -/
theorem SmallDiskStructure.nval_of_fixed_far (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated) (hξ : IsForm JJ ξ)
    (hfix : A.hatUnglue JJ β a.1 (A.hatTotalGlue β a.1 ξ) = ξ) (h0x : a.toPlumbing.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hpx : p ≠ x.1)
    (hr : radius (a.toPlumbing.at' x) / 2 + 1 ≤ radius (𝒟.chart x p)) : A.nval ξ x p = 0 := by
  have hz : p ∈ A.deep x 0 := by rw [h.deep_zero]; exact disk_subset_cdisk _ _ hx
  have hne : 𝒟.chart x p ≠ 0 := by
    have := neck_ne_zero (A := A) hz.1 hpx
    rwa [h.neck] at this
  rw [radius_at h0x, radius_eq_logE hne] at hr
  rw [nval_of_fixed h hβ hu hS hξ hfix h0x hx hpx, weight_eq_βa β h0x hne, Neck.βa_zero hβ (by linarith), F3_zero, zero_smul]

/-- In the part `s < R` of the neck the value is given by the form `⊕̂_a ξ` over `S_a`. -/
theorem SmallDiskStructure.nval_of_fixed_dom (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    {JW : ComplexAlong (E := E) (X := 𝒟.glue a S.j agreesOn_j) (𝒟.gluedMap a.toPlumbing β A.neckQ u)}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated) (hξ : IsForm JJ ξ)
    (hfix : A.hatUnglue JJ β a.1 (A.hatTotalGlue β a.1 ξ) = ξ) (h0x : a.toPlumbing.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom a.toPlumbing) :
    A.nval ξ x p = F3 (weight β (a.toPlumbing.at' x) (𝒟.chart x p)) •
      rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (𝒟.pullForm a.toPlumbing (SmallDiskStructure.glueForm JW ξ) p
          (Dsymm (𝒟.chart x) (𝒟.chart x p) (-2 * Real.pi * 𝒟.chart x p))) := by
  have hr := relAt_of_mem_dom hp h0x hx
  have hpx : p ≠ x.1 := fun e => nodal_notMem_disk h0x hp hx (e ▸ x.2)
  rw [nval_of_fixed h hβ hu hS hξ hfix h0x hx hpx, stripExt_of_mem hr.logE_mem, SmallDiskStructure.glueForm,
    pullForm_descForm_value h hβ (isGluedForm_hatTotalGlue hβ h.disjointNecks a.2 hu hS hξ) h0x hp hx]

end Fixed

/-! ## 3. The forms `ξ(z)` -/

/-- **The forms `ξ(z)` with `ρ_{a(z)} ξ(z) = ξ(z)` are sc-smooth if the glued forms are.** -/
theorem surfFormAt_of_glueForm (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (J : AlmostComplexStructure E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated)
    {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {C : P → (S.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
    {a : X 0 → GluingPar S} (hc : ∀ z ∈ N, (a z).toPlumbing.1 = C (θ z)) {ξ : X 0 → Form E S}
    (hξf : ∀ z ∈ N, IsForm (ComplexAlong.of J hu) (ξ z))
    (hfix : ∀ z ∈ N, A.hatUnglue (ComplexAlong.of J hu) β (a z).1 (A.hatTotalGlue β (a z).1 (ξ z)) = ξ z)
    (hF : ∀ p ∈ 𝒟.dom (a x₀).toPlumbing, p ∉ nodalPts S → SurfFormAt k δ h0 hmono
      (fun z p => 𝒟.gluedMap (a z).toPlumbing β A.neckQ u (𝒟.proj (a z).toPlumbing p))
      (fun z p => 𝒟.pullForm (a z).toPlumbing (SmallDiskStructure.glueForm (ComplexAlong.of
        (X := 𝒟.glue (a z) S.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) (ξ z)) p) x₀ p)
    {y₀ : S.S} (hn : y₀ ∉ nodalPts S) : SurfFormAt k δ h0 hmono (fun _ => u) ξ x₀ y₀ := by
  have hcL := longNecks_toPlumbing (a x₀)
  have t1 : Tendsto (Prod.fst : X 0 × S.S → X 0) (𝓝 (x₀, y₀)) (𝓝 x₀) := continuousAt_fst
  have t2 : Tendsto (Prod.snd : X 0 × S.S → S.S) (𝓝 (x₀, y₀)) (𝓝 y₀) := continuousAt_snd
  have hNx : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, y₀), w.1 ∈ N := t1.eventually (hN.mem_nhds hx₀)
  have hconst : ∀ y : S.S, SurfScAt (A := E2) (E := E) δ h0 hmono (fun _ : X 0 => u) x₀ y := fun y =>
    surfScAt_const (Φ := fun w : P × S.S => u w.2) hN hx₀ hθ (Eventually.of_forall fun w =>
      ContMDiffAt.comp w hu.contMDiffAt contMDiffAt_snd)
  have hfa : ∀ z, FitsAlong (a := a z) (ComplexAlong.of J hu) _ (ComplexAlong.of
      (X := 𝒟.glue (a z) S.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) := fun z =>
    fitsAlong_of J hu (contMDiff_gluedMap_of h hβ hu)
  by_cases hcase : ∀ x, (a x₀).toPlumbing.at' x ≠ 0 → y₀ ∉ 𝒟.disk x 1
  · -- off the glued discs
    have hp : y₀ ∈ 𝒟.dom (a x₀).toPlumbing := fun x h0 hx => hcase x h0
      ⟨hx.1, hx.2.trans_lt ((a x₀).toPlumbing.norm_lt x)⟩
    have hdom := eventually_mem_dom_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hp hn
    refine (hF y₀ hp hn).congr ?_
    filter_upwards [hNx, hdom, eventually_radius_le_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hcL
      hcase hn] with w h1 h2 h3
    have h4 : ∀ x, (a w.1).toPlumbing.at' x ≠ 0 → w.2 ∈ 𝒟.disk x 1 →
        (logE (𝒟.chart x w.2)).1 ≤ HolAtlas.lenAt (a w.1).1 x / 2 - 1 := fun x h0 hx => by
      have h5 := h3 x h0 hx
      rwa [radius_at h0, radius_eq_logE (relAt_of_mem_dom h2 h0 hx).chart_ne_zero] at h5
    refine ⟨gluedMap_near h hβ h2 h4, ?_⟩
    rw [SmallDiskStructure.glueForm, pullForm_descForm_near h hβ (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks (a w.1).2
      hu hS (hξf _ h1)) (hfa _) h2 h4]
    exact HolAtlas.liftForm_hatTotalGlue_near h hβ (hξf _ h1).anti h2 h4
  -- on a glued disc
  push Not at hcase
  obtain ⟨x, h0x, hx⟩ := hcase
  have hyx : y₀ ≠ x.1 := fun e => hn (e ▸ x.2)
  have hch : 𝒟.chart x y₀ ≠ 0 := by
    have := neck_ne_zero (A := A) (x := x) (z := y₀) (by rw [h.neck]; exact hx.1) hyx
    rwa [h.neck] at this
  have hcoef : ∀ᶠ w : P × S.S in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun w : P × S.S => -2 * Real.pi * 𝒟.chart x w.2) w := by
    have t : Tendsto (fun w : P × S.S => w.2) (𝓝 (θ x₀, y₀)) (𝓝 y₀) := continuousAt_snd
    filter_upwards [t.eventually ((𝒟.chart x).open_source.mem_nhds hx.1)] with w h1
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun z : ℂ => -2 * (Real.pi : ℂ) * z) w
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
      (ContMDiffAt.comp w (contMDiffAt_chart h1) contMDiffAt_snd)
  have h0' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, y₀), (a w.1).toPlumbing.at' x ≠ 0 :=
    t1.eventually ((continuousAt_plumbing hN hx₀ hθ hC hc x).eventually_ne h0x)
  have h1' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, y₀), w.2 ∈ 𝒟.disk x 1 := t2.eventually ((isOpen_disk x 1).mem_nhds hx)
  have h2' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, y₀), w.2 ≠ x.1 := t2.eventually (isOpen_ne.mem_nhds hyx)
  -- it is enough to know the values on `∂_s`
  suffices hV : ∃ V : X 0 → S.S → E, ScFormAt k δ h0 hmono (fun z t => V z (ofPlane (A := E2) y₀ t)) x₀
      (toPlane (A := E2) y₀ y₀) ∧ ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, y₀), V w.1 w.2 = A.nval (ξ w.1) x w.2 by
    obtain ⟨V, hV1, hV2⟩ := hV
    refine (surfFormAt_antiExt hk2 hk3 J (hconst y₀) hN hx₀ hθ (𝒟.hol x) hx.1
      (c := fun w : P × S.S => -2 * Real.pi * 𝒟.chart x w.2) hcoef (mul_ne_zero neg_two_pi_ne_zero hch)
      (A.neckQ_mem x) (A.neck_image x y₀ (by rw [h.neck]; exact hx.1)) hV1).congr ?_
    filter_upwards [hNx, h1', h2', hV2] with w g1 g2 g3 g4
    refine ⟨rfl, ?_⟩
    have g5 : w.2 ∉ nodalPts S := fun hm => g3 (congrArg Subtype.val (eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨w.2, hm⟩) (x := x) (disk_subset_cdisk _ _ g2)))
    have g6 : w.2 ∈ (A.neck x).source := by rw [h.neck]; exact g2.1
    have g7 := neck_ne_zero g6 g3
    rw [g4]
    have g8 : rdInv (A.neckQ x) (u w.2) (A.nval (ξ w.1) x w.2) =
        ξ w.1 w.2 (Dsymm (𝒟.chart x) (𝒟.chart x w.2) (-2 * Real.pi * 𝒟.chart x w.2)) := by
      rw [HolAtlas.nval, dsVal, h.neck]
      exact rdInv_rd (A.neckQ_mem x) (A.neck_image x w.2 g6) _
    rw [g8]
    rw [h.neck] at g7
    exact antiExt_self (𝒟.hol x) g2.1 (mul_ne_zero neg_two_pi_ne_zero g7) ((hξf _ g1).anti _ g5)
  by_cases hp : y₀ ∈ 𝒟.dom (a x₀).toPlumbing
  · -- the part `s < R` of the neck
    have hdom := eventually_mem_dom_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hp hn
    have hw : SurfScAt (A := E2) (E := E) δ h0 hmono
        (fun z p => 𝒟.gluedMap (a z).toPlumbing β A.neckQ u (𝒟.proj (a z).toPlumbing p)) x₀ y₀ := by
      refine (surfScAt_preGlue (F := fun _ => u) (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hcL hβ
        (fun _ _ => h.glueCharts) (fun y _ => hconst y) hp hn).congr ?_
      filter_upwards [hdom] with w h1
      exact (gluedMap_proj hβ h.glueCharts h1).symm
    have hms : 𝒟.gluedMap (a x₀).toPlumbing β A.neckQ u (𝒟.proj (a x₀).toPlumbing y₀) ∈ (A.neckQ x).source :=
      gluedMap_mem_source h hβ h0x hp hx
    obtain ⟨G, wt, hGt, hwtt, hG, hinj, hwt⟩ := exists_neck_transition (c := fun z => (a z).toPlumbing) hN hx₀ hθ
      hC hc hβ h0x hx hp
    have v1 := (hF y₀ hp hn).value hk2 hk3 hw hN hx₀ hθ (𝒟.hol x) hx.1 hcoef (A.neckQ_mem x) hms
    have hwr := contDiffAt_read_pair (A₁ := E2) hwt
    have hB : ScAt δ h0 hmono (fun (_ : X 0) (_ : ℂ) => (0 : ℝ)) x₀ (toPlane (A := E2) y₀ y₀) :=
      scAt_const hN hx₀ hθ (Φ := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
    have t3 : Tendsto (fun v : (P × ℂ) × ℝ => v.1) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), (0 : ℝ)))
      (𝓝 (θ x₀, toPlane (A := E2) y₀ y₀)) := continuousAt_fst
    have w1 := v1.mulSmooth hk2 hk3 hB hN hx₀ hθ (Φ := fun v : (P × ℂ) × ℝ =>
        F3 (wt (v.1.1, ofPlane (A := E2) y₀ v.1.2)) • ContinuousLinearMap.id ℝ E) (by
      filter_upwards [t3.eventually hwr] with v hv
      exact (contDiff_F3.contDiffAt.comp v (ContDiffAt.comp (g := fun w : P × ℂ =>
        wt (w.1, ofPlane (A := E2) y₀ w.2)) v hv contDiffAt_fst)).smul contDiffAt_const)
    refine ⟨fun z p => F3 (wt (θ z, p)) • rd (A.neckQ x) (𝒟.gluedMap (a z).toPlumbing β A.neckQ u
      (𝒟.proj (a z).toPlumbing p)) (𝒟.pullForm (a z).toPlumbing (SmallDiskStructure.glueForm (ComplexAlong.of
        (X := 𝒟.glue (a z) S.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu)) (ξ z)) p
          (Dsymm (𝒟.chart x) (𝒟.chart x p) (-2 * Real.pi * 𝒟.chart x p))), w1, ?_⟩
    filter_upwards [hNx, h0', h1', hdom] with w g1 g2 g3 g4
    rw [hwtt _ g1]
    exact (nval_of_fixed_dom h hβ hu hS (hξf _ g1) (hfix _ g1) g2 g3 g4).symm
  · -- the part `s ≥ R`
    refine ⟨fun _ _ => 0, scFormAt_zero _, ?_⟩
    have hr : radius ((a x₀).toPlumbing.at' x) / 2 + 1 < radius (𝒟.chart x y₀) := by
      have g1 : ‖𝒟.chart x y₀‖ ≤ ‖(a x₀).toPlumbing.at' x‖ := by
        by_contra g1
        exact hp ((mem_dom_iff (disk_subset_cdisk _ _ hx)).2 fun _ => not_le.1 g1)
      have g2 : radius ((a x₀).toPlumbing.at' x) ≤ radius (𝒟.chart x y₀) := by
        rw [radius, radius]
        have hl := Real.log_le_log (norm_pos_iff.2 hch) g1
        gcongr
      have g3 := four_lt_lenAt (a x₀).2 (at_ne_zero_iff.1 h0x)
      rw [← radius_at h0x] at g3
      linarith
    have c1 : ContinuousAt (fun w : X 0 × S.S => radius ((a w.1).toPlumbing.at' x) / 2 + 1) (x₀, y₀) := by
      have c0 : ContinuousAt (fun w : X 0 × S.S => (a w.1).toPlumbing.at' x) (x₀, y₀) :=
        ContinuousAt.comp (g := fun z => (a z).toPlumbing.at' x) (f := Prod.fst)
          (continuousAt_plumbing hN hx₀ hθ hC hc x) continuousAt_fst
      have := (contDiffAt_radius h0x).continuousAt.comp (f := fun w : X 0 × S.S => (a w.1).toPlumbing.at' x)
        (x := (x₀, y₀)) c0
      exact (this.div_const 2).add continuousAt_const
    have c2 : ContinuousAt (fun w : X 0 × S.S => radius (𝒟.chart x w.2)) (x₀, y₀) :=
      (contDiffAt_radius hch).continuousAt.comp (f := fun w : X 0 × S.S => 𝒟.chart x w.2) (x := (x₀, y₀))
        (((𝒟.chart x).continuousAt hx.1).comp (x := (x₀, y₀)) continuousAt_snd)
    filter_upwards [hNx, h0', h1', h2', c1.eventually_lt c2 hr] with w g1 g2 g3 g4 g5
    exact (nval_of_fixed_far h hβ hu hS (hξf _ g1) (hfix _ g1) g2 g3 g4 g5.le).symm

end GWMemoir.General
