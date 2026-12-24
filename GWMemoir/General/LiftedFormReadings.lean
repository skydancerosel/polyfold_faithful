import GWMemoir.General.SurfaceForms
import GWMemoir.General.LiftedBundleData
import GWMemoir.General.TransitionGluedMap

/-!
# The readings of the forms of the lifted family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, formula (3.9) and the proof of
Proposition 3.39.  The space `F` of the `(0,1)`-forms along `u` is a space of tuples of functions on the
cylinder, one for each disc and each nodal point.

* `isScForms_form`, `isScForms_form_one`: for a sc-smooth map `y ↦ ξ(y)` into `F`, or into the space `F¹`
  of the elements of level one, all blocks of the forms `ξ(y)` are sc-smooth, for the scales `H^{2+m, δ_m}`,
  and `H^{3+m, δ_{m+1}}`;
* **`surfFormAt_antiExt`**: a family of `(0,1)`-forms is sc-smooth near a point if its values on a
  coordinate vector field are;
* **`IsScForms.surfFormAt`**: the forms `ξ(y)` are a sc-smooth family near every point which is not nodal.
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
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {A : HolAtlas (E := E) S u} {δ : ℕ → ℝ}

/-! ## 1. The blocks of the forms of the space `F` -/

section Blocks

variable (h : IsCentre A δ) {JJ : ComplexAlong (E := E) u}

private lemma clm_eq_sum (ℓ : E →L[ℝ] ℝ) (e : E) :
    ℓ e = ∑ l, ℓ (finBasis ℝ E l) * p1wiCo E l e := by
  conv_lhs => rw [← p1wiCo_sum e, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]

private lemma val_sum {k : ℕ} {d : ℝ} (hd : 0 ≤ d) (c : Fin (finrank ℝ E) → ℝ)
    (v : Fin (finrank ℝ E) → H k hd) {f : Fin (finrank ℝ E) → ℝ × ℝ → ℝ}
    (hv : ∀ l, (valCLM k hd (v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] f l) :
    (valCLM k hd (∑ l, c l • v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ l, c l * f l p := by
  rw [map_sum]
  refine (MeasureTheory.Lp.coeFn_finsetSum _ _).trans ?_
  have h1 : ∀ l, (valCLM k hd (c l • v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => c l * f l p := fun l => by
    rw [map_smul]
    filter_upwards [MeasureTheory.Lp.coeFn_smul (c l) (valCLM k hd (v l)), hv l] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [MeasureTheory.ae_all_iff.2 h1] with p hp
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => hp l

/-- The blocks of an element of level `n`. -/
private lemma exists_blocks {n : ℕ} (v : h.forms JJ n) (ℓ : E →L[ℝ] ℝ) :
    (∀ i, ∃ a : H (2 + n) (δ_nonneg δ h.pos.le h.mono n), (valCLM _ _ a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ℓ (discBlock A i (h.form JJ ((h.forms JJ).toBase n v)) p)) ∧
    ∀ x, ∃ a : H (2 + n) (δ_nonneg δ h.pos.le h.mono n), (valCLM _ _ a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => ℓ (neckBlock A x (h.form JJ ((h.forms JJ).toBase n v)) p) := by
  have hr : HolAtlas.IsFormRep (A := A) (h.form JJ ((h.forms JJ).toBase n v)) v.1 := by
    refine HolAtlas.isFormRep_toBase.1 ?_
    have h1 := h.isFormRep_form (JJ := JJ) ((h.forms JJ).toBase n v)
    have h2 : ((h.forms JJ).toBase n v).1 = (A.formBlocks δ h.pos.le h.mono).toBase n v.1 :=
      (A.formBlocks δ h.pos.le h.mono).ofSubspaceScale_coe_toBase
        (isClosed_formSpace (JJ := JJ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep) n v
    rwa [h2] at h1
  refine ⟨fun i => ⟨∑ l, ℓ (finBasis ℝ E l) • fDisc v.1 i l,
    (val_sum _ _ _ fun l => hr.1 i l).trans (Eventually.of_forall fun p => ?_)⟩,
    fun x => ⟨∑ l, ℓ (finBasis ℝ E l) • fNeck v.1 x l,
      (val_sum _ _ _ fun l => hr.2 x l).trans (Eventually.of_forall fun p => ?_)⟩⟩
  · simp only [discBlock, HolAtlas.discForm]
    rw [map_smul, clm_eq_sum ℓ, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · simp only [neckBlock, HolAtlas.neckForm]
    rw [map_smul, clm_eq_sum ℓ, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [formVal]; ring

/-- The blocks as linear maps of the element. -/
private def blockLin (G : ScBanach) (T : G 0 →ₗ[ℝ] h.forms JJ 0) (b : Form E S →ₗ[ℝ] (ℝ × ℝ → E))
    (ℓ : E →L[ℝ] ℝ) : G 0 →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun v p := ℓ (b (h.form JJ (T v)) p)
  map_add' v w := funext fun p => by simp only [map_add, Pi.add_apply]
  map_smul' c v := funext fun p => by simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

private def discLin (i : A.ι) : Form E S →ₗ[ℝ] (ℝ × ℝ → E) where
  toFun := discBlock A i
  map_add' ξ ξ' := funext fun p => by simp only [discBlock, paramRead_add, smul_add, Pi.add_apply]
  map_smul' c ξ := funext fun p => by
    simp only [discBlock, paramRead_smul, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

private def neckLin (x : nodalPts S) : Form E S →ₗ[ℝ] (ℝ × ℝ → E) where
  toFun := neckBlock A x
  map_add' ξ ξ' := funext fun p => by
    simp only [neckBlock, formVal, paramRead_add, smul_add, Pi.add_apply]
  map_smul' c ξ := funext fun p => by
    simp only [neckBlock, formVal, paramRead_smul, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

private lemma continuous_blocks (ℓ : E →L[ℝ] ℝ) (p : ℝ × ℝ) :
    (∀ i, Continuous fun v : h.forms JJ 0 => ℓ (discBlock A i (h.form JJ v) p)) ∧
      ∀ x, Continuous fun v : h.forms JJ 0 => ℓ (neckBlock A x (h.form JJ v) p) :=
  ⟨fun _ => ℓ.continuous.comp (((rd _ _).continuous.comp
      ((h.continuous_form _).clm_apply continuous_const)).const_smul _),
    fun _ => ℓ.continuous.comp (((rd _ _).continuous.comp
      ((h.continuous_form _).clm_apply continuous_const)).const_smul _)⟩

variable {Y : ScBanach} {U : Set (Y 0)}

/-- **The blocks of the forms of `F`** depend sc-smoothly on the element of `F`. -/
theorem isScForms_form (hU : IsScDomain Y U) {q : Y 0 → h.forms JJ 0} (hq : IsScSmooth U q) :
    IsScForms A δ h.pos.le h.mono 2 U fun y => h.form JJ (q y) where
  disc i := isScCyl_of_op hU hq (F := fun v => discBlock A i (h.form JJ v)) fun ℓ =>
    exists_scOp_of_ae (blockLin h _ LinearMap.id (discLin i) ℓ) (fun p => (continuous_blocks h ℓ p).1 i)
      fun _ v => (exists_blocks h v ℓ).1 i
  neck x := isScCyl_of_op hU hq (F := fun v => neckBlock A x (h.form JJ v)) fun ℓ =>
    exists_scOp_of_ae (blockLin h _ LinearMap.id (neckLin x) ℓ) (fun p => (continuous_blocks h ℓ p).2 x)
      fun _ v => (exists_blocks h v ℓ).2 x

private lemma cast_level {n : ℕ} {f : ℝ × ℝ → ℝ}
    (h1 : ∃ a : H (2 + (n + 1)) (δ_nonneg δ h.pos.le h.mono (n + 1)),
      (valCLM _ _ a : ℝ × ℝ → ℝ) =ᵐ[cyl] f) :
    ∃ a : H (3 + n) (δ_nonneg (δup δ) (δup_zero δ h.pos.le h.mono) (δup_mono δ h.mono) n),
      (valCLM _ _ a : ℝ × ℝ → ℝ) =ᵐ[cyl] f := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨inclH (δ_nonneg (δup δ) (δup_zero δ h.pos.le h.mono) (δup_mono δ h.mono) n)
    (δ_nonneg δ h.pos.le h.mono (n + 1)) (by omega) le_rfl a, ha⟩

/-- **The blocks of the forms of level one** depend sc-smoothly on the element of `F¹`. -/
theorem isScForms_form_one (hU : IsScDomain Y U) {q : Y 0 → (h.forms JJ).shift 0}
    (hq : IsScSmooth (F := (h.forms JJ).shift) U q) :
    IsScForms A (δup δ) (δup_zero δ h.pos.le h.mono) (δup_mono δ h.mono) 3 U
      fun y => h.form JJ ((h.forms JJ).toBase 1 (q y)) where
  disc i := isScCyl_of_op (Y := (h.forms JJ).shift) hU hq
    (F := fun v => discBlock A i (h.form JJ ((h.forms JJ).toBase 1 v))) fun ℓ =>
    exists_scOp_of_ae (blockLin h (h.forms JJ).shift ((h.forms JJ).toBase 1).toLinearMap (discLin i) ℓ)
      (fun p => ((continuous_blocks h ℓ p).1 i).comp ((h.forms JJ).toBase 1).continuous)
      fun n v => cast_level h (by
        have h1 := (exists_blocks h (n := n + 1) v ℓ).1 i
        rw [ScBanach.shift_toBase] at h1
        exact h1)
  neck x := isScCyl_of_op (Y := (h.forms JJ).shift) hU hq
    (F := fun v => neckBlock A x (h.form JJ ((h.forms JJ).toBase 1 v))) fun ℓ =>
    exists_scOp_of_ae (blockLin h (h.forms JJ).shift ((h.forms JJ).toBase 1).toLinearMap (neckLin x) ℓ)
      (fun p => ((continuous_blocks h ℓ p).2 x).comp ((h.forms JJ).toBase 1).continuous)
      fun n v => cast_level h (by
        have h1 := (exists_blocks h (n := n + 1) v ℓ).2 x
        rw [ScBanach.shift_toBase] at h1
        exact h1)

end Blocks

/-! ## 2. Anti-linear families of forms and their values on a coordinate field -/

section Anti

variable {X : ScBanach} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {x₀ : X 0} {y₀ : S.S}

/-- The linear map `e ↦ (c ↦ Re(μ c) M e - Im(μ c) K M e)`. -/
def antiOp (μ : ℂ →L[ℝ] ℂ) (K M : E →L[ℝ] E) : E →L[ℝ] (ℂ →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ E (Complex.reCLM.comp μ)).comp M -
    (ContinuousLinearMap.smulRightL ℝ ℂ E (Complex.imCLM.comp μ)).comp (K.comp M)

lemma antiOp_apply (μ : ℂ →L[ℝ] ℂ) (K M : E →L[ℝ] E) (e : E) (c : ℂ) :
    antiOp μ K M e c = cmat (μ c) K (M e) := rfl

lemma ContDiffAt.antiOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : V → ℂ →L[ℝ] ℂ}
    {K M : V → E →L[ℝ] E} {v : V} (hμ : ContDiffAt ℝ ∞ μ v) (hK : ContDiffAt ℝ ∞ K v)
    (hM : ContDiffAt ℝ ∞ M v) : ContDiffAt ℝ ∞ (fun v => antiOp (μ v) (K v) (M v)) v := by
  have h1 : ContDiffAt ℝ ∞ (fun v => ContinuousLinearMap.smulRightL ℝ ℂ E (Complex.reCLM.comp (μ v))) v :=
    (ContinuousLinearMap.smulRightL ℝ ℂ E).contDiff.contDiffAt.comp v (contDiffAt_const.clm_comp hμ)
  have h2 : ContDiffAt ℝ ∞ (fun v => ContinuousLinearMap.smulRightL ℝ ℂ E (Complex.imCLM.comp (μ v))) v :=
    (ContinuousLinearMap.smulRightL ℝ ℂ E).contDiff.contDiffAt.comp v (contDiffAt_const.clm_comp hμ)
  exact (h1.clm_comp hM).sub (h2.clm_comp (hK.clm_comp hM))

/-- **Anti-linear families of forms.**  If the family of maps `w` is of class `3` and the values `V(x)(y)`, in
a chart `ψ` of `Q`, are sc-smooth of class `k` near `(x₀, y₀)`, then so is the family of the `(0,1)`-forms along
`w(x)` with the value `V(x)(y)` on the vector with the coordinate `c(θ(x), y)`. -/
theorem surfFormAt_antiExt (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (J : AlmostComplexStructure E Q) {w : X 0 → S.S → Q}
    {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε}
    (hw : SurfScAt (A := E2) (E := E) ε e0 emono w x₀ y₀) {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N')
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {κ : OpenPartialHomeomorph S.S ℂ}
    (hκ : P1soHolChart S κ) (hy₀ : y₀ ∈ κ.source) {c : P × S.S → ℂ}
    (hc : ∀ᶠ y in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ c y)
    (hc0 : c (θ x₀, y₀) ≠ 0) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hs : w x₀ y₀ ∈ ψ.source) {V : X 0 → S.S → E}
    (hV : ScFormAt k δ h0 hmono (fun x z => V x (ofPlane (A := E2) y₀ z)) x₀ (toPlane (A := E2) y₀ y₀)) :
    SurfFormAt k δ h0 hmono w (fun x y => antiExt S κ y (c (θ x, y)) (J.J (w x y))
      (rdInv ψ (w x y) (V x y))) x₀ y₀ := by
  refine ⟨hw.1, ?_⟩
  set q₀ := w x₀ y₀ with hq₀
  set ψ₀ := chartAt E q₀ with hψ₀
  have hψ₀m : ψ₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q₀
  have hq₀s : q₀ ∈ ψ₀.source := mem_chart_source E q₀
  -- the coefficient
  let Φ : (P × ℂ) × E → E →L[ℝ] (ℂ →L[ℝ] E) := fun v =>
    antiOp ((ContinuousLinearMap.mul ℝ ℂ (c (v.1.1, ofPlane (A := E2) y₀ v.1.2))⁻¹).comp
        (fderiv ℝ (fun z => κ (ofPlane (A := E2) y₀ z)) v.1.2))
      (readJ J ψ₀ v.2) (chg ψ ψ₀ (ψ (ψ₀.symm v.2)))
  have hκr : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), ofPlane (A := E2) y₀ z ∈ κ.source :=
    (tendsto_ofPlane (A := E2) y₀).eventually (κ.open_source.mem_nhds hy₀)
  have hκs : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀),
      ContDiffAt ℝ ∞ (fun z => κ (ofPlane (A := E2) y₀ z)) z := by
    filter_upwards [hκr, contMDiffAt_ofPlane (A := E2) y₀] with z h1 h2
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := κ) z (hκ.smooth _ h1) h2)
  have hΦ : ∀ᶠ v in 𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀), ContDiffAt ℝ ∞ Φ v := by
    have t1 : Tendsto (fun v : (P × ℂ) × E => v.1) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀))
      (𝓝 (θ x₀, toPlane (A := E2) y₀ y₀)) := continuousAt_fst
    have t2 : Tendsto (fun v : (P × ℂ) × E => v.1.2) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀))
      (𝓝 (toPlane (A := E2) y₀ y₀)) := (continuous_snd.comp continuous_fst).continuousAt
    have t3 : Tendsto (fun v : (P × ℂ) × E => v.2) (𝓝 ((θ x₀, toPlane (A := E2) y₀ y₀), ψ₀ q₀))
      (𝓝 (ψ₀ q₀)) := continuousAt_snd
    have n1 : ∀ᶠ w in 𝓝 (θ x₀, toPlane (A := E2) y₀ y₀), c (w.1, ofPlane (A := E2) y₀ w.2) ≠ 0 := by
      exact (tendsto_pair_ofPlane (A₁ := E2) (θ x₀) y₀).eventually
        (hc.self_of_nhds.continuousAt.eventually_ne hc0)
    have n2 : ∀ᶠ e in 𝓝 (ψ₀ q₀), e ∈ ψ₀.target ∧ ψ₀.symm e ∈ ψ.source := by
      refine Filter.Eventually.and (ψ₀.open_target.mem_nhds (ψ₀.map_source hq₀s))
        ((ψ₀.continuousAt_symm (ψ₀.map_source hq₀s)).eventually (ψ.open_source.mem_nhds ?_))
      rwa [ψ₀.left_inv hq₀s]
    filter_upwards [t1.eventually (contDiffAt_read_pair (A₁ := E2) hc), t1.eventually n1, t2.eventually hκs,
      t3.eventually n2] with v g1 g2 g3 g4
    have d1 : ContDiffAt ℝ ∞ (fun v : (P × ℂ) × E => (c (v.1.1, ofPlane (A := E2) y₀ v.1.2))⁻¹) v :=
      ContDiffAt.inv (ContDiffAt.comp v (g := fun w : P × ℂ => c (w.1, ofPlane (A := E2) y₀ w.2)) g1
        contDiffAt_fst) g2
    have d2 : ContDiffAt ℝ ∞ (fun v : (P × ℂ) × E =>
        fderiv ℝ (fun z => κ (ofPlane (A := E2) y₀ z)) v.1.2) v :=
      ContDiffAt.comp v (g := fun z => fderiv ℝ (fun z => κ (ofPlane (A := E2) y₀ z)) z)
        (g3.fderiv_right (by simp)) (contDiffAt_snd.comp v contDiffAt_fst)
    have d3 : ContDiffAt ℝ ∞ (fun v : (P × ℂ) × E => readJ J ψ₀ v.2) v :=
      ContDiffAt.comp v (contDiffAt_readJ J hψ₀m g4.1) contDiffAt_snd
    have d4 : ContDiffAt ℝ ∞ (fun v : (P × ℂ) × E => chg ψ ψ₀ (ψ (ψ₀.symm v.2))) v := by
      have e1 : ContDiffAt ℝ ∞ (chg ψ ψ₀) (ψ (ψ₀.symm v.2)) :=
        contDiffAt_chg hψ hψ₀m (ψ.map_source g4.2) (by
          rw [ψ.left_inv g4.2]; exact ψ₀.map_target g4.1)
      have e2 : ContDiffAt ℝ ∞ (fun e => ψ (ψ₀.symm e)) v.2 :=
        contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) v.2
          ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds g4.2))
          ((contMDiffOn_symm_of_mem_maximalAtlas hψ₀m).contMDiffAt (ψ₀.open_target.mem_nhds g4.1)))
      exact ContDiffAt.comp v (g := fun e => chg ψ ψ₀ (ψ (ψ₀.symm e))) (ContDiffAt.comp v.2 e1 e2) contDiffAt_snd
    exact ContDiffAt.antiOp ((((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp v d1)).clm_comp d2) d3 d4
  have k2 := hV.mulSmooth hk2 hk3 hw.2 hN' hx₀ hθ (Φ := Φ) (by
    have e : extChartAt 𝓘(ℝ, E) (w x₀ y₀) (w x₀ (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀))) = ψ₀ q₀ := by
      rw [ofPlane_toPlane_self]; rfl
    rw [e]; exact hΦ)
  refine k2.congr ?_
  have hz := tendsto_pair_ofPlane (A₁ := E2) x₀ y₀
  have hz2 : Tendsto (fun v : X 0 × ℂ => v.2) (𝓝 (x₀, toPlane (A := E2) y₀ y₀))
    (𝓝 (toPlane (A := E2) y₀ y₀)) := continuousAt_snd
  have c1 := (Tendsto.comp hw.1 hz).eventually ((ψ₀.open_source.inter ψ.open_source).mem_nhds ⟨hq₀s, hs⟩)
  filter_upwards [c1, hz2.eventually hκr, hz2.eventually (contMDiffAt_ofPlane (A := E2) y₀)]
    with v h1 h2 h3
  obtain ⟨h1, h1'⟩ : w v.1 (ofPlane (A := E2) y₀ v.2) ∈ ψ₀.source ∧
    w v.1 (ofPlane (A := E2) y₀ v.2) ∈ ψ.source := h1
  ext d
  have e1 : ψ₀.symm (extChartAt 𝓘(ℝ, E) (w x₀ y₀) (w v.1 (ofPlane (A := E2) y₀ v.2))) =
    w v.1 (ofPlane (A := E2) y₀ v.2) := ψ₀.left_inv h1
  have e2 : fderiv ℝ (fun z => κ (ofPlane (A := E2) y₀ z)) v.2 d =
      S.areaMD κ (ofPlane (A := E2) y₀ v.2) (dOf (A := E2) y₀ v.2 d) := by
    have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ (ofPlane (A := E2) y₀ v.2) :=
      (hκ.smooth _ h2).mdifferentiableAt (by simp)
    have a2 := mfderiv_comp v.2 a1 (h3.mdifferentiableAt (by simp))
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L d) (mfderiv_eq_fderiv.symm.trans a2)
  simp only [Φ, antiOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [e1, e2]
  simp only [surfRead, ContinuousLinearMap.comp_apply, antiExt_apply]
  rw [cmat_apply, cmat_apply, map_sub, map_smul, map_smul]
  have e3 : chg ψ ψ₀ (ψ (w v.1 (ofPlane (A := E2) y₀ v.2))) (V v.1 (ofPlane (A := E2) y₀ v.2)) =
      rd ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2)) (rdInv ψ (w v.1 (ofPlane (A := E2) y₀ v.2))
        (V v.1 (ofPlane (A := E2) y₀ v.2))) := by
    rw [rd_trans hψ hψ₀m h1' h1, rd_rdInv hψ h1']
  have e4 : ∀ e, readJ J ψ₀ (extChartAt 𝓘(ℝ, E) (w x₀ y₀) (w v.1 (ofPlane (A := E2) y₀ v.2)))
      (rd ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2)) e) =
        rd ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2)) (J.J (w v.1 (ofPlane (A := E2) y₀ v.2)) e) := by
    intro e
    have e5 : readJ J ψ₀ (ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2))) =
        (rd ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2))).comp ((J.J (w v.1 (ofPlane (A := E2) y₀ v.2))).comp
          (rdInv ψ₀ (w v.1 (ofPlane (A := E2) y₀ v.2)))) := by
      unfold readJ
      rw [ψ₀.left_inv h1]
      rfl
    refine (congrArg (fun L : E →L[ℝ] E => L _) e5).trans ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [rdInv_rd hψ₀m h1]
  rw [e3, e4]

end Anti

/-! ## 3. The forms of `F` near a point -/

section Values

variable {X : ScBanach} {k : ℕ} {δ' : ℕ → ℝ} {h0' : 0 ≤ δ' 0} {hmono' : StrictMono δ'} {x₀ : X 0} {y₀ : S.S}
  {N : Set (X 0)}

/-- **From the cylinder to the surface.**  `g` is a coordinate near `y₀` with the inverse `σ`, and the function
`R(x)` on the cylinder is `r V(x)` in this coordinate. -/
theorem scFormAt_of_block (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hN : IsOpen N) (hx₀ : x₀ ∈ N)
    {R : X 0 → ℝ × ℝ → E} (hR : IsScCyl δ' h0' hmono' k N R) {g : S.S → ℝ × ℝ} {σ : ℝ × ℝ → S.S}
    (hg : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ g y) (hg0 : g y₀ ∈ openStrip)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ (g y₀)) (hinv : ∀ᶠ y in 𝓝 y₀, σ (g y) = y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : r (g y₀) ≠ 0) {V : X 0 → S.S → E}
    (hV : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ N, R x (g y) = r (g y) • V x y) :
    ScFormAt k δ' h0' hmono' (fun x z => V x (ofPlane (A := E2) y₀ z)) x₀ (toPlane (A := E2) y₀ y₀) := by
  have ht := tendsto_ofPlane (A := E2) y₀
  have e0 : ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀) = y₀ := ofPlane_toPlane_self y₀
  have hsm : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀),
      ContDiffAt ℝ ∞ (fun z => g (ofPlane (A := E2) y₀ z)) z := by
    filter_upwards [ht.eventually hg, contMDiffAt_ofPlane (A := E2) y₀] with z h1 h2
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) z h1 h2)
  have hc : IsScSmooth (F := ScBanach.const ℝ) N fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_open hN) (0 : ℝ)
  have hinj : Function.Injective (fderiv ℝ (fun z => g (ofPlane (A := E2) y₀ z)) (toPlane (A := E2) y₀ y₀)) := by
    have a1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (toPlane (A := E2) y₀ ∘ σ) (g y₀) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (toPlane (A := E2) y₀) (σ (g y₀)) := by
        rw [hinv.self_of_nhds]
        exact (contMDiffAt_toPlane (A := E2) y₀).self_of_nhds.mdifferentiableAt (by simp)
      exact h1.comp (g y₀) hσ
    have a2 : DifferentiableAt ℝ (toPlane (A := E2) y₀ ∘ σ) (g (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀))) := by
      rw [e0]; exact a1.differentiableAt
    have a3 := fderiv_comp (toPlane (A := E2) y₀ y₀) a2 (hsm.self_of_nhds.differentiableAt (by simp))
    have a4 : ((toPlane (A := E2) y₀ ∘ σ) ∘ fun z => g (ofPlane (A := E2) y₀ z)) =ᶠ[𝓝 (toPlane (A := E2) y₀ y₀)]
        id := by
      filter_upwards [ht.eventually hinv, eventually_toPlane_ofPlane (A := E2) y₀] with z h1 h2
      change toPlane (A := E2) y₀ (σ (g (ofPlane (A := E2) y₀ z))) = z
      rw [h1, h2]
    rw [a4.fderiv_eq, fderiv_id] at a3
    intro v w hvw
    have b1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) a3
    have b2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) a3
    exact b1.trans ((congrArg _ hvw).trans b2.symm)
  have hs : Tendsto (fun w : ℝ × ℂ => w.2) (𝓝 ((0 : ℝ), toPlane (A := E2) y₀ y₀))
    (𝓝 (toPlane (A := E2) y₀ y₀)) := continuousAt_snd
  have k1 := hR.scFormAt hN hc hx₀ (g := fun w : ℝ × ℂ => g (ofPlane (A := E2) y₀ w.2))
    (z₀ := toPlane (A := E2) y₀ y₀)
    (by
      filter_upwards [hs.eventually hsm] with w hw
      exact ContDiffAt.comp (g := fun z => g (ofPlane (A := E2) y₀ z)) w hw contDiffAt_snd)
    (by change g (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y₀)) ∈ _; rw [e0]; exact hg0) hinj
  have hB : ScAt δ' h0' hmono' (fun (_ : X 0) (_ : ℂ) => (0 : ℝ)) x₀ (toPlane (A := E2) y₀ y₀) :=
    scAt_const hN hx₀ hc (Φ := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
  have hrn : ∀ᶠ z in 𝓝 (toPlane (A := E2) y₀ y₀), r (g (ofPlane (A := E2) y₀ z)) ≠ 0 := by
    have h1 : ContinuousAt (fun y => r (g y)) y₀ :=
      hr.continuous.continuousAt.comp hg.self_of_nhds.continuousAt
    exact ht.eventually (h1.eventually_ne hr0)
  have k2 := k1.mulSmooth hk2 hk3 hB hN hx₀ hc
    (Φ := fun v : (ℝ × ℂ) × ℝ => (r (g (ofPlane (A := E2) y₀ v.1.2)))⁻¹ • ContinuousLinearMap.id ℝ E) (by
      have hs' : Tendsto (fun v : (ℝ × ℂ) × ℝ => v.1.2) (𝓝 (((0 : ℝ), toPlane (A := E2) y₀ y₀), (0 : ℝ)))
        (𝓝 (toPlane (A := E2) y₀ y₀)) := (continuous_snd.comp continuous_fst).continuousAt
      filter_upwards [hs'.eventually hsm, hs'.eventually hrn] with v h1 h2
      have h3 : ContDiffAt ℝ ∞ (fun z => (r (g (ofPlane (A := E2) y₀ z)))⁻¹) v.1.2 :=
        (hr.contDiffAt.comp v.1.2 h1).inv h2
      have h4 : ContDiffAt ℝ ∞ (fun v : (ℝ × ℂ) × ℝ => (r (g (ofPlane (A := E2) y₀ v.1.2)))⁻¹) v :=
        ContDiffAt.comp (g := fun z => (r (g (ofPlane (A := E2) y₀ z)))⁻¹) v h3
          (contDiffAt_snd.comp v contDiffAt_fst)
      exact h4.smul contDiffAt_const)
  refine k2.congr ?_
  have hz2 : Tendsto (fun v : X 0 × ℂ => v.2) (𝓝 (x₀, toPlane (A := E2) y₀ y₀))
    (𝓝 (toPlane (A := E2) y₀ y₀)) := continuousAt_snd
  have hz1 : ∀ᶠ v : X 0 × ℂ in 𝓝 (x₀, toPlane (A := E2) y₀ y₀), v.1 ∈ N :=
    continuousAt_fst.eventually (hN.mem_nhds hx₀)
  filter_upwards [hz2.eventually (ht.eventually hV), hz2.eventually hrn, hz1] with v h1 h2 h3
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  rw [h1 _ h3, smul_smul, inv_mul_cancel₀ h2, one_smul]

variable (h : IsCentre A δ) (J : AlmostComplexStructure E Q) {f : X 0 → Form E S}

/-- A family of `(0,1)`-forms along `u` from its values on a coordinate field. -/
private lemma surfFormAt_of_value (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hN : IsOpen N) (hx₀ : x₀ ∈ N)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hf : ∀ x ∈ N, IsForm (ComplexAlong.of J hu) (f x))
    (hy₀ : y₀ ∉ nodalPts S) {κ : OpenPartialHomeomorph S.S ℂ} (hκ : P1soHolChart S κ) (hy : y₀ ∈ κ.source)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hs : u y₀ ∈ ψ.source) {c : S.S → ℂ} (hc : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c y)
    (hc0 : c y₀ ≠ 0)
    (hV : ScFormAt k δ' h0' hmono' (fun x z => rd ψ (u (ofPlane (A := E2) y₀ z))
      (f x (ofPlane (A := E2) y₀ z) (Dsymm κ (κ (ofPlane (A := E2) y₀ z)) (c (ofPlane (A := E2) y₀ z)))))
      x₀ (toPlane (A := E2) y₀ y₀)) :
    SurfFormAt k δ' h0' hmono' (fun _ => u) f x₀ y₀ := by
  have hθ : IsScSmooth (F := ScBanach.const ℝ) N fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_open hN) (0 : ℝ)
  have hs2 : Tendsto (fun w : ℝ × S.S => w.2) (𝓝 ((0 : ℝ), y₀)) (𝓝 y₀) := continuousAt_snd
  have hw : SurfScAt (A := E2) (E := E) δ' h0' hmono' (fun _ => u) x₀ y₀ :=
    surfScAt_const (Φ := fun w : ℝ × S.S => u w.2) hN hx₀ hθ (Eventually.of_forall fun w =>
      ContMDiffAt.comp w hu.contMDiffAt contMDiffAt_snd)
  have k1 := surfFormAt_antiExt hk2 hk3 J hw hN hx₀ hθ hκ hy (c := fun w : ℝ × S.S => c w.2)
    (by filter_upwards [hs2.eventually hc] with w h1 using ContMDiffAt.comp w h1 contMDiffAt_snd) hc0 hψ hs
    (V := fun x y => rd ψ (u y) (f x y (Dsymm κ (κ y) (c y)))) hV
  refine k1.congr ?_
  have hz1 : ∀ᶠ v : X 0 × S.S in 𝓝 (x₀, y₀), v.1 ∈ N := continuousAt_fst.eventually (hN.mem_nhds hx₀)
  have hz2 : Tendsto (fun v : X 0 × S.S => v.2) (𝓝 (x₀, y₀)) (𝓝 y₀) := continuousAt_snd
  filter_upwards [hz1, hz2.eventually (κ.open_source.mem_nhds hy), hz2.eventually (eventually_off hy₀),
    hz2.eventually (hu.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hs)),
    hz2.eventually (hc.self_of_nhds.continuousAt.eventually_ne hc0)] with v h1 h2 h3 h4 h5
  refine ⟨rfl, ?_⟩
  have h6 : (ComplexAlong.of J hu).IsAnti (f v.1) v.2 := (hf _ h1).anti _ h3
  change antiExt S κ v.2 (c v.2) (J.J (u v.2)) (rdInv ψ (u v.2) (rd ψ (u v.2) _)) = _
  rw [rdInv_rd hψ h4]
  exact antiExt_self hκ h2 h5 h6

include h in
/-- **The forms of a family with sc-smooth blocks are sc-smooth near every non-nodal point.** -/
theorem IsScForms.surfFormAt (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hN : IsOpen N) (hx₀ : x₀ ∈ N)
    (hf : ∀ x ∈ N, IsForm (ComplexAlong.of J h.smooth) (f x)) (hb : IsScForms A δ' h0' hmono' k N f)
    (hy₀ : y₀ ∉ nodalPts S) : SurfFormAt k δ' h0' hmono' (fun _ => u) f x₀ y₀ := by
  have hu := h.smooth
  rcases A.cover y₀ with ⟨i, hy, hy1⟩ | ⟨x, hy, hy1⟩
  · -- a disc
    have hst : ∀ z, stripDisc (stripInv 0 1 z) = z := fun z => by
      have := stripAt_stripInv 0 one_pos z
      simpa [stripAt] using this
    have hsq : (stripInv 0 1 (A.disc i y₀)).1 ^ 2 + ((stripInv 0 1 (A.disc i y₀)).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
      have h1 := norm_stripDisc_sq (stripInv 0 1 (A.disc i y₀))
      rw [hst] at h1
      nlinarith [norm_nonneg (A.disc i y₀)]
    refine surfFormAt_of_value J hk2 hk3 hN hx₀ hu hf hy₀ (A.disc_hol i) hy (A.discQ_mem i) (A.disc_image i _ hy)
      (c := fun _ => 4) (Eventually.of_forall fun _ => contMDiffAt_const) (by norm_num) ?_
    refine scFormAt_of_block (V := fun x y => rd (A.discQ i) (u y) (f x y (Dsymm (A.disc i) (A.disc i y) 4)))
      hk2 hk3 hN hx₀ (hb.disc i) (g := fun y => stripInv 0 1 (A.disc i y))
      (σ := A.discPt i) ?_ (mem_openStrip_of_sq (by linarith)) ?_ ?_ (r := discCut) contDiff_discCut ?_ ?_
    · filter_upwards [(A.disc i).open_source.mem_nhds hy] with y hy
      exact ContMDiffAt.comp y (contDiff_stripInv 0 1).contMDiff.contMDiffAt ((A.disc_hol i).smooth y hy)
    · have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.disc i).symm (stripDisc (stripInv 0 1 (A.disc i y₀))) := by
        rw [hst]; exact (A.disc_hol i).smooth_symm _ ((A.disc i).map_source hy)
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (stripInv 0 1 (A.disc i y₀)) h2
        contDiff_stripDisc.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    · filter_upwards [(A.disc i).open_source.mem_nhds hy] with y hy
      rw [discPt, hst, (A.disc i).left_inv hy]
    · rw [discCut, Real.smoothTransition.one_of_one_le (by linarith)]; exact one_ne_zero
    · filter_upwards [(A.disc i).open_source.mem_nhds hy] with y hy x _
      change discCut _ • rd (A.discQ i) (u ((A.disc i).symm (stripDisc (stripInv 0 1 (A.disc i y)))))
        (f x ((A.disc i).symm (stripDisc (stripInv 0 1 (A.disc i y))))
          (Dsymm (A.disc i) (stripDisc (stripInv 0 1 (A.disc i y))) 4)) = _
      rw [hst, (A.disc i).left_inv hy]
  · -- a neck
    have hyx : y₀ ≠ x.1 := fun e => hy₀ (e ▸ x.2)
    have hw0 : A.neck x y₀ ≠ 0 := neck_ne_zero hy hyx
    obtain ⟨p₀, hp₀, hp1⟩ := exists_expPolar_eq hw0
    have hp1' : 1 ≤ p₀.1 := by
      have h1 := (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hy1
      rw [hp1, le_div_iff₀ (by positivity)]; linarith
    set τ : ℝ := p₀.2 - 1 / 2 with hτ
    have hnk := (A.neck_hol x).smooth y₀ hy
    have hslit : ∀ᶠ y in 𝓝 y₀, A.neck x y / expPolar p₀ ∈ Complex.slitPlane ∧ A.neck x y ≠ 0 := by
      have h1 : ContinuousAt (fun y => A.neck x y / expPolar p₀) y₀ := hnk.continuousAt.div_const _
      refine Filter.Eventually.and (h1.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_))
        (hnk.continuousAt.eventually_ne hw0)
      rw [← hp₀, div_self (expPolar_ne_zero p₀)]; exact Complex.one_mem_slitPlane
    have hg0 : saGLog p₀ (A.neck x y₀) - (0, τ) = (p₀.1, 1 / 2) := by
      rw [← hp₀, saGLog_expPolar]
      ext
      · simp
      · simp [hτ]
    have hinv : ∀ᶠ y in 𝓝 y₀, A.neckPt x (saGLog p₀ (A.neck x y) - (0, τ) + (0, τ)) = y := by
      filter_upwards [(A.neck x).open_source.mem_nhds hy, hslit] with y hy h1
      rw [sub_add_cancel, neckPt, expPolar_saGLog p₀ h1.2, (A.neck x).left_inv hy]
    have hper : ∀ z ∈ N, ∀ s t, neckBlock A x (f z) (s, t + 1) = neckBlock A x (f z) (s, t) := fun z _ s t => by
      simp only [neckBlock, formVal_periodic]
    refine surfFormAt_of_value J hk2 hk3 hN hx₀ hu hf hy₀ (A.neck_hol x) hy (A.neckQ_mem x) (A.neck_image x _ hy)
      (c := fun y => -2 * Real.pi * A.neck x y) ?_ (mul_ne_zero neg_two_pi_ne_zero hw0) ?_
    · filter_upwards [(A.neck x).open_source.mem_nhds hy] with y hy
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun z : ℂ => -2 * (Real.pi : ℂ) * z) y
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt ((A.neck_hol x).smooth y hy)
    refine scFormAt_of_block (V := fun z y => rd (A.neckQ x) (u y) (f z y (Dsymm (A.neck x) (A.neck x y)
        (-2 * Real.pi * A.neck x y)))) hk2 hk3 hN hx₀
      (R := fun z p => neckBlock A x (f z) (p.1, p.2 + τ)) ((hb.neck x).rotate (isScDomain_open hN) hper τ)
      (g := fun y => saGLog p₀ (A.neck x y) - (0, τ))
      (σ := fun p => A.neckPt x (p + (0, τ))) ?_ ?_ ?_ hinv
      (r := fun p => Real.smoothTransition p.1) (Real.smoothTransition.contDiff.comp contDiff_fst) ?_ ?_
    · filter_upwards [(A.neck x).open_source.mem_nhds hy, hslit] with y hy h1
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) y (contDiffAt_saGLog p₀ h1.1).contMDiffAt
        ((A.neck_hol x).smooth y hy)).sub contMDiffAt_const
    · rw [hg0]; exact ⟨mem_univ _, by norm_num, by norm_num⟩
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => expPolar (p + (0, τ)) :=
        contDiff_expPolar.comp (contDiff_id.add contDiff_const)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.neck x).symm
          (expPolar (saGLog p₀ (A.neck x y₀) - (0, τ) + (0, τ))) := by
        rw [sub_add_cancel, expPolar_saGLog p₀ hw0]
        exact (A.neck_hol x).smooth_symm _ ((A.neck x).map_source hy)
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (saGLog p₀ (A.neck x y₀) - (0, τ)) h2
        h1.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    · rw [hg0, Real.smoothTransition.one_of_one_le hp1']; exact one_ne_zero
    · filter_upwards [(A.neck x).open_source.mem_nhds hy, hslit] with y hy h1 z _
      have e1 : ((saGLog p₀ (A.neck x y) - (0, τ)).1, (saGLog p₀ (A.neck x y) - (0, τ)).2 + τ) =
          saGLog p₀ (A.neck x y) := by ext <;> simp
      have e2 := expPolar_saGLog p₀ h1.2
      have e3 : A.neckPt x (saGLog p₀ (A.neck x y)) = y := by rw [neckPt, e2, (A.neck x).left_inv hy]
      change neckBlock A x (f z) ((saGLog p₀ (A.neck x y) - (0, τ)).1, (saGLog p₀ (A.neck x y) - (0, τ)).2 + τ) = _
      rw [e1, neckBlock, formVal_apply, e3, dPolar, e2]
      have e4 : (saGLog p₀ (A.neck x y) - (0, τ)).1 = (saGLog p₀ (A.neck x y)).1 := by simp
      rw [e4]

end Values

end GWMemoir.General
