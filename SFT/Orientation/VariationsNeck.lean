import SFT.Orientation.VariationsTwist
import SFT.Orientation.VariationsFill

/-!
# A vector field on a glued surface as a field on the closed surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `Y` be the surface which one gets from a closed surface `S` by gluing at the nodal pairs, `q : S° → Y` the projection from the complement of the small discs, and let `U` be a vector field on `Y`.

* `pullF`: the field `q^*U` on `S°`; `exists_pushCoord`, **`readV_pullF`**: its readings.
* `neckRead`: the reading of `q^*U` in the coordinate of a disc, minus the field `ℓ χ(z) z` of a twist; `neckField`: the field on `S°` with these readings on the discs.
* **`neckField_isNeckField`**: if `∂̄U` is the derivative of the structures in the direction of a twist and of a deformation, then `NeckField` holds.
* **`differentiableAt_neckRead`**, **`neckRead_partner`**: the readings are holomorphic on `|c| < |z| ≤ 1`, and the relation between the two ends of a neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase SFT.Orientation

noncomputable section

namespace SFT

variable {X Y : NodalSurface 0} (B : FrozenBase X Y)

/-! ## 1. The field `q^*U` -/

open Classical in
/-- **The field `q^*U`** on the domain of the gluing. -/
def pullF (U : Y.S → E2) (p : X.S) : E2 :=
  if hp : p ∈ B.𝒟.dom B.c₀ then (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2) (U (B.q p)) else 0

variable {B}

theorem pullF_of_mem (U : Y.S → E2) {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) : pullF B U p = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2) (U (B.q p)) := dif_pos hp

/-- The readings of a smooth vector field are smooth. -/
theorem smooth_readV {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : HolChart Y.j φ) {U : Y.S → E2} (hU : SmoothVectorField U) {y : Y.S} (hy : y ∈ φ.source) : ContDiffAt ℝ ∞ (readV φ U) (φ y) :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ y) (g := readVF φ U) (f := φ.symm) (by rw [φ.left_inv hy]; exact contMDiffAt_readVF hφ hU hy) (hφ.smooth_symm _ (φ.map_source hy)))

/-- **A chart of `S` as a chart of the glued surface.** -/
theorem exists_pushCoord {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart B.k₀ φ) {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ φ.source) :
    ∃ φ' : OpenPartialHomeomorph Y.S ℂ, HolChart Y.j φ' ∧ B.q p ∈ φ'.source ∧ ∀ᶠ p' in 𝓝 p, φ' (B.q p') = φ p' := by
  let G := B.𝒟.plumb B.c₀
  let O : Set X.S := (GluingRel.loc (G := G) hp).source
  have hO : IsOpen O := (GluingRel.loc (G := G) hp).open_source
  let χ := φ.restrOpen O hO
  have hsrc : ∀ p', p' ∈ χ.source ↔ p' ∈ φ.source ∧ p' ∈ O := fun p' => by rw [OpenPartialHomeomorph.restrOpen_source]; rfl
  have hd : χ.source ⊆ B.𝒟.dom B.c₀ := fun p' h => GluingRel.loc_source_subset (G := G) hp ((hsrc p').1 h).2
  have hi : InjOn (B.𝒟.proj B.c₀) χ.source := fun a ha b hb e => (GluingRel.loc (G := G) hp).injOn ((hsrc a).1 ha).2 ((hsrc b).1 hb).2 ((congrFun (GluingRel.coe_loc (G := G) hp) a).trans (e.trans (congrFun (GluingRel.coe_loc (G := G) hp) b).symm))
  have hpχ : p ∈ χ.source := (hsrc p).2 ⟨hx, GluingRel.mem_loc_source (G := G) hp⟩
  have h0 : P1soHolChart (withJ X B.k₀) φ := ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
  have h1 : P1soHolChart Y (B.ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph (pushChart χ hd hi)) :=
    holChart_iso B.ψ (pushChart_hol _ _ B.agrees (P1soHolChart_restrOpen h0 _))
  refine ⟨_, ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ?_, ?_⟩
  · change B.ψ.φ.symm (B.ψ.φ (B.𝒟.proj B.c₀ p)) ∈ (pushChart χ hd hi).source
    rw [B.ψ.φ.symm_apply_apply, pushChart_source]; exact ⟨p, hpχ, rfl⟩
  · filter_upwards [χ.open_source.mem_nhds hpχ] with p' hp'
    change pushChart χ hd hi (B.ψ.φ.symm (B.ψ.φ (B.𝒟.proj B.c₀ p'))) = _
    rw [B.ψ.φ.symm_apply_apply]; exact pushChart_proj _ _ hp'

/-- The coordinates of the discs are holomorphic for `k₀`. -/
theorem holChart_disc (x : nodalPts X) : HolChart B.k₀ (B.𝒟.chart x) :=
  ⟨(B.𝒟.hol x).smooth, (B.𝒟.hol x).smooth_symm, fun p hp v => by rw [B.std x p hp]; exact (B.𝒟.hol x).holo p hp v⟩

/-- The differential of the inverse of `q`, in charts. -/
theorem dc_sec {φ : OpenPartialHomeomorph X.S ℂ} (hφ : SmoothChart φ) {φ' : OpenPartialHomeomorph Y.S ℂ} (hφ' : SmoothChart φ') {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ φ.source) (hx' : B.q p ∈ φ'.source) (h : ∀ᶠ p' in 𝓝 p, φ' (B.q p') = φ p') (v : E2) :
    dc φ p ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2) v) = dc φ' (B.q p) v := by
  have hsec := (contMDiffAt_sec hp).continuousAt
  rw [ContinuousAt, sec_q hp] at hsec
  have e : (fun y => φ (B.sec hp y)) =ᶠ[𝓝 (B.q p)] φ' := by
    filter_upwards [hsec.eventually h, eventually_q_sec hp] with y h3 h4
    rw [← h3, h4]
  have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => φ (B.sec hp y)) (B.q p) ((dc φ p).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p))) := by
    refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := φ) (f := B.sec hp) ?_ ((contMDiffAt_sec hp).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [sec_q hp]; exact hφ.hasMFDerivAt hx
  exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) (hasMFDerivAt_unique a1 ((hφ'.hasMFDerivAt hx').congr_of_eventuallyEq e))

/-- **The reading of `q^*U`** is the reading of `U`. -/
theorem readV_pullF (U : Y.S → E2) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : SmoothChart φ) {φ' : OpenPartialHomeomorph Y.S ℂ} (hφ' : SmoothChart φ') {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ φ.source) (hx' : B.q p ∈ φ'.source) (h : ∀ᶠ p' in 𝓝 p, φ' (B.q p') = φ p') :
    readV φ (pullF B U) =ᶠ[𝓝 (φ p)] readV φ' U := by
  have hq : ContinuousAt B.q p := (contMDiffAt_q hp).continuousAt
  have h1 : ∀ᶠ p' in 𝓝 p, dc φ p' (pullF B U p') = dc φ' (B.q p') (U (B.q p')) := by
    filter_upwards [h.eventually_nhds, φ.open_source.mem_nhds hx, (isOpen_dom (𝒟 := B.𝒟) (c := B.c₀)).mem_nhds hp, hq.eventually (φ'.open_source.mem_nhds hx')] with p' a1 a2 a3 a4
    rw [pullF_of_mem U a3]; exact dc_sec hφ hφ' a3 a2 a4 a1 _
  filter_upwards [SmoothChart.eventually_symm hx (h1.and (h.and (hq.eventually (φ'.open_source.mem_nhds hx'))))] with z ⟨a0, a1, a2, a3⟩
  rw [φ.right_inv a0] at a2
  have a4 : φ'.symm z = B.q (φ.symm z) := (congrArg φ'.symm a2).symm.trans (φ'.left_inv a3)
  rw [readV, a1, readV, a4]

/-! ## 2. The readings on the necks -/

/-- `‖B.c₀.at' x‖ < ‖z‖ ≤ 1` gives a point of the domain. -/
theorem pt_mem_dom {x : nodalPts X} {z : ℂ} (h1 : ‖B.c₀.at' x‖ < ‖z‖) (h2 : ‖z‖ ≤ 1) : B.𝒟.pt x z ∈ B.𝒟.dom B.c₀ :=
  (mem_dom_iff (pt_mem_cdisk h2 h2)).2 fun _ => by rw [chart_pt h2]; exact h1

variable (B) in
/-- **The reading of `q^*U` in the coordinate of the disc `x`, minus the field of the twist** `ℓ_x χ(z) z`. -/
def neckRead (U : Y.S → E2) (ℓ : nodalPts X → ℂ) (x : nodalPts X) (z : ℂ) : ℂ := readV (B.𝒟.chart x) (pullF B U) z - twistField ‖B.c₀.at' x‖ (ℓ x) z

open Classical in
variable (B) in
/-- **The field on `S°`**: `q^*U` off the discs, and `q^*U` minus the field of the twist on the discs. -/
def neckField (U : Y.S → E2) (ℓ : nodalPts X → ℂ) (p : X.S) : E2 :=
  if h : ∃ x, p ∈ B.𝒟.cdisk x 1 then dci (B.𝒟.chart h.choose) p (neckRead B U ℓ h.choose (B.𝒟.chart h.choose p)) else pullF B U p

variable {U : Y.S → E2} {ℓ : nodalPts X → ℂ}

theorem neckField_on {x : nodalPts X} {p : X.S} (h : p ∈ B.𝒟.cdisk x 1) : neckField B U ℓ p = dci (B.𝒟.chart x) p (neckRead B U ℓ x (B.𝒟.chart x p)) := by
  have h' : ∃ x, p ∈ B.𝒟.cdisk x 1 := ⟨x, h⟩
  have e : h'.choose = x := eq_of_mem h'.choose_spec h
  rw [neckField, dif_pos h', e]

theorem neckField_off {p : X.S} (h : ∀ x, p ∉ B.𝒟.cdisk x 1) : neckField B U ℓ p = pullF B U p := dif_neg fun ⟨x, hx⟩ => h x hx

/-- `∂̄ f = 0` at a point where `f` has a real derivative gives a complex derivative. -/
theorem differentiableAt_of_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h : dbar nodeKS_J f z = 0) : DifferentiableAt ℂ f z := by
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hf, ?_⟩
  have h1 := (smul_eq_zero.1 h).resolve_left (by norm_num)
  rw [nodeKS_J_apply] at h1
  rw [smul_eq_mul]
  linear_combination (-Complex.I) * h1 + fderiv ℝ f z Complex.I * Complex.I_mul_I

/-- `∂̄` of the field of the twist. -/
theorem dbar_twistField {r : ℝ} {z : ℂ} (hz : z ≠ 0) (ℓ : ℂ) : dbar nodeKS_J (twistField r ℓ) z = (1 / 2 : ℝ) • (twistFieldDeriv r z ℓ 1 + Complex.I * twistFieldDeriv r z ℓ Complex.I) := by
  rw [dbar, (hasFDerivAt_twistField hz ℓ).fderiv, nodeKS_J_apply]

theorem contDiffAt_twistField {r : ℝ} {z : ℂ} (hz : z ≠ 0) (ℓ : ℂ) : ContDiffAt ℝ ∞ (twistField r ℓ) z := by
  have h1 : ContDiffAt ℝ ∞ (twistCut r) z := Real.smoothTransition.contDiffAt.comp z (((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).div_const _)
  exact contDiffAt_const.mul (contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z h1))

variable (B) in
/-- **`A'` is the derivative of the structures in the direction of a twist on the necks and of a deformation off the necks**: on the necks `2i A' = i Dξ - Dξ i` with the field `ξ` of the twist, and off the necks `A' = q_*A`. -/
structure IsGluedForm (ℓ : nodalPts X → ℂ) (A' : Omega01 Y.j) (A : Omega01 B.k₀) : Prop where
  neck : ∀ x p, p ∈ B.𝒟.dom B.c₀ → p ∈ B.𝒟.cdisk x 1 → ∀ φ : OpenPartialHomeomorph Y.S ℂ, HolChart Y.j φ → B.q p ∈ φ.source → (∀ᶠ p' in 𝓝 p, φ (B.q p') = B.𝒟.chart x p') → ∀ v,
    2 * Complex.I * dc φ (B.q p) (A'.val (B.q p) v) = Complex.I * twistFieldDeriv ‖B.c₀.at' x‖ (B.𝒟.chart x p) (ℓ x) (dc φ (B.q p) v) - twistFieldDeriv ‖B.c₀.at' x‖ (B.𝒟.chart x p) (ℓ x) (Complex.I * dc φ (B.q p) v)
  free : ∀ p (hp : p ∈ B.𝒟.dom B.c₀), (∀ x, p ∉ B.𝒟.cdisk x 1) → ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2) (A'.val (B.q p) v) = A.val p ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hp) (B.q p) : E2 →L[ℝ] E2) v)
  zero : ∀ x p, p ∈ B.𝒟.cdisk x 1 → A.val p = 0

variable {A' : Omega01 Y.j} {A : Omega01 B.k₀}

/-- **On a disc** the reading is smooth with `∂̄ = 0`. -/
theorem neckRead_spec (hA : IsGluedForm B ℓ A' A) (hc : ∀ x, B.c₀.at' x ≠ 0) (hU : SmoothVectorField U) (hd : IsDbar Y.j U A'.val) {x : nodalPts X} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ B.𝒟.cdisk x 1) :
    ContDiffAt ℝ ∞ (neckRead B U ℓ x) (B.𝒟.chart x p) ∧ dbar nodeKS_J (neckRead B U ℓ x) (B.𝒟.chart x p) = 0 := by
  have hz : B.𝒟.chart x p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt ((mem_dom_iff hx).1 hp (hc x)))
  obtain ⟨φ, h1, h2, h3⟩ := exists_pushCoord (holChart_disc x) hp hx.1
  have e := readV_pullF U (holChart_disc x).smoothChart h1.smoothChart hp hx.1 h2 h3
  have e0 : φ (B.q p) = B.𝒟.chart x p := h3.self_of_nhds
  have s1 : ContDiffAt ℝ ∞ (readV φ U) (B.𝒟.chart x p) := e0 ▸ smooth_readV h1 hU h2
  have s2 := contDiffAt_twistField (r := ‖B.c₀.at' x‖) hz (ℓ x)
  have s3 : neckRead B U ℓ x =ᶠ[𝓝 (B.𝒟.chart x p)] fun z => readV φ U z - twistField ‖B.c₀.at' x‖ (ℓ x) z := e.mono fun z hz => by rw [neckRead, hz]
  refine ⟨(s1.sub s2).congr_of_eventuallyEq s3, ?_⟩
  have h4 := (isDbar_iff_coeff hU A').1 hd φ h1 _ h2
  have h5 := hA.neck x p hp hx φ h1 h2 h3 (dci φ (B.q p) 1)
  rw [h1.smoothChart.dc_dci h2, mul_one] at h5
  rw [coeff, readE_apply h2, e0] at h4
  rw [dbar_congr s3, DiscAtlas.dbar_sub' (s1.differentiableAt (by simp)) (s2.differentiableAt (by simp)), h4, dbar_twistField hz, Complex.real_smul]
  push_cast
  linear_combination (-Complex.I / 2) * h5 + (dc φ (B.q p) (A'.val (B.q p) (dci φ (B.q p) 1)) - 1 / 2 * twistFieldDeriv ‖B.c₀.at' x‖ (B.𝒟.chart x p) (ℓ x) 1) * Complex.I_mul_I

/-- **The readings are holomorphic on `|c| < |z| ≤ 1`.** -/
theorem differentiableAt_neckRead (hA : IsGluedForm B ℓ A' A) (hc : ∀ x, B.c₀.at' x ≠ 0) (hU : SmoothVectorField U) (hd : IsDbar Y.j U A'.val) (x : nodalPts X) {z : ℂ} (h1 : ‖B.c₀.at' x‖ < ‖z‖) (h2 : ‖z‖ ≤ 1) : DifferentiableAt ℂ (neckRead B U ℓ x) z := by
  obtain ⟨a, b⟩ := neckRead_spec hA hc hU hd (pt_mem_dom h1 h2) (pt_mem_cdisk (x := x) h2 h2)
  rw [chart_pt h2] at a b
  exact differentiableAt_of_dbar (a.differentiableAt (by simp)) b

/-- **The field on `S°` satisfies `NeckField`** for the discs of the gluing. -/
theorem neckField_isNeckField (hA : IsGluedForm B ℓ A' A) (hc : ∀ x, B.c₀.at' x ≠ 0) (hs : ∀ x, ‖B.c₀.at' x‖ ≤ 1 / 2) (hU : SmoothVectorField U) (hd : IsDbar Y.j U A'.val) :
    NeckField (k := B.k₀) B.𝒟.chart A (neckRead B U ℓ) (neckField B U ℓ) where
  hol x z h1 h2 := differentiableAt_neckRead hA hc hU hd x ((hs x).trans_lt h1) h2.le
  zero x p h1 h2 := hA.zero x p ⟨h1, h2⟩
  read x z h1 h2 := by
    have h3 := pt_mem_cdisk (𝒟 := B.𝒟) (x := x) h2.le h2.le
    change dc (B.𝒟.chart x) (B.𝒟.pt x z) (neckField B U ℓ (B.𝒟.pt x z)) = _
    rw [neckField_on h3, (holChart_disc x).smoothChart.dc_dci h3.1, chart_pt h2.le]
  out p hp := by
    have hdom : p ∈ B.𝒟.dom B.c₀ := fun x _ h => absurd (hp x h.1) (not_lt.2 (h.2.trans ((hs x).trans (by norm_num))))
    by_cases h : ∃ x, p ∈ B.𝒟.cdisk x 1
    · obtain ⟨x, hx⟩ := h
      have hr1 : ‖B.c₀.at' x‖ < 1 := (hs x).trans_lt (by norm_num)
      have hr0 : 0 < ‖B.c₀.at' x‖ := norm_pos_iff.2 (hc x)
      obtain ⟨a, b⟩ := neckRead_spec hA hc hU hd hdom hx
      have h1 : ∀ᶠ p' in 𝓝 p, neckField B U ℓ p' = dci (B.𝒟.chart x) p' (neckRead B U ℓ x (B.𝒟.chart x p')) := by
        have a1 : ∀ᶠ p' in 𝓝 p, ∀ x', x' ≠ x → p' ∉ B.𝒟.cdisk x' 1 := eventually_all.2 fun x' => by
          by_cases h : x' = x
          · exact Eventually.of_forall fun _ h' => absurd h h'
          · filter_upwards [(isClosed_cdisk (𝒟 := B.𝒟) x' le_rfl).isOpen_compl.mem_nhds fun h' => h (eq_of_mem h' hx)] with p' h' _ using h'
        filter_upwards [a1, (B.𝒟.chart x).open_source.mem_nhds hx.1] with p' a2 a3
        by_cases h : p' ∈ B.𝒟.cdisk x 1
        · exact neckField_on h
        · have h5 : 1 ≤ ‖B.𝒟.chart x p'‖ := by
            by_contra h'; exact h ⟨a3, (not_le.1 h').le⟩
          rw [neckField_off fun x' => by
            by_cases h' : x' = x
            · rw [h']; exact h
            · exact a2 x' h', neckRead, twistField, twistCut_of_one_le hr1 hr0 h5, Complex.ofReal_zero, mul_zero, mul_zero, sub_zero, readV, (B.𝒟.chart x).left_inv a3, (holChart_disc x).smoothChart.dci_dc a3]
      have h2 : readV (B.𝒟.chart x) (neckField B U ℓ) =ᶠ[𝓝 (B.𝒟.chart x p)] neckRead B U ℓ x := by
        filter_upwards [SmoothChart.eventually_symm hx.1 h1] with z ⟨a1, a2⟩
        rw [readV, a2, (holChart_disc x).smoothChart.dc_dci ((B.𝒟.chart x).map_target a1), (B.𝒟.chart x).right_inv a1]
      refine ⟨B.𝒟.chart x, holChart_disc x, hx.1, a.congr_of_eventuallyEq h2, ?_⟩
      rw [dbar_congr h2, b, coeff, readE_apply hx.1, hA.zero x p hx]; exact (map_zero _).symm
    · have hf : ∀ x, p ∉ B.𝒟.cdisk x 1 := fun x hx => h ⟨x, hx⟩
      obtain ⟨φ, hφ, hx⟩ := exists_holChart X B.k₀ p
      obtain ⟨φ', h1, h2, h3⟩ := exists_pushCoord hφ hdom hx
      have e0 : φ' (B.q p) = φ p := h3.self_of_nhds
      have e1 : neckField B U ℓ =ᶠ[𝓝 p] pullF B U := by
        have a1 : ∀ᶠ p' in 𝓝 p, ∀ x, p' ∉ B.𝒟.cdisk x 1 := eventually_all.2 fun x => (isClosed_cdisk (𝒟 := B.𝒟) x le_rfl).isOpen_compl.mem_nhds (hf x)
        exact a1.mono fun p' h => neckField_off h
      have e := (readV_congr φ hx e1).trans (readV_pullF U hφ.smoothChart h1.smoothChart hdom hx h2 h3)
      have s1 : ContDiffAt ℝ ∞ (readV φ' U) (φ p) := e0 ▸ smooth_readV h1 hU h2
      refine ⟨φ, hφ, hx, s1.congr_of_eventuallyEq e, ?_⟩
      have h4 := (isDbar_iff_coeff hU A').1 hd φ' h1 _ h2
      have key := dc_sec hφ.smoothChart h1.smoothChart hdom hx h2 h3
      have e2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hdom) (B.q p) : E2 →L[ℝ] E2) (dci φ' (B.q p) 1) = dci φ p 1 :=
        hφ.dC_injective hx ((key _).trans ((h1.smoothChart.dc_dci h2 1).trans (hφ.smoothChart.dc_dci hx 1).symm))
      rw [coeff, readE_apply h2, ← key, hA.free p hdom hf, e2, e0] at h4
      rw [dbar_congr e, h4, coeff, readE_apply hx]

/-- **The two ends of a neck.** -/
theorem neckRead_partner (hc : ∀ x, B.c₀.at' x ≠ 0) (hℓ : ∀ x, ℓ (partner x) = ℓ x) (x : nodalPts X) {w : ℂ} (h1 : ‖B.c₀.at' x‖ < ‖w‖) (h2 : ‖w‖ < 1) :
    neckRead B U ℓ (partner x) w = -(ℓ x * w) - w ^ 2 / B.c₀.at' x * neckRead B U ℓ x (B.c₀.at' x / w) := by
  set c := B.c₀.at' x with hcx
  have hcne : c ≠ 0 := hc x
  have hw : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hcne
  have hz : c / w ≠ 0 := div_ne_zero hcne hw
  have hz1 : ‖c / w‖ < 1 := by rw [norm_div, div_lt_one hw0]; exact h1
  have hz2 : ‖c‖ < ‖c / w‖ := by rw [norm_div, lt_div_iff₀ hw0]; nlinarith
  have hcp : B.c₀.at' (partner x) = c := B.c₀.at_partner x
  -- the two points over the same point of the glued surface
  set p := B.𝒟.pt x (c / w) with hp
  set s := B.𝒟.pt (partner x) w with hs
  have dp : p ∈ B.𝒟.dom B.c₀ := pt_mem_dom hz2 hz1.le
  have ds : s ∈ B.𝒟.dom B.c₀ := pt_mem_dom (by rw [hcp]; exact h1) h2.le
  have cp : B.𝒟.chart x p = c / w := chart_pt hz1.le
  have cs : B.𝒟.chart (partner x) s = w := chart_pt h2.le
  have hsp : p ∈ (B.𝒟.chart x).source := (pt_mem_cdisk hz1.le hz1.le).1
  have hss : s ∈ (B.𝒟.chart (partner x)).source := (pt_mem_cdisk h2.le h2.le).1
  have eq : B.q p = B.q s := (q_eq_iff dp ds).2 (Or.inr ⟨x, hcne, pt_mem_disk hz1.le hz1, pt_mem_disk h2.le h2, by rw [cp, cs, div_mul_cancel₀ _ hw]⟩)
  obtain ⟨φ, a1, a2, a3⟩ := exists_pushCoord (holChart_disc x) dp hsp
  obtain ⟨φ', b1, b2, b3⟩ := exists_pushCoord (holChart_disc (partner x)) ds hss
  have e1 := (readV_pullF U (holChart_disc x).smoothChart a1.smoothChart dp hsp a2 a3).self_of_nhds
  have e2 := (readV_pullF U (holChart_disc (partner x)).smoothChart b1.smoothChart ds hss b2 b3).self_of_nhds
  have a4 : φ (B.q p) = c / w := a3.self_of_nhds.trans cp
  have b4 : φ' (B.q s) = w := b3.self_of_nhds.trans cs
  rw [cp] at e1; rw [cs] at e2
  -- the change of the coordinates is `z ↦ c / z`
  have hch : φ' =ᶠ[𝓝 (B.q p)] fun y => c / φ y := by
    have k1 := (contMDiffAt_sec dp).continuousAt
    rw [ContinuousAt, sec_q dp] at k1
    have k2 := (contMDiffAt_sec ds).continuousAt
    rw [ContinuousAt, sec_q ds, ← eq] at k2
    have op : ∀ᶠ p' in 𝓝 p, p' ∈ B.𝒟.disk x 1 := by
      filter_upwards [(B.𝒟.chart x).open_source.mem_nhds hsp, ((B.𝒟.chart x).continuousAt hsp).norm.eventually (gt_mem_nhds (show ‖B.𝒟.chart x p‖ < 1 by rw [cp]; exact hz1))] with p' h h' using ⟨h, h'⟩
    have os : ∀ᶠ p' in 𝓝 s, p' ∈ B.𝒟.disk (partner x) 1 := by
      filter_upwards [(B.𝒟.chart (partner x)).open_source.mem_nhds hss, ((B.𝒟.chart (partner x)).continuousAt hss).norm.eventually (gt_mem_nhds (show ‖B.𝒟.chart (partner x) s‖ < 1 by rw [cs]; exact h2))] with p' h h' using ⟨h, h'⟩
    have es := eventually_sec ds
    have eqs := eventually_q_sec ds
    rw [← eq] at es eqs
    filter_upwards [k1.eventually (a3.and op), k2.eventually (b3.and os), eventually_q_sec dp, eqs, eventually_sec dp, es] with y ⟨c1, c2⟩ ⟨c3, c4⟩ c5 c6 c7 c8
    rw [c5] at c1; rw [c6] at c3
    rcases (q_eq_iff c7.1 c8.1).1 (c5.trans c6.symm) with h | ⟨x', h⟩
    · rw [h] at c2
      exact absurd (eq_of_mem (disk_subset_cdisk _ _ c2) (disk_subset_cdisk _ _ c4)).symm (partner_ne x)
    · obtain rfl : x' = x := eq_of_mem (disk_subset_cdisk _ _ h.2.1) (disk_subset_cdisk _ _ c2)
      have h4 := h.2.2.2
      have hne : B.𝒟.chart x' (B.sec dp y) ≠ 0 := left_ne_zero_of_mul (h4 ▸ h.1)
      rw [c1, c3, eq_div_iff hne, mul_comm]; exact h4
  have hder : ∀ v, dc φ' (B.q p) v = -(w ^ 2 / c) * dc φ (B.q p) v := fun v => by
    have k1 : HasDerivAt (fun z : ℂ => c / z) (-(w ^ 2 / c)) (φ (B.q p)) := by
      rw [a4]
      refine ((hasDerivAt_inv hz).const_mul c).congr_deriv ?_
      field_simp
    have k2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => c / φ y) (B.q p) (((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2 / c))).restrictScalars ℝ).comp (dc φ (B.q p))) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) (B.q p) (g := fun z : ℂ => c / z) (f := φ) (k1.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt (a1.smoothChart.hasMFDerivAt a2)
    have k3 := congrArg (fun L : E2 →L[ℝ] ℂ => L v) (hasMFDerivAt_unique (b1.smoothChart.hasMFDerivAt (eq ▸ b2)) (k2.congr_of_eventuallyEq hch))
    refine k3.trans ?_
    change dc φ (B.q p) v * (-(w ^ 2 / c)) = _
    ring
  have r1 : readV φ U (c / w) = dc φ (B.q p) (U (B.q p)) := by rw [readV, ← a4, φ.left_inv a2]
  have r2 : readV φ' U w = dc φ' (B.q p) (U (B.q p)) := by
    rw [eq, readV]
    conv_lhs => rw [← b4, φ'.left_inv b2]
  have hcut : twistCut ‖c‖ w + twistCut ‖c‖ (c / w) = 1 := twistCut_add (h1.trans h2) hc0 hw hz (by rw [norm_div, mul_div_cancel₀ _ hw0.ne'])
  have hcut' : (twistCut ‖c‖ w : ℂ) + twistCut ‖c‖ (c / w) = 1 := by exact_mod_cast hcut
  rw [neckRead, neckRead, e1, e2, r1, r2, hder, hcp, hℓ, ← hcx, twistField, twistField]
  have hT : ∀ T : ℂ, w ^ 2 / c * (ℓ x * (c / w * T)) = ℓ x * w * T := fun T => by field_simp
  linear_combination (-(ℓ x) * w) * hcut' - hT (twistCut ‖c‖ (c / w))

end SFT
