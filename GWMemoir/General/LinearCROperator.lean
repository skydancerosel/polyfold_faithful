import GWMemoir.General.FormSpaceDense
import GWMemoir.General.SectionSpaceDense
import GWMemoir.General.SectionOperators

/-!
# Operators of Cauchy–Riemann type on an arbitrary nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Chapter 4 (pp. 93–117): the
linearized Cauchy–Riemann operator along a smooth map `u : S → Q` on a nodal surface, for an
arbitrary smooth complex structure `𝒥` on `u^*TQ`.

* `CROperator 𝒥`: the operators `D` from sections to `(0,1)`-forms which, in every holomorphic
  coordinate `x + iy` and every chart of `Q`, are `η ↦ ½ (∂_x η + 𝒥 ∂_y η) + B η`, with `B` smooth
  (also at the nodal points).
* **`CROperator.formFun_eq`**: in the polar coordinates `(s, t)` of a patch
  `D η = ½ (∂_s η + 𝒥 ∂_t η) + N η`, with `N` smooth in `e^{-2π(s+it)}` and `N = 0` at the nodal
  point, so `N = O(e^{-2πs})`.
* **`CROperator.formClass`**: `D` maps the class `(k + 1, δ)` to the class `(k, δ)`, `0 ≤ δ < 2π`.
* **`CROperator.op`**: the sc-operator
  `H^{3+n,δ_n}_c(S, u^*TQ) → H^{2+n,δ_n}(S, Λ^{0,1} ⊗ u^*TQ)`; `CROperator.op_spec`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-! ## 1. Readings of sections and forms on a patch -/

namespace Patch

variable {a : Patch E u} {k : ℕ} {δ : ℝ}

lemma dS_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : X.S → V) (c : V) (y : X.S) : a.dS (fun z => f z - c) y = a.dS f y := by
  rw [dS, dS, fderiv_sub_const]

lemma dT_sub_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : X.S → V) (c : V) (y : X.S) : a.dT (fun z => f z - c) y = a.dT f y := by
  rw [dT, dT, fderiv_sub_const]

lemma dbar_sub_const (M : X.S → E →L[ℝ] E) (f : X.S → E) (c : E) (y : X.S) :
    a.dbar M (fun z => f z - c) y = a.dbar M f y := by
  rw [dbar, dbar, dS_sub_const, dT_sub_const]

lemma ptAt_dbar (hk : 2 ≤ k) (hδ : 0 ≤ δ) {M : X.S → E →L[ℝ] E}
    (hM : ∀ y ∈ a.κ.source, SmoothNear M y) {f : X.S → E}
    (h : ∀ y ∈ a.κ.source, a.PtAt (k + 1) δ f y) {y : X.S} (hy : y ∈ a.κ.source) :
    a.PtAt k δ (a.dbar M f) y := by
  have h1 := (ptAt_dS hk hδ h hy).add ((ptAt_dT hk hδ h hy).mul hy (hM y hy))
  exact h1.mul hy (M := fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)
    (Eventually.of_forall fun _ => contMDiffAt_const)

/-- The reading of a section minus its value at the nodal point. -/
theorem exists_ptAt_sub (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η : Section E X}
    (h : SecClass k δ u η) : ∃ c : E, (∀ y ∈ a.κ.source, y ∈ nodalPts X → c = secRead u a.ψ η y) ∧
      ∀ y ∈ a.κ.source, a.PtAt k δ (fun z => secRead u a.ψ η z - c) y := by
  have key : ∀ c, (∀ y ∈ a.κ.source, y ∈ nodalPts X → c = secRead u a.ψ η y) →
      ∀ y ∈ a.κ.source, a.PtAt k δ (fun z => secRead u a.ψ η z - c) y := fun c hc y hy => by
    refine ⟨fun hyn => ?_, fun hyn => ?_⟩
    · have h1 := (ptAt_secRead (a := a) hk hu h hy).1 hyn
      exact (SobInvAt.add h1 (sobInvAt_const _ (secRead u a.ψ η y - c) _)).congr
        (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
    · rw [hc y hy hyn]; exact (ptAt_secRead (a := a) hk hu h hy).2 hyn
  by_cases hn : ∃ x ∈ a.κ.source, x ∈ nodalPts X
  · obtain ⟨x, hx, hxn⟩ := hn
    have h1 : ∀ y ∈ a.κ.source, y ∈ nodalPts X → secRead u a.ψ η x = secRead u a.ψ η y :=
      fun y hy hyn => by rw [nodal_unique hx hxn hy hyn]
    exact ⟨_, h1, key _ h1⟩
  · push Not at hn
    have h1 : ∀ y ∈ a.κ.source, y ∈ nodalPts X → (0 : E) = secRead u a.ψ η y :=
      fun y hy hyn => absurd hyn (hn y hy)
    exact ⟨0, h1, key 0 h1⟩

lemma formRead_of_formFun {ξ : Form E X} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X)
    (h : JJ.IsAnti ξ y) : formRead u a.κ a.ψ ξ y =
      cmat (-2 * π * a.κ y)⁻¹ (JJ.mat a.ψ y) (a.formFun ξ y) := by
  rw [formFun_eq hy h, cmat_mul (JJ.mat_sq a.mem (a.image y hy)),
    inv_mul_cancel₀ (factor_ne hy hyn), cmat_one]; rfl

/-- The class of a form from its reading on a patch. -/
theorem formReg_of_ptAt (hu : Continuous u) {ξ : Form E X}
    (hξ : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) {y : X.S} (hy : y ∈ a.κ.source)
    (hyn : y ∉ nodalPts X) (h : a.PtAt k δ (a.formFun ξ) y) : FormReg u k ξ y := by
  refine ⟨a.κ, a.hol, hy, a.ψ, a.mem, a.image y hy, sobInvHloc_congr (sobInvHloc_mul
    (smoothNear_cmat (smoothNear_κ_inv hy hyn) (smoothNear_mat (JJ := JJ) hu hy)) (h.1 hyn)) ?_⟩
  filter_upwards [a.κ.open_source.mem_nhds hy, eventually_off hyn] with z hz hzn
  exact (formRead_of_formFun hz hzn (hξ z hzn)).symm

theorem formEnd_of_ptAt {ξ : Form E X} {x : X.S} (hx : x ∈ a.κ.source)
    (hxn : x ∈ nodalPts X) (h : a.PtAt k δ (a.formFun ξ) x) : FormEnd u k δ ξ x := by
  obtain ⟨s₁, hs₁⟩ := eventually_pt (a := a) hx hxn (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  exact ⟨a.κ, a.hol, hx, (a.node x hx).2 hxn, a.ψ, a.mem, a.image x hx,
    (h.2 hxn).congr (s₁ := s₁) fun p hp => formFun_pt ξ (hs₁ p hp).1⟩

/-- An anti-linear form is determined by its reading. -/
theorem form_ext {ξ ξ' : Form E X} {y : X.S} (hy : y ∈ a.κ.source) (hyn : y ∉ nodalPts X)
    (h : JJ.IsAnti ξ y) (h' : JJ.IsAnti ξ' y) (he : a.formFun ξ y = a.formFun ξ' y) :
    ξ y = ξ' y := by
  rw [← recon_eq a.hol hy (factor_ne hy hyn) h, ← recon_eq a.hol hy (factor_ne hy hyn) h',
    rd_injective a.mem (a.image y hy) he]

end Patch

/-! ## 2. The operators -/

variable (JJ) in
/-- **An operator of Cauchy–Riemann type** along `u`: in every holomorphic coordinate `κ = x + iy`
and every chart `ψ` of `Q` it is `η ↦ ½ (∂_x η + 𝒥 ∂_y η) + B η` with `B` smooth on the whole
domain of `κ`, nodal points included. -/
structure CROperator where
  /-- The operator. -/
  toFun : Section E X → Form E X
  anti : ∀ η, ∀ y ∉ nodalPts X, JJ.IsAnti (toFun η) y
  node : ∀ η, ∀ y ∈ nodalPts X, toFun η y = 0
  formula : ∀ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ →
    ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, (∀ y ∈ κ.source, u y ∈ ψ.source) →
      ∃ B : X.S → E →L[ℝ] E, (∀ y ∈ κ.source, SmoothNear B y) ∧
        ∀ η, ∀ y ∈ κ.source, y ∉ nodalPts X →
          DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) →
          formRead u κ ψ (toFun η) y =
            (1 / 2 : ℝ) • (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) 1 +
              JJ.mat ψ y (fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y) Complex.I)) +
            B y (secRead u ψ η y)

lemma cmat_dbar {K : E →L[ℝ] E} (hK : ∀ v, K (K v) = -v) (L : ℂ →L[ℝ] E) (c : ℂ) :
    cmat c K (L 1 + K (L Complex.I)) = L c + K (L (Complex.I * c)) := by
  have h1 : L c = c.re • L 1 + c.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : L (Complex.I * c) = (-c.im) • L 1 + c.re • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, h2, cmat_apply]
  simp only [map_add, map_smul, hK]
  module

namespace CROperator

variable (D : CROperator JJ) {k : ℕ} {δ : ℝ}

/-- **The operator in the polar coordinates of a patch**: `½ (∂_s + 𝒥 ∂_t) + N`, `N = 0` at the
nodal point. -/
theorem formFun_eq (hu : Continuous u) (a : Patch E u) : ∃ N : X.S → E →L[ℝ] E,
    (∀ y ∈ a.κ.source, SmoothNear N y) ∧ (∀ y ∈ a.κ.source, y ∈ nodalPts X → N y = 0) ∧
      ∀ η, ∀ y ∈ a.κ.source, y ∉ nodalPts X → a.DiffAt (secRead u a.ψ η) y →
        a.formFun (D.toFun η) y =
          a.dbar (JJ.mat a.ψ) (secRead u a.ψ η) y + N y (secRead u a.ψ η y) := by
  obtain ⟨B, hB, hD⟩ := D.formula a.κ a.hol a.ψ a.mem a.image
  refine ⟨fun y => (cmat (-2 * π * a.κ y) (JJ.mat a.ψ y)).comp (B y), fun y hy =>
    (smoothNear_cmat (Patch.smoothNear_κ hy) (Patch.smoothNear_mat (JJ := JJ) hu hy)).clm_comp
      (hB y hy), fun y hy hyn => ?_, fun η y hy hyn hd => ?_⟩
  · beta_reduce; rw [(a.node y hy).2 hyn, mul_zero]; ext v; simp [cmat_apply]
  · rw [Patch.formFun_eq hy (D.anti η y hyn), hD η y hy hyn hd, map_add, map_smul,
      cmat_dbar (JJ.mat_sq a.mem (a.image y hy))]
    rfl

/-- **`D` maps the class `(k + 1, δ)` to the class `(k, δ)`.** -/
theorem ptAt_formFun (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : 2 ≤ k) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass (k + 1) δ u η) (a : Patch E u) {y : X.S}
    (hy : y ∈ a.κ.source) : a.PtAt k δ (a.formFun (D.toFun η)) y := by
  have hu' : MapClass (E := E) (k + 1) δ u := MapClass.of_contMDiff hu (by omega) hδ hδ'
  obtain ⟨N, hN, hN0, hD⟩ := D.formFun_eq hu.continuous a
  obtain ⟨c, -, hc⟩ := Patch.exists_ptAt_sub (a := a) (by omega) hu' h
  have h1 := Patch.ptAt_dbar hk hδ
    (fun y hy => Patch.smoothNear_mat (JJ := JJ) hu.continuous hy) hc hy
  have h2 := ((hc y hy).mono (Nat.le_succ k) hδ le_rfl).mul hy (hN y hy)
  have h3 : a.PtAt k δ (fun z => N z c) y := Patch.PtAt.of_smooth hy
    ((hN y hy).mono fun _ hz => hz.clm_apply contMDiffAt_const)
    (fun hyn => by simp only [hN0 y hy hyn, zero_apply]) hδ hδ'
  refine ((h1.add h2).add h3).congr hy ?_
  filter_upwards [a.κ.open_source.mem_nhds hy] with z hz hzn
  have hd : a.DiffAt (secRead u a.ψ η) z := by
    have := (Patch.diffAt_of_ptAt (by omega) hc hz hzn).add
      (SmoothNear.diffAt (f := fun _ => c) hz (Eventually.of_forall fun _ => contMDiffAt_const))
    simpa only [sub_add_cancel] using this
  rw [hD η z hz hzn hd, Patch.dbar_sub_const, map_sub, add_assoc, sub_add_cancel]

theorem formClass (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : 2 ≤ k) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass (k + 1) δ u η) :
    FormClass u k δ (D.toFun η) := by
  refine ⟨fun y hyn => ?_, fun y hyn => ?_⟩ <;>
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  · exact Patch.formReg_of_ptAt hu.continuous (D.anti η) hy hyn (D.ptAt_formFun hu hk hδ hδ' h a hy)
  · exact Patch.formEnd_of_ptAt hy hyn (D.ptAt_formFun hu hk hδ hδ' h a hy)

theorem isForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * π) {η : Section E X} (h : SecClass 3 δ u η) : IsForm JJ (D.toFun η) :=
  ⟨D.anti η, fun y hy => ((D.formClass hu le_rfl hδ hδ' h).1 y hy).cont, D.node η⟩

lemma diffAt_secRead (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ) (hδ' : δ < 2 * π)
    {η : Section E X} (h : SecClass 3 δ u η) {a : Patch E u} {y : X.S} (hy : y ∈ a.κ.source)
    (hyn : y ∉ nodalPts X) : a.DiffAt (secRead u a.ψ η) y := by
  obtain ⟨c, -, hc⟩ := Patch.exists_ptAt_sub (a := a) le_rfl
    (MapClass.of_contMDiff hu le_rfl hδ hδ') h
  have := (Patch.diffAt_of_ptAt le_rfl hc hy hyn).add
    (SmoothNear.diffAt (f := fun _ => c) hy (Eventually.of_forall fun _ => contMDiffAt_const))
  simpa only [sub_add_cancel] using this

lemma secRead_add (ψ : OpenPartialHomeomorph Q E) (η η' : Section E X) :
    secRead u ψ (η + η') = fun z => secRead u ψ η z + secRead u ψ η' z :=
  funext fun z => map_add (rd ψ (u z)) (η z) (η' z)

lemma secRead_smul (ψ : OpenPartialHomeomorph Q E) (c : ℝ) (η : Section E X) :
    secRead u ψ (c • η) = fun z => c • secRead u ψ η z :=
  funext fun z => map_smul (rd ψ (u z)) c (η z)

theorem map_add (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ) (hδ' : δ < 2 * π)
    {η η' : Section E X} (h : SecClass 3 δ u η) (h' : SecClass 3 δ u η') :
    D.toFun (η + η') = D.toFun η + D.toFun η' := funext fun y => by
  by_cases hyn : y ∈ nodalPts X
  · simp [D.node _ y hyn]
  obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  obtain ⟨N, -, -, hD⟩ := D.formFun_eq hu.continuous a
  have hd := diffAt_secRead hu hδ hδ' h hy hyn
  have hd' := diffAt_secRead hu hδ hδ' h' hy hyn
  refine Patch.form_ext hy hyn (D.anti _ y hyn) ((D.anti _ y hyn).add (D.anti _ y hyn)) ?_
  have e : a.formFun (D.toFun η + D.toFun η') y =
      a.formFun (D.toFun η) y + a.formFun (D.toFun η') y := by
    simp only [Patch.formFun, Pi.add_apply, add_apply, _root_.map_add]
  rw [e, hD η y hy hyn hd, hD η' y hy hyn hd', hD _ y hy hyn (by
    rw [secRead_add]; exact hd.add hd'), secRead_add, Patch.dbar, Patch.dS_add hd hd',
    Patch.dT_add hd hd', Patch.dbar, Patch.dbar]
  simp only [_root_.map_add]
  module

theorem map_smul (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ) (hδ' : δ < 2 * π)
    {η : Section E X} (h : SecClass 3 δ u η) (c : ℝ) :
    D.toFun (c • η) = c • D.toFun η := funext fun y => by
  by_cases hyn : y ∈ nodalPts X
  · simp [D.node _ y hyn]
  obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu.continuous y univ_mem
  obtain ⟨N, -, -, hD⟩ := D.formFun_eq hu.continuous a
  have hd := diffAt_secRead hu hδ hδ' h hy hyn
  have h1 : a.DiffAt (fun z => c • secRead u a.ψ η z) y := DifferentiableAt.const_smul hd c
  have h2 : a.dS (fun z => c • secRead u a.ψ η z) y = c • a.dS (secRead u a.ψ η) y := by
    rw [Patch.dS, fderiv_fun_const_smul hd]; rfl
  have h3 : a.dT (fun z => c • secRead u a.ψ η z) y = c • a.dT (secRead u a.ψ η) y := by
    rw [Patch.dT, fderiv_fun_const_smul hd]; rfl
  refine Patch.form_ext hy hyn (D.anti _ y hyn) ((D.anti _ y hyn).smul c) ?_
  have e : a.formFun (c • D.toFun η) y = c • a.formFun (D.toFun η) y := by
    simp only [Patch.formFun, Pi.smul_apply, smul_apply, _root_.map_smul]
  rw [e, hD η y hy hyn hd, hD _ y hy hyn (by rw [secRead_smul]; exact h1), secRead_smul,
    Patch.dbar, h2, h3, Patch.dbar]
  simp only [_root_.map_smul]
  module

end CROperator

end GWMemoir.General
