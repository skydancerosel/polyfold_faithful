import GWMemoir.P1Ori41
import GWMemoir.P1NCKSph
import GWMemoir.S2QIdxFu

/-!
# The evaluations on the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On `O_sm` the evaluation at `z` is `T_z(p, ξ) = M_p(ex ξ(z))`.

* `p1olSmT`, `p1olSmR`, `p1ol_smR_smooth`: the evaluation, and its smooth expression in the chart
  at `q`;
* **`p1ol_sm_ev`**: its derivative at a smooth point;
* **`p1ol_sm_isJ`**: `dT_z(J_T v) = T_z × dT_z v` for `J_T = j ⊕ C_ξ⁻¹ j C_ξ`;
* **`p1ol_sm_sep`**: the derivatives of the `T_z` separate the tangent vectors.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

/-! ## 1. The charts of `S²` and of `Conf₃(S²)`, and the exponential map -/

section Chart

theorem p1ol_incD_j (y : S2) (v : E2) : incD y (jStdMap y v) = crossL y (incD y v) :=
  incD_retrD_of_perp y (inner_crossL_self _ _)

theorem p1ol_incD_inj (y : S2) : Injective (incD y) := fun a b h => by
  rw [← retrD_incD y a, h, retrD_incD]

theorem p1ol_ordM (a : S2) (u : E2) : p1ordM a = s2J jStd a u := by
  obtain ⟨b, -, hb⟩ := S2DegLin.s2J_rot_const a
  exact (hb 0).trans (hb u).symm

/-- **`j` in the chart at `a`**: `Dψ⁻¹(M_a v) = ψ⁻¹(u) × Dψ⁻¹ v`. -/
theorem p1ol_chartInv_J (a : S2) (u v : E2) :
    fderiv ℝ (chartInv a) u (p1ordM a v) = crossL (chartInv a u) (fderiv ℝ (chartInv a) u v) := by
  rw [p1ol_ordM a u, ← incD_tcc a u, ← incD_tcc a u]
  refine Eq.trans (congrArg _ ?_) (p1ol_incD_j ((extChartAt 𝓘(ℝ, E2) a).symm u) _)
  exact s2_tcc_inv a _ (s2_symm_mem_source a u) _

theorem p1ol_chartInv_inj (a : S2) (u : E2) : Injective (fderiv ℝ (chartInv a) u) := by
  intro v w h
  rw [← incD_tcc a u, ← incD_tcc a u] at h
  have h1 := p1ol_incD_inj _ h
  have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) a).symm u) a
    ((extChartAt 𝓘(ℝ, E2) a).symm u)) h1
  exact (s2_tcc_inv' a _ (s2_symm_mem_source a u) v).symm.trans
    (h2.trans (s2_tcc_inv' a _ (s2_symm_mem_source a u) w))

/-- The three components of `(ℝ²)³`. -/
def p1olPr (i : Fin 3) : (E2 × E2 × E2) →L[ℝ] E2 :=
  ![ContinuousLinearMap.fst ℝ E2 (E2 × E2),
    (ContinuousLinearMap.fst ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2)),
    (ContinuousLinearMap.snd ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2))] i

theorem p1olPr_ext {v w : E2 × E2 × E2} (h : ∀ i, p1olPr i v = p1olPr i w) : v = w :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem p1olPr_MT (q : p1Conf3) (i : Fin 3) (v : E2 × E2 × E2) :
    p1olPr i (p1okMT q v) = p1ordM (p1Pt q i) (p1olPr i v) := by
  fin_cases i <;> rfl

/-- The chart of `Conf₃(S²)` at `q`. -/
abbrev p1olCh (q : p1Conf3) : MChart p1Conf3 :=
  manifoldChart p1I3 (Homeomorph.refl p1Conf3) (chartAt _ q)

/-- The range of the chart of `Conf₃(S²)` at `q`. -/
def p1olCo (q : p1Conf3) : Set (E2 × E2 × E2) := (p1olCh q).model.O

/-- The inverse of the chart of `Conf₃(S²)` at `q`. -/
def p1olCs (q : p1Conf3) (u : E2 × E2 × E2) : p1Conf3 := (p1olCh q).symm u

/-- The chart of `Conf₃(S²)` at `q`, as a map into `(ℝ²)³`. -/
def p1olCf (q p : p1Conf3) : E2 × E2 × E2 := p1olCh q p

theorem p1olCh_open (q : p1Conf3) : IsOpen (p1olCo q) :=
  (chartAt _ q).isOpen_extend_target

/-- The points of `φ_q⁻¹(u)` are `ψᵢ⁻¹(uᵢ)`. -/
theorem p1olCh_pt (q : p1Conf3) {u : E2 × E2 × E2} (hu : u ∈ p1olCo q) (i : Fin 3) :
    (p1Pt (p1olCs q u) i : E3) = chartInv (p1Pt q i) (p1olPr i u) := by
  have h1 : u ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) q).target := by
    have h := hu
    change u ∈ ((chartAt (ModelProd E2 (ModelProd E2 E2)) q).extend p1I3).target at h
    rw [OpenPartialHomeomorph.extend_target] at h
    exact h.1
  have h2 := (chartAt (ModelProd E2 (ModelProd E2 E2)) (q : S2 × S2 × S2)).subtypeRestr_symm_eqOn
    ⟨q⟩ h1
  have h3 : ((p1olCs q u : p1Conf3) : S2 × S2 × S2) =
      (chartAt (ModelProd E2 (ModelProd E2 E2)) (q : S2 × S2 × S2)).symm u := h2.symm
  have h4 : p1Pt (p1olCs q u) i = (extChartAt 𝓘(ℝ, E2) (p1Pt q i)).symm (p1olPr i u) := by
    fin_cases i
    · exact congrArg (fun t : S2 × S2 × S2 => t.1) h3
    · exact congrArg (fun t : S2 × S2 × S2 => t.2.1) h3
    · exact congrArg (fun t : S2 × S2 × S2 => t.2.2) h3
  exact congrArg Subtype.val h4

theorem p1olCh_smooth (q : p1Conf3) :
    ContMDiffOn 𝓘(ℝ, E2 × E2 × E2) p1I3 ∞ (p1olCs q) (p1olCo q) :=
  contMDiffOn_extChartAt_symm (I := p1I3) (n := ∞) q

/-- `w ↦ ex_z(w)` in `ℝ³`. -/
def p1olX (z : S2) (w : E2) : E3 := ((ncM_localAddition.ex ⟨z, w⟩ : S2) : E3)

theorem p1ol_fibre_diff (z : S2) (w : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => ncM_ex ⟨z, v⟩) w :=
  ((contMDiff_ncM_ex.comp (S2Q.contMDiff_fibre z)) w).mdifferentiableAt (by simp)

theorem p1olX_deriv (z : S2) (w : E2) : HasFDerivAt (p1olX z)
    ((incD (ncM_localAddition.ex ⟨z, w⟩)).comp (ncM_localAddition.dex z w)) w := by
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) (f := fun v : E2 => ncM_ex ⟨z, v⟩) w
    ((contMDiff_coe_sphere (n := 2) (m := ∞) (ncM_ex ⟨z, w⟩)).mdifferentiableAt (by simp))
    (p1ol_fibre_diff z w)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (p1olX z) w :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞) (ncM_ex ⟨z, w⟩)).mdifferentiableAt (by simp)).comp w
      (p1ol_fibre_diff z w)
  refine h2.differentiableAt.hasFDerivAt.congr_fderiv ?_
  exact mfderiv_eq_fderiv.symm.trans h1

/-- `(u, w) ↦ M_{φ_q⁻¹(u)}(ex_z w)`. -/
def p1olPhi (q : p1Conf3) (z : S2) (u : (E2 × E2 × E2) × E2) : E3 :=
  (p1Mob (p1olCs q u.1) (ncM_ex ⟨z, u.2⟩) : S2)

theorem p1olX_smooth (z : S2) : ContDiff ℝ ∞ (p1olX z) := by
  rw [← contMDiff_iff_contDiff]
  exact ContMDiff.comp (g := (Subtype.val : S2 → E3)) (f := fun w : E2 => ncM_ex ⟨z, w⟩)
    (contMDiff_coe_sphere (n := 2) (m := ∞)) (contMDiff_ncM_ex.comp (S2Q.contMDiff_fibre z))

theorem p1olPhi_smooth (q : p1Conf3) (z : S2) :
    ContDiffOn ℝ ∞ (p1olPhi q z) (p1olCo q ×ˢ (univ : Set E2)) := by
  let F : (E2 × E2 × E2) × E2 → E3 × E3 × E3 × E3 := fun u =>
    (chartInv (p1Pt q 0) (p1olPr 0 u.1), chartInv (p1Pt q 1) (p1olPr 1 u.1),
      chartInv (p1Pt q 2) (p1olPr 2 u.1), p1olX z u.2)
  have hc : ∀ i, ContDiff ℝ ∞ fun u : (E2 × E2 × E2) × E2 =>
      chartInv (p1Pt q i) (p1olPr i u.1) := fun i =>
    (contDiff_chartInv _).comp ((p1olPr i).contDiff.comp contDiff_fst)
  have hF : ContDiff ℝ ∞ F :=
    (hc 0).prodMk ((hc 1).prodMk ((hc 2).prodMk ((p1olX_smooth z).comp contDiff_snd)))
  have e : ∀ u ∈ p1olCo q ×ˢ (univ : Set E2), F u = (p1a (p1olCs q u.1), p1b (p1olCs q u.1),
      p1c (p1olCs q u.1), ((ncM_ex ⟨z, u.2⟩ : S2) : E3)) := fun u hu =>
    Prod.ext (p1olCh_pt q hu.1 0).symm (Prod.ext (p1olCh_pt q hu.1 1).symm
      (Prod.ext (p1olCh_pt q hu.1 2).symm rfl))
  refine ContDiffOn.congr (f := p1MFq ∘ F) (fun u hu => ?_) fun u hu => ?_
  · refine (ContDiffAt.comp u ?_ hF.contDiffAt).contDiffWithinAt
    rw [e u hu]
    exact contDiffAt_p1MFq (p1m_den_pos (p1olCs q u.1) (ncM_ex ⟨z, u.2⟩)).ne'
  · exact (congrArg p1MFq (e u hu)).symm

/-- **`C w' = j C w` for `C = Γ⁻¹ ∘ d ex` gives `d ex w' = j d ex w`.** -/
theorem p1ol_dex_J {η : Section E2 sphere3} (z : S2) {w w' : E2}
    (h : s2Cg jStd η z w' = jStd.J z (s2Cg jStd η z w)) :
    ncM_localAddition.dex z (η z) w' =
      jStdMap (ncM_localAddition.ex ⟨z, η z⟩) (ncM_localAddition.dex z (η z) w) := by
  have hu := p1bvg_isUnit_transport z (η z)
  have k : ∀ v, ncM_localAddition.transport jStd z (η z) (s2Cg jStd η z v) =
      ncM_localAddition.dex z (η z) v := fun v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T (ncM_localAddition.dex z (η z) v))
      (Ring.mul_inverse_cancel _ hu)
  rw [← k, h, ← k w]
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (s2Cg jStd η z w))
    (ncM_localAddition.transport_comp_J jStd z (η z))

theorem p1ol_dex_inj {η : Section E2 sphere3} (z : S2) (h : IsUnit (s2Cg jStd η z)) :
    Injective (ncM_localAddition.dex z (η z)) := by
  intro v w e
  rw [← s2_inv_apply h v, ← s2_inv_apply h w]
  exact congrArg (fun a => Ring.inverse (s2Cg jStd η z)
    (Ring.inverse (ncM_localAddition.transport jStd z (η z)) a)) e

end Chart

/-! ## 2. The derivative of the evaluations in the chart of `O_sm` at `q` -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hrS : r ≤ s2RegRad A)

/-- **`T_z(p, ξ) = M_p(ex_z ξ(z))`** on `O_sm`. -/
def p1olSmT (z : S2) (x : p1SmO hA δ h0 hmono r) : E3 :=
  ((p1SmU hA δ h0 hmono x.1 x.2.down.1 z : S2) : E3)

/-- `(u, ξ) ↦ M_{φ_q⁻¹(u)}(ex_z ξ(z))`. -/
def p1olSmR (q : p1Conf3) (z : S2) (u : (p1SmX hA δ h0 hmono) 0) : E3 :=
  (p1Mob (p1olCs q u.1) (ncM_localAddition.ex ⟨z, p1H0Ev hA δ h0 hmono z u.2.1⟩) : S2)

theorem p1ol_smR_eq (q : p1Conf3) (z : S2) {u : (p1SmX hA δ h0 hmono) 0}
    (hu : u ∈ (p1SmChart hA δ h0 hmono hr q).model.O) :
    p1olSmT hA δ h0 hmono z ((p1SmChart hA δ h0 hmono hr q).symm u) =
      p1olSmR hA δ h0 hmono q z u := by
  have h2 : (((p1SmChart hA δ h0 hmono hr q).symm u).2.down.1 : (p1H0 hA δ h0 hmono) 0) = u.2 := by
    change (ULift.down (@dite _ (u.2 ∈ ball (0 : (p1H0 hA δ h0 hmono) 0) r)
      (Classical.dec _) (fun h => ULift.up.{1} (⟨u.2, h⟩ : ball (0 : (p1H0 hA δ h0 hmono) 0) r))
        fun _ => _)).1 = u.2
    have h : u.2 ∈ ball (0 : (p1H0 hA δ h0 hmono) 0) r := hu.2
    rw [dif_pos h]
  change ((p1SmU hA δ h0 hmono (p1olCs q u.1) _ z : S2) : E3) = _
  rw [h2]
  rfl

/-- The range of the chart of `O_sm` at `q`. -/
def p1olSo (q : p1Conf3) : Set ((p1SmX hA δ h0 hmono) 0) := (p1SmChart hA δ h0 hmono hr q).model.O

/-- The projections of the model of `O_sm`. -/
def p1olF1 : (p1SmX hA δ h0 hmono) 0 →L[ℝ] (E2 × E2 × E2) :=
  ContinuousLinearMap.fst ℝ (E2 × E2 × E2) ((p1H0 hA δ h0 hmono) 0)

/-- `(u, ξ) ↦ ξ(z)`. -/
def p1olF2 (z : S2) : (p1SmX hA δ h0 hmono) 0 →L[ℝ] E2 :=
  (p1H0Ev hA δ h0 hmono z).comp (p1SmP hA δ h0 hmono 0)

theorem p1ol_smR_smooth (q : p1Conf3) (z : S2) :
    ContDiffOn ℝ ∞ (p1olSmR hA δ h0 hmono q z) (p1olSo hA δ h0 hmono hr q) :=
  ContDiffOn.comp (g := p1olPhi q z)
    (f := (p1olF1 hA δ h0 hmono).prod (p1olF2 hA δ h0 hmono z)) (p1olPhi_smooth q z)
    ((p1olF1 hA δ h0 hmono).prod (p1olF2 hA δ h0 hmono z)).contDiff.contDiffOn
    fun _ hu => ⟨hu.1, mem_univ _⟩

variable {x : p1SmO hA δ h0 hmono r} (q : p1Conf3)
  (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
  (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet)

local notation "PT" => p1okPt hA δ h0 hmono hr hrR d q hq hs

/-- **The derivative of `T_z` at `(p, ξ)`**: `(v, ζ) ↦ M v + dM_p(d ex_z(ξ(z)) ζ(z))`, with
`M (j v) = T_z × M v`, and `M v = Dψᵢ⁻¹ vᵢ` for `z = eᵢ`. -/
theorem p1ol_sm_ev (z : S2) : ∃ M : (E2 × E2 × E2) →L[ℝ] E3,
    P1olEv (PT) (p1olSmT hA δ h0 hmono z) (fun v => M (p1olF1 hA δ h0 hmono v.1) +
      fderiv ℝ (p1MF x.1) (p1SmEx (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x)) z)
        (incD (p1SmEx (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x)) z)
          (ncM_localAddition.dex z (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x) z)
            (p1olF2 hA δ h0 hmono z v.1)))) ∧
    (∀ v, M (p1okMT q v) = crossL (p1olSmT hA δ h0 hmono z x) (M v)) ∧
    ∀ i, z = pt i → ∀ v, M v =
      fderiv ℝ (chartInv (p1Pt q i)) (p1olPr i (p1olCf q x.1)) (p1olPr i v) := by
  have hOo : IsOpen (p1olSo hA δ h0 hmono hr q) := p1SmChart_isOpen_O hA δ h0 hmono hr q
  set u₀ : (p1SmX hA δ h0 hmono) 0 := p1SmChart hA δ h0 hmono hr q x with hu₀
  have hu0 : u₀ ∈ p1olSo hA δ h0 hmono hr q :=
    (p1SmChart hA δ h0 hmono hr q).mapsTo_model _ hq
  have hxc : p1olCs q (p1olCf q x.1) = x.1 := (p1olCh q).symm_apply_apply hq.1
  set y : S2 := p1SmEx (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x)) z with hy
  -- the partial derivative in the triple
  have hC : ∀ i, HasFDerivAt (fun u => (p1Pt (p1olCs q u) i : E3))
      ((fderiv ℝ (chartInv (p1Pt q i)) (p1olPr i (p1olCf q x.1))).comp (p1olPr i))
      (p1olCf q x.1) := fun i => by
    have h := (((contDiff_chartInv (p1Pt q i)).differentiable (by simp))
      (p1olPr i (p1olCf q x.1))).hasFDerivAt.comp (p1olCf q x.1) (p1olPr i).hasFDerivAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(p1olCh_open q).mem_nhds hu0.1] with u hu
    exact p1olCh_pt q hu i
  obtain ⟨M, hM, hMJ⟩ := p1ol_conf_holo hC y
  rw [hxc] at hMJ
  -- the total derivative
  have hd := ((p1ol_smR_smooth hA δ h0 hmono hr q z).contDiffAt (hOo.mem_nhds hu0)).differentiableAt
    (by simp)
  set G := fderiv ℝ (p1olSmR hA δ h0 hmono q z) u₀ with hG
  have hG1 : ∀ v : E2 × E2 × E2, G (v, 0) = M v := fun v => by
    have hp : p1olSmR hA δ h0 hmono q z ∘ (fun u => (u, u₀.2)) =
        fun u => (p1Mob (p1olCs q u) y : E3) := rfl
    have h := p1ol_comp_eq (f := fun u : E2 × E2 × E2 => ((u, u₀.2) : (p1SmX hA δ h0 hmono) 0))
      (p1olCf q x.1) hd.hasFDerivAt (hasFDerivAt_prodMk_left _ _) rfl
    exact congrArg (fun T : (E2 × E2 × E2) →L[ℝ] E3 => T v) (h.unique hM)
  have hG2 : ∀ ζ : (p1H0 hA δ h0 hmono) 0, G (0, ζ) = fderiv ℝ (p1MF x.1) y
      (incD y (ncM_localAddition.dex z (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x) z)
        (p1H0Ev hA δ h0 hmono z ζ.1))) := fun ζ => by
    have h := p1ol_comp_eq (f := fun ζ : (p1H0 hA δ h0 hmono) 0 =>
      ((u₀.1, ζ) : (p1SmX hA δ h0 hmono) 0)) u₀.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right _ _) rfl
    let evz : (p1H0 hA δ h0 hmono) 0 →L[ℝ] E2 :=
      (p1olF2 hA δ h0 hmono z).comp (ContinuousLinearMap.inr ℝ _ _)
    have h1 := p1ol_comp_eq (g := p1olX z) (f := evz) u₀.2 (p1olX_deriv z _) evz.hasFDerivAt rfl
    have h2 := p1ol_comp_eq (g := p1MF x.1) u₀.2
      (hasFDerivAt_p1MF x.1 (p1m_den_pos x.1 y).ne').differentiableAt.hasFDerivAt h1 rfl
    refine congrArg (fun T : (p1H0 hA δ h0 hmono) 0 →L[ℝ] E3 => T ζ)
      (h.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)))
    change (p1Mob (p1olCs q (p1olCf q x.1)) _ : E3) = _
    rw [hxc]
    rfl
  have hG3 : ∀ v : (p1SmX hA δ h0 hmono) 0, G v = M (p1olF1 hA δ h0 hmono v) +
      fderiv ℝ (p1MF x.1) y (incD y (ncM_localAddition.dex z
        (p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x) z) (p1olF2 hA δ h0 hmono z v))) := by
    rintro ⟨v, ζ⟩
    have e : ((v, ζ) : (p1SmX hA δ h0 hmono) 0) = ((v, 0) : (p1SmX hA δ h0 hmono) 0) + (0, ζ) := by
      ext1 <;> simp
    rw [e, map_add, hG1, hG2, ← e]
    rfl
  have hz0 : (PT).c.φ.model.E.toBase 1 (PT).z = u₀ := (PT).toBase_z
  have hz : (PT).z ∈ (p1SmX hA δ h0 hmono).lvlSet (p1olSo hA δ h0 hmono hr q) 1 := by
    exact (congrArg (fun a => a ∈ p1olSo hA δ h0 hmono hr q) hz0).mpr hu0
  have hsc : IsScSmooth (F := ScBanach.const E3) (p1olSo hA δ h0 hmono hr q)
      (p1olSmR hA δ h0 hmono q z) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (p1o2_relOpen hA δ h0 hmono hr q).isScDomain
      (p1ol_smR_smooth hA δ h0 hmono hr q z)
  have he : EqOn (p1olSmR hA δ h0 hmono q z)
      (fun u => p1olSmT hA δ h0 hmono z ((PT).c.φ.symm (StrongRetr.r (PT).c.R u)))
      (p1olSo hA δ h0 hmono hr q) := fun u hu => (p1ol_smR_eq hA δ h0 hmono hr q z hu).symm
  refine ⟨M, ⟨p1olSo hA δ h0 hmono hr q, p1o2_relOpen hA δ h0 hmono hr q, subset_rfl, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · exact hz
  · exact hsc.isSc1.congr he
  · intro v
    have h1 := scDeriv_eq_of_hasFDerivAt (p1o2_relOpen hA δ h0 hmono hr q) (hsc.isSc1.congr he)
      (z := (PT).z) hz (D := G) (by
        have h2 : HasFDerivAt (fun u : (p1SmX hA δ h0 hmono) 0 =>
            p1olSmT hA δ h0 hmono z ((PT).c.φ.symm (StrongRetr.r (PT).c.R u))) G u₀ := by
          refine hd.hasFDerivAt.congr_of_eventuallyEq ?_
          filter_upwards [hOo.mem_nhds hu0] with u hu
          exact p1ol_smR_eq hA δ h0 hmono hr q z hu
        exact hz0 ▸ h2)
    exact (hG3 v.1).symm.trans (congrArg (fun T : (p1SmX hA δ h0 hmono) 0 →L[ℝ] E3 => T v.1)
      h1.symm)
  · intro v
    refine hMJ _ _ fun i => ?_
    have h := p1olCh_pt q hu0.1 i
    change fderiv ℝ (chartInv (p1Pt q i)) (p1olPr i (p1olCf q x.1)) (p1olPr i (p1okMT q v)) =
      crossL _ (fderiv ℝ (chartInv (p1Pt q i)) (p1olPr i (p1olCf q x.1)) (p1olPr i v))
    rw [p1olPr_MT, p1ol_chartInv_J]
    exact congrArg (fun a => crossL a (fderiv ℝ (chartInv (p1Pt q i)) (p1olPr i (p1olCf q x.1))
      (p1olPr i v))) (h.symm.trans (congrArg (fun p => (p1Pt p i : E3)) hxc))
  · rintro i rfl v
    have hy' : y = pt i := by
      rw [hy, p1SmEx]
      have h : p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x) (pt i) = 0 :=
        p1sm_sec_pt hA δ h0 hmono x.2.down.1 i
      rw [h, p1sm_ex_zero]
    rw [hy'] at hM
    refine DFunLike.congr_fun (hM.unique ((hC i).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_))) v
    exact congrArg Subtype.val (p1Mob_eval _ i)

/-! ## 3. The complex structure of `O_sm` is the one of the evaluations -/

local notation "HX" => p1okX0_smooth hA δ h0 hmono hr hrR d hs
local notation "HN" => p1okX0_eta hA δ h0 hmono hrS (x := x)
local notation "SX" => p1H0Sec hA δ h0 hmono (p1okX0 hA δ h0 hmono x)

/-- **`C_ξ(z)(ζ'(z)) = j C_ξ(z)(ζ(z))` for `ζ' = C_ξ⁻¹ j C_ξ ζ`.** -/
theorem p1ol_JC_ev (ζ : (s2SecSc hA δ h0 hmono) 0) (z : S2) :
    s2Cg jStd (SX) z (p1H0Ev hA δ h0 hmono z (p1okJC hA δ h0 hmono (HX) (HN) ζ)) =
      jStd.J z (s2Cg jStd (SX) z (p1H0Ev hA δ h0 hmono z ζ)) := by
  have hη := p1okEt_smooth hA δ h0 hmono (HX)
  have hsm := p1okEt_small hA δ h0 hmono (HX) (HN)
  obtain ⟨hc, hr⟩ := p1H0Sec_spec hA δ h0 hmono ζ
  obtain ⟨hc', hr'⟩ := p1H0Sec_spec hA δ h0 hmono (p1okJC hA δ h0 hmono (HX) (HN) ζ)
  have h1 := p1okC_isRep hA δ h0 hmono (HX) (HN) hr'
  rw [p1okJC_apply] at h1
  have h2 := p1okJs_isRep (p1okC_isRep hA δ h0 hmono (HX) (HN) hr)
  have h3 := (p1H0Sec_eq hA δ h0 hmono (s2_isCont_Cg hη hsm hc') h1).symm.trans
    (p1H0Sec_eq hA δ h0 hmono (p1ok_isCont_j (s2_isCont_Cg hη hsm hc)) h2)
  have h4 := congrFun h3 z
  rw [p1okEt_eq] at h4
  exact h4

/-- **`dT_z(J_T v) = T_z × dT_z v`** for `J_T = j ⊕ C_ξ⁻¹ j C_ξ`, at every smooth
`(p, ξ) ∈ O_sm`. -/
theorem p1ol_sm_isJ (z : S2) {L : ↥(PT).T → E3} (hL : P1olEv (PT) (p1olSmT hA δ h0 hmono z) L)
    (v : ↥(PT).T) : L (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs 1 v) =
      crossL (p1olSmT hA δ h0 hmono z x) (L v) := by
  obtain ⟨M, hM, hMJ, -⟩ := p1ol_sm_ev hA δ h0 hmono hr hrR d q hq hs z
  rw [hL.unique hM]
  have hv : (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs 1 v).1 =
      p1okJT hA δ h0 hmono (HX) (HN) q v.1 := by
    rw [p1okTe, one_smul]; rfl
  have h1 : p1olF1 hA δ h0 hmono (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs 1 v).1 =
      p1okMT q (p1olF1 hA δ h0 hmono v.1) := by rw [hv]; rfl
  have h2 : p1olF2 hA δ h0 hmono z (p1okTe hA δ h0 hmono hr hrR d hrS q hq hs 1 v).1 =
      p1H0Ev hA δ h0 hmono z (p1okJC hA δ h0 hmono (HX) (HN) (p1SmP hA δ h0 hmono 0 v.1)) := by
    rw [hv]; rfl
  have h3 := p1ol_dex_J z (p1ol_JC_ev hA δ h0 hmono hr hrR d hrS hs (p1SmP hA δ h0 hmono 0 v.1) z)
  dsimp only
  rw [h1, h2, hMJ, map_add]
  refine congrArg _ ?_
  refine (congrArg _ ((congrArg _ h3).trans (p1ol_incD_j _ _))).trans ?_
  exact (p1m_cross_deriv x.1 _ (inner_incD _ _)).symm

include hr hrS hs in
theorem p1ol_unit_Cg (z : S2) : IsUnit (s2Cg jStd (SX) z) := by
  have hu := isUnit_s2Cg (p1okEt_small hA δ h0 hmono (HX) (HN)) z
  rwa [p1okEt_eq] at hu

include hrS in
/-- **The derivatives of the evaluations separate the points of `T_{(p,ξ)}O_sm`.** -/
theorem p1ol_sm_sep {w w' : ↥(PT).T} (h : ∀ (z : S2) (L : ↥(PT).T → E3),
    P1olEv (PT) (p1olSmT hA δ h0 hmono z) L → L w = L w') : w = w' := by
  have hev : ∀ (i : Fin 3) (v : ↥(PT).T), p1olF2 hA δ h0 hmono (pt i) v.1 = 0 := fun i v =>
    p1sm_sec_pt hA δ h0 hmono (show (p1SmX hA δ h0 hmono) 0 from v.1).2 i
  have h1 : p1olF1 hA δ h0 hmono w.1 = p1olF1 hA δ h0 hmono w'.1 := p1olPr_ext fun i => by
    obtain ⟨M, hM, -, hMi⟩ := p1ol_sm_ev hA δ h0 hmono hr hrR d q hq hs (pt i)
    have k := h _ _ hM
    dsimp only at k
    rw [hev, hev, map_zero, map_zero, map_zero, add_zero, add_zero, hMi i rfl, hMi i rfl] at k
    exact p1ol_chartInv_inj _ _ k
  have h2 : ∀ z, p1H0Ev hA δ h0 hmono z (p1SmP hA δ h0 hmono 0 w.1) =
      p1H0Ev hA δ h0 hmono z (p1SmP hA δ h0 hmono 0 w'.1) := fun z => by
    obtain ⟨M, hM, -, -⟩ := p1ol_sm_ev hA δ h0 hmono hr hrR d q hq hs z
    have k := h _ _ hM
    dsimp only at k
    rw [h1] at k
    have k2 := p1ol_incD_inj _ (p1ol_MF_inj x.1 _ (inner_incD _ _) (inner_incD _ _)
      (add_left_cancel k))
    exact p1ol_dex_inj z (p1ol_unit_Cg hA δ h0 hmono hr hrR d hrS hs z) k2
  have h3 : p1SmP hA δ h0 hmono 0 w.1 = p1SmP hA δ h0 hmono 0 w'.1 := by
    have k : p1H0Sec hA δ h0 hmono (p1SmP hA δ h0 hmono 0 w.1) =
        p1H0Sec hA δ h0 hmono (p1SmP hA δ h0 hmono 0 w'.1) := funext h2
    have k1 := (p1H0Sec_spec hA δ h0 hmono (p1SmP hA δ h0 hmono 0 w.1)).2
    rw [k] at k1
    exact Subtype.ext (p1k_isRep_unique k1 (p1H0Sec_spec hA δ h0 hmono _).2)
  exact Subtype.ext (Prod.ext h1 (Subtype.ext h3))

end Sm

end GWMemoir
