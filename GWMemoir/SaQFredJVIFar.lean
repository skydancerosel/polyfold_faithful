import GWMemoir.SaQFredJVGEnd

/-!
# The correction term on the `x` half beyond the middle of the neck, `{s > R/2 + 1}`, `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (5.61)–(5.63)
(pp. 165–166) and Prop 4.12 (pp. 107, 165–170), for the correction term
`P(G) = ¼ Γ(G)⁻¹ (J^q(G) - J^q(0))(∂_t G + J₀ ∂_s G)` of `GWMemoir.SaQFredJV`.

On the `x` half the memoir's `g(a, u) = c + β_a(s - 2) ⊕_a(r)` (5.63) carries the cut-off
`β_a(s - 2) = β(s - (R + 4)/2)`, which is `1` on `{s ≤ R/2 + 1}` and `0` on `{s ≥ R/2 + 3}`.
`SaQFredJVGEnd.lean` reads the `x` half of `P_a(v)` on `{s < R/2 + 1}`.  Here the rest of the
`x` half is read, for `R ≥ 8` (so `|a|` small, `saQJVI_glLength_witness`):

* `saQJVI_farG`: `G^far = c + β_a(s - 2) (G - c)`, the cut-off of `G` at the far end.
* `saQJVI_glCutG_val0_gt`, **`saQJVI_cutX_read_gt`**: a.e. on `{s > R/2 + 1}` the `x` cut-off
  gluing has the coordinates of `(⊕_a η)^far - η(x)`, and its weak derivatives are the
  classical ones.
* **`saQJVI_P_read_gt`**: a.e. on `{s > R/2 + 1}` the `x` half of `P_a(v)` is the coordinate `k`
  of `P((⊕_a η)^far)`; it vanishes on `{s > R/2 + 3}` (`saQJVI_P_vanish`).
* **`saQJVI_P_read_x`**: with `saQJVG_P_read_lt`, the whole `x` half: a.e. on `ℝ × S¹` it is the
  coordinate `k` of `P(Ĝ_x)`, `Ĝ_x = η(x) + β⁺(s) β_a(s - 2) (⊕_a η - η(x))`.
* **`saQJVI_P_read_x_disk`**: the same for the level maps of the sc-smooth map
  `(a, v) ↦ P^x_a(v)` on the disk, `a ≠ 0`, `R(a) ≥ 8`; the hypotheses are met
  (`saQJVI_P_read_x_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. The cut-off at the far end of the `x` half -/

section Far

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`G^far = c + β_a(s - 2) (G - c)`**, `β_a(s - 2) = β(s - (R + 4)/2)`. -/
def saQJVI_farG (G : ℝ × ℝ → E) (c : E) (R : ℝ) : ℝ × ℝ → E :=
  fun x => c + βa stdCutoff (R + 4) x.1 • (G x - c)

variable {G : ℝ × ℝ → E} {c : E} {R : ℝ}

lemma saQJVI_farG_periodic (hper : ∀ s t, G (s, t + 1) = G (s, t)) (s t : ℝ) :
    saQJVI_farG G c R (s, t + 1) = saQJVI_farG G c R (s, t) := by
  simp only [saQJVI_farG, hper]

lemma saQJVI_crd_farG (l : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    crd l (saQJVI_farG G c R x) - crd l c =
      βa stdCutoff (R + 4) x.1 * (crd l (G x) - crd l c) := by
  simp only [saQJVI_farG, map_add, map_smul, map_sub, smul_eq_mul]
  ring

lemma saQJVI_farG_of_ge {x : ℝ × ℝ} (hx : R / 2 + 3 ≤ x.1) : saQJVI_farG G c R x = c := by
  simp [saQJVI_farG, βa_zero isCutoff_stdCutoff (R := R + 4) (by linarith : (R + 4) / 2 + 1 ≤ x.1)]

lemma saQJVI_farG_of_le {x : ℝ × ℝ} (hx : x.1 ≤ R / 2 + 1) : saQJVI_farG G c R x = G x := by
  simp [saQJVI_farG, βa_one isCutoff_stdCutoff (R := R + 4) (by linarith : x.1 ≤ (R + 4) / 2 - 1)]

/-- `‖G^far‖` is bounded by every common bound of `‖c‖` and `‖G‖`. -/
lemma saQJVI_norm_farG_le {C : ℝ} (hc : ‖c‖ ≤ C) (hG : ∀ x, ‖G x‖ ≤ C) (x : ℝ × ℝ) :
    ‖saQJVI_farG G c R x‖ ≤ C := by
  set b := βa stdCutoff (R + 4) x.1
  have hb0 : 0 ≤ b := (isCutoff_stdCutoff.mem _).1
  have hb1 : b ≤ 1 := (isCutoff_stdCutoff.mem _).2
  have e : saQJVI_farG G c R x = (1 - b) • c + b • G x := by
    simp only [saQJVI_farG, b, smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb0]
  nlinarith [hG x, norm_nonneg c, norm_nonneg (G x)]

/-- `G^far` is smooth on `{s > α}` when `G` is smooth on `{α < s < β}` and `β > R/2 + 3`. -/
lemma saQJVI_farG_contDiffOn {α β : ℝ} (hβ : R / 2 + 3 < β)
    (hG : ContDiffOn ℝ ∞ G {x | x.1 ∈ Ioo α β}) :
    ContDiffOn ℝ ∞ (saQJVI_farG G c R) {x | α < x.1} := by
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => βa stdCutoff (R + 4) x.1 :=
    (isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const)).comp contDiff_fst
  have hf : ContDiffOn ℝ ∞ (saQJVI_farG G c R) {x | x.1 ∈ Ioo α β} :=
    contDiffOn_const.add (hb.contDiffOn.smul (hG.sub contDiffOn_const))
  have ho : IsOpen {x : ℝ × ℝ | x.1 ∈ Ioo α β} := isOpen_Ioo.preimage continuous_fst
  have ho' : IsOpen {x : ℝ × ℝ | R / 2 + 3 < x.1} := isOpen_lt continuous_const continuous_fst
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge x.1 β with h | h
  · exact hf.contDiffAt (ho.mem_nhds ⟨hx, h⟩)
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [ho'.mem_nhds (show R / 2 + 3 < x.1 by linarith)] with y hy
    exact saQJVI_farG_of_ge hy.le

end Far

/-! ## 2. The `x` cut-off gluing on `{s > R/2 + 1}` -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- **The `x` cut-off gluing on `{s > R/2 + 1}`, on level `0`**: for the standard neck charts
with `s₀ = 1`, a section `η` with matching values represented by `v` and `R ≥ 8`, a.e. on
`{s > R/2 + 1}` the cut-off gluing `β_a(s - 2) ⊕_a(r)` has coordinates
`e_l*((⊕_a η)^far) - e_l*(η(x))`. -/
theorem saQJVI_glCutG_val0_gt (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} (hrep : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    {R : ℝ} (hR : 8 ≤ R) (ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R x) - crd l (η nodeU_x) := by
  set u := glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have h3 := Neck.m1 isCutoff_stdCutoff (R + 4) (3 + 0)
  have eG : glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v =
      mulHL _ h3 u := rfl
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => βa stdCutoff R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 l v) x +
        (1 - βa stdCutoff R x.1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 l v) x :=
    val_mulHL_add (Neck.m1 isCutoff_stdCutoff R (3 + 0)) (Neck.m2 isCutoff_stdCutoff R (3 + 0))
      _ _
  rw [eG]
  filter_upwards [val_mulHL _ h3 u, hadd, saQM_glWP (δ := δ) (h0 := h0) (hmono := hmono) hA h1
      hrep l, saQM_glWN (δ := δ) (h0 := h0) (hmono := hmono) hA h1 hrep hm R ϑ l]
    with x e1 e2 e3 e4 hx
  have hb0 : βa stdCutoff R x.1 = 0 := βa_zero isCutoff_stdCutoff hx.le
  rw [e1, e2, e3, e4, saQJVI_crd_farG, saQJVG_crd_gv, hb0]
  rcases lt_or_ge x.1 (R / 2 + 3) with h | h
  · have hs : Real.smoothTransition (R - x.1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [hs]
    ring
  · have hb : βa stdCutoff (R + 4) x.1 = 0 :=
      βa_zero isCutoff_stdCutoff (by linarith : (R + 4) / 2 + 1 ≤ x.1)
    rw [hb]
    ring

variable {m : ℕ}

/-- **The `x` cut-off gluing on `{s > R/2 + 1}`, on level `m`, with its derivatives**: for
level-`m` blocks whose image on level `0` represents `η` and `R ≥ 8`, a.e. on `{s > R/2 + 1}`
the value of the cut-off gluing is `e_l*((⊕_a η)^far) - e_l*(η(x))` and its weak derivatives are
the classical derivatives of `e_l*((⊕_a η)^far)`. -/
theorem saQJVI_cutX_read_gt (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 8 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R) x (1, 0)) := by
  set F := saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R
  have hw : ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (F x) - crd l (η nodeU_x) := by
    have e0 := saQJV_valEqB_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
      (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
    rw [e0]
    exact saQJVI_glCutG_val0_gt hA h1 hrep hm hR ϑ l
  have hF : ContDiffOn ℝ ∞ F {x | 0 < x.1} :=
    saQJVI_farG_contDiffOn (by linarith) (saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY)
  have hper : ∀ s t, F (s, t + 1) = F (s, t) :=
    saQJVI_farG_periodic (saQW_gv_periodic stdCutoff R ϑ η)
  have hn : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo (R / 2 + 1) (R / 2 + 2 + n) →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ F x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ F x (1, 0)) := fun n =>
    saQJVF_read_strip (h0 := h0) (hmono := hmono) m _
      (by have := n.cast_nonneg (α := ℝ); linarith)
      (hF.mono fun x hx => by have := hx.1; change 0 < x.1; linarith) hper l
      (by filter_upwards [hw] with x hx hxI using hx hxI.1)
  filter_upwards [hw, ae_all_iff.2 hn] with x e hd hx
  obtain ⟨n, hn'⟩ := exists_nat_gt (x.1 - R / 2 - 2)
  exact ⟨e hx, hd n ⟨hx, by linarith⟩⟩

end Cut

/-! ## 3. The correction term on the `x` half -/

section P

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The `x` half of the correction term on `{s > R/2 + 1}`**: under the hypotheses of
`saQJVE_P_read_zero` and for `R ≥ 8`, `P_a(v)` built with the `x` cut-off gluing is, a.e. on
`{s > R/2 + 1}`, the coordinate `k` of `P((⊕_a η)^far)`,
`(⊕_a η)^far = η(x) + β_a(s - 2) (⊕_a η - η(x))`. -/
theorem saQJVI_P_read_gt : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 8 ≤ R →
      ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  have hcv := saQJV_neckCL_eq δ h0 hmono m hrep
  filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v),
    ae_all_iff.2 fun l => saQJVI_cutX_read_gt m hA h1 hrep hm hX hY hR ϑ l] with x e1 e2 hx
  change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
    (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v)) x = _
  rw [e1]
  refine saQJV_sum_ent_eq J q k ((saQJVI_norm_farG_le (hη _)
    (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη) x).trans_lt hKv) ?_
    (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
  rw [hcv]
  funext l
  simp only [Pi.add_apply, saQJV_cv_apply]
  change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
    (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
  rw [(e2 l hx).1]; ring

/-- `P` of a function which is constant near `x` vanishes at `x`. -/
lemma saQJVI_corr_const (J0 : E →L[ℝ] E) (Jq : E → E →L[ℝ] E) {G : ℝ × ℝ → E} {c : E}
    {x : ℝ × ℝ} (h : G =ᶠ[𝓝 x] fun _ => c) : saQJV_corr J0 Jq G x = 0 := by
  rw [saQJVG_corr_congr J0 Jq h]
  simp [saQJV_corr]

/-- **The `x` half of the correction term vanishes on `{s > R/2 + 3}`**, where the cut-off
`β_a(s - 2)` of (5.63) is `0`. -/
theorem saQJVI_P_vanish : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 8 ≤ R →
      ∀ᵐ x ∂cyl, R / 2 + 3 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x = 0 := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  have ho : IsOpen {y : ℝ × ℝ | R / 2 + 3 < y.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [saQJVI_P_read_gt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR]
    with x e hx
  rw [e (by linarith)]
  have hz : saQJV_corr (qJMat J q q) (saQJq J q)
      (saQJVI_farG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R) x = 0 := by
    refine saQJVI_corr_const _ _ (c := η nodeU_x) ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    exact saQJVI_farG_of_ge hy.le
  rw [hz, map_zero]

/-- `Ĝ_x = η(x) + β⁺(s) β_a(s - 2) (⊕_a η - η(x))`, the function read by the `x` half. -/
def saQJVI_xG (G : ℝ × ℝ → E) (c : E) (R : ℝ) : ℝ × ℝ → E :=
  fun x => c + (Real.smoothTransition x.1 * βa stdCutoff (R + 4) x.1) • (G x - c)

/-- **The whole `x` half of the correction term**: under the hypotheses of
`saQJVE_P_read_zero` and for `R ≥ 8`, a.e. on `ℝ × S¹` the `x` half of `P_a(v)` is the
coordinate `k` of `P(Ĝ_x)`, `Ĝ_x = η(x) + β⁺(s) β_a(s - 2) (⊕_a η - η(x))`. -/
theorem saQJVI_P_read_x : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 8 ≤ R →
      ∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_xG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  obtain ⟨eX, -⟩ := saQJVG_P_read_lt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ
    (by linarith : 4 ≤ R)
  have eF := saQJVI_P_read_gt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR
  have hlo : IsOpen {y : ℝ × ℝ | y.1 < R / 2 + 1} := isOpen_lt continuous_fst continuous_const
  have hhi : IsOpen {y : ℝ × ℝ | R / 2 + 1 < y.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [eX, eF, ae_fst_ne (R / 2 + 1)] with x ex ef hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ex h]
    congr 1
    refine saQJVG_corr_congr _ _ ?_
    filter_upwards [hlo.mem_nhds h] with y hy
    have hb : βa stdCutoff (R + 4) y.1 = 1 :=
      βa_one isCutoff_stdCutoff (by linarith : y.1 ≤ (R + 4) / 2 - 1)
    simp only [saQJVF_cutG, saQJVI_xG, hb, mul_one]
  · rw [ef h]
    congr 1
    refine saQJVG_corr_congr _ _ ?_
    filter_upwards [hhi.mem_nhds h] with y hy
    have hs : Real.smoothTransition y.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [saQJVI_farG, saQJVI_xG, hs, one_mul]

end P

/-! ## 4. On the disk -/

section Disk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The whole `x` half of `P` on the disk, `a ≠ 0`**: under the hypotheses of
`saQJVE_P_read_zero`, for `0 < |a| < 1/2` with `R(a) ≥ 8`, the level-`m` map of the sc-smooth
map `(a, v) ↦ P^x_a(v)` of `saQJVCZ_prop412_LP_disk` is, a.e. on `ℝ × S¹`, the coordinate `k` of
`P(Ĝ_x)`; in particular it vanishes a.e. on `{s > R(a)/2 + 3}`. -/
theorem saQJVI_P_read_x_disk : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → 8 ≤ glLength a →
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_xG (saQW_gv stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a)) x)) ∧
      (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x = 0) := by
  intro A η v hA h1 hc hrep hm hX hY hv a h ha hR
  obtain ⟨-, -, ⟨-, -, hPXl⟩, -⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hmem : a ∈ omgA := ⟨h, ha⟩
  have hXa : (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) =
      saQJV_cutX δ h0 hmono m A (glLength a) (glTwist a) :=
    funext fun l => saQJVD_cutXF_lvl_of_mem δ h0 hmono m A hmem l
  rw [hPXl]
  change (∀ᵐ x ∂cyl, H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = _) ∧
    (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 → H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = 0)
  rw [hXa]
  exact ⟨saQJVI_P_read_x J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv (glTwist a) hR,
    saQJVI_P_vanish J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv (glTwist a) hR⟩

/-- The gluing parameter `a = 1/4` has `0 < |a| < 1/2` and `R(a) = e⁴ - e ≥ 8`. -/
lemma saQJVI_glLength_witness :
    ((1 / 4 : ℝ) : ℂ) ≠ 0 ∧ ‖((1 / 4 : ℝ) : ℂ)‖ < 1 / 2 ∧ 8 ≤ glLength ((1 / 4 : ℝ) : ℂ) := by
  have hn : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  refine ⟨by norm_num, by rw [hn]; norm_num, ?_⟩
  unfold glLength expProfile
  rw [hn]
  have h4 : Real.exp (1 / 4)⁻¹ = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  norm_num at h3
  linarith

end Disk

/-! ## 5. The hypotheses are met -/

section Witness

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]

/-- **Witness**: for every almost complex structure `J` on a manifold modelled on `ℝ²`, every
point `q`, level `m` and row `k`, there are a section atlas, a nonzero section `η` and level-`m`
blocks `v` (those of `saQJVE_read_witness`) and a gluing parameter `a ≠ 0` with `|a| < 1/2` and
`R(a) ≥ 8` for which the whole `x` half of `P_a(v)` reads as in `saQJVI_P_read_x_disk`. -/
theorem saQJVI_P_read_x_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ)
    (k : Fin (Module.finrank ℝ NcJR2)) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres) (a : ℂ),
      η ≠ 0 ∧ a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ 8 ≤ glLength a ∧
      ∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q nodeWeights saQX_wd saQX_wm k
            (saQJVCZ_cutXF nodeWeights saQX_wd saQX_wm A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_xG (saQW_gv stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a)) x) := by
  obtain ⟨A, v, η, hA, h1, hc, hrep, hm, hX, hY, hη, hv⟩ := saQJVE_read_witness J q m
  obtain ⟨ha0, ha, hR⟩ := saQJVI_glLength_witness
  exact ⟨A, v, η, _, hη, ha0, ha, hR, (saQJVI_P_read_x_disk J q nodeWeights saQX_wd saQX_wm m k
    hA h1 hc hrep hm hX hY hv _ ha0 ha hR).1⟩

end Witness

end GWMemoir
