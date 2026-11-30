import GWMemoir.SaQFredJVIFar

/-!
# The correction term beyond the middle of the neck: the `y` half, and `4 ≤ R < 8`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (5.61)–(5.63)
(pp. 165–166) and Prop 4.12 (pp. 107, 165–170), for the correction term
`P(G) = ¼ Γ(G)⁻¹ (J^q(G) - J^q(0))(∂_t G + J₀ ∂_s G)` of `GWMemoir.SaQFredJV`.

`SaQFredJVIFar.lean` reads the `x` half of `P_a(v)` on `{s > R/2 + 1}` for `R ≥ 8`.  Here:

* both halves are read on `{s > R/2 + 1}` for every `R ≥ 4`, that is for every `0 < |a| < 1/2`.
  Beyond the middle the block of the other end carries its own cut-off `β⁺(R - s)`, which is
  `1` wherever the far cut-off is nonzero as soon as `R ≥ 8`; for `4 ≤ R < 8` it enters the
  reading.  The function read is
  `Ĝ^b = c + β⁺(s) β⁺(R - s) b(s) (G - c)`, with `b(s) = β_a(s - 2) = β(s - (R + 4)/2)` on the
  `x` half (`G = ⊕_a η`) and `b(s) = 1 - β(R/2 + 2 - s)` on the `y` half in the `y` coordinates
  (`G = G̃`, `G̃(s', t') = ⊕_a η(R - s', ϑ - t')`) (`saQJVI_P_read_hat_gt`);
* on all of `ℝ × S¹`, both halves are the coordinate `k` of `P(Ĝ^b)` for every `R ≥ 4`
  (**`saQJVI_P_read_hat`**), and they vanish on `{s > R/2 + 3}` (`saQJVI_P_vanish_hat`);
* for `R ≥ 8` the factor `β⁺(R - s)` drops out: `Ĝ^b` is `Ĝ_x` of `saQJVI_P_read_x` on the `x`
  half (`saQJVI_hatG_eq_xG`), and on the `y` half the reading is the mirror of `saQJVI_P_read_x`,
  `P(Ĝ_y)`, `Ĝ_y = η(x) + β⁺(s) (1 - β(R/2 + 2 - s)) (G̃ - η(x))` (**`saQJVI_P_read_y`**);
* the same for the level maps of the sc-smooth maps on the disk (`saQJVI_P_read_hat_disk`,
  `saQJVI_P_read_y_disk`), with witnesses at `a = 1/4` (`R ≥ 8`) and at `a = 4/9`, where
  `4 < R(a) < 8` (`saQJVI_glLength_witness_mid`, `saQJVI_P_read_hat_witness`,
  `saQJVI_P_read_y_witness`).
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
local notation "st" => Real.smoothTransition

/-! ## 1. The function read beyond the middle -/

section Hat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The far cut-off of the `x` half, `β_a(s - 2) = β(s - (R + 4)/2)`. -/
def saQJVI_bX (R s : ℝ) : ℝ := βa stdCutoff (R + 4) s

/-- The far cut-off of the `y` half in the `y` coordinates, `1 - β(R/2 + 2 - s)`. -/
def saQJVI_bY (R s : ℝ) : ℝ := 1 - βa stdCutoff (R - 4) (R - s)

/-- **`Ĝ^b = c + β⁺(s) β⁺(R - s) b(s) (G - c)`**. -/
def saQJVI_hatG (G : ℝ × ℝ → E) (c : E) (R : ℝ) (b : ℝ → ℝ) : ℝ × ℝ → E :=
  fun x => c + (st x.1 * st (R - x.1) * b x.1) • (G x - c)

/-- `Ĝ_y = c + β⁺(s) (1 - β(R/2 + 2 - s)) (G - c)`, the mirror of `saQJVI_xG`. -/
def saQJVI_yG (G : ℝ × ℝ → E) (c : E) (R : ℝ) : ℝ × ℝ → E :=
  fun x => c + (st x.1 * saQJVI_bY R x.1) • (G x - c)

lemma saQJVI_bX_mem (R s : ℝ) : 0 ≤ saQJVI_bX R s ∧ saQJVI_bX R s ≤ 1 :=
  isCutoff_stdCutoff.mem _

lemma saQJVI_bY_mem (R s : ℝ) : 0 ≤ saQJVI_bY R s ∧ saQJVI_bY R s ≤ 1 := by
  have h := isCutoff_stdCutoff.mem (R - s - (R - 4) / 2)
  exact ⟨by unfold saQJVI_bY βa; linarith [h.2], by unfold saQJVI_bY βa; linarith [h.1]⟩

lemma saQJVI_bX_contDiff (R : ℝ) : ContDiff ℝ ∞ (saQJVI_bX R) :=
  isCutoff_stdCutoff.smooth.comp (contDiff_id.sub contDiff_const)

lemma saQJVI_bY_contDiff (R : ℝ) : ContDiff ℝ ∞ (saQJVI_bY R) :=
  contDiff_const.sub (isCutoff_stdCutoff.smooth.comp
    ((contDiff_const.sub contDiff_id).sub contDiff_const))

lemma saQJVI_bX_one {R s : ℝ} (h : s ≤ R / 2 + 1) : saQJVI_bX R s = 1 :=
  βa_one isCutoff_stdCutoff (by linarith)

lemma saQJVI_bY_one {R s : ℝ} (h : s ≤ R / 2 + 1) : saQJVI_bY R s = 1 := by
  rw [saQJVI_bY, βa_zero isCutoff_stdCutoff (by linarith), sub_zero]

lemma saQJVI_bX_zero {R s : ℝ} (h : R / 2 + 3 ≤ s) : saQJVI_bX R s = 0 :=
  βa_zero isCutoff_stdCutoff (by linarith)

lemma saQJVI_bY_zero {R s : ℝ} (h : R / 2 + 3 ≤ s) : saQJVI_bY R s = 0 := by
  rw [saQJVI_bY, βa_one isCutoff_stdCutoff (by linarith), sub_self]

variable {G : ℝ × ℝ → E} {c : E} {R : ℝ} {b : ℝ → ℝ}

lemma saQJVI_hatG_periodic (hper : ∀ s t, G (s, t + 1) = G (s, t)) (s t : ℝ) :
    saQJVI_hatG G c R b (s, t + 1) = saQJVI_hatG G c R b (s, t) := by
  simp only [saQJVI_hatG, hper]

lemma saQJVI_crd_hatG (l : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    crd l (saQJVI_hatG G c R b x) - crd l c =
      st x.1 * st (R - x.1) * b x.1 * (crd l (G x) - crd l c) := by
  simp only [saQJVI_hatG, map_add, map_smul, map_sub, smul_eq_mul]
  ring

lemma saQJVI_hatG_of_ge {x : ℝ × ℝ} (hx : R ≤ x.1) : saQJVI_hatG G c R b x = c := by
  simp [saQJVI_hatG, Real.smoothTransition.zero_of_nonpos (by linarith : R - x.1 ≤ 0)]

lemma saQJVI_hatG_of_bzero {x : ℝ × ℝ} (hx : b x.1 = 0) : saQJVI_hatG G c R b x = c := by
  simp [saQJVI_hatG, hx]

/-- Where `b = 1` and `R - s ≥ 1`, `Ĝ^b` is the cut-off `Ĝ` of `SaQFredJVFRead.lean`. -/
lemma saQJVI_hatG_eq_cutG {x : ℝ × ℝ} (hb : b x.1 = 1) (hx : x.1 ≤ R - 1) :
    saQJVI_hatG G c R b x = saQJVF_cutG G c x := by
  simp [saQJVI_hatG, saQJVF_cutG, hb, Real.smoothTransition.one_of_one_le
    (by linarith : 1 ≤ R - x.1)]

/-- `‖Ĝ^b‖` is bounded by every common bound of `‖c‖` and `‖G‖` when `0 ≤ b ≤ 1`. -/
lemma saQJVI_norm_hatG_le {C : ℝ} (hb : ∀ s, 0 ≤ b s ∧ b s ≤ 1) (hc : ‖c‖ ≤ C)
    (hG : ∀ x, ‖G x‖ ≤ C) (x : ℝ × ℝ) : ‖saQJVI_hatG G c R b x‖ ≤ C := by
  set e := st x.1 * st (R - x.1) * b x.1
  have h1 := Real.smoothTransition.nonneg x.1
  have h2 := Real.smoothTransition.le_one x.1
  have h3 := Real.smoothTransition.nonneg (R - x.1)
  have h4 := Real.smoothTransition.le_one (R - x.1)
  have he0 : 0 ≤ e := mul_nonneg (mul_nonneg h1 h3) (hb _).1
  have he1 : e ≤ 1 := by
    have : st x.1 * st (R - x.1) ≤ 1 := by nlinarith
    have : st x.1 * st (R - x.1) * b x.1 ≤ 1 * 1 :=
      mul_le_mul this (hb _).2 (hb _).1 zero_le_one
    simpa [e] using this
  have ee : saQJVI_hatG G c R b x = (1 - e) • c + e • G x := by
    simp only [saQJVI_hatG, e, smul_sub, sub_smul, one_smul]
    abel
  rw [ee]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg he0]
  nlinarith [hG x, norm_nonneg c, norm_nonneg (G x)]

/-- `Ĝ^b` is smooth on `(0, R) × S¹` when `G` is, and constant on `{s ≥ R}`. -/
lemma saQJVI_hatG_contDiffOn (hb : ContDiff ℝ ∞ b)
    (hG : ContDiffOn ℝ ∞ G {x | x.1 ∈ Ioo 0 R}) :
    ContDiffOn ℝ ∞ (saQJVI_hatG G c R b) {x | x.1 ∈ Ioo 0 R} := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => st x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => st (R - x.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => b x.1 := hb.comp contDiff_fst
  exact contDiffOn_const.add (((h1.mul h2).mul h3).contDiffOn.smul (hG.sub contDiffOn_const))

lemma saQJVI_hatG_contDiffOn_gt : ContDiffOn ℝ ∞ (saQJVI_hatG G c R b) {x | R < x.1} :=
  contDiffOn_const.congr fun _ hx => saQJVI_hatG_of_ge (le_of_lt hx)

end Hat

/-! ## 2. Weak derivatives on `{s > R/2 + 1}` -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- If `w ∈ H^{3+m,δ_m}` is `e_l*(Ĝ^b) - e_l*(c)` a.e. on `{s > R/2 + 1}`, `G` smooth on
`(0, R) × S¹` and `1`-periodic in `t`, `b` smooth and `R > 2`, then a.e. on `{s > R/2 + 1}` the
weak derivatives of `w` are the classical derivatives of `e_l*(Ĝ^b)`. -/
theorem saQJVI_read_gt (m : ℕ) (w : H (3 + m) (δ_nonneg δ h0 hmono m)) {G : ℝ × ℝ → E}
    {c : E} {R : ℝ} {b : ℝ → ℝ} (hR : 2 < R) (hb : ContDiff ℝ ∞ b)
    (hG : ContDiffOn ℝ ∞ G {x | x.1 ∈ Ioo 0 R}) (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (l : Fin (Module.finrank ℝ E))
    (hw : ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVI_hatG G c R b x) - crd l c) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVI_hatG G c R b x) - crd l c ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVI_hatG G c R b) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVI_hatG G c R b) x (1, 0)) := by
  have hper' := saQJVI_hatG_periodic (c := c) (R := R) (b := b) hper
  have hlo := saQJVF_read_strip (h0 := h0) (hmono := hmono) m w (by linarith : R / 2 + 1 < R)
    ((saQJVI_hatG_contDiffOn (c := c) hb hG).mono fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩) hper' l
    (by filter_upwards [hw] with x hx hxI using hx hxI.1)
  have hn : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo R (R + n + 1) →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVI_hatG G c R b) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVI_hatG G c R b) x (1, 0)) := fun n =>
    saQJVF_read_strip (h0 := h0) (hmono := hmono) m w
      (by have := n.cast_nonneg (α := ℝ); linarith)
      (saQJVI_hatG_contDiffOn_gt.mono fun x hx => hx.1) hper' l
      (by filter_upwards [hw] with x hx hxI using hx (by linarith [hxI.1]))
  filter_upwards [hw, hlo, ae_all_iff.2 hn, ae_fst_ne R] with x e hl hn' hne hx
  refine ⟨e hx, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact hl ⟨hx, h⟩
  · obtain ⟨n, hn''⟩ := exists_nat_gt (x.1 - R)
    exact hn' n ⟨h, by linarith⟩

end Read

/-! ## 3. The two cut-off gluings on `{s > R/2 + 1}` -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- **The `x` cut-off gluing on `{s > R/2 + 1}`, on level `0`, for `R ≥ 4`**: a.e. there it has
the coordinates of `Ĝ^b - η(x)`, `G = ⊕_a η`, `b = β_a(s - 2)`. -/
theorem saQJVI_glCutG_val0_hat (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} (hrep : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R) x) -
          crd l (η nodeU_x) := by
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
  have hs : st x.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [e1, e2, e3, e4, saQJVI_crd_hatG, saQJVG_crd_gv, hb0, hs, saQJVI_bX]
  ring

/-- **The `y` cut-off gluing on `{s > R/2 + 1}` in the `y` coordinates, on level `0`, for
`R ≥ 4`**: a.e. there it has the coordinates of `Ĝ^b - η(x)`, `G = G̃`, `b = 1 - β(R/2 + 2 - s)`.
-/
theorem saQJVI_glCutY_val0_hat (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} (hrep : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R) x) -
          crd l (η nodeU_x) := by
  set u := glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v
  have hq := (measurePreserving_rfT R ϑ).quasiMeasurePreserving
  have h3 := Neck.m2 isCutoff_stdCutoff (R - 4) (3 + 0)
  have eG : glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v =
      reflH R ϑ (mulHL _ h3 u) := rfl
  have hadd : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => βa stdCutoff R x.1 * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWP δ h0 hmono (glNodeX A) 0 l v) x +
        (1 - βa stdCutoff R x.1) * valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glWN δ h0 hmono R ϑ (glNodeY A) 0 l v) x :=
    val_mulHL_add (Neck.m1 isCutoff_stdCutoff R (3 + 0)) (Neck.m2 isCutoff_stdCutoff R (3 + 0))
      _ _
  rw [eG]
  filter_upwards [val_reflH R ϑ (mulHL _ h3 u), hq.ae (val_mulHL _ h3 u), hq.ae hadd,
    hq.ae (saQM_glWP (δ := δ) (h0 := h0) (hmono := hmono) hA h1 hrep l),
    hq.ae (saQM_glWN (δ := δ) (h0 := h0) (hmono := hmono) hA h1 hrep hm R ϑ l)]
    with x e1 e2 e3 e4 e5 hx
  obtain ⟨n, hn⟩ := rot_int x.2 ϑ
  have hy1 : (rfT R ϑ x).1 = R - x.1 := rfl
  have hy2 : (rfT R ϑ x).2 = ϑ - x.2 + n := hn
  have hgv : saQJV_gvY stdCutoff R ϑ η x = saQW_gv stdCutoff R ϑ η (rfT R ϑ x) := by
    have e : rfT R ϑ x = (R - x.1, (ϑ - x.2) + ((n : ℤ) : ℝ)) := Prod.ext hy1 hy2
    have e' : ((R, ϑ) - x : ℝ × ℝ) = (R - x.1, ϑ - x.2) := rfl
    rw [e, saQJV_gv_int]
    simp only [saQJV_gvY, e']
  have hb1 : βa stdCutoff R (rfT R ϑ x).1 = 1 :=
    βa_one isCutoff_stdCutoff (by rw [hy1]; linarith)
  have hs : st x.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [e1, e2, e3, e4, e5, saQJVI_crd_hatG, hgv, saQJVG_crd_gv, hb1, hs, saQJVI_bY]
  rw [hy1]
  ring

variable {m : ℕ}

/-- **The `x` cut-off gluing on `{s > R/2 + 1}`, on level `m`, with its derivatives, `R ≥ 4`**:
a.e. there its value is `e_l*(Ĝ^b) - e_l*(η(x))` and its weak derivatives are the classical
derivatives of `e_l*(Ĝ^b)`, `G = ⊕_a η`, `b = β_a(s - 2)`. -/
theorem saQJVI_cutX_read_hat (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R) x) -
          crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R))
          x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R))
          x (1, 0)) := by
  refine saQJVI_read_gt m _ (by linarith) (saQJVI_bX_contDiff R)
    (saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY) (saQW_gv_periodic stdCutoff R ϑ η) l ?_
  have e0 := saQJV_valEqB_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  rw [e0]
  exact saQJVI_glCutG_val0_hat hA h1 hrep hm hR ϑ l

/-- **The `y` cut-off gluing on `{s > R/2 + 1}` in the `y` coordinates, on level `m`, with its
derivatives, `R ≥ 4`**: as `saQJVI_cutX_read_hat`, with `G̃` and `b = 1 - β(R/2 + 2 - s)`. -/
theorem saQJVI_cutY_read_hat (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R) x) -
          crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R))
          x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R))
          x (1, 0)) := by
  refine saQJVI_read_gt m _ (by linarith) (saQJVI_bY_contDiff R)
    (saQJV_gvY_contDiffOn isCutoff_stdCutoff R ϑ hX hY) (saQJV_gvY_periodic stdCutoff R ϑ η) l
    ?_
  have e0 := saQJV_valEqB_glCutY (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  rw [e0]
  exact saQJVI_glCutY_val0_hat hA h1 hrep hm hR ϑ l

end Cut

/-! ## 4. The correction term, both halves, `R ≥ 4` -/

section P

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **Both halves of the correction term on `{s > R/2 + 1}`, `R ≥ 4`**: under the hypotheses
of `saQJVE_P_read_zero`, a.e. on `{s > R/2 + 1}` the `x` half of `P_a(v)` is the coordinate `k`
of `P(Ĝ^b)` with `G = ⊕_a η`, `b = β_a(s - 2)`, and the `y` half the coordinate `k` of `P(Ĝ^b)`
with `G = G̃`, `b = 1 - β(R/2 + 2 - s)`; `Ĝ^b = η(x) + β⁺(s) β⁺(R - s) b(s) (G - η(x))`. -/
theorem saQJVI_P_read_hat_gt : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R)) x)) ∧
      (∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R)) x)) := by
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
  refine ⟨?_, ?_⟩
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJVI_cutX_read_hat m hA h1 hrep hm hX hY hR ϑ l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJVI_norm_hatG_le (saQJVI_bX_mem R) (hη _)
      (saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη) x).trans_lt hKv) ?_
      (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJVI_cutY_read_hat m hA h1 hrep hm hX hY hR ϑ l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJVI_norm_hatG_le (saQJVI_bY_mem R) (hη _)
      (fun y => saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _) x).trans_lt hKv) ?_
      (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring

/-- Gluing the readings on `{s < R/2 + 1}` and `{s > R/2 + 1}`: if `f = P(Ĝ)` a.e. below and
`f = P(Ĝ^b)` a.e. above, and `b = 1` on `{s ≤ R/2 + 1}`, then `f = P(Ĝ^b)` a.e., `R ≥ 4`. -/
lemma saQJVI_glue_read {f : ℝ × ℝ → ℝ} {G : ℝ × ℝ → E} {c : E} {R : ℝ} {b : ℝ → ℝ}
    (hR : 4 ≤ R) (hb : ∀ s, s ≤ R / 2 + 1 → b s = 1)
    (hlo : ∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
      f x = crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVF_cutG G c) x))
    (hhi : ∀ᵐ x ∂cyl, R / 2 + 1 < x.1 →
      f x = crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVI_hatG G c R b) x)) :
    ∀ᵐ x ∂cyl, f x = crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVI_hatG G c R b) x) := by
  have ho : IsOpen {y : ℝ × ℝ | y.1 < R / 2 + 1} := isOpen_lt continuous_fst continuous_const
  filter_upwards [hlo, hhi, ae_fst_ne (R / 2 + 1)] with x el eh hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [el h]
    congr 1
    refine saQJVG_corr_congr _ _ ?_
    filter_upwards [ho.mem_nhds h] with y hy
    exact (saQJVI_hatG_eq_cutG (hb _ hy.le) (by linarith)).symm
  · exact eh h

/-- **Both halves of the correction term on `ℝ × S¹`, every `R ≥ 4`**: under the hypotheses of
`saQJVE_P_read_zero`, a.e. on `ℝ × S¹` the `x` half of `P_a(v)` is the coordinate `k` of
`P(Ĝ^b)`, `G = ⊕_a η`, `b = β_a(s - 2)`, and the `y` half the coordinate `k` of `P(Ĝ^b)`,
`G = G̃`, `b = 1 - β(R/2 + 2 - s)`; `Ĝ^b = η(x) + β⁺(s) β⁺(R - s) b(s) (G - η(x))`. -/
theorem saQJVI_P_read_hat : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bX R)) x)) ∧
      (∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R (saQJVI_bY R)) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  obtain ⟨lX, lY⟩ := saQJVG_P_read_lt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR
  obtain ⟨gX, gY⟩ := saQJVI_P_read_hat_gt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR
  exact ⟨saQJVI_glue_read J q k hR (fun _ h => saQJVI_bX_one h) lX gX,
    saQJVI_glue_read J q k hR (fun _ h => saQJVI_bY_one h) lY gY⟩

/-- **Both halves vanish on `{s > R/2 + 3}`, every `R ≥ 4`**. -/
theorem saQJVI_P_vanish_hat : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, R / 2 + 3 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x = 0) ∧
      (∀ᵐ x ∂cyl, R / 2 + 3 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x = 0) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  obtain ⟨gX, gY⟩ := saQJVI_P_read_hat_gt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR
  have ho : IsOpen {y : ℝ × ℝ | R / 2 + 3 < y.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨?_, ?_⟩
  · filter_upwards [gX] with x e hx
    rw [e (by linarith), saQJVI_corr_const _ _ (c := η nodeU_x) ?_, map_zero]
    filter_upwards [ho.mem_nhds hx] with y hy
    exact saQJVI_hatG_of_bzero (saQJVI_bX_zero hy.le)
  · filter_upwards [gY] with x e hx
    rw [e (by linarith), saQJVI_corr_const _ _ (c := η nodeU_x) ?_, map_zero]
    filter_upwards [ho.mem_nhds hx] with y hy
    exact saQJVI_hatG_of_bzero (saQJVI_bY_zero hy.le)

end P

/-! ## 5. `R ≥ 8`: the factor `β⁺(R - s)` drops out -/

section Eight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `R ≥ 8`, on the `x` half `Ĝ^b` is `Ĝ_x` of `saQJVI_P_read_x`. -/
lemma saQJVI_hatG_eq_xG {G : ℝ × ℝ → E} {c : E} {R : ℝ} (hR : 8 ≤ R) :
    saQJVI_hatG G c R (saQJVI_bX R) = saQJVI_xG G c R := by
  funext x
  rcases lt_or_ge x.1 (R / 2 + 3) with h | h
  · have hs : st (R - x.1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [saQJVI_hatG, saQJVI_xG, saQJVI_bX, hs, mul_one]
  · have hb : βa stdCutoff (R + 4) x.1 = 0 := saQJVI_bX_zero h
    simp only [saQJVI_hatG, saQJVI_xG, saQJVI_bX, hb, mul_zero, zero_smul]

/-- For `R ≥ 8`, on the `y` half `Ĝ^b` is `Ĝ_y`. -/
lemma saQJVI_hatG_eq_yG {G : ℝ × ℝ → E} {c : E} {R : ℝ} (hR : 8 ≤ R) :
    saQJVI_hatG G c R (saQJVI_bY R) = saQJVI_yG G c R := by
  funext x
  rcases lt_or_ge x.1 (R / 2 + 3) with h | h
  · have hs : st (R - x.1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [saQJVI_hatG, saQJVI_yG, hs, mul_one]
  · have hb : saQJVI_bY R x.1 = 0 := saQJVI_bY_zero h
    simp only [saQJVI_hatG, saQJVI_yG, hb, mul_zero, zero_smul]

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The whole `y` half of the correction term, `R ≥ 8`**, the mirror of `saQJVI_P_read_x`:
under the hypotheses of `saQJVE_P_read_zero`, a.e. on `ℝ × S¹` the `y` half of `P_a(v)` is the
coordinate `k` of `P(Ĝ_y)`, `Ĝ_y = η(x) + β⁺(s) (1 - β(R/2 + 2 - s)) (G̃ - η(x))`. -/
theorem saQJVI_P_read_y : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 8 ≤ R →
      ∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_yG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) R) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  rw [← saQJVI_hatG_eq_yG hR]
  exact (saQJVI_P_read_hat J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ
    (by linarith)).2

end Eight

/-! ## 6. On the disk -/

section Disk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **Both halves of `P` on the disk, every `0 < |a| < 1/2`**: under the hypotheses of
`saQJVE_P_read_zero`, the level-`m` maps of the sc-smooth maps `(a, v) ↦ P_a(v)` of
`saQJVCZ_prop412_LP_disk` are, a.e. on `ℝ × S¹`, the coordinate `k` of `P(Ĝ^b)` for the `x` and
`y` halves, `R = R(a)`, `ϑ = ϑ(a)`; they vanish a.e. on `{s > R(a)/2 + 3}`. -/
theorem saQJVI_P_read_hat_disk : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQW_gv stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a) (saQJVI_bX (glLength a))) x)) ∧
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a) (saQJVI_bY (glLength a))) x)) ∧
      (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x = 0) ∧
      (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x = 0) := by
  intro A η v hA h1 hc hrep hm hX hY hv a h ha
  obtain ⟨-, -, ⟨-, -, hPXl⟩, ⟨-, -, hPYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hmem : a ∈ omgA := ⟨h, ha⟩
  have hR : 4 ≤ glLength a := (four_lt_glLength h ha).le
  have hXa : (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) =
      saQJV_cutX δ h0 hmono m A (glLength a) (glTwist a) :=
    funext fun l => saQJVD_cutXF_lvl_of_mem δ h0 hmono m A hmem l
  have hYa : (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) =
      saQJV_cutY δ h0 hmono m A (glLength a) (glTwist a) :=
    funext fun l => saQJVD_cutYF_lvl_of_mem δ h0 hmono m A hmem l
  rw [hPXl, hPYl]
  change (∀ᵐ x ∂cyl, H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = _) ∧
    (∀ᵐ x ∂cyl, H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v) x = _) ∧
    (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 → H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = 0) ∧
    (∀ᵐ x ∂cyl, glLength a / 2 + 3 < x.1 → H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v) x = 0)
  rw [hXa, hYa]
  obtain ⟨rX, rY⟩ := saQJVI_P_read_hat J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
    (glTwist a) hR
  obtain ⟨vX, vY⟩ := saQJVI_P_vanish_hat J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
    (glTwist a) hR
  exact ⟨rX, rY, vX, vY⟩

/-- **The whole `y` half of `P` on the disk, `R(a) ≥ 8`**, the mirror of
`saQJVI_P_read_x_disk`. -/
theorem saQJVI_P_read_y_disk : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → 8 ≤ glLength a →
      ∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_yG (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a)) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv a h ha hR
  rw [← saQJVI_hatG_eq_yG hR]
  exact (saQJVI_P_read_hat_disk J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv a h ha).2.1

/-- The gluing parameter `a = 4/9` has `0 < |a| < 1/2` and `4 < R(a) = e^{9/4} - e < 8`, so the
range `4 ≤ R < 8` is met. -/
lemma saQJVI_glLength_witness_mid :
    ((4 / 9 : ℝ) : ℂ) ≠ 0 ∧ ‖((4 / 9 : ℝ) : ℂ)‖ < 1 / 2 ∧ 4 < glLength ((4 / 9 : ℝ) : ℂ) ∧
      glLength ((4 / 9 : ℝ) : ℂ) < 8 := by
  have hn : ‖((4 / 9 : ℝ) : ℂ)‖ = 4 / 9 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
  have h0 : ((4 / 9 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hh : ‖((4 / 9 : ℝ) : ℂ)‖ < 1 / 2 := by rw [hn]; norm_num
  refine ⟨h0, hh, four_lt_glLength h0 hh, ?_⟩
  unfold glLength expProfile
  rw [hn]
  have e94 : Real.exp (4 / 9)⁻¹ = Real.exp 1 ^ 2 * Real.exp (1 / 4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have e4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hq : Real.exp (1 / 4) < 1.3 := by
    by_contra hc
    rw [not_lt] at hc
    have : (1.3 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
    rw [e4] at this
    norm_num at this
    linarith
  have hpos := Real.exp_pos (1 / 4)
  have hsq : Real.exp 1 ^ 2 < 7.39 := by nlinarith
  rw [e94]
  nlinarith

end Disk

/-! ## 7. The hypotheses are met -/

section Witness

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]

/-- **Witness for `4 ≤ R < 8`**: for every almost complex structure `J` on a manifold modelled
on `ℝ²`, every point `q`, level `m` and row `k`, there are a section atlas, a nonzero section
`η`, level-`m` blocks `v` (those of `saQJVE_read_witness`) and `a = 4/9`, with `|a| < 1/2` and
`4 < R(a) < 8`, for which both halves of `P_a(v)` read as in `saQJVI_P_read_hat_disk`. -/
theorem saQJVI_P_read_hat_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ)
    (k : Fin (Module.finrank ℝ NcJR2)) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres) (a : ℂ),
      η ≠ 0 ∧ a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ 4 < glLength a ∧ glLength a < 8 ∧
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q nodeWeights saQX_wd saQX_wm k
            (saQJVCZ_cutXF nodeWeights saQX_wd saQX_wm A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQW_gv stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a) (saQJVI_bX (glLength a))) x)) ∧
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q nodeWeights saQX_wd saQX_wm k
            (saQJVCZ_cutYF nodeWeights saQX_wd saQX_wm A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_hatG (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a) (saQJVI_bY (glLength a))) x)) := by
  obtain ⟨A, v, η, hA, h1, hc, hrep, hm, hX, hY, hη, hv⟩ := saQJVE_read_witness J q m
  obtain ⟨ha0, ha, hR4, hR8⟩ := saQJVI_glLength_witness_mid
  obtain ⟨rX, rY, -, -⟩ := saQJVI_P_read_hat_disk J q nodeWeights saQX_wd saQX_wm m k
    hA h1 hc hrep hm hX hY hv _ ha0 ha
  exact ⟨A, v, η, _, hη, ha0, ha, hR4, hR8, rX, rY⟩

/-- **Witness for the `y` half, `R ≥ 8`**: the data of `saQJVE_read_witness` with `a = 1/4`
meet the hypotheses of `saQJVI_P_read_y_disk`. -/
theorem saQJVI_P_read_y_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ)
    (k : Fin (Module.finrank ℝ NcJR2)) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres) (a : ℂ),
      η ≠ 0 ∧ a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ 8 ≤ glLength a ∧
      ∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q nodeWeights saQX_wd saQX_wm k
            (saQJVCZ_cutYF nodeWeights saQX_wd saQX_wm A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A nodeWeights saQX_wd saQX_wm)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVI_yG (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)
              (glLength a)) x) := by
  obtain ⟨A, v, η, hA, h1, hc, hrep, hm, hX, hY, hη, hv⟩ := saQJVE_read_witness J q m
  obtain ⟨ha0, ha, hR⟩ := saQJVI_glLength_witness
  exact ⟨A, v, η, _, hη, ha0, ha, hR, saQJVI_P_read_y_disk J q nodeWeights saQX_wd saQX_wm m k
    hA h1 hc hrep hm hX hY hv _ ha0 ha hR⟩

end Witness

end GWMemoir
