import GWMemoir.SaQFredJVFPair

/-!
# The correction term for `a ≠ 0` on the end strip `(0, 1] × S¹` and on `{s < R/2 + 1}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106), (5.61)–(5.63) (pp. 165–166) and Prop 4.12 (pp. 107, 165–170), for the correction
term `P(G) = ¼ Γ(G)⁻¹ (J^q(G) - J^q(0))(∂_t G + J₀ ∂_s G)` of `GWMemoir.SaQFredJV`.

For `0 < |a| < 1/2` the reading of `P_a(v)` in `SaQFredJVERead.lean` (`saQJVE_P_read_gvY`) is on
`(1, R/2 + 1) × S¹`.  On the end strip the neck blocks carry the factor `β⁺(s)`.  Here the
reading is extended to the whole half `{s < R/2 + 1}`, the end strip and the negative end
included, with the cut-off `Ĝ = c + β⁺(s) (G - c)` of `SaQFredJVFRead.lean`:

* the `x` cut-off gluing `β_a(s - 2) ⊕_a(r)` has, a.e. on `{s < R/2 + 1}`, the coordinates of
  `(⊕_a η)^ - η(x)`, `(⊕_a η)^` the cut-off of `⊕_a η` at `η(x)` (`saQJVG_glCutG_val0`); the `y`
  cut-off gluing, in the `y` coordinates, those of `G̃^ - η(x)` (`saQJVG_glCutY_val0`);
* their weak derivatives are the classical ones a.e. there (`saQJVG_cutX_read_lt`,
  `saQJVG_cutY_read_lt`);
* so the two halves of `P_a(v)` are the coordinate `k` of `P((⊕_a η)^)` and `P(G̃^)` a.e. on
  `{s < R/2 + 1}` (**`saQJVG_P_read_lt`**).

Near the end of the neck `⊕_a η = G⁺` and `G̃ = G⁻`, so on `{s < R/2 - 1}` the two halves are
`P(Ĝ⁺)` and `P(Ĝ⁻)`, the same as at `a = 0` (**`saQJVG_P_read_end`**).  For the sc-smooth maps
on the disk this gives one reading on `{s ≤ 1}` for **all** `|a| < 1/2`, `a = 0` included
(**`saQJVG_P_read_end_disk`**, and for the pair map `saQJVG_pairP_read_end`).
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

/-! ## 1. Weak derivatives on `{s < b}` -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- If `w ∈ H^{3+m,δ_m}` is `e_l*(Ĝ) - e_l*(c)` a.e. on `{s < b}`, `Ĝ = saQJVF_cutG G c`, with `G`
smooth on `(0, b) × S¹` and `1`-periodic in `t`, then a.e. on `{s < b}` the weak derivatives of
`w` are the classical derivatives of `e_l*(Ĝ)`. -/
theorem saQJVG_read_lt (m : ℕ) (w : H (3 + m) (δ_nonneg δ h0 hmono m)) {G : ℝ × ℝ → E}
    {c : E} {b : ℝ} (hb : 0 < b) (hG : ContDiffOn ℝ ∞ G {x | x.1 ∈ Ioo 0 b})
    (hper : ∀ s t, G (s, t + 1) = G (s, t)) (l : Fin (Module.finrank ℝ E))
    (hw : ∀ᵐ x ∂cyl, x.1 < b →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVF_cutG G c x) - crd l c) :
    ∀ᵐ x ∂cyl, x.1 < b →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVF_cutG G c x) - crd l c ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (1, 0)) := by
  have hGc : ContDiffOn ℝ ∞ (saQJVF_cutG G c) {x | x.1 ∈ Ioo 0 b} :=
    contDiffOn_const.add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.smul
        (hG.sub contDiffOn_const))
  have hpos := saQJVF_read_strip (h0 := h0) (hmono := hmono) m w hb hGc
    (saQJVF_cutG_periodic hper) l (by filter_upwards [hw] with x hx hxI using hx hxI.2)
  have hneg : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo (-((n : ℝ) + 1)) 0 →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (1, 0)) := fun n =>
    saQJVF_read_strip (h0 := h0) (hmono := hmono) m w
      (by have := n.cast_nonneg (α := ℝ); linarith)
      (saQJVF_cutG_contDiffOn_neg.mono fun x hx => hx.2) (saQJVF_cutG_periodic hper) l (by
        filter_upwards [hw] with x hx hxI using hx (by linarith [hxI.2]))
  filter_upwards [hw, hpos, ae_all_iff.2 hneg, ae_fst_ne 0] with x e hp hn hx0 hxb
  refine ⟨e hxb, ?_⟩
  rcases lt_or_gt_of_ne hx0 with h | h
  · obtain ⟨n, hn'⟩ := exists_nat_gt (-x.1)
    exact hn n ⟨by linarith, h⟩
  · exact hp ⟨h, hxb⟩

end Read

/-! ## 2. The cut-off gluings on `{s < R/2 + 1}` -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- The coordinate `l` of `⊕_a η` at `y`. -/
lemma saQJVG_crd_gv (R ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) (y : ℝ × ℝ) :
    crd l (saQW_gv stdCutoff R ϑ η y) =
      βa stdCutoff R y.1 * crd l (η (PX (y.1 + 1, y.2))) +
        (1 - βa stdCutoff R y.1) * crd l (η (PY (-(y.1 - R) + 1, -(y.2 - ϑ)))) := by
  simp only [saQW_gv, map_add, map_smul, smul_eq_mul]

/-- The pointwise identity behind the readings: `β (β⁺(s) (a - c)) + (1 - β) (β⁺(s') (b - c))` is
`β⁺(s) (β a + (1 - β) b - c)` when either `β = 1`, or `β⁺(s) = β⁺(s') = 1`. -/
lemma saQJVG_comb {β e e' a b c : ℝ} (h : β = 1 ∨ (e = 1 ∧ e' = 1)) :
    β * (e * (a - c)) + (1 - β) * (e' * (b - c)) = e * (β * a + (1 - β) * b - c) := by
  rcases h with h | ⟨h, h'⟩ <;> subst h <;> (try subst h') <;> ring

/-- The same with the factor of the second term: it is `β⁺(s') (β a + (1 - β) b - c)` when
either `β = 0`, or `β⁺(s) = β⁺(s') = 1`. -/
lemma saQJVG_comb' {β e e' a b c : ℝ} (h : β = 0 ∨ (e = 1 ∧ e' = 1)) :
    β * (e * (a - c)) + (1 - β) * (e' * (b - c)) = e' * (β * a + (1 - β) * b - c) := by
  rcases h with h | ⟨h, h'⟩ <;> subst h <;> (try subst h') <;> ring

/-- **The `x` cut-off gluing on `{s < R/2 + 1}`, on level `0`**: for the standard neck charts
with `s₀ = 1`, a section `η` with matching values represented by `v` and `R ≥ 4`, a.e. on
`{s < R/2 + 1}` the cut-off gluing `β_a(s - 2) ⊕_a(r)` has coordinates
`e_l*((⊕_a η)^) - e_l*(η(x))`, `(⊕_a η)^ = saQJVF_cutG (⊕_a η) η(x)`. -/
theorem saQJVG_glCutG_val0 (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} (hrep : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJVF_cutG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) x) - crd l (η nodeU_x) := by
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
  have hb4 : βa stdCutoff (R + 4) x.1 = 1 := βa_one isCutoff_stdCutoff (by linarith)
  rw [e1, e2, e3, e4, hb4, one_mul, saQJVF_crd_cutG, saQJVG_crd_gv]
  refine saQJVG_comb ?_
  rcases le_or_gt x.1 1 with h | h
  · exact Or.inl (βa_one isCutoff_stdCutoff (by linarith))
  · exact Or.inr ⟨Real.smoothTransition.one_of_one_le h.le,
      Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- **The `y` cut-off gluing on `{s < R/2 + 1}` in the `y` coordinates, on level `0`**: as
`saQJVG_glCutG_val0`, with `G̃(s', t') = ⊕_a η(R - s', ϑ - t')` in place of `⊕_a η`. -/
theorem saQJVG_glCutY_val0 (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    {v : (blocks A δ h0 hmono) 0} (hrep : IsRep η v) (hm : IsMatchingSection twoSpheres η)
    {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 l v) x =
        crd l (saQJVF_cutG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) x) - crd l (η nodeU_x) := by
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
  have hb : 1 - βa stdCutoff (R - 4) (rfT R ϑ x).1 = 1 := by
    rw [βa_zero isCutoff_stdCutoff (R := R - 4) (by rw [hy1]; linarith), sub_zero]
  have hgv : saQJV_gvY stdCutoff R ϑ η x = saQW_gv stdCutoff R ϑ η (rfT R ϑ x) := by
    have e : rfT R ϑ x = (R - x.1, (ϑ - x.2) + ((n : ℤ) : ℝ)) := Prod.ext hy1 hy2
    have e' : ((R, ϑ) - x : ℝ × ℝ) = (R - x.1, ϑ - x.2) := rfl
    rw [e, saQJV_gv_int]
    simp only [saQJV_gvY, e']
  rw [e1, e2, e3, e4, e5, hb, one_mul, saQJVF_crd_cutG, hgv, saQJVG_crd_gv]
  have hR1 : R - (rfT R ϑ x).1 = x.1 := by rw [hy1]; ring
  rw [hR1]
  refine saQJVG_comb' ?_
  rcases le_or_gt x.1 1 with h | h
  · exact Or.inl (βa_zero isCutoff_stdCutoff (by rw [hy1]; linarith))
  · exact Or.inr ⟨Real.smoothTransition.one_of_one_le (by rw [hy1]; linarith),
      Real.smoothTransition.one_of_one_le h.le⟩

/-- **The `x` cut-off gluing on `{s < R/2 + 1}`, on level `m`, with its derivatives**: for
level-`m` blocks whose image on level `0` represents `η`, a.e. on `{s < R/2 + 1}` the value of
the cut-off gluing is `e_l*((⊕_a η)^) - e_l*(η(x))` and its weak derivatives are the classical
derivatives of `e_l*((⊕_a η)^)`. -/
theorem saQJVG_cutX_read_lt (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJVF_cutG (saQW_gv stdCutoff R ϑ η) (η nodeU_x) x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQW_gv stdCutoff R ϑ η) (η nodeU_x)) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQW_gv stdCutoff R ϑ η) (η nodeU_x)) x (1, 0)) := by
  refine saQJVG_read_lt m _ (by linarith)
    ((saQW_gv_contDiffOn isCutoff_stdCutoff R ϑ hX hY).mono fun x hx =>
      ⟨hx.1, by linarith [hx.2]⟩) (saQW_gv_periodic stdCutoff R ϑ η) l ?_
  have e0 := saQJV_valEqB_glCutG (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  rw [e0]
  exact saQJVG_glCutG_val0 hA h1 hrep hm hR ϑ l

/-- **The `y` cut-off gluing on `{s < R/2 + 1}` in the `y` coordinates, on level `m`, with its
derivatives**: as `saQJVG_cutX_read_lt`, with `G̃` in place of `⊕_a η`. -/
theorem saQJVG_cutY_read_lt (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η) (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1})
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) {R : ℝ} (hR : 4 ≤ R) (ϑ : ℝ)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m)
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x =
        crd l (saQJVF_cutG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x) x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x)) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0
          (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x)) x (1, 0)) := by
  refine saQJVG_read_lt m _ (by linarith)
    ((saQJV_gvY_contDiffOn isCutoff_stdCutoff R ϑ hX hY).mono fun x hx =>
      ⟨hx.1, by linarith [hx.2]⟩) (saQJV_gvY_periodic stdCutoff R ϑ η) l ?_
  have e0 := saQJV_valEqB_glCutY (hβ := isCutoff_stdCutoff) (R := R) (ϑ := ϑ)
    (jx := glNodeX A) (jy := glNodeY A) (n := m) l v
  rw [e0]
  exact saQJVG_glCutY_val0 hA h1 hrep hm hR ϑ l

end Cut

/-! ## 3. The correction term on `{s < R/2 + 1}` and near the end of the neck -/

section P

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- `P(G)` at `x` depends only on the germ of `G` at `x`. -/
lemma saQJVG_corr_congr (J0 : E →L[ℝ] E) (Jq : E → E →L[ℝ] E) {G₁ G₂ : ℝ × ℝ → E}
    {x : ℝ × ℝ} (h : G₁ =ᶠ[𝓝 x] G₂) : saQJV_corr J0 Jq G₁ x = saQJV_corr J0 Jq G₂ x := by
  simp only [saQJV_corr, h.eq_of_nhds, h.fderiv_eq]

/-- **The correction term for `R ≥ 4` on `{s < R/2 + 1}`, both halves**: under the hypotheses
of `saQJVE_P_read_zero`, `P_a(v)` built with the `x` cut-off gluing is, a.e. on
`{s < R/2 + 1}`, the coordinate `k` of `P((⊕_a η)^)`, and `P_a(v)` built with the `y` cut-off
gluing is the coordinate `k` of `P(G̃^)`, `G̃(s', t') = ⊕_a η(R - s', ϑ - t')`; here `F^` is
`η(x) + β⁺(s) (F - η(x))`.  On `(1, R/2 + 1) × S¹` this is `saQJVE_P_read_gvY`. -/
theorem saQJVG_P_read_lt : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQW_gv stdCutoff R ϑ η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl, x.1 < R / 2 + 1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJV_gvY stdCutoff R ϑ η) (η nodeU_x)) x)) := by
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
      ae_all_iff.2 fun l => saQJVG_cutX_read_lt m hA h1 hrep hm hX hY hR ϑ l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJVF_norm_cutG_le (hη _)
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
      ae_all_iff.2 fun l => saQJVG_cutY_read_lt m hA h1 hrep hm hX hY hR ϑ l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJVF_norm_cutG_le (hη _)
      (fun y => saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _) x).trans_lt hKv) ?_
      (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring

/-- **Near the end of the neck the reading does not depend on `a`**: under the same hypotheses,
for `R ≥ 4`, a.e. on `{s < R/2 - 1}` (which contains the end strip `(0, 1] × S¹` for `R > 4`)
the two halves of `P_a(v)` are the coordinate `k` of `P(Ĝ⁺)` and `P(Ĝ⁻)`,
`Ĝ^± = η(x) + β⁺(s) (G^± - η(x))`: the same as at `a = 0` (`saQJVF_P_read_zero_all`). -/
theorem saQJVG_P_read_end : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, x.1 < R / 2 - 1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl, x.1 < R / 2 - 1 →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  obtain ⟨eX, eY⟩ := saQJVG_P_read_lt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv ϑ hR
  have ho : IsOpen {y : ℝ × ℝ | y.1 < R / 2 - 1} := isOpen_lt continuous_fst continuous_const
  refine ⟨?_, ?_⟩
  · filter_upwards [eX] with x ex hx
    rw [ex (by linarith)]
    congr 1
    refine saQJVG_corr_congr _ _ ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [saQJVF_cutG, saQJVE_gv_eq_GX isCutoff_stdCutoff R ϑ η (le_of_lt hy)]
  · filter_upwards [eY] with x ey hx
    rw [ey (by linarith)]
    congr 1
    refine saQJVG_corr_congr _ _ ?_
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [saQJVF_cutG, saQJVE_gvY_eq_GY isCutoff_stdCutoff R ϑ η (le_of_lt hy)]

end P

/-! ## 4. The sc-smooth maps on the disk -/

section Disk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The two halves of `P` for `0 < |a| < 1/2` on `{s < R(a)/2 + 1}`**: under the hypotheses of
`saQJVE_P_read_zero`, the level-`m` maps of the sc-smooth maps `(a, v) ↦ P_a(v)` of
`saQJVCZ_prop412_LP_disk` are, a.e. on `{s < R(a)/2 + 1}`, the coordinate `k` of
`(P((⊕_a η)^), P(G̃^))`, the end strip `(0, 1] × S¹` included. -/
theorem saQJVG_P_read_disk_lt : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
      (∀ᵐ x ∂cyl, x.1 < glLength a / 2 + 1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQW_gv stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl, x.1 < glLength a / 2 + 1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) (η nodeU_x)) x)) := by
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
  change (∀ᵐ x ∂cyl, x.1 < glLength a / 2 + 1 → H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = _) ∧
    (∀ᵐ x ∂cyl, x.1 < glLength a / 2 + 1 → H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v) x = _)
  rw [hXa, hYa]
  exact saQJVG_P_read_lt J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv (glTwist a) hR

/-- **One reading near the end of the neck for every `|a| < 1/2`, `a = 0` included**: under the
hypotheses of `saQJVE_P_read_zero`, for every `a` with `|a| < 1/2` the level-`m` maps of the
sc-smooth maps `(a, v) ↦ P_a(v)` of `saQJVCZ_prop412_LP_disk` are, a.e. on `{s ≤ 1}` (the end
strip `(0, 1] × S¹` and the negative end), the coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`,
`Ĝ^± = η(x) + β⁺(s) (G^± - η(x))`. -/
theorem saQJVG_P_read_end_disk : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, ‖a‖ < 1 / 2 →
      (∀ᵐ x ∂cyl, x.1 ≤ 1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl, x.1 ≤ 1 →
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv a ha
  rcases eq_or_ne a 0 with h | h
  · subst h
    obtain ⟨eX, eY⟩ := saQJVF_P_read_disk_zero J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
    exact ⟨by filter_upwards [eX] with x ex _ using ex,
      by filter_upwards [eY] with x ey _ using ey⟩
  · obtain ⟨-, -, ⟨-, -, hPXl⟩, ⟨-, -, hPYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
    have hmem : a ∈ omgA := ⟨h, ha⟩
    have hR4 : 4 < glLength a := four_lt_glLength h ha
    have hXa : (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) =
        saQJV_cutX δ h0 hmono m A (glLength a) (glTwist a) :=
      funext fun l => saQJVD_cutXF_lvl_of_mem δ h0 hmono m A hmem l
    have hYa : (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) =
        saQJV_cutY δ h0 hmono m A (glLength a) (glTwist a) :=
      funext fun l => saQJVD_cutYF_lvl_of_mem δ h0 hmono m A hmem l
    rw [hPXl, hPYl]
    change (∀ᵐ x ∂cyl, x.1 ≤ 1 → H.val (saQJV_P J q δ h0 hmono m k
        (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v) x = _) ∧
      (∀ᵐ x ∂cyl, x.1 ≤ 1 → H.val (saQJV_P J q δ h0 hmono m k
        (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v) x = _)
    rw [hXa, hYa]
    obtain ⟨eX, eY⟩ := saQJVG_P_read_end J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
      (glTwist a) hR4.le
    exact ⟨by filter_upwards [eX] with x ex hx using ex (by linarith),
      by filter_upwards [eY] with x ey hx using ey (by linarith)⟩

/-- **The pair map for `P` near the end of the neck, for every `|a| < 1/2`**: under the
hypotheses of `saQJVE_P_read_zero`, the level-`m` map of `saQJVF_pairP` at `(a, v)` is, a.e. on
`{s ≤ 1}`, the coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`, for every `a` with `|a| < 1/2`. -/
theorem saQJVG_pairP_read_end : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, ‖a‖ < 1 / 2 →
      ∀ᵐ x ∂cyl, x.1 ≤ 1 →
        H.val (levelMap (saQJVF_pairP J q δ h0 hmono k A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)).1 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x) ∧
        H.val (levelMap (saQJVF_pairP J q δ h0 hmono k A) m
          ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)).2 x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x) := by
  intro A η v hA h1 hc hrep hm hX hY hv a ha
  obtain ⟨-, hl, -⟩ := saQJVF_pairP_disk J q δ h0 hmono k A
  obtain ⟨-, -, ⟨-, -, hPXl⟩, ⟨-, -, hPYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  obtain ⟨eX, eY⟩ := saQJVG_P_read_end_disk J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv a ha
  rw [hPXl] at eX
  rw [hPYl] at eY
  rw [hl m _ ha]
  filter_upwards [eX, eY] with x ex ey hx
  exact ⟨ex hx, ey hx⟩

end Disk

end GWMemoir
