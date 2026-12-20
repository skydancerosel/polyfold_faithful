import GWMemoir.P1NN78
import GWMemoir.SaDiskGenPair

/-!
# The splice of a node pair into a ghost-bubble chart with a longer neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space `E`,
pp. 49–50), §3.1 (p. 66, the reinsertion), Theorem 2.57 and Lemmas 3.14–3.17 (transitions
between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

The output `η_o` of Theorem 2.57 in the transition is a node pair for the parameter `α = α_h(a′)`,
`R(a′) = R(α) + 2h`.  It is put into the target chart (parameter `a′`) by reading it back in
the coordinates of the longer neck (`GWMemoir.sdgUn`, the shift by `h` at both sides) and
reinserting it at a cut `σ ≥ h` (`saIns`, the reinsertion `L_k` at the cut `σ`):

  `p1nf2Spl σ h k z = L^σ_k(sdgUn_h z)`.

* **`p1nf2_spl_X_val`**, **`p1nf2_spl_Y_val`**: the neck blocks of `p1nf2Spl σ h k z` at
  `inl e₂`, `inr e₂` (coordinate `k`) are, on `s > σ + 1`, `u(s − h, t)` and `v(h − s, −t)` for
  representatives `u`, `v` of `z^±` (the constant is `z.1`, `p1nf2_spl_X_fst`);
* `p1nf2_spl_other`: the other blocks vanish;
* **`p1nf2_spl_mem`**: for `σ ≥ σ_sa` the splice lies in `E_{u₀}`;
* **`p1nf2_spl_neck`**: for a section `η′` represented by `p1nf2Spl σ h k z`: the nodal value is
  `z.1`, and `u(s, t) = w_x(s + h, t)` a.e. on `s > σ + 1 − h`, `v(s, t) = w_y(h − s, −t)` a.e. on
  `s < −(σ + 1 − h)` — the hypotheses `hc`, `hX` (with `B_t = 0`), `hY` of
  `GWMemoir.p1nf2_neck_gl`;
* **`p1nf2_neck_gl_hyp`**: for every node pair `η_o` with representatives `u`, `v` and every
  `h ≥ 0` there are a continuous matching section `η′` represented by an element of `E_{u₀}` and
  `S ≥ 0` with these properties: the hypotheses of `p1nf2_neck_gl` on `η′` are satisfiable
  for every output `η_o`;
* `p1nf2_neck_pt_witness_at`: the data of `GWMemoir.p1nez_neck_pt_witness` on a given atlas;
  **`p1nf2_neck_gl_witness`**: an atlas carrying them with `GlueCharts A` and the stabilization
  point in a disc, so that `p1nf2_neck_gl_hyp` applies to its output: all hypotheses of
  `GWMemoir.p1nf2_neck_gl` hold together.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The splice and its blocks -/

section Spl

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable (A δ h0 hmono) in
/-- **The splice of a node pair**: `z ↦ L^σ_k(sdgUn_h z)`, the reinsertion at the cut `σ`
(coordinate `k`) of `z` read back in the coordinates of a neck longer by `2h`. -/
def p1nf2Spl {σ : ℝ} (hσ : 0 ≤ σ) (h : ℝ) (k : Fin p1mcN) (z : (scPair δ h0 hmono) 0) :
    (blocks A δ h0 hmono) 0 :=
  saIns A δ h0 hmono hσ 0 k (sdgUn δ h0 hmono (hx := h) (hy := h) 0 z)

variable {σ : ℝ} (hσ : 0 ≤ σ) (h : ℝ) (k : Fin p1mcN)

/-- The disc part of the splice is `0`. -/
lemma p1nf2_spl_fst (z : (scPair δ h0 hmono) 0) :
    (p1nf2Spl A δ h0 hmono hσ h k z).1 = 0 := rfl

/-- The blocks of the splice other than `(inl e₂, k)`, `(inr e₂, k)` vanish. -/
lemma p1nf2_spl_other {j : Fin A.nn} {k' : Fin p1mcN}
    (hj : ¬ (k' = k ∧ (j = glNodeX A ∨ j = glNodeY A))) (z : (scPair δ h0 hmono) 0) :
    (p1nf2Spl A δ h0 hmono hσ h k z).2 (j, k') = 0 :=
  saIns_other δ h0 hmono hσ 0 k hj _

/-- The constant of the block at `inl e₂` is `z.1`. -/
lemma p1nf2_spl_X_fst (z : (scPair δ h0 hmono) 0) :
    ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).1 = z.1 := by
  rw [p1nf2Spl, saIns_x, saLamX_apply]
  rfl

/-- The block at `inl e₂`: `χ_σ (χ₀ u)(· − h) − c (β − χ_σ)`. -/
lemma p1nf2_spl_X_eq (z : (scPair δ h0 hmono) 0) {u : H0} (hu : qP δ h0 hmono 0 u = z.2.1) :
    ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).2 =
      mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) u)) -
        z.1 • saEP δ h0 hmono hσ 0 := by
  rw [p1nf2Spl, saIns_x, saLamX_apply]
  change saLX δ h0 hmono hσ 0 (qP δ h0 hmono 0 (shH h 0 (saLX δ h0 hmono le_rfl 0 z.2.1))) -
    z.1 • saEP δ h0 hmono hσ 0 = _
  rw [← hu]
  rfl

/-- The block at `inr e₂`: `χ_σ (χ₀ (v ∘ refl))(· − h) − c (β − χ_σ)`. -/
lemma p1nf2_spl_Y_eq (z : (scPair δ h0 hmono) 0) {v : H0} (hv : qN δ h0 hmono 0 v = z.2.2) :
    ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).2 =
      mulHL _ (mult_reinsCut σ (3 + 0))
          (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))) -
        z.1 • saEP δ h0 hmono hσ 0 := by
  rw [p1nf2Spl, saIns_y, saLamY_apply]
  change saLY δ h0 hmono hσ 0 (qN δ h0 hmono 0 (reflH 0 0 (shH h 0
    (saLY δ h0 hmono le_rfl 0 z.2.2)))) - z.1 • saEP δ h0 hmono hσ 0 = _
  rw [← hv]
  change mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 (reflH 0 0 (shH h 0
    (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 v))))) - z.1 • saEP δ h0 hmono hσ 0 = _
  rw [reflH_reflH]

/-- The values of `χ_σ (χ₀ w)(· − h) − c (β − χ_σ)` on `s > σ + 1`, `σ ≥ h`: `w(s − h, t)`. -/
lemma p1nf2_val_far (hσh : h ≤ σ) (c : ℝ) (w : H0) :
    ∀ᵐ y ∂cyl, σ + 1 < y.1 →
      (vl (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)) -
        c • saEP δ h0 hmono hσ 0)) y = (vl w) (y.1 - h, y.2) := by
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have e0 := map_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0))
    (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)))
    (c • saEP δ h0 hmono hσ 0)
  have e1 := map_smul (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) c (saEP δ h0 hmono hσ 0)
  filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w))))
      (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (c • saEP δ h0 hmono hσ 0)),
    val_mulHL _ (mult_reinsCut σ (3 + 0)) (shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w)),
    val_shH h 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) w),
    hq.ae_eq_comp (val_mulHL _ (mult_reinsCut 0 (3 + 0)) w),
    Lp.coeFn_smul c (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (saEP δ h0 hmono hσ 0)),
    val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) (isTest_saEPsi hσ), ae_snd_mem]
    with y x1 x2 x3 x4 x5 x6 x7 hy
  erw [e0, x1, Pi.sub_apply, x2, x3]
  simp only [Function.comp] at x4
  erw [x4]
  rw [e1, x5, Pi.smul_apply]
  erw [x6]
  rw [smul_eq_mul]
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem x7]
  rw [hsh, reinsCut_one (by linarith : σ + 1 ≤ y.1),
    reinsCut_one (by linarith : (0 : ℝ) + 1 ≤ y.1 - h), saEPsi_zero hσ (fun hm => by
      linarith [hm.2])]
  ring

/-- **The block at `inl e₂` on `s > σ + 1`**: `u(s − h, t)`, `σ ≥ h`. -/
theorem p1nf2_spl_X_val (hσh : h ≤ σ) (z : (scPair δ h0 hmono) 0) {u : H0}
    (hu : qP δ h0 hmono 0 u = z.2.1) :
    ∀ᵐ y ∂cyl, σ + 1 < y.1 →
      (H.val ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeX A, k)).2 : ℝ × ℝ → ℝ) y =
        (vl u) (y.1 - h, y.2) := by
  rw [p1nf2_spl_X_eq hσ h k z hu]
  exact p1nf2_val_far hσ h hσh z.1 u

/-- **The block at `inr e₂` on `s > σ + 1`**: `v(h − s, −t)` (read through the reflection
`rfT h 0`), `σ ≥ h`. -/
theorem p1nf2_spl_Y_val (hσh : h ≤ σ) (z : (scPair δ h0 hmono) 0) {v : H0}
    (hv : qN δ h0 hmono 0 v = z.2.2) :
    ∀ᵐ y ∂cyl, σ + 1 < y.1 →
      (H.val ((p1nf2Spl A δ h0 hmono hσ h k z).2 (glNodeY A, k)).2 : ℝ × ℝ → ℝ) y =
        (vl v) (rfT h 0 y) := by
  rw [p1nf2_spl_Y_eq hσ h k z hv]
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  filter_upwards [p1nf2_val_far hσ h hσh z.1 (reflH 0 0 v),
    hq.ae (val_reflH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 v), ae_snd_mem]
    with y x1 x2 x3 hy
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem x3]
  have e := x2
  rw [hsh] at e
  erw [x1 hy, e]
  simp only [rfT]
  congr 1
  ring_nf

end Spl

/-! ## 2. The splice in `E_{u₀}` and the section it represents -/

section Sec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" u => (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The splice lies in `E_{u₀}`** for a cut `σ ≥ σ_sa`. -/
theorem p1nf2_spl_mem (hG : GlueCharts A) (hσD : P1NSigDisc A) {σ : ℝ}
    (hσs : saSig hG ≤ σ) (h : ℝ) (k : Fin p1mcN) (z : (scPair δ h0 hmono) 0) :
    p1nf2Spl A δ h0 hmono (le_trans (saSig_nonneg hG) hσs) h k z ∈ p1NEu hA δ h0 hmono :=
  p1n_mem_p1NEu hA δ h0 hmono hσD
    (saIns_mem_sectionSpace (le_trans (saSig_nonneg hG) hσs) k hG (glSigma_spec hG)
      (fun j => by linarith [saSig_far hG j]) (le_trans (saSig_one hG) hσs) _) rfl

/-- **The neck of a section represented by the splice**: for `η′` represented by
`p1nf2Spl σ h k z`, `0 ≤ h ≤ σ`, and representatives `u`, `v` of `z^±`: the nodal value of `η′`
is `z.1`, `u(s, t) = w_x(s + h, t)` a.e. on `s > σ + 1 − h` and `v(s, t) = w_y(h − s, −t)` a.e.
on `s < −(σ + 1 − h)`, with `w_x`, `w_y` the neck representatives of `η′` at `inl e₂`,
`inr e₂`. -/
theorem p1nf2_spl_neck {σ : ℝ} (hσ : 0 ≤ σ) {h : ℝ} (hσh : h ≤ σ) (k : Fin p1mcN)
    (z : (scPair δ h0 hmono) 0) {u v : H0} (hu : qP δ h0 hmono 0 u = z.2.1)
    (hv : qN δ h0 hmono 0 v = z.2.2) {η' : Section E2 twoSpheres}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η'
      (p1nf2Spl A δ h0 hmono hσ h k z)) :
    neckConst (p1NAtlas A hA) (glNodeX A) k η' = z.1 ∧
      (∀ᵐ y ∂cyl, σ + 1 - h < y.1 →
        (vl u) y = neckRep (p1NAtlas A hA) (glNodeX A) k η' (y.1 + h, y.2) + 0) ∧
      ∀ᵐ y ∂cyl, y.1 < -(σ + 1 - h) →
        (vl v) y = neckRep (p1NAtlas A hA) (glNodeY A) k η' (h - y.1, -y.2) := by
  refine ⟨((hr.2 (glNodeX A) k).1).symm.trans (p1nf2_spl_X_fst hσ h k z), ?_, ?_⟩
  · have hX : ∀ᵐ y ∂cyl, σ + 1 < y.1 →
        neckRep (p1NAtlas A hA) (glNodeX A) k η' y = (vl u) (y.1 - h, y.2) := by
      filter_upwards [(hr.2 (glNodeX A) k).2, p1nf2_spl_X_val hσ h k hσh z hu] with y e1 e2 hy
      rw [← e1]
      exact e2 hy
    have hq := (measurePreserving_shT (-h) 0).quasiMeasurePreserving
    filter_upwards [hq.ae hX, ae_snd_mem] with y e1 e2 hy
    have hsh : Neck.shT (-h) 0 y = (y.1 + h, y.2) := by
      simp only [Neck.shT, rot_of_mem e2, sub_neg_eq_add]
    rw [hsh] at e1
    have e := e1 (by simp only; linarith)
    simp only [add_sub_cancel_right] at e
    rw [e]
    exact (add_zero _).symm
  · have hY : ∀ᵐ y ∂cyl, σ + 1 < y.1 →
        neckRep (p1NAtlas A hA) (glNodeY A) k η' y = (vl v) (rfT h 0 y) := by
      filter_upwards [(hr.2 (glNodeY A) k).2, p1nf2_spl_Y_val hσ h k hσh z hv] with y e1 e2 hy
      rw [← e1]
      exact e2 hy
    have hq := (measurePreserving_rfT h 0).quasiMeasurePreserving
    filter_upwards [hq.ae hY, ae_snd_mem] with y e1 e2 hy
    have e := e1 (by simp only [rfT]; linarith)
    rw [rfT_rfT e2] at e
    rw [← e]
    obtain ⟨m, hm⟩ := rot_int y.2 0
    simp only [rfT]
    rw [hm, zero_sub]
    exact p1nez_per_int (neckRep_add_one _ _ _ _) _ _ _

/-- **The hypotheses of `p1nf2_neck_gl` on the target section are satisfiable for every output
`η_o`**: for an atlas with `GlueCharts A` and the stabilization point in a disc, every node pair
`η_o` with representatives `u`, `v` of `η_o^±`, every coordinate `k` and every `h ≥ 0`, there are
a point of `E_{u₀}` representing a continuous matching section `η′` and `S ≥ 0` such that the
nodal value of `η′` is `η_o.1`, `u(s, t) = w_x(s + h, t) + 0` a.e. on `s > S` and
`v(s, t) = w_y(h − s, −t)` a.e. on `s < −S`. -/
theorem p1nf2_neck_gl_hyp (hG : GlueCharts A) (hσD : P1NSigDisc A)
    (ηo : (scPair δ h0 hmono) 0) {u v : H0} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) (k : Fin p1mcN) {h : ℝ} (hh : 0 ≤ h) :
    ∃ w ∈ p1NEu hA δ h0 hmono, ∃ η' : Section E2 twoSpheres, IsContSection p1NFold η' ∧
      IsMatchingSection twoSpheres η' ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η' w ∧
      ∃ S : ℝ, 0 ≤ S ∧ neckConst (p1NAtlas A hA) (glNodeX A) k η' = ηo.1 ∧
      (∀ᵐ y ∂cyl, S < y.1 →
        (vl u) y = neckRep (p1NAtlas A hA) (glNodeX A) k η' (y.1 + h, y.2) + 0) ∧
      ∀ᵐ y ∂cyl, y.1 < -S →
        (vl v) y = neckRep (p1NAtlas A hA) (glNodeY A) k η' (h - y.1, -y.2) := by
  set σ : ℝ := saSig hG + h with hσdef
  have hσs : saSig hG ≤ σ := by linarith
  have hσ : 0 ≤ σ := le_trans (saSig_nonneg hG) hσs
  have hmem := p1nf2_spl_mem hA hG hσD hσs h k ηo
  obtain ⟨η', hc, hm, hr⟩ := (mem_p1NFu_iff hA δ h0 hmono).1 (p1NEu_le hA δ h0 hmono hmem)
  obtain ⟨e1, e2, e3⟩ := p1nf2_spl_neck hA hσ (by linarith [saSig_nonneg hG]) k ηo hu hv hr
  exact ⟨_, hmem, η', hc, hm, hr, σ + 1 - h, by linarith [saSig_nonneg hG], e1, e2, e3⟩

end Sec

/-! ## 3. The hypotheses together -/

section Witness

/-- **The hypotheses of `p1nez_neck_pt` are satisfiable on every atlas with standard necks**
(the data of `GWMemoir.p1nez_neck_pt_witness`, for a given atlas). -/
theorem p1nf2_neck_pt_witness_at (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))
    (hA : IsStdNeck A) (c : p1Conf3) (k : Fin 2) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M h₁ ε : ℝ,
      ∃ Hy : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
        (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
      ∃ p : ℂ × ℂ, ∃ hp : p ∈ tr257_dom ε (Metric.ball (0 : ℂ) 1), ∃ ha : p.1 ≠ 0,
      IsContSection p1NFold (0 : Section E2 twoSpheres) ∧
      IsRep (A := p1NAtlas A hA) (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
        (hmono := nodeWeights_spec.2.1) (0 : Section E2 twoSpheres) 0 ∧
      (∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) →
        p1ndtGl stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
          (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) 0 j y =
          (0 : Fin 2 → ℝ × ℝ → ℝ) j y) ∧
      ∃ (fm : ℝ × ℝ → ℝ × ℝ) (ηo : (scPair nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1) 0),
        tr257_Solves nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          isCutoff_stdCutoff isCutoff_stdCutoff (h257_α h₁ p.1)
          (p1nexB h (fun _ : ℂ => Complex.I) p)
          (tr257_cylMap fun z => p1ncLfNp
            (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
            (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
            (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁)) fm
          (p1nexQk nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 k 0
            (p1ndtXi (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
              isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              p1ndtWt_nodeWeights (p1nexB h (fun _ : ℂ => Complex.I) p,
                p1nexNB nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0
                  (0 : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0) +
                  0))) ηo ∧
        ∃ Vo : H (3 + 0) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0),
        ∃ _ : qZ nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (R := glLength (h257_α h₁ p.1)) 0 Vo =
          (Phi nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
            (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
            (glTwist (h257_α h₁ p.1)) 0 ηo).1,
        ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (Ioo 0 (glLength (h257_α h₁ p.1)) ×ˢ univ) ∧
          (∀ s t, F (s, t + 1) = F (s, t)) ∧
          ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (h257_α h₁ p.1)) →
            (valCLM (3 + 0) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0)
              Vo : ℝ × ℝ → ℝ) y = F y := by
  set δ := nodeWeights
  have h0 := nodeWeights_spec.1.le
  have hmono := nodeWeights_spec.2.1
  set ξ₀ := p1nexNB δ h0 hmono 0 (0 : (blocks A δ h0 hmono) 0) + 0 with hξ₀
  obtain ⟨h, ρ, hρ, hIB, M, h₁, ε, Hy, p, hp, ha, fm, ηo, hS⟩ := p1ney_neck_comp_witness c ξ₀ k
  have hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (0 : Section E2 twoSpheres) 0 := isRep_zero
  have hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) →
      p1ndtGl stdCutoff δ h0 hmono (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
        (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) 0 j y =
        (0 : Fin 2 → ℝ × ℝ → ℝ) j y := fun j => by
    filter_upwards [p1nez_gl_zero stdCutoff δ h0 hmono
      (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
      (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) j] with y hy _
    exact hy
  obtain ⟨Vo, hVo⟩ := p1nex_exists_rep δ h0 hmono
    (Phi δ h0 hmono isCutoff_stdCutoff
      (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
      (glTwist (h257_α h₁ p.1)) 0 ηo).1
  have hG := contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2
  have hae := p1nez_neck_ae hG isCutoff_stdCutoff isCutoff_stdCutoff δ h0 hmono
    p1ndtWt_nodeWeights hA Hy hp ha hr 0 (fun _ _ _ => rfl) hB k hS hVo
  set Gin : Fin 2 → ℝ × ℝ → ℝ := fun j y =>
    p1nezGl hA stdCutoff (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
      (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) 0 (p1nexCast j) y +
      (0 : Fin 2 → ℝ × ℝ → ℝ) j y with hGin
  have hGc : ∀ j, ContinuousOn (Gin j)
      (Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) ×ˢ univ) := fun j =>
    (p1nez_continuousOn_gl hA isCutoff_stdCutoff _ _ isContSection_zero _).add
      continuousOn_const
  have hGp : ∀ j s t, Gin j (s, t + 1) = Gin j (s, t) := fun j s t => by
    simp only [hGin]
    rw [p1nez_gl_per]
    rfl
  obtain ⟨hgc, hgp⟩ := p1nez_comp_cont Hy hp ha hGc hGp hG.continuous k
  exact ⟨h, ρ, hρ, hIB, M, h₁, ε, Hy, p, hp, ha, isContSection_zero, hr, hB, fm, ηo, hS,
    Vo, hVo, _, hgc, hgp, hae⟩


/-- **The hypotheses of `p1nf2_neck_gl` are satisfiable together**: an atlas with standard
necks, `GlueCharts A` and the stabilization point in a disc (`GWMemoir.p1n_exists_atlas`)
carries the data of `p1nf2_neck_pt_witness_at`, and for its output `η_o` (any representatives
`u`, `v`, which exist by surjectivity of the quotient maps) `p1nf2_neck_gl_hyp` gives the
section `η′` of the target chart and `S ≥ 0`, with `B_t = 0`. -/
theorem p1nf2_neck_gl_witness (c : p1Conf3) (k : Fin 2) :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), ∃ hA : IsStdNeck A,
      GlueCharts A ∧ P1NSigDisc A ∧
      ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ M h₁ ε : ℝ,
        ∃ Hy : p1ncLfHyp ε (Metric.ball (0 : ℂ) 1) h₁ (p1nexB h (fun _ : ℂ => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : ℂ => Complex.I)) M,
        ∃ p : ℂ × ℂ, ∃ hp : p ∈ tr257_dom ε (Metric.ball (0 : ℂ) 1), ∃ ha : p.1 ≠ 0,
        IsContSection p1NFold (0 : Section E2 twoSpheres) ∧
        IsRep (A := p1NAtlas A hA) (δ := nodeWeights) (h0 := nodeWeights_spec.1.le)
          (hmono := nodeWeights_spec.2.1) (0 : Section E2 twoSpheres) 0 ∧
        (∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (p1nexB h (fun _ : ℂ => Complex.I) p)) →
          p1ndtGl stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (glLength (p1nexB h (fun _ : ℂ => Complex.I) p))
            (glTwist (p1nexB h (fun _ : ℂ => Complex.I) p)) 0 j y =
            (0 : Fin 2 → ℝ × ℝ → ℝ) j y) ∧
        ∃ (fm : ℝ × ℝ → ℝ × ℝ) (ηo : (scPair nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1) 0),
          tr257_Solves nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            isCutoff_stdCutoff isCutoff_stdCutoff (h257_α h₁ p.1)
            (p1nexB h (fun _ : ℂ => Complex.I) p)
            (tr257_cylMap fun z => p1ncLfNp
              (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : ℂ => Complex.I))
              (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : ℂ => Complex.I))
              (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : ℂ => Complex.I)) p (z + h₁)) fm
            (p1nexQk nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 k 0
              (p1ndtXi (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
                isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
                p1ndtWt_nodeWeights (p1nexB h (fun _ : ℂ => Complex.I) p,
                  p1nexNB nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0
                    (0 : (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) 0) +
                    0))) ηo ∧
          ∃ Vo : H (3 + 0) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0),
          ∃ _ : qZ nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (R := glLength (h257_α h₁ p.1)) 0 Vo =
            (Phi nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
              (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
              (glTwist (h257_α h₁ p.1)) 0 ηo).1,
          ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (Ioo 0 (glLength (h257_α h₁ p.1)) ×ˢ univ) ∧
            (∀ s t, F (s, t + 1) = F (s, t)) ∧
            ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (h257_α h₁ p.1)) →
              (valCLM (3 + 0) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 0)
                Vo : ℝ × ℝ → ℝ) y = F y := by
  obtain ⟨A, hA, -, hG, -, -, hσD⟩ := p1n_exists_atlas
  exact ⟨A, hA, hG, hσD, p1nf2_neck_pt_witness_at A hA c k⟩

end Witness

end GWMemoir
