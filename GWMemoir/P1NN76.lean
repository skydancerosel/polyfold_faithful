import GWMemoir.P1NN75
import GWMemoir.CompletenessNodes

/-!
# The neck part of the transition between two ghost-bubble charts: the pointwise identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(c, u, v) = c + β_a u + (1 − β_a) v(· − R, · − ϑ)`), §2.6, Theorem 2.57, and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.p1ney_neck_comp` gives the neck part of the transition almost everywhere on the
strip `(0, R(α)) × S¹`, with the input read through the glued representative `p1ndtGl` of a node
pair.  Here the input is read off from a continuous section, and the identity is made pointwise
for continuous `1`-periodic representatives.

## Main results

* **`p1nez_eq_of_ae`**: functions continuous on `(a, b) × ℝ`, `1`-periodic in `t`, which agree
  `cyl`-a.e. on `(a, b) × S¹`, agree everywhere on `(a, b) × ℝ`.
* `p1nez_Np_add_I`, `p1nez_bar_per`, `p1nez_comp_per`: `N₊(p, w + i) = N₊(p, w) + i`, so a
  `1`-periodic function composed with the shifted neck map (read on `ℝ²`, with or without the
  rotation `rot₀` of `tr257_cylMap`) is `1`-periodic, and the rotation can be dropped.
* `p1nez_continuous_re`, `p1nez_re_mem`, `p1nez_comp_cont`: the shifted neck map is continuous
  and sends `(0, R(α_h(a′))) × ℝ` into `(0, R(b(p))) × ℝ`.
* **`p1nez_pt_of_ae`**: the composed identity `F = G(Gin ∘ ψ)_k` from almost everywhere to
  everywhere on `(0, R(α)) × ℝ`.
* **`p1nezGl`**: the glued neck function of a section
  `c + β(s − R/2) w_x(s, t) + (1 − β(s − R/2)) w_y(R − s, ϑ − t)` (neck representatives at
  `inl e₂`, `inr e₂` in `p1NAtlas`); `p1nez_gl_per`, `p1nez_continuousOn_gl` (continuous on
  `(0, R) × ℝ` for a continuous section); **`p1nez_gl_ae`**: for blocks `v` representing `η`,
  `p1ndtGl β R ϑ (NB v) j = p1nezGl β R ϑ η j` a.e.; `p1nez_gl_add`: `p1ndtGl` is additive a.e.
* **`p1nez_neck_ae`**, **`p1nez_neck_pt`**: the neck part of the transition, for the input
  `NB x + b₀` with `x` representing a (continuous) section `η`: every representative of
  `⊕_α η_o` is `G(⊕_{b(p)} η ∘ ψ + B ∘ ψ)_k` a.e. on `(0, R(α)) × S¹`, and every continuous
  `1`-periodic function `F` a.e. equal to it there equals it at every point of `(0, R(α)) × ℝ`.
* Witness: **`p1nez_neck_pt_witness`** (all hypotheses of `p1nez_neck_pt` at once).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff ENNReal

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257
open GWMemoir.Comp51 (c51_w c51_bar)

/-! ## 1. From almost everywhere to everywhere on a strip -/

section Pt

/-- A `1`-periodic function of `t` is read at `t mod 1`. -/
lemma p1nez_per_fract {f : ℝ × ℝ → ℝ} (hfp : ∀ s t, f (s, t + 1) = f (s, t)) (x : ℝ × ℝ) :
    f x = f (x.1, Int.fract x.2) := by
  have hP : Function.Periodic (fun t => f (x.1, t)) 1 := fun t => hfp x.1 t
  have := hP.sub_int_mul_eq (x := x.2) ⌊x.2⌋
  simp only [mul_one] at this
  rw [Int.fract, this]

/-- A `1`-periodic function of `t` is unchanged by `t ↦ t + k`, `k ∈ ℤ`. -/
lemma p1nez_per_int {f : ℝ × ℝ → ℝ} (hfp : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) (k : ℤ) :
    f (s, t + k) = f (s, t) := by
  have hP : Function.Periodic (fun t => f (s, t)) 1 := fun t => hfp s t
  have := hP.int_mul k t
  simpa [mul_one, add_comm] using this

/-- **Almost-everywhere identities of continuous periodic functions hold everywhere**: if `f`,
`g` are continuous on `(a, b) × ℝ`, `1`-periodic in `t`, and `f = g` `cyl`-a.e. on
`(a, b) × S¹`, then `f = g` on `(a, b) × ℝ`. -/
theorem p1nez_eq_of_ae {a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b ×ˢ univ)) (hg : ContinuousOn g (Ioo a b ×ˢ univ))
    (hfp : ∀ s t, f (s, t + 1) = f (s, t)) (hgp : ∀ s t, g (s, t + 1) = g (s, t))
    (h : ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b → f x = g x) :
    ∀ x : ℝ × ℝ, x.1 ∈ Ioo a b → f x = g x := by
  set O : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo 0 1 with hOdef
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOs : O ⊆ univ ×ˢ Ioc 0 1 := prod_mono (subset_univ _) Ioo_subset_Ioc_self
  have hle : (volume : Measure (ℝ × ℝ)).restrict O ≤ cyl := by
    rw [cyl_eq_vol_restrict]
    exact Measure.restrict_mono hOs le_rfl
  have h1 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict O, x.1 ∈ Ioo a b → f x = g x :=
    Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le hle) h
  have h2 : f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict O] g := by
    filter_upwards [h1, ae_restrict_mem hO.measurableSet] with x hx hxO
    exact hx hxO.1
  have hOU : O ⊆ Ioo a b ×ˢ univ := prod_mono le_rfl (subset_univ _)
  have hE : EqOn f g O := Measure.eqOn_open_of_ae_eq h2 hO (hf.mono hOU) (hg.mono hOU)
  set T : Set (ℝ × ℝ) := Ioo a b ×ˢ Icc 0 1 with hTdef
  have hTU : T ⊆ Ioo a b ×ˢ univ := prod_mono le_rfl (subset_univ _)
  have hOT : O ⊆ T := prod_mono le_rfl Ioo_subset_Icc_self
  have hTc : T ⊆ closure O := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact prod_mono subset_closure le_rfl
  have hET : EqOn f g T := hE.of_subset_closure (hf.mono hTU) (hg.mono hTU) hOT hTc
  intro x hx
  rw [p1nez_per_fract hfp x, p1nez_per_fract hgp x]
  exact hET ⟨hx, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

end Pt

/-! ## 2. The neck maps commute with the rotation of the cylinder -/

section Per

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma p1nez_Ep_add_I (w : ℂ) : p1ncLfEp (w + Complex.I) = p1ncLfEp w := by
  unfold p1ncLfEp
  have e : -2 * (Real.pi : ℂ) * (w + Complex.I + 1) =
      -2 * Real.pi * (w + 1) - 2 * Real.pi * Complex.I := by ring
  rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma p1nez_Xv_add_I (a w : ℂ) : p1ncLfXv a (w + Complex.I) = p1ncLfXv a w := by
  unfold p1ncLfXv
  have e : 2 * (Real.pi : ℂ) * (w + Complex.I + 1) =
      2 * Real.pi * (w + 1) + 2 * Real.pi * Complex.I := by ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **`N₊(p, w + i) = N₊(p, w) + i`.** -/
lemma p1nez_Np_add_I (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (w : ℂ) :
    p1ncLfNp k1 k2 dp p (w + Complex.I) = p1ncLfNp k1 k2 dp p w + Complex.I := by
  simp only [p1ncLfNp, p1nez_Ep_add_I, p1nez_Xv_add_I]
  ring

/-- **The shifted neck map read on `ℝ²` commutes with `t ↦ t + 1`.** -/
lemma p1nez_re_add_one (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (h s t : ℝ) :
    p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t + 1) =
      ((p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1,
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2 + 1) := by
  have e : ((s : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) + h =
      ((s : ℂ) + (t : ℂ) * Complex.I + h) + Complex.I := by push_cast; ring
  simp only [p1neyRe, e, p1nez_Np_add_I, Complex.add_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.I_im]

/-- A function `1`-periodic in `t` does not see the rotation `rot₀` of `c51_bar`. -/
lemma p1nez_bar_per {g : ℝ × ℝ → ℝ} (hgp : ∀ s t, g (s, t + 1) = g (s, t))
    (ψ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : g (c51_bar ψ x) = g (ψ x) := by
  obtain ⟨k, hk⟩ := rot_int 0 (ψ x).2
  change g ((ψ x).1, rot 0 (ψ x).2) = g (ψ x)
  rw [hk, sub_zero, p1nez_per_int hgp]

/-- **Composition with the shifted neck map keeps the periodicity.** -/
lemma p1nez_comp_per {g : ℝ × ℝ → ℝ} (hgp : ∀ s t, g (s, t + 1) = g (s, t))
    (k1 k2 dp : ℂ × W → ℂ) (p : ℂ × W) (h s t : ℝ) :
    g (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t + 1)) =
      g (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)) := by
  rw [p1nez_re_add_one]
  exact hgp _ _

end Per

/-! ## 3. The neck identity pointwise -/

section NeckPt

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- **The shifted neck map read on `ℝ²` is continuous.** -/
lemma p1nez_continuous_re (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) (p : ℂ × W) :
    Continuous (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h))) := by
  have hFc : Continuous fun z => p1ncLfNp k1 k2 dp p (z + h) :=
    (p1nc_lf_contDiff_Np Hy.k1_smooth Hy.k2_smooth Hy.dp_smooth).continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hz : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (Complex.continuous_re.comp (hFc.comp hz)).prodMk
    (Complex.continuous_im.comp (hFc.comp hz))

/-- **The shifted neck map sends the strip `(0, R(α_h(a′))) × ℝ` into `(0, R(b)) × ℝ`.** -/
lemma p1nez_re_mem (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo 0 (glLength (h257_α h p.1))) :
    (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) x).1 ∈ Ioo 0 (glLength (b p)) := by
  have hmap := p1nc_lf_Np_maps Hy hp (p1ney_mem_strip Hy hp ha hx)
  exact ⟨hmap.1, hmap.2.resolve_left (Hy.b_ne p hp ha)⟩

/-- **The composed function `G(Gin ∘ ψ)_k` is continuous and `1`-periodic** on
`(0, R(α_h(a′))) × ℝ`, for `Gin j` continuous and `1`-periodic on `(0, R(b(p))) × ℝ`. -/
lemma p1nez_comp_cont (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {Gin : Fin 2 → ℝ × ℝ → ℝ}
    (hGc : ∀ j, ContinuousOn (Gin j) (Ioo 0 (glLength (b p)) ×ˢ univ))
    (hGp : ∀ j s t, Gin j (s, t + 1) = Gin j (s, t)) {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hG : Continuous G) (k : Fin 2) :
    ContinuousOn
        (fun x => G (fun j => Gin j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) x)) k)
        (Ioo 0 (glLength (h257_α h p.1)) ×ˢ univ) ∧
      ∀ s t, G (fun j => Gin j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t + 1))) k =
        G (fun j => Gin j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t))) k := by
  set ψ := p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) with hψdef
  have hψc : Continuous ψ := p1nez_continuous_re Hy p
  have hmaps : MapsTo ψ (Ioo 0 (glLength (h257_α h p.1)) ×ˢ univ)
      (Ioo 0 (glLength (b p)) ×ˢ univ) := fun x hx =>
    ⟨p1nez_re_mem Hy hp ha hx.1, mem_univ _⟩
  have hpi : ContinuousOn (fun x => fun j => Gin j (ψ x))
      (Ioo 0 (glLength (h257_α h p.1)) ×ˢ univ) :=
    continuousOn_pi.2 fun j => (hGc j).comp hψc.continuousOn hmaps
  exact ⟨(continuous_apply k).comp_continuousOn (hG.comp_continuousOn hpi), fun s t => by
    simp only [hψdef, p1nez_comp_per (hGp _)]⟩

/-- **The composed neck identity, pointwise.**  Let `p = (a′, v)` lie in the domain of the neck
data, `a′ ≠ 0`, `ψ` the shifted neck map read on `ℝ²`, `Gin j` continuous and `1`-periodic on
`(0, R(b(p))) × ℝ`, `F` continuous and `1`-periodic on `(0, R(α_h(a′))) × ℝ`, `G` continuous.
If `F = G(Gin ∘ ψ̄)_k` a.e. on `(0, R(α)) × S¹` (`ψ̄ = tr257_cylMap`), then `F = G(Gin ∘ ψ)_k`
at every point of `(0, R(α)) × ℝ`. -/
theorem p1nez_pt_of_ae (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {F : ℝ × ℝ → ℝ}
    (hFc : ContinuousOn F (Ioo 0 (glLength (h257_α h p.1)) ×ˢ univ))
    (hFp : ∀ s t, F (s, t + 1) = F (s, t)) {Gin : Fin 2 → ℝ × ℝ → ℝ}
    (hGc : ∀ j, ContinuousOn (Gin j) (Ioo 0 (glLength (b p)) ×ˢ univ))
    (hGp : ∀ j s t, Gin j (s, t + 1) = Gin j (s, t)) {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hG : Continuous G) (k : Fin 2)
    (hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      F x = G (fun j => Gin j (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x)) k) :
    ∀ x : ℝ × ℝ, x.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      F x = G (fun j => Gin j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) x)) k := by
  obtain ⟨hgc, hgp⟩ := p1nez_comp_cont Hy hp ha hGc hGp hG k
  refine p1nez_eq_of_ae hFc hgc hFp hgp ?_
  filter_upwards [hae] with x hx hxs
  rw [hx hxs, p1ney_cylMap_eq]
  simp only [p1nez_bar_per (hGp _)]

end NeckPt

/-! ## 4. The glued neck function of a continuous section -/

section GlSec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (β : ℝ → ℝ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The glued neck function of a section**, coordinate `k`, gluing parameters `(R, ϑ)`:
`c + β(s − R/2) w_x(s, t) + (1 − β(s − R/2)) w_y(R − s, ϑ − t)`, with `c` the nodal value and
`w_x`, `w_y` the neck representatives of `η` at `inl e₂` and `inr e₂` (in `p1NAtlas`). -/
def p1nezGl (R ϑ : ℝ) (η : Section E2 twoSpheres) (k : Fin p1mcN) (x : ℝ × ℝ) : ℝ :=
  neckConst (p1NAtlas A hA) (glNodeX A) k η +
    β (x.1 - R / 2) * neckRep (p1NAtlas A hA) (glNodeX A) k η x +
    (1 - β (x.1 - R / 2)) * neckRep (p1NAtlas A hA) (glNodeY A) k η (R - x.1, ϑ - x.2)

variable {β}

/-- **The glued neck function is `1`-periodic in `t`.** -/
lemma p1nez_gl_per (R ϑ : ℝ) (η : Section E2 twoSpheres) (k : Fin p1mcN) (s t : ℝ) :
    p1nezGl hA β R ϑ η k (s, t + 1) = p1nezGl hA β R ϑ η k (s, t) := by
  have hY := p1nez_per_int (f := neckRep (p1NAtlas A hA) (glNodeY A) k η)
    (neckRep_add_one _ _ _ _) (R - s) (ϑ - t) (-1)
  have e : ϑ - (t + 1) = ϑ - t + ((-1 : ℤ) : ℝ) := by push_cast; ring
  have hX := neckRep_add_one (p1NAtlas A hA) (glNodeX A) k η s t
  simp only [p1nezGl, e, hY]
  rw [hX]

/-- **The glued neck function of a continuous section is continuous** on `(0, R) × ℝ`. -/
lemma p1nez_continuousOn_gl (hβ : IsCutoff β) (R ϑ : ℝ) {η : Section E2 twoSpheres}
    (hη : IsContSection p1NFold η) (k : Fin p1mcN) :
    ContinuousOn (p1nezGl hA β R ϑ η k) (Ioo 0 R ×ˢ univ) := by
  have hX := continuousOn_neckRep (p1NAtlas A hA) contMDiff_p1NFold.continuous hη (glNodeX A) k
  have hY := continuousOn_neckRep (p1NAtlas A hA) contMDiff_p1NFold.continuous hη (glNodeY A) k
  have hb : Continuous fun x : ℝ × ℝ => β (x.1 - R / 2) :=
    hβ.smooth.continuous.comp (continuous_fst.sub continuous_const)
  have hsub : Ioo 0 R ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (fun s hs => hs.1) le_rfl
  have hr : Continuous fun x : ℝ × ℝ => (R - x.1, ϑ - x.2) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hY' : ContinuousOn (fun x : ℝ × ℝ =>
      neckRep (p1NAtlas A hA) (glNodeY A) k η (R - x.1, ϑ - x.2)) (Ioo 0 R ×ˢ univ) :=
    hY.comp hr.continuousOn fun x hx => ⟨show 0 < R - x.1 by linarith [hx.1.2], mem_univ _⟩
  exact (continuousOn_const.add (hb.continuousOn.mul (hX.mono hsub))).add
    ((continuousOn_const.sub hb.continuousOn).mul hY')

/-- The node blocks of `NB v`: the constant and the plus side at `inl e₂`. -/
lemma p1nez_NB_Cv (v : (blocks A δ h0 hmono) 0) (j : Fin 2) :
    p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 v) j =
      (neckBlock (A := p1NAtlas A hA) v (glNodeX A) (p1nexCast j)).1 := by
  fin_cases j <;> rfl

lemma p1nez_NB_Uv (v : (blocks A δ h0 hmono) 0) (j : Fin 2) :
    p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 v) j =
      (neckBlock (A := p1NAtlas A hA) v (glNodeX A) (p1nexCast j)).2 := by
  fin_cases j <;> rfl

lemma p1nez_NB_Vv (v : (blocks A δ h0 hmono) 0) (j : Fin 2) :
    p1ndtVv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 v) j =
      reflH 0 0 (neckBlock (A := p1NAtlas A hA) v (glNodeY A) (p1nexCast j)).2 := by
  fin_cases j <;> rfl

/-- `(0 − (s − R), rot_{rot_ϑ t}(0))` is `(R − s, ϑ − t)` up to an integer in `t`. -/
lemma p1nez_rfT_shT (R ϑ : ℝ) (x : ℝ × ℝ) :
    ∃ m : ℤ, rfT 0 0 (Neck.shT R ϑ x) = (R - x.1, ϑ - x.2 + m) := by
  obtain ⟨k1, hk1⟩ := rot_int ϑ x.2
  obtain ⟨k2, hk2⟩ := rot_int (rot ϑ x.2) 0
  refine ⟨k2 - k1, ?_⟩
  simp only [rfT, Neck.shT]
  rw [hk2, hk1]
  push_cast
  refine Prod.ext (by ring) (by ring)

/-- **The glued representative of the node blocks is the glued neck function** of the section
they represent: for `v` representing a section `η`,
`p1ndtGl β R ϑ (NB v) j = p1nezGl β R ϑ η j` a.e. -/
theorem p1nez_gl_ae {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (R ϑ : ℝ) (j : Fin 2) :
    (fun x => p1ndtGl β δ h0 hmono R ϑ (p1nexNB δ h0 hmono 0 v) j x) =ᵐ[cyl]
      p1nezGl hA β R ϑ η (p1nexCast j) := by
  have hX := (hr.2 (glNodeX A) (p1nexCast j)).2
  have hY := (hr.2 (glNodeY A) (p1nexCast j)).2
  have hc : (neckBlock (A := p1NAtlas A hA) v (glNodeX A) (p1nexCast j)).1 =
      neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η :=
    (hr.2 (glNodeX A) (p1nexCast j)).1
  have qS := (Neck.measurePreserving_shT R ϑ).quasiMeasurePreserving
  have qRS := ((measurePreserving_rfT 0 0).comp
    (Neck.measurePreserving_shT R ϑ)).quasiMeasurePreserving
  filter_upwards [hX, qS.ae (val_reflH (m := 3) 0 0
      (neckBlock (A := p1NAtlas A hA) v (glNodeY A) (p1nexCast j)).2), qRS.ae hY] with x e1 e2 e3
  simp only [p1ndtGl, p1nezGl]
  rw [p1nez_NB_Cv hA δ h0 hmono v j, p1nez_NB_Uv hA δ h0 hmono v j,
    p1nez_NB_Vv hA δ h0 hmono v j, hc]
  erw [e1, e2]
  simp only [Function.comp] at e3
  erw [e3]
  obtain ⟨m, hmx⟩ := p1nez_rfT_shT R ϑ x
  have hp := p1nez_per_int (f := neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast j) η)
    (neckRep_add_one _ _ _ _) (R - x.1) (ϑ - x.2) m
  rw [hmx, hp]

end GlSec

/-! ## 5. The neck part of the transition, pointwise -/

section Main

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The glued representative is additive** in the node pair, almost everywhere. -/
lemma p1nez_gl_add (R ϑ : ℝ) (ξ ξ' : (p1ndtD2 δ h0 hmono) 0) (j : Fin 2) :
    (fun x => p1ndtGl β δ h0 hmono R ϑ (ξ + ξ') j x) =ᵐ[cyl]
      fun x => p1ndtGl β δ h0 hmono R ϑ ξ j x + p1ndtGl β δ h0 hmono R ϑ ξ' j x := by
  have qS := (Neck.measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [val_add_ae (p1ndtUv δ h0 hmono 0 ξ j) (p1ndtUv δ h0 hmono 0 ξ' j),
    qS.ae (val_add_ae (p1ndtVv δ h0 hmono 0 ξ j) (p1ndtVv δ h0 hmono 0 ξ' j))] with x e1 e2
  simp only [p1ndtGl]
  rw [p1ndt_Cv_add, p1ndt_Uv_add, p1ndt_Vv_add, e1]
  erw [e2]
  simp only [Pi.add_apply]
  ring

/-- **The neck part of the transition, almost everywhere, for blocks of a section.**  Let
`p = (a′, v)` lie in the domain of the neck data, `a′ ≠ 0`, `ψ` the shifted neck map
`N₊(p, · + h)` read on `ℝ²`; let `x ∈ blocks` represent a section `η`, let the background node
pair `b₀` have glued representatives equal a.e. on `(0, R(b(p))) × S¹` to `1`-periodic functions
`B_j`, and let `η_o` solve the equations of the parameter `α = α_h(a′)`, the target parameter
`b(p)`, the embedding `ψ̄` and the input `[Ξ(b(p), NB x + b₀)]_k`.  Then every representative `V`
of `⊕_α η_o` is `G(⊕_{b(p)}(η) ∘ ψ + B ∘ ψ)_k` a.e. on `(0, R(α)) × S¹`, with
`⊕ = p1nezGl` the glued neck function of `η`. -/
theorem p1nez_neck_ae (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {η : Section E2 twoSpheres}
    {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
    (b₀ : (p1ndtD2 δ h0 hmono) 0) {B : Fin 2 → ℝ × ℝ → ℝ}
    (hBp : ∀ j s t, B j (s, t + 1) = B j (s, t))
    (hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) →
      p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p)) b₀ j y = B j y)
    (k : Fin 2) {fm : ℝ × ℝ → ℝ × ℝ} {ηo : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)
    {Vo : H (3 + 0) (hdm 0)}
    (hVo : qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
      (Phi δ h0 hmono hγ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
        (glTwist (h257_α h p.1)) 0 ηo).1) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      (vl Vo) y = G (fun j =>
        p1nezGl hA β (glLength (b p)) (glTwist (b p)) η (p1nexCast j)
            (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y) +
          B j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y)) k := by
  set Gin : Fin 2 → ℝ × ℝ → ℝ := fun j y =>
    p1nezGl hA β (glLength (b p)) (glTwist (b p)) η (p1nexCast j) y + B j y with hGin
  have hGp : ∀ j s t, Gin j (s, t + 1) = Gin j (s, t) := fun j s t => by
    simp only [hGin, p1nez_gl_per, hBp]
  -- the input relation on `(0, R(b(p))) × S¹`
  have hIn : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) →
      p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p))
        (p1nexNB δ h0 hmono 0 x + b₀) j y = Gin j y := fun j => by
    filter_upwards [p1nez_gl_add δ h0 hmono (β := β) (glLength (b p)) (glTwist (b p))
        (p1nexNB δ h0 hmono 0 x) b₀ j,
      p1nez_gl_ae hA δ h0 hmono hr (β := β) (glLength (b p)) (glTwist (b p)) j, hB j]
      with y e1 e2 e3 hy
    rw [e1, e2, e3 hy]
  have hC := fun j => p1ney_comp_strip Hy hp ha (hIn j)
  obtain ⟨hN, -⟩ := p1ney_neck_comp hG hβ hγ δ h0 hmono hW Hy hp ha
    (p1nexNB δ h0 hmono 0 x + b₀) k hS
  filter_upwards [hN Vo hVo, hC 0, hC 1] with y e1 e2 e3 hy
  rw [e1 hy, p1ney_cylMap_eq]
  have e2' := e2 hy
  have e3' := e3 hy
  rw [p1ney_cylMap_eq] at e2' e3'
  have hf : (fun j => p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p))
      (p1nexNB δ h0 hmono 0 x + b₀) j (c51_bar (p1neyRe fun z => p1ncLfNp k1 k2 dp p (z + h)) y))
      = fun j => Gin j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y) := by
    funext j
    rw [← p1nez_bar_per (hGp j)]
    fin_cases j
    · exact e2'
    · exact e3'
  rw [hf]

/-- **The neck part of the transition, pointwise.**  Under the hypotheses of `p1nez_neck_ae`,
with `η` continuous and the `B_j` continuous on `(0, R(b(p))) × ℝ`: if a representative of
`⊕_α η_o` is a.e. equal on `(0, R(α)) × S¹` to a function `F` continuous and `1`-periodic on
`(0, R(α)) × ℝ`, then at every point of `(0, R(α)) × ℝ`
`F = G(⊕_{b(p)}(η) ∘ ψ + B ∘ ψ)_k`. -/
theorem p1nez_neck_pt (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {η : Section E2 twoSpheres}
    (hη : IsContSection p1NFold η) {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
    (b₀ : (p1ndtD2 δ h0 hmono) 0) {B : Fin 2 → ℝ × ℝ → ℝ}
    (hBc : ∀ j, ContinuousOn (B j) (Ioo 0 (glLength (b p)) ×ˢ univ))
    (hBp : ∀ j s t, B j (s, t + 1) = B j (s, t))
    (hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) →
      p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p)) b₀ j y = B j y)
    (k : Fin 2) {fm : ℝ × ℝ → ℝ × ℝ} {ηo : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)
    {Vo : H (3 + 0) (hdm 0)}
    (hVo : qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
      (Phi δ h0 hmono hγ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
        (glTwist (h257_α h p.1)) 0 ηo).1)
    {F : ℝ × ℝ → ℝ} (hFc : ContinuousOn F (Ioo 0 (glLength (h257_α h p.1)) ×ˢ univ))
    (hFp : ∀ s t, F (s, t + 1) = F (s, t))
    (hF : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (h257_α h p.1)) → (vl Vo) y = F y) :
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 (glLength (h257_α h p.1)) →
      F y = G (fun j =>
        p1nezGl hA β (glLength (b p)) (glTwist (b p)) η (p1nexCast j)
            (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y) +
          B j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y)) k := by
  set Gin : Fin 2 → ℝ × ℝ → ℝ := fun j y =>
    p1nezGl hA β (glLength (b p)) (glTwist (b p)) η (p1nexCast j) y + B j y with hGin
  have hGc : ∀ j, ContinuousOn (Gin j) (Ioo 0 (glLength (b p)) ×ˢ univ) := fun j =>
    (p1nez_continuousOn_gl hA hβ _ _ hη _).add (hBc j)
  have hGp : ∀ j s t, Gin j (s, t + 1) = Gin j (s, t) := fun j s t => by
    simp only [hGin, p1nez_gl_per, hBp]
  obtain ⟨hgc, hgp⟩ := p1nez_comp_cont Hy hp ha hGc hGp hG.continuous k
  refine p1nez_eq_of_ae hFc hgc hFp hgp ?_
  filter_upwards [p1nez_neck_ae hG hβ hγ δ h0 hmono hW hA Hy hp ha hr b₀ hBp hB k hS hVo, hF]
    with y e1 e2 hy
  rw [← e2 hy, e1 hy]

end Main

/-! ## 6. Witness -/

section Witness

/-- The glued representative of the node pair `0` vanishes a.e. -/
lemma p1nez_gl_zero (β : ℝ → ℝ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (R ϑ : ℝ)
    (j : Fin 2) :
    ∀ᵐ y ∂cyl, p1ndtGl β δ h0 hmono R ϑ 0 j y = (0 : Fin 2 → ℝ × ℝ → ℝ) j y := by
  have qS := (Neck.measurePreserving_shT R ϑ).quasiMeasurePreserving
  have hC : p1ndtCv δ h0 hmono 0 (0 : (p1ndtD2 δ h0 hmono) 0) j = 0 := by fin_cases j <;> rfl
  have hU : p1ndtUv δ h0 hmono 0 (0 : (p1ndtD2 δ h0 hmono) 0) j = 0 := by fin_cases j <;> rfl
  have hV : p1ndtVv δ h0 hmono 0 (0 : (p1ndtD2 δ h0 hmono) 0) j = 0 := by fin_cases j <;> rfl
  filter_upwards [val_zero_ae (k := 3 + 0) (hd := δ_nonneg δ h0 hmono 0),
    qS.ae (val_zero_ae (k := 3 + 0) (hd := δ_nonneg δ h0 hmono 0))] with y e1 e2
  simp only [p1ndtGl, hC, hU, hV]
  erw [e1, e2]
  simp

/-- **The hypotheses of `p1nez_neck_pt` are satisfiable**: the nodal weights, standard cut-offs,
the Möbius change for `c′ = c`, an atlas with standard necks (`GWMemoir.p1n_exists_atlas`) with
dense smooth sections, `z₀ = i`, `Z = i` on the unit disc of `ℂ`, a point `p` with `a′ ≠ 0`, the
section `η = 0` with blocks `x = 0`, the background `b₀ = 0` with `B = 0`, the neck part `η_o`
of Theorem 2.57, a representative `V` of `⊕_α η_o`, and `F` the function of the conclusion,
continuous, `1`-periodic, and a.e. equal to `V` on `(0, R(α)) × S¹`. -/
theorem p1nez_neck_pt_witness (c : p1Conf3) (k : Fin 2) :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), ∃ hA : IsStdNeck A,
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
  obtain ⟨A, hA, -⟩ := p1n_exists_atlas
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
  exact ⟨A, hA, h, ρ, hρ, hIB, M, h₁, ε, Hy, p, hp, ha, isContSection_zero, hr, hB, fm, ηo, hS,
    Vo, hVo, _, hgc, hgp, hae⟩

end Witness

end GWMemoir
