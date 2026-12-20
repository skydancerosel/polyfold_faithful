import GWMemoir.P1NN79

/-!
# The neck part of the transition between two ghost-bubble charts, in the chart at `e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map),
§3.1 (Definition 3.9), Theorem 2.57 and Lemmas 3.14–3.17 (transitions between ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.p1nf2_neck_gl` states the neck part of the transition through the glued neck functions
of the two sections.  With `GWMemoir.p1nez_gl_chart` on both sides it becomes an identity of the
glued maps of the two charts, read in the chart `φ` of `S²` at `e₂`, in the coordinates
`y = χ⁻¹(e^{−2π(s + 1 + it)})` of the necks:

  `φ(⊕_{a′} exp_{u₀}(η′)(χ⁻¹ E(s + h + 1, t)))_k = G(φ(⊕_{b} exp_{u₀}(η)(χ⁻¹ E(ψ(s, t) + 1))))_k`

on the central part `S < s < R(α) − S` (`S ≥ 1`), `b = b(p)`, `ψ` the shifted neck map.

* `p1nf2Bg`: the reading `φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k` of the centre in the neck;
  `p1nf2_continuous_bg`, `p1nf2_bg_per`;
* `p1nf2BgGl`: `β(s − R/2) β₀(s) φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k` (`β₀` the smooth transition of the
  neck representatives), the glued function of the main-sphere reading of the centre;
  `p1nf2_continuous_bgGl`, `p1nf2_bgGl_per`, `p1nf2_bgGl_eq` (it is `β(s − R/2) p1nf2Bg` on
  `s ≥ 1`);
* **`p1nf2_re_bounds`**: for `S ≥ 1`, the shifted neck map sends `(S, R(α) − S) × ℝ` into
  `[1, R(b) − 1] × ℝ`;
* **`p1nf2_neck_chart`**: the identity above.

Witness: `p1nf2_neck_chart_bg_witness` (the background function `B_j = p1nf2BgGl` is continuous,
`1`-periodic and of the required form on `[1, R − 1]`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The reading of the centre in the neck -/

section Bg

/-- **The reading of the centre in the neck**: `φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k`. -/
def p1nf2Bg (k : Fin p1mcN) (x : ℝ × ℝ) : ℝ :=
  crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))))

lemma p1nf2_continuous_bg (k : Fin p1mcN) : Continuous (p1nf2Bg k) := by
  have hp : Continuous fun x : ℝ × ℝ => nodeU_chart.symm (expPolar (x.1 + 1, x.2)) :=
    nodeU_continuous_chart_symm.comp
      (continuous_expPolar.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hφ : Continuous fun x : ℝ × ℝ =>
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous hp
      fun x => p1ns_mem_source (nodeSa_chi_symm_ne _)
  exact (crd k).continuous_of_finiteDimensional.comp hφ

lemma p1nf2_bg_per (k : Fin p1mcN) (s t : ℝ) : p1nf2Bg k (s, t + 1) = p1nf2Bg k (s, t) := by
  simp only [p1nf2Bg, expPolar_add_one]

variable {β : ℝ → ℝ}

variable (β) in
/-- **The glued function of the main-sphere reading of the centre**:
`β(s − R/2) β₀(s) φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k`. -/
def p1nf2BgGl (R : ℝ) (k : Fin p1mcN) (x : ℝ × ℝ) : ℝ :=
  β (x.1 - R / 2) * (Real.smoothTransition x.1 * p1nf2Bg k x)

lemma p1nf2_continuous_bgGl (hβ : IsCutoff β) (R : ℝ) (k : Fin p1mcN) :
    Continuous (p1nf2BgGl β R k) :=
  (hβ.smooth.continuous.comp (continuous_fst.sub continuous_const)).mul
    ((Real.smoothTransition.continuous.comp continuous_fst).mul (p1nf2_continuous_bg k))

lemma p1nf2_bgGl_per (R : ℝ) (k : Fin p1mcN) (s t : ℝ) :
    p1nf2BgGl β R k (s, t + 1) = p1nf2BgGl β R k (s, t) := by
  simp only [p1nf2BgGl, p1nf2_bg_per]

lemma p1nf2_bgGl_eq (R : ℝ) (k : Fin p1mcN) {x : ℝ × ℝ} (hx : 1 ≤ x.1) :
    p1nf2BgGl β R k x = β (x.1 - R / 2) * p1nf2Bg k x := by
  rw [p1nf2BgGl, Real.smoothTransition.one_of_one_le hx, one_mul]

end Bg

/-! ## 2. The range of the shifted neck map on the central part -/

section Range

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- **The shifted neck map on the central part**: for `S ≥ 1` and `S < s < R(α_h(a′)) − S`,
`ψ(s, t) = N₊(p, s + it + h)` has real part in `[1, R(b(p)) − 1]`. -/
lemma p1nf2_re_bounds (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {S : ℝ} (hS1 : 1 ≤ S) {y : ℝ × ℝ}
    (hy : y.1 ∈ Ioo S (glLength (h257_α h p.1) - S)) :
    1 ≤ (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 ∧
      (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 ≤ glLength (b p) - 1 := by
  obtain ⟨hRl, -⟩ := p1nf2_len Hy hp ha
  set z : ℂ := (y.1 : ℂ) + (y.2 : ℂ) * Complex.I + (h : ℂ) with hz
  have hzre : z.re = y.1 + h := by simp [hz]
  have hzs : z ∈ h257_stripP h p.1 := ⟨by rw [hzre]; linarith [hy.1],
    Or.inr (by rw [hzre, hRl]; linarith [hy.2])⟩
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small Hy hp hzs
  have hre := p1nc_lf_Np_re (k1 := k1) (k2 := k2) (dp := dp) (p := p) (w := z) (by linarith)
    (by linarith)
  have hdp := p1nc_lf_re_le (Hy.dp_le p hp)
  have hdm := p1nc_lf_re_le (Hy.dm_le p hp)
  have hbig := Hy.big
  have hM := Hy.M_nonneg
  have hb := p1nc_lf_len_b Hy hp ha
  rw [Complex.sub_re] at hb
  rw [abs_le] at hre hdp hdm
  have e : (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 =
      (p1ncLfNp k1 k2 dp p z).re := rfl
  rw [e, hb, hRl]
  rw [hzre] at hre
  constructor
  · linarith [hy.1]
  · linarith [hy.2]

end Range

/-! ## 3. The neck identity in the chart at `e₂` -/

section Main

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {L : LocalAddition E2 S2} {ρ d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The neck part of the transition in the chart at `e₂`.**  Under the hypotheses of
`p1nf2_neck_gl` with the target background `B_t = p1nf2Bg k` (the reading of the centre), an atlas
with standard necks starting at `s₀ = 1`, a local addition affine on `‖φ‖ < ρ`, `ρ ≥ 1`, the
readings `ζ`, `ζ′` of the source and target sections (`P1NGluNeck`), matching values, `S ≥ 1`, and
the source background `B_j = β(s − R(b)/2) φ(χ⁻¹(e^{−2π(s + 1 + it)}))_j` on `[1, R(b) − 1]`:
for `S < s < R(α) − S`,

  `φ(⊕_{a′} exp_{u₀}(η′)(χ⁻¹ E(s + h + 1, t)))_k = G(φ(⊕_{b} exp_{u₀}(η)(χ⁻¹ E(ψ(s, t) + 1))))_k`.
-/
theorem p1nf2_neck_chart (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {η : Section E2 twoSpheres}
    (hη : IsContSection p1NFold η) {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
    (b₀ : (p1ndtD2 δ h0 hmono) 0) {B : Fin 2 → ℝ × ℝ → ℝ}
    (hBc : ∀ j, ContinuousOn (B j) (Ioo 0 (glLength (b p)) ×ˢ univ))
    (hBp : ∀ j s t, B j (s, t + 1) = B j (s, t))
    (hB : ∀ j, ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (b p)) →
      p1ndtGl β δ h0 hmono (glLength (b p)) (glTwist (b p)) b₀ j y = B j y)
    (hBeq : ∀ j (y : ℝ × ℝ), 1 ≤ y.1 → y.1 ≤ glLength (b p) - 1 →
      B j y = β (y.1 - glLength (b p) / 2) * p1nf2Bg (p1nexCast j) y)
    (k : Fin 2) {fm : ℝ × ℝ → ℝ × ℝ} {ηo : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hγ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)
    {Vo : H (3 + 0) (hdm 0)}
    (hVo : qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
      (Phi δ h0 hmono hγ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
        (glTwist (h257_α h p.1)) 0 ηo).1)
    {η' : Section E2 twoSpheres} (hη' : IsContSection p1NFold η')
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) {S : ℝ} (hS1 : 1 ≤ S)
    (hc : neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' = ηo.1)
    (hX : ∀ᵐ y ∂cyl, S < y.1 → (vl u) y =
      neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' (y.1 + h, y.2) +
        p1nf2Bg (p1nexCast k) (y.1 + h, y.2))
    (hY : ∀ᵐ y ∂cyl, y.1 < -S → (vl v) y =
      neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) η' (h - y.1, -y.2))
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (hL : P1NAffine L ρ)
    (hρ : 1 ≤ ρ) {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck ρ d η ζ)
    (hm : IsMatchingSection twoSpheres η) (hN' : P1NGluNeck ρ d' η' ζ')
    (hm' : IsMatchingSection twoSpheres η')
    {s : ℝ} (hs : s ∈ Ioo S (glLength (h257_α h p.1) - S)) (t : ℝ) :
    crd (p1nexCast k) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (p1NGl γ p.1 (p1NPre L η') (nodeU_chart.symm (expPolar (s + h + 1, t))))) =
      G (fun j => crd (p1nexCast j) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (p1NGl β (b p) (p1NPre L η) (nodeU_chart.symm (expPolar
          ((p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1 + 1,
            (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)))))) k := by
  have hh : 0 < h := Hy.h_pos
  obtain ⟨hRl, -⟩ := p1nf2_len Hy hp ha
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have key := p1nf2_neck_gl hG hβ hγ δ h0 hmono hW hA Hy hp ha hη hr b₀ hBc hBp hB k hS hVo hη'
    hu hv hS0 (p1nf2_continuous_bg (p1nexCast k)).continuousOn (p1nf2_bg_per (p1nexCast k)) hc
    hX hY hs t
  -- the target side
  have h1 : 1 ≤ s + h := by linarith [hs.1]
  have h2 : s + h ≤ glLength p.1 - 1 := by rw [hRl]; linarith [hs.2]
  have eT := p1nez_gl_chart hA hs0X hs0Y hL hρ hN' hm' γ (t := t) h1 h2 (p1nexCast k)
  have eb : s + h - glLength p.1 / 2 = s - glLength (h257_α h p.1) / 2 := by rw [hRl]; ring
  rw [eb] at eT
  rw [eT]
  have eBt : p1nf2Bg (p1nexCast k) (s + h, t) =
      crd (p1nexCast k) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (nodeU_chart.symm (expPolar (s + h + 1, t)))) := rfl
  rw [← eBt, add_comm, key]
  -- the source side
  obtain ⟨r1, r2⟩ := p1nf2_re_bounds Hy hp ha hS1 (y := (s, t)) hs
  congr 1
  funext j
  rw [hBeq j _ r1 r2, p1nez_gl_chart hA hs0X hs0Y hL hρ hN hm β r1 r2 (p1nexCast j)]
  simp only [p1nf2Bg]
  ring

end Main

/-! ## 4. Witness -/

/-- **The background hypotheses of `p1nf2_neck_chart` are satisfiable by the glued function of
the main-sphere reading of the centre**: `B_j = p1nf2BgGl β R(b) j` is continuous, `1`-periodic
and equal to `β(s − R/2) φ(χ⁻¹(e^{−2π(s + 1 + it)}))_j` on `s ≥ 1`. -/
theorem p1nf2_neck_chart_bg_witness {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℝ) :
    ∃ B : Fin 2 → ℝ × ℝ → ℝ, (∀ j, ContinuousOn (B j) (Ioo 0 R ×ˢ univ)) ∧
      (∀ j s t, B j (s, t + 1) = B j (s, t)) ∧
      ∀ j (y : ℝ × ℝ), 1 ≤ y.1 → y.1 ≤ R - 1 →
        B j y = β (y.1 - R / 2) * p1nf2Bg (p1nexCast j) y :=
  ⟨fun j => p1nf2BgGl β R (p1nexCast j), fun _ => (p1nf2_continuous_bgGl hβ R _).continuousOn,
    fun _ s t => p1nf2_bgGl_per R _ s t, fun _ _ hy _ => p1nf2_bgGl_eq R _ hy⟩

end GWMemoir
