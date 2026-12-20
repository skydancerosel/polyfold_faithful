import GWMemoir.P1NN77

/-!
# The neck part of the transition between two ghost-bubble charts, read in the target chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the glued map
`⊕_a(c, [u], [v]) = c + β_a u + (1 − β_a) v(· − R, · − ϑ)`), §2.6, Theorem 2.57, and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.p1nez_neck_pt` gives the neck part of the transition pointwise for a continuous
function `F` that represents the glued part `⊕_α η_o` of the output node pair on the whole strip
`(0, R(α)) × S¹`, `α = α_h(a′)`.  The output is read in the target chart (parameter `a′`,
`R(a′) = R(α) + 2h`) on the central part of the neck, where the section of the target chart has
neck representatives given by `η_o` shifted by `h`.  Here:

* **`p1nf2_neck_pt_sub`**: the pointwise identity of `p1nez_neck_pt` for `F` given only on a
  sub-strip `(a₁, b₁) × ℝ ⊆ (0, R(α)) × ℝ`;
* **`p1nf2_phi_ae`**: every representative of `⊕_R(c, [u], [v])` is
  `c + β(s − R/2) u + (1 − β(s − R/2)) v(shT R ϑ ·)` a.e. on `(0, R) × S¹`;
* `p1nf2Gl`: the glued function `c + β(s − R/2) U⁺(s, t) + (1 − β(s − R/2)) U⁻(s − R, t − ϑ)` of
  two functions; `p1nf2_continuousOn_gl`, `p1nf2_gl_per`;
* **`p1nf2_phi_gl_ae`**: if `u = U⁺` a.e. on `s > S` and `v = U⁻` a.e. on `s < −S`, then every
  representative of `⊕_R(c, [u], [v])` is `p1nf2Gl β R ϑ c U⁺ U⁻` a.e. on `(S, R − S) × S¹`;
* `p1nf2_len`: `R(a′) = R(α_h(a′)) + 2h` and `ϑ(a′) = ϑ(α_h(a′))` on the domain of the neck data;
* **`p1nf2_gl_chart_shift`**: the glued map of the target chart at
  `χ⁻¹(e^{−2π(s + h + 1 + it)})`, read in the chart at `e₂`, is `p1nf2Gl β R ϑ c U⁺ U⁻ (s, t)`
  when the target section has nodal value `c` and neck representatives
  `w_x(s, t) = U⁺(s − h, t) − φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k`, `w_y(s, t) = U⁻(h − s, −t)` on
  `s ≥ S` (the main-sphere reading of the centre is the background of the plus side);
* **`p1nf2_neck_gl`**: the neck identity of `p1nez_neck_pt` through the glued neck function of
  the section `η′` of the target chart:
  `⊕_{a′}(η′)(s + h, t) + γ(s − R(α)/2) B_t(s + h, t) = G(Gin ∘ ψ)_k(s, t)` when the neck
  representatives of `η′`, shifted by `h`, represent `η_o` on `|s| > S` up to a background `B_t`
  on the plus side.

Witnesses: `p1nf2_phi_gl_ae_witness`, `p1nf2_gl_chart_shift_witness`; for `(a₁, b₁) = (0, R(α))`
the hypotheses of `p1nf2_neck_pt_sub` are those of `GWMemoir.p1nez_neck_pt`
(`p1nez_neck_pt_witness`); the hypotheses of `p1nf2_neck_gl` on `η′` are met for every `η_o`
by the splice of `GWMemoir.P1NN79` (`p1nf2_neck_gl_hyp`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. The pointwise identity on a sub-strip -/

section Sub

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The neck part of the transition, pointwise on a sub-strip.**  Under the hypotheses of
`p1nez_neck_pt`, for `(a₁, b₁) ⊆ (0, R(α))` and `F` continuous and `1`-periodic on `(a₁, b₁) × ℝ`
and a.e. equal there to a representative of `⊕_α η_o`: at every point of `(a₁, b₁) × ℝ`,
`F = G(⊕_{b(p)}(η) ∘ ψ + B ∘ ψ)_k`. -/
theorem p1nf2_neck_pt_sub (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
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
    {a₁ b₁ : ℝ} (hab : Ioo a₁ b₁ ⊆ Ioo 0 (glLength (h257_α h p.1)))
    {F : ℝ × ℝ → ℝ} (hFc : ContinuousOn F (Ioo a₁ b₁ ×ˢ univ))
    (hFp : ∀ s t, F (s, t + 1) = F (s, t))
    (hF : ∀ᵐ y ∂cyl, y.1 ∈ Ioo a₁ b₁ → (vl Vo) y = F y) :
    ∀ y : ℝ × ℝ, y.1 ∈ Ioo a₁ b₁ →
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
  refine p1nez_eq_of_ae hFc (hgc.mono (prod_mono hab le_rfl)) hFp hgp ?_
  filter_upwards [p1nez_neck_ae hG hβ hγ δ h0 hmono hW hA Hy hp ha hr b₀ hBp hB k hS hVo, hF]
    with y e1 e2 hy
  rw [← e2 hy, e1 (hab hy)]

end Sub

/-! ## 2. The glued part of a node pair through continuous representatives -/

section Glued

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The glued part of a node pair on representatives**: for `[u] = η⁺`, `[v] = η⁻`, every
representative of `⊕_R η` is `c + β(s − R/2) u + (1 − β(s − R/2)) v(shT R ϑ ·)` a.e. on
`(0, R) × S¹`. -/
theorem p1nf2_phi_ae (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)
    (ηo : (scPair δ h0 hmono) 0) {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) {Vo : H (3 + 0) (hdm 0)}
    (hVo : qZ δ h0 hmono (R := R) 0 Vo = (Phi δ h0 hmono hβ hR2 ϑ 0 ηo).1) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 R →
      (vl Vo) x = ηo.1 + β (x.1 - R / 2) * (vl u) x +
        (1 - β (x.1 - R / 2)) * (vl v) (Neck.shT R ϑ x) := by
  have hrep := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 ϑ ηo.1 u v
  have e : ((ηo.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) : (scPair δ h0 hmono) 0) = ηo := by
    rw [hu, hv]; exact rfl
  rw [e] at hrep
  have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
    (I := Ioo 0 R) (hI := measurableSet_Ioo) (m := 0) (hVo.trans hrep)
  have hg := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ R R ϑ ηo.1 u v
  filter_upwards [eU, hg] with x x1 x2 hx
  rw [x1 hx, x2, chiZ_one ⟨hx.1.le, hx.2.le⟩, βa, mul_one]

variable (β) in
/-- **The glued function of two functions** `U⁺`, `U⁻` with constant `c` and gluing parameters
`(R, ϑ)`: `c + β(s − R/2) U⁺(s, t) + (1 − β(s − R/2)) U⁻(s − R, t − ϑ)`. -/
def p1nf2Gl (R ϑ c : ℝ) (Up Um : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  c + β (x.1 - R / 2) * Up x + (1 - β (x.1 - R / 2)) * Um (x.1 - R, x.2 - ϑ)

/-- The glued function of two `1`-periodic functions is `1`-periodic. -/
lemma p1nf2_gl_per (R ϑ c : ℝ) {Up Um : ℝ × ℝ → ℝ} (hUp : ∀ s t, Up (s, t + 1) = Up (s, t))
    (hUm : ∀ s t, Um (s, t + 1) = Um (s, t)) (s t : ℝ) :
    p1nf2Gl β R ϑ c Up Um (s, t + 1) = p1nf2Gl β R ϑ c Up Um (s, t) := by
  have e : t + 1 - ϑ = t - ϑ + 1 := by ring
  simp only [p1nf2Gl, hUp, e, hUm]

/-- The glued function is continuous on `(S, R − S) × ℝ` for `U⁺` continuous on `s > S` and
`U⁻` continuous on `s < −S`. -/
lemma p1nf2_continuousOn_gl (hβ : IsCutoff β) (R ϑ c : ℝ) {S : ℝ} {Up Um : ℝ × ℝ → ℝ}
    (hUp : ContinuousOn Up (Ioi S ×ˢ univ)) (hUm : ContinuousOn Um (Iio (-S) ×ˢ univ)) :
    ContinuousOn (p1nf2Gl β R ϑ c Up Um) (Ioo S (R - S) ×ˢ univ) := by
  have hb : Continuous fun x : ℝ × ℝ => β (x.1 - R / 2) :=
    hβ.smooth.continuous.comp (continuous_fst.sub continuous_const)
  have hsub : Ioo S (R - S) ×ˢ (univ : Set ℝ) ⊆ Ioi S ×ˢ univ :=
    prod_mono (fun s hs => hs.1) le_rfl
  have hr : Continuous fun x : ℝ × ℝ => (x.1 - R, x.2 - ϑ) :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
  have hUm' : ContinuousOn (fun x : ℝ × ℝ => Um (x.1 - R, x.2 - ϑ)) (Ioo S (R - S) ×ˢ univ) :=
    hUm.comp hr.continuousOn fun x hx => ⟨show x.1 - R < -S by linarith [hx.1.2], mem_univ _⟩
  exact (continuousOn_const.add (hb.continuousOn.mul (hUp.mono hsub))).add
    ((continuousOn_const.sub hb.continuousOn).mul hUm')

/-- **The glued part through continuous representatives**: if `u = U⁺` a.e. on `s > S` and
`v = U⁻` a.e. on `s < −S`, `U⁻` `1`-periodic, `0 ≤ S`, then every representative of
`⊕_R(c, [u], [v])` is `p1nf2Gl β R ϑ c U⁺ U⁻` a.e. on `(S, R − S) × S¹`. -/
theorem p1nf2_phi_gl_ae (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)
    (ηo : (scPair δ h0 hmono) 0) {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) {Vo : H (3 + 0) (hdm 0)}
    (hVo : qZ δ h0 hmono (R := R) 0 Vo = (Phi δ h0 hmono hβ hR2 ϑ 0 ηo).1)
    {S : ℝ} (hS : 0 ≤ S) {Up Um : ℝ × ℝ → ℝ}
    (hUp : ∀ᵐ x ∂cyl, S < x.1 → (vl u) x = Up x)
    (hUm : ∀ᵐ x ∂cyl, x.1 < -S → (vl v) x = Um x)
    (hUmp : ∀ s t, Um (s, t + 1) = Um (s, t)) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo S (R - S) → (vl Vo) x = p1nf2Gl β R ϑ ηo.1 Up Um x := by
  have qS := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [p1nf2_phi_ae hβ hR2 ϑ ηo hu hv hVo, hUp, qS.ae hUm] with x e1 e2 e3 hx
  have hx0 : x.1 ∈ Ioo 0 R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsh : (Neck.shT R ϑ x).1 < -S := by
    change x.1 - R < -S
    linarith [hx.2]
  rw [e1 hx0, e2 hx.1, e3 hsh, p1nf2Gl]
  obtain ⟨m, hm⟩ := rot_int ϑ x.2
  have hper := p1nez_per_int hUmp (x.1 - R) (x.2 - ϑ) m
  change _ + _ * Um (x.1 - R, rot ϑ x.2) = _
  rw [hm, hper]

end Glued

/-! ## 3. The parameter of the target chart -/

section Len

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- **`R(a′) = R(α_h(a′)) + 2h` and `ϑ(a′) = ϑ(α_h(a′))`** on the domain of the neck data,
`a′ ≠ 0`. -/
lemma p1nf2_len (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) :
    glLength p.1 = glLength (h257_α h p.1) + 2 * h ∧ glTwist p.1 = glTwist (h257_α h p.1) := by
  have hok : h257_Ok h p.1 := h257_ok_of_le Hy.h_pos.le (hp.1.le.trans Hy.ε_le)
  refine ⟨?_, (h257_twist_α hok).symm⟩
  rw [h257_len_α hok ha]
  ring

end Len

/-! ## 4. The glued map of the target chart on the central part of the neck -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}

/-- **The glued map of the target chart, shifted by `h`**: let the section `η` have nodal value
`c` and, on `s ≥ S` (`S ≥ 1`), neck representatives
`w_x(s, t) = U⁺(s − h, t) − φ(χ⁻¹(e^{−2π(s + 1 + it)}))_k` at `inl e₂` and
`w_y(s, t) = U⁻(h − s, −t)` at `inr e₂`.  For `R(a) = R + 2h`, `ϑ(a) = ϑ` and
`S ≤ s + h ≤ R(a) − S`, at `y = χ⁻¹(e^{−2π(s + h + 1 + it)})`:
`φ(⊕_a exp_{u₀}(η)(y))_k = c + β(s − R/2) U⁺(s, t) + (1 − β(s − R/2)) U⁻(s − R, t − ϑ)`. -/
theorem p1nf2_gl_chart_shift (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hL : P1NAffine L ρ) (hρ : 1 ≤ ρ) (hN : P1NGluNeck ρ d η ζ)
    (hm : IsMatchingSection twoSpheres η) (β : ℝ → ℝ) {a : ℂ} {h R ϑ S : ℝ} (hS1 : 1 ≤ S)
    (hR : glLength a = R + 2 * h) (hϑ : glTwist a = ϑ) (k : Fin p1mcN) {c : ℝ}
    {Up Um : ℝ × ℝ → ℝ} (hc : neckConst (p1NAtlas A hA) (glNodeX A) k η = c)
    (hX : ∀ s t, S ≤ s → neckRep (p1NAtlas A hA) (glNodeX A) k η (s, t) =
      Up (s - h, t) -
        crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (s + 1, t)))))
    (hY : ∀ s t, S ≤ s → neckRep (p1NAtlas A hA) (glNodeY A) k η (s, t) = Um (h - s, -t))
    {s t : ℝ} (hs : S ≤ s + h) (hsR : s + h ≤ glLength a - S) :
    crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
        (p1NGl β a (p1NPre L η) (nodeU_chart.symm (expPolar (s + h + 1, t))))) =
      p1nf2Gl β R ϑ c Up Um (s, t) := by
  have h1 : 1 ≤ s + h := hS1.trans hs
  have h2 : s + h ≤ glLength a - 1 := hsR.trans (by linarith)
  rw [p1nez_gl_chart hA hs0X hs0Y hL hρ hN hm β h1 h2 k]
  have eX := hX (s + h) t hs
  have eY := hY (glLength a - (s + h)) (glTwist a - t) (by linarith)
  have eb : s + h - glLength a / 2 = s - R / 2 := by rw [hR]; ring
  have eUp : s + h - h = s := by ring
  have eUm : h - (glLength a - (s + h)) = s - R := by rw [hR]; ring
  have eUt : -(glTwist a - t) = t - ϑ := by rw [hϑ]; ring
  simp only [p1nezGl, hc, eX, eY, eb, eUp, eUm, eUt, p1nf2Gl]
  ring

end Chart

/-! ## 5. The neck identity through the section of the target chart -/

section Target

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β γ : ℝ → ℝ} (hβ : IsCutoff β)
  (hγ : IsCutoff γ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The neck part of the transition through the section of the target chart.**  Under the
hypotheses of `p1nez_neck_pt` (without `F`), let `η′` be a continuous section with nodal value
`c(η_o)` (coordinate `k`) whose neck representatives, shifted by `h`, represent `η_o` on
`|s| > S` up to a background `B_t` on the plus side: for representatives `u`, `v` of `η_o^±`,
`u(s, t) = w_x(s + h, t) + B_t(s + h, t)` a.e. on `s > S` and `v(s, t) = w_y(h − s, −t)` a.e. on
`s < −S`.  Then on the central part `S < s < R(α) − S` of the strip, with `R(a′) = R(α) + 2h`,

  `⊕_{a′}(η′)(s + h, t) + γ(s − R(α)/2) B_t(s + h, t) = G(⊕_{b(p)}(η) ∘ ψ + B ∘ ψ)_k(s, t)`,

`⊕_{a′}(η′) = p1nezGl γ R(a′) ϑ(a′) η′` the glued neck function of `η′`. -/
theorem p1nf2_neck_gl (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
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
    {η' : Section E2 twoSpheres} (hη' : IsContSection p1NFold η')
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) {S : ℝ} (hS0 : 0 ≤ S) {Bt : ℝ × ℝ → ℝ}
    (hBtc : ContinuousOn Bt (Ioi 0 ×ˢ univ)) (hBtp : ∀ s t, Bt (s, t + 1) = Bt (s, t))
    (hc : neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' = ηo.1)
    (hX : ∀ᵐ y ∂cyl, S < y.1 → (vl u) y =
      neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' (y.1 + h, y.2) + Bt (y.1 + h, y.2))
    (hY : ∀ᵐ y ∂cyl, y.1 < -S → (vl v) y =
      neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) η' (h - y.1, -y.2))
    {s : ℝ} (hs : s ∈ Ioo S (glLength (h257_α h p.1) - S)) (t : ℝ) :
    p1nezGl hA γ (glLength p.1) (glTwist p.1) η' (p1nexCast k) (s + h, t) +
        γ (s - glLength (h257_α h p.1) / 2) * Bt (s + h, t) =
      G (fun j => p1nezGl hA β (glLength (b p)) (glTwist (b p)) η (p1nexCast j)
          (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)) +
        B j (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t))) k := by
  have hh : 0 < h := Hy.h_pos
  obtain ⟨hRl, hϑl⟩ := p1nf2_len Hy hp ha
  set Rα := glLength (h257_α h p.1) with hRα
  set ϑα := glTwist (h257_α h p.1) with hϑα
  set wX := neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' with hwX
  set wY := neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) η' with hwY
  set Up : ℝ × ℝ → ℝ := fun y => wX (y.1 + h, y.2) + Bt (y.1 + h, y.2) with hUp
  set Um : ℝ × ℝ → ℝ := fun y => wY (h - y.1, -y.2) with hUm
  have cX : ContinuousOn wX (Ioi 0 ×ˢ univ) :=
    continuousOn_neckRep (p1NAtlas A hA) contMDiff_p1NFold.continuous hη' (glNodeX A) _
  have cY : ContinuousOn wY (Ioi 0 ×ˢ univ) :=
    continuousOn_neckRep (p1NAtlas A hA) contMDiff_p1NFold.continuous hη' (glNodeY A) _
  have hsh : Continuous fun y : ℝ × ℝ => (y.1 + h, y.2) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hrf : Continuous fun y : ℝ × ℝ => (h - y.1, -y.2) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd.neg
  have hUpc : ContinuousOn Up (Ioi S ×ˢ univ) := by
    have hm : MapsTo (fun y : ℝ × ℝ => (y.1 + h, y.2)) (Ioi S ×ˢ univ) (Ioi 0 ×ˢ univ) :=
      fun y hy => ⟨show (0 : ℝ) < y.1 + h by linarith [show S < y.1 from hy.1], mem_univ _⟩
    exact (cX.comp hsh.continuousOn hm).add (hBtc.comp hsh.continuousOn hm)
  have hUmc : ContinuousOn Um (Iio (-S) ×ˢ univ) := by
    have hm : MapsTo (fun y : ℝ × ℝ => (h - y.1, -y.2)) (Iio (-S) ×ˢ univ) (Ioi 0 ×ˢ univ) :=
      fun y hy => ⟨show (0 : ℝ) < h - y.1 by linarith [show y.1 < -S from hy.1], mem_univ _⟩
    exact cY.comp hrf.continuousOn hm
  have hUpp : ∀ s t, Up (s, t + 1) = Up (s, t) := fun s t => by
    change wX (s + h, t + 1) + Bt (s + h, t + 1) = wX (s + h, t) + Bt (s + h, t)
    exact congrArg₂ (· + ·)
      (neckRep_add_one (p1NAtlas A hA) (glNodeX A) (p1nexCast k) η' (s + h) t) (hBtp _ _)
  have hUmp : ∀ s t, Um (s, t + 1) = Um (s, t) := fun s t => by
    have e : -(t + 1) = -t + ((-1 : ℤ) : ℝ) := by push_cast; ring
    change wY (h - s, -(t + 1)) = wY (h - s, -t)
    rw [e]
    exact p1nez_per_int (neckRep_add_one (p1NAtlas A hA) (glNodeY A) (p1nexCast k) η') _ _ _
  have hR2 := two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2
  have hF := p1nf2_phi_gl_ae hγ hR2 ϑα ηo hu hv hVo hS0 hX hY hUmp
  have hsub : Ioo S (Rα - S) ⊆ Ioo 0 Rα := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have key := p1nf2_neck_pt_sub hG hβ hγ δ h0 hmono hW hA Hy hp ha hη hr b₀ hBc hBp hB k hS
    hVo hsub (p1nf2_continuousOn_gl hγ Rα ϑα ηo.1 hUpc hUmc)
    (p1nf2_gl_per Rα ϑα ηo.1 hUpp hUmp) hF (s, t) hs
  rw [← key]
  have e1 : s + h - glLength p.1 / 2 = s - Rα / 2 := by rw [hRl]; ring
  have e2 : glLength p.1 - (s + h) = h - (s - Rα) := by rw [hRl]; ring
  have e3 : glTwist p.1 - t = -(t - ϑα) := by rw [hϑl]; ring
  simp only [p1nezGl, p1nf2Gl, hc, e1, e2, e3, hUp, hUm]
  ring

end Target

/-! ## 6. Witnesses -/

section Witness

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The hypotheses of `p1nf2_phi_gl_ae` are satisfiable**: `η_o = 0`, `u = v = V = 0`,
`S = 0`, `U⁺ = U⁻ = 0`. -/
theorem p1nf2_phi_gl_ae_witness (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) :
    ∃ (ηo : (scPair δ h0 hmono) 0) (u v Vo : H (3 + 0) (hdm 0)),
      qP δ h0 hmono 0 u = ηo.2.1 ∧ qN δ h0 hmono 0 v = ηo.2.2 ∧
      qZ δ h0 hmono (R := R) 0 Vo = (Phi δ h0 hmono hβ hR2 ϑ 0 ηo).1 ∧
      (∀ᵐ x ∂cyl, (0 : ℝ) < x.1 → (vl u) x = (0 : ℝ × ℝ → ℝ) x) ∧
      (∀ᵐ x ∂cyl, x.1 < -0 → (vl v) x = (0 : ℝ × ℝ → ℝ) x) ∧
      ∀ s t, (0 : ℝ × ℝ → ℝ) (s, t + 1) = (0 : ℝ × ℝ → ℝ) (s, t) := by
  refine ⟨0, 0, 0, 0, map_zero _, map_zero _, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [map_zero, map_zero]
    rfl
  · filter_upwards [val_zero_ae (k := 3 + 0) (hd := hdm 0)] with x hx _
    exact hx
  · filter_upwards [val_zero_ae (k := 3 + 0) (hd := hdm 0)] with x hx _
    exact hx

/-- The neck representatives and the nodal value of the section `0` vanish. -/
lemma p1nf2_neckRep_zero {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (j : Fin A.nn) (k : Fin p1mcN) (x : ℝ × ℝ) :
    neckRep (p1NAtlas A hA) j k (0 : Section E2 twoSpheres) x = 0 := by
  simp [neckRep, neckConst]

/-- **The hypotheses of `p1nf2_gl_chart_shift` are satisfiable**: the data of
`p1nez_gl_chart_witness` (`η = ζ = 0`, `L = p1NLoc`, `ρ = 1`), `R = R(a) − 2h`, `ϑ = ϑ(a)`,
`c = 0`, `U⁺(s, t) = φ(χ⁻¹(e^{−2π(s + h + 1 + it)}))_k`, `U⁻ = 0`, `S = 1`. -/
theorem p1nf2_gl_chart_shift_witness (h : ℝ) :
    ∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)), ∃ hA : IsStdNeck A,
      A.s0 (glNodeX A) = 1 ∧ A.s0 (glNodeY A) = 1 ∧ P1NAffine p1NLoc 1 ∧ (1 : ℝ) ≤ 1 ∧
      P1NGluNeck 1 (nodeWeights 0) (0 : Section E2 twoSpheres) 0 ∧
      IsMatchingSection twoSpheres (0 : Section E2 twoSpheres) ∧
      ∀ (a : ℂ) (k : Fin p1mcN),
        glLength a = (glLength a - 2 * h) + 2 * h ∧ glTwist a = glTwist a ∧
        neckConst (p1NAtlas A hA) (glNodeX A) k (0 : Section E2 twoSpheres) = 0 ∧
        (∀ s t, (1 : ℝ) ≤ s →
          neckRep (p1NAtlas A hA) (glNodeX A) k (0 : Section E2 twoSpheres) (s, t) =
            (fun x : ℝ × ℝ => crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
              (nodeU_chart.symm (expPolar (x.1 + h + 1, x.2))))) (s - h, t) -
            crd k (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (expPolar (s + 1, t))))) ∧
        ∀ s t, (1 : ℝ) ≤ s →
          neckRep (p1NAtlas A hA) (glNodeY A) k (0 : Section E2 twoSpheres) (s, t) =
            (0 : ℝ × ℝ → ℝ) (h - s, -t) := by
  obtain ⟨A, hA, hX, hY, hL, hρ, hN, hm, -⟩ := p1nez_gl_chart_witness
  refine ⟨A, hA, hX, hY, hL, hρ, hN, hm, fun a k => ⟨by ring, rfl, by simp [neckConst], ?_, ?_⟩⟩
  · intro s t _
    rw [p1nf2_neckRep_zero]
    have e : s - h + h + 1 = s + 1 := by ring
    simp only [e, sub_self]
  · intro s t _
    rw [p1nf2_neckRep_zero]
    rfl

end Witness

end GWMemoir
