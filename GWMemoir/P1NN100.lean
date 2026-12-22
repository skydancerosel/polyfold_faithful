import GWMemoir.P1NN98
import GWMemoir.P1NN99
import GWMemoir.P1NN80
import GWMemoir.GlueEquationsLeibniz

/-!
# The relation of the glued maps for the section with replaced necks, `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57, §3.1 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`D` is a change of the domain which on the neck is the inverse neck map of Theorem 2.57
(`D(y(s + h, t)) = χ⁻¹ E₊(N₊(p, s + h + it))`), `g` the change of the target, `n_k` the
solution of the equations of Theorem 2.57 for the section `η` of the source chart.

* `p1ng1_G_at`: the real reading of `g` at a point of the source neck;
* **`p1ng1_neck_vals`**: the glued function of `n_k` is the reading of `g ∘ ⊕_a exp(η) ∘ D`, a.e.
  on the shorter neck;
* **`p1ng1_overlap_X`**, **`p1ng1_overlap_Y`**: a far part `T` with
  `exp(η_T) = g ∘ exp(η) ∘ D` on the main part and `exp(η_T) = g ∘ exp(η) ∘ C` on the ghost part
  agrees with `n_k` on the overlap: the hypotheses `hX`, `hY` of `GWMemoir.p1ng1_pre_low`;
* **`p1ng1_pre_rel_ne`**: for the section `η′` with necks replaced by the `n_k`,
  `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D` on `S²`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The values of the glued map in the neck -/

section Half

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ} {a : ℂ}

lemma p1ng1_norm_phi_pt {s : ℝ} (hs : 1 ≤ s) (t : ℝ) : ‖φp (p1ng1Pt s t)‖ ≤ 1 / 4 := by
  have hpi := Real.pi_gt_three
  rw [p1ng_norm_phi (p1ng1_pt_ne s t), p1ng1Pt, nodeSa_chi_chi_symm, norm_expPolar]
  have h1 : Real.exp (-2 * Real.pi * (s + 1, t).1) ≤ Real.exp (-1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  have h2 := Real.exp_neg_one_lt_half
  have h3 := (Real.exp_pos (-1)).le
  have h4 : Real.exp (-1) ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ h3 h2.le 4
  norm_num at h4
  linarith

/-- **The glued map at the points of the neck lies in the disc `‖φ‖ ≤ 1/2`** when the reading of
the section is at most `1/4`. -/
lemma p1ng1_gl_half (hβ : IsCutoff β) {L : LocalAddition E2 S2} (hL : P1NAffine L 1)
    (hN : P1NGluNeck 1 d η ζ) (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    p1NGl β a (p1NPre L η) (p1ng1Pt s t) ∈ (φp).source ∧
      ‖φp (p1NGl β a (p1NPre L η) (p1ng1Pt s t))‖ ≤ 1 / 2 := by
  have hphi := p1ng1_norm_phi_pt hs t
  rw [p1NGl_eq_neck hL hN β a (p1ng1_pt_ne s t) (by linarith)]
  set v := nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) • φp (p1ng1Pt s t) +
    nodeSec_G β a ζ (p1ng1Pt s t) with hv
  have hvt : v ∈ (φp).target := by
    rw [S2_target]; exact mem_univ _
  refine ⟨(φp).map_target hvt, ?_⟩
  rw [(φp).right_inv hvt, hv]
  have hb0 : 0 ≤ nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) := by
    rw [nodeSec_b]; split_ifs
    · exact le_rfl
    · exact (hβ.mem _).1
  have hb1 : nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) ≤ 1 := by
    rw [nodeSec_b]; split_ifs
    · exact zero_le_one
    · exact (hβ.mem _).2
  set c := nodeSec_b β (glLength a) (nodeU_chart (p1ng1Pt s t)) with hc
  have h1 : ‖c • φp (p1ng1Pt s t)‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hb0]
    nlinarith [norm_nonneg (φp (p1ng1Pt s t))]
  have h2 : ‖nodeSec_G β a ζ (p1ng1Pt s t)‖ ≤ 1 / 4 := by
    rw [nodeSec_G]
    split_ifs
    · exact hζ _
    · exact hζ _
    · rw [← hc]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
      have e1 := hζ (Sum.inl (p1ng1Pt s t))
      have e2 := hζ (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart (p1ng1Pt s t))))
      nlinarith
  linarith [norm_add_le (c • φp (p1ng1Pt s t)) (nodeSec_G β a ζ (p1ng1Pt s t))]

/-- **The real reading of `g` at a point of the source neck.** -/
lemma p1ng1_G_at {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (hβ : IsCutoff β)
    {L : LocalAddition E2 S2} (hL : P1NAffine L 1) (hN : P1NGluNeck 1 d η ζ)
    (hm : IsMatchingSection twoSpheres η) {g : S2 → S2} {Ge : E2 → E2} {O : Set E2}
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v))) {s t : ℝ}
    (hs : 1 ≤ s) (hsR : s ≤ glLength a - 1)
    (hv : φp (p1NGl β a (p1NPre L η) (p1ng1Pt s t)) ∈ O) (k : Fin 2) :
    p1nexG Ge (fun j => p1nezGl hA β (glLength a) (glTwist a) η (p1nexCast j) (s, t) +
        p1nf2BgGl β (glLength a) (p1nexCast j) (s, t)) k =
      crd (p1nexCast k) (φp (g (p1NGl β a (p1NPre L η) (p1ng1Pt s t)))) := by
  have h1 : p1NGl β a (p1NPre L η) (p1ng1Pt s t) ∈ (φp).source := by
    rw [p1NGl_eq_neck hL hN β a (p1ng1_pt_ne s t) (by linarith [p1ng1_norm_phi_pt hs t])]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  have e : (fun j => p1nezGl hA β (glLength a) (glTwist a) η (p1nexCast j) (s, t) +
      p1nf2BgGl β (glLength a) (p1nexCast j) (s, t)) =
      p1nexC (φp (p1NGl β a (p1NPre L η) (p1ng1Pt s t))) := by
    funext j
    have := p1nez_gl_chart hA hs0X hs0Y hL le_rfl hN hm β (a := a) (t := t) hs hsR (p1nexCast j)
    rw [p1nf2_bgGl_eq _ _ hs, add_comm]
    exact this.symm
  rw [e, p1nexG_C, hO _ hv, (φp).left_inv h1]
  rfl

end Half

/-- **The local addition `p1NLoc` is affine in the chart at `e₂`**, with no bound on the vector:
the reading of `exp(η)` at a point `y(s, t)`, `s ≥ 1`, of the main sphere. -/
lemma p1ng1_loc_inl (η : Section E2 twoSpheres) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    φp (p1NPre p1NLoc η (Sum.inl (p1ng1Pt s t))) = φp (p1ng1Pt s t) +
      tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
        (η (Sum.inl (p1ng1Pt s t))) :=
  eq_add_of_sub_eq' (p1nf_chart_sub (p1ng1_pt_ne s t)
    (by linarith [p1ng1_norm_phi_pt hs t]) (η (Sum.inl (p1ng1Pt s t))))

/-- The reading of `exp(η)` on the ghost sphere. -/
lemma p1ng1_loc_inr (η : Section E2 twoSpheres) (y : S2) :
    φp (p1NPre p1NLoc η (Sum.inr y)) = η (Sum.inr y) := by
  have h2 : (pt 2 : S2) ≠ -pt 2 := pt_ne_neg 2
  have h := p1nf_chart_sub (y := (pt 2 : S2)) h2 (by rw [p1ng_phi_pt2, norm_zero]; exact one_pos)
    (η (Sum.inr y))
  rw [p1ng_phi_pt2, sub_zero, tangentCoordChange_self (mem_extChartAt_source _)] at h
  exact h

/-! ## 2. The solution of Theorem 2.57 and the far part on the overlap -/

section Main

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {L : LocalAddition E2 S2} {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- For `S ≥ 1` and `S < s < R(α_h(a′)) − S` the real part of `N₊(p, s + it + h)` lies in
`[S, R(b(p)) − S]`. -/
lemma p1ng1_re_bounds (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {S : ℝ} (hS1 : 1 ≤ S) {y : ℝ × ℝ}
    (hy : y.1 ∈ Ioo S (glLength (h257_α h p.1) - S)) :
    S ≤ (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 ∧
      (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 ≤ glLength (b p) - S := by
  obtain ⟨hRl, -⟩ := p1nf2_len Hy hp ha
  set z : ℂ := (y.1 : ℂ) + (y.2 : ℂ) * Complex.I + (h : ℂ) with hz
  have hzre : z.re = y.1 + h := by simp [hz]
  have hzs : z ∈ h257_stripP h p.1 := ⟨by rw [hzre]; linarith [hy.1],
    Or.inr (by rw [hzre, hRl]; linarith [hy.2])⟩
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small Hy hp hzs
  have hre := p1nc_lf_Np_re (k1 := k1) (k2 := k2) (dp := dp) (p := p) (w := z) (by linarith)
    (by linarith)
  have hdp := p1nc_lf_re_le (Hy.dp_le p hp)
  have hdm' := p1nc_lf_re_le (Hy.dm_le p hp)
  have hbig := Hy.big
  have hM := Hy.M_nonneg
  have hb := p1nc_lf_len_b Hy hp ha
  rw [Complex.sub_re] at hb
  rw [abs_le] at hre hdp hdm'
  have e : (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 =
      (p1ncLfNp k1 k2 dp p z).re := rfl
  rw [e, hb, hRl]
  rw [hzre] at hre
  constructor
  · linarith [hy.1]
  · linarith [hy.2]

/-- **The glued function of the solution** of the equations of Theorem 2.57 is the reading of
`g ∘ ⊕_a exp(η) ∘ D` a.e. on `S < s < R(α) − S`, for `D` the inverse neck map on the neck and
`G = φ g φ⁻¹` on a set containing the readings of `⊕_a exp(η)` on `[S, R(a) − S]`. -/
theorem p1ng1_neck_vals (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) {η : Section E2 twoSpheres}
    {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (hL : P1NAffine L 1)
    {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) (hm : IsMatchingSection twoSpheres η)
    {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v))) {S : ℝ} (hS1 : 1 ≤ S)
    (hOn : ∀ s, S ≤ s → s ≤ glLength (b p) - S → ∀ t,
      φp (p1NGl β (b p) (p1NPre L η) (p1ng1Pt s t)) ∈ O)
    (b₀ : (p1ndtD2 δ h0 hmono) 0)
    (hB : ∀ (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (k : Fin 2) {fm : ℝ × ℝ → ℝ × ℝ} {ηo : (scPair δ h0 hmono) 0}
    (hS : tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)
    {D : S2 → S2} (hDN : ∀ s ∈ Ioo 0 (glLength (h257_α h p.1)), ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo S (glLength (h257_α h p.1) - S) →
      ηo.1 + β (y.1 - glLength (h257_α h p.1) / 2) * (vl u) y +
        (1 - β (y.1 - glLength (h257_α h p.1) / 2)) *
          (vl v) (Neck.shT (glLength (h257_α h p.1)) (glTwist (h257_α h p.1)) y) =
      crd (p1nexCast k) (φp (g (p1NGl β (b p) (p1NPre L η) (D (p1ng1Pt (y.1 + h) y.2))))) := by
  have hR2 := two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2
  obtain ⟨Vo, hVo⟩ : ∃ Vo : H (3 + 0) (hdm 0),
      qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
        (Phi δ h0 hmono hβ hR2 (glTwist (h257_α h p.1)) 0 ηo).1 := Submodule.mkQ_surjective _ _
  have e1 := p1nez_neck_ae hG hβ hβ δ h0 hmono hW hA Hy hp ha hr b₀
    (B := fun j => p1nf2BgGl β (glLength (b p)) (p1nexCast j))
    (fun j s t => p1nf2_bgGl_per _ _ s t)
    (fun j => by filter_upwards [hB (glLength (b p)) (glTwist (b p)) j] with y hy _ using hy)
    k hS hVo
  have e2 := p1nf2_phi_ae hβ hR2 (glTwist (h257_α h p.1)) ηo hu hv hVo
  filter_upwards [e1, e2] with y f1 f2 hy
  have hy0 : y.1 ∈ Ioo 0 (glLength (h257_α h p.1)) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [← f2 hy0, f1 hy0]
  obtain ⟨r1, r2⟩ := p1ng1_re_bounds Hy hp ha hS1 hy
  rw [hDN y.1 hy0 y.2]
  exact p1ng1_G_at hA hs0X hs0Y hβ hL hN hm hO (by linarith) (by linarith) (hOn _ r1 r2 _) k

include hβ in
/-- **The overlap in the neck of the main sphere.** -/
theorem p1ng1_overlap_X (hs0X : A.s0 (glNodeX A) = 1) {p : ℂ × W}
    (hhp : 0 < h) {S : ℝ} (hS1 : 1 ≤ S) {a : ℂ} {η ηT : Section E2 twoSpheres} (k : Fin 2)
    {ηo : (scPair δ h0 hmono) 0} {D : S2 → S2} {u v wb : H (3 + 0) (hdm 0)}
    (hvals : ∀ᵐ y ∂cyl, y.1 ∈ Ioo S (glLength (h257_α h p.1) - S) →
      ηo.1 + β (y.1 - glLength (h257_α h p.1) / 2) * (vl u) y +
        (1 - β (y.1 - glLength (h257_α h p.1) / 2)) *
          (vl v) (Neck.shT (glLength (h257_α h p.1)) (glTwist (h257_α h p.1)) y) =
      crd (p1nexCast k) (φp (g (p1NGl β a (p1NPre p1NLoc η) (D (p1ng1Pt (y.1 + h) y.2))))))
    (hwb : ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast k) y)
    {σ : ℝ} (hσh : h + S ≤ σ)
    (hσR : σ + 1 - h + 1 ≤ glLength (h257_α h p.1) / 2)
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc ηT (Sum.inl (p1ng1Pt s t)) =
      g (p1NGl β a (p1NPre p1NLoc η) (D (p1ng1Pt s t)))) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo σ (σ + 1) → ηo.1 + (vl u) (y.1 - h, y.2) =
      neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast k) ηT +
        neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) ηT y + (vl wb) y := by
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  filter_upwards [hq.ae hvals, hwb, ae_snd_mem] with y e1 e2 e3 hy
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem e3]
  rw [hsh] at e1
  have hy1 : 1 ≤ y.1 := by linarith [hy.1]
  have e4 := e1 ⟨by simp only; linarith [hy.1], by simp only; linarith [hy.2]⟩
  simp only [sub_add_cancel] at e4
  rw [hβ.one_of_le _ (by linarith [hy.2] : y.1 - h - glLength (h257_α h p.1) / 2 ≤ -1),
    ← hT y.1 hy y.2, p1ng1_loc_inl ηT hy1 y.2, map_add] at e4
  have e5 := p1nez_rep_X hA hs0X ηT (p1nexCast k) hy1 y.2
  have e6 : p1nf2Bg (p1nexCast k) y = crd (p1nexCast k) (φp (p1ng1Pt y.1 y.2)) := rfl
  have e7 : neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast k) ηT y =
      crd (p1nexCast k) (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt y.1 y.2) (pt 2 : S2)
        (p1ng1Pt y.1 y.2) (ηT (Sum.inl (p1ng1Pt y.1 y.2)))) -
        neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast k) ηT := e5
  rw [e2 (by linarith [hy.1]), e6, e7]
  linarith

include hβ in
/-- **The overlap in the neck of the ghost sphere.** -/
theorem p1ng1_overlap_Y (hs0Y : A.s0 (glNodeY A) = 1) {p : ℂ × W}
    (hhp : 0 < h) (hlen : glLength p.1 = glLength (h257_α h p.1) + 2 * h)
    (htw : glTwist p.1 = glTwist (h257_α h p.1)) {S : ℝ} (hS1 : 1 ≤ S) {a : ℂ} {η ηT : Section E2 twoSpheres}
    (k : Fin 2) {ηo : (scPair δ h0 hmono) 0} {D : S2 → S2} {u v : H (3 + 0) (hdm 0)}
    (hvals : ∀ᵐ y ∂cyl, y.1 ∈ Ioo S (glLength (h257_α h p.1) - S) →
      ηo.1 + β (y.1 - glLength (h257_α h p.1) / 2) * (vl u) y +
        (1 - β (y.1 - glLength (h257_α h p.1) / 2)) *
          (vl v) (Neck.shT (glLength (h257_α h p.1)) (glTwist (h257_α h p.1)) y) =
      crd (p1nexCast k) (φp (g (p1NGl β a (p1NPre p1NLoc η) (D (p1ng1Pt (y.1 + h) y.2))))))
    {σ : ℝ} (hσh : h + S ≤ σ)
    (hσR : σ + 1 - h + 1 ≤ glLength (h257_α h p.1) / 2)
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc ηT (Sum.inr (p1ng1Pt s t)) =
      g (p1NGl β a (p1NPre p1NLoc η) (D (p1ng1Inv (nodeSa_c p.1) (p1ng1Pt s t))))) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo σ (σ + 1) → ηo.1 + (vl v) (rfT h 0 y) =
      neckConst (p1NAtlas A hA) (glNodeY A) (p1nexCast k) ηT +
        neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) ηT y := by
  set R := glLength (h257_α h p.1) with hR
  set ϑ := glTwist (h257_α h p.1) with hϑ
  have hq := (measurePreserving_rfT (R + h) ϑ).quasiMeasurePreserving
  filter_upwards [hq.ae hvals, ae_snd_mem] with y e1 e3 hy
  have hy1 : 1 ≤ y.1 := by linarith [hy.1]
  have hf : (rfT (R + h) ϑ y).1 = R + h - y.1 := rfl
  have hsh : Neck.shT R ϑ (rfT (R + h) ϑ y) = rfT h 0 y := by
    refine Prod.ext (show R + h - y.1 - R = h - y.1 by ring) ?_
    change rot ϑ (rot y.2 ϑ) = rot y.2 0
    rw [rot_rot_refl, sub_self]
  have e4 := e1 ⟨by rw [hf]; linarith [hy.2], by rw [hf]; linarith [hy.1]⟩
  have hb0 : β (R + h - y.1 - R / 2) = 0 := by
    have e := hβ.symm (R + h - y.1 - R / 2)
    rw [hβ.one_of_le _ (by linarith [hy.2])] at e
    linarith
  have hpt : p1ng1Pt ((rfT (R + h) ϑ y).1 + h) (rfT (R + h) ϑ y).2 =
      p1ng1Inv (nodeSa_c p.1) (p1ng1Pt y.1 y.2) := by
    have hne : nodeU_chart (p1ng1Pt y.1 y.2) ≠ 0 := by
      rw [p1ng1Pt, nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
    rw [p1ng1_inv_of _ (p1ng1_pt_ne _ _) hne, p1ng1Pt, p1ng1Pt, nodeSa_chi_chi_symm,
      p1nez_c_div, hlen, htw]
    obtain ⟨m, hm⟩ := rot_int y.2 ϑ
    have e5 : (rfT (R + h) ϑ y).2 = ϑ - y.2 + m := hm
    rw [e5, hf, expPolar_add_int]
    congr 3
    ring
  rw [hf, hsh, hb0, zero_mul, add_zero, sub_zero, one_mul, ← hf, hpt, ← hT y.1 hy y.2,
    p1ng1_loc_inr] at e4
  rw [e4]
  have e7 : neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast k) ηT y =
      crd (p1nexCast k) (ηT (Sum.inr (p1ng1Pt y.1 y.2))) -
        neckConst (p1NAtlas A hA) (glNodeY A) (p1nexCast k) ηT :=
    p1nez_rep_Y hA hs0Y ηT (p1nexCast k) hy1 y.2
  rw [e7]
  ring

end Main

/-! ## 3. The relation on the whole sphere -/

section Rel

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono) (hGC : GlueCharts A) (hσD : P1NSigDisc A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)
local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

lemma p1ng1_gl_source {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) (β : ℝ → ℝ) (a : ℂ) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    p1NGl β a (p1NPre p1NLoc η) (p1ng1Pt s t) ∈ (φp).source := by
  rw [p1NGl_eq_neck p1NLoc_affine hN β a (p1ng1_pt_ne s t) (by linarith [p1ng1_norm_phi_pt hs t])]
  exact (φp).map_target (by rw [S2_target]; exact mem_univ _)

variable (δ h0 hmono) in
/-- The background node pairs, indexed by the block coordinates. -/
def p1ng1Bg (b₀ : (p1ndtD2 δ h0 hmono) 0) (k : Fin p1mcN) : (scPair δ h0 hmono) 0 :=
  p1nexQk δ h0 hmono (p1nexCast.symm k) 0 b₀

/-- **The relation of the glued maps for the section with replaced necks**, `a, a′ ≠ 0`.
`x` is the source section (gluing parameter `b(p) = a`), `T` the far part, `n_k` the solutions of
the equations of Theorem 2.57, `η′` the section of `p1ng1Pre σ h bg T n` (parameter `p.1 = a′`).
If `D` is the inverse neck map on the neck and `D(c(a′)/z) = c(a)/C(z)`, and the section of `T`
satisfies the relation on the two spheres below the height of `y(σ + 1, 0)`, then
`⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η_x) ∘ D` on `S²`. -/
theorem p1ng1_pre_rel_ne (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (ha2 : ‖p.1‖ < 1 / 2)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hB : ∀ (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x T : EU 0} {n : Fin p1mcN → (scPair δ h0 hmono) 0} {fm : ℝ × ℝ → ℝ × ℝ}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    {S σ : ℝ} (hS1 : 1 ≤ S) (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (ηe x) ζ)
    (hOn : ∀ s, S ≤ s → s ≤ glLength (b p) - S → ∀ t,
      φp (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (p1ng1Pt s t)) ∈ O)
    (hN' : P1NGluNeck 1 d' (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs Hy.h_pos.le
      (p1ng1Bg δ h0 hmono b₀) T n)) ζ')
    {D C : S2 → S2} (hDc : Continuous D)
    (hDN : ∀ s ∈ Ioo 0 (glLength (h257_α h p.1)), ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c p.1) z) = p1ng1Inv (nodeSa_c (b p)) (C z))
    {b₂ : ℝ} (hb₂ : b₂ + 1 ≤ glLength (b p) / 2) (hσR : σ + 1 + 1 ≤ glLength p.1 / 2)
    (h1 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (D y) < p1nsHt (p1ng1Pt b₂ 0))
    (h2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (C y) < p1nsHt (p1ng1Pt b₂ 0))
    (hT : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe T) (Sum.inl y) = g (p1NPre p1NLoc (ηe x) (Sum.inl (D y))))
    (hTg : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NPre p1NLoc (ηe T) (Sum.inr y) = g (p1NPre p1NLoc (ηe x) (Sum.inr (C y))))
    (hGl : Continuous (p1NGl β (b p) (p1NPre p1NLoc (ηe x))))
    (hGl' : Continuous (p1NGl β p.1 (p1NPre p1NLoc (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs
      Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n))))) (y : S2) :
    p1NGl β p.1 (p1NPre p1NLoc (ηe (p1ng1Pre hA δ h0 hmono hD hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n))) y =
      g (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (D y)) := by
  have hL := p1NLoc_affine
  have hh := Hy.h_pos
  have hσh' : h + 1 ≤ σ := by linarith
  have hbne := Hy.b_ne p hp ha
  have hblt := Hy.b_lt p hp
  obtain ⟨hlen, htw⟩ := p1nf2_len Hy hp ha
  have hxs := p1NEta_spec hA δ h0 hmono hD x
  set xp := p1ng1Pre hA δ h0 hmono hD hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n with hxp
  have hxs' := p1NEta_spec hA δ h0 hmono hD xp
  -- representatives
  have hu : ∀ k, ∃ u : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = (n k).2.1 := fun k =>
    Submodule.mkQ_surjective _ _
  have hv : ∀ k, ∃ v : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = (n k).2.2 := fun k =>
    Submodule.mkQ_surjective _ _
  choose u hu using hu
  choose v hv using hv
  have hwb : ∀ k : Fin p1mcN, ∃ wb : H (3 + 0) (hdm 0),
      qP δ h0 hmono 0 wb = (p1ng1Bg δ h0 hmono b₀ k).2.1 ∧
        ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg k y := fun k => by
    obtain ⟨-, -, wb, e1, e2⟩ := hb₀ (p1nexCast.symm k)
    refine ⟨wb, e1, ?_⟩
    simpa only [Equiv.apply_symm_apply] using e2
  choose wb hwb1 hwb2 using hwb
  have hb1 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).1 = 0 := fun k => (hb₀ (p1nexCast.symm k)).1
  have hb2 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).2.2 = 0 := fun k => (hb₀ (p1nexCast.symm k)).2.1
  have hσR' : σ + 1 - h + 1 ≤ glLength (h257_α h p.1) / 2 := by rw [hlen] at hσR; linarith
  have hvals := fun k : Fin 2 => p1ng1_neck_vals hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X
    hs0Y hL hN hxs.2.1 hO hS1 hOn b₀ hB k (hS k) hDN (hu (p1nexCast k)) (hv (p1nexCast k))
  -- the relation of `T` on the overlap
  have hlow : ∀ s, s < σ + 1 → ∀ t, p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s hs t => (p1ng1_ht_pt_lt _ _).2 hs
  have hX : ∀ k : Fin 2, _ := fun k => p1ng1_overlap_X hβ δ h0 hmono hA hs0X (g := g)
    (a := b p) (η := ηe x) (ηT := ηe T) hh hS1 k (hvals k) (hwb2 (p1nexCast k)) hσh hσR'
    (fun s hs t => by
      rw [hT _ (hlow s hs.2 t), p1ng1_gl_low hβ _ hb₂ (h1 _ (hlow s hs.2 t))])
  have hY : ∀ k : Fin 2, _ := fun k => p1ng1_overlap_Y hβ δ h0 hmono hA hs0Y (g := g)
    (a := b p) (η := ηe x) (ηT := ηe T) hh hlen htw hS1 k (hvals k) hσh hσR'
    (fun s hs t => by
      rw [hTg _ (hlow s hs.2 t), hDC,
        p1ng1_gl_ghost hβ hL hN hbne hblt hb₂ (h2 _ (hlow s hs.2 t))])
  have hpl : ∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') → ηe xp y = ηe T y := fun hg' _ hy =>
    p1ng1_pre_low hA hD hGC hσD hs0X hs0Y hσs hh.le hσh' T hu hv hb1 hwb1 hb2
      (fun k => by simpa only [Equiv.apply_symm_apply] using hX (p1nexCast.symm k))
      (fun k => by simpa only [Equiv.apply_symm_apply] using hY (p1nexCast.symm k)) hg' hy
  -- the neck
  have hK : ∀ s ∈ Ioo (σ + 1) (glLength p.1 - (σ + 1)), ∀ t,
      p1NGl β p.1 (p1NPre p1NLoc (ηe xp)) (p1ng1Pt s t) =
        g (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (D (p1ng1Pt s t))) := by
    intro s hs t
    have hS2 : 1 ≤ σ + 1 - h := by linarith
    have hs' : s - h ∈ Ioo (σ + 1 - h) (glLength (h257_α h p.1) - (σ + 1 - h)) := by
      rw [hlen] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs0 : s - h ∈ Ioo 0 (glLength (h257_α h p.1)) :=
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨r1, r2⟩ := p1ng1_re_bounds Hy hp ha hS2 (y := (s - h, t)) hs'
    set r := p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s - h, t) with hr
    have hDs : D (p1ng1Pt s t) = p1ng1Pt r.1 r.2 := by
      have := hDN (s - h) hs0 t
      rwa [sub_add_cancel] at this
    have g1 := p1ng1_gl_source hN β (b p) (hS2.trans r1) r.2
    have g2 := hOn r.1 (by linarith) (by linarith) r.2
    have hsrc : g (p1NGl β (b p) (p1NPre p1NLoc (ηe x)) (p1ng1Pt r.1 r.2)) ∈ (φp).source := by
      have := hOs _ g2
      rwa [(φp).left_inv g1] at this
    rw [hDs]
    refine (φp).injOn (p1ng1_gl_source hN' β p.1 (by linarith [hs.1]) t) hsrc ?_
    refine p1ng1_crd_inj fun k' => ?_
    obtain ⟨k, rfl⟩ := p1nexCast.surjective k'
    obtain ⟨e1, e2, e3⟩ := p1ng1_pre_neck hA hD hGC hσD hσs hh.le hσh' T (n := n)
      (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
    obtain ⟨Vo, hVo⟩ : ∃ Vo : H (3 + 0) (hdm 0),
        qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
          (Phi δ h0 hmono hβ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
            (glTwist (h257_α h p.1)) 0 (n (p1nexCast k))).1 := Submodule.mkQ_surjective _ _
    have key := p1nf2_neck_chart hG hβ hβ δ h0 hmono hW hA Hy hp ha hxs.1 hxs.2.2.1 b₀
      (B := fun j => p1nf2BgGl β (glLength (b p)) (p1nexCast j))
      (fun j => (p1nf2_continuous_bgGl hβ _ _).continuousOn)
      (fun j s t => p1nf2_bgGl_per _ _ s t)
      (fun j => by filter_upwards [hB (glLength (b p)) (glTwist (b p)) j] with y hy _ using hy)
      (fun j y hy1 _ => p1nf2_bgGl_eq _ _ hy1) k (hS k) hVo hxs'.1 (hu _) (hv _) hS2 e1 e2 e3
      hs0X hs0Y hL le_rfl hN hxs.2.1 hN' hxs'.2.1 hs' t
    rw [sub_add_cancel] at key
    refine (key.trans ?_)
    have g3 := (hO _ g2).trans (congrArg (fun q => φp (g q)) ((φp).left_inv g1))
    exact (congrFun (p1nexG_C Ge _) k).trans (congrArg (crd (p1nexCast k)) g3)
  refine p1ng1_rel_ne hβ hL hN hN' hbne hblt ha ha2 hb₂ hσR hgc hDc hGl hGl' h1 h2 hDC
    (fun y hy => ?_) (fun y hy => ?_) hK y
  · exact (congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl y), v⟩) (hpl hy (Or.inl rfl))).trans
      (hT y hy)
  · exact (congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr y), v⟩) (hpl hy (Or.inr rfl))).trans
      (hTg y hy)

end Rel

end GWMemoir
