import GWMemoir.GwIsoGlueObj
import GWMemoir.SaUnifPair

/-!
# The glued maps determine the points of the core at the self-node (Proposition 3.12)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69) and §2.4 (the gluing and anti-gluing of pp. 45–47), at the
self-node of `sphereNode`, for the constant map `u ≡ 0` into `Q = E`.

The splicing core over `a ≠ 0` is read on the node pairs of the atlas, whose neck charts are the
stereographic charts with shift `s₀ = 0` (`gwIso2_IsStd`): its points are those with
`⊖_a(P_k v) = 0` (`gwIsoK_K_iff_anti`), at the gluing length `R = φ(|a|)`.  The glued map
`Ψ(a, v) = ⊕_a η_v` on the torus `S_a` (`gwIsoG_u`) reads `η` at depth `s + 1` on the neck,
since the core of `S_a` is the annulus `e^{-2π} < |χ| < e^{2π}`; in the depth of the node pair
it is the gluing at length `R + 2`, with cut-off centred at depth `R/2 + 1`.

The two lengths differ, so the injectivity is not the statement `saU_pair_zero` of the two
spheres.  It still holds, by a pointwise argument on the readings of the difference:

* the anti-gluing gives `r⁺ = 0` at depth `≥ R/2 + 1` and `r⁻ = 0` at depth `≥ R/2 + 1`;
* at the centre of `Z_a` the glued map is `c + ½ r⁺ + ½ r⁻` at depth `R/2 + 1`, so `c = 0`;
* the glued map then forces `r^± = 0` at every depth `≥ 1`, using `0 < β < 1` on `(-1, 1)`;
* on the core of `S_a` the glued map is `η` itself.

* `gwIsoF_cut_pos`, `gwIsoF_cut_lt_one`: `β(σ) > 0` for `σ < 1` and `β(σ) < 1` for `σ > -1`.
* `gwIsoF_polar_pt2`, `gwIsoF_polar_pi`: the polar coordinates of the neck at `e₂` and of the
  opposite neck are `χ⁻¹ ∘ exp` and `σ⁻¹ ∘ exp`, `σ = χ ∘ R`.
* **`gwIsoF_coord_eq`**, **`gwIsoF_eta_eq_K`**: two points `(a, v)`, `(a, v')` of the core
  `gwIsoK_K` with `a ≠ 0` whose sections have the same glued map on `S_a` have the same section.
* **`gwIsoF_eta_inj`**: for points of the core of the sc-smooth splicing `gwIsoKS_splicing`,
  `⊕_a η_v = ⊕_a η_{v'}` forces `v = v'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The cut-off -/

section Cut

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

lemma gwIsoF_cut_anti : StrictAntiOn β (Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) hβ.continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  exact hβ.deriv_neg x hx

/-- `β(σ) > 0` for `σ < 1`. -/
lemma gwIsoF_cut_pos {σ : ℝ} (h : σ < 1) : 0 < β σ := by
  rcases le_or_gt σ (-1) with h1 | h1
  · rw [hβ.one_of_le σ h1]; norm_num
  · have := gwIsoF_cut_anti hβ ⟨h1.le, h.le⟩ ⟨by norm_num, le_rfl⟩ h
    rwa [hβ.zero_of_ge le_rfl] at this

/-- `β(σ) < 1` for `σ > -1`. -/
lemma gwIsoF_cut_lt_one {σ : ℝ} (h : -1 < σ) : β σ < 1 := by
  rcases le_or_gt 1 σ with h1 | h1
  · rw [hβ.zero_of_ge h1]; norm_num
  · have := gwIsoF_cut_anti hβ ⟨le_rfl, by norm_num⟩ ⟨h.le, h1.le⟩ h
    rwa [hβ.one_of_le (-1) le_rfl] at this

end Cut

/-! ## 2. The neck charts of the atlas -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- The neck chart at `e₂` is `χ`: its polar coordinates are `χ⁻¹ ∘ exp`. -/
lemma gwIsoF_polar_pt2 (hS : gwIso2_IsStd A) {j : Fin A.nn} (hj : A.node j = pt 2)
    (p : ℝ × ℝ) : sphereNode.polar (A.hol j) p = nodeU_chart.symm (expPolar p) := by
  obtain ⟨⟨s, hs, hh⟩, -⟩ := hS j
  have hsrc := (A.isHol j).1
  rw [hj, hh] at hsrc
  have hs' : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hs' with rfl | rfl
  · exact absurd ((mem_sig_source_iff _).1 hsrc) (fun h => h rfl)
  · rw [NodalSurface.polar_eq, hh]; rfl

/-- The neck chart opposite to `e₂` reads `σ⁻¹ ∘ exp` on `s ≥ 0`, `σ = χ ∘ R`. -/
lemma gwIsoF_polar_pi (S : gwIso_Sym A) (hS : gwIso2_IsStd A) {j : Fin A.nn}
    (hj : A.node j = pt 2) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    sphereNode.polar (A.hol (S.πn j)) p = sig.symm (expPolar p) := by
  rw [← S.polar_π j p (by rw [(hS j).2]; exact hp), gwIsoF_polar_pt2 hS hj,
    gwIsoG_R_chi_symm]

end Charts

/-! ## 3. The anti-gluing on representatives -/

section Anti

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The anti-glued part vanishes on representatives**: `(β_a - 1) u + β_a w(· - R, · - ϑ) = 0`
almost everywhere on `ℝ × S¹`. -/
lemma gwIsoF_anti_ae {R : ℝ} (hR2 : 2 ≤ R) (ϑ c : ℝ) {u w : H (3 + 0) (δ_nonneg δ h0 hmono 0)}
    (h : (Phi δ h0 hmono hβ hR2 ϑ 0 (c, gwIsoK_qP δ h0 hmono 0 u,
      gwIsoK_qN δ h0 hmono 0 w)).2 = 0) :
    ∀ᵐ x ∂cyl, (βa β R x.1 - 1) * (vl u) x + βa β R x.1 * (vl w) (Neck.shT R ϑ x) = 0 := by
  have h2 := congrArg Prod.snd h
  change mulHL _ (m5 hβ R (3 + 0)) u + mulHL _ (m1 hβ R (3 + 0)) (shH R ϑ w) = 0 at h2
  have e1 := val_mulHL_add (m5 hβ R (3 + 0)) (m1 hβ R (3 + 0)) u (shH R ϑ w)
  rw [h2, map_zero] at e1
  filter_upwards [e1, Lp.coeFn_zero ℝ 2 cyl, val_shH R ϑ w] with x x1 x2 x3
  rw [← x3]
  have := x1.symm
  rw [x2] at this
  simpa using this

end Anti

/-! ## 4. The coordinates of the difference -/

section Coord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "st" => Real.smoothTransition
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)
local notation "VL" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

lemma gwIsoF_sig_cont : Continuous sig.symm := continuousOn_univ.1 sig.continuousOn_symm

lemma gwIsoF_match {η : Section E sphereNode} (hm : IsMatchingSection sphereNode η) :
    η (-pt 2) = η (pt 2) :=
  (hm (pt 2) (-pt 2) rfl).symm

/-- A point `z ≠ 0` with `|z| ≤ e^{-2π}` is `e^{-2π(d + it)}` with `d ≥ 1`. -/
lemma gwIsoF_exp_of_small {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ Real.exp (-2 * Real.pi)) :
    ∃ d t : ℝ, 1 ≤ d ∧ expPolar (d, t) = z := by
  refine ⟨(gwIsoT_q z).1 + 1, -Complex.arg z / (2 * Real.pi), ?_, ?_⟩
  · rw [gwIsoT_norm_eq hz, Real.exp_le_exp] at h
    nlinarith [Real.pi_pos]
  · rw [← saU_ep]
    exact gwIsoT_ep_q hz

/-- The coordinates of the glued map on the neck `Z_a`, in the polar coordinates `χ⁻¹ ∘ exp` and
`σ⁻¹ ∘ exp` of the two discs (depth `s + 1` at `e₂`, `R - s + 1` at `-e₂`). -/
lemma gwIsoF_u_coord {a : ℂ} (η : S2 → E) (k : Fin (Module.finrank ℝ E)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (glLength a)) (t : ℝ) :
    crd k (gwIsoG_u β a η (Sum.inr (⟨⟨s, hs⟩, (t : S1)⟩ : Zcyl (glLength a)))) =
      β (s - glLength a / 2) * crd k (η (nodeU_chart.symm (expPolar (s + 1, t)))) +
        (1 - β (s - glLength a / 2)) * crd k (η (sig.symm
          (expPolar (-(s - glLength a - 1), -(t - glTwist a))))) := by
  rw [gwIsoG_u_cyl]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [← AddCircle.coe_sub, saU_ep, saU_ep]
  have e2 : ((glLength a - s + 1, glTwist a - t) : ℝ × ℝ) =
      (-(s - glLength a - 1), -(t - glTwist a)) := Prod.ext (by ring) (by ring)
  rw [e2]

include hβ in
/-- **The glued map on `S_a` and the anti-gluing determine every coordinate of the section**:
for the neck `j` at `e₂`, if `(a, v)`, `(a, v')` (`0 < |a| < 1/2`) lie in the core `gwIsoK_K`,
`v`, `v'` represent continuous sections `η`, `η'` with matching values, and the glued maps
`⊕_a η`, `⊕_a η'` on `S_a` agree, then `η` and `η'` agree. -/
theorem gwIsoF_coord_eq (hS : gwIso2_IsStd A) {j : Fin A.nn} (hj : A.node j = pt 2) {a : ℂ}
    (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) {v v' : (blocks A δ h0 hmono) 0}
    (hK : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ) (hK' : (a, v') ∈ gwIsoK_K S j δ h0 hmono hβ)
    {η η' : Section E sphereNode} (hc : Continuous η) (hc' : Continuous η')
    (hm : IsMatchingSection sphereNode η) (hm' : IsMatchingSection sphereNode η')
    (hr : IsRep η v) (hr' : IsRep η' v') (he : gwIsoG_u β a η = gwIsoG_u β a η')
    (k : Fin (Module.finrank ℝ E)) (y : S2) : crd k (η y) = crd k (η' y) := by
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  have hR2 : 2 ≤ R := two_le_glLength ha0 ha2
  have hR4 : 4 < R := four_lt_glLength ha0 ha2
  have hcrd : Continuous (crd k : E → ℝ) := (crd k).continuous_of_finiteDimensional
  set f : ℝ × ℝ → ℝ := fun x => crd k (η (nodeU_chart.symm (expPolar x))) -
    crd k (η' (nodeU_chart.symm (expPolar x))) with hf
  set g : ℝ × ℝ → ℝ := fun x => crd k (η (sig.symm (expPolar (-x.1, -x.2)))) -
    crd k (η' (sig.symm (expPolar (-x.1, -x.2)))) with hg
  set c : ℝ := crd k (η (pt 2)) - crd k (η' (pt 2)) with hcdef
  have hfc : Continuous f := by
    have hp : Continuous fun x : ℝ × ℝ => nodeU_chart.symm (expPolar x) :=
      nodeU_continuous_chart_symm.comp continuous_expPolar
    exact (hcrd.comp (hc.comp hp)).sub (hcrd.comp (hc'.comp hp))
  have hgc : Continuous g := by
    have hp : Continuous fun x : ℝ × ℝ => sig.symm (expPolar (-x.1, -x.2)) :=
      gwIsoF_sig_cont.comp (continuous_expPolar.comp (continuous_fst.neg.prodMk
        continuous_snd.neg))
    exact (hcrd.comp (hc.comp hp)).sub (hcrd.comp (hc'.comp hp))
  have hfper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := by
    intro s t n
    simp only [hf, expPolar_add_int]
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg, e, expPolar_add_int]
  -- the remainders of the difference
  set aH : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    neckWL δ h0 hmono 0 (j, k) v - neckWL δ h0 hmono 0 (j, k) v' with haH
  set bH : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v) -
      reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v') with hbH
  have hs0 : A.s0 j = 0 := (hS j).2
  have hs0' : A.s0 (S.πn j) = 0 := (hS (S.πn j)).2
  have hnπ : A.node (S.πn j) = -pt 2 := by rw [S.node_π, hj, gwIso_R_pt2]
  have hrep : ∀ (w : (blocks A δ h0 hmono) 0) (ζ : Section E sphereNode), IsRep ζ w →
      (vl (neckWL δ h0 hmono 0 (j, k) w)) =ᵐ[cyl] fun x => st x.1 *
        (crd k (ζ (nodeU_chart.symm (expPolar x))) - crd k (ζ (pt 2))) := by
    intro w ζ hw
    filter_upwards [(hw.2 j k).2] with x hx
    refine hx.trans ?_
    rw [neckRep_const]
    simp only [vPolar, hs0, add_zero, gwIsoF_polar_pt2 hS hj, hj]
  have hae : (vl aH) =ᵐ[cyl] fun x => st x.1 * (f x - c) := by
    rw [haH, map_sub]
    filter_upwards [Lp.coeFn_sub (VL (neckWL δ h0 hmono 0 (j, k) v))
        (VL (neckWL δ h0 hmono 0 (j, k) v')), hrep v η hr,
      hrep v' η' hr'] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [hf, hcdef]
    ring
  have hbr : ∀ (w : (blocks A δ h0 hmono) 0) (ζ : Section E sphereNode), IsRep ζ w →
      IsMatchingSection sphereNode ζ →
      (vl (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) w))) =ᵐ[cyl] fun x => st (-x.1) *
        (crd k (ζ (sig.symm (expPolar (-x.1, -x.2)))) - crd k (ζ (pt 2))) := by
    intro w ζ hw hmw
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (hw.2 (S.πn j) k).2
    filter_upwards [val_reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) w), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    refine e2.trans ?_
    rw [neckRep_const]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, vPolar, hs0', add_zero, hnπ, gwIsoF_match hmw, zero_sub]
    rcases le_or_gt x.1 0 with hx | hx
    · rw [gwIsoF_polar_pi S hS hj (by simpa using hx)]
      congr 3
      rw [show -x.2 + n = -x.2 + ((n : ℤ) : ℝ) from rfl, expPolar_add_int]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  have hbe : (vl bH) =ᵐ[cyl] fun x => st (-x.1) * (g x - c) := by
    rw [hbH, map_sub]
    filter_upwards [Lp.coeFn_sub (VL (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v)))
        (VL (reflH 0 0 (neckWL δ h0 hmono 0 (S.πn j, k) v'))), hbr v η hr hm, hbr v' η' hr' hm']
      with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [hg, hcdef]
    ring
  -- the anti-glued pair of the difference vanishes
  have hanti0 : ∀ w, (a, w) ∈ gwIsoK_K S j δ h0 hmono hβ →
      (Phi δ h0 hmono hβ hR2 ϑ 0 (gwIsoK_pair S j δ h0 hmono 0 k w)).2 = 0 := fun w hw =>
    ((gwIsoK_K_iff_anti S j hβ ha0 ha2 w).1 hw).2 k
  have hx : gwIsoK_pair S j δ h0 hmono 0 k v - gwIsoK_pair S j δ h0 hmono 0 k v' =
      (c, gwIsoK_qP δ h0 hmono 0 aH, gwIsoK_qN δ h0 hmono 0 bH) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (neckBlock v j k).1 - (neckBlock v' j k).1 = c
      rw [(hr.2 j k).1, (hr'.2 j k).1]
      simp only [neckConst, hj, hcdef]
    · exact (map_sub (gwIsoK_qP δ h0 hmono 0) _ _).symm
    · exact (map_sub (gwIsoK_qN δ h0 hmono 0) _ _).symm
  have hanti : (Phi δ h0 hmono hβ hR2 ϑ 0
      (c, gwIsoK_qP δ h0 hmono 0 aH, gwIsoK_qN δ h0 hmono 0 bH)).2 = 0 := by
    have e : ∀ P P' : (scG δ h0 hmono R) 0, (P - P').2 = P.2 - P'.2 := fun _ _ => rfl
    rw [← hx, map_sub, e, hanti0 v hK, hanti0 v' hK', sub_zero]
  -- the anti-gluing, pointwise
  set F : ℝ × ℝ → ℝ := fun x => (βa β R x.1 - 1) * (st x.1 * (f x - c)) +
    βa β R x.1 * (st (-(x.1 - R)) * (g (x.1 - R, x.2 - ϑ) - c)) with hFdef
  have hFc : Continuous F := by
    have hb : Continuous fun x : ℝ × ℝ => βa β R x.1 :=
      hβ.continuous.comp (continuous_fst.sub continuous_const)
    have hst : Continuous st := Real.smoothTransition.continuous
    exact ((hb.sub continuous_const).mul ((hst.comp continuous_fst).mul (hfc.sub
      continuous_const))).add (hb.mul ((hst.comp (continuous_fst.sub continuous_const).neg).mul
      ((hgc.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))).sub continuous_const)))
  have hFper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t) := by
    intro s t n
    have e : t + n - ϑ = t - ϑ + n := by ring
    simp only [hFdef, hfper, e, hgper]
  have hFae : ∀ᵐ x ∂cyl, x.1 ∈ (univ : Set ℝ) → F x = 0 := by
    have hbs := (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hbe
    filter_upwards [gwIsoF_anti_ae hβ hR2 ϑ c hanti, hae, hbs] with x x1 x2 x3 _
    simp only [Function.comp_apply] at x3
    rw [x2, x3] at x1
    obtain ⟨n, hn⟩ := rot_int ϑ x.2
    simp only [Neck.shT, hn, hgper] at x1
    exact x1
  have hF : ∀ x, F x = 0 := fun x => saU_zero_of_ae hFc hFper isOpen_univ hFae x trivial
  -- the glued map, pointwise
  have hG : ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      β (s - R / 2) * f (s + 1, t) + (1 - β (s - R / 2)) * g (s - R - 1, t - ϑ) = 0 := by
    intro s hs t
    have e := (gwIsoF_u_coord η k hs t).symm.trans ((congrArg (crd k) (congrFun he
      (Sum.inr (⟨⟨s, hs⟩, (t : S1)⟩ : Zcyl R)))).trans (gwIsoF_u_coord η' k hs t))
    simp only [hf, hg]
    linear_combination e
  have hcore : ∀ p : gwIsoT_Core, η p.1 = η' p.1 := fun p => congrFun he (Sum.inl p)
  -- the deduction
  have hf1 : ∀ s, R / 2 + 1 ≤ s → ∀ t, f (s, t) = c := by
    intro s hs t
    have := hF (s, t)
    simp only [hFdef] at this
    rw [βa_zero hβ hs, saU_st_one (s := s) (by linarith)] at this
    linarith
  have hg1 : ∀ u, u ≤ -(R / 2) - 1 → ∀ t, g (u, t) = c := by
    intro u hu t
    have := hF (u + R, t + ϑ)
    simp only [hFdef, add_sub_cancel_right] at this
    rw [βa_one hβ (by linarith), saU_st_one (s := -u) (by linarith)] at this
    linarith
  have hc0 : c = 0 := by
    have := hG (R / 2) ⟨by linarith, by linarith⟩ 0
    rw [sub_self, hβ.half, hf1 _ le_rfl, hg1 _ (by linarith)] at this
    linarith
  have hfz : ∀ d, 1 ≤ d → ∀ t, f (d, t) = 0 := by
    intro d hd t
    by_cases hd' : R / 2 + 1 ≤ d
    · rw [hf1 d hd' t, hc0]
    · push Not at hd'
      have := hG (d - 1) ⟨by linarith, by linarith⟩ t
      rw [sub_add_cancel, hg1 _ (by linarith), hc0, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (gwIsoF_cut_pos hβ (by linarith)).ne'
  have hgz : ∀ u, u ≤ -1 → ∀ t, g (u, t) = 0 := by
    intro u hu t
    by_cases hu' : u ≤ -(R / 2) - 1
    · rw [hg1 u hu' t, hc0]
    · push Not at hu'
      have := hG (u + R + 1) ⟨by linarith, by linarith⟩ (t + ϑ)
      rw [hfz _ (by linarith), mul_zero, zero_add,
        show u + R + 1 - R - 1 = u by ring, add_sub_cancel_right] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 (gwIsoF_cut_lt_one hβ (by linarith))).ne'
  -- every point of the sphere
  by_cases hy2 : y = pt 2
  · rw [hy2]; exact sub_eq_zero.1 hc0
  by_cases hyn : y = -pt 2
  · rw [hyn, gwIsoF_match hm, gwIsoF_match hm']; exact sub_eq_zero.1 hc0
  by_cases hyc : ¬ nodeSa_disc y ∧ ¬ nodeSa_disc (gwIso_R y)
  · exact congrArg (crd k) (hcore ⟨y, hyc⟩)
  rw [not_and_or, not_not, not_not] at hyc
  rcases hyc with hd | hd
  · have hz : nodeU_chart y ≠ 0 := fun h => hy2 ((nodeSa_chi_eq_zero_iff hyn).1 h)
    obtain ⟨d, t, hd1, hdt⟩ := gwIsoF_exp_of_small hz hd.2
    have := hfz d hd1 t
    simp only [hf, hdt, nodeSa_chi_symm_chi hyn] at this
    exact sub_eq_zero.1 this
  · have hRy : nodeU_chart (gwIso_R y) = sig y := gwIso_chi_R hy2
    have hsrc : y ∈ sig.source := (mem_sig_source_iff y).2 hy2
    have hz : sig y ≠ 0 := by
      intro h
      apply hyn
      refine sig.injOn hsrc ((mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm) ?_
      rw [h, nodeSa_sig_neg_pt2]
    obtain ⟨d, t, hd1, hdt⟩ := gwIsoF_exp_of_small hz (hRy ▸ hd.2)
    have := hgz (-d) (by linarith) (-t)
    simp only [hg, neg_neg, hdt, sig.left_inv hsrc] at this
    exact sub_eq_zero.1 this

end Coord

/-! ## 5. Injectivity on the core -/

section Inj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **Two points of the core over `a ≠ 0` with the same glued map have the same section**
(Proposition 3.12, injectivity, on the core `gwIsoK_K` of the self-node), for either point of
the nodal pair carrying the positive coordinates. -/
theorem gwIsoF_eta_eq_K (hS : gwIso2_IsStd A) {a : ℂ} (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2)
    {v v' : (blocks A δ h0 hmono) 0} (hK : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ)
    (hK' : (a, v') ∈ gwIsoK_K S j δ h0 hmono hβ) {η η' : Section E sphereNode}
    (hc : Continuous η) (hc' : Continuous η') (hm : IsMatchingSection sphereNode η)
    (hm' : IsMatchingSection sphereNode η') (hr : IsRep η v) (hr' : IsRep η' v')
    (he : gwIsoG_u β a η = gwIsoG_u β a η') : η = η' := by
  obtain ⟨j', hj', hK1, hK1'⟩ : ∃ j', A.node j' = pt 2 ∧ (a, v) ∈ gwIsoK_K S j' δ h0 hmono hβ ∧
      (a, v') ∈ gwIsoK_K S j' δ h0 hmono hβ := by
    rcases gwIsoKI_node_cases (A := A) j with h | h
    · exact ⟨j, h, hK, hK'⟩
    · refine ⟨S.πn j, by rw [S.node_π, h, gwIso_R_neg_pt2], ?_, ?_⟩
      · exact (gwIsoK_K_rev S j hβ).symm ▸ hK
      · exact (gwIsoK_K_rev S j hβ).symm ▸ hK'
  funext y
  exact (Module.finBasis ℝ E).ext_elem fun k =>
    gwIsoF_coord_eq S hβ hS hj' ha0 ha2 hK1 hK1' hc hc' hm hm' hr hr' he k y

variable {j} (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0)

local notation "SE" => sectionSc A δ h0 hmono hD

include hS in
/-- **`v ↦ ⊕_a η_v` is injective on the core of the splicing over every `a ≠ 0`**
(Proposition 3.12, `Ψ` injective on objects over a fibre `a ≠ 0`). -/
theorem gwIsoF_eta_inj {a : ℂ} (ha0 : a ≠ 0) {x x' : SE 0}
    (hx : (a, x) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core)
    (hx' : (a, x') ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core)
    (he : gwIsoG_u β a (gwIsoU_eta hD x) = gwIsoG_u β a (gwIsoU_eta hD x')) : x = x' := by
  obtain ⟨h1, hK⟩ := (gwIsoKS_core_iff S j hβ hF hD hδ0 a x).1 hx
  obtain ⟨-, hK'⟩ := (gwIsoKS_core_iff S j hβ hF hD hδ0 a x').1 hx'
  refine gwIsoU_eta_inj hD (gwIsoF_eta_eq_K S j hβ hS ha0 (gwIsoKP_a1_half hF h1) hK hK'
    (continuous_of_isContSection (fun _ => rfl) (gwIsoU_eta_spec hD x).1)
    (continuous_of_isContSection (fun _ => rfl) (gwIsoU_eta_spec hD x').1)
    (gwIsoU_eta_spec hD x).2.1 (gwIsoU_eta_spec hD x').2.1 (gwIsoU_eta_spec hD x).2.2
    (gwIsoU_eta_spec hD x').2.2 he)

end Inj

end GWMemoir
