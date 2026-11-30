import GWMemoir.GwIsoLenSplice

/-!
# The glued maps determine the points of the core at the length of `Ψ` (Proposition 3.12)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69) and §2.4 (the gluing and anti-gluing of pp. 45–47), at the
self-node of `sphereNode`, for the constant map `u ≡ 0` into `Q = E`.

On the core `gwIsoFC_K` the anti-gluing has the length `L = φ(|a|) + 2` of the gluing of
`Ψ(a, v) = ⊕_a η_v` (in the atlas readings).  With matching lengths, `⊕_a` and the remainder part
of `⊖_a` determine the node pair only up to its constant `c`; the circle-average part of `⊖_a`
determines `c`.  The argument, for the difference of two points with the same glued map:

* the core gives `π_a x = x` for the node pair `x`, so `c = [v]_{L/2}` for the glued class `v`
  of `x` (the formula (2.6) for `Φ_a⁻¹`); the glued map vanishes on the depths `[1, R + 1]`,
  hence `[v]_{L/2} = 0` and `c = 0` (`Neck.trH_eq_zero_of_vanish`);
* at every depth `d ∈ [1, R + 1]` the glued map and the remainder part of `⊖_a` are the two
  equations `β x + (1 - β) y = 0`, `(β - 1) x + β y = 0` with determinant
  `-((1 - β)² + β²) ≠ 0`, so the readings vanish there; beyond, the anti-gluing alone gives it;
* on the core of `S_a` the glued map is `η` itself.

* **`gwIsoLI_coord_eq`**, **`gwIsoLI_eta_eq_K`**: two points `(a, v)`, `(a, v')` of `gwIsoFC_K`
  with `a ≠ 0` whose sections have the same glued map on `S_a` have the same section.
* **`gwIsoLI_eta_inj`**: for points of the core of `gwIsoLS_splicing`, `⊕_a η_v = ⊕_a η_{v'}`
  forces `v = v'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The coordinates of the difference -/

section Coord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "st" => Real.smoothTransition
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)
local notation "VL" => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)

/-- The two equations `β x + (1 - β) y = 0` and `(β - 1) x + β y = 0` force `x = y = 0`. -/
lemma gwIsoLI_solve {b X Y : ℝ} (e1 : (b - 1) * X + b * Y = 0) (e2 : b * X + (1 - b) * Y = 0) :
    X = 0 ∧ Y = 0 := by
  have hp : 0 < (1 - b) ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (2 * b - 1)]
  have hX : ((1 - b) ^ 2 + b ^ 2) * X = 0 := by linear_combination (b - 1) * e1 + b * e2
  have hY : ((1 - b) ^ 2 + b ^ 2) * Y = 0 := by linear_combination b * e1 + (1 - b) * e2
  exact ⟨(mul_eq_zero.1 hX).resolve_left hp.ne', (mul_eq_zero.1 hY).resolve_left hp.ne'⟩

include hβ in
/-- **The glued map on `S_a` and the anti-gluing at the length `φ(|a|) + 2` determine every
coordinate of the section**: for the neck `j` at `e₂`, if `(a, v)`, `(a, v')`
(`0 < |a| < 1/2`) lie in the core `gwIsoFC_K`, `v`, `v'` represent continuous sections `η`,
`η'` with matching values, and the glued maps `⊕_a η`, `⊕_a η'` on `S_a` agree, then `η` and
`η'` agree. -/
theorem gwIsoLI_coord_eq (hS : gwIso2_IsStd A) {j : Fin A.nn} (hj : A.node j = pt 2) {a : ℂ}
    (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2) {v v' : (blocks A δ h0 hmono) 0}
    (hK : (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ) (hK' : (a, v') ∈ gwIsoFC_K S j δ h0 hmono hβ)
    {η η' : Section E sphereNode} (hc : Continuous η) (hc' : Continuous η')
    (hm : IsMatchingSection sphereNode η) (hm' : IsMatchingSection sphereNode η')
    (hr : IsRep η v) (hr' : IsRep η' v') (he : gwIsoG_u β a η = gwIsoG_u β a η')
    (k : Fin (Module.finrank ℝ E)) (y : S2) : crd k (η y) = crd k (η' y) := by
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  have hR2 : 2 ≤ R := two_le_glLength ha0 ha2
  have hL2 : 2 ≤ R + 2 := gwIsoFC_two_le ⟨ha0, ha2⟩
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
  -- the anti-glued pair of the difference vanishes, at the length `R + 2`
  have hanti0 : ∀ w, (a, w) ∈ gwIsoFC_K S j δ h0 hmono hβ →
      (Phi δ h0 hmono hβ hL2 ϑ 0 (gwIsoK_pair S j δ h0 hmono 0 k w)).2 = 0 := fun w hw =>
    ((gwIsoFC_K_iff_anti S j hβ ha0 ha2 w).1 hw).2 k
  set X : (scPair δ h0 hmono) 0 :=
    (c, gwIsoK_qP δ h0 hmono 0 aH, gwIsoK_qN δ h0 hmono 0 bH) with hXdef
  have hx : gwIsoK_pair S j δ h0 hmono 0 k v - gwIsoK_pair S j δ h0 hmono 0 k v' = X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (neckBlock v j k).1 - (neckBlock v' j k).1 = c
      rw [(hr.2 j k).1, (hr'.2 j k).1]
      simp only [neckConst, hj, hcdef]
    · exact (map_sub (gwIsoK_qP δ h0 hmono 0) _ _).symm
    · exact (map_sub (gwIsoK_qN δ h0 hmono 0) _ _).symm
  have hanti : (Phi δ h0 hmono hβ hL2 ϑ 0 X).2 = 0 := by
    have e : ∀ P P' : (scG δ h0 hmono (R + 2)) 0, (P - P').2 = P.2 - P'.2 := fun _ _ => rfl
    rw [← hx, map_sub, e, hanti0 v hK, hanti0 v' hK', sub_zero]
  -- the anti-gluing remainder, pointwise
  set F : ℝ × ℝ → ℝ := fun x => (βa β (R + 2) x.1 - 1) * (st x.1 * (f x - c)) +
    βa β (R + 2) x.1 * (st (-(x.1 - (R + 2))) * (g (x.1 - (R + 2), x.2 - ϑ) - c)) with hFdef
  have hFc : Continuous F := by
    have hb : Continuous fun x : ℝ × ℝ => βa β (R + 2) x.1 :=
      hβ.continuous.comp (continuous_fst.sub continuous_const)
    have hst : Continuous st := Real.smoothTransition.continuous
    exact ((hb.sub continuous_const).mul ((hst.comp continuous_fst).mul (hfc.sub
      continuous_const))).add (hb.mul ((hst.comp (continuous_fst.sub continuous_const).neg).mul
      ((hgc.comp ((continuous_fst.sub continuous_const).prodMk
        (continuous_snd.sub continuous_const))).sub continuous_const)))
  have hFper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t) := by
    intro s t n
    have e : t + n - ϑ = t - ϑ + n := by ring
    have hfper : f (s, t + n) = f (s, t) := by simp only [hf, expPolar_add_int]
    simp only [hFdef, hfper, e, hgper]
  have hFae : ∀ᵐ x ∂cyl, x.1 ∈ (univ : Set ℝ) → F x = 0 := by
    have hbs := (measurePreserving_shT (R + 2) ϑ).quasiMeasurePreserving.ae_eq_comp hbe
    filter_upwards [gwIsoF_anti_ae hβ hL2 ϑ c hanti, hae, hbs] with x x1 x2 x3 _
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
  -- the constant: `c = [v]_{L/2}` for the glued class `v`, and `v` vanishes on `[1, R + 1]`
  set U : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    c • toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ (R + 2)) +
      (mulHL _ (m1 hβ (R + 2) (3 + 0)) aH + mulHL _ (m2 hβ (R + 2) (3 + 0))
        (shH (R + 2) ϑ bH)) with hUdef
  have hpi : piLvl δ h0 hmono hβ hL2 ϑ 0 X = X :=
    (piLvl_eq_self_iff δ h0 hmono hβ hL2 ϑ 0 X).2 hanti
  have hTZ : TZ δ h0 hmono hL2 0 (Phi δ h0 hmono hβ hL2 ϑ 0 X).1 =
      Neck.trH (hm3 0) ((R + 2) / 2) U := by
    rw [hXdef, phi_apply, hUdef]
    simp only [map_add, map_smul]
    rw [add_assoc]
    rfl
  have hcT : c = Neck.trH (hm3 0) ((R + 2) / 2) U := by
    have e1 := congrArg Prod.fst hpi
    have e2 : (piLvl δ h0 hmono hβ hL2 ϑ 0 X).1 =
        TZ δ h0 hmono hL2 0 (Phi δ h0 hmono hβ hL2 ϑ 0 X).1 - 0 := rfl
    rw [e2, sub_zero, hTZ] at e1
    exact e1.symm
  set G : ℝ × ℝ → ℝ := fun x => c * chiZ (R + 2) x.1 + (βa β (R + 2) x.1 * (st x.1 * (f x - c)) +
    (1 - βa β (R + 2) x.1) * (st (-(x.1 - (R + 2))) * (g (x.1 - (R + 2), x.2 - ϑ) - c)))
    with hGdef
  have hGU : (vl U) =ᵐ[cyl] G := by
    have hbs := (measurePreserving_shT (R + 2) ϑ).quasiMeasurePreserving.ae_eq_comp hbe
    rw [hUdef, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • VL (toH (3 + 0) (δ_nonneg δ h0 hmono 0)
        (isTest_chiZ (R + 2)))) (VL (mulHL _ (m1 hβ (R + 2) (3 + 0)) aH +
        mulHL _ (m2 hβ (R + 2) (3 + 0)) (shH (R + 2) ϑ bH))),
      Lp.coeFn_smul c (VL (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ (R + 2)))),
      val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_chiZ (R + 2)),
      val_mulHL_add (m1 hβ (R + 2) (3 + 0)) (m2 hβ (R + 2) (3 + 0)) aH (shH (R + 2) ϑ bH), hae,
      val_shH (R + 2) ϑ bH, hbs] with x x1 x2 x3 x4 x5 x6 x7
    have x3' : (VL (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ (R + 2))) : ℝ × ℝ → ℝ) x =
        chiZ (R + 2) x.1 := x3
    rw [x1, Pi.add_apply, x2, Pi.smul_apply, x3', x4, x5, x6]
    simp only [Function.comp_apply] at x7
    rw [x7]
    obtain ⟨n, hn⟩ := rot_int ϑ x.2
    simp only [Neck.shT, hn, hgper, hGdef, smul_eq_mul]
  have hG0 : ∀ s ∈ Icc (1 : ℝ) (R + 1), ∀ t, G (s, t) = 0 := by
    intro s hs t
    have h1 := hG (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
    have eb : βa β (R + 2) s = β (s - 1 - R / 2) := by
      simp only [βa]; congr 1; ring
    have eg : s - 1 - R - 1 = s - (R + 2) := by ring
    simp only [hGdef]
    rw [chiZ_one ⟨by linarith [hs.1], by linarith [hs.2]⟩, saU_st_one (s := s) hs.1,
      saU_st_one (s := -(s - (R + 2))) (by linarith [hs.2]), eb]
    rw [sub_add_cancel, eg] at h1
    linear_combination h1
  have hc0 : c = 0 := by
    rw [hcT, show (R + 2) / 2 = R / 2 - (-1) by ring, ← Neck.trH_shH (hm3 0) (R / 2) (-1) 0 U]
    refine Neck.trH_eq_zero_of_vanish (hm3 0) (R / 2) (I := Ioo 0 R) (mult_ηZ R (3 + 0))
      (fun s hs => ?_) ?_ ?_
    · simp only [mem_Ioo, not_and_or, not_lt] at hs
      rcases hs with hs | hs
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos hs]
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos (show R - s ≤ 0 by linarith)]
    · simp only [ηZ]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · have hq := (measurePreserving_shT (-1) 0).quasiMeasurePreserving.ae_eq_comp hGU
      filter_upwards [val_shH (-1) 0 U, hq] with x x1 x2 hx
      rw [x1]
      simp only [Function.comp_apply] at x2
      rw [x2]
      have e : Neck.shT (-1) 0 x = (x.1 + 1, rot 0 x.2) := by
        simp only [Neck.shT, sub_neg_eq_add]
      rw [e]
      exact hG0 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _
  -- the deduction
  have hmid : ∀ s ∈ Icc (0 : ℝ) R, ∀ t, f (s + 1, t) = 0 ∧ g (s - R - 1, t - ϑ) = 0 := by
    intro s hs t
    have h1 := hF (s + 1, t)
    simp only [hFdef, hc0, sub_zero] at h1
    have eb : βa β (R + 2) (s + 1) = β (s - R / 2) := by
      simp only [βa]; congr 1; ring
    have eg : s + 1 - (R + 2) = s - R - 1 := by ring
    rw [saU_st_one (s := s + 1) (by linarith [hs.1]),
      saU_st_one (s := -(s + 1 - (R + 2))) (by linarith [hs.2]), eb, eg] at h1
    have h2 := hG s hs t
    exact gwIsoLI_solve (b := β (s - R / 2)) (X := f (s + 1, t)) (Y := g (s - R - 1, t - ϑ))
      (by linear_combination h1) (by linear_combination h2)
  have hf1 : ∀ s, (R + 2) / 2 + 1 ≤ s → ∀ t, f (s, t) = 0 := by
    intro s hs t
    have := hF (s, t)
    simp only [hFdef, hc0, sub_zero] at this
    rw [βa_zero hβ hs, saU_st_one (s := s) (by linarith)] at this
    linarith
  have hg1 : ∀ u, u ≤ -((R + 2) / 2) - 1 → ∀ t, g (u, t) = 0 := by
    intro u hu t
    have := hF (u + (R + 2), t + ϑ)
    simp only [hFdef, add_sub_cancel_right, hc0, sub_zero] at this
    rw [βa_one hβ (by linarith), saU_st_one (s := -u) (by linarith)] at this
    linarith
  have hfz : ∀ d, 1 ≤ d → ∀ t, f (d, t) = 0 := by
    intro d hd t
    by_cases hd' : (R + 2) / 2 + 1 ≤ d
    · exact hf1 d hd' t
    · push Not at hd'
      have := (hmid (d - 1) ⟨by linarith, by linarith⟩ t).1
      rwa [sub_add_cancel] at this
  have hgz : ∀ u, u ≤ -1 → ∀ t, g (u, t) = 0 := by
    intro u hu t
    by_cases hu' : u ≤ -((R + 2) / 2) - 1
    · exact hg1 u hu' t
    · push Not at hu'
      have := (hmid (u + R + 1) ⟨by linarith, by linarith⟩ (t + ϑ)).2
      rwa [show u + R + 1 - R - 1 = u by ring, add_sub_cancel_right] at this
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

/-! ## 2. Injectivity on the core -/

section Inj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **Two points of the core at the length `φ(|a|) + 2` over `a ≠ 0` with the same glued map have
the same section** (Proposition 3.12, injectivity, on `gwIsoFC_K`), for either point of the nodal
pair carrying the positive coordinates. -/
theorem gwIsoLI_eta_eq_K (hS : gwIso2_IsStd A) {a : ℂ} (ha0 : a ≠ 0) (ha2 : ‖a‖ < 1 / 2)
    {v v' : (blocks A δ h0 hmono) 0} (hK : (a, v) ∈ gwIsoFC_K S j δ h0 hmono hβ)
    (hK' : (a, v') ∈ gwIsoFC_K S j δ h0 hmono hβ) {η η' : Section E sphereNode}
    (hc : Continuous η) (hc' : Continuous η') (hm : IsMatchingSection sphereNode η)
    (hm' : IsMatchingSection sphereNode η') (hr : IsRep η v) (hr' : IsRep η' v')
    (he : gwIsoG_u β a η = gwIsoG_u β a η') : η = η' := by
  obtain ⟨j', hj', hK1, hK1'⟩ : ∃ j', A.node j' = pt 2 ∧
      (a, v) ∈ gwIsoFC_K S j' δ h0 hmono hβ ∧ (a, v') ∈ gwIsoFC_K S j' δ h0 hmono hβ := by
    rcases gwIsoKI_node_cases (A := A) j with h | h
    · exact ⟨j, h, hK, hK'⟩
    · refine ⟨S.πn j, by rw [S.node_π, h, gwIso_R_neg_pt2], ?_, ?_⟩
      · exact (gwIsoFC_K_rev S j hβ).symm ▸ hK
      · exact (gwIsoFC_K_rev S j hβ).symm ▸ hK'
  funext y
  exact (Module.finBasis ℝ E).ext_elem fun k =>
    gwIsoLI_coord_eq S hβ hS hj' ha0 ha2 hK1 hK1' hc hc' hm hm' hr hr' he k y

variable {j} (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0)

local notation "SE" => sectionSc A δ h0 hmono hD

include hS in
/-- **`v ↦ ⊕_a η_v` is injective on the core of the splicing at the length `φ(|a|) + 2`, over
every `a ≠ 0`** (Proposition 3.12, `Ψ` injective on objects over a fibre `a ≠ 0`). -/
theorem gwIsoLI_eta_inj {a : ℂ} (ha0 : a ≠ 0) {x x' : SE 0}
    (hx : (a, x) ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core)
    (hx' : (a, x') ∈ (gwIsoLS_splicing S j hβ hF hD hδ0).core)
    (he : gwIsoG_u β a (gwIsoU_eta hD x) = gwIsoG_u β a (gwIsoU_eta hD x')) : x = x' := by
  obtain ⟨h1, hK⟩ := (gwIsoLS_core_iff S j hβ hF hD hδ0 a x).1 hx
  obtain ⟨-, hK'⟩ := (gwIsoLS_core_iff S j hβ hF hD hδ0 a x').1 hx'
  refine gwIsoU_eta_inj hD (gwIsoLI_eta_eq_K S j hβ hS ha0 (gwIsoKP_a1_half hF h1) hK hK'
    (continuous_of_isContSection (fun _ => rfl) (gwIsoU_eta_spec hD x).1)
    (continuous_of_isContSection (fun _ => rfl) (gwIsoU_eta_spec hD x').1)
    (gwIsoU_eta_spec hD x).2.1 (gwIsoU_eta_spec hD x').2.1 (gwIsoU_eta_spec hD x).2.2
    (gwIsoU_eta_spec hD x').2.2 he)

end Inj

end GWMemoir
