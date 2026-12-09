import GWMemoir.Torus4GlobM5a

/-!
# The splicing isomorphism at `a ≠ 0` on the levels: `π_a` kills `ker ⊕_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49: the
projection `π_a` onto `ker ⊖_a` along `ker ⊕_a`, p. 50), at the constant map from two spheres
joined at a node, on an atlas with the standard neck charts, the shifts `s₀ⱼ = 1` and the gluing
charts, for `0 < |a| < a₁` (`R/2 ≥ σ + 3`, `σ = saSig` beyond the closed discs).

Let `d` represent a continuous section `ζ` with matching nodal values whose glued map vanishes,
`⊕_a ζ = 0`.  Then `ζ` is carried by the far part `s > R/2 - 1` of the two necks
(`GWMemoir.Torus4GlobM5a`), and on the blocks:

* `t4m5_blkX`, `t4m5_blkY`, **`t4m5_sum_ins`**: `d = ∑_k L_k (P_k d)` (no disc blocks, and the
  reinsertion with the cut `σ ≤ R/2 - 2` reproduces the neck blocks);
* `t4m5_V_mid`, `t4m5_V_tr`: the glued function `V` of the node pair `P_k d` vanishes on
  `1 < s < R - 1`, so its mean at `R/2` is `0`;
* `t4m5_pi_eq`: `π_a(P_k d) = (0, [F₃(β_a) V], [τ⁻¹ F₄(β_a) V])`, carried by `s ≤ 1`;
* **`t4mP_ker`**: `π_a d = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "st" => Real.smoothTransition

section Key

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
  (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2)
  {ζ : Section E twoSpheres} {d : (blocks A δ h0 hmono) 0}
  (hm : IsMatchingSection twoSpheres ζ) (hr : IsRep ζ d) (hz : nodeSec_G β a ζ = 0)

local notation "HH" => H (3 + 0) (δ_nonneg δ h0 hmono 0)
local notation "σs" => saSig hG

include hR in
lemma t4m5_sig_lt : glSigma hG < glLength a / 2 := by
  have h2 : 0 ≤ ∑ j, |A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 := le_abs_self (glSigma hG)
  simp only [saSig] at hR
  linarith

include hR in
lemma t4m5_two_lt : 2 < glLength a / 2 := by
  have := saSig_one hG; linarith

/-! ## 1. The neck readings -/

include hA h1 hr in
lemma t4m5_repX (k : Fin (Module.finrank ℝ E)) :
    (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (d.2 (glNodeX A, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (crd k (ζ (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (x.1 + 1, x.2))) -
        crd k (ζ (Sum.inl (pt 2)))) := by
  have hX : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  refine (hr.2 (glNodeX A) k).2.trans (Eventually.of_forall fun x => ?_)
  rw [neckRep_const]
  simp only [vPolar, hA (glNodeX A), hX, h1 (glNodeX A)]

include hA h1 hr in
lemma t4m5_repY (k : Fin (Module.finrank ℝ E)) :
    (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (d.2 (glNodeY A, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (crd k (ζ (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (x.1 + 1, x.2))) -
        crd k (ζ (Sum.inr (pt 2)))) := by
  have hY : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  refine (hr.2 (glNodeY A) k).2.trans (Eventually.of_forall fun x => ?_)
  rw [neckRep_const]
  simp only [vPolar, hA (glNodeY A), hY, h1 (glNodeY A)]

include hr in
lemma t4m5_cX (k : Fin (Module.finrank ℝ E)) :
    (d.2 (glNodeX A, k)).1 = crd k (ζ (Sum.inl (pt 2))) := by
  have hX : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  rw [show (d.2 (glNodeX A, k)).1 = (neckBlock d (glNodeX A) k).1 from rfl, (hr.2 _ k).1,
    neckConst, hX]

include hr hm in
lemma t4m5_cY (k : Fin (Module.finrank ℝ E)) :
    (d.2 (glNodeY A, k)).1 = crd k (ζ (Sum.inl (pt 2))) := by
  have hY : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  rw [show (d.2 (glNodeY A, k)).1 = (neckBlock d (glNodeY A) k).1 from rfl, (hr.2 _ k).1,
    neckConst, hY, saU_match hm]

/-- The pointwise identity behind `d = ∑_k L_k(P_k d)` on a neck. -/
lemma t4m5_pt {σ R s f c : ℝ} (hσ : 1 ≤ σ) (hσR : σ + 1 ≤ R / 2 - 1)
    (hf : s ≤ R / 2 - 1 → f = 0) :
    st s * (f - c) = reinsCut σ s * (st s * (f - c)) - c * saEPsi σ s := by
  rw [saEPsi]
  by_cases hs : s ≤ R / 2 - 1
  · rw [hf hs]
    by_cases hs' : s ≤ σ
    · rw [reinsCut_zero hs']; ring
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
  · rw [reinsCut_one (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]; ring

include hβ hA h1 hG hR hr hz in
/-- **The neck block at `inl e₂` is the reinsertion of the node pair.** -/
lemma t4m5_blkX (k : Fin (Module.finrank ℝ E)) :
    d.2 (glNodeX A, k) = saLamX δ h0 hmono (saSig_nonneg hG) 0 (t4mPair δ h0 hmono 0 k d) := by
  rw [saLamX_apply]
  refine Prod.ext rfl ?_
  change (d.2 (glNodeX A, k)).2 = mulHL _ (mult_reinsCut σs (3 + 0)) (d.2 (glNodeX A, k)).2 -
    (d.2 (glNodeX A, k)).1 • saEP δ h0 hmono (saSig_nonneg hG) 0
  apply valCLM_injective
  apply Lp.ext
  rw [map_sub, map_smul]
  filter_upwards [t4m5_repX hA h1 hr k,
    Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σs (3 + 0)) (d.2 (glNodeX A, k)).2))
      ((d.2 (glNodeX A, k)).1 • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (saSig_nonneg hG) 0)),
    Lp.coeFn_smul (d.2 (glNodeX A, k)).1 (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (saSig_nonneg hG) 0)),
    val_mulHL _ (mult_reinsCut σs (3 + 0)) (d.2 (glNodeX A, k)).2,
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_saEPsi (saSig_nonneg hG))]
    with x e1 e2 e3 e4 e5
  rw [e2, Pi.sub_apply, e3, Pi.smul_apply, e4]
  erw [e5]
  rw [e1, t4m5_cX hr, smul_eq_mul]
  exact t4m5_pt (R := glLength a) (saSig_one hG) (by linarith) fun hs => by
    rw [t4m5_neck_inl hβ hz hs, map_zero]

include hβ hA h1 hG hR hr hz hm in
/-- **The neck block at `inr e₂` is the reinsertion of the node pair.** -/
lemma t4m5_blkY (k : Fin (Module.finrank ℝ E)) :
    d.2 (glNodeY A, k) = saLamY δ h0 hmono (saSig_nonneg hG) 0 (t4mPair δ h0 hmono 0 k d) := by
  rw [saLamY_apply]
  refine Prod.ext ((t4m5_cY hm hr k).trans (t4m5_cX hr k).symm) ?_
  change (d.2 (glNodeY A, k)).2 = mulHL _ (mult_reinsCut σs (3 + 0))
      (reflH 0 0 (reflH 0 0 (d.2 (glNodeY A, k)).2)) -
    (d.2 (glNodeX A, k)).1 • saEP δ h0 hmono (saSig_nonneg hG) 0
  erw [reflH_reflH]
  apply valCLM_injective
  apply Lp.ext
  rw [map_sub, map_smul]
  filter_upwards [t4m5_repY hA h1 hr k,
    Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σs (3 + 0)) (d.2 (glNodeY A, k)).2))
      ((d.2 (glNodeX A, k)).1 • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (saSig_nonneg hG) 0)),
    Lp.coeFn_smul (d.2 (glNodeX A, k)).1 (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (saSig_nonneg hG) 0)),
    val_mulHL _ (mult_reinsCut σs (3 + 0)) (d.2 (glNodeY A, k)).2,
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_saEPsi (saSig_nonneg hG))]
    with x e1 e2 e3 e4 e5
  rw [e2, Pi.sub_apply, e3, Pi.smul_apply, e4]
  erw [e5]
  rw [e1, t4m5_cX hr, ← saU_match hm, smul_eq_mul]
  exact t4m5_pt (R := glLength a) (saSig_one hG) (by linarith) fun hs => by
    rw [t4m5_neck_inr hβ hz hs, map_zero]

/-! ## 2. `d = ∑_k L_k(P_k d)` -/

include hβ hA h1 hG hR hr hz in
/-- **No disc blocks**: `ζ` vanishes on the closed discs. -/
lemma t4m5_fst : d.1 = 0 := by
  funext ik
  obtain ⟨i, k⟩ := ik
  apply valCLM_injective
  refine Lp.ext ((hr.1 i k).trans ?_)
  filter_upwards [val_zero_ae (k := 3) (hd := δ_nonneg δ h0 hmono 0)] with p hp
  erw [hp]
  simp only [discRep, tcc_const (q := q), Pi.zero_apply]
  by_cases hc : discCut p = 0
  · rw [hc, zero_mul]
  · rw [t4m5_van_disc hβ hz hA h1 hG (glSigma_spec hG) (t4m5_sig_lt hG hR) (t4m5_two_lt hG hR) i
      (tsupport_discCut (subset_tsupport _ hc)), map_zero, mul_zero]

include hβ hA h1 hG hR hr hz hm in
/-- **`d = ∑_k L_k(P_k d)`.** -/
theorem t4m5_sum_ins :
    ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k (t4mPair δ h0 hmono 0 k d) = d := by
  let fstB : (blocks A δ h0 hmono) 0 →L[ℝ]
      (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono) 0 :=
    ContinuousLinearMap.fst ℝ _ _
  let sndB : Fin A.nn × Fin (Module.finrank ℝ E) → ((blocks A δ h0 hmono) 0 →L[ℝ]
      (Neck.scCylC δ h0 hmono) 0) := fun jk =>
    (ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)
  refine Prod.ext ?_ (funext fun jk => ?_)
  · change fstB (∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k (t4mPair δ h0 hmono 0 k d)) = d.1
    rw [map_sum]
    refine (Finset.sum_eq_zero fun k _ => ?_).trans (t4m5_fst hβ hA h1 hG hR hr hz).symm
    exact saIns_fst δ h0 hmono (saSig_nonneg hG) 0 k _
  · obtain ⟨j, k'⟩ := jk
    change sndB (j, k') (∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k
      (t4mPair δ h0 hmono 0 k d)) = d.2 (j, k')
    rw [map_sum, Finset.sum_eq_single k']
    · change (saIns A δ h0 hmono (saSig_nonneg hG) 0 k' (t4mPair δ h0 hmono 0 k' d)).2 (j, k') = _
      rcases sa_neck_cases hG j with rfl | rfl
      · rw [saIns_x]; exact (t4m5_blkX hβ hA h1 hG hR hr hz k').symm
      · rw [saIns_y]; exact (t4m5_blkY hβ hA h1 hG hR hm hr hz k').symm
    · intro k _ hk
      exact saIns_other δ h0 hmono _ 0 k (fun h => hk h.1.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. `L_k(π_a(P_k d)) = 0` -/

lemma t4m5_van_mono {I J : Set ℝ} {u : Lp ℝ 2 cyl} (h : Van I u) (hJ : J ⊆ I) : Van J u := by
  filter_upwards [h] with x hx hxJ
  exact hx (hJ hxJ)

include hβ ha0 ha hA h1 hG hR hm hr hz in
/-- **The reinsertion of `π_a(P_k d)` vanishes.** -/
theorem t4m5_ins_pi (k : Fin (Module.finrank ℝ E)) :
    saIns A δ h0 hmono (saSig_nonneg hG) 0 k
      (piLvl δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0 (t4mPair δ h0 hmono 0 k d)) =
        0 := by
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  have hR2 : 2 ≤ R := two_le_glLength ha0 ha
  have hR4 : 4 ≤ R := (four_lt_glLength ha0 ha).le
  set c : ℝ := (d.2 (glNodeX A, k)).1 with hcdef
  set aH : HH := (d.2 (glNodeX A, k)).2 with haH
  set bH : HH := reflH 0 0 (d.2 (glNodeY A, k)).2 with hbH
  set PX := twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
  set PY := twoSpheres.polar (nodeChart (Sum.inr (pt 2)))
  set f : ℝ × ℝ → ℝ := fun x => crd k (ζ (PX (x.1 + 1, x.2))) with hf
  set g : ℝ × ℝ → ℝ := fun x => crd k (ζ (PY (-x.1 + 1, -x.2))) with hg
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg, PY, e, polar_nodeChart_inr, expPolar_add_int]
  have ha' : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) aH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (f x - c) := by
    filter_upwards [t4m5_repX hA h1 hr k] with x hx
    rw [hx, hcdef, t4m5_cX hr k]
  have hb' : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) bH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (-x.1) * (g x - c) := by
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp
      (t4m5_repY hA h1 hr k)
    filter_upwards [val_reflH 0 0 (d.2 (glNodeY A, k)).2, h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    rw [e2]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    rw [hcdef, t4m5_cX hr k, ← saU_match hm]
    simp only [rfT, hn, zero_sub, hg, PY, polar_nodeChart_inr, expPolar_add_int]
  set V : HH := c • toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R) +
    mulHL _ (m1 hβ R (3 + 0)) aH + mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ bH) with hV
  -- the value of `V`
  have hbs := (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp hb'
  have hval : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      c * chiZ R x.1 + βa β R x.1 * (st x.1 * (f x - c)) +
        (1 - βa β R x.1) * (st (-(x.1 - R)) * (g (x.1 - R, x.2 - ϑ) - c)) := by
    rw [hV, map_add, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (c • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R)) +
        valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m1 hβ R (3 + 0)) aH))
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ bH))),
      Lp.coeFn_add (c • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R)))
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (mulHL _ (m1 hβ R (3 + 0)) aH)),
      Lp.coeFn_smul c (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (toH (3 + 0) (δ_nonneg δ h0 hmono 0) (isTest_chiZ R))),
      val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_chiZ R),
      val_mulHL _ (m1 hβ R (3 + 0)) aH, val_mulHL _ (m2 hβ R (3 + 0)) (shH R ϑ bH),
      val_shH R ϑ bH, ha', hbs] with y e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply]
    erw [e4]
    rw [e5, e6, e7, e8, smul_eq_mul]
    have e10 := e9
    simp only [Function.comp_apply] at e10
    rw [e10]
    obtain ⟨n, hn⟩ := rot_int ϑ y.2
    simp only [Neck.shT, hn, hgper]
  -- `V` vanishes on `1 < s < R - 1`
  have hmid : Van (Ioo 1 (R - 1)) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V) := by
    filter_upwards [hval] with y hy hyI
    rw [hy, chiZ_one ⟨by linarith [hyI.1], by linarith [hyI.2]⟩,
      Real.smoothTransition.one_of_one_le hyI.1.le,
      Real.smoothTransition.one_of_one_le (by linarith [hyI.2])]
    have e := congrArg (crd k) (t4m5_glue_coord hβ hz y.1 y.2)
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at e
    have e2 : g (y.1 - R, y.2 - ϑ) =
        crd k (ζ (PY (glLength a - y.1 + 1, glTwist a - y.2))) := by
      simp only [hg]
      congr 3
      ext <;> simp <;> ring
    rw [e2]
    simp only [hf]
    linear_combination e
  -- its mean at `R/2` vanishes
  have htr : trH (hm3 0) (R / 2) V = 0 := by
    have hmid' : Van (Ioo (R / 2 - 1) (R / 2 + 1)) (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) V) :=
      t4m5_van_mono hmid fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e : trH (hm3 0) (R / 2) V = trH (hm3 0) 1 (shH (1 - R / 2) 0 V) := by
      rw [trH_shH, show (1 : ℝ) - (1 - R / 2) = R / 2 by ring]
    rw [e]
    refine trH_eq_zero_of_vanish (hm3 0) 1 (I := Ioo 0 2) (mult_ηZ 2 (3 + 0)) (fun s hs => ?_)
      ?_ (van_shH hmid' (1 - R / 2) 0 fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    · simp only [mem_Ioo, not_and_or, not_lt] at hs
      rcases hs with hs | hs
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos hs]
      · simp [ηZ, Real.smoothTransition.zero_of_nonpos (show 2 - s ≤ 0 by linarith)]
    · simp only [ηZ]
      rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  -- the formula for `π_a(P_k d)`
  have hP1 : (Phi δ h0 hmono hβ hR2 ϑ 0 (t4mPair δ h0 hmono 0 k d)).1 =
      qZ δ h0 hmono (R := R) 0 V := rfl
  have hpi : piLvl δ h0 hmono hβ hR2 ϑ 0 (t4mPair δ h0 hmono 0 k d) =
      ((0 : ℝ), qP δ h0 hmono 0 (mulHL _ (m3 hβ R (3 + 0)) V),
        qN δ h0 hmono 0 (shH (-R) (-ϑ) (mulHL _ (m4 hβ R (3 + 0)) V))) := by
    have e : gIn δ h0 hmono (R := R) 0 (qrV δ h0 hmono 0
        (Phi δ h0 hmono hβ hR2 ϑ 0 (t4mPair δ h0 hmono 0 k d))) =
        (qZ δ h0 hmono (R := R) 0 V, (0 : ℝ), (0 : (scCyl δ h0 hmono) 0)) := by
      change ((Phi δ h0 hmono hβ hR2 ϑ 0 (t4mPair δ h0 hmono 0 k d)).1, 0) = _
      rw [hP1]; rfl
    change Psi δ h0 hmono hβ hR2 ϑ 0 (gIn δ h0 hmono (R := R) 0 (qrV δ h0 hmono 0
        (Phi δ h0 hmono hβ hR2 ϑ 0 (t4mPair δ h0 hmono 0 k d)))) = _
    rw [e]
    erw [psi_apply]
    have hT : TZ δ h0 hmono hR2 0 (qZ δ h0 hmono (R := R) 0 V) = 0 := htr
    rw [hT]
    refine Prod.ext (sub_zero _) (Prod.ext ?_ ?_)
    · change PP δ h0 hmono hβ hR2 0 (qZ δ h0 hmono (R := R) 0 V) - (0 - 0 : ℝ) • _ -
        WP δ h0 hmono hβ (R := R) 0 0 = _
      rw [sub_zero, zero_smul, sub_zero, map_zero, sub_zero]
      rfl
    · change PN δ h0 hmono hβ hR2 ϑ 0 (qZ δ h0 hmono (R := R) 0 V) - (0 - 0 : ℝ) • _ +
        WN δ h0 hmono hβ (R := R) ϑ 0 0 = _
      rw [sub_zero, zero_smul, sub_zero, map_zero, add_zero]
      rfl
  rw [hpi]
  refine t4m5_ins_far δ h0 hmono hG k ?_ ?_
  · refine van_mulHL hmid _ fun s hs hs' => ?_
    simp only [mem_Ioi] at hs
    simp only [mem_Ioo, not_and, not_lt] at hs'
    rw [βa_zero hβ (by linarith [hs' hs]), F3_zero]
  · refine van_shH (I := Iio (R - 1)) (van_mulHL hmid _ fun s hs hs' => ?_) (-R) (-ϑ)
      fun s hs => by simp only [mem_Iio] at hs ⊢; linarith
    simp only [mem_Iio] at hs
    simp only [mem_Ioo, not_and, not_lt] at hs'
    have hs1 : s ≤ 1 := by
      by_contra h
      exact absurd (hs' (not_le.1 h)) (not_le.2 hs)
    rw [βa_one hβ (by linarith), F4_one]

/-! ## 4. `π_a` kills `ker ⊕_a` -/

include hβ ha0 ha hA h1 hG hR hm hr hz in
/-- **`π_a d = 0`** when `d` represents a continuous section with matching nodal values whose
glued map vanishes. -/
theorem t4mP_ker : t4mP δ h0 hmono hβ hG a 0 d = 0 := by
  rw [t4mP_apply, t4m5_piOp_eq δ h0 hmono hβ ha0 ha]
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero (fun k _ => t4m5_ins_pi hβ ha0 ha hA h1 hG hR hm hr hz k),
    t4m5_sum_ins hβ hA h1 hG hR hm hr hz, zero_sub, add_neg_cancel]

end Key

end GWMemoir
