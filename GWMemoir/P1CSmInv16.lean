import GWMemoir.P1CSmInv15

/-!
# The splicing projection of two spheres with the reinsertion cut a parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49 and the
projection `π_a` onto `K_a` along `ker ⊕_a`, pp. 45–50), at the constant map from two spheres
joined at a node, for the inverse of the corner chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1` (Lemma 3.17, pp. 72–74).

The projection `t4mP` of `GWMemoir.Torus4GlobM5a` reinserts the node pairs with the cut
`σ = saSig hG`, whose far bound is a choice made from `GlueCharts`; its inverse property
(`t4m5_inv_eq`) holds for `|a| < saA1 hG`.  The corner charts cut their gluing parameters with the
constants of the chart on the chain (`ntSpA1 C`), and the atlases of `twoSpheres` read at the two
nodes (`p1csA1`, `p1csA2`) share the far bound of the chain.  Here the same operator is built
with the cut `σ ≥ 1` a parameter:

* **`p1gP`**, **`p1gPOp`**: `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)` with the cut `σ`;
  `p1gP_of_saK`: it fixes the core `K_a`;
* **`p1gP_ker`**: `π_a d = 0` when `d` represents a continuous section with matching nodal values
  and vanishing glued map, for a far bound `σ₁ ≤ σ` of the discs (`FarBound A σ₁`) and
  `σ + 3 ≤ R/2`;
* **`p1g5_inv_eq`**: then `π_a v = t4mBlk (⊕_a η)` for `v` representing `η`;
* **`p1gPOp_isScFam`**: `a ↦ π_a` is in the class `IsScFam n` on `|a| < 1/2` for every `n`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "st" => Real.smoothTransition

lemma p1g_nn {σ : ℝ} (hσ : 1 ≤ σ) : 0 ≤ σ := zero_le_one.trans hσ

/-! ## 1. The projection with the cut `σ` -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hG : GlueCharts A) {σ : ℝ} (hσ : 1 ≤ σ)

/-- **The splicing projection on the blocks, level `n`**:
`π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)` (`P_k` the node pair, `L_k` the reinsertion with the
cut `σ ≥ 1`); `π_a = id` on the node pairs unless `0 < |a| < 1/2`. -/
def p1gP (a : ℂ) (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (saIns A δ h0 hmono (p1g_nn hσ) n k).comp
    ((Glue249.piOp δ h0 hmono hβ a n - ContinuousLinearMap.id ℝ _).comp
      (t4mPair δ h0 hmono n k))

lemma p1gP_apply (a : ℂ) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    p1gP δ h0 hmono hβ hσ a n v = v + ∑ k, saIns A δ h0 hmono (p1g_nn hσ) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) -
        t4mPair δ h0 hmono n k v) := by
  simp [p1gP]

/-- `π_a` commutes with the inclusions of the levels. -/
lemma p1gP_incl (a : ℂ) (m : ℕ) (v : (blocks A δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).incl m (p1gP δ h0 hmono hβ hσ a (m + 1) v) =
      p1gP δ h0 hmono hβ hσ a m ((blocks A δ h0 hmono).incl m v) := by
  rw [p1gP_apply, p1gP_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [saIns_incl, map_sub, (Glue249.piOp δ h0 hmono hβ a).incl_comm, t4mPair_incl]

/-- **`π_a` on the blocks as an sc-operator.** -/
def p1gPOp (a : ℂ) : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := p1gP δ h0 hmono hβ hσ a n
  incl_comm m v := p1gP_incl δ h0 hmono hβ hσ a m v

lemma p1gP_toBase (a : ℂ) (m : ℕ) (v : (blocks A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m (p1gP δ h0 hmono hβ hσ a m v) =
      p1gP δ h0 hmono hβ hσ a 0 ((blocks A δ h0 hmono).toBase m v) :=
  (p1gPOp δ h0 hmono hβ hσ a).toBase_comm m v

/-- **`π_a` fixes the core**: `π_a v = v` for `v ∈ K_a`. -/
lemma p1gP_of_saK {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {v : (blocks A δ h0 hmono) 0}
    (hK : SaK A δ h0 hmono hβ a v) : p1gP δ h0 hmono hβ hσ a 0 v = v := by
  rw [p1gP_apply]
  conv_rhs => rw [← add_zero v]
  congr 1
  refine Finset.sum_eq_zero fun k _ => ?_
  have e := hK k
  rw [piSc_of_mem hβ ⟨ha0, ha⟩] at e
  have e' : piLvl δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0
      (t4mPair δ h0 hmono 0 k v) = t4mPair δ h0 hmono 0 k v := e
  rw [t4m5_piOp_eq δ h0 hmono hβ ha0 ha, e', sub_self, map_zero]

include hG in
/-- **The reinsertion does not see a pair carried by `s ≤ 1`**: for `x = (0, [U], [W])` with `U`
vanishing on `s > 1` and `W` on `s < -1`, `L_k x = 0` (the cut `σ ≥ 1`). -/
lemma p1g5_ins_far (k : Fin (Module.finrank ℝ E)) {U W : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)}
    (hU : Van (Ioi 1) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) U))
    (hW : Van (Iio (-1)) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) W)) :
    saIns A δ h0 hmono (p1g_nn hσ) 0 k
      (((0 : ℝ), Neck.qP δ h0 hmono 0 U, Neck.qN δ h0 hmono 0 W) : (Neck.scPair δ h0 hmono) 0) =
        0 := by
  have hX : saLX δ h0 hmono (p1g_nn hσ) 0 (Neck.qPo 3 δ h0 hmono 0 U) = 0 := by
    rw [saLX_mk]
    exact eq_zero_of_van_univ (van_mulHL hU _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))
  have hY : saLY δ h0 hmono (p1g_nn hσ) 0 (Neck.qNo 3 δ h0 hmono 0 W) = 0 := by
    rw [saLY_mk]
    refine eq_zero_of_van_univ (van_mulHL (I := Ioi 1) (van_reflH hW 0 0 fun s hs => by
      simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))
  set x : (Neck.scPair δ h0 hmono) 0 := ((0 : ℝ), Neck.qP δ h0 hmono 0 U, Neck.qN δ h0 hmono 0 W)
  refine Prod.ext (saIns_fst δ h0 hmono _ 0 k x) (funext fun jk => ?_)
  obtain ⟨j, k'⟩ := jk
  by_cases hk : k' = k
  · subst hk
    rcases sa_neck_cases hG j with rfl | rfl
    · rw [saIns_x, saLamX_apply]
      refine Prod.ext rfl ?_
      change saLX δ h0 hmono (p1g_nn hσ) 0 (Neck.qPo 3 δ h0 hmono 0 U) -
        (0 : ℝ) • saEP δ h0 hmono (p1g_nn hσ) 0 = 0
      rw [hX, zero_smul, sub_zero]
    · rw [saIns_y, saLamY_apply]
      refine Prod.ext rfl ?_
      change saLY δ h0 hmono (p1g_nn hσ) 0 (Neck.qNo 3 δ h0 hmono 0 W) -
        (0 : ℝ) • saEP δ h0 hmono (p1g_nn hσ) 0 = 0
      rw [hY, zero_smul, sub_zero]
  · exact saIns_other δ h0 hmono _ 0 k (fun h => hk h.1) _


end Op

/-! ## 2. `π_a` kills `ker ⊕_a` -/

section Key

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
  (hG : GlueCharts A) {σ : ℝ} (hσ : 1 ≤ σ) {σ₁ : ℝ} (hF : FarBound A σ₁) (hσ₁ : σ₁ ≤ σ)
  (hR : σ + 3 ≤ glLength a / 2)
  {ζ : Section E twoSpheres} {d : (blocks A δ h0 hmono) 0}
  (hm : IsMatchingSection twoSpheres ζ) (hr : IsRep ζ d) (hz : nodeSec_G β a ζ = 0)

local notation "HH" => H (3 + 0) (δ_nonneg δ h0 hmono 0)

include hσ₁ hR in
lemma p1g5_sig_lt : σ₁ < glLength a / 2 := by linarith

include hσ hR in
lemma p1g5_two_lt : 2 < glLength a / 2 := by linarith

/-! ### The neck blocks are reinsertions of the node pairs -/

include hβ hA h1 hG hσ hF hσ₁ hR hr hz in
/-- **The neck block at `inl e₂` is the reinsertion of the node pair.** -/
lemma p1g5_blkX (k : Fin (Module.finrank ℝ E)) :
    d.2 (glNodeX A, k) = saLamX δ h0 hmono (p1g_nn hσ) 0 (t4mPair δ h0 hmono 0 k d) := by
  rw [saLamX_apply]
  refine Prod.ext rfl ?_
  change (d.2 (glNodeX A, k)).2 = mulHL _ (mult_reinsCut σ (3 + 0)) (d.2 (glNodeX A, k)).2 -
    (d.2 (glNodeX A, k)).1 • saEP δ h0 hmono (p1g_nn hσ) 0
  apply valCLM_injective
  apply Lp.ext
  rw [map_sub, map_smul]
  filter_upwards [t4m5_repX hA h1 hr k,
    Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σ (3 + 0)) (d.2 (glNodeX A, k)).2))
      ((d.2 (glNodeX A, k)).1 • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (p1g_nn hσ) 0)),
    Lp.coeFn_smul (d.2 (glNodeX A, k)).1 (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (p1g_nn hσ) 0)),
    val_mulHL _ (mult_reinsCut σ (3 + 0)) (d.2 (glNodeX A, k)).2,
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_saEPsi (p1g_nn hσ))]
    with x e1 e2 e3 e4 e5
  rw [e2, Pi.sub_apply, e3, Pi.smul_apply, e4]
  erw [e5]
  rw [e1, t4m5_cX hr, smul_eq_mul]
  exact t4m5_pt (R := glLength a) (hσ) (by linarith) fun hs => by
    rw [t4m5_neck_inl hβ hz hs, map_zero]

include hβ hA h1 hG hσ hF hσ₁ hR hr hz hm in
/-- **The neck block at `inr e₂` is the reinsertion of the node pair.** -/
lemma p1g5_blkY (k : Fin (Module.finrank ℝ E)) :
    d.2 (glNodeY A, k) = saLamY δ h0 hmono (p1g_nn hσ) 0 (t4mPair δ h0 hmono 0 k d) := by
  rw [saLamY_apply]
  refine Prod.ext ((t4m5_cY hm hr k).trans (t4m5_cX hr k).symm) ?_
  change (d.2 (glNodeY A, k)).2 = mulHL _ (mult_reinsCut σ (3 + 0))
      (reflH 0 0 (reflH 0 0 (d.2 (glNodeY A, k)).2)) -
    (d.2 (glNodeX A, k)).1 • saEP δ h0 hmono (p1g_nn hσ) 0
  erw [reflH_reflH]
  apply valCLM_injective
  apply Lp.ext
  rw [map_sub, map_smul]
  filter_upwards [t4m5_repY hA h1 hr k,
    Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
      (mulHL _ (mult_reinsCut σ (3 + 0)) (d.2 (glNodeY A, k)).2))
      ((d.2 (glNodeX A, k)).1 • valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (p1g_nn hσ) 0)),
    Lp.coeFn_smul (d.2 (glNodeX A, k)).1 (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (saEP δ h0 hmono (p1g_nn hσ) 0)),
    val_mulHL _ (mult_reinsCut σ (3 + 0)) (d.2 (glNodeY A, k)).2,
    val_toH (m := 3 + 0) (hδ := δ_nonneg δ h0 hmono 0) (isTest_saEPsi (p1g_nn hσ))]
    with x e1 e2 e3 e4 e5
  rw [e2, Pi.sub_apply, e3, Pi.smul_apply, e4]
  erw [e5]
  rw [e1, t4m5_cX hr, ← saU_match hm, smul_eq_mul]
  exact t4m5_pt (R := glLength a) (hσ) (by linarith) fun hs => by
    rw [t4m5_neck_inr hβ hz hs, map_zero]

/-! ## 2. `d = ∑_k L_k(P_k d)` -/

include hβ hA h1 hG hσ hF hσ₁ hR hr hz in
/-- **No disc blocks**: `ζ` vanishes on the closed discs. -/
lemma p1g5_fst : d.1 = 0 := by
  funext ik
  obtain ⟨i, k⟩ := ik
  apply valCLM_injective
  refine Lp.ext ((hr.1 i k).trans ?_)
  filter_upwards [val_zero_ae (k := 3) (hd := δ_nonneg δ h0 hmono 0)] with p hp
  erw [hp]
  simp only [discRep, tcc_const (q := q), Pi.zero_apply]
  by_cases hc : discCut p = 0
  · rw [hc, zero_mul]
  · rw [t4m5_van_disc hβ hz hA h1 hG (hF) (p1g5_sig_lt hσ₁ hR) (p1g5_two_lt hσ hR) i
      (tsupport_discCut (subset_tsupport _ hc)), map_zero, mul_zero]

include hβ hA h1 hG hσ hF hσ₁ hR hr hz hm in
/-- **`d = ∑_k L_k(P_k d)`.** -/
theorem p1g5_sum_ins :
    ∑ k, saIns A δ h0 hmono (p1g_nn hσ) 0 k (t4mPair δ h0 hmono 0 k d) = d := by
  let fstB : (blocks A δ h0 hmono) 0 →L[ℝ]
      (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono) 0 :=
    ContinuousLinearMap.fst ℝ _ _
  let sndB : Fin A.nn × Fin (Module.finrank ℝ E) → ((blocks A δ h0 hmono) 0 →L[ℝ]
      (Neck.scCylC δ h0 hmono) 0) := fun jk =>
    (ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _)
  refine Prod.ext ?_ (funext fun jk => ?_)
  · change fstB (∑ k, saIns A δ h0 hmono (p1g_nn hσ) 0 k (t4mPair δ h0 hmono 0 k d)) = d.1
    rw [map_sum]
    refine (Finset.sum_eq_zero fun k _ => ?_).trans (p1g5_fst hβ hA h1 hG hσ hF hσ₁ hR hr hz).symm
    exact saIns_fst δ h0 hmono (p1g_nn hσ) 0 k _
  · obtain ⟨j, k'⟩ := jk
    change sndB (j, k') (∑ k, saIns A δ h0 hmono (p1g_nn hσ) 0 k
      (t4mPair δ h0 hmono 0 k d)) = d.2 (j, k')
    rw [map_sum, Finset.sum_eq_single k']
    · change (saIns A δ h0 hmono (p1g_nn hσ) 0 k' (t4mPair δ h0 hmono 0 k' d)).2 (j, k') = _
      rcases sa_neck_cases hG j with rfl | rfl
      · rw [saIns_x]; exact (p1g5_blkX hβ hA h1 hG hσ hF hσ₁ hR hr hz k').symm
      · rw [saIns_y]; exact (p1g5_blkY hβ hA h1 hG hσ hF hσ₁ hR hm hr hz k').symm
    · intro k _ hk
      exact saIns_other δ h0 hmono _ 0 k (fun h => hk h.1.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 3. `L_k(π_a(P_k d)) = 0` -/

include hβ ha0 ha hA h1 hG hσ hF hσ₁ hR hm hr hz in
/-- **The reinsertion of `π_a(P_k d)` vanishes.** -/
theorem p1g5_ins_pi (k : Fin (Module.finrank ℝ E)) :
    saIns A δ h0 hmono (p1g_nn hσ) 0 k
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
  refine p1g5_ins_far δ h0 hmono hG hσ k ?_ ?_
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

include hβ ha0 ha hA h1 hG hσ hF hσ₁ hR hm hr hz in
/-- **`π_a d = 0`** when `d` represents a continuous section with matching nodal values whose
glued map vanishes. -/
theorem p1gP_ker : p1gP δ h0 hmono hβ hσ a 0 d = 0 := by
  rw [p1gP_apply, t4m5_piOp_eq δ h0 hmono hβ ha0 ha]
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero (fun k _ => p1g5_ins_pi hβ ha0 ha hA h1 hG hσ hF hσ₁ hR hm hr hz k),
    p1g5_sum_ins hβ hA h1 hG hσ hF hσ₁ hR hm hr hz, zero_sub, add_neg_cancel]


end Key

/-! ## 3. The inverse of the splicing isomorphism -/

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
  (hG : GlueCharts A) {σ : ℝ} (hσ : 1 ≤ σ) {σ₁ : ℝ} (hF : FarBound A σ₁) (hσ₁ : σ₁ ≤ σ)
  (hR : σ + 3 ≤ glLength a / 2)

include hβ ha0 ha hA h1 hG hσ hF hσ₁ hR in
/-- **`π_a` is the inverse of the splicing isomorphism composed with `⊕_a`**: for `v`
representing a continuous section `η` with matching nodal values, `π_a v = t4mBlk (⊕_a η)`. -/
theorem p1g5_inv_eq {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hc : Continuous η) (hm : IsMatchingSection twoSpheres η) (hr : IsRep η v) :
    p1gP δ h0 hmono hβ hσ a 0 v = t4mBlk δ h0 hmono hβ ha0 ha
      (t4m5_G_hloc hβ ha0 hA (ha := ha) hc hr) hA h1 := by
  set G := nodeSec_G β a η with hGdef
  have hGm := t4m5_G_hloc hβ ha0 hA (ha := ha) hc hr
  obtain ⟨-, hK', hc', hm', hr', hg'⟩ := t4mBlk_spec hβ ha0 ha hA h1 G hGm
  set v' := t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1
  set η' := t4mEta β a G
  have e1 : η - η' = η + (-1 : ℝ) • η' := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : v - v' = v + (-1 : ℝ) • v' := by rw [neg_one_smul, sub_eq_add_neg]
  have hrd : IsRep (η - η') (v - v') := by rw [e1, e2]; exact hr.add (hr'.smul (-1))
  have hmd : IsMatchingSection twoSpheres (η - η') := by
    rw [e1]; exact t4m_isMatching_add hm (t4m_isMatching_smul (-1) hm')
  have hzd : nodeSec_G β a (η - η') = 0 := by
    rw [e1, t4m_G_add, t4m_G_smul, hg', neg_one_smul, add_neg_cancel]
  have hker := p1gP_ker hβ ha0 ha hA h1 hG hσ hF hσ₁ hR hmd hrd hzd
  have hfix := p1gP_of_saK δ h0 hmono hβ hσ ha0 ha hK'
  have e3 : v = (v - v') + v' := (sub_add_cancel v v').symm
  rw [e3, map_add, hker, hfix, zero_add]

end Inv

/-! ## 4. The dependence on `a` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {σ : ℝ} (hσ : 1 ≤ σ)

local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- The reinsertion `L_k` as an sc-operator. -/
def p1g5InsOp (k : Fin (Module.finrank ℝ E)) :
    ScOperator (Neck.scPair δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := saIns A δ h0 hmono (p1g_nn hσ) n k
  incl_comm m x := saIns_incl δ h0 hmono (p1g_nn hσ) k m x

/-- **`(a, v) ↦ π_a v` is continuous on `{|a| < 1/2} × (blocks)_m` for every `m`** (`δ₀ > 0`). -/
theorem p1gPOp_famC (hδ : 0 < δ 0) : FamC B2 (p1gPOp (A := A) δ h0 hmono hβ hσ) := fun m => by
  have hpi := Glue249.famC_piOp δ h0 hmono hβ hδ m
  have hP : ∀ k, Continuous fun p : ℂ × (blocks A δ h0 hmono) m =>
      t4mPair δ h0 hmono m k p.2 :=
    fun k => (t4mPair δ h0 hmono m k).continuous.comp continuous_snd
  have h : ContinuousOn (fun p : ℂ × (blocks A δ h0 hmono) m => p.2 +
      ∑ k, saIns A δ h0 hmono (p1g_nn hσ) m k
        (Glue249.piOp δ h0 hmono hβ p.1 m (t4mPair δ h0 hmono m k p.2) -
          t4mPair δ h0 hmono m k p.2)) (B2 ×ˢ univ) := by
    refine continuous_snd.continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
    refine (saIns A δ h0 hmono (p1g_nn hσ) m k).continuous.comp_continuousOn ?_
    refine ContinuousOn.sub ?_ (hP k).continuousOn
    exact hpi.comp (continuous_fst.prodMk (hP k)).continuousOn fun p hp => ⟨hp.1, mem_univ _⟩
  refine h.congr fun p _ => ?_
  exact p1gP_apply δ h0 hmono hβ hσ p.1 m p.2

/-- **`(a, v) ↦ π_a v` is sc⁰ on `B_{1/2} ⊕ blocks`** (`δ₀ > 0`). -/
theorem p1gPOp_isSc0 (hδ : 0 < δ 0) :
    IsSc0 ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) (blocks A δ h0 hmono)
      (famDom (blocks A δ h0 hmono) B2) (famMap (p1gPOp (A := A) δ h0 hmono hβ hσ)) :=
  isSc0_famMap (p1gPOp_famC δ h0 hmono hβ hσ hδ)

/-- The partial sums `∑_{k ∈ s} L_k (π_a - id) P_k`. -/
def p1g5SumOp (s : Finset (Fin (Module.finrank ℝ E))) (a : ℂ) :
    ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := ∑ k ∈ s, (saIns A δ h0 hmono (p1g_nn hσ) n k).comp
    ((Glue249.piOp δ h0 hmono hβ a n - ContinuousLinearMap.id ℝ _).comp (t4mPair δ h0 hmono n k))
  incl_comm m v := by
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    rw [saIns_incl, map_sub, (Glue249.piOp δ h0 hmono hβ a).incl_comm, t4mPair_incl]

/-- The term `L_k (π_a - id) P_k`. -/
def p1g5TermOp (k : Fin (Module.finrank ℝ E)) (a : ℂ) :
    ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  (p1g5InsOp (A := A) δ h0 hmono hσ k).comp ((Glue249.piOp δ h0 hmono hβ a +
    smulSc (-1) (ScOperator.id (Neck.scPair δ h0 hmono))).comp (t4m5PairOp δ h0 hmono k))

lemma p1g5_sumOp_apply (s : Finset (Fin (Module.finrank ℝ E))) (a : ℂ) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    p1g5SumOp (A := A) δ h0 hmono hβ hσ s a n v = ∑ k ∈ s, saIns A δ h0 hmono (p1g_nn hσ) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) - t4mPair δ h0 hmono n k v) := by
  change (∑ k ∈ s, _ : _ →L[ℝ] _) v = _
  rw [ContinuousLinearMap.sum_apply]
  rfl

lemma p1g5_termOp_apply (k : Fin (Module.finrank ℝ E)) (a : ℂ) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    p1g5TermOp (A := A) δ h0 hmono hβ hσ k a n v = saIns A δ h0 hmono (p1g_nn hσ) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) - t4mPair δ h0 hmono n k v) := by
  change saIns A δ h0 hmono (p1g_nn hσ) n k
    (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) +
      (-1 : ℝ) • t4mPair δ h0 hmono n k v) = _
  rw [neg_one_smul, ← sub_eq_add_neg]

lemma p1g5_sumOp_insert {s : Finset (Fin (Module.finrank ℝ E))} {k : Fin (Module.finrank ℝ E)}
    (hk : k ∉ s) (a : ℂ) :
    p1g5SumOp (A := A) δ h0 hmono hβ hσ (insert k s) a =
      p1g5TermOp (A := A) δ h0 hmono hβ hσ k a + p1g5SumOp (A := A) δ h0 hmono hβ hσ s a := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [ScOperator.add_apply, p1g5_sumOp_apply, p1g5_sumOp_apply, p1g5_termOp_apply,
    Finset.sum_insert hk]

lemma p1g5_sumOp_empty (a : ℂ) :
    p1g5SumOp (A := A) δ h0 hmono hβ hσ ∅ a = p1g5SumOp (A := A) δ h0 hmono hβ hσ ∅ 0 :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
    rw [p1g5_sumOp_apply, p1g5_sumOp_apply, Finset.sum_empty, Finset.sum_empty])

lemma p1gPOp_eq (a : ℂ) :
    p1gPOp (A := A) δ h0 hmono hβ hσ a =
      ScOperator.id (blocks A δ h0 hmono) + p1g5SumOp (A := A) δ h0 hmono hβ hσ Finset.univ a :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
    rw [ScOperator.add_apply, p1g5_sumOp_apply]
    exact p1gP_apply δ h0 hmono hβ hσ a 0 v)

/-- **`π` is in the class `IsScFam n` for every `n`** (`δ₀ > 0`). -/
theorem p1gPOp_isScFam (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2 (p1gPOp (A := A) δ h0 hmono hβ hσ) := by
  have hterm : ∀ k, IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2
      (p1g5TermOp (A := A) δ h0 hmono hβ hσ k) := fun k =>
    ((Glue249.isScFam_piOp δ h0 hmono hβ hδ n).add
      (isScFam_const n B2 (smulSc (-1) (ScOperator.id (Neck.scPair δ h0 hmono))))).sandwich
      (p1g5InsOp (A := A) δ h0 hmono hσ k) (t4m5PairOp δ h0 hmono k)
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2
        (p1g5SumOp (A := A) δ h0 hmono hβ hσ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : p1g5SumOp (A := A) δ h0 hmono hβ hσ ∅ = fun _ => p1g5SumOp (A := A) δ h0 hmono hβ hσ ∅ 0 :=
        funext (p1g5_sumOp_empty δ h0 hmono hβ hσ)
      rw [e]
      exact isScFam_const n B2 _
    | insert k s hk ih =>
      have e : p1g5SumOp (A := A) δ h0 hmono hβ hσ (insert k s) =
          fun a => p1g5TermOp (A := A) δ h0 hmono hβ hσ k a + p1g5SumOp (A := A) δ h0 hmono hβ hσ s a :=
        funext (p1g5_sumOp_insert δ h0 hmono hβ hσ hk)
      rw [e]
      exact (hterm k).add ih
  have e : p1gPOp (A := A) δ h0 hmono hβ hσ =
      fun a => ScOperator.id (blocks A δ h0 hmono) + p1g5SumOp (A := A) δ h0 hmono hβ hσ Finset.univ a :=
    funext (p1gPOp_eq δ h0 hmono hβ hσ)
  rw [e]
  exact (isScFam_const n B2 _).add (hsum Finset.univ)

/-- **`(a, v) ↦ π_a v` is sc^n on `B_{1/2} ⊕ blocks` for every `n`** (`δ₀ > 0`). -/
theorem p1gPOp_isSck (hδ : 0 < δ 0) (n : ℕ) :
    IsSck n ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) (blocks A δ h0 hmono)
      (famDom (blocks A δ h0 hmono) B2) (famMap (p1gPOp (A := A) δ h0 hmono hβ hσ)) :=
  (p1gPOp_isScFam δ h0 hmono hβ hσ hδ n).isSck (isOpen_ballπ _)


end Fam

end GWMemoir
