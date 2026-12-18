import GWMemoir.P1NN25

/-!
# Two ghost-bubble charts of one stratum: the disc blocks of the rest on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the disc and
neck semi-norms) and Lemmas 3.14–3.17 (the transitions between charts of the same type), for the
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The rest `ζ' = p1nnRest p1nnChiN η'` of the new section (`GWMemoir.P1NN24`) vanishes on the main
sphere below the height `H(5/2)`, i.e. away from the polar region `s ≥ 5/2` around the node
`e₂`.  So on a disc `i` of the atlas centred on the main sphere its block is read off from the
neck block of `ζ'` at `inl e₂` alone.  The disc may come close to the node, but its closure
avoids the node (`GlueCharts.avoid`), which gives a height `h < 1` on the closed disc
(`p1nn_disc_ht_side`); with the cut-off `κ_h = cut(H(2), H(5/2)) · (1 − cut(h, (h + 1)/2))`
(**`p1nnKh`**: `1` on the closed disc at height `≥ H(5/2)`, supported in the punctured polar
region `s ≥ 2`, `p1nn_kh_neckSupp`) the two angular pieces of `GWMemoir.t4kk_discFromNeck` give

  `disc block = Σ_a c_a · ((shH 0 θ_a r) ∘ ψ_a) + c · β_disc κ_h`

for a neck block `(c, r)` of `ζ'`.  The same holds on either sphere `b` of `twoSpheres` (on the
ghost sphere, `ι_b = inr`, for a section vanishing there below `H(5/2)`).

* **`p1nnDiscOp`**: this map as an sc-operator `ℝ ⊕ H^{3+m,δ_m}(ℝ × S¹) → H^{3+m,δ_m}(ℝ × S¹)`;
* **`p1nn_discOp_rep_side`**, `p1nn_discOp_rep` (`b = true`): for every `ζ` vanishing on the
  sphere `b` at height `≤ H(5/2)` and every neck block `(c, r)` of `ζ` at `ι_b e₂` (in the
  constant atlas), `p1nnDiscOp (c, r)` is the disc block of `ζ` at `i`;
* `p1nn_rest_low`: the rest `p1nnRest p1nnChiN η` vanishes on the main sphere there;
* **`p1nn_restDisc_rep`**: with `GWMemoir.p1nn_restNeck_rep`, the disc block of the rest at a
  main disc from a far neck block `b` of `η` at `inl e₂`, as `T(p1nnNPi(b)_k)`;
* **`p1nn_restDisc_isScSmooth`**: `(y, b) ↦ T(p1nnNPi(p1nnFar(y, b))_k)` is sc-smooth on the
  domain of the far neck map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Heights -/

section Ht

/-- The height is `< 1` off `e₂`. -/
lemma p1nn_ht_lt_one {y : S2} (hy : y ≠ pt 2) : p1nsHt y < 1 := by
  have hn1 : ‖(y : E3)‖ = 1 := by simp
  have hn2 : ‖((pt 2 : S2) : E3)‖ = 1 := by simp
  have hle : p1nsHt y ≤ 1 := by
    have := real_inner_le_norm (y : E3) ((pt 2 : S2) : E3)
    rw [hn1, hn2, one_mul] at this
    exact this
  refine lt_of_le_of_ne hle fun h => hy ?_
  exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hn1 hn2).1 h)

/-- The height in the chart at `e₂`: `(1 − |w|²)/(1 + |w|²)`. -/
lemma p1nn_ht_chart {y : S2} (hy : y ∈ t4kkH.source) :
    p1nsHt y = (1 - ‖t4kkH y‖ ^ 2) / (1 + ‖t4kkH y‖ ^ 2) := by
  have e : nodeU_chart.symm (t4kkH y) = y := t4kkH.left_inv hy
  rw [← p1nsHt_symm, e]

/-- **At height `≥ H(2)` the chart at `e₂` has `|w| < e^{−2π}`.** -/
lemma p1nn_ht_neck {y : S2} (hy : p1nnHs 2 ≤ p1nsHt y) :
    y ∈ t4kkH.source ∧ ‖t4kkH y‖ < Real.exp (-2 * Real.pi) := by
  have hH2 : 0 < p1nnHs 2 := by
    have := p1nnHs_strictMono (a := 0) (b := 2) (by norm_num)
    have h0 : p1nnHs 0 = 0 := by simp [p1nnHs]
    linarith
  have hsrc : y ∈ t4kkH.source := by
    refine (nodeSa_mem_chi_source_iff y).2 fun h => ?_
    rw [h, p1nsHt_neg_two] at hy
    linarith
  refine ⟨hsrc, ?_⟩
  rw [p1nn_ht_chart hsrc] at hy
  set q := ‖t4kkH y‖ ^ 2 with hq
  set E := Real.exp (-2 * Real.pi * 2) with hE
  have hq0 : 0 ≤ q := sq_nonneg _
  have hE0 : 0 < E := Real.exp_pos _
  have hH : p1nnHs 2 = (1 - E ^ 2) / (1 + E ^ 2) := rfl
  rw [hH, div_le_div_iff₀ (by positivity) (by positivity)] at hy
  have hqE : q ≤ E ^ 2 := by nlinarith
  have hw : ‖t4kkH y‖ ≤ E := by
    rw [hq] at hqE
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hE0.le (by norm_num)).1 hqE
  refine hw.trans_lt (Real.exp_lt_exp.2 ?_)
  nlinarith [Real.pi_pos]

/-- `tsupport` of `cut(lo, hi)` lies at height `≥ lo`. -/
lemma p1nn_tsupport_cut {lo hi : ℝ} (hlh : lo < hi) :
    tsupport (p1nsCut lo hi) ⊆ {y | lo ≤ p1nsHt y} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const
    contMDiff_p1nsHt.continuous)
  by_contra h
  exact hy (p1nsCut_eq_zero hlh (not_le.1 h).le)

/-- `tsupport` of `1 − cut(lo, hi)` lies at height `≤ hi`. -/
lemma p1nn_tsupport_cut' {lo hi : ℝ} (hlh : lo < hi) :
    tsupport (fun y => 1 - p1nsCut lo hi y) ⊆ {y | p1nsHt y ≤ hi} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le contMDiff_p1nsHt.continuous
    continuous_const)
  by_contra h
  exact hy (by simp only; rw [p1nsCut_eq_one hlh (not_le.1 h).le, sub_self])

end Ht

/-! ## 2. The cut-off `κ_h` -/

section Kd

/-- **The cut-off `κ_h = cut(H(2), H(5/2)) · (1 − cut(h, (h + 1)/2))`.** -/
def p1nnKh (h : ℝ) : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ :=
  p1nsCutS (p1nnHs 2) (p1nnHs (5 / 2)) * p1nsCutS' h ((h + 1) / 2)

lemma p1nnKh_apply (h : ℝ) (y : S2) :
    p1nnKh h y = p1nsCut (p1nnHs 2) (p1nnHs (5 / 2)) y * (1 - p1nsCut h ((h + 1) / 2) y) := rfl

lemma p1nn_Hs_2_52 : p1nnHs 2 < p1nnHs (5 / 2) := p1nnHs_strictMono (by norm_num)

/-- `κ_h = 1` at height in `[H(5/2), h]`. -/
lemma p1nnKh_one {h : ℝ} (hh : h < 1) {y : S2} (hy1 : p1nnHs (5 / 2) ≤ p1nsHt y)
    (hy2 : p1nsHt y ≤ h) : p1nnKh h y = 1 := by
  rw [p1nnKh_apply, p1nsCut_eq_one p1nn_Hs_2_52 hy1, p1nsCut_eq_zero (by linarith) hy2]
  ring

/-- **`κ_h` is carried by the punctured polar region `s ≥ 1` at `e₂`**, for `h < 1`. -/
lemma p1nn_kh_neckSupp {h : ℝ} (hh : h < 1) : T4kkNeckSupp 1 (p1nnKh h) := by
  intro y hy
  have h1 : y ∈ tsupport (p1nsCut (p1nnHs 2) (p1nnHs (5 / 2))) :=
    tsupport_mul_subset_left (f := p1nsCut (p1nnHs 2) (p1nnHs (5 / 2)))
      (g := fun y => 1 - p1nsCut h ((h + 1) / 2) y) hy
  have h2 : y ∈ tsupport (fun y => 1 - p1nsCut h ((h + 1) / 2) y) :=
    tsupport_mul_subset_right (f := p1nsCut (p1nnHs 2) (p1nnHs (5 / 2)))
      (g := fun y => 1 - p1nsCut h ((h + 1) / 2) y) hy
  have hy1 : p1nnHs 2 ≤ p1nsHt y := p1nn_tsupport_cut p1nn_Hs_2_52 h1
  have hy2 : p1nsHt y ≤ (h + 1) / 2 := p1nn_tsupport_cut' (by linarith) h2
  obtain ⟨hsrc, hlt⟩ := p1nn_ht_neck hy1
  refine ⟨hsrc, fun h0 => ?_, by simpa using hlt⟩
  have e : y = pt 2 := by rw [← t4kkH.left_inv hsrc, h0, t4kkH_symm_zero]
  rw [e, p1nsHt_pt2] at hy2
  linarith

end Kd

/-! ## 3. The disc operator -/

section Disc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hG in
/-- **A height `< 1` on the closed disc** of a disc centred on the sphere `b` (`true` the main
sphere, `false` the ghost sphere). -/
lemma p1nn_disc_ht_side (b : Bool) {j : Fin A.nn} (hj : A.node j = t4kkι b (pt 2)) (i : Fin A.nd)
    {z : S2} (hz : A.center i = t4kkι b z) :
    ∃ h < 1, ∀ p ∈ closedDisc, p1nsHt (sphere3.discPt z (A.ε i) p) ≤ h := by
  have hne : ∀ p ∈ closedDisc, sphere3.discPt z (A.ε i) p ≠ pt 2 := fun p hp e => by
    have := hG.avoid i p hp j
    rw [hj, hz, t4kk_discPt_side, e] at this
    exact this rfl
  have hcont : Continuous fun p => p1nsHt (sphere3.discPt z (A.ε i) p) :=
    contMDiff_p1nsHt.continuous.comp (continuous_discPt sphere3_chartsOnto z (A.ε i))
  have hne0 : (closedDisc : Set (ℝ × ℝ)).Nonempty := ⟨(0, 1 / 2), by
    simp only [closedDisc, mem_ofPred_eq]; norm_num⟩
  obtain ⟨p₀, hp₀, hmax⟩ := isCompact_closedDisc.exists_isMaxOn hne0 hcont.continuousOn
  exact ⟨_, p1nn_ht_lt_one (hne p₀ hp₀), fun p hp => hmax hp⟩

/-- The coefficient `β_disc · κ_h ∘ discPt` of the constant. -/
def p1nnDC (z : S2) (ε h : ℝ) (p : ℝ × ℝ) : ℝ := discCut p * p1nnKh h (sphere3.discPt z ε p)

lemma contDiff_p1nnDC (z : S2) (ε h : ℝ) : ContDiff ℝ ∞ (p1nnDC z ε h) :=
  contDiff_discCut.mul (contDiff_comp_discPt sphere3_chartsOnto (p1nnKh h) z ε)

lemma tsupport_p1nnDC (z : S2) (ε h : ℝ) : tsupport (p1nnDC z ε h) ⊆ closedDisc :=
  (tsupport_mul_subset_left (f := discCut)
    (g := fun p => p1nnKh h (sphere3.discPt z ε p))).trans tsupport_discCut

/-- The level-`n` map `(c, r) ↦ Σ_a c_a · ((shH 0 θ_a r) ∘ ψ_a) + c · β_disc κ_h`. -/
def p1nnDiscLvl (D : Fin 2 → ChartChange) (cc : Fin 2 → ℝ × ℝ → ℝ)
    (hc : ∀ a, ContDiff ℝ ∞ (cc a)) (hcK : ∀ a, tsupport (cc a) ⊆ (D a).K) (z : S2) (ε h : ℝ)
    (n : ℕ) : (ℝ × H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) →L[ℝ]
      H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (∑ a, ((D a).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc a) (hcK a)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((Neck.shH 0 (thetaN a)).comp
          (ContinuousLinearMap.snd ℝ ℝ (H (3 + n) (Neck.δ_nonneg δ h0 hmono n))))) +
    (ContinuousLinearMap.fst ℝ ℝ (H (3 + n) (Neck.δ_nonneg δ h0 hmono n))).smulRight
      (toHdisc (contDiff_p1nnDC z ε h) (tsupport_p1nnDC z ε h) (3 + n)
        (Neck.δ_nonneg δ h0 hmono n))

lemma p1nnDiscLvl_apply (D : Fin 2 → ChartChange) (cc : Fin 2 → ℝ × ℝ → ℝ)
    (hc : ∀ a, ContDiff ℝ ∞ (cc a)) (hcK : ∀ a, tsupport (cc a) ⊆ (D a).K) (z : S2) (ε h : ℝ)
    (n : ℕ) (b : ℝ × H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    p1nnDiscLvl δ h0 hmono D cc hc hcK z ε h n b =
      ∑ a, (D a).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc a) (hcK a)
        (Neck.δ_nonneg δ h0 hmono n) (Neck.shH 0 (thetaN a) b.2) +
      b.1 • toHdisc (contDiff_p1nnDC z ε h) (tsupport_p1nnDC z ε h) (3 + n)
        (Neck.δ_nonneg δ h0 hmono n) := by
  rw [p1nnDiscLvl, add_apply, _root_.sum_apply]
  rfl

/-- **The disc operator** as an sc-operator. -/
def p1nnDiscOp (D : Fin 2 → ChartChange) (cc : Fin 2 → ℝ × ℝ → ℝ)
    (hc : ∀ a, ContDiff ℝ ∞ (cc a)) (hcK : ∀ a, tsupport (cc a) ⊆ (D a).K) (z : S2) (ε h : ℝ) :
    ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono) where
  lvl := p1nnDiscLvl δ h0 hmono D cc hc hcK z ε h
  incl_comm m x := by
    obtain ⟨c, r⟩ := x
    apply valCLM_injective (m := 3 + m) (hδ := Neck.δ_nonneg δ h0 hmono m)
    change valCLM (3 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (p1nnDiscLvl δ h0 hmono D cc hc hcK z ε h (m + 1) (c, r)) =
      valCLM (3 + m) (Neck.δ_nonneg δ h0 hmono m)
        (p1nnDiscLvl δ h0 hmono D cc hc hcK z ε h m (c, (Neck.scCyl δ h0 hmono).incl m r))
    erw [p1nnDiscLvl_apply, p1nnDiscLvl_apply]
    rw [map_add, map_add, map_sum, map_sum, map_smul,
      map_smul, val_toHdisc_eq (k := 3 + (m + 1)) (hd := Neck.δ_nonneg δ h0 hmono (m + 1))
        (l := 3 + m) (he := Neck.δ_nonneg δ h0 hmono m) (contDiff_p1nnDC z ε h)
        (tsupport_p1nnDC z ε h)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact ((valEq_op (D a) (hc a) (hcK a)).comp (valEq_shH 0 (thetaN a))) r
      ((Neck.scCyl δ h0 hmono).incl m r) rfl

include hA hG in
/-- **The disc block from the neck block at the node**: for a disc `i` centred on the sphere `b`
there is an sc-operator `T : ℝ ⊕ H^{3+m,δ_m} → H^{3+m,δ_m}` such that, for every `ζ` vanishing
on the sphere `b` at height `≤ H(5/2)` and every neck block `v = (c, r)` of `ζ` at the node `ι_b e₂`
in the constant atlas, `T v` is the disc block of `ζ` at `i`. -/
theorem p1nn_discOp_rep_side (b : Bool) (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = t4kkι b (pt 2)) (i : Fin A.nd) {z : S2} (hz : A.center i = t4kkι b z) :
    ∃ T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
      ∀ (ζ : Section E2 twoSpheres),
        (∀ y, p1nsHt y ≤ p1nnHs (5 / 2) → ζ (t4kkι b y) = 0) →
        ∀ (v : (Neck.scCylC δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E2)),
          v.1 = neckConst (p1nsCst E2 A) j k ζ →
          (H.val v.2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k ζ →
          (H.val (T 0 v) : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep (p1nsCst E2 A) i k ζ := by
  obtain ⟨h, hh, hht⟩ := p1nn_disc_ht_side hG b hj i hz
  have hκ := p1nn_kh_neckSupp hh
  choose D cc hc hcK hD using fun a : Fin 2 =>
    t4kk_discFromNeck (z := z) (ε := A.ε i) (A.ε_pos i).ne' 1 a hκ
  refine ⟨p1nnDiscOp δ h0 hmono D cc hc hcK z (A.ε i) h, fun ζ hζ b' k hc0 hr => ?_⟩
  set F : S2 → ℝ := fun y => crd k (ζ (t4kkι b y)) with hF
  set y : ℝ × ℝ → S2 := sphere3.discPt z (A.ε i) with hy
  have hhol : A.hol j = nodeChart (t4kkι b (pt 2)) := by rw [hA j, hj]
  -- the shifted neck blocks
  have hsrc : ∀ a : Fin 2, (H.val (Neck.shH 0 (thetaN a) b'.2) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.smoothTransition x.1 * (F (t4kkP 1 (-thetaN a) x) - b'.1) := fun a => by
    refine (Neck.val_shH 0 (thetaN a) _).trans ?_
    have h2 := (Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp hr
    refine h2.trans (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    rw [neckRep_shT, hhol, hs j, t4kk_polar_side, t4kkP_zero_shift, ← hc0]
  have h1 : ∀ a : Fin 2, (H.val ((D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
      (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun p => discCut p * p1nnKh h (y p) * tauAng a (t4kkW z (A.ε i) p) * (F (y p) - b'.1) :=
    fun a => (ChartChange.coeFn_op (hc a) (hcK a) (Neck.δ_nonneg δ h0 hmono 0) _).trans
      (hD a F _ _ (hsrc a))
  have hval : (H.val (p1nnDiscOp δ h0 hmono D cc hc hcK z (A.ε i) h 0 b') : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => (∑ a, (H.val ((D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2)) : ℝ × ℝ → ℝ) p) +
        b'.1 * p1nnDC z (A.ε i) h p := by
    have e : p1nnDiscOp δ h0 hmono D cc hc hcK z (A.ε i) h 0 b' = _ :=
      p1nnDiscLvl_apply δ h0 hmono D cc hc hcK z (A.ε i) h 0 b'
    rw [e]
    have hs1 := coeFn_sumH (k := 3 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) Finset.univ
      fun a => (D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2)
    have hs2 := val_toHdisc (contDiff_p1nnDC z (A.ε i) h) (tsupport_p1nnDC z (A.ε i) h) (3 + 0)
      (Neck.δ_nonneg δ h0 hmono 0)
    have hadd := Lp.coeFn_add
      (H.val (∑ a, (D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2)))
      (b'.1 • H.val (toHdisc (contDiff_p1nnDC z (A.ε i) h) (tsupport_p1nnDC z (A.ε i) h) (3 + 0)
        (Neck.δ_nonneg δ h0 hmono 0)))
    have hsm := Lp.coeFn_smul b'.1
      (H.val (toHdisc (contDiff_p1nnDC z (A.ε i) h) (tsupport_p1nnDC z (A.ε i) h) (3 + 0)
        (Neck.δ_nonneg δ h0 hmono 0)))
    have e2 : H.val (∑ a, (D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
        (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2) +
        b'.1 • toHdisc (contDiff_p1nnDC z (A.ε i) h) (tsupport_p1nnDC z (A.ε i) h) (3 + 0)
          (Neck.δ_nonneg δ h0 hmono 0)) =
        H.val (∑ a, (D a).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc a) (hcK a)
          (Neck.δ_nonneg δ h0 hmono 0) (Neck.shH 0 (thetaN a) b'.2)) +
        b'.1 • H.val (toHdisc (contDiff_p1nnDC z (A.ε i) h) (tsupport_p1nnDC z (A.ε i) h) (3 + 0)
          (Neck.δ_nonneg δ h0 hmono 0)) := by
      rfl
    rw [e2]
    filter_upwards [hadd, hs1, hs2, hsm] with p q1 q2 q3 q4
    rw [q1, Pi.add_apply, q2, q4, Pi.smul_apply, q3, smul_eq_mul]
  filter_upwards [hval, ae_all_iff.2 h1] with p hp1 hp2
  rw [hp1, Finset.sum_congr rfl fun a _ => hp2 a, p1ns_discRep_cst, hz, t4kk_discPt_side]
  have e3 : ∀ a : Fin 2, discCut p * p1nnKh h (y p) * tauAng a (t4kkW z (A.ε i) p) *
      (F (y p) - b'.1) = tauAng a (t4kkW z (A.ε i) p) *
        (discCut p * p1nnKh h (y p) * (F (y p) - b'.1)) := fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => e3 a, ← Finset.sum_mul, sum_tauW, one_mul, p1nnDC]
  change discCut p * p1nnKh h (y p) * (F (y p) - b'.1) + b'.1 * (discCut p * p1nnKh h (y p)) =
    discCut p * F (y p)
  -- `κ_h · F = F` on the disc
  have hkey : discCut p * p1nnKh h (y p) * F (y p) = discCut p * F (y p) := by
    by_cases hp : discCut p = 0
    · simp [hp]
    have hpc : p ∈ closedDisc := by
      by_contra hnot; exact hp (discCut_eq_zero hnot)
    by_cases hlow : p1nsHt (y p) ≤ p1nnHs (5 / 2)
    · have : F (y p) = 0 := by rw [hF]; simp only; rw [hζ _ hlow, map_zero]
      rw [this, mul_zero, mul_zero]
    · rw [p1nnKh_one hh (not_le.1 hlow).le (hht p hpc), mul_one]
  linear_combination hkey

include hA hG in
/-- **The disc block on the main sphere from the neck block at `inl e₂`** (`p1nn_discOp_rep_side`
for `b = true`). -/
theorem p1nn_discOp_rep (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (i : Fin A.nd) {z : S2} (hz : A.center i = Sum.inl z) :
    ∃ T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
      ∀ (ζ : Section E2 twoSpheres),
        (∀ y, p1nsHt y ≤ p1nnHs (5 / 2) → ζ (Sum.inl y) = 0) →
        ∀ (b : (Neck.scCylC δ h0 hmono) 0) (k : Fin (Module.finrank ℝ E2)),
          b.1 = neckConst (p1nsCst E2 A) j k ζ →
          (H.val b.2 : ℝ × ℝ → ℝ) =ᵐ[cyl] neckRep (p1nsCst E2 A) j k ζ →
          (H.val (T 0 b) : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep (p1nsCst E2 A) i k ζ :=
  p1nn_discOp_rep_side hA hG δ h0 hmono true hs hj i hz

/-- **The rest vanishes on the main sphere at height `≤ H(5/2)`.** -/
lemma p1nn_rest_low (η : Section E2 twoSpheres) {y : S2} (hy : p1nsHt y ≤ p1nnHs (5 / 2)) :
    p1nnRest p1nnChiN η (Sum.inl y) = 0 := by
  change (1 - p1nnChiN y) • _ = (0 : E2)
  have : p1nnChiN y = 1 := by
    change 1 - p1nsCut _ _ y = 1
    rw [p1nsCut_eq_zero p1nnChiN_lohi hy, sub_zero]
  rw [this, sub_self, zero_smul]

end Disc

/-! ## 4. The disc blocks of the rest from the far neck map -/

section FarDisc

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hA hG in
/-- **The disc blocks of the rest on the main sphere from a far neck block**: for a disc `i`
centred on the main sphere there is an sc-operator `T` such that for every `η` and every pair of
neck blocks `b` whose coordinate `k` has the neck constant of `η` at `inl e₂` and its neck
representative on `s ≥ 3/2` (in `p1NAtlas`), `T(p1nnNPi(b)_k)` is the disc block of
`p1nnRest p1nnChiN η` at `i`. -/
theorem p1nn_restDisc_rep (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    (i : Fin A.nd) {z : S2} (hz : A.center i = Sum.inl z) :
    ∃ T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono),
      ∀ (η : Section E2 twoSpheres) (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN),
        (b k).1 = neckConst (p1NAtlas A hA) j k η →
        (∀ᵐ x ∂cyl, 3 / 2 ≤ x.1 →
          (H.val (b k).2 : ℝ × ℝ → ℝ) x = neckRep (p1NAtlas A hA) j k η x) →
        (H.val (T 0 (p1nnNPi δ h0 hmono 0 b k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          discRep (p1nsCst E2 A) i k (p1nnRest p1nnChiN η) := by
  obtain ⟨T, hT⟩ := p1nn_discOp_rep hA hG δ h0 hmono hs hj i hz
  refine ⟨T, fun η b k hc hr => ?_⟩
  obtain ⟨h1, h2⟩ := p1nn_restNeck_rep δ h0 hmono hA hs η hj b k hc hr
  exact hT _ (fun y hy => p1nn_rest_low η hy) _ k h1 h2

variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hGs : ContDiff ℝ ∞ G)
variable {U : Set (Y 0)} (hU : IsOpen U) {g : Y 0 → (ScBanach.const E2) 0}
  (hgc : ContinuousOn g U) (hgs : IsScSmooth U g)
  {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} (hws : IsScSmooth U wf)
  {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
  (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ Neck.Trans257.lift257_η / 2)
  {Ub : (p1mcNU δ h0 hmono) 0} (hUb : Ub ∈ (p1mcNU δ h0 hmono).smooth)

include hU hgc hgs hws hB hd hΛ hΛb hBs hUb in
/-- **The disc blocks of the rest are sc-smooth in the far data**: for every sc-operator
`T : ℝ ⊕ H^{3+m,δ_m} → H^{3+m,δ_m}` and every coordinate `k`,
`(y, b) ↦ T(p1nnNPi(p1nnFar(y, b))_k)` is sc-smooth on the domain of the far neck map. -/
theorem p1nn_restDisc_isScSmooth (T : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCyl δ h0 hmono))
    (k : Fin p1mcN) :
    IsScSmooth (p1nnFarDom δ h0 hmono U g B) fun yb =>
      T 0 (p1nnNPi δ h0 hmono 0
        (p1nnFar δ h0 hmono hGs (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb) k) := by
  have hDd : IsScDomain (Y.prod (p1mcNB δ h0 hmono)) (p1nnFarDom δ h0 hmono U g B) :=
    p1nsi_isScDomain (p1nn_isOpen_farDom δ h0 hmono hU hgc hB)
  have h1 := p1nn_restNeck_isScSmooth δ h0 hmono hGs hU hgc hgs hws hB hd hΛ hΛb hBs hUb
  have h2 : IsScSmooth (p1nnFarDom δ h0 hmono U g B) fun yb =>
      p1nnNPi δ h0 hmono 0
        (p1nnFar δ h0 hmono hGs (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb) k :=
    IsScSmooth.comp hDd (isScDomain_univ _)
      ((ntProjOp (fun _ : Fin p1mcN => Neck.scCylC δ h0 hmono) k).isScSmooth
        (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  exact IsScSmooth.comp hDd (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) h2
    (mapsTo_univ _ _)

end FarDisc

end GWMemoir
