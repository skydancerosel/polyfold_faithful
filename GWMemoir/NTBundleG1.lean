import GWMemoir.NTBundleG0

/-!
# The zeros of the filled section `f′` over `a ≠ 0` on the retract `O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, on a chart
`C : NTChart T c` on a tree of round spheres, for the filled section `f′ = ntFillG C hcap e`
(`GWMemoir.NTFillG`), at points `(a, x)` of the retract `O` (`‖a‖ < a₁`, `π_a x = x`) with every
`aⱼ ≠ 0`.

## The anti-glued equation on the whole line

`⊖̂_a(ξ⁺, ξ⁻) = -(1 - β_a) ξ⁺ + β_a τξ⁻`: the coefficient of `ξ⁺` vanishes on `s ≤ R/2 - 1`
and that of `τξ⁻` on `s ≥ R/2 + 1`, while `D = ½ ∂̄₀` holds for `ξ⁺` on `s > 1` and for `τξ⁻`
on `s < R − 1`.  So for `R ≥ 4` the second equation (4.18) holds on the whole line
(`ntSmMemoir_antiGlue_univ`, `nt_node_anti_univ`), and on `O` (`nt_fillG_anti_core_univ`)

  `⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = 0`  on `ℝ × S¹`.

## The commutator term and `D eⱼ`

`K₂ⱼ x = D R₂ⱼ x − Q₂ⱼ D' x` has no neck rows (`ntK₂j_neck_zero`): its form
`½ (d + J₀ d j)(χ₄ⱼ Γ⁻¹ η) − χ₄ⱼ Γ⁻¹ ntForm η` vanishes on the necks
(`GWMemoir.nt_reg_del_one`, `GWMemoir.nt_reg_del_zero`).  `NTDeNear C e s₁`: the neck rows of
`D eⱼ` at the two necks of `j` vanish on `s > s₀ + s₁`; it holds for `e = 0`
(`ntDeNear_zero`) and whenever `eⱼ` is `J₀`-holomorphic on `s > s₀ + s₁`, `s₁ ≥ 1`
(`ntDeNear_of_dbar`).  Then `⊖̂(K₂ⱼ x + D eⱼ) = 0` on the whole line and `⊕̂(K₂ⱼ x + D eⱼ) = 0`
on the middle `(s₁, R − s₁)` (`ntg1_hat_anti_of_near`), for `s₁ + 1 ≤ R/2`.

## The zeros

`NTGlHolMid C e p s₁`: `∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = 0` on `(s₁, R(aⱼ) − s₁) × S¹` at every node (the
glued reading is holomorphic in the middle of the glued necks).  Every neck of a tree chart is
one of the two necks of a node (`ntg1_neck_node`), and a node pair is recovered from `⊕̂`, `⊖̂`
where both vanish (`ntg1_van_pair`, `β_a² + (1 − β_a)² > 0`), from `⊖̂` alone where `β_a ∈ {0, 1}`.

* **`nt_fillG_zero_iff_core`**: for `1 ≤ s₁`, `s₁ + 1 < R(aⱼ)/2`, `s₀ + s₁ ≤ σ` and
  `σ + 2 < R(aⱼ)/2 + s₀`, under `NTDeNear C e s₁`:
  `f′(a, x) = 0 ↔ ntN x is carried by s > σ ∧ NTGlHolMid C e p s₁`;
* `nt_ntN_isFar_of_dbar`: under `NTZeroHyp`, `ntN x` is carried by `s > σ` when `exp_c(η_x)` is
  holomorphic on the discs (`discCut ≠ 0`) and on the necks for `s₀ < s ≤ σ`;
* **`nt_fillG_zero_dbar`**, **`nt_fillG_eq_zero_of_dbar`**: the two directions with the near part
  read as `∂̄(exp_c η_x) = 0` on the nodal surface;
* **`nt_fillG_zero_iff_core_sat`**, **`nt_fillG_zero_iff_core_sphTree2`**,
  **`nt_fillG_zero_iff_core_chain3`**: the hypotheses hold together at points `(a, 0)` of `O`
  (`e = 0`, `NTZeroHyp` and `NTCapBall` included on the charts with `p1NLoc`).

## Not here

The statement in terms of the map `p1NMapSa L c β a η_x` of `Z_{0,3}(ℙ¹)` on `S_a` needs, in
addition, `eⱼ` the reading `χ φ ∘ c` of the centre as a point of the section space, and the
identification of `NTGlHolMid` and of the near part with `∂̄_{jStd}` of `⊕_a exp_{u₀}(η_x) ∘ Ψ_a⁻¹`
on the sphere model of `S_a` (the neck coordinates of `C.A` against those of `nodeSec_G`, and the
weak `∂̄₀` of the glued reading against the pointwise `∂̄` of the glued map).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff Van van_add van_neg van_mulHL βa mulHL
  shH reflH)

/-! ## 1. The anti-glued equation on the whole line -/

section Printed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P)

/-- **Memoir (4.18), second equation, on the whole line**: for `ξ = ntSmFilledOp a h` and
`R ≥ 4`, `⊖̂_a(ξ) = (∂_s + J₀ ∂_t) ⊖_a(h)` almost everywhere on `ℝ × S¹`. -/
theorem ntSmMemoir_antiGlue_univ (hR : 4 ≤ glLength a) (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1)) := by
  set Y := (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1
  have e : ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1 =
      (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGP δ h0 hmono (P.jx) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono (P.jx) 0) k h.1) +
        mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q)
              (ntWN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0) k h.1)) := by
    rw [ntSmFilledOp_antiGlue, ntSmGlDbarAnti_eq]
    change (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGP δ h0 hmono (P.jx) 0 k Y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y)) + _ - _ = _
    simp only [map_sub, map_smul]
    module
  rw [e, map_smul, map_add]
  refine Neck.van_smul _ (Neck.van_add (van_mulHL
    (ntSmGlP_crScN_far J δ h0 hmono P h k) _ fun s _ hs => ?_) (van_mulHL
      (ntSmGlN_crScN_far J δ h0 hmono P (glLength a) (glTwist a) h k) _ fun s _ hs => ?_))
  · simp only [mem_Ioi, not_lt] at hs
    rw [Neck.βa_one isCutoff_stdCutoff (by linarith), sub_self]
  · simp only [mem_Iio, not_lt] at hs
    exact Neck.βa_zero isCutoff_stdCutoff (by linarith)

end Printed

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

/-- **(4.18), anti-glued part, at the node `j`, on the whole line**: for `0 < |a| < r⁽ʲ⁾` and
`R ≥ 4`, `⊖̂_a(T⁽ʲ⁾_a h) = ∂̄₀ ⊖_a h` almost everywhere on `ℝ × S¹`. -/
theorem nt_node_anti_univ (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (hR : 4 ≤ glLength a) (h : SC 0) (k : Fin (Module.finrank ℝ E2)) :
    Van univ (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k ((TT j) a 0 h).1 -
        ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
          (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k h.1)) := by
  rw [ntB_T_eq C j ha ha0]
  exact ntSmMemoir_antiGlue_univ jStd C.δ C.h0 C.hmono (ntBNode C j) ha ha0 hR h k

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The anti-glued part of `f′` on `O`, on the whole line**: on the domain of the patching,
under `NTCapBall`, for `‖a‖ < a₁`, `π_a x = x`, `aⱼ ≠ 0` and `R ≥ 4`,
`⊖̂_{aⱼ}(Q₂ⱼ f′(a, x)) + ⊖̂_{aⱼ}(K₂ⱼ x + D eⱼ) = 0` almost everywhere on `ℝ × S¹`. -/
theorem nt_fillG_anti_core_univ (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : p.1 j ≠ 0) (hR : 4 ≤ glLength (p.1 j)) (k : Fin (Module.finrank ℝ E2)) :
    Van univ (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (ntFillG C hcap e p)).1 +
        ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k
          ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) := by
  have ha0 : ‖p.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm p.1 j).trans_lt hp.1).trans_le (ntA0_le C j)
  have h1 := nt_node_anti_univ C j ha ha0 hR (e j + ntFiDn C j 0 p.2) k
  have h2 := nt_node_anti_univ C j ha ha0 hR (e j) k
  have hth := (ntThJ_hat_anti C j ha ha0 ((TT j) (p.1 j) 0 (e j)) k).2
  have hc := nt_dbarAnti_core C hpa hO ha (jStd.J (pt 2 : S2)) k
  have hc' : ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
      (e j + ntFiDn C j 0 p.2).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j))
      (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k (e j).1 := by
    rw [ntSC_val_add, map_add, hc]; exact add_zero _
  have h5 : (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) =
      (ntRegQ₂ C j 0 (ntFillG C hcap e p) + ((ntPtdK₂j C j).toScOperator 0 p.2 +
        (TT j) 0 0 (e j))) + ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) := by
    rw [← add_assoc, ← ntFillG_I2 C hcap hb e j hp, sub_add_cancel]
  rw [hc', h5, ntFiMod_val_add C j, map_add, hth, ntFiMod_val_add C j, map_add] at h1
  have h3 := van_add h1 (van_neg h2)
  rwa [← map_neg, ← map_add, show ∀ x y z w : H (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0),
    x + y + z - w + -(z - w) = x + y from fun _ _ _ _ => by abel] at h3

/-! ## 2. The commutator term has no neck rows -/

/-- **`K₂ⱼ x = D R₂ⱼ x − Q₂ⱼ D' x` has no neck rows**: its neck blocks are `0`. -/
theorem ntK₂j_neck_zero (j : Fin T.k) (x : (ntEuSc C) 0)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    ((ntPtdK₂j C j).toScOperator 0 x).1.2 o = 0 := by
  obtain ⟨η, hc, -, hr, -⟩ := (mem_ntEu_iff C).1 x.2
  have h4 := ntNChi4_for C j
  have hR4 := ntDown_isRep C h4 hr
  have hcont : IsContSection (fun _ : T.X.S => (pt 2 : S2)) (ntDown c (ntNChi4 T j) η) :=
    isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (ntDown_cont h4.supp h4.smooth.continuous hc)
  have hV1 := isFormRep_linOpN T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G hcont hR4
    p1ncJ0
  have hV2 : IsFormRep (ntDownF c (ntNChi4 T j) (ntForm c η))
      (ntThDownF C h4 0 (ntD C 0 x).1) :=
    ntDownF_isFormRep C h4 (ntDN_rep C (ntLD C) x hc hr)
  have ev : ((ntPtdK₂j C j).toScOperator 0 x).1 =
      linOpN T.chartsOnto C.G C.δ C.h0 C.hmono p1ncJ0 (ntThDown C h4 0 x.1) -
        ntThDownF C h4 0 (ntD C 0 x).1 := by
    rw [ntPtdK₂j_apply]
    change linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) (ntR₂B C j 0 x.1) -
      ntQ₂B C j 0 (ntD C 0 x).1 = _
    have a1 : ntR₂B C j 0 x.1 = ntThDown C h4 0 x.1 := by rw [ntR₂B, ntDnB_zero]
    have a2 : ntQ₂B C j 0 (ntD C 0 x).1 = ntThDownF C h4 0 (ntD C 0 x).1 := by
      rw [ntQ₂B, ntDnFB_zero]
    rw [a1, a2, ← p1ncs_J0]
    exact congrArg (· - ntThDownF C h4 0 (ntD C 0 x).1)
      (toBase_linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 _ _)
  rw [ev]
  set V1 := linOpN T.chartsOnto C.G C.δ C.h0 C.hmono p1ncJ0 (ntThDown C h4 0 x.1) with hV1def
  set V2 := ntThDownF C h4 0 (ntD C 0 x).1 with hV2def
  obtain ⟨j', k⟩ := o
  have hz : formNeckRep C.A j' k (ntRegDel c j η) = 0 :=
    p1ncq_formNeckRep_zero j' k fun p hp => by
      have hev := nt_reg_chi4_neck C j j' hp.le
      by_cases hS : ntNeckOf C j j'
      · simp only [hS, if_true] at hev
        exact nt_reg_del_one c j η hev (C.fold_polar j' p hp.le)
      · simp only [hS, if_false] at hev
        exact nt_reg_del_zero c j η hev
  have hpt : ∀ p, formNeckRep C.A j' k (projF p1ncJ0 (dForm (ntDown c (ntNChi4 T j) η))) p -
      formNeckRep C.A j' k (ntDownF c (ntNChi4 T j) (ntForm c η)) p = 0 := fun p => by
    refine (p1ncq_formNeckRep_sub j' k _ _ p).symm.trans ?_
    change formNeckRep C.A j' k (ntRegDel c j η) p = 0
    rw [hz]
    rfl
  change V1.2 (j', k) - V2.2 (j', k) = 0
  refine H_ext_ae ?_
  set_option maxRecDepth 8000 in
  exact (p1ncq_ae_zero _ _ _ _ (hV1.2 j' k) (hV2.2 j' k) hpt).trans val_zero_ae.symm

/-! ## 3. A node pair from its hat gluing and hat anti-gluing -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {R ϑ : ℝ} {jx jy : Fin A.nn}

local notation "HH" => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)

lemma ntg1_van_sub {I : Set ℝ} {f g : Lp ℝ 2 cyl} (hf : Van I f) (hg : Van I g) :
    Van I (f - g) := by
  rw [sub_eq_add_neg]; exact van_add hf (van_neg hg)

/-- A function vanishing on three sets covering the line vanishes. -/
lemma ntg1_van_cover {f : Lp ℝ 2 cyl} {I J K : Set ℝ} (hI : Van I f) (hJ : Van J f)
    (hK : Van K f) (h : ∀ s, s ∈ I ∨ s ∈ J ∨ s ∈ K) : Van univ f := by
  filter_upwards [hI, hJ, hK] with x h1 h2 h3 _
  rcases h x.1 with h' | h' | h'
  exacts [h1 h', h2 h', h3 h']

/-- `shH c ϑ w = 0` gives `w = 0`. -/
lemma ntg1_shH_inj {m' : ℕ} {d : ℝ} {hd : 0 ≤ d} {c ϑ' : ℝ} {w : H m' hd}
    (h : shH c ϑ' w = 0) : w = 0 := by
  have e : shH c ϑ' w = reflH 0 0 (reflH (-c) (-ϑ') w) := by
    rw [Neck.reflH_reflH_eq_shH, zero_sub, zero_sub, neg_neg, neg_neg]
  rw [e] at h
  have h2 := congrArg (reflH 0 0) h
  rw [Neck.reflH_reflH, map_zero] at h2
  have h3 := congrArg (reflH (-c) (-ϑ')) h2
  rwa [Neck.reflH_reflH, map_zero] at h3

/-- `reflH c ϑ w = 0` gives `w = 0`. -/
lemma ntg1_reflH_inj {m' : ℕ} {d : ℝ} {hd : 0 ≤ d} {c ϑ' : ℝ} {w : H m' hd}
    (h : reflH c ϑ' w = 0) : w = 0 := by
  have h2 := congrArg (reflH c ϑ') h
  rwa [Neck.reflH_reflH, map_zero] at h2

/-- **Where `⊕̂` and `⊖̂` vanish, so do `ξ⁺` and `τξ⁻`**: `β_a² + (1 − β_a)² > 0`. -/
lemma ntg1_van_pair {β : ℝ → ℝ} (hβ : IsCutoff β) {I : Set ℝ} {u w : HH}
    (h1 : Van I (vl (mulHL _ (Neck.m1 hβ R (2 + 0)) u + mulHL _ (Neck.m2 hβ R (2 + 0)) w)))
    (h2 : Van I (vl (mulHL _ (Neck.m5 hβ R (2 + 0)) u + mulHL _ (Neck.m1 hβ R (2 + 0)) w))) :
    Van I (vl u) ∧ Van I (vl w) := by
  have e1 := Neck.val_mulHL_add (Neck.m1 hβ R (2 + 0)) (Neck.m2 hβ R (2 + 0)) u w
  have e2 := Neck.val_mulHL_add (Neck.m5 hβ R (2 + 0)) (Neck.m1 hβ R (2 + 0)) u w
  have key : ∀ b U W : ℝ, b * U + (1 - b) * W = 0 → (b - 1) * U + b * W = 0 → U = 0 ∧ W = 0 :=
    fun b U W hA hB => by
      have hg := Neck.gam_ne b
      constructor
      · have : (b ^ 2 + (1 - b) ^ 2) * U = 0 := by linear_combination b * hA - (1 - b) * hB
        exact (mul_eq_zero.1 this).resolve_left hg
      · have : (b ^ 2 + (1 - b) ^ 2) * W = 0 := by linear_combination (1 - b) * hA + b * hB
        exact (mul_eq_zero.1 this).resolve_left hg
  constructor
  · filter_upwards [e1, e2, h1, h2] with x a1 a2 a3 a4 hx
    have hA := a3 hx; have hB := a4 hx
    rw [a1] at hA; rw [a2] at hB
    exact (key _ _ _ hA hB).1
  · filter_upwards [e1, e2, h1, h2] with x a1 a2 a3 a4 hx
    have hA := a3 hx; have hB := a4 hx
    rw [a1] at hA; rw [a2] at hB
    exact (key _ _ _ hA hB).2

/-- **Where `β_a = 0`, `⊖̂ = −ξ⁺`.** -/
lemma ntg1_van_anti_far {β : ℝ → ℝ} (hβ : IsCutoff β) {I : Set ℝ} {u w : HH}
    (hI : ∀ s ∈ I, R / 2 + 1 ≤ s)
    (h2 : Van I (vl (mulHL _ (Neck.m5 hβ R (2 + 0)) u + mulHL _ (Neck.m1 hβ R (2 + 0)) w))) :
    Van I (vl u) := by
  filter_upwards [Neck.val_mulHL_add (Neck.m5 hβ R (2 + 0)) (Neck.m1 hβ R (2 + 0)) u w, h2]
    with x a1 a2 hx
  have hB := a2 hx
  rw [a1, Neck.βa_zero hβ (hI _ hx)] at hB
  linarith

/-- **Where `β_a = 1`, `⊖̂ = τξ⁻`.** -/
lemma ntg1_van_anti_near {β : ℝ → ℝ} (hβ : IsCutoff β) {I : Set ℝ} {u w : HH}
    (hI : ∀ s ∈ I, s ≤ R / 2 - 1)
    (h2 : Van I (vl (mulHL _ (Neck.m5 hβ R (2 + 0)) u + mulHL _ (Neck.m1 hβ R (2 + 0)) w))) :
    Van I (vl w) := by
  filter_upwards [Neck.val_mulHL_add (Neck.m5 hβ R (2 + 0)) (Neck.m1 hβ R (2 + 0)) u w, h2]
    with x a1 a2 hx
  have hB := a2 hx
  rw [a1, Neck.βa_one hβ (hI _ hx)] at hB
  linarith

variable (δ h0 hmono R ϑ jx jy)

/-- **The hat gluing and anti-gluing of a pair supported near the discs**: if the neck blocks
`(jx, k)`, `(jy, k)` of `y` vanish on `s > s₀ + s₁` and `s₁ + 1 ≤ R/2`, then `⊖̂_a y = 0` on
the whole line and `⊕̂_a y = 0` on `(s₁, R − s₁)`. -/
lemma ntg1_hat_anti_of_near {s₁ : ℝ} (hR : s₁ + 1 ≤ R / 2) (y : (fibreBlocks A δ h0 hmono) 0)
    (k : Fin (Module.finrank ℝ E))
    (hx : Van (Ioi (A.s0 jx + s₁)) (vl (y.2 (jx, k))))
    (hy : Van (Ioi (A.s0 jy + s₁)) (vl (y.2 (jy, k)))) :
    Van (Ioo s₁ (R - s₁)) (vl (ntHat δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k y)) ∧
      Van univ (vl (ntAnti δ h0 hmono isCutoff_stdCutoff R ϑ jx jy 0 k y)) := by
  have hP : Van (Ioi s₁) (vl (ntGP δ h0 hmono jx 0 k y)) :=
    Neck.van_shH hx _ 0 fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith
  have hN : Van (Iio (R - s₁)) (vl (ntGN δ h0 hmono R ϑ jy 0 k y)) := by
    change Van _ (vl (-(reflH (R + A.s0 jy) ϑ (y.2 (jy, k)))))
    rw [map_neg]
    exact van_neg (Neck.van_reflH hy _ _ fun s hs => by
      simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)
  constructor
  · change Van _ (vl (mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (ntGP δ h0 hmono jx 0 k y) +
      mulHL _ (Neck.m2 isCutoff_stdCutoff R (2 + 0)) (ntGN δ h0 hmono R ϑ jy 0 k y)))
    rw [map_add]
    exact van_add (van_mulHL hP _ fun s hs h => absurd hs.1 h)
      (van_mulHL hN _ fun s hs h => absurd hs.2 h)
  · change Van _ (vl (mulHL _ (Neck.m5 isCutoff_stdCutoff R (2 + 0)) (ntGP δ h0 hmono jx 0 k y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff R (2 + 0)) (ntGN δ h0 hmono R ϑ jy 0 k y)))
    rw [map_add]
    refine van_add (van_mulHL hP _ fun s _ h => ?_) (van_mulHL hN _ fun s _ h => ?_)
    · simp only [mem_Ioi, not_lt] at h
      rw [Neck.βa_one isCutoff_stdCutoff (by linarith), sub_self]
    · simp only [mem_Iio, not_lt] at h
      exact Neck.βa_zero isCutoff_stdCutoff (by linarith)

end Pair

/-! ## 4. Every neck is a neck of a node -/

/-- The necks of a tree chart are at distinct nodal points (their caps are disjoint). -/
theorem ntg1_node_injective : Injective C.A.node := fun j j' h => by
  by_contra hne
  have h' : C.A.node j ∈ ntGlueCap C.A j' := h ▸ NTGlue.node_mem_ntCap j'
  exact Set.disjoint_left.1 (C.hG.capDisjoint j j' hne) (NTGlue.node_mem_ntCap j) h'

/-- **Every neck of a tree chart is one of the two necks of a node.** -/
theorem ntg1_neck_node (o : Fin C.A.nn) : ∃ j, o = ntNodeX C.A j ∨ o = ntNodeY C.A j := by
  obtain ⟨j, b, hb⟩ := T.mem_nodalPts_iff.1 (C.node_nodal o)
  refine ⟨j, ?_⟩
  cases b
  · exact Or.inl (ntg1_node_injective C (hb.trans (ntNodeX_spec C.A j).symm))
  · exact Or.inr (ntg1_node_injective C (hb.trans (ntNodeY_spec C.A j).symm))

/-! ## 5. The zeros of `f′` on `O` over `a ≠ 0` -/

local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

/-- **The smooth points `eⱼ` with `D eⱼ` carried near the discs**: the neck blocks of
`D eⱼ = T⁽ʲ⁾_0 eⱼ` at the two necks of the node `j` vanish on `s > s₀ + s₁`. -/
def NTDeNear (e : Fin T.k → SC 0) (s₁ : ℝ) : Prop :=
  ∀ j k, Van (Ioi (C.A.s0 (ntNodeX C.A j) + s₁))
      (vl ((((TT j) 0 0 (e j)).1).2 (ntNodeX C.A j, k))) ∧
    Van (Ioi (C.A.s0 (ntNodeY C.A j) + s₁)) (vl ((((TT j) 0 0 (e j)).1).2 (ntNodeY C.A j, k)))

/-- **`NTDeNear` holds for `e = 0`.** -/
theorem ntDeNear_zero (s₁ : ℝ) : NTDeNear C (fun _ => 0) s₁ := fun j k => by
  have h : ∀ o, (((TT j) 0 0 ((fun _ => (0 : SC 0)) j)).1).2 o = 0 := fun o => by
    rw [show ((fun _ => (0 : SC 0)) j) = 0 from rfl, map_zero]; rfl
  rw [h, h]
  erw [map_zero]
  exact ⟨Neck.van_zero _, Neck.van_zero _⟩

/-- **The glued maps are holomorphic in the middle of the necks**, read at the nodes:
`∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = 0` almost everywhere on `(s₁, R(aⱼ) − s₁) × S¹` at every node. -/
def NTGlHolMid (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) (s₁ : ℝ) : Prop :=
  ∀ j k, Van (Ioo s₁ (glLength (p.1 j) - s₁))
    (vl (ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
      (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1))

/-- `f′` is carried by the far part of the necks when `ntN x` is. -/
theorem ntg1_fillG_isFar (e : Fin T.k → SC 0) {p : (parDom VV (ntEuSc C)) 0}
    (hp : ‖p.1‖ < ntA0 C) {σ : ℝ}
    (hσ : ∀ j, p.1 j ≠ 0 → ∀ j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (hN : ntIsFar σ ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0)) :
    ntIsFar σ ((ntFillG C hcap e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  have hj : ∀ j, ‖p.1 j‖ < (ntFiMod C j).r := fun j =>
    ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  change ntIsFar σ (((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) +
    ((ntGl C e p).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) -
    ((ntEAnti C e p.1).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0))
  rw [sub_eq_add_neg]
  refine ntbg_isFar_add (ntbg_isFar_add hN ?_) (ntbg_isFar_neg ?_)
  · unfold ntGl
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntGlJ_isFar C e j (hj j) (hσ j)
  · unfold ntEAnti
    rw [ntbg_val_sum]
    exact ntbg_isFar_sum _ fun j _ => ntEAntiJ_isFar C e j (hj j) (hσ j)


/-- The neck blocks of `K₂ⱼ x + D eⱼ` are those of `D eⱼ`. -/
lemma ntg1_K_neck (e : Fin T.k → SC 0) (j : Fin T.k) (x : (ntEuSc C) 0)
    (o : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (((ntPtdK₂j C j).toScOperator 0 x + (TT j) 0 0 (e j)).1).2 o =
      (((TT j) 0 0 (e j)).1).2 o := by
  change (((ntPtdK₂j C j).toScOperator 0 x).1).2 o + (((TT j) 0 0 (e j)).1).2 o = _
  rw [ntK₂j_neck_zero, zero_add]

/-- The neck blocks of `Q₂ⱼ w` at the two necks of `j` are those of `w`, for `w` without disc
blocks. -/
lemma ntg1_Q₂_neck (j : Fin T.k) {w : (ntFib C) 0}
    (hw : (w.1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0).1 = 0) (k : Fin (Module.finrank ℝ E2)) :
    ((ntRegQ₂ C j 0 w).1).2 (ntNodeX C.A j, k) = (w.1).2 (ntNodeX C.A j, k) ∧
      ((ntRegQ₂ C j 0 w).1).2 (ntNodeY C.A j, k) = (w.1).2 (ntNodeY C.A j, k) := by
  have hd := ntPtd_thDown_of_fst (ntNChi4_for C j) hw
  have e : (ntRegQ₂ C j 0 w).1 = ntThDownF C (ntNChi4_for C j) 0 w.1 := by
    rw [ntRegQ₂_coe, ntQ₂B, ntDnFB_zero]
  rw [e, hd.2, hd.2, if_pos (ntPtd_neckOf_X C j), if_pos (ntPtd_neckOf_Y C j)]
  exact ⟨rfl, rfl⟩

/-- **The zeros of `f′` on `O` over `a ≠ 0`, read on the blocks.**  On the domain of the
patching, under `NTCapBall`, let `(a, x)` lie on the retract `O` (`‖a‖ < a₁`, `π_a x = x`) with
every `aⱼ ≠ 0`, let `1 ≤ s₁` with `s₁ + 1 < R(aⱼ)/2`, and let `σ` satisfy `s₀ + s₁ ≤ σ` at every
neck and `σ + 2 < R(aⱼ)/2 + s₀` at every node and neck.  If `D eⱼ` is carried by `s ≤ s₀ + s₁`
on the necks of `j` (`NTDeNear`), then

  `f′(a, x) = 0  ↔  ntN x is carried by the far part (s > σ) of the necks  ∧
                    ∂̄₀ ⊕_{aⱼ}(eⱼ + R₂ⱼ x) = 0 on (s₁, R(aⱼ) − s₁) × S¹ at every node`.

The first condition is `∂̄(exp_c η_x) = 0` off the far part of the necks
(`GWMemoir.nt_fillG_zero_dbar_near` for its consequences on the nodal surface); the second is the
holomorphy of the glued reading in the middle of the glued necks. -/
theorem nt_fillG_zero_iff_core (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁) (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2)
    (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ) (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j')
    (hDe : NTDeNear C e s₁) :
    ntFillG C hcap e p = 0 ↔
      ntIsFar σ ((ntN C hcap p.2).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) ∧
        NTGlHolMid C e p s₁ := by
  -- the hat gluing and anti-gluing of `K₂ⱼ x + D eⱼ`
  have hK : ∀ j k,
      Van (Ioo s₁ (glLength (p.1 j) - s₁)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) ∧
      Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1)) := fun j k => by
    refine ntg1_hat_anti_of_near C.δ C.h0 C.hmono _ _ _ _ (hR j).le _ k ?_ ?_
    · rw [ntg1_K_neck]; exact (hDe j k).1
    · rw [ntg1_K_neck]; exact (hDe j k).2
  constructor
  · intro h0
    refine ⟨ntbg_ntN_isFar C hcap e hp.1 (fun j _ j' => hσ2 j j') h0, fun j k => ?_⟩
    have hh := nt_fillG_hat C hcap hb e j hp (ha j) k
    rw [h0, map_zero] at hh
    set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
      (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1
    set Hz := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) 0 k
      ((0 : (fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)) 0)).1
    set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (p.1 j)) (glTwist (p.1 j))
      (ntNodeX C.A j) (ntNodeY C.A j) 0 k
      ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1
    have hz : Hz = 0 := map_zero _
    have e1 : Gl = (2 : ℝ) • ((Hz + Hk) - (Hz + Hk - (1 / 2 : ℝ) • Gl)) := by
      rw [sub_sub_cancel, smul_smul]; norm_num
    rw [e1, map_smul, map_sub]
    refine Neck.van_smul _ (ntg1_van_sub ?_
      (Neck.van_mono hh fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    rw [hz, zero_add]
    exact (hK j k).1
  · rintro ⟨hN, hM⟩
    have hF := ntg1_fillG_isFar C hcap e hp.1 (fun j _ j' => hσ2 j j') hN
    refine Subtype.ext (Prod.ext hF.1 (funext fun ok => ?_))
    obtain ⟨o, k⟩ := ok
    obtain ⟨j, rfl | rfl⟩ := ntg1_neck_node C o
    all_goals
      set F := ntFillG C hcap e p with hFdef
      set R := glLength (p.1 j)
      have hRj := hR j
      have hR4 : 4 ≤ R := by linarith
      have hQ := ntg1_Q₂_neck C j hF.1 k
      set ξ := (ntRegQ₂ C j 0 F).1 with hξ
      -- `⊕̂ ξ = 0` in the middle
      have hhat : Van (Ioo s₁ (R - s₁)) (vl (ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ)) := by
        have hh := Neck.van_mono (nt_fillG_hat C hcap hb e j hp (ha j) k)
          (J := Ioo s₁ (R - s₁)) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        set Hq := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ
        set Hk := ntHat C.δ C.h0 C.hmono isCutoff_stdCutoff R (glTwist (p.1 j)) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k ((ntPtdK₂j C j).toScOperator 0 p.2 + (TT j) 0 0 (e j)).1
        set Gl := ntSmGlDbar C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0) k (e j + ntFiDn C j 0 p.2).1
        have e2 : Hq = (Hq + Hk - (1 / 2 : ℝ) • Gl) - Hk + (1 / 2 : ℝ) • Gl := by abel
        rw [e2, map_add, map_sub, map_smul]
        exact Neck.van_add (ntg1_van_sub hh (hK j k).1) (Neck.van_smul (1 / 2 : ℝ) (hM j k))
      -- `⊖̂ ξ = 0` on the whole line
      have hanti : Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff R
          (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k ξ)) := by
        have h2 := ntg1_van_sub (nt_fillG_anti_core_univ C hcap hb e j hp hpa hO (ha j) hR4 k)
          (hK j k).2
        rw [← map_sub, add_sub_cancel_right] at h2
        exact h2
      have hpair := ntg1_van_pair (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
        isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
        (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ) hhat
        (Neck.van_mono hanti (subset_univ _))
      have hfx : Van (Iic σ) (vl (F.1.2 (ntNodeX C.A j, k))) := hF.2 _
      have hfy : Van (Iic σ) (vl (F.1.2 (ntNodeY C.A j, k))) := hF.2 _
    · -- the first neck
      have hP : ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ = 0 := by
        refine Neck.eq_zero_of_van_univ (ntg1_van_cover (I := Iic s₁) (J := Ioo s₁ (R - s₁))
          (K := Ici (R / 2 + 1)) ?_ hpair.1
          (ntg1_van_anti_far (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
            isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
            (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ)
            (fun s hs => hs) (Neck.van_mono hanti (subset_univ _))) fun s => ?_)
        · change Van _ (vl (shH (-C.A.s0 (ntNodeX C.A j)) 0 (ξ.2 (ntNodeX C.A j, k))))
          rw [hQ.1]
          exact Neck.van_shH hfx _ 0 fun s hs => by
            simp only [mem_Iic] at hs ⊢; linarith [hσ1 (ntNodeX C.A j)]
        · by_cases h1 : s ≤ s₁
          · exact Or.inl h1
          · by_cases h2 : s < R - s₁
            · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
            · exact Or.inr (Or.inr (by simp only [mem_Ici]; linarith))
      have hP' : shH (-C.A.s0 (ntNodeX C.A j)) 0 (ξ.2 (ntNodeX C.A j, k)) = 0 := hP
      rw [hQ.1] at hP'
      exact ntg1_shH_inj hP'
    · -- the second neck
      have hN' : ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ = 0 := by
        refine Neck.eq_zero_of_van_univ (ntg1_van_cover (I := Iic (R / 2 - 1))
          (J := Ioo s₁ (R - s₁)) (K := Ici (R - s₁))
          (ntg1_van_anti_near (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (R := R)
            isCutoff_stdCutoff (u := ntGP C.δ C.h0 C.hmono (ntNodeX C.A j) 0 k ξ)
            (w := ntGN C.δ C.h0 C.hmono R (glTwist (p.1 j)) (ntNodeY C.A j) 0 k ξ)
            (fun s hs => hs) (Neck.van_mono hanti (subset_univ _))) hpair.2 ?_ fun s => ?_)
        · change Van _ (vl (-(reflH (R + C.A.s0 (ntNodeY C.A j)) (glTwist (p.1 j))
            (ξ.2 (ntNodeY C.A j, k)))))
          rw [hQ.2, map_neg]
          exact van_neg (Neck.van_reflH hfy _ _ fun s hs => by
            simp only [mem_Ici] at hs; simp only [mem_Iic]; linarith [hσ1 (ntNodeY C.A j)])
        · by_cases h1 : s ≤ R / 2 - 1
          · exact Or.inl h1
          · by_cases h2 : s < R - s₁
            · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
            · exact Or.inr (Or.inr (by simp only [mem_Ici]; linarith))
      have hN'' : -(reflH (R + C.A.s0 (ntNodeY C.A j)) (glTwist (p.1 j))
          (ξ.2 (ntNodeY C.A j, k))) = 0 := hN'
      rw [neg_eq_zero, hQ.2] at hN''
      exact ntg1_reflH_inj hN''



/-! ## 7. The near part read on the nodal surface -/

/-- **`ntN x` is carried by the far part when `exp_c(η_x)` is holomorphic off it**: under
`NTZeroHyp`, if `∂̄(exp_c η_x)` vanishes at the points `ψᵢ(p)` of the discs with `discCut p ≠ 0`
(`|p − (0, ½)|² < 1/8`) and at the points `σ(s, t)` of the necks with `s₀ < s ≤ σ`, then
`ntN x` is carried by `s > σ`. -/
theorem nt_ntN_isFar_of_dbar {x : (ntEuSc C) 0} (H : NTZeroHyp C hcap x) {σ : ℝ}
    (hd : ∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C x)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0)
    (hn : ∀ j (q : ℝ × ℝ), C.A.s0 j < q.1 → q.1 ≤ σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C x)) (T.X.polar (C.A.hol j) q) = 0) :
    ntIsFar σ ((ntN C hcap x).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) := by
  set ξ := ntSecF c C.L (ntKEta C x)
  have hz : ∀ y, T.X.dbar jStd (ntExp c C.L (ntKEta C x)) y = 0 → ξ y = 0 := fun y h =>
    (ntbg_secF_eq_zero_iff C.L _ y (H.unit y)).2 h
  have hr := H.rep
  refine ⟨funext fun o => ?_, fun jk => ?_⟩
  · obtain ⟨i, d, k⟩ := o
    have hf : formDiscRep C.ntAtlas i d k ξ = 0 := funext fun q => by
      change discCut q * crd k (formAt c.fold (C.A.center i) ξ
        (T.X.discPt (C.A.center i) (C.A.ε i) q) (EuclideanSpace.single d 1)) = 0
      by_cases hq : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8
      · have h0 := hz _ (hd i q hq)
        simp [formAt, h0]
      · have : discCut q = 0 := Real.smoothTransition.zero_of_nonpos (by
          simp only [not_lt] at hq; linarith)
        rw [this, zero_mul]
    refine H_ext_ae ((hr.1 i d k).trans ?_)
    rw [hf]
    exact val_zero_ae.symm
  · obtain ⟨j, k⟩ := jk
    filter_upwards [hr.2 j k] with q hq hqI
    refine Eq.trans hq ?_
    by_cases hp : 0 < q.1 - C.A.s0 j
    · change Real.smoothTransition (q.1 - C.A.s0 j) *
        crd k (T.X.formInPolar c.fold ξ (C.A.hol j) (C.A.node j) q) = 0
      unfold NodalSurface.formInPolar
      have h0 : ξ (T.X.polar (C.A.hol j) q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (T.X.polar (C.A.hol j)) q (1, 0)) = 0 := by
        rw [hz _ (hn j q (by linarith) hqI)]; rfl
      rw [h0, map_zero, map_zero, mul_zero]
    · change Real.smoothTransition (q.1 - C.A.s0 j) * _ = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]


/-- **`D eⱼ` is carried near the discs when `eⱼ` is `J₀`-holomorphic on the far part of the
necks**: if `½ ∂̄₀` of the neck rows of `eⱼ` at the two necks of `j` vanishes on `s > s₀ + s₁`,
`s₁ ≥ 1`, then `NTDeNear C e s₁` (`D = ½ ∂̄₀` on the necks beyond `s₀ + 1`,
`GWMemoir.neckRowNL_far`). -/
theorem ntDeNear_of_dbar (e : Fin T.k → SC 0) {s₁ : ℝ} (hs₁ : 1 ≤ s₁)
    (he : ∀ j k, Van (Ioi (C.A.s0 (ntNodeX C.A j) + s₁))
        (vl (neckDbarNL C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) 0 (ntNodeX C.A j, k) (e j).1)) ∧
      Van (Ioi (C.A.s0 (ntNodeY C.A j) + s₁))
        (vl (neckDbarNL C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) 0 (ntNodeY C.A j, k) (e j).1))) :
    NTDeNear C e s₁ := fun j k => by
  have key : ∀ o : Fin C.A.nn, Van (Ioi (C.A.s0 o + s₁))
      (vl (neckDbarNL C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) 0 (o, k) (e j).1)) →
      Van (Ioi (C.A.s0 o + s₁)) (vl ((((TT j) 0 0 (e j)).1).2 (o, k))) := fun o h => by
    have e1 : (((TT j) 0 0 (e j)).1).2 (o, k) =
        neckRowNL C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2)) (o, k) (e j).1 := by
      rw [(ntFiMod C j).zero]; rfl
    have hf := Neck.van_mono (neckRowNL_far C.G C.δ C.h0 C.hmono (jStd.J (pt 2 : S2)) 0 (o, k)
      (e j).2) (J := Ioi (C.A.s0 o + s₁)) fun s hs => by
        simp only [mem_Ioi] at hs ⊢; linarith
    rw [e1]
    have h2 := van_add hf h
    rwa [← map_add, sub_add_cancel] at h2
  exact ⟨key _ (he j k).1, key _ (he j k).2⟩

variable {C hcap} in
/-- **At a zero of `f′` on `O`**: `exp_c(η_x)` is holomorphic on the disc cores and on the necks
for `s₀ + 1 ≤ s < σ`, and the glued readings are holomorphic in the middle of the glued necks. -/
theorem nt_fillG_zero_dbar (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) (H : NTZeroHyp C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') (hDe : NTDeNear C e s₁)
    (h0 : ntFillG C hcap e p = 0) :
    (∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0) ∧
    (∀ j (q : ℝ × ℝ), C.A.s0 j + 1 ≤ q.1 → q.1 < σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0) ∧
    NTGlHolMid C e p s₁ :=
  have h := nt_fillG_zero_dbar_near C hcap e hp.1 H (fun j _ j' => hσ2 j j') h0
  ⟨h.1, h.2, ((nt_fillG_zero_iff_core C hcap hb e hp hpa hO ha hs₁ hR hσ1 hσ2 hDe).1 h0).2⟩

variable {C hcap} in
/-- **The converse on `O`**: if `exp_c(η_x)` is holomorphic on the discs (`discCut ≠ 0`) and on
the necks for `s₀ < s ≤ σ`, and the glued readings are holomorphic in the middle of the glued
necks, then `f′(a, x) = 0`. -/
theorem nt_fillG_eq_zero_of_dbar (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0)
    {p : (parDom VV (ntEuSc C)) 0} (hp : p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW)
    (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
    (ha : ∀ j, p.1 j ≠ 0) (H : NTZeroHyp C hcap p.2) {s₁ σ : ℝ} (hs₁ : 1 ≤ s₁)
    (hR : ∀ j, s₁ + 1 < glLength (p.1 j) / 2) (hσ1 : ∀ o, C.A.s0 o + s₁ ≤ σ)
    (hσ2 : ∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') (hDe : NTDeNear C e s₁)
    (hd : ∀ i (q : ℝ × ℝ), q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.discPt (C.A.center i) (C.A.ε i) q) = 0)
    (hn : ∀ j (q : ℝ × ℝ), C.A.s0 j < q.1 → q.1 ≤ σ →
      T.X.dbar jStd (ntExp c C.L (ntKEta C p.2)) (T.X.polar (C.A.hol j) q) = 0)
    (hM : NTGlHolMid C e p s₁) : ntFillG C hcap e p = 0 :=
  (nt_fillG_zero_iff_core C hcap hb e hp hpa hO ha hs₁ hR hσ1 hσ2 hDe).2
    ⟨nt_ntN_isFar_of_dbar C hcap H hd hn, hM⟩

/-! ## 6. The hypotheses are satisfiable -/

omit C in
/-- `glLength r > M` for `0 < r ≤ 1/(|M| + 3)`. -/
lemma ntg1_glLength_gt (M : ℝ) {r : ℝ} (hr : 0 < r) (hrM : r ≤ 1 / (|M| + 3)) :
    M < glLength (r : ℂ) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h3 : 0 < |M| + 3 := by positivity
  have hinv : |M| + 3 ≤ r⁻¹ := by
    rw [le_inv_comm₀ h3 hr]; rwa [one_div] at hrM
  have he := Real.add_one_le_exp r⁻¹
  have h1 := Real.exp_one_lt_d9
  change M < Real.exp ‖(r : ℂ)‖⁻¹ - Real.exp 1
  rw [hn]
  linarith [le_abs_self M]

/-- **Points of `O` with large gluing lengths**: for every `M` there is `(a, 0)` in the domain of
the patching, on the retract `O`, with `aⱼ ≠ 0` and `R(aⱼ) > M` at every node. -/
theorem ntg1_core_point (M : ℝ) :
    ∃ p : (parDom VV (ntEuSc C)) 0, p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
      (∀ j, M < glLength (p.1 j)) ∧ p.2 = 0 := by
  set r : ℝ := min (min (ntA0 C) (ntSpA1 C) / 2) (1 / (|M| + 3))
  have hm : 0 < min (ntA0 C) (ntSpA1 C) := lt_min (ntA0_pos C) (ntSpA1_pos C)
  have hr : 0 < r := lt_min (half_pos hm) (by positivity)
  have hn : ‖(fun _ => (r : ℂ) : VV)‖ ≤ r := by
    refine (pi_norm_const_le (r : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hlt : r < min (ntA0 C) (ntSpA1 C) :=
    (min_le_left _ _).trans_lt (half_lt_self hm)
  refine ⟨((fun _ => (r : ℂ) : VV), 0), ⟨?_, ?_⟩, ?_, map_zero _, fun _ => ?_, fun _ => ?_, rfl⟩
  · change ‖(fun _ => (r : ℂ) : VV)‖ < ntA0 C
    exact hn.trans_lt (hlt.trans_le (min_le_left _ _))
  · change ‖(0 : (ntEuSc C) 0)‖ < ntPtdRad C hcap
    rw [norm_zero]; exact ntPtdRad_pos C hcap
  · change ‖(fun _ => (r : ℂ) : VV)‖ < ntSpA1 C
    exact hn.trans_lt (hlt.trans_le (min_le_right _ _))
  · change (r : ℂ) ≠ 0
    exact_mod_cast hr.ne'
  · exact ntg1_glLength_gt M hr (min_le_right _ _)

/-- **The hypotheses of `nt_fillG_zero_iff_core` other than `NTCapBall` hold together**, at a
point `(a, 0)` of `O`, with `s₁ = 1`, `σ = Σ |s₀| + 1` and `e = 0`. -/
theorem nt_fillG_zero_iff_core_sat :
    ∃ (p : (parDom VV (ntEuSc C)) 0) (s₁ σ : ℝ), p ∈ ppDom VV (ntEuSc C) (ntA0 C) WW ∧
      ‖p.1‖ < ntSpA1 C ∧ ntProj C isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
      1 ≤ s₁ ∧ (∀ j, s₁ + 1 < glLength (p.1 j) / 2) ∧ (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
      (∀ j j', σ + 2 < glLength (p.1 j) / 2 + C.A.s0 j') ∧ NTDeNear C (fun _ => 0) s₁ ∧
      p.2 = 0 := by
  set σ : ℝ := ∑ o, |C.A.s0 o| + 1
  have hσ0 : 1 ≤ σ := by
    have : 0 ≤ ∑ o, |C.A.s0 o| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  obtain ⟨p, hp, hpa, hO, ha, hR, hx⟩ := ntg1_core_point C hcap (2 * σ + 6)
  refine ⟨p, 1, σ, hp, hpa, hO, ha, le_rfl, fun j => by linarith [hR j], fun o => ?_,
    fun j j' => by linarith [hR j, C.hs0 j'], ntDeNear_zero C 1, hx⟩
  have hj : |C.A.s0 o| ≤ ∑ o, |C.A.s0 o| :=
    Finset.single_le_sum (f := fun o => |C.A.s0 o|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ o)
  linarith [le_abs_self (C.A.s0 o)]

end GWMemoir

/-- **The hypotheses of `nt_fillG_zero_iff_core`, `nt_fillG_zero_dbar` and
`nt_fillG_eq_zero_of_dbar` are satisfiable on `sphTree2`**: on the chart of
`nt_exists_chart_sphTree2` (local addition `p1NLoc`), `NTCapBall` holds and there is a point
`(a, 0)` of `O` with the remaining hypotheses (`NTZeroHyp` included), for `e = 0`. -/
theorem GWMemoir.nt_fillG_zero_iff_core_sphTree2 :
    ∃ (C : GWMemoir.NTChart GWMemoir.sphTree2 GWMemoir.ntCentre2)
      (hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre2), C.L = GWMemoir.p1NLoc ∧
      GWMemoir.NTCapBall C (GWMemoir.ntPtdRad C hcap) ∧
      ∃ (p : (GWMemoir.parDom (Fin GWMemoir.sphTree2.k → ℂ) (GWMemoir.ntEuSc C)) 0) (s₁ σ : ℝ),
        p ∈ GWMemoir.ppDom (Fin GWMemoir.sphTree2.k → ℂ) (GWMemoir.ntEuSc C) (GWMemoir.ntA0 C)
          {x | ‖x‖ < GWMemoir.ntPtdRad C hcap} ∧
        ‖p.1‖ < GWMemoir.ntSpA1 C ∧
        GWMemoir.ntProj C GWMemoir.Neck.isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
        1 ≤ s₁ ∧ (∀ j, s₁ + 1 < GWMemoir.Neck.glLength (p.1 j) / 2) ∧
        (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
        (∀ j j', σ + 2 < GWMemoir.Neck.glLength (p.1 j) / 2 + C.A.s0 j') ∧
        GWMemoir.NTDeNear C (fun _ => 0) s₁ ∧ GWMemoir.NTZeroHyp C hcap p.2 := by
  obtain ⟨C, -, hL, -, -, -⟩ := GWMemoir.nt_exists_chart_sphTree2
  have hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre2 :=
    GWMemoir.ntNodeDiscs_std (T := GWMemoir.sphTree2) {0} _
  obtain ⟨p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hx⟩ :=
    GWMemoir.nt_fillG_zero_iff_core_sat C hcap
  refine ⟨C, hcap, hL, GWMemoir.ntCapBall_p1NLoc C hL _, p, s₁, σ, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, ?_⟩
  rw [hx]
  exact GWMemoir.ntZeroHyp_zero C hcap (GWMemoir.ntCapBall_p1NLoc C hL _)

/-- **The hypotheses of `nt_fillG_zero_iff_core`, `nt_fillG_zero_dbar` and
`nt_fillG_eq_zero_of_dbar` are satisfiable on `chain3`.** -/
theorem GWMemoir.nt_fillG_zero_iff_core_chain3 :
    ∃ (C : GWMemoir.NTChart GWMemoir.chain3 GWMemoir.ntCentre3)
      (hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre3), C.L = GWMemoir.p1NLoc ∧
      GWMemoir.NTCapBall C (GWMemoir.ntPtdRad C hcap) ∧
      ∃ (p : (GWMemoir.parDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C)) 0) (s₁ σ : ℝ),
        p ∈ GWMemoir.ppDom (Fin GWMemoir.chain3.k → ℂ) (GWMemoir.ntEuSc C) (GWMemoir.ntA0 C)
          {x | ‖x‖ < GWMemoir.ntPtdRad C hcap} ∧
        ‖p.1‖ < GWMemoir.ntSpA1 C ∧
        GWMemoir.ntProj C GWMemoir.Neck.isCutoff_stdCutoff p.1 p.2 = p.2 ∧ (∀ j, p.1 j ≠ 0) ∧
        1 ≤ s₁ ∧ (∀ j, s₁ + 1 < GWMemoir.Neck.glLength (p.1 j) / 2) ∧
        (∀ o, C.A.s0 o + s₁ ≤ σ) ∧
        (∀ j j', σ + 2 < GWMemoir.Neck.glLength (p.1 j) / 2 + C.A.s0 j') ∧
        GWMemoir.NTDeNear C (fun _ => 0) s₁ ∧ GWMemoir.NTZeroHyp C hcap p.2 := by
  obtain ⟨C, -, hL, -, -, -⟩ := GWMemoir.nt_exists_chart_chain3
  have hcap : GWMemoir.NTNodeDiscs GWMemoir.ntCentre3 :=
    GWMemoir.ntNodeDiscs_std (T := GWMemoir.chain3) {0} _
  obtain ⟨p, s₁, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hx⟩ :=
    GWMemoir.nt_fillG_zero_iff_core_sat C hcap
  refine ⟨C, hcap, hL, GWMemoir.ntCapBall_p1NLoc C hL _, p, s₁, σ, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, ?_⟩
  rw [hx]
  exact GWMemoir.ntZeroHyp_zero C hcap (GWMemoir.ntCapBall_p1NLoc C hL _)
