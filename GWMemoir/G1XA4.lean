import GWMemoir.G1XA3

/-!
# The gluing family at a node pair when `D` has a cokernel

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (p. 118)
and 5.5 (pp. 152–160) with `J` constant, at a constant map from a nodal surface `Xs` of any
genus, on the data `P : NTSmNode J A δ h0 hmono` at a node pair.  The input on `D` is
`G1xGlobal J δ h0 hmono P V` (`GWMemoir.G1XA1`): `D⁺ (x, v) = D x + W v` is onto on every level,
with kernel the constants.  It replaces `NTSmGlobal` of `GWMemoir.NTGlueSmCpt`.

* `G1xGlobal.toCok`: the data of `GWMemoir.G1XA2` for `D`.
* `g1xaCrSc_isScFredholm`, `g1xaCrSc_isRegularizing`, `g1xaCrSc_scIndex`, `g1xaCrSc_ker`: `D` is
  sc-Fredholm and regularizing of index `dim E - dim V`, with kernel the constants.
* `g1xaProj_glueK_small`: for the projection `lam : F_m → V` along the range of `D`, the norm of
  `lam ∘ K_a` tends to `0` as `a → 0`, since `K_a x` is carried by the far part of the necks.
* **`g1xaPOp_estimate`**: `‖x‖ + ‖v‖ ≤ K (‖(D + K_a) x + W v‖ + ‖ℓ x‖)` for `|a| < r`, `K`
  independent of `a`.  It follows from the centre bound `ntSmGlueKGlued` for `D + K_a`, which is
  local to the necks, and from `g1xaProj_glueK_small`.
* **`g1xaGlueK_centre_plus`**: the centre bound for `D⁺`, without remainder:
  `‖K_a x‖ ≤ C ‖(D + K_a) x + W v‖` for `0 < |a| < r`; `g1xaGlueK_centre_plus_length`: the same
  for `φ(|a|) ≥ ρ`; `g1xaGlueKEstimate`: `NTSmGlueKEstimate` holds.
* **`g1xaGlueCompactZero`**, **`g1xaGlueCompact`**: the compactness of the family at `a = 0` and on
  the disc `|a| < a₀`.
* **`g1xaGlueFam_isScFredholm`**: every member of the family is sc-Fredholm of index
  `dim E - dim V`.

The conditions `W_neck_x`, `W_neck_y` of `G1xGlobal` are not used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (glLength glTwist isCutoff_stdCutoff Van)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-! ## 1. `D` -/

variable {J δ h0 hmono P} in
/-- `D` with the constants and the complement `W` of its range. -/
def G1xGlobal.toCok (g : G1xGlobal J δ h0 hmono P V) : G1xaCok DD E V where
  c n := ntCstLv (A := A) δ h0 hmono n
  W := g.W
  ell := ntSmGlueEll0 J δ h0 hmono P
  c_incl n e := ntIncl_cstLv δ h0 hmono n e
  W_incl := g.W_incl
  ell_c e := ntSmGlueEll0_cst J δ h0 hmono P e
  T_c e := ntCrLv_cstLv J P.hX P.hsm P.G δ h0 hmono 0 e
  onto := g.onto
  ker := g.ker

section Op

variable (g : G1xGlobal J δ h0 hmono P V)

include g

/-- **`D` is sc-Fredholm.** -/
theorem g1xaCrSc_isScFredholm : IsScFredholm DD := g.toCok.isScFredholm

/-- **`D` is regularizing.** -/
theorem g1xaCrSc_isRegularizing : (DD).IsRegularizing := g.toCok.isRegularizing

/-- **The index of `D` is `dim E - dim V`.** -/
theorem g1xaCrSc_scIndex :
    scIndex DD = (Module.finrank ℝ E : ℤ) - Module.finrank ℝ V := g.toCok.scIndex_eq

/-- **The kernel of `D` is the constants**, on every level. -/
theorem g1xaCrSc_ker (n : ℕ) (x : SE n) :
    DD n x = 0 ↔ ∃ e : E, x = ntCstLv (A := A) δ h0 hmono n e := by
  constructor
  · intro h
    exact (g.toCok.ker_lvl n x 0 (by rw [map_zero, add_zero]; exact h)).2
  · rintro ⟨e, rfl⟩
    exact ntCrLv_cstLv J P.hX P.hsm P.G δ h0 hmono n e

/-- The kernel of `D` on level `0`, in the form of `GWMemoir.NTTreeOnto3`. -/
theorem g1xaKerConst : NTKerConst J P.hX P.G δ h0 hmono := by
  intro v hv h
  have h1 : DD 0 ⟨v, hv⟩ = 0 := Subtype.ext h
  obtain ⟨e, he⟩ := (g1xaCrSc_ker J δ h0 hmono P g 0 ⟨v, hv⟩).1 h1
  exact ⟨e, congrArg Subtype.val he⟩

end Op

/-! ## 2. `K_a` and the projection to the complement -/

/-- **`K_a x` is carried by the far part of the necks**, on every level. -/
lemma g1xaFar_glueK {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) {S : ℝ}
    (hS : ∀ j, S + 2 < glLength a / 2 + A.s0 j) (m : ℕ) (x : SE m) :
    G1xaFar δ h0 hmono m S ((ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x).1 := by
  have e : ((ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x).1 =
      (fibreBlocks A δ h0 hmono).incl m (ntKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (P.jx) (P.jy) m x.1) := rfl
  have h := ntSmIsFar_glKL (β := Neck.stdCutoff) (hβ := isCutoff_stdCutoff) (ϑ := glTwist a)
    P.hxy hS ((blocks A δ h0 hmono).toBase m x.1)
  rw [← ntSmToBase_glKL P.hxy] at h
  rw [e]
  refine ⟨?_, fun jk => ?_⟩
  · change ((finPiSc fun _ : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  · have h2 := h.2 jk
    rw [val_fibreNeck_toBase] at h2
    exact h2

/-- **The projection of `K_a x` to a finite-dimensional space is small**: for a bounded linear
`lam : F_m → V`, `‖lam (K_a x)‖ ≤ ε ‖K_a x‖` for `0 < |a| < r(ε)`. -/
theorem g1xaProj_glueK_small (m : ℕ) (lam : SF m →L[ℝ] V) {eps : ℝ} (heps : 0 < eps) :
    ∃ r > 0, ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P), ‖a‖ < r → ∀ x : SE m,
      ‖lam ((ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x)‖ ≤
        eps * ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ := by
  obtain ⟨S, hS⟩ := (g1xa_tail_blocks (A := A) δ h0 hmono m
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m) lam eps heps).exists
  refine ⟨glSmall (2 * (S + 2 + ∑ j, |A.s0 j|)), glSmall_pos _, fun a ha ha0 har x => ?_⟩
  have hR := lt_glLength ha har
  refine hS _ (g1xaFar_glueK J δ h0 hmono P ha ha0 (fun j => ?_) m x)
  have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
    Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [neg_abs_le (A.s0 j)]

/-! ## 3. The uniform estimate -/

section Est

variable (g : G1xGlobal J δ h0 hmono P V)

/-- **The uniform estimate for `(x, v) ↦ (D + K_a) x + W v`**: on every level,
`‖x‖ + ‖v‖ ≤ K (‖(D + K_a) x + W v‖ + ‖ℓ x‖)` for `|a| < r`. -/
theorem g1xaPOp_estimate (m : ℕ) : ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ a : ℂ, ‖a‖ < r →
    ∀ (x : SE m) (v : V), ‖x‖ + ‖v‖ ≤
      K * (‖ntSmGluePOp J δ h0 hmono P a m x + g.W m v‖ + ‖ntSmGlueEllL J δ h0 hmono P m x‖) := by
  obtain ⟨C, C', κ, ρ, hC0, hC'0, hκ, hb⟩ :=
    ntSmGlueKCentre_of_glued J δ h0 hmono P (ntSmGlueKGlued J δ h0 hmono P) m
  obtain ⟨lam, hlam⟩ := g.toCok.exists_proj m
  obtain ⟨K, eps, hK, heps, H⟩ := g.toCok.uniform_estimate m hlam (M := C) hC0
  obtain ⟨ρ', hρ'⟩ := exists_exp_le hκ (show 0 < eps / (C' + 1) by positivity)
  obtain ⟨r1, hr1, hl⟩ := g1xaProj_glueK_small J δ h0 hmono P m lam heps
  refine ⟨K, min r1 (glSmall (max ρ ρ')), hK, lt_min hr1 (glSmall_pos _), fun a ha x v => ?_⟩
  refine H ((ntSmGlueKPlus J δ h0 hmono P a).toScOperator m) (fun x => ?_) (fun x => ?_) x v
  · by_cases h : ntSmSmall P a
    · rw [ntSmGlueKPlus_of J δ h0 hmono P h]
      have hR := lt_glLength h.1 (ha.trans_le (min_le_right _ _))
      have h1 := hb a h.1 h.2 ((le_max_left _ _).trans hR.le) x
      have h2 := hρ' _ ((le_max_right _ _).trans hR.le)
      have h3 : C' * Real.exp (-(κ * glLength a)) ≤ eps := by
        calc _ ≤ C' * (eps / (C' + 1)) := mul_le_mul_of_nonneg_left h2 hC'0
          _ = C' / (C' + 1) * eps := by ring
          _ ≤ 1 * eps := by
              refine mul_le_mul_of_nonneg_right ?_ heps.le
              rw [div_le_one (by positivity)]; linarith
          _ = eps := one_mul _
      exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    · rw [ntSmGlueKPlus_of_not J δ h0 hmono P h, norm_zero]
      positivity
  · by_cases h : ntSmSmall P a
    · rw [ntSmGlueKPlus_of J δ h0 hmono P h]
      exact hl a h.1 h.2 (ha.trans_le (min_le_left _ _)) x
    · rw [ntSmGlueKPlus_of_not J δ h0 hmono P h, map_zero, norm_zero, norm_zero, mul_zero]

/-- **The centre bound for `D⁺`**: on every level, `‖K_a x‖ ≤ C ‖(D + K_a) x + W v‖` for
`0 < |a| < r`, all `x` and all `v`. -/
theorem g1xaGlueK_centre_plus (m : ℕ) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P), ‖a‖ < r → ∀ (x : SE m) (v : V),
      ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ ≤
        C * ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x + g.W m v‖ := by
  obtain ⟨K, r, hK, hr, H⟩ := g1xaPOp_estimate J δ h0 hmono P g m
  set d := ‖DD m‖
  set w := ‖g.toCok.WL m‖
  refine ⟨1 + (d + w) * K, r, by positivity, hr, fun a ha ha0 har x v => ?_⟩
  have h : ntSmSmall P a := ⟨ha, ha0⟩
  set c := ntSmGlueCstL J δ h0 hmono P m (ntSmGlueEllL J δ h0 hmono P m x)
  have e1 : ntSmGlueEllL J δ h0 hmono P m (x - c) = 0 := by
    rw [map_sub, ntSmGlueEllL_cst, sub_self]
  have e2 : ntSmGluePOp J δ h0 hmono P a m (x - c) = ntSmGluePOp J δ h0 hmono P a m x := by
    rw [map_sub, ntSmGluePOp_glueCst, sub_zero]
  have e3 : DD m (x - c) = DD m x := by rw [map_sub, ntSmCrScN_glueCst, sub_zero]
  have h1 := H a har (x - c) v
  rw [e1, e2, norm_zero, add_zero] at h1
  have e4 : ntSmGluePOp J δ h0 hmono P a m x =
      (DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x := by
    rw [ntSmGluePOp, ntSmGlueKPlus_of J δ h0 hmono P h]
  rw [e4] at h1
  set y := (DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x + g.W m v
  have e5 : (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x =
      y - DD m (x - c) - g.W m v := by
    rw [e3]
    simp only [y, ScOperator.add_apply]
    abel
  have h2 : ‖DD m (x - c)‖ ≤ d * ‖x - c‖ := (DD m).le_opNorm _
  have h3 : ‖g.W m v‖ ≤ w * ‖v‖ := (g.toCok.WL m).le_opNorm v
  have hd : 0 ≤ d := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hx := norm_nonneg (x - c)
  have hv := norm_nonneg v
  have h4 : ‖x - c‖ ≤ K * ‖y‖ := by linarith
  have h5 : ‖v‖ ≤ K * ‖y‖ := by linarith
  rw [e5]
  calc ‖y - DD m (x - c) - g.W m v‖ ≤ ‖y‖ + ‖DD m (x - c)‖ + ‖g.W m v‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖y‖ + d * (K * ‖y‖) + w * (K * ‖y‖) := by
        have := mul_le_mul_of_nonneg_left h4 hd
        have := mul_le_mul_of_nonneg_left h5 hw
        linarith
    _ = (1 + (d + w) * K) * ‖y‖ := by ring

/-- **The centre bound for `D⁺` in terms of the gluing length**: for `φ(|a|) ≥ ρ`. -/
theorem g1xaGlueK_centre_plus_length (m : ℕ) : ∃ C ρ : ℝ, 0 ≤ C ∧
    ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P), ρ ≤ glLength a → ∀ (x : SE m) (v : V),
      ‖(ntSmGlueK J δ h0 hmono P ha ha0).toScOperator m x‖ ≤
        C * ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x + g.W m v‖ := by
  obtain ⟨C, r, hC, hr, H⟩ := g1xaGlueK_centre_plus J δ h0 hmono P g m
  refine ⟨C, Real.exp r⁻¹, hC, fun a ha ha0 hR x v => H a ha ha0 ?_ x v⟩
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : Real.exp r⁻¹ < Real.exp ‖a‖⁻¹ := by
    have h2 : glLength a = Real.exp ‖a‖⁻¹ - Real.exp 1 := rfl
    have := Real.exp_pos 1
    linarith
  exact (inv_lt_inv₀ hr hpos).1 (Real.exp_lt_exp.1 h1)

include g in
/-- **The estimate `NTSmGlueKEstimate`** of `GWMemoir.NTGlueSmCpt`. -/
theorem g1xaGlueKEstimate : NTSmGlueKEstimate J δ h0 hmono P := by
  intro m
  obtain ⟨C, r, -, hr, H⟩ := g1xaGlueK_centre_plus J δ h0 hmono P g m
  refine ⟨C, r, hr, fun a ha ha0 har x => ?_⟩
  have h := H a ha ha0 har x 0
  rwa [map_zero, add_zero] at h

/-! ## 4. The compactness property -/

include g in
/-- **Bullet (3) of Proposition 4.23 at the nodal parameter `a₀ = 0`.** -/
theorem g1xaGlueCompactZero : NTSmGlueCompactZero J δ h0 hmono P := by
  intro m a h y z har hat hhb hT hy hz
  have hΘ := ntSmGlueThetaScSmooth_std J δ h0 hmono P
  have h00 : ‖(0 : ℂ)‖ < ntSmA0 P := by rw [norm_zero]; exact ntSmA0_pos P
  obtain ⟨C1, hC1, hev1⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ m h00
  obtain ⟨C2, hC2, hev2⟩ := ntSmGlueThetaLvl_bound J δ h0 hmono P hΘ (m + 1) h00
  obtain ⟨Cm, rm, hCm, hrm, hEm⟩ := g1xaPOp_estimate J δ h0 hmono P g m
  obtain ⟨Cm1, rm1, hCm1, hrm1, hEm1⟩ := g1xaPOp_estimate J δ h0 hmono P g (m + 1)
  have hr : ∀ᶠ b : ℂ in 𝓝 0, ‖b‖ < min rm rm1 :=
    (continuous_norm.tendsto (0 : ℂ)).eventually (gt_mem_nhds (a := min rm rm1)
      (b := ‖(0 : ℂ)‖) (by rw [norm_zero]; exact lt_min hrm hrm1))
  have hall := (hat.eventually hev1).and ((hat.eventually hev2).and (hat.eventually hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  apply exists_subseq_of_shift N
  set b : ℕ → ℂ := fun j => a (j + N)
  obtain ⟨Mz, hMz⟩ := hz
  refine g.toCok.exists_subseq (fun j => ntSmGlueKPlus J δ h0 hmono P (b j))
    (fun j e => ntSmGlueKPlus_glueCst J δ h0 hmono P (b j) m e)
    (B := max Cm Cm1) (fun j x v => ?_) (fun j x v => ?_) (h := fun j => h (j + N))
    (y := fun j => ntSmGlueSInv J δ h0 hmono P m (b j) (y (j + N)))
    (z := fun j => ntSmGlueSInv J δ h0 hmono P (m + 1) (b j) (z (j + N)))
    ?_ (fun j => ?_) ?_ ⟨(2 + C2) * Mz, fun j => ?_⟩
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm (b j) (hj.trans_le (min_le_left _ _)) x v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hj := (hN (j + N) (by omega)).2.2
    refine (hEm1 (b j) (hj.trans_le (min_le_right _ _)) x v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨M, hM⟩ := hhb; exact ⟨M, fun j => hM _⟩
  · change ntSmGluePOp J δ h0 hmono P (b j) m (h (j + N)) = _
    rw [← ntSmGlueSInv_glueFam J δ h0 hmono P, hT (j + N), map_add,
      ntSmGlueSInv_incl J δ h0 hmono P]
  · refine squeeze_zero_norm (a := fun j => (2 + C1) * ‖y (j + N)‖) (fun j => ?_)
      (((tendsto_add_atTop_iff_nat N).2 hy).norm.const_mul (2 + C1) |>.trans (by simp))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (ntSmNorm_glueSInv_le J δ h0 hmono P m (b j) hC1 (hN (j + N) (by omega)).1)
      (norm_nonneg _))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (ntSmNorm_glueSInv_le J δ h0 hmono P (m + 1) (b j) hC2
      (hN (j + N) (by omega)).2.1) (hMz _) (norm_nonneg _) (by linarith)

include g in
/-- **The compactness of the family on the disc `|a| < a₀`.** -/
theorem g1xaGlueCompact : LinFamCompact (ntSmGlueFam J δ h0 hmono P) (ntSmA0 P) :=
  ntSmGlueCompact J δ h0 hmono P (g1xaCrSc_isScFredholm J δ h0 hmono P g)
    (ntSmGlueKScSmooth_std J δ h0 hmono P) (ntSmGlueThetaScSmooth_std J δ h0 hmono P)
    (g1xaGlueCompactZero J δ h0 hmono P g)

/-! ## 5. The members of the family -/

include g in
/-- **Every member of the family is sc-Fredholm of index `dim E - dim V`.** -/
theorem g1xaGlueFam_isScFredholm (a : ℂ) :
    IsScFredholm (ntSmGlueFam J δ h0 hmono P a) ∧
      scIndex (ntSmGlueFam J δ h0 hmono P a) =
        (Module.finrank ℝ E : ℤ) - Module.finrank ℝ V := by
  have hD := g1xaCrSc_isScFredholm J δ h0 hmono P g
  have hI := g1xaCrSc_scIndex J δ h0 hmono P g
  by_cases h : ntSmSmall P a
  · rw [ntSmGlueFam_of J δ h0 hmono P h]
    have h1 := proposition_1_1_11_preprint hD (ntSmGlueK J δ h0 hmono P h.1 h.2)
    have h2 := proposition_1_1_11_index hD (ntSmGlueK J δ h0 hmono P h.1 h.2)
    obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (ntSmHatScale J δ h0 hmono P h.1 h.2)
    exact ⟨h3, by rw [ntSmFilledOp, h4, h2, hI]⟩
  · rw [ntSmGlueFam_of_not J δ h0 hmono P h]
    exact ⟨hD, hI⟩

end Est

end GWMemoir
