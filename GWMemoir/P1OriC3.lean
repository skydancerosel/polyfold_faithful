import GWMemoir.P1OriC2
import GWMemoir.P1BunW13
import GWMemoir.P1Inp14

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: normal forms and transversality at the
nodal zeros for the nodal data `p1bw13Nodal`, on one covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the nodal data `GWMemoir.p1bw13Nodal` (the zeros of the corner charts with no named input).

* The objects at the zeros of the nodal summands are holomorphic on `N_{s,j}`, `T_j`
  (`p1mob6_hz1`, `p1mob7T_hz1`), on `C_{s,j}` over `a = 0` (`p1mob7C_hz1_zero`) and over
  `a₁, a₂ ≠ 0` (`p1bw10_glued11`).  At the zeros of `C_{s,j}` of types `10`, `01` (one gluing
  parameter `0`, the other not) this is the input `P1OricHol`.  With the radii of the normal
  forms (`P1Mob4Rad`) this gives `P1InqNodalNF` (`p1mob4_nodalNF`).
* The linearizations are onto at the nodal zeros outside the smooth normal form: on `N_{s,j}`,
  `T_j` and at the corner zeros over `a = 0` and `a₁, a₂ ≠ 0` as in
  `GWMemoir.p1ori5_nodalOnto`; at the corner zeros of types `10`, `01` with
  `‖(a₁, a₂)‖ < p1oricNear D.CC` by `GWMemoir.p1oric_cornerOnto`; the others are the input
  `P1OricCornerFar`.
* A covering family on the charts of `p1inu_cover2_of` (charts at `D₁₂₃` at many pairs of a
  cross-ratio region and a centre) with all radii: those of `p1mob9`, `P1Ori5Rad`,
  `p1bw12Rad D`, `p1oricNear D.CC`, and `P1InuFar`, `P1InuTCov D K` for a compact `K` off
  `{0, 1}`.

## Main results

* `P1OricHol CF In h322` with `p1oricHol_nil`, `p1oricHol_of_glued`;
* **`p1oric_hz1`**, **`p1oric_hol`**: `P1Mob4Hol` for `p1bw13Nodal` under `P1OricHol`;
  **`p1oric_nodalNF`**: `P1InqNodalNF` for `p1bw13Nodal`;
* **`p1oric_nodalOnto`**: `P1OriNodalOnto (p1bw13Nodal …)` under `P1Ori5Rad NF`,
  `rC s j ≤ p1oricNear D.CC` and `P1OricCornerFar`;
* `p1oricRhoC`, **`p1oric_exists_cover_K`**: the covering family with all radii;
* **`p1oric_exists_K`**: on that family, for every `In`, `h322`, `P1OricCornerFar` gives
  `P1OriNodalOnto (p1bw13Nodal …)` and `P1OricHol` gives `P1InqNodalNF` for `p1bw13Nodal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The holomorphy of the zeros -/

section Hol

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The objects at the smooth zeros of the corner charts of types `10` and `01` are
holomorphic** (`(a₁, a₂) ≠ 0` with `a₁ = 0` or `a₂ = 0`). -/
def P1OricHol : Prop :=
  ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1.1 ≠ 0 →
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) → x.down.1.2 ∈ (ntEuSc D.CC).smooth →
    p1bcCg CF In h322 s j x = 0 →
      ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0

/-- **`P1OricHol` holds when there is no corner chart.** -/
theorem p1oricHol_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) : P1OricHol CF In h322 :=
  fun _ j => j.elim0

variable {CF In h322} in
/-- `P1BWCGlued` gives `P1OricHol`. -/
theorem p1oricHol_of_glued (hgl : P1BWCGlued CF In h322) : P1OricHol CF In h322 :=
  fun s j x h0 _ hs h => (hgl s j x h0).2 hs h

variable {CF} in
/-- **At a zero of `p1bcCg` the object is holomorphic**, for radii `rC s j ≤ p1bw12Rad D` and
under `P1OricHol`: over `a = 0` by `p1mob7C_hz1_zero`, over `a₁, a₂ ≠ 0` by `p1bw10_glued11`. -/
theorem p1oricC_hz1 (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (hh : P1OricHol CF In h322)
    (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O)
    (h : p1bcCg CF In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.C s j)).obj x)).dbar jStd = 0 := by
  have hr := (p1bwC_norm_lt In h322 s j x).trans_le ((hrC s j).trans (p1bw12Rad_le_C D))
  by_cases h0 : x.down.1.1 = 0
  · exact p1mob7C_hz1_zero CF In h322 s j x h0 hr h
  · have hs := p1bwC_eta_smooth_of_zero CF In h322 s j x h
    by_cases h12 : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
    · exact hh s j x h0 h12 hs h
    · push Not at h12
      exact (p1bw10_glued11 CF In h322 hrC s j x h12.1 h12.2).2 hs h

variable {NF : P1GBNFit D} {TF : P1GBTFit D} (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF)
  (hrT : ∀ j, D.rT j ≤ p1bwTRad TF) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

variable {CF} in
/-- **The zeros of the section of a nodal chart are holomorphic** for the nodal data
`p1bw13Nodal`, under `P1OricHol`. -/
theorem p1oric_hz1 (hh : P1OricHol CF In h322) (i : P1GIdx nN nT nC) (hi : i ≠ .sm)
    (x : (p1gbΨ D In h322 i).O) (h : (p1bw13Nodal CF In h322 hrN hrT hrC).g i x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 i).obj x)).dbar jStd = 0 := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1mob6_hz1 In h322 hrN s j x h
  | T j => exact p1mob7T_hz1 In h322 hrT j x h
  | C s j => exact p1oricC_hz1 In h322 hrC hh s j x h

variable {CF} in
/-- **`P1Mob4Hol` for the nodal data `p1bw13Nodal`** under `P1OricHol`: a point of the solution
set on a nodal summand is a zero of the section of its chart (`p1inp_zero_iff`). -/
theorem p1oric_hol (hh : P1OricHol CF In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
      (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ) :
    P1Mob4Hol D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' := by
  rintro ⟨⟨i⟩, x⟩ hz hi
  have hg := (p1inp_zero_iff D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' _).1 hz
  have hd := p1oric_hz1 In h322 hrN hrT hrC hh i hi x hg
  exact fun y => congrFun hd y

variable {CF} in
/-- **The zeros of the nodal summands are in normal form** for the nodal data `p1bw13Nodal`, on
a family with `P1Mob4Rad D` and under `P1OricHol` (`p1mob4_nodalNF`). -/
theorem p1oric_nodalNF (hrad : P1Mob4Rad D) (hh : P1OricHol CF In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
      (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ) :
    P1InqNodalNF D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ' :=
  p1mob4_nodalNF D In h322 _ hT k' δ' hrad (p1oric_hol In h322 hrN hrT hrC hh hT k' δ')

end Hol

/-! ## 2. Transversality at the nodal zeros -/

section Onto

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The linearization of the nodal sections is onto at their zeros outside the smooth normal
form**, for the nodal data `p1bw13Nodal`: on a family with `P1Ori5Rad NF` and
`rC s j ≤ p1oricNear D.CC`, given `P1OricCornerFar`.  A zero over `a ≠ 0` on `N_{s,j}`, `T_j`,
and over `a₁, a₂ ≠ 0` on `C_{s,j}`, is holomorphic and so in the smooth normal form; at a zero
over `a = 0` the filling is onto (`p1ori4N_onto`, `p1ori4T_onto`, `p1ori4C_onto`); at the corner
zeros of types `10`, `01` it is onto by `p1oric_cornerOnto`. -/
theorem p1oric_nodalOnto (hrad : P1Ori5Rad NF)
    (hrC' : ∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3)
    (hfar : P1OricCornerFar CF In h322 (p1oricNear D.CC ntNodeDiscs_centre3)) :
    P1OriNodalOnto (p1bw13Nodal CF In h322 hrN hrT hrC) := by
  obtain ⟨hN, hT, hC⟩ := hrad
  intro i hi x hx h0 hnf
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    have hd := p1mob6_hz1 In h322 hrN s j x h0
    have hxr := p1bz_norm_lt In h322 s j x
    by_cases ha0 : x.down.1.1 = 0
    · exact p1ori4N_onto NF In h322 (p1ori5Near_spec (NF.hmain fun _ => ntcE_smooth NF.C)) s j
        x hx ha0 (hxr.trans_le (hN s j).2) h0
    · exfalso
      obtain ⟨p, hp⟩ := (p1mob3_N_nf D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN).choose_spec.2 s
        (D.hRN s j) x.down ha0 (hxr.trans_le (hN s j).1) (fun y => congrFun hd y)
      exact hnf p hp
  | T j =>
    have hd := p1mob7T_hz1 In h322 hrT j x h0
    have hxr : ‖x.down.1.2‖ < D.rT j := (p1bwT_mem In h322 j x).2.2
    by_cases ha0 : x.down.1.1.2 p1nbJ = 0
    · exact p1ori4T_onto TF In h322 (p1ori5Near_spec (TF.hmain fun _ => ntcE_smooth D.CT)) j
        x hx ha0 (hxr.trans_le (hT j).2) h0
    · exfalso
      obtain ⟨p, hp⟩ := (p1mob3_T_nf (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono
        (p1nb_dense D.CT)).choose_spec.2 (p1tuLam (D.hΛT j) (p1t1In x.down)) (D.hRT j)
        (p1inqTPt D j x) ha0 ((p1to_lt _).trans_le (hT j).1) (fun y => congrFun hd y)
      exact hnf p hp
  | C s j =>
    have hxr := p1bwC_norm_lt In h322 s j x
    by_cases ha0 : x.down.1.1 = 0
    · exact p1ori4C_onto CF In h322 (p1ori5Near_spec (CF.hmain fun _ => ntcE_smooth D.CC)) s j
        x hx ha0 (hxr.trans_le (hC s j).2) h0
    · by_cases h12 : x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0
      · exact p1oric_cornerOnto CF In h322 hrC' hfar s j x hx h0 ha0 h12 hnf
      · exfalso
        push Not at h12
        have hd := (p1bw10_glued11 CF In h322 hrC s j x h12.1 h12.2).2
          (p1bwC_eta_smooth_of_zero CF In h322 s j x h0) h0
        obtain ⟨p, hp⟩ := (p1mob3_C11_nf D.CC).choose_spec.2 (D.hRC s j) isCutoff_stdCutoff
          (p1cuPt x.down) (p1cdTau s) h12.1 h12.2 ((p1co_lt _).trans_le (hC s j).1)
          (fun y => congrFun hd y)
        exact hnf p hp

end Onto

/-! ## 3. A covering family with all radii -/

section Cover

/-- **The bound on the radii of the corner charts**: `p1ori5RhoC`, the radius of the regularity
of the components `p1bw12R7` and the radius of transversality near the centre at every gluing
parameter, of the chosen corner chart. -/
def p1oricRhoC (s : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1ori5RhoC s c) (min (p1bw12R7 (p1gCC p1mob8CC p1mob8CT))
    (p1oricNear (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3))

lemma p1oricRhoC_pos (s : Fin 3) (c : p1Conf3) : 0 < p1oricRhoC s c :=
  lt_min (p1ori5RhoC_pos s c) (lt_min (p1bw12R7_pos _) (p1oricNear_pos _ _))

/-- **A covering family with all radii**, on the charts of `p1inu_cover2_of` (charts at `D₁₂₃`
at many pairs of a cross-ratio region and a centre, `p1inu_exists_cover_K`): for a compact
`K ⊆ ℂ \ {0, 1}`, the radii of `p1bw13Nodal`, `P1Mob4Rad`, `P1g18Rad`, `P1Ori5Rad`,
`rC s j ≤ p1oricNear D.CC`, `P1InuFar` and `P1InuTCov D K`. -/
theorem p1oric_exists_cover_K {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K)
    (h1 : (1 : ℂ) ∉ K) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bw12Rad D) ∧ P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1Ori5Rad NF ∧ (∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3) ∧
        P1InuFar D NF ∧ P1InuTCov D K := by
  obtain ⟨nN, nT, nC, D, h1', h2, h3, h4, hCT, hCC, NF, TF, CF, hNC, hrN, hrT, hrC, hF, hTC⟩ :=
    p1inu_exists_cover_K hK h0 h1 p1ori5RhoN p1ori5RhoN_pos p1ori5RhoT p1ori5RhoT_pos p1oricRhoC
      p1oricRhoC_pos
  have hrC5 : ∀ s j, D.rC s j ≤ p1ori5RhoC s (D.κC s j) :=
    fun s j => (hrC s j).trans (min_le_left _ _)
  have hrN9 : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j) :=
    fun s j => (hrN s j).trans (min_le_left _ _)
  have hrT9 : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j) := fun j => (hrT j).trans (min_le_left _ _)
  have hrC9 : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j) :=
    fun s j => (hrC5 s j).trans (min_le_left _ _)
  have eCC := p1mob9_CC_eq hCT hCC
  refine ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, fun s j => le_min (p1mob9_rC_bw hCT hCC hrC9 s j) ?_,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    p1mob9_rN_g18 NF hCT hNC hrN9, ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩, fun s j => ?_, hF, hTC⟩
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · exact ((hrN s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smN_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _)
  · refine ((hrN s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hNC]
  · exact ((hrT j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smT_congr hCT.symm)
  · refine ((hrT j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hCT]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC5 s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [eCC]

/-- **Normal forms and transversality at the nodal zeros for `p1bw13Nodal`, on one covering
family**: for a compact `K ⊆ ℂ \ {0, 1}` a family `D` (`p1oric_exists_cover_K`, on the charts
of `p1inu_cover2_of`) with `P1Mob4Rad D`, `P1InuFar D NF`, `P1InuTCov D K` and the radii of
`p1bw13Nodal`, such that for every `In`, `h322`: `P1OricCornerFar` at `p1oricNear D.CC` gives
`P1OriNodalOnto (p1bw13Nodal …)`, and `P1OricHol` gives `P1InqNodalNF` for `p1bw13Nodal`. -/
theorem p1oric_exists_K {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K) (h1 : (1 : ℂ) ∉ K) :
    ∃ (nN nT nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
        (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
        (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D), P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1InuFar D NF ∧ P1InuTCov D K ∧
        ∀ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)),
          (P1OricCornerFar CF In h322 (p1oricNear D.CC ntNodeDiscs_centre3) →
            P1OriNodalOnto (p1bw13Nodal CF In h322 hrN hrT hrC)) ∧
          (P1OricHol CF In h322 →
            ∀ (hT : P1GBTrans D In h322 (p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC))
              (p1gbAllG (p1bw13Nodal CF In h322 hrN hrT hrC))) (k' : ℕ) (δ' : ℝ),
              P1InqNodalNF D In h322 (p1bw13Nodal CF In h322 hrN hrT hrC) hT k' δ') := by
  obtain ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad, h18, h5, hrC', hF,
    hTC⟩ := p1oric_exists_cover_K hK h0 h1
  exact ⟨nN, nT, nC, D, h1', h2, h3, h4, NF, TF, CF, hrN, hrT, hrC, hrad, h18, hF, hTC,
    fun In h322 => ⟨fun hfar => p1oric_nodalOnto In h322 hrN hrT hrC h5 hrC' hfar,
      fun hh hT k' δ' => p1oric_nodalNF In h322 hrN hrT hrC hrad hh hT k' δ'⟩⟩

end Cover

end GWMemoir
