import GWMemoir.P1Ori4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: transversality at the nodal zeros of a
covering family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the nodal data `p1bwNodal` of a covering family (`GWMemoir.P1BunW3`), read through the 2021 book,
Definition 3.1.4 and Proposition 3.1.5.

The hypothesis `P1OriNodalOnto` of `GWMemoir.P1Ori1` asks for a surjective filling of the section
of a nodal chart at its smooth zeros which are not Möbius maps with three distinct marked points.

* Over a gluing parameter `a ≠ 0` (on `C_{s,j}`: `a₁ ≠ 0` and `a₂ ≠ 0`) a holomorphic object of
  small section is in the smooth normal form (`GWMemoir.p1mob3_N_nf`, `GWMemoir.p1mob3_T_nf`,
  `GWMemoir.p1mob3_C11_nf`), and the objects of the zeros are holomorphic
  (`GWMemoir.p1mob7_hz1`); so these zeros are excluded once the radii of the charts lie below
  the radii `p1ori5SmN`, `p1ori5SmT`, `p1ori5SmC` of these normal forms.
* Over `a = 0` (on `C_{s,j}`: `a₁ = a₂ = 0`) the filled section of the tree chart is transversal
  at its zeros near the centre (`P1Ori4Near`, from step 7), so once the radii lie below
  `p1ori5Near` of the tree chart the zeros carry a surjective filling (`GWMemoir.p1ori4N_onto`,
  `GWMemoir.p1ori4T_onto`, `GWMemoir.p1ori4C_onto`).
* On the corner charts the zeros over `(a₁, a₂) ≠ 0` with `a₁ = 0` or `a₂ = 0` (a nodal curve
  with one node, the other node glued) are not reached by these two arguments: the linearization
  there is at a gluing parameter `≠ 0` of the tree chart, outside the neighbourhood of the centre
  given by step 7.  They enter as the hypothesis `P1Ori5CornerOnto`.

## Main results

* `p1ori5Near C hcap`, `p1ori5SmN`, `p1ori5SmT`, `p1ori5SmC`: the radii; `P1Ori5Rad NF`: the
  radii of the nodal charts of `D` lie below them;
* `P1Ori5CornerOnto CF In h322`, with `p1ori5CornerOnto_nil` (no corner chart);
* **`p1ori5_nodalOnto`**: `P1OriNodalOnto (p1bwNodal …)` from `P1Ori5Rad NF` and
  `P1Ori5CornerOnto`;
* **`p1ori5_exists_cover`**: for every `nT` a family with the conclusions of
  `GWMemoir.p1mob9_exists_cover` and `P1Ori5Rad NF` (`GWMemoir.p1mob8_exists_cover` with the
  smaller bounds `p1ori5RhoN`, `p1ori5RhoT`, `p1ori5RhoC`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radii -/

section Radii

open Classical in
/-- **The radius of transversality near the centre** of the filled section of a tree chart with
`eⱼ = ntcE C`: a `ρ` with `P1Ori4Near` when one exists, `1` otherwise. -/
def p1ori5Near {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (hcap : NTNodeDiscs c) : ℝ :=
  if h : ∃ ρ > 0, P1Ori4Near C hcap (fun _ => ntcE C) ρ then h.choose else 1

lemma p1ori5Near_pos {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (hcap : NTNodeDiscs c) : 0 < p1ori5Near C hcap := by
  unfold p1ori5Near
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

lemma p1ori5Near_spec {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c}
    {hcap : NTNodeDiscs c} {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap fun _ => ntcE C) n dk dK) :
    P1Ori4Near C hcap (fun _ => ntcE C) (p1ori5Near C hcap) := by
  have h := p1ori4_near_of_main hmain
  unfold p1ori5Near
  rw [dif_pos h]
  exact h.choose_spec.2

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

/-- **The radius of the smooth normal form over `a ≠ 0`** on the ghost-bubble charts
(`p1mob3_N_nf`). -/
def p1ori5SmN : ℝ := (p1mob3_N_nf hA δ h0 hmono hD).choose

lemma p1ori5SmN_pos : 0 < p1ori5SmN hA δ h0 hmono hD := (p1mob3_N_nf hA δ h0 hmono hD).choose_spec.1

/-- **The radius of the smooth normal form over `a ≠ 0`** on the charts at `D₁₂₃`
(`p1mob3_T_nf`). -/
def p1ori5SmT : ℝ := (p1mob3_T_nf hA δ h0 hmono hD).choose

lemma p1ori5SmT_pos : 0 < p1ori5SmT hA δ h0 hmono hD := (p1mob3_T_nf hA δ h0 hmono hD).choose_spec.1

/-- **The radius of the smooth normal form over `a₁, a₂ ≠ 0`** on the corner charts
(`p1mob3_C11_nf`). -/
def p1ori5SmC (C : NTChart chain3 ntCentre3) : ℝ := (p1mob3_C11_nf C).choose

lemma p1ori5SmC_pos (C : NTChart chain3 ntCentre3) : 0 < p1ori5SmC C :=
  (p1mob3_C11_nf C).choose_spec.1

end Radii

/-! ## 2. The radii of a family -/

/-- **The radii of the nodal charts of `D` lie below the radii of the smooth normal forms over
`a ≠ 0` and of transversality near the centre** of the tree charts. -/
def P1Ori5Rad {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) : Prop :=
  (∀ s j, D.rN s j ≤ p1ori5SmN D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN ∧
    D.rN s j ≤ p1ori5Near NF.C ntNodeDiscs_centre2) ∧
  (∀ j, D.rT j ≤ p1ori5SmT (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) ∧
    D.rT j ≤ p1ori5Near D.CT ntNodeDiscs_centre2) ∧
  ∀ s j, D.rC s j ≤ p1ori5SmC D.CC ∧ D.rC s j ≤ p1ori5Near D.CC ntNodeDiscs_centre3

/-- **`P1Ori5Rad` holds when there is no nodal chart.** -/
theorem p1ori5Rad_nil {D : P1GData2 0 0 0} (NF : P1GBNFit D) : P1Ori5Rad NF :=
  ⟨fun _ j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩

/-! ## 3. The corner zeros with one node -/

section Corner

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A surjective filling at the zeros of a corner chart over `(a₁, a₂) ≠ 0` with `a₁ = 0` or
`a₂ = 0`** which are not Möbius maps with three distinct marked points. -/
def P1Ori5CornerOnto : Prop :=
  ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O), x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet →
    p1bcCg CF In h322 s j x = 0 → x.down.1.1 ≠ 0 →
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) →
    (∀ p, ¬ P1ClsSmNF ((p1g2Psi D (.C s j)).obj x).1 p) →
      T4zmFillerOnto (p1bcCB CF In h322 s j).B
        (fun z => (p1bcCB CF In h322 s j).lift z (p1bcCg CF In h322 s j z)) x

/-- **`P1Ori5CornerOnto` holds when there is no corner chart.** -/
theorem p1ori5CornerOnto_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    P1Ori5CornerOnto CF In h322 :=
  fun _ j => j.elim0

end Corner

/-! ## 4. `P1OriNodalOnto` for the nodal data `p1bwNodal` -/

section Main

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bwCRad D) (hgl : P1BWCGlued CF In h322)

/-- **The linearization of the nodal sections is onto at their zeros outside the smooth normal
form**, for the nodal data `p1bwNodal`: on a family with `P1Ori5Rad NF`, given the corner zeros
with one node (`P1Ori5CornerOnto`).  A zero over `a ≠ 0` (on `C_{s,j}`: `a₁, a₂ ≠ 0`) is
holomorphic (`p1mob7_hz1`) and so in the smooth normal form (`p1mob3_N_nf`, `p1mob3_T_nf`,
`p1mob3_C11_nf`); at a zero over `a = 0` the filling is onto (`p1ori4N_onto`, `p1ori4T_onto`,
`p1ori4C_onto`). -/
theorem p1ori5_nodalOnto (hrad : P1Ori5Rad NF) (hco : P1Ori5CornerOnto CF In h322) :
    P1OriNodalOnto (p1bwNodal In h322 hrN hrT hrC hgl) := by
  obtain ⟨hN, hT, hC⟩ := hrad
  intro i hi x hx h0 hnf
  have hd := p1mob7_hz1 In h322 hrN hrT hrC hgl i hi x h0
  cases i with
  | sm => exact absurd rfl hi
  | N s j =>
    have hxr := p1bz_norm_lt In h322 s j x
    by_cases ha0 : x.down.1.1 = 0
    · exact p1ori4N_onto NF In h322 (p1ori5Near_spec (NF.hmain fun _ => ntcE_smooth NF.C)) s j
        x hx ha0 (hxr.trans_le (hN s j).2) h0
    · exfalso
      obtain ⟨p, hp⟩ := (p1mob3_N_nf D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN).choose_spec.2 s
        (D.hRN s j) x.down ha0 (hxr.trans_le (hN s j).1) (fun y => congrFun hd y)
      exact hnf p hp
  | T j =>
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
      · exact hco s j x hx h0 ha0 h12 hnf
      · exfalso
        push Not at h12
        obtain ⟨p, hp⟩ := (p1mob3_C11_nf D.CC).choose_spec.2 (D.hRC s j) isCutoff_stdCutoff
          (p1cuPt x.down) (p1cdTau s) h12.1 h12.2 ((p1co_lt _).trans_le (hC s j).1)
          (fun y => congrFun hd y)
        exact hnf p hp

end Main

/-! ## 5. A covering family with these radii -/

section Cover

/-- **The bound on the radii of the ghost-bubble charts**: `p1mob9RhoN`, the radius of the
smooth normal form and the radius of transversality near the centre of the chosen tree chart. -/
def p1ori5RhoN (s : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1mob9RhoN s c) (min (p1ori5SmN p1mob9_hA p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    p1mob9_hDN) (p1ori5Near p1mob8CN ntNodeDiscs_centre2))

lemma p1ori5RhoN_pos (s : Fin 3) (c : p1Conf3) : 0 < p1ori5RhoN s c :=
  lt_min (p1mob9RhoN_pos s c) (lt_min (p1ori5SmN_pos _ _ _ _ _) (p1ori5Near_pos _ _))

/-- **The bound on the radii of the charts at `D₁₂₃`.** -/
def p1ori5RhoT (c : p1Conf3) : ℝ :=
  min (p1mob9RhoT c) (min (p1ori5SmT (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT)) (p1ori5Near p1mob8CT ntNodeDiscs_centre2))

lemma p1ori5RhoT_pos (c : p1Conf3) : 0 < p1ori5RhoT c :=
  lt_min (p1mob9RhoT_pos c) (lt_min (p1ori5SmT_pos _ _ _ _ _) (p1ori5Near_pos _ _))

/-- **The bound on the radii of the corner charts.** -/
def p1ori5RhoC (s : Fin 3) (c : p1Conf3) : ℝ :=
  min (p1mob9RhoC s c) (min (p1ori5SmC (p1gCC p1mob8CC p1mob8CT))
    (p1ori5Near (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3))

lemma p1ori5RhoC_pos (s : Fin 3) (c : p1Conf3) : 0 < p1ori5RhoC s c :=
  lt_min (p1mob9RhoC_pos s c) (lt_min (p1ori5SmC_pos _) (p1ori5Near_pos _ _))

lemma p1ori5_smN_congr {A A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {CT CT' : NTChart sphTree2 ntCentre2} (eA : A = A') (eC : CT = CT') (hA : IsStdNeck A)
    (hA' : IsStdNeck A') (hD : P1NDense hA CT.δ CT.h0 CT.hmono)
    (hD' : P1NDense hA' CT'.δ CT'.h0 CT'.hmono) :
    p1ori5SmN hA CT.δ CT.h0 CT.hmono hD = p1ori5SmN hA' CT'.δ CT'.h0 CT'.hmono hD' := by
  subst eA eC; rfl

lemma p1ori5_smT_congr {CT CT' : NTChart sphTree2 ntCentre2} (eC : CT = CT') :
    p1ori5SmT (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) =
      p1ori5SmT (p1nb_isStdNeck CT') CT'.δ CT'.h0 CT'.hmono (p1nb_dense CT') := by
  subst eC; rfl

/-- **A covering family with the radii of `P1Ori5Rad`**: for every `nT` a family with the
conclusions of `GWMemoir.p1mob9_exists_cover` and `P1Ori5Rad NF` (`p1mob8_exists_cover` with the
bounds `p1ori5RhoN`, `p1ori5RhoT`, `p1ori5RhoC`). -/
theorem p1ori5_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) ∧
      ∃ (NF : P1GBNFit D) (TF : P1GBTFit D) (_ : P1GBCFit D),
        (∀ s j, D.rN s j ≤ p1bzRadF NF) ∧ (∀ j, D.rT j ≤ p1bwTRad TF) ∧
        (∀ s j, D.rC s j ≤ p1bwCRad D) ∧ P1Mob4Rad D ∧
        (∀ s j, P1g18Rad D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN (D.rN s j)) ∧
        P1Ori5Rad NF := by
  obtain ⟨nN, nC, D, h1, h2, h3, h4, hCT, hCC, NF, TF, CF, hNC, hrN, hrT, hrC⟩ :=
    p1mob8_exists_cover nT p1ori5RhoN p1ori5RhoN_pos p1ori5RhoT p1ori5RhoT_pos p1ori5RhoC
      p1ori5RhoC_pos
  have hrN9 : ∀ s j, D.rN s j ≤ p1mob9RhoN s (D.cN s j) :=
    fun s j => (hrN s j).trans (min_le_left _ _)
  have hrT9 : ∀ j, D.rT j ≤ p1mob9RhoT (D.cT j) := fun j => (hrT j).trans (min_le_left _ _)
  have hrC9 : ∀ s j, D.rC s j ≤ p1mob9RhoC s (D.κC s j) :=
    fun s j => (hrC s j).trans (min_le_left _ _)
  refine ⟨nN, nC, D, h1, h2, h3, h4, NF, TF, CF, p1mob9_rN_bz NF hNC hrN9,
    p1mob9_rT_bw TF hCT hrT9, p1mob9_rC_bw hCT hCC hrC9,
    ⟨p1mob9_rN_nf NF hCT hNC hrN9, p1mob9_rT_nf hCT hrT9, p1mob9_rC_nf hCT hCC hrC9⟩,
    p1mob9_rN_g18 NF hCT hNC hrN9, ⟨fun s j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun s j => ⟨?_, ?_⟩⟩⟩
  · exact ((hrN s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smN_congr (p1mob9_A_eq NF hNC).symm hCT.symm _ _ _ _)
  · refine ((hrN s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hNC]
  · exact ((hrT j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
      (p1ori5_smT_congr hCT.symm)
  · refine ((hrT j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [hCT]
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_eq ?_
    rw [p1mob9_CC_eq hCT hCC]
  · refine ((hrC s j).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_eq ?_
    rw [p1mob9_CC_eq hCT hCC]

end Cover

end GWMemoir
