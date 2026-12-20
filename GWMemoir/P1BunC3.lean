import GWMemoir.P1BunC2

/-!
# The strong bundle and the Cauchy–Riemann section on the corner charts `C_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the strong bundle
and the filled Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, Theorem 4.6,
pp. 101–121) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the corner charts `C_{s,j}` of
the family `P1GData2` (`GWMemoir.P1Glob2Data`).

The corner chart lives on `O_C = p1cuO C β r ⊂ (ℂ × ℂ) ⊕ E_c`, `C = D.CC` a tree chart on the
chain `chain3` of three spheres: the points `((a₁, a₂), η)` with `(![a₁, a₂], η)` in the splicing
core of `C`, `‖(a₁, a₂)‖ < ρ_C = min(1/2, ntA0 C)` and `‖η‖ < r` (`GWMemoir.P1CornerUnifO`).  With
`L = ℓ ⊕ 1`, `ℓ = p1ccrPar : (a₁, a₂) ↦ ![a₁, a₂]` (norm preserving), `O_C` is `L⁻¹` of the set
`O` of the tree chart cut to `‖a‖ < ρ_C` (`p1bcC_mem_iff`, using `p1b3A C = ntSpA1 C`,
`GWMemoir.p1gb9_p1b3A_eq`).  The restriction of `GWMemoir.P1BunG6` and the change of parameters
of `GWMemoir.P1BunG7` transport the Cauchy–Riemann section `f′ = ntFillG C hcap e` of the tree
chart (`GWMemoir.P1BunN4`, `p1b4_chain3_fredholm` on the chart of `nt_mainG_chain3`):

* `p1bcCDB`: the base retraction onto `O_C`; `p1bcCG = f′ ∘ L`;
* **`p1bcC_hgK`**, **`p1bcC_prop_4_7`**, **`p1bcC_point`**, **`p1bcC_idx`**: the fibre condition,
  Proposition 4.7, `P1BgPoint` and the index `n` of the linearizations at every smooth point of
  `O_C`, from step 7 for `f′` with the index `n`.

On a family: `P1GBCFit D` (`D.CC.s = 2` and the radii `rC s j ≤ ntIdxRad`; step 7 for `f′` on
`D.CC` with the index `6` follows, `P1GBCFit.hmain`, from `GWMemoir.nt_mainG`), and

* `p1bcCB`, `p1bcCg`: the bundle data and the section on `C_{s,j}`;
* **`p1bcC_h47`**, **`p1bcC_hch`**, **`p1bcC_hfi`**: the fields `h47C`, `hchC`, `hfiC` of
  `P1GBNodalTC`; **`p1bcC_fredholm`**: the section is sc-Fredholm with tame germs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The corner chart of a tree chart on `chain3` -/

/-- `ℓ = p1ccrPar : ℂ × ℂ ≃ ℂ^{chain3.k}`, `(a₁, a₂) ↦ ![a₁, a₂]`. -/
abbrev p1bcℓ : (ℂ × ℂ) ≃L[ℝ] (Fin chain3.k → ℂ) := p1ccrPar.toContinuousLinearEquiv

lemma p1bcℓ_norm (a : ℂ × ℂ) : ‖p1bcℓ a‖ = ‖a‖ := p1ccrPar.norm_map a

section CBase

variable (C : NTChart chain3 ntCentre3)

/-- `L = ℓ ⊕ 1` on the corner chart. -/
abbrev p1bcCL : ScIso (parDom (ℂ × ℂ) (ntEuSc C)) (parDom (Fin chain3.k → ℂ) (ntEuSc C)) :=
  p1gtPar p1bcℓ (ScIso.refl (ntEuSc C))

/-- **`O_C = L⁻¹(O ∩ {‖a‖ < ρ_C})`**, `O` the set of the tree chart. -/
theorem p1bcC_mem_iff (r : ℝ) (y : (parDom (ℂ × ℂ) (ntEuSc C)) 0) :
    y ∈ p1cuO C isCutoff_stdCutoff r ↔
      p1bcCL C 0 y ∈ p1b3O C r ∩ p1gb6Ball (p1cuRho C) := by
  rw [p1cuO_mem_iff]
  have hn : ‖(p1bcCL C 0 y).1‖ = ‖y.1‖ := p1bcℓ_norm y.1
  constructor
  · rintro ⟨h1, hp, hr, hρ⟩
    refine ⟨⟨⟨?_, hp⟩, hr⟩, ?_⟩
    · change ‖(p1bcCL C 0 y).1‖ < p1b3A C
      rw [hn, p1gb9_p1b3A_eq]; exact h1
    · change ‖(p1bcCL C 0 y).1‖ < p1cuRho C
      rw [hn]; exact hρ
  · rintro ⟨⟨⟨h1, hp⟩, hr⟩, hρ⟩
    have h1' : ‖(p1bcCL C 0 y).1‖ < p1b3A C := h1
    have hρ' : ‖(p1bcCL C 0 y).1‖ < p1cuRho C := hρ
    rw [hn, p1gb9_p1b3A_eq] at h1'
    rw [hn] at hρ'
    exact ⟨h1', hp, hr, hρ'⟩

variable (hcap : NTNodeDiscs ntCentre3) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

/-- The tree chart's base retraction cut to `‖a‖ < ρ_C`. -/
abbrev p1bcCRes : P1BgBase (p1b3O C r ∩ p1gb6Ball (p1cuRho C)) (p1b3Fam C) :=
  p1gb6Res (p1b3DB C hcap hrR) (p1cuRho C)

/-- **The base retraction onto `O_C`**: the cut retraction of the tree chart conjugated by `L`,
for the family `(a₁, a₂) ↦ ρ_{![a₁, a₂]}`. -/
abbrev p1bcCDB : P1BgBase (p1cuO C isCutoff_stdCutoff r) (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)) :=
  p1gb7Base p1bcℓ (ScIso.refl (ntEuSc C)) p1bcℓ_norm (p1bcC_mem_iff C r) (p1bcCRes C hcap hrR)

lemma p1bcC_res_U_sub : (p1bcCRes C hcap hrR).r.U ⊆
    ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap} :=
  (p1gb6_res_U_sub _ _).trans (p1b3_U_sub C hcap hrR)

end CBase

section CSec

variable (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3) {r : ℝ}
  (hrR : r ≤ ntIdxRad C hcap)
  {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

/-- **The Cauchy–Riemann section on `O_C`**: `((a₁, a₂), η) ↦ f′(![a₁, a₂], η)`. -/
def p1bcCG (e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) :
    (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)).X 0 :=
  ntFillG C hcap e ∘ p1bcCL C 0

variable (hb : NTCapBall C (ntPtdRad C hcap)) (hDe : NTDeNear C e 1)

include hrR hb hDe in
/-- **The section lies in the fibres over `O_C`.** -/
theorem p1bcC_hgK : ∀ x ∈ p1cuO C isCutoff_stdCutoff r,
    (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)).P x.1 0 (p1bcCG C hcap e x) = p1bcCG C hcap e x :=
  p1gb7_hgK p1bcℓ (ι := ScIso.refl (ntEuSc C)) (hℓ := p1bcℓ_norm) (hO := p1bcC_mem_iff C r)
    fun x hx => p1b3_hgK C (p1b4_inFib C hcap hb hDe hrR) x hx.1

/-- **Proposition 4.7 for the section** on the domain of `p1bcCDB`. -/
theorem p1bcC_prop_4_7 {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    Prop_4_7 (p1bcCDB C hcap hrR).r.U (p1bcCG C hcap e) :=
  p1gb7_prop_4_7 p1bcℓ (p1bcCRes C hcap hrR) (p1gb6_prop_4_7_res (p1b3_h47 C hrR hmain))

include hb hDe in
/-- **`P1BgPoint` for the section** at every smooth point of `O_C`. -/
theorem p1bcC_point (he : ∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth)
    {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1cuO C isCutoff_stdCutoff r, y ∈ (parDom (ℂ × ℂ) (ntEuSc C)).smooth →
      P1BgPoint (p1bcCDB C hcap hrR) (p1bcCG C hcap e) y := by
  have hg := (p1b3_h47 C hrR hmain).1
  have hin := p1b4_inputs C hcap hrR hb hDe (p1b4_tree_inputs C hcap hrR hb he hmain)
  intro y hy hys
  have hyO := (p1bcC_mem_iff C r y).1 hy
  have hes := (p1gt_mem_smooth (p1bcCL C)).1 hys
  have heU : p1bcCL C 0 y ∈ (p1bcCRes C hcap hrR).r.U := by
    have : p1bcCL C 0 y ∈ (p1bcCRes C hcap hrR).r.retract := by
      rw [(p1bcCRes C hcap hrR).retract_eq]; exact hyO
    exact (p1bcCRes C hcap hrR).r.retract_subset this
  exact p1gb7_point p1bcℓ (p1bcCRes C hcap hrR)
    (hg.of_subset (p1bcCRes C hcap hrR).r.isScDomain (p1gb6_res_U_sub _ _)) hys hy
    (p1gb6_point_res hg hes heU (p1b3_tree_point C hrR hmain hin _ hyO.1 hes))

/-- **The linearization of the translate of the section is Fredholm of index `n`** at every
smooth point of `O_C`. -/
theorem p1bcC_idx {n : ℤ} {dk dK : ℕ} (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) :
    ∀ y ∈ p1cuO C isCutoff_stdCutoff r, y ∈ (parDom (ℂ × ℂ) (ntEuSc C)).smooth →
      (scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
          (fun v => p1bcCG C hcap e (v + y)) 0).IsFredholm ∧
        fredholmIndex (scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
          (fun v => p1bcCG C hcap e (v + y)) 0) = n := by
  intro y hyO he
  set L := p1bcCL C with hLdef
  set DB := p1bcCRes C hcap hrR with hDBdef
  set f := ntFillG C hcap e with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, hidx⟩, -⟩ := hmain
  have hU : IsOpen DB.r.U := DB.isOpen
  have hU' : IsOpen (L 0 ⁻¹' DB.r.U) := p1gt_isOpen L hU
  have hsubPP := p1bcC_res_U_sub C hcap hrR
  have hfU : IsScSmooth DB.r.U f := hgs.of_subset DB.r.isScDomain hsubPP
  have hg' : IsScSmooth (L 0 ⁻¹' DB.r.U) (f ∘ L 0) := p1gt_isScSmooth L hU hfU
  have hgt : IsScSmooth ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) fun v => (f ∘ L 0) (v + y) :=
    p1b4_isScSmooth_transl hU' he hg'
  have heU : y ∈ L 0 ⁻¹' DB.r.U := by
    have : y ∈ (p1bcCDB C hcap hrR).r.retract := by
      rw [(p1bcCDB C hcap hrR).retract_eq]; exact hyO
    exact (p1bcCDB C hcap hrR).r.retract_subset this
  have hx0 : (0 : (parDom (ℂ × ℂ) (ntEuSc C)) 1) ∈
      (parDom (ℂ × ℂ) (ntEuSc C)).lvlSet ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + y ∈ L 0 ⁻¹' DB.r.U
    rw [zero_add]; exact heU
  have e1 := p1b4_scDeriv_transl hU' hU' subset_rfl he hg'.isSc1 hgt.isSc1 hx0
  have hy' := p1b4_mem_transl subset_rfl he hx0
  have e2 := p1gt_scDeriv L hU hfU.isSc1 hy'
  have hyU := (p1gt_mem_lvlSet L).1 hy'
  have e3 := scDeriv_eqOn_of_subset DB.r.isScDomain hsubPP hgs.isSc1 hyU
  have hyPP : L 1 (0 + ncMap_lift he 1) ∈
      (parDom (Fin chain3.k → ℂ) (ntEuSc C)).lvlSet
        (ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1 :=
    (ScBanach.mem_lvlSet ..).2 (hsubPP ((ScBanach.mem_lvlSet ..).1 hyU))
  have hys : L 1 (0 + ncMap_lift he 1) ∈ (parDom (Fin chain3.k → ℂ) (ntEuSc C)).smoothLvl 1 :=
    (p1gt_mem_smoothLvl L).1 (ncMap_smoothLvl_add he (parDom (ℂ × ℂ) _).zero_mem_smoothLvl_one)
  obtain ⟨hT, hTi⟩ := hidx _ hyPP hys
  obtain ⟨hT', hTi'⟩ := p1gt_isScFredholm_comp L hT
  have key : scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
      (fun v => p1bcCG C hcap e (v + y)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) (fun v => (f ∘ L 0) (v + y)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  rw [key]
  refine ⟨(isScFredholm_iff.1 hT').1, ?_⟩
  change scIndex ((derivOpAt hgs hyPP hys).comp L.toScOperator) = n
  rw [hTi', hTi]

end CSec

/-! ## 2. The corner charts of a family -/

/-- **The data of a family at the corners fitting the construction**: the corner chart `D.CC` has
`s = 2` marked points and the radii `rC s j` are at most `ntIdxRad`. -/
structure P1GBCFit {nN nT nC : ℕ} (D : P1GData2 nN nT nC) : Prop where
  hs : D.CC.s = 2
  hrC : ∀ s j, D.rC s j ≤ ntIdxRad D.CC ntNodeDiscs_centre3

/-- **Step 7 for `f′` on `D.CC` with the index `6`** at every smooth point `e`
(`GWMemoir.nt_mainG`). -/
theorem P1GBCFit.hmain {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBCFit D)
    {e : Fin chain3.k → (sectionSc D.CC.A D.CC.δ D.CC.h0 D.CC.hmono (ntPart_secDense D.CC)) 0}
    (he : ∀ j, e j ∈ (sectionSc D.CC.A D.CC.δ D.CC.h0 D.CC.hmono (ntPart_secDense D.CC)).smooth) :
    NTFinMainOf D.CC ntNodeDiscs_centre3 (ntFillG D.CC ntNodeDiscs_centre3 e) 6 6 2 := by
  have hend : chain3.endPt (0, true) ∈ chain3.X.nodalPts :=
    (nt_endPt_nodal_iff chain3 (0, true)).2 ⟨⟨0, by decide⟩, Or.inl rfl⟩
  have h := nt_mainG (C := D.CC) (hcap := ntNodeDiscs_centre3) D.hL (by rw [F.hs]; norm_num)
    hend he
  refine h.congr ?_ ?_ ?_ <;> rw [F.hs] <;> rfl

section Cj

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nC)

set_option hygiene false in
local notation "OC" => p1cuO D.CC isCutoff_stdCutoff (D.rC s j)
set_option hygiene false in
local notation "HO" => p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j)
set_option hygiene false in
local notation "O0" => p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos
set_option hygiene false in
local notation "ΨC" => (p1gbΨ D In h322 (.C s j)).toUniformizer
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)

/-- The base retraction of `C_{s,j}`. -/
abbrev p1bcCDBj : P1BgBase OC (ΦC) := p1bcCDB D.CC ntNodeDiscs_centre3 (F.hrC s j)

/-- The section of `C_{s,j}` with `eⱼ = ntcE`. -/
abbrev p1bcCGj : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → (ΦC).X 0 :=
  p1bcCG D.CC ntNodeDiscs_centre3 fun _ => ntcE D.CC

lemma p1bcC_capBall : NTCapBall D.CC (ntPtdRad D.CC ntNodeDiscs_centre3) :=
  ntCapBall_p1NLoc D.CC D.hL _

include F in
lemma p1bcC_hgKj : ∀ x ∈ OC, (ΦC).P x.1 0 (p1bcCGj x) = p1bcCGj x :=
  p1bcC_hgK D.CC ntNodeDiscs_centre3 (F.hrC s j) p1bcC_capBall
    (ntDeNear_ntcE D.CC (ntCentreUp_three D.CC) 1)

lemma p1bcC_prop_4_7j : Prop_4_7 (p1bcCDBj F s j).r.U p1bcCGj :=
  p1bcC_prop_4_7 D.CC ntNodeDiscs_centre3 (F.hrC s j) (F.hmain fun _ => ntcE_smooth D.CC)

lemma p1bcC_pointj : ∀ y ∈ OC, y ∈ (parDom (ℂ × ℂ) (ntEuSc D.CC)).smooth →
    P1BgPoint (p1bcCDBj F s j) p1bcCGj y :=
  p1bcC_point D.CC ntNodeDiscs_centre3 (F.hrC s j) p1bcC_capBall
    (ntDeNear_ntcE D.CC (ntCentreUp_three D.CC) 1) (fun _ => ntcE_smooth D.CC)
    (F.hmain fun _ => ntcE_smooth D.CC)

/-- The fibre `p⁻¹(x) ≃L P_{x₁}(X₀)` of the bundle of `C_{s,j}`. -/
def p1bcCFibCLE (x : ULift.{1} OC) :
    (p1bgP (O := OC) (ΦC) ⁻¹' {x}) ≃L[ℝ] p1bgFib (ΦC) x where
  toLinearEquiv := (p1bgFibEquiv (ΦC) x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The fibres `L(x) = ρ_{![a₁, a₂]}(F_c)`** on `C_{s,j}`, with the trivial action. -/
def p1bcCRep : GwIsoBunRep (ΨC) (ULift.{1} ((ΦC).X 0)) where
  L q := p1fLU (ΦC) q.down.1.1
  isClosed_L _ := (p1f_isClosed_L (ΦC) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action of the group of `C_{s,j}` on the total space. -/
@[instance_reducible] def p1bcCAct : MulAction (ΨC).G (P1bgY (O := OC) (ΦC)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The bundle data on `C_{s,j}`**: the strong bundle `p1bgBundle` over `p1cuPoly` with fibre
`ρ_{![a₁, a₂]}(F_c)` over `((a₁, a₂), η)`. -/
def p1bcCB : GwIsoBunData (ΨC) (ULift.{1} ((ΦC).X 0)) where
  rep := p1bcCRep In h322 s j
  K := P1bgY (O := OC) (ΦC)
  p := p1bgP (O := OC) (ΦC)
  addK q := p1bgFibAddCommGroup (O := OC) (ΦC) q
  modK q := p1bgFibModule (O := OC) (ΦC) q
  B := p1bgBundle (HO) (O0) (p1bcCDBj F s j)
  actK := p1bcCAct In h322 s j
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ :=
    StrongBundle.IsStrongBundleMap.id (p1bgBundle (HO) (O0) (p1bcCDBj F s j))
  fiber q := (p1bcCFibCLE s j (show ULift.{1} OC from q)).trans (p1fUpCLE (ΦC) _)
  fiber_smul _ _ := rfl

/-- **The Cauchy–Riemann section on `C_{s,j}`** as values in the fibres. -/
def p1bcCg (x : (ΨC).O) : (p1bcCB F In h322 s j).rep.L x :=
  ⟨ULift.up (p1bcCGj x.down.1), (p1f_mem_LU (ΦC)).2 (p1bcC_hgKj F s j _ x.down.2)⟩

/-- **The section through the fibres is `p1bgSec`.** -/
theorem p1bcC_sec_eq :
    (fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z)) =
      p1bgSec (p1bcC_hgKj F s j) := by
  funext z
  refine (p1bcCB F In h322 s j).ext ((p1bcCB F In h322 s j).p_lift z _) ?_
  rw [(p1bcCB F In h322 s j).ι_lift]
  rfl

/-- **The field `h47C` of `P1GBNodalTC`**: Proposition 4.7 for the section on `C_{s,j}`. -/
theorem p1bcC_h47 :
    Prop_4_7_section (p1bcCB F In h322 s j).B
      fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z) := by
  rw [p1bcC_sec_eq]
  exact p1bg_prop_4_7_section (HO) (O0) (p1bcCDBj F s j) (p1bcC_hgKj F s j)
    (p1bcC_prop_4_7j F s j)

/-- **The field `hchC` of `P1GBNodalTC`**: `ChartProps` at every smooth point of `C_{s,j}`. -/
theorem p1bcC_hch :
    ∀ x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet,
      ChartProps (B := (p1bcCB F In h322 s j).B)
        (fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z)) x := by
  intro x hx
  rw [p1bcC_sec_eq]
  exact p1bg_chartProps (HO) (O0) (p1bcCDBj F s j) (p1bcC_hgKj F s j)
    (p1bcC_prop_4_7j F s j).1 (p1bcC_pointj F s j) x hx

/-- **The section over `C_{s,j}` is sc-Fredholm with tame germs.** -/
theorem p1bcC_fredholm :
    (p1bcCB F In h322 s j).B.IsScFredholmSection
        (fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z)) ∧
      (p1bcCB F In h322 s j).B.IsScFredholmSectionTame
        (fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z)) := by
  rw [p1bcC_sec_eq]
  exact p1bg_isScFredholmSectionTame (HO) (O0) (p1bcCDBj F s j) (p1bcC_hgKj F s j)
    (p1bcC_prop_4_7j F s j) (p1bcC_pointj F s j)

/-- **The field `hfiC` of `P1GBNodalTC`**: the filling index `6` at every smooth point of
`C_{s,j}`. -/
theorem p1bcC_hfi :
    ∀ x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet,
      Index46FFillerIndex (p1bcCB F In h322 s j).B
        (fun z => (p1bcCB F In h322 s j).lift z (p1bcCg F In h322 s j z)) x 6 := by
  intro x hx
  rw [p1bcC_sec_eq]
  exact p1gb12_fillerIndex (HO) (O0) (p1bcCDBj F s j) (p1bcC_hgKj F s j)
    (p1bcC_prop_4_7j F s j).1 (p1bcC_pointj F s j)
    (p1bcC_idx D.CC ntNodeDiscs_centre3 (F.hrC s j) (F.hmain fun _ => ntcE_smooth D.CC)) x hx

end Cj

end GWMemoir
