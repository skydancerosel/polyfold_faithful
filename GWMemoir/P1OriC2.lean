import GWMemoir.P1OriC1
import GWMemoir.P1Ori5

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: transversality at the zeros of a tree chart
near its centre, at every gluing parameter

HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 3.6.8 (1); HWZ, *Applications of Polyfold
Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.8, 4.25 and Theorem 1.12 (p. 9).

The conclusions of step 7 (`NTFinMainOf`) for the filled section `f′ = ntFillG C hcap e` of a
tree chart contain Proposition 4.8 (conjugation of `f′` to a basic germ near `0`), `f′(0) = 0`
and `Df′(0)` onto.  By `GWMemoir.p1oric_onto_near` there is `ρ > 0` such that `Df′(z)` is onto at
every smooth zero `z = (a, η)` of `f′` with `‖z‖ < ρ`, at every gluing parameter `a` (step 7 gives
this over `a = 0` only, `GWMemoir.P1Ori4Near`).

On the corner charts `C_{s,j}` the section is `f′ ∘ L` with `L(a₁, a₂, η) = (![a₁, a₂], η)` an
isometry, so the zeros `x` with `‖x‖ < ρ` carry a surjective filling, whatever the type of
`(a₁, a₂)`.  The corner zeros of `P1Ori5CornerOnto` (`a₁ = 0` or `a₂ = 0`, `(a₁, a₂) ≠ 0`) with
`‖(a₁, a₂)‖ < ρ` are thereby reached once the radii `rC s j` lie below `ρ`; the zeros with
`‖(a₁, a₂)‖ ≥ ρ` (the gluing parameters of `C_{s,j}` range over `‖a‖ < p1cuRho`, a constant of the
tree chart) enter as the hypothesis `P1OricCornerFar`.

## Main results

* `P1OricNear C hcap e ρ`: `Df′` onto at the smooth zeros `z` with `‖z‖ < ρ`;
  **`p1oric_near_of_main`**: some `ρ > 0` from `NTFinMainOf`; `p1oric_near_ori4`: it gives
  `P1Ori4Near`;
* `p1oricNear C hcap`, `p1oricNear_pos`, `p1oricNear_spec`: the radius;
* **`p1oricC_transl_onto`**, **`p1oricC_onto`**: on `C_{s,j}`, a surjective filling at every
  smooth zero `x` with `‖x‖ < ρ`;
* `P1OricCornerFar CF In h322 ρ`, with `p1oricCornerFar_nil` and `p1oricCornerFar_of_le`
  (`ρ ≥ p1cuRho`);
* **`p1oric_cornerOnto`**: `P1Ori5CornerOnto` from `rC s j ≤ p1oricNear D.CC` and
  `P1OricCornerFar` at that radius.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Transversality near the centre of a tree chart -/

section Near

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **`Df′` is onto at the smooth zeros `z` with `‖z‖ < ρ`**, for the filled section
`f′ = ntFillG C hcap e` on the domain of step 7, at every gluing parameter. -/
def P1OricNear (C : NTChart T c) (hcap : NTNodeDiscs c)
    (e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0) (ρ : ℝ) : Prop :=
  ∀ (hgs : IsScSmooth (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap})
      (ntFillG C hcap e))
    (x : (parDom (Fin T.k → ℂ) (ntEuSc C)) 1)
    (hx : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).lvlSet
      (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntIdxRad C hcap}) 1)
    (hs : x ∈ (parDom (Fin T.k → ℂ) (ntEuSc C)).smoothLvl 1),
    ‖(parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x‖ < ρ →
    ntFillG C hcap e ((parDom (Fin T.k → ℂ) (ntEuSc C)).toBase 1 x) = 0 →
    Surjective (derivOpAt hgs hx hs 0)

variable {C : NTChart T c} {hcap : NTNodeDiscs c}
  {e : Fin T.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

/-- **`P1OricNear` for some `ρ > 0` from the conclusions of step 7**: Proposition 4.8,
`f′(0) = 0` and `Df′(0)` onto give it by Theorem 3.6.8 (1) in the chart
(`p1oric_onto_near`). -/
theorem p1oric_near_of_main {n : ℤ} {dk dK : ℕ}
    (h : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) : ∃ ρ > 0, P1OricNear C hcap e ρ := by
  obtain ⟨hf0, hP, hgs, -, -, ⟨hsurj, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, h48, -⟩ := hP
  have hs0 : Surjective (scDeriv (ppDom (Fin T.k → ℂ) (ntEuSc C) (ntA0 C)
      {x | ‖x‖ < ntIdxRad C hcap}) (ntFillG C hcap e)
      (0 : (parDom (Fin T.k → ℂ) (ntEuSc C)) 1)) := by
    rw [← derivOpAt_zero hgs (ntFin_zero_mem_lvl C hcap)
      (parDom (Fin T.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one]
    exact hsurj
  obtain ⟨ρ, hρ, H⟩ := p1oric_onto_near (ntFin_isOpen C hcap) (ntFin_zero_mem C hcap) hgs h48
    hf0 hs0
  exact ⟨ρ, hρ, fun _ x hx hs hr h0 => H x hx hs hr h0⟩

/-- `P1OricNear` for a smaller radius. -/
theorem p1oric_near_mono {ρ ρ' : ℝ} (h : P1OricNear C hcap e ρ) (hle : ρ' ≤ ρ) :
    P1OricNear C hcap e ρ' :=
  fun hgs x hx hs hr h0 => h hgs x hx hs (hr.trans_le hle) h0

/-- **`P1OricNear` gives `P1Ori4Near`** (the zeros over `a = 0`). -/
theorem p1oric_near_ori4 {ρ : ℝ} (h : P1OricNear C hcap e ρ) : P1Ori4Near C hcap e ρ :=
  fun hgs x hx hs _ hr h0 => h hgs x hx hs hr h0

variable (C hcap) in
open Classical in
/-- **The radius of transversality near the centre, at every gluing parameter**, of the filled
section of a tree chart with `eⱼ = ntcE C`: a `ρ` with `P1OricNear` when one exists, `1`
otherwise. -/
def p1oricNear : ℝ :=
  if h : ∃ ρ > 0, P1OricNear C hcap (fun _ => ntcE C) ρ then h.choose else 1

variable (C hcap) in
lemma p1oricNear_pos : 0 < p1oricNear C hcap := by
  unfold p1oricNear
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

lemma p1oricNear_spec {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap fun _ => ntcE C) n dk dK) :
    P1OricNear C hcap (fun _ => ntcE C) (p1oricNear C hcap) := by
  have h := p1oric_near_of_main hmain
  unfold p1oricNear
  rw [dif_pos h]
  exact h.choose_spec.2

end Near

/-! ## 2. The corner charts at every gluing parameter -/

section CGen

variable (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3) {r : ℝ}
  (hrR : r ≤ ntIdxRad C hcap)
  {e : Fin chain3.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0}

/-- `L = p1bcCL C` is an isometry on level `0`. -/
lemma p1oric_norm_L (y : (parDom (ℂ × ℂ) (ntEuSc C)) 0) : ‖p1bcCL C 0 y‖ = ‖y‖ := by
  rw [p1gtPar_apply, Prod.norm_def, Prod.norm_def, p1bcℓ_norm]
  rfl

/-- **The linearization of the translate of the section of `O_C` is onto** at a smooth zero
`y = ((a₁, a₂), η)` with `‖y‖ < ρ`, at every gluing parameter: it is `Df′(L y) ∘ L` with
`‖L y‖ = ‖y‖`, and `Df′(L y)` is onto by `P1OricNear`. -/
theorem p1oricC_transl_onto {n : ℤ} {dk dK : ℕ}
    (hmain : NTFinMainOf C hcap (ntFillG C hcap e) n dk dK) {ρ : ℝ}
    (hρ : P1OricNear C hcap e ρ) (y : (parDom (ℂ × ℂ) (ntEuSc C)) 0)
    (hyO : y ∈ p1cuO C isCutoff_stdCutoff r) (he : y ∈ (parDom (ℂ × ℂ) (ntEuSc C)).smooth)
    (hr : ‖y‖ < ρ) (h0 : p1bcCG C hcap e y = 0) :
    Surjective (scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
      (fun v => p1bcCG C hcap e (v + y)) 0) := by
  set L := p1bcCL C with hLdef
  set DB := p1bcCRes C hcap hrR with hDBdef
  set f := ntFillG C hcap e with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, -⟩, -⟩ := hmain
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
  have key : scDeriv ((fun v => v + y) ⁻¹' (p1bcCDB C hcap hrR).r.U)
      (fun v => p1bcCG C hcap e (v + y)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + y) ⁻¹' (L 0 ⁻¹' DB.r.U)) (fun v => (f ∘ L 0) (v + y)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  have hb : (parDom (Fin chain3.k → ℂ) (ntEuSc C)).toBase 1 (L 1 (0 + ncMap_lift he 1)) =
      L 0 y := by
    rw [L.toBase_comm, map_add, map_zero, zero_add, ncMap_toBase_lift]
  have hT : Surjective (derivOpAt hgs hyPP hys 0) := by
    refine hρ hgs _ hyPP hys ?_ ?_ <;> rw [hb]
    · rw [p1oric_norm_L]; exact hr
    · exact h0
  rw [key]
  intro w
  obtain ⟨u, hu⟩ := hT w
  refine ⟨(L 0).symm u, ?_⟩
  change derivOpAt hgs hyPP hys 0 (L 0 ((L 0).symm u)) = w
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hu

end CGen

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **A surjective filling at the smooth zeros `x` of `C_{s,j}` with `‖x‖ < ρ`**, at every
gluing parameter. -/
theorem p1oricC_onto {ρ : ℝ}
    (hρ : P1OricNear D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) ρ) (s : Fin 3) (j : Fin nC)
    (x : (p1gbΨ D In h322 (.C s j)).O) (hx : x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet)
    (hr : ‖x.down.1‖ < ρ) (h0 : p1bcCg CF In h322 s j x = 0) :
    T4zmFillerOnto (p1bcCB CF In h322 s j).B
      (fun z => (p1bcCB CF In h322 s j).lift z (p1bcCg CF In h322 s j z)) x := by
  rw [p1bcC_sec_eq]
  refine p1ori4_fillerOnto _ _ (p1bcCDBj CF s j) (p1bcC_hgKj CF s j) (p1bcC_prop_4_7j CF s j).1
    (p1bcC_pointj CF s j) x hx fun he => ?_
  exact p1oricC_transl_onto D.CC ntNodeDiscs_centre3 (CF.hrC s j)
    (CF.hmain fun _ => ntcE_smooth D.CC) hρ x.down.1 x.down.2 he hr
    ((p1bwC_g_iff CF In h322 s j x).1 h0)

/-- **A surjective filling at the corner zeros of `P1Ori5CornerOnto` with gluing parameter of
norm at least `ρ`** (`a₁ = 0` or `a₂ = 0`, `(a₁, a₂) ≠ 0`, `‖(a₁, a₂)‖ ≥ ρ`), outside the smooth
normal form. -/
def P1OricCornerFar (ρ : ℝ) : Prop :=
  ∀ s j (x : (p1gbΨ D In h322 (.C s j)).O), x ∈ (p1gbΨ D In h322 (.C s j)).P.smoothSet →
    p1bcCg CF In h322 s j x = 0 → x.down.1.1 ≠ 0 →
    (x.down.1.1.1 = 0 ∨ x.down.1.1.2 = 0) → ρ ≤ ‖x.down.1.1‖ →
    (∀ p, ¬ P1ClsSmNF ((p1g2Psi D (.C s j)).obj x).1 p) →
      T4zmFillerOnto (p1bcCB CF In h322 s j).B
        (fun z => (p1bcCB CF In h322 s j).lift z (p1bcCg CF In h322 s j z)) x

/-- **`P1OricCornerFar` holds when there is no corner chart.** -/
theorem p1oricCornerFar_nil {nN nT : ℕ} {D : P1GData2 nN nT 0} (CF : P1GBCFit D)
    (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (ρ : ℝ) :
    P1OricCornerFar CF In h322 ρ :=
  fun _ j => j.elim0

/-- **`P1OricCornerFar` holds for `ρ ≥ p1cuRho D.CC`**: the gluing parameters of the corner
charts have norm below `p1cuRho D.CC`. -/
theorem p1oricCornerFar_of_le {ρ : ℝ} (hρ : p1cuRho D.CC ≤ ρ) : P1OricCornerFar CF In h322 ρ := by
  intro s j x _ _ _ _ hle
  have h4 := ((p1cuO_mem_iff D.CC isCutoff_stdCutoff).1 x.down.2).2.2.2
  exact absurd (h4.trans_le hρ) (not_lt.2 hle)

/-- **`P1Ori5CornerOnto` from the radius of transversality near the centre**: for radii
`rC s j ≤ p1oricNear D.CC`, a corner zero with `‖(a₁, a₂)‖ < p1oricNear D.CC` carries a
surjective filling (`p1oricC_onto`); the others are `P1OricCornerFar` at that radius. -/
theorem p1oric_cornerOnto (hrC : ∀ s j, D.rC s j ≤ p1oricNear D.CC ntNodeDiscs_centre3)
    (hfar : P1OricCornerFar CF In h322 (p1oricNear D.CC ntNodeDiscs_centre3)) :
    P1Ori5CornerOnto CF In h322 := by
  intro s j x hx h0 ha0 h12 hnf
  by_cases hlt : ‖x.down.1.1‖ < p1oricNear D.CC ntNodeDiscs_centre3
  · have hη := (p1bwC_norm_lt In h322 s j x).trans_le (hrC s j)
    have hr : ‖x.down.1‖ < p1oricNear D.CC ntNodeDiscs_centre3 := by
      rw [Prod.norm_def]; exact max_lt hlt hη
    exact p1oricC_onto CF In h322 (p1oricNear_spec (CF.hmain fun _ => ntcE_smooth D.CC)) s j x
      hx hr h0
  · exact hfar s j x hx h0 ha0 h12 (not_lt.1 hlt) hnf

end C

end GWMemoir
