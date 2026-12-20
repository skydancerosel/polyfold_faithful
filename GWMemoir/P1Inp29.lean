import GWMemoir.P1Inp28

/-!
# The points `x_w(κ, a)` of a chart at `D₁₂₃` are zeros, with the marked values of `M_c ∘ g_w`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the charts at `D₁₂₃`),
Proposition 3.12, Lemmas 3.14–3.17 (target composition by Möbius maps), for Theorem 1.12 (three
marked points, degree 1: compactness).

At the point `(κ - κ_j, a, π_a V(w, a))` of a chart `T_j` (`GWMemoir.p1inyTZ`):

* for `a = 0` it is the point `(κ - κ_j, 0, ζ_w)` of `GWMemoir.p1inuTPt`, whose object is a zero in
  the normal form `P1ClsTNF λ_j κ` at `c' = M_c(P'(w))` (`GWMemoir.p1inu_T_obj`);
* for `a ≠ 0` the glued map of its section is `g_w` (`GWMemoir.p1iny_eventually_T`), so the map
  of the object is `M_c ∘ g_w ∘ Ψ_a⁻¹ = M_{c'} ∘ Ψ_a⁻¹`: it is holomorphic and the object is a
  zero; the three marked points of the ghost sit at `χ⁻¹(gᵢ)` of the glued sphere,
  `g = (c(a)/λ_j, 0, c(a)/(λ_j κ))` (`GWMemoir.p1tstV_eq`), so the marked values are
  `M_{c'}(χ⁻¹(c(a)/λ_j))`, `M_{c'}(e₂)`, `M_{c'}(χ⁻¹(c(a)/(λ_j κ)))` (**`p1iny_T_zero`**).

## Main results

* `p1iny_tripF_ev`: the marked values of the object of a chart at `D₁₂₃` over `a ≠ 0`;
* `p1inyTPt`: the point of `T_j`; **`p1iny_T_zero`**: near `(κ₁, w₀, 0)` its object is a zero,
  in the normal form `P1ClsTNF λ_j κ` at `c'` for `a = 0`, with the marked values above for
  `a ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The marked values over `a ≠ 0` -/

section Ev

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ : ℂ}

/-- **The marked values of the object at `D₁₂₃` over `a ≠ 0`**: `M_c ∘ ⊕_a exp_{u₀}(η)` at
`χ⁻¹(gᵢ)`, `g = (c(a)/λ, 0, c(a)/(λκ))`. -/
theorem p1iny_tripF_ev (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad hA δ h0 hmono hD c r) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (ha0 : x.1.1 ≠ 0) (i : Fin 3) :
    (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked i) =
      p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
        (nodeU_chart.symm (p1crsGPos (nodeSa_c x.1.1) l κ i))) := by
  change (p1TripObj h hR x).u ((p1TripObj h hR x).dom.marked (p1TripLab i)) = _
  rw [p1TripObj_of_ne h hR x ha0]
  change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) ((p1TripDomSaF x.1.1 l κ ha0 (p1to_half x) h).marked i))) = _
  rw [← p1Pt_p1tstV ha0 (p1to_half x) h i, p1tstV_eq]

lemma p1iny_gpos (c l κ : ℂ) :
    p1crsGPos c l κ 0 = c / l ∧ p1crsGPos c l κ 1 = 0 ∧ p1crsGPos c l κ 2 = c / (l * κ) :=
  ⟨rfl, rfl, rfl⟩

end Ev

/-! ## 2. The zeros -/

section Zero

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
  {m₁ : ℝ} (hR : EtaGRad (ntA2 D.CT) m₁)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The point `(κ - κ_j, a, π_a V(w, a))` of `T_j`.** -/
def p1inyTPt (j : Fin nT) {q : ℂ × (Fin 4 → ℝ) × ℂ}
    (hX : p1inyTZ hR (D.κT j) q ∈
      p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)) :
    (p1g2Psi D (.T j)).O :=
  ULift.up ⟨p1inyTZ hR (D.κT j) q, hX⟩

/-- **Near `(κ₁, w₀, 0)` the object of the point `(κ - κ_j, a, π_a V(w, a))` of `T_j` is a
zero**, for `κ₁ ∈ Λ_j`, `‖w₀‖ < mmRad`, `‖ζ_{w₀}‖ < r_j`, `g_{w₀}(e₂) ∈ p1inxU`; with
`c' = M_{c_j}(P'(w))`: for `a = 0` its label is in the normal form `P1ClsTNF λ_j κ` at `c'`, and
for `a ≠ 0` its marked values are `M_{c'}(χ⁻¹(c(a)/λ_j))`, `M_{c'}(e₂)`,
`M_{c'}(χ⁻¹(c(a)/(λ_j κ)))`. -/
theorem p1iny_T_zero (j : Fin nT) {κ₁ : ℂ} (hκ₁ : κ₁ ∈ D.ΛT j) {w₀ : Fin 4 → ℝ}
    (hw₀ : ‖w₀‖ < mmRad D.CT p1inuFamT) (hr : ‖p1inuZT D.CT w₀‖ < D.rT j)
    (hU : p1Mob (p1inuPT w₀) (pt 2) ∈ p1inxU) :
    ∀ᶠ q in 𝓝 (κ₁, w₀, (0 : ℂ)), ∃ hX : p1inyTZ hR (D.κT j) q ∈
        p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j),
      (⟨ULift.up (.T j), p1inyTPt D hR j hX⟩ : (SA).Obj) ∈ ZS ∧
      (q.2.2 = 0 → ∃ hκ : P1TripLam (D.lT j) q.1,
        P1ClsTNF (LB ⟨ULift.up (.T j), p1inyTPt D hR j hX⟩) (D.lT j) q.1 hκ
          (p1intQ (D.cT j) (p1inuPT q.2.1))) ∧
      (q.2.2 ≠ 0 → EVc ⟨ULift.up (.T j), p1inyTPt D hR j hX⟩ =
        (p1Mob (p1intQ (D.cT j) (p1inuPT q.2.1))
            (nodeU_chart.symm (nodeSa_c q.2.2 / D.lT j)),
          p1Mob (p1intQ (D.cT j) (p1inuPT q.2.1)) (pt 2),
          p1Mob (p1intQ (D.cT j) (p1inuPT q.2.1))
            (nodeU_chart.symm (nodeSa_c q.2.2 / (D.lT j * q.1))))) := by
  filter_upwards [p1iny_eventually_T hR j hκ₁ hw₀ hr hU] with q hq
  obtain ⟨hX, hw, ha, hinc, hgl⟩ := hq
  set y := p1inyTPt D hR j hX with hy
  have hκq : D.κT j + (y.down.1.1.1) = q.1 := add_sub_cancel (D.κT j) q.1
  by_cases ha0 : q.2.2 = 0
  · -- the point over `a = 0` is the point of `GWMemoir.p1inu_T_obj`
    obtain ⟨κ, w, a⟩ := q
    change a = 0 at ha0
    subst ha0
    have hκ : κ ∈ D.ΛT j := by
      have h1 := ((p1tuO_mem_iff D.CT isCutoff_stdCutoff).1 hX.1).1
      rwa [show D.κT j + (p1inyTZ hR (D.κT j) (κ, w, 0)).1.1 = κ from
        add_sub_cancel (D.κT j) κ] at h1
    have hEc := p1iny_X_ec hR (p := (w, 0)) hw ha
    have hEv : (p1inyE hR (w, 0)).1 = p1inuZT D.CT w := by
      rw [p1inyE_val hR hEc, p1inyX_zero, p1inyZ_of D.CT D.hle D.hEc hw, p1nbIncl_val]
      rfl
    have hz : ‖p1inuZT D.CT w‖ < D.rT j := by
      have h1 := ((ntO_mem_iff D.CT isCutoff_stdCutoff).1
        ((p1tuO_mem_iff D.CT isCutoff_stdCutoff).1 hX.1).2.1).2.2
      change ‖p1inyE hR (w, 0)‖ < D.rT j at h1
      rwa [p1nb_norm_sub (nt_isScSubspace_Eu D.CT), hEv] at h1
    have hpt : y = p1inuTPt j hκ hw hz := by
      rw [hy]
      refine congrArg ULift.up (Subtype.ext ?_)
      refine Prod.ext (Prod.ext rfl (funext fun _ => rfl)) (Subtype.ext ?_)
      exact hEv
    obtain ⟨hzero, hnf⟩ := p1inu_T_obj D In h322 N hT k' δ' j hκ hw hz
    refine ⟨hX, ?_, fun _ => ⟨D.hΛT j hκ, ?_⟩, fun h => absurd rfl h⟩
    · change (⟨ULift.up (.T j), y⟩ : (SA).Obj) ∈ ZS
      rw [hpt]; exact hzero
    · change P1ClsTNF (LB ⟨ULift.up (.T j), y⟩) (D.lT j) κ (D.hΛT j hκ) _
      rw [hpt]; exact hnf
  · -- the point over `a ≠ 0`
    set x' := p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In y.down)) (p1tuPt_lt _)
      with hx'
    have hx1 : x'.1.1 = q.2.2 := rfl
    have hx2 : x'.1.2 = (p1inyX hR q.2).2 := hinc
    have ha0' : x'.1.1 ≠ 0 := ha0
    have ha' : ‖q.2.2‖ < 1 / 2 := ha
    have hlam := p1tuLam (D.hΛT j) (p1t1In y.down)
    refine ⟨hX, ?_, fun h => absurd h ha0, fun _ => ?_⟩
    · have hid := p1inw_gl_etaG isCutoff_stdCutoff hR.two_le ha0 ha'
      have hdb : ((p1gbLabel D).obj ((p1gbΨ D In h322 (.T j)).obj y)).dbar jStd = 0 := by
        change (p1TripObj hlam (D.hRT j) x').dbar jStd = 0
        rw [p1TripObj_of_ne hlam (D.hRT j) x' ha0']
        change (p1NDomSa 0 q.2.2 ha0 ha').dbar jStd (p1NMapSa p1NLoc (D.cT j) stdCutoff q.2.2
          (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) x'.1.2)) = 0
        have hmap : p1NMapSa p1NLoc (D.cT j) stdCutoff q.2.2
            (p1NEta (p1nb_isStdNeck D.CT) D.CT.δ D.CT.h0 D.CT.hmono (p1nb_dense D.CT) x'.1.2) =
            p1NMapSa p1NLoc (p1intQ (D.cT j) (p1inuPT q.2.1)) stdCutoff q.2.2
              (etaG stdCutoff p1cePhi m₁ (nodeSa_c q.2.2) 0) := by
          funext z
          simp only [p1NMapSa, Function.comp_apply]
          rw [hx2, hgl ha0, hid, p1intQ_mob]
          rfl
        rw [hmap]
        exact p1inw_dbar_of_gl 0 _ ha0 ha' (funext hid)
      exact (p1inp_zero_iff D In h322 N hT k' δ' _).2 (N.hz0 (.T j) (by simp) _ hdb)
    · have hv : ∀ i, (LB ⟨ULift.up (.T j), y⟩).u ((LB ⟨ULift.up (.T j), y⟩).dom.marked i) =
          p1Mob (p1intQ (D.cT j) (p1inuPT q.2.1))
            (nodeU_chart.symm (p1crsGPos (nodeSa_c q.2.2) (D.lT j) (D.κT j + y.down.1.1.1) i)) :=
        fun i => by
          have e := p1iny_tripF_ev hlam (D.hRT j) x' ha0' i
          refine e.trans ?_
          rw [hx2, hx1, hgl ha0, p1intQ_mob]
          rfl
      change p1cmObjEv (LB ⟨ULift.up (.T j), y⟩) = _
      rw [p1cmObjEv, hv 0, hv 1, hv 2, hκq]
      simp only [p1crsGPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, nodeSa_chi_symm_zero]

end Zero

end GWMemoir
