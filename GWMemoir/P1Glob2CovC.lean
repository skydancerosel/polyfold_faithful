import GWMemoir.P1Glob2CovN
import GWMemoir.P1CptEtaCObj
import GWMemoir.NTKerEx

/-!
# The corner chart at a given centre reaches the configurations near its small diagonal point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the
spaces `H^{3,δ₀}_c(c*TS²)` and `E_c` of a chart) and Theorem 1.12 (p. 9: the evaluation maps), for
the corner charts `p1CornerUnif` of `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the chain `chain3` (main sphere `A`,
ghosts `B`, `C`; `GWMemoir.P1CornerUnif`).

The corner chart `C_s(κ)` with labelling `p1cdTau s` carries the label `s` on the ghost `B` and
the two other labels on the ghost `C`; at its centre all three values are `κ₂ = M_κ(e₂)`.  Here,
for a given centre `κ`, it is shown to take every value `(X, Y, Y)` (the value `X` at the label
`s`) with `X, Y` near `κ₂`, already over the gluing parameters `(0, 0)`.

Two kinds of sections of `E_c` are used:

* **a field constant on the ghosts**: for a chart whose stabilization points lie at `e₀, e₁` of
  the main sphere (as for the chart of `p1corner_exists_chart`, `ntSig3`), the quadratic field
  `ξ` of `S²` with `ξ(e₀) = ξ(e₁) = 0`, `ξ(e₂) = w` (`p1ncPoly_exists`) gives a point of `E_c`
  whose section is `ξ` on `A` and the constant `w` on `B` and `C` (`nt_exists_ext`); on a basis
  of `ℝ²` this is a linear, hence continuous, map `w ↦ y(w)` (`p1gcFld`);
* **the ghost reading on `B`**: the two-neck reading `p1cecBlk c₁ 0` of `F(w) = φ(χ⁻¹ w)`
  (`GWMemoir.P1CptEtaC`), with value `F(c₁)` at the marked point `e₀ ∈ B` and `0` on `C`,
  continuous in `c₁` (`p1gcTau`).

`F` has the continuous right inverse `G(u) = χ(φ⁻¹ u)` with `G(0) = 0` (`p1gcG`).  With
`v = ex_{e₂}⁻¹(M_κ⁻¹ Y)`, `w = ex_{e₂}⁻¹(M_κ⁻¹ X)` and `c₁ = G(w − v)` the section of
`τ(c₁) + y(v)` takes the value `w` at the marked point of `B` and `v` at the two marked points of
`C`, so the object at `((0, 0), τ(c₁) + y(v))` takes the values `X` at the label `s` and `Y`
at the two other labels.

## Main results

* `p1gcG`, `p1gcF_G`, `continuous_p1gcG`, `p1gcG_zero`;
* `P1gcSig C`: the stabilization points of `C` lie at `e₀` or `e₁` of the main sphere;
  `p1gc_sig_witness`: it holds for the chart of `p1corner_exists_chart`;
* `p1gc_exists_field`, `p1gcFld`, `p1gcFld_ghost`, `continuous_p1gcFld`;
* `p1gcTau`, `p1gcTau_sec`, `p1gcTau_continuousAt`, `p1gcTau_zero`;
* **`p1gc_ev`**: the evaluation at `((0, 0), τ(c₁) + y(v))`;
* `p1gcO`: the point `((0, 0), x)` of `O_C` for `‖x‖ < r`;
* **`p1gc_local`**: for every centre `κ`, radius `r` (`P1coRad`, `P1csgRad`) and labelling
  `p1cdTau s`, for all `(X, Y)` near `(κ₂, κ₂)` some object of the corner uniformizer takes the
  value `X` at the label `s` and `Y` at the two other labels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The right inverse of `F(w) = φ(χ⁻¹ w)` -/

lemma p1gc_ne_of_source {y : S2} (hy : y ∈ (φ₂).source) : y ≠ -pt 2 := by
  rw [extChartAt_source] at hy
  change y ∈ (stereographic' 2 (-(pt 2 : S2))).source at hy
  rw [stereographic'_source] at hy
  exact hy

lemma p1gc_symm_mem_source (u : E2) : (φ₂).symm u ∈ (φ₂).source :=
  (φ₂).map_target (by rw [S2_target]; trivial)

/-- **The right inverse** `G(u) = χ(φ⁻¹ u)` of `F`. -/
def p1gcG (u : E2) : ℂ := nodeU_chart ((φ₂).symm u)

lemma p1gcF_G (u : E2) : p1cecF (p1gcG u) = u := by
  change φ₂ (nodeU_chart.symm (nodeU_chart ((φ₂).symm u))) = u
  rw [nodeSa_chi_symm_chi (p1gc_ne_of_source (p1gc_symm_mem_source u))]
  exact (φ₂).right_inv (by rw [S2_target]; trivial)

lemma continuous_p1gcG : Continuous p1gcG := by
  have h1 : Continuous (φ₂).symm := by
    have := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (pt 2 : S2))
    rw [S2_target] at this
    exact continuousOn_univ.1 this
  refine nodeU_chart.continuousOn.comp_continuous h1 fun u => ?_
  exact (nodeSa_mem_chi_source_iff _).2 (p1gc_ne_of_source (p1gc_symm_mem_source u))

lemma p1gcG_zero : p1gcG 0 = 0 := by
  have h : (φ₂).symm 0 = pt 2 := by
    rw [← p1ng_phi_pt2]
    exact (φ₂).left_inv (mem_extChartAt_source _)
  rw [p1gcG, h]
  exact p1ce_chi_pt2

/-! ## 2. Fields constant on the ghosts -/

/-- **The stabilization points of a corner chart lie at `e₀` or `e₁` of the main sphere.** -/
def P1gcSig (C : NTChart chain3 ntCentre3) : Prop :=
  ∀ l, (NTSph.proj chain3.k (C.σ l)).2 = pt 0 ∨ (NTSph.proj chain3.k (C.σ l)).2 = pt 1

/-- **Witness**: the chart of `p1corner_exists_chart` has its stabilization points at `e₀, e₁`
(`ntSig3`). -/
theorem p1gc_sig_of_eq {C : NTChart chain3 ntCentre3} (e : C.s = 2)
    (hσ : C.σ = ntSig3 ∘ Fin.cast e) : P1gcSig C := by
  intro l
  rw [hσ]
  change (NTSph.proj chain3.k (NTSph.comp chain3.k 0 (pt (Fin.castSucc (Fin.cast e l))))).2 = _ ∨
    (NTSph.proj chain3.k (NTSph.comp chain3.k 0 (pt (Fin.castSucc (Fin.cast e l))))).2 = _
  rw [NTSph.proj_comp]
  rcases Fin.exists_fin_two.1 ⟨Fin.cast e l, rfl⟩ with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

section Field

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C)

local notation "EU" => ntEuSc C

include hσ in
/-- **A point of `E_c` whose section is the constant `w` on the ghosts `B`, `C`.** -/
theorem p1gc_exists_field (w : E2) :
    ∃ x : EU 0, ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z : S2,
      p1teSec C x (NTSph.comp chain3.k v z) = w := by
  obtain ⟨a, b, c, h0, h1, h2⟩ := p1ncPoly_exists 0 w
  have hσ' : ∀ l, p1ncPoly a b c (NTSph.proj chain3.k (C.σ l)).2 = 0 := fun l => by
    rcases hσ l with h | h <;> rw [h]
    · exact h0
    · exact h1
  obtain ⟨x, hx⟩ := nt_exists_ext (mn := {0}) C (p1ncPoly_sm a b c) hσ'
  refine ⟨x, fun v hv z => ?_⟩
  have hs := ntKEta_spec C x
  rw [p1teSec_eq C hs.1 hs.2.2.1]
  refine (congrFun hx _).trans ?_
  rw [ntKExt_ghost _ (by rwa [Finset.mem_singleton]), h2]

/-- The basis fields. -/
def p1gcFldB (k : Fin (Module.finrank ℝ E2)) : EU 0 :=
  (p1gc_exists_field C hσ (Module.finBasis ℝ E2 k)).choose

/-- **The field `y(w)`, constant `w` on the ghosts**, as a linear map. -/
def p1gcFldL : E2 →ₗ[ℝ] EU 0 := (Module.finBasis ℝ E2).constr ℝ (p1gcFldB C hσ)

/-- The field `y(w)`. -/
def p1gcFld (w : E2) : EU 0 := p1gcFldL C hσ w

lemma continuous_p1gcFld : Continuous (p1gcFld C hσ) :=
  LinearMap.continuous_of_finiteDimensional (p1gcFldL C hσ)

lemma p1gcFld_zero : p1gcFld C hσ 0 = 0 := map_zero (p1gcFldL C hσ)

/-- **The section of `y(w)` on the ghosts is the constant `w`.** -/
theorem p1gcFld_ghost (w : E2) {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1teSec C (p1gcFld C hσ w) (NTSph.comp chain3.k v z) = w := by
  rw [← p1teEv_apply, p1gcFld, p1gcFldL, Module.Basis.constr_apply_fintype, map_sum]
  conv_rhs => rw [← (Module.finBasis ℝ E2).sum_equivFun w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, p1teEv_apply, p1gcFldB,
    (p1gc_exists_field C hσ (Module.finBasis ℝ E2 k)).choose_spec v hv z]

end Field

/-! ## 3. The ghost reading on `B` -/

section Tau

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {m₁ : ℝ}
  (hR : P1cecRad C.A m₁)

local notation "EU" => ntEuSc C

open Classical in
/-- The blocks of the ghost reading `τ(c₁)` on `B` (`0` for `|c₁| > 1`). -/
def p1gcTauV (c₁ : ℂ) : (blocks C.A C.δ C.h0 C.hmono) 0 :=
  if ‖c₁‖ ≤ 1 then p1cecBlk C hβ contDiff_p1cecF m₁ c₁ 0 else 0

include hR in
lemma p1gcTauV_mem (c₁ : ℂ) : p1gcTauV C hβ (m₁ := m₁) c₁ ∈ ntEu C := by
  unfold p1gcTauV
  split_ifs with h
  · exact p1cecBlk_mem hβ contDiff_p1cecF hR h (by rw [norm_zero]; norm_num)
  · exact zero_mem _

/-- **The ghost reading `τ(c₁)` of `F` on `B`**, as an element of `E_c`. -/
def p1gcTau (c₁ : ℂ) : EU 0 :=
  ⟨p1gcTauV C hβ (m₁ := m₁) c₁, by rw [ScBanach.mem_levelSub]; exact p1gcTauV_mem C hβ hR c₁⟩

lemma p1gcTau_val {c₁ : ℂ} (h : ‖c₁‖ ≤ 1) :
    (p1gcTau C hβ hR c₁).1 = p1cecBlk C hβ contDiff_p1cecF m₁ c₁ 0 :=
  if_pos h

/-- **The section of `τ(c₁)` is the two-neck reading with `c₂ = 0`.** -/
lemma p1gcTau_sec {c₁ : ℂ} (h : ‖c₁‖ ≤ 1) :
    p1teSec C (p1gcTau C hβ hR c₁) = p1cecSec β p1cecF m₁ c₁ 0 := by
  have hr := isRep_p1cecBlk hβ contDiff_p1cecF hR h (by rw [norm_zero]; norm_num)
  rw [← p1gcTau_val C hβ hR h] at hr
  exact p1teSec_eq C (isContSection_p1cecSec hβ contDiff_p1cecF.continuous) hr

lemma p1gcTau_zero : p1gcTau C hβ hR 0 = 0 := by
  apply Subtype.ext
  rw [p1gcTau_val C hβ hR (by rw [norm_zero]; norm_num)]
  exact p1cecBlk_zero hβ contDiff_p1cecF m₁

/-- **`c₁ ↦ τ(c₁)` is continuous at `0`.** -/
lemma p1gcTau_continuousAt : ContinuousAt (p1gcTau C hβ hR) 0 := by
  have hev : ∀ᶠ c₁ in 𝓝 (0 : ℂ), ‖c₁‖ ≤ 1 := by
    have := (continuous_norm (E := ℂ)).continuousAt.eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by rw [norm_zero]; norm_num))
    filter_upwards [this] with c hc using hc.le
  have hc := (continuous_p1cecBlk (C := C) hβ contDiff_p1cecF m₁).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  have key : ContinuousAt (fun c₁ => (p1gcTau C hβ hR c₁).1) 0 := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with c hc'
    exact (p1gcTau_val C hβ hR hc').symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

end Tau

/-! ## 4. The values over `(0, 0)` -/

section Ev

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {m₁ : ℝ} (hR : P1cecRad C.A m₁)

local notation "EU" => ntEuSc C

lemma p1gc_sec_add (x y : EU 0) (p : chain3.X.S) :
    p1teSec C (x + y) p = p1teSec C x p + p1teSec C y p := by
  rw [← p1teEv_apply, map_add]; rfl

/-- **The section of `τ(c₁) + y(v)` at the marked point with index `t`** of `chain3`
(`t = 2`: `e₀ ∈ B`; `t = 0, 1`: `e₀, e₁ ∈ C`): `F(c₁) + v` on `B`, `v` on `C`. -/
theorem p1gc_val {c₁ : ℂ} (hc : ‖c₁‖ ≤ 1) (v : E2) (t : Fin 3) :
    ntCentre3.fold (chain3.X.marked (chain3Lab t)) = pt 2 ∧
      p1teSec C (p1gcTau C hβ hR c₁ + p1gcFld C hσ v) (chain3.X.marked (chain3Lab t)) =
        (if t = 2 then p1cecF c₁ else 0) + v := by
  have hm := hR.two_le
  fin_cases t
  · change ntCentre3.fold (NTSph.comp chain3.k 2 (pt 0)) = pt 2 ∧
      p1teSec C _ (NTSph.comp chain3.k 2 (pt 0)) = _
    refine ⟨p1cec_fold_ghost (by decide) _, ?_⟩
    rw [p1gc_sec_add, p1gcTau_sec C hβ hR hc, p1gcFld_ghost C hσ v (by decide),
      p1cecSec_C_val hβ hm _ (by rw [norm_zero]; norm_num) (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt0, norm_one])]
    simp
  · change ntCentre3.fold (NTSph.comp chain3.k 2 (pt 1)) = pt 2 ∧
      p1teSec C _ (NTSph.comp chain3.k 2 (pt 1)) = _
    refine ⟨p1cec_fold_ghost (by decide) _, ?_⟩
    rw [p1gc_sec_add, p1gcTau_sec C hβ hR hc, p1gcFld_ghost C hσ v (by decide),
      p1cecSec_C_val hβ hm _ (by rw [norm_zero]; norm_num) (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt1, norm_neg, Complex.norm_I])]
    simp
  · change ntCentre3.fold (NTSph.comp chain3.k 1 (pt 0)) = pt 2 ∧
      p1teSec C _ (NTSph.comp chain3.k 1 (pt 0)) = _
    refine ⟨p1cec_fold_ghost (by decide) _, ?_⟩
    rw [p1gc_sec_add, p1gcTau_sec C hβ hR hc, p1gcFld_ghost C hσ v (by decide),
      p1cecSec_B_val hβ hm _ hc (p1cec_pt_ne (by decide) true)
        (by rw [nodeSa_sig_pt0, norm_one]), nodeSa_sig_pt0, mul_one, p1cecF_zero, sub_zero]
    simp

/-- **The evaluation at `((0, 0), τ(c₁) + y(v))`** with the labelling `p1cdTau s`:
`M_κ(ex_{e₂}(F(c₁) + v))` at the label `s`, `M_κ(ex_{e₂} v)` at the two others. -/
theorem p1gc_ev (κ : p1Conf3) (s : Fin 3) {c₁ : ℂ} (hc : ‖c₁‖ ≤ 1) (v : E2) (l : Fin 3) :
    p1cEv C κ (p1cdTau s) (((0 : ℂ × ℂ), p1gcTau C hβ hR c₁ + p1gcFld C hσ v) :
        (ℂ × ℂ) × (ntEuSc C) 0) l =
      if l = s then p1Mob κ (p1NLoc.ex ⟨pt 2, p1cecF c₁ + v⟩)
      else p1Mob κ (p1NLoc.ex ⟨pt 2, v⟩) := by
  rw [p1cEv_apply]
  obtain ⟨hf, hv⟩ := p1gc_val C hσ hβ hR hc v (p1cdTau s l)
  change p1Mob κ (p1NLoc.ex ⟨ntCentre3.fold (chain3.X.marked (chain3Lab (p1cdTau s l))),
    p1teSec C (p1gcTau C hβ hR c₁ + p1gcFld C hσ v)
      (chain3.X.marked (chain3Lab (p1cdTau s l)))⟩) = _
  rw [hf, hv]
  have e : p1cdTau s l = 2 ↔ l = s := by
    rw [p1cdTau, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  by_cases hl : l = s
  · rw [if_pos (e.2 hl), if_pos hl]
  · rw [if_neg (fun h => hl (e.1 h)), if_neg hl, zero_add]

end Ev

/-! ## 5. The corner chart reaches the nearby configurations -/

section Local

variable (C : NTChart chain3 ntCentre3) (hσ : P1gcSig C) (h1 : ∀ j, C.A.s0 j = 1)
  (hL : C.L = p1NLoc) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => ntEuSc C

/-- **The point `((0, 0), x)` of `O_C`**, for `‖x‖ < r`. -/
def p1gcO {r : ℝ} (x : EU 0) (hx : ‖x‖ < r) : p1cuO C hβ r :=
  ⟨((0 : ℂ × ℂ), x), (p1cuO_mem_iff C hβ).2 ⟨by rw [norm_zero]; exact ntSpA1_pos C,
    by rw [map_zero]; exact ntProj_zero C hβ x, hx,
    by rw [norm_zero]; exact p1cuRho_pos C⟩⟩

variable {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r) (hD : P1csgRad C r) (s : Fin 3)

include hσ in
/-- **The corner chart `C_s(κ)` reaches the configurations near its small diagonal point**: for
all `(X, Y)` near `(κ₂, κ₂)` there is an object of the uniformizer, over the gluing parameters
`(0, 0)`, with the value `X` at the label `s` (on the ghost `B`) and `Y` at the two other labels
(on the ghost `C`). -/
theorem p1gc_local :
    ∀ᶠ q : S2 × S2 in 𝓝 (p1Pt κ 2, p1Pt κ 2),
      ∃ z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).O, ∀ l,
        ((p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).obj z).1.u
          (((p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).obj z).1.dom.marked l) =
          if l = s then q.1 else q.2 := by
  obtain ⟨m₁, hM⟩ := exists_p1cecRad C.hG
  set M := p1MobInv κ with hMdef
  have hMc : Continuous M := (contMDiff_p1MobInv_left κ).continuous
  have hM2 : M (p1Pt κ 2) = pt 2 := p1MobInv_eval κ 2
  set q₀ : S2 × S2 := (p1Pt κ 2, p1Pt κ 2) with hq₀
  -- the vectors `w`, `v` and the parameter `c₁`
  set W : S2 × S2 → E2 := fun q => p1NLocInv (pt 2) (M q.1) with hW
  set V : S2 × S2 → E2 := fun q => p1NLocInv (pt 2) (M q.2) with hV
  set c : S2 × S2 → ℂ := fun q => p1gcG (W q - V q) with hc
  have hWc : ContinuousAt W q₀ := by
    refine ContinuousAt.comp (g := p1NLocInv (pt 2)) ?_
      (hMc.continuousAt.comp continuous_fst.continuousAt)
    change ContinuousAt (p1NLocInv (pt 2)) (M (p1Pt κ 2))
    rw [hM2]; exact p1gn_continuousAt_inv (pt 2)
  have hVc : ContinuousAt V q₀ := by
    refine ContinuousAt.comp (g := p1NLocInv (pt 2)) ?_
      (hMc.continuousAt.comp continuous_snd.continuousAt)
    change ContinuousAt (p1NLocInv (pt 2)) (M (p1Pt κ 2))
    rw [hM2]; exact p1gn_continuousAt_inv (pt 2)
  have hW0 : W q₀ = 0 := by
    change p1NLocInv (pt 2) (M (p1Pt κ 2)) = 0
    rw [hM2]; exact p1NLocInv_self _
  have hV0 : V q₀ = 0 := by
    change p1NLocInv (pt 2) (M (p1Pt κ 2)) = 0
    rw [hM2]; exact p1NLocInv_self _
  have hcc : ContinuousAt c q₀ := continuous_p1gcG.continuousAt.comp (hWc.sub hVc)
  have hc0 : c q₀ = 0 := by
    change p1gcG (W q₀ - V q₀) = 0
    rw [hW0, hV0, sub_zero, p1gcG_zero]
  have hX : ContinuousAt (fun q => p1gcTau C hβ hM (c q) + p1gcFld C hσ (V q)) q₀ := by
    refine ContinuousAt.add ?_ ((continuous_p1gcFld C hσ).continuousAt.comp hVc)
    refine ContinuousAt.comp (g := p1gcTau C hβ hM) ?_ hcc
    rw [hc0]; exact p1gcTau_continuousAt C hβ hM
  have hX0 : p1gcTau C hβ hM (c q₀) + p1gcFld C hσ (V q₀) = 0 := by
    rw [hc0, hV0, p1gcTau_zero, p1gcFld_zero, add_zero]
  have e1 : ∀ᶠ q in 𝓝 q₀, ‖p1gcTau C hβ hM (c q) + p1gcFld C hσ (V q)‖ < r := by
    have := hX.eventually (Metric.ball_mem_nhds _ hR.pos)
    beta_reduce at this
    rw [hX0] at this
    filter_upwards [this] with q hq
    rwa [dist_zero_right] at hq
  have e2 : ∀ᶠ q in 𝓝 q₀, ‖c q‖ ≤ 1 := by
    have := hcc.norm.eventually (gt_mem_nhds (show ‖c q₀‖ < 1 by rw [hc0, norm_zero]; norm_num))
    filter_upwards [this] with q hq using hq.le
  have e3 : ∀ᶠ q in 𝓝 q₀, M q.1 ∈ p1NLocImg (pt 2) := by
    have hc' : ContinuousAt (fun q : S2 × S2 => M q.1) q₀ :=
      hMc.continuousAt.comp continuous_fst.continuousAt
    refine hc'.eventually ((p1gn_isOpen_img (pt 2)).mem_nhds ?_)
    change M (p1Pt κ 2) ∈ _
    rw [hM2]; exact p1gn_mem_img _
  have e4 : ∀ᶠ q in 𝓝 q₀, M q.2 ∈ p1NLocImg (pt 2) := by
    have hc' : ContinuousAt (fun q : S2 × S2 => M q.2) q₀ :=
      hMc.continuousAt.comp continuous_snd.continuousAt
    refine hc'.eventually ((p1gn_isOpen_img (pt 2)).mem_nhds ?_)
    change M (p1Pt κ 2) ∈ _
    rw [hM2]; exact p1gn_mem_img _
  filter_upwards [e1, e2, e3, e4] with q hr hq hq1 hq2
  let z : (p1CornerUnif C h1 hL hβ hR hD (p1cdTau s)).O := ULift.up (p1gcO C hβ _ hr)
  refine ⟨z, fun l => ?_⟩
  have hev := congrFun (congrArg ULift.down (p1CornerUnif_ev C h1 hL hβ hR hD (p1cdTau s) z)) l
  refine hev.trans ?_
  change p1cEv C κ (p1cdTau s) (((0 : ℂ × ℂ), p1gcTau C hβ hM (c q) + p1gcFld C hσ (V q)) :
    (ℂ × ℂ) × (ntEuSc C) 0) l = _
  rw [p1gc_ev C hσ hβ hM κ s hq (V q) l]
  have hF : p1cecF (c q) + V q = W q := by
    change p1cecF (p1gcG (W q - V q)) + V q = W q
    rw [p1gcF_G, sub_add_cancel]
  split_ifs
  · rw [hF]
    change p1Mob κ (p1NLoc.ex ⟨pt 2, p1NLocInv (pt 2) (M q.1)⟩) = q.1
    rw [p1NLoc_ex_inv hq1]
    exact p1Mob_p1MobInv κ q.1
  · change p1Mob κ (p1NLoc.ex ⟨pt 2, p1NLocInv (pt 2) (M q.2)⟩) = q.2
    rw [p1NLoc_ex_inv hq2]
    exact p1Mob_p1MobInv κ q.2

end Local

end GWMemoir
