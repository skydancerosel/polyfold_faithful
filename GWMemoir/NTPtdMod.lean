import GWMemoir.NTPtdLev
import GWMemoir.NTRegNode

/-!
# The models of the patching of a tree chart: components and nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and (4.18) (p. 116), for the filled section `f̃(a, x) = S_a x + N(x) + c(a)` of a
tree chart `C : NTChart T c` (`GWMemoir.nt_fill_eq`), with gluing parameters `a ∈ ℂ^{T.k}`.

The patching data (`GWMemoir.PPatchData`) take one nonlinear model and one family model.  For a
tree they are products:

* **Components.**  On the component `v` the model is the section `qF` of the sphere along
  `c.u v` (`ntFiQ C hcap v`) on the ball of radius `qRegRad`; Proposition 4.23 (1) for it comes
  from an input `NTMainInput` (`ntMainId` on a main component, `ntMainConst` on a ghost).  The
  transfers are `R₁ᵥ = ntR₁` (`η ↦ (1 − Σ χ₄) η` on `v`), `S₁ᵥ = ntS₁`, `Q₁ᵥ = ntQ₁`, and the
  sc⁺-operator is the remainder `K₁ᵥ = D₁ᵥ R₁ᵥ − Q₁ᵥ D'` (`GWMemoir.nt_raise₁`).
* **Nodes.**  At the node `j` the model is the family `T⁽ʲ⁾` of `ntFiMod C j`, restricted to the
  radius `ntA0 C`; `R₂ⱼ = ntFiDn C j = χ₄ⱼ Γ⁻¹`, `S₂ⱼ = ntS₂Sc C j = χ₃ⱼ Γ`,
  `Q₂ⱼ = ntRegQ₂ C j = χ₄ⱼ Γ⁻¹`, `K₂ⱼ = D R₂ⱼ − Q₂ⱼ D'` (`GWMemoir.nt_raise₂`).

## Main definitions

* `ntPtdTup`, `ntPtdTupPlus`, `ntPtdSum`: `x ↦ (Rᵢ x)ᵢ` and `y ↦ Σᵢ Sᵢ yᵢ` as sc-operators;
* `ntPtdModel I`: the nonlinear model of a sphere from an input `I : NTMainInput`;
* `PFam.ntPtdMono`: a family model on a smaller ball of parameters;
* `ntPtdM₁ C hcap I = PModel.pi`, `ntPtdM₂ C = PFam.piProj`: the two models of the tree chart;
* `ntPtdR₁`, `ntPtdS₁`, `ntPtdQ₁`, `ntPtdK₁`, `ntPtdR₂`, `ntPtdS₂`, `ntPtdQ₂`, `ntPtdK₂`;
* **`ntPtd_partition`**: `S₁ R₁ + S₂ R₂ = ι` on `E_c`;
* `ntPtdRad C hcap`: the radius of the ball of sections, `≤ ntRad C hcap`, on which `R₁ᵥ`
  maps into the ball of radius `qRegRad` of every component;
* `ntPtd_inputs`: inputs with the glue data `ntFiGlue` on every component of a centre whose
  main components carry the identity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Tuples and sums of sc-operators -/

section Tup

variable {ι : Type} [Fintype ι] {X Y : ScBanach} {E : ι → ScBanach}

/-- **The tuple `x ↦ (Rᵢ x)ᵢ`** of sc-operators `Rᵢ : X → Eᵢ`. -/
def ntPtdTup (R : ∀ i, ScOperator X (E i)) : ScOperator X (finPiSc E) where
  lvl m := ContinuousLinearMap.pi fun i => R i m
  incl_comm m x := funext fun i => (R i).incl_comm m x

lemma ntPtdTup_apply (R : ∀ i, ScOperator X (E i)) (m : ℕ) (x : X m) (i : ι) :
    ntPtdTup R m x i = R i m x := rfl

/-- **The tuple of sc⁺-operators.** -/
def ntPtdTupPlus (K : ∀ i, ScPlus X (E i)) : ScPlus X (finPiSc E) where
  lvl m := ContinuousLinearMap.pi fun i => K i m
  incl_comm m x := funext fun i => (K i).incl_comm m x

lemma ntPtdTupPlus_apply (K : ∀ i, ScPlus X (E i)) (m : ℕ) (x : X m) (i : ι) :
    (ntPtdTupPlus K).toScOperator m x i = (K i).toScOperator m x := rfl

/-- **The sum `y ↦ Σᵢ Sᵢ yᵢ`** of sc-operators `Sᵢ : Eᵢ → Y`. -/
def ntPtdSum (S : ∀ i, ScOperator (E i) Y) : ScOperator (finPiSc E) Y where
  lvl m := ∑ i, (S i m).comp (ntProjOp E i m)
  incl_comm m x := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (S i).incl_comm m (x i)

lemma ntPtdSum_apply (S : ∀ i, ScOperator (E i) Y) (m : ℕ) (y : (finPiSc E) m) :
    ntPtdSum S m y = ∑ i, S i m (y i) := by
  change (∑ i, (S i m).comp (ntProjOp E i m)) y = _
  rw [_root_.sum_apply]
  rfl

end Tup

/-! ## 2. The nonlinear model of a sphere -/

section Sphere

variable (L : LocalAddition E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable {L hu hA G δ h0 hmono} in
/-- **The nonlinear model of a sphere** from an input: `qF` on the ball of radius `qRegRad`,
Proposition 4.7 (`GWMemoir.nt_prop_4_7`) and Proposition 4.23 (1) (`NTMainInput.fred`). -/
def ntPtdModel {ι : ℕ} (I : NTMainInput L hu hA G δ h0 hmono ι) :
    PModel (S2Q.qSecSc hu hA δ h0 hmono) (S2Q.qFibSc jStd hu hA δ h0 hmono) where
  f := S2Q.qF jStd L hu hA G δ h0 hmono
  U := ball 0 (S2Q.qRegRad jStd L hu hA)
  hf := ntPtd_lacLvl_qF L hu hA G δ h0 hmono
  hU := isOpen_ball
  h47 := nt_prop_4_7 L hu hA G δ h0 hmono
  h423 _ hx hs := (I.fred hx hs).1

variable {L hu hA G δ h0 hmono} in
/-- The index of the linearization of the model of a sphere is the index of the input. -/
lemma ntPtdModel_index {ι : ℕ} (I : NTMainInput L hu hA G δ h0 hmono ι)
    {x : (S2Q.qSecSc hu hA δ h0 hmono) 1}
    (hx : x ∈ (S2Q.qSecSc hu hA δ h0 hmono).lvlSet (ntPtdModel I).U 1)
    (hs : x ∈ (S2Q.qSecSc hu hA δ h0 hmono).smoothLvl 1) :
    scIndex (derivOpAt ((ntPtdModel I).hf.isScSmooth (ntPtdModel I).hU) hx hs) = ι :=
  (I.fred hx hs).2

end Sphere

/-! ## 3. Family models on a smaller ball -/

section Mono

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-- **A family model on a smaller ball** of parameters. -/
def PFam.ntPtdMono {r : ℝ} (M : PFam V E F r) {r' : ℝ} (h : r' ≤ r) : PFam V E F r' where
  T := M.T
  hT p hp := M.hT p (hp.trans_le h)
  hTs := IsScSmooth.of_subset isScDomain_parU (fun p (hp : ‖p.1‖ < r') =>
    (show ‖p.1‖ < r from hp.trans_le h)) M.hTs
  hTc p₀ hp₀ m a g y z har := M.hTc p₀ (hp₀.trans_le h) m a g y z fun j => (har j).trans_le h

lemma PFam.ntPtdMono_T {r : ℝ} (M : PFam V E F r) {r' : ℝ} (h : r' ≤ r) :
    (M.ntPtdMono h).T = M.T := rfl

end Mono

/-! ## 4. The models and transfers of a tree chart -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

local notation "CA" v => ntCompAtlas (ntPart_hA C) (ntPart_hs0 C) hcap v
local notation "HD" v => ntCompAtlas_discsInCharts (ntPart_hA C) (ntPart_hs0 C) hcap v
  (ntPart_discsInCharts C)
local notation "SB" v => S2Q.qSecSc (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "FS" v => S2Q.qFibSc jStd (c.contMDiff_u v) (HD v) C.δ C.h0 C.hmono
local notation "R1" v => ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_isScSubspace_Eu C) (ntEu_le C)
local notation "S1" v => ntS₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C)
local notation "Q1" v => ntQ₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono
  (ntPart_discsInCharts C) (nt_formsDense C)
local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "VV" => Fin T.k → ℂ

/-- **The inputs of the components** of a tree chart, with the glue data `ntFiGlue` of the
section `ntFiQ`. -/
abbrev NTPtdInputs (ι : Fin (T.k + 1) → ℕ) : Type :=
  ∀ v, NTMainInput C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0 C.hmono (ι v)

/-- **Inputs exist** when the main components carry the identity: `ntMainId` (`ι = 6`) on a
main component, `ntMainConst` (`ι = 2`) on a ghost. -/
theorem ntPtd_inputs (hmain : ∀ v ∈ c.main, c.u v = ncMU) :
    ∃ ι : Fin (T.k + 1) → ℕ, Nonempty (NTPtdInputs C hcap ι) := by
  have h : ∀ v, ∃ i : ℕ, Nonempty (NTMainInput C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v)
      C.δ C.h0 C.hmono i) := fun v => by
    by_cases hv : v ∈ c.main
    · obtain ⟨I, -⟩ := nt_reg_input_id C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ C.h0
        C.hmono C.hδ0 (hmain v hv)
      exact ⟨6, ⟨I⟩⟩
    · obtain ⟨I, -⟩ := nt_reg_input_const C.L (c.contMDiff_u v) (HD v) (ntFiGlue C hcap v) C.δ
        C.h0 C.hmono C.hδ0 (pt 2) (c.u_ghost hv)
      exact ⟨2, ⟨I⟩⟩
  choose ι hι using h
  exact ⟨ι, ⟨fun v => (hι v).some⟩⟩

variable {C hcap} in
/-- **The nonlinear model of the tree chart**: the product over the components of the sections
`qF` of the spheres. -/
def ntPtdM₁ {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) :
    PModel (finPiSc fun v => SB v) (finPiSc fun v => FS v) :=
  PModel.pi fun v => ntPtdModel (I v)

lemma ntPtdM₁_f {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) (y : (finPiSc fun v => SB v) 0)
    (v : Fin (T.k + 1)) : (ntPtdM₁ I).f y v = ntFiQ C hcap v (y v) := rfl

/-- **The family model of the tree chart**: `a ↦ ∏ⱼ T⁽ʲ⁾_{aⱼ}` on `{‖a‖ < ntA0 C}`. -/
def ntPtdM₂ : PFam VV (finPiSc fun _ : Fin T.k => SC) (finPiSc fun _ : Fin T.k => FC) (ntA0 C) :=
  PFam.piProj (E := fun _ : Fin T.k => SC) (F := fun _ : Fin T.k => FC)
    fun j => (ntFiMod C j).M.ntPtdMono (ntA0_le C j)

lemma ntPtdM₂_T (a : VV) (n : ℕ) (y : (finPiSc fun _ : Fin T.k => SC) n) (j : Fin T.k) :
    (ntPtdM₂ C).T a n y j = (ntFiMod C j).M.T (a j) n (y j) := rfl

/-- `R₁ : x ↦ (R₁ᵥ x)ᵥ`. -/
def ntPtdR₁ : ScOperator (ntEuSc C) (finPiSc fun v => SB v) := ntPtdTup fun v => R1 v

/-- `S₁ : y ↦ Σᵥ S₁ᵥ yᵥ`. -/
def ntPtdS₁ : ScOperator (finPiSc fun v => SB v) (blocks C.A C.δ C.h0 C.hmono) :=
  ntPtdSum fun v => S1 v

/-- `Q₁ : w ↦ (Q₁ᵥ w)ᵥ`. -/
def ntPtdQ₁ : ScOperator (ntFib C) (finPiSc fun v => FS v) := ntPtdTup fun v => Q1 v

/-- `R₂ : x ↦ (R₂ⱼ x)ⱼ = (χ₄ⱼ Γ⁻¹ x)ⱼ`. -/
def ntPtdR₂ : ScOperator (ntEuSc C) (finPiSc fun _ : Fin T.k => SC) := ntPtdTup fun j => ntFiDn C j

/-- `S₂ : y ↦ Σⱼ S₂ⱼ yⱼ = Σⱼ χ₃ⱼ Γ yⱼ`. -/
def ntPtdS₂ : ScOperator (finPiSc fun _ : Fin T.k => SC) (blocks C.A C.δ C.h0 C.hmono) :=
  ntPtdSum fun j => ntS₂Sc C j

/-- `Q₂ : w ↦ (Q₂ⱼ w)ⱼ = (χ₄ⱼ Γ⁻¹ w)ⱼ`. -/
def ntPtdQ₂ : ScOperator (ntFib C) (finPiSc fun _ : Fin T.k => FC) := ntPtdTup fun j => ntRegQ₂ C j

variable {C hcap} in
/-- **`K₁ᵥ = D₁ᵥ R₁ᵥ − Q₁ᵥ D'`** as an sc⁺-operator (`GWMemoir.nt_raise₁`), `D₁ᵥ = (I v).D`. -/
def ntPtdK₁v {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) (v : Fin (T.k + 1)) :
    ScPlus (ntEuSc C) (FS v) :=
  p1ncrPlus _ (nt_raise₁ C hcap C.L ι (fun v => ntFiGlue C hcap v) I v)

variable {C hcap} in
lemma ntPtdK₁v_apply {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) (v : Fin (T.k + 1))
    (n : ℕ) (x : (ntEuSc C) n) :
    (ntPtdK₁v I v).toScOperator n x = (I v).D n ((R1 v) n x) - (Q1 v) n (ntD C n x) :=
  p1ncrPlus_toScOperator _ _ n x

variable {C hcap} in
/-- `K₁ = (K₁ᵥ)ᵥ`. -/
def ntPtdK₁ {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) :
    ScPlus (ntEuSc C) (finPiSc fun v => FS v) :=
  ntPtdTupPlus fun v => ntPtdK₁v I v

/-- **`K₂ⱼ = D R₂ⱼ − Q₂ⱼ D'`** as an sc⁺-operator (`GWMemoir.nt_raise₂`). -/
def ntPtdK₂j (j : Fin T.k) : ScPlus (ntEuSc C) FC :=
  p1ncrPlus _ (nt_raise₂ C j)

lemma ntPtdK₂j_apply (j : Fin T.k) (n : ℕ) (x : (ntEuSc C) n) :
    (ntPtdK₂j C j).toScOperator n x = ntRegNode C n (ntFiDn C j n x) - ntRegQ₂ C j n (ntD C n x) :=
  p1ncrPlus_toScOperator _ _ n x

/-- `K₂ = (K₂ⱼ)ⱼ`. -/
def ntPtdK₂ : ScPlus (ntEuSc C) (finPiSc fun _ : Fin T.k => FC) :=
  ntPtdTupPlus fun j => ntPtdK₂j C j

/-- **The partition of the identity** `S₁ R₁ + S₂ R₂ = ι` on `E_c`. -/
theorem ntPtd_partition (x : (ntEuSc C) 0) :
    ntPtdS₁ C hcap 0 (ntPtdR₁ C hcap 0 x) + ntPtdS₂ C 0 (ntPtdR₂ C 0 x) = ntIota C 0 x := by
  have h1 := ntPtdSum_apply (Y := blocks C.A C.δ C.h0 C.hmono) (fun v => S1 v) 0
    (ntPtdR₁ C hcap 0 x)
  have h2 := ntPtdSum_apply (fun j => ntS₂Sc C j) 0 (ntPtdR₂ C 0 x)
  exact (congrArg₂ (· + ·) h1 h2).trans (nt_reg_partition C hcap x)

/-! ## 5. The radius of the ball of sections -/

/-- The radius of the component `v`: the least of `ntFiRad` and `qRegRad / (‖R₁ᵥ‖ + 1)`. -/
def ntPtdRadV (v : Fin (T.k + 1)) : ℝ :=
  min (ntFiRad C hcap v) (S2Q.qRegRad jStd C.L (c.contMDiff_u v) (HD v) / (‖(R1 v) 0‖ + 1))

lemma ntPtdRadV_pos (v : Fin (T.k + 1)) : 0 < ntPtdRadV C hcap v :=
  lt_min (ntFiRad_pos C hcap v)
    (div_pos (S2Q.qRegRad_pos jStd C.L (c.contMDiff_u v) (HD v)) (by positivity))

/-- **The radius of the ball of sections**: the least of the radii of the components. -/
def ntPtdRad : ℝ := Finset.univ.inf' Finset.univ_nonempty (ntPtdRadV C hcap)

theorem ntPtdRad_pos : 0 < ntPtdRad C hcap :=
  (Finset.lt_inf'_iff _).2 fun v _ => ntPtdRadV_pos C hcap v

lemma ntPtdRad_le_V (v : Fin (T.k + 1)) : ntPtdRad C hcap ≤ ntPtdRadV C hcap v :=
  Finset.inf'_le _ (Finset.mem_univ v)

/-- **`ntPtdRad ≤ ntRad`**: on the ball, `f̃(0, x)` represents the section of the chart. -/
theorem ntPtdRad_le : ntPtdRad C hcap ≤ ntRad C hcap :=
  (Finset.le_inf'_iff _ _).2 fun v _ => (ntPtdRad_le_V C hcap v).trans (min_le_left _ _)

/-- On the ball of radius `ntPtdRad`, `R₁ᵥ x` lies in the ball of radius `qRegRad`. -/
lemma ntPtd_R₁_mem {x : (ntEuSc C) 0} (hx : ‖x‖ < ntPtdRad C hcap) (v : Fin (T.k + 1)) :
    (R1 v) 0 x ∈ ball (0 : (SB v) 0) (S2Q.qRegRad jStd C.L (c.contMDiff_u v) (HD v)) := by
  rw [mem_ball, dist_zero_right]
  have hx' : ‖x‖ < S2Q.qRegRad jStd C.L (c.contMDiff_u v) (HD v) / (‖(R1 v) 0‖ + 1) :=
    (hx.trans_le (ntPtdRad_le_V C hcap v)).trans_le (min_le_right _ _)
  have h1 := ((R1 v) 0).le_opNorm x
  have h2 : 0 < ‖(R1 v) 0‖ + 1 := by positivity
  rw [lt_div_iff₀ h2] at hx'
  have h4 : ‖(R1 v) 0‖ * ‖x‖ ≤ ‖x‖ * (‖(R1 v) 0‖ + 1) := by nlinarith [norm_nonneg x]
  exact h1.trans_lt (h4.trans_lt hx')

variable {C hcap} in
/-- On the ball of radius `ntPtdRad`, `R₁` maps into the domain of the nonlinear model. -/
lemma ntPtd_R₁_mem_U {ι : Fin (T.k + 1) → ℕ} (I : NTPtdInputs C hcap ι) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntPtdRad C hcap) : ntPtdR₁ C hcap 0 x ∈ (ntPtdM₁ I).U :=
  fun v _ => ntPtd_R₁_mem C hcap hx v

end Tree

end GWMemoir
