import GWMemoir.P1Inp1
import GWMemoir.P1Cls5
import GWMemoir.P1Cls8C

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the solutions of the smooth chart in the model,
the solution cover and the smooth family of the compactness input

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Remark 4.10 (compactness), for the polyfold of a family `D : P1GData2` with the data on the nodal
charts `N : P1GBNodal` and the bundle transitions `hT : P1GBTrans` (`GWMemoir.P1BunG4`).

The model of the bundle is `X_Ψ = Σ_i O_i` over the charts `Ψ_sm`, `N_{s,j}`, `T_j`, `C_{s,j}`
(`p1inpA`), and `F = ∂̄_J` vanishes at `(i, z)` exactly when `g_i(z) = 0` (`p1inp_zero_iff`).
Not every zero lies on the smooth chart: the centres of the ghost-bubble charts at `a = 0`
(a degree-`1` map on the main sphere and a constant ghost with two marked points) are zeros, with
two equal marked values.  The zeros with three distinct marked values are, under the normal forms
of the zeros, the classes of the points `(p, 0)` of `Ψ_sm`.

## Main results

* `p1inp_mor_eq_unit`, **`p1inp_card_isotropy`**: the isotropy groups of the model are trivial;
* **`p1inp_labelReflIso`**: the label of the family reflects isomorphisms;
* `p1inpConf`, **`p1inpObj`**: `obj y = (sm, (χ̂⁻¹ ∘ y, 0))`; `p1inp_obj_mem_zeros`,
  `p1inp_obj_ev`, `p1inp_obj_continuousOn`: four of the five fields of `P1SmFamily`, and
  **`p1inp_smFamily`**: `P1SmFamily` for `p1inpObj` from its fifth field `P1InpSmLoc`;
* `P1InpNF` (the hypothesis `hnf` of `p1cls_families_nf`: the normal forms of the zeros) and
  **`p1inp_solCover`**: `P1SolCover` for `p1inpObj` from `P1InpNF`;
* `p1inpThetaS`, `p1inpThetaS_continuousOn`, `p1inpThetaS_sol`: the smooth family `Θ_sm` of
  `P1CptFamilies`, and **`p1inp_cptFamilies`**: `P1CptFamilies` from the nodal families and
  `P1InpNF`;
* `p1inp_nf_sm`, `p1inp_nf_obj`: the condition of `P1InpNF` at the zeros `(sm, (p, ξ))` with
  `‖ξ‖ < p1SecRad` and at every `obj y`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The model -/

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'

variable {D In h322 N} in
/-- The Gromov–Witten bundle structure of the family. -/
abbrev p1inpS (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) :=
  gwStructure (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
    (p1gbCover D In h322 hT)

variable {D In h322 N} in
/-- The model `W_Ψ̄ → X_Ψ = Σ_i O_i` of the bundle. -/
abbrev p1inpA (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) := (p1inpS hT).A

local notation "SA" => p1inpA hT

theorem p1inp_zero_iff (x : (SA).Obj) :
    dbarFunctor (FB) (H39) (IV) (HD) (CV) x = fiberZero (SA).P x ↔
      p1gbAllG N x.1.down x.2 = 0 :=
  mb_dbarFunctor_eq_zero_iff (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
    (p1gb_memS D In h322) hT.choose_spec.1 (p1gbLabel D) (p1gbAllG N) hT.choose_spec.2
    (C0).hz0 (C0).hz1 k' δ' x


/-- **An element of a transition set of the model is determined by its source** (the charts
have trivial groups, `t4g_trans_eq_of_src`). -/
theorem p1inp_trans_eq {i j : (CV).ι}
    (a b : (gwPolyfoldConstruction (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _)).Tr
        ((ofProposition_3_39 (FB) (H39)).modelBase (CV).Ψ i)
        ((ofProposition_3_39 (FB) (H39)).modelBase (CV).Ψ j)) (h : a.src = b.src) : a = b := by
  have : Subsingleton (p1g2Psi D j.down).G := p1g2_hG D _
  exact t4g_trans_eq_of_src (Φ := p1g2Psi D i.down) (Φ' := p1g2Psi D j.down) h

/-- **A morphism of the model between two points of one summand is a unit.** -/
theorem p1inp_mor_eq_unit (σ : (SA).Mor) (h : ((SA).X.src σ).1 = ((SA).X.tgt σ).1) :
    σ = (SA).X.unit ((SA).X.src σ) := by
  obtain ⟨⟨i, j⟩, a⟩ := σ
  change i = j at h
  subst h
  change (⟨(i, i), a⟩ : (SA).Mor) = ⟨(i, i), GroupoidStr.TransitionSet.unit a.src⟩
  congr 1
  exact p1inp_trans_eq D In h322 N hT _ _ rfl

/-- **The isotropy groups of the model are trivial.** -/
theorem p1inp_card_isotropy (y : (SA).Obj) : Nat.card ((SA).X.Isotropy y) = 1 := by
  have : Subsingleton ((SA).X.Isotropy y) := ⟨fun g h => GroupoidStr.Isotropy.ext (by
    have hg := p1inp_mor_eq_unit D In h322 N hT g.val (by rw [g.src_val, g.tgt_val])
    have hh := p1inp_mor_eq_unit D In h322 N hT h.val (by rw [h.src_val, h.tgt_val])
    rw [hg, hh, g.src_val, h.src_val])⟩
  have : Nonempty ((SA).X.Isotropy y) := ⟨1⟩
  exact Nat.card_unique

end Model

/-! ## 2. The label reflects isomorphisms -/

/-- **The label `L(α) = α` of the family reflects isomorphisms**: `p1g2Cat D` is a full
subcategory of the stable maps. -/
theorem p1inp_labelReflIso {nN nT nC : ℕ} (D : P1GData2 nN nT nC) :
    P1LabelReflIso (p1gbLabel D) := by
  rintro a b ⟨f⟩
  exact ⟨⟨⟨a.1, b.1, f⟩, a.2, b.2⟩, rfl, rfl⟩

/-! ## 3. The family of solutions on the smooth chart -/

section Conf

/-- **The configuration `χ̂⁻¹ ∘ y`** of a triple `y` of points of `E2`, when it is a triple of
distinct points (`p1Std` otherwise). -/
def p1inpConf (y : Fin 3 → E2) : p1Conf3 := by
  classical
  exact if h : (t4fChi.symm (y 0), t4fChi.symm (y 1), t4fChi.symm (y 2)) ∈ p1Conf3 then ⟨_, h⟩
    else p1Std

lemma p1inp_chi_symm_injective : Injective t4fChi.symm := fun a b h =>
  t4fChi.symm.injOn (by change a ∈ t4fChi.target; rw [t4fChi_target]; exact mem_univ _)
    (by change b ∈ t4fChi.target; rw [t4fChi_target]; exact mem_univ _) h

/-- The triples `y` with `χ̂⁻¹ ∘ y` a triple of distinct points: those of distinct points. -/
lemma p1inp_mem_conf_iff (y : Fin 3 → E2) :
    (t4fChi.symm (y 0), t4fChi.symm (y 1), t4fChi.symm (y 2)) ∈ p1Conf3 ↔ Injective y := by
  constructor
  · rintro ⟨h01, h02, h12⟩ a b hab
    by_contra hne
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hy
    have hne : ∀ a b : Fin 3, a ≠ b → t4fChi.symm (y a) ≠ t4fChi.symm (y b) :=
      fun a b hab h => hab (hy (p1inp_chi_symm_injective h))
    exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide)⟩

lemma p1inpConf_of_inj {y : Fin 3 → E2} (hy : Injective y) :
    p1inpConf y = ⟨_, (p1inp_mem_conf_iff y).2 hy⟩ := by
  unfold p1inpConf
  rw [dif_pos ((p1inp_mem_conf_iff y).2 hy)]

lemma p1inpConf_pt {y : Fin 3 → E2} (hy : Injective y) :
    p1Pt (p1inpConf y) = fun i => t4fChi.symm (y i) := by
  rw [p1inpConf_of_inj hy]
  funext i
  fin_cases i <;> rfl

/-- `y ↦ χ̂⁻¹ ∘ y` is continuous on the triples of distinct points. -/
lemma p1inp_continuous_chi_symm : Continuous t4fChi.symm :=
  continuousOn_univ.1 (by
    have h := t4fChi.symm.continuousOn
    change ContinuousOn _ t4fChi.target at h
    rwa [t4fChi_target] at h)

/-- `y ↦ χ̂⁻¹ ∘ y` is continuous on the triples of distinct points. -/
lemma p1inpConf_continuousOn : ContinuousOn p1inpConf {y | Injective y} := by
  have hc := p1inp_continuous_chi_symm
  rw [continuousOn_iff_continuous_domRestrict]
  have e : {y | Injective y}.domRestrict p1inpConf =
      fun y => ⟨(t4fChi.symm (y.1 0), t4fChi.symm (y.1 1), t4fChi.symm (y.1 2)),
        (p1inp_mem_conf_iff y.1).2 y.2⟩ := by
    funext y
    exact p1inpConf_of_inj y.2
  rw [e]
  refine Continuous.subtype_mk ?_ _
  have h : ∀ i : Fin 3, Continuous fun y : {y : Fin 3 → E2 | Injective y} => t4fChi.symm (y.1 i) :=
    fun i => hc.comp ((continuous_apply i).comp continuous_subtype_val)
  exact (h 0).prodMk ((h 1).prodMk (h 2))

end Conf

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)

/-- The point `(p, 0)` of the smooth chart `Ψ_sm`. -/
def p1inpSm (p : p1Conf3) : (p1g2Psi D .sm).O := (p, (p1gbPt D .sm).2)

/-- **The family of solutions on the smooth chart**: `obj y = (sm, (χ̂⁻¹ ∘ y, 0))` in the model
`X_Ψ = Σ_i O_i`. -/
def p1inpObj (y : Fin 3 → E2) : (SA).Obj :=
  ⟨ULift.up .sm, p1inpSm D (p1inpConf y)⟩

/-- **`Ψ_sm(p, 0) = (sphere3, M_p)`** is `J`-holomorphic. -/
theorem p1inp_sm_dbar (p : p1Conf3) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 .sm).obj (p1inpSm D p))).dbar jStd = 0 :=
  funext (p1cls_sm_chart_hyps D.hAs D.δs D.h0s D.hmonos p D.d).2

/-- **`(p, 0)` is a zero of the section of `Ψ_sm`.** -/
theorem p1inp_sm_zero (p : p1Conf3) : p1gbGsm D In h322 (p1inpSm D p) = 0 :=
  p1gb_hz0_sm D In h322 _ (p1inp_sm_dbar D In h322 p)

/-- **`obj y` is a zero of `∂̄_J` in the model.** -/
theorem p1inp_obj_mem_zeros (y : Fin 3 → E2) : p1inpObj D In h322 N hT y ∈ ZS :=
  (p1inp_zero_iff D In h322 N hT k' δ' _).2 (p1inp_sm_zero D In h322 _)

/-- **The marked values of an object `(sm, (p, ξ))` of the model are `p`.** -/
theorem p1inp_ev_sm (z : (p1g2Psi D .sm).O) :
    (p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
      (⟨ULift.up .sm, z⟩ : (SA).Obj)).down = p1Pt z.1 :=
  funext (p1g2_sm_ev D z)

/-- **`ev(obj y) = χ̂⁻¹ ∘ y`** for `y` a triple of distinct points. -/
theorem p1inp_obj_ev {y : Fin 3 → E2} (hy : Injective y) :
    (p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)
      (p1inpObj D In h322 N hT y)).down = fun i => t4fChi.symm (y i) :=
  (p1inp_ev_sm D In h322 N hT _).trans (p1inpConf_pt hy)

/-- **`y ↦ |obj y|` is continuous** on the triples of distinct points. -/
theorem p1inp_obj_continuousOn :
    ContinuousOn (fun y => (SA).X.π (p1inpObj D In h322 N hT y)) {y | Injective y} := by
  have h1 : Continuous fun p : p1Conf3 => (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) :=
    continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)
  exact ((SA).X.continuous_π.comp h1).comp_continuousOn p1inpConf_continuousOn

end Family

/-! ## 4. The solution cover from the normal forms -/

section Sol

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- **The normal forms of the zeros** (the hypothesis `hnf` of `p1cls_families_nf`): the label of
every zero of `∂̄_J` in the model is in a normal form off the small diagonal (`P1ClsNF`: smooth,
or a ghost bubble) or over it (`P1ClsDNF`). -/
def P1InpNF : Prop :=
  ∀ x ∈ ZS, P1ClsNF (LB x) ∨ P1ClsDNF (LB x)

/-- `Ψ_sm(p, 0)` is in the smooth normal form with `p`. -/
theorem p1inp_sm_nf (p : p1Conf3) :
    P1ClsSmNF ((p1g2Psi D .sm).obj (p1inpSm D p)).1 p := by
  change P1ClsSmNF (p1SmStableMap D.hAs D.δs D.h0s D.hmonos p 0
    (p1SmStableMap_hyp D.hAs D.δs D.h0s D.hmonos) D.d) p
  rw [p1SmStableMap_zero]
  exact p1cls_smNF_mob p D.d

lemma p1inp_ghost_ne (s : Fin 3) : p1NGhost s 0 ≠ p1NGhost s 1 := by
  revert s; decide

/-- **The solutions with three distinct marked values are the `obj y`** (`P1SolCover`), from the
normal forms of the zeros: a zero with distinct marked values is in neither the normal form over
the small diagonal nor the ghost-bubble normal form (two of its values agree), so it is in the
smooth normal form with `p` its triple of values, isomorphic to `Ψ_sm(p, 0) = obj (χ̂ ∘ p)`, and
the label reflects isomorphisms (`p1inp_labelReflIso`). -/
theorem p1inp_solCover (hnf : P1InpNF D In h322 N hT k' δ') :
    P1SolCover (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
      (p1inpObj D In h322 N hT) := by
  intro x hx hinj hsrc
  set v := (p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) x).down with hv
  have hval : ∀ i, (LB x).u ((LB x).dom.marked i) = v i := fun _ => rfl
  rcases hnf x hx with (⟨p, hp⟩ | ⟨s, c, hc⟩) | hd
  · -- the smooth normal form
    have hpv : ∀ i, p1Pt p i = v i := fun i => by
      rw [← hval, ← p1cls_V_objEv]; exact (p1cls_smNF_val hp i).symm
    set y : Fin 3 → E2 := fun i => t4fChi (v i) with hy
    have hyinj : Injective y := fun a b hab =>
      hinj (t4fChi.injOn (hsrc a) (hsrc b) hab)
    have hconf : p1inpConf y = p := by
      apply Subtype.ext
      have e := p1inpConf_pt hyinj
      have e' : ∀ i, p1Pt (p1inpConf y) i = p1Pt p i := fun i => by
        rw [e, hpv]; exact t4fChi.left_inv (hsrc i)
      exact Prod.ext (e' 0) (Prod.ext (e' 1) (e' 2))
    refine ⟨y, hyinj, p1cls_pi_eq_of_iso (p1inp_labelReflIso D) ?_⟩
    change Nonempty (((p1g2Psi D .sm).obj (p1inpSm D (p1inpConf y))).1.Iso (LB x))
    rw [hconf]
    exact p1cls_iso_sm (p1inp_sm_nf D p) hp
  · -- the ghost-bubble normal form: two equal values
    exfalso
    obtain ⟨-, hg⟩ := p1cls_NNF_val hc
    have e : v (p1NGhost s 0) = v (p1NGhost s 1) := by
      have h0 := hg 0
      have h1 := hg 1
      rw [p1cls_V_objEv] at h0 h1
      exact h0.trans h1.symm
    exact p1inp_ghost_ne s (hinj e)
  · -- over the small diagonal
    exfalso
    obtain ⟨h1, -⟩ := p1cls_DNF_diag hd
    exact absurd (hinj h1) (by decide)

end Sol

/-! ## 5. The smooth family of the compactness input -/

section Cpt

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)
local notation "EVc" => p1cmEv (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV)

/-- **The smooth family `Θ_sm`**: `p ↦ |(sm, (p, 0))|` on `Conf₃` (`|(sm, (e₀, e₁, e₂), 0)|`
off `Conf₃`). -/
def p1inpThetaS (p : S2 × S2 × S2) : (SA).X.OrbitSpace := by
  classical
  exact if h : p ∈ (p1Conf3 : Set (S2 × S2 × S2)) then
    (SA).X.π ⟨ULift.up .sm, p1inpSm D ⟨p, h⟩⟩ else (SA).X.π ⟨ULift.up .sm, p1inpSm D p1Std⟩

lemma p1inpThetaS_of_mem {p : S2 × S2 × S2} (h : p ∈ (p1Conf3 : Set (S2 × S2 × S2))) :
    p1inpThetaS D In h322 N hT p = (SA).X.π ⟨ULift.up .sm, p1inpSm D ⟨p, h⟩⟩ := by
  unfold p1inpThetaS
  rw [dif_pos h]

/-- **`Θ_sm` is continuous on `Conf₃`.** -/
theorem p1inpThetaS_continuousOn :
    ContinuousOn (p1inpThetaS D In h322 N hT) (p1Conf3 : Set (S2 × S2 × S2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (p1Conf3 : Set (S2 × S2 × S2)).domRestrict (p1inpThetaS D In h322 N hT) =
      fun p => (SA).X.π ⟨ULift.up .sm, p1inpSm D p⟩ := by
    funext p
    exact p1inpThetaS_of_mem D In h322 N hT p.2
  rw [e]
  have h1 : Continuous fun p : p1Conf3 => (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) :=
    continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)
  exact (SA).X.continuous_π.comp h1

/-- **The field `sol_s` of `P1CptFamilies`**: over every `p ∈ Conf₃` the zero `(sm, (p, 0))`
has the class `Θ_sm(p)` and the marked values `p`. -/
theorem p1inpThetaS_sol (p : S2 × S2 × S2) (hp : p ∈ (p1Conf3 : Set (S2 × S2 × S2))) :
    ∃ x ∈ ZS, (SA).X.π x = p1inpThetaS D In h322 N hT p ∧ EVc x = p := by
  refine ⟨⟨ULift.up .sm, p1inpSm D ⟨p, hp⟩⟩,
    (p1inp_zero_iff D In h322 N hT k' δ' _).2 (p1inp_sm_zero D In h322 _),
    (p1inpThetaS_of_mem D In h322 N hT hp).symm, ?_⟩
  have e := p1inp_ev_sm D In h322 N hT (p1inpSm D ⟨p, hp⟩)
  change ((p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) _).down 0,
    (p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) _).down 1,
    (p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) _).down 2) = p
  rw [e]
  rfl

/-- **`P1CptFamilies` from the nodal families and the normal forms** (`p1cls_families_nf`): the
smooth family `Θ_sm` with its continuity and solution fields is `p1inpThetaS`, and the label
reflects isomorphisms (`p1inp_labelReflIso`); the ghost-bubble, `D₁₂₃` and corner families with
their continuity and solution fields, the normal forms of `Θ_T(q, 0, κ)` and `Θ_C(q, 0, a₂)`, and
the normal forms of the zeros are the remaining hypotheses. -/
def p1inp_cptFamilies
    (Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (SA).X.OrbitSpace)
    (Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (SA).X.OrbitSpace)
    (cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z})
    (cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z})
    (cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z})
    (sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ ZS, (SA).X.π x = Θn s m z ∧
        p1cptNP s (EVc x) = p1cmNTrip m z)
    (sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ ZS, (SA).X.π x = Θt i j l z ∧
        EVc x = p1cmTCfg i j l z)
    (sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ ZS, (SA).X.π x = Θc m i j z ∧
        p1cptCP m (EVc x) = p1cmCTrip i j z)
    (hTn : ∀ (i j : Fin 3) (l : ℂ) (q : S2) (κ : ℂ) (hz : P1cmTDom i j l (q, 0, κ)),
      ∃ y : (SA).Obj, (SA).X.π y = Θt i j l (q, 0, κ) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsTNF (LB y) l κ hz.2.2 b)
    (hCn : ∀ (m i j : Fin 3) (q : S2) (a₂ : ℂ), P1cmCDom i j (q, 0, a₂) →
      ∃ y : (SA).Obj, (SA).X.π y = Θc m i j (q, 0, a₂) ∧
        ∃ b : p1Conf3, p1Pt b 2 = q ∧ P1ClsC0NF (LB y) m a₂ b)
    (hnf : P1InpNF D In h322 N hT k' δ') :
    P1CptFamilies (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) :=
  p1cls_families_nf (p1inpThetaS D In h322 N hT) Θn Θt Θc
    (p1inpThetaS_continuousOn D In h322 N hT) cont_n cont_t cont_c
    (p1inpThetaS_sol D In h322 N hT k' δ') sol_n sol_t sol_c (p1inp_labelReflIso D) hTn hCn hnf

end Cpt

/-! ## 6. `P1SmFamily` from its local part -/

section SmFamily

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "SS" => p1inpS hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "EV" => p1inp_evaluation D In h322

/-- **The local part of `P1SmFamily` for the family `p1inpObj`** (its fifth field): near every
`obj y₀`, `y₀` a triple of distinct points, the zeros are the `obj p` with `|p − y₀| < r`, and the
sheet has graph charts reading `T(ev)` as `(Dχ̂³)⁻¹ B` (`P1SmChartAt`). -/
def P1InpSmLoc : Prop :=
  ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
    ∃ W₀ : Set (SA).Obj, IsOpen W₀ ∧ p1inpObj D In h322 N hT y₀ ∈ W₀ ∧
      (∀ y ∈ ZS ∩ W₀, ∃ p ∈ Metric.ball y₀ r, p1inpObj D In h322 N hT p = y) ∧
      P1SmChartAt (SS) (p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D)
          (CV) (EV))
        (dbarFunctor (FB) (H39) (IV) (HD) (CV)) (zeroMultisection (SA)) (ZS)
        (p1inpObj D In h322 N hT) y₀ r W₀

/-- **`P1SmFamily` for `p1inpObj` from its local part**: the zeros, the trivial isotropy, the
marked values `χ̂⁻¹ ∘ y` and the continuity of `y ↦ |obj y|` are proved here. -/
theorem p1inp_smFamily (hloc : P1InpSmLoc D In h322 N hT k' δ') :
    P1SmFamily (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) (EV)
      (p1inpObj D In h322 N hT) :=
  ⟨fun y _ => p1inp_obj_mem_zeros D In h322 N hT k' δ' y,
    fun _ _ => p1inp_card_isotropy D In h322 N hT _,
    fun _ hy => p1inp_obj_ev D In h322 N hT hy,
    p1inp_obj_continuousOn D In h322 N hT, hloc⟩

end SmFamily

/-! ## 7. The normal forms on the smooth summand -/

section NFSm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "SA" => p1inpA hT
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- **The condition of `P1InpNF` on the smooth summand near the zero section**: a zero
`(sm, (p, ξ))` of the model with `‖ξ‖ < p1SecRad` is in the smooth normal form with `p`
(`p1gb_hz1_sm`, `p1cls_sm_chart`). -/
theorem p1inp_nf_sm (z : (p1g2Psi D .sm).O) (hz : (⟨ULift.up .sm, z⟩ : (SA).Obj) ∈ ZS)
    (hξ : ‖z.2.down.1‖ < p1SecRad D.As) :
    P1ClsSmNF (LB ⟨ULift.up .sm, z⟩) z.1 := by
  have hg : p1gbGsm D In h322 z = 0 := (p1inp_zero_iff D In h322 N hT k' δ' _).1 hz
  have hd := p1gb_hz1_sm D In h322 z hg
  exact (p1cls_sm_chart D.hAs D.δs D.h0s D.hmonos z.1 z.2.down.1
    (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le z.2.down) hξ D.d (congrFun hd)).2

/-- **The condition of `P1InpNF` holds at every `obj y`.** -/
theorem p1inp_nf_obj (y : Fin 3 → E2) :
    P1ClsNF (LB (p1inpObj D In h322 N hT y)) :=
  Or.inl ⟨_, p1inp_sm_nf D (p1inpConf y)⟩

end NFSm

end GWMemoir
