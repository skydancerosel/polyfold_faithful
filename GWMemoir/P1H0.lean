import GWMemoir.S2BlkSc
import GWMemoir.S2FrSecIso
import GWMemoir.CokernelSphere

/-!
# The sections vanishing at `e₀, e₁, e₂`: the sc-subspace `H₀`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`E_u` of the sections of `u*TQ` of class `(3, δ₀)` with prescribed values at the marked points,
"a closed subspace of finite codimension", p. 68) and (4.2) (p. 102), for Theorem 1.12 (p. 9) with
genus `0`, three marked points and `Q = ℙ¹ = S²`, at the centre `u = id` of `sphere3`
(`ncMU`).  The section space `H^{3,δ₀}_c(S², u*TS²)` is `s2SecSc` (`GWMemoir.S2BlkSc`), for an
atlas `A` whose discs lie in the charts of `S²`.  The global smooth chart of the Möbius stratum
is `(p, ξ) ↦ M_p ∘ ex_id(ξ)` with `ξ ∈ H₀`, where

  `H₀ = {ξ ∈ H^{3,δ₀}_c(S², u*TS²) | ξ(e₀) = ξ(e₁) = ξ(e₂) = 0}`.

## Evaluation at a point

Without nodes every element `x` of the section space represents a continuous section `ξ`
(`s2_exists_rep`).  The disc sup bound `s2_sup_bound` (`H³ ⊂ C⁰` in the disc coordinates) gives
`‖ξ(y)‖ ≤ C_y ‖x‖` at each point `y` (`p1h0_norm_le`), so `ξ` is determined by `x`
(`p1h0_rep_eq`) and `x ↦ ξ(y)` is a continuous linear map (`p1H0Ev y`).

## The sc-subspace

`p1h0_isScSubspace_ker`: for any sc-Banach space `E` and any continuous linear map `T : E₀ → F`
into a finite-dimensional space, `ker T` is an sc-subspace (closed, with `E_∞ ∩ ker T` dense in
`E_m ∩ ker T` on every level).  The proof corrects an approximating sequence of smooth points by
a right inverse of `T` on the finite-dimensional space `T(E_∞)`; no interpolation of sections is
needed.  Applied to `ev = (ev_{e₀}, ev_{e₁}, ev_{e₂})` this gives `H₀` (`p1H0`).

## Codimension `6`

`p1H0Right c` (`c ∈ (ℝ²)³`) is the section `y ↦ Ψ(y)⁻¹ ∑ᵢ yᵢ Ψ(eᵢ) cᵢ`, with
`Ψ : TS² → ker P₂ ⊂ S² × ℂ²` the bundle map of `GWMemoir.S2FrPsi` and `y = (y₀, y₁, y₂) ∈ ℝ³`;
its value at `eᵢ` is `cᵢ` (`p1H0Ev_right`).  So `ev` is onto `(ℝ²)³`, `H₀` has codimension `6`,
and it has a closed complement of dimension `6` (`p1h0_compl`).

## Main results

* **`p1h0_isScSubspace_ker`**: the kernel of a continuous linear map into a finite-dimensional
  space is an sc-subspace;
* `p1h0_norm_le`, **`p1h0_rep_eq`**: the pointwise bound and the uniqueness of the continuous
  representative; `p1H0Sec x`, `p1H0Sec_spec`, `p1H0Sec_eq`;
* **`p1H0Ev y`**, `p1H0Ev_apply`, `p1h0_norm_ev_le`: the evaluation `x ↦ ξ(y)` as a continuous
  linear map; **`p1H0EvL`**: `ev = (ev_{e₀}, ev_{e₁}, ev_{e₂})` into `Fin 3 → ℝ²`;
* **`p1H0Sub`** `= ker ev`, `mem_p1H0Sub_iff`, **`p1h0_isScSubspace`**, **`p1H0`** `: ScBanach`
  (`H₀` with the induced sc-structure);
* **`p1H0Ev_right`**, **`p1H0EvL_surjective`**: `ev` is onto;
  **`p1h0_finrank_quotient`**: `dim (H^{3,δ₀}_c / H₀) = 6`;
  **`p1h0_compl`**: a closed complement `V` of `H₀` with `dim V = 6` on which `ev` is an
  isomorphism.

The complement used here is spanned by the sections `p1H0Right c`; the complement by the
holomorphic vector fields (the infinitesimal Möbius transformations) is not constructed in this
file: it needs the sections `y ↦ ∂_p M_p(y)|_{p = (e₀, e₁, e₂)}` as elements of `s2SecSc` (their
blocks, through `Ψ` and `smoothBlocks` as for `p1H0Right`) and their holomorphy.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Kernels of finite-rank maps are sc-subspaces -/

/-- **The kernel of a continuous linear map `T : E₀ → F` into a finite-dimensional space is an
sc-subspace** of the sc-Banach space `E`. -/
theorem p1h0_isScSubspace_ker (E : ScBanach) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (T : E 0 →L[ℝ] F) :
    E.IsScSubspace (LinearMap.ker (T : E 0 →ₗ[ℝ] F)) := by
  refine ⟨T.isClosed_ker, fun m x hx => ?_⟩
  set Tm : E m →L[ℝ] F := T.comp (E.toBase m) with hTm
  set S : Submodule ℝ (E m) := E.smooth.comap (E.toBase m : E m →ₗ[ℝ] E 0) with hS
  have hSset : (S : Set (E m)) = E.smoothLvl m := rfl
  set W : Submodule ℝ F := S.map (Tm : E m →ₗ[ℝ] F) with hW
  have hWc : IsClosed (W : Set F) := W.closed_of_finiteDimensional
  have hTW : ∀ y : E m, Tm y ∈ W := by
    intro y
    have hy : y ∈ closure (S : Set (E m)) := by rw [hSset]; exact (E.dense_smooth m) y
    have hmt : MapsTo Tm (S : Set (E m)) (W : Set F) := fun z hz => ⟨z, hz, rfl⟩
    exact hWc.closure_subset (map_mem_closure Tm.continuous hy hmt)
  set f : S →ₗ[ℝ] W := ((Tm : E m →ₗ[ℝ] F).domRestrict S).codRestrict W
    (fun z => ⟨z.1, z.2, rfl⟩) with hf
  have hfs : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, z, hz, rfl⟩ -
    exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hfs
  have hgc : Continuous g := LinearMap.continuous_of_finiteDimensional g
  set P : E m → E m := fun y => y - ((g ⟨Tm y, hTW y⟩ : S) : E m) with hP
  have hPc : Continuous P :=
    continuous_id.sub (continuous_subtype_val.comp (hgc.comp (Tm.continuous.subtype_mk _)))
  have hx0 : Tm x = 0 := hx
  have hPx : P x = x := by
    have e : (⟨Tm x, hTW x⟩ : W) = 0 := Subtype.ext hx0
    simp only [hP, e, map_zero, ZeroMemClass.coe_zero, sub_zero]
  have hmaps : MapsTo P (S : Set (E m))
      ((E.levelSub (LinearMap.ker (T : E 0 →ₗ[ℝ] F)) m : Set (E m)) ∩ E.smoothLvl m) := by
    intro y hy
    have hgy : f (g ⟨Tm y, hTW y⟩) = ⟨Tm y, hTW y⟩ := congrArg (fun L => L ⟨Tm y, hTW y⟩) hg
    have hgy' : Tm ((g ⟨Tm y, hTW y⟩ : S) : E m) = Tm y := congrArg Subtype.val hgy
    refine ⟨?_, ?_⟩
    · change T (E.toBase m (P y)) = 0
      change Tm (P y) = 0
      simp only [hP, map_sub, hgy', sub_self]
    · rw [← hSset]
      exact S.sub_mem hy (g ⟨Tm y, hTW y⟩).2
  have hxS : x ∈ closure (S : Set (E m)) := by rw [hSset]; exact (E.dense_smooth m) x
  have := map_mem_closure hPc hxS hmaps
  rwa [hPx] at this

/-! ## 2. Evaluation at a point -/

section Eval

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (A) in
/-- **The pointwise bound**: at each `y ∈ S²` there is `C` with `‖ξ(y)‖ ≤ C ‖v‖` for every
continuous section `ξ` represented by `v`. -/
theorem p1h0_norm_le (y : S2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Section E2 sphere3)
    (v : (blocks A δ h0 hmono) 0), IsContSection ncMU η → IsRep η v → ‖η y‖ ≤ C * ‖v‖ := by
  rcases A.cover y with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  set T := tangentCoordChange 𝓘(ℝ, E2) (ncMU (A.center j)) (ncMU y) (ncMU y)
  refine ⟨‖T‖ * s2SupK A, mul_nonneg (norm_nonneg _) (s2SupK_nonneg A), fun η v hc hr => ?_⟩
  have hqK : q ∈ KP := by
    show q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 3 / 16
    linarith
  have hb := s2_sup_bound hc hr j hqK
  have hyj : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center j))).source := by
    rw [hyq]; exact discPt_mem_source sphere3_chartsOnto _ _ _
  have hsj : s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q) =
      tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU (A.center j)) (ncMU y) (η y) := by
    rw [hyq]; rfl
  have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := ncMU y)
    (x := ncMU (A.center j)) (y := ncMU y) (z := ncMU y) (v := η y)
    ⟨⟨mem_extChartAt_source _, hyj⟩, mem_extChartAt_source _⟩
  rw [tangentCoordChange_self (mem_extChartAt_source _)] at hcomp
  have e : η y = T (s2C (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
    rw [hsj]; exact hcomp.symm
  rw [e, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- **The continuous representative is unique**: two continuous sections represented by the same
blocks are equal. -/
theorem p1h0_rep_eq {η η' : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection ncMU η) (hr : IsRep η v) (hc' : IsContSection ncMU η')
    (hr' : IsRep η' v) : η = η' := by
  funext y
  obtain ⟨C, -, hC⟩ := p1h0_norm_le A δ h0 hmono y
  have e1 : η - η' = η + (-1 : ℝ) • η' := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : v + (-1 : ℝ) • v = 0 := by rw [neg_one_smul, add_neg_cancel]
  have hrd : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (η - η') 0 := by
    rw [e1, ← e2]; exact hr.add (hr'.smul (-1))
  have hcd : IsContSection (X := sphere3) ncMU (η - η') := by
    rw [e1]; exact hc.add (hc'.smul (-1))
  have h := hC _ 0 hcd hrd
  rw [norm_zero, mul_zero] at h
  have h' : (η - η') y = 0 := norm_le_zero_iff.1 h
  rw [Pi.sub_apply, sub_eq_zero] at h'
  exact h'

/-- The continuous section represented by `x` (`s2_exists_rep`). -/
def p1H0Sec (x : (s2SecSc hA δ h0 hmono) 0) : Section E2 sphere3 :=
  (s2_exists_rep hA δ h0 hmono x).choose

lemma p1H0Sec_spec (x : (s2SecSc hA δ h0 hmono) 0) :
    IsContSection ncMU (p1H0Sec hA δ h0 hmono x) ∧ IsRep (p1H0Sec hA δ h0 hmono x) x.1 :=
  (s2_exists_rep hA δ h0 hmono x).choose_spec

/-- `p1H0Sec x` is the continuous section represented by `x`. -/
lemma p1H0Sec_eq {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) : p1H0Sec hA δ h0 hmono x = η :=
  p1h0_rep_eq δ h0 hmono (p1H0Sec_spec hA δ h0 hmono x).1 (p1H0Sec_spec hA δ h0 hmono x).2 hc hr

lemma p1H0Sec_add (x x' : (s2SecSc hA δ h0 hmono) 0) :
    p1H0Sec hA δ h0 hmono (x + x') = p1H0Sec hA δ h0 hmono x + p1H0Sec hA δ h0 hmono x' := by
  have h := p1H0Sec_spec hA δ h0 hmono x
  have h' := p1H0Sec_spec hA δ h0 hmono x'
  exact p1H0Sec_eq hA δ h0 hmono (h.1.add h'.1) (h.2.add h'.2)

lemma p1H0Sec_smul (c : ℝ) (x : (s2SecSc hA δ h0 hmono) 0) :
    p1H0Sec hA δ h0 hmono (c • x) = c • p1H0Sec hA δ h0 hmono x := by
  have h := p1H0Sec_spec hA δ h0 hmono x
  exact p1H0Sec_eq hA δ h0 hmono (h.1.smul c) (h.2.smul c)

/-- **Evaluation at `y`**: `x ↦ ξ(y)`, `ξ` the continuous section represented by `x`. -/
def p1H0Ev (y : S2) : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] E2 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x => p1H0Sec hA δ h0 hmono x y
      map_add' := fun x x' => by rw [p1H0Sec_add]; rfl
      map_smul' := fun c x => by rw [p1H0Sec_smul]; rfl }
    (by
      obtain ⟨C, -, hC⟩ := p1h0_norm_le A δ h0 hmono y
      exact ⟨C, fun x => hC _ _ (p1H0Sec_spec hA δ h0 hmono x).1
        (p1H0Sec_spec hA δ h0 hmono x).2⟩)

lemma p1H0Ev_apply (y : S2) (x : (s2SecSc hA δ h0 hmono) 0) :
    p1H0Ev hA δ h0 hmono y x = p1H0Sec hA δ h0 hmono x y := rfl

/-- The value at `y` of any continuous section represented by `x`. -/
lemma p1H0Ev_eq {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) (y : S2) :
    p1H0Ev hA δ h0 hmono y x = η y := by
  rw [p1H0Ev_apply, p1H0Sec_eq hA δ h0 hmono hc hr]

/-- `‖ξ(y)‖ ≤ C ‖x‖`. -/
theorem p1h0_norm_ev_le (y : S2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : (s2SecSc hA δ h0 hmono) 0,
    ‖p1H0Ev hA δ h0 hmono y x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := p1h0_norm_le A δ h0 hmono y
  exact ⟨C, hC0, fun x => hC _ _ (p1H0Sec_spec hA δ h0 hmono x).1
    (p1H0Sec_spec hA δ h0 hmono x).2⟩

/-- **The evaluation at the marked points** `ev = (ev_{e₀}, ev_{e₁}, ev_{e₂})`. -/
def p1H0EvL : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] (Fin 3 → E2) :=
  ContinuousLinearMap.pi fun i => p1H0Ev hA δ h0 hmono (pt i)

lemma p1H0EvL_apply (x : (s2SecSc hA δ h0 hmono) 0) (i : Fin 3) :
    p1H0EvL hA δ h0 hmono x i = p1H0Sec hA δ h0 hmono x (pt i) := rfl

/-! ## 3. `H₀` -/

/-- **`H₀ = ker ev`**: the sections vanishing at `e₀, e₁, e₂`. -/
def p1H0Sub : Submodule ℝ ((s2SecSc hA δ h0 hmono) 0) :=
  LinearMap.ker (p1H0EvL hA δ h0 hmono : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ] (Fin 3 → E2))

/-- `x ∈ H₀` iff the continuous section it represents vanishes at `e₀, e₁, e₂`. -/
lemma mem_p1H0Sub_iff {x : (s2SecSc hA δ h0 hmono) 0} {η : Section E2 sphere3}
    (hc : IsContSection ncMU η) (hr : IsRep η x.1) :
    x ∈ p1H0Sub hA δ h0 hmono ↔ ∀ i, η (pt i) = 0 := by
  change p1H0EvL hA δ h0 hmono x = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [p1H0EvL_apply, p1H0Sec_eq hA δ h0 hmono hc hr]
  rfl

/-- **`H₀` is an sc-subspace** of `H^{3,δ₀}_c(S², u*TS²)`. -/
theorem p1h0_isScSubspace : (s2SecSc hA δ h0 hmono).IsScSubspace (p1H0Sub hA δ h0 hmono) :=
  p1h0_isScSubspace_ker _ _

/-- **`H₀` as an sc-Banach space**, with the levels `H₀ ∩ (H^{3+m,δ_m}_c)`. -/
abbrev p1H0 : ScBanach := (s2SecSc hA δ h0 hmono).ofSubspace (p1h0_isScSubspace hA δ h0 hmono)

lemma isClosed_p1H0Sub : IsClosed (p1H0Sub hA δ h0 hmono : Set ((s2SecSc hA δ h0 hmono) 0)) :=
  (p1h0_isScSubspace hA δ h0 hmono).isClosed

/-! ## 4. `ev` is onto: codimension `6` -/

/-- The smooth map `y ↦ ∑ᵢ yᵢ Ψ(eᵢ) cᵢ` into `ℂ²`. -/
def p1H0Zeta (c : Fin 3 → E2) (y : S2) : C2 := ∑ i : Fin 3, (y : E3) i • s2Psi (pt i) (c i)

lemma contMDiff_p1H0Zeta (c : Fin 3 → E2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ (p1H0Zeta c) := by
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := contMDiff_coe_sphere
  have hk : ∀ i : Fin 3, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => (y : E3) i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hs
  unfold p1H0Zeta
  refine contMDiff_finsetSum fun i _ => ?_
  exact (hk i).smul contMDiff_const

/-- **A section with prescribed values `cᵢ` at `eᵢ`**: the blocks
`S (smoothBlocks ζ)`, `ζ = p1H0Zeta c`, which represent `y ↦ Ψ(y)⁻¹ ζ(y)`. -/
def p1H0Right (c : Fin 3 → E2) : (s2SecSc hA δ h0 hmono) 0 :=
  ⟨s2SL A δ h0 hmono 0 (smoothBlocks (s2AtlasC A) δ h0 hmono (contMDiff_p1H0Zeta c)),
    s2S_mem A δ h0 hmono (smoothBlocks_mem (s2AtlasC A) δ h0 hmono (contMDiff_p1H0Zeta c))⟩

/-- The section `y ↦ Ψ(y)⁻¹ ζ(y)`. -/
def p1H0RightSec (c : Fin 3 → E2) : Section E2 sphere3 := fun y : S2 => s2PsiInv y (p1H0Zeta c y)

lemma p1H0Right_isRep (c : Fin 3 → E2) :
    IsContSection ncMU (p1H0RightSec c) ∧
      IsRep (p1H0RightSec c) (p1H0Right hA δ h0 hmono c).1 := by
  have hr := isRep_smoothBlocks (s2AtlasC A) δ h0 hmono (contMDiff_p1H0Zeta c)
  refine ⟨s2_isCont_S fun x => ?_, s2S_isRep A δ h0 hmono hr⟩
  simp only [tangentCoordChange_self (mem_extChartAt_source (0 : C2))]
  exact (contMDiff_p1H0Zeta c).continuous.continuousAt

lemma p1H0Zeta_pt (c : Fin 3 → E2) (i : Fin 3) : p1H0Zeta c (pt i) = s2Psi (pt i) (c i) := by
  unfold p1H0Zeta
  rw [Finset.sum_eq_single i]
  · simp [pt]
  · intro j _ hj
    simp [pt, Ne.symm hj]
  · simp

/-- **`ev (p1H0Right c) = c`.** -/
theorem p1H0Ev_right (c : Fin 3 → E2) (i : Fin 3) :
    p1H0EvL hA δ h0 hmono (p1H0Right hA δ h0 hmono c) i = c i := by
  obtain ⟨hc, hr⟩ := p1H0Right_isRep hA δ h0 hmono c
  rw [p1H0EvL_apply, p1H0Sec_eq hA δ h0 hmono hc hr]
  change s2PsiInv (pt i) (p1H0Zeta c (pt i)) = c i
  rw [p1H0Zeta_pt, s2PsiInv_s2Psi]

/-- **`ev` is onto `(ℝ²)³`.** -/
theorem p1H0EvL_surjective : Surjective (p1H0EvL hA δ h0 hmono) :=
  fun c => ⟨p1H0Right hA δ h0 hmono c, funext (p1H0Ev_right hA δ h0 hmono c)⟩

/-- **`H₀` has codimension `6`.** -/
theorem p1h0_finrank_quotient :
    Module.finrank ℝ ((s2SecSc hA δ h0 hmono) 0 ⧸ p1H0Sub hA δ h0 hmono) = 6 := by
  have e := (p1H0EvL hA δ h0 hmono :
    (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ] (Fin 3 → E2)).quotKerEquivOfSurjective
    (p1H0EvL_surjective hA δ h0 hmono)
  rw [p1H0Sub, e.finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace]

/-- **A closed complement of dimension `6`**: `H^{3,δ₀}_c = H₀ ⊕ V` topologically, with
`ev : V → (ℝ²)³` an isomorphism. -/
theorem p1h0_compl : ∃ V : Submodule ℝ ((s2SecSc hA δ h0 hmono) 0),
    IsCompl (p1H0Sub hA δ h0 hmono) V ∧ IsClosed (V : Set ((s2SecSc hA δ h0 hmono) 0)) ∧
      Module.finrank ℝ V = 6 ∧ Bijective ((p1H0EvL hA δ h0 hmono).comp V.subtypeL) := by
  obtain ⟨g, hg⟩ := (p1H0EvL hA δ h0 hmono).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (p1H0EvL_surjective hA δ h0 hmono))
  have hgl : Function.LeftInverse (p1H0EvL hA δ h0 hmono) g := fun c =>
    congrArg (fun L => L c) hg
  have hcompl := g.isTopCompl_range_ker_of_leftInverse (p1H0EvL hA δ h0 hmono) hgl
  set V := LinearMap.range (g : (Fin 3 → E2) →ₗ[ℝ] (s2SecSc hA δ h0 hmono) 0)
  have hgi : Injective g := hgl.injective
  refine ⟨V, hcompl.isCompl.symm, V.closed_of_finiteDimensional, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hgi, Module.finrank_pi_fintype]
    simp [finrank_euclideanSpace]
  · refine ⟨fun a b h => ?_, fun c => ⟨⟨g c, c, rfl⟩, hgl c⟩⟩
    obtain ⟨a', ha⟩ := LinearMap.mem_range.1 a.2
    obtain ⟨b', hb⟩ := LinearMap.mem_range.1 b.2
    have h' : p1H0EvL hA δ h0 hmono a.1 = p1H0EvL hA δ h0 hmono b.1 := h
    rw [← ha, ← hb] at h'
    change p1H0EvL hA δ h0 hmono (g a') = p1H0EvL hA δ h0 hmono (g b') at h'
    rw [hgl, hgl] at h'
    exact Subtype.ext (by rw [← ha, ← hb, h'])

end Eval

end GWMemoir
