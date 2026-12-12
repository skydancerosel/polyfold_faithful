import GWMemoir.P1NCROnto
import GWMemoir.P1NCRNeck
import GWMemoir.P1KerOnto

/-!
# The Cauchy–Riemann section of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` in the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.18)
(p. 116), Propositions 4.7 (p. 102), 4.8 (p. 104), 4.23 (p. 118), 4.25 (p. 121) and Theorem 4.6
(p. 101), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, in the chart
`(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`, `(a, η) ∈ ℂ ⊕ E_{u₀}`
(`linFamDom` of `p1NEuSc`), local addition `p1NLoc`.

## The section over `a = 0` in the blocks

The fibre at `u₀` is read in the atlas of `u₀` (`p1NAtlas`): the block space
`fibreBlocks (p1NAtlas A hA) δ` of the forms along `u₀`.  For `x ∈ E_{u₀}`,

* `P1NCHasRep x`: the form `f_{u₀}(η_x)` of `GWMemoir.p1ncFu` has a tuple of representatives;
* **`p1ncF0 x`**: that tuple (it is unique, `IsFormRep.unique`), and `0` if there is none;
* `p1ncF0_rep`, `p1ncF0_eq`; `p1ncHasRep_zero`, **`p1ncF0_zero`**: `p1ncF0 0 = 0`;
* **`p1ncF0_eq_zero_of_hol`**, `p1ncF0_eq_zero_of_holMap`: if `exp_{u₀}(η_x)`, or the map
  `M_c ∘ exp_{u₀}(η_x)` of the chart at a centre `c`, is holomorphic, then `p1ncF0 x = 0`;
* **`p1nc_hol_of_F0_disc`**: conversely, if `p1ncF0 x = 0`, the form has representatives and is
  continuous, then `exp_{u₀}(η_x)` is holomorphic at the points of the disc cores where the
  transport is invertible.

`P1NCExt r f`: a map `f` on `ℂ ⊕ E_{u₀}` with values in the fibre blocks is `p1ncF0` on
`{0} × {‖x‖ < r}` (`p1ncExt_snd`: `p1ncF0 ∘ pr₂` is such a map).

## The four propositions

`P1NCProps U f A H n` collects, for a map `f` between sc-Banach spaces: `f` is sc-smooth on `U`,
Propositions 4.7, 4.23, 4.25 (parameters `A`, sections `H`) and 4.8 hold, and the linearization
at every smooth point of `U` is sc-Fredholm of index `n`.  It holds for the section of the
smooth chart `Conf₃ × H₀` with `n = 6` (**`p1ncProps_smooth`**, from `GWMemoir.p1SmF_props`).

* **`P1NCProps.transversal`**: let `f` on `ℂ ⊕ E_{u₀}` satisfy `P1NCProps U f A H 6` with
  `0 ∈ U`.  If the elements `(0, v)` of the kernel of the linearization at `0` are holomorphic
  fields along `u₀` (`P1NCKerHol`), then that linearization is onto, with kernel of dimension
  `6 = 2 + 4` (`GWMemoir.p1nc_transversal`).
* `p1ncKerHol_id`: the identity satisfies `P1NCKerHol`.

## What is not in this file

For the chart of the stratum the following are left to the construction of the filled section
`f̃` on `{|a| < a₀} × {‖η‖ < r} ⊂ ℂ ⊕ E_{u₀}` with values in the sc-fibre at `u₀`:

1. `P1NCHasRep x` for `‖x‖ < r` (the forms `f_{u₀}(η_x)` have representatives of class
   `H^{2,δ₀}`), `P1NCExt r f̃`, and for `a ≠ 0` the reading of `∂̄(⊕_a exp_{u₀}(η))` in the
   hat-glued fibre (4.18);
2. `P1NCProps U f̃ (linFamA E_{u₀}) (linFamH E_{u₀}) 6`: Propositions 4.7, 4.8, 4.23, 4.25 and
   the index.  By `GWMemoir.p1nc_dbar_main` and `GWMemoir.p1nc_dbar_ghost` the section read in
   the chart at `e₂` is the linear Cauchy–Riemann operator of the constant map on the disc
   `‖φ‖ < 1` of the main sphere and on the ghost sphere, where the filled family is `T_a` of
   `GWMemoir.GlueProp423`; the nonlinear part is carried by the discs of the main sphere in
   `‖φ‖ ≥ 1`, where the section is the one of `GWMemoir.S2BlkSc` in the charts of `S²`;
3. `P1NCKerHol` for the linearization at `(0, 0)`: its kernel in the direction of `η` consists
   of the holomorphic fields along `u₀` (as `GWMemoir.p1k_hol_of_ker` at `u = id`, and
   `GWMemoir.eq_const_of_isFormRep_zero` on the ghost sphere).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The section over `a = 0` in the blocks -/

section Blocks

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono

/-- **The form `f_{u₀}(η_x)` has a tuple of representatives** in the fibre blocks of the atlas
of `u₀`. -/
def P1NCHasRep (x : EU 0) : Prop :=
  ∃ v : FB 0, IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
    (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x)) v

open Classical in
/-- **The section over `a = 0` in the blocks**: the tuple of representatives of
`f_{u₀}(η_x) = Γ⁻¹ ∂̄ exp_{u₀}(η_x)`, and `0` if the form has no representatives. -/
def p1ncF0 (x : EU 0) : FB 0 :=
  if h : P1NCHasRep hA δ h0 hmono hD x then h.choose else 0

/-- `p1ncF0 x` represents `f_{u₀}(η_x)`. -/
theorem p1ncF0_rep {x : EU 0} (h : P1NCHasRep hA δ h0 hmono hD x) :
    IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x)) (p1ncF0 hA δ h0 hmono hD x) := by
  unfold p1ncF0
  rw [dif_pos h]
  exact h.choose_spec

/-- `p1ncF0 x` is the tuple of representatives of `f_{u₀}(η_x)`. -/
theorem p1ncF0_eq {x : EU 0} {v : FB 0}
    (hv : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x)) v) :
    p1ncF0 hA δ h0 hmono hD x = v :=
  (p1ncF0_rep hA δ h0 hmono hD ⟨v, hv⟩).unique hv

/-- **A holomorphic `exp_{u₀}(η_x)` gives `p1ncF0 x = 0`**, and the form has representatives. -/
theorem p1ncF0_eq_zero_of_hol {x : EU 0}
    (hcr : twoSpheres.dbar jStd (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) = 0) :
    P1NCHasRep hA δ h0 hmono hD x ∧ p1ncF0 hA δ h0 hmono hD x = 0 := by
  have e : p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x) = 0 := by
    funext y
    change Ring.inverse (p1NLoc.transport jStd (p1NFold y) (p1NEta hA δ h0 hmono hD x y)) ∘L
      twoSpheres.dbar jStd (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) y = 0
    rw [hcr]
    exact ContinuousLinearMap.comp_zero _
  have hz : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x)) 0 := by
    rw [e]; exact isFormRep_zero
  exact ⟨⟨0, hz⟩, p1ncF0_eq hA δ h0 hmono hD hz⟩

/-- **A holomorphic map `M_c ∘ exp_{u₀}(η_x)` of the chart gives `p1ncF0 x = 0`**, for every
centre `c`. -/
theorem p1ncF0_eq_zero_of_holMap (c : p1Conf3) {x : EU 0}
    (hcr : twoSpheres.dbar jStd (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) = 0) :
    p1ncF0 hA δ h0 hmono hD x = 0 :=
  (p1ncF0_eq_zero_of_hol hA δ h0 hmono hD
    ((p1nc_dbar_zero_iff twoSpheres c _).1 hcr)).2

/-- The form of `x = 0` has representatives. -/
theorem p1ncHasRep_zero : P1NCHasRep hA δ h0 hmono hD 0 :=
  (p1ncF0_eq_zero_of_hol hA δ h0 hmono hD (x := 0)
    (by rw [p1NEta_zero, p1NPre_zero]; exact p1nc_dbar_fold)).1

/-- **`p1ncF0 0 = 0`**: the centre is a zero of the section. -/
theorem p1ncF0_zero : p1ncF0 hA δ h0 hmono hD 0 = 0 :=
  (p1ncF0_eq_zero_of_hol hA δ h0 hmono hD (x := 0)
    (by rw [p1NEta_zero, p1NPre_zero]; exact p1nc_dbar_fold)).2

/-- **A zero of `p1ncF0` is holomorphic on the disc cores**: if `p1ncF0 x = 0`, the form
`f_{u₀}(η_x)` has representatives and is continuous, then `∂̄ exp_{u₀}(η_x) = 0` at every point
of the core of a disc of the atlas where the transport is invertible. -/
theorem p1nc_hol_of_F0_disc {x : EU 0} (hrep : P1NCHasRep hA δ h0 hmono hD x)
    (hcont : IsContForm p1NFold (p1ncFu p1NLoc (p1NEta hA δ h0 hmono hD x)))
    (hF : p1ncF0 hA δ h0 hmono hD x = 0) (i : Fin (p1NAtlas A hA).nd) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hU : IsUnit (p1NLoc.transport jStd
      (p1NFold (twoSpheres.discPt ((p1NAtlas A hA).center i) ((p1NAtlas A hA).ε i) p))
      (p1NEta hA δ h0 hmono hD x
        (twoSpheres.discPt ((p1NAtlas A hA).center i) ((p1NAtlas A hA).ε i) p)))) :
    twoSpheres.dbar jStd (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x))
      (twoSpheres.discPt ((p1NAtlas A hA).center i) ((p1NAtlas A hA).ε i) p) = 0 := by
  have h := p1ncF0_rep hA δ h0 hmono hD hrep
  rw [hF] at h
  have hz := h.eq_zero_on_disc hcont i hp
  exact (p1ncFu_apply_eq_zero_iff p1NLoc _ _ hU).1 hz

/-- **`f` is the section over `a = 0`** on `{0} × {‖x‖ < r}`. -/
def P1NCExt (r : ℝ) (f : (linFamDom EU) 0 → FB 0) : Prop :=
  ∀ x : EU 0, ‖x‖ < r → f ((0 : ℂ), x) = p1ncF0 hA δ h0 hmono hD x

/-- `(a, x) ↦ p1ncF0 x` is the section over `a = 0`. -/
theorem p1ncExt_snd (r : ℝ) :
    P1NCExt hA δ h0 hmono hD r fun p : (linFamDom EU) 0 => p1ncF0 hA δ h0 hmono hD p.2 :=
  fun _ _ => rfl

/-- A map which is the section over `a = 0` vanishes at the centre `(0, 0)` and at every
`(0, x)`, `‖x‖ < r`, whose map `M_c ∘ exp_{u₀}(η_x)` is holomorphic. -/
theorem P1NCExt.zero {r : ℝ} {f : (linFamDom EU) 0 → FB 0}
    (hf : P1NCExt hA δ h0 hmono hD r f) (hr : 0 < r) :
    f ((0 : ℂ), (0 : EU 0)) = 0 ∧
      ∀ (c : p1Conf3) (x : EU 0), ‖x‖ < r →
        twoSpheres.dbar jStd (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x)) = 0 →
        f ((0 : ℂ), x) = 0 := by
  refine ⟨?_, fun c x hx hcr => ?_⟩
  · rw [hf 0 (by rw [norm_zero]; exact hr)]
    exact p1ncF0_zero hA δ h0 hmono hD
  · rw [hf x hx]
    exact p1ncF0_eq_zero_of_holMap hA δ h0 hmono hD c hcr

end Blocks

/-! ## 2. The four propositions -/

section Props

/-- **Propositions 4.7, 4.23, 4.25 and 4.8 with index `n`** for a map `f` on `U`, with the
parameter directions `A` and the section directions `H`: `f` is sc-smooth on `U`, the four
propositions hold, and the linearization at every smooth point of `U` is sc-Fredholm of index
`n`. -/
def P1NCProps {E F : ScBanach} (U : Set (E 0)) (f : E 0 → F 0) (A H : Submodule ℝ (E 0))
    (n : ℤ) : Prop :=
  ∃ hgs : IsScSmooth U f, Prop_4_7 U f ∧ Prop_4_23 U f A H hgs ∧ Prop_4_25 U f A H ∧
    Prop_4_8 U f ∧
    ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = n

/-- **`P1NCProps` holds for the section of the smooth chart `Conf₃ × H₀`**, with index `6`
(`0 < δ₀`). -/
theorem p1ncProps_smooth {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
    (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0) :
    P1NCProps (p1SmDomF hA δ h0 hmono) (p1SmF hA G δ h0 hmono) ⊥ ⊤ 6 :=
  p1SmF_props hA G δ h0 hmono hδ

/-- **`P1NCProps` can be met.** -/
theorem p1ncProps_witness :
    ∃ (E F : ScBanach) (U : Set (E 0)) (f : E 0 → F 0) (A H : Submodule ℝ (E 0)),
      P1NCProps U f A H 6 := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨_, _, _, _, _, _, p1ncProps_smooth hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono hδ⟩

end Props

/-! ## 3. Transversality at the centre from the propositions -/

section Trans

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The identity of `ℂ ⊕ E_{u₀}` satisfies `P1NCKerHol`**: its kernel is `0`. -/
theorem p1ncKerHol_id :
    P1NCKerHol hA δ h0 hmono hD (ScOperator.id ((ScBanach.const ℂ).prod EU)) := by
  intro v hv
  have h2 : v = 0 := congrArg Prod.snd hv
  rw [h2, p1NEta_zero]
  exact p1NCHol_zero

/-- **Transversality at the centre `(0, 0)` of the chart from the four propositions**: let `f`
on `ℂ ⊕ E_{u₀}` satisfy `P1NCProps U f A H 6` with `0 ∈ U` on level `1`.  If the elements
`(0, v)` of the kernel of the linearization `D f(0)` are holomorphic fields along `u₀`, then
`D f(0)` is onto, its kernel has dimension `6`, the holomorphic fields of `E_{u₀}` form a space
of dimension `4` contained in the kernel, and every `a ∈ ℂ` is the first component of an element
of the kernel. -/
theorem P1NCProps.transversal {F : ScBanach} {U : Set ((linFamDom EU) 0)}
    {f : (linFamDom EU) 0 → F 0} {A' H' : Submodule ℝ ((linFamDom EU) 0)}
    (h : P1NCProps U f A' H' 6)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet U 1)
    (hker : ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one)) :
    ∃ hgs : IsScSmooth U f,
      Surjective (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0) ∧
      finrank ℝ (LinearMap.ker
        (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 :
          (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 ∧
      finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
      (∀ v ∈ p1ncK hA δ h0 hmono hD,
        derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
      ∀ a : ℂ, ∃ v : EU 0,
        derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 (a, v) = 0 := by
  obtain ⟨hgs, -, -, -, -, hidx⟩ := h
  exact ⟨hgs, p1nc_transversal hA δ h0 hmono hD _
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).1
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).2 (hker hgs)⟩

end Trans

end GWMemoir
