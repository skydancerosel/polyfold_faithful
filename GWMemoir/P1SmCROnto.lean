import GWMemoir.P1SmCR
import GWMemoir.S2IdxRed

/-!
# Transversality at the solutions of the smooth chart: reduction to `ker D ∩ H₀ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, in the smooth chart
`Conf₃ × H₀` of `GWMemoir.P1SmCR`, where the section reads `(c, ξ) ↦ s2F ξ` and the solutions are
`Conf₃ × {0}`.  At a solution the linearization is

  `S = D ∘ P`,   `D = D f_id(0)` (`p1D`),   `P (c, ξ) = ξ`,

sc-Fredholm of index `6` (**`p1S_isScFredholm`**).  Its kernel is `V × (ker D ∩ H₀)`,
`V = E2 × E2 × E2` the chart coordinates of `Conf₃` (`p1SKerEquiv`), so by the index

  `S` onto  ⟺  `ker D ∩ H₀ = 0`   (**`p1_kerH0_iff`**),

and then `ker S = V × 0` is the tangent space of the solution set `Conf₃ × {0}`.  The condition
`ker D ∩ H₀ = 0` is named `P1KerH0`.  It also gives that `D` is onto, `dim ker D = 6` and
`ker D ⊕ H₀ = H^{3,δ₀}_c` (**`p1_kerH0_consequences`**): `H₀` is a complement of the kernel.

## Main results

* `p1o_surjective_of_index`: a linear map of index `0` which is injective is onto;
* `p1D`, `p1D_isScFredholm` (index `6`), `p1D_zero_eq` (`D₀ = s2DF`, the derivative of `s2F`
  at `0`);
* **`p1S_isScFredholm`**, `p1SKerEquiv`, `p1S_finrank_ker`;
* **`p1_kerH0_iff`**, **`p1_kerH0_consequences`**;
* **`p1SmF_derivOpAt_eq`**, **`p1SmF_shift_derivOpAt_eq`**: at a solution `(c, 0)` the
  linearization of the chart representative, in the chart and in the chart re-centred at a
  solution, is `S`;
* **`p1SmF_onto`**, **`p1SmF_shift_onto`**: these linearizations are onto iff `P1KerH0`; their
  kernel is `V × (ker D ∩ H₀)`, which is `V × 0` under `P1KerH0`.

## The remaining input

`P1KerH0`: an element `v` of the kernel of `D = D f_id(0)` with `v(e₀) = v(e₁) = v(e₂) = 0` is
`0`.  The library gives `D` only up to an sc⁺-operator (`GWMemoir.s2DFv_eq_add`:
`D = D_Z ∘ C + S`); the condition is the statement that `ker D` consists of the infinitesimal
Möbius transformations (holomorphic vector fields of `S²`), of which only `0` vanishes at three
points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Linear algebra -/

/-- **An injective linear map of finite index `0` is onto.** -/
theorem p1o_surjective_of_index {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {u : E →ₗ[K] F} (hu : HasFiniteIndex u) (h0 : linIndex u = 0)
    (hi : Injective u) : Surjective u := by
  have := hu.finite_coker
  have hk : finrank K (LinearMap.ker u) = 0 := by
    rw [LinearMap.ker_eq_bot.2 hi, finrank_bot]
  have hc : finrank K (F ⧸ LinearMap.range u) = 0 := by
    unfold linIndex at h0
    rw [hk] at h0
    omega
  have hs : Subsingleton (F ⧸ LinearMap.range u) := Module.finrank_zero_iff.1 hc
  rw [Submodule.Quotient.subsingleton_iff] at hs
  exact LinearMap.range_eq_top.1 hs

section Onto

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 2. `D = D f_id(0)` and `S = D ∘ P` -/

/-- **`D = D f_id(0)`**, the linearization of `s2F` at `0` as an sc-operator. -/
abbrev p1D : ScOperator (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  derivOpAt (isScSmooth_s2F jStd hA G δ h0 hmono)
    (show (0 : (s2SecSc hA δ h0 hmono) 1) ∈ (s2SecSc hA δ h0 hmono).lvlSet univ 1 from
      mem_univ _)
    (s2SecSc hA δ h0 hmono).zero_mem_smoothLvl_one

/-- `D₀` is the derivative `s2DF` of `s2F` at `0`. -/
lemma p1D_zero_eq : p1D hA G δ h0 hmono 0 = s2DF jStd hA G δ h0 hmono :=
  derivOpAt_s2F_zero jStd hA G δ h0 hmono

/-- **`D` is sc-Fredholm of index `6`** (`0 < δ₀`). -/
theorem p1D_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (p1D hA G δ h0 hmono) ∧ scIndex (p1D hA G δ h0 hmono) = 6 := by
  refine (p1_s2F_lvl hA G δ h0 hmono hδ).fred 0
    (s2SecSc hA δ h0 hmono).zero_mem_smoothLvl_one ?_
  rw [map_zero]
  exact mem_ball_self (s2RegRad_pos A)

/-- **`S = D ∘ P`**, `P (c, ξ) = ξ`: the linearization at the solutions `(c, 0)`. -/
abbrev p1S : ScOperator (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  (p1D hA G δ h0 hmono).comp (p1SmP hA δ h0 hmono)

/-- **`S` is sc-Fredholm of index `6`** (`0 < δ₀`). -/
theorem p1S_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (p1S hA G δ h0 hmono) ∧ scIndex (p1S hA G δ h0 hmono) = 6 := by
  obtain ⟨h1, h2⟩ := p1D_isScFredholm hA G δ h0 hmono hδ
  obtain ⟨h3, h4⟩ := p1c_isScFredholm (E2 × E2 × E2) (p1h0_isScSubspace hA δ h0 hmono) h1
  refine ⟨h3, ?_⟩
  rw [h4, h2, p1Sm_finrank_V, p1h0_finrank_quotient]
  norm_num

/-- `ker D ∩ H₀`, as a subspace of `H₀`. -/
abbrev p1KH : Submodule ℝ ((p1H0 hA δ h0 hmono) 0) :=
  LinearMap.ker ((p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
    (s2FibSc jStd hA δ h0 hmono) 0) ∘ₗ
      ((s2SecSc hA δ h0 hmono).levelSub (p1H0Sub hA δ h0 hmono) 0).subtype)

/-- **`ker S = V × (ker D ∩ H₀)`.** -/
def p1SKerEquiv : LinearMap.ker (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
      (s2FibSc jStd hA δ h0 hmono) 0) ≃ₗ[ℝ] (E2 × E2 × E2) × p1KH hA G δ h0 hmono where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma p1S_finrank_ker (hδ : 0 < δ 0) :
    FiniteDimensional ℝ (p1KH hA G δ h0 hmono) ∧
      finrank ℝ (LinearMap.ker (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) = 6 + finrank ℝ (p1KH hA G δ h0 hmono) := by
  obtain ⟨hF, -⟩ := isScFredholm_iff.1 (p1S_isScFredholm hA G δ h0 hmono hδ).1
  have : FiniteDimensional ℝ (LinearMap.ker (p1S hA G δ h0 hmono 0 :
      (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ] (s2FibSc jStd hA δ h0 hmono) 0)) := hF.finite_ker
  have hKf : FiniteDimensional ℝ (p1KH hA G δ h0 hmono) := FiniteDimensional.of_injective
    ((p1SKerEquiv hA G δ h0 hmono).symm.toLinearMap ∘ₗ LinearMap.inr ℝ (E2 × E2 × E2) _)
    ((p1SKerEquiv hA G δ h0 hmono).symm.injective.comp LinearMap.inr_injective)
  refine ⟨hKf, ?_⟩
  rw [(p1SKerEquiv hA G δ h0 hmono).finrank_eq, finrank_prod, p1Sm_finrank_V]

/-- **The remaining input**: `ker D ∩ H₀ = 0`, i.e. an element of the kernel of `D f_id(0)`
vanishing at `e₀, e₁, e₂` is `0`. -/
def P1KerH0 : Prop :=
  ∀ v : (s2SecSc hA δ h0 hmono) 0, v ∈ p1H0Sub hA δ h0 hmono → p1D hA G δ h0 hmono 0 v = 0 →
    v = 0

/-- `index S = dim ker S − dim coker S`. -/
lemma p1S_index_eq (hδ : 0 < δ 0) :
    (finrank ℝ (LinearMap.ker (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) : ℤ) -
      finrank ℝ ((s2FibSc jStd hA δ h0 hmono) 0 ⧸ LinearMap.range
        (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
          (s2FibSc jStd hA δ h0 hmono) 0)) = 6 :=
  (p1S_isScFredholm hA G δ h0 hmono hδ).2

/-- **Transversality at the solutions is equivalent to `ker D ∩ H₀ = 0`**: `S = D ∘ P` is onto
iff `P1KerH0` (`0 < δ₀`). -/
theorem p1_kerH0_iff (hδ : 0 < δ 0) :
    P1KerH0 hA G δ h0 hmono ↔ Surjective (p1S hA G δ h0 hmono 0) := by
  obtain ⟨hKf, hker⟩ := p1S_finrank_ker hA G δ h0 hmono hδ
  have hidx := p1S_index_eq hA G δ h0 hmono hδ
  obtain ⟨hF, -⟩ := isScFredholm_iff.1 (p1S_isScFredholm hA G δ h0 hmono hδ).1
  have hcf : FiniteDimensional ℝ ((s2FibSc jStd hA δ h0 hmono) 0 ⧸ LinearMap.range
      (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) := hF.finite_coker
  constructor
  · intro hK
    have hKH : p1KH hA G δ h0 hmono = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun ξ hξ => Subtype.ext ?_
      exact hK ξ.1 ξ.2 hξ
    rw [hKH, finrank_bot] at hker
    have hc : finrank ℝ ((s2FibSc jStd hA δ h0 hmono) 0 ⧸ LinearMap.range
        (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
          (s2FibSc jStd hA δ h0 hmono) 0)) = 0 := by
      rw [hker] at hidx; omega
    have hs := Module.finrank_zero_iff.1 hc
    rw [Submodule.Quotient.subsingleton_iff] at hs
    exact LinearMap.range_eq_top.1 hs
  · intro hS v hv hDv
    have hr : LinearMap.range (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0) = ⊤ := LinearMap.range_eq_top.2 hS
    have hc : finrank ℝ ((s2FibSc jStd hA δ h0 hmono) 0 ⧸ LinearMap.range
        (p1S hA G δ h0 hmono 0 : (p1SmX hA δ h0 hmono) 0 →ₗ[ℝ]
          (s2FibSc jStd hA δ h0 hmono) 0)) = 0 := by
      rw [hr]
      have : Subsingleton ((s2FibSc jStd hA δ h0 hmono) 0 ⧸
          (⊤ : Submodule ℝ ((s2FibSc jStd hA δ h0 hmono) 0))) :=
        Submodule.Quotient.subsingleton_iff.2 rfl
      exact finrank_zero_of_subsingleton
    rw [hc, hker] at hidx
    have h0' : finrank ℝ (p1KH hA G δ h0 hmono) = 0 := by omega
    have hb : p1KH hA G δ h0 hmono = ⊥ := Submodule.finrank_eq_zero.1 h0'
    have hmem : (⟨v, hv⟩ : (p1H0 hA δ h0 hmono) 0) ∈ p1KH hA G δ h0 hmono := hDv
    rw [hb] at hmem
    have h2 : (⟨v, hv⟩ : (p1H0 hA δ h0 hmono) 0) = 0 := hmem
    exact congrArg Subtype.val h2

/-- **Consequences of `ker D ∩ H₀ = 0`**: `D` is onto, `dim ker D = 6`, and `ker D` is a
complement of `H₀` (`0 < δ₀`). -/
theorem p1_kerH0_consequences (hδ : 0 < δ 0) (hK : P1KerH0 hA G δ h0 hmono) :
    Surjective (p1D hA G δ h0 hmono 0) ∧
      finrank ℝ (LinearMap.ker (p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) = 6 ∧
      IsCompl (LinearMap.ker (p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
        (s2FibSc jStd hA δ h0 hmono) 0)) (p1H0Sub hA δ h0 hmono) := by
  set D := (p1D hA G δ h0 hmono 0 : (s2SecSc hA δ h0 hmono) 0 →ₗ[ℝ]
    (s2FibSc jStd hA δ h0 hmono) 0)
  have hS := (p1_kerH0_iff hA G δ h0 hmono hδ).1 hK
  have hD : Surjective (p1D hA G δ h0 hmono 0) := fun y => by
    obtain ⟨x, hx⟩ := hS y
    exact ⟨_, hx⟩
  obtain ⟨hF, hidx⟩ := p1D_isScFredholm hA G δ h0 hmono hδ
  obtain ⟨hF0, -⟩ := isScFredholm_iff.1 hF
  have hkf : FiniteDimensional ℝ (LinearMap.ker D) := hF0.finite_ker
  have hr : LinearMap.range D = ⊤ := LinearMap.range_eq_top.2 hD
  have hk6 : finrank ℝ (LinearMap.ker D) = 6 := by
    have h := hidx
    change (finrank ℝ (LinearMap.ker D) : ℤ) - finrank ℝ (_ ⧸ LinearMap.range D) = 6 at h
    have : Subsingleton ((s2FibSc jStd hA δ h0 hmono) 0 ⧸
        (⊤ : Submodule ℝ ((s2FibSc jStd hA δ h0 hmono) 0))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    have hq : finrank ℝ ((s2FibSc jStd hA δ h0 hmono) 0 ⧸
        (⊤ : Submodule ℝ ((s2FibSc jStd hA δ h0 hmono) 0))) = 0 :=
      finrank_zero_of_subsingleton
    rw [hr, hq] at h
    omega
  have hdis : Disjoint (LinearMap.ker D) (p1H0Sub hA δ h0 hmono) := by
    rw [Submodule.disjoint_def]
    intro v hk hv
    exact hK v hv hk
  refine ⟨hD, hk6, hdis.symm.symm, ?_⟩
  · rw [codisjoint_iff, sup_comm, ← Submodule.map_mkQ_eq_top]
    have hinj : Injective ((p1H0Sub hA δ h0 hmono).mkQ.domRestrict (LinearMap.ker D)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict, Submodule.ker_mkQ]
      rw [eq_bot_iff]
      rintro ⟨v, hv⟩ hm
      rw [Submodule.mem_comap] at hm
      rw [Submodule.mem_bot]
      exact Subtype.ext (hK v hm hv)
    have hfr : finrank ℝ (Submodule.map (p1H0Sub hA δ h0 hmono).mkQ (LinearMap.ker D)) = 6 := by
      rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hk6]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hfr, p1h0_finrank_quotient]

/-! ## 3. The linearization of the chart representative at the solutions -/

/-- The solutions in the chart: `p1SmF (c, 0) = 0`. -/
lemma p1SmF_eq_zero {x : (p1SmX hA δ h0 hmono) 0} (hx : p1SmP hA δ h0 hmono 0 x = 0) :
    p1SmF hA G δ h0 hmono x = 0 := by
  change s2F jStd hA G δ h0 hmono (p1SmP hA δ h0 hmono 0 x) = 0
  rw [hx]
  exact s2F_zero hA G δ h0 hmono

lemma p1_derivOpAt_congr {E F : ScBanach} {f : E 0 → F 0} (hf : IsScSmooth univ f) {y : E 1}
    (hy : y = 0) (hx : y ∈ E.lvlSet univ 1) (hs : y ∈ E.smoothLvl 1) :
    derivOpAt hf hx hs = derivOpAt hf (show (0 : E 1) ∈ E.lvlSet univ 1 from mem_univ _)
      E.zero_mem_smoothLvl_one := by
  subst hy; rfl

/-- **At a solution the linearization of the chart representative is `S`**: for every open
`W`, at every smooth `x ∈ W` with `P x = 0`. -/
theorem p1SmF_derivOpAt_eq {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (p1SmF hA G δ h0 hmono)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    derivOpAt hgs hx hs = p1S hA G δ h0 hmono := by
  have hm := mapsTo_level_s2F jStd hA G δ h0 hmono
  have hc := contDiff_levelMap_s2F jStd hA G δ h0 hmono
  have hH := p1h0_isScSubspace hA δ h0 hmono
  have hgm := p1c_mem_comp (E2 × E2 × E2) hH hm
  have hgc := p1c_cd_comp (E2 × E2 × E2) hH hm hc
  have e1 := ncLoc_derivOpAt (f := p1SmF hA G δ h0 hmono) hgm hgc hW hgs
    (ncMap_isScSmooth_of hgm hgc) hx (mem_univ _) hs
  have e2 := p1c_derivOpAt_comp (E2 × E2 × E2) hH hm hc x hs
  have e3 := p1_derivOpAt_congr (ncMap_isScSmooth_of hm hc) hP (mem_univ _)
    ((p1SmP hA δ h0 hmono).mapsTo_smoothLvl 1 hs)
  exact e1.trans (e2.trans (congrArg (fun T => ScOperator.comp T (p1SmP hA δ h0 hmono)) e3))

/-- **In the chart re-centred at a solution `e` (`P e = 0`, `e` smooth), the linearization at a
smooth `x ∈ W` with `P x = 0` is `S`.** -/
theorem p1SmF_shift_derivOpAt_eq {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) (heP : p1SmP hA δ h0 hmono 0 e = 0)
    {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (ncMap_shift (p1SmF hA G δ h0 hmono) e)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    derivOpAt hgs hx hs = p1S hA G δ h0 hmono := by
  have hm := mapsTo_level_s2F jStd hA G δ h0 hmono
  have hc := contDiff_levelMap_s2F jStd hA G δ h0 hmono
  have hH := p1h0_isScSubspace hA δ h0 hmono
  have hgm := p1c_mem_comp (E2 × E2 × E2) hH hm
  have hgc := p1c_cd_comp (E2 × E2 × E2) hH hm hc
  have hsm := ncMap_mem_shift (f := p1SmF hA G δ h0 hmono) he hgm
  have hsc := ncMap_contDiff_shift (f := p1SmF hA G δ h0 hmono) he hgm hgc
  have e1 := ncLoc_derivOpAt hsm hsc hW hgs (ncMap_isScSmooth_of hsm hsc) hx (mem_univ _) hs
  have e2 := ncMap_derivOpAt_shift (f := p1SmF hA G δ h0 hmono) he hgm hgc
    (ncMap_isScSmooth_of hgm hgc) (ncMap_isScSmooth_of hsm hsc) (mem_univ x) hs
  refine e1.trans (e2.trans ?_)
  have hP' : p1SmP hA δ h0 hmono 1 (x + ncMap_lift he 1) = 0 := by
    refine (s2SecSc hA δ h0 hmono).toBase_injective 1 ?_
    rw [(p1SmP hA δ h0 hmono).toBase_comm, map_add, ncMap_toBase_lift, map_add, heP, add_zero,
      ← (p1SmP hA δ h0 hmono).toBase_comm, hP]
  exact p1SmF_derivOpAt_eq hA G δ h0 hmono isOpen_univ _ (mem_univ _)
    (ncMap_smoothLvl_add he hs) hP'

/-- **Transversality in the chart**: at every solution `(c, 0)` the linearization of
`(c, ξ) ↦ s2F ξ` is onto iff `ker D ∩ H₀ = 0`, and its kernel is `V × (ker D ∩ H₀)`; under
`P1KerH0` this is `V × 0`, the tangent space of the solution set `Conf₃ × {0}` (`0 < δ₀`). -/
theorem p1SmF_onto (hδ : 0 < δ 0) {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (p1SmF hA G δ h0 hmono)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    (Surjective (derivOpAt hgs hx hs 0) ↔ P1KerH0 hA G δ h0 hmono) ∧
      (∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1D hA G δ h0 hmono 0 (p1SmP hA δ h0 hmono 0 y) = 0) ∧
      (P1KerH0 hA G δ h0 hmono →
        ∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1SmP hA δ h0 hmono 0 y = 0) := by
  rw [p1SmF_derivOpAt_eq hA G δ h0 hmono hW hgs hx hs hP]
  refine ⟨(p1_kerH0_iff hA G δ h0 hmono hδ).symm, fun y => Iff.rfl,
    fun hK y => ⟨fun hy => hK _ y.2.2 hy, fun hy => ?_⟩⟩
  change p1D hA G δ h0 hmono 0 (p1SmP hA δ h0 hmono 0 y) = 0
  rw [hy, map_zero]

/-- **Transversality in the chart re-centred at a solution `e`** (`P e = 0`, `e` smooth): the
same statements as `p1SmF_onto`. -/
theorem p1SmF_shift_onto (hδ : 0 < δ 0) {e : (p1SmX hA δ h0 hmono) 0}
    (he : e ∈ (p1SmX hA δ h0 hmono).smooth) (heP : p1SmP hA δ h0 hmono 0 e = 0)
    {W : Set ((p1SmX hA δ h0 hmono) 0)} (hW : IsOpen W)
    (hgs : IsScSmooth W (ncMap_shift (p1SmF hA G δ h0 hmono) e)) {x : (p1SmX hA δ h0 hmono) 1}
    (hx : x ∈ (p1SmX hA δ h0 hmono).lvlSet W 1) (hs : x ∈ (p1SmX hA δ h0 hmono).smoothLvl 1)
    (hP : p1SmP hA δ h0 hmono 1 x = 0) :
    (Surjective (derivOpAt hgs hx hs 0) ↔ P1KerH0 hA G δ h0 hmono) ∧
      (∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1D hA G δ h0 hmono 0 (p1SmP hA δ h0 hmono 0 y) = 0) ∧
      (P1KerH0 hA G δ h0 hmono →
        ∀ y, derivOpAt hgs hx hs 0 y = 0 ↔ p1SmP hA δ h0 hmono 0 y = 0) := by
  rw [p1SmF_shift_derivOpAt_eq hA G δ h0 hmono he heP hW hgs hx hs hP]
  refine ⟨(p1_kerH0_iff hA G δ h0 hmono hδ).symm, fun y => Iff.rfl,
    fun hK y => ⟨fun hy => hK _ y.2.2 hy, fun hy => ?_⟩⟩
  change p1D hA G δ h0 hmono 0 (p1SmP hA δ h0 hmono 0 y) = 0
  rw [hy, map_zero]

end Onto

end GWMemoir
