import GWMemoir.IndexAtLocal
import GWMemoir.CauchyRiemannSection
import GWMemoir.LevelRegularitySphere
import GWMemoir.VarCoeffCRFredholm
import Polyfold.Chapter3.TameGermData

/-!
# Propositions 4.7, 4.23, 4.25 in centred charts for the lifted `∂̄_{J₀}` of the flat torus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101),
Propositions 4.7 (p. 102), 4.23 (p. 118), 4.25 (p. 121), read against the 2021 book,
Definitions 3.1.16 (p. 97) and 6.2.1 (p. 201).

For the target `Q = ℝ^{2n} / ℤ^{2n}` with the flat `ω` and a constant compatible `J₀`, genus `0`
and three marked points, every map `S² → Q` lifts to `ℝ^{2n}` and `∂̄_{J₀}(u + η) = ∂̄u + ∂̄η`.
In the lifted coordinates the Cauchy–Riemann section is the linear section `ξ ↦ (ξ, Dξ)` of the
local strong bundle `E₀ ◁ F → E₀`, `E = H^{3+m,δ_m}` sections and `F = H^{2+m,δ_m}` forms on
`sphere3` (`crSc`, at a constant map, with `J₀ = J(q)`); the lattice acts by the constants, which
`D` kills.  This file proves the chart part of the memoir's `CRProps` for that section, at every
smooth point.

## What is formalized

* `chartProps_scOperator`: for an sc-Fredholm operator `T : E → F`, the section `x ↦ (x, T₀ x)`
  of `E₀ ◁ F → E₀` satisfies `ChartProps` (Propositions 4.7, 4.23, 4.25 with the splittings, in
  the chart centred at the point, `0` interior) at **every** smooth point, and
  `prop_4_7_section_scOperator` (sc-smooth and regularizing).  Hence
  `isScFredholmSectionTame_scOperator`: sc-Fredholm with tame germs
  (`isScFredholmSection_of_chartProps`).
* **`torusLift_chartProps`**, **`torusLift_isScFredholmSectionTame`**, **`torusLift_isIndexAt`**:
  for `D = crSc` on `sphere3` with `0 < δ₀`: `ChartProps` at every smooth point, sc-Fredholm and
  tame, and the index (Definition 6.2.1) is `dim E` at every smooth point; the base `E₀` and the
  fibre `F₀` are infinite-dimensional Hilbert-type section spaces.
* `torusLift_solution_iff`: the zeros of the section are the constant sections
  (`crSc_ker`), a copy of `E` (`kerCrScEquiv`); on the torus they are the constant maps, a copy of
  `Q`.

## Readings

* `ChartProps` is here proved for a strong bundle chart of the local bundle `E₀ ◁ F`, not for the
  charts of the model `modelSEP` of a strong polyfold bundle construction; on the torus the
  uniformizers would be the translates `O_c = {ξ : ‖P ξ - c‖ < r}` (`P` the projection onto the
  constants), with these charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

section Generic

variable {E F : ScBanach} (T : ScOperator E F)

lemma scOperator_mem (m : ℕ) (x : E m) : T 0 (E.toBase m x) ∈ range (F.toBase m) :=
  ⟨T m x, T.toBase_comm m x⟩

lemma scOperator_contDiff (m : ℕ) : ContDiff ℝ ∞ (levelMap (T 0) m) := by
  rw [show levelMap (T 0) m = T m from funext (T.levelMap_eq m)]
  exact (T m).contDiff

/-- **Proposition 4.7 for the section `x ↦ (x, T₀ x)`** (memoir p. 102): sc-smooth and
regularizing, for a regularizing sc-operator. -/
theorem prop_4_7_section_scOperator (hreg : T.IsRegularizing) :
    Prop_4_7_section (iaBundle E F) (LocalBundle.sec (T 0)) := by
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have h47 := prop_4_7_scOperator T isOpen_univ hreg
  refine ⟨LocalBundle.isScSmoothSection_sec hU lmPt (T.isScSmooth hU.isScDomain),
    fun m x hx hfx => ?_⟩
  rw [LocalBundle.mem_levelSet_iff] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have h2 := ((LocalBundle.mem_doubleLevel_iff hU lmPt).1 hfx).2
  have h3 := h47.2 m y (mem_univ _) (by rw [hy]; exact h2)
  rwa [hy] at h3

/-- **Propositions 4.7, 4.23, 4.25 in the chart centred at every smooth point** (memoir
pp. 102–121), for `x ↦ (x, T₀ x)` with `T` sc-Fredholm: `A = 0`, `H = E₀`, `B' = ker T`, `X'` its
sc-complement, the filling the principal part `v ↦ T₀(v + e)` itself, `0` interior. -/
theorem chartProps_scOperator (hT : IsScFredholm T) (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet) :
    ChartProps (B := iaBundle E F) (LocalBundle.sec (T 0)) x := by
  classical
  have hU := relOpen_of_isOpen (E := E) isOpen_univ
  have he : (x : E 0) ∈ E.smooth := (LocalBundle.mem_smoothSet_iff hU lmPt).1 hx
  have hTq := TrivialBundle.univ_eq_univPres E
  set c := LocalBundle.centred (F := F) hU lmPt hTq he with hcdef
  have hcU : c.U = univ := eq_univ_of_forall fun v =>
    ⟨⟨mem_univ _, fun i => i.elim0⟩, fun i => i.elim0⟩
  have hC : c.φ.model.C = univ := ia_partialQuadrantAtWith_eq hTq _
  have h0c : (0 : E 0) ∈ c.U := LocalBundle.zero_mem_centred_U hU lmPt hTq he (mem_univ _)
  have hUo : IsOpen c.U := by rw [hcU]; exact isOpen_univ
  have hmem := scOperator_mem T
  have hcd := scOperator_contDiff T
  have hf := ncMap_isScSmooth_of hmem hcd
  have hg := ncMap_isScSmooth_shift he hmem hcd
  have hprinc : c.principal (LocalBundle.sec (T 0)) = ncMap_shift (T 0) (x : E 0) :=
    funext fun v => LocalBundle.principal_centred hU lmPt hTq he (T 0) (by rw [hcU]; exact mem_univ v)
  have hgsm : IsScSmooth c.U (c.principal (LocalBundle.sec (T 0))) := by
    rw [hprinc, hcU]; exact hg
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0c (c.principal (LocalBundle.sec (T 0)))
      (ncMap_shift (T 0) (x : E 0)) := by
    have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction
      (LocalBundle.centred_R_apply hU lmPt hTq he) h0c hgsm
    rwa [hprinc] at h ⊢
  have h47u : Prop_4_7 univ (ncMap_shift (T 0) (x : E 0)) :=
    ncMap_prop_4_7_shift he hmem hcd (prop_4_7_scOperator T isOpen_univ hT.isRegularizing)
  have h47 : Prop_4_7 c.U (ncMap_shift (T 0) (x : E 0)) := by rw [hcU]; exact h47u
  have h423 : ∀ {U' : Set (E 0)} (_ : U' = univ) (hf' : IsScSmooth U' (ncMap_shift (T 0) (x : E 0))),
      Prop_4_23 U' (ncMap_shift (T 0) (x : E 0)) ⊥ ⊤ hf' := by
    rintro U' rfl hf'
    exact ncMap_prop_4_23_shift he hmem hcd hf (prop_4_23_scOperator T isOpen_univ hT) hf'
  have h425 : Prop_4_25 c.U (ncMap_shift (T 0) (x : E 0)) ⊥ ⊤ := by
    rw [hcU]; exact ncMap_prop_4_25_shift he hmem hcd
  obtain ⟨s⟩ := id hT
  have := s.finite_K
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ (c.φ.model.E 0)) := by
    change FiniteDimensional ℝ (⊥ : Submodule ℝ (E 0)); infer_instance
  have hK : FiniteDimensional ℝ ↥(show Submodule ℝ (c.φ.model.E 0) from s.K) := this
  refine ⟨c, LocalBundle.isChart_centred hU lmPt hTq he,
    LocalBundle.mem_centred_source hU lmPt hTq he rfl,
    LocalBundle.centred_apply_self hU lmPt hTq he rfl, h0c, hUo, ncMap_shift (T 0) (x : E 0),
    hfill, ⊥, ⊤, h47, h423 hcU h47.1, h425, E.isScSplitting_bot_top, hbot,
    (show Submodule ℝ (c.φ.model.E 0) from s.K), s.X, s.splitE, hK, bot_le, le_top, ?_, ?_⟩
  · have hD : scDeriv (univ : Set (E 0)) (ncMap_shift (T 0) (x : E 0)) (0 : E 1) = T 0 :=
      (ncMap_scDeriv_shift he hmem hcd 0).trans (scDeriv_scOperator T isOpen_univ (mem_univ _))
    have key : ∀ {U' : Set (E 0)} (_ : U' = univ),
        scDeriv U' (ncMap_shift (T 0) (x : E 0)) (0 : E 1) = T 0 := by
      rintro _ rfl; exact hD
    change LinearMap.ker ((scDeriv (c.U : Set (E 0)) (ncMap_shift (T 0) (x : E 0)) (0 : E 1) :
      E 0 →L[ℝ] F 0) : E 0 →ₗ[ℝ] F 0) ≤ s.K
    rw [key hcU, s.ker_eq]
  · rw [hC, interior_univ]; exact mem_univ _

/-- **The section `x ↦ (x, T₀ x)` is sc-Fredholm with tame germs** (2021 Definitions 3.1.16,
3.6.4), from `ChartProps` at every smooth point (`isScFredholmSection_of_chartProps`). -/
theorem isScFredholmSectionTame_scOperator (hT : IsScFredholm T) :
    (iaBundle E F).IsScFredholmSection (LocalBundle.sec (T 0)) ∧
      (iaBundle E F).IsScFredholmSectionTame (LocalBundle.sec (T 0)) :=
  isScFredholmSection_of_chartProps (prop_4_7_section_scOperator T hT.isRegularizing)
    (chartProps_scOperator T hT)

/-- **The index of `x ↦ (x, T₀ x)` is `ind T` at every smooth point** (2021 Definition 6.2.1). -/
theorem isIndexAt_scOperator (hT : IsScFredholm T) (x : (univ : Set (E 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E) isOpen_univ)
      (lmPt (E := E))).smoothSet) :
    (iaBundle E F).IsIndexAt (LocalBundle.sec (T 0)) x (scIndex T) := by
  refine indexAt_isIndexAt (scOperator_mem T) (scOperator_contDiff T)
    (prop_4_7_scOperator T isOpen_univ hT.isRegularizing) (prop_4_23_scOperator T isOpen_univ hT)
    (fun y hy hs => ?_) x hx
  rw [derivOpAt_scOperator T isOpen_univ]

end Generic

/-! ### The lifted `∂̄_{J₀}` on the three-pointed sphere -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`ChartProps` at every smooth point for the lifted Cauchy–Riemann section** `ξ ↦ (ξ, Dξ)`,
`D = ∂̄_{J₀}` from `H^{3+m,δ_m}` to `H^{2+m,δ_m}` on `sphere3` (memoir Propositions 4.7, 4.23,
4.25, pp. 102–121), with `0 < δ₀`. -/
theorem torusLift_chartProps (hδ : 0 < δ 0) (x : (univ : Set ((secSc A δ h0 hmono) 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen isOpen_univ) lmPt).smoothSet) :
    ChartProps (B := iaBundle (secSc A δ h0 hmono) (fibSc J A δ h0 hmono))
      (LocalBundle.sec (crSc J G δ h0 hmono 0)) x :=
  chartProps_scOperator _ (crSc_isScFredholm_uncond J G δ h0 hmono hδ) x hx

/-- **The lifted Cauchy–Riemann section is sc-Fredholm with tame germs** (memoir Theorem 4.6,
Fredholm part, p. 101; 2021 Definitions 3.1.16, 3.6.4). -/
theorem torusLift_isScFredholmSectionTame (hδ : 0 < δ 0) :
    (iaBundle (secSc A δ h0 hmono) (fibSc J A δ h0 hmono)).IsScFredholmSection
        (LocalBundle.sec (crSc J G δ h0 hmono 0)) ∧
      (iaBundle (secSc A δ h0 hmono) (fibSc J A δ h0 hmono)).IsScFredholmSectionTame
        (LocalBundle.sec (crSc J G δ h0 hmono 0)) :=
  isScFredholmSectionTame_scOperator _ (crSc_isScFredholm_uncond J G δ h0 hmono hδ)

/-- **The index of the lifted Cauchy–Riemann section is `dim E` at every smooth point** (memoir
Theorem 4.6, p. 101, with `g = 0`, `A = 0`, `m = 3` and no Deligne–Mumford parameters; 2021
Definition 6.2.1). -/
theorem torusLift_isIndexAt (hδ : 0 < δ 0) (x : (univ : Set ((secSc A δ h0 hmono) 0)))
    (hx : x ∈ (LocalBundle.basePolyfold (relOpen_of_isOpen isOpen_univ) lmPt).smoothSet) :
    (iaBundle (secSc A δ h0 hmono) (fibSc J A δ h0 hmono)).IsIndexAt
      (LocalBundle.sec (crSc J G δ h0 hmono 0)) x (Module.finrank ℝ E) := by
  rw [← scIndex_crSc J G δ h0 hmono hδ]
  exact isIndexAt_scOperator _ (crSc_isScFredholm_uncond J G δ h0 hmono hδ) x hx

/-- **The zeros of the lifted section are the constant sections** (Liouville on `S²`): a copy of
`E`, so on the torus the solution set is the set of constant maps, a copy of `Q`. -/
theorem torusLift_solution_iff (ξ : (secSc A δ h0 hmono) 0) :
    crSc J G δ h0 hmono 0 ξ = 0 ↔ ∃ e : E, cstSc0 δ h0 hmono e = ξ := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := crSc_ker J G δ h0 hmono 0 ξ h
    exact ⟨e, Subtype.ext he.symm⟩
  · rintro ⟨e, rfl⟩
    exact crSc_cstSc0 J G δ h0 hmono e

end Torus

end GWMemoir
