import GWMemoir.Torus4ZM1

/-!
# Surjective fillings on the smooth chart and at the nodal points `a = 0` of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Definition 3.1.4 and Proposition 3.1.5.

* `t4zm_fillerOnto_of_shift` (generic): in a strong bundle chart with `R = id` and `C = E₀`
  where the section reads `v ↦ T₀(v + e)`, the principal part is a filling with `Dg(0) = T₀`;
  it is onto when `T₀` is.
* **`t4zm_torus4CR_fillerOnto`**: on the smooth chart `Λ₀ × E₀ / Λ'` the section reads
  `(c, v) ↦ Dv` (`t4Op`), and `D = ∂̄_{J₀}` on `sphere3` is onto (`crSc_surjective`), so every
  smooth point carries a surjective filling.
* **`t4zm_node_fillerOnto_zero`**: on a nodal chart, at a smooth point `(0, η₀)` with gluing
  parameter `a = 0`, the filling `v ↦ fGlue(v + (0, η₀))` has
  `Dg(0)(0, k) = T_0 k = D k` (`t4nf_levelDeriv`, `glueFam_of_not`), and `D = ∂̄_{J₀}` on the
  nodal pair of spheres is onto (`crLvN_zero_surjective`): this is the linearization at the
  nodal constant maps, `a = 0` included.
* `t4zm_node_chartUniv`: every smooth point of a nodal chart lies in a strong bundle chart with
  `C = E₀` (the re-centred chart of `GWMemoir.Torus4NodeFibChart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

universe u

/-! ### 1. A shifted linear principal part -/

section Shift

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **A surjective filling where the section reads `v ↦ T₀(v + e)`**: with `R = id` and `C = E₀`,
the filling is the principal part itself and `Dg(0) = T₀`. -/
theorem t4zm_fillerOnto_of_shift {c : StrongBundleChart PX P} (hc : B.IsChart c) {x₀ : X}
    (hx : x₀ ∈ c.φ.source) (hx0 : c.φ x₀ = 0) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    (hR : ∀ p, c.R p = p) (hC : c.φ.model.C = univ) (T : ScOperator c.φ.model.E c.F)
    (hT : Surjective (T 0)) {e : c.φ.model.E 0} (he : e ∈ c.φ.model.E.smooth)
    (hprinc : ∀ v ∈ c.U, c.principal f v = T 0 (v + e)) :
    T4zmFillerOnto B f x₀ := by
  have hdom : IsScDomain c.φ.model.E c.U := c.relOpen.isScDomain
  have hmem := scOperator_mem T
  have hcd := scOperator_contDiff T
  have hg := ncMap_isScSmooth_shift he hmem hcd
  have hgU : IsScSmooth c.U (ncMap_shift (T 0) e) := hg.of_subset hdom (subset_univ _)
  have hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f)
      (ncMap_shift (T 0) e) := by
    have h := isFilling2021_of_R_eq_self c.relOpen c.isRetraction hR h0 hgU
    obtain ⟨hr, hgerm⟩ := isFilling2021_iff.1 h
    exact isFilling2021_iff.2 ⟨hr, hgerm.congr c.relOpen c.isRetraction h0
      (fun v hv => (hprinc v (mem_U_of_mem_O c.isRetraction hv)).symm) fun _ _ => rfl⟩
  have h0l : (0 : c.φ.model.E 1) ∈ c.φ.model.E.lvlSet c.U 1 := by
    change c.φ.model.E.toBase 1 0 ∈ c.U; rw [map_zero]; exact h0
  have key : scDeriv c.U (ncMap_shift (T 0) e) (0 : c.φ.model.E 1) = T 0 :=
    (scDeriv_eqOn_of_subset hdom (subset_univ _) hg.isSc1 h0l).trans
      ((ncMap_scDeriv_shift he hmem hcd 0).trans (scDeriv_scOperator T isOpen_univ (mem_univ _)))
  refine ⟨c, hc, hx, hx0, hC, h0, ncMap_shift (T 0) e, hfill, hgU, ?_⟩
  rw [key]
  exact hT

end Shift

/-! ### 2. The pulled-back bundle `f*(E₀ ◁ F) → O` -/

section ConstPull

open Polyfold.StrongRetr Polyfold.StrongBundle

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {E F : ScBanach}
  {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)

include hψ in
/-- A surjective filling of `q ↦ (q, (0, k(q)))` at `x₀`, from a chart `ψ` of `O` centred at
`x₀` with `C = E₀` and open model, in which `k` reads `v ↦ T₀(v + e)` with `T₀` onto. -/
theorem t4zm_cp_fillerOnto (k : Ψ.O → F 0) (hC : ψ.model.C = univ) (hOo : IsOpen ψ.model.O)
    {x₀ : Ψ.O} (hx : x₀ ∈ ψ.source) (hx0 : ψ x₀ = 0) (T : ScOperator ψ.model.E F)
    (hT : Surjective (T 0)) {e : ψ.model.E 0} (he : e ∈ ψ.model.E.smooth)
    (hk : ∀ v ∈ ψ.model.O, k (ψ.symm v) = T 0 (v + e)) :
    T4zmFillerOnto (cpB Ψ E F) (cpSec Ψ E F k) x₀ := by
  have hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O := by
    rw [hC]; exact relOpen_of_isOpen hOo
  have h0 : (0 : ψ.model.E 0) ∈ ψ.model.O := by
    rw [← ψ.image_source]; exact ⟨x₀, hx, hx0⟩
  exact t4zm_fillerOnto_of_shift (c := (cpChartData ψ hψ hO).toChart (cpSec Ψ E F k x₀))
    (cpChartData_isChart hψ hO _) hx hx0 h0 (fun _ => rfl) hC T hT he fun v hv => hk v hv

end ConstPull

/-! ### 3. The smooth chart `Λ₀ × E₀ / Λ'` -/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1) [Nonempty Λ₀]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "ΨT" => torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "F₀" => fibSc J A δ h0 hmono

/-- `(c, v) ↦ Dv` is onto on level `0` (`D = ∂̄_{J₀}` on `sphere3` is onto). -/
theorem t4zm_t4Op_surjective (hδ : 0 < δ 0) : Surjective (t4Op J G δ h0 hmono 0) := by
  intro y
  obtain ⟨v, hv⟩ := crSc_surjective J G δ h0 hmono hδ 0 y
  exact ⟨((0 : ℂ), v), hv⟩

/-- **A surjective filling at every smooth point of the smooth chart** `Λ₀ × E₀ / Λ'`, where
`∂̄_J` reads `(c, v) ↦ Dv` in the re-centred product chart. -/
theorem t4zm_torus4CR_fillerOnto (hδ : 0 < δ 0) (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    T4zmFillerOnto (cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torus4CR L J G δ h0 hmono)) x₀ := by
  obtain ⟨κ, a, rfl, he⟩ := torus4_smooth_chart Λ₀ hΛ L hsq hskew A δ h0 hmono d _ hx
  exact t4zm_cp_fillerOnto (Ψ := ΨT) (E := E₀) (F := F₀)
    (ψ := t4RChart L A δ h0 hmono κ a _ he) (t4RChart_isChart L κ a _ he)
    (torus4CR L J G δ h0 hmono)
    (t4RChart_model_C L κ a _ he) (t4RChart_isOpen_O L κ a _ he) (mem_t4RChart_source L κ a he)
    (t4RChart_apply_self L κ a he) (t4Op J G δ h0 hmono)
    (t4zm_t4Op_surjective J A G δ h0 hmono hδ) he fun v _ => torus4CR_t4Chart_symm L J G κ a _

end Smooth

/-! ### 4. The nodal charts: `a = 0` -/

section Node

open Polyfold.StrongBundle Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "EE" => linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "QP" => saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "BQ" => StrongBundle.pullback (saBundle J hsm G δ h0 hmono hA hδ hδ0 hG)
  (t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- **Every smooth point of a nodal chart lies in a strong bundle chart with `C = E₀`**: the
pulled-back chart re-centred there. -/
theorem t4zm_node_chartUniv (x₀ : ULift.{1} OQ) (hx : x₀ ∈ (QP).smoothSet) :
    ∃ c, (BQ).IsChart c ∧ x₀ ∈ c.φ.source ∧ c.φ.model.C = univ := by
  have he := t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx
  set q₀ := t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG x₀
  obtain ⟨hc, hxs, -⟩ := t4nf_chart q J hsm G δ h0 hmono hA hδ hδ0 hG hx q₀
  refine ⟨_, hc, hxs, ?_⟩
  exact ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) _

/-- **The linearization at the nodal points `a = 0` is onto**: at a smooth point `(0, η₀)` of a
nodal chart, the filling `g(v) = fGlue(v + (0, η₀))` has `Dg(0)(0, k) = D k`, and `D = ∂̄_{J₀}`
on the two spheres joined at the node is onto. -/
theorem t4zm_node_fillerOnto_zero (x₀ : ULift.{1} OQ) (hx : x₀ ∈ (QP).smoothSet)
    (ha : x₀.down.1.1 = 0) :
    T4zmFillerOnto (BQ) (t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG) x₀ := by
  have he := t4nf_smooth q J hsm G δ h0 hmono hA hδ hδ0 hG hx
  have heq := x₀.down.2
  set q₀ := t4nfSec q J hsm G δ h0 hmono hA hδ hδ0 hG x₀
  obtain ⟨hc, hxs, hx0⟩ := t4nf_chart q J hsm G δ h0 hmono hA hδ hδ0 hG hx q₀
  have hUo := isOpen_t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have hmaps := t4nf_mapsTo q J hsm G δ h0 hmono hA hδ hδ0 hG he
  have h0U := t4nf_zero_mem_RZ q J hsm G δ h0 hmono hA hδ hδ0 hG he heq
  refine ⟨_, hc, hxs, hx0,
    ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) _, h0U,
    fun v : EE 0 => FG (v + x₀.down.1),
    t4nf_fill q J hsm G δ h0 hmono hA hδ hδ0 hG he heq q₀,
    t4nf_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps, ?_⟩
  obtain ⟨e', he'⟩ := (EE).mem_smooth_iff.1 he 1
  have h01 : (0 : EE 1) ∈ (EE).lvlSet (t4nfRZ q J hsm G δ h0 hmono hA hδ hδ0 hG he).U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0U
  have hnot : ¬ GlueSmall hG ((0 : EE 1).1 + x₀.down.1.1) := by
    rw [ha, add_zero]; exact fun h => h.1 rfl
  intro y
  obtain ⟨k, hk⟩ := crLvN_zero_surjective J hsm G δ h0 hmono hA hδ hδ0 hG y
  refine ⟨((0 : ℂ), k), ?_⟩
  have h := t4nf_levelDeriv J hsm G δ h0 hmono hA hδ hδ0 hG he hUo hmaps (m := 0) h01 he' k
  rw [levelDeriv_zero, glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG hnot] at h
  exact h.trans hk

end Node

end GWMemoir
