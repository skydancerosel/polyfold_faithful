import GWMemoir.TorusInputsBump
import GWMemoir.P1SmUnif
import GWMemoir.P1NP312Unif
import GWMemoir.P1NDens
import GWMemoir.P1TripOne
import GWMemoir.P1CornerUnif
import GWMemoir.P1SmSm

/-!
# `∂Z_{0,3}(ℙ¹, [ℙ¹]) = ∅` and sc-smooth bump functions, from the chart types

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: `Z`
without boundary, and the bump functions of the perturbation theory), for genus `0`, three
marked points and `Q = ℙ¹ = S²`, read through the 2021 book, Definitions 2.4.1, 16.1.5 (1),
16.1.17 and 17.1.30, Proposition 5.5.8 and Theorem 5.5.7 (pp. 195–196).

Both properties are properties of the M-polyfolds of the uniformizers of the construction: the
degeneracy functor `d` of Definition 17.1.30 is `d_O(q)` on the image of a uniformizer of `F` and
`0` off the footprints, and the model of a covering family is a disjoint union of the
uniformizers' M-polyfolds.  So it suffices that every point of every chart M-polyfold has
degeneracy index `0` and lies in a chart whose model has a level-`0` norm dominated by a Hilbert
norm (`P1ChartGood`).  This holds for every chart type of `Z_{0,3}(ℙ¹, [ℙ¹])`:

* the smooth chart `Conf₃(S²) × (H₀ ∩ B_r)` (`p1SmPoly`): a finite-dimensional manifold without
  boundary times an open subset of `H₀`, a closed subspace of the block space;
* the charts at a ghost bubble (`p1NPoly`, `p1NPolyU`), the tree charts (`ntPoly`), the charts at
  `D₁₂₃` (`p1tuPoly`, `p1t1Poly`) and the corner charts (`p1cuPoly`): sc-smooth retracts of
  `V ⊕ E_c` with `V` finite-dimensional and `C = V × E_c` (no corner), `E_c` a closed subspace of
  the block space.

The block space is a finite product of the Hilbert spaces `H^{3,δ₀}(ℝ × S¹)` and `ℝ` with the
maximum of the block norms, dominated by the sum of the squares (`quadDominated_blocks`); a
finite-dimensional normed space is dominated through any linear isomorphism with a Euclidean
space (`quadDominated_of_finiteDimensional`).

## Main statements

* `P1ChartGood P`: `d_X(x) = 0` and a chart at `x` with `QuadDominated (E 0)`, for every `x`;
  `P1ChartGood.prod`, `p1_chartGood_manifold`, `p1_chartGood_retract`;
* `quadDominated_of_finiteDimensional`, `quadDominated_blocks`, `quadDominated_ofSubspace`,
  **`quadDominated_p1H0`**, **`quadDominated_ntEuSc`**, `quadDominated_p1NEuSc`,
  `quadDominated_parDom`;
* `p1_degIndex_sm`, `p1_degIndex_node`, `p1_degIndex_tree`, `p1_degIndex_trip`,
  `p1_degIndex_trip1`, `p1_degIndex_corner`: `d = 0` on every chart type; `p1_chartGood_*`: the
  charts satisfy `P1ChartGood`, also through the uniformizers (`p1SmUnif`, `p1npUnif`,
  `p1TripUnif`, `p1t1Unif`, `p1CornerUnif`);
* **`p1_boundary_of_charts`**, **`p1_admitsBumpFunctions_of_charts`**: for every construction of
  the polyfold of stable maps of `GWMemoir.Bundle` and every strong bundle over it, if every
  uniformizer of `F` has an M-polyfold with `P1ChartGood`, then `∂Z = ∅` and `Z` admits
  sc-smooth bump functions;
* `p1_chartGood_t4gUC`: on the union construction `t4gUC` the hypothesis reduces to the
  uniformizers `Ψᵢ` of the family, which holds when each `Ψᵢ` is one of the chart uniformizers
  (`p1_chartGood_smUnif`, `p1_chartGood_npUnif`, `p1_chartGood_tripUnif`,
  `p1_chartGood_trip1Unif`, `p1_chartGood_cornerUnif`); witness `p1_chartGood_t4gUC_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Norms dominated by a Hilbert norm -/

section Quad

/-- **A finite-dimensional normed space is dominated by a Hilbert norm**: `‖v‖ ≤ c ‖T v‖` for a
linear isomorphism `T` onto a Euclidean space. -/
theorem quadDominated_of_finiteDimensional (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : QuadDominated V := by
  let T : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  let Tl : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := T
  let c : ℝ := ‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V)‖
  refine ⟨(c ^ 2) • (innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).bilinearComp
    Tl Tl, fun v => ?_⟩
  have h1 : ‖v‖ ≤ c * ‖T v‖ := by
    calc ‖v‖ = ‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V) (T v)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ c * ‖T v‖ := ContinuousLinearMap.le_opNorm _ _
  have e : ((c ^ 2) • (innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).bilinearComp
      Tl Tl) v v = c ^ 2 * ‖T v‖ ^ 2 := by
    change c ^ 2 * inner ℝ (T v) (T v) = _
    rw [real_inner_self_eq_norm_sq]
  rw [e]
  calc ‖v‖ ^ 2 ≤ (c * ‖T v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * ‖T v‖ ^ 2 := by ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- **The block space of any section atlas is dominated by a Hilbert norm**: the sum of the
squares of the block norms (memoir p. 66). -/
theorem quadDominated_blocks (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : QuadDominated ((blocks A δ h0 hmono) 0) :=
  QuadDominated.prod (QuadDominated.pi fun _ => quadDominated_H _ _)
    (QuadDominated.pi fun _ => QuadDominated.prod quadDominated_real (quadDominated_H _ _))

/-- An sc-subspace with the induced structure inherits the domination on level `0`. -/
theorem quadDominated_ofSubspace {W : ScBanach} (hW : QuadDominated (W 0))
    {S : Submodule ℝ (W 0)} (h : W.IsScSubspace S) : QuadDominated ((W.ofSubspace h) 0) :=
  hW.submodule _

/-- `V ⊕ E` with `V` finite-dimensional. -/
theorem quadDominated_parDom (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : ScBanach} (hW : QuadDominated (W 0)) :
    QuadDominated ((parDom V W) 0) :=
  QuadDominated.prod (quadDominated_of_finiteDimensional V) hW

/-- **`H₀ ⊆ H^{3,δ₀}_c(S², TS²)` is dominated by a Hilbert norm** (memoir pp. 66–68). -/
theorem quadDominated_p1H0 {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : QuadDominated ((p1H0 hA δ h0 hmono) 0) :=
  quadDominated_ofSubspace (quadDominated_ofSubspace (quadDominated_blocks A δ h0 hmono) _) _

/-- **`E_c` of a tree chart is dominated by a Hilbert norm.** -/
theorem quadDominated_ntEuSc {T : SphTree m} {c : NTCentre T} (C : NTChart T c) :
    QuadDominated ((ntEuSc C) 0) :=
  quadDominated_ofSubspace (quadDominated_blocks C.A C.δ C.h0 C.hmono) _

/-- **`E_{u₀}` of a chart at a ghost bubble is dominated by a Hilbert norm.** -/
theorem quadDominated_p1NEuSc {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) : QuadDominated ((p1NEuSc hA δ h0 hmono hD) 0) :=
  quadDominated_ofSubspace (quadDominated_blocks A δ h0 hmono) _

end Quad

/-! ## 2. Charts of index `0` with dominated norms -/

section Good

universe u v

/-- **Every point has degeneracy index `0` and lies in a chart whose model has level-`0` norm
dominated by a Hilbert norm** (2021 Definition 2.4.1 and the hypothesis of the proof of
Proposition 5.5.8). -/
def P1ChartGood {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (P : MPolyfold X) : Prop :=
  ∀ x, P.degIndex x = 0 ∧
    ∃ φ : MChart X, P.IsChart φ ∧ x ∈ φ.source ∧ QuadDominated (φ.model.E 0)

/-- `P1ChartGood` is closed under products (Exposition Lemma 4.D, `degIndex_prod_le`). -/
theorem P1ChartGood.prod {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    [ParacompactSpace (X × Y)] {P : MPolyfold X} {Q : MPolyfold Y} (hP : P1ChartGood P)
    (hQ : P1ChartGood Q) : P1ChartGood (P.prod Q) := by
  rintro ⟨x, y⟩
  obtain ⟨hx0, φ, hφ, hx, hqx⟩ := hP x
  obtain ⟨hy0, ψ, hψ, hy, hqy⟩ := hQ y
  refine ⟨?_, φ.prod ψ, hφ.prod hψ, ⟨hx, hy⟩, QuadDominated.prod hqx hqy⟩
  have h := MPolyfold.degIndex_prod_le P Q x y
  rw [hx0, hy0] at h
  omega

/-- **A finite-dimensional manifold without boundary** (`manifoldMPolyfold`): its charts have
`C = F`. -/
theorem p1_chartGood_manifold {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) :
    P1ChartGood (manifoldMPolyfold I M h) := fun x =>
  ⟨Nat.le_zero.1 (((manifoldMPolyfold I M h).degIndex_le (isChart_manifoldChart_chartAt h x)
      (mem_manifoldChart_chartAt_source h x)).trans (le_of_eq (Polyfold.degIndex_univ _ _))),
    _, isChart_manifoldChart_chartAt h x, mem_manifoldChart_chartAt_source h x,
    quadDominated_of_finiteDimensional F⟩

/-- **An sc-smooth retract `O` of `W` with `C = W`** (`saUPolyR`), for `W` dominated on level `0`:
its one chart has `C = W`, so `d = 0`. -/
theorem p1_chartGood_retract {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O)
    (hC : C = univ) (hW : QuadDominated (W 0)) (o₀ : O) : P1ChartGood (saUPolyR hO o₀) := by
  subst hC
  have hch : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) := by
    intro ψ hψ
    rw [mem_singleton_iff.1 hψ]
    exact MChart.compatible_self _
  exact fun x => ⟨Nat.le_zero.1 (((saUPolyR hO o₀).degIndex_le hch (mem_univ x)).trans
    (le_of_eq (Polyfold.degIndex_univ _ _))), _, hch, mem_univ x, hW⟩

/-- The retracts of the nodal charts live in `V ⊕ E` with `C = V × E`. -/
theorem p1_chartGood_parRetract {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : ScBanach} {O : Set ((parDom V W) 0)}
    (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (hW : QuadDominated (W 0)) (o₀ : O) :
    P1ChartGood (saUPolyR hO o₀) :=
  p1_chartGood_retract hO univ_prod_univ (quadDominated_parDom V hW) o₀

end Good

/-! ## 3. The chart types of `Z_{0,3}(ℙ¹, [ℙ¹])` -/

section Charts

/-! ### The smooth chart `Conf₃(S²) × (H₀ ∩ B_r)` -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The smooth chart satisfies `P1ChartGood`**: `Conf₃(S²)` is a manifold without boundary, and
`H₀ ∩ B_r` is open in `H₀`. -/
theorem p1_chartGood_sm {r : ℝ} (hr : 0 < r) : P1ChartGood (p1SmPoly hA δ h0 hmono hr) :=
  P1ChartGood.prod (p1_chartGood_manifold _)
    (p1_chartGood_retract _ rfl (quadDominated_p1H0 hA δ h0 hmono) _)

/-- **`d = 0` on the smooth chart.** -/
theorem p1_degIndex_sm {r : ℝ} (hr : 0 < r) (z : p1SmO hA δ h0 hmono r) :
    (p1SmPoly hA δ h0 hmono hr).degIndex z = 0 :=
  (p1_chartGood_sm hA δ h0 hmono hr z).1

end Sm

/-! ### The charts at a ghost bubble -/

section Node

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The chart at a ghost bubble satisfies `P1ChartGood`**: `O ⊆ ℂ ⊕ E_{u₀}` with
`C = ℂ × E_{u₀}`. -/
theorem p1_chartGood_node {r : ℝ} (hr : 0 < r) :
    P1ChartGood (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr) :=
  p1_chartGood_parRetract (V := ℂ) _ (quadDominated_p1NEuSc hA δ h0 hmono hD) _

/-- **`d = 0` on the chart at a ghost bubble.** -/
theorem p1_degIndex_node {r : ℝ} (hr : 0 < r)
    (z : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)) :
    (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr).degIndex z = 0 :=
  (p1_chartGood_node hA δ h0 hmono hD hG hσ hδ0 hβ hr z).1

/-- The same for the chart on `E_{u₀}` with the density proved (`p1NPolyU`). -/
theorem p1_chartGood_nodeU (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) {r : ℝ}
    (hr : 0 < r) : P1ChartGood (p1NPolyU hA δ h0 hmono hG hδ hδ0 hσ hβ hr) :=
  p1_chartGood_node hA δ h0 hmono _ hG hσ hδ0 hβ hr

end Node

/-! ### The tree charts -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

/-- **Every tree chart satisfies `P1ChartGood`**: `O ⊆ ℂ^k ⊕ E_c` with `C = ℂ^k × E_c`. -/
theorem p1_chartGood_tree {r : ℝ} (hr : 0 < r) : P1ChartGood (ntPoly C hβ hr) :=
  p1_chartGood_parRetract _ (quadDominated_ntEuSc C) _

/-- **`d = 0` on every tree chart.** -/
theorem p1_degIndex_tree {r : ℝ} (hr : 0 < r) (z : ULift.{1} (ntO C hβ r)) :
    (ntPoly C hβ hr).degIndex z = 0 :=
  (p1_chartGood_tree C hβ hr z).1

end Tree

/-! ### The charts at `D₁₂₃` -/

section Trip

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) {Λ₀ : Set ℂ}
  (hΛ : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀)

/-- **The chart `O_T` at `D₁₂₃` satisfies `P1ChartGood`**: `O_T ⊆ (ℂ × ℂ^1) ⊕ E_c`. -/
theorem p1_chartGood_trip {r : ℝ} (hr : 0 < r) : P1ChartGood (p1tuPoly C hβ hΛ hκ hr) :=
  p1_chartGood_parRetract _ (quadDominated_ntEuSc C) _

/-- **`d = 0` on the chart `O_T` at `D₁₂₃`.** -/
theorem p1_degIndex_trip {r : ℝ} (hr : 0 < r) (z : ULift.{1} (p1tuO C hβ Λ₀ κ₀ r)) :
    (p1tuPoly C hβ hΛ hκ hr).degIndex z = 0 :=
  (p1_chartGood_trip C hβ hΛ hκ hr z).1

/-- **The cut chart `O_T ∩ {‖a‖ < ρ}` at `D₁₂₃` satisfies `P1ChartGood`.** -/
theorem p1_chartGood_trip1 {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    P1ChartGood (p1t1Poly C hβ hΛ hκ hr hρ) :=
  p1_chartGood_parRetract _ (quadDominated_ntEuSc C) _

/-- **`d = 0` on the cut chart at `D₁₂₃`.** -/
theorem p1_degIndex_trip1 {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (z : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ)) : (p1t1Poly C hβ hΛ hκ hr hρ).degIndex z = 0 :=
  (p1_chartGood_trip1 C hβ hΛ hκ hr hρ z).1

end Trip

/-! ### The corner charts -/

section Corner

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The corner chart `O_C` satisfies `P1ChartGood`**: `O_C ⊆ (ℂ × ℂ) ⊕ E_c`. -/
theorem p1_chartGood_corner {r : ℝ} (hr : 0 < r) : P1ChartGood (p1cuPoly C hβ hr) :=
  p1_chartGood_parRetract _ (quadDominated_ntEuSc C) _

/-- **`d = 0` on the corner chart.** -/
theorem p1_degIndex_corner {r : ℝ} (hr : 0 < r) (z : ULift.{1} (p1cuO C hβ r)) :
    (p1cuPoly C hβ hr).degIndex z = 0 :=
  (p1_chartGood_corner C hβ hr z).1

end Corner


/-! ### Through the uniformizers -/

section Unif

/-- **The uniformizer of the smooth chart** carries `p1SmPoly`. -/
theorem p1_chartGood_smUnif {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) :
    P1ChartGood (p1SmUnif hA δ h0 hmono hr hrR d).P :=
  p1_chartGood_sm hA δ h0 hmono hr

/-- **The uniformizer of the chart at a ghost bubble** carries `p1NPoly`. -/
theorem p1_chartGood_npUnif {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)
    {β : ℝ → ℝ} (hβ : IsCutoff β) (s : Fin 3) {c : p1Conf3} {r : ℝ}
    (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
    (h1 : ∀ j, A.s0 j = 1) :
    P1ChartGood (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).P :=
  p1_chartGood_node hA δ h0 hmono hD hG hσ hδ0 hβ _

/-- **The uniformizer of the chart at `D₁₂₃`** carries `p1tuPoly`. -/
theorem p1_chartGood_tripUnif (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ}
    {c : p1Conf3} {r : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
    (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
    (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀) :
    P1ChartGood (p1TripUnif C hle hβ hΛ hR hS hE h1 hΛo hκ).P :=
  p1_chartGood_trip C hβ hΛo hκ _

/-- **The uniformizer of the cut chart at `D₁₂₃`** carries `p1t1Poly`. -/
theorem p1_chartGood_trip1Unif (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ}
    {c : p1Conf3} {r ρ : ℝ}
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
    (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
    (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
    (hρ : 0 < ρ) :
    P1ChartGood (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).P :=
  p1_chartGood_trip1 C hβ hΛo hκ _ hρ

/-- **The uniformizer of the corner chart** carries `p1cuPoly`. -/
theorem p1_chartGood_cornerUnif (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ}
    (hR : P1coRad C κ r) (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3)) :
    P1ChartGood (p1CornerUnif C h1 hL hβ hR hD τ).P :=
  p1_chartGood_corner C hβ _

end Unif

/-! ### The union construction -/

section Union

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}

/-- **On the union construction `t4gUC`** (the intended form of `Z′`, `GWMemoir.P1Inputs`), every
uniformizer of `F` has an M-polyfold with `P1ChartGood` as soon as every `Ψᵢ` has: the lifted
uniformizers keep `O` and the M-polyfold. -/
theorem p1_chartGood_t4gUC (hΨ : ∀ i, P1ChartGood (Ψ i).P) :
    ∀ α, ∀ Φ ∈ (t4gUC Ob haut hfin Ψ).F α, P1ChartGood Φ.P := by
  rintro α _ ⟨i, rfl, -⟩
  exact hΨ i

/-- **Witness for the hypothesis of `p1_boundary_of_charts`**: the union construction of the two
smooth charts of radii `p1SmRad / 2` and `p1SmRad` (`p1ssR`). -/
theorem p1_chartGood_t4gUC_witness {A : SectionAtlas (E := E2) sphere3 ncMU}
    (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) :
    ∀ α, ∀ Φ ∈ (t4gUC (fun b => p1SmOb hA δ h0 hmono (p1ssR_le hA δ h0 hmono b) d)
        (p1ss_haut_witness hA δ h0 hmono d)
        (fun b => p1SmOb_finite hA δ h0 hmono (p1ssR_le hA δ h0 hmono b) d)
        (fun b => p1SmUnif hA δ h0 hmono (p1ssR_pos hA δ h0 hmono b)
          (p1ssR_le hA δ h0 hmono b) d)).F α, P1ChartGood Φ.P :=
  p1_chartGood_t4gUC fun _ => p1_chartGood_smUnif hA δ h0 hmono _ _ d

end Union

end Charts

/-! ## 4. `∂Z = ∅` and the bump functions -/

section Glob

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
  Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb}

/-- **The degeneracy functor vanishes** (2021 Definition 17.1.30) when every uniformizer of `F`
has degeneracy index `0` everywhere: `d(α) = d_O(q)` for `Ψ(q) ≅ α`, and `d(α) = 0` off the
footprints. -/
theorem p1_degIndex_gct (hU : ∀ α, ∀ Ψ ∈ U.F α, P1ChartGood Ψ.P) (α : C.Obj) :
    (gwPolyfoldConstruction h310 H hCS hPF h322 h16).degIndex α = 0 := by
  by_cases h : ∃ (Ψ : (gwPolyfoldConstruction h310 H hCS hPF h322 h16).Unif) (q : Ψ.1.O),
      C.toGroupoidStr.Isomorphic (Ψ.1.obj q) α
  · obtain ⟨Φ, q, hq⟩ := h
    rw [GCT.PolyfoldConstruction.degIndex_eq Φ hq]
    obtain ⟨β, hβ⟩ := Φ.2
    exact (hU β Φ.1.toUniformizer hβ q).1
  · unfold GCT.PolyfoldConstruction.degIndex
    exact dif_neg h

/-- **`∂Z = ∅`** (2021 Definitions 16.1.17, 17.1.30), for every strong bundle over `Z`, when
every uniformizer of `F` has an M-polyfold with `P1ChartGood`: by Theorem 17.1.26 the degeneracy
index of `|α|` is `d(α)`, and `d = 0` (`p1_degIndex_gct`). -/
theorem p1_boundary_of_charts (hU : ∀ α, ∀ Ψ ∈ U.F α, P1ChartGood Ψ.P)
    (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅ := by
  rw [polyfold_bundleOf]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Quotient.inductionOn with | h α => ?_
  change 1 ≤ PolyfoldClass.degIndex _ _ at hz
  erw [GCT.PolyfoldConstruction.degIndex_polyfoldClass] at hz
  rw [p1_degIndex_gct hU α] at hz
  omega

/-- **`Z` admits sc-smooth bump functions** (2021 Definition 16.1.5 (1), Proposition 5.5.8 and
Theorem 5.5.7, pp. 195–196), for every strong bundle over `Z`, when every uniformizer of `F` has
an M-polyfold with `P1ChartGood`: the model of a covering family is a disjoint union of these
M-polyfolds. -/
theorem p1_admitsBumpFunctions_of_charts (hU : ∀ α, ∀ Ψ ∈ U.F α, P1ChartGood Ψ.P)
    (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions := by
  rw [polyfold_bundleOf]
  refine ⟨_, GCT.PolyfoldConstruction.polyfoldClass_eq _ (gwZhou hTF) cb.base, ?_⟩
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨k, z⟩ := x
  obtain ⟨α, hα⟩ := (cb.base.Ψ k).2
  obtain ⟨-, φ, hφ, hz, hq⟩ := hU α (cb.base.Ψ k).1.toUniformizer hα z
  exact ⟨MPolyfold.sigmaChart k φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

/-- **Both conclusions at once.** -/
theorem p1_boundary_bump_of_charts (hU : ∀ α, ∀ Ψ ∈ U.F α, P1ChartGood Ψ.P)
    (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅ ∧
      (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions :=
  ⟨p1_boundary_of_charts hU cb, p1_admitsBumpFunctions_of_charts hU cb⟩

end Glob

end GWMemoir
