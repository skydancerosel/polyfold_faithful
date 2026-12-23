import GWMemoir.G1YE7
import GWMemoir.G1YC3

/-!
# The family of the node chart and finitely many torus charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 71) and
Theorem 1.7 (p. 8), for stable maps into `Q = E / Λ` with one marked point, on the tori and the
nodal sphere, with null-homotopic map.

* `g1yeOb`: the objects of the node chart and of the torus charts over all shapes;
  **`g1yeOb_finite`**: the sets of isomorphisms between them are finite.
* **`g1yeCharts`**: for slices `D_i`, `i ∈ ι`, the family of uniformizers indexed by `Option ι`:
  the node chart for `none`, the torus chart over `D_i` for `some i`.
* **`g1yeChartsInv`**: the multiplier at the marked point as an invariant with values in `ℂˣ`.
* **`g1yeCharts_loc`**, `g1yeCharts_sc`, **`g1yeCharts_tf`**: the local transition property for all
  pairs, second countability, tangent-faithfulness at the smooth points for `E ≠ 0`.
* **`g1yeCharts_data`**: the conditions `G1ycData` for a finite family, given the covering and the
  closure condition.
* **`g1ye_witness`**: for every `E`, `Λ`, `J₀` all hypotheses hold together for a node chart and a
  slice `D` with an object over `a₀ ≠ 0` isomorphic to an object over `D`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- If `α` has finitely many automorphisms, there are finitely many isomorphisms `α → β`. -/
lemma g1ye_finite_iso_of_aut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ} {α β : StableMap om m k d}
    (h : Finite (StableMap.Iso α α)) : Finite (StableMap.Iso α β) := by
  rcases isEmpty_or_nonempty (StableMap.Iso α β) with he | ⟨⟨f⟩⟩
  · infer_instance
  · refine Finite.of_injective (fun g : StableMap.Iso α β => g.trans f.symm) fun g g' hg => ?_
    have := congrArg (fun i : StableMap.Iso α α => i.trans f) hg
    simpa only [StableMap.Iso.trans_assoc, StableMap.Iso.symm_trans, StableMap.Iso.trans_refl]
      using this

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1

/-! ## 1. The objects -/

/-- **The objects of the charts**: the maps `π_Λ ∘ (⊕_a η_v)` on the nodal sphere and on `S_a`, and
the maps `π_Λ ∘ (⊕_c η_w)` on the tori `T_τ`, `Re τ > 0`. -/
def g1yeOb : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0)) :=
  range NOb ∪ range ((TF).Psi hsq hskew (δ 0))

/-- **The sets of isomorphisms between the objects of the charts are finite.** -/
theorem g1yeOb_finite :
    ∀ α ∈ g1yeOb L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1,
      ∀ β' ∈ g1yeOb L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1, Finite (StableMap.Iso α β') := by
  rintro α (⟨z, rfl⟩ | ⟨z, rfl⟩) β' -
  · exact g1ye_finite_iso_of_aut (g1ydNObj_iso_finite L hsq hskew S j hD hS hF hδ0 hδ hβ z z)
  · exact g1ye_finite_iso_of_aut ((TF).finite_iso hsq hskew (δ 0) z z)

/-! ## 2. The family -/

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  (hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β))
  {ι : Type*} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))

/-- **The node chart and the torus charts over the slices `D_i`**, for the full subcategory on
every set of objects which contains theirs and has finite sets of isomorphisms. -/
def g1yeCharts (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) :
    Option ι → (gwSub Ob hfin).Uniformizer
  | none => g1ydN_unif L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN
  | some i => g1ye_torUnif L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin (hsl i) (hT i)

theorem g1yeCharts_lamCont (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) (i : Option ι) :
    G1yeLamCont (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i) :=
  match i with
  | none => g1ye_node_lamCont L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN
  | some i => g1ye_torUnif_lamCont L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin (hsl i) (hT i)

theorem g1yeCharts_lamSep (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) (i : Option ι) :
    G1yeLamSep (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i) :=
  match i with
  | none => g1ye_node_lamSep L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN
  | some i => g1ye_torUnif_lamSep L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin (hsl i) (hT i)

/-- **The multiplier at the marked point is an invariant of the family**, with values in `ℂˣ`:
multiplicative, continuous along `q ↦ Φ̂(g, q)`, and `1` on the isotropy only at the identity. -/
def g1yeChartsInv (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) :
    G1ycInv (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT) ℂˣ :=
  g1yeInv _ (g1yeCharts_lamCont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT)
    (g1yeCharts_lamSep L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT)

/-- **The local transition property of the family**, for every pair in one of the two orders. -/
theorem g1yeCharts_loc (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) (i i' : Option ι)
    (hne : i ≠ i') :
    G1ycLoc (g1yeChartsInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT) i i' ∨
      G1ycLoc (g1yeChartsInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT) i' i := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · exact absurd rfl hne
  · exact Or.inl (g1yeInv_loc (g1ye_node_tor_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin
      (hsl i') hN (hT i')))
  · exact Or.inr (g1yeInv_loc (g1ye_node_tor_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin
      (hsl i) hN (hT i)))
  · exact Or.inl (g1yeInv_loc (g1ye_torUnif_loc L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin
      (hsl i) (hsl i') (hT i) (hT i')))

theorem g1yeCharts_sc (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) (i : Option ι) :
    SecondCountableTopology
      (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i).O :=
  match i with
  | none => g1ydN_secondCountable L S j hD hF hδ0 hβ
  | some i => g1ye_torUnif_secondCountable L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin (hsl i)
      (hT i)

/-- **The family is tangent-faithful at the smooth points**, for `E ≠ 0`. -/
theorem g1yeCharts_tf [Nontrivial E] (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob) (i : Option ι) :
    ∀ y : (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i).P.SmoothLevel,
      IsTangentFaithfulAt
        (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i) y :=
  match i with
  | none => g1ydN_isTangentFaithfulAt L hsq hskew S j hD hS hF hδ0 hδ hβ hfin hN
  | some i => g1ye_torUnif_isTangentFaithfulAt L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 hfin (hsl i)
      (hT i)

/-- **The conditions `G1ycData` for the node chart and finitely many torus charts**, given the
covering and the closure condition. -/
theorem g1yeCharts_data [Nontrivial E] [Finite ι] (hN : range NOb ⊆ Ob)
    (hT : ∀ i z, (TF).sh z ∈ D i → (TF).Psi hsq hskew (δ 0) z ∈ Ob)
    (cov : G1ycCov (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT))
    (closed : G1ycClosed (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT)) :
    G1ycData (g1yeCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT)
      (g1yeChartsInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT) where
  cov := cov
  loc := g1yeCharts_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT
  closed := closed
  pf := g1ycPF_of_finite
  sc := g1yeCharts_sc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT
  tf i := g1yeCharts_tf L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hfin hsl hN hT i

end Family

/-! ## 3. A witness -/

/-- **A joint witness for the hypotheses**: for every `E`, `Λ` and `J₀` there are an atlas with
symmetry, a neck, weights, a cut-off function and a reference value `c` with all the hypotheses, a
slice `D` at some `τ₀` with compact closure, and a point `(a₀, [v₀])`, `a₀ ≠ 0`, of the node chart
whose stable map is isomorphic to that of a point over `D`; the set of objects `g1yeOb` contains
the objects of both charts and has finite sets of isomorphisms. -/
theorem g1ye_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
      (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
      (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) (β : ℝ → ℝ) (hβ : IsCutoff β) (c : ℂ)
      (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF) (τ₀ : G1ybSh) (D : Set G1ybSh)
      (_ : G1ybIsSlice τ₀ D) (x : gwIsoLF_O S j hD hF hδ0 hβ)
      (z : G1ydTO L S j hD hF hδ0 hβ hc1),
      (∀ α ∈ g1yeOb L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1,
        ∀ β' ∈ g1yeOb L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1, Finite (StableMap.Iso α β')) ∧
      IsCompact (closure D) ∧ x.down.1.1 ≠ 0 ∧ g1ye_sh L S j hD hF hδ0 hβ hc1 z ∈ D ∧
      Nonempty (StableMap.Iso
        (g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ (g1ydNP L S j hD hF hδ0 hβ x))
        ((g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).Psi hsq hskew (δ 0) z)) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have hδ0 := nodeWeights_spec.1
  have hδ := nodeWeights_spec.2.2 0
  have hβ := isCutoff_stdCutoff
  have hc0 := g1ya_ast_ne hF
  have hc1 := g1ya_ast_lt hF
  let x : gwIsoLF_O S j hD hF hδ0 hβ := ULift.up ⟨(g1ya_ast hF, 0), by
    change ‖g1ya_ast hF‖ < gwIsoKP_a1 A hF ∧ gwIsoLS_proj S j hβ hF hD (g1ya_ast hF) 0 = 0
    exact ⟨hc1, map_zero _⟩⟩
  have hx : x ∈ g1ya_dom S j hD hF hδ0 hβ (g1ya_ast hF) :=
    gwIsoPa_mem_W hc0 (gwIsoKP_a1_half hF hc1)
  obtain ⟨⟨α, β', f⟩, h1, h2, -⟩ :=
    g1ye_trIso L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hc0 hc1 x hx
  change α = _ at h1
  change β' = _ at h2
  subst h1 h2
  set z := g1ydTP L S j hD hF hδ0 hβ hc1 (g1ya_T S j hD hS hF hδ0 hβ hc0 hc1 hc0 hc1 x)
  obtain ⟨D, hsl, hDc, -⟩ :=
    g1yb_exists_slice (g1ye_sh L S j hD hF hδ0 hβ hc1 z) (W := univ) univ_mem
  exact ⟨A, S, j, nodeWeights, hδ0.le, nodeWeights_spec.2.1, hD, hS, hF, hδ0, hδ, _, hβ, _, hc0,
    hc1, _, D, hsl, x, z, g1yeOb_finite L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1, hDc, hc0,
    hsl.mem, ⟨f⟩⟩

end GWMemoir
