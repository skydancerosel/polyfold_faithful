import SFT.Orbit.OrbitTopology
import SFT.Orbit.OrbitGluingAction
import SFT.Orbit.ImprintingTame
import Polyfold.Chapter7.LocalDiffeo

/-!
# The M-polyfold `Y`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20 (= 3.57), Theorem 3.22 (1) (= 3.64 (1)), Proposition 3.23,
Definition 3.24, Proposition 3.25, Proposition 3.65; blueprint 12.4–12.6, 13.1.

* **`isImprinting_glueBar`**: `⊕̄ : V → Y` is an imprinting, with the coretractions `H` on `X` and `K` on `W`;
  **`yPolyfold D o hβ`**: the M-polyfold `Y`; `isScSmoothOn_glueBar`, `isScSmoothOn_corK`, `isScSmoothOn_corHY`.
* **Uniqueness.** `isScSmoothOn_yd_iff`: `g` on `Y` is sc-smooth iff `g ∘ ⊕̄` is; **`isScSmoothOn_of_coretraction`**: every other local
  coretraction for `⊕̄` is sc-smooth for this structure; `isScSmoothOn_yd_of_param`: it is enough to know `g ∘ ⊕̄` near the points
  `K(y)`; **`yPolyfold_unique`**: a structure for which `⊕̄` is sc-smooth and has sc-smooth local sections is this one;
  **`isImprinting_of_coretractions`**: a family of local coretractions which covers `Y` gives this structure.
* **`yPolyfold_isTame`**, **`yPolyfold_degIndex`**: `Y` is tame, and `d_Y(y) = 1` for `r̄(y) = 0`, `d_Y(y) = 0` for `r̄(y) > 0`.
* **`isScDiffeoOn_glued`**: `X` is open and has its original structure; **`isSubMPolyfold_node`**, `isScDiffeoOn_node`: `∂Z` is a
  sub-M-polyfold and has its original structure (Proposition 3.23).
* **`isScSmoothMap_rBarY`**, **`isSubmersive_rBarY`**, **`isScSmoothMap_aDecY`**, **`isScSmoothMap_coord_aBarY`** (Proposition 3.25);
  **`isScSmoothMap_vadd_yd`**, **`isScSmoothMap_smul_yd`**: the actions of `ℝ` and of the automorphism group (Proposition 3.65).

Two points of the text.  (a) In the proof of Theorem 3.20 the tameness is deduced from the statement that `τ = K ∘ ⊕̄` preserves `r` and
hence is a splicing.  `τ(r, u) = (r, τ_r(u))`, and the maps `τ_r` are not linear, so this does not hold as we read it.  Tameness is
proved here from the submersion `r̄` (Theorem 3.19 of the first part of the Notes).  (b) In the same place `d_X ≡ 1` is read as `d_X ≡ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Tameness of the building blocks -/

section Tame

/-- An M-polyfold with charts onto relatively open subsets of partial quadrants is tame. -/
theorem isTame_of_relOpen_charts {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
    (h : ∀ x, ∃ φ : MChart X, P.IsChart φ ∧ x ∈ φ.source ∧ IsRelOpenInQuadrant φ.model.E φ.model.C φ.model.O) : P.IsTame :=
  isTame_of_forall_exists_chart _ fun x => by
    obtain ⟨φ, h1, h2, h3⟩ := h x
    exact ⟨φ, h1, h2, ScRetraction.id h3, image_id _, ScRetraction.id_isTame _⟩

/-- The degeneracy index is `0` for the partial quadrant `C = E`. -/
theorem degIndex_whole (E : ScBanach) (x : E 0) : degIndex E univ x = 0 := by
  let T : ScIso E ((ScBanach.const (Fin 0 → ℝ)).prod E) :=
    { lvl := fun m => (ContinuousLinearEquiv.uniqueProd ℝ (E m) (Fin 0 → ℝ)).symm
      incl_comm := fun _ _ => Prod.ext (funext fun i => i.elim0) rfl }
  rw [degIndex_eq T (by ext x; simp [quadrant]) (mem_univ x)]
  simp [degIndexWith, quadrantDeg]

/-- An M-polyfold with charts without boundary has degeneracy index `0`. -/
theorem degIndex_eq_zero_of_charts {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X) {x : X}
    {φ : MChart X} (h : P.IsChart φ) (hx : x ∈ φ.source) (hC : φ.model.C = univ) : P.degIndex x = 0 := by
  refine Nat.le_zero.1 ((P.degIndex_le h hx).trans (le_of_eq ?_))
  change degIndex φ.model.E φ.model.C (φ x) = 0
  rw [hC]; exact degIndex_whole _ _

theorem scPolyfold_isTame (E : ScBanach) : (scPolyfold E).IsTame :=
  isTame_of_relOpen_charts _ fun x => ⟨scChart E, isChart_scChart E, mem_univ x, relOpen_univ_univ E⟩

theorem scPolyfold_degIndex (E : ScBanach) (x : E 0) : (scPolyfold E).degIndex x = 0 :=
  degIndex_eq_zero_of_charts _ (isChart_scChart E) (mem_univ x) rfl

theorem icoPolyfold_isTame : icoPolyfold.IsTame :=
  isTame_of_relOpen_charts _ fun x => ⟨_, icoPolyfold.isChart_of_mem (mem_singleton _), mem_univ x, isRelOpen_Ico⟩

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-- A manifold without boundary, as an M-polyfold, is tame with degeneracy index `0`. -/
theorem mfdPolyfold_isTame {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [I.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [ParacompactSpace M] : (manifoldMPolyfold I M (Homeomorph.refl M)).IsTame ∧
      ∀ x, (manifoldMPolyfold I M (Homeomorph.refl M)).degIndex x = 0 := by
  have h0 : ∀ x : M, x ∈ (manifoldChart I (Homeomorph.refl M) (chartAt H x)).source := fun x => mem_chart_source H x
  refine ⟨isTame_of_relOpen_charts _ fun x => ⟨_, isChart_manifoldChart_chartAt (Homeomorph.refl M) x, h0 x,
    isPartialQuadrant_univ _, _, (chartAt H x).isOpen_extend_target (I := I), (inter_univ _).symm⟩,
    fun x => degIndex_eq_zero_of_charts _ (isChart_manifoldChart_chartAt (Homeomorph.refl M) x) (h0 x) rfl⟩

theorem zdProd_isTame : (zdProdPolyfold D o).IsTame ∧ ∀ p, (zdProdPolyfold D o).degIndex p = 0 := by
  have h := isTame_prod (stdPolyfold D o.toEmbeddedOrbit) (scPolyfold (WeightedOrbit.sc o)) (mfdPolyfold_isTame I4 _).1 (scPolyfold_isTame _)
  exact ⟨h.1, fun p => (h.2 p.1 p.2).trans (by rw [scPolyfold_degIndex, add_zero]; exact (mfdPolyfold_isTame I4 _).2 _)⟩

lemma isLocalScDiffeo_zdHomeo₀ : (zdPolyfold D o).IsLocalScDiffeo (zdProdPolyfold D o) (zdHomeo₀ D o) := fun x =>
  ⟨univ, univ, _, mem_univ x, zdHomeo₀_smooth⟩

/-- `Z_D` is tame and has no boundary. -/
theorem zdPolyfold_isTame : (zdPolyfold D o).IsTame := isLocalScDiffeo_zdHomeo₀.isTame zdProd_isTame.1

theorem zdPolyfold_degIndex (u : ZD D o) : (zdPolyfold D o).degIndex u = 0 := by
  rw [← isLocalScDiffeo_zdHomeo₀.degIndex_eq u]; exact zdProd_isTame.2 _

variable (D o) in
/-- The M-polyfold `[0,1) × Z_D`. -/
abbrev izPolyfold : MPolyfold (Ico (0 : ℝ) 1 × ZD D o) := icoPolyfold.prod (zdPolyfold D o)

/-- `V` is tame and its degeneracy index is the one of `[0,1)`. -/
theorem vPolyfold_isTame : (vPolyfold D o).IsTame ∧ ∀ p : vSet D o, icoPolyfold.degIndex p.1.1 = (vPolyfold D o).degIndex p := by
  have h := isTame_prod icoPolyfold (zdPolyfold D o) icoPolyfold_isTame zdPolyfold_isTame
  have h1 : (vPolyfold D o).IsLocalScDiffeo (izPolyfold D o) Subtype.val := isLocalScDiffeo_val_of_isOpen isOpen_vSet _
  refine ⟨h1.isTame h.1, fun p => ?_⟩
  rw [← h1.degIndex_eq p]
  exact ((h.2 p.1.1 p.1.2).trans (by rw [zdPolyfold_degIndex, add_zero])).symm

end Tame

/-! ## 2. The structure -/

section Structure

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- The first coretraction `H` as a map on `Y`; only its values on `X` have a meaning. -/
def corHY (y : YD D o hβ) : Ico (0 : ℝ) 1 × ZD D o :=
  Sum.elim (fun u => (⟨0, le_rfl, one_pos⟩, u)) (corH hβ hγ₀ x₀ y₀) y

lemma corHY_glued (z : XD D o hβ) : corHY hβ hγ₀ x₀ y₀ (YD.glued hβ z) = corH hβ hγ₀ x₀ y₀ z := rfl

/-- `H(y) ∈ V` and `⊕̄(H(y)) = y`. -/
lemma corHY_mem (y : YD D o hβ) : corHY hβ hγ₀ x₀ y₀ y ∈ vSet D o ∧ glueBar hβ (corHY hβ hγ₀ x₀ y₀ y) = y := by
  induction y using YD.ind with
  | h0 u => exact ⟨zero_mem_vSet rfl u, glueBar_node hβ rfl⟩
  | h1 z => exact ⟨(corH_mem hβ hγ₀ x₀ y₀ z).1, glueBar_corH hβ hγ₀ x₀ y₀ z⟩

lemma vSet_inter_glueBar_glued : vSet D o ∩ glueBar hβ ⁻¹' range (YD.glued hβ) = vPos D o :=
  Set.ext fun q => and_congr_right fun _ => glueBar_mem_range_glued_iff hβ q

/-- `H ∘ ⊕̄` is sc-smooth on `V ∩ {r > 0}`. -/
lemma isScSmoothOn_corHY_glueBar : (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (corHY hβ hγ₀ x₀ y₀ ∘ glueBar hβ)
    (vSet D o ∩ glueBar hβ ⁻¹' range (YD.glued hβ)) := by
  rw [vSet_inter_glueBar_glued]
  exact (isScSmoothOn_corH_gluePos hβ hγ₀ x₀ y₀).congr fun q hq =>
    (congrArg (corHY hβ hγ₀ x₀ y₀) (glueBar_glued hβ hq.2)).symm

/-- **`⊕̄ : V → Y` is an imprinting** (Theorem 3.20): `V` is an open subset of the M-polyfold `[0,1) × Z_D`, `Y` has the quotient topology,
which is metrizable, and `⊕̄` has the coretractions `H` on `X` and `K` on `W`. -/
theorem isImprinting_glueBar : IsImprinting (vPolyfold D o) (fun p : vSet D o => glueBar hβ p.1) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  refine isImprinting_of_isOpen (P := izPolyfold D o) isOpen_vSet (isQuotientMap_glueBar hβ) inferInstance fun y => ?_
  rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
  · exact ⟨_, corK hβ hγ₀ A, h, isOpen_wSet hβ hγ₀ A, fun y _ => ⟨corK_mem_vSet hβ hγ₀ A y, glueBar_corK hβ hγ₀ A y⟩,
      isScSmoothOn_corK_glueBar hβ hγ₀ A⟩
  · exact ⟨_, corHY hβ hγ₀ (Classical.arbitrary _) (Classical.arbitrary _), h, isOpen_range_glued hβ,
      fun y _ => corHY_mem hβ hγ₀ _ _ y, isScSmoothOn_corHY_glueBar hβ hγ₀ _ _⟩

variable (D o) in
/-- **The M-polyfold `Y_{D,φ}(ℝ × ℝᴺ, γ̄)`** (Theorem 3.20, Definitions 3.21, 3.63): `Y` with the structure imprinted by `⊕̄ : V → Y`. -/
def yPolyfold : MPolyfold (YD D o hβ) := (isImprinting_glueBar (D := D) (o := o) hβ).toMPolyfold

theorem isImprintedStructure_glueBar :
    IsImprintedStructure (vPolyfold D o) (fun p : vSet D o => glueBar hβ p.1) (yPolyfold D o hβ) :=
  (isImprinting_glueBar hβ).isImprintedStructure

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}

/-- Sc-smoothness on `V`, as a subset of `[0,1) × Z_D` and as a space. -/
lemma isScSmoothOn_vSet_iff {f : Ico (0 : ℝ) 1 × ZD D o → Z} {O : Set (Ico (0 : ℝ) 1 × ZD D o)} (hO : O ⊆ vSet D o) :
    (vPolyfold D o).IsScSmoothOn S (fun p : vSet D o => f p.1) (Subtype.val ⁻¹' O) ↔ (izPolyfold D o).IsScSmoothOn S f O := by
  classical
  refine ⟨fun h => ?_, fun h => IsScSmoothOn.comp h (isScSmoothMap_v_val.mono
    (h.isOpen.preimage continuous_subtype_val) (subset_univ _)) fun p hp => hp⟩
  have hO' : IsOpen O := by
    have h1 := isOpen_vSet.isOpenMap_subtype_val _ h.isOpen
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hO] at h1
  refine IsScSmoothOn.of_locally hO' fun q₀ hq₀ => ⟨O, hO', hq₀, subset_rfl, ?_⟩
  let j : Ico (0 : ℝ) 1 × ZD D o → vSet D o := fun q => if h : q ∈ vSet D o then ⟨q, h⟩ else ⟨q₀, hO hq₀⟩
  have hj : ∀ q ∈ O, (j q : Ico (0 : ℝ) 1 × ZD D o) = q := fun q hq => by simp only [j, dif_pos (hO hq)]
  have h2 : (izPolyfold D o).IsScSmoothOn (vPolyfold D o) j O :=
    isScSmoothOn_subPolyfold_of_val _ ((isScSmoothMap_id.mono hO' (subset_univ _)).congr fun q hq => (hj q hq).symm)
  exact (IsScSmoothOn.comp h h2 fun q hq => by rw [mem_preimage, hj q hq]; exact hq).congr fun q hq => congrArg f (hj q hq)

/-- **`⊕̄ : V → Y` is sc-smooth.** -/
theorem isScSmoothOn_glueBar : (izPolyfold D o).IsScSmoothOn (yPolyfold D o hβ) (glueBar hβ) (vSet D o) :=
  (isScSmoothOn_vSet_iff subset_rfl).1 ((isImprintedStructure_glueBar hβ).isScSmoothMap.mono
    (isOpen_vSet.preimage continuous_subtype_val) (subset_univ _))

/-- **Maps on `Y`**: `g` is sc-smooth on the open set `O` iff `g ∘ ⊕̄` is sc-smooth on `V ∩ ⊕̄⁻¹(O)`. -/
theorem isScSmoothOn_yd_iff {g : YD D o hβ → Z} {O : Set (YD D o hβ)} (hO : IsOpen O) :
    (yPolyfold D o hβ).IsScSmoothOn S g O ↔ (izPolyfold D o).IsScSmoothOn S (g ∘ glueBar hβ) (vSet D o ∩ glueBar hβ ⁻¹' O) := by
  rw [(isImprintedStructure_glueBar hβ).isScSmoothOn_iff hO, ← isScSmoothOn_vSet_iff (f := g ∘ glueBar hβ) inter_subset_left]
  have e : (Subtype.val ⁻¹' (vSet D o ∩ glueBar hβ ⁻¹' O) : Set (vSet D o)) = (fun p : vSet D o => glueBar hβ p.1) ⁻¹' O :=
    Set.ext fun p => ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩
  rw [e]; exact Iff.rfl

theorem isScSmoothMap_yd_iff {g : YD D o hβ → Z} : (yPolyfold D o hβ).IsScSmoothMap S g ↔
    (izPolyfold D o).IsScSmoothOn S (g ∘ glueBar hβ) (vSet D o) := by
  have h := isScSmoothOn_yd_iff (S := S) hβ (g := g) isOpen_univ
  rwa [preimage_univ, inter_univ] at h

/-- **Maps into `Y`** are sc-smooth if they have local sc-smooth lifts to `V`. -/
theorem isScSmoothOn_into_yd {f : Z → YD D o hβ} {U : Set Z} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∃ (O : Set Z) (g : Z → Ico (0 : ℝ) 1 × ZD D o), z ∈ O ∧ S.IsScSmoothOn (izPolyfold D o) g O ∧
      ∀ w ∈ O, g w ∈ vSet D o ∧ glueBar hβ (g w) = f w) : S.IsScSmoothOn (yPolyfold D o hβ) f U :=
  IsScSmoothOn.of_locally hU fun z hz => by
    obtain ⟨O, g, h1, h2, h3⟩ := hf z hz
    exact ⟨O ∩ U, h2.isOpen.inter hU, ⟨h1, hz⟩, inter_subset_right, (IsScSmoothOn.comp (isScSmoothOn_glueBar hβ)
      (h2.mono (h2.isOpen.inter hU) inter_subset_left) fun w hw => (h3 w hw.1).1).congr fun w hw => (h3 w hw.1).2⟩

/-- **Every local coretraction for `⊕̄` is sc-smooth for the structure of `Y`**: if `O ⊂ Y` is open, `L : O → V` satisfies `⊕̄ ∘ L = id` and
`L ∘ ⊕̄` is sc-smooth on `V ∩ ⊕̄⁻¹(O)`, then `L` is an sc-diffeomorphism of `O` onto the sc-smooth retract `L(O)`, in the sense that `L` and
`⊕̄` are sc-smooth and `⊕̄ ∘ L = id`. -/
theorem isScSmoothOn_of_coretraction {O : Set (YD D o hβ)} (hO : IsOpen O) {L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o}
    (hL : (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (L ∘ glueBar hβ) (vSet D o ∩ glueBar hβ ⁻¹' O)) :
    (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) L O := (isScSmoothOn_yd_iff hβ hO).2 hL

/-- **`H` is sc-smooth on `X`.** -/
theorem isScSmoothOn_corHY : (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (corHY hβ hγ₀ x₀ y₀) (range (YD.glued hβ)) :=
  isScSmoothOn_of_coretraction hβ (isOpen_range_glued hβ) (isScSmoothOn_corHY_glueBar hβ hγ₀ x₀ y₀)

/-- **`K` is sc-smooth on `W`**, the points with `r = 0` included. -/
theorem isScSmoothOn_corK : (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (corK hβ hγ₀ A) (wSet hβ hγ₀ A) :=
  isScSmoothOn_of_coretraction hβ (isOpen_wSet hβ hγ₀ A) (isScSmoothOn_corK_glueBar hβ hγ₀ A)

/-- **A test near the points `K(y)`**: if `g ∘ ⊕̄` is sc-smooth on an open set `𝒪 ⊂ V`, then `g` is sc-smooth on the open set
`{y ∈ W | K(y) ∈ 𝒪}`; the set `𝒪` need not be a union of fibres of `⊕̄`.  If `𝒪` contains `{0} × Z_D` this is a neighbourhood of `∂Z`. -/
theorem isScSmoothOn_yd_of_param {g : YD D o hβ → Z} {𝒪 : Set (Ico (0 : ℝ) 1 × ZD D o)}
    (hg : (izPolyfold D o).IsScSmoothOn S (g ∘ glueBar hβ) 𝒪) :
    (yPolyfold D o hβ).IsScSmoothOn S g (wSet hβ hγ₀ A ∩ corK hβ hγ₀ A ⁻¹' 𝒪) := by
  have hO := (continuousOn_corK (D := D) hβ hγ₀ A).isOpen_inter_preimage (isOpen_wSet hβ hγ₀ A) hg.isOpen
  exact (IsScSmoothOn.comp hg ((isScSmoothOn_corK hβ hγ₀ A).mono hO inter_subset_left) fun y hy => hy.2).congr
    fun y _ => congrArg g (glueBar_corK hβ hγ₀ A y)

/-- **Uniqueness of the structure** (Theorem 3.20): every M-polyfold structure `Q` on the topological space `Y` for which `⊕̄ : V → Y` is
sc-smooth, and every point has a neighbourhood with an sc-smooth section `L` of `⊕̄`, is the structure `yPolyfold`. -/
theorem yPolyfold_unique {Q : MPolyfold (YD D o hβ)} (h1 : (izPolyfold D o).IsScSmoothOn Q (glueBar hβ) (vSet D o))
    (h2 : ∀ y, ∃ (O : Set (YD D o hβ)) (L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o), y ∈ O ∧ Q.IsScSmoothOn (izPolyfold D o) L O ∧
      ∀ y ∈ O, L y ∈ vSet D o ∧ glueBar hβ (L y) = y) : (yPolyfold D o hβ).atlas.Equiv Q.atlas := by
  refine atlas_equiv_of_isScSmoothMap_id ((isScSmoothMap_yd_iff hβ).2 h1) ?_
  refine isScSmoothOn_into_yd hβ isOpen_univ fun y _ => ?_
  obtain ⟨O, L, h3, h4, h5⟩ := h2 y
  exact ⟨O, L, h3, h4, h5⟩

/-- **Any family of local coretractions gives this structure.**  Let `(O, L)` range over local coretractions for `⊕̄`: `O ⊂ Y` open,
`L(O) ⊂ V`, `⊕̄ ∘ L = id` on `O`, `L ∘ ⊕̄` sc-smooth on `V ∩ ⊕̄⁻¹(O)`; the sets `O` cover `Y`.  If `Q` is an M-polyfold structure on `Y` for
which the maps `L` and `⊕̄` are sc-smooth, then `Q` is the structure `yPolyfold`; and there is such a `Q` for the given family, namely
`yPolyfold`. -/
theorem isImprinting_of_coretractions {ι : Type*} (O : ι → Set (YD D o hβ)) (L : ι → YD D o hβ → Ico (0 : ℝ) 1 × ZD D o)
    (hO : ∀ i, IsOpen (O i)) (hc : ∀ y, ∃ i, y ∈ O i) (hL : ∀ i, ∀ y ∈ O i, L i y ∈ vSet D o ∧ glueBar hβ (L i y) = y)
    (hs : ∀ i, (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (L i ∘ glueBar hβ) (vSet D o ∩ glueBar hβ ⁻¹' O i)) :
    (∀ i, (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) (L i) (O i)) ∧
    ∀ Q : MPolyfold (YD D o hβ), (izPolyfold D o).IsScSmoothOn Q (glueBar hβ) (vSet D o) →
      (∀ i, Q.IsScSmoothOn (izPolyfold D o) (L i) (O i)) → (yPolyfold D o hβ).atlas.Equiv Q.atlas :=
  ⟨fun i => isScSmoothOn_of_coretraction hβ (hO i) (hs i), fun _ h1 h2 => yPolyfold_unique hβ h1 fun y => by
    obtain ⟨i, hi⟩ := hc y
    exact ⟨O i, L i, hi, h2 i, hL i⟩⟩

end Structure

/-! ## 3. The map `r̄`, the degeneracy index, tameness -/

section Index

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`r̄ : Y → [0,1)` is sc-smooth** (Proposition 3.25). -/
theorem isScSmoothMap_rBarY : (yPolyfold D o hβ).IsScSmoothMap icoPolyfold (rBarY hβ) :=
  (isScSmoothMap_yd_iff hβ).2 (((isScSmoothMap_fst icoPolyfold (zdPolyfold D o)).mono isOpen_vSet (subset_univ _)).congr
    fun q _ => (rBarY_glueBar hβ q).symm)

lemma isSubmersive_rBarY_glueBar :
    IsSubmersive (vPolyfold D o) icoPolyfold (rBarY hβ ∘ fun p : vSet D o => glueBar hβ p.1) := by
  have e : (rBarY hβ ∘ fun p : vSet D o => glueBar hβ p.1) = fun p => p.1.1 := funext fun p => rBarY_glueBar hβ p.1
  rw [e]; exact isSubmersive_rBar

instance : ParacompactSpace (YD D o hβ × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _

/-- **`r̄ : Y → [0,1)` is submersive** (Proposition 3.25 (2)). -/
theorem isSubmersive_rBarY : IsSubmersive (yPolyfold D o hβ) icoPolyfold (rBarY hβ) := by
  have h1 : ParacompactSpace (vSet D o × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _
  exact (isImprintedStructure_glueBar hβ).isSubmersive_of_comp (isSubmersive_rBarY_glueBar hβ)

lemma yPolyfold_tame_aux : (yPolyfold D o hβ).IsTame ∧ (∀ y, icoPolyfold.degIndex (rBarY hβ y) = (yPolyfold D o hβ).degIndex y) ∧
    ∀ p : vSet D o, (yPolyfold D o hβ).degIndex (glueBar hβ p.1) = (vPolyfold D o).degIndex p := by
  have h1 : ParacompactSpace (vSet D o × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _
  refine (isImprintedStructure_glueBar hβ).isTame_of_isSubmersive vPolyfold_isTame.1 icoPolyfold_isTame
    (isSubmersive_rBarY_glueBar hβ) fun p => ?_
  rw [rBarY_glueBar]; exact vPolyfold_isTame.2 p

/-- **`Y` is tame** (Theorem 3.20 (2)). -/
theorem yPolyfold_isTame : (yPolyfold D o hβ).IsTame := (yPolyfold_tame_aux hβ).1

/-- **The degeneracy index of `Y`** (Theorem 3.20 (1)): it is `1` if `r = 0`, and `0` otherwise. -/
theorem yPolyfold_degIndex (y : YD D o hβ) : (yPolyfold D o hβ).degIndex y = if (rBarY hβ y : ℝ) = 0 then 1 else 0 := by
  rw [← (yPolyfold_tame_aux hβ).2.1 y, icoPolyfold_degIndex]

theorem yPolyfold_degIndex_node (u : ZD D o) : (yPolyfold D o hβ).degIndex (YD.node hβ u) = 1 := by
  rw [yPolyfold_degIndex, if_pos (rBarY_node hβ u)]

theorem yPolyfold_degIndex_glued (z : XD D o hβ) : (yPolyfold D o hβ).degIndex (YD.glued hβ z) = 0 := by
  rw [yPolyfold_degIndex, if_neg]; rw [rBarY_glued]; exact ne_of_gt z.1.2.1

end Index

/-! ## 4. The subsets `X` and `∂Z` -/

section Sub

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `Y → X`, the inverse of the inclusion on `X`. -/
def toX (y : YD D o hβ) : XD D o hβ :=
  Sum.elim (fun _ => (⟨1 / 2, by norm_num, by norm_num⟩, Classical.arbitrary _)) id y

/-- `Y → Z_D`, the inverse of the inclusion on `∂Z`. -/
def toZ (y : YD D o hβ) : ZD D o := Sum.elim id (fun _ => Classical.arbitrary _) y

/-- **The structure induced on the open set `X` is the original one** (Theorem 3.22 (1), Proposition 3.23 (1)): the inclusion
`X → Y` is an sc-diffeomorphism onto the open subset `{r̄ > 0}`. -/
theorem isScDiffeoOn_glued : (xPolyfold D o hβ).IsScDiffeoOn (yPolyfold D o hβ) (YD.glued hβ) (toX hβ) univ (range (YD.glued hβ)) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine ⟨?_, ?_, fun z _ => ⟨z, rfl⟩, mapsTo_univ _ _, fun z _ => rfl, fun y ⟨z, hz⟩ => hz ▸ rfl⟩
  · exact (IsScSmoothOn.comp (isScSmoothOn_glueBar hβ) (isScSmoothMap_corH hβ hγ₀ x₀ y₀) fun z _ =>
      (corH_mem hβ hγ₀ x₀ y₀ z).1).congr fun z _ => glueBar_corH hβ hγ₀ x₀ y₀ z
  · refine (isScSmoothOn_yd_iff hβ (isOpen_range_glued hβ)).2 ?_
    rw [vSet_inter_glueBar_glued]
    exact (isScSmoothOn_gluePos hβ).congr fun q hq => (congrArg (toX hβ) (glueBar_glued hβ hq.2)).symm

/-- `u ↦ (0, u)` is sc-smooth. -/
lemma isScSmoothMap_node : (zdPolyfold D o).IsScSmoothMap (yPolyfold D o hβ) (YD.node hβ) := by
  have h1 : (zdPolyfold D o).IsScSmoothMap (izPolyfold D o) (fun u => ((⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1), u)) := by
    refine IsScSmoothOn.prodMk (isScSmoothOn_ico_iff.2 ?_) isScSmoothMap_id
    exact (IsScSmoothOn.comp (isScSmoothMap_op (E := ScBanach.const ℝ) (F := ScBanach.const ℝ) ⟨fun _ => 0, fun _ _ => rfl⟩) isScSmoothMap_cX
      (mapsTo_univ _ _)).congr fun _ _ => rfl
  exact (IsScSmoothOn.comp (isScSmoothOn_glueBar hβ) h1 fun u _ => zero_mem_vSet rfl u).congr fun u _ => glueBar_node hβ rfl

/-- **`∂Z` is a sub-M-polyfold of `Y`** (Proposition 3.23 (2)), with the retraction `y ↦ (0, pr₂ K(y))` on `W`. -/
theorem isSubMPolyfold_node : (yPolyfold D o hβ).IsSubMPolyfold (range (YD.node hβ)) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  rintro _ ⟨u, rfl⟩
  refine ⟨wSet hβ hγ₀ A, isOpen_wSet hβ hγ₀ A, node_mem_wSet hβ hγ₀ A u, fun y => YD.node hβ (corK hβ hγ₀ A y).2,
    fun y _ => node_mem_wSet hβ hγ₀ A _, ?_, fun y _ => rfl, ?_⟩
  · exact IsScSmoothOn.comp (isScSmoothMap_node hβ) (IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o))
      (isScSmoothOn_corK hβ hγ₀ A) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  · ext y
    exact ⟨fun ⟨y', _, h⟩ => h ▸ ⟨⟨_, rfl⟩, node_mem_wSet hβ hγ₀ A _⟩, fun ⟨⟨u, h⟩, h'⟩ => ⟨y, h', h ▸ rfl⟩⟩

instance : ParacompactSpace (range (YD.node (D := D) (o := o) hβ)) := paracompactSpace_of_metrizableSpace _

/-- **The structure induced on `∂Z` is the original one** (Theorem 3.22 (1), Proposition 3.23 (2)): `Z_D → ∂Z` is an sc-diffeomorphism. -/
theorem isScDiffeoOn_node :
    (zdPolyfold D o).IsScDiffeoOn (subPolyfold (isSubMPolyfold_node hβ)) (fun u => (⟨YD.node hβ u, u, rfl⟩ : range (YD.node hβ)))
      (fun y => toZ hβ y.1) univ univ := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  refine ⟨isScSmoothOn_subPolyfold_of_val _ (isScSmoothMap_node hβ), ?_, mapsTo_univ _ _, mapsTo_univ _ _, fun u _ => rfl, ?_⟩
  · refine (IsScSmoothOn.comp (IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o))
      (isScSmoothOn_corK hβ hγ₀ A) (mapsTo_univ _ _)) (subPolyfold_inclusion_isScSmooth (isSubMPolyfold_node hβ)) ?_).congr ?_
    · rintro ⟨_, u, rfl⟩ _; exact node_mem_wSet hβ hγ₀ A u
    · rintro ⟨_, u, rfl⟩ _; rfl
  · rintro ⟨_, u, rfl⟩ _; rfl

end Sub

/-! ## 5. The gluing parameters -/

section Parameters

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma isRelOpen_quarter : IsRelOpenInQuadrant (ScBanach.const ℝ) (Ici (0 : ℝ)) (Ico (0 : ℝ) (1 / 4)) :=
  ⟨isPartialQuadrant_Ici, Iio (1 / 4 : ℝ), isOpen_Iio, by rw [inter_comm]; rfl⟩

lemma nonempty_quarter : (Ico (0 : ℝ) (1 / 4)).Nonempty := ⟨0, le_rfl, by norm_num⟩

/-- `[0,1/4)` as an M-polyfold with boundary. -/
def quarterPolyfold : MPolyfold (Ico (0 : ℝ) (1 / 4)) := isRelOpen_quarter.toMPolyfold nonempty_quarter

instance : ParacompactSpace (Ico (0 : ℝ) (1 / 4) × D.Angle) := quarterPolyfold.paracompactSpace_prod (anglePolyfold D)

variable (D) in
/-- **The decorated gluing parameters `[0,1/4) × 𝕊_{x,y}`** as an M-polyfold with boundary. -/
def decPolyfold : MPolyfold (Ico (0 : ℝ) (1 / 4) × D.Angle) := quarterPolyfold.prod (anglePolyfold D)

lemma exists_decorated (a : D.GluePar) : ∃ q : Ico (0 : ℝ) (1 / 4) × D.Angle, GluePar.mk q.1 q.2 = a := by
  induction a using GluePar.ind with | h r α => exact ⟨(r, α), rfl⟩

/-- **`ā_d : Y → [0,1/4) × 𝕊_{x,y}`** (Definition 3.24 (2)): the decorated gluing parameter `(|a|, [x̂, ŷ])`; on `∂Z` it is `(0, [x̂, ŷ])` for
the point `(0, (ũ^x, [x̂, ŷ], ũ^y))`. -/
def aDecY (y : YD D o hβ) : Ico (0 : ℝ) (1 / 4) × D.Angle :=
  Sum.elim (fun u => (⟨0, by norm_num⟩, zdAngle u)) (fun z => (exists_decorated (XDot.par hβ z.2)).choose) y

/-- `|a|` and `[x̂, ŷ]` for the point `⊕̄(r, u)`: they are `ρ(r, c^y - c^x)` and the angle of `u`. -/
theorem aDecY_glueBar {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vSet D o) :
    aDecY hβ (glueBar hβ q) = (⟨_, rho_mem_Ico hq⟩, zdAngle q.2) := by
  rcases q.1.2.1.eq_or_lt with h | h
  · rw [glueBar_node hβ h.symm]
    exact Prod.ext (Subtype.ext ((orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos hq)).2 h.symm).symm) rfl
  · rw [glueBar_glued hβ h]
    have h1 := (exists_decorated (XDot.par hβ (gluePos hβ q).2)).choose_spec
    have h2 : XDot.par hβ (gluePos hβ q).2 = aBar q := par_gluedPt hβ ⟨hq, h⟩
    have h3 := GluePar.mk_eq_mk.1 (h1.trans (h2.trans (aBar_of_mem hq)))
    refine Prod.ext h3.1 (h3.2.resolve_left fun h0 => ?_)
    refine h.ne' ((orbitRho_eq_zero_iff (lengthDomain_subset_rhoDomain o.T_pos hq)).1 ?_)
    exact (congrArg Subtype.val h3.1).symm.trans h0

/-- **`ā = m ∘ ā_d`**, `m(b, [x̂, ŷ]) = b · [x̂, ŷ]` (Definition 3.24 (3)). -/
theorem mk_aDecY (y : YD D o hβ) : GluePar.mk (aDecY hβ y).1 (aDecY hβ y).2 = aBarY hβ y := by
  obtain ⟨p, rfl⟩ := glueBar_surjective hβ y
  change GluePar.mk (aDecY hβ (glueBar hβ p.1)).1 (aDecY hβ (glueBar hβ p.1)).2 = aBarY hβ (glueBar hβ p.1)
  rw [aDecY_glueBar hβ p.2, aBarY_glueBar hβ p.2, aBar_of_mem p.2]; rfl

/-- **`ā_d` is sc-smooth** (Proposition 3.25 (1)). -/
theorem isScSmoothMap_aDecY : (yPolyfold D o hβ).IsScSmoothMap (decPolyfold D) (aDecY hβ) := by
  refine (isScSmoothMap_yd_iff hβ).2 ?_
  have h1 : (izPolyfold D o).IsScSmoothOn quarterPolyfold (fun q => (aDecY hβ (glueBar hβ q)).1) (vSet D o) := by
    refine (isScSmoothOn_relOpen_iff isRelOpen_quarter nonempty_quarter).2 ?_
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    have hγ := o.nonempty_cls.some_mem
    refine isScSmoothOn_of_lift hγ x₀ y₀ isOpen_vSet fun r p hp => ⟨{q | q.1 ∈ parOpen o.T},
      fun q => orbitRho o.T q.1.1 (q.1.2.2.1 - q.1.2.1), mem_parOpen hγ x₀ y₀ hp, ?_, fun r' p' h' _ => ?_⟩
    · have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × W4 => orbitRho o.T q.1 (q.2.2.1 - q.2.1)) (parOpen o.T) :=
        (contDiffOn_orbitRho o.T).comp contDiff_parC.contDiffOn fun q hq => hq.1
      exact IsScSmoothOn.comp (isScSmoothOn_const_const (isOpen_parOpen o.T) h2)
        (isScSmoothMap_sc_fst.mono ((isOpen_parOpen o.T).preimage continuous_fst) (subset_univ _)) fun q hq => hq
    · have h3 := congrArg (fun q : Ico (0 : ℝ) (1 / 4) × D.Angle => (q.1 : ℝ)) (aDecY_glueBar hβ h')
      refine Eq.trans ?_ h3.symm
      change _ = orbitRho o.T r' (zdC (zdLift hγ x₀ y₀ p'))
      rw [zdC_zdLift]
  have h4 : (izPolyfold D o).IsScSmoothOn (anglePolyfold D) (fun q => (aDecY hβ (glueBar hβ q)).2) (vSet D o) :=
    ((IsScSmoothOn.comp isScSmoothMap_zdAngle (isScSmoothMap_snd icoPolyfold (zdPolyfold D o)) (mapsTo_univ _ _)).mono
      isOpen_vSet (subset_univ _)).congr fun q hq => (congrArg Prod.snd (aDecY_glueBar hβ hq)).symm
  exact h1.prodMk h4

/-- **`ā : Y → 𝔹_D` is sc-smooth** (Proposition 3.25 (1)): its coordinate in the disk `{|α| < 1/4} ⊂ ℂ` is, for all decorations. -/
theorem isScSmoothMap_coord_aBarY (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    (yPolyfold D o hβ).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) (fun y => GluePar.coord x₀ y₀ (aBarY hβ y)) :=
  (isScSmoothMap_yd_iff hβ).2 ((isScSmoothOn_coord_aBar x₀ y₀).congr fun _ hq =>
    congrArg (GluePar.coord x₀ y₀) (aBarY_glueBar hβ hq).symm)

end Parameters

/-! ## 6. The actions -/

section Actions

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- Every point of `Y` has a neighbourhood with an sc-smooth coretraction. -/
theorem exists_coretraction (y : YD D o hβ) : ∃ (O : Set (YD D o hβ)) (L : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o), y ∈ O ∧
    (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) L O ∧ ∀ y ∈ O, L y ∈ vSet D o ∧ glueBar hβ (L y) = y := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
  · exact ⟨_, _, h, isScSmoothOn_corK hβ hγ₀ A, fun y _ => ⟨corK_mem_vSet hβ hγ₀ A y, glueBar_corK hβ hγ₀ A y⟩⟩
  · exact ⟨_, _, h, isScSmoothOn_corHY hβ hγ₀ (Classical.arbitrary _) (Classical.arbitrary _), fun y _ => corHY_mem hβ hγ₀ _ _ y⟩

/-- A map `F : M × Y → Y` with `F(m, ⊕̄(r, u)) = ⊕̄(r, f(m, u))` for an sc-smooth `f : M × Z_D → Z_D` which preserves `V` is sc-smooth. -/
theorem isScSmoothMap_of_equivariant {M : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] {P : MPolyfold M}
    [ParacompactSpace (M × ZD D o)] [ParacompactSpace (M × YD D o hβ)] {f : M × ZD D o → ZD D o}
    (hf : (P.prod (zdPolyfold D o)).IsScSmoothMap (zdPolyfold D o) f)
    (hV : ∀ m r u, (r, u) ∈ vSet D o → (r, f (m, u)) ∈ vSet D o) {F : M × YD D o hβ → YD D o hβ}
    (hF : ∀ m r u, (r, u) ∈ vSet D o → F (m, glueBar hβ (r, u)) = glueBar hβ (r, f (m, u))) :
    (P.prod (yPolyfold D o hβ)).IsScSmoothMap (yPolyfold D o hβ) F := by
  refine isScSmoothOn_into_yd hβ isOpen_univ fun ⟨m₀, y₀⟩ _ => ?_
  obtain ⟨O, L, h1, h2, h3⟩ := exists_coretraction hβ y₀
  have hO : IsOpen (Prod.snd ⁻¹' O : Set (M × YD D o hβ)) := h2.isOpen.preimage continuous_snd
  have h4 : (P.prod (yPolyfold D o hβ)).IsScSmoothOn (izPolyfold D o) (fun x => L x.2) (Prod.snd ⁻¹' O) :=
    IsScSmoothOn.comp h2 ((isScSmoothMap_snd P (yPolyfold D o hβ)).mono hO (subset_univ _)) fun _ hx => hx
  have h5 := IsScSmoothOn.comp (isScSmoothMap_fst icoPolyfold (zdPolyfold D o)) h4 (mapsTo_univ _ _)
  have h6 := IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o)) h4 (mapsTo_univ _ _)
  have h7 := IsScSmoothOn.comp hf (((isScSmoothMap_fst P (yPolyfold D o hβ)).mono hO (subset_univ _)).prodMk h6) (mapsTo_univ _ _)
  refine ⟨_, fun x => ((L x.2).1, f (x.1, (L x.2).2)), h1, h5.prodMk h7, fun x hx => ?_⟩
  obtain ⟨h8, h9⟩ := h3 x.2 hx
  refine ⟨hV _ _ _ h8, ?_⟩
  rw [← hF x.1 _ _ h8]
  exact congrArg (fun y => F (x.1, y)) h9

instance : ParacompactSpace (ℝ × YD D o hβ) := paracompactSpace_of_metrizableSpace _

/-- **The action `ℝ × Y → Y`, `(c, y) ↦ c ∗ y`, is sc-smooth** (Proposition 3.65 (1)). -/
theorem isScSmoothMap_vadd_yd : (realPolyfold.prod (yPolyfold D o hβ)).IsScSmoothMap (yPolyfold D o hβ)
    (fun x : ℝ × YD D o hβ => x.1 +ᵥ x.2) :=
  isScSmoothMap_of_equivariant hβ (isScSmoothMap_vadd_zd D o) (fun c r u h => (vadd_mem_vSet_iff c r u).2 h)
    fun c _ _ h => (glueBar_vadd hβ c h).symm

instance : ParacompactSpace (D.Aut × YD D o hβ) := (autPolyfold D).paracompactSpace_prod (yPolyfold D o hβ)

/-- **The action `G × Y → Y` of the automorphism group of the disk pair is sc-smooth** (Proposition 3.65 (3)). -/
theorem isScSmoothMap_smul_yd : ((autPolyfold D).prod (yPolyfold D o hβ)).IsScSmoothMap (yPolyfold D o hβ)
    (fun x : D.Aut × YD D o hβ => x.1 • x.2) :=
  isScSmoothMap_of_equivariant hβ (proposition_3_10 D o) (fun g r u h => (smul_mem_vSet_iff g r u).2 h)
    fun g _ _ h => (glueBar_smul hβ g h).symm

end Actions

end SFT
