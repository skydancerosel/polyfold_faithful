import SFT.Orientation.FloorGluingLevels
import SFT.Orientation.VariationsFaceAssemble
import SFT.Orientation.VariationsFaceTan

/-!
# The directions of the glued elements near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be a building with one floor near a building with two floors, read in a chart `X'` centred there. The tangent space at `y` is read in the parameters of `X'`: `s` gives the coordinates `(t, (y₂, y₁)) ∈ ℝ × (L₂ × L₁)`, where `t = -ṙ` points to the face, and `A` splits off the part which the filler adds. For the elements `x = (x₂, x₁)` of the two floors
with the shifts `t₂`, `t₁` and the slices `y₂`, `y₁` the direction `Dir x` belongs to the parameters `(κ (t₂ - t₁), (y₂, y₁))`.

* `floorPar`: these parameters; `dirMap`: the direction `Dir x`, as a linear map in `x`.
* **`floorGlueFam_eq`**: if the glued shift of the upper floor is `κ` times the image of the parameter `1`, then `floorGlueFam x` is the image of the parameters `floorPar x`, up to the common shift `t₁`.
* **`CentreSetup.relDir_dirMap`**: `floorGlueFam x` is related to the direction `Dir x`.
* `CentreSetup.dirMap_r`, **`CentreSetup.levels_dirMap`**: the component `ṙ` of `Dir x` is `-κ (t₂ - t₁)`, and so the four relations of the levels in `IsFloorGluing` hold for `κ > 0`.
* **`CentreSetup.dirMap_var`**: the variations of the domain of `Dir x` are those of the two floors.
* **`CentreSetup.relDir_brk`**: the direction at `y` which corresponds to a tangent vector in the chart `X'` is related to its image under the change to the constraints which are kept.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

section Dir


variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy₀}
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} {C : Perturbation.Change S.T.i.X X' hp' Φ₀}
  {hc : S.T.i.X.floorLev.cyl = ∅} {j : Fin (X'.B.top + 1)} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc X'.keptF_subset X'.lev_keptF j).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc X'.keptF_subset X'.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁} {c' : ConstraintCut (conFree (V' := NeckVars X'.𝓕 p₀') S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc X'.keptF_subset X'.lev_keptF j) (S.glFree C X'.cylF X'.cylF_subset)) X₂}
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : NeckVars X'.𝓕 p₀' →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀'} {μ : NeckVars X'.𝓕 p₀' →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ)}
  {N : S.Src 0 →L[ℝ] S.Src 0}
variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ Y₂ Y₁ L₂ L₁ EE P G₀ F L : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ Y₂} {c₁ : ConstraintCut e₁ Y₁}
  {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {Dg : FredholmOp X₁ F} {d : ShiftSplit Dg ℝ L} {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {A : EE ≃L[ℝ] (P × G₀)} {aL : P ≃L[ℝ] L} {v : X₁}

/-! ## 1. The parameters of the glued elements -/

/-- **The parameters `(κ (t₂ - t₁), (y₂, y₁))`** of the elements `x₂`, `x₁` of the two floors with the shifts `t₂`, `t₁` and the slices `y₂`, `y₁`. -/
def floorPar (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (κ : ℝ) : (Y₂ × Y₁) →ₗ[ℝ] ℝ × (L₂ × L₁) :=
  let p₂ : (Y₂ × Y₁) →ₗ[ℝ] ℝ × L₂ := s₂.toE.toLinearMap ∘ₗ LinearMap.fst ℝ Y₂ Y₁
  let p₁ : (Y₂ × Y₁) →ₗ[ℝ] ℝ × L₁ := s₁.toE.toLinearMap ∘ₗ LinearMap.snd ℝ Y₂ Y₁
  (κ • (LinearMap.fst ℝ ℝ L₂ ∘ₗ p₂ - LinearMap.fst ℝ ℝ L₁ ∘ₗ p₁)).prod ((LinearMap.snd ℝ ℝ L₂ ∘ₗ p₂).prod (LinearMap.snd ℝ ℝ L₁ ∘ₗ p₁))

theorem floorPar_apply (κ : ℝ) (x : Y₂ × Y₁) : floorPar s₂ s₁ κ x = (κ * ((s₂.toE x.1).1 - (s₁.toE x.2).1), ((s₂.toE x.1).2, (s₁.toE x.2).2)) := rfl

theorem floorPar_slice (κ : ℝ) (y : L₂ × L₁) : floorPar s₂ s₁ κ (s₂.incl y.1, s₁.incl y.2) = (0, y) := by
  rw [floorPar_apply, s₂.toE_incl, s₁.toE_incl, sub_self, mul_zero]

theorem floorPar_shift (κ : ℝ) : floorPar s₂ s₁ κ (s₂.shift 1, s₁.shift 1) = 0 := by
  rw [floorPar_apply, s₂.toE_shift, s₁.toE_shift, sub_self, mul_zero]; rfl

theorem floorPar_upper (κ : ℝ) : floorPar s₂ s₁ κ (s₂.shift 1, 0) = (κ, 0) := by
  rw [floorPar_apply, s₂.toE_shift, map_zero, Prod.fst_zero, sub_zero, mul_one]; rfl

/-- **The glued elements are the images of the parameters**, up to the common shift, if the glued shift of the upper floor is `κ` times the image of the parameter `1`. -/
theorem floorGlueFam_eq {κ : ℝ} (hv : v = κ • d.incl (aL (A (s.symm (1, 0))).1)) (x : Y₂ × Y₁) :
    floorGlueFam s₂ s₁ d s A aL v x = d.incl (aL (A (s.symm (floorPar s₂ s₁ κ x))).1) + (s₁.toE x.2).1 • d.shift 1 := by
  let Λ : (ℝ × (L₂ × L₁)) →ₗ[ℝ] X₁ := d.incl.toLinearMap ∘ₗ aL.toLinearMap ∘ₗ LinearMap.fst ℝ P G₀ ∘ₗ A.toLinearMap ∘ₗ s.symm.toLinearMap
  have hΛ : ∀ z, d.incl (aL (A (s.symm z)).1) = Λ z := fun _ => rfl
  have e : floorPar s₂ s₁ κ x = (0, ((s₂.toE x.1).2, (s₁.toE x.2).2)) + ((s₂.toE x.1).1 - (s₁.toE x.2).1) • κ • ((1 : ℝ), (0 : L₂ × L₁)) := by
    rw [floorPar_apply]
    refine Prod.ext ?_ ?_
    · change κ * _ = 0 + _ • κ • (1 : ℝ)
      rw [smul_eq_mul, smul_eq_mul, mul_one, zero_add, mul_comm]
    · change _ = _ + _ • κ • (0 : L₂ × L₁)
      rw [smul_zero, smul_zero, add_zero]
  rw [floorGlueFam_apply, hv, hΛ, hΛ, e, map_add, map_smul, map_smul, show (sliceGlue d s A aL ((s₂.toE x.1).2, (s₁.toE x.2).2)).1 = Λ (0, ((s₂.toE x.1).2, (s₁.toE x.2).2)) from rfl]
  abel

/-- **The direction `Dir x`**: `τ` of the parameters `(κ (t₂ - t₁), (y₂, y₁))`, for a linear map `τ` on the tangent space at `y` in the chart at the face. -/
def dirMap {S₀ : Type} [AddCommGroup S₀] [Module ℝ S₀] (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : EE ≃L[ℝ] (P × G₀)) (τ : P →ₗ[ℝ] S₀) (κ : ℝ) : (Y₂ × Y₁) →ₗ[ℝ] S₀ :=
  τ ∘ₗ LinearMap.fst ℝ P G₀ ∘ₗ A.toLinearMap ∘ₗ s.symm.toLinearMap ∘ₗ floorPar s₂ s₁ κ

theorem dirMap_apply {S₀ : Type} [AddCommGroup S₀] [Module ℝ S₀] (τ : P →ₗ[ℝ] S₀) (κ : ℝ) (x : Y₂ × Y₁) : dirMap s₂ s₁ s A τ κ x = τ (A (s.symm (floorPar s₂ s₁ κ x))).1 := rfl

/-! ## 2. The glued elements are related to the directions -/

namespace CentreSetup

/-- The relation between directions at `y` and elements is linear. -/
theorem RelDir.add_smul {q q' : S.Src 0} {ξ ξ' : X₁} (h1 : S.RelDir C hc j N 𝒱 c q ξ) (r : ℝ) (h2 : S.RelDir C hc j N 𝒱 c q' ξ') : S.RelDir C hc j N 𝒱 c (q + r • q') (ξ + r • ξ') := by
  obtain ⟨r₁, h1⟩ := h1
  obtain ⟨r₂, h2⟩ := h2
  refine ⟨r₁ + r • r₂, ?_⟩
  rw [map_add, map_smul, map_add, map_smul]
  exact h1.add_smul r h2

/-- The common shift of the whole surface is related to the direction `0`. -/
theorem relDir_shift {ξ : X₁} {w : Fin (S.T.i.X.B.top + 1) → ℝ} (h : c.incl ξ = (0, floorShiftMap S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j) w)) : S.RelDir C hc j N 𝒱 c 0 ξ := by
  refine ⟨w, ?_⟩
  rw [map_zero, h]
  refine isRelatedBy_of_values ((map_zero _).trans (map_zero _).symm) fun y hy => ?_
  rw [reps_floorShift S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glLevels C hc j) w y hy, FloorLevels.cylF_notMem _ _ (S.notMem_glLevels_cyl C hc j y), smul_zero, sub_zero, Prod.snd_zero, map_zero, zero_add]

variable {τ : P →ₗ[ℝ] S.Src 0} {κ : ℝ}

/-- **The glued element `floorGlueFam x` is related to the direction `Dir x`.** `τ` takes the tangent space at `y` in the chart at the face to the directions at `y`, and `τ e` is related to the image `a e` (`ha`); the shift of the whole surface is related to `0` (`hs`). -/
theorem relDir_dirMap (ha : ∀ e, S.RelDir C hc j N 𝒱 c (τ e) (d.incl (aL e))) (hsh : S.RelDir C hc j N 𝒱 c 0 (d.shift 1)) (hv : v = κ • d.incl (aL (A (s.symm (1, 0))).1)) (x : Y₂ × Y₁) :
    S.RelDir C hc j N 𝒱 c (dirMap s₂ s₁ s A τ κ x) (floorGlueFam s₂ s₁ d s A aL v x) := by
  have h1 := (ha (A (s.symm (floorPar s₂ s₁ κ x))).1).add_smul (s₁.toE x.2).1 hsh
  rw [smul_zero, add_zero] at h1
  rw [floorGlueFam_eq hv x]
  exact h1

/-! ## 3. The parameter of the interface, and the variations -/

variable {l : Fin X'.B.top}

/-- **The component `ṙ_l` of the direction `Dir x`** is `-κ (t₂ - t₁)`. The hypothesis says that the coordinate `t` of `s` is `-ṙ_l`. -/
theorem dirMap_r (hτ : ∀ e, (S.dtrG C (S.Dgc (τ (A e).1))).1.1 l = -(s e).1) (x : Y₂ × Y₁) : (S.dtrG C (S.Dgc (dirMap s₂ s₁ s A τ κ x))).1.1 l = -(κ * ((s₂.toE x.1).1 - (s₁.toE x.2).1)) := by
  rw [dirMap_apply, hτ, s.apply_symm_apply]; rfl

/-- **The four conditions on `ṙ_l`** in `levels_floorGlueFam`, for `κ > 0`: it is `0` on the slices and on the common shift, and negative on the shift of the upper floor and on the image of the parameter `1`. -/
theorem levels_dirMap (hτ : ∀ e, (S.dtrG C (S.Dgc (τ (A e).1))).1.1 l = -(s e).1) (hκ : 0 < κ) :
    (∀ y : L₂ × L₁, (S.dtrG C (S.Dgc (dirMap s₂ s₁ s A τ κ (s₂.incl y.1, s₁.incl y.2)))).1.1 l = 0) ∧ (S.dtrG C (S.Dgc (dirMap s₂ s₁ s A τ κ (s₂.shift 1, s₁.shift 1)))).1.1 l = 0 ∧
      (S.dtrG C (S.Dgc (dirMap s₂ s₁ s A τ κ (s₂.shift 1, 0)))).1.1 l < 0 ∧ (S.dtrG C (S.Dgc (τ (A (s.symm (1, 0))).1))).1.1 l < 0 := by
  refine ⟨fun y => ?_, ?_, ?_, ?_⟩
  · rw [dirMap_apply, hτ, s.apply_symm_apply, floorPar_slice, neg_zero]
  · rw [dirMap_apply, hτ, s.apply_symm_apply, floorPar_shift, Prod.fst_zero, neg_zero]
  · rw [dirMap_apply, hτ, s.apply_symm_apply, floorPar_upper]; exact neg_neg_of_pos hκ
  · rw [hτ, s.apply_symm_apply]; exact neg_neg_of_pos one_pos

/-- **The variations of the domain of `Dir x` are those of the two floors.** `w₂`, `w₁` are the variations of the elements of the floors; they are `0` on the shifts (`h₂`, `h₁`), and `Ψ` puts the variations of the floors together. -/
theorem dirMap_var {W₂ W₁ : Type} [AddCommGroup W₂] [Module ℝ W₂] [AddCommGroup W₁] [Module ℝ W₁] (w₂ : Y₂ →ₗ[ℝ] W₂) (w₁ : Y₁ →ₗ[ℝ] W₁) (Ψ : W₂ → W₁ → X'.𝓕.DefPar) (h₂ : ∀ t, w₂ (s₂.shift t) = 0) (h₁ : ∀ t, w₁ (s₁.shift t) = 0)
    (hτ : ∀ e, (S.dtrG C (S.Dgc (τ (A e).1))).2 = Ψ (w₂ (s₂.incl (s e).2.1)) (w₁ (s₁.incl (s e).2.2))) (x : Y₂ × Y₁) : (S.dtrG C (S.Dgc (dirMap s₂ s₁ s A τ κ x))).2 = Ψ (w₂ x.1) (w₁ x.2) := by
  have e₂ : w₂ (s₂.incl (s₂.toE x.1).2) = w₂ x.1 := by
    conv_rhs => rw [← s₂.shift_add_incl x.1, map_add, h₂, zero_add]
  have e₁ : w₁ (s₁.incl (s₁.toE x.2).2) = w₁ x.2 := by
    conv_rhs => rw [← s₁.shift_add_incl x.2, map_add, h₁, zero_add]
  rw [dirMap_apply, hτ, s.apply_symm_apply, floorPar_apply, e₂, e₁]

/-! ## 4. The directions at `y` which correspond to the tangent space in the chart at the face -/

/-- An element which is related to the variables `S.var N q` of the direction `q`, given by a relation for the levels of the building. -/
theorem relDir_of_floorLev {w : DomX S.T.i.X S.𝒜 S.h} {ξ : X₁} (h1 : IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev w (c.incl ξ) 1) {q : S.Src 0} (e : w = S.var N q) : S.RelDir C hc j N 𝒱 c q ξ := by
  subst e
  exact h1.congr (𝓁 := S.glLevels C hc j) (𝓁' := S.T.i.X.floorLev) rfl rfl

/-- **The direction at `y` which corresponds to the tangent vector `e`**, read by `α` in another chart at `y`, is related to the image of `e` under `brkA`, the unipotent isomorphism `Pu` and the change `Θk` to the constraints which are kept. `hΘ` is the relation of `floorSecOr_indep` and `hP` the one of `IsCorr`. -/
theorem relDir_brk {p : ChartPoint a.S.A.B y₀} (α : ↥p.T ≃L[ℝ] P) {Pu : CutKer S.c ≃L[ℝ] CutKer S.c} (hP : ∀ q, Pu (floorIso S.c S.cut q) = floorIso S.c S.cut (q + N q)) (Θk : CutKer S.c → L)
    (hΘ : ∀ x, IsRelated S.𝒜 S.h S.D₀ S.D₀ (le_refl 2) 0 S.T.i.X.B.special S.T.i.X.𝓕.domainVar 𝒱 S.T.i.X.floorLev
      (S.c.incl ((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).incl x)) (c.incl (d.incl (Θk x))) 1) (e : P) :
    S.RelDir C hc j N 𝒱 c (Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy₀) α S.M.tan e) (d.incl (Θk (Pu (S.brkA α e)))) := by
  have h2 : Pu (S.brkA α e) = floorIso S.c S.cut (Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy₀) α S.M.tan e + N (Reads.tanChange (p := p) (p' := S.T.centrePt S.T.mem hy₀) α S.M.tan e)) := (congrArg Pu (S.brkA_apply e)).trans (hP _)
  exact relDir_of_floorLev (hΘ (Pu (S.brkA α e))) ((incl_split_of S.c S.𝒪.hasOrbitEnds S.cut h2).trans (S.var_apply N _).symm)

end CentreSetup

end Dir

end All

end SFT
