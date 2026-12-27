import SFT.Perturbation.ProductPositionRestrForm
import SFT.Perturbation.ProductPositionExt

/-!
# The extension by `0` of the forms over a part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 14, §18.3.

Let `e : Y' → Y` be the embedding of a part of a building.

* **`EndSystem.EmbCompat.exists_extFormorm`**: the extension by `0` of the `(0,1)`-forms over `Y'` is an sc-operator.
* **`BuildingData.IsRestr.extForm`**: the extension for buildings; `resF_extForm`: the restriction to the part gives the form back; `resF_extForm_of_disjoint`: the restriction to a disjoint part is `0`;
  `ev_extForm_off`: the value is `0` at the points which do not belong to the part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Functions -/

namespace NodedSurface.IsEmb

variable {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι)

/-- The inverse of the differential of an embedding. -/
def tinv (y : Y.S) : E2 →L[ℝ] E2 := (h.exists_tm_inv y).choose

theorem tinv_tm (y : Y.S) (v : E2) : h.tinv y (tm Y X ι y v) = v := (h.exists_tm_inv y).choose_spec.1 v

theorem tm_tinv (y : Y.S) (v : E2) : tm Y X ι y (h.tinv y v) = v := (h.exists_tm_inv y).choose_spec.2 v

theorem tinv_J (y : Y.S) (v : E2) : h.tinv y (X.j.J (ι y) v) = Y.j.J y (h.tinv y v) := by
  refine h.tm_injective y ?_
  rw [h.tm_tinv, h.holo, h.tm_tinv]

include h in
/-- The class `H^k_loc` at the image. -/
theorem hloc_push {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X.S → F} {y : Y.S} (hf : SobInvHloc k (fun z => f (ι z)) y) : SobInvHloc k f (ι y) := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
  obtain ⟨φ', h1, h2, h3, -⟩ := h.exists_push_coord hφ
  rw [NodedSurface.hloc_iff_chart h1 h1.1, h3]
  rw [NodedSurface.hloc_iff_chart hφ hφ.1] at hf
  exact SobInvAt.congr hf (Eventually.of_forall fun w => (congrArg f (h2 w)).symm)

end NodedSurface.IsEmb

namespace EndSystem.EmbCompat

variable {X Y : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} {m : ℕ} {ι : Y.S → X.S} {W' : EndSystem Y} {W : EndSystem X} (h : EmbCompat ι W' W)
  {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)

/-- **The extension by `0`** of a form of the class has the class. -/
theorem ext_form_mem {η : Y.S → E2 →L[ℝ] F} (hη : η ∈ (EndBundle.const W' J₀ hJ).forms ℓ m) : ext0 (X := X) ι (fun y => (η y).comp (h.emb.tinv y)) ∈ (EndBundle.const W J₀ hJ).forms ℓ m := by
  have hj := h.emb.injective
  have hoff : ∀ x ∉ range ι, ∀ᶠ z in 𝓝 x, ext0 (X := X) ι (fun y => (η y).comp (h.emb.tinv y)) z = 0 := fun x hx => by
    filter_upwards [h.emb.isClopen_range.compl.isOpen.mem_nhds hx] with z hz using ext0_off _ hz
  have h0 := ((EndBundle.const W J₀ hJ).forms ℓ m).zero_mem
  refine ⟨⟨fun x hx v => ?_, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      rw [ext0_apply hj]
      change η y (h.emb.tinv y (X.j.J (ι y) v)) = -J₀ (η y (h.emb.tinv y v))
      rw [h.emb.tinv_J]
      exact hη.1.anti _ (fun h' => hx (h.mem_pts h')) _
    · rw [ext0_off _ h6]
      exact h0.1.anti x hx v
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      rw [ext0_apply hj, hη.1.zero _ (h.pts y hx), ContinuousLinearMap.zero_comp]
    · exact ext0_off _ h6
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      have h7 := h.pts y hx
      obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
      obtain ⟨φ', h1, h2, h3, -, h4, h5, h6⟩ := h.emb.exists_push_coord hφ
      refine ⟨φ', h1, ?_⟩
      rw [← h.w m y h7]
      obtain ⟨s, h8⟩ := hφ.exists_polar_mem (U := univ) univ_mem
      refine (EndBundle.forms_end hη h7 hφ).congr (s₁ := s) fun p hp => ?_
      have h9 : Y.polar φ p ∈ φ.source := φ.map_target (h8 p hp).1
      rw [h4, ext0_apply hj, ← (h6 _ h9).2, ContinuousLinearMap.comp_apply, h.emb.tinv_tm]
    · obtain ⟨φ, hφ, h1⟩ := h0.2.1 x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hoff x h6)
      exact ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => by rw [(hs p hp).2]; rfl⟩
  · by_cases h6 : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h6
      have h7 : y ∉ W'.pts := fun h' => hx (h.mem_pts h')
      obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
      obtain ⟨φ', h1, h2, h3, -, h4, h5, h6⟩ := h.emb.exists_push_coord hφ
      refine ⟨φ', h1, h.emb.hloc_push (NodedSurface.hloc_congr (EndBundle.forms_hloc hη h7 hφ hφ.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const)) ?_)⟩
      filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
      rw [ext0_apply hj, ← (h6 z hz).1, ContinuousLinearMap.comp_apply, h.emb.tinv_tm]
    · obtain ⟨φ, hφ, h1⟩ := h0.2.2 x hx
      exact ⟨φ, hφ, NodedSurface.hloc_congr h1 ((hoff x h6).mono fun z hz => (congrArg (fun T : E2 →L[ℝ] F => T (X.vec φ z 1)) hz).symm)⟩

include h in
/-- **The extension by `0`** is an sc-operator. -/
theorem exists_extFormorm (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator ((EndBundle.const W' J₀ hJ).sp ℓ hℓ) ((EndBundle.const W J₀ hJ).sp ℓ hℓ),
    (∀ m v y, ((EndBundle.const W J₀ hJ).ev hℓ m (ι y) (T m v)).comp (tm Y X ι y) = (EndBundle.const W' J₀ hJ).ev hℓ m y v) ∧ ∀ m v, ∀ x ∉ range ι, (EndBundle.const W J₀ hJ).ev hℓ m x (T m v) = 0 := by
  let c : X.S → ((EndBundle.const W' J₀ hJ).sp ℓ hℓ) 0 →L[ℝ] E2 →L[ℝ] F := ext0 (X := X) ι fun y => ((ContinuousLinearMap.compL ℝ E2 E2 F).flip (h.emb.tinv y)).comp ((EndBundle.const W' J₀ hJ).ev hℓ 0 y)
  have key : ∀ m (v : ((EndBundle.const W' J₀ hJ).sp ℓ hℓ) m), (fun x => c x (((EndBundle.const W' J₀ hJ).sp ℓ hℓ).toBase m v)) = ext0 (X := X) ι fun y => ((EndBundle.const W' J₀ hJ).ev hℓ m y v).comp (h.emb.tinv y) := fun m v => funext fun x => by
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      rw [ext0_apply h.emb.injective]
      simp only [c]
      rw [ext0_apply h.emb.injective]
      exact congrArg (fun T : E2 →L[ℝ] F => T.comp (h.emb.tinv y)) (EndBundle.ev_base _ v _)
    · simp only [c]
      rw [ext0_off _ hx, ext0_off _ hx]; rfl
  obtain ⟨T, hT⟩ := (EndBundle.const W J₀ hJ).exists_opForm (hℓ := hℓ) c fun m v => by
    rw [key]
    exact h.ext_form_mem hJ (EndBundle.ev_mem_forms (EndBundle.const W' J₀ hJ) v)
  refine ⟨T, fun m v y => ?_, fun m v x hx => ?_⟩
  · rw [hT, congrFun (key m v) (ι y), ext0_apply h.emb.injective]
    exact ContinuousLinearMap.ext fun w => congrArg _ (h.emb.tinv_tm y w)
  · rw [hT, congrFun (key m v) x, ext0_off _ hx]

end EndSystem.EmbCompat

/-! ## 2. The extension for buildings -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {I I' I₁ : Type} [Finite I] [Finite I'] [Finite I₁] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {N : ℕ}

namespace BuildingData.IsRestr

variable (hR : C.IsRestr B e) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The extension of the forms over a part by `0`.** -/
def extForm (N : ℕ) : ScOperator (formSc N δ hC) (formSc N δ hB) := ((hR.embCompat hC hB).exists_extFormorm mulI_mulI le_rfl).choose

theorem ev_extForm (m : ℕ) (ξ : (formSc N δ hC) m) (y : (NodedSurface.sigma Y').S) : (evF m (e y) (hR.extForm hC hB N m ξ)).comp (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y) = evF m y ξ :=
  ((hR.embCompat hC hB).exists_extFormorm mulI_mulI le_rfl).choose_spec.1 m ξ y

theorem ev_extForm_off (m : ℕ) (ξ : (formSc N δ hC) m) {x : (NodedSurface.sigma Y).S} (hx : x ∉ range e) : evF m x (hR.extForm hC hB N m ξ) = 0 :=
  ((hR.embCompat hC hB).exists_extFormorm mulI_mulI le_rfl).choose_spec.2 m ξ x hx

theorem resF_extForm (m : ℕ) (ξ : (formSc N δ hC) m) : hR.resF hC hB N m (hR.extForm hC hB N m ξ) = ξ :=
  evF_ext fun y _ => (hR.ev_resF hC hB m _ y).trans (hR.ev_extForm hC hB m ξ y)

theorem resF_extForm_of_disjoint (hR₁ : C₁.IsRestr B e₁) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hd : Disjoint (range e₁) (range e)) (m : ℕ) (ξ : (formSc N δ hC) m) : hR₁.resF hC₁ hB N m (hR.extForm hC hB N m ξ) = 0 :=
  evF_ext fun y _ => by
    rw [hR₁.ev_resF, hR.ev_extForm_off hC hB m ξ (disjoint_left.1 hd ⟨y, rfl⟩), ContinuousLinearMap.zero_comp, map_zero]

end BuildingData.IsRestr

end SFT
