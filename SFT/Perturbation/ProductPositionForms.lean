import SFT.Perturbation.ProductPosition
import SFT.Perturbation.EndBlindClass
import SFT.Building.FiltrationPieces
import SFT.Building.CylRegularRepBuilding

/-!
# The restriction of `(0,1)`-forms along a building to its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 12.3, §18.3.

The space `μ(α)` consists of the `(0,1)`-forms along the building `α` of class `(2, δ₀)`. For a part `W` of `α` (finitely many floors, open and closed, closed under nodes) the forms restrict to `α|_W`:

* `EndSystem.comp_pval_mem_along`: forms along a map restrict to an open and closed set of the surface, with the class;
* **`Building.partForm`**: the linear map `μ(α) → μ(α|_W)`, `e ↦ e|_W`, and `Building.partForm_crSection`: it carries `½(Tũ + J̃ Tũ j)` of `α` to that of `α|_W`;
* `Building.pieceForm`: the case of a piece of a floor which is not a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace SFT

open NodedSurface GWMemoir

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Along

variable {X : NodedSurface} {U : TopologicalSpace.Opens X.S} {hU : IsClosed (U : Set X.S)} {W : EndSystem X} {W' : EndSystem (X.part U hU)} {J : Q → ℝ × E →L[ℝ] ℝ × E} {u : X.S → Q} {ℓ m : ℕ}

/-- **A coordinate of the part pushed forward to the surface**, with its polar coordinates and its vector fields. -/
theorem exists_push_vec {y₀ : (X.part U hU).S} {φ : OpenPartialHomeomorph (X.part U hU).S ℂ} (hφ : (X.part U hU).IsHolChart φ y₀) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ' (pval hU y₀) ∧ (∀ p, X.polar φ' p = pval hU ((X.part U hU).polar φ p)) ∧ (∀ y ∈ φ.source, pval hU y ∈ φ'.source) ∧
      ∀ y ∈ φ.source, X.vec φ' (pval hU y) = (X.part U hU).vec φ y ∧ X.ds φ' (pval hU y) = (X.part U hU).ds φ y := by
  obtain ⟨φ', h1, h2, h3, h4⟩ := (isEmb_pval U hU).exists_push hφ
  have hsrc : ∀ y ∈ φ.source, pval hU y ∈ φ'.source := fun y hy => by
    have h5 := φ'.map_target (h3 ▸ φ.map_source hy : φ y ∈ φ'.target)
    rwa [h4, φ.left_inv hy] at h5
  have hvec : ∀ y ∈ φ.source, X.vec φ' (pval hU y) = (X.part U hU).vec φ y := fun y hy => by
    have h5 := (hasMFDerivAt_pval (φ.symm (φ y))).comp (φ y) (hφ.hasMFDerivAt_symm hy)
    have h6 : pval hU ∘ φ.symm = φ'.symm := funext fun w => (h4 w).symm
    rw [h6] at h5
    have h7 := h5.mfderiv
    rw [h2 y] at h7
    exact h7.trans (ContinuousLinearMap.id_comp _)
  refine ⟨φ', h1, fun p => h4 _, hsrc, fun y hy => ⟨hvec y hy, ?_⟩⟩
  rw [ds, ds, hvec y hy, h2 y]

/-- **Forms along a map restrict to an open and closed set.** -/
theorem EndSystem.comp_pval_mem_along (hp : ∀ y, y ∈ W'.pts ↔ pval hU y ∈ W.pts) (hw : ∀ m y, W'.w m y = W.w m (pval hU y)) {e : X.S → E2 →L[ℝ] ℝ × E} (he : e ∈ W.along J u ℓ m) :
    (fun y => e (pval hU y)) ∈ W'.along J (fun y => u (pval hU y)) ℓ m := by
  refine ⟨⟨fun y hy v => he.1.anti _ (fun h => hy ((hp y).2 h)) v, fun y hy => he.1.zero _ ((hp y).1 hy)⟩, fun c f hf => ⟨fun x hx φ hφ => ?_, fun y hy φ x hφ hs v => ?_⟩⟩
  · obtain ⟨φ', h1, h2, h3, h4⟩ := exists_push_vec hφ
    obtain ⟨s, h5⟩ := hφ.exists_polar_mem (U := univ) univ_mem
    have h6 := (he.2 c f hf).1 _ ((hp x).1 hx) φ' h1
    rw [hw]
    refine h6.congr (s₁ := s) fun p hp' => ?_
    have h7 : (X.part U hU).polar φ p ∈ φ.source := φ.map_target (h5 p hp').1
    rw [h2, (h4 _ h7).2]
  · obtain ⟨φ', h1, h2, h3, h4⟩ := exists_push_vec hφ
    have h6 := (he.2 c f hf).2 _ (fun h => hy ((hp y).2 h)) φ' _ h1 (h3 y hs) v
    refine hloc_congr (hloc_part.2 h6) ?_
    filter_upwards [φ.open_source.mem_nhds hs] with z hz
    rw [(h4 z hz).1]

/-- The differential of a map of the surface at a point of the part. -/
theorem tmap_pval {a : X.S → ℝ} {u : X.S → Q} {y : (X.part U hU).S} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a (pval hU y)) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (pval hU y)) :
    (X.part U hU).tmap (E := E) (fun y => a (pval hU y)) (fun y => u (pval hU y)) y = X.tmap (E := E) a u (pval hU y) := by
  have h1 := (ha.hasMFDerivAt.comp y (hasMFDerivAt_pval y)).mfderiv
  have h2 := (hu.hasMFDerivAt.comp y (hasMFDerivAt_pval y)).mfderiv
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
  · exact congrArg (fun L : E2 →L[ℝ] ℝ => L v) h1
  · exact congrArg (fun L : E2 →L[ℝ] E => L v) h2

end Along

/-! ## 2. Buildings -/

namespace Building

variable [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} {l h : ℕ}

/-- The points with weights of `α|_W`. -/
theorem mem_pts_restrict (hp : α.data.IsPart W l h) (y : (α.restrict le_rfl (δ.δ 0).pos hp).dom.S) :
    y ∈ ((α.restrict le_rfl (δ.δ 0).pos hp).ends δ).pts ↔ pval hp.clopen.1 y ∈ (α.ends δ).pts := by
  rw [mem_pts_ends, mem_pts_ends, ← not_iff_not, not_or, not_or]
  exact ⟨fun h1 => hp.agree.mem_nodalPts α.isBuilding h1.1 h1.2, fun h1 => hp.agree.notMem_of h1.1 h1.2⟩

/-- **The restriction of a form along `α` to a part of `α`.** -/
def partForm (hp : α.data.IsPart W l h) : α.mu δ 0 →ₗ[ℝ] (α.restrict le_rfl (δ.δ 0).pos hp).mu δ 0 where
  toFun e := ⟨fun y => e.1 (pval hp.clopen.1 y), EndSystem.comp_pval_mem_along (mem_pts_restrict hp) (fun _ _ => rfl) e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem partForm_apply (hp : α.data.IsPart W l h) (e : α.mu δ 0) (y : (α.restrict le_rfl (δ.δ 0).pos hp).dom.S) : (partForm hp e).1 y = e.1 (pval hp.clopen.1 y) := rfl

/-- **The restriction carries `½(Tũ + J̃ Tũ j)` of `α` to that of `α|_W`.** -/
theorem partForm_crSection [HasProperEmbedding E Q] (hp : α.data.IsPart W l h) :
    partForm hp ⟨α.crSection δ, α.crSection_mem⟩ = ⟨(α.restrict le_rfl (δ.δ 0).pos hp).crSection δ, (α.restrict le_rfl (δ.δ 0).pos hp).crSection_mem⟩ := by
  refine Subtype.ext (funext fun y => ?_)
  rw [partForm_apply]
  by_cases hy : y ∈ ((α.restrict le_rfl (δ.δ 0).pos hp).ends δ).pts
  · change crForm _ _ _ _ _ = crForm _ _ _ _ _
    rw [crForm, crForm, if_pos hy, if_pos ((mem_pts_restrict hp y).1 hy)]
  · have hy' : pval hp.clopen.1 y ∉ (α.ends δ).pts := fun h' => hy ((mem_pts_restrict hp y).2 h')
    have h1 := not_or.1 fun h' => hy' (mem_pts_ends.2 h')
    change crForm _ _ _ _ _ = crForm _ _ _ _ _
    rw [crForm, crForm, if_neg hy, if_neg hy']
    have h2 := tmap_pval (y := y) ((α.isBuilding.contMDiffAt_a le_rfl h1.1 h1.2).mdifferentiableAt one_ne_zero) ((α.isBuilding.contMDiffAt_u le_rfl h1.1 h1.2).mdifferentiableAt one_ne_zero)
    change _ = (1 / 2 : ℝ) • ((α.dom.part _ hp.clopen.1).tmap (fun y => α.data.a (pval hp.clopen.1 y)) (fun y => α.data.u (pval hp.clopen.1 y)) y + _ ∘L (α.dom.part _ hp.clopen.1).tmap (fun y => α.data.a (pval hp.clopen.1 y)) (fun y => α.data.u (pval hp.clopen.1 y)) y ∘L _)
    rw [h2]
    rfl

/-- The restriction of a form to the piece `c`. -/
def pieceForm [α.Partition] (c : α.floorPieces) : α.mu δ 0 →ₗ[ℝ] (pieceBuilding le_rfl (δ.δ 0).pos c).mu δ 0 := partForm (isPart_pieceSet c)

theorem pieceForm_crSection [HasProperEmbedding E Q] [α.Partition] (c : α.floorPieces) :
    pieceForm c ⟨α.crSection δ, α.crSection_mem⟩ = ⟨(pieceBuilding le_rfl (δ.δ 0).pos c).crSection δ, (pieceBuilding le_rfl (δ.δ 0).pos c).crSection_mem⟩ := partForm_crSection (isPart_pieceSet c)

/-- If the restriction to the piece is `0`, the form is `0` on the piece. -/
theorem eq_zero_of_pieceForm [α.Partition] {c : α.floorPieces} {e : α.mu δ 0} (h : pieceForm c e = 0) {z : α.dom.S} (hz : z ∈ pieceSet c) : e.1 z = 0 := by
  obtain ⟨y, hy⟩ := exists_pval (hU := (isPart_pieceSet c).clopen.1) (show z ∈ (⟨pieceSet c, (isPart_pieceSet c).clopen.2⟩ : TopologicalSpace.Opens _) from hz)
  have h5 := congrFun (congrArg Subtype.val h) y
  rw [← hy]
  exact h5

end Building

end SFT
