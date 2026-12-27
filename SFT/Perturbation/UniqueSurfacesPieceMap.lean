import SFT.Perturbation.UniqueSurfacesTransition
import SFT.Perturbation.CollarExistsCompare
import SFT.Perturbation.SameShapeData

/-!
# The surfaces near the centre of a chart, in another family

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

* `IsPieceMap`: an isomorphism of a member of the family `𝓕'` with the surface of a building `β ≅ X(q)`, compatible with the components, the coordinates at the free punctures, the marked points; `eventually_pieceMap`: it exists, and it can be chosen compatible with a test and so that on representatives it depends only on the parameters of `q`.
* **`PieceTransition.eventually_pieceMap`**: it exists for `q` near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {P' F' : Set (NodedSurface.sigma X.Y).S} {𝓕' : BuildingFamily X.B P' F'}

/-- **`θ` identifies the member `o'` of the family `𝓕'` with the surface of `β ≅ X(q)`**; `ϖ(y)` is the point `[y]` of `β`. -/
structure PieceTransition.IsPieceMap (tr : PieceTransition X 𝓕') (q : X.Sp 0) (o' : 𝓕'.T.Par) {Y : NodedSurface} (ϖ : (NodedSurface.sigma X.Y).S → Y.S) (θ : (multi (𝓕'.T.member o')).Iso Y) : Prop where
  comp : ∀ c y, ∃ y', ϖ ⟨c, y⟩ = θ.φ ⟨c, y'⟩
  ends : ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), ∀ᶠ ζ in 𝓝 (0 : ℂ), ∃ y', (𝓕'.𝔅.free z hz).symm ζ = ⟨z.1, y'⟩ ∧ ϖ ((X.𝓕.𝔅.free z hz).symm (tr.f z (X.𝓕.famPar q z.1, ζ))) = θ.φ (𝓕'.T.pr o' z.1 y')
  marks : ∀ l, θ.φ '' (multiMarks (𝓕'.T.member o') l) = ϖ '' multiMarks (markedPieces X.B X.P) l

/-- **For `q` near the centre the surface is a member of the family `𝓕'`**, with the parameter `μ(q)`. On representatives the isomorphism is `[y] ↦ j(o, y)`, where `j` depends only on the parameters `o` of `q`. -/
theorem PieceTransition.eventually_pieceMap (tr : PieceTransition X 𝓕') (T : ∀ c, Finset (X.Y c).S) (V : ∀ c, (X.Y c).S → Set (X.Y c).S) (hT : ∀ c, ∀ p ∈ T c, p ∉ nodalPts (X.Y c) ∧ V c p ∈ 𝓝 p) :
    ∃ (U : ∀ c, (X.Y c).S → Set (X.Y c).S) (j : ∀ o : ParOf X, (NodedSurface.sigma X.Y).S → (multi (𝓕'.T.member (parMap tr.μ o))).S), (∀ c, ∀ p ∈ T c, U c p ∈ 𝓝 p) ∧ ∀ᶠ q in 𝓝 X.center, ∀ (hq : q ∈ X.O) (β : Building H 3 (δ.δ 0).δ) (Ψ : Building.Iso β (X.glued q hq)),
    ∃ θ : (multi (𝓕'.T.member (parMap tr.μ (X.𝓕.famPar q)))).Iso β.dom, tr.IsPieceMap q _ (fun y => Ψ.φ.symm.φ (X.pr q y)) θ ∧
      (∀ c, ∀ p ∈ T c, ∀ z ∈ U c p, ∃ s ∈ V c p, Ψ.φ.symm.φ (X.pr q ⟨c, z⟩) = θ.φ (𝓕'.T.pr (parMap tr.μ (X.𝓕.famPar q)) c s)) ∧
      ∀ y, Ψ.φ.symm.φ (X.pr q y) = θ.φ (j (X.𝓕.famPar q) y) := by
  classical
  obtain ⟨U, hU, tr_iso⟩ := tr.iso T V hT
  -- the isomorphisms, one for each parameter
  let P : ∀ o : ParOf X, ∀ ho : ∀ c, o c ∈ (X.𝓕.T.F c).O, MultiIso (X.𝓕.T.member (parIn X o ho)) (𝓕'.T.member (parMap tr.μ o)) → Prop := fun o ho Φ =>
    (∀ c y, ∃ y', Φ.1.φ (X.𝓕.T.pr (parIn X o ho) c y) = ⟨c, y'⟩) ∧ (∀ c, ∀ p ∈ T c, ∀ z ∈ U c p, ∃ q ∈ V c p, Φ.1.φ (X.𝓕.T.pr (parIn X o ho) c z) = 𝓕'.T.pr (parMap tr.μ o) c q) ∧
      ∀ z (hz : z ∈ X.B.neg ∪ X.B.pos), ∀ᶠ ζ in 𝓝 (0 : ℂ), ∃ y y', (X.𝓕.𝔅.free z hz).symm (tr.f z (o z.1, ζ)) = ⟨z.1, y⟩ ∧ (𝓕'.𝔅.free z hz).symm ζ = ⟨z.1, y'⟩ ∧ Φ.1.φ (X.𝓕.T.pr (parIn X o ho) z.1 y) = 𝓕'.T.pr (parMap tr.μ o) z.1 y'
  let j : ∀ o : ParOf X, (NodedSurface.sigma X.Y).S → (multi (𝓕'.T.member (parMap tr.μ o))).S := fun o y =>
    if h : ∃ ho, ∃ Φ, P o ho Φ then h.choose_spec.choose.1.φ (X.𝓕.T.pr (parIn X o h.choose) y.1 y.2) else 𝓕'.T.pr _ y.1 y.2
  refine ⟨U, j, hU, ?_⟩
  have t1 : Tendsto (fun q : X.Sp 0 => X.𝓕.famPar q) (𝓝 X.center) (𝓝 0) := by
    have h := tendsto_pi_nhds.2 fun c => X.𝓕.tendsto_famPar (hB := X.hB) X.v₀ c
    exact h
  filter_upwards [t1.eventually tr_iso] with q h1 hq β Ψ
  have hO : ∀ c, X.𝓕.famPar q c ∈ (X.𝓕.T.F c).O := (goodAt hq).param
  have hex : ∃ ho, ∃ Φ, P (X.𝓕.famPar q) ho Φ := ⟨hO, h1 hO⟩
  obtain ⟨Φ, hj, h2, h3, h4⟩ : ∃ Φ : MultiIso (X.𝓕.T.member (parIn X (X.𝓕.famPar q) hO)) (𝓕'.T.member (parMap tr.μ (X.𝓕.famPar q))), (∀ y, j (X.𝓕.famPar q) y = Φ.1.φ (X.𝓕.T.pr (parIn X (X.𝓕.famPar q) hO) y.1 y.2)) ∧ P (X.𝓕.famPar q) hO Φ :=
    ⟨hex.choose_spec.choose, fun y => dif_pos hex, hex.choose_spec.choose_spec⟩
  have hpar : X.𝓕.parO q = parIn X (X.𝓕.famPar q) hO := funext fun c => Subtype.ext (optO_val _ (hO c))
  obtain ⟨e, he⟩ : ∃ e : (X.glued q hq).dom.Iso (multi (X.𝓕.T.member (parIn X (X.𝓕.famPar q) hO))), ∀ c y, e.φ (X.pr q ⟨c, y⟩) = X.𝓕.T.pr (parIn X (X.𝓕.famPar q) hO) c y := by
    rw [← hpar]; exact BuildingFamily.exists_memberIso (glueReg hq) hO
  let θ : (multi (𝓕'.T.member (parMap tr.μ (X.𝓕.famPar q)))).Iso β.dom := (Φ.1.symm.trans e.symm).trans Ψ.φ.symm
  have key : ∀ c y, Ψ.φ.symm.φ (X.pr q ⟨c, y⟩) = θ.φ (Φ.1.φ (X.𝓕.T.pr (parIn X (X.𝓕.famPar q) hO) c y)) := fun c y => by
    change _ = Ψ.φ.symm.φ (e.symm.φ (Φ.1.symm.φ (Φ.1.φ _)))
    rw [Iso.symm_φ_apply, ← he c y]
    exact congrArg Ψ.φ.symm.φ (e.symm_φ_apply _).symm
  refine ⟨θ, ⟨fun c y => ?_, fun z hz => ?_, fun l => ?_⟩, fun c p hp z hz => ?_, fun y => (key y.1 y.2).trans (congrArg θ.φ (hj y).symm)⟩
  · obtain ⟨y', h⟩ := h2 c y
    exact ⟨y', by rw [key, h]⟩
  · filter_upwards [h4 z hz] with ζ ⟨y, y', k1, k2, k3⟩
    exact ⟨y', k2, by rw [k1, key, k3]⟩
  · rw [← Φ.2 l, X.𝓕.T.multiMarks_member]
    refine (image_image _ _ _).trans ((image_image _ _ _).trans (image_congr fun y _ => (key y.1 y.2).symm))
  · obtain ⟨s, hs, h⟩ := h3 c p hp z hz
    exact ⟨s, hs, by rw [key, h]⟩

end SFT
