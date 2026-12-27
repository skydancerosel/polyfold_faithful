import SFT.Perturbation.ProductPositionBuildings
import SFT.Perturbation.LocalCompactness
import SFT.Building.SmoothPointLevels

/-!
# Products are in general position: solutions, and the product formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 15.3.5.

* **`mem_smoothSet_of_pos`**: if `Λ(∂̄_J̃(x)) > 0` for an sc⁺-multisection `Λ` near `x`, then `x` is a smooth point; **`ChartTriv.isLevel_of_smooth`**: the building over a smooth point has level `m` for all `m`;
* `Building.up_pieceForm`: the restriction to a piece is `Building.resForm`;
* **`isProductNear_of_isProductAt`**: the product formula `Λ(α, e) = ∏_p Θ(α_p, e|_p)` near `x`, on the stratum of `x`, gives `IsProductNear`;
* **`isReducedOntoAtPt_of_pieces`**: general position at `x` from general position at the pieces, where the variations are only needed if `x` is a smooth solution.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q]

/-- The restriction to a piece, in the two notations. -/
theorem Building.up_pieceForm {α : Building H 3 (δ.δ 0).δ} [α.Partition] (p : α.floorPieces) (e : α.mu δ 0) : Forms.up _ (pieceForm p e) = α.resForm p (Forms.up _ e) :=
  Forms.ext_eval fun y v => (resForm_eval p (Forms.up _ e) y v).symm

/-- The class of the pair does not depend on the name. -/
theorem π_pair_eq_formClass {α : Building H 3 (δ.δ 0).δ} (m : BuildingName δ) (e : α.mu δ 0) : (formsFunctor δ).groupoid.π (pair α m e) = formClass α (Forms.up _ e) :=
  (π_pair_act (Iso.refl α) m none e).trans (by rw [Iso.act_refl]; rfl)

variable {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 1. Solutions are smooth -/

/-- **The building over a smooth point has all levels.** -/
theorem ChartTriv.isLevel_of_smooth {x : a.S.A.Obj} (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) (h : y ∈ a.S.A.X.PObj.smoothSet) (m : ℕ) : (T.bld y).IsLevel δ m := by
  have h1 : T.ψ y ∈ T.i.X.polyfold.smoothSet := mem_iInter.2 fun m => T.iso.base.isScSmoothOn.mapsTo_levelSet m ⟨hy, mem_iInter.1 h m⟩
  exact smoothPointsAreSmooth T.i (T.ψ y) h1 m

/-- **Solutions are smooth points**: `Λ(f(x)) > 0`, with data for `Λ` near `x`. -/
theorem mem_smoothSet_of_pos (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {Λ : a.S.A.W → ℚ≥0} {x : a.S.A.X.PObj.Level 1} (d : LocalLinData a.S.A Λ x) (h : 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x))) :
    a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet :=
  mem_smoothSet_of_mem_scaledSol hF.2 (Θ := {1}) ⟨d.O, d.k, d.s, d.σ, d.isOpen, d.sub d.mem, d.rep⟩ ((mem_scaledSol_one hF.1.1.1).2 h)

/-! ## 2. The product formula -/

/-- Where the product is positive, the form vanishes on the trivial cylinders and all factors are positive. -/
theorem pos_of_isProductAt {α : Building H 3 (δ.δ 0).δ} {x : ℚ≥0} {Θ₀ : FormSpace δ → ℚ≥0} {e : α.mu δ 0} (h : IsProductAt x (fun _ : α.floorPieces => Θ₀) (Forms.up _ e)) (hx : 0 < x) :
    VanishesOnCyl (Forms.up _ e) ∧ ∀ c : α.floorPieces, 0 < Θ₀ (formClass (α.piece c) (Forms.up _ (pieceForm c e))) := by
  unfold IsProductAt at h
  split_ifs at h with h1
  · refine ⟨h1, fun c => ?_⟩
    rw [h] at hx
    rw [up_pieceForm]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 hx.ne' c (Finset.mem_univ c))
  · exact absurd (h ▸ hx) (lt_irrefl _)

/-- **The product formula near `x`** for functions `Λ₀`, `Θ₀` of the pairs (building, form) gives `IsProductNear`. -/
theorem isProductNear_of_isProductAt {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {Λ₀ Θ₀ : FormSpace δ → ℚ≥0}
    (h : ∀ᶠ y in 𝓝 (a.S.A.X.PObj.levelVal 1 x), a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) → ∀ e : (T.bld y).Forms, IsProductAt (Λ₀ (formClass (T.bld y) e)) (fun _ => Θ₀) e) :
    IsProductNear T (fun w => Λ₀ (a.S.Γ (a.S.A.E.toEpGroupoid.π w))) fun w => Θ₀ (a.S.Γ (a.S.A.E.toEpGroupoid.π w)) := by
  filter_upwards [h, T.iso.base.isOpen_source.mem_nhds T.mem] with y hy hV hd w hw
  have h1 : a.S.Γ (a.S.A.E.toEpGroupoid.π w.1) = formClass (T.bld y) (Forms.up _ (T.form y w)) := (ChartTriv.π_form hV w).trans (π_pair_eq_formClass _ _)
  have h2 := pos_of_isProductAt (hy hd (Forms.up _ (T.form y w))) (h1 ▸ hw)
  refine ⟨h2.1, fun c w' hw' => ?_⟩
  obtain ⟨m, h3⟩ := hw'
  rw [h3, π_pair_eq_formClass]
  exact h2.2 c

/-! ## 3. General position -/

/-- **Products are in general position**, where the variations are only needed at smooth solutions: if `(∂̄_J̃, Θ)` is in general position at the points `x_b` over the pieces, and `x`, where it is a smooth point with `Λ(∂̄_J̃(x)) > 0`, has a germ of variations together with its pieces, then `(∂̄_J̃, Λ)` is in general position at `x`. -/
theorem isReducedOntoAtPt_of_pieces {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) {B : Type} (xb : B → a.S.A.X.PObj.Level 1)
    (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {Λ Θ : a.S.A.W → ℚ≥0} (hΛ : IsProductNear T Λ Θ)
    (hV : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet → 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x)) → ∃ 𝔤, PieceVariations T xb Tb 𝒜 𝔤)
    (hΘ : ∀ b, Nonempty (LocalLinData a.S.A Θ (xb b))) (hgp : ∀ b, IsReducedOntoAtPt a.F Θ (xb b)) : IsReducedOntoAtPt a.F Λ x := by
  by_cases h : 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x))
  · by_cases hd : Nonempty (LocalLinData a.S.A Λ x)
    · obtain ⟨d⟩ := hd
      have hs := mem_smoothSet_of_pos hF d h
      obtain ⟨𝔤, 𝔓⟩ := hV hs h
      exact 𝔓.isReducedOntoAtPt ha hF (T.isLevel_of_smooth T.mem hs) hΛ hΘ hgp
    · intro L hL
      rw [linearization, dif_neg hd] at hL
      simp at hL
  · intro L hL
    rw [linearization_eq_zero hF (not_lt.1 h |>.antisymm zero_le)] at hL
    simp at hL

end SFT
