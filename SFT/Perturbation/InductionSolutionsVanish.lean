import SFT.Perturbation.InductionStatements
import SFT.Perturbation.EndBlindSupport
import SFT.Perturbation.InductionPieceLimits
import SFT.Perturbation.FloorsAlongFace

/-!
# The solutions of the collar formula are holomorphic in the necks and at the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4, D1.8, D2.4 (ii).

Let `p` be a product of solutions and `Λ` a functor given by the collar formula near `p`. In a chart `X` centred at `p` there is a depth `ℓ₀` such that for the members `Ψ(x)`, `x` near the centre, all forms `e` with `Λ(e) > 0` vanish on the trivial cylinders of `p`, and at depth `> ℓ₀` in the discs at all punctures and at all nodal points of the centre. If `∂̄Ψ(x) = s e`,
then `∂̄Ψ(x)` vanishes there too; these are the two hypotheses of `PiecesNearOfHolomorphic`.

* `ChartTriv.form_surjective`, `ChartTriv.exists_pt`: the forms and the points of the chart come from the model.
* **`exists_vanish_near`**: for a functor of the class `ebClass` with one section structure near `p` which does not see the large depths (`HasNeckRep`).
* **`exists_vanish_of_collar`**: for a functor with `IsCollar`, from `CollarExists` and `CollarUnique`.
* **`piecesNear_of_collar`**: near `p` the pieces of a building `α` with `Λ(e) > 0`, `∂̄α = s e` are near the parts of `p` in their own spaces, from `PiecesNearOfHolomorphic`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

section Triv

variable {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x)

/-- Every form along the building over `y` comes from a vector over `y`. -/
theorem ChartTriv.form_surjective {y : R.S.A.Obj} (hy : y ∈ T.V) : Function.Surjective (T.form y) := fun η => by
  have hV' : T.ψ y ∈ T.V' := T.iso.base.mapsTo hy
  obtain ⟨M, hM⟩ := T.iso.fiber_linear_inv _ hV'
  let k := (T.i.D.toForms (T.ψ y)).symm η
  have h1 : R.S.A.P (M k).1 = y := (M k).2.trans (T.iso.base.left_inv y hy)
  have h2 : T.Φ (M k).1 = k.1 := by rw [hM k]; exact T.iso.zero.right_inv _ (show T.i.D.proj k.1 ∈ T.V' by rw [show T.i.D.proj k.1 = T.ψ y from k.2]; exact hV')
  refine ⟨⟨(M k).1, h1⟩, ?_⟩
  rw [T.form_apply hy ⟨(M k).1, h1⟩ (by rw [h2]; exact k.2)]
  exact (congrArg (T.i.D.toForms (T.ψ y)) (Subtype.ext h2)).trans ((T.i.D.toForms (T.ψ y)).apply_symm_apply η)

/-- The points of the chart near the centre come from points of the model near `x`. -/
theorem ChartTriv.exists_pt (hT : T.ψ x = T.i.X.centerPt) {V : Set R.S.A.Obj} (hV : V ∈ 𝓝 x) : ∀ᶠ r in 𝓝 T.i.X.center, ∀ hr : r ∈ T.i.X.O, ∃ y ∈ V ∩ T.V, T.pt y = ⟨r, hr⟩ := by
  have h1 : T.ψ x ∈ T.V' := T.iso.base.mapsTo T.mem
  have h2 : ContinuousAt T.ψinv (T.ψ x) := T.iso.base.isScSmoothOn_inv.continuousOn.continuousAt (T.iso.base.isOpen_target.mem_nhds h1)
  have h3 : ∀ᶠ z in 𝓝 (T.ψ x), z ∈ T.V' ∧ T.ψinv z ∈ V ∩ T.V := (T.iso.base.isOpen_target.eventually_mem h1).and
    (h2.eventually (by rw [T.iso.base.left_inv x T.mem]; exact inter_mem hV (T.iso.base.isOpen_source.mem_nhds T.mem)))
  rw [hT] at h3
  have h4 : ∀ᶠ r : T.i.X.O in 𝓝 ⟨T.i.X.center, T.i.X.center_mem⟩, (ULift.up r : T.i.X.Space) ∈ T.V' ∧ T.ψinv (ULift.up r) ∈ V ∩ T.V := (continuous_uliftUp.tendsto _).eventually h3
  rw [nhds_subtype_eq_comap, eventually_comap] at h4
  filter_upwards [h4] with r h5 hr
  obtain ⟨h6, h7⟩ := h5 ⟨r, hr⟩ rfl
  exact ⟨_, h7, by rw [ChartTriv.pt, T.iso.base.right_inv _ h6]⟩

theorem ChartTriv.pullΛ_form (Λ : FormSpace δ → ℚ≥0) {y : R.S.A.Obj} (hy : y ∈ T.V) (w : R.S.A.P ⁻¹' {y}) : pullΛ R Λ w = Λ (formClass (T.bld y) (Building.Forms.up _ (T.form y w))) := by
  rw [pullΛ, ChartTriv.π_form hy w]
  exact congrArg Λ ((Building.π_pair_act (Building.Iso.refl _) _ none _).trans (by rw [Building.Iso.act_refl]; rfl))

end Triv

/-- **The forms with `Λ(e) > 0` near `p` vanish in the necks and at the ends.** Let `Λ` be of the class `ebClass` at the objects over `[p]`, with one section structure near `p` which does not see the large depths. Then there are a full chart `X` centred at `p` and `ℓ₀ ≥ 0`, such that for `x` near the centre every form `e` along `Ψ(x)` with `Λ(e) > 0` vanishes on the trivial cylinders of the centre, and at depth `> ℓ₀` in the discs at the punctures and at the nodal points. -/
theorem exists_vanish_near {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {p : Building H 3 (δ.δ 0).δ} (hn : HasNeckRep R Λ (buildingClass δ p)) (h : ∀ x, R.g x = buildingClass δ p → (ebClass R).mem (pullΛ R Λ) x) :
    ∃ (X : ChartData δ) (_ : Building.Iso p (X.glued X.center X.center_mem)) (ℓ₀ : ℝ), X.IsFull ∧ 0 ≤ ℓ₀ ∧ ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) →
      VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) e.down ∧ VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) e.down := by
  obtain ⟨x, T, d, L, O, hx, hT, hd, hO, hxO, -, k, s, σ, h1, h2⟩ := hn
  obtain ⟨V, ℓ₀, k0, v1, v2, v3, v4⟩ := exists_vanish_of_ebClass T hT (h x hx)
  have hf : T.i.X.B.punct.Finite := T.i.X.hB.finite_special.subset BuildingData.punct_subset_special
  obtain ⟨C, hC, hC'⟩ := exists_discPart_subset hf hd fun z hz => (T.i.X.𝓕.𝔅.isHolChart (.inl hz)).1
  obtain ⟨Φ⟩ := exists_iso_center T hT hx
  obtain ⟨Φ', -⟩ := T.i.X.exists_isoCenter
  refine ⟨T.i.X, Φ.trans Φ', max ℓ₀ (max (L - 1) 0 + C), T.i.full, k0.trans (le_max_left _ _), ?_⟩
  filter_upwards [T.exists_pt hT ((v1.inter hO).mem_nhds ⟨v2, hxO⟩)] with r hr0 hr
  obtain ⟨y, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := hr0 hr
  have key : ∀ (z : T.i.X.O), T.pt y = z → ∀ e : (T.i.X.glued z.1 z.2).Forms, 0 < Λ (formClass (T.i.X.glued z.1 z.2) e) →
      VanishesOn (p := z) (discPart T.i.X.𝓕.𝔅.chart T.i.X.B.punct (max ℓ₀ (max (L - 1) 0 + C)) ∪ {y | T.i.X.B.IsTrivialCyl y}) e.down ∧ VanishesOn (p := z) (discPart T.i.X.𝓕.𝔅.chart T.i.X.Srf.nodalPts (max ℓ₀ (max (L - 1) 0 + C))) e.down := by
    rintro _ rfl e he
    obtain ⟨w, hw⟩ := T.form_surjective a3 e.down
    have b1 : 0 < pullΛ R Λ w := by rw [T.pullΛ_form Λ a3 w, hw]; exact he
    rw [← hw]
    refine ⟨?_, (v4 _ (le_max_left _ _) y a1 w b1).2⟩
    obtain ⟨j, hj⟩ := exists_sec_of_pos h1 a2 w b1
    exact ((h2 j).vanish y a2 w hj).mono (union_subset_union_left _ ((discPart_anti _ _ (le_max_right _ _)).trans (((hC' _ (le_max_right _ _)).2).trans (discPart_anti _ _ (le_max_left _ _)))))
  exact key ⟨r, hr⟩ a4

/-- The same for all functors given by the collar formula near a product of solutions, from `CollarExists` and `CollarUnique`. -/
theorem exists_vanish_of_collar {K : Type} [DataKeys δ K] {R : CRRep δ} (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) {𝒟 : K → ClassData δ} {a : K} (h𝒟 : EarlierGood R stdRho 𝒟 a) {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a)
    {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (_ : Building.Iso p (X.glued X.center X.center_mem)) (ℓ₀ : ℝ), X.IsFull ∧ 0 ≤ ℓ₀ ∧ ∀ᶠ r in 𝓝 X.center, ∀ (hr : r ∈ X.O) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) →
      VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ₀ ∪ {y | X.B.IsTrivialCyl y}) e.down ∧ VanishesOn (p := ⟨r, hr⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ₀) e.down := by
  obtain ⟨V, Λ', hV, hpV, h1, h2, h3⟩ := hE hc 𝒟 a h𝒟 p t hp
  obtain ⟨V', hV', hpV', h4⟩ := hU hc 𝒟 a h𝒟 p t hp Λ Λ' hΛ h2
  obtain ⟨X, Φ, ℓ₀, x1, x2, x3⟩ := exists_vanish_near h3 fun x hx => h1.2 x (by change R.g x ∈ V; rw [hx]; exact hpV)
  refine ⟨X, Φ, ℓ₀, x1, x2, ?_⟩
  filter_upwards [x3, x1.eventually_class_mem hV' (by obtain ⟨Φ', -⟩ := X.exists_isoCenter; rw [← buildingClass_eq.2 ⟨Φ.trans Φ'.symm⟩]; exact hpV')] with r h5 h6 hr e he
  exact h5 hr e (by rwa [h4 _ (by rw [formBase_formClass]; exact h6 hr)] at he)

/-- **The pieces of the solutions of the collar formula near `p`** (D2.4 (ii) for the solutions of `Λ`), from `CollarExists`, `CollarUnique` and `PiecesNearOfHolomorphic`: in a full chart `X` at `p`, for every cover by parts of `p` with charts, neighbourhoods and tests, and `x` near the centre with `∂̄Ψ(x) = s e`, `Λ(e) > 0`, all pieces of `Ψ(x)` are near parts of `p` in the spaces of buildings of their classes. -/
theorem piecesNear_of_collar {K : Type} [PartKeys δ K] {R : CRRep δ} (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) {𝒟 : K → ClassData δ} {a : K} (h𝒟 : EarlierGood R stdRho 𝒟 a) {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a)
    (hN : PiecesNearOfHolomorphic p a) {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ 𝒞 : PartCover Φ a, ∀ᶠ r in 𝓝 X.center, ∀ hr : r ∈ X.O,
      (∃ (s : ℝ) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) ∧ (X.glued r hr).cr = s • e) → letI := DataKeys.part a (X.glued r hr); 𝒞.AllNear hr fun i c => 𝒞.StronglyNear i hr c := by
  obtain ⟨X, Φ, ℓ₀, x1, x2, x3⟩ := exists_vanish_of_collar hE hU hc h𝒟 hp hΛ
  refine ⟨X, Φ, x1, fun 𝒞 => ?_⟩
  filter_upwards [x3, hN (mem_prodSols.1 hp).1 (mem_prodSols.1 hp).2.2.1 X Φ x1 𝒞 ℓ₀] with r h1 h2 hr ⟨s, e, he, hs⟩
  obtain ⟨h3, h4⟩ := h1 hr e he
  have h5 : ∀ S : Set X.Srf.S, VanishesOn (p := ⟨r, hr⟩) S e.down → VanishesOn (p := ⟨r, hr⟩) S (X.glued r hr).cr.down := fun S h ζ hζ => by
    have h6 := congrArg (fun e : (X.glued r hr).Forms => e.down.1 ζ) hs
    exact h6.trans ((congrArg (s • ·) (h ζ hζ)).trans (smul_zero _))
  exact h2 hr (h5 _ h3) (h5 _ h4)

end SFT
