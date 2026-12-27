import SFT.Perturbation.DecompositionTransport
import SFT.Perturbation.DecompositionFamily
import SFT.Perturbation.EndDepth

/-!
# Decompositions into one piece, along an isomorphism of the domains

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 12.

* **`Decomposition.ofIso`**, `ofIso_isExact`: a building `β` with the domain of `α`, whose map is that of `α`, straightened at the depth `L` in given discs at the free punctures, gives an exact decomposition of `α` into one piece.
* `exists_surfIso`: over a chart without interface pairs the domains of the members `q`, `q'` agree, if the parameters `r`, `a`, `v` are the same. `agreesAlong_surfIso`: the other data of the members agree too.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

section OfIso

variable {α β : Building H 3 (δ.δ 0).δ} {S : Set β.dom.S} (ρ : EndStraightening H) (L : ℝ) (d : DiscFam δ) (e : β.dom.Iso α.dom) (he : BuildingData.AgreesAlong e β.data α.data S)
  (φ : β.dom.S → OpenPartialHomeomorph β.dom.S ℂ) (hd : (endDiscs (K := Unit) (Y := fun _ => β.dom) fun e => φ e.2).IsDiscs univ {e | e.2 ∈ β.data.neg ∪ β.data.pos})
  (hφ : ∀ z ∈ β.data.neg ∪ β.data.pos, ∃ hz : β.dom.IsHolChart (φ z) z, d β z = Perturbation.DiscAt.mk (CoordAt.ofChart hz))
  (hmap : ∀ y ∉ β.data.punct, (∀ z ∈ β.data.neg ∪ β.data.pos, ¬ (y ∈ (φ z).source ∧ ‖φ z y‖ < 1)) → β.data.u y = α.data.u (e.φ y) ∧ β.data.a y = α.data.a (e.φ y))
  (hend : ∀ z ∈ β.data.neg ∪ β.data.pos, ∀ s t : ℝ, 0 < s → (β.data.a (β.dom.polar (φ z) (s, t)), β.data.u (β.dom.polar (φ z) (s, t))) =
    ρ (β.data.orbit z) (endSign β.data z) L (fun p => (α.data.a (e.φ (β.dom.polar (φ z) p)), α.data.u (e.φ (β.dom.polar (φ z) p)))) (s, t))

include he in
theorem free_iff_of_iso (z : β.dom.S) : e.φ z ∈ α.data.neg ∪ α.data.pos ↔ z ∈ β.data.neg ∪ β.data.pos := or_congr (he.neg z) (he.pos z)

/-- **One piece, along an isomorphism of the domains.** -/
def Decomposition.ofIso : Decomposition ρ L (fun _ : Unit => d) (fun _ => β) α where
  r := 1 / 2
  r_pos := by norm_num
  r_lt := by norm_num
  φ e := φ e.2
  𝔓 := ⟨∅, id, fun _ => 0⟩
  Θ x := e.φ x.2
  R := univ
  ends _ h := h.elim
  discs := hd
  isDisc e he := hφ e.2 he
  gluing := by
    refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, fun t => ?_, ?_⟩
    · exact iff_of_true (mem_univ _) ⟨⟨(), e.φ.symm t⟩, ⟨mem_univ _, fun _ h => h.elim⟩, e.φ.apply_symm_apply t⟩
    · rintro ⟨-, p⟩ - ⟨-, q⟩ -
      refine ⟨fun h => Or.inl (congrArg (Sigma.mk ()) (e.φ.injective h)), ?_⟩
      rintro (h | ⟨_, h, -⟩)
      · exact congrArg e.φ (eq_of_heq (Sigma.mk.inj h).2)
      · exact h.elim
  rest x h := absurd (mem_univ x) h
  hol _ y _ := ⟨_, ((e.φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt, fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (e.holo _)⟩
  free b ζ h _ := ((free_iff_of_iso e he ζ).2 h).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)
  c _ := 0
  map _ y hy h := by
    obtain ⟨h1, h2⟩ := hmap y hy fun z hz h' => h ⟨(), z⟩ hz ⟨y, h', rfl⟩
    exact ⟨h1, h2.trans (add_zero _).symm⟩
  map_end e he s t hs := by
    simp only [add_zero]
    exact hend e.2 he s t hs

theorem Decomposition.ofIso_isExact {N : ∀ x : β.dom.S, Set (CoordAt β.dom x)} (hN : ∀ z ∈ β.data.neg ∪ β.data.pos, ∃ h : β.dom.IsHolChart (φ z) z, CoordAt.ofChart h ∈ N z)
    (hc : ∀ z ∈ β.data.neg ∪ β.data.pos, ∀ y ∈ β.data.special, y ∈ (φ z).source → ‖φ z y‖ < 1 → y = z) : (Decomposition.ofIso ρ L d e he φ hd hφ hmap hend).IsExact fun _ => N where
  coord z hz := hN z.2 hz
  long _ h := h.elim
  clean z hz y hy h := by
    obtain ⟨y', ⟨h1, h2⟩, h3⟩ := h
    obtain rfl : y' = y := eq_of_heq (Sigma.mk.inj h3).2
    exact hc z.2 hz y' hy h1 h2
  joined _ h := h.elim
  free _ ζ h _ := ⟨e.φ ζ, (free_iff_of_iso e he ζ).2 h, .refl⟩
  exists_free x h := Or.inl ⟨(), e.φ.symm x, by
    refine ⟨(free_iff_of_iso e he _).1 ?_, fun h => h.elim, ?_⟩
    · rw [show e.φ (e.φ.symm x) = x from e.φ.apply_symm_apply x]; exact h
    · rw [show (Decomposition.ofIso ρ L d e he φ hd hφ hmap hend).Θ ⟨(), e.φ.symm x⟩ = x from e.φ.apply_symm_apply x]; exact .refl⟩
  mark x := ⟨fun h => ⟨(), e.φ.symm x, (he.mark _).1 (by rw [show e.φ (e.φ.symm x) = x from e.φ.apply_symm_apply x]; exact h), e.φ.apply_symm_apply x⟩, fun ⟨_, y, h, h'⟩ => h' ▸ (he.mark y).2 h⟩
  node _ y y' h := by rw [← e.nodes]; exact ⟨_, h, rfl⟩
  exists_node x x' h := by
    have h1 : s(x, x') ∈ Sym2.map e.φ '' β.dom.nodes := by rw [e.nodes]; exact h.1
    obtain ⟨p, hp, h2⟩ := h1
    refine ⟨(), e.φ.symm x, e.φ.symm x', ?_, e.φ.apply_symm_apply x, e.φ.apply_symm_apply x'⟩
    have h3 : p = s(e.φ.symm x, e.φ.symm x') := Sym2.map.injective e.φ.injective (h2.trans (congrArg₂ (fun a b => s(a, b)) (e.φ.apply_symm_apply x).symm (e.φ.apply_symm_apply x').symm))
    rw [← h3]; exact hp

end OfIso

namespace Perturbation

open SmallDiskStructure BuildingDisks BuildingFamily ChartData

variable {X : ChartData δ} [IsEmpty (IfacePair X.B)] {q q' : X.Sp 0}

theorem glPar_congr_a (ha : q'.1.2.1 = q.1.2.1) (p : Sym2 (NodedSurface.sigma X.Y).S) : glPar q'.1 p = glPar q.1 p := by
  have h : ¬ ∃ z : IfacePair X.B, s(z.1.1, z.1.2) = p := fun ⟨z, _⟩ => isEmptyElim z
  rw [glPar, glPar, dif_neg h, dif_neg h, ha]

theorem gluePar_congr_a (ha : q'.1.2.1 = q.1.2.1) : gluePar q'.1 = gluePar q.1 := funext fun c => Subtype.ext (funext fun p => by simp only [gluePar, glPar_congr_a ha])

theorem famPar_congr_a (ha : q'.1.2.1 = q.1.2.1) (hv : q'.2 = q.2) : X.𝓕.famPar q' = X.𝓕.famPar q := funext fun c => Prod.ext (funext fun _ => glPar_congr_a ha _) (congrFun hv c)

/-- **The domains agree**, if `a` and `v` are the same. -/
theorem exists_surfIso (ha : q'.1.2.1 = q.1.2.1) (hv : q'.2 = q.2) :
    ∃ e : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar q'.1) (X.𝓕.agrees_parO q')).Iso (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar q.1) (X.𝓕.agrees_parO q)), ∀ y, e.φ (X.pr q' y) = X.pr q y := by
  have key : ∀ (a a' : MultiPar X.Y) (k k' : ∀ c, AlmostComplexStructure E2 (X.Y c).S) (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k' c)), a = a' → k = k' →
      ∃ e : (MultiDisks.glued X.𝓕.𝔅.𝒟 a hk).Iso (MultiDisks.glued X.𝓕.𝔅.𝒟 a' hk'), ∀ y, e.φ (MultiDisks.proj X.𝓕.𝔅.𝒟 a hk y) = MultiDisks.proj X.𝓕.𝔅.𝒟 a' hk' y := by
    rintro a _ k _ hk hk' rfl rfl
    exact ⟨NodedSurface.Iso.refl _, fun _ => rfl⟩
  refine key _ _ _ _ _ _ (gluePar_congr_a ha) (funext fun c => ?_)
  have h1 : X.𝓕.parO q' = X.𝓕.parO q := funext fun c => congrArg (optO (X.𝓕.T.F c)) (congrFun (famPar_congr_a ha hv) c)
  rw [h1]

/-- **The data of the members agree** off the maps. -/
theorem agreesAlong_surfIso (hq : q ∈ X.O) (hq' : q' ∈ X.O) (hr : q'.1.1 = q.1.1) (e : (X.glued q' hq').dom.Iso (X.glued q hq).dom) (he : ∀ y, e.φ (X.pr q' y) = X.pr q y) {S : Set (X.glued q' hq').dom.S}
    (hS : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), y ∉ X.B.punct → X.pr q' y ∉ S → (X.glued q hq).data.u (X.pr q y) = (X.glued q' hq').data.u (X.pr q' y) ∧ (X.glued q hq).data.a (X.pr q y) = (X.glued q' hq').data.a (X.pr q' y))
    (hd : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1)) :
    BuildingData.AgreesAlong e (X.glued q' hq').data (X.glued q hq).data S := by
  have im : ∀ (N : Set (NodedSurface.sigma X.Y).S) (x : (X.glued q' hq').dom.S), e.φ x ∈ X.pr q '' N ↔ x ∈ X.pr q' '' N := fun N x => by
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, e.φ.injective ((he y).trans h)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (he y).symm⟩
  have rep : ∀ x : (X.glued q' hq').dom.S, ∃ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), X.pr q' y = x := exists_pr q'
  have ang : ∀ {p : X.Sp 0} (hp : p ∈ X.O) z z', (X.glued p hp).data.angle z z' = ∅ := fun hp z z' => eq_empty_of_forall_notMem fun w ⟨y, y', h, _⟩ => isEmptyElim (⟨(y, y'), h⟩ : IfacePair X.B)
  refine ⟨im _, im _, im _, fun x => ?_, fun x => ?_, fun z z' => ?_, fun x hx hxS => ?_, 0, fun x hx hxS => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := rep x
    rw [he]
    exact (glueBuilding_floor (X.𝓕.agrees_parO q) (mem_glueDom hq) (hd ▸ hy)).trans ((congrArg (fun r => floorIndex r (X.B.floor y)) hr.symm).trans (glueBuilding_floor (X.𝓕.agrees_parO q') (mem_glueDom hq') hy).symm)
  · obtain ⟨y, hy, rfl⟩ := rep x
    rw [he]
    exact (glueBuilding_orbit (hd ▸ hy)).trans (glueBuilding_orbit hy).symm
  · rw [ang hq, ang hq', image_empty]
  · obtain ⟨y, hy, rfl⟩ := rep x
    rw [he]
    exact (hS y hy (fun h => hx ((glueBuilding_mem_punct (mem_glueDom hq') hy).2 h)) hxS).1
  · obtain ⟨y, hy, rfl⟩ := rep x
    rw [he]
    exact (hS y hy (fun h => hx ((glueBuilding_mem_punct (mem_glueDom hq') hy).2 h)) hxS).2.trans (add_zero _).symm

end Perturbation

end SFT
