import SFT.Perturbation.DecompositionFamily
import SFT.Perturbation.EndBlindSame
import SFT.Building.BundleTransitionFibres

/-!
# The transition on the bundle of forms along `FamChange`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, Proposition 3.39; blueprint for the consistent perturbations, D1.7 (κ4).

Let `X`, `X'` be full charts, and `f : X → X'` a transition from the centre of `X` to the centre of `X'` over an isomorphism `Φ₀`, with the isomorphisms `F_x : Ψ(x) → Ψ'(f(x))`.

* `FamChange.exists_germ`: the isomorphisms over `f` are a core-smooth germ of transitions.
* **`FamChange.exists_inverseMaps`**: there are operators `B(y)`, `y ∈ X'` near the centre, sc-smooth in `y` for both filtrations, such that for all `x` near the centre `B(f(x))` represents the isomorphism `F_x⁻¹` on the fibres of the bundles of forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The germ of `FamChange` -/

namespace Perturbation

open ChartData BuildingFamily

variable {X X' : ChartData δ}

namespace FamChange

variable {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)}

/-- **The isomorphisms over `f` are a core-smooth germ of transitions** through a transition `h` with the isomorphism `Φ₀`. -/
theorem exists_germ (C : FamChange X.toFam X' X'.center_mem Φ₀) (hX : X.IsFull) (hX' : X'.IsFull) :
    ∃ (h : (X.uniformizer hX).Trans (X'.uniformizer hX')) (N : Set (X.Sp 0)) (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')), trSrc h = X.centerPt ∧ trTgt h = X'.centerPt ∧ IsOpen N ∧ X.center ∈ N ∧ Φ h.src = h ∧
      (∀ x : X.Space, x.down.1 ∈ N → trSrc (Φ x) = x) ∧ IsSmoothGerm hX hX' Φ {x | x.down.1 ∈ N} ∧
      ∀ x : X.Space, x.down.1 ∈ N → ∃ (hx : x.down.1 ∈ X.toFam.O) (hq : C.f x.down.1 ∈ X'.O) (F : Building.Iso (X.toFam.glued x.down.1 hx) (X'.glued (C.f x.down.1) hq)), C.Over hx hq F ∧
        Φ x = ⟨x, (⟨_, _, F⟩, name x.down.1, name (C.f x.down.1)), (ULift.up ⟨C.f x.down.1, hq⟩ : X'.Space), rfl, rfl⟩ := by
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨N, n1, n2, n3, n4⟩ := C.tr.exists_iso X.hβ C.Θ_emb (mem_glueDom X.center_mem)
  have n5 : ∀ p : ↥(X.O ∩ N), ∃ (hq : C.f p.1 ∈ X'.O) (Ψ : Building.Iso (X.glued p.1 p.2.1) (X'.glued (C.f p.1) hq)), ∀ c y q, Ψ.φ.φ (X.pr p.1 ⟨c, y⟩) = X'.pr (C.f p.1) ⟨C.D.e c, q⟩ ↔
      (C.D.g c).inv (C.D.tau X'.K (p.1, C.M.x p.1) c) (C.M.tgtPr p.1 c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p.1) c) y := fun p =>
    n4 p.1 p.2.2 (r_nonneg p.2.1) (isBuilding p.2.1) (mem_range p.2.1)
  choose hf F hF using n5
  have hNU : N ⊆ C.M.U := n3.trans (C.tr.sub.trans C.T.sub)
  let h : (X.uniformizer hX).Trans (X'.uniformizer hX') := ⟨X.centerPt, (⟨_, _, Φ₀⟩, name X.center, name X'.center), X'.centerPt, rfl, rfl⟩
  have hF0 : ∀ p : ↥(X.O ∩ N), p.1 = X.center → ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar X.center.1), ∀ y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar X'.center.1), Φ₀.φ.φ (X.pr X.center y) = X'.pr X'.center y' → (F p).φ.φ (X.pr p.1 y) = X'.pr (C.f p.1) y' := by
    rintro ⟨p, h1, h2⟩ rfl ⟨c, y⟩ hy ⟨c', y'⟩ hy' h3
    have h4 := (C.start _ _ _ _).1 h3
    obtain rfl : C.D.e c = c' := congrArg Sigma.fst ((C.D.eq c _).symm.trans h4)
    refine (hF ⟨_, h1, h2⟩ c y y').2 ?_
    have h5 := C.M.start_apply (goodAt X.center_mem).param c ((BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom X'.center_mem)) (goodAt X'.center_mem).param).1 hy') h4
    exact (congrArg _ h5).symm.trans ((PtGerm.inv_apply (C.D.g c) (C.M.germ _ (hNU h2) _ (C.M.mem_V _ (hNU h2)) c)).1 _)
  have hiso : ∀ p : ↥(X.O ∩ N), SmoothFamilyAt (fun p : ↥(X.O ∩ N) => C.M.theta p.1) (fun p => p.1) (fun p => C.f p.1) (fun p y y' => (F p).φ.φ (X.pr p.1 y) = X'.pr (C.f p.1) y') p := fun p =>
    smoothFamilyAt_theta C.M (r := fun p : ↥(X.O ∩ N) => p.1) (p' := fun p => C.f p.1) continuous_subtype_val.continuousAt (hNU p.2.2)
      (Eventually.of_forall fun p => C.tr.par_eq p.1 (n3 p.2.2) (r_nonneg p.2.1)) (Eventually.of_forall fun p c y q h1 => (hF p c y q).2 h1)
  obtain ⟨Φ, g1, g3, g4⟩ := exists_smoothGerm_of_family (h := h) (N := N) (f := C.f) (θ := C.M.theta) n1 n2 (C.tr.smooth.of_subset (isScDomain_quad n1) (inter_subset_inter_left _ n3))
    (C.M.isScSmooth_theta.of_subset (isScDomain_quad n1) (inter_subset_left.trans hNU)) C.tr.start (fun p hp => hf ⟨p, hp⟩) F hF0 hiso
  refine ⟨h, N, Φ, rfl, rfl, n1, n2, g1, fun x hx => (g4 x hx).1, g3, fun x hx => ?_⟩
  obtain ⟨hx', -⟩ := mem_toFam x.down.2
  obtain ⟨b1, b2, b3⟩ := g4 x hx
  refine ⟨hx', hf ⟨x.down.1, x.down.2, hx⟩, F ⟨x.down.1, x.down.2, hx⟩, hF ⟨x.down.1, x.down.2, hx⟩, Eq.symm ?_⟩
  refine trans_ext (b' := Φ x) b1.symm (ULift.ext _ _ (Subtype.ext b2.symm)) fun y _ y' h1 => b3 y y' h1

/-! ## 2. The operators over the inverse map -/

variable [CompactSpace Q] {D : X.FormData} {D' : X'.FormData}

/-- **The transition on the bundle of forms, in the direction from `X'` to `X`.** Near the centre of `X'` there are operators `B(y)`, sc-smooth in `y` for both filtrations on `{r ≥ 0}`, such that for `x` near the centre of `X` the operator `B(f(x))` represents the inverse of the isomorphism `F_x : Ψ(x) → Ψ'(f(x))` over `f`:
it maps the fibre over `f(x)` to the fibre over `x`, and carries the forms along `Ψ'(f(x))` to the forms along `Ψ(x)`. -/
theorem exists_inverseMaps (C : FamChange X.toFam X' X'.center_mem Φ₀) (hX : X.IsFull) (hX' : X'.IsFull) (D : X.FormData) (D' : X'.FormData) :
    ∃ (N : Set (X'.Sp 0)) (B : X'.Sp 0 → X'.Fm 0 →L[ℝ] X.Fm 0), IsOpen N ∧ X'.center ∈ N ∧ ScFibMap (E := X'.Sp) (F := X'.Fm) (F' := X.Fm) (N ∩ {y | ∀ m, 0 ≤ y.1.1 m}) B ∧
      ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∃ (hx' : x ∈ X.toFam.O) (hq : C.f x ∈ X'.O) (F : Building.Iso (X.glued x hx) (X'.glued (C.f x) hq)), C.Over hx' hq F ∧ FormData.Represents D' D F.symm (B (C.f x)) := by
  obtain ⟨h, N, Φ, e1, e2, n1, n2, g1, g2, g3, g4⟩ := C.exists_germ hX hX'
  obtain ⟨S, Φ', f', hS, hS0, k1, k2, k3, k4⟩ := exists_smoothGerm_diffeo (h := h) (HasTransitionMap.hasTransition X'.hasTransitionMap (trSrc h).down.2 (trTgt h).down.2 (trIso h)) (HasTransitionMap.hasTransition X.hasTransitionMap (trTgt h).down.2 (trSrc h).down.2 (trIso h).symm)
  have hT : IsOpen {x : X.Space | x.down.1 ∈ N} := n1.preimage X.isInducing_val.continuous
  have hTc : trSrc h ∈ {x : X.Space | x.down.1 ∈ N} := by rw [e1]; exact n2
  have ev := g3.eventually_eq k4 hT hS (fun x hx => g2 x hx) k2 hTc hS0 (g1.trans k1.symm)
  let f : X.Space → X'.Space := fun x => trTgt (Φ' x)
  have c' := k4.inv k2 k3
  have hfc : f (trSrc h) = X'.centerPt := (congrArg TransitionSet.tgt k1).trans e2
  obtain ⟨N', hN', hxN', B, hB, hBR⟩ := (D'.hasFibreMaps D).exists_near (hX := hX') (hX' := hX) c' k3.isOpen_target (fun y hy => k3.right_inv y hy) (mem_image_of_mem f hS0)
  refine ⟨N', B, hN', by rw [hfc] at hxN'; exact hxN', hB, ?_⟩
  have hct : ContinuousAt f (trSrc h) := k4.continuousAt_tgt hS hS0
  have h5 : ∀ᶠ x : X.Space in 𝓝 (trSrc h), (x.down.1 ∈ N ∧ x ∈ S) ∧ (Φ x = Φ' x ∧ (f x).down.1 ∈ N') :=
    (Filter.Eventually.and (show ∀ᶠ x : X.Space in 𝓝 (trSrc h), x.down.1 ∈ N from hT.mem_nhds hTc) (show ∀ᶠ x : X.Space in 𝓝 (trSrc h), x ∈ S from hS.mem_nhds hS0)).and (ev.and (hct.eventually ((hN'.preimage X'.isInducing_val.continuous).mem_nhds hxN')))
  rw [e1, X.isInducing_val.nhds_eq_comap, eventually_comap] at h5
  filter_upwards [h5] with x h5 hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h5 (ULift.up ⟨x, hx⟩) rfl
  obtain ⟨hx', hq, F, hF, a5⟩ := g4 (ULift.up ⟨x, hx⟩) a1
  refine ⟨hx', hq, F, hF, ?_⟩
  have b1 := (hBR (f (ULift.up ⟨x, hx⟩)) a4).2
  have b2 : f' (f (ULift.up ⟨x, hx⟩)) = ULift.up ⟨x, hx⟩ := k3.left_inv _ a2
  have b3 : ∀ z, z = (ULift.up ⟨x, hx⟩ : X.Space) → FormData.Represents D' D (trIso (hX := hX') (hX' := hX) (Φ' z).inv) (B (f (ULift.up ⟨x, hx⟩)).down.1) →
      FormData.Represents D' D (trIso (hX := hX') (hX' := hX) (Φ' (ULift.up ⟨x, hx⟩)).inv) (B (f (ULift.up ⟨x, hx⟩)).down.1) := by rintro _ rfl h; exact h
  have b4 := b3 _ b2 b1
  have b5 : ∀ b : (X.uniformizer hX).Trans (X'.uniformizer hX'), b = Φ' (ULift.up ⟨x, hx⟩) → FormData.Represents D' D (trIso (hX := hX') (hX' := hX) b.inv) (B (trTgt b).down.1) := by rintro _ rfl; exact b4
  have b6 := b5 _ (a5.symm.trans a3)
  rw [trIso_inv] at b6
  exact b6

end FamChange

end Perturbation

end SFT
