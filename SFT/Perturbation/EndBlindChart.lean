import SFT.Perturbation.EndBlindClass

/-!
# Trivializations of a representative of the bundle by the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, Definitions 16.3.1, 16.3.3.

* `StrongPolyfoldBundleStructure.Equiv.exists_isLocalIso₂`: equivalent strong polyfold bundle structures are locally isomorphic, compatibly with the maps to the total space.
* `exists_isLocalIso₂_bundleChart`: every representative of the bundle of a strong bundle construction is, near every object, isomorphic to an open part of the bundle of a chart.
* **`ChartTriv.nonempty`**: for `ℰ_J` this gives a `ChartTriv a x` at every object `x`. So the condition "for all trivializations" in `ebClass` is a condition at every object.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff

namespace Polyfold

universe u v

namespace StrongPolyfoldBundleStructure

open SBLocalization EpStrongBundle

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}

/-- **Equivalent structures are locally isomorphic**: near every object `x` of `S` there is a local strong bundle isomorphism `Φ` into the bundle of `S'` with `Γ'([Φ(w)]) = Γ([w])`. -/
theorem Equiv.exists_isLocalIso₂ {S S' : StrongPolyfoldBundleStructure p} (h : Equiv S S') (x : S.A.Obj) :
    ∃ (f : S.A.Obj → S'.A.Obj) (g : S'.A.Obj → S.A.Obj) (Φ : S.A.W → S'.A.W) (Ψ : S'.A.W → S.A.W) (U : Set S.A.Obj) (U' : Set S'.A.Obj), S.A.B.IsLocalIso₂ S'.A.B f g Φ Ψ U U' ∧ x ∈ U ∧
      ∀ w, S.A.P w ∈ U → S'.Γ (S'.A.E.toEpGroupoid.π (Φ w)) = S.Γ (S.A.E.toEpGroupoid.π w) := by
  obtain ⟨_, ⟨D, rfl, hΨ⟩, -, hΓ⟩ := h
  have hΦ := D.hΦ
  obtain ⟨q, hq⟩ := (EpFunctor.IsEquivalence.isHomeomorph_orbitMap hΦ.isEquivalence_base).surjective (S.A.X.π x)
  induction q using Quotient.inductionOn with | h b => ?_
  obtain ⟨m, hm, hm'⟩ := S.A.X.π_eq_π_iff.1 (show S.A.X.π _ = S.A.X.π x from hq)
  obtain ⟨T, -⟩ := EpFunctor.exists_transportChart hΦ.isEquivalence_base.isLocalScDiffeo_obj hm hm'
  obtain ⟨V, hV, hbV, hVW, H, hH⟩ := hΦ.exists_transport T
  obtain ⟨U₁, U₁', hb, hi⟩ := IsStrongBundleEquivalence.isLocalStrongBundleIso_obj hΨ b
  obtain ⟨g₁, Ψ₁, hi⟩ := hi.exists_isLocalIso₂
  have h1 := hH.restrict_image (hV.inter hi.base.isOpen_source) inter_subset_left
  have h2 := (hi.restrict_image (hV.inter hi.base.isOpen_source) inter_subset_right).comp h1.symm
  refine ⟨_, _, _, _, _, _, h2, ⟨b, ⟨hbV, hb⟩, T.Q_self⟩, fun w hw => ?_⟩
  have h3 := h1.right_inv hw
  have h4 := h1.mapsTo_inv hw
  have h5 : S.A.E.toEpGroupoid.π w = S.A.E.toEpGroupoid.π ((SEP.Hom.Φ D.Φ).obj (H w)) := by
    conv_lhs => rw [← h3]
    exact π_lrAct (by rw [hΦ.covers, T.src_ψ _ (hVW h4.1)])
  rw [h5, ← hΓ]
  have h6 := D.orbitMap_orbitMap_Φ (D.B.E.toEpGroupoid.π (H w))
  rw [GroupoidFunctor.orbitMap_π, GroupoidFunctor.orbitMap_π] at h6
  exact congrArg S'.Γ h6.symm

end StrongPolyfoldBundleStructure

end Polyfold

noncomputable section

namespace SFT

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.SBLocalization
open GWMemoir GWMemoir.General

section Family

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1}
  (hB : IsBundleTrans D) (hcov : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))

/-- **Trivializations by the charts of the family**: for every representative of the bundle and every object `x` there are a chart `i` and a local strong bundle isomorphism `Φ` near `x` into `K_i` with `Γ([w]) = [Ψ̄_i(Φ(w))]`. -/
theorem exists_isLocalIso₂_bundleChart {S' : StrongPolyfoldBundleStructure (bundleGCT D hB hcov).proj.orbitMap} (hS : (⟦S'⟧ : StrongPolyfoldBundle _) = bundleClass D hB hcov hZ hE hF) (x : S'.A.Obj) :
    ∃ (i : κ) (f : S'.A.Obj → (Ψ i).1.O) (g : (Ψ i).1.O → S'.A.Obj) (Φ : S'.A.W → (D i).K) (Φ' : (D i).K → S'.A.W) (U : Set S'.A.Obj) (U' : Set (Ψ i).1.O), S'.A.B.IsLocalIso₂ (D i).B f g Φ Φ' U U' ∧ x ∈ U ∧
      ∀ w, S'.A.P w ∈ U → S'.Γ (S'.A.E.toEpGroupoid.π w) = mapE D i (Φ w) := by
  let c := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  obtain ⟨f, g, Φ, Φ', U, U', h, hx, hΓ⟩ := StrongPolyfoldBundleStructure.Equiv.exists_isLocalIso₂ (Quotient.exact hS) x
  obtain ⟨i, q, e⟩ : ∃ (i : c.ι) (q : (c.Ψ i).1.base.O), (⟨i, q⟩ : S.ModelObj ((bundlePre D hB hcov).modelBase c.Ψ)) = f x := ⟨(f x).1, (f x).2, rfl⟩
  obtain ⟨g₁, Φ₁, h1⟩ := (isStrongBundleIsoOn_sigmaMk (fun i => (c.Ψ i).1.B) i q).exists_isLocalIso₂
  have hV := h1.base.isOpen_target.inter h.base.isOpen_target
  have h2 := (h1.symm.restrict_image hV inter_subset_left).comp (h.restrict_target hV inter_subset_right)
  have hk : ∀ w, S'.A.P w ∈ U ∩ f ⁻¹' (range (Sigma.mk i) ∩ U') → S'.Γ (S'.A.E.toEpGroupoid.π w) = μ.groupoid.π ((c.Ψ i).1.obj (Φ₁ (Φ w))) := fun w hw => by
    have h3 : (sigmaBundleProj fun i => (c.Ψ i).1.p) (Φ w) ∈ range (Sigma.mk i) := by
      have := h.covers hw.1
      rw [show (sigmaBundleProj fun i => (c.Ψ i).1.p) (Φ w) = f (S'.A.P w) from this]
      exact hw.2.1
    have h4 : (⟨i, Φ₁ (Φ w)⟩ : Σ i, (c.Ψ i).1.K) = Φ w := h1.right_inv h3
    refine (hΓ w hw.1).symm.trans ?_
    change μ.groupoid.π ((bundlePre D hB hcov).bundleModelObj c.Ψ (Φ w)) = _
    exact congrArg (fun z => μ.groupoid.π ((bundlePre D hB hcov).bundleModelObj c.Ψ z)) h4.symm
  have key : ∀ (u : (bundlePre D hB hcov).Unif) {f : S'.A.Obj → u.1.base.O} {g : u.1.base.O → S'.A.Obj} {Φ : S'.A.W → u.1.K} {Φ' : u.1.K → S'.A.W} {U : Set S'.A.Obj} {U' : Set u.1.base.O},
      S'.A.B.IsLocalIso₂ u.1.B f g Φ Φ' U U' → x ∈ U → (∀ w, S'.A.P w ∈ U → S'.Γ (S'.A.E.toEpGroupoid.π w) = μ.groupoid.π (u.1.obj (Φ w))) →
      ∃ (i : κ) (f : S'.A.Obj → (Ψ i).1.O) (g : (Ψ i).1.O → S'.A.Obj) (Φ : S'.A.W → (D i).K) (Φ' : (D i).K → S'.A.W) (U : Set S'.A.Obj) (U' : Set (Ψ i).1.O), S'.A.B.IsLocalIso₂ (D i).B f g Φ Φ' U U' ∧ x ∈ U ∧
        ∀ w, S'.A.P w ∈ U → S'.Γ (S'.A.E.toEpGroupoid.π w) = mapE D i (Φ w) := by
    rintro ⟨_, α, i, rfl, hi⟩ f g Φ Φ' U U' h1 h2 h3
    exact ⟨i, f, g, Φ, Φ', U, U', h1, h2, h3⟩
  exact key (c.Ψ i) h2 ⟨hx, ⟨q, e⟩, h.base.mapsTo hx⟩ hk

end Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}

/-- **Trivializations exist**: for every representative and every object `x` there is a trivialization of the bundle near `x` by a chart of `ℰ_J`. -/
theorem ChartTriv.nonempty (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)) (x : a.S.A.Obj) : Nonempty (ChartTriv a x) := by
  obtain ⟨i, f, g, Φ, Φ', U, U', h1, h2, h3⟩ := exists_isLocalIso₂_bundleChart _ _ _ _ _ a.hS x
  exact ⟨⟨i, f, g, Φ, Φ', U, U', h1, h2, h3⟩⟩

end SFT
