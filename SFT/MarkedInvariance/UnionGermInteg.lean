import SFT.MarkedInvariance.UnionGermLocal
import SFT.MarkedInvariance.UnionGermForms

/-!
# The local integrals at a union

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§9.2 and 9.5.

* `FormReads.cast`: a form of the kind `ϑ ∧ B` in the coordinates, in another expression of its degree.
* **`UnionSheets.exists_localInteg`**: near `x`, over a union `x₁ ⊔ x₂ ⊔ c`, the integral of `∑ c_S ϑ ∧ B_S ∧ A_S`, times the integral of `ϑ`, is the sum of the products of the integrals of `ϑ ∧ B_S` and `ϑ ∧ A_S` near the objects over the two parts, up to a sign.
* `unionListSign_eq`: the sign `unionListSign` is `1` or `-1`, for good ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q}

/-- The sign `unionListSign` is `1` or `-1`, for good ends. -/
theorem unionListSign_eq (hN : H.IsNondegenerate) {par : orbits H → ZMod 2} {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) {a b' b : BClass H} (hb : b.EndsOK par)
    (h1 : b.1.2.2.1 = b'.1.2.2.1 + a.1.2.2.1) (h2 : b.1.2.2.2 = b'.1.2.2.2 + a.1.2.2.2) : unionListSign hN par L a b' b = 1 ∨ unionListSign hN par L a b' b = -1 := by
  have hg : ∀ {s t u : Multiset (OrbitsStar H)}, s = t + u → AllGood s → AllGood t ∧ AllGood u := fun {s t u} e h => ⟨fun o ho => h o (e ▸ Multiset.mem_add.2 (.inl ho)), fun o ho => h o (e ▸ Multiset.mem_add.2 (.inr ho))⟩
  have hl : ∀ {t u : Multiset (OrbitsStar H)}, AllGood t → AllGood u → ((((L t ++ L u).map fun g => some g.1 : List (OrbitsStar H))) : Multiset (OrbitsStar H)) = t + u := fun ht hu => by
    rw [List.map_append, ← Multiset.coe_add, hL _ ht, hL _ hu]
  obtain ⟨g1, g2⟩ := hg h1 hb.1.1
  obtain ⟨g3, g4⟩ := hg h2 hb.2.1
  have s1 := ClassIntegrals.endSign_mul_self (ClassIntegrals.endSign_ne_zero_of_oddOnce hN (par := par) (N := L b.1.2.2.1) (P := L b.1.2.2.2) (by rw [hL _ hb.1.1]; exact hb.1.2) (by rw [hL _ hb.2.1]; exact hb.2.2))
  have s2 := ClassIntegrals.endSign_mul_self (ClassIntegrals.endSign_ne_zero_of_oddOnce hN (par := par) (N := L b'.1.2.2.1 ++ L a.1.2.2.1) (P := L b'.1.2.2.2 ++ L a.1.2.2.2) (by rw [hl g1 g2, ← h1]; exact hb.1.2) (by rw [hl g3 g4, ← h2]; exact hb.2.2))
  have s3 := Weyl.χ_mul_self (((L b'.1.2.2.1).map fun g => par g.1).sum * ((L a.1.2.2.2).map fun g => par g.1).sum)
  refine mul_self_eq_one_iff.1 ?_
  unfold unionListSign
  linear_combination (ClassIntegrals.endSign (vars hN par) (L b.1.2.2.1) (L b.1.2.2.2) * ClassIntegrals.endSign (vars hN par) (L b.1.2.2.1) (L b.1.2.2.2) * (ClassIntegrals.endSign (vars hN par) (L b'.1.2.2.1 ++ L a.1.2.2.1) (L b'.1.2.2.2 ++ L a.1.2.2.2) * ClassIntegrals.endSign (vars hN par) (L b'.1.2.2.1 ++ L a.1.2.2.1) (L b'.1.2.2.2 ++ L a.1.2.2.2))) * s3 +
    (ClassIntegrals.endSign (vars hN par) (L b'.1.2.2.1 ++ L a.1.2.2.1) (L b'.1.2.2.2 ++ L a.1.2.2.2) * ClassIntegrals.endSign (vars hN par) (L b'.1.2.2.1 ++ L a.1.2.2.1) (L b'.1.2.2.2 ++ L a.1.2.2.2)) * s1 + s2

/-- A form of the kind `ϑ ∧ B` in the coordinates, in another expression of its degree. -/
theorem FormReads.cast {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u p : ℕ} (hu : u = p) {V : Set R.S.A.Obj} {F : R.S.A.Obj → Par k × G} {T : R.S.A.X.PObj.TangentSpace → Par k × G} {ζ : R.S.A.baseEP.X.epForms (k + u)} {ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ} {B : G → G [⋀^Fin u]→ₗ[ℝ] ℝ}
    (h : FormReads R 𝒰 Λ V F T ζ (extProd rfl ϑ B)) : FormReads R 𝒰 Λ V F T (castForm (congrArg (k + ·) hu) ζ) (extProd (congrArg (k + ·) hu) ϑ B) := by
  subst hu; exact h

variable {α : Building H 3 (δ.δ 0).δ} {ha : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit ha W₁ W₂} {x : R.S.A.X.PObj.Level 1} {C : UnionCuts R hW x} {K : ∀ b : Fin 3, SphereCoords R 𝒰 Λ e q₁ q₀ (C.F.xb b)}
  {m p p' : ℕ} {S : ClassStructure R 𝒰 Λ α.cls m x} {S₁ : ClassStructure R 𝒰 Λ (Building.part hW.right).cls (k + p') (C.F.xb 1)} {S₀ : ClassStructure R 𝒰 Λ (Building.part hW.left).cls (k + p) (C.F.xb 0)}
  {hd : m + k = k + p' + (k + p)} {U U₁ U₀ : Set R.S.A.Obj} {ε : ℝ} {hε : ε = 1 ∨ ε = -1}

set_option maxHeartbeats 6400000 in
-- the sheets and the forms at three objects
/-- **The local integrals at a union** and at its two parts. -/
theorem UnionSheets.exists_localInteg (N : UnionSheets C K S S₁ S₀ hd U U₁ U₀ hε) : ∃ Z₁ ∈ 𝓝 ((K 1).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 1))), ∃ Z₀ ∈ 𝓝 ((K 0).F (R.S.A.X.PObj.levelVal 1 (C.F.xb 0))),
    ∀ {r : Type} [Fintype r] (u v : r → ℕ) (_ : ∀ T, u T + v T = p' + p) (hS : ∀ T, k + u T + v T = m) (b : r → ℝ) (ϑ : Par k → (Par k) [⋀^Fin k]→ₗ[ℝ] ℝ) (B : ∀ T, (K 1).G → (K 1).G [⋀^Fin (u T)]→ₗ[ℝ] ℝ) (A : ∀ T, (K 0).G → (K 0).G [⋀^Fin (v T)]→ₗ[ℝ] ℝ)
      {ζ : R.S.A.baseEP.X.epForms m} {ζ₁ : ∀ T, R.S.A.baseEP.X.epForms (k + u T)} {ζ₀ : ∀ T, R.S.A.baseEP.X.epForms (k + v T)}, FormReads R 𝒰 Λ N.V (C.F' K) (C.T' K) ζ (fun y => ∑ T, b T • extProd (hS T) (extProd rfl ϑ (B T)) (A T) y) →
      (∀ T, FormReads R 𝒰 Λ N.V₁ (K 1).F (K 1).T (ζ₁ T) (extProd rfl ϑ (B T))) → (∀ T, FormReads R 𝒰 Λ N.V₀ (K 0).F (K 0).T (ζ₀ T) (extProd rfl ϑ (A T))) →
      ∀ {A₁ : Set (Par k × (K 1).G)} {V' : Set (Par k)} {T₀ : Set (K 0).G} {D D₁ D₀ : Set R.S.A.Obj}, A₁ ⊆ Z₁ → V' ×ˢ T₀ ⊆ Z₀ → MeasurableSet[borel _] A₁ → MeasurableSet[borel _] (V' ×ˢ T₀) →
        MeasurableSet[borel R.S.A.Obj] D → MeasurableSet[borel R.S.A.Obj] D₁ → MeasurableSet[borel R.S.A.Obj] D₀ → D ⊆ N.V → D₁ ⊆ N.V₁ → D₀ ⊆ N.V₀ →
        (∀ i, ∀ a ∈ S.M i ∩ N.V, a ∈ D ↔ (K 1).F (C.cut 1 a) ∈ A₁ ∧ ((K 0).F (C.cut 0 a)).2 ∈ T₀) → (∀ i, ∀ a ∈ S₁.M i ∩ N.V₁, a ∈ D₁ ↔ (K 1).F a ∈ A₁) → (∀ i, ∀ a ∈ S₀.M i ∩ N.V₀, a ∈ D₀ ↔ (K 0).F a ∈ V' ×ˢ T₀) →
        IntegrableOn ((Sheet.full k).dens ϑ) ((Sheet.full k).par V') →
        localInteg S ζ D * (Sheet.full k).integ ϑ V' = (-1 : ℝ) ^ (k * p) * ε * ∑ T, if e : v T = p ∧ u T = p' then b T * (localInteg S₁ (castForm (congrArg (k + ·) e.2) (ζ₁ T)) D₁ * localInteg S₀ (castForm (congrArg (k + ·) e.1) (ζ₀ T)) D₀) else 0 := by
  let _ : MeasurableSpace (Par k × (K 1).G) := borel _
  have : BorelSpace (Par k × (K 1).G) := ⟨rfl⟩
  let _ : MeasurableSpace (Par k × (K 0).G) := borel _
  have : BorelSpace (Par k × (K 0).G) := ⟨rfl⟩
  obtain ⟨Z₁, hZ₁, Z₀, hZ₀, main⟩ := Sheet.exists_sum_integ_union hd (fun i => (N.hc i).imageSheet ((S.orient i).restrict N.hV).tangent) (fun i => (S.σ i : ℝ)) (fun i => (N.hc₁ i).imageSheet ((S₁.orient i).restrict N.hV₁).tangent) (fun i => (S₁.σ i : ℝ))
    (fun i => (N.hc₀ i).imageSheet ((S₀.orient i).restrict N.hV₀).tangent) (fun i => (S₀.σ i : ℝ)) N.reg N.reg₁ N.reg₀ (fun i => by exact_mod_cast S₁.σ_pos i) (fun i => by exact_mod_cast S₀.σ_pos i) hε N.swap N.swap₀
  refine ⟨Z₁, hZ₁, Z₀, hZ₀, fun {r} _ u v huv hS b ϑ B A ζ ζ₁ ζ₀ hζ hζ₁ hζ₀ A₁ V' T₀ D D₁ D₀ a1 a0 m1 m0 mD mD₁ mD₀ sD sD₁ sD₀ hD hD₁ hD₀ iV => ?_⟩
  obtain ⟨i2, e2⟩ := N.main ζ _ hζ
  have n1 := fun T (e : u T = p') => N.main₁ _ _ ((hζ₁ T).cast e)
  have n0 := fun T (e : v T = p) => N.main₀ _ _ ((hζ₀ T).cast e)
  have h1 := main (D := {y | y.1 ∈ A₁ ∧ y.2 ∈ T₀}) (V := V') u v huv hS b ϑ B A a1 a0 m1 m0 (fun i y _ t => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩) (fun i => i2 i _) iV (fun T e i => (n1 T e).1 i _) (fun T e i => (n0 T e).1 i _)
  have l1 : localInteg S ζ D = ∑ i, (S.σ i : ℝ) * ((N.hc i).imageSheet ((S.orient i).restrict N.hV).tangent).integ (fun y => ∑ T, b T • extProd (hS T) (extProd rfl ϑ (B T)) (A T) y) {y | y.1 ∈ A₁ ∧ y.2 ∈ T₀} :=
    Finset.sum_congr rfl fun i _ => congrArg _ (e2 i D _ mD sD (hD i) x)
  rw [l1]
  refine h1.trans (congrArg _ (Finset.sum_congr rfl fun T _ => ?_))
  by_cases e : v T = p ∧ u T = p'
  · rw [dif_pos e, dif_pos e]
    refine congrArg (b T * ·) (congrArg₂ (· * ·) ?_ ?_)
    · exact (Finset.sum_congr rfl fun i _ => congrArg _ ((n1 T e.2).2 i D₁ _ mD₁ sD₁ (hD₁ i) _)).symm
    · exact (Finset.sum_congr rfl fun i _ => congrArg _ ((n0 T e.1).2 i D₀ _ mD₀ sD₀ (hD₀ i) _)).symm
  · rw [dif_neg e, dif_neg e]

end SFT
