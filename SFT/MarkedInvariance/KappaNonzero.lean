import SFT.MarkedInvariance.ConstantSpheres
import SFT.MarkedInvariance.BlockEmpty
import SFT.Marked.PartIntegral

/-!
# The number `κ` is not zero for a suitable form

* **`sphereForm_constSphere`**: on the constant spheres the form `τ = ∑_z ev_z^*η` is `3 ev^*η`. **`ev_sphereBlockForm`**: the same for `τ ∧ Ω_w(b)` and the empty word, on the frames of a family of constant spheres.
* `SpherePerturbation.zeroOnSpheres`: there is no perturbation on the class of the constant spheres.
* **`SpherePerturbation.exists_kappa_ne_zero`**: near every point of `Q` there is a closed form `η` of the degree `dim Q` with `κ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

/-! ## 1. The value of `τ` on the constant spheres -/

section Value

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {P : Set S2} (hP : P.ncard = 3) {m : ℕ}

/-- The three values at the marked points of a constant sphere are equal. -/
theorem sphereValues_constSphere {z : R.S.A.Obj} {q : Q} (hz : R.g z = Building.constClass δ hP q) : sphereValues R z = Multiset.replicate 3 (ULift.up q) := by
  have hs : (constSphere (H := H) q hP (δ.δ 0).δ).HasSphere := hasSphere_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos
  rw [sphereValues_eq hz hs, Building.sphereMultiset]
  refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
  · rw [Multiset.card_map, Multiset.card_map]
    exact (ncard_eq_toFinset_card _ (finite_sphereMark _)).symm.trans (hs.ncard_sphereMark le_rfl (δ.δ 0).pos)
  · rw [Multiset.map_map] at hb
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hb
    rfl

include hP in
/-- **The form `τ = ∑_z ev_z^*η` on the constant spheres** is three times the pulled back form, on the vectors tangent to a family of constant spheres. -/
theorem sphereForm_constSphere {ψ : Q → ℝ} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) {N : Set R.S.A.Obj} (hN : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q)
    {y : R.S.A.X.PObj.Level 1} {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 y) = Building.constClass δ hP q) (v : Fin m → R.S.A.X.PObj.tangentFiber y) (hv : ∀ i, (v i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) :
    sphereForm R (cutForm ψ Φ c) y v = 3 * (ψ q * c fun i => dMark R hΦ (v i).1) := by
  classical
  obtain ⟨T⟩ := isFiniteValued_sphereValues R (R.S.A.X.PObj.levelVal 1 y)
  have hT : ∀ {z : R.S.A.Obj} {q : Q}, z ∈ T.U → R.g z = Building.constClass δ hP q → T.n = 3 ∧ ∀ j, T.e j z = ULift.up q := fun {z q} hz hq => by
    have h1 := (T.values z hz).symm.trans (sphereValues_constSphere hP hq)
    exact ⟨by simpa using congrArg Multiset.card h1, fun j => Multiset.eq_of_mem_replicate (h1 ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))⟩
  have h3 : ∀ {q : Q}, (constSphere (H := H) q hP (δ.δ 0).δ).data.sphereMark.ncard = 3 := fun {q} => (isMarked_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos).marks
  have hmv : ∀ {z : R.S.A.Obj} {q : Q}, R.g z = Building.constClass δ hP q → markVal R Φ z = ULift.up (Φ q) := fun {z q} hz => by
    refine congrArg ULift.up ((congrArg (markMeanC (E := E) Φ) hz).trans ((markMeanC_buildingClass (E := E) Φ _).trans ?_))
    exact Building.HasMarkValue.markMean_eq (fun _ _ => rfl) h3 Φ
  have h1 := sumForm_eq (isFiniteValued_sphereValues R) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) T y T.mem (hT T.mem hq).1
  have h2 : ∀ j, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem v = ψ q * c fun i => dMark R hΦ (v i).1 := fun j => by
    refine (formFamily_cutForm ψ hΦ c _ _).trans ?_
    refine congrArg₂ (fun (a : Q) (b : Fin m → E) => ψ a * c b) (by rw [levelVal_levelMk, (hT T.mem hq).2 j]) (funext fun i => ?_)
    refine (congrArg (imageVec _ _) (tangentMapOnCLM_apply _ _ _ _)).trans ?_
    exact imageVec_tangentMapOn _ (T.smooth j) (isScSmoothMap_lift hΦ) (isScSmoothMap_markVal (R := R) hΦ) (fun z hz => by
      obtain ⟨q', hq'⟩ := hN z hz.1
      rw [Function.comp_apply, (hT hz.2 hq').2 j, hmv hq']) T.mem (hv i)
  refine (congrArg (fun a => a v) h1).trans ?_
  have h5 : ∀ s : Finset (Fin T.n), (∑ j ∈ s, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem) v = ∑ j ∈ s, pullOn (T.smooth j) (formFamily Homeomorph.ulift.{1} (cutForm ψ Φ c)) y T.mem v := fun s => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  refine (h5 _).trans ?_
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, (hT T.mem hq).1, nsmul_eq_mul]
  push_cast; ring

/-- For the empty word the form `Ω_w(b)` is `1` at the buildings without marked points off the sphere. -/
theorem heightWordForm_nil {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    {y : R.S.A.X.PObj.Level 1} (h0 : blockValues ρ R (R.S.A.X.PObj.levelVal 1 y) = 0) : heightWordForm R hρ Θ β [] y = altOne := by
  obtain ⟨T⟩ := isFiniteValued_blockValues R hρ (R.S.A.X.PObj.levelVal 1 y)
  have h1 := congrArg Multiset.card (T.values _ T.mem)
  rw [h0, Multiset.card_zero, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (Finset.univ : Finset (Fin T.n)) = ∅ := Finset.univ_eq_empty_iff.2 (h1 ▸ Fin.isEmpty)
  rw [heightWordForm, wordForm_eq _ _ _ T y T.mem, Numbering.form, h2]
  exact if_pos rfl

theorem blockValues_constSphere (ρ : ℝ → ℝ) {z : R.S.A.Obj} {q : Q} (hz : R.g z = Building.constClass δ hP q) : blockValues ρ R z = 0 := by
  have hs : (constSphere (H := H) q hP (δ.δ 0).δ).HasSphere := hasSphere_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos
  have h3 : (constSphere (H := H) q hP (δ.δ 0).δ).data.mark.ncard = 3 := (ncard_image_of_injective _ fun a b h => (sp_inj.1 h).2).trans hP
  have h4 := (ncard_sdiff_add_ncard_of_subset (constSphere (H := H) q hP (δ.δ 0).δ).sphereMark_subset (constSphere (H := H) q hP (δ.δ 0).δ).isBuilding.finite_mark).trans h3
  rw [hs.ncard_sphereMark le_rfl (δ.δ 0).pos] at h4
  have h5 : (constSphere (H := H) q hP (δ.δ 0).δ).restMark.ncard = 0 := Nat.add_right_cancel (h4.trans (zero_add 3).symm)
  rw [blockValues_eq ρ hz hs, ← Multiset.card_eq_zero, Multiset.card_map, Building.blockMultiset, Multiset.card_map, Finset.card_val, ← ncard_eq_toFinset_card _ (finite_restMark _)]
  exact h5

include hP in
/-- **The form `τ ∧ Ω_w(b)` for the empty word on the constant spheres.** -/
theorem sphereBlockForm_constSphere {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    {ψ : Q → ℝ} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) {N : Set R.S.A.Obj} (hN : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q)
    {y : R.S.A.X.PObj.Level 1} {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 y) = Building.constClass δ hP q) (v : Fin m → R.S.A.X.PObj.tangentFiber y) (hv : ∀ i, (v i).1 ∈ R.S.A.X.PObj.submanifoldTangent N (R.S.A.X.PObj.levelVal 1 y)) :
    (sphereBlockForm R hρ Θ β (cutForm ψ Φ c) [] y : R.S.A.X.PObj.tangentFiber y [⋀^Fin m]→ₗ[ℝ] ℝ) v = 3 * (ψ q * c fun i => dMark R hΦ (v i).1) := by
  refine Eq.trans ?_ (sphereForm_constSphere hP hΦ c hN hq v hv)
  have h1 : sphereBlockForm R hρ Θ β (cutForm ψ Φ c) [] y = altWedge (sphereForm R (cutForm ψ Φ c) y) altOne := congrArg (altWedge (sphereForm R (cutForm ψ Φ c) y)) (heightWordForm_nil hρ Θ β (blockValues_constSphere hP ρ hq))
  exact congrArg (fun a : R.S.A.X.PObj.tangentFiber y [⋀^Fin m]→ₗ[ℝ] ℝ => a v) (h1.trans (altWedge_altOne _))

/-- From the value of a form on the tangent spaces at the levels to the value on frames of a submanifold. -/
theorem ev_of_value {A : EP.{1}} (hm : 0 < m) {G : A.X.epForms m} {N : Set A.Obj} (hNs : A.X.PObj.IsSmoothSubmanifold N) {f : A.Obj → (Fin m → A.X.PObj.TangentSpace) → ℝ}
    (hG : ∀ (y : A.X.PObj.Level 1) (w : Fin m → A.X.PObj.tangentFiber y), A.X.PObj.levelVal 1 y ∈ N → (∀ i, (w i).1 ∈ A.X.PObj.submanifoldTangent N (A.X.PObj.levelVal 1 y)) → G.1 y w = f (A.X.PObj.levelVal 1 y) fun i => (w i).1)
    {y : A.Obj} (hy : y ∈ N) {v : Fin m → A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ A.X.PObj.submanifoldTangent N y) :
    (A.epFormsInftyEval m).ev (A.epFormsInftyOf m 0 G) v = f y v := by
  have e : A.X.PObj.levelVal 1 (A.X.PObj.levelMk 1 y (A.X.PObj.smoothSet_subset_levelSet 1 (hNs.subset_smoothSet hy))) = y := A.X.PObj.levelVal_levelMk 1 _ _
  generalize A.X.PObj.levelMk 1 y _ = y' at e
  subst e
  let w : Fin m → A.X.PObj.tangentFiber y' := fun i => ⟨v i, A.X.PObj.levelVal_injective 1 (hv i).1⟩
  exact (ev_epFormsInftyOf hm G hNs y' hy w hv).trans (hG y' w hy hv)

include hP in
/-- **The value of `τ ∧ Ω_w(b)`, for the empty word, on the vectors tangent to a family of constant spheres.** -/
theorem ev_sphereBlockForm (hm : 0 < m) {ρ : ℝ → ℝ} (hρ : IsRise ρ) {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
    {ψ : Q → ℝ} {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ) {G : EpForm R m} (hG : ∀ y, G.1 y = sphereBlockForm R hρ Θ β (cutForm ψ Φ c) [] y)
    {N : Set R.S.A.Obj} (hNs : R.S.A.X.PObj.IsSmoothSubmanifold N) (hN : ∀ z ∈ N, ∃ q, R.g z = Building.constClass δ hP q)
    {y : R.S.A.Obj} (hy : y ∈ N) {q : Q} (hq : R.g y = Building.constClass δ hP q) {v : Fin m → R.S.A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ R.S.A.X.PObj.submanifoldTangent N y) :
    (R.S.A.baseEP.epFormsInftyEval m).ev (R.S.A.baseEP.epFormsInftyOf m 0 G) v = 3 * (ψ q * c fun i => dMark R hΦ (v i)) := by
  classical
  have h1 := ev_of_value (A := R.S.A.baseEP) hm (G := G) hNs (f := fun y v => if h : ∃ q, R.g y = Building.constClass δ hP q then 3 * (ψ h.choose * c fun i => dMark R hΦ (v i)) else 0) (fun y w hy hv => by
    have h := hN _ hy
    refine Eq.trans ?_ (dif_pos h).symm
    exact (congrArg (fun a : R.S.A.X.PObj.tangentFiber y [⋀^Fin m]→ₗ[ℝ] ℝ => a w) (hG y)).trans (sphereBlockForm_constSphere hP hρ Θ β hΦ c hN h.choose_spec w hv)) hy hv
  have h : ∃ q, R.g y = Building.constClass δ hP q := ⟨q, hq⟩
  refine h1.trans ((dif_pos h).trans ?_)
  rw [injective_constClass hP (h.choose_spec.symm.trans hq)]

end Value

/-! ## 2. A form with `κ ≠ 0` -/

section Kappa

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h in
/-- **On the class of the constant spheres the perturbation is zero.** -/
theorem eq_zeroForms (α : Building H 3 (δ.δ 0).δ) (e : α.Forms) (hα : α.inv = sphereInv) (hU : buildingClass δ α ∈ 𝒰) : Λ (formClass α e) = zeroForms δ (formClass α e) := by
  rw [zeroForms_formClass]
  split_ifs with h0
  · rw [h0]; exact h.start α hα hU
  · by_contra h1
    obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv hα le_rfl (δ.δ 0).pos
    refine h0 (Building.Forms.ext_eval fun y v => ?_)
    exact h.vanish _ hU _ (pos_iff_ne_zero.2 h1) x ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) hα⟩ y (hu ▸ mem_univ y) v

include h in
/-- The constant spheres lie in the domain of the perturbation. -/
theorem constClass_mem {P : Set S2} (hP : P.ncard = 3) (q : Q) : Building.constClass δ hP q ∈ 𝒰 :=
  h.hol _ (isHolomorphic_constSphere q hP δ) (isMarked_of_inv (inv_constSphere q hP) le_rfl (δ.δ 0).pos)

variable (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

include h in
/-- The perturbation is zero on the class of the constant spheres. -/
theorem zeroOnSpheres : ZeroOnSpheres (H := H) 𝒰 Λ where
  mem := fun α hα hc => h.hol α hα (isMarked_of_inv (inv_of_cls hc) le_rfl (δ.δ 0).pos)
  zero := fun α e hc hU => h.eq_zeroForms α e (inv_of_cls hc) hU

/-- **There is a form `η` with `κ ≠ 0`**, of the degree `dim Q`, with support near a given point `q₀`. It is closed since its degree is the dimension of `Q`, and the set where it is not `0` is connected. -/
theorem exists_kappa_ne_zero {k : ℕ} (hk : k = finrank ℝ E) {q₀ : Q} {O : Set Q} (hO : O ∈ 𝓝 q₀) :
    ∃ (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η), ManifoldForm.extDeriv η = 0 ∧ (∀ q ∉ O, η q = 0) ∧ IsPreconnected {q | η q ≠ 0} ∧ h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0 := by
  have hS : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa using congrArg zetaS h
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_subset_card_eq S2 3
  have hP : (P₀ : Set S2).ncard = 3 := by rw [ncard_coe_finset, hP₀]
  have hdim : (k : ℤ) + 1 = 2 * n := by have := H.dim; omega
  have hk0 : 0 < k := by omega
  have hends : (blockSphereCls : BClass H).HasGoodEnds 𝔉.orbPar [] [] := ⟨⟨fun o ho => absurd ho (Multiset.notMem_zero o), fun P _ => by simp [blockSphereCls]⟩, ⟨fun o ho => absurd ho (Multiset.notMem_zero o), fun P _ => by simp [blockSphereCls]⟩, rfl, rfl⟩
  obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 blockSphereCls ((k + wordDeg d [] : ℕ) : ℤ) hends.goodN hends.goodP [] []
  obtain ⟨ψ, hψ, Φ, hΦ, c, -, hs, hcon, h3⟩ := exists_partValue_ne_zero hP h.zeroOnSpheres h.over (m := k) hk0 hk hdim h1 hO
  refine ⟨cutForm ψ Φ c, contMDiffForm_cutForm hψ hΦ c, extDeriv_top hk _, fun q hq => ?_, hcon, ?_⟩
  · have h4 : ψ q = 0 := by by_contra h5; exact hq (hs (subset_tsupport ψ h5))
    change ψ q • _ = _
    rw [h4, zero_smul]
  · have h4 := h.over.blockIntegral_eq hn hR 𝔉 hρ Θ β hΘ hβ (cutForm ψ Φ c) (contMDiffForm_cutForm hψ hΦ c) hends [] h1 h2
    refine fun h5 => h3 _ 3 (by norm_num) (fun N hN hNq y hy q hq v hv => ?_) (h4.symm.trans h5)
    exact ev_sphereBlockForm hP hk0 hρ Θ β hΦ c (fun _ => rfl) hN hNq hy hq hv

end SpherePerturbation

end Kappa

end SFT
