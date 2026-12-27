import SFT.Invariance.BoundaryDegree
import SFT.Invariance.MorphismValue
import SFT.Lift.SignedBoundary

/-!
# The sum over the boundary points with a marked sphere is zero

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18; HWZ, *Polyfold and Fredholm Theory*, 9.5 and Theorem 15.4.1.

Let `Λ` be a perturbation for the buildings with a marked sphere, `q₀` a regular value of the marked sphere, and `o` an orientation of `∂̄_J̃` over the part of index `2 n` of a class. The solutions there form a compact oriented weighted branched space of dimension `2 n = dim Q + 1`. The boundary points over `q₀` are the solutions with `ind D = 2 n + 1` and two floors.

* `valueSign hΦ o L`: the sign of an operator `L` at such a point. It compares the orientation of the boundary of `ker L`, given by `o(L)` with the outward vector first, with `ℝᵐ`, `m = dim Q`, by means of the derivative of `Φ(value)`. Here `Φ : Q → ℝᵐ` is a smooth map which near `q₀` is the chart followed by a linear isomorphism; this isomorphism is the orientation of `T_{q₀}Q`;
* **`MarkedPerturbation.finite_and_sum_faces`**: for each class these points are finitely many, and their sum with the weights and the signs is zero;
* **`isBlockSumZero_of_orientations`**: the condition `IsBlockSumZero` for signs given by orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building ChartData
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} {m : ℕ}

/-! ## 1. The sign -/

theorem bdDeg_congr {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {T T' : P.TangentSpace → EuclideanSpace ℝ (Fin m)} {g : OrTangent P} (h : EqOn T T' g.carrier) : bdDeg T g = bdDeg T' g := by
  classical
  unfold bdDeg
  refine if_congr (exists_congr fun L => exists_congr fun O => and_congr_right fun hO => exists_congr fun v => and_congr_right fun hv => ?_) rfl rfl
  have h1 : ∀ k, T (v k) = T' (v k) := by
    obtain ⟨_ | d, L', O'⟩ := g
    · rw [show P.boundaryOp ⟨0, L', O'⟩ = ⟨0, P.boundaryCarrier L', ∅⟩ from rfl, OrTangent.mk.injEq] at hO
      obtain ⟨rfl, -, h2⟩ := hO
      exact fun k => k.elim0
    · obtain ⟨rfl, h2⟩ := (OrTangent.mk.injEq _ _ _ _ _ _).mp hO
      rw [← eq_of_heq h2.2] at hv
      exact fun k => h (hv.1 k).1
  simp only [h1]

/-- **The sign of an operator at a boundary point over `q₀`**: the boundary orientation of `(ker L, o(L))` is compared with `ℝᵐ` by the derivative of `Φ(value of the marked sphere)`. -/
def valueSign {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (hF : R.S.A.B.IsScFredholmSection R.F) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (o : Orx R.F hF (R.S.A.X.PObj.levelVal 1 x) hys) (L : Op R x) : ℚ :=
  bdDeg (dMark R hΦ) (linOr hF hys o L)

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-! ## 2. Compactness -/

section Compact

variable {a : BClass H}

include h hR in
/-- `|V ∩ supp Θ|` is compact for the part `V` over a class. -/
theorem isCompact_support : IsCompact (R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  rw [← R.S.γ.isCompact_image]
  convert h.compact a using 1
  have key : ∀ (x : R.S.A.Obj) (α : Building H 3 (δ.δ 0).δ), buildingClass δ α = R.g x → (0 < modelTheta R Λ x ↔ 0 < Λ (formClass α α.cr)) := fun x α hα => by
    have h1 := exists_form_iff hR Λ hα 1
    simp only [one_smul] at h1
    have h2 : R.S.A.P (R.F x) = x := R.hF.1.1 x
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · obtain ⟨e, h4, h5⟩ := h1.1 ⟨⟨R.F x, h2⟩, by exact_mod_cast h3, rfl⟩
      rw [h5]; exact h4
    · obtain ⟨e, h4, h5⟩ := h1.2 ⟨α.cr, h3, rfl⟩
      change (0 : ℚ) < pullΛ R Λ (R.F x)
      rw [h5]; exact_mod_cast h4
  ext z
  constructor
  · rintro ⟨_, ⟨x, ⟨⟨hx1, α, hα, hx2⟩, hx3⟩, rfl⟩, rfl⟩
    have h1 : buildingClass δ α.1 = R.g x := (buildingClass_eq_iff (α' := α.1) α.2).2 ⟨Building.Iso.refl _⟩ |>.trans hα
    exact ⟨α.1, h1, hx2, h1 ▸ hx1, (key x α.1 h1).1 hx3⟩
  · rintro ⟨α, rfl, hα, h1, h2⟩
    obtain ⟨w, hw⟩ := R.S.γ.surjective (buildingClass δ α)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    exact ⟨_, ⟨x, ⟨⟨by change R.g x ∈ 𝒰; rw [show R.g x = _ from hw]; exact h1, by rw [show R.g x = _ from hw]; exact ⟨(α, none), rfl, hα⟩⟩, (key x α hw.symm).2 h2⟩, rfl⟩, hw⟩

include h in
theorem isOpen_classPart : IsOpen (classPart R 𝒰 a) := R.isOpen_over (h.isOpen.inter (isClopen_classSet a).2)

include h hR in
/-- The same for the part of index `i` of the class. -/
theorem isCompact_support_index (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (i : ℤ) : IsCompact (R.S.A.X.π '' (indexClassPart R 𝒰 a i ∩ EpGroupoid.supp (modelTheta R Λ))) := by
  have hc : IsOpen (classPart R 𝒰 a \ indexClassPart R 𝒰 a i) := by
    rw [indexClassPart, sdiff_self_inter]
    exact h.isOpen_classPart.sdiff (isClopen_indexPart (admitsBumpFunctions_rep R) hft i).1
  have h1 : R.S.A.X.π '' (indexClassPart R 𝒰 a i ∩ EpGroupoid.supp (modelTheta R Λ)) = R.S.A.X.π '' (classPart R 𝒰 a ∩ EpGroupoid.supp (modelTheta R Λ)) \ R.S.A.X.π '' (classPart R 𝒰 a \ indexClassPart R 𝒰 a i) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      refine ⟨⟨x, ⟨indexClassPart_subset i hx, h2⟩, rfl⟩, ?_⟩
      rintro ⟨y, hy, h3⟩
      exact hy.2 ((isSaturated_indexClassPart hF i).subset ⟨x, hx, h3.symm⟩)
    · rintro ⟨⟨x, ⟨hx, h2⟩, rfl⟩, h3⟩
      exact ⟨x, ⟨by_contra fun h4 => h3 ⟨x, ⟨hx, h4⟩, rfl⟩, h2⟩, rfl⟩
  rw [h1]
  exact (h.isCompact_support hR).diff (R.S.A.X.proposition_7_1_8 _ hc)

end Compact

/-! ## 3. The operators at a boundary point -/

section Point

variable {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))

include h in
/-- The value of `markVal` at an object over a solution, for maps to any vector space. -/
theorem markVal_down {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Ψ : Q → V) {γ : Building H 3 (δ.δ 0).δ} (hγ : IsSolutionFor 𝒰 Λ γ) {q : Q} (hq : γ.HasMarkValue q) {y : R.S.A.Obj} (hy : R.g y = buildingClass δ γ) : (markVal R Ψ y).down = Ψ q := by
  change markMeanC Ψ (R.g y) = _
  rw [hy, markMeanC_buildingClass]
  exact hq.markMean_eq (h.isMarked hγ).marks Ψ

include h hn hR hΦq in
/-- **The operators at a boundary point over a regular value**: the branch has `d = 1`, its tangent space is `ker L`, and the derivative of `Φ(value)` is injective on the tangent space of the boundary. -/
theorem operator_at_face {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hreg : IsRegularValue R 𝒰 Λ q₀) {β : Building H 3 (δ.δ 0).δ} (hβ : IsBlockFace R 𝒰 Λ q₀ β) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β)
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (o : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) {L : Op R x} (hL : L ∈ branchOps R Λ x) {χ : Q → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ fun q => (χ q, Φ q)) :
    R.S.A.X.PObj.HasReducedCodim (R.S.A.X.PObj.levelVal 1 x) 1 (linOr hF.2 hys o L) ∧ (linOr hF.2 hys o L).carrier = kerCarrier L ∧ (∀ α ∈ kerCarrier L, (dMark R hχ α).2 = dMark R hΦ α) ∧ InjOn (dMark R hΦ) (R.S.A.X.PObj.boundaryCarrier (kerCarrier L)) := by
  have hsec := hasScPlusSectionsThrough_rep R
  obtain ⟨K, hKU, hKd⟩ := h.exists_sheets hn hR (k := 2 * n) hβ.1 (by push_cast; exact hβ.2.1) hx
  obtain ⟨j, hj, hjL⟩ := exists_sheet_of_mem_support hF K K.mem_U hys hL
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hys hL
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hβ.1.2
  obtain ⟨h1, h2⟩ := h.generalPos _ (hx ▸ hβ.1.1) hpos
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  have h3 := h2 L hL
  have hsurj : Surjective L := by
    obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 x)
    exact fun w => let ⟨b, hb⟩ := h3 c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩
  have hchain : ∀ α ∈ kerCarrier L, (dMark R hχ α).2 = dMark R hΦ α := fun α hα =>
    (h.dMark_eq_of_eventually_comp hR K hKU hj hx hβ.1 hβ.2.2.2 hF hχ hΦ (g := Prod.snd) (g' := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))) hasFDerivAt_snd (Eventually.of_forall fun _ => rfl) (hjL ▸ hα)).symm
  refine ⟨(hasReducedCodim_linOr_iff (isTame_rep R) hF.2 hys _ hS hLS h3 1).2 ((degIndex_eq_top hx).trans hβ.2.2.1), linOr_carrier hF.2 hys o hS hLS hsurj, hchain, ?_⟩
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun q => ℓ.symm (Φ q) := ℓ.symm.contDiff.contMDiff.comp hΦ
  have hsub : R.S.A.X.PObj.boundaryCarrier (kerCarrier L) ⊆ R.S.A.X.PObj.submanifoldTangent (K.M j) (R.S.A.X.PObj.levelVal 1 x) := fun α hα => hjL ▸ hα.1
  have h4 := h.injOn_of_valueInjOn hR K hKU hj hx hβ.1 hβ.2.2.2 hF hΨ (mem_chart_source E q₀) (hΦq.mono fun q hq => by rw [hq, ℓ.symm_apply_apply]) hsub (h.face_all hF hreg hβ hx hL)
  intro α hα α' hα' he
  refine h4 hα hα' ?_
  rw [h.dMark_eq_of_eventually_comp hR K hKU hj hx hβ.1 hβ.2.2.2 hF hΦ hΨ (ℓ.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E).hasFDerivAt (Eventually.of_forall fun _ => rfl) (hsub hα), h.dMark_eq_of_eventually_comp hR K hKU hj hx hβ.1 hβ.2.2.2 hF hΦ hΨ (ℓ.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E).hasFDerivAt (Eventually.of_forall fun _ => rfl) (hsub hα'), he]

end Point

/-! ## 4. The sum over the boundary points of a class -/

variable (R 𝒰 Λ q₀) in
/-- **The boundary points over `q₀` in the class `a`.** -/
def _root_.SFT.faceClasses (a : BClass H) : Set (Cl H 3 (δ.δ 0).δ) := {z | z.out.cls = a ∧ IsBlockFace R 𝒰 Λ q₀ z.out}

section Sum

variable {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))

include hΦ hΦq in
/-- A cut-off function `χ` and a radius `r` such that `χ ≤ 1/4` or `χ ≥ 3/4` where `Φ` is near `Φ(q₀)`, and `q₀` is the only point with `Φ = Φ(q₀)` and `χ ≥ 3/4`. -/
theorem exists_cutOff_value : ∃ χ : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ χ q₀ = 1 ∧ (∀ q, Φ q = Φ q₀ → 3 / 4 ≤ χ q → q = q₀) ∧ ∃ r > 0, ∀ q, Φ q ∈ Metric.closedBall (Φ q₀) r → χ q ≤ 1 / 4 ∨ 3 / 4 ≤ χ q := by
  obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hΦq.and (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q₀))
  have hinj : ∀ q ∈ O, Φ q = Φ q₀ → q = q₀ := fun q hq he => by
    rw [(hO q hq).1, (hO q₀ hqO).1] at he
    exact (extChartAt 𝓘(ℝ, E) q₀).injOn (hO q hq).2 (hO q₀ hqO).2 (ℓ.injective he)
  obtain ⟨χ, hχ0, -, hχ1, hχ⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hOo.isClosed_compl (isClosed_singleton (x := q₀)) (disjoint_singleton_right.2 fun h1 => h1 hqO)
  have hOχ : ∀ q, 0 < χ q → q ∈ O := fun q hq => by
    by_contra h1
    exact hq.ne' ((hχ1 q).1 h1)
  refine ⟨χ, hχ0, (hχ q₀).1 rfl, fun q h1 h2 => hinj q (hOχ q (by linarith)) h1, ?_⟩
  have hc : IsCompact (χ ⁻¹' Icc (1 / 4) (3 / 4)) := (isClosed_Icc.preimage hχ0.continuous).isCompact
  obtain ⟨r, hr, h1⟩ := hc.exists_forall_le' (f := fun q => dist (Φ q) (Φ q₀)) (hΦ.continuous.dist continuous_const).continuousOn (a := 0) fun q hq => by
    refine dist_pos.2 fun he => ?_
    have h2 := hinj q (hOχ q (by linarith [hq.1])) he
    have h3 : χ q = 1 := h2 ▸ (hχ q₀).1 rfl
    linarith [hq.2]
  refine ⟨r / 2, by positivity, fun q hq => ?_⟩
  by_contra h2
  push Not at h2
  have h3 := h1 q ⟨h2.1.le, h2.2.le⟩
  have h4 : dist (Φ q) (Φ q₀) ≤ r / 2 := hq
  linarith

set_option maxHeartbeats 1600000 in
include h hn hR hΦq in
/-- **The boundary points over a regular value `q₀` in a class are finitely many, and their signed sum is zero.** The sum runs over the isomorphism classes of the solutions in the class `a` with `ind D = 2 n + 1`, two floors and the value `q₀` of the marked sphere. The term of `[α]` is `1/#Aut α` times the sum over the operators `L` of the linearization at an object over `α`, with their weights and the signs `valueSign`. -/
theorem finite_and_sum_faces (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {a : BClass H} (ho : IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a (2 * n)) o) :
    (faceClasses R 𝒰 Λ q₀ a).Finite ∧ ∀ X : faceClasses R 𝒰 Λ q₀ a → R.S.A.X.PObj.Level 1, (∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) → ∀ hys : ∀ z, R.S.A.X.PObj.levelVal 1 (X z) ∈ R.S.A.X.PObj.smoothSet,
      ∑ᶠ z, wt z.1.out * branchSum R Λ (valueSign hΦ hF.2 (hys z) (o _ (hys z))) = 0 := by
  classical
  have hm : m + 1 = 2 * n := by
    have h1 := ℓ.toLinearEquiv.finrank_eq
    rw [H.dim, finrank_euclideanSpace_fin] at h1
    omega
  have hm' : ((m + 1 : ℕ) : ℤ) = 2 * n := by rw [hm]; push_cast; rfl
  set V := indexClassPart R 𝒰 a (2 * n) with hV
  have hV𝒰 : ∀ {x}, x ∈ V → R.g x ∈ 𝒰 := fun hx => hx.1.1
  have hsm : ∀ x ∈ V, 0 < pullΛ R Λ (R.F x) → ∃ (γ : Building H 3 (δ.δ 0).δ) (q : Q), R.g x = buildingClass δ γ ∧ IsSolutionFor 𝒰 Λ γ ∧ γ.HasMarkValue q ∧ x ∈ R.S.A.X.PObj.smoothSet ∧ HasInd R γ (2 * n + 1) ∧ γ.cls = a := fun x hx h0 => by
    obtain ⟨γ, q, h1, h2, h3⟩ := h.exists_solution_value hR hF (hV𝒰 hx) h0
    have h4 := h.mem_smoothSet hR hF h2 h1
    refine ⟨γ, q, h1, h2, h3, h4, ⟨x, h1, ?_⟩, ?_⟩
    · rw [add_sub_cancel_right]
      exact isIndexAt_of_mem_indexPart hx.2 h4
    · have h5 := hx.1.2
      rw [h1] at h5
      exact mem_classSet_iff.1 h5
  have hO : R.S.A.X.TameOrientedOver (m + 1) V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o) :=
    theorem_15_4_1_over ho isWFunctor_pullΛ (fun x hx => (scPlusGermClass R.S.A).hasRepNear (h.multi.2 _ (hV𝒰 hx))) (fun x hx h0 => h.generalPos x (hV𝒰 hx) h0) fun x hx h0 => by
      obtain ⟨-, -, -, -, -, h4, -, -⟩ := hsm x hx h0
      rw [hm']
      exact isIndexAt_of_mem_indexPart hx.2 h4
  have hc := h.isCompact_support_index hR hF hft (a := a) (2 * n)
  have k1 := hO.isBranched hc
  have k2 := hO.isCompactBranched hc
  have k3 := hO.isOrientation
  have k4 := hO.exists_represents
  obtain ⟨χ, hχ, hχ1, hχq, r, hr, hχr⟩ := exists_cutOff_value hΦ hΦq
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ fun q => (χ q, Φ q) := hχ.prodMk_space hΦ
  have hsupp : ∀ {x}, x ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)) ↔ x ∈ V ∧ 0 < pullΛ R Λ (R.F x) := fun {x} => by
    rw [supp_indicator]
    exact and_congr_right fun _ => (show (0 : ℚ) < (pullΛ R Λ (R.F x) : ℚ) ↔ _ by exact_mod_cast Iff.rfl)
  set Θ := V.indicator (modelTheta R Λ) with hΘ
  set T := extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o) with hT
  have hTy : ∀ {x}, x ∈ V → 0 < pullΛ R Λ (R.F x) → T x = canonicalOrientation (pullΛ R Λ) hF.2 hsec o x := fun {x} h1 h2 => indicator_of_mem (s := V ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨h1, by change (0 : ℚ) < (pullΛ R Λ (R.F x) : ℚ); exact_mod_cast h2⟩ _
  -- the boundary points over `q₀`
  have hface : ∀ y ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta Θ), (markVal R (fun q => (χ q, Φ q)) y).down.2 = Φ q₀ → 3 / 4 ≤ (markVal R (fun q => (χ q, Φ q)) y).down.1 → ∃ β : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ β ∧ IsBlockFace R 𝒰 Λ q₀ β ∧ β.cls = a ∧ y ∈ V ∧ 0 < pullΛ R Λ (R.F y) ∧ y ∈ R.S.A.X.PObj.smoothSet := fun y hy h2 h3 => by
    obtain ⟨hyb, hyΘ⟩ := supp_boundaryTheta_subset _ hy
    obtain ⟨hyV, hy0⟩ := hsupp.1 hyΘ
    obtain ⟨γ, q, h4, h5, h6, h7, h8, h9⟩ := hsm y hyV hy0
    rw [h.markVal_down _ h5 h6 h4] at h2 h3
    obtain rfl := hχq q h2 h3
    have h10 := h.top_le_one hn hR h₀ h₁ hq h5 h8 h6
    have h11 : 1 ≤ γ.data.top := by rw [← degIndex_eq_top h4]; exact hyb
    exact ⟨γ, h4, ⟨h5, h8, le_antisymm h10 h11, h6⟩, h9, hyV, hy0, h7⟩
  have hops : ∀ (x : R.S.A.X.PObj.Level 1) (β : Building H 3 (δ.δ 0).δ) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β) (hβ : IsBlockFace R 𝒰 Λ q₀ β) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet),
      (∀ g ∈ (T (R.S.A.X.PObj.levelVal 1 x)).support, R.S.A.X.PObj.HasReducedCodim (R.S.A.X.PObj.levelVal 1 x) 1 g ∧ InjOn (sndVec (A := R.S.A.baseEP) (isScSmoothMap_markVal (R := R) hψ)) (R.S.A.X.PObj.boundaryCarrier g.carrier)) ∧
        (T (R.S.A.X.PObj.levelVal 1 x)).sum (fun g q => q * bdDeg (sndVec (A := R.S.A.baseEP) (isScSmoothMap_markVal (R := R) hψ)) g) = branchSum R Λ (valueSign hΦ hF.2 hys (o _ hys)) := fun x β hx hβ hxV h0 hys => by
    obtain ⟨K, -, -⟩ := h.exists_sheets hn hR (k := 2 * n) hβ.1 (by push_cast; exact hβ.2.1) hx
    rw [hTy hxV h0]
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨L, hL, rfl⟩ := exists_linOr_of_mem_support hF hsec o K K.mem_U hys hg
      obtain ⟨a1, a2, a3, a4⟩ := h.operator_at_face hn hR hΦ hΦq (hF := hF) hreg hβ hx hys (o _ hys) hL hψ
      refine ⟨a1, ?_⟩
      rw [a2]
      intro α hα α' hα' he
      refine a4 hα hα' ?_
      rw [← a3 α hα.1, ← a3 α' hα'.1]
      exact he
    · rw [canonicalOrientation_sum_eq hF hsec o K K.mem_U hys]
      refine Finset.sum_congr rfl fun L hL => congrArg _ ?_
      obtain ⟨a1, a2, a3, a4⟩ := h.operator_at_face hn hR hΦ hΦq (hF := hF) hreg hβ hx hys (o _ hys) hL hψ
      exact bdDeg_congr fun α hα => a3 α (a2 ▸ hα)
  obtain ⟨hfin, hsum⟩ := finite_and_sum_boundaryDegree (A := R.S.A.baseEP) (Θ := Θ) (T := T) (isScSmoothMap_markVal (R := R) hψ) (markVal_src_eq_tgt R _) (by omega) k1 k2 k3 k4 (v₀ := Φ q₀) hr
    (fun y hy h2 => by
      obtain ⟨hyV, hy0⟩ := hsupp.1 hy
      obtain ⟨γ, q, h4, h5, h6, -⟩ := hsm y hyV hy0
      rw [h.markVal_down _ h5 h6 h4] at h2 ⊢
      exact hχr q h2)
    fun y hy h2 h3 => by
      obtain ⟨β, h4, h5, -, h7, h8, h9⟩ := hface y hy h2 h3
      refine ⟨?_, ?_⟩
      · rw [h.markVal_down _ h5.1 h5.2.2.2 h4]; exact hχ1
      · have h10 := R.S.A.X.PObj.levelVal_levelMk 1 y (h.generalPos y (hV𝒰 h7) h8).choose
        generalize R.S.A.X.PObj.levelMk 1 y _ = x at h10
        subst h10
        exact (hops x β h4 h5 h7 h8 h9).1
  set Z := {q : R.S.A.X.orbitSupp (R.S.A.X.boundaryTheta Θ) | ∃ y, R.S.A.X.π y = q.1 ∧ (markVal R (fun q => (χ q, Φ q)) y).down.2 = Φ q₀ ∧ 3 / 4 ≤ (markVal R (fun q => (χ q, Φ q)) y).down.1} with hZ
  have hfinZ : Z.Finite := hfin
  -- the points over the classes
  have hpt : ∀ (z : faceClasses R 𝒰 Λ q₀ a) (x : R.S.A.Obj), R.g x = buildingClass δ z.1.out → x ∈ V ∧ 0 < pullΛ R Λ (R.F x) ∧ x ∈ R.S.A.X.PObj.smoothSet := fun z x hx => by
    have hs := h.mem_smoothSet hR hF z.2.2.1 hx
    refine ⟨(mem_indexClassPart_iff hft hs).2 ⟨⟨show R.g x ∈ 𝒰 from hx ▸ z.2.2.1.1, (z.1.out, none), hx.symm, z.2.1⟩, ?_⟩, by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact z.2.2.1.2, hs⟩
    have h1 := h.isIndexAt_of_hasInd hR hF z.2.2.1 z.2.2.2.1 hx
    rwa [add_sub_cancel_right] at h1
  have hbd : ∀ (z : faceClasses R 𝒰 Λ q₀ a) (x : R.S.A.X.PObj.Level 1), R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ z.1.out → R.S.A.X.PObj.levelVal 1 x ∈ EpGroupoid.supp (R.S.A.X.boundaryTheta Θ) := fun z x hx => by
    obtain ⟨a1, a2, a3⟩ := hpt z _ hx
    obtain ⟨C, hC⟩ := k4 _ (hsupp.2 ⟨a1, a2⟩)
    obtain ⟨i, hi⟩ := exists_boundarySheet_of_mem C hC C.mem_U (hsupp.2 ⟨a1, a2⟩) fun g hg => ((hops x _ hx z.2.2 a1 a2 a3).1 g hg).1
    exact C.boundarySheet_subset_supp_boundaryTheta i hi
  have hbij : ∀ X : faceClasses R 𝒰 Λ q₀ a → R.S.A.X.PObj.Level 1, (∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X z)) = buildingClass δ z.1.out) → ∃ e : faceClasses R 𝒰 Λ q₀ a ≃ Z, ∀ z, (e z).1.1 = R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)) := fun X hX => by
    have hv : ∀ z, (markVal R (fun q => (χ q, Φ q)) (R.S.A.X.PObj.levelVal 1 (X z))).down = (χ q₀, Φ q₀) := fun z => h.markVal_down _ z.2.2.1 z.2.2.2.2.2 (hX z)
    refine ⟨Equiv.ofBijective (fun z => ⟨⟨R.S.A.X.π (R.S.A.X.PObj.levelVal 1 (X z)), _, hbd z _ (hX z), rfl⟩, _, rfl, by rw [hv], by rw [hv]; change 3 / 4 ≤ χ q₀; rw [hχ1]; norm_num⟩) ⟨fun z w hzw => Subtype.ext ?_, ?_⟩, fun z => rfl⟩
    · have h2 := (g_eq_iff R).2 (congrArg (fun q : Z => q.1.1) hzw)
      rw [hX, hX] at h2
      have h5 := toCl_eq_iff.2 (buildingClass_eq.1 h2)
      rwa [toCl_out, toCl_out] at h5
    · rintro ⟨⟨_, x, hx, rfl⟩, y, hy, h2, h3⟩
      have h4 : markVal R (fun q => (χ q, Φ q)) y = markVal R (fun q => (χ q, Φ q)) x := by
        obtain ⟨φ, rfl, rfl⟩ := R.S.A.X.π_eq_π_iff.1 hy
        exact markVal_src_eq_tgt R _ φ
      rw [h4] at h2 h3
      obtain ⟨β, h5, h6, h7, -⟩ := hface x hx h2 h3
      obtain ⟨f⟩ : Nonempty (Building.Iso β (toCl β).out) := toCl_eq_iff.1 (toCl_out β.toCl).symm
      have h10 : R.g x = buildingClass δ (toCl β).out := h5.trans (buildingClass_eq.2 ⟨f⟩)
      refine ⟨⟨toCl β, (cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans h7, h6.iso f⟩, Subtype.ext (Subtype.ext ((g_eq_iff R).1 ((hX _).trans h10.symm)))⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : faceClasses R 𝒰 Λ q₀ a → R.S.A.X.PObj.Level 1, ∀ z, R.g (R.S.A.X.PObj.levelVal 1 (X₀ z)) = buildingClass δ z.1.out := by
    choose y hy using fun z : faceClasses R 𝒰 Λ q₀ a => surjective_g R (buildingClass δ z.1.out)
    refine ⟨fun z => R.S.A.X.PObj.levelMk 1 (y z) (h.generalPos (y z) (hV𝒰 (hpt z _ (hy z)).1) (hpt z _ (hy z)).2.1).choose, fun z => ?_⟩
    rw [R.S.A.X.PObj.levelVal_levelMk]
    exact hy z
  have hf : Finite Z := hfinZ
  obtain ⟨e₀, -⟩ := hbij X₀ hX₀
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e₀.symm), fun X hX hys => ?_⟩
  obtain ⟨e, he⟩ := hbij X hX
  have h1 := hsum (fun q => R.S.A.X.PObj.levelVal 1 (X (e.symm q))) fun q => by
    rw [show q.1.1 = (e (e.symm q)).1.1 by rw [e.apply_symm_apply], he]
  rw [← finsum_comp_equiv e] at h1
  refine (finsum_congr fun z => ?_).trans h1
  obtain ⟨a1, a2, a3⟩ := hpt z _ (hX z)
  rw [e.symm_apply_apply, (hops (X z) _ (hX z) z.2.2 a1 a2 a3).2, wt, ← card_isotropy (hX z)]

end Sum

end MarkedPerturbation

/-! ## 5. The condition `IsBlockSumZero` -/

variable {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- **The sum over the boundary points is zero for signs given by orientations.** Suppose that for every class `a` with good orbits at the ends, no odd orbit twice at the ends of the same sign, and all lists `LN`, `LP` of orbits there is an orientation `o` of `∂̄_J̃` over the part of index `2 n` of the class, such that the sign `s(x, T, d, L)`, at the boundary points over `q₀` in the class and for the decorations `d` with these lists, is `valueSign(o, L)`. Then `s` satisfies `IsBlockSumZero`. The map `Φ`, which gives the orientation of `T_{q₀}Q`, is the same for all classes. -/
theorem isBlockSumZero_of_orientations (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) (hq : NoLowIndex R 𝒰 Λ q₀) (hreg : IsRegularValue R 𝒰 Λ q₀)
    (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q)) (s : SignFn R bp)
    (hs : ∀ a : BClass H, AllGood a.inv.2.1 → AllGood a.inv.2.2 → OddOnce par a.inv.2.1 → OddOnce par a.inv.2.2 → ∀ LN LP : List (OrbitsStar H), ∃ o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy, IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a (2 * n)) o ∧
      ∀ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet), IsBlockFace R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x)) →
        (T.bld (R.S.A.X.PObj.levelVal 1 x)).cls = a → d.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LN → d.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = LP →
          ∀ L ∈ branchOps R Λ x, s x T d L = valueSign hΦ hF.2 hys (o _ hys) L) : IsBlockSumZero 𝒰 Λ par q₀ s := by
  classical
  intro i g1 g2 g3 g4 LN LP x T e hx
  let W := {z : Cl H 3 (δ.δ 0).δ // z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}
  set A := (h.finite_cls i).toFinset with hA
  have hWA : ∀ z : W, z.1.out.cls ∈ A := fun z => (h.finite_cls i).mem_toFinset.2 ⟨z.1.out, z.2.2.1, z.2.1, rfl⟩
  have hinv : ∀ a ∈ A, a.inv = i := fun a ha => by
    obtain ⟨α, -, h1, rfl⟩ := (h.finite_cls i).mem_toFinset.1 ha
    exact (Building.inv_cls α).trans h1
  have key : ∀ a : A, ∃ o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy, IsOrientationOver (isTame_rep R) hF hft hsec (indexClassPart R 𝒰 a.1 (2 * n)) o ∧ _ := fun a => hs a.1 (by rw [hinv a.1 a.2]; exact g1) (by rw [hinv a.1 a.2]; exact g2) (by rw [hinv a.1 a.2]; exact g3) (by rw [hinv a.1 a.2]; exact g4) LN LP
  choose o ho hos using key
  have hfs := fun a : A => h.finite_and_sum_faces hn hR hΦ hΦq h₀ h₁ hq hreg (ho a)
  have hfinW : Finite W := by
    have h1 : {z : Cl H 3 (δ.δ 0).δ | z.out.inv = i ∧ IsBlockFace R 𝒰 Λ q₀ z.out}.Finite :=
      (finite_iUnion fun a : A => (hfs a).1).subset fun z hz => mem_iUnion.2 ⟨⟨z.out.cls, hWA ⟨z, hz⟩⟩, rfl, hz.2⟩
    exact h1
  have := Fintype.ofFinite W
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (g := fun z : W => z.1.out.cls) (t := A) fun z _ => hWA z]
  refine Finset.sum_eq_zero fun a ha => ?_
  let ε : {z : W // z.1.out.cls = a} ≃ faceClasses R 𝒰 Λ q₀ a :=
    ⟨fun z => ⟨z.1.1, z.2, z.1.2.2⟩, fun w => ⟨⟨w.1, by rw [← Building.inv_cls, w.2.1]; exact hinv a ha, w.2.2⟩, w.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  have hX : ∀ w, R.g (R.S.A.X.PObj.levelVal 1 (x (ε.symm w).1)) = buildingClass δ w.1.out := fun w => by
    obtain ⟨⟨f⟩, -, -⟩ := hx (ε.symm w).1
    exact (buildingClass_bld _ (T (ε.symm w).1).mem).symm.trans (buildingClass_eq.2 ⟨f⟩).symm
  have hys : ∀ w, R.S.A.X.PObj.levelVal 1 (x (ε.symm w).1) ∈ R.S.A.X.PObj.smoothSet := fun w => h.mem_smoothSet hR hF w.2.2.1 (hX w)
  have h1 := (hfs ⟨a, ha⟩).2 (fun w => x (ε.symm w).1) hX hys
  rw [Finset.sum_subtype (p := fun z : W => z.1.out.cls = a) _ (fun z => by simp) _, ← finsum_eq_sum_of_fintype, ← finsum_comp_equiv ε.symm, ← h1]
  refine finsum_congr fun w => ?_
  congr 1
  obtain ⟨⟨f⟩, h3, h4⟩ := hx (ε.symm w).1
  exact Finset.sum_congr rfl fun L hL => congrArg (_ * ·) (hos ⟨a, ha⟩ _ _ _ (hys w) (w.2.2.iso f) ((cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans w.2.1) h3 h4 L hL)

end SFT
