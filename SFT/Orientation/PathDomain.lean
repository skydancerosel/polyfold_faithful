import SFT.Orientation.GlueRotation
import SFT.Orientation.FloorSpec
import SFT.Orientation.CentreOr

/-!
# The isomorphism of the variables along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §§6.4–6.6.

The operator of a floor has the variables `(v, (k, r))`: variations `v`, constants `k`, sections `r`. Along a path of points near a centre only the sections are changed by an isomorphism which depends on the point:

  `A_p = J₀ ∘ (1 ⊕ 1 ⊕ N_p) ∘ (1 ⊕ 1 ⊕ R_p)`,  `Γ_p = (1 ⊕ 1 ⊕ M_p) ∘ (1 ⊕ 1 ⊕ R'_p)`,

where `R_p`, `R'_p` are rotations at the punctures, `N_p`, `M_p` are multiplications, and `J₀` is the isomorphism `(v, (k, r)) ↦ (constraints, (levels, element of the kernel))` of the centre, which does not depend on `p`.

* `tailL`, `tailE`: the map `1 ⊕ 1 ⊕ T` for a map `T` of the last component.
* **`IsOrn.glue_tail`**: the hypotheses of `IsOrn.glue_rotation` for the last components give the statement for the sums.
* `floorE_incl`, `floorE_lev`: the components of the isomorphism of a floor.
* `CentreSetup.domE`: the isomorphism `J₀`; **`CentreSetup.domE_lam`**: on the variables of the chart it is `(0, (0, ·))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Set Metric SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Maps of the last component -/

section Tail

variable (V K : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `1 ⊕ 1 ⊕ T`. -/
def tailL (T : E →L[ℝ] F) : V × (K × E) →L[ℝ] V × (K × F) := (ContinuousLinearMap.id ℝ V).prodMap ((ContinuousLinearMap.id ℝ K).prodMap T)

@[simp] lemma tailL_apply (T : E →L[ℝ] F) (w : V × (K × E)) : tailL V K T w = (w.1, (w.2.1, T w.2.2)) := rfl

/-- `1 ⊕ 1 ⊕ T` for an isomorphism. -/
def tailE (T : E ≃L[ℝ] F) : (V × (K × E)) ≃L[ℝ] (V × (K × F)) := (ContinuousLinearEquiv.refl ℝ V).prodCongr ((ContinuousLinearEquiv.refl ℝ K).prodCongr T)

@[simp] lemma tailE_apply (T : E ≃L[ℝ] F) (w : V × (K × E)) : tailE V K T w = (w.1, (w.2.1, T w.2.2)) := rfl

lemma norm_tailL_le (T : E →L[ℝ] F) : ‖tailL V K T‖ ≤ max 1 ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun w => ?_
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2.1‖ ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
  have h3 : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have h4 : ‖w‖ ≤ max 1 ‖T‖ * ‖w‖ := le_mul_of_one_le_left h0 (le_max_left _ _)
  rw [tailL_apply, Prod.norm_mk, Prod.norm_mk]
  exact max_le (h1.trans h4) (max_le (h2.trans h4) ((T.le_opNorm _).trans (mul_le_mul (le_max_right _ _) h3 (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))))

variable {B : Type*} [TopologicalSpace B]

lemma continuous_tailL {T : B → E →L[ℝ] F} (h : Continuous T) : Continuous fun p => tailL V K (T p) :=
  (ContinuousLinearMap.prodMapL ℝ V V (K × E) (K × F)).continuous.comp (continuous_const.prodMk ((ContinuousLinearMap.prodMapL ℝ K K E F).continuous.comp (continuous_const.prodMk h)))

lemma exists_bound_tail {T : B → E →L[ℝ] F} {q : B} (h : ∃ C, ∀ᶠ p in 𝓝 q, ‖T p‖ ≤ C) : ∃ C, ∀ᶠ p in 𝓝 q, ‖tailL V K (T p)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max 1 C, hC.mono fun p hp => (norm_tailL_le V K (T p)).trans (max_le_max_left _ hp)⟩

end Tail

/-! ## 2. Orientations -/

section Glue

variable {B : Type*} [TopologicalSpace B] {V K X L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [CompleteSpace L]
  {E F E' F' E'' G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E'']

section Bounds

variable (V K : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma coe_tailE (T : E ≃L[ℝ] F) : (tailE V K T : V × (K × E) →L[ℝ] V × (K × F)) = tailL V K (T : E →L[ℝ] F) := ContinuousLinearMap.ext fun _ => rfl

lemma coe_tailE_symm (T : E ≃L[ℝ] F) : ((tailE V K T).symm : V × (K × F) →L[ℝ] V × (K × E)) = tailL V K (T.symm : F →L[ℝ] E) := ContinuousLinearMap.ext fun _ => rfl

lemma exists_bound_tailE {R : B → E ≃L[ℝ] F} {q : B} (h : ∃ C, ∀ᶠ p in 𝓝 q, ‖(R p : E →L[ℝ] F)‖ ≤ C) : ∃ C, ∀ᶠ p in 𝓝 q, ‖(tailE V K (R p) : V × (K × E) →L[ℝ] V × (K × F))‖ ≤ C := by
  simp only [coe_tailE]
  exact exists_bound_tail V K h

lemma exists_bound_tailE_symm {R : B → E ≃L[ℝ] F} {q : B} (h : ∃ C, ∀ᶠ p in 𝓝 q, ‖((R p).symm : F →L[ℝ] E)‖ ≤ C) : ∃ C, ∀ᶠ p in 𝓝 q, ‖((tailE V K (R p)).symm : V × (K × F) →L[ℝ] V × (K × E))‖ ≤ C := by
  simp only [coe_tailE_symm]
  exact exists_bound_tail V K h

lemma continuous_tailE {R : B → E ≃L[ℝ] F} (h : Continuous fun p => (R p : E →L[ℝ] F)) : Continuous fun p => (tailE V K (R p) : V × (K × E) →L[ℝ] V × (K × F)) := by
  simp only [coe_tailE]
  exact continuous_tailL V K h

end Bounds

section Op

variable {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K] {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

variable (V K) in
/-- `0 ⊕ 0 ⊕ T`, with values in `0 ⊕ 0 ⊕ F`. -/
def tailZ (T : E →L[ℝ] F) : V × (K × E) →L[ℝ] PUnit.{1} × (PUnit.{1} × F) := (0 : V →L[ℝ] PUnit.{1}).prodMap ((0 : K →L[ℝ] PUnit.{1}).prodMap T)

variable (V K) in
lemma continuous_tailZ {T : B → E →L[ℝ] F} (h : Continuous T) : Continuous fun p => tailZ V K (T p) :=
  (ContinuousLinearMap.prodMapL ℝ V PUnit.{1} (K × E) (PUnit.{1} × F)).continuous.comp (continuous_const.prodMk ((ContinuousLinearMap.prodMapL ℝ K PUnit.{1} E F).continuous.comp (continuous_const.prodMk h)))

variable (V K) in
lemma strong_tail {R : B → E ≃L[ℝ] F} (hR : ∀ e, Continuous fun p => R p e) (w : V × (K × E)) : Continuous fun p => tailE V K (R p) w := continuous_const.prodMk (continuous_const.prodMk (hR w.2.2))

variable [FiniteDimensional ℝ V] [CompleteSpace V] [FiniteDimensional ℝ K] [CompleteSpace K] [CompleteSpace E] [CompleteSpace F]

lemma tailZ_comp {T : FredholmOp E F} {R : E ≃L[ℝ] E'} {R' : F ≃L[ℝ] F'} {P : E' →L[ℝ] F'} (h : P ∘L (R : E →L[ℝ] E') = (R' : F →L[ℝ] F') ∘L T.1) :
    tailZ V K P ∘L (tailE V K R : V × (K × E) →L[ℝ] V × (K × E')) = (tailE PUnit.{1} PUnit.{1} R' : PUnit.{1} × (PUnit.{1} × F) →L[ℝ] PUnit.{1} × (PUnit.{1} × F')) ∘L (prodOp (zK V) (prodOp (zK K) T)).1 :=
  ContinuousLinearMap.ext fun w => Prod.ext rfl (Prod.ext rfl (congrArg (fun L : E →L[ℝ] F' => L w.2.2) h))

variable (V K) in
lemma continuous_tailOp {T : B → FredholmOp E F} (hT : Continuous T) : Continuous fun p => prodOp (zK V) (prodOp (zK K) (T p)) := by
  have cT : Continuous fun p => prodOp (zK K) (T p) := continuous_prodOp.comp (continuous_const.prodMk hT)
  exact continuous_prodOp.comp (continuous_const.prodMk cT)

lemma isOrn_tail (κ : Or (zK V)) (κ' : Or (zK K)) {T : B → FredholmOp E F} (hT : Continuous T) {o : ∀ p, Or (T p)} (ho : IsOrn T o) : IsOrn (fun p => prodOp (zK V) (prodOp (zK K) (T p))) fun p => sumRay κ (sumRay κ' (o p)) := by
  have cT : Continuous fun p => prodOp (zK K) (T p) := continuous_prodOp.comp (continuous_const.prodMk hT)
  have o₁ : IsOrn (fun p => prodOp (zK K) (T p)) fun p => sumRay κ' (o p) := IsOrn.sum continuous_const hT (isOrn_const κ') ho
  exact IsOrn.sum continuous_const cT (isOrn_const κ) o₁

end Op

/-- **Orientations along a path, for operators with finite-dimensional variables.** The operators `T_p` on the sections have a continuous orientation `o`. The isomorphisms are `A_p = J₀ (1 ⊕ 1 ⊕ N_p) (1 ⊕ 1 ⊕ R_p)` and `Γ_p = 1 ⊕ 1 ⊕ M_p R'_p`, with the hypotheses of
`IsOrn.glue_rotation` for `R`, `R'`, `N`, `M` and a fixed isomorphism `J₀`. Then the orientations `A_p, Γ_p (κ ⊕ (κ' ⊕ o_p))` of `0 ⊕ (0 ⊕ S_p)` are continuous. -/
theorem IsOrn.glue_tail (J₀ : (V × (K × E'')) ≃L[ℝ] (X × (L × G))) (κ : Or (zK V)) (κ' : Or (zK K)) {T : B → FredholmOp E F} (hT : Continuous T) {S : B → FredholmOp G H} (hS : Continuous S)
    {R : B → E ≃L[ℝ] E'} {R' : B → F ≃L[ℝ] F'} {N : B → E' ≃L[ℝ] E''} {M : B → F' ≃L[ℝ] H}
    (hR : ∀ e, Continuous fun p => R p e) (hRb : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖(R p : E →L[ℝ] E')‖ ≤ C) (hRb' : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖((R p).symm : E' →L[ℝ] E)‖ ≤ C)
    (hR' : ∀ f, Continuous fun p => R' p f) (hRc : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖(R' p : F →L[ℝ] F')‖ ≤ C) (hRc' : ∀ q, ∃ C, ∀ᶠ p in 𝓝 q, ‖((R' p).symm : F' →L[ℝ] F)‖ ≤ C)
    (hN : Continuous fun p => (N p : E' →L[ℝ] E'')) (hM : Continuous fun p => (M p : F' →L[ℝ] H))
    {P : B → E' →L[ℝ] F'} (hP : Continuous P) (hPT : ∀ p, P p ∘L (R p : E →L[ℝ] E') = (R' p : F →L[ℝ] F') ∘L (T p).1)
    (h : ∀ p, Near ((tailE V K (R p)).trans ((tailE V K (N p)).trans J₀)) ((tailE PUnit.{1} PUnit.{1} (R' p)).trans (tailE PUnit.{1} PUnit.{1} (M p))) (prodOp (zK V) (prodOp (zK K) (T p))) (prodOp (zK X) (prodOp (zK L) (S p))))
    {o : ∀ p, Or (T p)} (ho : IsOrn T o) :
    IsOrn (fun p => prodOp (zK X) (prodOp (zK L) (S p))) fun p => Orientation.glue (h p) (sumRay κ (sumRay κ' (o p))) := by
  have cN : Continuous fun p => ((tailE V K (N p)).trans J₀ : V × (K × E') →L[ℝ] X × (L × G)) := (continuous_const (y := (J₀ : V × (K × E'') →L[ℝ] X × (L × G)))).clm_comp (continuous_tailE V K hN)
  exact IsOrn.glue_rotation (R := fun p => tailE V K (R p)) (R' := fun p => tailE PUnit.{1} PUnit.{1} (R' p)) (N := fun p => (tailE V K (N p)).trans J₀) (M := fun p => tailE PUnit.{1} PUnit.{1} (M p)) (P := fun p => tailZ V K (P p)) (continuous_tailOp V K hT) (continuous_tailOp X L hS)
    (strong_tail V K hR) (fun q => exists_bound_tailE V K (hRb q)) (fun q => exists_bound_tailE_symm V K (hRb' q)) (strong_tail _ _ hR') (fun q => exists_bound_tailE _ _ (hRc q)) (fun q => exists_bound_tailE_symm _ _ (hRc' q)) cN (continuous_tailE _ _ hM) (continuous_tailZ V K hP) (fun p => tailZ_comp (hPT p)) h (isOrn_tail κ κ' hT ho)

end Glue

end SFT.Orientation

/-! ## 3. The isomorphism of the centre -/

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building
open scoped Manifold ContDiff
open Polyfold GWMemoir GWMemoir.General

section One
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)
  {Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar X.j Z V) {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {P : Type} [Fintype P]
  {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N) (hW : W.pts ⊆ Z) (ht : 𝒦.IsTransversal Φ a u)
  {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut (𝒦.conV 𝒜 h D₀ hℓ m V) X₁)

/-- The first component of `floorE` is the value of the constraints. -/
theorem floorE_fst (w) : (floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c w).1 = 𝒦.conV 𝒜 h D₀ hℓ m V w := c.fst_eq w

/-- **The elements which satisfy the constraints and have the levels `0`.** -/
theorem floorE_incl (y : LinearMap.ker (cutLevel c (𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ) : X₁ →ₗ[ℝ] I → ℝ)) : floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c (c.incl (y : X₁)) = (0, (0, y)) := by
  have h2 : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).incl y = (y : X₁) := (congrArg (· + (y : X₁)) (map_zero (cutShift c (floorShiftMap 𝒜 h D₀ hℓ m 𝓁)))).trans (zero_add _)
  have h3 : (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE (y : X₁) = (0, y) := (congrArg _ h2.symm).trans ((floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE_incl y)
  have h1 : c.toE (c.incl (y : X₁)) = (0, (y : X₁)) := c.toE_incl _
  exact (congrArg ((ContinuousLinearEquiv.refl ℝ (∀ p, N p)).prodCongr (floorSplit 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c).toE) h1).trans (Prod.ext rfl h3)

/-- The levels of the elements of the complement, with the opposite sign. -/
def floorLam : (∀ p, N p) →L[ℝ] (I → ℝ) := -(𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ ∘L ContinuousLinearMap.snd ℝ V (Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ∘L (c.toE.symm : (∀ p, N p) × X₁ →L[ℝ] V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) ∘L ContinuousLinearMap.inl ℝ (∀ p, N p) X₁)

/-- **The second component of `floorE`** is the level, up to a function of the values of the constraints. -/
theorem floorE_lev (w) : (floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c w).2.1 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ w.2 + floorLam 𝒜 h D₀ hℓ m 𝒦 c (floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c w).1 := by
  have h1 : c.incl (c.toE w).2 = w - c.toE.symm ((c.toE w).1, 0) := by
    refine c.toE.injective ?_
    rw [map_sub, c.toE_incl, c.toE.apply_symm_apply]
    exact Prod.ext (sub_self _).symm (sub_zero _).symm
  have h2 : (floorE 𝒜 h ho D₀ hℓ m 𝒱 𝒦 hW c w).2.1 = 𝓁.lev m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (c.incl (c.toE w).2).2 := rfl
  rw [h2, h1, Prod.snd_sub, map_sub, sub_eq_add_neg]
  rfl

end One

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **The isomorphism `J₀`**: variations, constants and sections of the centre ↦ values of the constraints, levels, and the variables of the chart. -/
def domE := (floorE S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr (floorIso S.c S.cut).symm))

/-- **The variables of the chart** satisfy all constraints: `J₀ (v, (c, ξ)) = (0, (0, (n, ξ, v)))`. -/
theorem domE_lam (q : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.domE (S.T.i.X.lamOp S.𝒜 S.h q) = (0, (0, q)) := by
  have h1 : S.T.i.X.lamOp S.𝒜 S.h q = S.c.incl (floorIso S.c S.cut q : S.X₁) := (incl_floorIsoL S.c S.cut q).symm
  have h2 := (congrArg _ h1).trans (floorE_incl S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c (floorIso S.c S.cut q))
  refine (congrArg ((ContinuousLinearEquiv.refl ℝ _).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr (floorIso S.c S.cut).symm)) h2).trans ?_
  exact congrArg (fun z => (0, (0, z))) ((floorIso S.c S.cut).symm_apply_apply q)

end CentreSetup

end SFT
