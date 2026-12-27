import SFT.Orientation.VariationsFaceAssemble
import SFT.Orientation.InterfaceConstants

/-!
# The orientation of the variations of the glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

`CentreSetup.NearFaceCon.isFloorGluing` compares the variations and the constants of the floors, and the constants at the interface, with those of the glued surface by an isomorphism `glueDeltaK`. All these spaces have complex structures.

* **`conjOr_glueDeltaK`**: `glueDeltaK` takes the complex orientations of the floors and of the constants at the interface to the complex orientation, if `γ` and `σ` are complex linear and `1 + t R` is injective for `0 ≤ t ≤ 1`. There is no condition on `τ`.
* `cstZeta`, **`conjOr_cstZeta`**: the constants at the interface in the coordinate `ζ = b + i A λ`; the orientation `cstOr` becomes the complex orientation.
* **`CentreSetup.conjOr_deltaFloors`**: the statement for the isomorphism in `isFloorGluing`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. The abstract statement -/

section Abstract

variable {U₂ P₂ U₁ P₁ K V' C' : Type} [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂] [CompleteSpace P₂]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁] [CompleteSpace P₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C']
  {κ : Type} [Fintype κ] {per cov : κ → ℝ} (hper : ∀ z, 0 < per z) (hcov : ∀ z, 0 < cov z)

/-- **`glueDeltaK` takes the complex orientations to the complex orientation.** The orientation `κK` of the constants at the interface is the one which becomes complex in the coordinates `ζK`. -/
theorem conjOr_glueDeltaK {J₂ : U₂ →L[ℝ] U₂} {J₁ : U₁ →L[ℝ] U₁} {I₂ : P₂ →L[ℝ] P₂} {I₁ : P₁ →L[ℝ] P₁} {J' : V' →L[ℝ] V'} {I' : C' →L[ℝ] C'} (j₂ : ∀ v, J₂ (J₂ v) = -v) (j₁ : ∀ v, J₁ (J₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (j' : ∀ v, J' (J' v) = -v) (i' : ∀ v, I' (I' v) = -v)
    (ζK : K ≃L[ℝ] (κ → ℝ × ℝ)) {κK : Or (zK K)} (hκ : conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) κK = vcx (rotK_sq κ))
    (γ : ((U₂ × U₁) × (κ → ℝ × ℝ)) ≃L[ℝ] V') (hγ : ∀ v w x, γ ((J₂ v, J₁ w), rotK κ x) = J' (γ ((v, w), x))) (σ : (P₂ × P₁) ≃L[ℝ] C') (hσ : ∀ v w, σ (I₂ v, I₁ w) = I' (σ (v, w))) (τ : V' →L[ℝ] C')
    (R : V' →L[ℝ] V') (hi : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • R v = 0 → v = 0) (hi' : ∀ v, v + R v = 0 → v = 0) :
    conjOr (glueDeltaK hper hcov ζK (γ.trans (addOne R hi')) σ τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx j₂) (vcx i₂)) (sumK (vcx j₁) (vcx i₁))) κK) = sumK (vcx j') (vcx i') := by
  let M := (ContinuousLinearEquiv.refl ℝ ((U₂ × P₂) × (U₁ × P₁))).prodCongr ζK
  have e1 : conjOr M (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv M) (sumK (sumK (sumK (vcx j₂) (vcx i₂)) (sumK (vcx j₁) (vcx i₁))) κK) = sumK (sumK (sumK (vcx j₂) (vcx i₂)) (sumK (vcx j₁) (vcx i₁))) (vcx (rotK_sq κ)) := by
    rw [conjOr_sumK, hκ]
    exact congrArg (fun r => sumK r (vcx (rotK_sq κ))) (conjOr_refl _ _)
  rw [← conjOr_conjOr_congr (zK_equiv M) (zK_equiv (glueDelta hper hcov (γ.trans (addOne R hi')) σ τ)) (zK_equiv (glueDeltaK hper hcov ζK (γ.trans (addOne R hi')) σ τ)) (fun _ => rfl) (fun _ => rfl), e1]
  exact conjOr_glueDelta_anchor hper hcov j₂ j₁ j' i₂ i₁ i' γ hγ σ hσ τ R hi hi'

/-- **The same with other names of the spaces of the floors**, in the form of `CentreSetup.NearFaceCon.isFloorGluing`: `u₂`, `u₁`, `f₂`, `f₁` are complex linear isomorphisms. -/
theorem conjOr_glueDeltaK_names {U₂' P₂' U₁' P₁' : Type} [NormedAddCommGroup U₂'] [NormedSpace ℝ U₂'] [NormedAddCommGroup P₂'] [NormedSpace ℝ P₂'] [NormedAddCommGroup U₁'] [NormedSpace ℝ U₁'] [NormedAddCommGroup P₁'] [NormedSpace ℝ P₁']
    {J₂ : U₂ →L[ℝ] U₂} {J₁ : U₁ →L[ℝ] U₁} {I₂ : P₂ →L[ℝ] P₂} {I₁ : P₁ →L[ℝ] P₁} {J' : V' →L[ℝ] V'} {I' : C' →L[ℝ] C'} (j₂ : ∀ v, J₂ (J₂ v) = -v) (j₁ : ∀ v, J₁ (J₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (j' : ∀ v, J' (J' v) = -v) (i' : ∀ v, I' (I' v) = -v)
    {J₂' : U₂' →L[ℝ] U₂'} {J₁' : U₁' →L[ℝ] U₁'} {I₂' : P₂' →L[ℝ] P₂'} {I₁' : P₁' →L[ℝ] P₁'} (u₂ : U₂ ≃L[ℝ] U₂') (u₁ : U₁ ≃L[ℝ] U₁') (f₂ : P₂ ≃L[ℝ] P₂') (f₁ : P₁ ≃L[ℝ] P₁') (hu₂ : ∀ v, u₂ (J₂ v) = J₂' (u₂ v)) (hu₁ : ∀ v, u₁ (J₁ v) = J₁' (u₁ v)) (hf₂ : ∀ v, f₂ (I₂ v) = I₂' (f₂ v)) (hf₁ : ∀ v, f₁ (I₁ v) = I₁' (f₁ v))
    (ζK : K ≃L[ℝ] (κ → ℝ × ℝ)) {κK : Or (zK K)} (hκ : conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) κK = vcx (rotK_sq κ))
    (γ : ((U₂' × U₁') × (κ → ℝ × ℝ)) ≃L[ℝ] V') (hγ : ∀ v w x, γ ((J₂' v, J₁' w), rotK κ x) = J' (γ ((v, w), x))) (σ : (P₂' × P₁') ≃L[ℝ] C') (hσ : ∀ v w, σ (I₂' v, I₁' w) = I' (σ (v, w))) (τ : V' →L[ℝ] C')
    (R : V' →L[ℝ] V') (hi : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • R v = 0 → v = 0) (hi' : ∀ v, v + R v = 0 → v = 0) :
    conjOr (glueDeltaK hper hcov ζK ((((u₂.prodCongr u₁).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans γ).trans (addOne R hi')) ((f₂.prodCongr f₁).trans σ) τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx j₂) (vcx i₂)) (sumK (vcx j₁) (vcx i₁))) κK) = sumK (vcx j') (vcx i') :=
  conjOr_glueDeltaK hper hcov j₂ j₁ i₂ i₁ j' i' ζK hκ (((u₂.prodCongr u₁).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans γ)
    (fun v w x => (congrArg₂ (fun a b => γ ((a, b), rotK κ x)) (hu₂ v) (hu₁ w)).trans (hγ _ _ _)) ((f₂.prodCongr f₁).trans σ) (fun v w => (congrArg₂ (fun a b => σ (a, b)) (hf₂ v) (hf₁ w)).trans (hσ _ _)) τ R hi hi'

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The constants at the interface -/

section Zeta

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Orientation.NeckSurf SFT.Glue

variable {X : NodedSurface} {W : EndSystem X} {ι : Type} [Fintype ι] [DecidableEq ι] {a : X.S → ℝ} {u : X.S → Q}
  [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {N : ℕ} {x : Fin N → W.Γ} {p : W.Γ → Prop} {κ : Type} [Fintype κ]

/-- `(b, λ) ↦ (b, A λ)`, with the punctures named by `e`. -/
def zetaScale (e : κ ≃ {y // p y}) : ({y // p y} → ℝ × ℝ) ≃L[ℝ] (κ → ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun c z => ((c (e z)).1, (c (e z)).2 * (D₀ (e z).1).A)
    map_add' := fun c c' => funext fun z => Prod.ext rfl (add_mul _ _ _)
    map_smul' := fun r c => funext fun z => Prod.ext rfl (mul_assoc _ _ _)
    invFun := fun k y => ((k (e.symm y)).1, (k (e.symm y)).2 * (D₀ y.1).A⁻¹)
    left_inv := fun c => funext fun y => by
      have hA := slope_ne_zero_of_orbit ho D₀ y.1
      change ((c (e (e.symm y))).1, (c (e (e.symm y))).2 * (D₀ (e (e.symm y)).1).A * (D₀ y.1).A⁻¹) = c y
      rw [e.apply_symm_apply]
      exact Prod.ext rfl (mul_inv_cancel_right₀ hA _)
    right_inv := fun k => funext fun z => by
      have hA := slope_ne_zero_of_orbit ho D₀ (e z).1
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext rfl (inv_mul_cancel_right₀ hA _) }

theorem zetaScale_apply (e : κ ≃ {y // p y}) (c : {y // p y} → ℝ × ℝ) (z : κ) : zetaScale ho D₀ e c z = ((c (e z)).1, (c (e z)).2 * (D₀ (e z).1).A) := rfl

/-- The coordinates `ζ = b + i A λ` are complex linear. -/
theorem zetaScale_rot (e : κ ≃ {y // p y}) (c : {y // p y} → ℝ × ℝ) : zetaScale ho D₀ e (partRot D₀ p c) = rotK κ (zetaScale ho D₀ e c) := funext fun z => by
  have hA := slope_ne_zero_of_orbit ho D₀ (e z).1
  rw [zetaScale_apply, rotK_apply, partRot_apply, zetaScale_apply]
  refine Prod.ext ?_ ?_
  · change -(D₀ (e z).1).A * (c (e z)).2 = -((c (e z)).2 * (D₀ (e z).1).A); ring
  · change (D₀ (e z).1).A⁻¹ * (c (e z)).1 * (D₀ (e z).1).A = (c (e z)).1; field_simp

variable (hx : Injective x) (hp : ∀ y, p y ↔ ∃ i, x i = y)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : Fin N → ComplexStr V} {S : Fin N → SmLoop V}
  [∀ i, FiniteDimensional ℝ (kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1)] [∀ i, CompleteSpace (kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1)]
  (h0 : ∀ i, (0 : ℝ) ∉ SFT.specSet (SFT.Fredholm.asymOp (J₀ i) (S i).1))

/-- **The constants at the interface in the coordinate `ζ = b + i A λ`.** -/
def cstZeta (e : κ ≃ {y // p y}) : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i)) ≃L[ℝ] (κ → ℝ × ℝ) := (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0).trans (zetaScale ho D₀ e)

/-- **The value of `cstZeta`**: the constant loop at the puncture `x_i` is `(ζ, 0)`. -/
theorem cstZeta_spec (e : κ ≃ {y // p y}) (k : Csts (fun i => sumCS (J₀ i)) (fun i => sumSmLoop (S i))) (z : κ) {i : Fin N} (hi : (e z).1 = x i) (t : AddCircle (1 : ℝ)) :
    (k i).1 t = (SFT.Fredholm.sumE V).symm (⟨(cstZeta (J₀ := J₀) (S := S) ho D₀ hx hp h0 e k z).1, (cstZeta (J₀ := J₀) (S := S) ho D₀ hx hp h0 e k z).2⟩, 0) := by
  have h : e z = ⟨x i, (hp _).2 ⟨i, rfl⟩⟩ := Subtype.ext hi
  change _ = (SFT.Fredholm.sumE V).symm (⟨(zetaScale ho D₀ e (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 k) z).1, (zetaScale ho D₀ e (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0 k) z).2⟩, 0)
  rw [zetaScale_apply, h]
  exact cstRead_spec ho D₀ hx hp h0 k i t

/-- **The orientation of the constants is complex in the coordinate `ζ`.** -/
theorem conjOr_cstZeta [DecidablePred p] (e : κ ≃ {y // p y}) : conjOr (cstZeta (J₀ := J₀) (S := S) ho D₀ hx hp h0 e) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (cstZeta (J₀ := J₀) (S := S) ho D₀ hx hp h0 e))
    (piK (K := fun i => kerLoops (sumCS (J₀ i)) (sumSmLoop (S i)).1) fun i => cstOr (h0 i)) = vcx (rotK_sq κ) := by
  rw [← conjOr_conjOr_congr (zK_equiv (cstRead (J₀ := J₀) (S := S) ho D₀ hx hp h0)) (zK_equiv (zetaScale ho D₀ e)) (zK_equiv (cstZeta (J₀ := J₀) (S := S) ho D₀ hx hp h0 e)) (fun _ => rfl) (fun _ => rfl), conjOr_cstRead]
  exact conjOr_vcx _ _ _ (zetaScale_rot ho D₀ e) _

end Zeta

/-! ## 3. The isomorphism at a face -/

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
  [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]
  [IsEmpty (FloorNode X'.B)] [∀ i, Fintype (X'.floorPart.sys i).Γ] {pF : ∀ i, (X'.floorPart.sys i).Γ → Prop} (hpF : ∀ i (y : (X'.floorPart.sys i).Γ), pF i y ↔ X'.floorPart.val i y.1 ∉ X'.B.neg ∪ X'.B.pos)
  {𝒲 : DomainVar X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} X'.𝓕.DefPar} (hs : 𝒲.IsDivided X'.floorPart)
  {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]

/-- The constants at the free ends: `sigmaFloors`, followed by the choice of all ends at `y`, is complex linear. -/
theorem CentreSetup.allFree_sigmaFloors_rot (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0) (hp0 : ∀ x, ¬p x)
    (v : {y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ) (w : {y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ) :
    ((S.sigmaFloors C hpF D hD S.D₀).trans (allFree hp0)) (partRot (X'.floorPart.choice D true) (fun y => ¬pF true y) v, partRot (X'.floorPart.choice D false) (fun y => ¬pF false y) w) =
      partRot S.D₀ (fun x => ¬p x) (((S.sigmaFloors C hpF D hD S.D₀).trans (allFree hp0)) (v, w)) := by
  have h := congrArg (allFree hp0) (S.sigmaFloors_rot C hpF D hD S.D₀ (v, w))
  have h1 : ∀ c, allFree hp0 (constRot S.D₀ c) = partRot S.D₀ (fun x => ¬p x) (allFree hp0 c) := fun c => rfl
  exact h.trans (h1 _)

variable {U₂ P₂ U₁ P₁ : Type} [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [FiniteDimensional ℝ U₂] [CompleteSpace U₂] [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₂] [CompleteSpace P₂]
  [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [FiniteDimensional ℝ U₁] [CompleteSpace U₁] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [FiniteDimensional ℝ P₁] [CompleteSpace P₁]

/-- **The isomorphism `δ` of `CentreSetup.NearFaceCon.isFloorGluing`.** -/
def CentreSetup.deltaFloors (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0) (hp0 : ∀ x, ¬p x)
    (u₂ : U₂ ≃L[ℝ] 𝒲.partV X'.floorPart true) (u₁ : U₁ ≃L[ℝ] 𝒲.partV X'.floorPart false) (f₂ : P₂ ≃L[ℝ] ({y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ)) (f₁ : P₁ ≃L[ℝ] ({y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ))
    (ζK : K ≃L[ℝ] (IfacePair X'.B → ℝ × ℝ)) (γ : ((𝒲.partV X'.floorPart true × 𝒲.partV X'.floorPart false) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀')
    (Ra : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀') (hi' : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)) : (((U₂ × P₂) × (U₁ × P₁)) × K) ≃L[ℝ] (NeckVars X'.𝓕 p₀' × ({x // ¬p x} → ℝ × ℝ)) :=
  let e₁ : ((U₂ × U₁) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀' := ((((u₂.prodCongr u₁).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans γ).trans (addOne Ra hi'))
  let e₂ : (P₂ × P₁) ≃L[ℝ] ({x // ¬p x} → ℝ × ℝ) := (((f₂.prodCongr f₁).trans (S.sigmaFloors C hpF D hD S.D₀)).trans (allFree hp0))
  glueDeltaK (per := fun z : IfacePair X'.B => perOf X'.B z.1.1) (cov := fun z : IfacePair X'.B => perOf X'.B z.1.1) (fun z : IfacePair X'.B => perOf_pos (B := X'.B) z.1.1) (fun z : IfacePair X'.B => perOf_pos (B := X'.B) z.1.1) ζK e₁ e₂ τ

/-- **The orientation of the variations and of the constants at `y`.** `γ`, `Ra`, `hi` and `τ` are those of `CentreSetup.NearFaceCon.isFloorGluing`. The spaces of the floors are named by complex linear isomorphisms `u₂`, `u₁`, `f₂`, `f₁`: the variations of the floors have the orientations of `partVar`, the constants at the free ends those of `partRot`; `κK` is the orientation of the constants at the interface which is complex in the coordinates `ζK`. Then `δ` takes the sum of these orientations to the sum of the complex orientations at `y`. -/
theorem CentreSetup.conjOr_deltaFloors (pt : ∀ i, (X'.floorPart.surf i).S) (D : PunctChoice (endSystem δ X'.hB) J X'.B.a X'.B.u) (hD : ∀ z : FreePunct X'.B, (D ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩).A ≠ 0) (hp0 : ∀ x, ¬p x)
    (ho : HasOrbitEnds (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u)
    {J₂ : U₂ →L[ℝ] U₂} {J₁ : U₁ →L[ℝ] U₁} {I₂ : P₂ →L[ℝ] P₂} {I₁ : P₁ →L[ℝ] P₁} (j₂ : ∀ v, J₂ (J₂ v) = -v) (j₁ : ∀ v, J₁ (J₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v)
    (u₂ : U₂ ≃L[ℝ] 𝒲.partV X'.floorPart true) (u₁ : U₁ ≃L[ℝ] 𝒲.partV X'.floorPart false) (f₂ : P₂ ≃L[ℝ] ({y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ)) (f₁ : P₁ ≃L[ℝ] ({y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ))
    (hu₂ : ∀ v, u₂ (J₂ v) = (ChartData.partVar pt hs true).rot (u₂ v)) (hu₁ : ∀ v, u₁ (J₁ v) = (ChartData.partVar pt hs false).rot (u₁ v)) (hf₂ : ∀ v, f₂ (I₂ v) = partRot (X'.floorPart.choice D true) (fun y => ¬pF true y) (f₂ v)) (hf₁ : ∀ v, f₁ (I₁ v) = partRot (X'.floorPart.choice D false) (fun y => ¬pF false y) (f₁ v))
    (ζK : K ≃L[ℝ] (IfacePair X'.B → ℝ × ℝ)) {κK : Or (zK K)} (hκ : conjOr ζK (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv ζK) κK = vcx (rotK_sq (IfacePair X'.B)))
    (γ : ((𝒲.partV X'.floorPart true × 𝒲.partV X'.floorPart false) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀') (hγ : ∀ v w x, γ (((ChartData.partVar pt hs true).rot v, (ChartData.partVar pt hs false).rot w), rotK _ x) = C.glVar.rot (γ ((v, w), x)))
    (Ra : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀') (hi : ∀ t : unitInterval, ∀ v, v + (t : ℝ) • Ra v = 0 → v = 0) (hi' : ∀ v, v + Ra v = 0 → v = 0) (τ : NeckVars X'.𝓕 p₀' →L[ℝ] ({x // ¬p x} → ℝ × ℝ)) :
    conjOr (S.deltaFloors C hpF D hD hp0 u₂ u₁ f₂ f₁ ζK γ Ra hi' τ) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx j₂) (vcx i₂)) (sumK (vcx j₁) (vcx i₁))) κK) =
      sumK (vcx C.glVar.rot_rot) (vcx (partRot_sq ho S.D₀ fun x => ¬p x)) := by
  classical
  have key := conjOr_glueDeltaK_names (U₂' := 𝒲.partV X'.floorPart true) (U₁' := 𝒲.partV X'.floorPart false) (P₂' := {y : (X'.floorPart.sys true).Γ // ¬pF true y} → ℝ × ℝ) (P₁' := {y : (X'.floorPart.sys false).Γ // ¬pF false y} → ℝ × ℝ)
    (V' := NeckVars X'.𝓕 p₀') (C' := {x // ¬p x} → ℝ × ℝ) (κ := IfacePair X'.B) (per := fun z => perOf X'.B z.1.1) (cov := fun z => perOf X'.B z.1.1)
    (J' := C.glVar.rot) (I' := partRot S.D₀ fun x => ¬p x) (J₂' := (ChartData.partVar pt hs true).rot) (J₁' := (ChartData.partVar pt hs false).rot)
    (I₂' := partRot (X'.floorPart.choice D true) fun y => ¬pF true y) (I₁' := partRot (X'.floorPart.choice D false) fun y => ¬pF false y)
    (fun z => perOf_pos (B := X'.B) z.1.1) (fun z => perOf_pos (B := X'.B) z.1.1) j₂ j₁ i₂ i₁ C.glVar.rot_rot (partRot_sq ho S.D₀ fun x => ¬p x) u₂ u₁ f₂ f₁ hu₂ hu₁ hf₂ hf₁ ζK hκ γ hγ
  have key2 := key ((S.sigmaFloors C hpF D hD S.D₀).trans (allFree hp0))
  have key3 := key2 (S.allFree_sigmaFloors_rot C hpF D hD hp0) τ Ra hi hi'
  exact key3

end All

end SFT

