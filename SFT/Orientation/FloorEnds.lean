import SFT.Orientation.FrameEnds
import SFT.Building.IndexAdd

/-!
# Two floors of a building with matched constants at the interface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1, 3.2, §11 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The linearized operator of a floor acts on the sections which vanish at the punctures and on finitely many asymptotic constants. At the interface the positive punctures of the lower floor are paired with the negative punctures of the upper floor; both ends lie over the same periodic orbit, and the constants there, the space `K`, are the same for both floors. The constants at all other ends belong to one floor.

* `floorOp`: the operator of a floor with the constants of the interface in the last variable.
* **`exists_ends_match`**: the matched operator of the two floors has the ends `SurfaceEnds`, with the cylinders over the periodic orbits as models, for any finite number of punctures at the interface.
* **`floors_transport`**: the transport of orientations for the two floors, when all necks become long: no sign.
* `IfacePairs`: the pairs of punctures at an interface; `IfacePairs.loop₁`, `IfacePairs.loop₂`: the loops of the two frames are `S` and `S~`, if the trivializations are the same; **`exists_ends_maps`**: the statement for two maps with ends over periodic orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth Ambient SumV sumCS SmLoop sumSmLoop kerLoops)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The operator of a floor -/

section Floor

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ : ℕ}
variable {C K : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- `((c, h), κ) ↦ ((c, κ), h)`. -/
def swapCK (C K E : Type*) [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E] : ((C × E) × K) ≃L[ℝ] ((C × K) × E) :=
  (ContinuousLinearEquiv.prodAssoc ℝ C E K).trans (((ContinuousLinearEquiv.refl ℝ C).prodCongr (ContinuousLinearEquiv.prodComm ℝ E K)).trans (ContinuousLinearEquiv.prodAssoc ℝ C K E).symm)

theorem swapCK_apply {C K E : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E] (c : C) (h : E) (κ : K) : swapCK C K E ((c, h), κ) = ((c, κ), h) := rfl

/-- **The operator of a floor**: `((c, h), κ) ↦ (∂̄ + A)(h + X_{(c, κ)})` with the constants `κ ∈ K` at the interface and the constants `c ∈ C` at the other ends. -/
def floorOp (Z : B.EndFields A (C × K)) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (hF : (Z.crFull hB hA hℓ m).IsFredholm) : FredholmOp ((C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) ((B.sp ℓ hℓ) m) :=
  ⟨Z.crFull hB hA hℓ m ∘L (swapCK C K ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : _ →L[ℝ] _), (isFredholm_equiv_comp_equiv hF (swapCK C K ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)) (ContinuousLinearEquiv.refl ℝ _)).1⟩

variable (B) in
/-- The inclusion of the sections. -/
def secIn (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) (C K : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] ((C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × K) :=
  ContinuousLinearMap.inl ℝ (C × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) K ∘L ContinuousLinearMap.inr ℝ C ((sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)

theorem floorOp_secIn (Z : B.EndFields A (C × K)) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (hF : (Z.crFull hB hA hℓ m).IsFredholm) {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (h) : (floorOp Z hB hA hℓ m hF).1 (secIn B hB hℓ m C K h) = D m h :=
  (Z.crFull_eq hB hA hℓ hD m 0 h).trans (by rw [map_zero, add_zero])

/-- **The ends of the operator of a floor** are the ends of the operator on the sections. -/
theorem SurfaceEnds.floor {𝒩 : Type*} {X' Y' W' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X' n)] [∀ n, NormedSpace ℝ (X' n)] [∀ n, NormedAddCommGroup (Y' n)] [∀ n, NormedSpace ℝ (Y' n)] [∀ n, NormedAddCommGroup (W' n)] [∀ n, NormedSpace ℝ (W' n)]
    {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {m : ℕ} {D' : ∀ n, (X' n × W' n) →L[ℝ] Y' n} {ψ : ∀ n, ℝ → X' n →L[ℝ] X' n} {e : ∀ n, X' n →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {e' : ∀ n, Y' n →L[ℝ] (B.sp ℓ hℓ) m} {r : ∀ n, (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] X' n}
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} (h : SurfaceEnds (D m) D' ψ e e' r) (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (Z : B.EndFields A (C × K)) (hA : B.IsZeroOrder A) (hF : (Z.crFull hB hA hℓ m).IsFredholm) :
    SurfaceEnds (floorOp Z hB hA hℓ m hF).1 D' ψ (fun n => secIn B hB hℓ m C K ∘L e n) e' (fun n => r n ∘L ContinuousLinearMap.snd ℝ C _ ∘L ContinuousLinearMap.fst ℝ _ K) :=
  h.lift (floorOp_secIn Z hB hA hℓ m hF hD) fun _ => rfl

end Floor

/-! ## 2. Two floors -/

section Two

variable {X₁ X₂ : NodedSurface} {W₁ : EndSystem X₁} {W₂ : EndSystem X₂} {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {B₁ : W₁.EndBundle F₁} {B₂ : W₂.EndBundle F₂} {A₁ : X₁.S → F₁ →L[ℝ] E2 →L[ℝ] F₁} {A₂ : X₂.S → F₂ →L[ℝ] E2 →L[ℝ] F₂} {ℓ m : ℕ} {hB₁ : B₁.IsMatched} {hB₂ : B₂.IsMatched} {hℓ : 2 ≤ ℓ}
variable {𝒩 : Type*} {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]
variable {C₁ C₂ K : Type} [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **Frames at an interface**: at the puncture `n` the frame of the lower floor has the loop `S_n`, the one of the upper floor the loop `S~_n(t) = -S_n(-t)`; the complex structures and the weights are the same, and `δ_n` is smaller than the eigenvalues `≠ 0` of the asymptotic operator. -/
structure FramePairs (Φ₁ : ∀ n, B₁.Frame (V n) A₁) (Φ₂ : ∀ n, B₂.Frame (V n) A₂) (m : ℕ) (J : ∀ n, ComplexStr (V n)) (S : ∀ n, C(S¹, V n →L[ℝ] V n)) (δ : 𝒩 → ℝ) : Prop where
  mem₁ : ∀ n, (Φ₁ n).x ∈ W₁.Γ
  mem₂ : ∀ n, (Φ₂ n).x ∈ W₂.Γ
  nhd₁ : ∀ n, (Φ₁ n).x ∈ (Φ₁ n).U
  nhd₂ : ∀ n, (Φ₂ n).x ∈ (Φ₂ n).U
  inj₁ : Injective fun n => (Φ₁ n).x
  inj₂ : Injective fun n => (Φ₂ n).x
  J₁ : ∀ n, (Φ₁ n).J₀ = J n
  J₂ : ∀ n, (Φ₂ n).J₀ = J n
  S₁ : ∀ n, (Φ₁ n).S = S n
  S₂ : ∀ n, (Φ₂ n).S = negLoop (S n)
  δ₁ : ∀ n, W₁.w m (Φ₁ n).x = δ n
  δ₂ : ∀ n, W₂.w m (Φ₂ n).x = δ n
  symm : ∀ n, IsSymm (S n)
  smooth : ∀ n, IsLoopSmooth (S n)
  pos : ∀ n, 0 < δ n
  gap : ∀ n, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J n) (S n)), |ν| ≤ δ n → ν = 0

variable {Φ₁ : ∀ n, B₁.Frame (V n) A₁} {Φ₂ : ∀ n, B₂.Frame (V n) A₂} {J : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {δ : 𝒩 → ℝ} [∀ n, FiniteDimensional ℝ (kerLoops (J n) (S n))]

/-- **The matched operator of two floors has the ends of the cylinders over the periodic orbits.** -/
theorem exists_ends_match (h : FramePairs Φ₁ Φ₂ m J S δ) (hA₁ : B₁.IsZeroOrder A₁) (hA₂ : B₂.IsZeroOrder A₂) (Z₁ : B₁.EndFields A₁ (C₁ × K)) (Z₂ : B₂.EndFields A₂ (C₂ × K)) (hF₁ : (Z₁.crFull hB₁ hA₁ hℓ m).IsFredholm) (hF₂ : (Z₂.crFull hB₂ hA₂ hℓ m).IsFredholm) :
    ∃ e e' r, SurfaceEnds (matchL (floorOp Z₁ hB₁ hA₁ hℓ m hF₁).1 (floorOp Z₂ hB₂ hA₂ hℓ m hF₂).1) (fun n => modL (J := J n) (Mdl.bas (V n)) (ℓ + m) (h.pos n).le (h.symm n) (h.smooth n)) (fun n => psiR (finrank ℝ (V n)) (ℓ + m + 1) (h.pos n).le) e e' r := by
  obtain ⟨D₁, hD₁⟩ := exists_crOp hB₁ hA₁ hℓ
  obtain ⟨D₂, hD₂⟩ := exists_crOp hB₂ hA₂ hℓ
  obtain ⟨e₁, e₁', r₁, k₁⟩ := exists_ends_pos m hB₁ hℓ hA₁ Φ₁ h.mem₁ h.nhd₁ h.inj₁ hD₁ (fun n => (h.pos n).le) h.smooth h.J₁ h.S₁ h.δ₁
  obtain ⟨e₂, e₂', r₂, k₂⟩ := exists_ends_neg m hB₂ hℓ hA₂ Φ₂ h.mem₂ h.nhd₂ h.inj₂ hD₂ (fun n => (h.pos n).le) h.smooth h.J₂ h.S₂ h.δ₂
  exact ⟨_, _, _, SurfaceEnds.match (k₁.floor hD₁ Z₁ hA₁ hF₁) (k₂.floor hD₂ Z₂ hA₂ hF₂) (fun _ _ => rfl) (fun _ _ => rfl) (fun n x => modL_zero (h.smooth n) (h.symm n) x) fun n R x => psiR_eq R x⟩

end Two

/-! ## 3. The transport of orientations -/

section Transport

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] {J : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {δ : 𝒩 → ℝ} [∀ n, FiniteDimensional ℝ (kerLoops (J n) (S n))] {k : ℕ}
variable (hδ : ∀ n, 0 < δ n) (hS : ∀ n, IsSymm (S n)) (hs : ∀ n, IsLoopSmooth (S n)) (h0 : ∀ n, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J n) (S n)), |ν| ≤ δ n → ν = 0)

/-- The operator `N` of the neck at the puncture `n`, `τ = 1`, moved to the coordinates of the ends. -/
def orbNeck (n : 𝒩) (R : ℝ) : P (finrank ℝ (V n)) (k + 1) (hδ n).le →L[ℝ] P (finrank ℝ (V n)) k (hδ n).le := loc R (nN (neckMatrix_cut isCutoff_stdCutoff) (Mdl.bas (V n)) (hs n) (avgL (J := J n) (Mdl.bas (V n)) (k + 1) (hδ n).le (hs n)))

include hS h0 in
/-- The cylinders over the periodic orbits are models of the necks. -/
theorem isNeckModel_orbits (n : 𝒩) : IsNeckModel (modL (J := J n) (Mdl.bas (V n)) k (hδ n).le (hS n) (hs n)) (orbNeck (J := J) hδ hs n) (psiR (finrank ℝ (V n)) (k + 1) (hδ n).le) (psiR (finrank ℝ (V n)) k (hδ n).le) (eta₂ (finrank ℝ (V n)) (k + 1) (hδ n).le) :=
  isNeckModel_const (hs n) (neckMatrix_cut isCutoff_stdCutoff) (hδ n) (h0 n) (hS n) (isAverage_avgL (hs n))

variable {E₁ E₂ F₁ F₂ K : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

include h0 in
/-- **The transport of orientations for two floors, when all necks become long.** `T₁` is the operator of the lower floor, `T₂` the one of the upper floor, `K` the constants at the interface; the ends of the matched operator are those of the cylinders over the periodic orbits (`exists_ends_match`). If total gluing maps `A`, `Γ` take the operator with the necks to `S ⊕ S₀`, `S₀` an isomorphism, then the transport of `κ`, `o_u`, `o_v` is the glued orientation `stackSurfOr κ o_u o_v ⊕ (1 ⊗ 1*)`; there is no sign. -/
theorem floors_transport (T₁ : FredholmOp (E₁ × K) F₁) (T₂ : FredholmOp (E₂ × K) F₂) {e e' r} (hE : SurfaceEnds (matchL T₁.1 T₂.1) (fun n => modL (J := J n) (Mdl.bas (V n)) k (hδ n).le (hS n) (hs n)) (fun n => psiR (finrank ℝ (V n)) (k + 1) (hδ n).le) e e' r)
    {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} (hR : ∀ n, Tendsto (fun i => R i n) l atTop) {A₁ B₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁] (𝒮 : Stab ((E₁ × E₂) × K) (F₁ × F₂) A₁ B₁) (h𝒮 : 𝒮.Good (matchOp T₁ T₂))
    {G H G₀ H₀ : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)] [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)] [∀ i, CompleteSpace (H i)] [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)] [∀ i, CompleteSpace (G₀ i)]
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, NormedSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)] {A : ∀ i, ((E₁ × E₂) × K) ≃L[ℝ] (G i × G₀ i)} {Γ : ∀ i, (F₁ × F₂) ≃L[ℝ] (H i × H₀ i)} {S' : ∀ i, FredholmOp (G i) (H i)} {S₀ : ∀ i, FredholmOp (G₀ i) (H₀ i)} (h₀ : ∀ i, IsIso (S₀ i))
    (hA : ∀ i v, (prodOp (S' i) (S₀ i)).1 (A i v) = Γ i ((surfOp (matchOp T₁ T₂) (fun n => (isNeckModel_orbits (k := k) hδ hS hs h0 n).isCompact) e' r (R i)).1 v)) :
    ∀ᶠ i in l, ∃ h' : 𝒮.Good (surfOp (matchOp T₁ T₂) (fun n => (isNeckModel_orbits (k := k) hδ hS hs h0 n).isCompact) e' r (R i)), ∀ (κ : Or (zK K)) (o_u : Or T₂) (o_v : Or T₁),
      conjOr (A i) (Γ i) (hA i) (Stab.move h𝒮 h' (stackMatchOr κ o_u o_v)) =
        sumRay (stackSurfOr (near_of_cpt (cpt_surfOp (matchOp T₁ T₂) (fun n => (isNeckModel_orbits (k := k) hδ hS hs h0 n).isCompact) e' r (R i)) (hA i)) (h₀ i) κ o_u o_v) (unitOr (h₀ i)) :=
  ends_stack_transport (fun n => isNeckModel_orbits (k := k) hδ hS hs h0 n) (fun _ g => tendsto_functional_psiR g) T₁ T₂ hE hR 𝒮 h𝒮 h₀ hA

end Transport

/-! ## 4. Maps with ends over periodic orbits -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {ℋ : StableHamiltonian E Q n} {J : ℋ.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {X₁ X₂ : NodedSurface} {W₁ : EndSystem X₁} {W₂ : EndSystem X₂} {a₁ : X₁.S → ℝ} {u₁ : X₁.S → Q} {a₂ : X₂.S → ℝ} {u₂ : X₂.S → Q}

/-- **The pairs of punctures at an interface**: positive punctures of the lower map and negative punctures of the upper map, over the same periodic orbits, read in the same trivializations, with the same weights. -/
structure IfacePairs (𝒪₁ : OrbitData W₁ J a₁ u₁) (𝒪₂ : OrbitData W₂ J a₂ u₂) (𝒩 : Type*) where
  x₁ : 𝒩 → W₁.Γ
  x₂ : 𝒩 → W₂.Γ
  inj₁ : Injective x₁
  inj₂ : Injective x₂
  pos : ∀ p, 𝒪₁.ε (x₁ p) = 1
  neg : ∀ p, 𝒪₂.ε (x₂ p) = -1
  orbit : ∀ p, 𝒪₁.P (x₁ p) = 𝒪₂.P (x₂ p)
  coord : ∀ p, 𝒪₁.ψ (x₁ p) = 𝒪₂.ψ (x₂ p)
  weight : ∀ p m, W₁.w m (x₁ p).1 = W₂.w m (x₂ p).1

variable {𝒪₁ : OrbitData W₁ J a₁ u₁} {𝒪₂ : OrbitData W₂ J a₂ u₂} {𝒩 : Type*} (I : IfacePairs 𝒪₁ 𝒪₂ 𝒩)

/-- The loop `0 ⊕ S` on `ℂ ⊕ ξ` of the asymptotic operator at the pair `p`. -/
def IfacePairs.loop (p : 𝒩) : SmLoop (SumV (GWMemoir.StdE (n - 1))) := sumSmLoop (𝒪₁.orb (I.x₁ p))

theorem orb_congr {x : W₁.Γ} {y : W₂.Γ} (h1 : 𝒪₁.P x = 𝒪₂.P y) (h2 : 𝒪₁.ψ x = 𝒪₂.ψ y) : 𝒪₁.orb x = 𝒪₂.orb y := by
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (_ : P₁ = P₂) (_ : ψ₁ = ψ₂) (a1 : IsReebOrbit ℋ P₁) (a2 : IsReebOrbit ℋ P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂), orbS a1 b1 = orbS a2 b2 := by
    rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _; rfl
  exact key _ _ _ _ h1 h2 _ _ _ _

theorem IfacePairs.loop₁ (p : 𝒩) : 𝒪₁.loop (I.x₁ p) = I.loop p := if_pos (I.pos p)

theorem IfacePairs.loop₂ (p : 𝒩) : 𝒪₂.loop (I.x₂ p) = (I.loop p).neg := by
  rw [IfacePairs.loop, orb_congr (I.orbit p) (I.coord p)]
  exact if_neg (by rw [I.neg]; norm_num)

/-- **The frames at the pairs of an interface.** -/
theorem IfacePairs.framePairs (h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁) (h₂ : W₂.IsSmoothCylMap J.Jtilde a₂ u₂) (m : ℕ) :
    FramePairs (V := fun _ : 𝒩 => SumV (GWMemoir.StdE (n - 1))) (fun p => (𝒪₁.frames 𝒜 h₁).Φ (I.x₁ p)) (fun p => (𝒪₂.frames 𝒜 h₂).Φ (I.x₂ p)) m (fun _ => sumCS (stdCS (n - 1))) (fun p => (I.loop p).1) (fun p => W₁.w m (I.x₁ p).1) where
  mem₁ p := by rw [(𝒪₁.frames 𝒜 h₁).at_x]; exact (I.x₁ p).2
  mem₂ p := by rw [(𝒪₂.frames 𝒜 h₂).at_x]; exact (I.x₂ p).2
  nhd₁ p := (𝒪₁.frames 𝒜 h₁).mem _
  nhd₂ p := (𝒪₂.frames 𝒜 h₂).mem _
  inj₁ p q h := I.inj₁ (Subtype.ext (((𝒪₁.frames 𝒜 h₁).at_x _).symm.trans (h.trans ((𝒪₁.frames 𝒜 h₁).at_x _))))
  inj₂ p q h := I.inj₂ (Subtype.ext (((𝒪₂.frames 𝒜 h₂).at_x _).symm.trans (h.trans ((𝒪₂.frames 𝒜 h₂).at_x _))))
  J₁ p := 𝒪₁.J_frames 𝒜 h₁ _
  J₂ p := 𝒪₂.J_frames 𝒜 h₂ _
  S₁ p := congrArg Subtype.val ((𝒪₁.loop_frames 𝒜 h₁ _).trans (I.loop₁ p))
  S₂ p := congrArg Subtype.val ((𝒪₂.loop_frames 𝒜 h₂ _).trans (I.loop₂ p))
  δ₁ p := by rw [(𝒪₁.frames 𝒜 h₁).at_x]
  δ₂ p := by rw [(𝒪₂.frames 𝒜 h₂).at_x, I.weight]
  symm p := (I.loop p).2.1
  smooth p := (I.loop p).2.2
  pos p := W₁.w_pos m _
  gap p := SFT.Fredholm.spec_sum (W₁.lt m _) (spec_orbS (𝒪₁.end_ _).reeb (𝒪₁.isFor _) ((𝒪₁.end_ _).adm m))

variable {ℓ m : ℕ} {C₁ C₂ K : Type} [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **The linearized operator along a map with ends over periodic orbits**, with constants in `C × K`; `K` are those at the interface. -/
def mapFloorOp {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) (Z : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (C₁ × K)) (hℓ : 2 ≤ ℓ) (m : ℕ) :=
  floorOp Z (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m ((EndFields.isScFredholm_of_ends Z (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ (isAsymptotic_mapBundle 𝒜 h fun x hx => ⟨_, _, _, _, _, 𝒪.end_ ⟨x, hx⟩⟩)).2 m).1

/-- **Two maps with ends over the same periodic orbits at an interface**: the matched linearized operator has the ends of the cylinders over the periodic orbits, for all choices of the asymptotic constants. -/
theorem exists_ends_maps [∀ p, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (I.loop p).1)] (h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁) (h₂ : W₂.IsSmoothCylMap J.Jtilde a₂ u₂)
    (Z₁ : (mapBundle 𝒜 h₁).EndFields (mapTerm 𝒜 a₁ u₁) (C₁ × K)) (Z₂ : (mapBundle 𝒜 h₂).EndFields (mapTerm 𝒜 a₂ u₂) (C₂ × K)) (hℓ : 2 ≤ ℓ) :
    ∃ e e' r, SurfaceEnds (matchL (mapFloorOp 𝒜 𝒪₁ h₁ Z₁ hℓ m).1 (mapFloorOp 𝒜 𝒪₂ h₂ Z₂ hℓ m).1)
      (fun p : 𝒩 => modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) (W₁.w_pos m (I.x₁ p).1).le (I.loop p).2.1 (I.loop p).2.2) (fun p => psiR (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (W₁.w_pos m (I.x₁ p).1).le) e e' r :=
  exists_ends_match (I.framePairs 𝒜 h₁ h₂ m) (isZeroOrder_mapTerm 𝒜 h₁) (isZeroOrder_mapTerm 𝒜 h₂) Z₁ Z₂ _ _

end Maps

end SFT.Orientation
