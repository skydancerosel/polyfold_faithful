import GWMemoir.General.IndependenceForms

/-!
# The invariants of Theorem 1.12: the value at `1`, and the form of the memoir with homology classes

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12, pp. 9–10.

Let `Φ : H^*(Q; ℝ)^m → H^*(M̄_{g,m}; ℝ)'` be the multilinear map with
`Φ([α₁], …, [α_m])([β]) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`.

1. Its value at the class of the function `1` is the multilinear form of the integrals of `ev₁^*α₁ ∧ … ∧ ev_m^*α_m`, without the
  space `M̄_{g,m}`.
2. The memoir writes the invariants as a pairing with a homology class `τ` of `M̄_{g,m}`, with the form `γ^*PD(τ)`, where `PD` is the
  Poincaré duality.  Here `PD : V → H^*(M̄_{g,m}; ℝ)` is an arbitrary linear map from a real vector space `V`.  With `V = H_*(M̄_{g,m}; ℝ)`
  and the Poincaré duality of the closed oriented orbifold `M̄_{g,m}` this is the statement of the memoir.  The homology of `M̄_{g,m}` and
  the Poincaré duality itself are not treated here; they enter only through the map `PD`.

## Main results

* `d_scOne`: the function `1` is closed; `oneClass`: its class; `mixedForm_scOne`;
* **`theorem_1_12_pairing_one`**, **`theorem_1_12_pairing_one_zero`**: `α ↦ Φ(α)([1])` is the invariant of `theorem_1_12_classes`;
* **`IsGWPairing.existsUnique_homology`**, **`IsGWPairingZero.existsUnique_homology`**: exactly one multilinear map
  `Ψ : H^*(Q; ℝ)^m → Hom(V, ℝ)` has the values `Ψ([α₁], …, [α_m])(τ) = ∫ γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`;
* **`theorem_1_12_homology`**, **`theorem_1_12_homology_zero`**: Theorem 1.12 in this form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

universe u

/-! ## 1. The function `1` -/

section One

variable {Z : Type u} [TopologicalSpace Z] {c : PolyfoldClass Z}

/-- **The function `1` is closed.** -/
theorem d_scOne (c : PolyfoldClass Z) : ScForm.d (scOne c) = 0 := by
  have h1 : dForms c (1 : ScForms c) = 0 := by
    have h := dForms_mul (c := c) 1 1
    have h2 : signForms c (1 : ScForms c) = 1 := by rw [← ofForm_scOne, signForms_ofForm, pow_zero, one_smul]
    rw [h2, one_mul, mul_one, one_mul] at h
    exact left_eq_add.1 h
  rw [← ofForm_scOne, dForms_ofForm] at h1
  have h3 := congrArg (formPart c 1) h1
  rw [map_zero] at h3
  exact (formPart_ofForm _).symm.trans h3

/-- The closed function `1`. -/
def closedOne (c : PolyfoldClass Z) : closedScForms c 0 := ⟨scOne c, LinearMap.mem_ker.2 (d_scOne c)⟩

/-- **The class of the function `1`** in `H^*(Z, c)`. -/
def oneClass (c : PolyfoldClass Z) : TotalScCohomology c := totalScClass c 0 (closedOne c)

/-- `f^*1 ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m = p₁^*α₁ ∧ … ∧ p_m^*α_m`. -/
theorem mixedForm_scOne {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W'] {b : PolyfoldClass W} {b' : PolyfoldClass W'} {m : ℕ}
    (γ : ScMap c b') (p : Fin m → ScMap c b) {d : Fin m → ℕ} (n : ℕ) (α : ∀ i, ScForm b (d i)) :
    mixedForm γ p n (scOne b') α = productForm p n α := by
  unfold mixedForm productForm
  rw [ofForm_scOne, map_one, one_mul]

/-- Every class in `H^*(Z, c)` is a finite sum of classes of closed forms. -/
theorem exists_eq_sum_totalScClass (y : TotalScCohomology c) :
    ∃ (s : Finset ℕ) (β : ∀ l, closedScForms c l), y = ∑ l ∈ s, totalScClass c l (β l) := by
  classical
  choose β hβ using fun l => scClassOf_surjective c l (y l)
  refine ⟨DFinsupp.support y, β, ?_⟩
  refine (DirectSum.sum_support_of y).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (DirectSum.lof ℝ ℕ (fun n => ScCohomology c n) l) (hβ l).symm

end One

/-! ## 2. The value at the class of `1` -/

open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

section Covering

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)} {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))} {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}

/-- `γ^*1 ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m = ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem gwGammaProduct_closedOne (n : ℕ) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n (closedOne _) α =
      typeProduct h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) n α :=
  mixedForm_scOne _ _ n _

variable {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
  {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}

/-- The values of `Φ` at a class of `H^*(M̄_{g,m}; ℝ)`. -/
def evalClass (Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ))
    (y : TotalScCohomology (moduliBarClass .logarithmic g m)) : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ :=
  (LinearMap.applyₗ y).compMultilinearMap Φ

@[simp] theorem evalClass_apply (y : TotalScCohomology (moduliBarClass .logarithmic g m)) (v : Fin m → TotalDeRham 𝓘(ℝ, E) Q) :
    evalClass Φ y v = Φ v y := rfl

set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The value of the invariant at `[1]`** is the invariant without the space `M̄_{g,m}` (positive index). -/
theorem IsGWPairing.evalClass_one_eq {k : ℕ} (h : IsGWPairing hmono hlt h3 O k Φ)
    {Φ₀ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ} (h' : IsTypeInvariant O k Φ₀) :
    evalClass Φ (oneClass _) = Φ₀ := by
  obtain ⟨P, hP⟩ := h.nonempty
  refine h'.unique _ ⟨P, hP, fun d α => ?_⟩
  exact (congrArg P.integral (gwGammaProduct_closedOne (k + 1) α)).symm.trans (h.integral_eq P hP d α 0 (closedOne _))

set_option maxHeartbeats 1600000 in -- the section and its orientation are unfolded
/-- **The value of the invariant at `[1]`** is the invariant without the space `M̄_{g,m}` (index `0`). -/
theorem IsGWPairingZero.evalClass_one_eq (h : IsGWPairingZero hmono hlt h3 O Φ)
    {Φ₀ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) ℝ} (h' : IsTypeInvariantZero O Φ₀) :
    evalClass Φ (oneClass _) = Φ₀ := by
  obtain ⟨P, hP⟩ := h.nonempty
  refine h'.unique _ ⟨P, hP, fun d α => ?_⟩
  exact (congrArg P.count (gwGammaProduct_closedOne 0 α)).symm.trans (h.count_eq P hP d α 0 (closedOne _))

end Covering

/-! ## 3. The pairing with homology classes -/

section Homology

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}
  {D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)} {κ : Type} {A : κ → LiftedChart om m δ J}
  {hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x)))} {hest : ∀ i, (A i).V.CRSectionEstimates (A i).short}
  {O : OrientationRep (gwSection h0 h1 g c D A hcov hest)}
  {Φ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
  {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma homology_ext {Ψ Ψ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ)}
    (h : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V),
      Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ = Ψ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ) : Ψ = Ψ' := by
  refine MultilinearMap.ext fun v => LinearMap.ext fun τ => ?_
  have key : (LinearMap.applyₗ τ).compMultilinearMap Ψ = (LinearMap.applyₗ τ).compMultilinearMap Ψ' :=
    multilinear_ext_deRham fun d α => h d α τ
  exact congrArg (fun f => f v) key

/-- **The invariants as a pairing with homology classes** (positive index).  For every linear map `PD : V → H^*(M̄_{g,m}; ℝ)` there is
exactly one multilinear map `Ψ : H^*(Q; ℝ)^m → Hom(V, ℝ)` with

`Ψ([α₁], …, [α_m])(τ) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`

for all admissible perturbations; `PD(τ) = [β₀] + [β₁] + …` is written as a finite sum of classes of closed forms `β_l` of degree `l`. -/
theorem IsGWPairing.existsUnique_homology {k : ℕ} (h : IsGWPairing hmono hlt h3 O k Φ)
    (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePerturbations O k, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V) (s : Finset ℕ)
        (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
        Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ =
          ∑ l ∈ s, P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) (β l) α) := by
  refine ⟨(LinearMap.lcomp ℝ ℝ PD).compMultilinearMap Φ, fun P hP d α τ s β hτ => ?_, fun Ψ hΨ => homology_ext fun d α τ => ?_⟩
  · change Φ _ (PD τ) = _
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => (h.integral_eq P hP d α l (β l)).symm
  · obtain ⟨P, hP⟩ := h.nonempty
    obtain ⟨s, β, hτ⟩ := exists_eq_sum_totalScClass (PD τ)
    rw [hΨ P hP d α τ s β hτ]
    change _ = Φ _ (PD τ)
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => h.integral_eq P hP d α l (β l)

/-- **The invariants as a pairing with homology classes** (index `0`), with weighted signed counts. -/
theorem IsGWPairingZero.existsUnique_homology (h : IsGWPairingZero hmono hlt h3 O Φ)
    (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePointPerturbations O, ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V) (s : Finset ℕ)
        (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
        Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ =
          ∑ l ∈ s, P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 (β l) α) := by
  refine ⟨(LinearMap.lcomp ℝ ℝ PD).compMultilinearMap Φ, fun P hP d α τ s β hτ => ?_, fun Ψ hΨ => homology_ext fun d α τ => ?_⟩
  · change Φ _ (PD τ) = _
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => (h.count_eq P hP d α l (β l)).symm
  · obtain ⟨P, hP⟩ := h.nonempty
    obtain ⟨s, β, hτ⟩ := exists_eq_sum_totalScClass (PD τ)
    rw [hΨ P hP d α τ s β hτ]
    change _ = Φ _ (PD τ)
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => h.count_eq P hP d α l (β l)

end Homology

/-! ## 4. Theorem 1.12 -/

section Main

variable (hJ : IsCompatible om J) (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ)
  (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))
  (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A)
  {V : Type*} [AddCommGroup V] [Module ℝ V] (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m))

/-- **The invariants with and without `M̄_{g,m}`** (positive index): for the multilinear map `Φ` of `theorem_1_12_pairing` the values
`Φ(·)([1])` form the invariant of `theorem_1_12_classes`. -/
theorem theorem_1_12_pairing_one {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃ Φ, IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ ∧
      IsTypeInvariant (gwOrientation hJ h0 h1 g c D A hcov hest hA) k (evalClass Φ (oneClass _)) := by
  obtain ⟨Φ, h⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  obtain ⟨Φ₀, h'⟩ := theorem_1_12_classes (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  exact ⟨Φ, h, (h.evalClass_one_eq h').symm ▸ h'⟩

/-- **The invariants with and without `M̄_{g,m}`** (index `0`). -/
theorem theorem_1_12_pairing_one_zero (hd : IsExpectedIndex m J g c 0) :
    ∃ Φ, IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ ∧
      IsTypeInvariantZero (gwOrientation hJ h0 h1 g c D A hcov hest hA) (evalClass Φ (oneClass _)) := by
  obtain ⟨Φ, h⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  obtain ⟨Φ₀, h'⟩ := theorem_1_12_classes_index_zero (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A hcov hest hA hd
  exact ⟨Φ, h, (h.evalClass_one_eq h').symm ▸ h'⟩

/-- **Memoir Theorem 1.12 as a pairing with homology classes** (positive index): for every linear map
`PD : V → H^*(M̄_{g,m}; ℝ)`, to be read with `V = H_*(M̄_{g,m}; ℝ)` and the Poincaré duality, there is exactly one multilinear map
`Ψ : H^*(Q; ℝ)^m → Hom(V, ℝ)` with `Ψ([α₁], …, [α_m])(τ) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem theorem_1_12_homology {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k, ∀ (d : Fin m → ℕ)
        (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V) (s : Finset ℕ)
        (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
        Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ =
          ∑ l ∈ s, P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) (β l) α) :=
  let ⟨_, h⟩ := theorem_1_12_pairing hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  h.existsUnique_homology PD

/-- **Memoir Theorem 1.12 as a pairing with homology classes** (index `0`), with weighted signed counts. -/
theorem theorem_1_12_homology_zero (hd : IsExpectedIndex m J g c 0) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      ∀ P ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA), ∀ (d : Fin m → ℕ)
        (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V) (s : Finset ℕ)
        (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
        Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ =
          ∑ l ∈ s, P.count (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 (β l) α) :=
  let ⟨_, h⟩ := theorem_1_12_pairing_zero hJ h0 h1 hmono hlt g h3 c D A hcov hest hA hd
  h.existsUnique_homology PD

end Main

end GWMemoir.General
