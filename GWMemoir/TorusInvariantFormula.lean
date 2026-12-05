import GWMemoir.TorusInvariantTrivial

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the invariant as an integral over `E / Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the flat torus `T^{2n} = E/Λ`, the constant `J₀`, genus `0`, three marked points, `A = 0`,
`0 < δ₀` and cocompact `Λ`; in the book, Definition 9.5.6 (2021 p. 439), Theorem 15.4.1
(p. 702) and Theorem 16.6.6 (p. 739).

By `torus_invariant_eq_trivial` the invariant is `∫_θ̂ ev^*τ` over the unperturbed solution set
`θ̂ = Λ₀ ∘ ∂̄_J`, and by `trivialSolutionSet_integral_eq` this is the ep-groupoid integral
`∫_{(Λ₀ ∘ F, T̂)} ω` of the representative `ω` of `ev^*τ` on the model `X_Ψ = Σ_{pt} E₀ / Λ'`.
Here:

* `torus_theta_eq`: `Θ = Λ₀ ∘ F` is the indicator function of the set `{[ξ_e] | e ∈ E}` of the
  classes of the constant maps.
* `IsTorusFrame b α`: `α e` is the coordinate frame of `e ↦ [ξ_e]` at `[ξ_e]` for the basis `b`
  of `E`: a frame of `T_{[ξ_e]} X_Ψ` whose vectors read `ξ_{b_i}` (the constant sections) in the
  model chart at `[ξ_e]`; `exists_isTorusFrame`: such frames exist for every basis.
* `TorusIntegralFormula`: the computation of Definition 9.5.6 on `Θ` with the canonical
  orientation of Theorem 15.4.1 for the ray `torusθ`: for every fundamental domain `K₀` of `Λ`,
  `∫_{(Λ₀ ∘ F, T̂)} ω = ∫_{K₀} ω(α e) de`, the Haar measure of `b`.  It is stated here and not
  proved: it needs oriented tame structures (Definition 9.3.5) along `{[ξ_e]}` with sheets in the
  integration class, the identification of `T̂` with the orientation of the sheets by `θ`
  (Theorem 15.4.1), and the comparison of the sheet integrals with the Lebesgue integral on `E`.
* **`torus_invariant_eq_of_formula`**: given `TorusIntegralFormula`, the invariant of
  Theorem 1.12 is `∫_{K₀} (ev^*τ)(α e) de` for every admissible `θ̂` with the orientation
  inherited from `R`.
* **`torus_invariant_ne_zero_of_formula`**: given `TorusIntegralFormula`, for a closed `τ`
  whose representative of `ev^*τ` takes the value `1` on the frames, the invariant is the
  covolume `μ_b(K₀)` of `Λ`, and it is not `0` (`covolume_pos_lt_top`: `Λ` is countable and
  discrete, and the translates of a compact set cover `E`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "SZ" => gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)

open TorusModelOrient MPolyfold

include hδ in
/-- **`Θ = Λ₀ ∘ ∂̄_J` is the indicator function of the constant maps** on the model `X_Ψ`. -/
theorem torus_theta_eq :
    (fun z => (zeroMultisection (SEPT) ((FT) z) : ℚ)) =
      (range (torusCstObj L hsq hskew A δ h0 hmono d)).indicator 1 := by
  classical
  funext z
  by_cases h : z ∈ range (torusCstObj L hsq hskew A δ h0 hmono d)
  · rw [indicator_of_mem h]
    have hz : (FT) z = fiberZero (SEPT).P z := by
      obtain ⟨e, he⟩ := h
      exact (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ' z).2 ⟨e, he.symm⟩
    have h1 : zeroMultisection (SEPT) ((FT) z) = 1 := by
      unfold zeroMultisection
      rw [if_pos (by rw [(dbarFunctor_mem_fredholm (hCR)).1.1.1 z]; exact hz)]
    rw [h1]; rfl
  · rw [indicator_of_notMem h]
    have hz : ¬ (FT) z = fiberZero (SEPT).P z := fun hz => h (by
      obtain ⟨e, he⟩ := (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ' z).1 hz
      exact ⟨e, he.symm⟩)
    have h1 : zeroMultisection (SEPT) ((FT) z) = 0 := by
      unfold zeroMultisection
      rw [if_neg (by rw [(dbarFunctor_mem_fredholm (hCR)).1.1.1 z]; exact hz)]
    rw [h1]; rfl

/-- The model chart at the point `[ξ_e]` (read at the chosen lift). -/
abbrev cstChart (e : E) : StrongBundleChart (SEPT).X.PObj (SEPT).P :=
  mChart L hsq hskew A δ h0 hmono d (torusCstObj L hsq hskew A δ h0 hmono d e).1
    (lift L hsq hskew A δ h0 hmono d (torusCstObj L hsq hskew A δ h0 hmono d e))

/-- **The coordinate frame of `e ↦ [ξ_e]` for a basis `b` of `E`**: `α e i` is a tangent vector
of `X_Ψ` at `[ξ_e]` which reads `ξ_{b_i}` in the model chart at `[ξ_e]`. -/
def IsTorusFrame {k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    (α : E → Fin k → (SEPT).X.PObj.TangentSpace) : Prop :=
  ∀ e i, (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj (α e i)) =
      torusCstObj L hsq hskew A δ h0 hmono d e ∧
    MPolyfold.chartVec (cstChart L hsq hskew A δ h0 hmono d e).isChart (α e i) =
      cstSc0 (A := A) δ h0 hmono (b i)

include G k' δ' hδ in
/-- **Coordinate frames of `e ↦ [ξ_e]` exist** for every basis `b` of `E`: at the smooth point
`[ξ_e]` the vector `ξ_{b_i}` lies in `T_{[ξ_e]} X_Ψ` read in the model chart (`R = id` there),
and `α e i` is its class (Definition 2.3.14). -/
theorem exists_isTorusFrame {k : ℕ} (b : Module.Basis (Fin k) ℝ E) :
    ∃ α : E → Fin k → (SEPT).X.PObj.TangentSpace,
      IsTorusFrame L hsq hskew A δ h0 hmono d b α := by
  have hs : ∀ e, torusCstObj L hsq hskew A δ h0 hmono d e ∈ (SEPT).X.PObj.smoothSet := fun e =>
    mem_smoothSet_of_pos (hfT) (isScPlusMultisection_zeroMultisection (SEPT)) (by
      have hz := (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ'
        (torusCstObj L hsq hskew A δ h0 hmono d e)).2 ⟨e, rfl⟩
      refine (zeroMultisection_pos_iff _).2 ?_
      rw [(dbarFunctor_mem_fredholm (hCR)).1.1.1]; exact hz)
  let x : E → (SEPT).X.PObj.Level 1 := fun e =>
    (SEPT).X.PObj.levelMk 1 (torusCstObj L hsq hskew A δ h0 hmono d e) (mem_iInter.1 (hs e) 1)
  have hxv : ∀ e, (SEPT).X.PObj.levelVal 1 (x e) = torusCstObj L hsq hskew A δ h0 hmono d e :=
    fun e => (SEPT).X.PObj.levelVal_levelMk _ _ _
  have hx : ∀ e,
      (SEPT).X.PObj.levelVal 1 (x e) ∈ (cstChart L hsq hskew A δ h0 hmono d e).φ.source :=
    fun e => by rw [hxv]; exact mem_lift L hsq hskew A δ h0 hmono d _
  have hv : ∀ e i, cstSc0 (A := A) δ h0 hmono (b i) ∈
      tangentFiberModel (cstChart L hsq hskew A δ h0 hmono d e).isChart (hx e) := fun e i => by
    have hA := isAffChart L hsq hskew A G δ h0 hmono d k' δ'
      (torusCstObj L hsq hskew A δ h0 hmono d e).1
      (lift L hsq hskew A δ h0 hmono d (torusCstObj L hsq hskew A δ h0 hmono d e))
    refine ((cstChart L hsq hskew A δ h0 hmono d e).mem_tangentFiberModel_iff_rangeS (hx e) _).2 ?_
    exact hA.mem_T (hx e) _ ((SEPT).X.PObj.toBase_levelLift
      (cstChart L hsq hskew A δ h0 hmono d e).isChart (hx e) (levelVal_mem (x e))) _
  refine ⟨fun e i => (tangentFiberMk (cstChart L hsq hskew A δ h0 hmono d e).isChart (hx e)
    ⟨_, hv e i⟩ : (SEPT).X.PObj.tangentFiber (x e)).1, fun e i => ⟨?_, ?_⟩⟩
  · rw [show (SEPT).X.PObj.tangentProj _ = x e from
      (tangentFiberMk (cstChart L hsq hskew A δ h0 hmono d e).isChart (hx e) ⟨_, hv e i⟩).2]
    exact hxv e
  · exact congrArg Prod.snd (tangentChartMap_tangentFiberEquiv_symm
      (cstChart L hsq hskew A δ h0 hmono d e).isChart (hx e) ⟨_, hv e i⟩)

/-- The basis `Module.finBasis ℝ E`, indexed by `Fin (m' + 1)` for `m' + 1 = dim E`; its ordered
vectors are those of `torusθ`. -/
abbrev torusBasis {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    Module.Basis (Fin (m' + 1)) ℝ E :=
  (Module.finBasis ℝ E).reindex (finCongr hm.symm)

/-- **The integral over the unperturbed solution set as an integral over a fundamental domain of
`Λ`** (Definition 9.5.6, 2021 p. 439, on `Θ = Λ₀ ∘ F` with the canonical orientation of Theorem
15.4.1, p. 702, for the ray `torusθ`): for every `(n, U)` controlling compactness, every form
`ω ∈ Ω^{m'+1}_{ep,∞}(X_Ψ)`, every coordinate frame `α` of `e ↦ [ξ_e]` and every fundamental
domain `K₀` of `Λ` for the Haar measure `μ_b` of the basis `b = torusBasis`,
`∫_{(Λ₀ ∘ F, T̂)} ω = ∫_{K₀} ω(α e) dμ_b(e)`. -/
def TorusIntegralFormula {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) : Prop :=
  ∀ {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') (w : (SEPT).baseEP.epFormsInfty (m' + 1))
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace),
    IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α →
    ∀ K₀ : Set E, IsAddFundamentalDomain L.Λ K₀ (torusBasis hm).addHaar →
      (trivialPerturbation (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
          (torus_boundary L hsq hskew A δ h0 hmono d) hcc.1 hcc.2.1 hcc _
          (torusR_canonicalInput L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
          (torus_isTransversal L hsq hskew A G δ h0 hmono d k' δ' hδ)).integral w =
        ∫ e in K₀, ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev w (α e) ∂(torusBasis hm).addHaar

/-- **The invariant of Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` as an integral over a fundamental
domain of `Λ`, from `TorusIntegralFormula`** (p. 9; 2021 Theorem 16.6.6), for cocompact `Λ`,
`0 < δ₀`, `m' + 1 = dim E`, any sc-smooth `ev : Z → W'`, any coordinate frame `α` of
`e ↦ [ξ_e]` and any fundamental domain `K₀`: for every admissible `θ̂` with the orientation
inherited from `R` and every closed `τ`, `∫_θ̂ ev^*τ = ∫_{K₀} ω_τ(α e) dμ_b(e)`, `ω_τ` the
representative of `ev^*τ` on the model `X_Ψ`. -/
theorem torus_invariant_eq_of_formula (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (hF : TorusIntegralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'} (ev : ScMap (SZ).polyfold dW)
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace)
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (K₀ : Set E)
    (hK₀ : IsAddFundamentalDomain L.Λ K₀ (torusBasis hm).addHaar) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ) P →
        ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 →
          P.integral (ScMap.pullback ev (m' + 1) τ) =
            ∫ e in K₀, ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev
              (ScForm.toStructure
                (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ).a.S.toPolyfoldStructure
                (toPolyfoldStructure_mem (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ).a.hS)
                (ScMap.pullback ev (m' + 1) τ)) (α e) ∂(torusBasis hm).addHaar := by
  obtain ⟨n, U', hcc, h⟩ :=
    torus_invariant_eq_trivial L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm ev
  refine ⟨n, U', hcc, fun P hP hPi τ hτ => ?_⟩
  rw [h P hP hPi τ hτ]
  exact (trivialSolutionSet_integral_eq _ _ _ _ _ _ _ _ _).trans (hF hcc _ α hα K₀ hK₀)

/-! ### The covolume of `Λ` -/

/-- `Λ` is discrete: its nonzero vectors have norm `≥ 1`. -/
theorem torusLattice_discreteTopology : DiscreteTopology L.Λ := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have : ({0} : Set L.Λ) = Subtype.val ⁻¹' Metric.ball (0 : E) 1 := by
    ext ⟨v, hv⟩
    simp only [mem_singleton_iff, mem_preimage, mem_ball_zero_iff]
    constructor
    · intro h
      have : v = 0 := congrArg Subtype.val h
      rw [this, norm_zero]; exact one_pos
    · intro h
      by_contra hne
      have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext h0)
      exact absurd (L.sep v hv hv0) (not_le.2 h)
  rw [this]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

/-- `Λ` is countable (a discrete subgroup of the finite-dimensional `E`). -/
theorem torusLattice_countable : Countable L.Λ := by
  have := torusLattice_discreteTopology L
  exact separableSpace_iff_countable.1 inferInstance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **A fundamental domain of a cocompact `Λ` has finite measure**: if the translates of a
compact `K` cover `E`, then `μ(K₀) ≤ μ(K) < ∞`. -/
theorem measure_fundamentalDomain_lt_top [Countable L.Λ] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [VAddInvariantMeasure L.Λ E μ] (hL : L.Cocompact) {K₀ : Set E}
    (hK₀ : IsAddFundamentalDomain L.Λ K₀ μ) : μ K₀ < ⊤ := by
  obtain ⟨K, hK, hKΛ⟩ := hL
  have hcov : K₀ ⊆ ⋃ g : L.Λ, (g +ᵥ K) ∩ K₀ := fun x hx => by
    obtain ⟨w, hw, hwx⟩ := hKΛ x
    refine mem_iUnion.2 ⟨⟨x - w, hwx⟩, ⟨w, hw, ?_⟩, hx⟩
    change (x - w) + w = x
    abel
  calc μ K₀ ≤ μ (⋃ g : L.Λ, (g +ᵥ K) ∩ K₀) := measure_mono hcov
    _ ≤ ∑' g : L.Λ, μ ((g +ᵥ K) ∩ K₀) := measure_iUnion_le _
    _ = μ K := (hK₀.measure_eq_tsum K).symm
    _ < ⊤ := hK.measure_lt_top

/-- **The covolume of a cocompact `Λ` is positive and finite**: `0 < μ_b(K₀) < ∞` for every
fundamental domain `K₀` and every basis `b` of `E`. -/
theorem covolume_pos_lt_top (hL : L.Cocompact) {k : ℕ} (b : Module.Basis (Fin k) ℝ E)
    {K₀ : Set E} (hK₀ : IsAddFundamentalDomain L.Λ K₀ b.addHaar) :
    b.addHaar K₀ ≠ 0 ∧ b.addHaar K₀ < ⊤ := by
  have := torusLattice_countable L
  exact ⟨hK₀.measure_ne_zero (NeZero.ne _), measure_fundamentalDomain_lt_top L hL hK₀⟩

/-- **The invariant of Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` is not zero, from
`TorusIntegralFormula`** (p. 9): for cocompact `Λ`, `0 < δ₀`, `m' + 1 = dim E`, an sc-smooth
`ev : Z → W'`, a coordinate frame `α` of `e ↦ [ξ_e]`, a fundamental domain `K₀`, and a closed
`τ` whose representative of `ev^*τ` on `X_Ψ` takes the value `1` on the frames, every admissible
`θ̂` with the orientation inherited from `R` has `∫_θ̂ ev^*τ = covol(Λ) ≠ 0`, the covolume for
the Haar measure of `b = torusBasis`. -/
theorem torus_invariant_ne_zero_of_formula (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    (hF : TorusIntegralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'} (ev : ScMap (SZ).polyfold dW)
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace)
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (K₀ : Set E)
    (hK₀ : IsAddFundamentalDomain L.Λ K₀ (torusBasis hm).addHaar)
    (τ : ScForm dW (m' + 1)) (hτ : ScForm.d τ = 0)
    (hτ1 : ∀ e, ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev
      (ScForm.toStructure (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ).a.S.toPolyfoldStructure
        (toPolyfoldStructure_mem (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ).a.hS)
        (ScMap.pullback ev (m' + 1) τ)) (α e) = 1) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ) P →
        P.integral (ScMap.pullback ev (m' + 1) τ) = ((torusBasis hm).addHaar K₀).toReal ∧
          P.integral (ScMap.pullback ev (m' + 1) τ) ≠ 0 := by
  obtain ⟨n, U', hcc, h⟩ :=
    torus_invariant_eq_of_formula L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm hF ev α hα K₀ hK₀
  refine ⟨n, U', hcc, fun P hP hPi => ?_⟩
  have hval : P.integral (ScMap.pullback ev (m' + 1) τ) = ((torusBasis hm).addHaar K₀).toReal := by
    rw [h P hP hPi τ hτ]
    simp_rw [hτ1]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  obtain ⟨h0', htop⟩ := covolume_pos_lt_top L hL (torusBasis hm) hK₀
  exact ⟨hval, by rw [hval]; exact ENNReal.toReal_ne_zero.2 ⟨h0', htop.ne⟩⟩

end GWMemoir
