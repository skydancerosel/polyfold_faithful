import GWMemoir.Torus4Gamma4
import GWMemoir.Invariants
import GWMemoir.TorusUnitForm

/-!
# The target invariant on `Z_{0,4}(T^{2n})`: `∫ (γ, ev₁)^*(b ⊗ vol_Λ) = covol(Λ) · 1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
`Z_{0,4}(T^{2n})`, genus `0`, four marked points, class `0`.  Theorem 1.12 integrates the
pull-back `ev^*τ` of a closed form on any target class `d` by an sc-smooth `ev`
(`memoir_theorem_1_12`, `W'` arbitrary); the reading of p. 9 used here (as in the "Readings" of
`GWMemoir.Invariants`) takes `ev = (ev₁, γ) : Z → T^{2n} × M̄_{0,4}` and the closed form
`τ = vol_Λ ⊗ b` of degree `2n + 2 = ind ∂̄_{J₀}` (Theorem 4.6 with `k = 4`: `2n + 2k − 6`), with
`b` a bump `2`-form of total mass `1` on `M̄_{0,4} ≅ S²` supported in the smooth part.

**The computation.**  The solution set is `T^{2n} × M̄_{0,4}` (`t4γ_sol_bijOn`), on which `∂̄_{J₀}`
is transversal in the directions normal to the constants for the canonical (zero) perturbation;
the sheet integral is the integral of `vol_Λ ⊗ b` over `T^{2n} × S²`, i.e. over the fundamental
domain `K` of `Λ` times `ℂ` in the chart `κ`:
`∫_{E × ℂ} 1_K(e) b(κ) = covol(Λ) · ∫_ℂ b = covol(Λ)` (`t4γ_integral_prod`).

## What is formalized

* `t4γBump`: a normalized `C^∞` bump on `ℂ`, supported in `B(−1, ½)` (away from the ends
  `0, 1, ∞`), with `∫ b = 1`; **`t4γ_integral_prod`**, **`t4γ_integral_covol`**: the
  finite-dimensional integral equals `covol(Λ) · 1`.
* **`T4gTarget`**: the statement of Theorem 1.12 on `Z_{0,4}(T^{2n})` with value `v`:
  for a closed `τ` on the target class, every admissible perturbation inherited from the
  orientation integrates `ev^*τ` to `v`.
* **`t4g_target_of_sheet`**: `T4gTarget` with `v = covol(Λ)` follows from the inputs of
  `memoir_theorem_1_12` on `Z_{0,4}(T^{2n})` and the sheet formula at one admissible perturbation
  for each control pair (`T4gSheet`), by the independence of the perturbation.

The named inputs are exactly what the global construction on `Z_{0,4}(T^{2n})` still owes:
`hL` (the mixed transitions `T4gLocalTrans`, from `T4gNodeSmSc`, `T4gSmRel 1`, `T4gSmRel 2`,
`T4gSameZero` through `t4g_hL_of_charts`), `h322` (from `T4gNodeProperZero` through
`t4g_theorem_3_22_of_charts`), the strong bundle with Proposition 3.39 and the fibre
representation (`V`, `Fb`, `h339`, `ιV`, `hd`, `cb`), `CRProps` (Theorem 1.11), bump functions,
`∂Z = ∅`, Gromov compactness (`GromovCompactness`; the solution set is identified in
`GWMemoir.Torus4Gamma4`), the orientation with index `2n + 2`, the sc-smooth `ev` with target class
`d`, and the sheet formula `T4gSheet`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

/-! ## 1. The finite-dimensional integral -/

section Integral

/-- The bump on `ℂ`: centre `−1`, radii `¼ < ½`. -/
def t4γBumpF : ContDiffBump (-1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **The bump `b` on `M̄_{0,4}`** in the chart `κ`, normalized: `∫_ℂ b = 1`. -/
def t4γBump : ℂ → ℝ := t4γBumpF.normed volume

theorem t4γBump_contDiff : ContDiff ℝ ∞ t4γBump := t4γBumpF.contDiff_normed

theorem t4γBump_integral : ∫ κ, t4γBump κ = 1 := t4γBumpF.integral_normed

theorem t4γBump_support : support t4γBump = Metric.ball (-1) (1 / 2) :=
  t4γBumpF.support_normed_eq

/-- **`b` vanishes near the ends** `κ = 0`, `κ = 1` (and outside a bounded set, near `∞`), so
`b(κ) dκ` extends by `0` to a smooth form on `S²` of total mass `1`. -/
theorem t4γBump_eq_zero {κ : ℂ} (h : 1 / 2 ≤ ‖κ + 1‖) : t4γBump κ = 0 := by
  by_contra hne
  have hm : κ ∈ support t4γBump := hne
  rw [t4γBump_support, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hm
  exact (not_lt.2 h) hm

theorem t4γBump_zero : t4γBump 0 = 0 := t4γBump_eq_zero (by norm_num)

theorem t4γBump_one : t4γBump 1 = 0 := t4γBump_eq_zero (by norm_num)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **`∫_{E × ℂ} 1_K(e) b(κ) = μ(K) · 1`.** -/
theorem t4γ_integral_prod (μ : Measure E) [SFinite μ] {K : Set E} (hK : MeasurableSet K) :
    ∫ p : E × ℂ, K.indicator 1 p.1 * t4γBump p.2 ∂(μ.prod volume) = μ.real K * 1 := by
  rw [integral_prod_mul (fun e => K.indicator (1 : E → ℝ) e) t4γBump, integral_indicator_one hK,
    t4γBump_integral]

variable [BorelSpace E]

/-- **The four-point integral is `covol(Λ) · 1`**: for the fundamental domain `K` of `Λ`
(`torusDomain`) and the Haar measure of the three-point computation. -/
theorem t4γ_integral_covol (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    ∫ p : E × ℂ, (torusDomain L Fact.out).indicator 1 p.1 * t4γBump p.2
        ∂((torusBasis hm₀).addHaar.prod volume) =
      ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 :=
  t4γ_integral_prod _ (measurableSet_torusDomain L Fact.out)

end Integral

/-! ## 2. The target statement on `Z_{0,4}(T^{2n})` -/

section Target

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (cn : Fin N → T4gNode L)

variable {k' : ℕ} {δ' : ℝ}
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos cn i)
    (t4gZPsi L hsq hskew As δs h0s hmonos cn j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos cn) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite))
  {hTF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj), ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj), ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, IsLocallyFaithful Ψ}
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _))}
  {h339 : Proposition_3_39 Fb}
  {Lb : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0) (t4gZCat L hsq hskew As δs h0s hmonos cn)}
  {ιV : FibreRepresentation (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0) Lb V.toBanachFunctor
    (torusJ L J₀ hsq) k' δ'}
  {hd : DbarInDom ιV} {cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily}
  {W' : Type 1} [TopologicalSpace W'] {d : PolyfoldClass W'}

variable (hTF hLF Fb h339 ιV hd cb) in
/-- **The target statement of Theorem 1.12 on `Z_{0,4}(T^{2n})`** with value `v`: for some closed
`τ` of degree `m' + 1` on the target class `d` and some control pair `(n, U')`, every admissible
perturbation inherited from the orientation `o` integrates `ev^*τ` to `v`.  With
`ev = (ev₁, γ)`, `d` the class of `T^{2n} × S²`, `τ = vol_Λ ⊗ b` and `m' + 1 = 2n + 2`, the value is
`v = covol(Λ) · 1`. -/
def T4gTarget (h : CRProps Fb h339 ιV hd cb) {m' : ℕ}
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold d) (v : ℝ) : Prop :=
  ∃ τ : ScForm d (m' + 1), ScForm.d τ = 0 ∧
    ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd cb h).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd cb h).1 m',
        P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
        P.integral (ScMap.pullback ev (m' + 1) τ) = v

variable (hTF hLF Fb h339 ιV hd cb) in
/-- **The sheet formula at one perturbation**: a closed `τ` such that, for every control pair,
some admissible perturbation inherited from `o` integrates `ev^*τ` to `v` (for `τ = vol_Λ ⊗ b`
this is the integral `t4γ_integral_covol` over the solution set `T^{2n} × S²`). -/
def T4gSheet (h : CRProps Fb h339 ιV hd cb) {m' : ℕ}
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold d) (v : ℝ) : Prop :=
  ∃ τ : ScForm d (m' + 1), ScForm.d τ = 0 ∧
    ∀ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd cb h).1.ControlsCompactness n U' →
      ∃ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd cb h).1 m',
        P.IsAdmissible n U' ∧
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P ∧
        P.integral (ScMap.pullback ev (m' + 1) τ) = v

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, the value `covol(Λ) · 1`**: from the inputs of
`memoir_theorem_1_12` on `Z_{0,4}(T^{2n})` (the global construction, `CRProps`, bump functions,
`∂Z = ∅`, Gromov compactness, the orientation with index `m' + 1 = 2n + 2`) and the sheet formula
at one perturbation with value `covol(Λ) · 1`, every admissible perturbation inherited from the
orientation gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`. -/
theorem t4g_target_of_sheet (h : CRProps Fb h339 ιV hd cb)
    (hbump : (gwBundle hTF hLF Fb h339 cb).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 cb).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd cb h)
    {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E + 2)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd cb h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 cb) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o (Module.finrank ℝ E + 2))
    (ev : ScMap (gwBundle hTF hLF Fb h339 cb).polyfold d)
    [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4gSheet L hsq hskew As δs h0s hmonos cn hL h322 hTF hLF Fb h339 ιV hd cb h (m' := m') o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    T4gTarget L hsq hskew As δs h0s hmonos cn hL h322 hTF hLF Fb h339 ιV hd cb h (m' := m') o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  rw [← hm] at hidx
  obtain ⟨n, U', hC, -, hwd⟩ := memoir_theorem_1_12 h hbump hbd hcs o ho hidx ev
  obtain ⟨τ, hτ, hP⟩ := hsheet
  refine ⟨τ, hτ, n, U', hC, fun P hP0 hPi => ?_⟩
  obtain ⟨P₁, h1, h1i, hv⟩ := hP n U' hC
  have key := hwd P P₁ hP0 hPi h1 h1i τ hτ 0
  rw [map_zero, add_zero] at key
  rw [key, hv]

end Target

end GWMemoir
