import SFT.Building.FilledNecksLocal
import SFT.Building.BuildingContractionOver

/-!
# From the reading of a filled section on a neck to the estimate on the neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3, and *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11.

A filled section `f` is given on a neck by its values for `s > S`: they are those of the filled operator `fillLvl` at some parameters, applied to the reading `X` of the section on the neck.  The restriction `ρ_n` cuts off near the
boundary of the discs, and `X` does not.  The filled operator is local (`fillLvl_eq_of_near`), so it is enough that `X` and `k + ρ_n x` have the same values for `s > S`.

* `NeckSystem.FormReads S η z`: the form `η` has on the neck `n`, for `s > S`, the values of `z`.
* `toBase_fillLvl_eq`: the values of `fillLvl` do not depend on the level.
* **`NeckSystem.ρ'_eq_fillLvl`**: if `η` is read as `fillLvl(p, X)`, then `ρ'_n η` has for `s > S` the values of `fillLvl(p, k)`.
* **`NeckSystem.readsOver_node`**, **`NeckSystem.neckEstimateOver_node`**: at a node, with `r_b(c) = (w_b(c), h_b(c))`, `w` the change of the value at the node.
* **`NeckSystem.readsOver_orbit`**, **`NeckSystem.neckEstimateOver_orbit`**: at an interface pair, for the section after the shear with the angle `ϑ`, with `r_b(c) = ((m, ϑ), h)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Filler
open SFT.Orbit

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The levels -/

section Levels

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The filled operator on the level `m` is the one on the level `0`.** -/
theorem toBase_fillLvl_eq (m : ℕ) (v : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (fillLvl N Dx Dy hℓ δ h0 hmono hβ m v h) = fillLvl N Dx Dy hℓ δ h0 hmono hβ 0 v ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m h) := by
  rw [fillLvl, map_add, (rhoOp ℓ δ h0.le hmono hβ (N.a v)).toBase_comm, toBase_crPair, (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).toBase_comm,
    (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v).toBase_comm, (N.fillOp hℓ δ h0.le hmono hβ v).toBase_comm]
  rfl

end Levels

/-! ## 2. The reading in a system of necks -/

namespace NeckSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))

/-- **The form `η` is read on the neck `n` as the element `z` of the pair space**, for `s > S`: `± L_b η(∂_s)` are the values of `z`, `L_b` the trivialization at the end `b`. -/
def FormReads (n : 𝒩) (S : ℝ) {m : ℕ} (η : (B.sp ℓ hℓ) m) (z : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0) : Prop :=
  ∀ (hk : 2 ≤ ℓ + 0) g, IsRep hk z g → ∀ b (y : ℝ × ℝ), S < y.1 →
    sgn b • ((𝒮.𝒯 n).T b).L (X.polar ((𝒮.𝓔 n).φ b) y) (B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) y) η (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) y))) = g b y

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ] (Nd : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The restriction of a form which is read as the filled operator.** `z` is the reading of the section, and `k` an element of the level `m` with the same values for `s > S`. -/
theorem ρ'_eq_fillLvl {n : 𝒩} (h0 : 0 < 𝒮.δ n 0) {S : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) {m : ℕ} {η : (B.sp ℓ hℓ) m} {p : P} (ha : ‖Nd.a p‖ < 1 / 4) (hR : Nd.a p ≠ 0 → S ≤ glLength (Nd.a p) / 2 - 3)
    {z : (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0} (hη : 𝒮.FormReads n S η (fillLvl Nd Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0 p z))
    {k : (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} (hz : NearAt S z ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m k))
    {hk : 2 ≤ ℓ + m} {u v : Bool → ℝ × ℝ → Orbit.Tgt ι} (hu : IsRep hk ((M n).ρ' m η) u) (hv : IsRep hk (fillLvl Nd Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ m p k) v) (b : Bool) {y : ℝ × ℝ} (hy : S < y.1) :
    u b y = v b y := by
  have hS0 : 0 ≤ S := by linarith [(𝒮.𝒯 n).one_le]
  have hk0 : 2 ≤ ℓ + 0 := hℓ
  obtain ⟨u', h1, h2⟩ := (M n).ρ'_spec m hk η
  obtain ⟨g, hg⟩ := exists_isRep_one hk0 (fillLvl Nd Dx Dy hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0 p z)
  have h3 := isRep_toBase hℓ hv (hk0 := hk0)
  rw [toBase_fillLvl_eq] at h3
  rw [hu.eq_on h1 b (hS0.trans_lt hy), h2 b y (hS0.trans_lt hy), (𝒮.𝒯 n).κ_one (hS.trans hy.le), mul_one, hη hk0 g hg b y hy]
  exact (hz.fillLvl Nd Dx Dy hℓ h0 (𝒮.hmono n) hβ ha hS0 hR).eq_rep hS0 hg h3 b hy

variable {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Ct' : Set V'} {e : V' →L[ℝ] ∀ n, V n} (he : ∀ b ∈ Ct', e b ∈ univ.pi Ct)
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {d : ℕ} {H : StableHamiltonian E Q d} {J : H.CompatibleJ} [DecidableEq ι] {n : 𝒩} {h0 : 0 < 𝒮.δ n 0}

/-- The gluing parameters at which the filled operator is local for `s > S`. -/
lemma eventually_local (S : ℝ) : ∀ᶠ a : ℂ in 𝓝 0, ‖a‖ < 1 / 4 ∧ (a ≠ 0 → S ≤ glLength a / 2 - 3) := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4), eventually_le_glLength (2 * S + 6)] with a h1 h2
  exact ⟨mem_ball_zero_iff.1 h1, fun h => by linarith [h2 h]⟩

/-! ## 3. Nodes -/

section Node

variable {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) (z₀ : ι → ℝ)

omit [Fintype 𝒩] in
/-- **The value at the node as a variable**: the base point `z₀` with the change `w` is the value `z₀ + w`. -/
theorem fillLvl_node_shift {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (m : ℕ) (a : ℂ) (w : ι → ℝ) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fillLvl (nodeVarNeck hJ z₀) (nodeVarData hJ z₀) (nodeVarData hJ z₀) hℓ δ h0 hmono hβ m (a, w) k =
      fillLvl (nodeVarNeck hJ 0) (nodeVarData hJ 0) (nodeVarData hJ 0) hℓ δ h0 hmono hβ m (a, z₀ + w) k := by
  have e1 : ∀ i j, entry (𝒥 (a, z₀ + w)) i j = entry (𝒥 (a, 0 + (z₀ + w))) i j := fun i j => by rw [zero_add]
  have e2 : ∀ _ : ℝ, z₀ + w = 0 + (z₀ + w) := fun _ => (zero_add _).symm
  apply fillLvl_congr
  case ha => rfl
  case x1 => exact fun _ => rfl
  case y1 => exact fun _ => rfl
  case x2 => exact e2
  case y2 => exact e2
  case a1 => exact fun i j _ => e1 i j
  case a2 => exact fun i j _ => e1 i j
  all_goals exact fun _ _ _ => rfl

variable {hβ M}

/-- **The reading at a node.** `f_b(c, x)` is read for `s > S` as the filled operator at the gluing parameter `a_b` and the value `z₀ + w_b(c)`, applied to `X_b(c, x)`, and `X_b(c, x)` has for `s > S` the values of
`k₀ + h_b(c) + ρ_n x`.  Then `f` is read as `nodeSection`, with `r_b(c) = (w_b(c), h_b(c))`. -/
theorem readsOver_node {b₀ : ↥Ct'} {α : V n → ℂ} (hα : Tendsto (fun b : ↥Ct' => α (e b n)) (𝓝 b₀) (𝓝 0)) {S σ : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) (hσ : S < σ + 3) {m : ℕ}
    (k₀ : (pairSc (ℓ + 1) (𝒮.δ n) h0.le (𝒮.hmono n) (Option ι)) m) {f : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {w : ↥Ct' → C → ι → ℝ} {h : ↥Ct' → C → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {Z : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0}
    (hf : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε →
      𝒮.FormReads n S (f b x) (fillLvl (nodeVarNeck hJ 0) (nodeVarData hJ 0) (nodeVarData hJ 0) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0 (α (e b n), z₀ + w b x.1) (Z b x)) ∧
        NearAt S (Z b x) ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m (k₀ + (h b x.1 + (M n).ρ m x.2)))) :
    𝒮.ReadsOver M (e := e) b₀ σ m n f (fun a => nodeSection hJ z₀ hℓ h0 (𝒮.hmono n) hβ m k₀ (α a)) fun b c => (w b c, h b c) := by
  obtain ⟨ε, hε, hf⟩ := hf
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hf, hα.eventually (eventually_local S)] with b h1 h2 x hx hk u v hu hv s y hy
  obtain ⟨h3, h4⟩ := h1 x hx
  have e1 : nodeSection hJ z₀ hℓ h0 (𝒮.hmono n) hβ m k₀ (α (e b n)) ((w b x.1, h b x.1) + (0, (M n).ρ m x.2)) =
      fillLvl (nodeVarNeck hJ 0) (nodeVarData hJ 0) (nodeVarData hJ 0) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ m (α (e b n), z₀ + w b x.1) (k₀ + (h b x.1 + (M n).ρ m x.2)) := by
    rw [← fillLvl_node_shift]
    simp only [nodeSection, Prod.mk_add_mk, add_zero]
  rw [e1] at hv
  exact 𝒮.ρ'_eq_fillLvl M _ _ _ hβ h0 hS h2.1 h2.2 h3 h4 hu hv s (hσ.trans_le hy)

variable {Ct L he}

/-- **The estimate at a node**, for `r_b(c)` with the estimate `Contracts`. -/
theorem neckEstimateOver_node [CompleteSpace C] (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥Ct'} (hb₀ : b₀.1 = 0) {α : V n → ℂ} (hα : Tendsto (fun b : ↥Ct' => α (e b n)) (𝓝 b₀) (𝓝 0))
    {k₀ : ∀ m, (pairSc (ℓ + 1) (𝒮.δ n) h0.le (𝒮.hmono n) (Option ι)) m} (hg : IsNeckSection J h0 (𝒮.hmono n) hℓ hβ (V n) (Ct n) (L n) (ι → ℝ) fun m a => nodeSection hJ z₀ hℓ h0 (𝒮.hmono n) hβ m (k₀ m) (α a))
    {S σ : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) (hσ : S < σ + 3) {m : ℕ} {f : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {w : ↥Ct' → C → ι → ℝ} {h : ↥Ct' → C → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {R : ↥Ct' → C →L[ℝ] (ι → ℝ) × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hr : Contracts (fun b c => (w b c, h b c)) R b₀) (hR : StrongAt R b₀) (hr0 : Tendsto (fun b => (w b 0, h b 0)) (𝓝 b₀) (𝓝 0))
    {Z : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0}
    (hf : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε →
      𝒮.FormReads n S (f b x) (fillLvl (nodeVarNeck hJ 0) (nodeVarData hJ 0) (nodeVarData hJ 0) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0 (α (e b n), z₀ + w b x.1) (Z b x)) ∧
        NearAt S (Z b x) ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m (k₀ m + (h b x.1 + (M n).ρ m x.2)))) :
    𝒮.NeckEstimateOver M Ct L he b₀ σ m n f :=
  𝒮.neckEstimateOver_of_readsOver M Ct L he hG hb₀ hg hr hR hr0 (𝒮.readsOver_node hJ z₀ hα hS hσ (k₀ m) hf)

end Node

/-! ## 4. Interface pairs -/

section Orbit

variable {Po : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι) {𝒥 : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (p₀ : Par4)
  {χ : 𝒩 → ℝ → ℝ} (hχ : ∀ n, IsNeckProfile (𝒮.𝒯 n).s₀ (χ n))
variable {hβ}

include hχ in
/-- **The reading at an interface pair.** `η_b(c, x)` is read for `s > S` as the filled operator at `v = (r, c^x, c^y) + (m, ϑ)`, `(m, ϑ) = w_b(c)`, applied to `Z_b(c, x)`, and `Z_b(c, x)` has for `s > S` the values of the sheared
element `Sh_ϑ(k₀ + h_b(c) + ρ_n x)`.  Then the form after the shear, `Sh_{-ϑ} η_b(c, x)`, is read as `orbSection`, with `r_b(c) = (w_b(c), h_b(c))`. -/
theorem readsOver_orbit {b₀ : ↥Ct'} {α : V n → ℝ × ℝ × ℝ} (hα : Tendsto (fun b : ↥Ct' => coreGl Po.T (cenPar p₀ (orbGl (α (e b n))))) (𝓝 b₀) (𝓝 0)) {S σ : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) (hσ : S < σ + 3) {m : ℕ}
    (k₀ : (pairSc (ℓ + 1) (𝒮.δ n) h0.le (𝒮.hmono n) (Option ι)) m) {η : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {w : ↥Ct' → C → ℝ × ℝ} {θ : ↥Ct' → C → 𝒩 → ℝ} (hθ : ∀ b c, θ b c n = (w b c).2) {h : ↥Ct' → C → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    {Z : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0}
    (hf : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε →
      𝒮.FormReads n S (η b x) (fillLvl (c₀.neck γ.2 hA (k_ne_zero Po) Po.T p₀) (c₀.dataAt γ.2 hA Po.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA Po.k (contDiff_phY Po.k p₀)) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0
          (orbGl (α (e b n)) + phaseDir (w b x.1).1 + (w b x.1).2 • dirϑ) (Z b x)) ∧
        NearAt S (Z b x) ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m (pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (w b x.1).2 m (k₀ + (h b x.1 + (M n).ρ m x.2))))) :
    𝒮.ReadsOver M (e := e) b₀ σ m n (fun b x => 𝒮.formShear M χ (-θ b x.1) m (η b x)) (fun a => orbSection Po hℓ h0 (𝒮.hmono n) hβ c₀ hA p₀ (χ n) m k₀ (orbGl (α a))) fun b c => (w b c, h b c) := by
  obtain ⟨ε, hε, hf⟩ := hf
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hf, hα.eventually (eventually_local S)] with b h1 h2 x hx hk u v hu hv s y hy
  obtain ⟨h3, h4⟩ := h1 x hx
  have hy0 : 0 < y.1 := by linarith [(𝒮.𝒯 n).one_le]
  -- the length of the neck does not depend on the phase and on the angle
  have e2 : ‖coreGl Po.T (cenPar p₀ (orbGl (α (e b n)) + phaseDir (w b x.1).1 + (w b x.1).2 • dirϑ))‖ = ‖coreGl Po.T (cenPar p₀ (orbGl (α (e b n))))‖ := by
    rw [coreGl_dir, a_add_phase, norm_mul, show -2 * Real.pi * Complex.I * ((w b x.1).2 : ℂ) = ((-2 * Real.pi * (w b x.1).2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e3 : ∀ a a' : ℂ, ‖a‖ = ‖a'‖ → glLength a = glLength a' := fun a a' h => by simp only [glLength, h]
  rw [𝒮.ρ'_formShear M hχ, Pi.neg_apply, hθ] at hu
  simp only [orbSection, Prod.mk_add_mk, add_zero] at hv
  obtain ⟨u₁, hu₁⟩ := exists_isRep_one hk ((M n).ρ' m (η b x))
  obtain ⟨v₁, hv₁⟩ := exists_isRep_one hk (fillLvl (c₀.neck γ.2 hA (k_ne_zero Po) Po.T p₀) (c₀.dataAt γ.2 hA Po.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA Po.k (contDiff_phY Po.k p₀)) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ m
    (orbGl (α (e b n)) + phaseDir (w b x.1).1 + (w b x.1).2 • dirϑ) (pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (w b x.1).2 m (k₀ + (h b x.1 + (M n).ρ m x.2))))
  have key := fun (b' : Bool) (y' : ℝ × ℝ) (hy' : S < y'.1) => 𝒮.ρ'_eq_fillLvl M (c₀.neck γ.2 hA (k_ne_zero Po) Po.T p₀) (c₀.dataAt γ.2 hA Po.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA Po.k (contDiff_phY Po.k p₀)) hβ h0 hS
    (e2.trans_lt h2.1) (fun ha => (h2.2 fun h' => ha (norm_eq_zero.1 (e2.trans (by rw [h', norm_zero])))).trans_eq (by rw [e3 _ _ e2.symm]; rfl)) h3 h4 hu₁ hv₁ b' hy'
  obtain ⟨u₂, a1, a2⟩ := isRep_pairShear (hχ n).prof hu₁ (-(w b x.1).2)
  obtain ⟨v₂, b1, b2⟩ := isRep_pairShear (hχ n).prof hv₁ (-(w b x.1).2)
  rw [hu.eq_on a1 s hy0, hv.eq_on b1 s hy0]
  have hy2 : S < y.1 := hσ.trans_le hy
  cases s
  · rw [(a2 y hy0).2, (b2 y hy0).2]
    exact key false _ hy2
  · rw [(a2 y hy0).1, (b2 y hy0).1]
    exact key true y hy2

variable {Ct L he}

include hχ in
/-- **The estimate at an interface pair** for the section after the shear. -/
theorem neckEstimateOver_orbit [CompleteSpace C] (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥Ct'} (hb₀ : b₀.1 = 0) {α : V n → ℝ × ℝ × ℝ} (hα : Tendsto (fun b : ↥Ct' => coreGl Po.T (cenPar p₀ (orbGl (α (e b n))))) (𝓝 b₀) (𝓝 0))
    {k₀ : ∀ m, (pairSc (ℓ + 1) (𝒮.δ n) h0.le (𝒮.hmono n) (Option ι)) m} (hg : IsNeckSection J h0 (𝒮.hmono n) hℓ hβ (V n) (Ct n) (L n) (ℝ × ℝ) fun m a => orbSection Po hℓ h0 (𝒮.hmono n) hβ c₀ hA p₀ (χ n) m (k₀ m) (orbGl (α a)))
    {S σ : ℝ} (hS : (𝒮.𝒯 n).s₀ + 2 ≤ S) (hσ : S < σ + 3) {m : ℕ} {η : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {w : ↥Ct' → C → ℝ × ℝ} {θ : ↥Ct' → C → 𝒩 → ℝ} (hθ : ∀ b c, θ b c n = (w b c).2) {h : ↥Ct' → C → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {R : ↥Ct' → C →L[ℝ] (ℝ × ℝ) × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hr : Contracts (fun b c => (w b c, h b c)) R b₀) (hR : StrongAt R b₀) (hr0 : Tendsto (fun b => (w b 0, h b 0)) (𝓝 b₀) (𝓝 0))
    {Z : ↥Ct' → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) 0}
    (hf : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε →
      𝒮.FormReads n S (η b x) (fillLvl (c₀.neck γ.2 hA (k_ne_zero Po) Po.T p₀) (c₀.dataAt γ.2 hA Po.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA Po.k (contDiff_phY Po.k p₀)) hℓ (𝒮.δ n) h0 (𝒮.hmono n) hβ 0
          (orbGl (α (e b n)) + phaseDir (w b x.1).1 + (w b x.1).2 • dirϑ) (Z b x)) ∧
        NearAt S (Z b x) ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)).toBase m (pairShear (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι) (χ n) (w b x.1).2 m (k₀ m + (h b x.1 + (M n).ρ m x.2))))) :
    𝒮.NeckEstimateOver M Ct L he b₀ σ m n fun b x => 𝒮.formShear M χ (-θ b x.1) m (η b x) :=
  𝒮.neckEstimateOver_of_readsOver M Ct L he hG hb₀ hg hr hR hr0 (𝒮.readsOver_orbit M c₀ hA p₀ hχ hα hS hσ (k₀ m) hθ hf)

end Orbit

end NeckSystem

end SFT
