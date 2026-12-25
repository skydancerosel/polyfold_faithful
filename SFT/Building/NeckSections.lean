import SFT.Building.NodeEstimate
import SFT.Building.BuildingShear

/-!
# The filled sections on the necks of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3, and *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11.

A neck of a building lies at a periodic orbit or at a node.  In both cases there are the gluing parameters `b`, the family of operators `L(b)`, further variables `c'`, and the filled section `g_b(c', x)`:

* orbit: `b = (r, c^x, c^y)`, `r ≥ 0`; the variables are the phase and the angle `(m, ϑ)`; `g` is the filled section after the shear (`orbSection`);
* node: `b = a ∈ ℂ`; the variable is the change `w ∈ ℝ^ι` of the value at the node (`nodeSection`).

* `IsNeckSection`: these two cases.  It names the map `g` on every level.
* `IsNeckSection.isGluingNeck`, **`IsGluingNeck.exists_isNeckSection`**: the necks are those of `IsGluingNeck`, and each of them has such a `g`.
* **`IsNeckSection.neckSection`**: the estimate `NeckSection` in both cases, on every level, for all weights.
* `NeckSystem.ReadsAs`: on the neck `n` the map `f_b(c, x)` is `g_{b_n}(r c + (0, ρ_n x))` for `s ≥ σ + 3`.
* **`NeckSystem.neckEstimate_of_isNeckSection`**: then `f` satisfies `NeckEstimate`.  `NeckSystem.readsAs_example`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The two cases -/

section Cases

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The filled sections on the necks**, over the gluing parameters: at a periodic orbit after the shear, with the variables `(m, ϑ)`, and at a node, with the value at the node as a variable. The data are those of
`IsGluingNeck`. -/
inductive IsNeckSection [T2Space Q] {ι : Type} [Fintype ι] [DecidableEq ι] (J : H.CompatibleJ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (_ : Set V) (_ : V → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)))
      (C' : Type) [NormedAddCommGroup C'] [NormedSpace ℝ C'] (_ : ∀ m, V → C' × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m → (pairSc ℓ δ h0.le hmono (Option ι)) m), Prop
  | orbit {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι)
      {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
      {χ : ℝ → ℝ} (hχ : IsShearProfile χ) {R : ℝ} (hR : ∀ s ≤ -R, χ s = 1) :
      IsNeckSection J h0 hmono hℓ hβ (ℝ × ℝ × ℝ) {b | 0 ≤ b.1}
        (fun b => linGlued (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh (orbGl b))
        (ℝ × ℝ) fun m b => orbSection P hℓ h0 hmono hβ c₀ hA p₀ χ m (hh m).choose (orbGl b)
  | node {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {q₀ : Q} (hq : q₀ ∈ κ.source)
      (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q) (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4)
      {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
      IsNeckSection J h0 hmono hℓ hβ ℂ univ
        (fun a => linGlued (Node.neck hJ (contDiff_const (c := κ q₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := κ q₀))) (Node.crData hJ (contDiff_const (c := κ q₀)))
          hℓ δ h0 hmono hβ hh a)
        (ι → ℝ) fun m a => nodeSection hJ (κ q₀) hℓ h0 hmono hβ m (hh m).choose a

variable [T2Space Q] {ι : Type} [Fintype ι] [DecidableEq ι] {J : H.CompatibleJ} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ct : Set V} {L : V → ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι))}

/-- The necks are those of `IsGluingNeck`. -/
theorem IsNeckSection.isGluingNeck {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] {g : ∀ m, V → C' × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m → (pairSc ℓ δ h0.le hmono (Option ι)) m}
    (h : IsNeckSection J h0 hmono hℓ hβ V Ct L C' g) : IsGluingNeck J h0 hmono hℓ hβ V Ct L := by
  cases h with
  | orbit hP hγ c₀ hA hE p₀ hh hχ hR => exact .orbit hP hγ c₀ hA hE p₀ hh
  | node hJ hκ hq hc hg4 hh => exact .node hJ hκ hq hc hg4 hh

/-- **Every neck of `IsGluingNeck` has a filled section with variables.** -/
theorem IsGluingNeck.exists_isNeckSection (h : IsGluingNeck J h0 hmono hℓ hβ V Ct L) :
    ∃ (C' : Type) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C') (g : ∀ m, V → C' × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m → (pairSc ℓ δ h0.le hmono (Option ι)) m),
      FiniteDimensional ℝ C' ∧ IsNeckSection J h0 hmono hℓ hβ V Ct L C' g := by
  cases h with
  | orbit hP hγ c₀ hA hE p₀ hh =>
    exact ⟨_, _, _, _, inferInstance, .orbit hP hγ c₀ hA hE p₀ hh (isShearProfile_cutoff hβ 0) (R := 1) fun s hs => hβ.one_of_le _ (by linarith)⟩
  | node hJ hκ hq hc hg4 hh => exact ⟨_, _, _, _, inferInstance, .node hJ hκ hq hc hg4 hh⟩

/-- **The estimate on a neck in both cases**, on every level. -/
theorem IsNeckSection.neckSection {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] {g : ∀ m, V → C' × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m → (pairSc ℓ δ h0.le hmono (Option ι)) m}
    (h : IsNeckSection J h0 hmono hℓ hβ V Ct L C' g) (hz : (0 : V) ∈ Ct) (m : ℕ) : NeckSection Ct hz L m fun b => g m b := by
  cases h with
  | orbit hP hγ c₀ hA hE p₀ hh hχ hR => exact neckSection_orbit hℓ h0 hmono hβ hP hγ c₀ hA hE p₀ hh hχ hR m
  | node hJ hκ hq hc hg4 hh => exact neckSection_node hJ _ hℓ h0 hmono hβ hg4 hh m

end Cases

/-! ## 2. In a system of necks -/

namespace NeckSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))
  {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The reading on the neck `n`**: for `b` near `b₀` and `(c, x)` near `0`, and for `s ≥ σ + 3` on both half cylinders, `ρ'_n f_b(c, x)` is `g_{b_n}(r c + (0, ρ_n x))`. The equality is one of continuous
representatives. By `NeckMaps.ρ'_spec` the left hand side is `± κ` times the value of the form `f_b(c, x)` on `∂_s` in the trivialization, and `κ(s) = 1` for large `s`. -/
def ReadsAs (b₀ : ↥(univ.pi Ct)) (σ : ℝ) (m : ℕ) (n : 𝒩) (f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    (g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) (r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) : Prop :=
  ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ (hk : 2 ≤ ℓ + m) u v, IsRep hk ((M n).ρ' m (f b x)) u →
    IsRep hk (g (b.1 n) (r x.1 + (0, (M n).ρ m x.2))) v → ∀ s (y : ℝ × ℝ), σ + 3 ≤ y.1 → u s y = v s y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {N : ℕ} {H : StableHamiltonian E Q N} {J : H.CompatibleJ} [DecidableEq ι] {β : ℝ → ℝ} {hβ : IsCutoff β} {n : 𝒩} {h0 : 0 < 𝒮.δ n 0}
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))

/-- **The hypothesis `NeckEstimate` of `exists_constFamily`**, at an orbit and at a node, for a map which is read on the neck `n` as the filled section. -/
theorem neckEstimate_of_isNeckSection (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) {σ : ℝ} {m : ℕ} {f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] {g : ∀ m, V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hg : IsNeckSection J h0 (𝒮.hmono n) hℓ hβ (V n) (Ct n) (L n) C' g) (r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) (e : 𝒮.ReadsAs M Ct b₀ σ m n f (g m) r) :
    𝒮.NeckEstimate M Ct L b₀ σ m n f :=
  𝒮.neckEstimate_of_section M Ct L hG hb₀ (hg.neckSection hG.zero_mem m) r e

/-- **Example**: the map `f_b(c, x) = η'_n g_{b_n}(r c + (0, ρ_n x))` is read as `g`. -/
theorem readsAs_example (b₀ : ↥(univ.pi Ct)) {σ : ℝ} (hσ : (𝒮.𝒯 n).s₀ ≤ σ) (m : ℕ) {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    (g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) (r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) :
    𝒮.ReadsAs M Ct b₀ σ m n (fun b x => (M n).η' m (g (b.1 n) (r x.1 + (0, (M n).ρ m x.2)))) g r := by
  refine ⟨1, one_pos, Eventually.of_forall fun b x _ hk u v hu hv s y hy => ?_⟩
  have h1 := isMulOp_ρη' (M n) m hk _ _ hv
  have h3 := (𝒮.𝒯 n).one_le
  rw [hu.eq_on h1 s (show 0 < y.1 by linarith)]
  beta_reduce
  rw [𝒮.κ_sq n y.1 (by linarith), one_smul]

end NeckSystem

end SFT
