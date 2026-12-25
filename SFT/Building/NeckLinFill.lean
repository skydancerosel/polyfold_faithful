import SFT.Building.NeckPatching
import SFT.Filler.NeckLocality
import SFT.Fredholm.NeckContracts

/-!
# The filled operators of a neck in the patching on the surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

* `neckEndVal`: the map `q(±t) + h₀` in the coordinates of the two ends.
* **`neckFamily_linFill`**: the operators `linFill` of a neck, at an orbit or at a node, have the properties `NeckOpFamily`, if the trivialization `𝒯` of the bundle has the data `J` of the neck and the map
  `V = q + h₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Filler SFT.Fredholm
open SFT.Orbit (CRData)

noncomputable section

namespace SFT

/-- An element and its image on the level `0` have the same values. -/
theorem isRep_toBase {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hℓ : 2 ≤ ℓ) {m : ℕ} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → Orbit.Tgt ι}
    {hk : 2 ≤ ℓ + m} (h : IsRep hk x f) {hk0 : 2 ≤ ℓ + 0} : IsRep hk0 ((pairSc ℓ δ h0 hmono (Option ι)).toBase m x) f := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (hk := by omega) (h.incl (hk := by omega))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The map without gluing in the coordinates of the two ends**: `(0, q^x(t)) + h₀^x(s, t)` and `(0, q^y(-t)) + h₀^y(-s, -t)`. -/
def neckEndVal (Dx Dy : CRData P ι) (f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι) (b : Bool) (y : ℝ × ℝ) : Orbit.Tgt ι :=
  if b then Dx.cylMap 0 0 0 y + f₀ true y else Dy.cylMap 0 0 0 (-y) + f₀ false y

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} (𝒯 : NeckTriv B A 𝓔 ι)
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {T : ℝ} (hC : IsCRNeck N Dx Dy T) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
  (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0) {f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι} {hk0 : 2 ≤ ℓ + 1 + 0} (hf₀ : IsRep hk0 h₀ f₀)
  (hJt : 𝒯.J₀ true = fun z => Dx.J (0, z)) (hJf : 𝒯.J₀ false = fun z => Dy.J (0, z)) (hV : ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 → 𝒯.V b y = neckEndVal Dx Dy f₀ b y)

include hf₀ hJt hJf hV in
/-- **The operator without gluing is given by `linAt`.** -/
theorem isLocal_linPairAt : 𝒯.IsLocal (linPairAt Dx Dy hℓ δ h0 hmono 0 hh) := fun m hk hk' k f g hf hg b y hy => by
  obtain ⟨w, hw⟩ := exists_isRep_one hk (hh m).choose
  have hw0 : ∀ b (q : ℝ × ℝ), 0 < q.1 → w b q = f₀ b q := fun b q hq => by
    have h2 := isRep_toBase (by omega) hw (hk0 := hk0)
    have h3 : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (hh m).choose = h₀ := (hh m).choose_spec
    rw [h3] at h2
    exact h2.eq_on hf₀ b hq
  obtain ⟨g1, g2⟩ := linPairAt_rep (Dx := Dx) (Dy := Dy) hℓ hh 0 hw hf hg hy
  cases b
  · have e : g false y = -SFT.Orbit.linAt (fun z => Dy.J (0, z)) (fun z => Dy.cylMap 0 0 0 (-z) + w false z) (f false) y := by
      rw [g2, ← linAt_neg]
      congr 1
      funext z; simp only [Pi.add_apply, neg_neg]
    refine ⟨fun h => ?_, fun hs => ?_⟩
    · rw [e, linAt_zero h, neg_zero]
    · rw [e, hJf, show sgn false = -1 by simp [sgn], neg_one_smul]
      congr 1
      refine linAt_congr ?_ EventuallyEq.rfl
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs), continuous_fst.continuousAt.eventually (lt_mem_nhds hy)] with q hq hq'
      rw [hV false q hq, hw0 false q hq']; rfl
  · refine ⟨fun h => ?_, fun hs => ?_⟩
    · rw [g1, linAt_zero h]
    · rw [g1, hJt, show sgn true = 1 by simp [sgn], one_smul]
      refine linAt_congr ?_ EventuallyEq.rfl
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs), continuous_fst.continuousAt.eventually (lt_mem_nhds hy)] with q hq hq'
      rw [hV true q hq, Pi.add_apply, hw0 true q hq']; rfl

include hC ha hf₀ hJt hJf hV in
/-- **The filled operators of a neck have the properties `NeckOpFamily`**, if they have uniform local parametrices. -/
theorem neckFamily_linFill (hpar : ∀ m, ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
      Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linFill N Dx Dy hℓ δ h0 hmono hβ hh v) ⟨0, h1⟩ m (fun _ => c) fun _ => c')) :
    NeckOpFamily 𝒯 (⟨0, h1⟩ : ↥(N.D ∩ N.C)) fun v => linFill N Dx Dy hℓ δ h0 hmono hβ hh v where
  isLocal := fun m hk hk' k f g hf hg => isLocal_linPairAt 𝒯 hℓ h0 hmono hh hf₀ hJt hJf hV m hk hk' k f g hf (by
    rw [← linFill_zero_eq hC hℓ δ h0 hmono hβ hh h1 ha m]; exact hg)
  par m := by obtain ⟨σ₀, -, h⟩ := hpar m; exact ⟨σ₀, h⟩
  small_left m φ s₁ _ hφ θ hθ := tendsto_mulOp_linFill hC hℓ δ h0 hmono hβ hh hφ h1 ha hθ
  small_right m φ s₁ hs hφ θ hθ := tendsto_linFill_mulOp hC hℓ δ h0 hmono hβ hh hφ h1 ha hs hθ
  strongly m := strongly_linFill N Dx Dy hℓ δ h0 hmono hβ hh ⟨0, h1⟩ m

end SFT
