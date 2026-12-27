import SFT.Building.PiecesNearLocal

/-!
# Orbit cylinders satisfy the hypotheses of the convergence theorems

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8.  The argument is ours.

* **`orbit_end_conv`**: the orbit cylinders `(±T s + c_i, γ(±k t + m_i))` with converging constants satisfy all hypotheses of `exists_end_of_holomorphic`, and the theorem applies to them.
* **`orbit_neck_conv`**: glued orbit cylinders for an arbitrary sequence `r_i ≥ 0`, `r_i → 0`, with converging constants satisfy all hypotheses of `exists_neck_of_holomorphic`, and the theorem applies to them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ} {ι : Type*} {l : Filter ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **Orbit cylinders as ends.** -/
theorem orbit_end_conv (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ)
    (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hd : IsAdmissibleWeight J P (δ 0)) (h2 : δ 0 < 2 * Real.pi) (b : Bool) {c m : ι → ℝ} {c₀ m₀ : ℝ}
    (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) :
    ∃ (c' m' : ι → ℝ) (h : ι → (posSc N δ h0 hmono) 0), Tendsto c' l (𝓝 c₀) ∧ Tendsto m' l (𝓝 m₀) ∧ Tendsto h l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c i) (m i) p = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c' i) (m' i) p + evP (h i) p := by
  have z : ∀ p, evP (0 : (posSc N δ h0 hmono) 0) p = 0 := fun p => by
    obtain ⟨C, hC⟩ := (halfEv_pos N δ h0 hmono l).bound
    exact norm_le_zero_iff.1 ((hC 0 p).trans_eq (by rw [norm_zero, mul_zero]))
  obtain ⟨loc, B, -, hB⟩ := end_hypotheses (J := J) (P := P) (γ := γ) hΦ b (h0 := h0) (hmono := hmono) (w := fun i => stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c i) (m i)) hc hm (h := fun _ => 0) tendsto_const_nhds
    (.of_forall fun i p _ => by rw [z, add_zero]) (ℓ₀ := 0) (a := fun i p => sgn b * P.T * p.1 + c i) (u := fun i p => γ.1 ((sgn b * P.k * p.2 + m i : ℝ) : S1))
    (.of_forall fun i => ⟨isJCyl_orbit hP hγ b _ _ _, fun p _ => Prod.ext rfl (by
      change Φ (γ.1 _) = Φ (γ.1 _)
      cases b <;> simp [sgnK, sgn])⟩)
  obtain ⟨ρ, hρ, key⟩ := exists_end_of_holomorphic (J := J) hn hP hγ hΦ hemb himm hd h2 b B
  obtain ⟨S₀, hS⟩ := hB ρ hρ
  exact key (halfEv_pos N δ h0 hmono l) hS loc

/-- **Glued orbit cylinders as necks.** -/
theorem orbit_neck_conv (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ)
    (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} (hoT : o.T = P.T) (hok : o.k = P.k) (hd : IsAdmissibleWeight J P (o.δ 0)) (h2 : o.δ 0 < 2 * Real.pi)
    {r : ι → ℝ} {P' : ι → W4} {P₀ : W4} (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP' : Tendsto P' l (𝓝 P₀)) :
    ∃ (vx vy : ι → ℂ → Tgt N) (P'' : ι → W4) (h : ι → (WeightedOrbit.sc o) 0), (∀ᶠ i in l, IsIfaceVal β o (Φ ∘ γ.1) (r i) (P' i) 0 (vx i) (vy i)) ∧ Tendsto P'' l (𝓝 P₀) ∧ Tendsto h l (𝓝 0) ∧
      ∀ᶠ i in l, IsIfaceVal β o (Φ ∘ γ.1) (r i) (P'' i) (h i) (vx i) (vy i) := by
  obtain ⟨vx, vy, a, a', u, u', h1, h3, h4, h5⟩ := exists_orbit_neck (J := J) hP hγ hΦ hβ hoT hok hr hP' 0
  obtain ⟨⟨B, -, hB⟩, k1, k2, k3, k4, k5, k6⟩ := neck_hypotheses (J := J) hΦ hemb hβ hoT hok hr0 hr hP' (h := fun _ => 0) tendsto_const_nhds h1 (.of_forall fun i _ => h3 i) (ℓ₀ := 0)
    (.of_forall fun i => ⟨(h4 i).1, fun p _ _ => (h4 i).2 p⟩) (.of_forall fun i _ => ⟨(h5 i).1, fun p _ => (h5 i).2 p⟩)
  obtain ⟨ρ, hρ, key⟩ := exists_neck_of_holomorphic (J := J) hn hP hγ hΦ hemb himm hβ hoT hok hd h2 B
  obtain ⟨S₀, k7, k8⟩ := hB ρ hρ
  obtain ⟨P'', h, q1, q2, q3⟩ := key hr0 hr k1 k2 k7 k8 k3 k4 k5 k6
  exact ⟨vx, vy, P'', h, h1, q1, q2, q3.mono fun i h => h.1⟩

end SFT
