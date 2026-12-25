import SFT.Building.NeckSections

/-!
# Readings on the necks with variables which depend smoothly on the constants

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11; *Applications of Polyfold Theory I*, §4.3.

The phase, the angle, the value at a node and the change of the centre on a neck need not depend linearly on the constants `c`.  It is enough that they are given by maps `r_b(c)`, `r_b(0) → 0`, which have the estimate `Contracts` with a strongly continuous family
(for a map which does not depend on `b`: strictly differentiable at `0`).

* **`Contracts.comp_contracts`**: the estimate for a composition.
* **`NeckSection.comp_vars`**: if `g` satisfies `NeckSection`, so does `(c, x) ↦ g_b(r_b(c) + (0, x))`.
* `NeckSystem.ReadsWith`: the reading as `g_{b_n}(r_b(c) + (0, ρ_n x))`; `ReadsAs.readsWith`: the linear case.
* **`NeckSystem.neckEstimate_of_readsWith`**: then `f` satisfies `NeckEstimate`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT.Fredholm

/-- **The estimate for a composition** `f_p(r_p(k))`, with the family `T_p R_p`. -/
theorem Contracts.comp_contracts {P V V' W : Type*} [TopologicalSpace P] [FirstCountableTopology P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V] [CompleteSpace V'] [NormedAddCommGroup W] [NormedSpace ℝ W] {p₀ : P}
    {f : P → V' → W} {T : P → V' →L[ℝ] W} {r : P → V → V'} {R : P → V →L[ℝ] V'} (hf : Contracts f T p₀) (hT : StrongAt T p₀) (hr : Contracts r R p₀) (hR : StrongAt R p₀) (h0 : Tendsto (fun p => r p 0) (𝓝 p₀) (𝓝 0)) :
    Contracts (fun p k => f p (r p k)) (fun p => (T p).comp (R p)) p₀ := fun ε hε => by
  obtain ⟨A, hA, a1⟩ := hT.exists_bound
  obtain ⟨B, hB, b1⟩ := hR.exists_bound
  obtain ⟨r₁, hr₁, c1⟩ := hf (ε / (2 * (B + 1))) (by positivity)
  obtain ⟨r₂, hr₂, c2⟩ := hr (min 1 (ε / (2 * A))) (by positivity)
  refine ⟨min r₂ (r₁ / (2 * (B + 1))), by positivity, ?_⟩
  filter_upwards [a1, b1, c1, c2, h0.eventually (Metric.ball_mem_nhds 0 (half_pos hr₁))] with p a1 b1 c1 c2 d1 k k' hk hk'
  have e1 : ∀ k k' : V, ‖k‖ < r₂ → ‖k'‖ < r₂ → ‖r p k - r p k'‖ ≤ (B + 1) * ‖k - k'‖ := fun k k' h h' => by
    have h1 := (c2 k k' h h').trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    have h2 := ((R p).le_opNorm (k - k')).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
    calc ‖r p k - r p k'‖ = ‖(r p k - r p k' - R p (k - k')) + R p (k - k')‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have e2 : ∀ k : V, ‖k‖ < min r₂ (r₁ / (2 * (B + 1))) → ‖r p k‖ < r₁ := fun k h => by
    have h1 := e1 k 0 (h.trans_le (min_le_left _ _)) (by rwa [norm_zero])
    rw [sub_zero] at h1
    have h2 := h.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : ‖r p 0‖ < r₁ / 2 := mem_ball_zero_iff.1 d1
    have h4 : ‖r p k‖ ≤ ‖r p k - r p 0‖ + ‖r p 0‖ := by simpa using norm_add_le (r p k - r p 0) (r p 0)
    linarith
  have hk2 := hk.trans_le (min_le_left _ _)
  have hk2' := hk'.trans_le (min_le_left _ _)
  have g1 := (c1 _ _ (e2 k hk) (e2 k' hk')).trans (mul_le_mul_of_nonneg_left (e1 k k' hk2 hk2') (by positivity))
  have g2 := ((T p).le_opNorm (r p k - r p k' - R p (k - k'))).trans (mul_le_mul a1 ((c2 k k' hk2 hk2').trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) (norm_nonneg _) hA.le)
  have g3 : ε / (2 * (B + 1)) * ((B + 1) * ‖k - k'‖) = ε / 2 * ‖k - k'‖ := by field_simp
  have g4 : A * (ε / (2 * A) * ‖k - k'‖) = ε / 2 * ‖k - k'‖ := by field_simp
  have g5 : f p (r p k) - f p (r p k') - (T p).comp (R p) (k - k') = (f p (r p k) - f p (r p k') - T p (r p k - r p k')) + T p (r p k - r p k' - R p (k - k')) := by
    rw [map_sub (T p) (r p k - r p k'), ContinuousLinearMap.comp_apply]; abel
  rw [g5]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Variables which are given by maps `r_p(c)`**, in a product. -/
theorem Contracts.comp_vars {P C C' X Y : Type*} [TopologicalSpace P] [FirstCountableTopology P] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p₀ : P} {g : P → C' × X → Y} {K : P → C' →L[ℝ] Y} {L : P → X →L[ℝ] Y} (hK : StrongAt K p₀) (hL : StrongAt L p₀) (hg : Contracts g (fun p => (K p).coprod (L p)) p₀) {r : P → C → C' × X} {R : P → C →L[ℝ] C' × X}
    (hr : Contracts r R p₀) (hR : StrongAt R p₀) (h1 : Tendsto (fun p => r p 0) (𝓝 p₀) (𝓝 0)) :
    StrongAt (fun p => ((K p).coprod (L p)).comp (R p)) p₀ ∧ Contracts (fun p (x : C × X) => g p (r p x.1 + (0, x.2))) (fun p => (((K p).coprod (L p)).comp (R p)).coprod (L p)) p₀ := by
  have hT : StrongAt (fun p => (K p).coprod (L p)) p₀ := by
    have h := (hK.comp (StrongAt.const (ContinuousLinearMap.fst ℝ C' X))).add (hL.comp (StrongAt.const (ContinuousLinearMap.snd ℝ C' X)))
    intro z
    exact (h z).congr (Eventually.of_forall fun _ => rfl)
  have s0 : Contracts (fun _ : P => ⇑((ContinuousLinearMap.inr ℝ C' X).comp (ContinuousLinearMap.snd ℝ C X))) (fun _ => (ContinuousLinearMap.inr ℝ C' X).comp (ContinuousLinearMap.snd ℝ C X)) p₀ :=
    contracts_const_iff.2 (ContinuousLinearMap.hasStrictFDerivAt _)
  have s1 := (hr.comp (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.fst ℝ C X)).add s0
  have s2 : StrongAt (fun p => (ContinuousLinearMap.id ℝ (C' × X)).comp ((R p).comp (ContinuousLinearMap.fst ℝ C X)) + (ContinuousLinearMap.inr ℝ C' X).comp (ContinuousLinearMap.snd ℝ C X)) p₀ :=
    ((StrongAt.const _).comp (hR.comp (StrongAt.const _))).add (StrongAt.const _)
  have s3 := hg.comp_contracts hT s1 s2 (by simpa only [Prod.mk_zero_zero, add_zero, Prod.snd_zero, Prod.fst_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_zero] using h1)
  refine ⟨hT.comp hR, ?_⟩
  have e : (fun p => (((K p).coprod (L p)).comp (R p)).coprod (L p)) = fun p => ((K p).coprod (L p)).comp ((ContinuousLinearMap.id ℝ (C' × X)).comp ((R p).comp (ContinuousLinearMap.fst ℝ C X)) + (ContinuousLinearMap.inr ℝ C' X).comp (ContinuousLinearMap.snd ℝ C X)) :=
    funext fun p => ContinuousLinearMap.ext fun x => by
      change (K p) (R p x.1).1 + (L p) (R p x.1).2 + L p x.2 = K p ((R p x.1).1 + 0) + L p ((R p x.1).2 + x.2)
      rw [add_zero, map_add, add_assoc]
  rw [e]
  exact s3

end SFT.Fredholm

namespace SFT

section Section

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {V : Type} [NormedAddCommGroup V] {Ct : Set V} {hz : (0 : V) ∈ Ct} {L : V → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} {m : ℕ}
  {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] {g : ↥Ct → C' × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m → (pairSc ℓ δ h0 hmono (Option ι)) m} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]

/-- **Variables which depend on the constants by maps `r_b`.** -/
theorem NeckSection.comp_vars (h : NeckSection Ct hz L m g) (hL : StrongAt (fun b : ↥Ct => L b m) ⟨0, hz⟩) {r : ↥Ct → C → C' × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m} {R : ↥Ct → C →L[ℝ] C' × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m}
    (hr : Contracts r R ⟨0, hz⟩) (hR : StrongAt R ⟨0, hz⟩) (h1 : Tendsto (fun b => r b 0) (𝓝 ⟨0, hz⟩) (𝓝 0)) : NeckSection Ct hz L m fun b (x : C × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) => g b (r b x.1 + (0, x.2)) := by
  obtain ⟨K, hK, hc⟩ := h
  exact ⟨_, Contracts.comp_vars hK hL hc hr hR h1⟩

end Section

/-! ## 2. The reading -/

namespace NeckSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ} (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))
  {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The reading on the neck `n` with variables `r_b(c)`**: for `b` near `b₀`, `(c, x)` near `0` and `s ≥ σ + 3`, `ρ'_n f_b(c, x)` is `g_{b_n}(r_{b_n}(c) + (0, ρ_n x))`. The maps `r_b : C → C' × X_m` need not be linear. -/
def ReadsWith (b₀ : ↥(univ.pi Ct)) (σ : ℝ) (m : ℕ) (n : 𝒩) (f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    (g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) (r : ↥(Ct n) → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) : Prop :=
  ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ (hk : 2 ≤ ℓ + m) u v, IsRep hk ((M n).ρ' m (f b x)) u →
    IsRep hk (g (b.1 n) (r ⟨b.1 n, b.2 n (mem_univ n)⟩ x.1 + (0, (M n).ρ m x.2))) v → ∀ s (y : ℝ × ℝ), σ + 3 ≤ y.1 → u s y = v s y

/-- The linear case. -/
lemma ReadsAs.readsWith {b₀ : ↥(univ.pi Ct)} {σ : ℝ} {m : ℕ} {n : 𝒩} {f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    {g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} (h : 𝒮.ReadsAs M Ct b₀ σ m n f g r) :
    𝒮.ReadsWith M Ct b₀ σ m n f g fun _ => r := h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {N : ℕ} {H : StableHamiltonian E Q N} {J : H.CompatibleJ} [DecidableEq ι] {β : ℝ → ℝ} {hβ : IsCutoff β} {n : 𝒩} {h0 : 0 < 𝒮.δ n 0}
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))

/-- **The hypothesis `NeckEstimate` of `exists_constFamily`** from the reading with variables `r_b(c)`, where `r_b(0) → 0` and `r` has the estimate `Contracts` with a strongly continuous family. -/
theorem neckEstimate_of_readsWith [CompleteSpace C] (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) {σ : ℝ} {m : ℕ} {f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] {g : ∀ m, V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hg : IsNeckSection J h0 (𝒮.hmono n) hℓ hβ (V n) (Ct n) (L n) C' g) {r : ↥(Ct n) → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {R : ↥(Ct n) → C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hr : Contracts r R ⟨0, hG.zero_mem⟩) (hR : StrongAt R ⟨0, hG.zero_mem⟩) (hr0 : Tendsto (fun b => r b 0) (𝓝 ⟨0, hG.zero_mem⟩) (𝓝 0)) (e : 𝒮.ReadsWith M Ct b₀ σ m n f (g m) r) :
    𝒮.NeckEstimate M Ct L b₀ σ m n f := by
  obtain ⟨σ₀, hσ₀⟩ := hG.family
  obtain ⟨O, -, hO, h1⟩ := hσ₀ σ₀ le_rfl
  have hL : StrongAt (fun b : ↥(Ct n) => L n b m) ⟨0, hG.zero_mem⟩ := fun z => (h1 ⟨0, hG.zero_mem⟩ hO).strongly m z
  refine 𝒮.neckEstimate_of_section M Ct L hG hb₀ ((hg.neckSection hG.zero_mem m).comp_vars hL hr hR hr0) (ContinuousLinearMap.inl ℝ C _) ?_
  obtain ⟨ε, hε, h⟩ := e
  refine ⟨ε, hε, h.mono fun b hb x hx hk u v hu hv => hb x hx hk u v hu ?_⟩
  simpa using hv

end NeckSystem

end SFT
