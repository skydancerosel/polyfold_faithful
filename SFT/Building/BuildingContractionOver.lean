import SFT.Building.CoreEstimate
import SFT.Building.NeckVariables

/-!
# The estimate on the whole surface over a space of gluing parameters, from the values of the forms

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.21 and §18.3.

In a building all necks of one interface have the same parameter `r`.  So the gluing parameters form a partial quadrant `C̃'` in a space `V'` with a linear map `e` into the product of the parameters of the necks.  `exists_constFamily` is extended to this case, and its hypotheses on the levels
and on the derivative are replaced by conditions on the values of the forms.

* `Necks.Cuts.comap`; `NeckSystem.NeckEstimateOver`, `NeckSystem.ReadsOver`, **`NeckSystem.neckEstimateOver_of_readsOver`**: the reading on a neck over `C̃'`.
* **`Necks.hasStrictFDerivAt`**: the estimates on the core and on the necks imply that `f_{b₀}` is strictly differentiable at the centre.
* `incl_eq_of_ev`, `hasFDerivAt_of_ev`: the levels fit together if the values of the forms do not depend on the level; a derivative is determined by the derivatives of the values.
* **`NeckSystem.exists_constFamilyOver`**: the estimate on every level with one sc-operator on the constants, over `C̃'`.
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

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {E F : ScBanach} {𝒩 : Type*} [Fintype 𝒩] {H : Necks P E F 𝒩} {p₀ : P} {m : ℕ}

/-- The cut-off operators over another space of parameters. -/
def Necks.Cuts.comap (Q : H.Cuts p₀ m) {θ : P' → P} {q₀ : P'} (hθ : ContinuousAt θ q₀) (h0 : θ q₀ = p₀) : (H.comap θ).Cuts q₀ m where
  χ := Q.χ
  c' := Q.c'
  sum := Q.sum
  res := Q.res
  small n := by
    subst h0
    exact (Q.small n).comp hθ.tendsto

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The form on a neck over another space of parameters. -/
def NeckForm.comap {n : 𝒩} {c' : H.Y n m →L[ℝ] H.Y n m} {f : P → C × E m → F m} {C' : Type*} [NormedAddCommGroup C'] [NormedSpace ℝ C'] (N : NeckForm H p₀ m n c' f C') {θ : P' → P} {q₀ : P'} (hθ : ContinuousAt θ q₀) (h0 : θ q₀ = p₀) :
    NeckForm (H.comap θ) q₀ m n c' (fun q => f (θ q)) C' where
  g q := N.g (θ q)
  K q := N.K (θ q)
  Z' := N.Z'
  r := N.r
  eq := by
    obtain ⟨ε, hε, h⟩ := N.eq
    subst h0
    exact ⟨ε, hε, hθ.eventually h⟩
  contracts := N.contracts.comap (show Tendsto θ (𝓝 q₀) (𝓝 p₀) from h0 ▸ hθ)
  strong_K := N.strong_K.comap hθ h0
  strong_L := N.strong_L.comap hθ h0

/-- **Without gluing the map is strictly differentiable at the centre**, if it satisfies the estimates on the core and on the necks. -/
theorem Necks.hasStrictFDerivAt (Q : H.Cuts p₀ m) {f : P → C × E m → F m} {T : P → C × E m →L[ℝ] F m} (hcore : Contracts (fun p x => Q.χ (f p x)) T p₀) {C' : 𝒩 → Type*} [∀ n, NormedAddCommGroup (C' n)] [∀ n, NormedSpace ℝ (C' n)]
    (N : ∀ n, NeckForm H p₀ m n (Q.c' n) f (C' n)) : ∃ S : C × E m →L[ℝ] F m, HasStrictFDerivAt (f p₀) S 0 := by
  let R : ∀ n, C × E m →L[ℝ] C' n × H.X n m := fun n => ((N n).r).coprod ((ContinuousLinearMap.inr ℝ (C' n) (H.X n m)).comp (H.ρ n m))
  have h1 : ∀ n, Contracts (fun p x => H.η' n m (Q.c' n (H.ρ' n m (f p x)))) (fun p => ((H.η' n m).comp (Q.c' n)).comp ((((N n).K p).coprod (H.L n p m + (N n).Z')).comp (R n))) p₀ := fun n => by
    refine ((N n).contracts.comp ((H.η' n m).comp (Q.c' n)) (R n)).congr_near ?_
    obtain ⟨ε, hε, h⟩ := (N n).eq
    exact ⟨ε, hε, h.mono fun p hp x hx => congrArg (H.η' n m) (hp x hx)⟩
  have h2 := hcore.add (Contracts.sum Finset.univ fun n _ => h1 n)
  simp only [Q.sum] at h2
  exact ⟨_, contracts_const_iff.1 h2.at_self⟩

end SFT.Fredholm

namespace SFT

open EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. Conditions on the values -/

/-- **The levels fit together** if the values of the forms do. -/
lemma incl_eq_of_ev {m : ℕ} {w : (B.sp ℓ hℓ) (m + 1)} {w' : (B.sp ℓ hℓ) m} (h : ∀ y ∉ W.pts, B.ev hℓ (m + 1) y w = B.ev hℓ m y w') : (B.sp ℓ hℓ).incl m w = w' := by
  refine EndBundle.ev_inj (B := B) fun y => ?_
  by_cases hy : y ∈ W.pts
  · rw [(B.ev_mem_forms _).1.zero y hy, (B.ev_mem_forms _).1.zero y hy]
  · rw [← h y hy, ← B.ev_base (m := m), ← B.ev_base (m := m + 1), ScScale.toBase_succ]

/-- **The derivative of a map with values in the forms** is determined by the derivatives of the values. -/
theorem hasFDerivAt_of_ev {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → (B.sp ℓ hℓ) m} {T : E →L[ℝ] (B.sp ℓ hℓ) m} (hf : DifferentiableAt ℝ f 0)
    (h : ∀ x, ∀ y ∉ W.pts, HasDerivAt (fun t : ℝ => B.ev hℓ m y (f (t • x))) (B.ev hℓ m y (T x)) 0) : HasFDerivAt f T 0 := by
  have e : fderiv ℝ f 0 = T := ContinuousLinearMap.ext fun x => EndBundle.ev_inj (B := B) fun y => by
    by_cases hy : y ∈ W.pts
    · rw [(B.ev_mem_forms _).1.zero y hy, (B.ev_mem_forms _).1.zero y hy]
    · have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
      have h2 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • x) := by rw [zero_smul]; exact hf.hasFDerivAt
      exact ((B.ev hℓ m y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.comp_hasDerivAt (0 : ℝ) h1)).unique (h x y hy)
  exact e ▸ hf.hasFDerivAt

namespace NeckSystem

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι) {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n))
  {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι))) {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Ct' : Set V'} {e : V' →L[ℝ] ∀ n, V n} (he : ∀ b ∈ Ct', e b ∈ univ.pi Ct)

/-- The map `C̃' → ∏ C̃_n` of the parameters. -/
def baseMap (he : ∀ b ∈ Ct', e b ∈ univ.pi Ct) (b : ↥Ct') : ↥(univ.pi Ct) := ⟨e b, he b b.2⟩

omit [Fintype 𝒩] in
lemma continuous_baseMap : Continuous (baseMap Ct he) := (e.continuous.comp continuous_subtype_val).subtype_mk _

/-! ## 2. The estimate on a neck -/

/-- **The form of the map on the neck `n`** over the parameters `b ∈ C̃'`. -/
def NeckEstimateOver (b₀ : ↥Ct') (σ : ℝ) (m : ℕ) (n : 𝒩) (f : ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) : Prop :=
  ∀ c' : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m →L[ℝ] (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m, IsCutOp σ c' →
    ∃ (C' : Type) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C'), Nonempty (NeckForm ((𝒮.necksOn M Ct L).comap (baseMap Ct he)) b₀ m n c' f C')

/-- **The reading on the neck `n`** over the parameters `b ∈ C̃'`: for `b` near `b₀`, `(c, x)` near `0` and `s ≥ σ + 3`, `ρ'_n f_b(c, x)` is `g_{e(b)_n}(r_b(c) + (0, ρ_n x))`. -/
def ReadsOver (b₀ : ↥Ct') (σ : ℝ) (m : ℕ) (n : 𝒩) (f : ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    (g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) (r : ↥Ct' → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) : Prop :=
  ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ (hk : 2 ≤ ℓ + m) u v, IsRep hk ((M n).ρ' m (f b x)) u →
    IsRep hk (g (e b n) (r b x.1 + (0, (M n).ρ m x.2))) v → ∀ s (y : ℝ × ℝ), σ + 3 ≤ y.1 → u s y = v s y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {N : ℕ} {H : StableHamiltonian E Q N} {J : H.CompatibleJ} [DecidableEq ι] {β : ℝ → ℝ} {hβ : IsCutoff β} {n : 𝒩} {h0 : 0 < 𝒮.δ n 0}

/-- **The estimate on a neck from the reading**, at an orbit and at a node; the maps `r_b` need not be linear. -/
theorem neckEstimateOver_of_readsOver [CompleteSpace C] (hG : GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) {b₀ : ↥Ct'} (hb₀ : b₀.1 = 0) {σ : ℝ} {m : ℕ} {f : ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] {g : ∀ m, V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hg : IsNeckSection J h0 (𝒮.hmono n) hℓ hβ (V n) (Ct n) (L n) C' g) {r : ↥Ct' → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {R : ↥Ct' → C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (hr : Contracts r R b₀) (hR : StrongAt R b₀) (hr0 : Tendsto (fun b => r b 0) (𝓝 b₀) (𝓝 0)) (h : 𝒮.ReadsOver M (e := e) b₀ σ m n f (g m) r) :
    𝒮.NeckEstimateOver M Ct L he b₀ σ m n f := fun c' hc' => by
  obtain ⟨σ₀, hσ₀⟩ := hG.family
  obtain ⟨O, -, hO, h1⟩ := hσ₀ σ₀ le_rfl
  have hL : StrongAt (fun b : ↥(Ct n) => L n b m) ⟨0, hG.zero_mem⟩ := fun z => (h1 ⟨0, hG.zero_mem⟩ hO).strongly m z
  let θ : ↥Ct' → ↥(Ct n) := fun b => ⟨e b n, he b b.2 n (mem_univ n)⟩
  have hθ : ContinuousAt θ b₀ := (((continuous_apply n).comp (e.continuous.comp continuous_subtype_val)).subtype_mk _).continuousAt
  have hθ0 : θ b₀ = ⟨0, hG.zero_mem⟩ := Subtype.ext (by change e b₀.1 n = 0; rw [hb₀, map_zero]; rfl)
  have ht : Tendsto θ (𝓝 b₀) (𝓝 ⟨0, hG.zero_mem⟩) := by rw [← hθ0]; exact hθ
  obtain ⟨K, hK, hc⟩ := hg.neckSection hG.zero_mem m
  obtain ⟨k1, k2⟩ := Contracts.comp_vars (hK.comap hθ hθ0) (hL.comap hθ hθ0) (hc.comap ht) hr hR hr0
  have hk : 2 ≤ ℓ + m := by omega
  refine ⟨C, inferInstance, inferInstance, ⟨⟨fun b (x : C × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m) => g m (e b n) (r b x.1 + (0, x.2)), _, 0, ContinuousLinearMap.inl ℝ C _, ?_, ?_, k1, hL.comap hθ hθ0⟩⟩⟩
  · obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, h.mono fun b hb x hx => ?_⟩
    have e1 : (ContinuousLinearMap.inl ℝ C ((pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m)) x.1 + (0, (M n).ρ m x.2) = (x.1, (M n).ρ m x.2) := Prod.ext (add_zero _) (zero_add _)
    change c' ((M n).ρ' m (f b x)) = c' (g m (e b n) (r b ((ContinuousLinearMap.inl ℝ C _) x.1 + (0, (M n).ρ m x.2)).1 + (0, ((ContinuousLinearMap.inl ℝ C _) x.1 + (0, (M n).ρ m x.2)).2)))
    rw [e1]
    obtain ⟨u, hu⟩ := exists_isRep_one hk ((M n).ρ' m (f b x))
    obtain ⟨v, hv⟩ := exists_isRep_one hk (g m (e b n) (r b x.1 + (0, (M n).ρ m x.2)))
    refine (hc' hk _ _ hu).unique (hc' hk _ _ hv) fun s y _ => ?_
    rcases le_or_gt (σ + 3) y.1 with h1 | h1
    · rw [hb x hx hk u v hu hv s y h1]
    · rw [cutAt_zero (by linarith), zero_smul, zero_smul]
  · simp only [add_zero]
    exact k2

omit [Fintype 𝒩] in
lemma baseMap_zero {b₀ : ↥Ct'} {b₁ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) (hb₁ : b₁.1 = 0) : baseMap Ct he b₀ = b₁ := Subtype.ext (by change e b₀.1 = b₁.1; rw [hb₀, hb₁, map_zero])

variable {M Ct L} in
/-- The form on a neck over `∏ C̃_n` gives the form over `C̃'`. -/
theorem NeckEstimate.over {b₀ : ↥Ct'} {b₁ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) (hb₁ : b₁.1 = 0) {σ : ℝ} {m : ℕ} {n : 𝒩} {f : ↥(univ.pi Ct) → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} (h : 𝒮.NeckEstimate M Ct L b₁ σ m n f) :
    𝒮.NeckEstimateOver M Ct L he b₀ σ m n fun b => f (baseMap Ct he b) := fun c' hc' => by
  obtain ⟨C', i1, i2, ⟨N⟩⟩ := h c' hc'
  exact ⟨C', i1, i2, ⟨N.comap (continuous_baseMap Ct he).continuousAt (baseMap_zero Ct he hb₀ hb₁)⟩⟩

variable {M Ct} in
/-- The reading over `∏ C̃_n` gives the reading over `C̃'`. -/
theorem ReadsWith.over {b₀ : ↥Ct'} {b₁ : ↥(univ.pi Ct)} (hb₀ : b₀.1 = 0) (hb₁ : b₁.1 = 0) {σ : ℝ} {m : ℕ} {n : 𝒩} {f : ↥(univ.pi Ct) → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    {g : V n → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {r : ↥(Ct n) → C → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    (h : 𝒮.ReadsWith M Ct b₁ σ m n f g r) : 𝒮.ReadsOver M (e := e) b₀ σ m n (fun b => f (baseMap Ct he b)) g fun b => r ⟨e b n, he b b.2 n (mem_univ n)⟩ := by
  obtain ⟨ε, hε, h⟩ := h
  have ht : Tendsto (baseMap Ct he) (𝓝 b₀) (𝓝 b₁) := baseMap_zero Ct he hb₀ hb₁ ▸ (continuous_baseMap Ct he).continuousAt
  exact ⟨ε, hε, ht.eventually h⟩

/-! ## 3. The whole surface -/

variable [FiniteDimensional ℝ C] [FiniteDimensional ℝ V'] {Ct L}

/-- **The estimate for the whole surface, on every level, over the parameters `C̃'`.**  The maps `f^m_b(c, x)` on the levels satisfy: the values at `b₀` do not depend on the level, for `x = 0` and small `c`; the values of `x ↦ f_{b₀}(0, x)` have at `0` the derivative `D + Z` in every direction;
the estimate holds on the core; on every neck `f` has the form `NeckEstimateOver`.  Then there is one sc-operator `k` on `C` such that `f` has on every level the estimate `Contracts` with the family `S_b(c, x) = T_b x + Z x + k c`, `T_b = (𝒮.necks M L).op D 0 (e b)`, and `S` is a family as in
`IsConstFamily`. -/
theorem exists_constFamilyOver (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) (hCt' : IsPartialQuadrant (ScBanach.const V') Ct') (D : ScOperator (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ))
    (Z : ScPlus (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)) (b₀ : ↥Ct') (hb₀ : b₀.1 = 0) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ f : ∀ m, ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m,
      (∀ m, ∃ ε > 0, ∀ c : C, ‖c‖ < ε → ∀ y ∉ W.pts, B.ev hℓ (m + 1) y (f (m + 1) b₀ (c, 0)) = B.ev hℓ m y (f m b₀ (c, 0))) →
      (∀ m x, ∀ y ∉ W.pts, HasDerivAt (fun t : ℝ => B.ev hℓ m y (f m b₀ (0, t • x))) (B.ev hℓ m y (D m x + Z.toScOperator m x)) 0) →
      (∀ m, 𝒮.CoreEstimate hB b₀ σ m (f m)) → (∀ m n, 𝒮.NeckEstimateOver M Ct L he b₀ σ m n (f m)) →
      ∃ k : ScOperator (ScBanach.const C) (B.sp ℓ hℓ), IsConstFamily Ct' (fun b => (𝒮.necks M L).op D 0 (e b)) (fun b => constZ ((𝒮.necks M L).op D 0 (e b)) Z k) ∧
        ∀ m, Contracts (f m) (fun b => constZ ((𝒮.necks M L).op D 0 (e b.1)) Z k m) b₀ := by
  obtain ⟨b₀, hb⟩ := b₀
  obtain rfl : b₀ = 0 := hb₀
  choose σ₁ hσ₁ using fun n => (hG n).family
  obtain ⟨σ₂, hσ₂⟩ := Finite.exists_le σ₁
  obtain ⟨σ₃, hσ₃⟩ := Finite.exists_le fun n => (𝒮.𝒯 n).s₀
  refine ⟨max 0 (max σ₂ σ₃), fun σ hσ f hcomp hD hcore hneck => ?_⟩
  have hσ0 : 0 ≤ σ := (le_max_left _ _).trans hσ
  have hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (⟨0, (hG n).zero_mem⟩ : ↥(Ct n)) (fun b : ↥(Ct n) => L n b) (L n 0) σ := fun n => by
    obtain ⟨O, -, h1, h2⟩ := hσ₁ n σ ((hσ₂ n).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hσ)))
    exact h2 _ h1
  have hθ0 : baseMap Ct he ⟨0, hb⟩ = ⟨0, fun n _ => (hG n).zero_mem⟩ := Subtype.ext (map_zero e)
  have h1 : ∀ m, ∃ K : ↥Ct' → C →L[ℝ] (B.sp ℓ hℓ) m, StrongAt K ⟨0, hb⟩ ∧ Contracts (f m) (fun b => (K b).coprod ((𝒮.necks M L).op D 0 (e b.1) m + Z.toScOperator m)) ⟨0, hb⟩ := fun m => by
    obtain ⟨Q₀, q1, q2⟩ := 𝒮.exists_cuts M Ct L hσ0 (fun n => (hσ₃ n).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hσ))) (fun n => (hG n).zero_mem) hL m
    let Q := Q₀.comap (continuous_baseMap Ct he).continuousAt hθ0
    obtain ⟨K₀, A₀, a1, a2⟩ := hcore m Q.χ q1
    choose C' i1 i2 N using fun n => hneck m n (Q.c' n) (q2 n)
    obtain ⟨T, hT⟩ := Necks.hasStrictFDerivAt Q a2 fun n => (N n).some
    have hd : DifferentiableAt ℝ (fun x => f m ⟨0, hb⟩ (0, x)) 0 := by
      have h2 : HasFDerivAt (fun x : (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m => ((0 : C), x)) (ContinuousLinearMap.inr ℝ C _) 0 :=
        (ContinuousLinearMap.inr ℝ C ((EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)).hasFDerivAt
      exact (HasFDerivAt.comp (g := f m ⟨0, hb⟩) 0 hT.hasFDerivAt h2).differentiableAt
    have hD' : HasFDerivAt (fun x => f m ⟨0, hb⟩ (0, x)) (D m + Z.toScOperator m) 0 := hasFDerivAt_of_ev hd (hD m)
    have h3 := Necks.contracts (D := D) Q hD' a1 a2 fun n => (N n).some
    have e1 : ∀ b : ↥Ct', ((𝒮.necksOn M Ct L).comap (baseMap Ct he)).op D ⟨0, hb⟩ b = (𝒮.necks M L).op D 0 (e b.1) := fun b => by
      change (𝒮.necks M L).op D (e 0) (e b.1) = _
      rw [map_zero]
    simp only [e1] at h3
    exact h3
  obtain ⟨k, hk⟩ := exists_constants (fun m => by
    obtain ⟨ε, hε, h⟩ := hcomp m
    exact ⟨ε, hε, fun c hc => incl_eq_of_ev (h c hc)⟩) h1
  choose O hO hO0 hs using fun n => (hG n).smooth
  have hO' : IsOpen (univ.pi O) := isOpen_set_pi finite_univ fun n _ => hO n
  refine ⟨k, isConstFamily_constZ hCt' (hO'.preimage e.continuous) (by rw [mem_preimage, map_zero]; exact fun n _ => hO0 n) (isScSmooth_comp_fst hO' (Necks.isScSmooth_op (𝒮.necks M L) D (fun _ _ => rfl) hO hs) e) Z k, fun m => ?_⟩
  simp only [constZ_eq]
  exact hk m

/-- **Example**: the maps `f_b(c, x) = k c + ∑_n η'_n L_n(e(b)_n) ρ_n x`, with `D = ∑_n η'_n L_n(0) ρ_n` and `Z = 0`, satisfy all hypotheses of `exists_constFamilyOver` for all large `σ`. -/
theorem exists_constFamilyOver_example (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) (k : ScOperator (ScBanach.const C) (B.sp ℓ hℓ)) (b₀ : ↥Ct') (hb₀ : b₀.1 = 0) :
    ∃ (σ₀ : ℝ) (D : ScOperator (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)) (Z : ScPlus (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)), ∀ σ, σ₀ ≤ σ →
      ∃ f : ∀ m, ↥Ct' → C × (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m, (∀ m b x, f m b x = k m x.1 + ∑ n, (M n).η' m (L n (e b.1 n) m ((M n).ρ m x.2))) ∧
      (∀ m, ∃ ε > 0, ∀ c : C, ‖c‖ < ε → ∀ y ∉ W.pts, B.ev hℓ (m + 1) y (f (m + 1) b₀ (c, 0)) = B.ev hℓ m y (f m b₀ (c, 0))) ∧
      (∀ m x, ∀ y ∉ W.pts, HasDerivAt (fun t : ℝ => B.ev hℓ m y (f m b₀ (0, t • x))) (B.ev hℓ m y (D m x + Z.toScOperator m x)) 0) ∧
      (∀ m, 𝒮.CoreEstimate hB b₀ σ m (f m)) ∧ ∀ m n, 𝒮.NeckEstimateOver M Ct L he b₀ σ m n (f m) := by
  let b₁ : ↥(univ.pi Ct) := ⟨0, fun n _ => (hG n).zero_mem⟩
  have hb : baseMap Ct he b₀ = b₁ := baseMap_zero Ct he hb₀ rfl
  obtain ⟨σ₀, D, h⟩ := 𝒮.exists_constFamily_example M hG k b₁ rfl
  refine ⟨σ₀, D, ⟨fun _ => 0, fun _ _ => by simp⟩, fun σ hσ => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h σ hσ
  refine ⟨fun m b => f m (baseMap Ct he b), fun m b x => h1 m _ x, fun m => ?_, fun m x y _ => ?_, fun m χ hχ => ?_, fun m n => (h5 m n).over 𝒮 he hb₀ rfl⟩
  · obtain ⟨ε, hε, h⟩ := h2 m
    refine ⟨ε, hε, fun c hc y _ => ?_⟩
    simp only [hb]
    rw [← h c hc, ← B.ev_base (m := m), ← B.ev_base (m := m + 1), ScScale.toBase_succ]
  · simp only [hb]
    have a1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
    have a2 : HasFDerivAt (fun x => f m b₁ (0, x)) (D m + (0 : _ →L[ℝ] _)) ((0 : ℝ) • x) := by rw [zero_smul]; exact h3 m
    have a3 : (D m + (0 : (EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m)) x = D m x + (B.sp ℓ hℓ).incl m 0 := by rw [map_zero, add_zero, add_zero]
    have a4 := HasFDerivAt.comp_hasDerivAt (l := fun x => f m b₁ (0, x)) (f := fun t : ℝ => t • x) (0 : ℝ) a2 a1
    rw [a3] at a4
    exact (B.ev hℓ m y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a4
  · obtain ⟨K₀, A₀, a1, a2⟩ := h4 m χ hχ
    exact ⟨fun b => K₀ (baseMap Ct he b), A₀, a1.comap (continuous_baseMap Ct he).continuousAt hb, a2.comap (show Tendsto (baseMap Ct he) (𝓝 b₀) (𝓝 b₁) from hb ▸ (continuous_baseMap Ct he).continuousAt)⟩

end NeckSystem

end SFT
