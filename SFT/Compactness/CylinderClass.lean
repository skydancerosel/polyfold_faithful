import SFT.Compactness.OneClass
import SFT.Compactness.SmallAreaLoops

/-!
# Decay on cylinders of small area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.7, with 5.5, 5.6 and 5.14, and 10.2.3.

Let all loops of a holomorphic cylinder over `(S₀, R - S₀)` or `(S₀, ∞)` be near periodic orbits or points, and let the gradient be bounded.  Then the cylinder differs from one trivial cylinder or from one point by at most `M e^{-μ d}`, where `d` is the distance from the ends.  The
constants do not depend on the cylinder and on its length.  The asymptotics at a puncture, the removal of singularities and the long cylinders of small area are cases of this statement.

* `DecaysBoth`: the difference of two maps decays from both ends.
* **`exists_class_decay`**: the statement above.
* `exists_cylOm_le`, **`DecaysBoth.cylOm_le`**: hence the density of `u^*ω` decays from both ends.
* `exists_class_decay_area`: the decay of the map and of the area, with common constants.
* **`exists_small_area_decay`**: the same from the bound of the gradient and small area in each window, by `exists_loops_near`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {N : ℕ}

/-! ## 1. Decay from both ends -/

/-- **The difference `F - G` decays from both ends** of `(S, R - S)`, with the rate `μ` and the constant `M`, resp. from the end of `(S, ∞)` if the cylinder is not finite.  From each end the decay holds up to beyond the middle. -/
structure DecaysBoth (S M μ : ℝ) (fin : Prop) (R : ℝ) (F G : ℝ × ℝ → Tgt N) : Prop where
  left : DecaysOn S M μ fin R fun p => F p - G p
  right : fin → ∀ ϑ : ℝ, DecaysOn S M μ fin R fun z => F (R - z.1, ϑ - z.2) - G (R - z.1, ϑ - z.2)

theorem _root_.SFT.DecaysOn.mono_const {S S' M M' μ : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N} (h : DecaysOn S M μ b R f) (hS : S ≤ S') (hM : M ≤ M') : DecaysOn S' M' μ b R f where
  smooth := h.smooth.mono fun _ hp => ⟨hS.trans_lt hp.1, hp.2⟩
  periodic := fun s t h1 h2 => h.periodic s t (hS.trans_lt h1) h2
  bound := fun j hj p h1 h2 => (h.bound j hj p (hS.trans_lt h1) h2).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)

theorem DecaysBoth.mono {S S' M M' μ : ℝ} {fin : Prop} {R : ℝ} {F G : ℝ × ℝ → Tgt N} (h : DecaysBoth S M μ fin R F G) (hS : S ≤ S') (hM : M ≤ M') : DecaysBoth S' M' μ fin R F G :=
  ⟨h.left.mono_const hS hM, fun hf ϑ => (h.right hf ϑ).mono_const hS hM⟩

/-- A map does not differ from itself; so trivial cylinders and constant maps satisfy `DecaysBoth` with the constant `0`. -/
theorem DecaysBoth.refl (S μ : ℝ) (fin : Prop) (R : ℝ) (F : ℝ × ℝ → Tgt N) : DecaysBoth S 0 μ fin R F F := by
  have h0 : DecaysOn S 0 μ fin R fun _ => (0 : Tgt N) := ⟨contDiffOn_const, fun _ _ _ _ => rfl, fun j _ p _ _ => by simp [iteratedFDeriv_fun_zero]⟩
  exact ⟨by simpa only [sub_self] using h0, fun _ ϑ => by simpa only [sub_self] using h0⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N}

/-! ## 2. The class and the decay -/

/-- **Decay on cylinders all of whose loops are near orbits or points**, [BEHWZ], Proposition 5.7 and 10.2.3.  Let `B` be a bound for the gradient and for the periods, `δ` weights at the periodic orbits, and `μ₀ < 2π`.  There are `ρ`, `L`, rates `μ(P, ±) > δ(P)`, and constants `M(S₀)` such that:
a holomorphic cylinder over `(S₀, R - S₀)` or `(S₀, ∞)` with gradient at most `B`, all of whose loops are `ρ`-near an orbit or a point, differs from one trivial cylinder over one periodic orbit, or from one point of `ℝ × Q`, by at most `M e^{-μ d}`, with three derivatives, from both ends. -/
theorem exists_class_decay (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (B : ℝ) :
    ∃ (ρ L : ℝ) (μ : orbits H → Bool → ℝ), 0 < ρ ∧ 0 < L ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ ∀ S₀ : ℝ, ∃ M, 0 ≤ M ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L + 4 ≤ R) →
      IsJCyl J (cylI S₀ (cylTop fin S₀ R)) a u → (∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ B) →
      (∀ s ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R), LoopNearOrbit H Φ a u B ρ s ∨ LoopNearPoint Φ a u ρ s) →
        (∃ P : orbits H, P.1.T ≤ B ∧ ∃ (b : Bool) (c m : ℝ), DecaysBoth (S₀ + L) M (μ P b) fin R (fun p => ((a p, Φ (u p)) : Tgt N)) (stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) c m)) ∨
        ∃ (c : ℝ) (q : Q), DecaysBoth (S₀ + L) M μ₀ fin R (fun p => ((a p, Φ (u p)) : Tgt N)) fun _ => (c, Φ q) := by
  classical
  have hc := hΦ.contMDiff.continuous
  obtain ⟨ρ₀, hρ₀, one⟩ := exists_one_class (H := H) hN hc hΦ.injective B
  obtain ⟨ρ₁, L₁, hρ₁, hL₁, pt⟩ := exists_decaysOn_of_small_gradient J hΦ h0 h2
  have orb := fun (P : orbits H) (b : Bool) => exists_decaysOn_of_cyl (J := J) hn P.2 (rep_mem P.1) hΦ.contMDiff hΦ.isClosedEmbedding.isEmbedding hΦ.injective_mfderiv (δ.admissible P) (δ.lt _) b B
  choose μ hμ ρ₂ hρ₂ orb using orb
  have hfin : ({P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool)).Finite := (finite_orbits_le hN B).prod finite_univ
  have e1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioc 0 ρ₀ := Ioc_mem_nhdsGT hρ₀
  have e2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioc 0 ρ₁ := Ioc_mem_nhdsGT hρ₁
  have e3 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ x ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool), ρ ∈ Ioc 0 (ρ₂ x.1 x.2) := (eventually_all_finite hfin).2 fun x _ => Ioc_mem_nhdsGT (hρ₂ x.1 x.2)
  obtain ⟨ρ, ⟨hρa, hρb⟩, hρc⟩ := ((e1.and e2).and e3).exists
  refine ⟨ρ, max L₁ 4, μ, hρa.1, lt_max_of_lt_left hL₁, hμ, fun S₀ => ?_⟩
  obtain ⟨M₁, hM₁, pt⟩ := pt S₀
  have orb := fun P b => orb P b S₀
  choose M₂ hM₂ orb using orb
  have hM : ∀ x ∈ hfin.toFinset, M₂ x.1 x.2 ≤ ∑ x ∈ hfin.toFinset, M₂ x.1 x.2 := fun x hx => Finset.single_le_sum (f := fun x : orbits H × Bool => M₂ x.1 x.2) (fun x _ => hM₂ x.1 x.2) hx
  have hM0 : 0 ≤ ∑ x ∈ hfin.toFinset, M₂ x.1 x.2 := Finset.sum_nonneg fun x _ => hM₂ x.1 x.2
  refine ⟨M₁ + ∑ x ∈ hfin.toFinset, M₂ x.1 x.2, add_nonneg hM₁ hM0, fun a u fin R hR hu hg hcl => ?_⟩
  have hop : IsOpen (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R)) := isOpen_cylI _ _
  have hpre : IsPreconnected (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R)) := by
    refine OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩
    rw [mem_cylI_top] at hx hy ⊢
    exact ⟨hx.1.trans_le hz.1, fun hf => hz.2.trans_lt (hy.2 hf)⟩
  have hd : ∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), DifferentiableAt ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p := fun p hp =>
    ((hu.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hu.smooth_u).contDiffOn).contDiffAt ((hop.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  have hL1 := le_max_left L₁ 4
  have hL2 := le_max_right L₁ 4
  rcases one ρ hρa.2 a u _ hop hpre hd hg hcl with ⟨P, hP, hT, b, hb⟩ | hb
  · have hx : ((⟨P, hP⟩, b) : orbits H × Bool) ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool) := ⟨hT, mem_univ _⟩
    obtain ⟨c, m, h1, h3⟩ := orb ⟨P, hP⟩ b a u fin R (fun hf => by linarith [hR hf]) ⟨hu, hg, fun s hs => by
      obtain ⟨c, hc⟩ := hb _ (rep_mem P) s hs
      exact ⟨c, fun t => (hc t).trans (hρc _ hx).2⟩⟩
    exact Or.inl ⟨⟨P, hP⟩, hT, b, c, m, DecaysBoth.mono ⟨h1, h3⟩ (by linarith) ((hM _ (hfin.mem_toFinset.2 hx)).trans (le_add_of_nonneg_left hM₁))⟩
  · obtain ⟨c, q, h1, h3⟩ := pt a u fin R (fun hf => by linarith [hR hf]) hu fun p hp => (hb p.1 hp p.2).2.trans hρb.2
    exact Or.inr ⟨c, q, DecaysBoth.mono ⟨h1, h3⟩ (by linarith) (le_add_of_nonneg_right hM0)⟩

/-! ## 3. The area -/

/-- **`|ω(u_s, u_t)| ≤ K |∂_s(Φ ∘ u)| |∂_t(Φ ∘ u)|`**, with a constant which depends on `ω` and `Φ` only. -/
theorem exists_cylOm_le (H : StableHamiltonian E Q n) (hΦ : IsProperEmbedding E Φ) : ∃ K, 0 ≤ K ∧ ∀ (u : ℝ × ℝ → Q) (p : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p →
    |cylOm H u p| ≤ K * (‖fderiv ℝ (fun p => Φ (u p)) p (1, 0)‖ * ‖fderiv ℝ (fun p => Φ (u p)) p (0, 1)‖) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, le_rfl, fun u p => (hQ.false (u p)).elim⟩
  obtain ⟨O, π, hO, b1, b2, b3⟩ := exists_open_retraction hΦ
  have hc : Continuous fun q : Q => twoL (RN N) (pullV π H.om (Φ q)) := continuous_iff_continuousAt.2 fun q =>
    (twoL (RN N)).continuous.continuousAt.comp (ContinuousAt.comp (g := pullV π H.om) (contDiffAt_pullV H.smooth_om (b3.contMDiffAt (hO.mem_nhds (b1 q)))).continuousAt hΦ.contMDiff.continuous.continuousAt)
  obtain ⟨K, hK⟩ := (isCompact_range hc.norm).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun u p hu => ?_⟩
  have h3 : HasFDerivAt (fun p => Φ (u p)) ((dEmb (V := RN N) E Φ (u p)).comp (dPl u p)) p :=
    hasMFDerivAt_iff_hasFDerivAt.1 (((hΦ.contMDiff (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hu.hasMFDerivAt)
  have hinv : ∀ q (v : E), (mfderiv 𝓘(ℝ, RN N) 𝓘(ℝ, E) π (Φ q) : RN N →L[ℝ] E) (dEmb (V := RN N) E Φ q v) = v := fun q v => by
    have b4 := ((b3.contMDiffAt (hO.mem_nhds (b1 q))).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hΦ.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt
    have b5 : π ∘ Φ = id := funext b2
    rw [b5] at b4
    exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b4 (hasMFDerivAt_id q))
  have h1 : cylOm H u p = twoL (RN N) (pullV π H.om (Φ (u p))) (fderiv ℝ (fun p => Φ (u p)) p (1, 0)) (fderiv ℝ (fun p => Φ (u p)) p (0, 1)) := by
    rw [h3.fderiv]
    refine Eq.trans ?_ (twoL_apply _ _ _).symm
    refine Eq.trans ?_ (pullV_two _ _ _ _ _).symm
    rw [b2]
    exact (congrArg₂ (fun x y : E => H.om (u p) ![x, y]) (hinv (u p) _) (hinv (u p) _)).symm
  rw [h1, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK ⟨u p, rfl⟩).trans (le_max_left _ _)) (by positivity)

/-- A map to `ℝ × V` whose second component does not depend on `s`. -/
theorem snd_fderiv_eq_zero {G : ℝ × ℝ → Tgt N} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ G p) (h : ∀ s t s', (G (s, t)).2 = (G (s', t)).2) : (fderiv ℝ G p (1, 0)).2 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => G (s, p.2)) (fderiv ℝ G p (1, 0)) p.1 := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun s : ℝ => (s, p.2)) p.1 hd.hasFDerivAt ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 : HasDerivAt (fun s : ℝ => (G (s, p.2)).2) (fderiv ℝ G p (1, 0)).2 p.1 := (ContinuousLinearMap.snd ℝ ℝ (RN N)).hasFDerivAt.comp_hasDerivAt p.1 h1
  have h3 : (fun s : ℝ => (G (s, p.2)).2) = fun _ => (G (p.1, p.2)).2 := funext fun s => h _ _ _
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const p.1 _)

/-- **The density of the area decays from both ends**: let `(a, u)` differ from `G` as in `DecaysBoth`, where the second component of `G` does not depend on `s`, as for trivial cylinders and points, and let `B` be a bound for the gradient. -/
theorem DecaysBoth.cylOm_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ (u : ℝ × ℝ → Q) (p : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p → |cylOm H u p| ≤ K * (‖fderiv ℝ (fun p => Φ (u p)) p (1, 0)‖ * ‖fderiv ℝ (fun p => Φ (u p)) p (0, 1)‖))
    {S M μ : ℝ} {fin : Prop} {R B : ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {G : ℝ × ℝ → Tgt N} (h : DecaysBoth S M μ fin R (fun p => ((a p, Φ (u p)) : Tgt N)) G) (hG : Differentiable ℝ G) (hG' : ∀ s t s', (G (s, t)).2 = (G (s', t)).2)
    {p : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) (hF : DifferentiableAt ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p) (hB : ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ B) :
    (S < p.1 → (fin → p.1 < R / 2 + 2) → |cylOm H u p| ≤ K * (M * B) * Real.exp (-(μ * p.1))) ∧ (fin → S < R - p.1 → R - p.1 < R / 2 + 2 → |cylOm H u p| ≤ K * (M * B) * Real.exp (-(μ * (R - p.1)))) := by
  set F : ℝ × ℝ → Tgt N := fun p => (a p, Φ (u p)) with hFd
  have e1 : ∀ v, fderiv ℝ (fun p => Φ (u p)) p v = (fderiv ℝ F p v).2 := fun v => by
    have h1 : HasFDerivAt (fun p => Φ (u p)) ((ContinuousLinearMap.snd ℝ ℝ (RN N)).comp (fderiv ℝ F p)) p := (ContinuousLinearMap.snd ℝ ℝ (RN N)).hasFDerivAt.comp p hF.hasFDerivAt
    rw [h1.fderiv]; rfl
  have e2 : (fderiv ℝ F p (1, 0)).2 = (fderiv ℝ (fun p => F p - G p) p (1, 0)).2 := by
    rw [fderiv_fun_sub hF (hG p), _root_.sub_apply, Prod.snd_sub, snd_fderiv_eq_zero (hG p) hG', sub_zero]
  have hv : ∀ (L : ℝ × ℝ →L[ℝ] Tgt N) (v : ℝ × ℝ), ‖v‖ ≤ 1 → ‖(L v).2‖ ≤ ‖L‖ := fun L v hv => (norm_snd_le _).trans ((L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  -- the bound from a bound of the remainder
  have key : ∀ e : ℝ, ‖iteratedFDeriv ℝ 1 (fun p => F p - G p) p‖ ≤ M * e → |cylOm H u p| ≤ K * (M * B) * e := fun e he => by
    rw [norm_iteratedFDeriv_one] at he
    have h1 : ‖fderiv ℝ (fun p => Φ (u p)) p (1, 0)‖ ≤ M * e := by rw [e1, e2]; exact (hv _ _ (by simp [Prod.norm_mk])).trans he
    have h2 : ‖fderiv ℝ (fun p => Φ (u p)) p (0, 1)‖ ≤ B := by rw [e1]; exact (hv _ _ (by simp [Prod.norm_mk])).trans hB
    calc _ ≤ K * (‖fderiv ℝ (fun p => Φ (u p)) p (1, 0)‖ * ‖fderiv ℝ (fun p => Φ (u p)) p (0, 1)‖) := hK u p hu
      _ ≤ K * ((M * e) * B) := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) hK0
      _ = _ := by ring
  refine ⟨fun h1 h2 => key _ (h.left.bound 1 (by norm_num) p h1 h2), fun hf h1 h2 => key _ ?_⟩
  have h3 := (h.right hf 0).bound 1 (by norm_num) (R - p.1, 0 - p.2) h1 fun _ => h2
  have h4 := norm_iteratedFDeriv_reflect (fun p => F p - G p) (R, 0) 1 (R - p.1, 0 - p.2)
  have h5 : ((R, 0) : ℝ × ℝ) - (R - p.1, 0 - p.2) = p := Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
  rw [h5] at h4
  rw [← h4]; exact h3

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- Trivial cylinders satisfy the conditions on `G`. -/
theorem stdEnd_conditions (hΦ : IsProperEmbedding E Φ) (γ : EmbeddedLoop E Q) (τ : ℝ) (κ : ℤ) (c m : ℝ) :
    Differentiable ℝ (stdEnd (loopR (Φ ∘ γ.1)) τ κ c m) ∧ ∀ s t s', (stdEnd (loopR (Φ ∘ γ.1)) τ κ c m (s, t)).2 = (stdEnd (loopR (Φ ∘ γ.1)) τ κ c m (s', t)).2 := by
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.contMDiff.comp γ.2.smooth).contDiff
  exact ⟨(contDiff_stdEnd hloop _ _ _ _).differentiable (by simp), fun _ _ _ => rfl⟩

open MeasureTheory in
/-- The integral of `C e^{-μ d}` over the part at distance at least `s` from the ends. -/
theorem lintegral_le_of_two_exp {f : ℝ × ℝ → ℝ} {C μ s R : ℝ} {fin : Prop} (hC : 0 ≤ C) (hμ : 0 < μ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hA' : ∀ p ∈ A, s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1)
    (h1 : ∀ p ∈ A, (fin → p.1 < R / 2 + 2) → f p ≤ C * Real.exp (-(μ * p.1))) (h2 : fin → ∀ p ∈ A, R - p.1 < R / 2 + 2 → f p ≤ C * Real.exp (-(μ * (R - p.1)))) :
    ∫⁻ p in A, ENNReal.ofReal (f p) ≤ ENNReal.ofReal (2 * (C / μ) * Real.exp (-(μ * s))) := by
  have g1 : ∫⁻ x in Ioi s, ENNReal.ofReal (C * Real.exp (-μ * x)) = ENNReal.ofReal (C / μ * Real.exp (-(μ * s))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi (by linarith) s).const_mul C) (Eventually.of_forall fun x => by positivity), integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    congr 1; rw [neg_mul]; field_simp
  have g2 : fin → ∫⁻ x in Iic (R - s), ENNReal.ofReal (C * Real.exp (-(μ * (R - x)))) = ENNReal.ofReal (C / μ * Real.exp (-(μ * s))) := fun _ => by
    have e : ∀ x, C * Real.exp (-(μ * (R - x))) = C * Real.exp (-(μ * R)) * Real.exp (μ * x) := fun x => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Iic hμ _).const_mul _) (Eventually.of_forall fun x => by positivity), integral_const_mul, integral_exp_mul_Iic hμ]
    congr 1
    rw [show -(μ * s) = -(μ * R) + μ * (R - s) by ring, Real.exp_add]; field_simp
  have hprod : ∀ (T : Set ℝ) (g : ℝ → ENNReal), Measurable g → ∫⁻ p in T ×ˢ Ioc (0 : ℝ) 1, g p.1 = ∫⁻ x in T, g x := fun T g hg => by
    have h1 := lintegral_prod_mul (μ := volume.restrict T) (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := g) (g := fun _ => 1) hg.aemeasurable aemeasurable_const
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using h1
  have m1 : Measurable fun x : ℝ => ENNReal.ofReal (C * Real.exp (-μ * x)) := by fun_prop
  have m2 : Measurable fun x : ℝ => ENNReal.ofReal (C * Real.exp (-(μ * (R - x)))) := by fun_prop
  by_cases hf : fin
  · have hs : A ⊆ (A ∩ {p | p.1 < R / 2 + 2}) ∪ (A ∩ {p | R - p.1 < R / 2 + 2}) := fun p hp => by
      rcases lt_or_ge p.1 (R / 2 + 2) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by change R - p.1 < R / 2 + 2; linarith⟩
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 < R / 2 + 2} := measurableSet_lt measurable_fst measurable_const
    have hm2 : MeasurableSet {p : ℝ × ℝ | R - p.1 < R / 2 + 2} := measurableSet_lt (measurable_const.sub measurable_fst) measurable_const
    refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [show 2 * (C / μ) * Real.exp (-(μ * s)) = C / μ * Real.exp (-(μ * s)) + C / μ * Real.exp (-(μ * s)) by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · refine (setLIntegral_mono' (g := fun p => ENNReal.ofReal (C * Real.exp (-μ * p.1))) (hA.inter hm1) fun p hp => ENNReal.ofReal_le_ofReal ((h1 p hp.1 fun _ => hp.2).trans (le_of_eq (by rw [neg_mul])))).trans ?_
      refine (lintegral_mono_set (t := Ioi s ×ˢ Ioc (0 : ℝ) 1) fun p hp => ⟨(hA' p hp.1).1, (hA' p hp.1).2.2⟩).trans ?_
      rw [hprod _ _ m1, g1]
    · refine (setLIntegral_mono' (g := fun p => ENNReal.ofReal (C * Real.exp (-(μ * (R - p.1))))) (hA.inter hm2) fun p hp => ENNReal.ofReal_le_ofReal (h2 hf p hp.1 hp.2)).trans ?_
      refine (lintegral_mono_set (t := Iic (R - s) ×ˢ Ioc (0 : ℝ) 1) fun p hp => ⟨((hA' p hp.1).2.1 hf).le, (hA' p hp.1).2.2⟩).trans ?_
      rw [hprod _ _ m2, g2 hf]
  · refine (setLIntegral_mono' (g := fun p => ENNReal.ofReal (C * Real.exp (-μ * p.1))) hA fun p hp => ENNReal.ofReal_le_ofReal ((h1 p hp fun h => absurd h hf).trans (le_of_eq (by rw [neg_mul])))).trans ?_
    refine (lintegral_mono_set (t := Ioi s ×ˢ Ioc (0 : ℝ) 1) fun p hp => ⟨(hA' p hp).1, (hA' p hp).2.2⟩).trans ?_
    rw [hprod _ _ m1, g1]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C / μ * Real.exp (-(μ * s)) := by positivity
    linarith

/-- A smaller rate from a given depth on. -/
theorem exists_exp_le {C μ ν : ℝ} (hC : 0 ≤ C) (hν : ν ≤ μ) (s₀ : ℝ) : ∃ A, 0 ≤ A ∧ ∀ s, s₀ ≤ s → C * Real.exp (-(μ * s)) ≤ A * Real.exp (-(ν * s)) := by
  refine ⟨C * Real.exp (-((μ - ν) * s₀)), by positivity, fun s hs => ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC

open MeasureTheory in
/-- **Decay of the map and of the area on cylinders all of whose loops are near orbits or points**: `exists_class_decay` with the same constants, and with a bound `A e^{-ν s}` for the `ω`-area of the part at distance at least `s` from the ends. -/
theorem exists_class_decay_area (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (B : ℝ) :
    ∃ (ρ L ν : ℝ) (μ : orbits H → Bool → ℝ), 0 < ρ ∧ 0 < L ∧ 0 < ν ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ ∀ S₀ : ℝ, ∃ M A, 0 ≤ M ∧ 0 ≤ A ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L + 4 ≤ R) →
      IsJCyl J (cylI S₀ (cylTop fin S₀ R)) a u → (∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ B) →
      (∀ s ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R), LoopNearOrbit H Φ a u B ρ s ∨ LoopNearPoint Φ a u ρ s) →
        ((∃ P : orbits H, P.1.T ≤ B ∧ ∃ (b : Bool) (c m : ℝ), DecaysBoth (S₀ + L) M (μ P b) fin R (fun p => ((a p, Φ (u p)) : Tgt N)) (stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) c m)) ∨
          ∃ (c : ℝ) (q : Q), DecaysBoth (S₀ + L) M μ₀ fin R (fun p => ((a p, Φ (u p)) : Tgt N)) fun _ => (c, Φ q)) ∧
        ∀ s, S₀ + L ≤ s → ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H u p| ≤ ENNReal.ofReal (A * Real.exp (-(ν * s))) := by
  obtain ⟨ρ, L, μ, hρ, hL, hμ, key⟩ := exists_class_decay J hn hN hΦ δ h0 h2 B
  obtain ⟨K, hK0, hK⟩ := exists_cylOm_le H hΦ
  have hμ0 : ∀ P b, 0 < μ P b := fun P b => (δ.pos _).trans (hμ P b)
  have hfin : ({P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool)).Finite := (finite_orbits_le hN B).prod finite_univ
  have e1 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ν ∈ Ioc 0 μ₀ := Ioc_mem_nhdsGT h0
  have e2 : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ x ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool), ν ∈ Ioc 0 (μ x.1 x.2) := (eventually_all_finite hfin).2 fun x _ => Ioc_mem_nhdsGT (hμ0 x.1 x.2)
  obtain ⟨ν, hν, hν'⟩ := (e1.and e2).exists
  refine ⟨ρ, L, ν, μ, hρ, hL, hν.1, hμ, fun S₀ => ?_⟩
  obtain ⟨M, hM, key⟩ := key S₀
  set B' := max B 0 with hB'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hC : ∀ μ', 0 < μ' → 0 ≤ 2 * (K * (M * B') / μ') := fun μ' h => by positivity
  obtain ⟨A₀, hA₀, hA₀'⟩ := exists_exp_le (hC μ₀ h0) hν.2 (S₀ + L)
  have h3 : ∀ x : orbits H × Bool, ∃ A, 0 ≤ A ∧ (x ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool) → ∀ s, S₀ + L ≤ s → 2 * (K * (M * B') / μ x.1 x.2) * Real.exp (-(μ x.1 x.2 * s)) ≤ A * Real.exp (-(ν * s))) := fun x => by
    by_cases hx : x ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool)
    · obtain ⟨A, h4, h5⟩ := exists_exp_le (hC _ (hμ0 x.1 x.2)) (hν' x hx).2 (S₀ + L)
      exact ⟨A, h4, fun _ => h5⟩
    · exact ⟨0, le_rfl, fun h => absurd h hx⟩
  choose A₁ hA₁ hA₁' using h3
  have hs0 : 0 ≤ ∑ x ∈ hfin.toFinset, A₁ x := Finset.sum_nonneg fun x _ => hA₁ x
  refine ⟨M, A₀ + ∑ x ∈ hfin.toFinset, A₁ x, hM, add_nonneg hA₀ hs0, fun a u fin R hR hu hg hcl => ?_⟩
  have h4 := key a u fin R hR hu hg hcl
  refine ⟨h4, fun s hs => ?_⟩
  have hop : IsOpen (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ)) := (isOpen_cylI _ _).prod isOpen_univ
  have hmem : ∀ p ∈ {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨mem_cylI_top.2 ⟨by linarith [hp.1], fun hf => by linarith [hp.2.1 hf]⟩, mem_univ _⟩
  have hmeas : MeasurableSet {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1} := by
    refine (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.inter ?_ (measurable_snd measurableSet_Ioc))
    by_cases hf : fin
    · exact (measurableSet_lt (measurable_fst (α := ℝ) (β := ℝ)) (measurable_const (a := R - s))).congr (ext fun p => ⟨fun h _ => h, fun h => h hf⟩)
    · exact MeasurableSet.univ.congr (ext fun p => ⟨fun _ h => absurd h hf, fun _ => trivial⟩)
  have hmd : ∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p := fun p hp => (hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : ∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), DifferentiableAt ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p := fun p hp =>
    ((hu.smooth_a.prodMk (hΦ.contMDiff.comp_contMDiffOn hu.smooth_u).contDiffOn).contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp)
  -- the bound for the remainder with the rate `μ'`
  have fin' : ∀ (μ' : ℝ) (G : ℝ × ℝ → Tgt N), 0 < μ' → Differentiable ℝ G → (∀ s t s', (G (s, t)).2 = (G (s', t)).2) → DecaysBoth (S₀ + L) M μ' fin R (fun p => ((a p, Φ (u p)) : Tgt N)) G →
      ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H u p| ≤ ENNReal.ofReal (2 * (K * (M * B') / μ') * Real.exp (-(μ' * s))) := fun μ' G hμ' hG hG' hdec => by
    refine lintegral_le_of_two_exp (by positivity) hμ' hmeas (fun p hp => hp) (fun p hp h5 => ?_) fun hf p hp h5 => ?_
    · exact (hdec.cylOm_le hK0 hK hG hG' (hmd p (hmem p hp)) (hd p (hmem p hp)) ((hg p (hmem p hp)).trans (le_max_left _ _))).1 (hs.trans_lt hp.1) h5
    · exact (hdec.cylOm_le hK0 hK hG hG' (hmd p (hmem p hp)) (hd p (hmem p hp)) ((hg p (hmem p hp)).trans (le_max_left _ _))).2 hf (by linarith [hp.2.1 hf]) h5
  have he : 0 ≤ Real.exp (-(ν * s)) := (Real.exp_pos _).le
  rcases h4 with ⟨P, hP, b, c, m, h⟩ | ⟨c, q, h⟩
  · have hx : ((P, b) : orbits H × Bool) ∈ {P : orbits H | P.1.T ≤ B} ×ˢ (univ : Set Bool) := ⟨hP, mem_univ _⟩
    have h5 := stdEnd_conditions hΦ (rep P.1) (sgn b * P.1.T) (sgnK b P.1.k) c m
    refine (fin' _ _ (hμ0 P b) h5.1 h5.2 h).trans (ENNReal.ofReal_le_ofReal ((hA₁' (P, b) hx s hs).trans (mul_le_mul_of_nonneg_right ?_ he)))
    exact (Finset.single_le_sum (fun x _ => hA₁ x) (hfin.mem_toFinset.2 hx)).trans (le_add_of_nonneg_left hA₀)
  · exact (fin' _ _ h0 (differentiable_const _) (fun _ _ _ => rfl) h).trans (ENNReal.ofReal_le_ofReal ((hA₀' s hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs0) he)))

open MeasureTheory in
/-- **Cylinders of small area in each window**, [BEHWZ], Proposition 5.7 and 10.2.3.  Let `B` be a bound for the gradient.  There are `ħ > 0`, a length `W` of windows, a depth `L` and rates, and for each `S₀` constants `M`, `A`, such that:
if a holomorphic cylinder over `(S₀, R - S₀)` or `(S₀, ∞)` has gradient at most `B` and `ω`-area less than `ħ` over each window `(s - W, s + W)`, then it differs from one trivial cylinder over one periodic orbit of period at most `B`, or from one point, by at most `M e^{-μ d}`, and its `ω`-area at distance at least `s` from the ends is at most `A e^{-ν s}`. -/
theorem exists_small_area_decay (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (B : ℝ) :
    ∃ (ħ W L ν : ℝ) (μ : orbits H → Bool → ℝ), 0 < ħ ∧ 0 < W ∧ 0 < L ∧ 0 < ν ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ ∀ S₀ : ℝ, ∃ M A, 0 ≤ M ∧ 0 ≤ A ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L ≤ R) →
      IsJCyl J (cylI S₀ (cylTop fin S₀ R)) a u → (∀ p ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun p => ((a p, Φ (u p)) : Tgt N)) p‖ ≤ B) →
      (∀ s, Ioo (s - W) (s + W) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → ∫⁻ p in Ioo (s - W) (s + W) ×ˢ Ioc (0 : ℝ) 1, ENNReal.ofReal (cylOm H u p) < ENNReal.ofReal ħ) →
        ((∃ P : orbits H, P.1.T ≤ B ∧ ∃ (b : Bool) (c m : ℝ), DecaysBoth (S₀ + L) M (μ P b) fin R (fun p => ((a p, Φ (u p)) : Tgt N)) (stdEnd (loopR (Φ ∘ (rep P.1).1)) (sgn b * P.1.T) (sgnK b P.1.k) c m)) ∨
          ∃ (c : ℝ) (q : Q), DecaysBoth (S₀ + L) M μ₀ fin R (fun p => ((a p, Φ (u p)) : Tgt N)) fun _ => (c, Φ q)) ∧
        ∀ s, S₀ + L ≤ s → ∫⁻ p in {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1}, ENNReal.ofReal |cylOm H u p| ≤ ENNReal.ofReal (A * Real.exp (-(ν * s))) := by
  obtain ⟨ρ, L, ν, μ, hρ, hL, hν, hμ, key⟩ := exists_class_decay_area J hn hN hΦ δ h0 h2 B
  obtain ⟨ħ, hħ, W, hW, near⟩ := exists_loops_near J hΦ B hρ
  refine ⟨ħ, W, W + L + 2, ν, μ, hħ, hW, by positivity, hν, hμ, fun S₀ => ?_⟩
  obtain ⟨M, A, hM, hA, key⟩ := key (S₀ + W)
  refine ⟨M, A, hM, hA, fun a u fin R hR hu hg ha => ?_⟩
  have hsub : cylI ((S₀ + W : ℝ) : WithBot ℝ) (cylTop fin (S₀ + W) R) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s hs => by
    rw [mem_cylI_top] at hs ⊢
    exact ⟨by linarith [hs.1], fun hf => by linarith [hs.2 hf]⟩
  have h5 := key a u fin R (fun hf => by linarith [hR hf]) (hu.mono hsub) (fun p hp => hg p ⟨hsub hp.1, hp.2⟩) fun s hs => by
    rw [mem_cylI_top] at hs
    have h6 : Ioo (s - W) (s + W) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun x hx => mem_cylI_top.2 ⟨by linarith [hx.1, hs.1], fun hf => by linarith [hx.2, hs.2 hf]⟩
    exact near a u s (hu.mono h6) (fun p hp => hg p ⟨h6 hp.1, hp.2⟩) (ha s h6)
  refine ⟨h5.1.imp (fun ⟨P, hP, b, c, m, h⟩ => ⟨P, hP, b, c, m, h.mono (by linarith) le_rfl⟩) fun ⟨c, q, h⟩ => ⟨c, q, h.mono (by linarith) le_rfl⟩, fun s hs => h5.2 s (by linarith)⟩

end SFT.Compactness
