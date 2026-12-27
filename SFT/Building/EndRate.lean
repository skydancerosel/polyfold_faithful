import SFT.Building.NeckNear
import SFT.Building.PiecesNearHol
import SFT.Building.MapRegular

/-!
# The exponential rate at a puncture

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Proposition 5.6: a `J̃`-holomorphic half-cylinder of finite energy with unbounded image
converges to a periodic orbit in `C^∞(S¹)`; no rate is stated there.  For a non-degenerate orbit the convergence is exponential: Hofer–Wysocki–Zehnder, *Properties of pseudoholomorphic curves in symplectisations I*,
Ann. Inst. H. Poincaré 13 (1996).  Here the rate is derived from the estimates on long cylinders (`exists_nearCyl`, `exists_decaysOn_of_cyl`).

* `EndLimit`: the asymptotics of Proposition 5.6.
* `end_of_decay`: a function which decays with a rate `μ > δ` is of class `H^{k,δ}` at the end.
* `exists_lam_bound`: `|λ(v)| ≤ C |dΦ(v)|` for an embedding `Φ` of the closed manifold `Q`.
* `exists_nearCyl_of_limit`: a half-cylinder with these asymptotics and bounded `ω`-area is, far out, near a trivial cylinder, with a bound for the gradient.
* **`exists_rate`**: the difference to a trivial cylinder `(± T s + c, γ(± k t + m))` decays like `e^{-μ s}` with its derivatives, for some `μ` larger than any given admissible weight.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-! ## 1. Decaying functions at an end -/

/-- **A function which decays with the rate `μ > δ` for `s > S`, with its derivatives up to order `k`, is of class `H^{k,δ}` at the end.** -/
theorem end_of_decay_real {k : ℕ} {δ μ S M : ℝ} (hδ : 0 ≤ δ) (h : δ < μ) {f : ℝ × ℝ → ℝ} (hs : ContDiffOn ℝ ∞ f {p | S < p.1}) (hp : ∀ s t, S < s → f (s, t + 1) = f (s, t))
    (hb : ∀ j ≤ k, ∀ p : ℝ × ℝ, S < p.1 → ‖iteratedFDeriv ℝ j f p‖ ≤ M * Real.exp (-(μ * p.1))) : P1WiEnd k δ f := by
  have hβ := isCutoff_stdCutoff
  obtain ⟨K, hK, hKb⟩ := exists_splitCut_bound hβ k
  set c : ℝ := max S 0 + 2 with hc
  have hcS : S + 1 < c := by have := le_max_left S 0; linarith
  have hc0 : 2 ≤ c := by have := le_max_right S 0; linarith
  have hop : IsOpen {p : ℝ × ℝ | S < p.1} := isOpen_lt continuous_const continuous_fst
  -- the cut-off is `0` for `s ≤ c - 1` and `1` for `s ≥ c + 1`
  set φ : ℝ → ℝ := fun s => 1 - splitCut stdCutoff (s - c) with hφ
  have hg : ContDiff ℝ ∞ fun s => splitCut stdCutoff (s - c) := (contDiff_splitCut hβ).comp (contDiff_id.sub contDiff_const)
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.sub hg
  have hφ0 : ∀ s, s ≤ c - 1 → φ s = 0 := fun s hs => by rw [hφ]; simp only; rw [splitCut_one hβ (by linarith), sub_self]
  have hφ1 : ∀ s, c + 1 ≤ s → φ s = 1 := fun s hs => by rw [hφ]; simp only; rw [splitCut_zero hβ (by linarith), sub_zero]
  have hφb : ∀ i ≤ k, ∀ s, |iteratedDeriv i φ s| ≤ K + 1 := fun i hi s => by
    have h1 := hKb i hi c s
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [iteratedDeriv_zero] at h1 ⊢
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    · have e : iteratedDeriv i φ s = -iteratedDeriv i (fun s => splitCut stdCutoff (s - c)) s := by
        rw [hφ, iteratedDeriv_const_sub hi0, iteratedDeriv_neg]
      rw [e, abs_neg]; linarith
  set F : ℝ × ℝ → ℝ := fun p => if S < p.1 then φ p.1 • f p else 0 with hF
  have e1 : ∀ p : ℝ × ℝ, S < p.1 → F =ᶠ[𝓝 p] fun x => φ x.1 • f x := fun p hp => by
    filter_upwards [hop.mem_nhds hp] with x hx using if_pos hx
  have e2 : ∀ p : ℝ × ℝ, p.1 < c - 1 → F =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with x hx
    rw [hF]; simp only
    split_ifs
    · rw [hφ0 _ (le_of_lt hx), zero_smul]
    · rfl
  have hF' : SmPer F := by
    refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun s t => ?_⟩
    · rcases lt_or_ge S p.1 with h1 | h1
      · exact (((hφs.comp contDiff_fst).contDiffAt).smul (hs.contDiffAt (hop.mem_nhds h1))).congr_of_eventuallyEq (e1 p h1)
      · exact contDiffAt_const.congr_of_eventuallyEq (e2 p (by linarith))
    · change (if S < s then _ else _) = if S < s then _ else _
      split_ifs with h1
      · rw [hp s t h1]
      · rfl
  have hM : 0 ≤ M := by
    have h1 := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) (S + 1, 0) (by change S < S + 1; linarith))
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  obtain ⟨_, _, hC⟩ := exists_H_of_decay k hδ h
  obtain ⟨u, hu, -⟩ := hC F (2 ^ k * (K + 1) * M) hF' (by positivity) fun i hi p => by
    rcases lt_or_ge p.1 (c - 1) with h1 | h1
    · rw [((e2 p h1).iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero_fun]
      simp only [Pi.zero_apply, norm_zero]; positivity
    · have h2 : S < p.1 := by linarith
      rw [((e1 p h2).iteratedFDeriv ℝ i).eq_of_nhds, abs_of_nonneg (by linarith : 0 ≤ p.1), mul_assoc _ M]
      exact norm_iteratedFDeriv_cut_le hφs (hs.contDiffAt (hop.mem_nhds h2)) (by linarith) (fun j hj => hφb j hj p.1) (fun j hj => hb j hj p h2) i hi
  have hm : MemH k δ F := fun a b hab => by
    obtain ⟨g, h1, h2⟩ := u.2 a b hab
    exact ⟨g, h1.congr_ae hu (ae_eq_refl _), h2⟩
  have h2 := end_of_memH (F := F) (s₁ := 0) hδ (memH_cut hδ hm 0) (fun p _ => hF'.smooth.continuous.continuousAt) fun s t _ => hF'.periodic s t
  refine h2.congr (s₁ := c + 1) fun p hp => ?_
  rw [hF]; simp only
  rw [if_pos (by linarith), hφ1 _ hp, one_smul]

/-- The same for functions with values in `ℝ × ℝᴺ`. -/
theorem end_of_decay {N : ℕ} {δ μ S M : ℝ} (hδ : 0 ≤ δ) (h : δ < μ) {f : ℝ × ℝ → Tgt N} (hf : DecaysOn S M μ False 0 f) : P1WiEnd 3 δ f := by
  refine end_of_scalar hδ fun ℓ => ?_
  have hop : IsOpen {p : ℝ × ℝ | S < p.1} := isOpen_lt continuous_const continuous_fst
  have hs : ContDiffOn ℝ ∞ f {p | S < p.1} := hf.smooth.mono fun p hp => ⟨hp, False.elim⟩
  refine end_of_decay_real (μ := μ) (S := S) (M := ‖ℓ‖ * M) hδ h (ℓ.contDiff.comp_contDiffOn hs) (fun s t hs => by rw [hf.periodic s t hs False.elim]) fun j hj p hp => ?_
  refine (ℓ.norm_iteratedFDeriv_comp_left ((hs.contDiffAt (hop.mem_nhds hp)).of_le (by exact_mod_cast le_top)) le_rfl).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound j hj p hp False.elim) (norm_nonneg _)

/-! ## 2. The asymptotics without a rate -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The asymptotics of Proposition 5.6**: `u(s, ·) → γ(± k ·)` and `a(s, ·)/s → ± T` in `C^∞(S¹)` for `s → ∞`. The convergence in `Q` is tested with the smooth functions on `Q`. -/
structure EndLimit (b : Bool) (P : PeriodicOrbit E Q) (γ : S1 → Q) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) : Prop where
  lim_u : ∀ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ S : ℝ, ∀ s, S ≤ s → ∀ t,
    |iteratedDeriv j (fun t : ℝ => f (u (s, t)) - f (γ ((sgn b * P.k * t : ℝ) : S1))) t| ≤ ε
  lim_a : ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ S : ℝ, ∀ s, S ≤ s → ∀ t, |iteratedDeriv j (fun t : ℝ => a (s, t) / s - sgn b * P.T) t| ≤ ε

/-- **`|λ(v)| ≤ C |dΦ(v)|`** for an embedding of a closed manifold. -/
theorem exists_lam_bound [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ) :
    ∃ C, 0 ≤ C ∧ ∀ (q : Q) (v : E), |H.lam q ![v]| ≤ C * ‖dEmb E Φ q v‖ := by
  obtain ⟨A, hA, hAJ⟩ := exists_contDiff_extension_cyl hΦ (A := J.Jtilde) J.toCylJ.smooth
  obtain ⟨C, hC⟩ := (isCompact_range hΦ.contMDiff.continuous).exists_bound_of_continuousOn hA.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q v => ?_⟩
  have h1 := congrArg Prod.fst (hAJ q 0 v)
  rw [J.Jtilde_apply] at h1
  have h1 : (A (Φ q) (0, dEmb E Φ q v)).1 = -H.lam q ![v] := h1
  rw [← abs_neg, ← h1]
  refine (norm_fst_le (A (Φ q) (0, dEmb E Φ q v))).trans (((A (Φ q)).le_opNorm _).trans ?_)
  have h2 : ‖((0 : ℝ), dEmb E Φ q v)‖ = ‖dEmb E Φ q v‖ := by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  rw [h2]
  exact mul_le_mul_of_nonneg_right ((hC _ (mem_range_self q)).trans (le_max_left _ _)) (norm_nonneg _)

/-- The norm in `ℝᴺ` and the coordinates. -/
theorem norm_le_sum_coord {N : ℕ} (v : RN N) : ‖v‖ ≤ ∑ i, |v i| := by
  have h1 : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖v‖ = ‖∑ i, v i • EuclideanSpace.single i (1 : ℝ)‖ := by rw [← h1]
    _ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ i, |v i| := Finset.sum_congr rfl fun i _ => by rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]

section Half

variable {J : H.CompatibleJ} {b : Bool} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {s₀ : ℝ} {N : ℕ} {Φ : Q → RN N}

/-- The coordinates of an embedding. -/
theorem contMDiff_coord (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (i : Fin N) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => Φ q i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hΦ

/-- **Uniform convergence of the loops**, in the embedding. -/
theorem EndLimit.exists_near (h : EndLimit b P γ.1 a u) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : ℝ, ∀ s, S ≤ s → ∀ t : ℝ, ‖Φ (u (s, t)) - Φ (γ.1 ((sgn b * P.k * t : ℝ) : S1))‖ ≤ ρ := by
  choose S hS using fun i : Fin N => h.lim_u _ (contMDiff_coord hΦ i) 0 (ρ / (N + 1)) (by positivity)
  refine ⟨∑ i, |S i|, fun s hs t => (norm_le_sum_coord _).trans ?_⟩
  have h1 : ∀ i, |(Φ (u (s, t)) - Φ (γ.1 ((sgn b * P.k * t : ℝ) : S1))) i| ≤ ρ / (N + 1) := fun i => by
    have h2 := hS i s (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans hs) t
    rwa [iteratedDeriv_zero] at h2
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **The loops far out lie in a given neighbourhood of the orbit.** -/
theorem EndLimit.exists_mem [T2Space Q] [CompactSpace Q] (h : EndLimit b P γ.1 a u) (hΦ : IsProperEmbedding E Φ) {U : Set Q} (hU : IsOpen U) (hγU : ∀ t, γ.1 t ∈ U) :
    ∃ S : ℝ, ∀ s, S ≤ s → ∀ t, u (s, t) ∈ U := by
  obtain ⟨V, hV, rfl⟩ := hΦ.isClosedEmbedding.isInducing.isOpen_iff.1 hU
  have hK : IsCompact (range (Φ ∘ γ.1)) := isCompact_range (hΦ.contMDiff.continuous.comp γ.2.continuous)
  obtain ⟨ρ, hρ, h1⟩ := hK.exists_thickening_subset_open hV (range_subset_iff.2 hγU)
  obtain ⟨S, hS⟩ := h.exists_near hΦ.contMDiff (half_pos hρ)
  refine ⟨S, fun s hs t => h1 (Metric.mem_thickening_iff.2 ⟨_, mem_range_self ((sgn b * P.k * t : ℝ) : S1), ?_⟩)⟩
  rw [dist_eq_norm]
  exact (hS s hs t).trans_lt (by linarith)

/-- **One bound for `a_s` far out.** -/
theorem EndLimit.exists_ds_bound [T2Space Q] [CompactSpace Q] (h : EndLimit b P γ.1 a u) (hu : IsJCyl J (Ioi s₀) a u) (hΦ : IsProperEmbedding E Φ) :
    ∃ L S : ℝ, ∀ s, S ≤ s → ∀ t, |fderiv ℝ a (s, t) (1, 0)| ≤ L := by
  obtain ⟨C, hC, h1⟩ := exists_lam_bound J hΦ
  have hsm : ∀ i : Fin N, ContDiff ℝ ∞ fun t : ℝ => Φ (γ.1 ((sgn b * P.k * t : ℝ) : S1)) i := fun i => NodedSurface.contDiff_loop γ (sgn b * P.k) (contMDiff_coord hΦ.contMDiff i)
  have hper : ∀ i : Fin N, Function.Periodic (deriv fun t : ℝ => Φ (γ.1 ((sgn b * P.k * t : ℝ) : S1)) i) 1 := fun i t => by
    rw [← deriv_comp_add_const]
    congr 1; funext t
    rw [per_sgnk]
  have hbd : ∀ i : Fin N, ∃ K, ∀ t, |deriv (fun t : ℝ => Φ (γ.1 ((sgn b * P.k * t : ℝ) : S1)) i) t| ≤ K := fun i => by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn ((hsm i).continuous_deriv (by simp)).continuousOn
    refine ⟨K, fun t => ?_⟩
    obtain ⟨t', ht', e⟩ := (hper i).exists_mem_Ico₀ one_pos t
    rw [e]; exact hK t' (Ico_subset_Icc_self ht')
  choose K hK using hbd
  choose S hS using fun i : Fin N => h.lim_u _ (contMDiff_coord hΦ.contMDiff i) 1 1 one_pos
  refine ⟨C * ∑ i, (1 + K i), max (s₀ + 1) (∑ i, |S i|), fun s hs t => ?_⟩
  have hs0 : s ∈ Ioi s₀ := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hs)
  obtain ⟨D, hD, h2, -, -⟩ := hu.jeq (p := (s, t)) hs0
  rw [h2]
  refine (h1 _ _).trans (mul_le_mul_of_nonneg_left ((norm_le_sum_coord _).trans (Finset.sum_le_sum fun i _ => ?_)) hC)
  have hu1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u (s, t) := (hu.smooth_u.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs0, mem_univ _⟩)).mdifferentiableAt (by simp)
  have hda : DifferentiableAt ℝ (fun t : ℝ => Φ (u (s, t)) i) t ∧ deriv (fun t : ℝ => Φ (u (s, t)) i) t = (dEmb E Φ (u (s, t)) (D (0, 1))) i := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, RN N) (fun p => Φ (u p)) (s, t) (dEmb E Φ (u (s, t)) ∘L D) :=
      ((hΦ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).comp (s, t) (hD ▸ hu1.hasMFDerivAt)
    have h4 := h3.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
    have h5 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h4
    exact ⟨h5.differentiableAt, h5.deriv⟩
  have h6 := hS i s (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |S i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans ((le_max_right _ _).trans hs)) t
  rw [iteratedDeriv_one, deriv_fun_sub hda.1 ((hsm i).differentiable (by simp) t), hda.2] at h6
  have h7 := hK i t
  rw [abs_le] at h6 h7 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

/-- **Far out the half-cylinder is near a trivial cylinder.** -/
theorem exists_nearCyl_of_limit [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hu : IsJCyl J (Ioi s₀) a u) (h : EndLimit b P γ.1 a u)
    {A S₁ : ℝ} (hA : ∀ s₁ s₂ τ, S₁ ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ A) (hΦ : IsProperEmbedding E Φ) :
    ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S : ℝ, NearCyl J P Φ γ.1 b B ρ (Ioi S) a u := by
  obtain ⟨L, S₂, h1⟩ := h.exists_ds_bound hu hΦ
  obtain ⟨B, hB, ρ₁, hρ₁, h2⟩ := exists_nearCyl J hn hP hγ hΦ.contMDiff hΦ.injective (max A L)
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, -, h3⟩ := h2 ρ hρ
  obtain ⟨S₃, h4⟩ := h.exists_mem hΦ hU hγU
  obtain ⟨S₄, h5⟩ := h.exists_near hΦ.contMDiff hρ₁
  set S : ℝ := max (max (s₀ + 1) S₁) (max S₂ (max S₃ S₄)) with hS
  have a0 : s₀ + 1 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have a1 : S₁ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have a2 : S₂ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : S₃ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have a4 : S₄ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi : ∀ s, S₂ ≤ s → ∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s, t) (1, 0)| ≤ max A L := fun s hs τ => by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := τ + 1) (f := fun t => |fderiv ℝ a (s, t) (1, 0)|) (C := max A L) fun t _ => by
      rw [Real.norm_eq_abs, abs_abs]; exact (h1 s hs t).trans (le_max_right _ _)
    rw [add_sub_cancel_left, abs_one, mul_one] at e
    exact (le_abs_self _).trans e
  exact ⟨S + ℓ, h3 b (Ioi s₀) a u S isOpen_Ioi hu (fun s hs => lt_of_lt_of_le (by linarith) (mem_Ici.1 hs)) (fun s hs t => h4 s (a3.trans hs) t) (fun s₁ τ => (hA S s₁ τ a1).trans (le_max_left _ _)) (hi S a2)
    ((eventually_ge_atTop S₂).mono fun s hs => hi s hs).frequently (S + ℓ) le_rfl 0 fun t => by rw [add_zero]; exact h5 _ (by linarith) t⟩

/-- **The exponential rate.** A `J̃`-holomorphic half-cylinder of bounded `ω`-area which converges to a non-degenerate periodic orbit without a rate converges exponentially: the difference to a trivial cylinder decays with a rate `μ`
which is larger than the given admissible weight `d < 2π`. -/
theorem exists_rate [T2Space Q] [CompactSpace Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hu : IsJCyl J (Ioi s₀) a u) (h : EndLimit b P γ.1 a u)
    {A S₁ : ℝ} (hA : ∀ s₁ s₂ τ, S₁ ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ A) (hΦ : IsProperEmbedding E Φ) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) :
    ∃ μ, d < μ ∧ ∃ c m S M : ℝ, DecaysOn S M μ False 0 fun p => ((a p, Φ (u p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p := by
  obtain ⟨B, -, h3⟩ := exists_nearCyl_of_limit hn hP hγ hu h hA hΦ
  obtain ⟨μ, hμ, ρ, hρ, h4⟩ := exists_decaysOn_of_cyl (J := J) hn hP hγ hΦ.contMDiff hΦ.isClosedEmbedding.isEmbedding hΦ.injective_mfderiv hd h2 b B
  obtain ⟨S, h5⟩ := h3 ρ hρ
  obtain ⟨M, -, h6⟩ := h4 S
  obtain ⟨c, m, h7, -⟩ := h6 a u False 0 False.elim (by rwa [cylI_cylTop_not (fun h => h)])
  exact ⟨μ, hμ, c, m, S + 4, M, h7⟩

end Half

end SFT
