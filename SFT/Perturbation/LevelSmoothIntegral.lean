import SFT.Perturbation.LevelSmoothMaps

/-!
# Integrals over the core; cut-off functions; the equation for a decomposition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 (cut-off functions) and Lecture 12.3.

* `contDiffAt_integral`: integrals of a function `G(p, x)`, of class `C^r` in `(p, x)`, over a compact set.
* **`levelSmoothOn_integral`**: `(b, u) ↦ ∫_K g(b, x, u(x)) dμ(x)` satisfies `LevelSmoothOn`, for smooth `g`.
* **`levelSmoothOn_cutoff`**: the function `φ(g₀(b) + ∫_K ρ(x) |u(x) - u₀(x)|² dμ(x))`; `cutoff_center`: its value at `(b₀, u₀)`.
* **`levelSmoothOn_decomposition`**: let `F_i` satisfy `LevelSmoothOn`, on surfaces `S_i`, and let `λ = (λ_i)` be the solution of the equations `λ_i = F_i(c_i(b, λ), u ∘ θ^i_{b, λ})` in a compact set.  Then
  `λ(b, u)` satisfies `LevelSmoothOn`, and so does `f(c_i(b, λ), u ∘ θ^i_{b, λ})` for every `f` with this property.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Perturbation

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## 1. Integrals which depend on parameters -/

section Integral

variable [T2Space S] [IsManifold 𝓘(ℝ, E2) ∞ S] [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S} [IsFiniteMeasureOnCompacts μ] {K : Set S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For a function which is continuous near `{p₀} × K`, `K` compact: a bound for the values, for `p` near `p₀`. -/
theorem eventually_norm_le {F : Type} [NormedAddCommGroup F] (hK : IsCompact K) {G : P → S → F} {p₀ : P} (h : ∀ x ∈ K, ContinuousAt (fun q : P × S => G q.1 q.2) (p₀, x)) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ‖G p x‖ ≤ C := by
  have h1 : ContinuousOn (G p₀) K := fun x hx => (ContinuousAt.comp (g := fun q : P × S => G q.1 q.2) (f := fun x => (p₀, x)) (h x hx) (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1
  exact ⟨C + 1, hK.eventually_forall_of_forall_eventually (P := fun p x => ‖G p x‖ ≤ C + 1) fun x hx =>
    ((h x hx).norm.eventually (gt_mem_nhds (lt_of_le_of_lt (hC x hx) (lt_add_one C)))).mono fun _ h => h.le⟩

theorem contDiffAt_integral (hK : IsCompact K) : ∀ (r : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : P → S → F} {p₀ : P},
    (∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) r (fun q : P × S => G q.1 q.2) (p₀, x)) → ContDiffAt ℝ r (fun p => ∫ x in K, G p x ∂μ) p₀ := by
  -- continuity in `x`
  have hcx : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {G : P → S → F} {p : P},
      (∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) r (fun q : P × S => G q.1 q.2) (p, x)) → ContinuousOn (G p) K := fun h x hx =>
    (ContinuousAt.comp (g := fun q : P × S => _) (f := fun x => (_, x)) (h x hx).continuousAt (by fun_prop)).continuousWithinAt
  have hev : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {G : P → S → F} {p₀ : P},
      (∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) r (fun q : P × S => G q.1 q.2) (p₀, x)) →
      ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) r (fun q : P × S => G q.1 q.2) (p, x) := fun {F _ _ r G p₀} h => by
    have : IsManifold 𝓘(ℝ, E2) r S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact hK.eventually_forall_of_forall_eventually (P := fun p x => ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) r (fun q : P × S => G q.1 q.2) (p, x))
      fun x hx => (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (h x hx)
  intro r
  induction r with
  | zero =>
    intro F _ _ _ G p₀ h
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, hev h, fun p hp => ContinuousAt.continuousWithinAt ?_⟩
    obtain ⟨C, hC⟩ := eventually_norm_le hK fun x hx => (hp x hx).continuousAt
    refine continuousAt_of_dominated (bound := fun _ => C) ((hev hp).mono fun p' h' => (hcx h').aestronglyMeasurable_of_isCompact hK hK.measurableSet)
      (hC.mono fun p' h' => (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ h')) (integrableOn_const hK.measure_ne_top) ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => ?_))
    exact ContinuousAt.comp (g := fun q : P × S => G q.1 q.2) (f := fun p => (p, x)) (hp x hx).continuousAt (by fun_prop)
  | succ r ih =>
    intro F _ _ _ G p₀ h
    have hG' : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, P →L[ℝ] F) r (fun q : P × S => fderiv ℝ (fun p => G p q.2) q.1) (p₀, x) := fun x hx => by
      have a1 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, P)) 𝓘(ℝ, F) (r + 1 : ℕ) (uncurry fun (q : P × S) (p : P) => G p q.2) ((p₀, x), p₀) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S => G q.1 q.2) (f := fun y : (P × S) × P => (y.2, y.1.2)) ((p₀, x), p₀) (h x hx)
          (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
      have : IsManifold 𝓘(ℝ, E2) r S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
      have a2 := ContMDiffAt.mfderiv (x₀ := (p₀, x)) (fun (q : P × S) (p : P) => G p q.2) (fun q : P × S => q.1) a1 (m := r) contMDiffAt_fst (by exact_mod_cast le_rfl)
      simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using a2
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun p => ∫ x in K, fderiv ℝ (fun p => G p x) p ∂μ, ⟨_, (hev h).and (hev (G := fun p x => fderiv ℝ (fun p => G p x) p) hG'), fun p hp => ?_⟩, ih (G := fun p x => fderiv ℝ (fun p => G p x) p) hG'⟩
    obtain ⟨hp, hp'⟩ := hp
    obtain ⟨C, hC⟩ := eventually_norm_le (G := fun p x => fderiv ℝ (fun p => G p x) p) hK fun x hx => (hp' x hx).continuousAt
    have hd : ∀ {p : P}, (∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) (r + 1 : ℕ) (fun q : P × S => G q.1 q.2) (p, x)) → ∀ x ∈ K, HasFDerivAt (fun p => G p x) (fderiv ℝ (fun p => G p x) p) p :=
      fun {p} h x hx => by
        have a1 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, F) (r + 1 : ℕ) (fun p => G p x) p :=
          ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := fun q : P × S => G q.1 q.2) (f := fun p => (p, x)) p (h x hx) (contMDiffAt_id.prodMk contMDiffAt_const)
        exact (a1.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (bound := fun _ => C) (hC.and (hev hp)) ((hev hp).mono fun p' h' => (hcx h').aestronglyMeasurable_of_isCompact hK hK.measurableSet)
      ((hcx hp).integrableOn_compact hK) ((hcx (G := fun p x => fderiv ℝ (fun p => G p x) p) hp').aestronglyMeasurable_of_isCompact hK hK.measurableSet)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx p' h' => h'.1 x hx)) (integrableOn_const hK.measure_ne_top)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx p' h' => hd h'.2 x hx))

/-- **Integrals over a compact part of the core.** -/
theorem levelSmoothOn_integral [CompleteSpace V] (hK : IsCompact K) {O : Set B} (hO : IsOpen O) {g : B × (S × M) → V}
    (hg : ∀ b ∈ O, ∀ x ∈ K, ∀ w, ContMDiffAt (𝓘(ℝ, B).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M))) 𝓘(ℝ, V) ∞ g (b, (x, w))) :
    LevelSmoothOn K {q : B × (S → M) | q.1 ∈ O} fun b u => ∫ x in K, g (b, (x, u x)) ∂μ where
  dom := isDom_par hO
  contDiffAt {P _ _ _ r} _ {b u p₀} h h0 := contDiffAt_integral hK r (G := fun p x => g (b p, (x, u p x))) fun x hx => by
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, B) r (fun y : P × S => b y.1) (p₀, x) := ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (p₀, x) h.par.contMDiffAt contMDiffAt_fst
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, B).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M))) (g := g) (f := fun y : P × S => (b y.1, (y.2, u y.1 y.2))) (p₀, x)
      ((hg _ h0 x hx _).of_le (by exact_mod_cast le_top)) (h1.prodMk (contMDiffAt_snd.prodMk (h.map x hx)))
  eq_of_eqOn _ he := setIntegral_congr_fun hK.measurableSet fun x hx => by simp only [he hx]

/-- The square of the norm on `ℝ × ℝᴺ`, as a smooth function. -/
def quad {N : ℕ} (w : ℝ × RN N) : ℝ := w.1 ^ 2 + ‖w.2‖ ^ 2

theorem contDiff_quad {N : ℕ} : ContDiff ℝ ∞ (quad (N := N)) := (contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)

theorem quad_eq_zero {N : ℕ} {w : ℝ × RN N} : quad w = 0 ↔ w = 0 := by
  unfold quad
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero]
  exact (Prod.ext_iff (x := w) (y := 0)).symm

/-- **The cut-off functions** `φ(g₀(b) + ∫_K ρ |u - u₀|²)`, for smooth `φ`, `g₀`, `ρ`, `u₀`. -/
theorem levelSmoothOn_cutoff {N : ℕ} (hK : IsCompact K) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g₀ : B → ℝ} (hg : ContDiff ℝ ∞ g₀) {ρ : S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ)
    {u₀ : S → ℝ × RN N} (hu : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) ∞ u₀ x) :
    LevelSmoothOn K univ fun b (u : S → ℝ × RN N) => φ (g₀ b + ∫ x in K, ρ x * quad (u x - u₀ x) ∂μ) := by
  have h1 : LevelSmoothOn (B := B) (M := ℝ × RN N) K {q | q.1 ∈ univ} fun _ u => ∫ x in K, ρ x * quad (u x - u₀ x) ∂μ :=
    levelSmoothOn_integral hK isOpen_univ (g := fun y : B × (S × (ℝ × RN N)) => ρ y.2.1 * quad (y.2.2 - u₀ y.2.1)) fun b _ x hx w => by
      have a0 : ContMDiffAt (𝓘(ℝ, B).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN N))) 𝓘(ℝ, E2) ∞ (fun y : B × (S × (ℝ × RN N)) => y.2.1) (b, (x, w)) := contMDiffAt_fst.comp _ contMDiffAt_snd
      have a1 : ContMDiffAt (𝓘(ℝ, B).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN N))) 𝓘(ℝ, ℝ × RN N) ∞ (fun y : B × (S × (ℝ × RN N)) => y.2.2) (b, (x, w)) := contMDiffAt_snd.comp _ contMDiffAt_snd
      have a2 := ContMDiffAt.comp (g := u₀) (b, (x, w)) (hu x hx) a0
      have a3 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN N)) (g := quad) (b, (x, w)) contDiff_quad.contMDiff.contMDiffAt (a1.sub a2)
      exact (ContMDiffAt.comp (g := ρ) (b, (x, w)) hρ.contMDiffAt a0).mul a3
  have h2 : LevelSmoothOn (B := B) (M := ℝ × RN N) K {q | q.1 ∈ univ} fun b _ => g₀ b := levelSmoothOn_param isOpen_univ hg.contDiffOn
  exact ((h2.add h1).mono isDom_univ fun _ _ => mem_univ _).smooth_comp fun _ _ _ => hφ.contDiffAt

theorem cutoff_center {N : ℕ} {φ : ℝ → ℝ} {g₀ : B → ℝ} {b₀ : B} (hg : g₀ b₀ = 0) (ρ : S → ℝ) (u₀ : S → ℝ × RN N) :
    φ (g₀ b₀ + ∫ x in K, ρ x * quad (u₀ x - u₀ x) ∂μ) = φ 0 := by
  have h : ∀ x, ρ x * quad (u₀ x - u₀ x) = 0 := fun x => by rw [quad_eq_zero.2 (sub_self _), mul_zero]
  simp only [h, integral_zero, hg, add_zero]

end Integral

/-! ## 2. The equation for a decomposition -/

section Decomposition

variable {ι : Type} [Fintype ι] {Λ : ι → Type} [∀ i, NormedAddCommGroup (Λ i)] [∀ i, NormedSpace ℝ (Λ i)] [∀ i, CompleteSpace (Λ i)]
  {𝔓 : ι → Type} [∀ i, NormedAddCommGroup (𝔓 i)] [∀ i, NormedSpace ℝ (𝔓 i)] {S' : ι → Type} [∀ i, TopologicalSpace (S' i)] [∀ i, ChartedSpace E2 (S' i)]
  {M' : ι → Type} [∀ i, NormedAddCommGroup (M' i)] [∀ i, NormedSpace ℝ (M' i)]
  {K : ∀ i, Set (S' i)} {K' : Set S} {O : Set (B × ∀ i, Λ i)} {c : ∀ i, (B × ∀ i, Λ i) → 𝔓 i} {θ : ∀ i, (B × ∀ i, Λ i) → S' i → S} {q : ∀ i, (B × ∀ i, Λ i) × (S' i × M) → M' i}

/-- The parameters and the map of the piece `i`: `(c_i(b, λ), x ↦ q_i((b, λ), x, u(θ^i_{b, λ}(x))))`. -/
def pieceOf (c : ∀ i, (B × ∀ i, Λ i) → 𝔓 i) (θ : ∀ i, (B × ∀ i, Λ i) → S' i → S) (q : ∀ i, (B × ∀ i, Λ i) × (S' i × M) → M' i) (i : ι) (y : (B × ∀ i, Λ i) × (S → M)) :
    𝔓 i × (S' i → M' i) := (c i y.1, fun x => q i (y.1, (x, y.2 (θ i y.1 x))))

/-- The pairs `((b, λ), u)` for which all pieces lie in the domains. -/
def pieceDom (O : Set (B × ∀ i, Λ i)) (c : ∀ i, (B × ∀ i, Λ i) → 𝔓 i) (θ : ∀ i, (B × ∀ i, Λ i) → S' i → S) (q : ∀ i, (B × ∀ i, Λ i) × (S' i × M) → M' i)
    (𝒰 : ∀ i, Set (𝔓 i × (S' i → M' i))) : Set ((B × ∀ i, Λ i) × (S → M)) := {y | ∀ i, y.1 ∈ O ∧ pieceOf c θ q i y ∈ 𝒰 i}

/-- **The equation for a decomposition.** Let `b` be the parameters of a surface `S` and `u` a map on it.  The pieces `i` have the parameters `c_i(b, λ)` and the maps `u ∘ θ^i_{b, λ}` (with a smooth change
`q_i` of the values), where `λ_i = F_i(piece i)`.  If the `F_i` satisfy `LevelSmoothOn`, then so does the solution `λ(b, u)` of these equations in a compact set `C`, on the domain on which it is unique and
non-degenerate, and so does `(b, u) ↦ f(piece i)`, for every `f` which satisfies `LevelSmoothOn` on the piece `i`. -/
theorem levelSmoothOn_decomposition (hO : IsOpen O) (hc : ∀ i, ContDiffOn ℝ ∞ (c i) O)
    (hθ : ∀ i, ∀ b ∈ O, ∀ x ∈ K i, ContMDiffAt (𝓘(ℝ, B × ∀ i, Λ i).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun y : (B × ∀ i, Λ i) × S' i => θ i y.1 y.2) (b, x)) (hK : ∀ i, ∀ b ∈ O, ∀ x ∈ K i, θ i b x ∈ K')
    (hq : ∀ i, ∀ b ∈ O, ∀ x ∈ K i, ∀ w, ContMDiffAt (𝓘(ℝ, B × ∀ i, Λ i).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, M))) 𝓘(ℝ, M' i) ∞ (q i) (b, (x, w)))
    {𝒰 : ∀ i, Set (𝔓 i × (S' i → M' i))} {F : ∀ i, 𝔓 i → (S' i → M' i) → Λ i} (hF : ∀ i, LevelSmoothOn (K i) (𝒰 i) (F i)) {C : Set (∀ i, Λ i)} (hC : IsCompact C) :
    let W : (B × ∀ i, Λ i) → (S → M) → ∀ i, Λ i := fun b u i => F i (pieceOf c θ q i (b, u)).1 (pieceOf c θ q i (b, u)).2
    let 𝒱 := solSet (pieceDom O c θ q 𝒰) (fun y u => y.2 - W y u) C
    let lam := sol (pieceDom O c θ q 𝒰) (fun y u => y.2 - W y u) C
    LevelSmoothOn K' 𝒱 lam ∧ (∀ b u, (b, u) ∈ 𝒱 → lam b u ∈ C ∧ W (b, lam b u) u = lam b u ∧ ∀ l ∈ C, W (b, l) u = l → l = lam b u) ∧
      ∀ (i : ι) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒰' : Set (𝔓 i × (S' i → M' i))} {f : 𝔓 i → (S' i → M' i) → V}, LevelSmoothOn (K i) 𝒰' f →
        LevelSmoothOn K' {y | y ∈ 𝒱 ∧ pieceOf c θ q i ((y.1, lam y.1 y.2), y.2) ∈ 𝒰'} fun b u => f (pieceOf c θ q i ((b, lam b u), u)).1 (pieceOf c θ q i ((b, lam b u), u)).2 := by
  intro W 𝒱 lam
  have h1 : ∀ (i : ι) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝒰' : Set (𝔓 i × (S' i → M' i))} {f : 𝔓 i → (S' i → M' i) → V}, LevelSmoothOn (K i) 𝒰' f →
      LevelSmoothOn K' {y : (B × ∀ i, Λ i) × (S → M) | y.1 ∈ O ∧ pieceOf c θ q i y ∈ 𝒰'} fun b u => f (pieceOf c θ q i (b, u)).1 (pieceOf c θ q i (b, u)).2 :=
    fun i _ _ _ _ _ h => h.comp_map hO (hc i) (hθ i) (hK i) (hq i)
  have hd : IsDom K' (pieceDom O c θ q 𝒰) := IsDom.forall fun i => (h1 i (hF i)).dom
  have hW : LevelSmoothOn K' (pieceDom O c θ q 𝒰) W := LevelSmoothOn.pi hd fun i => (h1 i (hF i)).mono hd fun _ h => h i
  have hl : LevelSmoothOn K' 𝒱 lam := levelSmoothOn_fix hW hC
  refine ⟨hl, fun b u h => ?_, fun i V _ _ 𝒰' f hf => ?_⟩
  · obtain ⟨a1, a2, -, a3⟩ := sol_spec h
    exact ⟨interior_subset a1, (sub_eq_zero.1 a2).symm, fun l hl h' => a3 l hl (sub_eq_zero.2 h'.symm)⟩
  · refine ((h1 i hf).subst hl).mono ⟨fun hf' h0 => ?_, fun h0 he => ?_⟩ fun y hy => ⟨hy.1, (hy.1.1 _ (interior_subset (sol_spec hy.1).1) i).1, hy.2⟩
    · have a1 := ((h1 i hf).subst hl).dom.isOpen hf' ⟨h0.1, (h0.1.1 _ (interior_subset (sol_spec h0.1).1) i).1, h0.2⟩
      exact a1.mono fun _ h => ⟨h.1, h.2.2⟩
    · have a1 := ((h1 i hf).subst hl).dom.congr ⟨h0.1, (h0.1.1 _ (interior_subset (sol_spec h0.1).1) i).1, h0.2⟩ he
      exact ⟨a1.1, a1.2.2⟩

end Decomposition

end SFT.Perturbation
