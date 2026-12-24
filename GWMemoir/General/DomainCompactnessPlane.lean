import GWMemoir.General.DomainCompactnessPlaneMaps

/-!
# A model plane for a sequence of finite subsets of the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  Let `b_n : I → ℂ` be injective maps of a finite set.
For a subsequence there are homeomorphisms `Ψ_n` of `ℂ` with `Ψ_n(F_i) = b_n(i)`, where the points `F_i` do
not depend on `n`.  Off finitely many annuli, the necks, the structures `Ψ_n^* i` converge to `i`, and the
necks become infinitely long.

* `PlaneConv Ψ z`: near `z` the maps `Ψ_n` converge to the identity after composition with real affine maps.
* `PlaneNeck Ψ`: a neck.
* `PlaneModel b`: the homeomorphisms, the points and the necks.
* **`exists_planeModel`**: the model exists for a subsequence.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace GWMemoir.General

/-! ## 1. The definitions -/

/-- After composition with the maps `z ↦ a_n z + c_n`, `a_n > 0`, the maps `Ψ_n` converge to the identity
near `z`, with all derivatives. -/
def PlaneConv (Ψ : ℕ → ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ (a : ℕ → ℝ) (c : ℕ → ℂ), (∀ n, 0 < a n) ∧
    PointJetConv ⊤ atTop (fun n w => (a n : ℂ) * Ψ n w + c n) (fun w => w) z

/-- **A neck**: the annulus `{t' < |z - p| < t}`; near its boundary circles the maps `Ψ_n` are affine. -/
structure PlaneNeck (Ψ : ℕ → ℂ → ℂ) where
  p : ℂ
  t : ℝ
  t' : ℝ
  pos : 0 < t'
  lt : 4 * t' < t
  P : ℕ → ℂ
  a : ℕ → ℝ
  a' : ℕ → ℝ
  a_pos : ∀ n, 0 < a n
  a'_pos : ∀ n, 0 < a' n
  outer : ∀ n u, t / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * t → Ψ n (p + u) = P n + a n * u
  inner : ∀ n u, t' / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * t' → Ψ n (p + u) = P n + a' n * u
  ring : ∀ n u, (t' < ‖u‖ ∧ ‖u‖ < t) ↔
    (a' n * t' < ‖Ψ n (p + u) - P n‖ ∧ ‖Ψ n (p + u) - P n‖ < a n * t)
  ratio : Tendsto (fun n => a' n / a n) atTop (𝓝 0)

namespace PlaneNeck

variable {Ψ : ℕ → ℂ → ℂ} (N : PlaneNeck Ψ)

/-- The open neck. -/
def opn : Set ℂ := {z | N.t' < ‖z - N.p‖ ∧ ‖z - N.p‖ < N.t}

/-- A larger closed annulus. -/
def cls : Set ℂ := {z | N.t' / 2 ≤ ‖z - N.p‖ ∧ ‖z - N.p‖ ≤ 2 * N.t}

/-- A subsequence. -/
def comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : PlaneNeck fun n => Ψ (φ n) where
  p := N.p
  t := N.t
  t' := N.t'
  pos := N.pos
  lt := N.lt
  P n := N.P (φ n)
  a n := N.a (φ n)
  a' n := N.a' (φ n)
  a_pos n := N.a_pos _
  a'_pos n := N.a'_pos _
  outer n := N.outer _
  inner n := N.inner _
  ring n := N.ring _
  ratio := N.ratio.comp hφ.tendsto_atTop

end PlaneNeck

/-- **The model plane** of a sequence of maps `b_n : I → ℂ`. -/
structure PlaneModel {I : Type} (b : ℕ → I → ℂ) where
  Ψ : ℕ → ℂ ≃ₜ ℂ
  F : I → ℂ
  map_F : ∀ n i, Ψ n (F i) = b n i
  ε : ℝ
  ε_pos : 0 < ε
  α : ℕ → I → ℝ
  α_pos : ∀ n i, 0 < α n i
  near : ∀ n i u, ‖u‖ ≤ ε → Ψ n (F i + u) = b n i + α n i * u
  sep : ∀ i j, i ≠ j → 2 * ε < ‖F i - F j‖
  R : ℝ
  A : ℕ → ℝ
  B : ℕ → ℂ
  A_pos : ∀ n, 0 < A n
  far : ∀ n z, R ≤ ‖z‖ → Ψ n z = B n + A n * z
  lower : ∃ c : ℝ, 0 < c ∧ ∀ n i, ∃ j, j ≠ i ∧ c * ‖b n i - b n j‖ ≤ α n i
  K : ℕ
  neck : Fin K → PlaneNeck fun n => Ψ n
  neck_disjoint : ∀ e e', e ≠ e' → Disjoint (neck e).cls (neck e').cls
  neck_ball : ∀ e i, Disjoint (neck e).cls (closedBall (F i) ε)
  conv : ∀ z, (∀ e, z ∉ (neck e).opn) → PlaneConv (fun n => Ψ n) z

lemma PlaneConv.comp_index {Ψ : ℕ → ℂ → ℂ} {z : ℂ} (h : PlaneConv Ψ z) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    PlaneConv (fun n => Ψ (φ n)) z := by
  obtain ⟨a, c, h1, h2⟩ := h
  exact ⟨fun n => a (φ n), fun n => c (φ n), fun n => h1 _, h2.comp_index hφ.tendsto_atTop⟩

lemma PlaneConv.congr {Ψ Ψ' : ℕ → ℂ → ℂ} {z : ℂ} (h : PlaneConv Ψ z)
    (he : ∀ᶠ w in 𝓝 z, ∀ n, Ψ' n w = Ψ n w) : PlaneConv Ψ' z := by
  obtain ⟨a, c, h1, h2⟩ := h
  refine ⟨a, c, h1, h2.congr ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_snd (l := atTop) he] with p hp using by rw [hp]

/-- Composition with affine maps. -/
lemma PlaneConv.affine {Ψ : ℕ → ℂ → ℂ} {p z : ℂ} {τ : ℝ} (hτ : 0 < τ)
    (h : PlaneConv Ψ ((z - p) / τ)) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (s : ℕ → ℂ) :
    PlaneConv (fun n w => s n + r n * Ψ n ((w - p) / τ)) z := by
  obtain ⟨a, c, h1, h2⟩ := h
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h3 : PointJetConv ⊤ atTop (fun n w => (a n : ℂ) * Ψ n ((w - p) / τ) + c n)
      (fun w => (w - p) / τ) z :=
    PointJetConv.comp_smooth (g₂ := fun w => w) (g := fun w => (w - p) / τ) h2
      (Eventually.of_forall fun w => by fun_prop)
  have h4 := PointJetConv.smooth_comp (g₂ := fun w : ℂ => p + τ * w)
    (Eventually.of_forall fun w => by fun_prop) h3
  refine ⟨fun n => τ * a n / r n, fun n => p + τ * c n - τ * a n / r n * s n,
    fun n => div_pos (mul_pos hτ (h1 n)) (hr n), h4.congr ?_ (Eventually.of_forall fun w => ?_)⟩
  · refine Eventually.of_forall fun q => ?_
    have : (r q.1 : ℂ) ≠ 0 := by exact_mod_cast (hr q.1).ne'
    push_cast
    field_simp
    ring
  · field_simp; ring

namespace PlaneModel

variable {I : Type} {b : ℕ → I → ℂ}

/-- A subsequence. -/
def comp (M : PlaneModel b) {φ : ℕ → ℕ} (hφ : StrictMono φ) : PlaneModel fun n => b (φ n) where
  Ψ n := M.Ψ (φ n)
  F := M.F
  map_F n := M.map_F _
  ε := M.ε
  ε_pos := M.ε_pos
  α n := M.α (φ n)
  α_pos n := M.α_pos _
  near n := M.near _
  sep := M.sep
  R := M.R
  A n := M.A (φ n)
  B n := M.B (φ n)
  A_pos n := M.A_pos _
  far n := M.far _
  lower := let ⟨c, hc, h⟩ := M.lower; ⟨c, hc, fun n => h _⟩
  K := M.K
  neck e := (M.neck e).comp hφ
  neck_disjoint := M.neck_disjoint
  neck_ball := M.neck_ball
  conv z hz := (M.conv z hz).comp_index hφ

lemma F_injective (M : PlaneModel b) : Injective M.F := fun i j h => by
  by_contra hne
  have := M.sep i j hne
  rw [h, sub_self, norm_zero] at this
  linarith [M.ε_pos]

end PlaneModel

/-! ## 2. One cluster -/

section Single

variable {I : Type} [Fintype I]

/-- **The model without necks**: the normalized points converge to different points. -/
theorem exists_planeModel_single [Nontrivial I] {b : ℕ → I → ℂ} {s : ℕ → ℂ} {r : ℕ → ℝ} {w : I → ℂ}
    (hr : ∀ n, 0 < r n) (hw : Injective w) (hle : ∀ n i j, ‖b n i - b n j‖ ≤ r n)
    (hlim : ∀ i, Tendsto (fun n => (b n i - s n) / (r n : ℂ)) atTop (𝓝 (w i))) :
    ∃ N : ℕ, Nonempty (PlaneModel fun n => b (n + N)) := by
  obtain ⟨η, R, Θ, hη, hR, hwR, hsep, hnear, hfar, hconv⟩ := exists_pointMoves hw hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnear
  have hr0 : ∀ n, (r n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hr n).ne'
  let L : ℕ → ℂ ≃ₜ ℂ := fun n => (Homeomorph.mulLeft₀ (r n : ℂ) (hr0 n)).trans (Homeomorph.addLeft (s n))
  have hL : ∀ n z, L n z = s n + r n * z := fun n z => rfl
  have key : ∀ n i u, ‖u‖ ≤ η → L (n + N) (Θ (n + N) (w i + u)) = b (n + N) i + r (n + N) * u := by
    intro n i u hu
    rw [hL, hN _ (Nat.le_add_left _ _) i u hu, mul_add, mul_div_cancel₀ _ (hr0 _)]; ring
  refine ⟨N, ⟨{
    Ψ := fun n => (Θ (n + N)).trans (L (n + N))
    F := w
    map_F := fun n i => by simpa using key n i 0 (by simpa using hη.le)
    ε := η
    ε_pos := hη
    α := fun n _ => r (n + N)
    α_pos := fun n _ => hr _
    near := fun n i u hu => key n i u hu
    sep := hsep
    R := R
    A := fun n => r (n + N)
    B := fun n => s (n + N)
    A_pos := fun n => hr _
    far := fun n z hz => (congrArg (L (n + N)) (hfar _ z hz)).trans (hL _ _)
    lower := ⟨1, one_pos, fun n i => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, by rw [one_mul]; exact hle _ _ _⟩⟩
    K := 0
    neck := Fin.elim0
    neck_disjoint := fun e => e.elim0
    neck_ball := fun e => e.elim0
    conv := fun z _ => ?_ }⟩⟩
  refine ⟨fun n => (r (n + N))⁻¹, fun n => -((r (n + N) : ℂ)⁻¹ * s (n + N)), fun n => inv_pos.2 (hr _), ?_⟩
  refine ((hconv z).comp_index (tendsto_add_atTop_nat N)).congr (Eventually.of_forall fun q => ?_)
    EventuallyEq.rfl
  change (((r (q.1 + N))⁻¹ : ℝ) : ℂ) * L (q.1 + N) (Θ (q.1 + N) q.2) + _ = _
  rw [hL]
  have := hr0 (q.1 + N)
  push_cast
  field_simp
  ring

end Single

/-! ## 3. Insertion of a cluster -/

section Insert

variable {I : Type} {b : ℕ → I → ℂ} {C : Finset I} {i₀ : I}

open Classical in
/-- **Insertion.**  A model for the points outside the cluster `C` and one point `i₀` of `C`, and the
homeomorphisms `Θ_n` for the points of `C`, give a model for all points, with one more neck. -/
theorem PlaneModel.insert (M : PlaneModel fun n (i : {i // i ∉ C ∨ i = i₀}) => b n i.1) (hi₀ : i₀ ∈ C)
    (hC : C.Nontrivial) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {Θ : ℕ → ℂ ≃ₜ ℂ} {w : I → ℂ} {η R₀ : ℝ} (hη : 0 < η)
    (hR₀ : 1 ≤ R₀) (hwR : ∀ i ∈ C, ‖w i‖ + η < R₀) (hsep : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → 2 * η < ‖w i - w j‖)
    (hnear : ∀ n, ∀ i ∈ C, ∀ u, ‖u‖ ≤ η → b n i₀ + r n * Θ n (w i + u) = b n i + r n * u)
    (hfar : ∀ n z, R₀ ≤ ‖z‖ → Θ n z = z) (hconv : ∀ z, PointJetConv ⊤ atTop (fun n => Θ n) (fun z => z) z)
    (hle : ∀ n, ∀ i ∈ C, ∀ j ∈ C, ‖b n i - b n j‖ ≤ r n)
    (hlam : ∀ n, r n / (M.α n ⟨i₀, Or.inr rfl⟩ * (M.ε / (64 * R₀))) ≤ 1)
    (hlam0 : Tendsto (fun n => r n / (M.α n ⟨i₀, Or.inr rfl⟩ * (M.ε / (64 * R₀)))) atTop (𝓝 0)) :
    Nonempty (PlaneModel b) := by
  set k₀ : {i // i ∉ C ∨ i = i₀} := ⟨i₀, Or.inr rfl⟩ with hk₀
  set p := M.F k₀ with hp
  set ε := M.ε with hεd
  have hε : 0 < ε := M.ε_pos
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  set τ := ε / (64 * R₀) with hτd
  have hτ : 0 < τ := by positivity
  have hτR : τ * R₀ = ε / 64 := by rw [hτd]; field_simp
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  set α := fun n => M.α n k₀ with hα
  have hαp : ∀ n, 0 < α n := fun n => M.α_pos n k₀
  set lam := fun n => r n / (α n * τ) with hlamd
  have hlp : ∀ n, 0 < lam n := fun n => div_pos (hr n) (mul_pos (hαp n) hτ)
  have hlr : ∀ n, α n * (lam n * τ) = r n := fun n => by
    simp only [hlamd]; have := hαp n; field_simp
  choose Q hQ1 hQ2 hQ3 using fun n =>
    exists_radialHomeo (c := lam n) (a := ε / 16) (b := ε / 8) (hlp n) (hlam n) (by positivity)
      (by linarith)
  -- the homeomorphisms
  let T : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (τ : ℂ) hτ0
  let S : ℂ ≃ₜ ℂ := T.trans (Homeomorph.addLeft p)
  let D : ℕ → ℂ ≃ₜ ℂ := fun n =>
    S.symm.trans ((Θ n).trans (T.trans ((Q n).trans ((Homeomorph.addLeft p).trans (M.Ψ n)))))
  let V : ℕ → ℂ → ℂ := fun n u => τ * Θ n (u / τ)
  have hS : ∀ z, S.symm z = (z - p) / τ := fun z => by
    rw [Homeomorph.symm_apply_eq]
    change z = p + τ * ((z - p) / τ)
    rw [mul_div_cancel₀ _ hτ0]; ring
  have hD : ∀ n u, D n (p + u) = M.Ψ n (p + Q n (V n u)) := fun n u => by
    change M.Ψ n (p + Q n (τ * Θ n (S.symm (p + u)))) = _
    rw [hS, add_sub_cancel_left]
  -- the values of `V`
  have hdiv : ∀ u : ℂ, ‖u / τ‖ = ‖u‖ / τ := fun u => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hV1 : ∀ n u, ε / 64 ≤ ‖u‖ → V n u = u := fun n u hu => by
    have : R₀ ≤ ‖u / τ‖ := by rw [hdiv, le_div_iff₀ hτ, mul_comm, hτR]; exact hu
    simp only [V]
    rw [hfar n _ this, mul_div_cancel₀ _ hτ0]
  have hV2 : ∀ n u, ‖u‖ < ε / 64 → ‖V n u‖ < ε / 64 := fun n u hu => by
    have h1 : ‖u / τ‖ < R₀ := by rw [hdiv, div_lt_iff₀ hτ, mul_comm, hτR]; exact hu
    have h2 : ‖Θ n (u / τ)‖ < R₀ := by
      by_contra h
      push Not at h
      have := (Θ n).injective (hfar n _ h)
      rw [this] at h
      linarith
    change ‖(τ : ℂ) * _‖ < _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, ← hτR]
    exact mul_lt_mul_of_pos_left h2 hτ
  have hVlt : ∀ n u (x : ℝ), ε / 64 ≤ x → (‖V n u‖ < x ↔ ‖u‖ < x) := fun n u x hx => by
    by_cases h : ε / 64 ≤ ‖u‖
    · rw [hV1 n u h]
    · push Not at h
      exact ⟨fun _ => h.trans_le hx, fun _ => (hV2 n u h).trans_le hx⟩
  have hVle : ∀ n u (x : ℝ), ε / 64 ≤ x → (‖V n u‖ ≤ x ↔ ‖u‖ ≤ x) := fun n u x hx => by
    by_cases h : ε / 64 ≤ ‖u‖
    · rw [hV1 n u h]
    · push Not at h
      exact ⟨fun _ => h.le.trans hx, fun _ => (hV2 n u h).le.trans hx⟩
  -- the old map near `p`
  have hΨ : ∀ n u, ‖u‖ ≤ ε → M.Ψ n (p + u) = b n i₀ + α n * u := fun n u hu => M.near n k₀ u hu
  -- outside
  have hout : ∀ n u, ε / 8 ≤ ‖u‖ → D n (p + u) = M.Ψ n (p + u) := fun n u hu => by
    rw [hD, hV1 n u (by linarith), hQ2 n u hu]
  have hout' : ∀ n z, ε / 8 ≤ ‖z - p‖ → D n z = M.Ψ n z := fun n z hz => by
    have := hout n (z - p) hz; rwa [add_sub_cancel] at this
  -- inside
  have hin : ∀ n u, ‖u‖ ≤ ε / 16 → D n (p + u) = b n i₀ + r n * Θ n (u / τ) := fun n u hu => by
    have h1 := (hVle n u _ (by linarith)).2 hu
    have h2 : ‖(lam n : ℂ) * V n u‖ ≤ ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlp n).le]
      nlinarith [hlam n, hlp n, norm_nonneg (V n u)]
    rw [hD, hQ1 n _ h1, hΨ n _ h2, ← hlr n]
    simp only [V]; push_cast; ring
  -- the image of the ball
  have hQlt : ∀ n (v : ℂ) (x : ℝ), 0 < x → ε / 8 ≤ x → (‖Q n v‖ < x ↔ ‖v‖ < x) := fun n v x hx0 hx => by
    have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
    constructor
    · intro h
      by_contra h1
      push Not at h1
      rw [hQ2 n v (hx.trans h1)] at h
      linarith
    · intro h
      have := hQ3 n v x (by rwa [hxn])
      rwa [hQ2 n x (by rwa [hxn]), hxn] at this
  have hball : ∀ n u, ‖u‖ < ε / 8 → ∃ u', ‖u'‖ < ε / 8 ∧ D n (p + u) = M.Ψ n (p + u') := fun n u hu =>
    ⟨_, (hQlt n _ _ (by linarith) le_rfl).2 ((hVlt n u _ (by linarith)).2 hu), hD n u⟩
  -- the new neck
  have hring : ∀ n u, (ε / 32 < ‖u‖ ∧ ‖u‖ < ε / 4) ↔
      (r n / τ * (ε / 32) < ‖D n (p + u) - b n i₀‖ ∧ ‖D n (p + u) - b n i₀‖ < α n * (ε / 4)) := by
    intro n u
    have hαn := hαp n
    by_cases hu : ‖u‖ ≤ ε
    · have h1 : ‖Q n (V n u)‖ ≤ ε := by
        by_contra h
        push Not at h
        have h2 : ε < ‖V n u‖ := by
          by_contra h3
          push Not at h3
          rcases lt_or_ge ‖V n u‖ (ε / 8) with h4 | h4
          · have := (hQlt n _ _ (by linarith) le_rfl).2 h4; linarith
          · rw [hQ2 n _ h4] at h; linarith
        exact absurd ((hVle n u ε (by linarith)).2 hu) (not_le.2 h2)
      have h2 : ‖D n (p + u) - b n i₀‖ = α n * ‖Q n (V n u)‖ := by
        rw [hD, hΨ n _ h1, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hαn.le]
      have h3 : r n / τ = α n * lam n := by
        rw [← hlr n]; field_simp
      have h4 : ε / 32 < ‖u‖ ↔ lam n * (ε / 32) < ‖Q n (V n u)‖ := by
        rw [← not_le, ← hVle n u _ (by linarith), not_le]
        have hxn : ‖((ε / 32 : ℝ) : ℂ)‖ = ε / 32 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        constructor
        · intro h
          have := hQ3 n ((ε / 32 : ℝ) : ℂ) (V n u) (by rwa [hxn])
          rwa [hQ1 n _ (by rw [hxn]; linarith), norm_mul, hxn, Complex.norm_real,
            Real.norm_of_nonneg (hlp n).le] at this
        · intro h
          by_contra h5
          push Not at h5
          rw [hQ1 n _ (h5.trans (by linarith)), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hlp n).le] at h
          exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_left h5 (hlp n).le))
      rw [h2, h3, h4, ← hVlt n u _ (by linarith), ← hQlt n _ (ε / 4) (by linarith) (by linarith),
        mul_assoc, mul_lt_mul_iff_right₀ hαn, mul_lt_mul_iff_right₀ hαn]
    · push Not at hu
      refine iff_of_false (fun h => by linarith [h.2]) fun h => ?_
      rw [hout n u (by linarith)] at h
      set y := M.Ψ n (p + u) - b n i₀ with hy
      have hαc : (α n : ℂ) ≠ 0 := by exact_mod_cast hαn.ne'
      have h1 : ‖y / α n‖ < ε := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hαn.le, div_lt_iff₀ hαn]
        nlinarith [h.2]
      have h2 : M.Ψ n (p + y / α n) = M.Ψ n (p + u) := by
        rw [hΨ n _ h1.le, mul_div_cancel₀ _ hαc, hy]; ring
      have h3 := add_left_cancel ((M.Ψ n).injective h2)
      rw [h3] at h1; linarith
  let N₀ : PlaneNeck fun n => D n :=
    { p := p
      t := ε / 4
      t' := ε / 32
      pos := by positivity
      lt := by linarith
      P := fun n => b n i₀
      a := α
      a' := fun n => r n / τ
      a_pos := hαp
      a'_pos := fun n => div_pos (hr n) hτ
      outer := fun n u h1 h2 => by rw [hout n u (by linarith), hΨ n u (by linarith)]
      inner := fun n u h1 h2 => by
        have h3 : V n u = u := hV1 n u (by linarith)
        have h4 : Θ n (u / τ) = u / τ := mul_left_cancel₀ hτ0 (h3.trans (mul_div_cancel₀ _ hτ0).symm)
        rw [hin n u (by linarith), h4]; push_cast; ring
      ring := hring
      ratio := hlam0.congr fun n => by
        change r n / (α n * τ) = r n / τ / α n
        rw [div_div, mul_comm] }
  -- the old necks
  have hold : ∀ e, ∀ z ∈ (M.neck e).cls, ε < ‖z - p‖ := fun e z hz => by
    have := disjoint_left.1 (M.neck_ball e k₀) hz
    rwa [mem_closedBall, dist_eq_norm, not_le] at this
  have hsubc : ∀ e, (M.neck e).opn ⊆ (M.neck e).cls := fun e z hz =>
    ⟨by have := (M.neck e).pos; linarith [hz.1], by linarith [hz.2, norm_nonneg (z - (M.neck e).p)]⟩
  let N₁ : Fin M.K → PlaneNeck fun n => D n := fun e =>
    { p := (M.neck e).p
      t := (M.neck e).t
      t' := (M.neck e).t'
      pos := (M.neck e).pos
      lt := (M.neck e).lt
      P := (M.neck e).P
      a := (M.neck e).a
      a' := (M.neck e).a'
      a_pos := (M.neck e).a_pos
      a'_pos := (M.neck e).a'_pos
      outer := fun n u h1 h2 => by
        have h3 := (M.neck e).pos
        have h4 := (M.neck e).lt
        rw [hout' n _ (by
          have := hold e ((M.neck e).p + u) ⟨by rw [add_sub_cancel_left]; linarith, by
            rw [add_sub_cancel_left]; exact h2⟩
          linarith)]
        exact (M.neck e).outer n u h1 h2
      inner := fun n u h1 h2 => by
        have h3 := (M.neck e).pos
        have h4 := (M.neck e).lt
        rw [hout' n _ (by
          have := hold e ((M.neck e).p + u) ⟨by rw [add_sub_cancel_left]; exact h1, by
            rw [add_sub_cancel_left]; linarith⟩
          linarith)]
        exact (M.neck e).inner n u h1 h2
      ring := fun n u => by
        set z := (M.neck e).p + u with hz
        by_cases h : ε / 8 ≤ ‖z - p‖
        · rw [hout' n z h]; exact (M.neck e).ring n u
        · push Not at h
          obtain ⟨u', h1, h2⟩ := hball n (z - p) h
          rw [add_sub_cancel] at h2
          refine iff_of_false (fun h3 => ?_) fun h3 => ?_
          · have h4 : z ∈ (M.neck e).opn := by
              change _ < ‖z - _‖ ∧ ‖z - _‖ < _
              rw [hz, add_sub_cancel_left]; exact h3
            linarith [hold e z (hsubc e h4)]
          · rw [h2] at h3
            have h5 := ((M.neck e).ring n (p + u' - (M.neck e).p)).2 (by
              rw [add_sub_cancel]; exact h3)
            have h6 := hold e (p + u') (hsubc e h5)
            rw [add_sub_cancel_left] at h6
            linarith
      ratio := (M.neck e).ratio }
  -- the points
  let F : I → ℂ := fun i => if h : i ∈ C then p + τ * w i else M.F ⟨i, Or.inl h⟩
  have hF1 : ∀ i ∈ C, F i = p + τ * w i := fun i h => dif_pos h
  have hF2 : ∀ i (h : i ∉ C), F i = M.F ⟨i, Or.inl h⟩ := fun i h => dif_neg h
  have hFp : ∀ i (h : i ∉ C), 2 * ε < ‖M.F ⟨i, Or.inl h⟩ - p‖ := fun i h =>
    M.sep _ _ fun h' => h (by have h2 : i = i₀ := congrArg Subtype.val h'; rw [h2]; exact hi₀)
  have hτn : ∀ z : ℂ, ‖(τ : ℂ) * z‖ = τ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  set ε₂ := min (ε / 2) (τ * η) with hε₂
  have he1 : ε₂ ≤ ε / 2 := min_le_left _ _
  have he2 : ε₂ ≤ τ * η := min_le_right _ _
  have hinC : ∀ i ∈ C, ∀ u, ‖u‖ ≤ ε₂ → ‖(τ : ℂ) * w i + u‖ < ε / 64 := fun i hi u hu => by
    have h1 := norm_add_le ((τ : ℂ) * w i) u
    have h2 := mul_lt_mul_of_pos_left (hwR i hi) hτ
    rw [hτR, mul_add] at h2
    rw [hτn] at h1
    linarith
  let αN : ℕ → I → ℝ := fun n i => if h : i ∈ C then r n / τ else M.α n ⟨i, Or.inl h⟩
  have hnearD : ∀ n i u, ‖u‖ ≤ ε₂ → D n (F i + u) = b n i + αN n i * u := by
    intro n i u hu
    by_cases hi : i ∈ C
    · have h1 := hinC i hi u hu
      have h2 : ((τ : ℂ) * w i + u) / τ = w i + u / τ := by field_simp
      have h3 : ‖u / τ‖ ≤ η := by rw [hdiv, div_le_iff₀ hτ]; linarith
      rw [hF1 i hi, add_assoc, hin n _ (by linarith), h2, hnear n i hi _ h3]
      simp only [αN, dif_pos hi]; push_cast; ring
    · have h1 := hFp i hi
      have h2 := norm_sub_norm_le (M.F ⟨i, Or.inl hi⟩ - p) (-u)
      rw [norm_neg] at h2
      rw [hF2 i hi, hout' n _ (by
        rw [show M.F ⟨i, Or.inl hi⟩ + u - p = M.F ⟨i, Or.inl hi⟩ - p - -u by ring]; linarith)]
      simp only [αN, dif_neg hi]
      exact M.near n ⟨i, Or.inl hi⟩ u (by linarith)
  have hnew : ∀ z ∈ N₀.cls, ‖z - p‖ ≤ ε / 2 := fun z hz => by
    have : ‖z - p‖ ≤ 2 * (ε / 4) := hz.2
    linarith
  obtain ⟨c, hc, hlow⟩ := M.lower
  refine ⟨{
    Ψ := D
    F := F
    map_F := fun n i => by simpa using hnearD n i 0 (by simp only [norm_zero]; positivity)
    ε := ε₂
    ε_pos := by positivity
    α := αN
    α_pos := fun n i => by
      by_cases hi : i ∈ C
      · simp only [αN, dif_pos hi]; exact div_pos (hr n) hτ
      · simp only [αN, dif_neg hi]; exact M.α_pos _ _
    near := hnearD
    sep := fun i j hij => ?_
    R := max M.R (‖p‖ + ε)
    A := M.A
    B := M.B
    A_pos := M.A_pos
    far := fun n z hz => ?_
    lower := ⟨min c (1 / τ), lt_min hc (by positivity), fun n i => ?_⟩
    K := M.K + 1
    neck := Fin.cons N₀ N₁
    neck_disjoint := fun e e' => ?_
    neck_ball := fun e i => ?_
    conv := fun z hz => ?_ }⟩
  · -- the distances
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · rw [hF1 i hi, hF1 j hj, show p + (τ : ℂ) * w i - (p + τ * w j) = τ * (w i - w j) by ring, hτn]
      have := mul_lt_mul_of_pos_left (hsep i hi j hj hij) hτ
      linarith
    · have h1 := hFp j hj
      have h2 := hinC i hi 0 (by simp only [norm_zero]; positivity)
      rw [add_zero] at h2
      have h3 := norm_sub_norm_le (M.F ⟨j, Or.inl hj⟩ - p) (τ * w i)
      rw [hF1 i hi, hF2 j hj, norm_sub_rev,
        show M.F ⟨j, Or.inl hj⟩ - (p + τ * w i) = M.F ⟨j, Or.inl hj⟩ - p - τ * w i by ring]
      linarith
    · have h1 := hFp i hi
      have h2 := hinC j hj 0 (by simp only [norm_zero]; positivity)
      rw [add_zero] at h2
      have h3 := norm_sub_norm_le (M.F ⟨i, Or.inl hi⟩ - p) (τ * w j)
      rw [hF1 j hj, hF2 i hi,
        show M.F ⟨i, Or.inl hi⟩ - (p + τ * w j) = M.F ⟨i, Or.inl hi⟩ - p - τ * w j by ring]
      linarith
    · have := M.sep ⟨i, Or.inl hi⟩ ⟨j, Or.inl hj⟩ fun h => hij (congrArg Subtype.val h)
      rw [hF2 i hi, hF2 j hj]
      linarith
  · -- far out
    have h1 := (le_max_left _ _).trans hz
    have h2 := (le_max_right _ _).trans hz
    rw [hout' n z (by linarith [norm_sub_norm_le z p])]
    exact M.far n z h1
  · -- the lower bound
    by_cases hi : i ∈ C
    · obtain ⟨j, hj, hji⟩ := hC.exists_ne i
      refine ⟨j, hji, ?_⟩
      simp only [αN, dif_pos hi]
      calc min c (1 / τ) * ‖b n i - b n j‖ ≤ 1 / τ * r n :=
            mul_le_mul (min_le_right _ _) (hle n i hi j hj) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · obtain ⟨j, hj, h⟩ := hlow n ⟨i, Or.inl hi⟩
      refine ⟨j.1, fun h' => hj (Subtype.ext h'), ?_⟩
      simp only [αN, dif_neg hi]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h
  · -- the necks are disjoint
    have h01 : ∀ e, Disjoint N₀.cls (N₁ e).cls := fun e => disjoint_left.2 fun z hz hz' => by
      linarith [hnew z hz, hold e z hz']
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun e _ => h01 e) e') (fun e => ?_) e
    refine Fin.cases (fun _ => (h01 e).symm) (fun e' h => ?_) e'
    exact M.neck_disjoint e e' fun h' => h (congrArg _ h')
  · -- the necks and the points
    refine Fin.cases ?_ (fun e => ?_) e
    · refine disjoint_left.2 fun z hz hz' => ?_
      rw [mem_closedBall, dist_eq_norm] at hz'
      by_cases hi : i ∈ C
      · have h1 := hinC i hi (z - F i) hz'
        rw [hF1 i hi, show (τ : ℂ) * w i + (z - (p + τ * w i)) = z - p by ring] at h1
        have h2 : ε / 32 / 2 ≤ ‖z - p‖ := hz.1
        linarith
      · have h1 := hFp i hi
        rw [hF2 i hi] at hz'
        have h2 := norm_sub_le (z - p) (z - M.F ⟨i, Or.inl hi⟩)
        rw [show z - p - (z - M.F ⟨i, Or.inl hi⟩) = M.F ⟨i, Or.inl hi⟩ - p by ring] at h2
        linarith [hnew z hz]
    · refine disjoint_left.2 fun z hz hz' => ?_
      by_cases hi : i ∈ C
      · rw [mem_closedBall, dist_eq_norm] at hz'
        have h1 := hinC i hi (z - F i) hz'
        rw [hF1 i hi, show (τ : ℂ) * w i + (z - (p + τ * w i)) = z - p by ring] at h1
        linarith [hold e z hz]
      · rw [hF2 i hi] at hz'
        exact disjoint_left.1 (M.neck_ball e ⟨i, Or.inl hi⟩) hz
          (closedBall_subset_closedBall (by linarith) hz')
  · -- convergence
    have h0 : ¬(ε / 32 < ‖z - p‖ ∧ ‖z - p‖ < ε / 4) := hz 0
    have hcont : Continuous fun z' : ℂ => ‖z' - p‖ := by fun_prop
    by_cases h : ε / 4 ≤ ‖z - p‖
    · refine (M.conv z fun e => hz e.succ).congr ?_
      filter_upwards [(hcont.tendsto z).eventually_const_lt (show ε / 8 < ‖z - p‖ by linarith)]
        with z' hz' n using hout' n z' hz'.le
    · have h1 : ‖z - p‖ ≤ ε / 32 := by
        by_contra h2; push Not at h h2; exact h0 ⟨h2, h⟩
      have h2 : PlaneConv (fun n => Θ n) ((z - p) / τ) :=
        ⟨fun _ => 1, fun _ => 0, fun _ => one_pos, by simpa using hconv ((z - p) / τ)⟩
      refine (h2.affine hτ hr fun n => b n i₀).congr ?_
      filter_upwards [(hcont.tendsto z).eventually_lt_const (show ‖z - p‖ < ε / 16 by linarith)]
        with z' hz' n
      have := hin n (z' - p) hz'.le
      rwa [add_sub_cancel] at this

end Insert

/-! ## 4. The model plane -/

/-- **The model plane exists for a subsequence.** -/
theorem exists_planeModel {I : Type} [Finite I] [Nontrivial I] (b : ℕ → I → ℂ)
    (hb : ∀ n, Injective (b n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (PlaneModel fun n => b (φ n)) := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card I = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing I with
  | _ k ih =>
  obtain ⟨φ₁, hφ₁, h𝔎⟩ := exists_clusterSystem b hb
  set b₁ := fun n => b (φ₁ n) with hb₁
  obtain ⟨𝔎⟩ := h𝔎
  -- a least cluster
  obtain ⟨C, hCm, hmin⟩ := 𝔎.clusters.exists_min_image Finset.card ⟨_, 𝔎.univ_mem⟩
  have hC := 𝔎.nontrivial C hCm
  have hwC : ∀ i ∈ C, ∀ j ∈ C, 𝔎.w C i = 𝔎.w C j → i = j := fun i hi j hj h =>
    ((𝔎.w_eq_iff C hCm i hi j hj).1 h).resolve_right fun ⟨C', h1, h2, _⟩ =>
      absurd (hmin C' h1) (not_le.2 (Finset.card_lt_card h2))
  have hb₁i : ∀ n, Injective (b₁ n) := fun n => hb _
  let r : ℕ → ℝ := fun n => clusterDiam (b₁ n) C
  have hr : ∀ n, 0 < r n := fun n => clusterDiam_pos (hb₁i n) hC
  set i₀ := 𝔎.centre C with hi₀d
  have hi₀ : i₀ ∈ C := 𝔎.centre_mem C hCm
  by_cases hun : C = Finset.univ
  · -- one cluster
    have hmem : ∀ i, i ∈ C := fun i => hun ▸ Finset.mem_univ i
    obtain ⟨N, ⟨M⟩⟩ := exists_planeModel_single (b := b₁) (s := fun n => b₁ n i₀) (r := r) (w := 𝔎.w C) hr
      (fun i j h => hwC i (hmem i) j (hmem j) h)
      (fun n i j => dist_le_clusterDiam _ (hmem i) (hmem j)) (fun i => 𝔎.tendsto_w C hCm i (hmem i))
    exact ⟨fun n => φ₁ (n + N), fun a a' h => hφ₁ (Nat.add_lt_add_right h N), ⟨M⟩⟩
  · -- the other points
    obtain ⟨j₀, hj₀⟩ : ∃ j, j ∉ C := by
      by_contra h
      push Not at h
      exact hun (Finset.eq_univ_iff_forall.2 h)
    let I' : Type := {i // i ∉ C ∨ i = i₀}
    have hnt : Nontrivial I' := ⟨⟨⟨i₀, Or.inr rfl⟩, ⟨j₀, Or.inl hj₀⟩, fun h => hj₀ (by
      have h2 : i₀ = j₀ := congrArg Subtype.val h
      rw [← h2]; exact hi₀)⟩⟩
    have hcard : Fintype.card I' < k := by
      obtain ⟨j, hj, hji⟩ := hC.exists_ne i₀
      rw [← hk]
      exact Fintype.card_subtype_lt (x := j) fun h => h.elim (fun h => h hj) hji
    obtain ⟨φ₂, hφ₂, ⟨M⟩⟩ := ih _ hcard (fun n (i : I') => b₁ n i.1)
      (fun n i j h => Subtype.ext (hb₁i n h)) inferInstance rfl
    -- moving the points of the cluster
    obtain ⟨η, R₀, Θ, hη, hR₀, hwR, hsep, hnear, hfar, hconv⟩ :=
      exists_pointMoves (K := C) (x := fun n i => (b₁ (φ₂ n) i.1 - b₁ (φ₂ n) i₀) / (r (φ₂ n) : ℂ))
        (w := fun i => 𝔎.w C i.1) (fun i j h => Subtype.ext (hwC i.1 i.2 j.1 j.2 h))
        (fun i => (𝔎.tendsto_w C hCm i.1 i.2).comp hφ₂.tendsto_atTop)
    have hr0 : ∀ n, (r n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hr n).ne'
    set k₀ : I' := ⟨i₀, Or.inr rfl⟩ with hk₀
    set τ := M.ε / (64 * R₀) with hτd
    have hτ : 0 < τ := div_pos M.ε_pos (by linarith)
    -- the neck becomes long
    have hlam0 : Tendsto (fun n => r (φ₂ n) / (M.α n k₀ * τ)) atTop (𝓝 0) := by
      obtain ⟨c, hc, hlow⟩ := M.lower
      have h1 : Tendsto (fun n => (∑ j : {j // j ∉ C}, r (φ₂ n) / ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖) *
          (1 / (c * τ))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => ∑ j : {j // j ∉ C}, r (φ₂ n) / ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖) atTop
            (𝓝 (∑ _j : {j // j ∉ C}, (0 : ℝ))) :=
          tendsto_finsetSum _ fun j _ => (𝔎.small C hCm i₀ hi₀ j.1 j.2).comp hφ₂.tendsto_atTop
        simpa using h2.mul_const (1 / (c * τ))
      refine squeeze_zero (fun n => div_nonneg (hr _).le (mul_nonneg (M.α_pos _ _).le hτ.le)) (fun n => ?_) h1
      obtain ⟨j, hj, h⟩ := hlow n k₀
      have hjC : j.1 ∉ C := j.2.resolve_right fun h => hj (Subtype.ext h)
      have hd : 0 < ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 ((hb₁i _).ne fun h => hj (Subtype.ext h.symm)))
      have h2 : r (φ₂ n) / ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖ ≤
          ∑ j : {j // j ∉ C}, r (φ₂ n) / ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖ :=
        Finset.single_le_sum (f := fun j : {j // j ∉ C} => r (φ₂ n) / ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖)
          (fun _ _ => div_nonneg (hr _).le (norm_nonneg _)) (Finset.mem_univ ⟨j.1, hjC⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
      calc r (φ₂ n) / (M.α n k₀ * τ) ≤ r (φ₂ n) / (c * ‖b₁ (φ₂ n) i₀ - b₁ (φ₂ n) j.1‖ * τ) :=
            div_le_div_of_nonneg_left (hr _).le (by positivity) (mul_le_mul_of_nonneg_right h hτ.le)
        _ = _ := by field_simp
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear.and (hlam0.eventually_le_const one_pos))
    have hsh : StrictMono fun n : ℕ => n + N := fun a a' h => Nat.add_lt_add_right h N
    have hres := PlaneModel.insert (b := fun n => b₁ (φ₂ (n + N))) (C := C) (i₀ := i₀) (M.comp hsh) hi₀ hC
      (r := fun n => r (φ₂ (n + N))) (fun n => hr _) (Θ := fun n => Θ (n + N)) (w := 𝔎.w C) hη hR₀
      (fun i hi => hwR ⟨i, hi⟩) (fun i hi j hj h => hsep ⟨i, hi⟩ ⟨j, hj⟩ fun h' => h (congrArg Subtype.val h'))
      (fun n i hi u hu => by
        rw [(hN _ (Nat.le_add_left _ _)).1 ⟨i, hi⟩ u hu, mul_add, mul_div_cancel₀ _ (hr0 _)]; ring)
      (fun n => hfar _) (fun z => (hconv z).comp_index (tendsto_add_atTop_nat N))
      (fun n i hi j hj => dist_le_clusterDiam _ hi hj)
      (fun n => (hN _ (Nat.le_add_left _ _)).2) (hlam0.comp (tendsto_add_atTop_nat N))
    exact ⟨fun n => φ₁ (φ₂ (n + N)), hφ₁.comp (hφ₂.comp hsh), hres⟩

end GWMemoir.General
