import GWMemoir.General.ScParametrix

/-!
# Families of operators with uniform parametrices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4–§4.5: the functional
analysis behind Propositions 4.23–4.25.  The linearized filled sections depend on the gluing
parameters only strongly, not in the operator norm.  This file contains the abstract part: what
follows on one level `m` for a family `T p : E → F` of sc-operators, near a parameter `p₀`, from
left and right parametrices which are bounded independently of `p`, whose remainders are the sum of
an operator raising the level, bounded independently of `p`, and of an operator of small norm.  The
parametrices themselves are not required to depend continuously on `p`.

## Definitions

* `StronglyContAt A p₀`: `(p, x) ↦ A p x` is continuous at `(p₀, x)` for every `x`.
* `LeftParametrixAt T p₀ m`: `G_p T_p = 1 + S_p + ι K_p` on level `m`, for `p` near `p₀`.
* `RightParametrixAt T p₀ m`: `T_p G_p = 1 + S_p + ι K_p` on level `m`, for `p` near `p₀`.

## Main results

* `StronglyContAt.exists_bound`, `StronglyContAt.tendsto_comp_compact`, `StronglyContAt.of_dense`.
* **`LeftParametrixAt.exists_estimate`**: `‖h‖ ≤ C (‖T_p h‖ + ‖ι K_p h‖)`, uniformly in `p`.
* **`LeftParametrixAt.exists_subseq`**: the compactness property in the third part of
  Proposition 4.23, for the linear family.
* **`isRegularizing_of_leftParametrixAt`**, **`isScFredholm_of_parametrixAt`**.
* **`exists_uniform_inverse`**: if `E = ker T_{p₀} ⊕ X` and `F = range T_{p₀} ⊕ C`, then
  `(x, c) ↦ T_p x + c`, `X ⊕ C → F`, is invertible on level `m` for `p` near `p₀`, with inverses
  bounded independently of `p`.
* **`fredholmIndex_eventually_eq`**: the index of `T_p` is that of `T_{p₀}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module Metric Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Strongly continuous families -/

section Strong

variable {P : Type*} [TopologicalSpace P] {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Strong continuity at a parameter**: `(p, x) ↦ A p x` is continuous at all points
`(p₀, x)`. -/
def StronglyContAt (A : P → V →L[ℝ] W) (p₀ : P) : Prop :=
  ∀ x, Tendsto (fun q : P × V => A q.1 q.2) (𝓝 (p₀, x)) (𝓝 (A p₀ x))

variable {A : P → V →L[ℝ] W} {p₀ : P}

lemma StronglyContAt.tendsto_apply (h : StronglyContAt A p₀) (x : V) :
    Tendsto (fun p => A p x) (𝓝 p₀) (𝓝 (A p₀ x)) := by
  have h1 : Tendsto (fun p : P => (p, x)) (𝓝 p₀) (𝓝 (p₀, x)) :=
    (continuous_id.prodMk continuous_const).tendsto p₀
  exact (h x).comp h1

/-- Strongly continuous families are bounded near the parameter. -/
theorem StronglyContAt.exists_bound (h : StronglyContAt A p₀) :
    ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ‖A p‖ ≤ C := by
  have h0 := h 0
  rw [map_zero] at h0
  have h1 : ∀ᶠ q : P × V in 𝓝 (p₀, 0), ‖A q.1 q.2‖ < 1 := by
    have := h0.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const one_pos
  rw [nhds_prod_eq] at h1
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨2 / r, by positivity, hpa.mono fun p hp => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖A p ((r / 2 / ‖x‖) • x)‖ < 1 := hab hp (hball (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx'.ne']
    linarith))
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_lt_one hx'] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith

/-- **Strong continuity is uniform on compact sets.** -/
theorem StronglyContAt.eventually_forall_compact (h : StronglyContAt A p₀) {Q : Set V}
    (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ Q, ‖A p x - A p₀ x‖ < ε := by
  refine hQ.eventually_forall_of_forall_eventually fun x _ => ?_
  have h1 : Tendsto (fun q : P × V => A q.1 q.2 - A p₀ q.2) (𝓝 (p₀, x)) (𝓝 0) := by
    have h2 : Tendsto (fun q : P × V => A p₀ q.2) (𝓝 (p₀, x)) (𝓝 (A p₀ x)) :=
      ((A p₀).continuous.comp continuous_snd).tendsto (p₀, x)
    simpa using (h x).sub h2
  have := h1.norm
  rw [norm_zero] at this
  exact this.eventually_lt_const hε

/-- **Strong continuity becomes continuity in norm after composition with a compact operator.** -/
theorem StronglyContAt.tendsto_comp_compact (h : StronglyContAt A p₀) {K : U →L[ℝ] V}
    (hK : IsCompactOperator K) :
    Tendsto (fun p => ‖(A p - A p₀).comp K‖) (𝓝 p₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Q, hQ, hKQ⟩ := hK.image_closedBall_subset_compact (𝕜₁ := ℝ) (f := (K : U →ₗ[ℝ] V)) 1
  filter_upwards [h.eventually_forall_compact hQ (half_pos hε)] with p hp
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
  exact (hp (K x) (hKQ ⟨x, by simp [hx], rfl⟩)).le

/-- A locally bounded family which converges on a dense set is strongly continuous. -/
theorem StronglyContAt.of_dense {C : ℝ} (hC : ∀ᶠ p in 𝓝 p₀, ‖A p‖ ≤ C) {D : Set V} (hD : Dense D)
    (h : ∀ x ∈ D, Tendsto (fun p => A p x) (𝓝 p₀) (𝓝 (A p₀ x))) : StronglyContAt A p₀ := by
  intro x
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC.self_of_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : C * δ ≤ ε / 4 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 (hD x) δ hδ0
  have e1 : ∀ᶠ p in 𝓝 p₀, ‖A p y - A p₀ y‖ < ε / 4 := by
    have := ((h y hyD).sub_const (A p₀ y)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [(hC.and e1).prod_mk (Metric.ball_mem_nhds x hδ0)] with q hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  have h4 : ‖q.2 - x‖ < δ := by rw [← dist_eq_norm]; exact h3
  have h5 : ‖x - y‖ < δ := by rw [← dist_eq_norm]; exact hy
  have b1 : ‖A q.1 (q.2 - x)‖ ≤ ε / 4 := ((A q.1).le_of_opNorm_le h1 _).trans
    ((mul_le_mul_of_nonneg_left h4.le hC0).trans hCδ)
  have b2 : ‖A q.1 (x - y)‖ ≤ ε / 4 := ((A q.1).le_of_opNorm_le h1 _).trans
    ((mul_le_mul_of_nonneg_left h5.le hC0).trans hCδ)
  have b3 : ‖A p₀ (y - x)‖ ≤ ε / 4 := ((A p₀).le_of_opNorm_le hC.self_of_nhds _).trans
    ((mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact h5.le) hC0).trans hCδ)
  rw [dist_eq_norm]
  have e : A q.1 q.2 - A p₀ x =
      A q.1 (q.2 - x) + A q.1 (x - y) + (A q.1 y - A p₀ y) + A p₀ (y - x) := by
    simp only [map_sub]; abel
  rw [e]
  have t1 := norm_add_le (A q.1 (q.2 - x) + A q.1 (x - y) + (A q.1 y - A p₀ y)) (A p₀ (y - x))
  have t2 := norm_add_le (A q.1 (q.2 - x) + A q.1 (x - y)) (A q.1 y - A p₀ y)
  have t3 := norm_add_le (A q.1 (q.2 - x)) (A q.1 (x - y))
  linarith

end Strong

/-! ## 2. Uniform parametrices -/

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

/-- **A uniform left parametrix** on level `m` near `p₀`: `G_p T_p = 1 + S_p + ι K_p` on `E_m`, where
`G_p : F_m → E_m` also maps `F_{m+1}` to `E_{m+1}`, `K_p : E_m → E_{m+1}`, all bounded
independently of `p`, and `S_p → 0` in norm, `S_{p₀} = 0`. -/
structure LeftParametrixAt (T : P → ScOperator E F) (p₀ : P) (m : ℕ) where
  /-- The common bound. -/
  C : ℝ
  /-- The parametrix. -/
  G : P → F m →L[ℝ] E m
  /-- The parametrix on the next level. -/
  G' : P → F (m + 1) →L[ℝ] E (m + 1)
  /-- The remainder raising the level. -/
  K : P → E m →L[ℝ] E (m + 1)
  /-- The small remainder. -/
  S : P → E m →L[ℝ] E m
  bound : ∀ᶠ p in 𝓝 p₀, ‖G p‖ ≤ C ∧ ‖G' p‖ ≤ C ∧ ‖K p‖ ≤ C
  incl_G : ∀ᶠ p in 𝓝 p₀, ∀ y, E.incl m (G' p y) = G p (F.incl m y)
  left_inv : ∀ᶠ p in 𝓝 p₀, ∀ x, G p (T p m x) = x + S p x + E.incl m (K p x)
  small : Tendsto (fun p => ‖S p‖) (𝓝 p₀) (𝓝 0)
  small_self : S p₀ = 0

/-- **A uniform right parametrix** on level `m` near `p₀`: `T_p G_p = 1 + S_p + ι K_p` on `F_m`, where
`G_p : F_m → E_m` and `K_p : F_m → F_{m+1}` are bounded independently of `p`, and `S_p → 0` in
norm, `S_{p₀} = 0`. -/
structure RightParametrixAt (T : P → ScOperator E F) (p₀ : P) (m : ℕ) where
  /-- The common bound. -/
  C : ℝ
  /-- The parametrix. -/
  G : P → F m →L[ℝ] E m
  /-- The remainder raising the level. -/
  K : P → F m →L[ℝ] F (m + 1)
  /-- The small remainder. -/
  S : P → F m →L[ℝ] F m
  bound : ∀ᶠ p in 𝓝 p₀, ‖G p‖ ≤ C ∧ ‖K p‖ ≤ C
  right_inv : ∀ᶠ p in 𝓝 p₀, ∀ y, T p m (G p y) = y + S p y + F.incl m (K p y)
  small : Tendsto (fun p => ‖S p‖) (𝓝 p₀) (𝓝 0)
  small_self : S p₀ = 0

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ}

lemma LeftParametrixAt.C_nonneg (L : LeftParametrixAt T p₀ m) : 0 ≤ L.C :=
  (norm_nonneg _).trans L.bound.self_of_nhds.1

lemma RightParametrixAt.C_nonneg (R : RightParametrixAt T p₀ m) : 0 ≤ R.C :=
  (norm_nonneg _).trans R.bound.self_of_nhds.1

/-- **The uniform a-priori estimate**: `‖h‖_m ≤ C (‖T_p h‖_m + ‖K_p h‖_m)` for `p` near `p₀`, with `C`
independent of `p`. -/
theorem LeftParametrixAt.exists_estimate (L : LeftParametrixAt T p₀ m) :
    ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∀ h : E m, ‖h‖ ≤ C * (‖T p m h‖ + ‖E.incl m (L.K p h)‖) := by
  have hC := L.C_nonneg
  refine ⟨2 * (L.C + 1), by positivity, ?_⟩
  filter_upwards [L.bound, L.left_inv, L.small.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with p hb hl hs h
  have e : h = L.G p (T p m h) - L.S p h - E.incl m (L.K p h) := by rw [hl h]; abel
  have h1 : ‖h‖ ≤ ‖L.G p (T p m h)‖ + ‖L.S p h‖ + ‖E.incl m (L.K p h)‖ := by
    conv_lhs => rw [e]
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have h2 : ‖L.G p (T p m h)‖ ≤ L.C * ‖T p m h‖ := (L.G p).le_of_opNorm_le hb.1 _
  have h3 : ‖L.S p h‖ ≤ 1 / 2 * ‖h‖ := (L.S p).le_of_opNorm_le hs.le _
  have h4 := norm_nonneg (T p m h)
  have h5 := norm_nonneg (E.incl m (L.K p h))
  nlinarith

/-- **Compactness for the linear family** (the third part of Proposition 4.23): if `p_j → p₀`, the
`h_j` are bounded on level `m`, and `T_{p_j} h_j = y_j + z_j` with `y_j → y` on level `m` and `z_j`
bounded on level `m + 1`, then a subsequence of `h_j` converges on level `m`. -/
theorem LeftParametrixAt.exists_subseq (L : LeftParametrixAt T p₀ m) {p : ℕ → P}
    (hp : Tendsto p atTop (𝓝 p₀)) {h : ℕ → E m} {B : ℝ} (hh : ∀ j, ‖h j‖ ≤ B)
    {y : ℕ → F m} (hy : Tendsto y atTop (𝓝 0))
    {z : ℕ → F (m + 1)} (hz : ∀ j, ‖z j‖ ≤ B)
    (hT : ∀ j, T (p j) m (h j) = y j + F.incl m (z j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h₀, Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  have hC := L.C_nonneg
  have hB : 0 ≤ B := (norm_nonneg _).trans (hh 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hp.eventually (L.bound.and (L.incl_G.and L.left_inv)))
  obtain ⟨Q, hQ, hKQ⟩ := (E.incl_isCompactOperator m).image_closedBall_subset_compact (𝕜₁ := ℝ)
    (f := (E.incl m : E (m + 1) →ₗ[ℝ] E m)) (L.C * B + L.C * B)
  set w : ℕ → E (m + 1) := fun j => L.G' (p j) (z j) - L.K (p j) (h j) with hw
  have hwQ : ∀ j, E.incl m (w (j + N)) ∈ Q := fun j => hKQ ⟨w (j + N), by
    obtain ⟨⟨-, b1, b2⟩, -, -⟩ := hN (j + N) (by omega)
    rw [mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((L.G' _).le_of_opNorm_le b1 _).trans (mul_le_mul_of_nonneg_left (hz _) hC)
    · exact ((L.K _).le_of_opNorm_le b2 _).trans (mul_le_mul_of_nonneg_left (hh _) hC), rfl⟩
  obtain ⟨h₀, -, φ, hφ, hlim⟩ := hQ.tendsto_subseq hwQ
  refine ⟨fun j => φ j + N, fun a b hab => by simpa using hφ hab, h₀, ?_⟩
  have hφN : Tendsto (fun j => φ j + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have e : ∀ j, h (φ j + N) = E.incl m (w (φ j + N)) + (L.G (p (φ j + N)) (y (φ j + N)) -
      L.S (p (φ j + N)) (h (φ j + N))) := fun j => by
    obtain ⟨-, h1, h2⟩ := hN (φ j + N) (by omega)
    have := h2 (h (φ j + N))
    rw [hT, map_add, ← h1] at this
    simp only [hw, map_sub]
    rw [← sub_eq_iff_eq_add'.2 this]
    abel
  have l1 : Tendsto (fun j => L.G (p (φ j + N)) (y (φ j + N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => L.C * ‖y (φ j + N)‖) (fun j =>
      (L.G _).le_of_opNorm_le (hN (φ j + N) (by omega)).1.1 _) ?_
    simpa using ((hy.comp hφN).norm).const_mul L.C
  have l2 : Tendsto (fun j => L.S (p (φ j + N)) (h (φ j + N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j => ‖L.S (p (φ j + N))‖ * B) (fun j =>
      ((L.S _).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh _) (norm_nonneg _))) ?_
    simpa using ((L.small.comp (hp.comp hφN)).mul_const B)
  have := hlim.add (l1.sub l2)
  simp only [sub_zero, add_zero] at this
  exact this.congr fun j => (e j).symm

/-- **Regularization at `p₀`.** -/
theorem isRegularizing_of_leftParametrixAt (L : ∀ m, LeftParametrixAt T p₀ m) :
    (T p₀).IsRegularizing := by
  intro m e he
  have key : ∀ j ≤ m, e ∈ range (E.toBase j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨e, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨x, hx⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := ScOperator.range_toBase_mono F hj he
      have h1 : T p₀ j x = F.incl j y := F.toBase_injective j (by
        rw [ScOperator.toBase_comm, hx, ← hy]; rfl)
      have h2 := (L j).left_inv.self_of_nhds x
      rw [h1, ← (L j).incl_G.self_of_nhds, (L j).small_self, zero_apply, add_zero] at h2
      refine ⟨(L j).G' p₀ y - (L j).K p₀ x, ?_⟩
      rw [ScScale.toBase_succ, map_sub, h2, add_sub_cancel_right, hx]
  exact key m le_rfl

/-- **The operators at `p₀` are sc-Fredholm**, with the same index on every level. -/
theorem isScFredholm_of_parametrixAt (L : ∀ m, LeftParametrixAt T p₀ m)
    (R : RightParametrixAt T p₀ 0) :
    IsScFredholm (T p₀) ∧
      ∀ m, (T p₀ m).IsFredholm ∧ fredholmIndex (T p₀ m) = fredholmIndex (T p₀ 0) := by
  refine isScFredholm_of_isRegularizing_index ?_ (isRegularizing_of_leftParametrixAt L)
  have c1 : IsCompactOperator ((E.incl 0).comp ((L 0).K p₀)) :=
    (E.incl_isCompactOperator 0).comp_clm _
  have c2 : IsCompactOperator ((F.incl 0).comp (R.K p₀)) := (F.incl_isCompactOperator 0).comp_clm _
  have e1 : ((L 0).G p₀).comp (T p₀ 0) = 1 + (E.incl 0).comp ((L 0).K p₀) := by
    ext1 x
    have := (L 0).left_inv.self_of_nhds x
    rw [(L 0).small_self, zero_apply, add_zero] at this
    exact this
  have e2 : (T p₀ 0).comp (R.G p₀) = 1 + (F.incl 0).comp (R.K p₀) := by
    ext1 x
    have := R.right_inv.self_of_nhds x
    rw [R.small_self, zero_apply, add_zero] at this
    exact this
  have hker : FiniteDimensional ℝ (T p₀ 0).ker := by
    have : FiniteDimensional ℝ (((L 0).G p₀).comp (T p₀ 0)).ker := by
      rw [e1]; exact finiteDimensional_ker_one_add c1
    refine Submodule.finiteDimensional_of_le (S₂ := (((L 0).G p₀).comp (T p₀ 0)).ker) fun x hx => ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    change (L 0).G p₀ (T p₀ 0 x) = 0
    rw [hx, map_zero]
  have hle : ((T p₀ 0).comp (R.G p₀)).range ≤ (T p₀ 0).range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨R.G p₀ y, rfl⟩
  have hcl₂ : IsClosed (((T p₀ 0).comp (R.G p₀)).range : Set (F 0)) := by
    rw [e2]; exact isClosed_range_one_add c2
  have hcofg₂ : ((T p₀ 0).comp (R.G p₀)).range.CoFG := by
    rw [e2]; exact coFG_range_one_add c2
  exact isFredholm_of_banach _ hker
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hcl₂ hle) (hcofg₂.of_le hle)

/-! ## 3. Uniform inverses -/

section Inverse

variable (T) in
/-- `(x, c) ↦ T_p x + c`, from `X ⊕ C` to `F`, on level `m`. -/
def stabOp (X : Submodule ℝ (E 0)) (C : Submodule ℝ (F 0)) (m : ℕ) (p : P) :
    (E.levelSub X m × F.levelSub C m) →L[ℝ] F m :=
  ((T p m).comp (E.levelSub X m).subtypeL).coprod (F.levelSub C m).subtypeL

lemma stabOp_apply (X : Submodule ℝ (E 0)) (C : Submodule ℝ (F 0)) (m : ℕ) (p : P)
    (q : E.levelSub X m × F.levelSub C m) :
    stabOp T X C m p q = T p m q.1 + q.2 := by
  simp [stabOp]

lemma stabOp_strong (X : Submodule ℝ (E 0)) (C : Submodule ℝ (F 0))
    (hT : StronglyContAt (fun p => T p m) p₀) : StronglyContAt (stabOp T X C m) p₀ := by
  intro q
  simp only [stabOp_apply]
  refine Tendsto.add ?_ ?_
  · have h1 : Tendsto (fun r : P × (E.levelSub X m × F.levelSub C m) => (r.1, (r.2.1 : E m)))
        (𝓝 (p₀, q)) (𝓝 (p₀, (q.1 : E m))) := by
      have : Continuous (fun r : P × (E.levelSub X m × F.levelSub C m) =>
          (r.1, (r.2.1 : E m))) := by fun_prop
      exact this.tendsto (p₀, q)
    exact (hT (q.1 : E m)).comp h1
  · have : Continuous (fun r : P × (E.levelSub X m × F.levelSub C m) => (r.2.2 : F m)) := by
      fun_prop
    exact this.tendsto (p₀, q)

private lemma finite_levelSub (E : ScBanach) (A : Submodule ℝ (E 0)) [FiniteDimensional ℝ A]
    (m : ℕ) : FiniteDimensional ℝ (E.levelSub A m) :=
  FiniteDimensional.of_injective ((E.toBase m : E m →ₗ[ℝ] E 0).restrict
    (p := E.levelSub A m) (q := A) fun _ hx => hx)
    fun _ _ hxy => Subtype.ext (E.toBase_injective m (congrArg Subtype.val hxy))

/-- At `p₀` the stabilized operator is bijective on every level. -/
lemma stabOp_bijective (s : ScFredholmSplitting (T p₀)) (m : ℕ) :
    Bijective (stabOp T s.X s.C m p₀) := by
  have hc := s.splitF.2.2 m
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, c⟩ h
    rw [stabOp_apply] at h
    have h1 : T p₀ m x ∈ F.levelSub s.Y m := (s.bijOn m).mapsTo x.2
    have h2 : (c : F m) ∈ F.levelSub s.Y m := by
      rw [← neg_eq_iff_add_eq_zero.2 h]; exact neg_mem h1
    have h3 : (c : F m) = 0 := Submodule.disjoint_def.1 hc.disjoint _ c.2 h2
    rw [h3, add_zero] at h
    have h4 : (x : E m) = 0 := (s.bijOn m).injOn x.2 (zero_mem _) (by rw [h, map_zero])
    exact Prod.ext (Subtype.ext h4) (Subtype.ext h3)
  · intro y
    obtain ⟨c, hc', z, hz, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : y ∈ _)
    obtain ⟨x, hx, rfl⟩ := (s.bijOn m).surjOn hz
    exact ⟨(⟨x, hx⟩, ⟨c, hc'⟩), by rw [stabOp_apply]; exact add_comm _ _⟩

private lemma complete_levelSub (E : ScBanach) {A : Submodule ℝ (E 0)}
    (hA : IsClosed (A : Set (E 0))) (m : ℕ) : CompleteSpace (E.levelSub A m) := by
  have := E.isClosed_levelSub hA m
  infer_instance

/-- **The lower bound**, uniformly in `p`. -/
private lemma stabOp_lower (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) :
    ∃ δ, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀, ∀ q, δ * ‖q‖ ≤ ‖stabOp T s.X s.C m p q‖ := by
  have := s.finite_C
  have := complete_levelSub E s.splitE.2.1.1 m
  have := complete_levelSub F s.splitF.1.1 m
  have fC := finite_levelSub F s.C m
  have hC := L.C_nonneg
  -- the bound at `p₀`
  let e₀ := ContinuousLinearEquiv.ofBijective (stabOp T s.X s.C m p₀)
    (LinearMap.ker_eq_bot.2 (stabOp_bijective s m).1) (LinearMap.range_eq_top.2 (stabOp_bijective s m).2)
  obtain ⟨b, hb, hb₀⟩ : ∃ b, 0 < b ∧ ∀ q, ‖q‖ ≤ b * ‖stabOp T s.X s.C m p₀ q‖ := by
    set i₀ : F m →L[ℝ] (E.levelSub s.X m × F.levelSub s.C m) := e₀.symm.toContinuousLinearMap with hi₀
    refine ⟨‖i₀‖ + 1, by positivity, fun q => ?_⟩
    have h1 : i₀ (stabOp T s.X s.C m p₀ q) = q := e₀.symm_apply_apply q
    calc ‖q‖ = ‖i₀ (stabOp T s.X s.C m p₀ q)‖ := by rw [h1]
      _ ≤ ‖i₀‖ * ‖stabOp T s.X s.C m p₀ q‖ := i₀.le_opNorm _
      _ ≤ _ := by gcongr; linarith
  -- the elements of `C` lie in the next level
  obtain ⟨j, hj⟩ : ∃ j : F.levelSub s.C m →L[ℝ] F (m + 1), ∀ c, F.incl m (j c) = c := by
    have h1 : ∀ c : F.levelSub s.C m, ∃ y : F (m + 1), F.incl m y = c := fun c => by
      obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 (s.C_le_smooth c.2) (m + 1)
      exact ⟨y, F.toBase_injective m hy⟩
    choose g hg using h1
    let gl : F.levelSub s.C m →ₗ[ℝ] F (m + 1) :=
      ⟨⟨g, fun a b => F.incl_injective m (by rw [map_add, hg, hg, hg]; rfl)⟩,
        fun a b => F.incl_injective m (by rw [RingHom.id_apply, map_smul, hg, hg]; rfl)⟩
    exact ⟨LinearMap.toContinuousLinearMap gl, hg⟩
  obtain ⟨M, hM0, hM⟩ := (hT.exists_bound)
  set r : ℝ := L.C + L.C * ‖j‖ with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨Q₀, hQ₀, hKQ⟩ := (E.incl_isCompactOperator m).image_closedBall_subset_compact (𝕜₁ := ℝ)
    (f := (E.incl m : E (m + 1) →ₗ[ℝ] E m)) r
  set c₁ : ℝ := 1 + 2 * M * L.C with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set ε : ℝ := 1 / (4 * b * (1 + 2 * M)) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨1 / (4 * b * c₁), by positivity, ?_⟩
  filter_upwards [L.bound, L.left_inv, L.incl_G, L.small.eventually_lt_const hε0, hM,
    hT.eventually_forall_compact hQ₀ hε0] with p hbd hl hG hS hMp hQ
  -- it suffices to treat unit vectors
  have unit : ∀ q, ‖q‖ = 1 → 1 / (4 * b * c₁) ≤ ‖stabOp T s.X s.C m p q‖ := by
    rintro ⟨x, c⟩ hq
    have hx : ‖(x : E m)‖ ≤ 1 := hq ▸ (norm_fst_le (x, c))
    have hc : ‖c‖ ≤ 1 := hq ▸ (norm_snd_le (x, c))
    set y := stabOp T s.X s.C m p (x, c) with hy
    have hy' : T p m x + c = y := by rw [hy, stabOp_apply]
    set w : E (m + 1) := -(L.K p x) - L.G' p (j c) with hw
    have hwQ : E.incl m w ∈ Q₀ := hKQ ⟨w, by
      rw [mem_closedBall_zero_iff]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]
        exact ((L.K p).le_of_opNorm_le hbd.2.2 _).trans (by nlinarith)
      · refine ((L.G' p).le_of_opNorm_le hbd.2.1 _).trans (mul_le_mul_of_nonneg_left ?_ hC)
        exact ((j.le_opNorm c).trans (by nlinarith [norm_nonneg j])), rfl⟩
    have e1 : (x : E m) - E.incl m w = L.G p y - L.S p x := by
      have h1 := hl x
      have h2 : L.G p y = L.G p (T p m x) + E.incl m (L.G' p (j c)) := by
        rw [hG, hj, ← map_add, hy']
      rw [h2, h1, hw, map_sub, map_neg]; abel
    have n1 : ‖(x : E m) - E.incl m w‖ ≤ L.C * ‖y‖ + ε := by
      rw [e1]
      refine (norm_sub_le _ _).trans (add_le_add ((L.G p).le_of_opNorm_le hbd.1 _) ?_)
      exact ((L.S p).le_of_opNorm_le hS.le _).trans (by nlinarith)
    have e2 : stabOp T s.X s.C m p₀ (x, c) = y - (T p m (E.incl m w) - T p₀ m (E.incl m w)) -
        T p m (x - E.incl m w) + T p₀ m (x - E.incl m w) := by
      have h1 : ∀ w' : E m, T p₀ m x + c = (T p m x + c) - (T p m w' - T p₀ m w') -
          T p m (x - w') + T p₀ m (x - w') := fun w' => by rw [map_sub, map_sub]; abel
      rw [stabOp_apply, ← hy']
      exact h1 _
    have n2 := hQ _ hwQ
    have n3 : ‖T p m (x - E.incl m w)‖ ≤ M * (L.C * ‖y‖ + ε) :=
      ((T p m).le_of_opNorm_le hMp _).trans (mul_le_mul_of_nonneg_left n1 hM0.le)
    have n4 : ‖T p₀ m (x - E.incl m w)‖ ≤ M * (L.C * ‖y‖ + ε) :=
      ((T p₀ m).le_of_opNorm_le hM.self_of_nhds _).trans (mul_le_mul_of_nonneg_left n1 hM0.le)
    have n5 : ‖stabOp T s.X s.C m p₀ (x, c)‖ ≤ ‖y‖ + ε + M * (L.C * ‖y‖ + ε) +
        M * (L.C * ‖y‖ + ε) := by
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add le_rfl n2.le)) n3)) n4)
    have n6 := hb₀ (x, c)
    rw [hq] at n6
    have n7 : 1 / b ≤ c₁ * ‖y‖ + (1 + 2 * M) * ε := by
      rw [div_le_iff₀ hb]
      calc (1 : ℝ) ≤ b * ‖stabOp T s.X s.C m p₀ (x, c)‖ := n6
        _ ≤ b * (‖y‖ + ε + M * (L.C * ‖y‖ + ε) + M * (L.C * ‖y‖ + ε)) := by gcongr
        _ = _ := by rw [hc₁]; ring
    have n8 : (1 + 2 * M) * ε = 1 / (4 * b) := by rw [hε]; field_simp
    rw [n8] at n7
    have n9 : 1 / (4 * b) ≤ c₁ * ‖y‖ := by
      have h1 : 1 / b = 4 * (1 / (4 * b)) := by field_simp
      have h2 : 0 < 1 / (4 * b) := by positivity
      linarith
    calc 1 / (4 * b * c₁) = 1 / (4 * b) / c₁ := by rw [div_div]
      _ ≤ ‖y‖ := by rw [div_le_iff₀ hc₁0]; linarith
  intro q
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  have := unit (‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq'.ne'])
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hq'] at this
  exact this

private lemma surjective_of_approx {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {H : V →L[ℝ] W} {B : W →L[ℝ] V}
    {t : W →L[ℝ] W} (h : ∀ y, H (B y) = y + t y) (ht : ‖t‖ < 1) : Surjective H := by
  have hu : IsUnit (1 - (-t)) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  rw [sub_neg_eq_add] at hu
  obtain ⟨v, hv⟩ := hu
  intro y
  refine ⟨B ((↑v⁻¹ : W →L[ℝ] W) y), ?_⟩
  rw [h]
  have h1 : (v : W →L[ℝ] W) ((↑v⁻¹ : W →L[ℝ] W) y) = y := by
    change ((v : W →L[ℝ] W) * (↑v⁻¹ : W →L[ℝ] W)) y = y
    rw [Units.mul_inv]; rfl
  rw [hv] at h1
  exact h1

/-- **The stabilized operators are onto** for `p` near `p₀`. -/
private lemma stabOp_surjective (s : ScFredholmSplitting (T p₀)) (R : RightParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) :
    ∀ᶠ p in 𝓝 p₀, Surjective (stabOp T s.X s.C m p) := by
  have := s.finite_C
  have := s.finite_K
  have := complete_levelSub E s.splitE.2.1.1 m
  have := complete_levelSub F s.splitF.1.1 m
  have fK := finite_levelSub E s.K m
  have hC := R.C_nonneg
  let e₀ := ContinuousLinearEquiv.ofBijective (stabOp T s.X s.C m p₀)
    (LinearMap.ker_eq_bot.2 (stabOp_bijective s m).1) (LinearMap.range_eq_top.2 (stabOp_bijective s m).2)
  have he₀ : ∀ q, e₀ q = stabOp T s.X s.C m p₀ q := fun q => rfl
  set i₀ : F m →L[ℝ] (E.levelSub s.X m × F.levelSub s.C m) := e₀.symm.toContinuousLinearMap with hi₀
  have hi : ∀ y, stabOp T s.X s.C m p₀ (i₀ y) = y := fun y => e₀.apply_symm_apply y
  -- the projections of the splitting of `E`
  have hs : (E.levelSub s.X m).IsTopCompl (E.levelSub s.K m) :=
    Submodule.IsCompl.isTopCompl_of_isClosed (s.splitE.2.2 m).symm (E.isClosed_levelSub s.splitE.2.1.1 m)
      (E.isClosed_levelSub s.splitE.1.1 m)
  set πX : E m →L[ℝ] E.levelSub s.X m := (E.levelSub s.X m).projectionOntoL _ hs with hπX
  set πK : E m →L[ℝ] E m := (E.levelSub s.K m).projectionL _ hs.symm with hπK
  have hadd : ∀ x, (πX x : E m) = x - πK x := fun x => by
    rw [hπK, Submodule.projectionL_eq_self_sub_projectionL hs, sub_sub_cancel]; rfl
  have hK0 : ∀ x, T p₀ m (πK x) = 0 := fun x => by
    have h1 : πK x ∈ E.levelSub s.K m := Submodule.projectionL_apply_mem _ x
    rw [← s.ker_lvl m] at h1
    exact h1
  have cK : IsCompactOperator πK := by
    have : FiniteDimensional ℝ πK.range := by
      rw [hπK, Submodule.range_projectionL]; exact fK
    exact isCompactOperator_of_finiteDimensional_range πK
  have cF : IsCompactOperator (i₀.comp (F.incl m)) := (F.incl_isCompactOperator m).clm_comp i₀
  have l1 := hT.tendsto_comp_compact cK
  have l2 := (stabOp_strong s.X s.C hT).tendsto_comp_compact cF
  have l3 : Tendsto (fun p => ‖R.S p‖ + ‖(T p m - T p₀ m).comp πK‖ * R.C +
      ‖(stabOp T s.X s.C m p - stabOp T s.X s.C m p₀).comp (i₀.comp (F.incl m))‖ * R.C)
      (𝓝 p₀) (𝓝 0) := by
    simpa using (R.small.add (l1.mul_const R.C)).add (l2.mul_const R.C)
  filter_upwards [R.bound, R.right_inv, l3.eventually_lt_const one_pos] with p hb hr hlt
  refine surjective_of_approx
    (B := (πX.comp (R.G p)).prod 0 - (i₀.comp (F.incl m)).comp (R.K p))
    (t := R.S p - ((T p m - T p₀ m).comp πK).comp (R.G p) -
      ((stabOp T s.X s.C m p - stabOp T s.X s.C m p₀).comp (i₀.comp (F.incl m))).comp (R.K p))
    (fun y => ?_) ?_
  · have h1 : stabOp T s.X s.C m p (πX (R.G p y), 0) = T p m (R.G p y) - T p m (πK (R.G p y)) := by
      rw [stabOp_apply]
      change T p m (πX (R.G p y) : E m) + 0 = _
      rw [hadd, map_sub, add_zero]
    have h2 := hr y
    have h3 := hi (F.incl m (R.K p y))
    have h4 := hK0 (R.G p y)
    change stabOp T s.X s.C m p ((πX (R.G p y), 0) - i₀ (F.incl m (R.K p y))) = y + (R.S p y -
      (T p m (πK (R.G p y)) - T p₀ m (πK (R.G p y))) - (stabOp T s.X s.C m p (i₀ (F.incl m (R.K p y)))
        - stabOp T s.X s.C m p₀ (i₀ (F.incl m (R.K p y)))))
    rw [map_sub, h1, h2, h3, h4]
    abel
  · refine lt_of_le_of_lt ?_ hlt
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hb.1 (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _))

/-- **Uniform inverses** (the argument of Propositions 4.23 and 4.25 for the linear family): let
`E = ker T_{p₀} ⊕ X`, `F = C ⊕ range T_{p₀}`.  For `p` near `p₀` the operator
`(x, c) ↦ T_p x + c`, `X_m ⊕ C → F_m`, is an isomorphism, and the operators and their inverses are
bounded independently of `p`. -/
theorem exists_uniform_inverse (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m)
    (R : RightParametrixAt T p₀ m) (hT : StronglyContAt (fun p => T p m) p₀) :
    ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (E.levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      (∀ q, e q = T p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B := by
  have := s.finite_C
  have := complete_levelSub E s.splitE.2.1.1 m
  have := complete_levelSub F s.splitF.1.1 m
  obtain ⟨δ, hδ, hlow⟩ := stabOp_lower s L hT
  obtain ⟨M, hM0, hM⟩ := (stabOp_strong s.X s.C hT).exists_bound
  refine ⟨max M δ⁻¹, lt_max_of_lt_left hM0, ?_⟩
  filter_upwards [hlow, hM, stabOp_surjective s R hT] with p h1 h2 h3
  have hinj : Injective (stabOp T s.X s.C m p) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have := h1 q
    rw [hq, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hδ)
  let e := ContinuousLinearEquiv.ofBijective (stabOp T s.X s.C m p)
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 h3)
  have he : ∀ q, e q = stabOp T s.X s.C m p q := fun q => rfl
  refine ⟨e, fun q => stabOp_apply _ _ _ _ _, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (h2.trans (le_max_left _ _))
    congr 1
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left hM0.le) fun y => ?_
    have h4 := h1 (e.symm y)
    rw [← he, e.apply_symm_apply] at h4
    calc ‖e.symm y‖ ≤ δ⁻¹ * ‖y‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]; exact h4
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The index is locally constant**: for `p` near `p₀` the operator `T_p` is Fredholm on level
`m`, with the index of `T_{p₀}`. -/
theorem fredholmIndex_eventually_eq (s : ScFredholmSplitting (T p₀)) (L : LeftParametrixAt T p₀ m)
    (R : RightParametrixAt T p₀ m) (hT : StronglyContAt (fun p => T p m) p₀) :
    ∀ᶠ p in 𝓝 p₀, (T p m).IsFredholm ∧ fredholmIndex (T p m) = fredholmIndex (T p₀ m) := by
  have := s.finite_C
  have := s.finite_K
  have := complete_levelSub E s.splitE.2.1.1 m
  have := complete_levelSub F s.splitF.1.1 m
  have fK := finite_levelSub E s.K m
  have fC := finite_levelSub F s.C m
  obtain ⟨B, -, hB⟩ := exists_uniform_inverse s L R hT
  let ιX : E.levelSub s.X m →ₗ[ℝ] E m := (E.levelSub s.X m).subtype
  let ιl : E.levelSub s.X m →ₗ[ℝ] E.levelSub s.X m × F.levelSub s.C m := LinearMap.inl ℝ _ _
  have hX : HasFiniteIndex ιX := by
    refine ⟨?_, ?_⟩
    · rw [show LinearMap.ker ιX = ⊥ from Submodule.ker_subtype _]; infer_instance
    · rw [show LinearMap.range ιX = E.levelSub s.X m from Submodule.range_subtype _]
      exact FiniteDimensional.of_injective
        (Submodule.quotientEquivOfIsCompl _ _ (s.splitE.2.2 m).symm).toLinearMap
        (LinearEquiv.injective _)
  have hl : HasFiniteIndex ιl := by
    refine ⟨?_, ?_⟩
    · rw [LinearMap.ker_eq_bot.2 LinearMap.inl_injective]; infer_instance
    · rw [show LinearMap.range ιl = LinearMap.ker (LinearMap.snd ℝ (E.levelSub s.X m)
        (F.levelSub s.C m)) from LinearMap.range_inl ℝ _ _]
      exact FiniteDimensional.of_injective
        (LinearMap.quotKerEquivRange (LinearMap.snd ℝ (E.levelSub s.X m)
          (F.levelSub s.C m))).toLinearMap (LinearEquiv.injective _)
  -- the statement for one `p`
  have key : ∀ p, (∃ e : (E.levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      ∀ q, e q = T p m q.1 + q.2) →
      (T p m).IsFredholm ∧ fredholmIndex (T p m) = linIndex ιl - linIndex ιX := by
    rintro p ⟨e, he⟩
    have hcomp : (T p m : E m →ₗ[ℝ] F m) ∘ₗ ιX = (e.toLinearEquiv : _ →ₗ[ℝ] F m) ∘ₗ ιl := by
      ext x
      have := he (x, 0)
      simp only [ZeroMemClass.coe_zero, add_zero] at this
      exact this.symm
    have hfin : HasFiniteIndex ((T p m : E m →ₗ[ℝ] F m) ∘ₗ ιX) := by
      rw [hcomp]; exact hl.comp (HasFiniteIndex.equiv _)
    have hco : FiniteDimensional ℝ (F m ⧸ LinearMap.range (T p m : E m →ₗ[ℝ] F m)) := by
      have := hfin.finite_coker
      exact finiteDimensional_coker_of_comp _ ιX
    have hke : FiniteDimensional ℝ (LinearMap.ker (T p m : E m →ₗ[ℝ] F m)) := by
      have := hX.finite_coker
      refine FiniteDimensional.of_injective ((LinearMap.range ιX).mkQ ∘ₗ
        (LinearMap.ker (T p m : E m →ₗ[ℝ] F m)).subtype) ?_
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ h
      have h1 : x ∈ LinearMap.range ιX := (Submodule.Quotient.mk_eq_zero _).1 h
      obtain ⟨x', rfl⟩ := h1
      have h2 := he (x', 0)
      simp only [ZeroMemClass.coe_zero, add_zero] at h2
      have h3 : e (x', 0) = 0 := h2.trans hx
      have h4 : (x', (0 : F.levelSub s.C m)) = 0 := e.injective (h3.trans (map_zero e).symm)
      have h5 : x' = 0 := congrArg Prod.fst h4
      subst h5
      rfl
    have hTp : HasFiniteIndex (T p m : E m →ₗ[ℝ] F m) := ⟨hke, hco⟩
    have hclosed : IsClosed ((T p m).range : Set (F m)) := by
      have h1 : IsClosed (LinearMap.range ((T p m : E m →ₗ[ℝ] F m) ∘ₗ ιX) : Set (F m)) := by
        have h2 : (LinearMap.range ((T p m : E m →ₗ[ℝ] F m) ∘ₗ ιX) : Set (F m)) =
            e.symm ⁻¹' {q | q.2 = 0} := by
          rw [hcomp]
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            change (e.symm (e (x, 0))).2 = 0
            rw [e.symm_apply_apply]
          · intro hy
            refine ⟨(e.symm y).1, ?_⟩
            change e ((e.symm y).1, 0) = y
            have : ((e.symm y).1, (0 : F.levelSub s.C m)) = e.symm y := Prod.ext rfl hy.symm
            rw [this, e.apply_symm_apply]
        rw [h2]
        exact (isClosed_eq continuous_snd continuous_const).preimage e.symm.continuous
      have := hfin.finite_coker
      exact Submodule.isClosed_mono_of_finiteDimensional_quotient h1
        (LinearMap.range_comp_le_range _ _)
    refine ⟨isFredholm_of_banach _ hke hclosed hco, ?_⟩
    have i1 := linIndex_comp hX hTp
    have i2 := linIndex_comp hl (HasFiniteIndex.equiv e.toLinearEquiv)
    rw [hcomp, i2, linIndex_equiv, add_zero] at i1
    rw [fredholmIndex, i1]; ring
  have h0 := key p₀ ⟨hB.self_of_nhds.choose, hB.self_of_nhds.choose_spec.1⟩
  filter_upwards [hB] with p hp
  obtain ⟨e, he, -⟩ := hp
  have h1 := key p ⟨e, he⟩
  exact ⟨h1.1, h1.2.trans h0.2.symm⟩

end Inverse

end GWMemoir.General
