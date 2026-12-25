import SFT.Fredholm.ContractionForm

/-!
# A summand of finite dimension, and small changes of the operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.8, 4.23, 4.25; HWZ, *Polyfold and Fredholm Theory*, Proposition 1.1.11, §3.7;
Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof).

The linearization of a section over the space of buildings acts on `C ⊕ E`: `C` has finite dimension and contains the asymptotic constants, the values at the nodes and the parameters of the
gluing, `E` consists of the sections which vanish at the ends. It has the form

`S_p(c, x) = T_p x + Z x + K_p c + R_p(c, x)`,

`T_p` a family as in `Necks.op`, `Z` a fixed sc⁺-operator, `K_p : C → F` a family for which `p ↦ K_p c` is continuous at `p₀` on every level, for every `c`, and `R_p` a family with
`‖R_p‖ → 0` on every level and `R_{p₀} = 0`.

* `tendsto_norm_of_finite`: `K_p → K_{p₀}` in the operator norm on every level, since `C` has finite dimension.
* **`LeftParametrixAt.of_nearly`**, **`RightParametrixAt.of_nearly`**: the uniform parametrices of `T_p` are parametrices of `T_p + A_p`, if `A_p` is a remainder in the sense of `Nearly`.
* **`ConstPert`**: the form of the family above. **`ConstPert.isScFredholm`**: `S_{p₀}` is sc-Fredholm, `ind S_{p₀} = ind T_{p₀} + dim C`; **`ConstPert.exists_uniform_inverse`**,
  **`ConstPert.fredholmIndex_eventually_eq`**: uniform inverses modulo a complement of the range, and the index, for `p` near `p₀`.
* **`Contracts.perturb`**, `Contracts.add_small`, `Contracts.prod_const`: the estimate for the contraction form is stable under the same changes.
* **`Necks.constPert_exists_uniform_inverse`**, **`Necks.constPert_contraction_form`**: the statements for the operators of a surface with all its necks.
* `exists_constPert_example`: the data exist.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold Module
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {m : ℕ}

/-! ## 1. Families on a space of finite dimension -/

section Finite

variable {C V W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **On a space of finite dimension strong convergence is convergence in norm.** -/
theorem tendsto_norm_of_finite [FiniteDimensional ℝ C] {K : P → C →L[ℝ] V} (h : ∀ c, Tendsto (fun p => K p c) (𝓝 p₀) (𝓝 (K p₀ c))) :
    Tendsto (fun p => ‖K p - K p₀‖) (𝓝 p₀) (𝓝 0) := by
  let b := finBasis ℝ C
  obtain ⟨M, hM, h1⟩ := b.exists_opNorm_le (F := V)
  have h2 : Tendsto (fun p => M * ∑ i, ‖K p (b i) - K p₀ (b i)‖) (𝓝 p₀) (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun i _ => ((h (b i)).sub_const (K p₀ (b i))).norm).const_mul M
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => h1 (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i => ?_) h2
  exact Finset.single_le_sum (f := fun i => ‖K p (b i) - K p₀ (b i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- Convergence in norm gives strong continuity. -/
theorem strongly_of_tendsto_norm {A : P → V →L[ℝ] W} (h : Tendsto (fun p => ‖A p - A p₀‖) (𝓝 p₀) (𝓝 0)) : StronglyContAt A p₀ := by
  have h1 : Tendsto A (𝓝 p₀) (𝓝 (A p₀)) := tendsto_iff_norm_sub_tendsto_zero.2 h
  intro x
  rw [nhds_prod_eq]
  exact (isBoundedBilinearMap_apply.continuous.tendsto (A p₀, x)).comp ((h1.comp tendsto_fst).prodMk_nhds tendsto_snd)

theorem strongly_add {A B : P → V →L[ℝ] W} (hA : StronglyContAt A p₀) (hB : StronglyContAt B p₀) : StronglyContAt (fun p => A p + B p) p₀ :=
  fun x => (hA x).add (hB x)

theorem strongly_comp_const {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {A : P → V →L[ℝ] W} (hA : StronglyContAt A p₀) (B : U →L[ℝ] V) :
    StronglyContAt (fun p => (A p).comp B) p₀ := fun x =>
  (hA (B x)).comp ((continuous_fst.prodMk (B.continuous.comp continuous_snd)).tendsto (p₀, x))

/-- The projection `C ⊕ V → V` has the index `dim C`. -/
theorem finiteIndex_snd [FiniteDimensional ℝ C] : HasFiniteIndex (LinearMap.snd ℝ C V) ∧ linIndex (LinearMap.snd ℝ C V) = finrank ℝ C := by
  have hk : finrank ℝ (LinearMap.ker (LinearMap.snd ℝ C V)) = finrank ℝ C := by
    rw [LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  have hr : LinearMap.range (LinearMap.snd ℝ C V) = ⊤ := LinearMap.range_eq_top.2 Prod.snd_surjective
  have hs : Subsingleton (V ⧸ LinearMap.range (LinearMap.snd ℝ C V)) := by rw [hr]; exact Submodule.Quotient.subsingleton_iff.2 rfl
  have hf : FiniteDimensional ℝ (LinearMap.ker (LinearMap.snd ℝ C V)) := by rw [LinearMap.ker_snd]; infer_instance
  have : Finite (V ⧸ LinearMap.range (LinearMap.snd ℝ C V)) := Finite.of_subsingleton
  refine ⟨⟨hf, Module.Finite.of_finite⟩, ?_⟩
  have h0 : finrank ℝ (V ⧸ LinearMap.range (LinearMap.snd ℝ C V)) = 0 := finrank_zero_of_subsingleton
  unfold linIndex
  rw [hk, h0, Nat.cast_zero, sub_zero]

end Finite

/-! ## 2. Parametrices of changed operators -/

section Parametrix

variable {E F : ScBanach} {T T' : P → ScOperator E F}

/-- **The left parametrix of a changed family**: `T'_p - T_p` a remainder. -/
theorem _root_.GWMemoir.General.LeftParametrixAt.of_nearly (L : LeftParametrixAt T p₀ m) (h : Nearly F m (fun p => T' p m - T p m) p₀) :
    Nonempty (LeftParametrixAt T' p₀ m) := by
  have bG : BddNear L.G p₀ := ⟨L.C, L.bound.mono fun _ h => h.1⟩
  have bG' : BddNear L.G' p₀ := ⟨L.C, L.bound.mono fun _ h => h.2.1⟩
  have bK : BddNear L.K p₀ := ⟨L.C, L.bound.mono fun _ h => h.2.2⟩
  have hL : Nearly E m (fun p => L.S p + (E.incl m).comp (L.K p)) p₀ := ⟨L.S, L.K, L.small, L.small_self, bK, Eventually.of_forall fun p x => rfl⟩
  obtain ⟨S, K, s1, s2, ⟨C₁, b1⟩, e⟩ := (h.comp_left bG bG' L.incl_G).add hL
  refine ⟨⟨max L.C C₁, L.G, L.G', K, S, ?_, L.incl_G, ?_, s1, s2⟩⟩
  · filter_upwards [L.bound, b1] with p h1 h2
    exact ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [L.left_inv, e] with p h1 h2 x
    have h3 := h2 x
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub, h1 x] at h3
    rw [add_assoc x, ← h3]; abel

/-- **The right parametrix of a changed family.** -/
theorem _root_.GWMemoir.General.RightParametrixAt.of_nearly (R : RightParametrixAt T p₀ m) (h : Nearly F m (fun p => T' p m - T p m) p₀) :
    Nonempty (RightParametrixAt T' p₀ m) := by
  have bG : BddNear R.G p₀ := ⟨R.C, R.bound.mono fun _ h => h.1⟩
  have bK : BddNear R.K p₀ := ⟨R.C, R.bound.mono fun _ h => h.2⟩
  have hR : Nearly F m (fun p => R.S p + (F.incl m).comp (R.K p)) p₀ := ⟨R.S, R.K, R.small, R.small_self, bK, Eventually.of_forall fun p x => rfl⟩
  obtain ⟨S, K, s1, s2, ⟨C₁, b1⟩, e⟩ := (h.comp_right bG).add hR
  refine ⟨⟨max R.C C₁, R.G, K, S, ?_, ?_, s1, s2⟩⟩
  · filter_upwards [R.bound, b1] with p h1 h2
    exact ⟨h1.1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [R.right_inv, e] with p h1 h2 y
    have h3 := h2 y
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, h1 y] at h3
    rw [add_assoc y, ← h3]; abel

variable (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- The projection `C ⊕ E → E`. -/
def sndSc (E : ScBanach) : ScOperator ((ScBanach.const C).prod E) E := ⟨fun m => ContinuousLinearMap.snd ℝ C (E m), fun _ _ => rfl⟩

/-- The projection `C ⊕ E → C`. -/
def fstSc (E : ScBanach) : ScOperator ((ScBanach.const C).prod E) (ScBanach.const C) := ⟨fun m => ContinuousLinearMap.fst ℝ C (E m), fun _ _ => rfl⟩

@[simp] lemma sndSc_apply (m : ℕ) (c : C) (x : E m) : sndSc C E m (c, x) = x := rfl

@[simp] lemma fstSc_apply (m : ℕ) (c : C) (x : E m) : fstSc C E m (c, x) = c := rfl

/-- `(c, x) ↦ T_p x` has a left parametrix: the identity of `C` raises the level. -/
theorem _root_.GWMemoir.General.LeftParametrixAt.prodConst (L : LeftParametrixAt T p₀ m) : Nonempty (LeftParametrixAt (fun p => (T p).comp (sndSc C E)) p₀ m) := by
  let j : ∀ n, E n →L[ℝ] ((ScBanach.const C).prod E) n := fun n => ContinuousLinearMap.inr ℝ C (E n)
  let i : ∀ n n', ((ScBanach.const C).prod E) n →L[ℝ] ((ScBanach.const C).prod E) n' := fun n n' => (ContinuousLinearMap.inl ℝ C (E n')).comp (ContinuousLinearMap.fst ℝ C (E n))
  have bG : BddNear L.G p₀ := ⟨L.C, L.bound.mono fun _ h => h.1⟩
  have bG' : BddNear L.G' p₀ := ⟨L.C, L.bound.mono fun _ h => h.2.1⟩
  have bK : BddNear L.K p₀ := ⟨L.C, L.bound.mono fun _ h => h.2.2⟩
  obtain ⟨C₁, b1⟩ := (BddNear.const (p₀ := p₀) (j m)).comp bG
  obtain ⟨C₂, b2⟩ := (BddNear.const (p₀ := p₀) (j (m + 1))).comp bG'
  obtain ⟨C₃, b3⟩ := ((BddNear.const (p₀ := p₀) (j (m + 1))).comp (bK.comp (BddNear.const (sndSc C E m)))).add (BddNear.const (p₀ := p₀) (-i m (m + 1)))
  refine ⟨⟨max C₁ (max C₂ C₃), fun p => (j m).comp (L.G p), fun p => (j (m + 1)).comp (L.G' p), fun p => (j (m + 1)).comp ((L.K p).comp (sndSc C E m)) + -i m (m + 1),
    fun p => (j m).comp ((L.S p).comp (sndSc C E m)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [b1, b2, b3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)), h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [L.incl_G] with p h y
    exact congrArg (Prod.mk (0 : C)) (h y)
  · filter_upwards [L.left_inv] with p h
    rintro ⟨c, x⟩
    refine Prod.ext ?_ ?_
    · change (0 : C) = c + 0 + (0 + -c); abel
    · change L.G p (T p m x) = x + L.S p x + E.incl m (L.K p x + -0)
      rw [h x, neg_zero, add_zero]
  · exact tendsto_comp_small (BddNear.const _) (tendsto_small_comp L.small (BddNear.const _))
  · simp only [L.small_self]; ext x <;> simp

/-- `(c, x) ↦ T_p x` has a right parametrix. -/
theorem _root_.GWMemoir.General.RightParametrixAt.prodConst (R : RightParametrixAt T p₀ m) : Nonempty (RightParametrixAt (fun p => (T p).comp (sndSc C E)) p₀ m) := by
  let j : E m →L[ℝ] ((ScBanach.const C).prod E) m := ContinuousLinearMap.inr ℝ C (E m)
  obtain ⟨C₁, b1⟩ := (BddNear.const (p₀ := p₀) j).comp (B := R.G) ⟨R.C, R.bound.mono fun _ h => h.1⟩
  refine ⟨⟨max R.C C₁, fun p => j.comp (R.G p), R.K, R.S, ?_, ?_, R.small, R.small_self⟩⟩
  · filter_upwards [R.bound, b1] with p h1 h2 using ⟨h2.trans (le_max_right _ _), h1.2.trans (le_max_left _ _)⟩
  · filter_upwards [R.right_inv] with p h y using h y

end Parametrix

/-! ## 3. The family with constants -/

section Const

variable {E F : ScBanach} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The operators `S_p(c, x) = T_p x + Z x + K_p c + R_p(c, x)` on `C ⊕ E`**: `Z` a fixed sc⁺-operator, `p ↦ K_p c` continuous at `p₀` on every level for every `c`, and
`‖R_p‖ → 0`, `R_{p₀} = 0`. -/
structure ConstPert (T : P → ScOperator E F) (Z : ScPlus E F) (K : P → ScOperator (ScBanach.const C) F) (S : P → ScOperator ((ScBanach.const C).prod E) F) (p₀ : P) : Prop where
  cont : ∀ m (c : C), Tendsto (fun p => K p m c) (𝓝 p₀) (𝓝 (K p₀ m c))
  self : ∀ m (c : C) (x : E m), S p₀ m (c, x) = T p₀ m x + Z.toScOperator m x + K p₀ m c
  small : ∀ m, ∃ r : P → ℝ, Tendsto r (𝓝 p₀) (𝓝 0) ∧ ∀ᶠ p in 𝓝 p₀, ∀ (c : C) (x : E m), ‖S p m (c, x) - (T p m x + Z.toScOperator m x + K p m c)‖ ≤ r p * ‖((c, x) : C × E m)‖

namespace ConstPert

variable {T : P → ScOperator E F} {Z : ScPlus E F} {K : P → ScOperator (ScBanach.const C) F} {S : P → ScOperator ((ScBanach.const C).prod E) F}

/-- The part `R_p`. -/
def rem (T : P → ScOperator E F) (Z : ScPlus E F) (K : P → ScOperator (ScBanach.const C) F) (S : P → ScOperator ((ScBanach.const C).prod E) F) (m : ℕ) (p : P) :
    ((ScBanach.const C).prod E) m →L[ℝ] F m :=
  S p m - ((T p m).comp (sndSc C E m) + (Z.toScOperator m).comp (sndSc C E m) + (K p m).comp (fstSc C E m))

theorem rem_self (H : ConstPert T Z K S p₀) (m : ℕ) : rem T Z K S m p₀ = 0 :=
  ContinuousLinearMap.ext fun ⟨c, x⟩ => sub_eq_zero.2 (H.self m c x)

theorem tendsto_rem (H : ConstPert T Z K S p₀) (m : ℕ) : Tendsto (fun p => ‖rem T Z K S m p‖) (𝓝 p₀) (𝓝 0) := by
  obtain ⟨r, hr, h⟩ := H.small m
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun p => |r p|) ?_ (by simpa using hr.abs)
  filter_upwards [h] with p hp
  exact ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun ⟨c, x⟩ => (hp c x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

theorem tendsto_const (H : ConstPert T Z K S p₀) (m : ℕ) : Tendsto (fun p => ‖K p m - K p₀ m‖) (𝓝 p₀) (𝓝 0) :=
  tendsto_norm_of_finite (C := C) (K := fun p => K p m) (H.cont m)

/-- **The change against `(c, x) ↦ T_p x` is a remainder.** -/
theorem nearly (H : ConstPert T Z K S p₀) (m : ℕ) : Nearly F m (fun p => S p m - (T p).comp (sndSc C E) m) p₀ := by
  have h1 : Nearly F m (fun _ : P => (Z.toScOperator m).comp (sndSc C E m)) p₀ :=
    .of_raise (K := fun _ => (Z m).comp (sndSc C E m)) (BddNear.const _) (Eventually.of_forall fun p x => ScPlus.toScOperator_apply _ _ _)
  have h2 : Nearly F m (fun _ : P => (K p₀ m).comp (fstSc C E m)) p₀ :=
    .of_raise (K := fun _ => (K p₀ (m + 1)).comp (fstSc C E m)) (BddNear.const _) (Eventually.of_forall fun p x => ((K p₀).incl_comm m _).symm)
  have h3 : Nearly F m (fun p => K p m - K p₀ m) p₀ := .of_small (H.tendsto_const m) (sub_self _)
  have h4 : Nearly F m (rem T Z K S m) p₀ := .of_small (H.tendsto_rem m) (H.rem_self m)
  refine (((h1.add h2).add (h3.comp_right (BddNear.const (fstSc C E m)))).add h4).congr (Eventually.of_forall fun p x => ?_)
  have e : (T p).comp (sndSc C E) m x = T p m (sndSc C E m x) := rfl
  simp only [rem, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, e]; abel

/-- **Uniform parametrices of the family with constants.** -/
theorem exists_parametrices (H : ConstPert T Z K S p₀) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m) :
    Nonempty (LeftParametrixAt S p₀ m) ∧ Nonempty (RightParametrixAt S p₀ m) := by
  obtain ⟨L'⟩ := L.prodConst C
  obtain ⟨R'⟩ := R.prodConst C
  exact ⟨L'.of_nearly (H.nearly m), R'.of_nearly (H.nearly m)⟩

theorem strongly (H : ConstPert T Z K S p₀) (hT : StronglyContAt (fun p => T p m) p₀) : StronglyContAt (fun p => S p m) p₀ := by
  have h1 := strongly_comp_const hT (sndSc C E m)
  have h2 : StronglyContAt (fun _ : P => (Z.toScOperator m).comp (sndSc C E m)) p₀ := strongly_of_tendsto_norm (by simp)
  have h3 := strongly_comp_const (strongly_of_tendsto_norm (H.tendsto_const m)) (fstSc C E m)
  have h4 : StronglyContAt (rem T Z K S m) p₀ := strongly_of_tendsto_norm (by simpa only [H.rem_self m, sub_zero] using H.tendsto_rem m)
  have h5 := strongly_add (strongly_add (strongly_add h1 h2) h3) h4
  refine cast (congrArg (fun A => StronglyContAt A p₀) (funext fun p => ?_)) h5
  rw [rem]; abel

/-- **`S_{p₀}` is sc-Fredholm, and `ind S_{p₀} = ind T_{p₀} + dim C`** on every level. -/
theorem isScFredholm (H : ConstPert T Z K S p₀) (hT : IsScFredholm (T p₀)) :
    IsScFredholm (S p₀) ∧ ∀ m, (S p₀ m).IsFredholm ∧ fredholmIndex (S p₀ m) = fredholmIndex (T p₀ m) + finrank ℝ C := by
  have h1 := proposition_1_1_11_preprint hT Z
  have h2 := isScFredholm_add_const h1 (K p₀) (T := S p₀) fun m c x => H.self m c x
  refine ⟨h2.1, fun m => ⟨(h2.2 m).1, ?_⟩⟩
  obtain ⟨s⟩ := hT
  let A : ((ScBanach.const C).prod E) m →L[ℝ] F m := (T p₀ m).comp (sndSc C E m)
  let k : ((ScBanach.const C).prod E) m →L[ℝ] F m := (Z.toScOperator m).comp (sndSc C E m) + (K p₀ m).comp (fstSc C E m)
  have hk : IsCompactOperator k := by
    have c1 : IsCompactOperator ((Z.toScOperator m).comp (sndSc C E m)) := (Z.isCompactOperator m).comp_clm _
    have : FiniteDimensional ℝ (LinearMap.range (((K p₀ m).comp (fstSc C E m) : ((ScBanach.const C).prod E) m →L[ℝ] F m) : ((ScBanach.const C).prod E) m →ₗ[ℝ] F m)) := by
      have f1 : FiniteDimensional ℝ (LinearMap.range ((K p₀ m : (ScBanach.const C) m →L[ℝ] F m) : C →ₗ[ℝ] F m)) := inferInstance
      exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((K p₀ m : (ScBanach.const C) m →L[ℝ] F m) : C →ₗ[ℝ] F m)) (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩)
    exact c1.add (isCompactOperator_of_finiteDimensional_range _)
  have e : A = S p₀ m + -k := ContinuousLinearMap.ext fun ⟨c, x⟩ => by
    change T p₀ m x = S p₀ m (c, x) + -(Z.toScOperator m x + K p₀ m c)
    rw [H.self]; abel
  have h3 : fredholmIndex A = fredholmIndex (S p₀ m) := by rw [e]; exact fredholmIndex_add_isCompactOperator (h2.2 m).1 hk.neg
  obtain ⟨g1, g2⟩ := finiteIndex_snd (C := C) (V := E m)
  rw [← h3, add_comm, ← g2]
  exact linIndex_comp g1 (IsFredholm.hasFiniteIndex (s.isFredholm m))

/-- **Uniform inverses with constants**: `s` a splitting of `S_{p₀}`, `C ⊕ E = ker S_{p₀} ⊕ X`, `F = C' ⊕ im S_{p₀}`; the operators `(x, c') ↦ S_p x + c'` on `X_m ⊕ C'` are isomorphisms for `p` near
`p₀`, and they and their inverses are bounded independently of `p`. -/
theorem exists_uniform_inverse (H : ConstPert T Z K S p₀) (s : ScFredholmSplitting (S p₀)) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) :
    ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (((ScBanach.const C).prod E).levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      (∀ q, e q = S p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨⟨L'⟩, ⟨R'⟩⟩ := H.exists_parametrices L R
  exact General.exists_uniform_inverse s L' R' (H.strongly hT)

/-- **The index for `p` near `p₀`**: `ind S_p = ind T_{p₀} + dim C`. -/
theorem fredholmIndex_eventually_eq (H : ConstPert T Z K S p₀) (hF : IsScFredholm (T p₀)) (L : LeftParametrixAt T p₀ m) (R : RightParametrixAt T p₀ m)
    (hT : StronglyContAt (fun p => T p m) p₀) : ∀ᶠ p in 𝓝 p₀, (S p m).IsFredholm ∧ fredholmIndex (S p m) = fredholmIndex (T p₀ m) + finrank ℝ C := by
  obtain ⟨⟨L'⟩, ⟨R'⟩⟩ := H.exists_parametrices L R
  obtain ⟨⟨s⟩, h2⟩ := H.isScFredholm hF
  filter_upwards [General.fredholmIndex_eventually_eq s L' R' (H.strongly hT)] with p hp
  exact ⟨hp.1, hp.2.trans (h2 m).2⟩

end ConstPert

end Const

/-! ## 4. The contraction form -/

namespace Contracts

variable {C V W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : P → V → W} {T T' : P → V →L[ℝ] W}

/-- **A small change of the linear family** does not change the estimate. -/
theorem perturb (h : Contracts f T p₀) (hT : Tendsto (fun p => ‖T' p - T p‖) (𝓝 p₀) (𝓝 0)) : Contracts f T' p₀ := by
  intro ε hε
  obtain ⟨r, hr, h1⟩ := h (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  filter_upwards [h1, hT.eventually_lt_const (half_pos hε)] with p a b k k' hk hk'
  calc _ = ‖(f p k - f p k' - T p (k - k')) - (T' p - T p) (k - k')‖ := by congr 1; simp only [_root_.sub_apply]; abel
    _ ≤ ε / 2 * ‖k - k'‖ + ε / 2 * ‖k - k'‖ := (norm_sub_le _ _).trans (add_le_add (a k k' hk hk') ((T' p - T p).le_of_opNorm_le b.le _))
    _ = _ := by ring

/-- **A small change of the maps**: `g` satisfies the estimate with the linear family `0`. -/
theorem add_small (h : Contracts f T p₀) (hg : Contracts g (fun _ => 0) p₀) : Contracts (fun p k => f p k + g p k) T p₀ := by
  have := h.add hg
  simpa only [add_zero] using this

/-- **The estimate with constants**: maps of `(c, x)` which are a sum. -/
theorem prod_const (h : Contracts f T p₀) {φ : P → C → W} {K : P → C →L[ℝ] W} (hφ : Contracts φ K p₀) :
    Contracts (fun p (k : C × V) => f p k.2 + φ p k.1) (fun p => (T p).comp (ContinuousLinearMap.snd ℝ C V) + (K p).comp (ContinuousLinearMap.fst ℝ C V)) p₀ :=
  (h.comp (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.snd ℝ C V)).add (hφ.comp (ContinuousLinearMap.id ℝ W) (ContinuousLinearMap.fst ℝ C V))

end Contracts

/-! ## 5. The operators of a surface with all its necks -/

namespace Necks

variable {E F : ScBanach} {𝒩 : Type*} [Fintype 𝒩] {H : Necks P E F 𝒩} {D : ScOperator E F} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  {Z : ScPlus E F} {K : P → ScOperator (ScBanach.const C) F} {S : P → ScOperator ((ScBanach.const C).prod E) F}

/-- The operator without gluing, with constants: sc-Fredholm of index `ind D + dim C`. -/
theorem constPert_isScFredholm (hS : ConstPert (H.op D p₀) Z K S p₀) (hD : IsScFredholm D) :
    IsScFredholm (S p₀) ∧ ∀ m, (S p₀ m).IsFredholm ∧ fredholmIndex (S p₀ m) = fredholmIndex (D m) + finrank ℝ C := by
  have h := hS.isScFredholm (by rw [H.op_self]; exact hD)
  rwa [H.op_self] at h

/-- **Uniform inverses for a surface with constants.** -/
theorem constPert_exists_uniform_inverse (hS : ConstPert (H.op D p₀) Z K S p₀) (hD : IsScFredholm D) (Q : H.Patch D p₀ m) (hL : ∀ n, StronglyContAt (fun p => H.L n p m) p₀)
    (s : ScFredholmSplitting (S p₀)) :
    (∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : (((ScBanach.const C).prod E).levelSub s.X m × F.levelSub s.C m) ≃L[ℝ] F m,
      (∀ q, e q = S p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ B ∧ ‖e.symm.toContinuousLinearMap‖ ≤ B) ∧
    ∀ᶠ p in 𝓝 p₀, (S p m).IsFredholm ∧ fredholmIndex (S p m) = fredholmIndex (D m) + finrank ℝ C := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := Q.exists_parametrices hD
  have hT := H.strongly D p₀ hL
  have h2 := hS.fredholmIndex_eventually_eq (by rw [H.op_self]; exact hD) L R hT
  rw [H.op_self] at h2
  exact ⟨hS.exists_uniform_inverse s L R hT, h2⟩

/-- **The contraction form for a surface with constants**: `f_p : C ⊕ E_m → F_m` with the estimate `Contracts` for the operators `S_p`. -/
theorem constPert_contraction_form (hS : ConstPert (H.op D p₀) Z K S p₀) (hD : IsScFredholm D) (Q : H.Patch D p₀ m) (hL : ∀ n, StronglyContAt (fun p => H.L n p m) p₀)
    (s : ScFredholmSplitting (S p₀)) {f : P → ((ScBanach.const C).prod E) m → F m} (hf : Contracts f (fun p => S p m) p₀) :
    ∃ B, 0 < B ∧ ∃ I : P → F m →L[ℝ] ((ScBanach.const C).prod E) m, (∀ᶠ p in 𝓝 p₀, ‖I p‖ ≤ B ∧ (∀ y, I p y ∈ ((ScBanach.const C).prod E).levelSub s.X m) ∧
        (∀ x ∈ ((ScBanach.const C).prod E).levelSub s.X m, I p (S p m x) = x) ∧ (∀ c ∈ F.levelSub s.C m, I p c = 0) ∧ ∀ y, y - S p m (I p y) ∈ F.levelSub s.C m) ∧
      ∀ ε > 0, ∃ r > 0, ∀ᶠ p in 𝓝 p₀, ∀ a : ((ScBanach.const C).prod E) m, ‖a‖ < r → ∀ x ∈ ((ScBanach.const C).prod E).levelSub s.X m,
        ∀ x' ∈ ((ScBanach.const C).prod E).levelSub s.X m, ‖x‖ < r → ‖x'‖ < r → ‖(x - I p (f p (a + x))) - (x' - I p (f p (a + x')))‖ ≤ ε * ‖x - x'‖ := by
  obtain ⟨⟨L⟩, ⟨R⟩⟩ := Q.exists_parametrices hD
  obtain ⟨⟨L'⟩, ⟨R'⟩⟩ := hS.exists_parametrices L R
  exact Fredholm.contraction_form s L' R' (hS.strongly (H.strongly D p₀ hL)) hf

end Necks

/-- **The data exist**, for every sc-Fredholm operator `D`, every fixed `Z`, every family `K` which is continuous on constants and every family `R` which tends to `0`. -/
theorem exists_constPert_example {E F : ScBanach} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] (T : P → ScOperator E F) (Z : ScPlus E F)
    {K : P → ScOperator (ScBanach.const C) F} (hK : ∀ m (c : C), Tendsto (fun p => K p m c) (𝓝 p₀) (𝓝 (K p₀ m c))) {R : P → ScOperator ((ScBanach.const C).prod E) F}
    (hR : ∀ m, Tendsto (fun p => ‖R p m‖) (𝓝 p₀) (𝓝 0)) (h0 : ∀ m, R p₀ m = 0) :
    ConstPert T Z K (fun p => ((((T p).add Z.toScOperator).comp (sndSc C E)).add ((K p).comp (fstSc C E))).add (R p)) p₀ where
  cont := hK
  self m c x := by
    change T p₀ m x + Z.toScOperator m x + K p₀ m c + R p₀ m (c, x) = _
    rw [h0]; exact add_zero _
  small m := ⟨fun p => ‖R p m‖, hR m, Eventually.of_forall fun p c x => by
    change ‖(T p m x + Z.toScOperator m x + K p m c + R p m (c, x)) - _‖ ≤ _
    rw [add_sub_cancel_left]; exact (R p m).le_opNorm _⟩

end SFT.Fredholm
