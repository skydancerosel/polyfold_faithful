import GWMemoir.General.GluedLinearParametrix

/-!
# Patching a parametrix on the core with a parametrix on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the functional analysis of the
patching, for a family `T_p : E → F` of sc-operators, `p` near `p₀`.

`σ`, `τ` are cut-off functions which are `1` near the nodes, `σ τ = τ`; they act on `E` and `F`.  On the
part `(1 - τ) E` the operators are close to a fixed operator `D` with a parametrix `Q`; on the part `σ E`
there is a parametrix `N_p` with bounds independent of `p`.

* `CutPair`: the action of the cut-off functions; `CoreParametrix`, `NeckParametrix`: the two parts.
* **`exists_leftParametrixAt`**, **`exists_rightParametrixAt`**: the uniform parametrices.
* **`leftParametrixAt_restrict`**, **`rightParametrixAt_restrict`**: the restriction to a subspace of
  finite codimension.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Polyfold

noncomputable section

namespace GWMemoir.General

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach}

/-- **Uniformly bounded families of operators on a level** near `p₀`. -/
def BddNear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : P → V →L[ℝ] W) (p₀ : P) : Prop := ∃ C, ∀ᶠ p in 𝓝 p₀, ‖A p‖ ≤ C

section Bdd

variable {U V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] {p₀ : P}

lemma BddNear.const (A : V →L[ℝ] W) : BddNear (fun _ : P => A) p₀ :=
  ⟨‖A‖, Eventually.of_forall fun _ => le_rfl⟩

lemma BddNear.add {A B : P → V →L[ℝ] W} (hA : BddNear A p₀) (hB : BddNear B p₀) :
    BddNear (fun p => A p + B p) p₀ := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨C', hC'⟩ := hB
  exact ⟨C + C', by filter_upwards [hC, hC'] with p h h' using (norm_add_le _ _).trans (add_le_add h h')⟩

lemma BddNear.neg {A : P → V →L[ℝ] W} (hA : BddNear A p₀) : BddNear (fun p => -A p) p₀ := by
  obtain ⟨C, hC⟩ := hA
  exact ⟨C, by filter_upwards [hC] with p h; rwa [norm_neg]⟩

lemma BddNear.sub {A B : P → V →L[ℝ] W} (hA : BddNear A p₀) (hB : BddNear B p₀) :
    BddNear (fun p => A p - B p) p₀ := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

lemma BddNear.comp {A : P → V →L[ℝ] W} {B : P → U →L[ℝ] V} (hA : BddNear A p₀) (hB : BddNear B p₀) :
    BddNear (fun p => (A p).comp (B p)) p₀ := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨C', hC'⟩ := hB
  refine ⟨C * C', ?_⟩
  filter_upwards [hC, hC'] with p h h'
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))

lemma tendsto_comp_small {A : P → V →L[ℝ] W} {B : P → U →L[ℝ] V} (hA : BddNear A p₀)
    (hB : Tendsto (fun p => ‖B p‖) (𝓝 p₀) (𝓝 0)) :
    Tendsto (fun p => ‖(A p).comp (B p)‖) (𝓝 p₀) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hA
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun p => C * ‖B p‖) ?_
    (by simpa using hB.const_mul C)
  filter_upwards [hC] with p h
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma tendsto_small_comp {A : P → V →L[ℝ] W} {B : P → U →L[ℝ] V}
    (hA : Tendsto (fun p => ‖A p‖) (𝓝 p₀) (𝓝 0)) (hB : BddNear B p₀) :
    Tendsto (fun p => ‖(A p).comp (B p)‖) (𝓝 p₀) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hB
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun p => ‖A p‖ * C) ?_
    (by simpa using hA.mul_const C)
  filter_upwards [hC] with p h
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

end Bdd

/-! ## 1. The two parts -/

variable (E F) in
/-- **The cut-off functions** `σ`, `τ` as operators on `E` and `F`, with `σ τ = τ`. -/
structure CutPair where
  /-- Multiplication by `σ` on `E`. -/
  σE : ScOperator E E
  /-- Multiplication by `σ` on `F`. -/
  σF : ScOperator F F
  /-- Multiplication by `τ` on `E`. -/
  τE : ScOperator E E
  /-- Multiplication by `τ` on `F`. -/
  τF : ScOperator F F
  comp_E : ∀ m x, σE m (τE m x) = τE m x
  comp_E' : ∀ m x, τE m (σE m x) = τE m x
  comp_F' : ∀ m y, τF m (σF m y) = τF m y

/-- **The core**: on `(1 - τ) E` the operators `T_p` are close to `D`, which has the parametrix `Q`; `D`
commutes with `1 - τ` up to an operator which raises the level. -/
structure CoreParametrix (T : P → ScOperator E F) (p₀ : P) (m : ℕ) (Z : CutPair E F) where
  /-- The operator on the core. -/
  D : ScOperator E F
  /-- The parametrix on the core. -/
  Q : ScOperator F E
  /-- The left remainder. -/
  KL : E m →L[ℝ] E (m + 1)
  /-- The right remainder. -/
  KR : F m →L[ℝ] F (m + 1)
  /-- The commutator with `τ`. -/
  Cτ : E m →L[ℝ] F (m + 1)
  /-- The difference. -/
  S : P → E m →L[ℝ] F m
  left_inv : ∀ x, Q m (D m x) = x + E.incl m (KL x)
  right_inv : ∀ y, D m (Q m y) = y + F.incl m (KR y)
  comm : ∀ x, D m (Z.τE m x) = Z.τF m (D m x) + F.incl m (Cτ x)
  near : ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (x - Z.τE m x) = D m (x - Z.τE m x) + S p x
  small : Tendsto (fun p => ‖S p‖) (𝓝 p₀) (𝓝 0)
  small_self : S p₀ = 0

/-- **The necks**: the parametrix `N_p` on `σ F`, bounded independently of `p`, and the commutator of `T_p`
with `σ`. -/
structure NeckParametrix (T : P → ScOperator E F) (p₀ : P) (m : ℕ) (Z : CutPair E F) where
  /-- The parametrix. -/
  N : P → F m →L[ℝ] E m
  /-- The parametrix on the next level. -/
  N' : P → F (m + 1) →L[ℝ] E (m + 1)
  /-- The left remainder. -/
  KL : P → E m →L[ℝ] E (m + 1)
  /-- The right remainder. -/
  KR : P → F m →L[ℝ] F (m + 1)
  /-- The commutator with `σ`. -/
  Cσ : P → E m →L[ℝ] F (m + 1)
  bdd_N : BddNear N p₀
  bdd_N' : BddNear N' p₀
  bdd_KL : BddNear KL p₀
  bdd_KR : BddNear KR p₀
  bdd_Cσ : BddNear Cσ p₀
  incl_N : ∀ᶠ p in 𝓝 p₀, ∀ y, E.incl m (N' p y) = N p (F.incl m y)
  comm : ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (Z.σE m x) = Z.σF m (T p m x) + F.incl m (Cσ p x)
  left_inv : ∀ᶠ p in 𝓝 p₀, ∀ x, N p (T p m (Z.σE m x)) = Z.σE m x + E.incl m (KL p x)
  right_inv : ∀ᶠ p in 𝓝 p₀, ∀ y, T p m (N p (Z.σF m y)) = Z.σF m y + F.incl m (KR p y)

variable {T : P → ScOperator E F} {p₀ : P} {m : ℕ} {Z : CutPair E F}

/-! ## 2. The parametrices -/

/-- **The uniform left parametrix** `Q (1 - σ) + N_p σ`. -/
theorem exists_leftParametrixAt (Co : CoreParametrix T p₀ m Z) (Ne : NeckParametrix T p₀ m Z) :
    Nonempty (LeftParametrixAt T p₀ m) := by
  let G : P → F m →L[ℝ] E m := fun p =>
    (Co.Q m).comp (ContinuousLinearMap.id ℝ (F m) - Z.σF m) + (Ne.N p).comp (Z.σF m)
  let G' : P → F (m + 1) →L[ℝ] E (m + 1) := fun p =>
    (Co.Q (m + 1)).comp (ContinuousLinearMap.id ℝ _ - Z.σF (m + 1)) + (Ne.N' p).comp (Z.σF (m + 1))
  let K : P → E m →L[ℝ] E (m + 1) := fun p =>
    Co.KL.comp (ContinuousLinearMap.id ℝ (E m) - Z.σE m) + (Co.Q (m + 1)).comp (Ne.Cσ p) + Ne.KL p -
      (Ne.N' p).comp (Ne.Cσ p)
  let S : P → E m →L[ℝ] E m := fun p =>
    (Co.Q m).comp ((Co.S p).comp (ContinuousLinearMap.id ℝ (E m) - Z.σE m))
  have hG : BddNear G p₀ := (BddNear.const _).add (Ne.bdd_N.comp (BddNear.const _))
  have hG' : BddNear G' p₀ := (BddNear.const _).add (Ne.bdd_N'.comp (BddNear.const _))
  have hK : BddNear K p₀ := (((BddNear.const _).add ((BddNear.const _).comp Ne.bdd_Cσ)).add
    Ne.bdd_KL).sub (Ne.bdd_N'.comp Ne.bdd_Cσ)
  obtain ⟨C₁, h1⟩ := hG
  obtain ⟨C₂, h2⟩ := hG'
  obtain ⟨C₃, h3⟩ := hK
  refine ⟨⟨max C₁ (max C₂ C₃), G, G', K, S, ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2, h3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [Ne.incl_N] with p hN y
    have e1 : ∀ z, E.incl m (Co.Q (m + 1) z) = Co.Q m (F.incl m z) := fun z => Co.Q.incl_comm m z
    have e2 : ∀ z, F.incl m (Z.σF (m + 1) z) = Z.σF m (F.incl m z) := fun z => Z.σF.incl_comm m z
    simp only [G, G', add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, hN, e1, e2]
  · filter_upwards [Ne.comm, Ne.left_inv, Ne.incl_N, Co.near] with p hc hl hi hn x
    have e1 : ∀ z, E.incl m (Co.Q (m + 1) z) = Co.Q m (F.incl m z) := fun z => Co.Q.incl_comm m z
    -- `(1 - σ) x = (1 - τ) (1 - σ) x`
    have e2 : x - Z.σE m x - Z.τE m (x - Z.σE m x) = x - Z.σE m x := by
      rw [map_sub, Z.comp_E', sub_self, sub_zero]
    have e3 := hn (x - Z.σE m x)
    rw [e2] at e3
    have e4 : Z.σF m (T p m x) = T p m (Z.σE m x) - F.incl m (Ne.Cσ p x) := by rw [hc]; abel
    have e5 : T p m x - Z.σF m (T p m x) =
        Co.D m (x - Z.σE m x) + Co.S p (x - Z.σE m x) + F.incl m (Ne.Cσ p x) := by
      rw [e4, ← e3, map_sub]; abel
    have e6 := Co.left_inv (x - Z.σE m x)
    have g1 : G p (T p m x) = Co.Q m (T p m x - Z.σF m (T p m x)) + Ne.N p (Z.σF m (T p m x)) := rfl
    have g2 : K p x = Co.KL (x - Z.σE m x) + Co.Q (m + 1) (Ne.Cσ p x) + Ne.KL p x -
      Ne.N' p (Ne.Cσ p x) := rfl
    have g3 : S p x = Co.Q m (Co.S p (x - Z.σE m x)) := rfl
    rw [g1, g2, g3, e5, e4, map_add, map_add, e6, map_sub (Ne.N p), hl]
    simp only [map_add, map_sub, hi, e1]
    abel
  · exact tendsto_comp_small (BddNear.const _) (tendsto_small_comp Co.small (BddNear.const _))
  · simp only [S, Co.small_self]; simp

/-- **The uniform right parametrix** `(1 - τ) Q (1 - σ) + N_p σ`. -/
theorem exists_rightParametrixAt (Co : CoreParametrix T p₀ m Z) (Ne : NeckParametrix T p₀ m Z) :
    Nonempty (RightParametrixAt T p₀ m) := by
  let A : F m →L[ℝ] E m := (Co.Q m).comp (ContinuousLinearMap.id ℝ (F m) - Z.σF m)
  let G : P → F m →L[ℝ] E m := fun p =>
    (ContinuousLinearMap.id ℝ (E m) - Z.τE m).comp A + (Ne.N p).comp (Z.σF m)
  let K : P → F m →L[ℝ] F (m + 1) := fun p =>
    (ContinuousLinearMap.id ℝ _ - Z.τF (m + 1)).comp
      (Co.KR.comp (ContinuousLinearMap.id ℝ (F m) - Z.σF m)) - Co.Cτ.comp A + Ne.KR p
  let S : P → F m →L[ℝ] F m := fun p => (Co.S p).comp A
  have hG : BddNear G p₀ := (BddNear.const _).add (Ne.bdd_N.comp (BddNear.const _))
  have hK : BddNear K p₀ := (BddNear.const _).add Ne.bdd_KR
  obtain ⟨C₁, h1⟩ := hG
  obtain ⟨C₂, h2⟩ := hK
  refine ⟨⟨max C₁ C₂, G, K, S, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2] with p h1 h2
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [Ne.right_inv, Co.near] with p hr hn y
    have e2 : ∀ z, F.incl m (Z.τF (m + 1) z) = Z.τF m (F.incl m z) := fun z => Z.τF.incl_comm m z
    have e1 := hn (A y)
    have e3 : Co.D m (A y) = y - Z.σF m y + F.incl m (Co.KR (y - Z.σF m y)) := Co.right_inv _
    have e4 : Z.τF m (y - Z.σF m y) = 0 := by rw [map_sub, Z.comp_F', sub_self]
    have g1 : G p y = (A y - Z.τE m (A y)) + Ne.N p (Z.σF m y) := rfl
    have g2 : K p y = (Co.KR (y - Z.σF m y) - Z.τF (m + 1) (Co.KR (y - Z.σF m y))) - Co.Cτ (A y) +
      Ne.KR p y := rfl
    have g3 : S p y = Co.S p (A y) := rfl
    rw [g1, g2, g3, map_add, hr, e1, map_sub (Co.D m), Co.comm, e3, map_add (Z.τF m), e4]
    simp only [map_add, map_sub, e2]
    abel
  · exact tendsto_small_comp Co.small (BddNear.const _)
  · simp only [S, Co.small_self]; simp

/-! ## 3. Subspaces of finite codimension -/

section Restrict

variable {E' : ScBanach} (ι : ScOperator E' E) (π : ScOperator E E')

/-- **The restriction of a left parametrix** to a complemented subspace `ι : E' → E`, `π ι = 1`. -/
theorem leftParametrixAt_restrict (hπ : ∀ m x, π m (ι m x) = x) (L : LeftParametrixAt T p₀ m) :
    Nonempty (LeftParametrixAt (fun p => (T p).comp ι) p₀ m) := by
  have hC := L.C_nonneg
  have b1 : BddNear (fun p => (π m).comp (L.G p)) p₀ := (BddNear.const _).comp ⟨L.C, L.bound.mono fun _ h => h.1⟩
  have b2 : BddNear (fun p => (π (m + 1)).comp (L.G' p)) p₀ :=
    (BddNear.const _).comp ⟨L.C, L.bound.mono fun _ h => h.2.1⟩
  have b3 : BddNear (fun p => (π (m + 1)).comp ((L.K p).comp (ι m))) p₀ :=
    (BddNear.const _).comp (BddNear.comp ⟨L.C, L.bound.mono fun _ h => h.2.2⟩ (BddNear.const _))
  obtain ⟨C₁, h1⟩ := b1
  obtain ⟨C₂, h2⟩ := b2
  obtain ⟨C₃, h3⟩ := b3
  refine ⟨⟨max C₁ (max C₂ C₃), fun p => (π m).comp (L.G p), fun p => (π (m + 1)).comp (L.G' p),
    fun p => (π (m + 1)).comp ((L.K p).comp (ι m)), fun p => (π m).comp ((L.S p).comp (ι m)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [h1, h2, h3] with p h1 h2 h3
    exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · filter_upwards [L.incl_G] with p h y
    exact (π.incl_comm m _).trans (congrArg (π m) (h y))
  · filter_upwards [L.left_inv] with p h x
    have h4 := congrArg (π m) (h (ι m x))
    rw [map_add, map_add, hπ, ← π.incl_comm] at h4
    exact h4
  · exact tendsto_comp_small (BddNear.const _) (tendsto_small_comp L.small (BddNear.const _))
  · simp only [L.small_self]; simp

/-- **The restriction of a right parametrix** to a complemented subspace, if `T_p (1 - ι π)` maps level `m`
to level `m + 1` with uniform bounds. -/
theorem rightParametrixAt_restrict (Lf : P → E m →L[ℝ] F (m + 1)) (hLf : BddNear Lf p₀)
    (hf : ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (x - ι m (π m x)) = F.incl m (Lf p x))
    (R : RightParametrixAt T p₀ m) : Nonempty (RightParametrixAt (fun p => (T p).comp ι) p₀ m) := by
  have b0 : BddNear R.G p₀ := ⟨R.C, R.bound.mono fun _ h => h.1⟩
  have b1 : BddNear (fun p => (π m).comp (R.G p)) p₀ := (BddNear.const _).comp b0
  have b2 : BddNear (fun p => R.K p - (Lf p).comp (R.G p)) p₀ :=
    BddNear.sub ⟨R.C, R.bound.mono fun _ h => h.2⟩ (hLf.comp b0)
  obtain ⟨C₁, h1⟩ := b1
  obtain ⟨C₂, h2⟩ := b2
  refine ⟨⟨max C₁ C₂, fun p => (π m).comp (R.G p), fun p => R.K p - (Lf p).comp (R.G p), R.S, ?_, ?_, R.small, R.small_self⟩⟩
  · filter_upwards [h1, h2] with p h1 h2
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  · filter_upwards [R.right_inv, hf] with p h hf y
    have h4 := hf (R.G p y)
    rw [map_sub, h y] at h4
    have h5 : T p m (ι m (π m (R.G p y))) = y + R.S p y + F.incl m (R.K p y) -
      F.incl m (Lf p (R.G p y)) := by rw [← h4]; abel
    refine h5.trans ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel

end Restrict

end GWMemoir.General
