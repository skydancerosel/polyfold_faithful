import Polyfold.Chapter2.LevelsWeak

/-!
# Families of sc-operators over a finite-dimensional parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52 (the
projection `π̂_a` of Theorem 2.50 is a family of sc-operators depending on `a ∈ B_{1/2} ⊂ ℂ`); the
book's Definition 1.1.15 and the definition of sc^k (2021 p. 10).

For a finite-dimensional `W`, an open `B ⊆ W` and a family `T : W → ScOperator X Y`, this file
gives a condition on `T` under which `(a, ξ) ↦ T(a) ξ`, from `B ⊕ X` to `Y`, is sc^n.

* `FamC B T`: on every level `(a, ξ) ↦ T(a) ξ` is continuous on `B × X_m`.
* `FamD B T T'`: for `ξ ∈ X_{m+1}` the map `a ↦ T(a) ξ ∈ Y_m` is differentiable at every `a ∈ B`,
  with derivative `b ↦ T'(a, b) ξ`; here `T'(a, b) : X¹ → Y` is again an sc-operator.
* `IsScFam n W X Y B T`: `FamC` for `n = 0`; for `n + 1`, `FamC` and a derivative family `T'`
  over `B × W` with `IsScFam n`.

**`IsScFam.isSck`**: `IsScFam n` gives that `(a, ξ) ↦ T(a) ξ` is sc^n on `B ⊕ X`.  The tangent map
is `((a, ξ), (b, η)) ↦ (T(a) ξ, T(a) η + T'(a, b) ξ)`, which is again of the form
`(a, b; ξ, η) ↦ M(a, b)(ξ, η)` with `M` built from the shift of `T`, `T` and `T'`, so the induction
runs over the class (the family `M` in the proof of `IsScFam.isSck`).  The closure properties used are: shifts, sums,
compositions with fixed sc-operators, pull-backs along linear maps of the parameter, constants;
and the descent `IsScFam.descend` along a level-wise surjective sc-operator.
-/

open Set Filter Topology Polyfold

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The sc-operators of a direct sum -/

section Ops

variable (X Y : ScBanach)

/-- `(x, y) ↦ x`. -/
def fstSc : ScOperator (X.prod Y) X where
  lvl m := ContinuousLinearMap.fst ℝ (X m) (Y m)
  incl_comm _ _ := rfl

/-- `(x, y) ↦ y`. -/
def sndSc : ScOperator (X.prod Y) Y where
  lvl m := ContinuousLinearMap.snd ℝ (X m) (Y m)
  incl_comm _ _ := rfl

/-- `x ↦ (x, 0)`. -/
def inlSc : ScOperator X (X.prod Y) where
  lvl m := ContinuousLinearMap.inl ℝ (X m) (Y m)
  incl_comm m _ := Prod.ext rfl (map_zero (Y.incl m))

/-- `y ↦ (0, y)`. -/
def inrSc : ScOperator Y (X.prod Y) where
  lvl m := ContinuousLinearMap.inr ℝ (X m) (Y m)
  incl_comm m _ := Prod.ext (map_zero (X.incl m)) rfl

end Ops

/-! ## 2. The class of families -/

section Def

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : ScBanach}

/-- On every level, `(a, ξ) ↦ T(a) ξ` is continuous on `B × X_m`. -/
def FamC (B : Set W) (T : W → ScOperator X Y) : Prop :=
  ∀ m, ContinuousOn (fun p : W × X m => T p.1 m p.2) (B ×ˢ univ)

/-- For `ξ ∈ X_{m+1}`, `a ↦ T(a) ξ ∈ Y_m` has the derivative `b ↦ T'(a, b) ξ` at every `a ∈ B`. -/
def FamD (B : Set W) (T : W → ScOperator X Y) (T' : W × W → ScOperator X.shift Y) : Prop :=
  ∀ m (ξ : X (m + 1)), ∀ a ∈ B, ∃ L : W →L[ℝ] Y m,
    HasFDerivAt (fun a' => T a' m (X.incl m ξ)) L a ∧ ∀ b, L b = T' (a, b) m ξ

end Def

/-- **The class of families**: `FamC` for `n = 0`; for `n + 1`, `FamC` and a derivative family in
the class of order `n`. -/
def IsScFam : ℕ → (W : Type) → [NormedAddCommGroup W] → [NormedSpace ℝ W] →
    (X Y : ScBanach) → Set W → (W → ScOperator X Y) → Prop
  | 0, _, _, _, _, _, B, T => FamC B T
  | n + 1, W, _, _, X, Y, B, T => FamC B T ∧ ∃ T' : W × W → ScOperator X.shift Y,
      FamD B T T' ∧ IsScFam n (W × W) X.shift Y (B ×ˢ univ) T'

section Closure

variable {W W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₂]
  [NormedSpace ℝ W₂] {X X₂ Y Z : ScBanach}

lemma isScFam_succ_iff {n : ℕ} {B : Set W} {T : W → ScOperator X Y} :
    IsScFam (n + 1) W X Y B T ↔ FamC B T ∧ ∃ T' : W × W → ScOperator X.shift Y,
      FamD B T T' ∧ IsScFam n (W × W) X.shift Y (B ×ˢ univ) T' := Iff.rfl

lemma IsScFam.famC {n : ℕ} {B : Set W} {T : W → ScOperator X Y} (h : IsScFam n W X Y B T) :
    FamC B T := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem IsScFam.of_succ : ∀ {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y : ScBanach} {B : Set W} {T : W → ScOperator X Y},
    IsScFam (n + 1) W X Y B T → IsScFam n W X Y B T
  | 0, _, _, _, _, _, _, _, h => h.1
  | n + 1, _, _, _, _, _, _, _, h => by
    obtain ⟨h1, T', hD, h'⟩ := h
    exact ⟨h1, T', hD, IsScFam.of_succ h'⟩

/-- The shifted family `T(a) : X¹ → Y¹`. -/
theorem IsScFam.shift {n : ℕ} {B : Set W} {T : W → ScOperator X Y} (h : IsScFam n W X Y B T) :
    IsScFam n W X.shift Y.shift B (fun a => (T a).shift) := by
  induction n generalizing W X Y B T with
  | zero => exact fun m => h (m + 1)
  | succ n ih =>
    obtain ⟨hC, T', hD, h'⟩ := h
    exact ⟨fun m => hC (m + 1), fun q => (T' q).shift, fun m ξ a ha => hD (m + 1) ξ a ha, ih h'⟩

/-- Pull-back along a linear map of the parameters. -/
theorem IsScFam.comp_clm {n : ℕ} {B : Set W} {T : W → ScOperator X Y} (h : IsScFam n W X Y B T)
    (φ : W₂ →L[ℝ] W) {B₂ : Set W₂} (hφ : MapsTo φ B₂ B) :
    IsScFam n W₂ X Y B₂ (fun a => T (φ a)) := by
  induction n generalizing W W₂ X Y B T B₂ with
  | zero =>
    intro m
    exact (h m).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hφ hp.1, mem_univ _⟩
  | succ n ih =>
    obtain ⟨hC, T', hD, h'⟩ := h
    have hC0 : FamC B₂ (fun a => T (φ a)) := fun m =>
      (hC m).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨hφ hp.1, mem_univ _⟩
    refine ⟨hC0, fun q => T' (φ.prodMap φ q), fun m ξ a ha => ?_,
      ih h' (φ.prodMap φ) fun q hq => ⟨hφ hq.1, mem_univ _⟩⟩
    obtain ⟨L, hL, hLv⟩ := hD m ξ (φ a) (hφ ha)
    exact ⟨L.comp φ, hL.comp a φ.hasFDerivAt, fun b => hLv (φ b)⟩

/-- Composition with fixed sc-operators on both sides. -/
theorem IsScFam.sandwich {n : ℕ} {B : Set W} {T : W → ScOperator X Y} (h : IsScFam n W X Y B T)
    (L : ScOperator Y Z) (R : ScOperator X₂ X) :
    IsScFam n W X₂ Z B (fun a => L.comp ((T a).comp R)) := by
  induction n generalizing W X X₂ Y Z B T with
  | zero =>
    intro m
    exact (L m).continuous.comp_continuousOn ((h m).comp
      (continuous_fst.prodMk ((R m).continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, mem_univ _⟩)
  | succ n ih =>
    obtain ⟨hC, T', hD, h'⟩ := h
    have hC0 : FamC B (fun a => L.comp ((T a).comp R)) := fun m =>
      (L m).continuous.comp_continuousOn ((hC m).comp
        (continuous_fst.prodMk ((R m).continuous.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, mem_univ _⟩)
    refine ⟨hC0, fun q => L.comp ((T' q).comp R.shift), fun m ξ a ha => ?_, ih h' L R.shift⟩
    obtain ⟨L₀, hL, hLv⟩ := hD m (R (m + 1) ξ) a ha
    refine ⟨(L m).comp L₀, ?_, fun b => ?_⟩
    · have e : (fun a' => (L.comp ((T a').comp R)) m (X₂.incl m ξ)) =
          fun a' => L m (T a' m (X.incl m (R (m + 1) ξ))) := by
        funext a'
        simp only [ScOperator.comp_apply, R.incl_comm]
      rw [e]
      exact (L m).hasFDerivAt.comp a hL
    · simp only [ContinuousLinearMap.comp_apply, hLv, ScOperator.comp_apply]
      rfl

/-- Sums. -/
theorem IsScFam.add {n : ℕ} {B : Set W} {T₁ T₂ : W → ScOperator X Y} (h₁ : IsScFam n W X Y B T₁)
    (h₂ : IsScFam n W X Y B T₂) : IsScFam n W X Y B (fun a => T₁ a + T₂ a) := by
  induction n generalizing W X Y B T₁ T₂ with
  | zero => exact fun m => (h₁ m).add (h₂ m)
  | succ n ih =>
    obtain ⟨hC₁, T₁', hD₁, h₁'⟩ := h₁
    obtain ⟨hC₂, T₂', hD₂, h₂'⟩ := h₂
    refine ⟨fun m => (hC₁ m).add (hC₂ m), fun q => T₁' q + T₂' q, fun m ξ a ha => ?_,
      ih h₁' h₂'⟩
    obtain ⟨L₁, hL₁, hv₁⟩ := hD₁ m ξ a ha
    obtain ⟨L₂, hL₂, hv₂⟩ := hD₂ m ξ a ha
    exact ⟨L₁ + L₂, hL₁.add hL₂, fun b => by
      rw [add_apply, hv₁, hv₂]; rfl⟩

/-- Constant families. -/
theorem isScFam_const (n : ℕ) (B : Set W) (S : ScOperator X Y) :
    IsScFam n W X Y B (fun _ => S) := by
  induction n generalizing W X Y with
  | zero => exact fun m => ((S m).continuous.comp continuous_snd).continuousOn
  | succ n ih =>
    refine ⟨fun m => ((S m).continuous.comp continuous_snd).continuousOn,
      fun _ => ScOperator.zeroOp X.shift Y, fun m ξ a _ => ⟨0, hasFDerivAt_const _ _,
        fun b => rfl⟩, ih _ _⟩

end Closure

/-! ## 3. Descent along a level-wise surjective sc-operator -/

section Descent

variable {A Bs C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup Bs] [NormedSpace ℝ Bs] [CompleteSpace Bs] [NormedAddCommGroup C]
  [NormedSpace ℝ C]

/-- The map `Bs → C` induced by `S : A → C` through a surjection `Q : A → Bs` with
`ker Q ⊆ ker S`. -/
def descCLM (Q : A →L[ℝ] Bs) (hQ : Function.Surjective Q) (S : A →L[ℝ] C)
    (hS : ∀ x, Q x = 0 → S x = 0) : Bs →L[ℝ] C :=
  let hC := Q.exists_preimage_norm_le hQ
  let lift : Bs → A := fun y => (hC.choose_spec.2 y).choose
  have hlift : ∀ y, Q (lift y) = y := fun y => (hC.choose_spec.2 y).choose_spec.1
  have hlift' : ∀ y, ‖lift y‖ ≤ hC.choose * ‖y‖ := fun y => (hC.choose_spec.2 y).choose_spec.2
  have key : ∀ x y, Q x = y → S x = S (lift y) := fun x y h => by
    have := hS (x - lift y) (by rw [map_sub, h, hlift, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  LinearMap.mkContinuous
    { toFun := fun y => S (lift y)
      map_add' := fun y₁ y₂ => by
        rw [← key (lift y₁ + lift y₂) (y₁ + y₂) (by rw [map_add, hlift, hlift]), map_add]
      map_smul' := fun c y => by
        rw [← key (c • lift y) (c • y) (by rw [map_smul, hlift]), map_smul]; rfl }
    (‖S‖ * hC.choose) fun y => by
      change ‖S (lift y)‖ ≤ _
      calc ‖S (lift y)‖ ≤ ‖S‖ * ‖lift y‖ := S.le_opNorm _
        _ ≤ ‖S‖ * (hC.choose * ‖y‖) := mul_le_mul_of_nonneg_left (hlift' y) (norm_nonneg _)
        _ = _ := by ring

lemma descCLM_apply (Q : A →L[ℝ] Bs) (hQ : Function.Surjective Q) (S : A →L[ℝ] C)
    (hS : ∀ x, Q x = 0 → S x = 0) (x : A) : descCLM Q hQ S hS (Q x) = S x := by
  set hC := Q.exists_preimage_norm_le hQ
  have hl := (hC.choose_spec.2 (Q x)).choose_spec.1
  change S (hC.choose_spec.2 (Q x)).choose = S x
  have := hS ((hC.choose_spec.2 (Q x)).choose - x) (by rw [map_sub, hl, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end Descent

section DescentFam

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X X' Y : ScBanach}

/-- If `π` is open and `g ∘ π` is continuous at `x`, then `g` is continuous at `π x`. -/
lemma continuousAt_of_isOpenMap {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] {π : P → Q} (hπ : IsOpenMap π) {g : Q → R} {x : P}
    (h : ContinuousAt (g ∘ π) x) : ContinuousAt g (π x) := by
  intro V hV
  have h1 : (g ∘ π) ⁻¹' V ∈ 𝓝 x := h hV
  change g ⁻¹' V ∈ 𝓝 (π x)
  refine Filter.mem_of_superset (hπ.image_mem_nhds h1) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy

open scoped Classical in
/-- The descended derivative family. -/
def descFam (Q : ScOperator X' X) (hQ : ∀ m, Function.Surjective (Q m)) (B : Set W)
    (S' : W × W → ScOperator X'.shift Y)
    (hS : ∀ q : W × W, q.1 ∈ B → ∀ m (x : X' (m + 1)), Q (m + 1) x = 0 → S' q m x = 0)
    (q : W × W) : ScOperator X.shift Y :=
  if hq : q.1 ∈ B then
    { lvl := fun m => descCLM (Q (m + 1)) (hQ (m + 1)) (S' q m) (hS q hq m)
      incl_comm := fun m (x : X (m + 1 + 1)) => by
        obtain ⟨x', rfl⟩ := hQ (m + 1 + 1) x
        change Y.incl m (descCLM _ _ _ _ (Q (m + 1 + 1) x')) =
          descCLM _ _ _ _ (X.incl (m + 1) (Q (m + 1 + 1) x'))
        rw [descCLM_apply, Q.incl_comm, descCLM_apply]
        exact (S' q).incl_comm m x' }
  else ScOperator.zeroOp X.shift Y

lemma descFam_apply (Q : ScOperator X' X) (hQ : ∀ m, Function.Surjective (Q m)) (B : Set W)
    (S' : W × W → ScOperator X'.shift Y)
    (hS : ∀ q : W × W, q.1 ∈ B → ∀ m (x : X' (m + 1)), Q (m + 1) x = 0 → S' q m x = 0)
    {q : W × W} (hq : q.1 ∈ B) (m : ℕ) (x : X' (m + 1)) :
    descFam Q hQ B S' hS q m (Q (m + 1) x) = S' q m x := by
  simp only [descFam, dif_pos hq]
  exact descCLM_apply _ _ _ _ x

/-- **Descent**: if `T(a) ∘ Q = S(a)` on `B` for a level-wise surjective sc-operator `Q`, and `S`
is in the class, then so is `T`. -/
theorem IsScFam.descend {n : ℕ} {B : Set W} (hB : IsOpen B) (Q : ScOperator X' X)
    (hQ : ∀ m, Function.Surjective (Q m)) {S : W → ScOperator X' Y} {T : W → ScOperator X Y}
    (hTS : ∀ a ∈ B, ∀ m x, T a m (Q m x) = S a m x) (h : IsScFam n W X' Y B S) :
    IsScFam n W X Y B T := by
  have hC : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X X' Y : ScBanach}
      {B : Set W} (Q : ScOperator X' X) (_ : ∀ m, Function.Surjective (Q m))
      {S : W → ScOperator X' Y} {T : W → ScOperator X Y}, IsOpen B →
      (∀ a ∈ B, ∀ m x, T a m (Q m x) = S a m x) → FamC B S → FamC B T := by
    intro W _ _ X X' Y B Q hQ S T hB hTS hS m
    refine fun p hp => ContinuousAt.continuousWithinAt ?_
    obtain ⟨x', hx'⟩ := hQ m p.2
    have hopen : IsOpenMap (Prod.map (id : W → W) (Q m)) :=
      IsOpenMap.prodMap IsOpenMap.id ((Q m).isOpenMap (hQ m))
    have hmem : (p.1, x') ∈ B ×ˢ (univ : Set (X' m)) := ⟨hp.1, mem_univ _⟩
    have h1 : ContinuousAt (fun r : W × X' m => S r.1 m r.2) (p.1, x') :=
      (hS m).continuousAt ((hB.prod isOpen_univ).mem_nhds hmem)
    have h2 : ContinuousAt ((fun r : W × X m => T r.1 m r.2) ∘ Prod.map id (Q m)) (p.1, x') := by
      refine h1.congr ?_
      filter_upwards [(hB.prod isOpen_univ).mem_nhds hmem] with r hr
      exact (hTS r.1 hr.1 m r.2).symm
    have := continuousAt_of_isOpenMap hopen h2
    rwa [Prod.map_apply, id, hx'] at this
  induction n generalizing W X X' Y B S T with
  | zero => exact hC Q hQ hB hTS h
  | succ n ih =>
    obtain ⟨hCS, S', hD, h'⟩ := h
    have hker : ∀ q : W × W, q.1 ∈ B → ∀ m (x : X' (m + 1)), Q (m + 1) x = 0 → S' q m x = 0 := by
      intro q hq m x hx
      obtain ⟨L, hL, hLv⟩ := hD m x q.1 hq
      have hz : (fun a' => S a' m (X'.incl m x)) =ᶠ[𝓝 q.1] fun _ => (0 : Y m) := by
        filter_upwards [hB.mem_nhds hq] with a' ha'
        rw [← hTS a' ha', ← Q.incl_comm, hx, map_zero, map_zero]
      have := hL.unique ((hasFDerivAt_const (0 : Y m) q.1).congr_of_eventuallyEq hz)
      have e : q = (q.1, q.2) := rfl
      rw [e, ← hLv, this]
      rfl
    refine ⟨hC Q hQ hB hTS hCS, descFam Q hQ B S' hker, fun m ξ a ha => ?_,
      ih (hB.prod isOpen_univ) Q.shift (fun m => hQ (m + 1))
        (fun q hq m x => descFam_apply Q hQ B S' hker hq.1 m x) h'⟩
    obtain ⟨ξ', rfl⟩ := hQ (m + 1) ξ
    obtain ⟨L, hL, hLv⟩ := hD m ξ' a ha
    refine ⟨L, hL.congr_of_eventuallyEq ?_, fun b => ?_⟩
    · filter_upwards [hB.mem_nhds ha] with a' ha'
      rw [Q.incl_comm, hTS a' ha']
    · rw [hLv, descFam_apply Q hQ B S' hker (q := (a, b)) ha m ξ']

end DescentFam

/-! ## 4. The class gives sc^n -/

/-- The product rule for `(a, ξ) ↦ T(a) ξ`: if `a ↦ T(a) ξ₀` is differentiable at `a₀` and
`a ↦ T(a)` is Lipschitz near `a₀` in operator norm, then `(a, ξ) ↦ T(a) ξ` is differentiable at
`(a₀, ξ₀)`. -/
theorem hasFDerivAt_apply_prodW {W X Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : W → X →L[ℝ] Z) {a₀ : W} {ξ₀ : X}
    {L : W →L[ℝ] Z} (hL : HasFDerivAt (fun a => T a ξ₀) L a₀) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ a in 𝓝 a₀, ∀ η, ‖T a η - T a₀ η‖ ≤ K * ‖a - a₀‖ * ‖η‖) :
    HasFDerivAt (fun y : W × X => T y.1 y.2)
      (L.comp (ContinuousLinearMap.fst ℝ W X) + (T a₀).comp (ContinuousLinearMap.snd ℝ W X))
      (a₀, ξ₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have e : ∀ h : W × X, (T (h.1 + a₀) ξ₀ - T a₀ ξ₀ - L h.1) + (T (h.1 + a₀) h.2 - T a₀ h.2) =
      T ((a₀, ξ₀) + h).1 ((a₀, ξ₀) + h).2 - T (a₀, ξ₀).1 (a₀, ξ₀).2 -
        (L.comp (ContinuousLinearMap.fst ℝ W X) +
          (T a₀).comp (ContinuousLinearMap.snd ℝ W X)) h := by
    intro h
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [add_comm h.1 a₀]
    abel
  refine (Asymptotics.IsLittleO.add ?_ ?_).congr_left e
  · have h1 := hasFDerivAt_iff_isLittleO_nhds_zero.1 hL
    have ht : Tendsto (fun h : W × X => h.1) (𝓝 0) (𝓝 0) := by
      have := (continuous_fst (X := W) (Y := X)).tendsto 0
      simpa using this
    have h2 := h1.comp_tendsto ht
    have hO : (fun h : W × X => h.1) =O[𝓝 0] fun h => h :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => by
        rw [one_mul]; exact norm_fst_le h)
    refine (h2.trans_isBigO hO).congr_left fun h => ?_
    simp only [Function.comp, add_comm a₀ h.1]
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht2 : Tendsto (fun h : W × X => h.1 + a₀) (𝓝 0) (𝓝 a₀) := by
      have := ((continuous_fst (X := W) (Y := X)).add (continuous_const (y := a₀))).tendsto 0
      rw [Pi.add_apply, Prod.fst_zero, zero_add] at this
      exact this
    filter_upwards [ht2.eventually hK, Metric.ball_mem_nhds (0 : W × X)
      (by positivity : 0 < c / (K + 1))] with h hh hb
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hb
    have h1 := hh h.2
    rw [add_sub_cancel_right] at h1
    have a1 : K * ‖h.1‖ * ‖h.2‖ ≤ K * ‖h‖ * ‖h‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le h) hK0) (norm_snd_le h) (norm_nonneg _)
        (by positivity)
    have a2 : K * ‖h‖ * ‖h‖ ≤ c * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg h]) (norm_nonneg h)
    linarith

section ThmA

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {X Y : ScBanach}

/-- The map `(a, ξ) ↦ T(a) ξ` on `W ⊕ X`. -/
def famMap (T : W → ScOperator X Y) : ((ScBanach.const W).prod X) 0 → Y 0 := fun p => T p.1 0 p.2

/-- The domain `B ⊕ X`. -/
def famDom (X : ScBanach) (B : Set W) : Set (((ScBanach.const W).prod X) 0) := {p | p.1 ∈ B}

lemma toBase_famMap (T : W → ScOperator X Y) (m : ℕ) (x : ((ScBanach.const W).prod X) m) :
    Y.toBase m (T x.1 m x.2) = famMap T (((ScBanach.const W).prod X).toBase m x) := by
  have e : ((ScBanach.const W).prod X).toBase m x = (x.1, X.toBase m x.2) := by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  unfold famMap
  rw [e]
  exact (T x.1).toBase_comm m x.2

lemma levelMap_famMap (T : W → ScOperator X Y) (m : ℕ) (x : ((ScBanach.const W).prod X) m) :
    levelMap (famMap T) m x = T x.1 m x.2 :=
  levelMap_eq_of_toBase_eq (toBase_famMap T m x)

lemma mem_lvlSet_famDom {B : Set W} {m : ℕ} {x : ((ScBanach.const W).prod X) m} :
    x ∈ ((ScBanach.const W).prod X).lvlSet (famDom X B) m ↔ x.1 ∈ B := by
  rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase, ScBanach.const_toBase]; rfl

lemma lvlSet_famDom (B : Set W) (m : ℕ) :
    ((ScBanach.const W).prod X).lvlSet (famDom X B) m = B ×ˢ (univ : Set (X m)) := by
  ext x; rw [mem_lvlSet_famDom]; simp

lemma isScDomain_famDom {B : Set W} (hB : IsOpen B) :
    IsScDomain ((ScBanach.const W).prod X) (famDom X B) := by
  have := (isScDomain_univ ((ScBanach.const W).prod X)).inter_isOpen
    (hB.preimage continuous_fst : IsOpen (famDom X B))
  rwa [univ_inter] at this

lemma isSc0_famMap {B : Set W} {T : W → ScOperator X Y} (hC : FamC B T) :
    IsSc0 ((ScBanach.const W).prod X) Y (famDom X B) (famMap T) where
  mem_range m x _ := ⟨T x.1 m x.2, toBase_famMap T m x⟩
  continuousOn m := by
    rw [lvlSet_famDom]
    exact (hC m).congr fun x _ => levelMap_famMap T m x

/-- A local operator bound for a derivative family. -/
lemma FamD.local_bound {B : Set W} (hB : IsOpen B) {T : W → ScOperator X Y}
    {T' : W × W → ScOperator X.shift Y} (hD : FamD B T T') (hC : FamC (B ×ˢ univ) T') {a₀ : W}
    (ha₀ : a₀ ∈ B) : ∃ r > 0, ∃ K, 0 ≤ K ∧ Metric.ball a₀ r ⊆ B ∧
      ∀ a ∈ Metric.ball a₀ r, ∀ b (η : X 1), ‖T' (a, b) 0 η‖ ≤ K * ‖b‖ * ‖η‖ := by
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hB a₀ ha₀
  have hmem : (((a₀, 0) : W × W), (0 : X 1)) ∈ (B ×ˢ (univ : Set W)) ×ˢ (univ : Set (X 1)) :=
    ⟨⟨ha₀, mem_univ _⟩, mem_univ _⟩
  have hcont : ContinuousAt (fun p : (W × W) × X 1 => T' p.1 0 p.2) ((a₀, 0), 0) :=
    (hC 0).continuousAt (((hB.prod isOpen_univ).prod isOpen_univ).mem_nhds hmem)
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  set r := min ε₁ ε₂ with hr
  have hr0 : 0 < r := lt_min hε₁ hε₂
  refine ⟨r, hr0, 4 / r ^ 2, by positivity, (Metric.ball_subset_ball (min_le_left _ _)).trans hb₁,
    fun a ha b η => ?_⟩
  have haB : a ∈ B := hb₁ (Metric.ball_subset_ball (min_le_left _ _) ha)
  -- linearity in `b`
  obtain ⟨L, -, hLv⟩ := hD 0 η a haB
  have hlin : ∀ c : ℝ, T' (a, c • b) 0 η = c • T' (a, b) 0 η := fun c => by
    rw [← hLv, ← hLv, map_smul]
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    have := hlin 0
    simp only [zero_smul] at this
    rw [this, norm_zero]; positivity
  rcases eq_or_ne η 0 with hη | hη
  · rw [hη, map_zero, norm_zero]; positivity
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hηn : 0 < ‖η‖ := norm_pos_iff.2 hη
  set t := r / 2
  have ht : 0 < t := by positivity
  have hdist : dist (((a, (t / ‖b‖) • b) : W × W), (t / ‖η‖) • η) ((a₀, 0), 0) < ε₂ := by
    have e1 : ‖(t / ‖b‖) • b‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
    have e2 : ‖(t / ‖η‖) • η‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
    have hda : dist a a₀ < r := ha
    have htr : t < r := by simp only [t]; linarith
    rw [Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, e1, e2]
    refine lt_of_lt_of_le ?_ (min_le_right ε₁ ε₂)
    exact max_lt (max_lt hda htr) htr
  have h1 := hb₂ hdist
  dsimp only at h1
  rw [map_zero, dist_zero_right, map_smul, hlin, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)] at h1
  have e3 : ‖T' (a, b) 0 η‖ = (‖b‖ * ‖η‖ / t ^ 2) *
      (t / ‖η‖ * (t / ‖b‖ * ‖T' (a, b) 0 η‖)) := by field_simp
  rw [e3]
  have e4 : 4 / r ^ 2 * ‖b‖ * ‖η‖ = (‖b‖ * ‖η‖ / t ^ 2) * 1 := by
    simp only [t]; field_simp; ring
  rw [e4]
  exact mul_le_mul_of_nonneg_left h1.le (by positivity)

/-- **Families in the class are sc^n**: if `IsScFam n W X Y B T` with `B` open, then
`(a, ξ) ↦ T(a) ξ` is sc^n on `B ⊕ X`. -/
theorem IsScFam.isSck {n : ℕ} {B : Set W} {T : W → ScOperator X Y} (hB : IsOpen B)
    (h : IsScFam n W X Y B T) :
    IsSck n ((ScBanach.const W).prod X) Y (famDom X B) (famMap T) := by
  induction n generalizing W X Y B T with
  | zero => exact isSc0_famMap h
  | succ n ih =>
    classical
    have hT : IsScFam (n + 1) W X Y B T := h
    obtain ⟨hC, T', hD, h'⟩ := h
    set E := (ScBanach.const W).prod X
    have hU : IsScDomain E (famDom X B) := isScDomain_famDom hB
    -- the derivative family `D`
    let Lc : W × X 1 → (W →L[ℝ] Y 0) := fun x =>
      if hx : x.1 ∈ B then (hD 0 x.2 x.1 hx).choose else 0
    have hLc : ∀ x : W × X 1, x.1 ∈ B →
        HasFDerivAt (fun a' => T a' 0 (X.incl 0 x.2)) (Lc x) x.1 ∧
          ∀ b, Lc x b = T' (x.1, b) 0 x.2 := fun x hx => by
      simp only [Lc, dif_pos hx]; exact (hD 0 x.2 x.1 hx).choose_spec
    let D : E 1 → E 0 →L[ℝ] Y 0 := fun x =>
      (Lc x).comp (ContinuousLinearMap.fst ℝ W (X 0)) +
        (T x.1 0).comp (ContinuousLinearMap.snd ℝ W (X 0))
    have hder : ∀ x ∈ E.lvlSet (famDom X B) 1,
        HasFDerivWithinAt (famMap T ∘ E.toBase 1) ((D x).comp (E.toBase 1))
          (E.lvlSet (famDom X B) 1) x := by
      intro x hx
      have hxB : x.1 ∈ B := mem_lvlSet_famDom.1 hx
      obtain ⟨r, hr, K, hK0, hsub, hK⟩ := hD.local_bound hB h'.famC hxB
      have hlip : ∀ᶠ a in 𝓝 x.1, ∀ η : X 1, ‖(T a 0).comp (X.incl 0) η -
          (T x.1 0).comp (X.incl 0) η‖ ≤ K * ‖a - x.1‖ * ‖η‖ := by
        filter_upwards [Metric.ball_mem_nhds x.1 hr] with a ha η
        have hdiff : ∀ a' ∈ Metric.ball x.1 r,
            DifferentiableAt ℝ (fun a'' => T a'' 0 (X.incl 0 η)) a' := fun a' ha' =>
          (hLc (a', η) (hsub ha')).1.differentiableAt
        have hbd : ∀ a' ∈ Metric.ball x.1 r,
            ‖fderiv ℝ (fun a'' => T a'' 0 (X.incl 0 η)) a'‖ ≤ K * ‖η‖ := by
          intro a' ha'
          rw [(hLc (a', η) (hsub ha')).1.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
          rw [(hLc (a', η) (hsub ha')).2 b]
          have := hK a' ha' b η
          calc _ ≤ K * ‖b‖ * ‖η‖ := this
            _ = _ := by ring
        have := (convex_ball x.1 r).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
          (Metric.mem_ball_self hr) ha
        calc _ ≤ K * ‖η‖ * ‖a - x.1‖ := this
          _ = _ := by ring
      have hp := hasFDerivAt_apply_prodW (fun a => (T a 0).comp (X.incl 0)) (hLc x hxB).1 hK0 hlip
      have e : famMap T ∘ E.toBase 1 = fun y : W × X 1 => (T y.1 0).comp (X.incl 0) y.2 := rfl
      rw [e]
      refine (hp.congr_fderiv ?_).hasFDerivWithinAt
      ext y <;> rfl
    -- the tangent family
    let M : W × W → ScOperator (X.shift.prod X) (Y.shift.prod Y) := fun q =>
      (inlSc Y.shift Y).comp ((T q.1).shift.comp (fstSc X.shift X)) +
        ((inrSc Y.shift Y).comp ((T q.1).comp (sndSc X.shift X)) +
          (inrSc Y.shift Y).comp ((T' q).comp (fstSc X.shift X)))
    have hfst : MapsTo (ContinuousLinearMap.fst ℝ W W) (B ×ˢ univ) B := fun q hq => hq.1
    have hM : IsScFam n (W × W) (X.shift.prod X) (Y.shift.prod Y) (B ×ˢ univ) M :=
      ((hT.of_succ.shift.comp_clm _ hfst).sandwich _ _).add
        (((hT.of_succ.comp_clm _ hfst).sandwich _ _).add (h'.sandwich _ _))
    have hG := ih (hB.prod isOpen_univ) hM
    -- the reordering `((a, ξ), (b, η)) ↦ ((a, b), (ξ, η))`
    let σ : ScOperator E.tangent ((ScBanach.const (W × W)).prod (X.shift.prod X)) :=
      { lvl := fun m =>
          (((ContinuousLinearMap.fst ℝ W (X (m + 1))).comp
              (ContinuousLinearMap.fst ℝ (W × X (m + 1)) (W × X m))).prod
            ((ContinuousLinearMap.fst ℝ W (X m)).comp
              (ContinuousLinearMap.snd ℝ (W × X (m + 1)) (W × X m)))).prod
          (((ContinuousLinearMap.snd ℝ W (X (m + 1))).comp
              (ContinuousLinearMap.fst ℝ (W × X (m + 1)) (W × X m))).prod
            ((ContinuousLinearMap.snd ℝ W (X m)).comp
              (ContinuousLinearMap.snd ℝ (W × X (m + 1)) (W × X m))))
        incl_comm := fun _ _ => rfl }
    have hσ : MapsTo (σ 0) (E.tangentSet (famDom X B)) (famDom (X.shift.prod X) (B ×ˢ univ)) :=
      fun p hp => ⟨mem_lvlSet_famDom.1 (E.mem_tangentSet.1 hp), mem_univ _⟩
    have hcomp := IsSck.comp hU.tangentSet (isScDomain_famDom (hB.prod isOpen_univ)) hG
      (σ.isScSmooth hU.tangentSet n) hσ
    have heq : EqOn (famMap M ∘ σ 0) (tangentMapWith (famMap T) D) (E.tangentSet (famDom X B)) := by
      intro p hp
      have hpB : p.1.1 ∈ B := mem_lvlSet_famDom.1 (E.mem_tangentSet.1 hp)
      change M (p.1.1, p.2.1) 0 (p.1.2, p.2.2) = (levelMap (famMap T) 1 p.1, D p.1 p.2)
      rw [levelMap_famMap]
      refine Prod.ext ?_ ?_
      · change T p.1.1 1 p.1.2 + (0 + 0) = T p.1.1 1 p.1.2
        simp
      · change 0 + (T p.1.1 0 p.2.2 + T' (p.1.1, p.2.1) 0 p.1.2) =
          Lc p.1 p.2.1 + T p.1.1 0 p.2.2
        rw [(hLc p.1 hpB).2, zero_add, add_comm]
    have hTan := IsSck.congr hU.tangentSet heq hcomp
    have h1 : IsSc1With (famDom X B) (famMap T) D := ⟨isSc0_famMap hC, hder, hTan.isSc0⟩
    exact ⟨h1.isSc1, IsSck.congr hU.tangentSet
      (IsSc1.tangentMap_eqOn h1 (hU.uniqueDiffWithinAt 1)).symm hTan⟩

end ThmA

end GWMemoir.Neck
