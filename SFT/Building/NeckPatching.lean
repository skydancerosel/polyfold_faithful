import SFT.Building.NeckRead

/-!
# Patching for a surface with finitely many necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

A bundle `B` over a surface with cylindrical ends, its operator `D = cr A`, and finitely many necks `n`, each with a trivialization `𝒯 n` and a family `L_n(p)` of operators on pairs of maps.

* `NeckOpFamily`: what is used of a family of operators of a neck: the operator without gluing is given by `linAt`, there are uniform local parametrices for large `s`, and the change of the operator is small
  in norm on compact parts of the neck.
* `coreFn σ`: the cut-off function of the core, `1` off the discs and `0` for `s ≥ σ + 1`.
* `NeckSystem.necks`: the data of `SFT.Fredholm.Necks` on the spaces of the surface.
* **`NeckSystem.nonempty_patch`**: on every level there are the data `Necks.Patch`.
* **`NeckSystem.exists_uniform_inverse`**, **`NeckSystem.fredholmIndex_eventually_eq`**: for the operators `D + ∑ η'_n (L_n(p) - L_n(0)) ρ_n` on the surface: uniform inverses on complements, for all necks at
  once, and the index is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Filler (IsRep IsMulOp IsCutOp sgn exists_isRep_one exists_cutOp sgn_mul_sgn)
open SFT.Fredholm

noncomputable section

namespace SFT

/-! ## 1. Multiplications of pairs -/

section Pairs

variable {ι : Type} [Fintype ι] {ℓ m : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma isRep_eq_zero {hk : 2 ≤ ℓ + m} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → Orbit.Tgt ι} (h : IsRep hk x f) (h' : ∀ b (y : ℝ × ℝ), 0 < y.1 → f b y = 0) : x = 0 := by
  have h1 := h.unique (h.lin h (-1)) fun b y hy => by rw [h' b y hy, smul_zero, add_zero]
  rw [h1]; module

/-- A multiplication operator is determined by the values for `s > 0`. -/
theorem isMulOp_of_pos (hk : 2 ≤ ℓ + m) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {a₁ a₂ c₁ c₂ : ℝ} (h1 : ∀ s ≤ a₁, g s = c₁) (h2 : ∀ s, a₂ ≤ s → g s = c₂)
    {θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m}
    (h : ∀ x f, IsRep hk x f → ∃ f', IsRep hk (θ x) f' ∧ ∀ b (y : ℝ × ℝ), 0 < y.1 → f' b y = g y.1 • f b y) : IsMulOp (fun _ y => g y.1) θ := by
  obtain ⟨θ', h3⟩ := exists_mulPair (ι := ι) hk h0 hmono hg h1 h2
  intro hk x f hf
  obtain ⟨f', h4, h5⟩ := h x f hf
  exact h4.congr (h3 hk x f hf).cls fun b y hy => (h5 b y hy).symm

lemma isMulOp_sub_id {φ : Bool → ℝ × ℝ → ℝ} {θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (h : IsMulOp φ θ) :
    IsMulOp (fun b y => φ b y - 1) (θ - ContinuousLinearMap.id ℝ _) := fun hk x f hf => by
  have h1 := hf.lin (h hk x f hf) (-1)
  have e : (θ - ContinuousLinearMap.id ℝ ((pairSc ℓ δ h0 hmono (Option ι)) m)) x = (-1 : ℝ) • x + θ x := by
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply]; module
  rw [e]
  convert h1 using 3 with b y
  module

end Pairs

lemma _root_.SFT.Fredholm.StronglyContAt.comap_eval {𝒩 : Type*} {P : 𝒩 → Type*} [∀ n, TopologicalSpace (P n)] (p₀ : ∀ n, P n) (n : 𝒩) {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {T : P n → V →L[ℝ] V'} (h : StronglyContAt T (p₀ n)) : StronglyContAt (fun p : ∀ n, P n => T (p n)) p₀ := fun x =>
  (h x).comp (((continuous_apply n).comp continuous_fst).prodMk continuous_snd |>.tendsto (p₀, x))

/-! ## 2. Families of operators of a neck -/

section Family

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι]

/-- **A family of operators of a neck**, with the properties which are used in the patching. -/
structure NeckOpFamily (𝒯 : NeckTriv B A 𝓔 ι) {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {P : Type*} [TopologicalSpace P] (p₀ : P)
    (L : P → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) : Prop where
  isLocal : 𝒯.IsLocal (L p₀)
  par : ∀ m, ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)
    (c' : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' → Nonempty (LocalPar L p₀ m (fun _ => c) fun _ => c')
  small_left : ∀ m (φ : Bool → ℝ × ℝ → ℝ) (s₁ : ℝ), 0 ≤ s₁ → (∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0) → ∀ θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m,
    IsMulOp φ θ → Tendsto (fun p => ‖θ.comp (L p m - L p₀ m)‖) (𝓝 p₀) (𝓝 0)
  small_right : ∀ m (φ : Bool → ℝ × ℝ → ℝ) (s₁ : ℝ), 0 ≤ s₁ → (∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0) →
    ∀ θ : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m,
    IsMulOp φ θ → Tendsto (fun p => ‖(L p m - L p₀ m).comp θ‖) (𝓝 p₀) (𝓝 0)
  strongly : ∀ m, StronglyContAt (fun p => L p m) p₀

end Family

/-! ## 3. The surface with its necks -/

section System

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Finitely many necks of a surface**, with trivializations of the bundle at their ends. -/
structure NeckSystem (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (𝒩 : Type) (ι : Type) [Fintype ι] where
  δ : 𝒩 → ℕ → ℝ
  h0 : ∀ n, 0 ≤ δ n 0
  hmono : ∀ n, StrictMono (δ n)
  𝓔 : ∀ n, PairEnds W (δ n)
  disj : ∀ n k, n ≠ k → ∀ b b', Disjoint ((𝓔 n).disc b) ((𝓔 k).disc b')
  𝒯 : ∀ n, NeckTriv B A (𝓔 n) ι

variable {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι)

namespace NeckSystem

omit [Fintype 𝒩] in
lemma off_polar {n k : 𝒩} (h : n ≠ k) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (𝒮.𝓔 k).Off (X.polar ((𝒮.𝓔 n).φ b) p) := fun b' _ hq hqe =>
  Set.disjoint_left.1 (𝒮.disj n k h b b') (EndSystem.IsDisk.polar_disc _ hp) (hqe ▸ EndSystem.IsDisk.polar_disc _ hq.le)

/-- **The cut-off function of the core**: `1` off the discs, and `1 - χ(s)` on the discs, with `χ = 0` for `s ≤ σ` and `χ = 1` for `s ≥ σ + 1`. -/
def coreFn (σ : ℝ) (y : X.S) : ℝ := 1 - ∑ n, ∑ b, rampFn ((𝒮.𝓔 n).φ b) (cutAt σ) y

variable {σ : ℝ} (hσ : 0 ≤ σ)

include hσ

theorem contMDiff_coreFn : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (𝒮.coreFn σ) :=
  contMDiff_const.sub (contMDiff_finsetSum fun n _ => contMDiff_finsetSum fun b _ => contMDiff_rampFn (isRamp_cutAt hσ) ((𝒮.𝓔 n).disk b) ((𝒮.𝓔 n).mem b))

theorem coreFn_const {x : X.S} (hx : x ∈ W.pts) : ∀ᶠ y in 𝓝 x, 𝒮.coreFn σ y = 𝒮.coreFn σ x := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ n b, rampFn ((𝒮.𝓔 n).φ b) (cutAt σ) y = rampFn ((𝒮.𝓔 n).φ b) (cutAt σ) x :=
    eventually_all.2 fun n => eventually_all.2 fun b => rampFn_const (isRamp_cutAt hσ) ((𝒮.𝓔 n).disk b) ((𝒮.𝓔 n).mem b) hx
  filter_upwards [h1] with y hy
  simp only [coreFn, hy]

lemma coreFn_off {y : X.S} (hy : y ∉ W.pts) (h : ∀ n, (𝒮.𝓔 n).Off y) : 𝒮.coreFn σ y = 1 := by
  simp only [coreFn, (𝒮.𝓔 _).rampFn_of_off (isRamp_cutAt hσ) (h _) hy, Finset.sum_const_zero, sub_zero]

lemma coreFn_polar (n : 𝒩) (b : Bool) {p : ℝ × ℝ} (hp : 0 < p.1) : 𝒮.coreFn σ (X.polar ((𝒮.𝓔 n).φ b) p) = 1 - cutAt σ p.1 := by
  have hy := ((𝒮.𝓔 n).disk b).polar_notMem hp.le
  rw [coreFn, Finset.sum_eq_single n (fun k _ hk => Finset.sum_eq_zero fun b' _ => (𝒮.𝓔 k).rampFn_of_off (isRamp_cutAt hσ) (𝒮.off_polar hk.symm b hp.le) hy b') fun h => absurd (Finset.mem_univ _) h,
    Finset.sum_eq_single b (fun b' _ hb => ((𝒮.𝓔 n).rampFn_polar_ne (isRamp_cutAt hσ) hb.symm hp.le).self_of_nhds) fun h => absurd (Finset.mem_univ _) h, rampFn_polar ((𝒮.𝓔 n).disk b) hp.le]

omit hσ

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {P : 𝒩 → Type} [∀ n, TopologicalSpace (P n)] (p₀ : ∀ n, P n)
  (L : ∀ n, P n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))

/-- **The necks of the surface**, as data for the patching. The parameter is the family of the parameters of all necks. -/
def necks : Necks (∀ n, P n) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ) 𝒩 where
  X n := pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)
  Y n := pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)
  L n p := L n (p n)
  ρ n := (M n).ρ
  ρ' n := (M n).ρ'
  η n := (M n).η
  η' n := (M n).η'
  disj n k hnk m x := by
    have hk1 : 2 ≤ ℓ + 1 + m := by omega
    obtain ⟨f, h1, h2⟩ := (M n).ρ_spec m hk1 ((M k).η m x)
    obtain ⟨g, hg⟩ := exists_isRep_one hk1 x
    refine isRep_eq_zero h1 fun b y hy => ?_
    rw [h2 b y hy, ((M k).η_spec m hk1 x g hg).2 _ (((𝒮.𝓔 n).disk b).polar_notMem hy.le) (𝒮.off_polar hnk b hy.le), map_zero, smul_zero]
  disj' n k hnk m x := by
    have hk : 2 ≤ ℓ + m := by omega
    obtain ⟨f, h1, h2⟩ := (M n).ρ'_spec m hk ((M k).η' m x)
    obtain ⟨g, hg⟩ := exists_isRep_one hk x
    refine isRep_eq_zero h1 fun b y hy => ?_
    rw [h2 b y hy, ((M k).η'_spec m hk x g hg).2 _ (((𝒮.𝓔 n).disk b).polar_notMem hy.le) (𝒮.off_polar hnk b hy.le), _root_.zero_apply, map_zero, smul_zero]

variable {D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

/-- `ρ η` is the multiplication with `κ²`. -/
theorem isMulOp_ρη {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {𝒯 : NeckTriv B A 𝓔 ι} (M : NeckMaps hB 𝒯 hℓ h0 hmono) (m : ℕ) :
    IsMulOp (fun _ y => 𝒯.κ y.1 * 𝒯.κ y.1) ((M.ρ m).comp (M.η m)) := by
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  refine isMulOp_of_pos hk1 (g := fun s => 𝒯.κ s * 𝒯.κ s) (𝒯.isRamp_κ.smooth.mul 𝒯.isRamp_κ.smooth) (a₁ := 𝒯.s₀ + 1) (a₂ := 𝒯.s₀ + 2) (c₁ := 0) (c₂ := 1)
    (fun s hs => by rw [𝒯.κ_zero hs, zero_mul]) (fun s hs => by rw [𝒯.κ_one hs, one_mul]) fun x f hf => ?_
  obtain ⟨f', h1, h2⟩ := M.ρ_spec m hk1 (M.η m x)
  refine ⟨f', h1, fun b y hy => ?_⟩
  rw [h2 b y hy, (M.η_spec m hk1 x f hf).1 b y hy, map_smul, smul_smul]
  rcases le_or_gt y.1 (𝒯.s₀ + 1) with h | h
  · rw [𝒯.κ_zero h, zero_mul, zero_smul, zero_smul]
  · rw [(𝒯.T b).L_L' y ((𝒯.le_s₀ b).trans_lt (by linarith))]

/-- `ρ' η'` is the multiplication with `κ²`. -/
theorem isMulOp_ρη' {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {𝒯 : NeckTriv B A 𝓔 ι} (M : NeckMaps hB 𝒯 hℓ h0 hmono) (m : ℕ) :
    IsMulOp (fun _ y => 𝒯.κ y.1 * 𝒯.κ y.1) ((M.ρ' m).comp (M.η' m)) := by
  have hk : 2 ≤ ℓ + m := by omega
  refine isMulOp_of_pos hk (g := fun s => 𝒯.κ s * 𝒯.κ s) (𝒯.isRamp_κ.smooth.mul 𝒯.isRamp_κ.smooth) (a₁ := 𝒯.s₀ + 1) (a₂ := 𝒯.s₀ + 2) (c₁ := 0) (c₂ := 1)
    (fun s hs => by rw [𝒯.κ_zero hs, zero_mul]) (fun s hs => by rw [𝒯.κ_one hs, one_mul]) fun x f hf => ?_
  obtain ⟨f', h1, h2⟩ := M.ρ'_spec m hk (M.η' m x)
  refine ⟨f', h1, fun b y hy => ?_⟩
  rw [h2 b y hy, (M.η'_spec m hk x f hf).1 b y hy, map_smul, smul_smul]
  rcases le_or_gt y.1 (𝒯.s₀ + 1) with h | h
  · rw [𝒯.κ_zero h, mul_zero, zero_mul, zero_smul, zero_smul]
  · rw [(𝒯.T b).L_L' y ((𝒯.le_s₀ b).trans_lt (by linarith)), show sgn b * 𝒯.κ y.1 * (sgn b * 𝒯.κ y.1) = (sgn b * sgn b) * (𝒯.κ y.1 * 𝒯.κ y.1) by ring, sgn_mul_sgn, one_mul]

omit [Fintype 𝒩] in
/-- The value of a form at a point of a disc is determined by the value on `∂_s`. -/
theorem form_eq_at {m : ℕ} (n : 𝒩) {w w' : (B.sp ℓ hℓ) m} (b : Bool) {p : ℝ × ℝ} (hp : 0 < p.1)
    (h : B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) p)) = B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w' (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) p))) :
    B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w = B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w' := by
  have hy := ((𝒮.𝓔 n).disk b).polar_notMem hp.le
  have hs1 := ((𝒮.𝓔 n).disk b).polar_mem hp.le
  have hs2 : (𝒮.𝓔 n).φ b (X.polar ((𝒮.𝓔 n).φ b) p) ≠ 0 := by rw [((𝒮.𝓔 n).disk b).apply_polar hp.le]; exact expPolar_ne_zero _
  rw [← B.antiForm_eq (B.ev_mem_forms w).1 hy ((𝒮.𝓔 n).disk b).hol hs1 hs2, ← B.antiForm_eq (B.ev_mem_forms w').1 hy ((𝒮.𝓔 n).disk b).hol hs1 hs2]
  exact congrArg _ h

omit [Fintype 𝒩] in
/-- Two forms are equal if they are equal off the points of `W` on the vector field `∂_s` of the discs, and off the discs. -/
theorem form_ext {m : ℕ} (n : 𝒩) {w w' : (B.sp ℓ hℓ) m} (h1 : ∀ b (p : ℝ × ℝ), 0 < p.1 → B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) p)) =
      B.ev hℓ m (X.polar ((𝒮.𝓔 n).φ b) p) w' (X.ds ((𝒮.𝓔 n).φ b) (X.polar ((𝒮.𝓔 n).φ b) p)))
    (h2 : ∀ y ∉ W.pts, (𝒮.𝓔 n).Off y → B.ev hℓ m y w = B.ev hℓ m y w') : w = w' := by
  refine EndSystem.EndBundle.ev_inj (B := B) fun y => ?_
  by_cases hy : y ∈ W.pts
  · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
  rcases (𝒮.𝓔 n).cases_pt y with hO | ⟨b, p, hp, rfl⟩
  · exact h2 y hy hO
  · exact 𝒮.form_eq_at n b hp (h1 b p hp)

include hD in
/-- **The data for the patching exist on every level.** -/
theorem nonempty_patch (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hL : ∀ n, NeckOpFamily (𝒮.𝒯 n) (p₀ n) (L n)) (m : ℕ) : Nonempty ((𝒮.necks M L).Patch D p₀ m) := by
  classical
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  choose σ₀ hσ₀ using fun n => (hL n).par m
  obtain ⟨σ₁, hσ₁⟩ := Finite.exists_le σ₀
  obtain ⟨σ₂, hσ₂⟩ := Finite.exists_le fun n => (𝒮.𝒯 n).s₀
  set σ := max 0 (max σ₁ σ₂) with hσ
  have s0 : 0 ≤ σ := le_max_left _ _
  have s1 : ∀ n, σ₀ n ≤ σ := fun n => (hσ₁ n).trans ((le_max_left _ _).trans (le_max_right _ _))
  have s2 : ∀ n, (𝒮.𝒯 n).s₀ ≤ σ := fun n => (hσ₂ n).trans ((le_max_right _ _).trans (le_max_right _ _))
  have s3 : 0 ≤ σ + 3 := by linarith
  have s4 : 0 ≤ σ + 4 := by linarith
  have hcut : ∀ s : ℝ, cutAt 3 (s - σ) = cutAt (σ + 3) s := fun s => by simp only [cutAt]; congr 1; ring
  -- the cut-off operators
  choose c hc using fun n => exists_cutOp (h0 := 𝒮.h0 n) (hmono := 𝒮.hmono n) (ι := ι) (ℓ + 1) hk1 σ
  choose c' hc' using fun n => exists_cutOp (h0 := 𝒮.h0 n) (hmono := 𝒮.hmono n) (ι := ι) ℓ hk σ
  obtain ⟨χ, hχ⟩ := exists_fnSec hB (𝒮.contMDiff_coreFn s3) hΓ (hℓ.trans (Nat.le_succ ℓ))
  obtain ⟨χ', hχ'⟩ := exists_fnForm (B := B) (𝒮.contMDiff_coreFn s3) hℓ
  obtain ⟨χt, hχt⟩ := exists_fnSec hB (𝒮.contMDiff_coreFn s4) hΓ (hℓ.trans (Nat.le_succ ℓ))
  obtain ⟨χt', hχt'⟩ := exists_fnForm (B := B) (𝒮.contMDiff_coreFn s4) hℓ
  have hpr : ∀ n, Tendsto (fun p : ∀ n, P n => p n) (𝓝 p₀) (𝓝 (p₀ n)) := fun n => (continuous_apply n).tendsto p₀
  have hone : ∀ (a : ℝ), ContDiff ℝ ∞ fun s => 1 - cutAt a s := fun a => contDiff_const.sub (contDiff_cutAt a)
  -- the product of the cut-off functions
  have hprod : ∀ s : ℝ, (1 - cutAt (σ + 4) s) * (1 - cutAt (σ + 3) s) = 1 - cutAt (σ + 3) s := fun s => by
    rcases le_total s (σ + 4) with h | h
    · rw [cutAt_zero h, sub_zero, one_mul]
    · rw [cutAt_one (a := σ + 3) (by linarith)]; ring
  have hκc : ∀ n (s : ℝ), (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s * cutAt (σ + 3) s = cutAt (σ + 3) s := fun n s => by
    rcases le_total s (σ + 3) with h | h
    · rw [cutAt_zero h, mul_zero]
    · rw [(𝒮.𝒯 n).κ_one (by linarith [s2 n]), one_mul, one_mul]
  have hκs : ∀ n (s : ℝ), s ≤ (𝒮.𝒯 n).s₀ → cutAt (σ + 3) s = 0 := fun n s h => cutAt_zero (by linarith [s2 n])
  have sumE : ∀ x, χt m (χ m x) + ∑ n, (M n).η m (c n ((M n).ρ m x)) = x := fun x => EndSystem.EndBundle.sev_inj hB fun y => by
    have hx := EndSystem.EndBundle.sev_mem hB x
    choose f hf1 hf2 using fun n => (M n).ρ_spec m hk1 x
    have hη := fun n => (M n).η_spec m hk1 _ _ (hc n _ _ (hf1 n))
    rw [map_add, map_sum, hχt, hχ]
    by_cases hy : y ∈ W.pts
    · have h0 : ∀ v, EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m y v = 0 := fun v => (EndSystem.mem_maps.1 (EndSystem.EndBundle.sev_mem hB v).1).2.1 y (hΓ y hy)
      simp only [h0, smul_zero, Finset.sum_const_zero, add_zero]
    by_cases hO : ∀ n, (𝒮.𝓔 n).Off y
    · rw [𝒮.coreFn_off s4 hy hO, 𝒮.coreFn_off s3 hy hO, one_smul, one_smul, Finset.sum_eq_zero fun n _ => (hη n).2 y hy (hO n), add_zero]
    · push Not at hO
      obtain ⟨n, hn⟩ := hO
      obtain ⟨b, p, hp, rfl⟩ := ((𝒮.𝓔 n).cases_pt y).resolve_left hn
      rw [Finset.sum_eq_single n (fun k _ hkn => (hη k).2 _ hy (𝒮.off_polar hkn.symm b hp.le)) fun h => absurd (Finset.mem_univ _) h, 𝒮.coreFn_polar s4 n b hp, 𝒮.coreFn_polar s3 n b hp, smul_smul, hprod]
      rw [(hη n).1 b p hp, hf2 n b p hp, hcut, map_smul, map_smul, smul_smul, smul_smul]
      rcases le_or_gt p.1 (𝒮.𝒯 n).s₀ with h | h
      · rw [hκs n _ h]; simp
      · rw [((𝒮.𝒯 n).T b).L'_L p (((𝒮.𝒯 n).le_s₀ b).trans_lt h), EndSystem.EndBundle.sev_proj, show (𝒮.𝒯 n).κ p.1 * cutAt (σ + 3) p.1 * (𝒮.𝒯 n).κ p.1 = cutAt (σ + 3) p.1 by rw [mul_right_comm, hκc], ← add_smul, sub_add_cancel, one_smul]
  have sumF : ∀ x, χt' m (χ' m x) + ∑ n, (M n).η' m (c' n ((M n).ρ' m x)) = x := fun x => EndSystem.EndBundle.ev_inj (B := B) fun y => by
    choose f hf1 hf2 using fun n => (M n).ρ'_spec m hk x
    have hη := fun n => (M n).η'_spec m hk _ _ (hc' n _ _ (hf1 n))
    by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    by_cases hO : ∀ n, (𝒮.𝓔 n).Off y
    · rw [map_add, map_sum, hχt', hχ', 𝒮.coreFn_off s4 hy hO, 𝒮.coreFn_off s3 hy hO, one_smul, one_smul, Finset.sum_eq_zero fun n _ => (hη n).2 y hy (hO n), add_zero]
    · push Not at hO
      obtain ⟨n, hn⟩ := hO
      obtain ⟨b, p, hp, rfl⟩ := ((𝒮.𝓔 n).cases_pt y).resolve_left hn
      refine 𝒮.form_eq_at n b hp ?_
      rw [map_add, map_sum, hχt', hχ', Finset.sum_eq_single n (fun k _ hkn => (hη k).2 _ hy (𝒮.off_polar hkn.symm b hp.le)) fun h => absurd (Finset.mem_univ _) h, 𝒮.coreFn_polar s4 n b hp,
        𝒮.coreFn_polar s3 n b hp, smul_smul, hprod, _root_.add_apply, _root_.smul_apply]
      rw [(hη n).1 b p hp, hf2 n b p hp, hcut, map_smul, map_smul, smul_smul, smul_smul]
      rcases le_or_gt p.1 (𝒮.𝒯 n).s₀ with h | h
      · rw [hκs n _ h]; simp
      · rw [((𝒮.𝒯 n).T b).L'_L p (((𝒮.𝒯 n).le_s₀ b).trans_lt h), (B.ev_mem_forms x).1.proj hy, show sgn b * (𝒮.𝒯 n).κ p.1 * cutAt (σ + 3) p.1 * (sgn b * (𝒮.𝒯 n).κ p.1) = (sgn b * sgn b) * ((𝒮.𝒯 n).κ p.1 * (𝒮.𝒯 n).κ p.1 * cutAt (σ + 3) p.1) by ring,
          sgn_mul_sgn, hκc, one_mul, ← add_smul, sub_add_cancel, one_smul]
  exact ⟨{
    c := fun n _ => c n
    c' := fun n _ => c' n
    par := fun n => ((hσ₀ n σ (s1 n) (c n) (c' n) (fun _ => hc n) fun _ => hc' n).some.comap (hpr n) rfl).some
    χ := χ
    χ' := χ'
    χt := χt
    χt' := χt'
    read := fun n => (M n).read hD (hL n).isLocal hΓ m
    ext := fun n => (M n).ext hD (hL n).isLocal m
    comm := raises_comm hB (𝒮.contMDiff_coreFn s3) (fun x hx => 𝒮.coreFn_const s3 hx) hD hχ hχ' m
    commt := by
      obtain ⟨K, hK⟩ := raises_comm hB (𝒮.contMDiff_coreFn s4) (fun x hx => 𝒮.coreFn_const s4 hx) hD hχt hχt' m
      refine ⟨-K, fun x => ?_⟩
      rw [_root_.neg_apply, map_neg, ← hK x, _root_.sub_apply, _root_.sub_apply, neg_sub]
    small_left := fun n => (Nearly.of_small ((hL n).small_left m _ ((𝒮.𝒯 n).s₀ + 2) (by linarith [(𝒮.𝒯 n).one_le]) (fun b y hy => by
        rw [(𝒮.𝒯 n).κ_one hy, one_mul, sub_self]) _ (isMulOp_sub_id (isMulOp_ρη' (M n) m))) (by rw [sub_self, ContinuousLinearMap.comp_zero])).comap (hpr n) rfl
    small_right := fun n => (Nearly.of_small ((hL n).small_right m _ ((𝒮.𝒯 n).s₀ + 2) (by linarith [(𝒮.𝒯 n).one_le]) (fun b y hy => by
        rw [(𝒮.𝒯 n).κ_one hy, one_mul, sub_self]) _ (isMulOp_sub_id (isMulOp_ρη (M n) m))) (by rw [sub_self, ContinuousLinearMap.zero_comp])).comap (hpr n) rfl
    small_core := fun n => by
      obtain ⟨θ, hθ⟩ := exists_mulPair (ι := ι) hk (𝒮.h0 n) (𝒮.hmono n) (hone (σ + 3)) (a₁ := σ + 3) (a₂ := σ + 4) (c₁ := 1) (c₂ := 0) (fun s hs => by rw [cutAt_zero hs, sub_zero])
        fun s hs => by rw [cutAt_one (by linarith), sub_self]
      have e : (χ' m).comp ((M n).η' m) = ((M n).η' m).comp θ := by
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨f, hf⟩ := exists_isRep_one hk x
        obtain ⟨a1, a2⟩ := (M n).η'_spec m hk x f hf
        obtain ⟨b1, b2⟩ := (M n).η'_spec m hk _ _ (hθ hk x f hf)
        refine 𝒮.form_ext n (fun b p hp => ?_) fun y hy hO => ?_
        · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ', b1 b p hp, _root_.smul_apply, a1 b p hp, 𝒮.coreFn_polar s3 n b hp, map_smul, smul_comm]
        · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ', b2 y hy hO, a2 y hy hO, smul_zero]
      have h1 := (Nearly.of_small ((hL n).small_left m _ (σ + 4) s4 (fun b y hy => by rw [cutAt_one (by linarith), sub_self]) θ hθ) (by rw [sub_self, ContinuousLinearMap.comp_zero])).comap (hpr n) rfl
      refine (h1.comp_op (M n).η').congr (Eventually.of_forall fun p x => ?_)
      change ((χ' m).comp ((M n).η' m)) _ = _
      rw [e]; rfl
    small_coret := fun n => by
      obtain ⟨θ, hθ⟩ := exists_mulPair (ι := ι) hk1 (𝒮.h0 n) (𝒮.hmono n) (hone (σ + 4)) (a₁ := σ + 4) (a₂ := σ + 5) (c₁ := 1) (c₂ := 0) (fun s hs => by rw [cutAt_zero hs, sub_zero])
        fun s hs => by rw [cutAt_one (by linarith), sub_self]
      have e : ((M n).ρ m).comp (χt m) = θ.comp ((M n).ρ m) := by
        refine ContinuousLinearMap.ext fun x => ?_
        obtain ⟨f, a1, a2⟩ := (M n).ρ_spec m hk1 x
        obtain ⟨g, b1, b2⟩ := (M n).ρ_spec m hk1 (χt m x)
        refine b1.unique (hθ hk1 _ f a1) fun b y hy => ?_
        rw [b2 b y hy, a2 b y hy, hχt, 𝒮.coreFn_polar s4 n b hy, map_smul, smul_comm]
      have h1 := (Nearly.of_small ((hL n).small_right m _ (σ + 5) (by linarith) (fun b y hy => by rw [cutAt_one (by linarith), sub_self]) θ hθ) (by rw [sub_self, ContinuousLinearMap.zero_comp])).comap (hpr n) rfl
      refine (h1.comp_right (BddNear.const ((M n).ρ m))).congr (Eventually.of_forall fun p x => ?_)
      change _ = ((𝒮.necks M L).dif p₀ n m p) ((θ.comp ((M n).ρ m)) x)
      rw [← e]; rfl
    sum_E := Eventually.of_forall fun _ => sumE
    sum_F := Eventually.of_forall fun _ => sumF }⟩

include hD in
/-- **Uniform inverses for all necks at once**: for a splitting of `D`, the maps `(x, c) ↦ T_p x + c` on the complement and the cokernel are isomorphisms on the level `m` for `p` near `p₀`, with a common bound
for the inverses. -/
theorem exists_uniform_inverse (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hL : ∀ n, NeckOpFamily (𝒮.𝒯 n) (p₀ n) (L n)) (s : ScFredholmSplitting D) (m : ℕ) :
    ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∃ e : ((EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))).levelSub s.X m × (B.sp ℓ hℓ).levelSub s.C m) ≃L[ℝ] (B.sp ℓ hℓ) m,
      (∀ q, e q = (𝒮.necks M L).op D p₀ p m q.1 + q.2) ∧ ‖e.toContinuousLinearMap‖ ≤ C ∧ ‖e.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨Q⟩ := 𝒮.nonempty_patch M p₀ L hD hΓ hL m
  exact Necks.exists_uniform_inverse s Q fun n => StronglyContAt.comap_eval p₀ n ((hL n).strongly m)

include hD in
/-- **The index of the operators on the surface is constant near `p₀`**, on every level. -/
theorem fredholmIndex_eventually_eq (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) (hL : ∀ n, NeckOpFamily (𝒮.𝒯 n) (p₀ n) (L n)) (hF : IsScFredholm D) (m : ℕ) :
    ∀ᶠ p in 𝓝 p₀, ((𝒮.necks M L).op D p₀ p m).IsFredholm ∧ fredholmIndex ((𝒮.necks M L).op D p₀ p m) = fredholmIndex (D m) := by
  obtain ⟨Q⟩ := 𝒮.nonempty_patch M p₀ L hD hΓ hL m
  exact Necks.fredholmIndex_eventually_eq hF Q fun n => StronglyContAt.comap_eval p₀ n ((hL n).strongly m)

end NeckSystem

end System

end SFT
