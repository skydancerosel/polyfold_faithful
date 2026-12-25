import SFT.Filler.NeckLocalPar

/-!
# The filled operators far from the middle of the neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–§4.5.

The gluing changes a pair of maps only for `|s| ≥ R/2 - 1`.  So the filled operators `𝓛_v` and the operator `𝓛_0` at the broken curve are close on the part `|s| ≤ s₁` of the two half-cylinders, in the
operator norm, although `𝓛_v` does not converge to `𝓛_0` in the operator norm.

* `IsMulOp φ θ`: the operator `θ` is the multiplication with the functions `φ` at the two ends.
* **`linGlued_eq_near`**: if `a(v) ≠ 0`, the values of `𝓛'_v k` for `s < R/2 - 1` are those of the pair of operators at `h₀`.
* `mulOp_linGlued`, `linGlued_mulOp`: `θ 𝓛'_v = θ D_v` and `𝓛'_v θ = D_v θ` for `s₁ ≤ R/2 - 1`, where `D_v` is the pair of operators at `h₀` and `φ = 0` for `s ≥ s₁`.
* **`tendsto_mulOp_linFill`**, **`tendsto_linFill_mulOp`**: `‖θ (𝓛_v - 𝓛_0)‖ → 0` and `‖(𝓛_v - 𝓛_0) θ‖ → 0` for `v → 0`, on every level; `a(v) = 0` is included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData linAt)

noncomputable section

namespace SFT.Filler

variable {ι : Type} [Fintype ι]

/-- **The multiplication with the functions `φ`** at the two ends; `y.1 = |s|`. -/
def IsMulOp {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (φ : Bool → ℝ × ℝ → ℝ)
    (θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m) : Prop :=
  ∀ (hk : 2 ≤ ℓ + m) x f, IsRep hk x f → IsRep hk (θ x) fun b y => φ b y • f b y

/-- The cut-off functions of the local parametrix are of this form. -/
lemma isMulOp_of_isCutOp {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {σ : ℝ}
    {c : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (h : IsCutOp σ c) : IsMulOp (fun _ y => cutAt 3 (y.1 - σ)) c := h

/-- **The multiplication with `1 - χ(s - σ)`**, which is `0` for `s ≥ σ + 4`. -/
lemma isMulOp_one_sub {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {σ : ℝ}
    {c : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m} (h : IsCutOp σ c) :
    IsMulOp (fun _ y => 1 - cutAt 3 (y.1 - σ)) (ContinuousLinearMap.id ℝ _ - c) := fun hk x f hf => by
  have h1 := (h hk x f hf).lin hf (-1)
  have e : (ContinuousLinearMap.id ℝ ((pairSc ℓ δ h0 hmono (Option ι)) m) - c) x = (-1 : ℝ) • c x + x := by
    rw [sub_apply, ContinuousLinearMap.id_apply]; module
  rw [e]
  convert h1 using 3 with b y
  module

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {T : ℝ} (hC : IsCRNeck N Dx Dy T)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
  {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f g g' : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} {p : P}

include hC in
/-- **For `s < R/2 - 1` the operator `𝓛'_v` is the pair of operators at `h₀`.** -/
theorem linGlued_eq_near (hv : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g) (hg' : IsRep (by omega : 2 ≤ ℓ + m) (linPairAt Dx Dy hℓ δ h0 hmono p hh m k) g')
    (b : Bool) {y : ℝ × ℝ} (hy0 : 0 < y.1) (hy : y.1 < glLength (N.a p) / 2 - 1) : g b y = g' b y := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  have hR := N.two_le_R hv ha
  have key := fun {y} (hy : y.1 ∈ Ioo 0 (glLength (N.a p))) => gluR_linGlued hℓ hβ hh hC hv ha hf₀ hf hg (y := y) hy
  have hM := hC.matching p hv ha
  have h2 := linPairAt_rep hℓ hh p hf₀ hf hg' hy0
  set R := glLength (N.a p)
  set ϑ := glTwist (N.a p)
  cases b
  · have h1 : g false y = gluR β g R ϑ true ((R, ϑ) - y) := by
      rw [gluR, hβ.zero_of_ge (by simp only [Prod.fst_sub]; linarith), sub_sub_cancel]; simp
    rw [h1, key ⟨by simp only [Prod.fst_sub]; linarith, by simp only [Prod.fst_sub]; linarith⟩, h2.2]
    have h3 := linAt_shift (J := fun z => Dy.J (p, z)) (w := Dy.cylMap 0 0 p + fun y => f₀ false (-y)) (w' := fun y => f false (-y)) (-(R, ϑ)) ((R, ϑ) - y)
    rw [show (R, ϑ) - y + -(R, ϑ) = -y by abel] at h3
    rw [← h3, show (fun z => Dx.J (p, z)) = fun z => Dy.J (p, z) from funext hM.J_eq]
    have h4 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((R, ϑ) - y), R / 2 + 1 < z.1 := (continuous_fst.tendsto _).eventually (lt_mem_nhds (by simp only [Prod.fst_sub]; linarith))
    refine linAt_congr ?_ ?_
    · filter_upwards [h4] with z hz
      simp only [Pi.add_apply, gluR, hβ.zero_of_ge (show 1 ≤ z.1 - R / 2 by linarith), Bool.not_true, CRData.cylMap, hM.q_eq]
      rw [show -(z + -(R, ϑ)) = (R, ϑ) - z by abel]
      simp [sub_eq_add_neg, ϑ]
    · filter_upwards [h4] with z hz
      simp only [gluR, hβ.zero_of_ge (show 1 ≤ z.1 - R / 2 by linarith), Bool.not_true]
      rw [show -(z + -(R, ϑ)) = (R, ϑ) - z by abel]
      simp
  · have h1 : g true y = gluR β g R ϑ true y := by
      rw [gluR, hβ.one_of_le _ (by linarith)]; simp
    rw [h1, key ⟨hy0, by linarith⟩, h2.1]
    have h4 : ∀ᶠ z : ℝ × ℝ in 𝓝 y, z.1 < R / 2 - 1 := (continuous_fst.tendsto y).eventually (gt_mem_nhds hy)
    refine linAt_congr ?_ ?_
    · filter_upwards [h4] with z hz
      simp only [Pi.add_apply, gluR, hβ.one_of_le _ (show z.1 - R / 2 ≤ -1 by linarith)]; simp
    · filter_upwards [h4] with z hz
      simp only [gluR, hβ.one_of_le _ (show z.1 - R / 2 ≤ -1 by linarith)]; simp

include hC in
/-- If `k` vanishes for `s > s₁`, then so does `𝓛'_v k`, `s₁ ≤ R/2 - 1`. -/
theorem linGlued_eq_zero_far (hv : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (hf : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k) g) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ glLength (N.a p) / 2 - 1)
    (hz : ∀ b (y : ℝ × ℝ), s < y.1 → f b y = 0) (b : Bool) {y : ℝ × ℝ} (hy : s < y.1) : g b y = 0 := by
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose
  have hR := N.two_le_R hv ha
  have key := fun {y} (hy : y.1 ∈ Ioo 0 (glLength (N.a p))) => gluR_linGlued hℓ hβ hh hC hv ha hf₀ hf hg (y := y) hy
  have key' := antR_linGlued hℓ hβ hh hv ha hf hg
  have hlam : ∀ j, lamR N β p f j = 0 := fun j => by
    have e : ∀ t : ℝ, gluR β f (glLength (N.a p)) (glTwist (N.a p)) true (glLength (N.a p) / 2, t) = 0 := fun t => by
      rw [gluR, hz _ _ (show s < glLength (N.a p) / 2 by linarith), hz _ _ (by simp only [Prod.fst_sub]; linarith)]; simp
    simp [lamR, e, LoopMat.app]
  simp only [hlam] at key'
  set R := glLength (N.a p)
  set ϑ := glTwist (N.a p)
  -- the anti-glued function of `f` is `0`
  have a1 : antR β f R ϑ = fun _ => 0 := funext fun z => by
    rw [antR]
    rcases le_or_gt z.1 s with h | h
    · rw [hβ.one_of_le _ (by linarith), hz false _ (by simp only [Prod.fst_sub]; linarith)]; simp
    · rw [hz true _ h]
      rcases lt_or_ge z.1 (R - s) with h' | h'
      · rw [hz false _ (by simp only [Prod.fst_sub]; linarith)]; simp
      · rw [hβ.zero_of_ge (by linarith)]; simp
  have a2 : ∀ z, antR β g R ϑ z = 0 := fun z => by
    have e0 : ∀ (A : LoopMat P (Option ι) (Option ι)) t, A.app p t 0 = 0 := fun A t => funext fun j => by simp [LoopMat.app]
    rw [key', a1]; simp [act, e0]
  have a3 : ∀ z : ℝ × ℝ, s < z.1 → z.1 < R - s → gluR β g R ϑ true z = 0 := fun z h h' => by
    rw [key ⟨by linarith, by linarith⟩]
    refine linAt_zero ?_
    filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds h), (continuous_fst.tendsto z).eventually (gt_mem_nhds h')] with w h1 h2
    rw [gluR, hz _ _ h1, hz _ _ (by simp only [Prod.fst_sub]; linarith)]; simp
  have a4 : ∀ z : ℝ × ℝ, s < z.1 → z.1 < R - s → g true z = 0 ∧ g false ((R, ϑ) - z) = 0 := fun z h h' => by
    have b1 := a2 z
    have b2 := a3 z h h'
    rw [antR] at b1
    rw [gluR, Bool.not_true] at b2
    set t := β (z.1 - R / 2)
    have hd : 0 < t ^ 2 + (1 - t) ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
    have c1 : (t ^ 2 + (1 - t) ^ 2) • g true z = 0 := by
      have : (t ^ 2 + (1 - t) ^ 2) • g true z = t • (t • g true z + (1 - t) • g false ((R, ϑ) - z)) - (1 - t) • ((t - 1) • g true z + t • g false ((R, ϑ) - z)) := by module
      rw [this, b1, b2]; simp
    have c2 : (t ^ 2 + (1 - t) ^ 2) • g false ((R, ϑ) - z) = 0 := by
      have : (t ^ 2 + (1 - t) ^ 2) • g false ((R, ϑ) - z) = (1 - t) • (t • g true z + (1 - t) • g false ((R, ϑ) - z)) + t • ((t - 1) • g true z + t • g false ((R, ϑ) - z)) := by module
      rw [this, b1, b2]; simp
    exact ⟨(smul_eq_zero.1 c1).resolve_left hd.ne', (smul_eq_zero.1 c2).resolve_left hd.ne'⟩
  rcases lt_or_ge y.1 (R - s) with h' | h'
  · cases b
    · have := (a4 ((R, ϑ) - y) (by simp only [Prod.fst_sub]; linarith) (by simp only [Prod.fst_sub]; linarith)).2
      rwa [sub_sub_cancel] at this
    · exact (a4 y hy h').1
  · cases b
    · have := a2 ((R, ϑ) - y)
      rw [antR, sub_sub_cancel, hβ.one_of_le _ (by simp only [Prod.fst_sub]; linarith)] at this
      simpa using this
    · have := a2 y
      rw [antR, hβ.zero_of_ge (by linarith)] at this
      simpa using this

variable {φ : Bool → ℝ × ℝ → ℝ} {s₁ : ℝ} (hφ : ∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0)

include hC hφ in
/-- `θ 𝓛'_v = θ D_v`. -/
theorem mulOp_linGlued (hv : p ∈ N.D ∩ N.C) (hs : N.a p ≠ 0 → s₁ ≤ glLength (N.a p) / 2 - 1)
    {θ : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    θ.comp (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m) = θ.comp (linPairAt Dx Dy hℓ δ h0 hmono p hh m) := by
  refine ContinuousLinearMap.ext fun k => ?_
  by_cases ha : N.a p = 0
  · exact congrArg θ (linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha m k)
  have hk0 : 2 ≤ ℓ + m := by omega
  obtain ⟨f, hf⟩ := exists_isRep_one (by omega : 2 ≤ ℓ + 1 + m) k
  obtain ⟨g, hg⟩ := exists_isRep_one hk0 (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m k)
  obtain ⟨g', hg'⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p hh m k)
  refine (hθ hk0 _ _ hg).unique (hθ hk0 _ _ hg') fun b y hy => ?_
  rcases lt_or_ge y.1 s₁ with h | h
  · rw [linGlued_eq_near hC hℓ δ h0 hmono hβ hh hv ha hf hg hg' b hy (h.trans_le (hs ha))]
  · rw [hφ b y h, zero_smul, zero_smul]

include hC hφ in
/-- `𝓛'_v θ = D_v θ`. -/
theorem linGlued_mulOp (hv : p ∈ N.D ∩ N.C) (hs0 : 0 ≤ s₁) (hs : N.a p ≠ 0 → s₁ < glLength (N.a p) / 2 - 1)
    {θ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m).comp θ = (linPairAt Dx Dy hℓ δ h0 hmono p hh m).comp θ := by
  refine ContinuousLinearMap.ext fun k => ?_
  by_cases ha : N.a p = 0
  · exact linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha m (θ k)
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  obtain ⟨f, hf⟩ := exists_isRep_one hk1 k
  obtain ⟨f₀, hf₀⟩ := exists_isRep_one hk1 (hh m).choose
  obtain ⟨g, hg⟩ := exists_isRep_one hk0 (linGlued N Dx Dy hℓ δ h0 hmono hβ hh p m (θ k))
  obtain ⟨g', hg'⟩ := exists_isRep_one hk0 (linPairAt Dx Dy hℓ δ h0 hmono p hh m (θ k))
  have hf1 := hθ hk1 _ _ hf
  have hz : ∀ b (y : ℝ × ℝ), s₁ < y.1 → φ b y • f b y = 0 := fun b y h => by rw [hφ b y h.le, zero_smul]
  refine hg.unique hg' fun b y hy => ?_
  rcases lt_or_ge y.1 (glLength (N.a p) / 2 - 1) with h | h
  · exact linGlued_eq_near hC hℓ δ h0 hmono hβ hh hv ha hf1 hg hg' b hy h
  · have h1 : s₁ < y.1 := (hs ha).trans_le h
    rw [linGlued_eq_zero_far hC hℓ δ h0 hmono hβ hh hv ha hf1 hg hs0 (hs ha).le hz b h1]
    have h2 := linPairAt_rep hℓ hh p hf₀ hf1 hg' hy
    cases b
    · rw [h2.2]
      refine (linAt_zero ?_).symm
      filter_upwards [(continuous_fst.neg.tendsto (-y)).eventually (lt_mem_nhds (show s₁ < -(-y).1 by simpa using h1))] with z hz'
      exact hz false _ hz'
    · rw [h2.1]
      refine (linAt_zero ?_).symm
      filter_upwards [(continuous_fst.tendsto y).eventually (lt_mem_nhds h1)] with z hz'
      exact hz true _ hz'

variable (Dx Dy) in
/-- The pair of operators at `h₀` depends continuously on the parameter, in the operator norm. -/
lemma tendsto_linPairAt (m : ℕ) : Tendsto (fun v : P => ‖linPairAt Dx Dy hℓ δ h0 hmono v hh m - linPairAt Dx Dy hℓ δ h0 hmono 0 hh m‖) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun v : P => fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (v, (hh m).choose) :=
    ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun v : P => linPairAt Dx Dy hℓ δ h0 hmono v hh m := h1.clm_comp continuous_const
  have h3 := (h2.sub (continuous_const (y := linPairAt Dx Dy hℓ δ h0 hmono 0 hh m))).norm.tendsto 0
  simpa using h3

variable (h1 : (0 : P) ∈ N.D ∩ N.C) (ha : N.a 0 = 0)

include hC h1 ha in
lemma linFill_zero_eq (m : ℕ) : linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m = linPairAt Dx Dy hℓ δ h0 hmono 0 hh m :=
  (linFill_eq_linGlued_zero hC h1 ha hℓ δ h0 hmono hβ hh m).trans (ContinuousLinearMap.ext fun k => linGlued_of_zero N Dx Dy hℓ δ h0 hmono hβ hh ha m k)

include h1 ha in
lemma eventually_length : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 ⟨0, h1⟩, N.a v ≠ 0 → s₁ < glLength (N.a v) / 2 - 1 := by
  obtain ⟨s, hs, g⟩ := exists_length_ge (N := N) h1 ha (2 * s₁ + 3)
  have hev : ∀ᶠ v : ↥(N.D ∩ N.C) in 𝓝 ⟨0, h1⟩, ‖v.1‖ < s := (continuous_subtype_val.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hs))
  filter_upwards [hev] with v hv hav
  have := g v.1 hv hav
  linarith

include hC ha hφ in
/-- **`‖θ (𝓛_v - 𝓛_0)‖ → 0`** for `v → 0`, if `φ = 0` for `s ≥ s₁`. -/
theorem tendsto_mulOp_linFill {θ : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    Tendsto (fun v : ↥(N.D ∩ N.C) => ‖θ.comp (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m)‖) (𝓝 ⟨0, h1⟩) (𝓝 0) := by
  have t1 := tendsto_linFill_sub hC h1 ha hℓ δ h0 hmono hβ hh m
  have t2 := (tendsto_linPairAt Dx Dy hℓ δ h0 hmono hh m).comp (continuous_subtype_val.tendsto (⟨0, h1⟩ : ↥(N.D ∩ N.C)))
  have t3 := (t1.add t2).const_mul ‖θ‖
  rw [add_zero, mul_zero] at t3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
  filter_upwards [eventually_length (s₁ := s₁) h1 ha] with v hv
  have e : θ.comp (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m) =
      θ.comp ((linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) + (linPairAt Dx Dy hℓ δ h0 hmono v hh m - linPairAt Dx Dy hℓ δ h0 hmono 0 hh m)) := by
    have := mulOp_linGlued hC hℓ δ h0 hmono hβ hh hφ v.2 (fun h => (hv h).le) hθ
    rw [linFill_zero_eq hC hℓ δ h0 hmono hβ hh h1 ha, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, this]
    abel
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))

include hC ha hφ in
/-- **`‖(𝓛_v - 𝓛_0) θ‖ → 0`** for `v → 0`, if `φ = 0` for `s ≥ s₁`. -/
theorem tendsto_linFill_mulOp (hs0 : 0 ≤ s₁) {θ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (hθ : IsMulOp φ θ) :
    Tendsto (fun v : ↥(N.D ∩ N.C) => ‖(linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m).comp θ‖) (𝓝 ⟨0, h1⟩) (𝓝 0) := by
  have t1 := tendsto_linFill_sub hC h1 ha hℓ δ h0 hmono hβ hh m
  have t2 := (tendsto_linPairAt Dx Dy hℓ δ h0 hmono hh m).comp (continuous_subtype_val.tendsto (⟨0, h1⟩ : ↥(N.D ∩ N.C)))
  have t3 := (t1.add t2).mul_const ‖θ‖
  rw [add_zero, zero_mul] at t3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t3
  filter_upwards [eventually_length (s₁ := s₁) h1 ha] with v hv
  have e : (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 m).comp θ =
      ((linFill N Dx Dy hℓ δ h0 hmono hβ hh v m - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m) + (linPairAt Dx Dy hℓ δ h0 hmono v hh m - linPairAt Dx Dy hℓ δ h0 hmono 0 hh m)).comp θ := by
    have := linGlued_mulOp hC hℓ δ h0 hmono hβ hh hφ v.2 hs0 hv hθ
    rw [linFill_zero_eq hC hℓ δ h0 hmono hβ hh h1 ha, ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp, this]
    abel
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))

end Neck

end SFT.Filler
