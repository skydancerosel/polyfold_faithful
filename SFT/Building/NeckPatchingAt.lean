import SFT.Building.NeckLinFill
import SFT.Filler.NeckLocalParAt
import SFT.Fredholm.GluedFamilyAt

/-!
# The patching on a surface near parameters with glued necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 (stated there without proof); Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, §4.4 and §4.5 (Propositions 4.23 and 4.25).

`NeckPatching` patches the parametrices near the parameter without gluing. Here `q` is any parameter; some or all of the necks may be glued at `q`. For each neck there are the operators `L_n(p)`, and an
operator `A_n`, which is given by `linAt` near the ends and has no gluing; near the ends, for `s ≤ σ + 5`, `L_n(p)` converges to `A_n` in the operator norm for `p → q`. One number `σ` serves for all
levels.

* `NeckOpFamilyAt`: these properties of a family of operators of a neck.
* **`NeckSystem.nonempty_patchAt`**: the data `Necks.PatchAt` on every level.
* **`NeckSystem.hasParametrices_at`**: the operators `D + ∑ η'_n (L_n(p) - A_n) ρ_n` have parametrices near `q` on every level, if `D` is sc-Fredholm.
* `isLocal_linPairAt_at`, **`neckFamilyAt_linGlued`**: the linearized operators at the glued maps, `linGlued`, have these properties at every parameter `q` near `0`, if the trivialization has the data of the
  neck at `q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Filler
open SFT.Fredholm
open SFT.Orbit (CRData)

noncomputable section

namespace SFT

/-- A family which tends to `0` for `p → q` vanishes for `p = q`, so it is a remainder. -/
theorem _root_.SFT.Fredholm.Nearly.of_small' {P : Type*} [TopologicalSpace P] {p₀ : P} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ScBanach} {m : ℕ} {A : P → V →L[ℝ] F m}
    (h : Tendsto (fun p => ‖A p‖) (𝓝 p₀) (𝓝 0)) : Nearly F m A p₀ :=
  Nearly.of_small h (norm_eq_zero.1 (tendsto_nhds_unique (tendsto_pure_nhds (fun p => ‖A p‖) p₀) (h.mono_left (pure_le_nhds p₀))))

/-! ## 1. Families of operators of a neck near a parameter -/

section Family

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι]

/-- **A family of operators of a neck near a parameter `q`**, with the properties which are used in the patching; `A₁` is the operator without gluing which belongs to `q`. -/
structure NeckOpFamilyAt (𝒯 : NeckTriv B A 𝓔 ι) {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {P : Type*} [TopologicalSpace P] (q : P)
    (L : P → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) (A₁ : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))) (σ : ℝ) :
    Prop where
  isLocal : 𝒯.IsLocal A₁
  par : ∀ m (c : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m)
    (c' : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' → Nonempty (LocalPar L q m (fun _ => c) fun _ => c')
  small_left : ∀ m (φ : Bool → ℝ × ℝ → ℝ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ σ + 5 → (∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0) →
    ∀ θ : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0 hmono (Option ι)) m, IsMulOp φ θ → Tendsto (fun p => ‖θ.comp (L p m - A₁ m)‖) (𝓝 q) (𝓝 0)
  small_right : ∀ m (φ : Bool → ℝ × ℝ → ℝ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ σ + 5 → (∀ b (y : ℝ × ℝ), s₁ ≤ y.1 → φ b y = 0) →
    ∀ θ : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m, IsMulOp φ θ → Tendsto (fun p => ‖(L p m - A₁ m).comp θ‖) (𝓝 q) (𝓝 0)
  strongly : ∀ m, StronglyContAt (fun p => L p m) q

/-- **A change of the parameter**, continuous at `q'`. -/
theorem NeckOpFamilyAt.comap {𝒯 : NeckTriv B A 𝓔 ι} {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {θ : P' → P} {q' : P'}
    {L : P → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} {A₁ : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} {σ : ℝ}
    (h : NeckOpFamilyAt 𝒯 (θ q') L A₁ σ) (hθ : ContinuousAt θ q') : NeckOpFamilyAt 𝒯 q' (fun p => L (θ p)) A₁ σ where
  isLocal := h.isLocal
  par m c c' hc hc' := ⟨(h.par m c c' hc hc').some.comap hθ rfl |>.some⟩
  small_left m φ s₁ a b hφ ϑ hϑ := (h.small_left m φ s₁ a b hφ ϑ hϑ).comp hθ
  small_right m φ s₁ a b hφ ϑ hϑ := (h.small_right m φ s₁ a b hφ ϑ hϑ).comp hθ
  strongly m := (h.strongly m).comap_at hθ (Eventually.of_forall fun _ => rfl)

/-- **A family which is equal near `q`.** -/
theorem NeckOpFamilyAt.congr {𝒯 : NeckTriv B A 𝓔 ι} {ℓ : ℕ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {P : Type*} [TopologicalSpace P] {q : P}
    {L L' : P → ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} {A₁ : ScOperator (pairSc (ℓ + 1) δ h0 hmono (Option ι)) (pairSc ℓ δ h0 hmono (Option ι))} {σ : ℝ}
    (h : NeckOpFamilyAt 𝒯 q L A₁ σ) (e : ∀ᶠ p in 𝓝 q, L' p = L p) : NeckOpFamilyAt 𝒯 q L' A₁ σ where
  isLocal := h.isLocal
  par m c c' hc hc' := ⟨(h.par m c c' hc hc').some.perturb (congrArg (fun A => ScOperator.lvl A m) e.self_of_nhds) (tendsto_const_nhds.congr' (e.mono fun p hp => by beta_reduce; rw [hp, sub_self, norm_zero]))⟩
  small_left m φ s₁ a b hφ ϑ hϑ := (h.small_left m φ s₁ a b hφ ϑ hϑ).congr' (e.mono fun p hp => by beta_reduce; rw [hp])
  small_right m φ s₁ a b hφ ϑ hϑ := (h.small_right m φ s₁ a b hφ ϑ hϑ).congr' (e.mono fun p hp => by beta_reduce; rw [hp])
  strongly m := (h.strongly m).comap_at (θ := id) continuousAt_id (e.mono fun p hp => congrArg (fun A => ScOperator.lvl A m) hp)

end Family

/-! ## 2. The surface with its necks -/

section System

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] (𝒮 : NeckSystem B A 𝒩 ι)

namespace NeckSystem

variable {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {P : 𝒩 → Type} [∀ n, TopologicalSpace (P n)] (q : ∀ n, P n)
  (L : ∀ n, P n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))
  {A₁ : ∀ n, ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι))}
  {D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => EndSystem.EndBundle.sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)

include hD in
/-- **The data for the patching near `q` exist on every level**, with one `σ`. -/
theorem nonempty_patchAt (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) {σ : ℝ} (s0 : 0 ≤ σ) (s2 : ∀ n, (𝒮.𝒯 n).s₀ ≤ σ) (hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (q n) (L n) (A₁ n) σ) (m : ℕ) :
    Nonempty ((𝒮.necks M L).PatchAt D A₁ q m) := by
  classical
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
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
  have hpr : ∀ n, Tendsto (fun p : ∀ n, P n => p n) (𝓝 q) (𝓝 (q n)) := fun n => (continuous_apply n).tendsto q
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
    par := fun n => (((hL n).par m (c n) (c' n) (fun _ => hc n) fun _ => hc' n).some.comap (hpr n) rfl).some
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
    small_left := fun n => (Nearly.of_small' ((hL n).small_left m _ ((𝒮.𝒯 n).s₀ + 2) (by linarith [(𝒮.𝒯 n).one_le]) (by linarith [s2 n]) (fun b y hy => by
        rw [(𝒮.𝒯 n).κ_one hy, one_mul, sub_self]) _ (isMulOp_sub_id (isMulOp_ρη' (M n) m)))).comap (hpr n) rfl
    small_right := fun n => (Nearly.of_small' ((hL n).small_right m _ ((𝒮.𝒯 n).s₀ + 2) (by linarith [(𝒮.𝒯 n).one_le]) (by linarith [s2 n]) (fun b y hy => by
        rw [(𝒮.𝒯 n).κ_one hy, one_mul, sub_self]) _ (isMulOp_sub_id (isMulOp_ρη (M n) m)))).comap (hpr n) rfl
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
      have h1 := (Nearly.of_small' ((hL n).small_left m _ (σ + 4) s4 (by linarith) (fun b y hy => by rw [cutAt_one (by linarith), sub_self]) θ hθ)).comap (hpr n) rfl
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
      have h1 := (Nearly.of_small' ((hL n).small_right m _ (σ + 5) (by linarith) le_rfl (fun b y hy => by rw [cutAt_one (by linarith), sub_self]) θ hθ)).comap (hpr n) rfl
      refine (h1.comp_right (BddNear.const ((M n).ρ m))).congr (Eventually.of_forall fun p x => ?_)
      change _ = ((𝒮.necks M L).difAt A₁ n m p) ((θ.comp ((M n).ρ m)) x)
      rw [← e]; rfl
    sum_E := Eventually.of_forall fun _ => sumE
    sum_F := Eventually.of_forall fun _ => sumF }⟩

include hD in
/-- **The operators on the surface have parametrices near `q`** on every level, whether the necks are glued at `q` or not. -/
theorem hasParametrices_at (hF : IsScFredholm D) (hΓ : ∀ x ∈ W.pts, x ∈ W.Γ) {σ : ℝ} (s0 : 0 ≤ σ) (s2 : ∀ n, (𝒮.𝒯 n).s₀ ≤ σ) (hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (q n) (L n) (A₁ n) σ) :
    HasParametrices ((𝒮.necks M L).opAt D A₁) {q} :=
  Necks.hasParametrices hF (fun m => 𝒮.nonempty_patchAt M q L hD hΓ s0 s2 hL m) fun n m => StronglyContAt.comap_eval q n ((hL n).strongly m)

end NeckSystem

end System

/-! ## 3. The operators `linGlued` -/

section Glued

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The map without gluing which belongs to the parameter `q`**, in the coordinates of the two ends. For `q = 0` it is `neckEndVal`. -/
def neckEndValAt (Dx Dy : CRData P ι) (q : P) (f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι) (b : Bool) (y : ℝ × ℝ) : Orbit.Tgt ι :=
  if b then Dx.cylMap 0 0 q y + f₀ true y else Dy.cylMap 0 0 q (-y) + f₀ false y

lemma neckEndValAt_zero (Dx Dy : CRData P ι) : neckEndValAt Dx Dy 0 = neckEndVal Dx Dy := rfl

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} (𝒯 : NeckTriv B A 𝓔 ι)
  {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {T : ℝ} (hC : IsCRNeck N Dx Dy T) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))
  {f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι} {hk0 : 2 ≤ ℓ + 1 + 0} (hf₀ : IsRep hk0 h₀ f₀) (q : P)
  (hJt : 𝒯.J₀ true = fun z => Dx.J (q, z)) (hJf : 𝒯.J₀ false = fun z => Dy.J (q, z)) (hV : ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 → 𝒯.V b y = neckEndValAt Dx Dy q f₀ b y)

include hf₀ hJt hJf hV in
/-- **The operator without gluing which belongs to `q` is given by `linAt`.** -/
theorem isLocal_linPairAt_at : 𝒯.IsLocal (linPairAt Dx Dy hℓ δ h0 hmono q hh) := fun m hk hk' k f g hf hg b y hy => by
  obtain ⟨w, hw⟩ := exists_isRep_one hk (hh m).choose
  have hw0 : ∀ b (q : ℝ × ℝ), 0 < q.1 → w b q = f₀ b q := fun b q hq => by
    have h2 := isRep_toBase (by omega) hw (hk0 := hk0)
    have h3 : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (hh m).choose = h₀ := (hh m).choose_spec
    rw [h3] at h2
    exact h2.eq_on hf₀ b hq
  obtain ⟨g1, g2⟩ := linPairAt_rep (Dx := Dx) (Dy := Dy) hℓ hh q hw hf hg hy
  cases b
  · have e : g false y = -SFT.Orbit.linAt (fun z => Dy.J (q, z)) (fun z => Dy.cylMap 0 0 q (-z) + w false z) (f false) y := by
      rw [g2, ← linAt_neg]
      congr 1
      funext z; simp only [Pi.add_apply, neg_neg]
    refine ⟨fun h => ?_, fun hs => ?_⟩
    · rw [e, linAt_zero h, neg_zero]
    · rw [e, hJf, show sgn false = -1 by simp [sgn], neg_one_smul]
      congr 1
      refine linAt_congr ?_ EventuallyEq.rfl
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs), continuous_fst.continuousAt.eventually (lt_mem_nhds hy)] with q hq hq'
      rw [hV false q hq, hw0 false q hq']; rfl
  · refine ⟨fun h => ?_, fun hs => ?_⟩
    · rw [g1, linAt_zero h]
    · rw [g1, hJt, show sgn true = 1 by simp [sgn], one_smul]
      refine linAt_congr ?_ EventuallyEq.rfl
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs), continuous_fst.continuousAt.eventually (lt_mem_nhds hy)] with q hq hq'
      rw [hV true q hq, Pi.add_apply, hw0 true q hq']; rfl

include hC in
/-- **The operators `𝓛'_v` have the properties `NeckOpFamilyAt` near the parameter `q`**, for a trivialization with the data which belong to `q`. The assumptions `hlen` and `hpar` are the conclusions of
`exists_localPar_linGlued_at`: they hold for all `q` near `0`, with one `σ` for all levels. -/
theorem neckFamilyAt_linGlued {q : ↥(N.D ∩ N.C)} (hloc : 𝒯.IsLocal (linPairAt Dx Dy hℓ δ h0 hmono q hh)) {σ : ℝ} (hlen : ∀ᶠ v in 𝓝 q.1, N.a v ≠ 0 → 14 + 2 * σ ≤ glLength (N.a v))
    (hpar : ∀ m (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
      Nonempty (LocalPar (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) q m (fun _ => c) fun _ => c')) :
    NeckOpFamilyAt 𝒯 q (fun v : ↥(N.D ∩ N.C) => linGlued N Dx Dy hℓ δ h0 hmono hβ hh v) (linPairAt Dx Dy hℓ δ h0 hmono q hh) σ where
  isLocal := hloc
  par := hpar
  small_left m φ s₁ _ hs hφ θ hθ := tendsto_mulOp_linGlued hℓ δ h0 hmono hβ hh hC hφ q (hlen.mono fun v hv hav => by linarith [hv hav]) hθ
  small_right m φ s₁ hs0 hs hφ θ hθ := tendsto_linGlued_mulOp hℓ δ h0 hmono hβ hh hC hφ q (hlen.mono fun v hv hav => by linarith [hv hav]) hs0 hθ
  strongly m := strongly_linGlued N Dx Dy hℓ δ h0 hmono hβ hh q m

end Glued

end SFT
