import SFT.Building.BuildingOneNeighbourhood
import SFT.Fredholm.ContractionPatching

/-!
# The estimate for the filled section on a building, from the core and the necks

Preparation for the filled section near a building (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.11 and
Theorem 3.7.1).  `𝒮` is a surface with necks, `L_n(b_n)` the families of operators of the necks over the gluing parameters, `T_b = D + ∑_n η'_n (L_n(b_n) - L_n(0)) ρ_n`.

* `NeckSystem.exists_cuts`: the cut-off operators `Necks.Cuts`: `χ` is the multiplication with the function `coreFn (σ + 3)`, which is `1` off the discs of the necks, and `c'_n` cuts off for `s ≤ σ + 3`.
* `NeckSystem.CoreEstimate`: the estimate on the core, which contains the ends that are not glued; `coreEstimate_of_strict`: it holds if the map does not depend on `b` there and is strictly differentiable at `0`.
* `NeckSystem.NeckEstimate`: the form of the map on a neck; `neckEstimate_of_neck`: it follows from an estimate for a family over the parameters of this neck alone.
* **`NeckSystem.exists_constFamily`**: from these hypotheses on every level, `f` has on every level the estimate `Contracts` with one family `S_b(c, x) = T_b x + Z x + k c`, and `S` is a family as in `IsConstFamily`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler

noncomputable section

namespace SFT

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝒩 : Type} [Fintype 𝒩] {ι : Type} [Fintype ι] {ℓ : ℕ}

namespace NeckSystem

variable (𝒮 : NeckSystem B A 𝒩 ι) {hℓ : 2 ≤ ℓ} {hB : B.IsMatched} (M : ∀ n, NeckMaps hB (𝒮.𝒯 n) hℓ (𝒮.h0 n) (𝒮.hmono n)) {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)]
  [∀ n, NormedSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)] (Ct : ∀ n, Set (V n))
  (L : ∀ n, V n → ScOperator (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)))

/-- The necks of the surface, over the gluing parameters `b ∈ ∏ C̃_n`. -/
def necksOn : Necks ↥(univ.pi Ct) (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ) 𝒩 := (𝒮.necks M L).comap Subtype.val

/-- **The cut-off operators of the surface**: `χ` is the multiplication with `coreFn (σ + 3)`, and `c'_n` is the cut-off operator of the neck. -/
theorem exists_cuts {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : ∀ n, (𝒮.𝒯 n).s₀ ≤ σ) (h0 : ∀ n, (0 : V n) ∈ Ct n) (hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (⟨0, h0 n⟩ : ↥(Ct n)) (fun b : ↥(Ct n) => L n b) (L n 0) σ) (m : ℕ) :
    ∃ Q : (𝒮.necksOn M Ct L).Cuts ⟨0, fun n _ => h0 n⟩ m, (∀ w y, B.ev hℓ m y (Q.χ w) = 𝒮.coreFn (σ + 3) y • B.ev hℓ m y w) ∧ ∀ n, IsCutOp σ (Q.c' n) := by
  classical
  have hk : 2 ≤ ℓ + m := by omega
  have s3 : 0 ≤ σ + 3 := by linarith
  have hcut : ∀ s : ℝ, cutAt 3 (s - σ) = cutAt (σ + 3) s := fun s => by simp only [cutAt]; congr 1; ring
  choose c' hc' using fun n => SFT.Filler.exists_cutOp (h0 := 𝒮.h0 n) (hmono := 𝒮.hmono n) (ι := ι) ℓ hk σ
  obtain ⟨χ', hχ'⟩ := exists_fnForm (B := B) (𝒮.contMDiff_coreFn s3) hℓ
  have hκc : ∀ n (s : ℝ), (𝒮.𝒯 n).κ s * (𝒮.𝒯 n).κ s * cutAt (σ + 3) s = cutAt (σ + 3) s := fun n s => by
    rcases le_total s (σ + 3) with h | h
    · rw [cutAt_zero h, mul_zero]
    · rw [(𝒮.𝒯 n).κ_one (by linarith [hσ' n]), one_mul, one_mul]
  have hκs : ∀ n (s : ℝ), s ≤ (𝒮.𝒯 n).s₀ → cutAt (σ + 3) s = 0 := fun n s h => cutAt_zero (by linarith [hσ' n])
  have sumF : ∀ x, χ' m x + ∑ n, (M n).η' m (c' n ((M n).ρ' m x)) = x := fun x => EndSystem.EndBundle.ev_inj (B := B) fun y => by
    choose f hf1 hf2 using fun n => (M n).ρ'_spec m hk x
    have hη := fun n => (M n).η'_spec m hk _ _ (hc' n _ _ (hf1 n))
    by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    by_cases hO : ∀ n, (𝒮.𝓔 n).Off y
    · rw [map_add, map_sum, hχ', 𝒮.coreFn_off s3 hy hO, one_smul, Finset.sum_eq_zero fun n _ => (hη n).2 y hy (hO n), add_zero]
    · push Not at hO
      obtain ⟨n, hn⟩ := hO
      obtain ⟨b, p, hp, rfl⟩ := ((𝒮.𝓔 n).cases_pt y).resolve_left hn
      refine 𝒮.form_eq_at n b hp ?_
      rw [map_add, map_sum, hχ', Finset.sum_eq_single n (fun k _ hkn => (hη k).2 _ hy (𝒮.off_polar hkn.symm b hp.le)) fun h => absurd (Finset.mem_univ _) h, 𝒮.coreFn_polar s3 n b hp,
        _root_.add_apply, _root_.smul_apply]
      rw [(hη n).1 b p hp, hf2 n b p hp, hcut, map_smul, map_smul, smul_smul, smul_smul]
      rcases le_or_gt p.1 (𝒮.𝒯 n).s₀ with h | h
      · rw [hκs n _ h]; simp
      · rw [((𝒮.𝒯 n).T b).L'_L p (((𝒮.𝒯 n).le_s₀ b).trans_lt h), (B.ev_mem_forms x).1.proj hy, show sgn b * (𝒮.𝒯 n).κ p.1 * cutAt (σ + 3) p.1 * (sgn b * (𝒮.𝒯 n).κ p.1) = (sgn b * sgn b) * ((𝒮.𝒯 n).κ p.1 * (𝒮.𝒯 n).κ p.1 * cutAt (σ + 3) p.1) by ring,
          sgn_mul_sgn, hκc, one_mul, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨⟨χ' m, c', sumF, fun n y => ?_, fun n => ?_⟩, hχ' m, fun n _ => hc' n⟩
  · obtain ⟨f, hf⟩ := exists_isRep_one hk y
    refine (hc' n _ _ (isMulOp_ρη' (M n) m hk y f hf)).unique (hc' n _ _ hf) fun b z _ => ?_
    beta_reduce
    rw [hcut, smul_smul, mul_comm (cutAt (σ + 3) z.1), hκc]
  · obtain ⟨θ, hθ⟩ := exists_mulPair (ι := ι) hk (𝒮.h0 n) (𝒮.hmono n) (g := fun s => 1 - cutAt (σ + 3) s) (contDiff_const.sub (contDiff_cutAt (σ + 3))) (a₁ := σ + 3) (a₂ := σ + 4) (c₁ := 1) (c₂ := 0)
      (fun s hs => by rw [cutAt_zero hs, sub_zero]) fun s hs => by rw [cutAt_one (by linarith), sub_self]
    have e : (χ' m).comp ((M n).η' m) = ((M n).η' m).comp θ := by
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨f, hf⟩ := exists_isRep_one hk x
      obtain ⟨a1, a2⟩ := (M n).η'_spec m hk x f hf
      obtain ⟨b1, b2⟩ := (M n).η'_spec m hk _ _ (hθ hk x f hf)
      refine 𝒮.form_ext n (fun b p hp => ?_) fun y hy hO => ?_
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ', b1 b p hp, _root_.smul_apply, a1 b p hp, 𝒮.coreFn_polar s3 n b hp, map_smul, smul_comm]
      · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ', b2 y hy hO, a2 y hy hO, smul_zero]
    have h1 := (hL n).small_left m _ (σ + 4) (by linarith) (by linarith) (fun b y hy => by rw [cutAt_one (by linarith), sub_self]) θ hθ
    have h2 : Tendsto (fun b : ↥(univ.pi Ct) => (⟨b.1 n, b.2 n (mem_univ n)⟩ : ↥(Ct n))) (𝓝 ⟨0, fun n _ => h0 n⟩) (𝓝 ⟨0, h0 n⟩) :=
      (((continuous_apply n).comp continuous_subtype_val).subtype_mk _).tendsto _
    have h3 : Tendsto (fun b : ↥(univ.pi Ct) => ‖(M n).η' m‖ * ‖θ.comp (L n (b.1 n) m - L n 0 m)‖) (𝓝 ⟨0, fun n _ => h0 n⟩) (𝓝 0) := by simpa using (h1.comp h2).const_mul ‖(M n).η' m‖
    refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) h3
    change ‖((χ' m).comp ((M n).η' m)).comp (L n (b.1 n) m - L n 0 m)‖ ≤ _
    rw [e]
    exact ContinuousLinearMap.opNorm_comp_le _ (θ.comp (L n (b.1 n) m - L n 0 m))

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **The estimate on the core**, on the level `m`: for the multiplication `χ` with `coreFn (σ + 3)`, the maps `χ f_b(c, x)` have the estimate with a family `(c, x) ↦ K_b c + A₀ x`, `K` strongly continuous. The ends which are not glued
belong to the core. -/
def CoreEstimate (hB : B.IsMatched) {G : Type*} [TopologicalSpace G] (b₀ : G) (σ : ℝ) (m : ℕ) (f : G → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) : Prop :=
  ∀ χ : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m, (∀ w y, B.ev hℓ m y (χ w) = 𝒮.coreFn (σ + 3) y • B.ev hℓ m y w) →
    ∃ (K₀ : G → C →L[ℝ] (B.sp ℓ hℓ) m) (A₀ : (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m), StrongAt K₀ b₀ ∧ Contracts (fun b x => χ (f b x)) (fun b => (K₀ b).coprod A₀) b₀

/-- **A map which does not depend on `b` on the core**, and which is strictly differentiable at `0`: `f_b = f₀` at the points with `coreFn (σ + 3) ≠ 0`, near `(0, 0)`. -/
theorem coreEstimate_of_strict {G : Type*} [TopologicalSpace G] {b₀ : G} {σ : ℝ} {m : ℕ} {f : G → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m}
    {f₀ : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {T : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m}
    (hf₀ : HasStrictFDerivAt f₀ T 0) (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ y, 𝒮.coreFn (σ + 3) y ≠ 0 → B.ev hℓ m y (f b x) = B.ev hℓ m y (f₀ x)) :
    𝒮.CoreEstimate hB b₀ σ m f := fun χ hχ => by
  refine ⟨fun _ => χ.comp (T.comp (ContinuousLinearMap.inl ℝ C _)), χ.comp (T.comp (ContinuousLinearMap.inr ℝ C _)), StrongAt.const _, ?_⟩
  have h1 : Contracts (fun _ : G => fun x => χ (f₀ x)) (fun _ => χ.comp T) b₀ := contracts_const_iff.2 (χ.hasStrictFDerivAt.comp 0 hf₀)
  have e1 : (χ.comp (T.comp (ContinuousLinearMap.inl ℝ C _))).coprod (χ.comp (T.comp (ContinuousLinearMap.inr ℝ C _))) = χ.comp T := ContinuousLinearMap.ext fun x => by
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  beta_reduce
  rw [e1]
  obtain ⟨ε, hε, h2⟩ := e
  refine h1.congr_near ⟨ε, hε, h2.mono fun b hb x hx => EndSystem.EndBundle.ev_inj (B := B) fun y => ?_⟩
  rw [hχ, hχ]
  by_cases h : 𝒮.coreFn (σ + 3) y = 0
  · rw [h, zero_smul, zero_smul]
  · rw [hb x hx y h]

/-- **The form of the map on the neck `n`**, on the level `m`: `NeckForm` for the cut-off operators `c'`, which are `0` for `s ≤ σ + 3`. -/
def NeckEstimate (b₀ : ↥(univ.pi Ct)) (σ : ℝ) (m : ℕ) (n : 𝒩) (f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m) : Prop :=
  ∀ c' : (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m →L[ℝ] (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m, IsCutOp σ c' →
    ∃ (C' : Type) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C'), Nonempty (NeckForm (𝒮.necksOn M Ct L) b₀ m n c' f C')

/-- **The form on a neck from a family over the parameters of this neck**: `g_b(c', x')`, `b ∈ C̃_n`, has the estimate with the family `(K_b, L_n(b) + Z')`, and for `s ≥ σ + 3` the map `f` is read as `g_{b_n}(r c + (0, ρ_n x))`. For a pair at
a periodic orbit `C'` contains the phase and the angle, for a nodal pair the value at the node. -/
theorem neckEstimate_of_neck {b₀ : ↥(univ.pi Ct)} {σ : ℝ} {m : ℕ} {n : 𝒩} {f : ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m} {C' : Type} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    {g : ↥(Ct n) → C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m → (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} {K : ↥(Ct n) → C' →L[ℝ] (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m}
    {Z' : (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m →L[ℝ] (pairSc ℓ (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m} (r : C →L[ℝ] C' × (pairSc (ℓ + 1) (𝒮.δ n) (𝒮.h0 n) (𝒮.hmono n) (Option ι)) m)
    (hg : Contracts g (fun b => (K b).coprod (L n b m + Z')) ⟨b₀.1 n, b₀.2 n (mem_univ n)⟩) (hK : StrongAt K ⟨b₀.1 n, b₀.2 n (mem_univ n)⟩) (hL : StrongAt (fun b : ↥(Ct n) => L n b m) ⟨b₀.1 n, b₀.2 n (mem_univ n)⟩)
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m, ‖x‖ < ε → ∀ (hk : 2 ≤ ℓ + m) u v, IsRep hk ((M n).ρ' m (f b x)) u →
      IsRep hk (g ⟨b.1 n, b.2 n (mem_univ n)⟩ (r x.1 + (0, (M n).ρ m x.2))) v → ∀ s (y : ℝ × ℝ), σ + 3 ≤ y.1 → u s y = v s y) :
    𝒮.NeckEstimate M Ct L b₀ σ m n f := fun c' hc' => by
  have hk : 2 ≤ ℓ + m := by omega
  have hθ : ContinuousAt (fun b : ↥(univ.pi Ct) => (⟨b.1 n, b.2 n (mem_univ n)⟩ : ↥(Ct n))) b₀ := (((continuous_apply n).comp continuous_subtype_val).subtype_mk _).continuousAt
  refine ⟨C', inferInstance, inferInstance, ⟨⟨fun b => g ⟨b.1 n, b.2 n (mem_univ n)⟩, fun b => K ⟨b.1 n, b.2 n (mem_univ n)⟩, Z', r, ?_, hg.comap hθ, hK.comap hθ rfl, hL.comap hθ rfl⟩⟩⟩
  obtain ⟨ε, hε, h⟩ := e
  refine ⟨ε, hε, h.mono fun b hb x hx => ?_⟩
  obtain ⟨u, hu⟩ := exists_isRep_one hk ((M n).ρ' m (f b x))
  obtain ⟨v, hv⟩ := exists_isRep_one hk (g ⟨b.1 n, b.2 n (mem_univ n)⟩ (r x.1 + (0, (M n).ρ m x.2)))
  refine (hc' hk _ _ hu).unique (hc' hk _ _ hv) fun s y _ => ?_
  rcases le_or_gt (σ + 3) y.1 with h1 | h1
  · rw [hb x hx hk u v hu hv s y h1]
  · rw [cutAt_zero (by linarith), zero_smul, zero_smul]

variable [FiniteDimensional ℝ C] {Ct L}

/-- **The estimate for the whole surface, on every level.**  Let `f^m_b(c, x)`, `b ∈ ∏ C̃_n`, `c` in a space `C` of finite dimension, be maps on the levels which fit together, such that on every level `D + Z` is the derivative of
`x ↦ f_0(0, x)` at `0`, the estimate holds on the core, and on every neck `f` has the form `NeckEstimate`.  Then there is one sc-operator `k` on `C`, such that `f` has on every level the estimate `Contracts` with the family
`S_b(c, x) = T_b x + Z x + k c`, `T_b = (𝒮.necks M L).op D 0 b`; and `S` is a family as in `IsConstFamily`.  The cut-off parameter `σ` is the same for all levels, and may be taken as large as one likes. -/
theorem exists_constFamily (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) (D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ))
    (Z : ScPlus (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)) (b₀ : ↥(univ.pi Ct)) (hb₀ : b₀.1 = 0) :
    ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ f : ∀ m, ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m,
      (∀ m, ∃ ε > 0, ∀ c : C, ‖c‖ < ε → (B.sp ℓ hℓ).incl m (f (m + 1) b₀ (c, 0)) = f m b₀ (c, 0)) → (∀ m, HasFDerivAt (fun x => f m b₀ (0, x)) (D m + Z.toScOperator m) 0) →
      (∀ m, 𝒮.CoreEstimate hB b₀ σ m (f m)) → (∀ m n, 𝒮.NeckEstimate M Ct L b₀ σ m n (f m)) →
      ∃ k : ScOperator (ScBanach.const C) (B.sp ℓ hℓ), IsConstFamily (univ.pi Ct) ((𝒮.necks M L).op D 0) (fun b => constZ ((𝒮.necks M L).op D 0 b) Z k) ∧
        ∀ m, Contracts (f m) (fun b => constZ ((𝒮.necks M L).op D 0 b.1) Z k m) b₀ := by
  obtain ⟨b₀, hb⟩ := b₀
  obtain rfl : b₀ = 0 := hb₀
  choose σ₁ hσ₁ using fun n => (hG n).family
  obtain ⟨σ₂, hσ₂⟩ := Finite.exists_le σ₁
  obtain ⟨σ₃, hσ₃⟩ := Finite.exists_le fun n => (𝒮.𝒯 n).s₀
  refine ⟨max 0 (max σ₂ σ₃), fun σ hσ f hcomp hD hcore hneck => ?_⟩
  have hσ0 : 0 ≤ σ := (le_max_left _ _).trans hσ
  have hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (⟨0, (hG n).zero_mem⟩ : ↥(Ct n)) (fun b : ↥(Ct n) => L n b) (L n 0) σ := fun n => by
    obtain ⟨O, -, h1, h2⟩ := hσ₁ n σ ((hσ₂ n).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hσ)))
    exact h2 _ h1
  have h1 : ∀ m, ∃ K : ↥(univ.pi Ct) → C →L[ℝ] (B.sp ℓ hℓ) m, StrongAt K ⟨0, hb⟩ ∧ Contracts (f m) (fun b => (K b).coprod ((𝒮.necks M L).op D 0 b.1 m + Z.toScOperator m)) ⟨0, hb⟩ := fun m => by
    obtain ⟨Q, q1, q2⟩ := 𝒮.exists_cuts M Ct L hσ0 (fun n => (hσ₃ n).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hσ))) (fun n => (hG n).zero_mem) hL m
    obtain ⟨K₀, A₀, a1, a2⟩ := hcore m Q.χ q1
    choose C' i1 i2 N using fun n => hneck m n (Q.c' n) (q2 n)
    exact Necks.contracts (D := D) Q (hD m) a1 a2 fun n => (N n).some
  obtain ⟨k, hk⟩ := exists_constants hcomp h1
  choose O hO hO0 hs using fun n => (hG n).smooth
  refine ⟨k, isConstFamily_constZ (isPartialQuadrant_pi fun n => (hG n).quadrant) (isOpen_set_pi finite_univ fun n _ => hO n) (fun n _ => hO0 n) (Necks.isScSmooth_op (𝒮.necks M L) D (fun _ _ => rfl) hO hs) Z k, fun m => ?_⟩
  simp only [constZ_eq]
  exact hk m

/-- **Example**: the maps `f_b(c, x) = k c + ∑_n η'_n L_n(b_n) ρ_n x`, with `D = ∑_n η'_n L_n(0) ρ_n` and `Z = 0`, satisfy all hypotheses of `exists_constFamily` for all large `σ`. -/
theorem exists_constFamily_example (hG : ∀ n, GluingFamily (𝒮.𝒯 n) (Ct n) (L n)) (k : ScOperator (ScBanach.const C) (B.sp ℓ hℓ)) (b₀ : ↥(univ.pi Ct)) (hb₀ : b₀.1 = 0) :
    ∃ (σ₀ : ℝ) (D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)), ∀ σ, σ₀ ≤ σ →
      ∃ f : ∀ m, ↥(univ.pi Ct) → C × (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m → (B.sp ℓ hℓ) m, (∀ m b x, f m b x = k m x.1 + ∑ n, (M n).η' m (L n (b.1 n) m ((M n).ρ m x.2))) ∧
      (∀ m, ∃ ε > 0, ∀ c : C, ‖c‖ < ε → (B.sp ℓ hℓ).incl m (f (m + 1) b₀ (c, 0)) = f m b₀ (c, 0)) ∧ (∀ m, HasFDerivAt (fun x => f m b₀ (0, x)) (D m + (0 : _ →L[ℝ] _)) 0) ∧
      (∀ m, 𝒮.CoreEstimate hB b₀ σ m (f m)) ∧ ∀ m n, 𝒮.NeckEstimate M Ct L b₀ σ m n (f m) := by
  obtain ⟨b₀, hb⟩ := b₀
  obtain rfl : b₀ = 0 := hb₀
  choose σ₁ hσ₁ using fun n => (hG n).family
  obtain ⟨σ₂, hσ₂⟩ := Finite.exists_le σ₁
  obtain ⟨σ₃, hσ₃⟩ := Finite.exists_le fun n => (𝒮.𝒯 n).s₀
  let D : ScOperator (EndSystem.EndBundle.sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ) :=
    ⟨fun m => ∑ n, ((M n).η' m).comp ((L n 0 m).comp ((M n).ρ m)), fun m x => by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [((M n).η').incl_comm, (L n 0).incl_comm, ((M n).ρ).incl_comm]⟩
  refine ⟨max 0 (max σ₂ σ₃), D, fun σ hσ => ?_⟩
  have hσ0 : 0 ≤ σ := (le_max_left _ _).trans hσ
  have hL : ∀ n, NeckOpFamilyAt (𝒮.𝒯 n) (⟨0, (hG n).zero_mem⟩ : ↥(Ct n)) (fun b : ↥(Ct n) => L n b) (L n 0) σ := fun n => by
    obtain ⟨O, -, h1, h2⟩ := hσ₁ n σ ((hσ₂ n).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hσ)))
    exact h2 _ h1
  choose Q q1 q2 using fun m => 𝒮.exists_cuts M Ct L hσ0 (fun n => (hσ₃ n).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hσ))) (fun n => (hG n).zero_mem) hL m
  have hs : ∀ m n, StrongAt (fun b : ↥(univ.pi Ct) => L n (b.1 n) m) ⟨0, hb⟩ := fun m n =>
    StrongAt.comap (g := fun b : ↥(univ.pi Ct) => (⟨b.1 n, b.2 n (mem_univ n)⟩ : ↥(Ct n))) (T := fun b : ↥(Ct n) => L n b m) (p₀ := ⟨0, (hG n).zero_mem⟩) (fun z => (hL n).strongly m z)
      (((continuous_apply n).comp continuous_subtype_val).subtype_mk _).continuousAt rfl
  choose f h1 h2 h3 h4 using fun m => Necks.contracts_example (Q m) (hs m) (k m)
  refine ⟨f, h1, fun m => ⟨1, one_pos, fun c _ => ?_⟩, fun m => ?_, fun m χ hχ => ?_, fun m n c' hc' => ?_⟩
  · rw [h1, h1]
    simp only [map_zero, Finset.sum_const_zero, add_zero]
    exact k.incl_comm m c
  · rw [add_zero]; exact h2 m
  · obtain rfl : χ = (Q m).χ := ContinuousLinearMap.ext fun w => EndSystem.EndBundle.ev_inj (B := B) fun y => by rw [hχ, q1]
    exact ⟨_, _, StrongAt.const _, h3 m⟩
  · have hk : 2 ≤ ℓ + m := by omega
    obtain rfl : c' = (Q m).c' n := ContinuousLinearMap.ext fun w => by
      obtain ⟨u, hu⟩ := exists_isRep_one hk w
      exact (hc' hk _ _ hu).unique (q2 m n hk _ _ hu) fun _ _ _ => rfl
    exact ⟨C, inferInstance, inferInstance, h4 m n⟩

end NeckSystem

end SFT
