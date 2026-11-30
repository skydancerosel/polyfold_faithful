import GWMemoir.NodeBelJDeriv

/-!
# Joint C^k of (t, z) ↦ ψ_{μ_t}(z)

For s > 2, m > s + 2 and a smooth family μ_t supported in a closed disc and small in C^m,
t ↦ h_{μ_t} is C^∞ into H^s (`nodeBelQ_hsol_smooth`) and the z-derivatives of ψ_{μ_t} are
`nodeBelJ_lam` applied to it (`GWMemoir.NodeBelJDeriv`).

* **`nodeBelJC_contDiffOn`** (item 1): on an open U ⊆ ℝ × ℂ, classes Q_k of functions, each
  continuous on U, whose members in Q_{k+1} have partial derivatives ∂_t and ∂_z on U with ∂_t,
  ∂_z(1), ∂_z(i) in Q_k, consist of C^k functions on U (induction on k from
  `hasStrictFDerivAt_uncurry_coprod`; `nodeBelJC_A_eq`: a real-linear map on ℂ is determined by
  its values at 1 and i).
* `nodeBelJC_Q`: (t, z) ↦ C(cut · D^n x̃_t(v))(z) for a C^∞ curve x_t in H^s with each x̃_t
  supported in the disc, and n + k + 1 < s. `nodeBelJC_deriv_supp`: ẋ_t is again supported in
  the disc. `nodeBelJC_Q_step`: ∂_t replaces x_t by ẋ_t, and ∂_z in the direction w replaces
  (n, v) by (n + 1, (w, v)). `nodeBelJC_Q_contDiffOn`: the members of Q_k are C^k.
* **`nodeBelJC_psi_joint_partial`** (item 2): (t, z) ↦ ψ_{μ_t}(z) is C^k on (-1, 1) × ℂ for
  k + 1 < s.
* **`nodeBelJC_step7_joint_partial`**: the same for a jointly smooth family K_t on S², each j
  outside χ⁻¹ of a disc.
* Witness `nodeBelJC_witness_concl` (s = 7/2, m = 6, k = 2; the family with chart forms
  k_{sin t · μ₀(z)}).
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap BoundedContinuousFunction
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. Continuous partials give joint `C^k` -/

/-- The real-linear map `w ↦ re w · b + im w · c` on `ℂ`. -/
def nodeBelJC_A (b c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM b +
    ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM c

lemma nodeBelJC_A_cont : Continuous fun q : ℂ × ℂ => nodeBelJC_A q.1 q.2 :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).continuous.comp continuous_fst).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).continuous.comp continuous_snd)

lemma nodeBelJC_A_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k fun q : ℂ × ℂ => nodeBelJC_A q.1 q.2 :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contDiff.comp contDiff_fst).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contDiff.comp contDiff_snd)

lemma nodeBelJC_smulRight_eq :
    (fun a : ℂ => (1 : ℝ →L[ℝ] ℝ).smulRight a) =
      ⇑(ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)) :=
  funext fun a => ContinuousLinearMap.ext fun r => by simp

lemma nodeBelJC_smulRight_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k fun a : ℂ => (1 : ℝ →L[ℝ] ℝ).smulRight a := by
  rw [nodeBelJC_smulRight_eq]; exact ContinuousLinearMap.contDiff _

lemma nodeBelJC_smulRight_cont : Continuous fun a : ℂ => (1 : ℝ →L[ℝ] ℝ).smulRight a :=
  nodeBelJC_smulRight_contDiff.continuous (n := 0)

/-- A real-linear map on `ℂ` is determined by its values at `1` and `i`. -/
lemma nodeBelJC_A_eq (D : ℂ →L[ℝ] ℂ) : nodeBelJC_A (D 1) (D I) = D := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul]
  simp [nodeBelJC_A]

/-- **Continuous partials give joint `C^k`.** Let `U ⊆ ℝ × ℂ` be open and let `Q k` be classes
of functions on `ℝ × ℂ`, each continuous on `U`, such that every member of `Q (k + 1)` has, at
every point of `U`, a partial `t`-derivative and a partial `z`-derivative `D`, with the
`t`-derivative and `D 1`, `D i` members of `Q k`. Then the members of `Q k` are `C^k` on `U`. -/
theorem nodeBelJC_contDiffOn {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (Q : ℕ → (ℝ × ℂ → ℂ) → Prop) (h0 : ∀ k g, Q k g → ContinuousOn g U)
    (hstep : ∀ k g, Q (k + 1) g → ∃ g₁ g₂ g₃ : ℝ × ℂ → ℂ, Q k g₁ ∧ Q k g₂ ∧ Q k g₃ ∧
      ∀ p ∈ U, HasDerivAt (fun t => g (t, p.2)) (g₁ p) p.1 ∧
        ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => g (p.1, z)) D p.2 ∧ D 1 = g₂ p ∧ D I = g₃ p)
    (k : ℕ) (g : ℝ × ℂ → ℂ) (hg : Q k g) : ContDiffOn ℝ k g U := by
  induction k generalizing g with
  | zero => exact contDiffOn_zero.2 (h0 0 g hg)
  | succ k ih =>
    obtain ⟨g₁, g₂, g₃, h₁, h₂, h₃, H⟩ := hstep k g hg
    have hD : ∀ p ∈ U, HasFDerivAt g
        (((1 : ℝ →L[ℝ] ℝ).smulRight (g₁ p)).coprod (nodeBelJC_A (g₂ p) (g₃ p))) p := by
      intro p hp
      have hev := hU.mem_nhds hp
      have df₁ : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun t => g (t, v.2))
          ((1 : ℝ →L[ℝ] ℝ).smulRight (g₁ v)) v.1 :=
        eventually_of_mem hev fun v hv => (H v hv).1.hasFDerivAt
      have df₂ : ∀ᶠ v in 𝓝 p, HasFDerivAt (fun z => g (v.1, z))
          (nodeBelJC_A (g₂ v) (g₃ v)) v.2 :=
        eventually_of_mem hev fun v hv => by
          obtain ⟨D, hDv, h1, hI⟩ := (H v hv).2
          rw [← h1, ← hI, nodeBelJC_A_eq]
          exact hDv
      have cf₁ : ContinuousAt (fun v : ℝ × ℂ => (1 : ℝ →L[ℝ] ℝ).smulRight (g₁ v)) p :=
        ContinuousAt.comp (g := fun a : ℂ => (1 : ℝ →L[ℝ] ℝ).smulRight a) (f := g₁)
          nodeBelJC_smulRight_cont.continuousAt ((h0 k g₁ h₁).continuousAt hev)
      have cf₂ : ContinuousAt (fun v : ℝ × ℂ => nodeBelJC_A (g₂ v) (g₃ v)) p :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => nodeBelJC_A q.1 q.2)
          (f := fun v => (g₂ v, g₃ v)) nodeBelJC_A_cont.continuousAt
          (((h0 k g₂ h₂).continuousAt hev).prodMk ((h0 k g₃ h₃).continuousAt hev))
      exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := fun t z => g (t, z))
        (f₁ := fun t z => (1 : ℝ →L[ℝ] ℝ).smulRight (g₁ (t, z)))
        (f₂ := fun t z => nodeBelJC_A (g₂ (t, z)) (g₃ (t, z))) df₁ df₂ cf₁ cf₂).hasFDerivAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hD p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have c1 : ContDiffOn ℝ k (fun p => (1 : ℝ →L[ℝ] ℝ).smulRight (g₁ p)) U :=
      nodeBelJC_smulRight_contDiff.comp_contDiffOn (ih g₁ h₁)
    have c2 : ContDiffOn ℝ k (fun p => nodeBelJC_A (g₂ p) (g₃ p)) U :=
      nodeBelJC_A_contDiff.comp_contDiffOn ((ih g₂ h₂).prodMk (ih g₃ h₃))
    have hc : ContDiffOn ℝ k (fun p => ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ)
        (F := ℂ) (G := ℂ) ℝ ((1 : ℝ →L[ℝ] ℝ).smulRight (g₁ p), nodeBelJC_A (g₂ p) (g₃ p))) U :=
      (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := ℂ) (G := ℂ)
        ℝ).contDiff.comp_contDiffOn (c1.prodMk c2)
    exact hc.congr fun p hp => (hD p hp).fderiv


/-! ## 2. The class of the `z`-derivatives along a smooth curve in `H^s` -/

variable {s : ℝ≥0}

/-- Evaluation `x ↦ x̃(w)` of the continuous representative, a bounded linear functional. -/
def nodeBelJC_ev (hs : 1 < (s : ℝ)) (w : ℂ) : nodeBel_H s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => nodeBel_rep s x w
      map_add' := fun x y => nodeBel_rep_add hs x y w
      map_smul' := fun c x => by rw [nodeBel_rep_smul]; rfl }
    (nodeBel_sobC s 0) fun x => nodeBel_norm_rep_le hs x w

lemma nodeBelJC_hasDerivAt {X : ℝ → nodeBel_H s} (hX : ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt X (deriv X t) t :=
  ((hX.differentiableOn (by simp)) t ht |>.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

/-- The `t`-derivative of a `C^∞` curve of `x ∈ H^s` with `x̃` supported in the disc is again
supported in the disc. -/
lemma nodeBelJC_deriv_supp (hs : 1 < (s : ℝ)) {X : ℝ → nodeBel_H s} {R : ℝ}
    (hX : ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 1))
    (hR : ∀ t ∈ Ioo (-1 : ℝ) 1, support (nodeBel_rep s (X t)) ⊆ closedBall 0 R) :
    ∀ t ∈ Ioo (-1 : ℝ) 1, support (nodeBel_rep s (deriv X t)) ⊆ closedBall 0 R := by
  intro t ht w hw
  by_contra hwR
  apply hw
  have h1 := ((nodeBelJC_ev hs w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (nodeBelJC_hasDerivAt hX ht)
  have h2 : HasDerivAt (fun τ => (nodeBelJC_ev hs w).restrictScalars ℝ (X τ)) 0 t := by
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact notMem_support.1 fun h => hwR (hR τ hτ h)
  exact h1.unique h2

/-- The class `Q_k`: `(t, z) ↦ C(cut · D^n x̃_t(v))(z)` for a `C^∞` curve `t ↦ x_t` in `H^s` on
`(-1, 1)` with each `x̃_t` supported in the disc of radius `R`, and `n + k + 1 < s`. -/
def nodeBelJC_Q (s : ℝ≥0) (R : ℝ) (k : ℕ) (g : ℝ × ℂ → ℂ) : Prop :=
  ∃ X : ℝ → nodeBel_H s, ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 1) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, support (nodeBel_rep s (X t)) ⊆ closedBall 0 R) ∧
    ∃ (n : ℕ) (hn : (n : ℝ) + 1 < s) (v : Fin n → ℂ), (n : ℝ) + k + 1 < s ∧
      g = fun p => nodeBelJ_lam hn R v (X p.1) p.2

lemma nodeBelJC_Q_cont {R : ℝ} {k : ℕ} {g : ℝ × ℂ → ℂ} (hg : nodeBelJC_Q s R k g) :
    ContinuousOn g (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨X, hX, -, n, hn, v, -, rfl⟩ := hg
  exact continuous_eval.comp_continuousOn
    ((((nodeBelJ_lam hn R v).continuous.comp_continuousOn hX.continuousOn).comp
      continuous_fst.continuousOn fun p hp => hp.1).prodMk continuous_snd.continuousOn)

/-- Each member of `Q_{k+1}` has partial derivatives in `Q_k`: `∂_t` replaces `x_t` by `ẋ_t`,
and `∂_z` in the direction `w` replaces `(n, v)` by `(n + 1, (w, v))`. -/
lemma nodeBelJC_Q_step {R : ℝ} {k : ℕ} {g : ℝ × ℂ → ℂ} (hg : nodeBelJC_Q s R (k + 1) g) :
    ∃ g₁ g₂ g₃ : ℝ × ℂ → ℂ, nodeBelJC_Q s R k g₁ ∧ nodeBelJC_Q s R k g₂ ∧
      nodeBelJC_Q s R k g₃ ∧ ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℂ),
        HasDerivAt (fun t => g (t, p.2)) (g₁ p) p.1 ∧
        ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => g (p.1, z)) D p.2 ∧ D 1 = g₂ p ∧ D I = g₃ p := by
  obtain ⟨X, hX, hXR, n, hn, v, hk, rfl⟩ := hg
  have hs1 : 1 < (s : ℝ) := by have := n.cast_nonneg (α := ℝ); linarith
  have hk' : (n : ℝ) + k + 1 < s := by push_cast at hk; linarith
  have hn1 : ((n + 1 : ℕ) : ℝ) + 1 < s := by
    push_cast; push_cast at hk; have := k.cast_nonneg (α := ℝ); linarith
  have hk1 : ((n + 1 : ℕ) : ℝ) + k + 1 < s := by push_cast; push_cast at hk; linarith
  have hX' : ContDiffOn ℝ ∞ (deriv X) (Ioo (-1 : ℝ) 1) :=
    hX.deriv_of_isOpen isOpen_Ioo (by simp)
  refine ⟨fun p => nodeBelJ_lam hn R v (deriv X p.1) p.2,
    fun p => nodeBelJ_lam hn1 R (Fin.cons 1 v) (X p.1) p.2,
    fun p => nodeBelJ_lam hn1 R (Fin.cons I v) (X p.1) p.2,
    ⟨deriv X, hX', nodeBelJC_deriv_supp hs1 hX hXR, n, hn, v, hk', rfl⟩,
    ⟨X, hX, hXR, n + 1, hn1, Fin.cons 1 v, hk1, rfl⟩,
    ⟨X, hX, hXR, n + 1, hn1, Fin.cons I v, hk1, rfl⟩, fun p hp => ⟨?_, ?_⟩⟩
  · exact (((BoundedContinuousFunction.evalCLM ℂ p.2).comp
      (nodeBelJ_lam hn R v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt p.1
      (nodeBelJC_hasDerivAt hX hp.1)
  · have hsupp := hXR p.1 hp.1
    have hC := (nodeBel_sobolev_partial hn1 (X p.1)).1
    have hc := nodeBel_hasCompactSupport_of_support hsupp
    have hCT : ContDiff ℝ (n + 1 : ℕ) (cauchyT nodeBel_Jc (nodeBel_rep s (X p.1))) :=
      hc.contDiff_convolution_right (cmulL nodeBel_Jc) locallyIntegrable_cauchyKer hC
    have e : (fun z => nodeBelJ_lam hn R v (X p.1) z) =
        nodeBelJ_dir n v (cauchyT nodeBel_Jc (nodeBel_rep s (X p.1))) :=
      funext fun z => by
        rw [nodeBelJ_lam_eq hn v hsupp, nodeBelJ_dir_eq
          (hCT.of_le (by exact_mod_cast Nat.le_succ n))]
    have hdiff := nodeBelJ_dir_contDiff (k := 1) hCT v
    have hw : ∀ w : ℂ, fderiv ℝ (nodeBelJ_dir n v (cauchyT nodeBel_Jc
        (nodeBel_rep s (X p.1)))) p.2 w = nodeBelJ_lam hn1 R (Fin.cons w v) (X p.1) p.2 :=
      fun w => by
        rw [nodeBelJ_lam_eq hn1 _ hsupp, ← nodeBelJ_dir_eq hCT]
        simp only [nodeBelJ_dir, Fin.tail_cons, Fin.cons_zero]
    refine ⟨fderiv ℝ (nodeBelJ_dir n v (cauchyT nodeBel_Jc (nodeBel_rep s (X p.1)))) p.2,
      ?_, hw 1, hw I⟩
    change HasFDerivAt (fun z => nodeBelJ_lam hn R v (X p.1) z) _ p.2
    rw [e]
    exact (hdiff.differentiable one_ne_zero p.2).hasFDerivAt


/-- **The members of `Q_k` are `C^k` on `(-1, 1) × ℂ`.** -/
theorem nodeBelJC_Q_contDiffOn {R : ℝ} {k : ℕ} {g : ℝ × ℂ → ℂ} (hg : nodeBelJC_Q s R k g) :
    ContDiffOn ℝ k g (Ioo (-1 : ℝ) 1 ×ˢ univ) :=
  nodeBelJC_contDiffOn (isOpen_Ioo.prod isOpen_univ) (nodeBelJC_Q s R)
    (fun _ _ h => nodeBelJC_Q_cont h) (fun _ _ h => nodeBelJC_Q_step h) k g hg

/-! ## 3. Joint `C^k` of `(t, z) ↦ ψ_{μ_t}(z)` -/

/-- **Joint `C^k` of `(t, z) ↦ ψ_{μ_t}(z)` for `k + 1 < s`.** Let `s > 2`, `m > s + 2` and `R`
be given. There is `δ > 0` with the following property. Let `F` be smooth on `ℝ × ℂ` and zero for
`‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then for every
`k` with `k + 1 < s`, `(t, z) ↦ ψ_{μ_t}(z)` is `C^k` on `(-1, 1) × ℂ`. -/
theorem nodeBelJC_psi_joint_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ k : ℕ, (k : ℝ) + 1 < s →
          ContDiffOn ℝ k (fun p : ℝ × ℂ => nodeBel_psi s (μ p.1) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  have hs1 : 1 < (s : ℝ) := by linarith
  refine ⟨nodeBel_d0 s m R, nodeBel_d0_pos s m R, fun F hF hR μ hμ hμδ k hk => ?_⟩
  have e : ∀ t ∈ Icc (-1 : ℝ) 1, μ t = nodeBelP_sl hF hR t := fun t ht =>
    SchwartzMap.ext fun z => by rw [hμ t ht]; rfl
  have hδ : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_Cm m (nodeBelP_sl hF hR t) ≤ nodeBel_d0 s m R :=
    fun t ht => by
      rw [← e t (Ioo_subset_Icc_self ht)]; exact (hμδ t (Ioo_subset_Icc_self ht)).le
  have hsupp : ∀ t ∈ Ioo (-1 : ℝ) 1,
      support (nodeBel_rep s (nodeBel_hsol s (nodeBelP_sl hF hR t))) ⊆ closedBall 0 R :=
    fun t ht => nodeBel_support_rep_hsol hs1 hm (nodeBelP_tsupport hR rfl) (hδ t ht)
  have h0 : ((0 : ℕ) : ℝ) + 1 < s := by push_cast; linarith
  have hQ : nodeBelJC_Q s R k (fun p => nodeBelJ_lam h0 R Fin.elim0
      (nodeBel_hsol s (nodeBelP_sl hF hR p.1)) p.2) :=
    ⟨_, nodeBelQ_hsol_smooth hm hF hR hδ, hsupp, 0, h0, Fin.elim0, by push_cast; linarith, rfl⟩
  refine ((nodeBelJC_Q_contDiffOn hQ).add contDiff_snd.contDiffOn).congr fun p hp => ?_
  change nodeBel_psi s (μ p.1) p.2 = nodeBelJ_lam h0 R Fin.elim0
    (nodeBel_hsol s (nodeBelP_sl hF hR p.1)) p.2 + p.2
  rw [nodeBelJ_lam_eq h0 _ (hsupp p.1 hp.1), iteratedFDeriv_zero_apply,
    e p.1 (Ioo_subset_Icc_self hp.1), nodeBel_psi, add_comm]

/-- **The same for a family on `S²`.** Let `s > 2`, `m > s + 2` and `R` be given. There is
`δ > 0` with the following property. Let `t ↦ K_t` be a jointly smooth family of almost complex
structures on `S²`, each `j` outside `χ⁻¹` of the disc of radius `R`, and let the Schwartz maps
`μ_t = μ_{k_t}` have `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then for `k + 1 < s`,
`(t, z) ↦ ψ_{μ_t}(z)` is `C^k` on `(-1, 1) × ℂ`. -/
theorem nodeBelJC_step7_joint_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K →
      (∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ k : ℕ, (k : ℝ) + 1 < s →
          ContDiffOn ℝ k (fun p : ℝ × ℂ => nodeBel_psi s (μ p.1) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelJC_psi_joint_partial hs hm R
  refine ⟨δ, hδ, fun K hK hKR μ hμ hμδ => ?_⟩
  have hfar := nodeBelF_far hKR
  have hF := nodeBelK_contDiff_muK (nodeBelF_kChart_smooth hK)
    (fun p => nodeBelK_orient (hfar p.1) p.2)
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (nodeBel_kChart (K (t, z).1) (t, z).2) = 0 :=
    fun t z hz => by
      change nodeBel_muK (nodeBel_kChart (K t) z) = 0
      rw [hfar t z hz, nodeBel_muK_Jc]
  exact H _ hF hFR μ hμ hμδ

/-! ## 4. Witness -/

/-- **Witness for the conclusion** of `nodeBelJC_step7_joint_partial` (`s = 7/2`, `m = 6`,
`R = 2`, so `k ≤ 2`): there is a jointly smooth family `K_t` on `S²` (chart forms
`k_{sin t · μ₀(z)}`, `μ̇_0 ≠ 0`) for which `(t, z) ↦ ψ_{μ_t}(z)` is `C²` on `(-1, 1) × ℂ`. -/
lemma nodeBelJC_witness_concl :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        (∀ t, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) ∧
        ν 0 ≠ 0 ∧ ContDiffOn ℝ 2 (fun p : ℝ × ℂ => nodeBel_psi (7 / 2) (μ p.1) p.2)
          (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  have h72 : ((7 / 2 : ℝ≥0) : ℝ) = 7 / 2 := by norm_num
  obtain ⟨δ, hδ, H⟩ := nodeBelJC_step7_joint_partial (s := 7 / 2) (m := 6)
    (by rw [h72]; norm_num) (by rw [h72]; norm_num) 2
  obtain ⟨K, hK, hKR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelF_witness hδ
  exact ⟨K, hK, μ, ν, hμ, hν, h0, H K hK hKR μ (fun t _ => hμ t) (fun t _ => hC t) 2
    (by rw [h72]; norm_num)⟩

end GWMemoir
