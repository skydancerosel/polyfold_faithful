import SFT.Building.FilledCoreMeanSec

/-!
# The mean values in the variables of the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `secX`: the section `(n₀ + n', x')`, `(n', x') = kMap m (n, x)`, as a function of `((n, v), x)`.
* **`exists_avRep`**: the sum of the mean values at a pair is `∑_k Λ_k(b, x) B_k(b, n', t)` with smooth loops `B_k` and coefficients `Λ` which satisfy the contraction estimate with the derivative `0`, and `Λ(b, 0) → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory Module
open SFT.Fredholm (Contracts Ambient)
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

variable (𝒜 h) in
/-- **The section** `(n₀ + n', x')`, `(n', x') = kMap m (n, x)`. -/
def secX (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : (SecSp 𝒜 h) 0 :=
  SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m (x.1.1, x.2)))

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

variable (𝒜 h Φ) in
/-- Its linear part. -/
def secXL (m : ℕ) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (SecSp 𝒜 h) 0 :=
  ((SecSp 𝒜 h).toBase m).comp ((mkM 𝒜 h m).comp ((kMap 𝒜 h Φ m).comp (((ContinuousLinearMap.fst ℝ (NPar X.B) X.𝓕.DefPar).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))))

lemma secX_eq (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : secX 𝒜 h Φ m x = SecSp.cen 𝒜 h X.v₀ + secXL 𝒜 h Φ m x := rfl

lemma par_secX (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : SecSp.par (secX 𝒜 h Φ m x) = ZSp.par X.v₀ + (kMap 𝒜 h Φ m (x.1.1, x.2)).1 := by
  change ZSp.par X.v₀ + SecSp.par ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m (x.1.1, x.2)))) = _
  exact congrArg (ZSp.par X.v₀ + ·) ((congrArg Prod.fst (ScBanach.prod_toBase _ _ m _)).trans (ScBanach.const_toBase _ m _))

/-- The reading of these sections is affine near the ends. -/
lemma nearAt_secX (j : Pr X.B) (m : ℕ) (x y : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (c : ℝ) :
    NearAt C.T.s₁ (rdW C j (secX 𝒜 h Φ m (x + c • y)) + c • rdW C j (secX 𝒜 h Φ m 0)) (rdW C j (secX 𝒜 h Φ m x) + c • rdW C j (secX 𝒜 h Φ m y)) := by
  have h1 := nearAt_rdW C j (secX 𝒜 h Φ m x) (secX 𝒜 h Φ m y) (secX 𝒜 h Φ m 0) c
  have e : secX 𝒜 h Φ m x + c • (secX 𝒜 h Φ m y - secX 𝒜 h Φ m 0) = secX 𝒜 h Φ m (x + c • y) := by
    rw [secX_eq, secX_eq, secX_eq, secX_eq, map_zero, add_zero, add_sub_cancel_left, map_add, map_smul, add_assoc]
  rwa [e] at h1

lemma continuous_secW (j : Pr X.B) (m : ℕ) : Continuous fun x => rdW C j (secX 𝒜 h Φ m x) :=
  (continuous_rdW C j).comp (continuous_const.add (secXL 𝒜 h Φ m).continuous)

/-- Contractions into `ℝ^κ`. -/
lemma contracts_pi {G V κ : Type*} [Fintype κ] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : G} {f : G → V → κ → ℝ} (hf : ∀ k, Contracts (fun b x => f b x k) (fun _ => 0) b₀) : Contracts f (fun _ => 0) b₀ := by
  intro ε hε
  choose r hr h1 using fun k => hf k ε hε
  obtain ⟨r₀, hr₀, h2⟩ : ∃ r₀ > 0, ∀ k, r₀ ≤ r k := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact ⟨1, one_pos, fun k => (h.false k).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun k _ => hr k, fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩
  refine ⟨r₀, hr₀, (eventually_all.2 h1).mono fun b hb x x' hx hx' => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => hb k x x' (hx.trans_le (h2 k)) (hx'.trans_le (h2 k))

lemma tendsto_lam {P ι κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) {hmono : StrictMono δ}
    {G : Type*} [TopologicalSpace G] {b₀ : G} {g : G → P} (hg : ContinuousAt g b₀) (hD : g b₀ ∈ N.D) (ha : N.a (g b₀) = 0) (w : (pairSc 3 δ h0.le hmono (Option ι)) 0) (j : κ) :
    Tendsto (fun b => N.lam (ℓ := 3) (by norm_num) δ h0.le hmono (g b) 0 w j) (𝓝 b₀) (𝓝 0) := by
  have h1 := ((N.tendsto_norm_lamOp (h0 := h0.le) (hmono := hmono) (ℓ := 3) (by norm_num) h0 j hD ha 0).comp hg.tendsto).mul_const ‖w‖
  rw [zero_mul] at h1
  refine squeeze_zero_norm (fun b => ?_) h1
  exact (congrArg (fun r : ℝ => ‖r‖) (N.lamOp_apply (by norm_num) j (g b) 0 w)).symm.trans_le (ContinuousLinearMap.le_opNorm (N.lamOp (ℓ := 3) (by norm_num) δ h0.le hmono j (g b) 0) w)

lemma sum_smul_ofCrd {N : ℕ} {κ : Type} [Fintype κ] (l : κ → ℝ) (v : κ → Option (Fin N) → ℝ) : (ofCrd fun i => ∑ k, l k * v k i) = ∑ k, l k • ofCrd (v k) := by
  refine tgt_ext fun i => ?_
  rw [crd_ofCrd]
  have h1 := congrFun (map_sum (crdE N) (fun k => l k • ofCrd (v k)) Finset.univ) i
  refine Eq.trans ?_ h1.symm
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (l k * ·) (crd_ofCrd (v k) i).symm

lemma contDiff_ofCrd {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → Option (Fin N) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ fun x => f x i) : ContDiff ℝ ∞ fun x => ofCrd (f x) :=
  (hf none).prodMk ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => hf (some i)))

/-- **The sum of the mean values** at a pair, in the variables of the filled section. -/
theorem exists_avRep (m : ℕ) (j : Pr X.B) (c : Bool) :
    ∃ (κ : Type) (_ : Fintype κ) (Λ : KPar X → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → κ → ℝ) (B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)),
      (∀ k, ContDiff ℝ ∞ (B k)) ∧ Contracts Λ (fun _ => 0) (kPar₀ X) ∧ Tendsto (fun b => Λ b 0) (𝓝 (kPar₀ X)) (𝓝 0) ∧
      ∀ b x t, avE C b.1.1 b.1.2 j c (C.T.rd j (secX 𝒜 h Φ m x)) t = ∑ k, Λ b x k • B k ((b.1, (kMap 𝒜 h Φ m (x.1.1, x.2)).1), t) := by
  rcases j with z | e
  · let N := shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)
    let g : KPar X → PPar := fun b => ((b.1.1 (ifaceIdx X.hB z), (ZSp.par X.v₀).1 z), 0)
    let T : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] PPar := 
      ((ContinuousLinearMap.inr ℝ ℝ Par4).comp ((ContinuousLinearMap.proj z).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ (NPar X.B) (secM 𝒜 h m)).comp ((kMap 𝒜 h Φ m).comp
        (((ContinuousLinearMap.fst ℝ (NPar X.B) X.𝓕.DefPar).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))))))).prod 0
    have hg : Continuous g := ((((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const).prodMk continuous_const)
    have hT : ∀ x, T x = ((0, (kMap 𝒜 h Φ m (x.1.1, x.2)).1.1 z), 0) := fun x => rfl
    have h0 : ∀ x, g (kPar₀ X) + T x = ((0, (ZSp.par X.v₀).1 z + (kMap 𝒜 h Φ m (x.1.1, x.2)).1.1 z), 0) := fun x => by
      rw [hT]; exact Prod.ext (Prod.ext (add_zero _) rfl) (add_zero _)
    have ha : ∀ x, N.a (g (kPar₀ X) + T x) = 0 := fun x => by rw [h0]; exact coreGl_zero _ _
    have hD : g (kPar₀ X) ∈ N.D := by
      refine ⟨⟨zero_mem_rhoDomain (kOrb C.Λ (toRN (finrank ℝ E)) z).T_pos _, ?_⟩, ?_⟩
      · change ‖coreGl _ (0, _)‖ < 1 / 4
        rw [coreGl_zero, norm_zero]; norm_num
      · change |(0 : ℝ)| < _
        rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos
    let φ : (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → PPar := fun q => ((q.1.1.1 (ifaceIdx X.hB z), (ZSp.par X.v₀).1 z + q.1.2.1 z), 0)
    have hφ : ContDiff ℝ ∞ φ := by fun_prop
    refine ⟨Fin 2, inferInstance, fun b x => N.lam (ℓ := 3) (by norm_num) _ (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono (g b + T x) 0 (rdW C (.inl z) (secX 𝒜 h Φ m x)),
      fun k q => ofCrd fun i => cond c (N.Xy.B i k (φ q, -q.2)) (N.Xx.B i k (φ q, q.2)), fun k => ?_, contracts_pi fun k => ?_, tendsto_pi_nhds.2 fun k => ?_, fun b x t => ?_⟩
    · refine contDiff_ofCrd fun i => ?_
      cases c
      · exact (N.Xx.smooth i k).comp (hφ.prodMk contDiff_snd)
      · exact (N.Xy.smooth i k).comp (hφ.prodMk contDiff_snd.neg)
    · exact contracts_lam N (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos hg.continuousAt hD T ha (continuous_secW C (.inl z) m).continuousAt (zero_le_one.trans C.T.one_le) (nearAt_secX C (.inl z) m) k
    · have := tendsto_lam N (hmono := (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono) (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos hg.continuousAt hD (by simpa using ha 0) (rdW C (.inl z) (secX 𝒜 h Φ m 0)) k
      simp only [map_zero, add_zero]
      exact this
    · have e1 : ((b.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m x)).1), 0) = g b + T x := by
        rw [hT, C.T.rd_par, par_secX]
        exact Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm
      have e2 : ∀ q, q = ((b.1, (kMap 𝒜 h Φ m (x.1.1, x.2)).1), t) → φ q = g b + T x := fun q hq => by
        subst hq; exact Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm
      have e0 : avE C b.1.1 b.1.2 (.inl z) c (C.T.rd (.inl z) (secX 𝒜 h Φ m x)) t = ofCrd fun i => ∑ k, N.lam (ℓ := 3) (by norm_num) _ (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono
          ((b.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m x)).1), 0) 0 (rdW C (.inl z) (secX 𝒜 h Φ m x)) k *
          cond c (N.Xy.B i k (((b.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m x)).1), 0), -t)) (N.Xx.B i k (((b.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from C.T.rd (.inl z) (secX 𝒜 h Φ m x)).1), 0), t)) := by rfl
      rw [e0, ← sum_smul_ofCrd]
      refine congrArg ofCrd (funext fun i => Finset.sum_congr rfl fun k _ => ?_)
      beta_reduce
      rw [e1, e2 _ rfl]
  · let g : KPar X → ℂ := fun b => b.1.2 e
    have hg : Continuous g := (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    have hD : g (kPar₀ X) ∈ (ndNeck (finrank ℝ E)).D := Metric.mem_ball_self (by norm_num)
    refine ⟨Option (Fin (finrank ℝ E)), inferInstance, fun b x => (ndNeck (finrank ℝ E)).lam (ℓ := 3) (by norm_num) _ (wtP_pos X (.inr e)).le (wtP_mono X (.inr e)) (g b + (0 : _ →L[ℝ] ℂ) x) 0 (rdW C (.inr e) (secX 𝒜 h Φ m x)),
      fun k _ => ofCrd (Pi.single k 1), fun k => contDiff_const, contracts_pi fun k => ?_, tendsto_pi_nhds.2 fun k => ?_, fun b x t => ?_⟩
    · exact contracts_lam (ndNeck (finrank ℝ E)) (wtP_pos X (.inr e)) hg.continuousAt hD 0 (fun _ => add_zero _) (continuous_secW C (.inr e) m).continuousAt (zero_le_one.trans C.T.one_le) (nearAt_secX C (.inr e) m) k
    · have := tendsto_lam (ndNeck (finrank ℝ E)) (hmono := wtP_mono X (.inr e)) (wtP_pos X (.inr e)) hg.continuousAt hD rfl (rdW C (.inr e) (secX 𝒜 h Φ m 0)) k
      simp only [zero_apply, add_zero]
      exact this
    · rw [← sum_smul_ofCrd]
      refine congrArg ofCrd (funext fun i => ?_)
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, mul_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
      have h1 : g b + (0 : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] ℂ) x = b.1.2 e := add_zero _
      beta_reduce
      rw [h1]
      rfl

end SFT.Filler
