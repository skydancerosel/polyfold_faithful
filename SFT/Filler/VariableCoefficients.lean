import SFT.Filler.ShearContracts

/-!
# Parameters which occur in the coefficients of a filled section only, as variables

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3, and *Polyfold and Fredholm Theory*, Definition 3.1.11.

At a node the value at the nodal point changes the coefficients of the filled section, but not the gluing: `a(b + j w) = a(b)`.  Such parameters may be taken as variables.  No shear is needed.

* `fillAt b c h`: the filled section with the gluing of `b` and the coefficients at `c`; `fillLvl_eq_fillAt`: it is the filled section at `c` if `a(c) = a(b)`.
* `hasUnif_fillAt`: it has a uniform derivative in `(c, h)`, which depends strongly continuously on `b`.
* **`contracts_vars`**: if the filled section has the estimate `Contracts` with a family `T_b`, then with the variables `(w, x)` it has the estimate with `(w, x) ↦ K_b w + T_b x`, `K` strongly continuous.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {m : ℕ}

/-- The projection with the gluing of `b` and the coefficients at `c`. -/
def projAt (b c : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m :=
  rhoOp (ℓ + 1) δ h0.le hmono hβ (N.a b) m h +
    (-(1 / 2) : ℝ) • N.xOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono c m (rkOp (ℓ + 1) δ h0.le hmono (isStep_F3 hβ) (ℓ + 1) (by omega) (N.a b) m (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono c m h))

/-- `D + c` with the gluing of `b` and the coefficients at `c`. -/
def dcAt (b c : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  N.dOp hℓ δ h0.le hmono c m h +
    NeckData.sgnOp δ h0.le hmono m (ctOp ℓ δ h0.le hmono (isStep_deriv hβ) (N.a b) m (NeckData.inPair hℓ δ h0.le hmono m h) +
      (-1 : ℝ) • N.xOp hℓ δ h0.le hmono c m (rkOp (ℓ + 1) δ h0.le hmono (isStep_deriv hβ) ℓ (by omega) (N.a b) m (N.yOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono c m h)))

/-- **The filled section with the gluing of `b` and the coefficients at `c`.** -/
def fillAt (b c : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  rhoOp ℓ δ h0.le hmono hβ (N.a b) m (crPair Dx Dy hℓ δ h0 hmono m (c, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a b) m (projAt N hℓ δ h0 hmono hβ b c h))) +
    (dcAt N hℓ δ h0 hmono hβ b c h + (-1 : ℝ) • rhoOp ℓ δ h0.le hmono hβ (N.a b) m (dcAt N hℓ δ h0 hmono hβ b c h))

lemma fillLvl_eq_fillAt {b c : P} (hc : N.a c = N.a b) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : fillLvl N Dx Dy hℓ δ h0 hmono hβ m c h = fillAt N Dx Dy hℓ δ h0 hmono hβ b c h := by
  have e : fillLvl N Dx Dy hℓ δ h0 hmono hβ m c h = fillAt N Dx Dy hℓ δ h0 hmono hβ c c h := rfl
  rw [e]
  simp only [fillAt, projAt, dcAt, hc]

/-! ## 1. The uniform derivative -/

lemma contDiff_xOp_aux {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc ℓ δ h0.le hmono κ) m => N.xOp hℓ δ h0.le hmono x.1.1 m x.2 :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (N.Xx.contDiff_lvl (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) m))
    (contDiff_on_snd δ h0 hmono ((N.Xy.contDiff_lvl (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) m).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))

lemma contDiff_xOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ContDiff ℝ ∞ fun x : P × (pairSc ℓ δ h0.le hmono κ) m => N.xOp hℓ δ h0.le hmono x.1 m x.2 :=
  (contDiff_xOp_aux N δ h0 hmono hℓ).comp (f := fun x : P × (pairSc ℓ δ h0.le hmono κ) m => ((x.1, (0 : ℝ)), x.2)) ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

lemma contDiff_yOp' {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ContDiff ℝ ∞ fun x : P × (pairSc ℓ δ h0.le hmono (Option ι)) m => N.yOp hℓ δ h0.le hmono x.1 m x.2 :=
  (contDiff_yOp N δ h0 hmono hℓ).comp (f := fun x : P × (pairSc ℓ δ h0.le hmono (Option ι)) m => ((x.1, (0 : ℝ)), x.2)) ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

lemma contDiff_dOp_aux : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => N.dOp hℓ δ h0.le hmono x.1.1 m x.2 :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (contDiff_dbar (dpP hℓ δ h0.le hmono) N.Jx N.Sx m))
    (contDiff_on_snd δ h0 hmono ((contDiff_dbar (dpN hℓ δ h0.le hmono) N.Jy N.Sy m).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))

lemma contDiff_dOp : ContDiff ℝ ∞ fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => N.dOp hℓ δ h0.le hmono x.1 m x.2 :=
  (contDiff_dOp_aux N hℓ δ h0 hmono).comp (f := fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => ((x.1, (0 : ℝ)), x.2)) ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b₀ : P} {z₀ : V}

/-- **`fillAt b c h` has a uniform derivative in `(c, h)`**, which depends strongly continuously on `b`. -/
theorem hasUnif_fillAt (hD : b₀ ∈ N.D) {c : P → V → P} (hc : HasUnif (id : P → P) c b₀ z₀) {h : P → V → (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (hh : HasUnif (id : P → P) h b₀ z₀) :
    HasUnif (id : P → P) (fun q z => fillAt N Dx Dy hℓ δ h0 hmono hβ q (c q z) (h q z)) b₀ z₀ := by
  have hπ : ContinuousAt (id : P → P) b₀ := continuousAt_id
  have hB : N.D ∈ 𝓝 b₀ := N.isOpen_D.mem_nhds hD
  have s1 : StrongAt (fun b => rhoOp (ℓ + 1) δ h0.le hmono (ι := Option ι) hβ (N.a b) m) b₀ := StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rhoOp (ℓ + 1) δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  have s2 : StrongAt (fun b => rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ (N.a b) m) b₀ := StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  have s3 : StrongAt (fun b => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a b) m) b₀ :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m)
  have s4 : StrongAt (fun b => ctOp ℓ δ h0.le hmono (ι := Option ι) (isStep_deriv hβ) (N.a b) m) b₀ := StrongAt.of_continuousOn hB ((N.isScFam_a le_rfl (isScFam_ctOp ℓ δ h0.le hmono (ι := Option ι) (isStep_deriv hβ) (by norm_num) 0)).famC m)
  have s5 : StrongAt (fun b => rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_F3 hβ) (ℓ + 1) (by omega) (N.a b) m) b₀ :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_F3 hβ) (ℓ + 1) (by omega) h0 0)).famC m)
  have s6 : StrongAt (fun b => rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_deriv hβ) ℓ (by omega) (N.a b) m) b₀ :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_deriv hβ) ℓ (by omega) h0 0)).famC m)
  have g0 := hc.prodMk hh
  have gy := g0.smooth (contDiff_yOp' N δ h0 hmono (ℓ := ℓ + 1) (by omega))
  have g1 : HasUnif (id : P → P) (fun q z => projAt N hℓ δ h0 hmono hβ q (c q z) (h q z)) b₀ z₀ :=
    (hh.clm s1 hπ).add ((((hc.prodMk (gy.clm s5 hπ)).smooth (contDiff_xOp N δ h0 hmono (by omega)))).smul (-(1 / 2)))
  have g2 := g1.clm s3 hπ
  have g3 : HasUnif (id : P → P) (fun q z => dcAt N hℓ δ h0 hmono hβ q (c q z) (h q z)) b₀ z₀ :=
    (g0.smooth (contDiff_dOp N hℓ δ h0 hmono)).add ((((hh.map (NeckData.inPair hℓ δ h0.le hmono m)).clm s4 hπ).add (((hc.prodMk (gy.clm s6 hπ)).smooth (contDiff_xOp N δ h0 hmono hℓ)).smul (-1))).map (NeckData.sgnOp δ h0.le hmono m))
  exact (((hc.prodMk g2).smooth (contDiff_crPair Dx Dy hℓ δ h0 hmono m)).clm s2 hπ).add (g3.add ((g3.clm s2 hπ).smul (-1)))

/-! ## 2. The estimate -/

variable {N Dx Dy δ h0 hmono} {T : P → (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m}

/-- **Parameters `w ∈ C` which do not change the gluing, as variables**: `a(b + j w) = a(b)`. The family is `(w, x) ↦ K_b w + T_b x`, with a strongly continuous family `K`. -/
theorem contracts_vars (hD : b₀ ∈ N.D) {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (j : C →L[ℝ] P) (hj : ∀ b w, N.a (b + j w) = N.a b) (hT : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) T b₀) :
    ∃ K : P → C →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m, StrongAt K b₀ ∧
      Contracts (fun b (x : C × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) => fillLvl N Dx Dy hℓ δ h0 hmono hβ m (b + j x.1) (h₀ + x.2)) (fun b => (K b).coprod (T b)) b₀ := by
  let X := (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m
  have hc : HasUnif (id : P → P) (fun b (z : C × X) => b + j z.1) b₀ ((0 : C), h₀) := (HasUnif.param continuousAt_id).add (HasUnif.lin (j.comp (ContinuousLinearMap.fst ℝ C X)))
  obtain ⟨T', h0', h1⟩ := hasUnif_fillAt N Dx Dy hℓ δ h0 hmono hβ hD hc (h := fun _ z => z.2) (HasUnif.lin (ContinuousLinearMap.snd ℝ C X))
  have h1' : Contracts (fun b (x : C × X) => fillLvl N Dx Dy hℓ δ h0 hmono hβ m (b + j x.1) (h₀ + x.2)) T' b₀ := by
    refine contracts_congr h1.contracts (Eventually.of_forall fun b => funext fun x => ?_)
    rw [fillLvl_eq_fillAt N Dx Dy hℓ δ h0 hmono hβ (hj b x.1)]
    simp only [Prod.fst_add, Prod.snd_add, zero_add]
  have h2 : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) (fun b => (T' b).comp (ContinuousLinearMap.inr ℝ C X)) b₀ := by
    refine contracts_congr (h1'.comp (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.inr ℝ C X)) (Eventually.of_forall fun b => funext fun k => ?_)
    simp
  have h4 := tendsto_of_contracts h2 hT
  refine ⟨fun b => (T' b).comp (ContinuousLinearMap.inl ℝ C X), h0'.comp (StrongAt.const _), h1'.perturb (squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) h4)⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have e1 : (((T' b).comp (ContinuousLinearMap.inl ℝ C X)).coprod (T b) - T' b) x = (T b - (T' b).comp (ContinuousLinearMap.inr ℝ C X)) x.2 := by
    have e2 : T' b x = T' b (x.1, 0) + T' b (0, x.2) := by rw [← map_add]; simp
    rw [_root_.sub_apply, _root_.sub_apply, e2]
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    abel
  rw [e1]
  exact ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))

/-! ## 3. Data over different spaces of parameters -/

section Congr

variable {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']

lemma lvl_congr {κ' ι' : Type} [Fintype κ'] [Fintype ι'] {I : Set ℝ} {E : ScBanach} (M : SobModel I E) (hk : ∀ m, 2 ≤ M.k m) (B : LoopMat P κ' ι') (B' : LoopMat P' κ' ι') {p : P} {p' : P'} (e : ∀ j i t, B.B j i (p, t) = B'.B j i (p', t)) (m : ℕ) (h : ι' → E m) :
    B.lvl M hk p m h = B'.lvl M hk p' m h := funext fun j => (M.ext_iff _ _).2 (by
  filter_upwards [B.fn_lvl M hk p m h j, B'.fn_lvl M hk p' m h j] with y e1 e2 hy
  rw [e1 hy, e2 hy]
  exact Finset.sum_congr rfl fun i _ => by rw [e])

lemma crLvl_congr {I : Set ℝ} {E G : ScBanach} {M : SobModel I E} {K : SobModel I G} (h : DerivPair M K) (D : CRData P ι) (D' : CRData P' ι) {p : P} {p' : P'} (e1 : ∀ u, D.J (p, u) = D'.J (p', u)) (e2 : ∀ t, D.q (p, t) = D'.q (p', t)) (m : ℕ)
    (k : Option ι → E m) : D.crLvl h m (p, k) = D'.crLvl h m (p', k) := by
  have e3 : ∀ t, D.qt (p, t) = D'.qt (p', t) := fun t => by
    have h1 := D.hasDerivAt_q p t
    rw [funext e2] at h1
    exact h1.unique (D'.hasDerivAt_q p' t)
  refine K.vfn_ext ?_
  filter_upwards [D.vfn_crLvl h p k, D'.vfn_crLvl h p' k] with y a1 a2 hy
  rw [a1 hy, a2 hy]
  simp only [CRData.expr, e1, e2, e3]

/-- **The filled section depends only on the gluing parameter and on the coefficients.** -/
theorem fillLvl_congr {N' : NeckData P' (Option ι) κ} {Dx' Dy' : CRData P' ι} {c : P} {c' : P'} (ha : N.a c = N'.a c') (x1 : ∀ u, Dx.J (c, u) = Dx'.J (c', u)) (x2 : ∀ t, Dx.q (c, t) = Dx'.q (c', t))
    (y1 : ∀ u, Dy.J (c, u) = Dy'.J (c', u)) (y2 : ∀ t, Dy.q (c, t) = Dy'.q (c', t)) (a1 : ∀ j i t, N.Jx.B j i (c, t) = N'.Jx.B j i (c', t)) (a2 : ∀ j i t, N.Jy.B j i (c, t) = N'.Jy.B j i (c', t))
    (a3 : ∀ j i t, N.Sx.B j i (c, t) = N'.Sx.B j i (c', t)) (a4 : ∀ j i t, N.Sy.B j i (c, t) = N'.Sy.B j i (c', t)) (a5 : ∀ j i t, N.Xx.B j i (c, t) = N'.Xx.B j i (c', t)) (a6 : ∀ j i t, N.Xy.B j i (c, t) = N'.Xy.B j i (c', t))
    (a7 : ∀ j i t, N.Yx.B j i (c, t) = N'.Yx.B j i (c', t)) (a8 : ∀ j i t, N.Yy.B j i (c, t) = N'.Yy.B j i (c', t)) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fillLvl N Dx Dy hℓ δ h0 hmono hβ m c h = fillLvl N' Dx' Dy' hℓ δ h0 hmono hβ m c' h := by
  have hx : ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : (pairSc ℓ δ h0.le hmono κ) m), N.xOp hℓ δ h0.le hmono c m w = N'.xOp hℓ δ h0.le hmono c' m w := fun {ℓ} hℓ w =>
    congrArg₂ Prod.mk (lvl_congr (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) _ _ a5 m w.1) (lvl_congr (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) _ _ a6 m w.2)
  have hy : ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (w : (pairSc ℓ δ h0.le hmono (Option ι)) m), N.yOp hℓ δ h0.le hmono c m w = N'.yOp hℓ δ h0.le hmono c' m w := fun {ℓ} hℓ w =>
    congrArg₂ Prod.mk (lvl_congr (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) _ _ a7 m w.1) (lvl_congr (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) _ _ a8 m w.2)
  have hd : ∀ w : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, N.dOp hℓ δ h0.le hmono c m w = N'.dOp hℓ δ h0.le hmono c' m w := fun w => by
    have g1 := congrArg₂ (· + ·) (lvl_congr (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) _ _ a1 m (vecOp (dtOp (dpP hℓ δ h0.le hmono)) m w.1)) (lvl_congr (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) _ _ a3 m (vecOp (inOp (dpP hℓ δ h0.le hmono)) m w.1))
    have g2 := congrArg₂ (· + ·) (lvl_congr (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) _ _ a2 m (vecOp (dtOp (dpN hℓ δ h0.le hmono)) m w.2)) (lvl_congr (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) _ _ a4 m (vecOp (inOp (dpN hℓ δ h0.le hmono)) m w.2))
    exact congrArg₂ Prod.mk (congrArg (fun z => vecOp (dsOp (dpP hℓ δ h0.le hmono)) m w.1 + z) g1) (congrArg (fun z => vecOp (dsOp (dpN hℓ δ h0.le hmono)) m w.2 + z) g2)
  have hr : ∀ w : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, crPair Dx Dy hℓ δ h0 hmono m (c, w) = crPair Dx' Dy' hℓ δ h0 hmono m (c', w) := fun w => Prod.ext (crLvl_congr _ _ _ x1 x2 m w.1) (crLvl_congr _ _ _ y1 y2 m w.2)
  rw [fillLvl_eq_fillAt N Dx Dy hℓ δ h0 hmono hβ (b := c) rfl, fillLvl_eq_fillAt N' Dx' Dy' hℓ δ h0 hmono hβ (b := c') rfl]
  simp only [fillAt, projAt, dcAt, hx, hy, hd, hr, ha]

end Congr

end SFT.Filler
