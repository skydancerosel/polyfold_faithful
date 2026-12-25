import SFT.Filler.ShearFill
import SFT.Fredholm.UniformDerivative
import SFT.Fredholm.ConstantSummand

/-!
# The contraction estimate for the filled section after the shear

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28, §11 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11 (basic germs).

`𝐟` is the filled Cauchy–Riemann operator at a neck (`fillLvl`), `e` the direction of the decoration (`IsShearDir`), `Sh_θ` the shear of the second half, `χ = 1` for `s ≤ -L`.

* `HasUnif`: maps with a uniform derivative which depends on the parameters of the gluing only; `hasUnif_fillSh`: the section `𝐟'` after the shear is such a map.
* `tendsto_of_contracts`: the linear family in the estimate `Contracts` is determined by the maps, up to a family which tends to `0` in the norm.
* **`contracts_shear`**: if `𝐟(v, h₀ + ·)` has the estimate `Contracts` with a family `T_v` at `v = b₀`, then `Sh_{-θ} 𝐟(v + θe, Sh_θ(h₀ + ·))` has it with the same family `T_v`, for `(v, θ)` near `(b₀, 0)`.
* **`contracts_shear_vars`**: the same with `θ`, and with other parameters which occur in coefficients only, as variables; the family has in addition a strongly continuous family on these finitely many variables.
* `contracts_fillLvl`: the hypothesis for `b₀ = 0`, `a(0) = 0`, with the family `linFill`.
* `eventually_length_ge`: the condition on the length `R(a)` holds near the parameters with `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

/-! ## 1. Maps with a uniform derivative which depends on the gluing only -/

section Unif

variable {P : Type*} [TopologicalSpace P] {𝒬 : Type*} [TopologicalSpace 𝒬] {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **Maps `f_q` with a uniform derivative `L_{π(q)}` at `z₀`**, where `L` is strongly continuous at `π(q₀)`. -/
def HasUnif (π : 𝒬 → P) (f : 𝒬 → V → W) (q₀ : 𝒬) (z₀ : V) : Prop := ∃ L : P → V →L[ℝ] W, StrongAt L (π q₀) ∧ UnifDeriv f (fun q => L (π q)) q₀ z₀

namespace HasUnif

variable {π : 𝒬 → P} {f : 𝒬 → V → W} {g : 𝒬 → V → W'} {q₀ : 𝒬} {z₀ : V}

theorem param {φ : 𝒬 → W} (hφ : ContinuousAt φ q₀) : HasUnif π (fun q (_ : V) => φ q) q₀ z₀ :=
  ⟨fun _ => 0, StrongAt.const 0, ⟨fun ε hε => ⟨1, one_pos, Eventually.of_forall fun q k k' _ _ => by simpa using by positivity⟩, hφ.comp continuousAt_fst, ⟨0, Eventually.of_forall fun _ => by simp⟩⟩⟩

theorem lin (A : V →L[ℝ] W) : HasUnif π (fun _ z => A z) q₀ z₀ := ⟨fun _ => A, StrongAt.const A, UnifDeriv.clm (StrongAt.const A)⟩

theorem smooth (h : HasUnif π f q₀ z₀) {F : W → W'} (hF : ContDiff ℝ ∞ F) : HasUnif π (fun q z => F (f q z)) q₀ z₀ := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨fun b => (fderiv ℝ F (f q₀ z₀)).comp (L b), (StrongAt.const _).comp h1, h2.comp_smooth (hF.contDiffAt.hasStrictFDerivAt (by simp))⟩

theorem clm (h : HasUnif π f q₀ z₀) {T : P → W →L[ℝ] W'} (hT : StrongAt T (π q₀)) (hπ : ContinuousAt π q₀) : HasUnif π (fun q z => T (π q) (f q z)) q₀ z₀ := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨fun b => (T b).comp (L b), hT.comp h1, h2.comp_clm (hT.comap hπ rfl)⟩

theorem map (h : HasUnif π f q₀ z₀) (A : W →L[ℝ] W') : HasUnif π (fun q z => A (f q z)) q₀ z₀ := h.smooth A.contDiff

theorem add {f' : 𝒬 → V → W} (h : HasUnif π f q₀ z₀) (h' : HasUnif π f' q₀ z₀) : HasUnif π (fun q z => f q z + f' q z) q₀ z₀ := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h3, h4⟩ := h'
  exact ⟨fun b => L b + L' b, h1.add h3, h2.add h4⟩

theorem prodMk (h : HasUnif π f q₀ z₀) (h' : HasUnif π g q₀ z₀) : HasUnif π (fun q z => (f q z, g q z)) q₀ z₀ := by
  have h1 := (h.map (ContinuousLinearMap.inl ℝ W W')).add (h'.map (ContinuousLinearMap.inr ℝ W W'))
  have e : (fun q z => ContinuousLinearMap.inl ℝ W W' (f q z) + ContinuousLinearMap.inr ℝ W W' (g q z)) = fun q z => (f q z, g q z) := by funext q z; simp
  rwa [e] at h1

theorem smul (h : HasUnif π f q₀ z₀) (r : ℝ) : HasUnif π (fun q z => r • f q z) q₀ z₀ := h.map (r • ContinuousLinearMap.id ℝ W)

end HasUnif

/-- **The family is determined by the map**, up to a family which tends to `0` in the norm. -/
theorem tendsto_of_contracts {f : P → V → W} {L L' : P → V →L[ℝ] W} {p₀ : P} (h : Contracts f L p₀) (h' : Contracts f L' p₀) : Tendsto (fun p => ‖L' p - L p‖) (𝓝 p₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, h1⟩ := h (ε / 4) (by positivity)
  obtain ⟨r', hr', h2⟩ := h' (ε / 4) (by positivity)
  filter_upwards [h1, h2] with p a b
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_ball (ε := min r r') (C := ε / 2) (lt_min hr hr') (by positivity) fun x hx => ?_) (half_lt_self hε)
  rw [mem_ball_zero_iff] at hx
  have a1 := a x 0 (hx.trans_le (min_le_left _ _)) (by simpa using hr)
  have b1 := b x 0 (hx.trans_le (min_le_right _ _)) (by simpa using hr')
  rw [sub_zero] at a1 b1
  have e : (L' p - L p) x = (f p x - f p 0 - L p x) - (f p x - f p 0 - L' p x) := by rw [_root_.sub_apply]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add a1 b1).trans (le_of_eq (by ring)))

theorem contracts_congr {f g : P → V → W} {L : P → V →L[ℝ] W} {p₀ : P} (h : Contracts f L p₀) (e : ∀ᶠ p in 𝓝 p₀, f p = g p) : Contracts g L p₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := h ε hε
  exact ⟨r, hr, (h1.and e).mono fun p hp => hp.2 ▸ hp.1⟩

end Unif

section Main

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {χ : ℝ → ℝ} {m : ℕ} (F : ShearFns ℓ δ h0.le hmono χ m) (F' : ShearFns (ℓ + 1) δ h0.le hmono χ m) (e : P)

/-- The first half of a pair. -/
def pFst {ℓ : ℕ} {κ' : Type} [Fintype κ'] : (pairSc ℓ δ h0.le hmono κ') m →L[ℝ] (vecSc κ' (scHalfPosOff ℓ δ h0.le hmono)) m := ContinuousLinearMap.fst ℝ _ _
/-- The second half of a pair. -/
def pSnd {ℓ : ℕ} {κ' : Type} [Fintype κ'] : (pairSc ℓ δ h0.le hmono κ') m →L[ℝ] (vecSc κ' (scHalfNegOff ℓ δ h0.le hmono)) m := ContinuousLinearMap.snd ℝ _ _

/-- Pairs of `C^∞` maps. -/
lemma contDiff_pair {ℓ : ℕ} {κ' : Type} [Fintype κ'] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → (vecSc κ' (scHalfPosOff ℓ δ h0.le hmono)) m} {g : X → (vecSc κ' (scHalfNegOff ℓ δ h0.le hmono)) m} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => ((f x, g x) : (pairSc ℓ δ h0.le hmono κ') m) := hf.prodMk hg

/-- The maps `x ↦ G(c, h^x)` and `x ↦ G(c, h^y)`. -/
lemma contDiff_on_fst {ℓ : ℕ} {κ' : Type} [Fintype κ'] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : P × (vecSc κ' (scHalfPosOff ℓ δ h0.le hmono)) m → W} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc ℓ δ h0.le hmono κ') m => G (x.1.1, pFst δ h0 hmono x.2) :=
  hG.comp ((contDiff_fst.comp contDiff_fst).prodMk ((pFst δ h0 hmono).contDiff.comp contDiff_snd))
@[inherit_doc contDiff_on_fst]
lemma contDiff_on_snd {ℓ : ℕ} {κ' : Type} [Fintype κ'] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : (P × ℝ) × (vecSc κ' (scHalfNegOff ℓ δ h0.le hmono)) m → W} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc ℓ δ h0.le hmono κ') m => G (x.1, pSnd δ h0 hmono x.2) :=
  hG.comp (contDiff_fst.prodMk ((pSnd δ h0 hmono).contDiff.comp contDiff_snd))

lemma contDiff_xSh {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (F : ShearFns ℓ δ h0.le hmono χ m) : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc ℓ δ h0.le hmono κ) m => xSh N δ h0 hmono e hℓ F x.1 x.2 :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (N.Xx.contDiff_lvl (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) m)) (contDiff_on_snd δ h0 hmono (contDiff_shMul hℓ F e N.Xy))

lemma contDiff_yOp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc ℓ δ h0.le hmono (Option ι)) m => N.yOp hℓ δ h0.le hmono x.1.1 m x.2 :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (N.Yx.contDiff_lvl (SFT.Orbit.modP ℓ δ h0.le hmono) (NeckData.two_le_P δ h0.le hmono hℓ) m))
    (contDiff_on_snd δ h0 hmono ((N.Yy.contDiff_lvl (SFT.Orbit.modN ℓ δ h0.le hmono) (NeckData.two_le_N δ h0.le hmono hℓ) m).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))

lemma contDiff_crSh : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => ((Dx.crLvl (dpP hℓ δ h0.le hmono) m (x.1.1, x.2.1), shCr hℓ F F' e Dy (x.1, x.2.2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (Dx.contDiff_crLvl (dpP hℓ δ h0.le hmono) m)) (contDiff_on_snd δ h0 hmono (contDiff_shCr hℓ F F' e Dy))

lemma contDiff_lvl_comp {ι' : Type} [Fintype ι'] {I : Set ℝ} {E G : ScBanach} {M : SobModel I E} {K : SobModel I G} (h : DerivPair M K) (J : LoopMat P ι' ι') (m : ℕ) (T : E m →L[ℝ] G m) (j : ι') : ContDiff ℝ ∞ fun x : P × (ι' → E m) => J.lvl K h.two_le x.1 m (fun i => T (x.2 i)) j := by
  have h1 : ContDiff ℝ ∞ fun x : P × (ι' → E m) => ((x.1, fun i => T (x.2 i)) : P × (ι' → G m)) :=
    contDiff_fst.prodMk (contDiff_pi.2 fun i => T.contDiff.comp ((contDiff_apply ℝ (E m) i).comp contDiff_snd))
  exact (K.contDiff_comp (J.nem j) (h.two_le m)).comp h1

/-- `(p, h) ↦ (∂_s + J(p, t) ∂_t + S(p, t)) h` is `C^∞` on every level. -/
lemma contDiff_dbar {ι' : Type} [Fintype ι'] {I : Set ℝ} {E G : ScBanach} {M : SobModel I E} {K : SobModel I G} (h : DerivPair M K) (J S : LoopMat P ι' ι') (m : ℕ) : ContDiff ℝ ∞ fun x : P × (ι' → E m) => dbarOp h J S x.1 m x.2 :=
  contDiff_pi.2 fun i => ((h.ds m).contDiff.comp ((contDiff_apply ℝ (E m) i).comp contDiff_snd)).add ((contDiff_lvl_comp h J m (h.dt m) i).add (contDiff_lvl_comp h S m (h.incl m) i))

lemma contDiff_dSh : ContDiff ℝ ∞ fun x : (P × ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m =>
    ((dbarOp (dpP hℓ δ h0.le hmono) N.Jx N.Sx x.1.1 m x.2.1, shDbar hℓ F F' e N.Jy N.Sy (x.1, x.2.2)) : (pairSc ℓ δ h0.le hmono (Option ι)) m) :=
  contDiff_pair δ h0 hmono (contDiff_on_fst δ h0 hmono (contDiff_dbar (dpP hℓ δ h0.le hmono) N.Jx N.Sx m)) (contDiff_on_snd δ h0 hmono (contDiff_shDbar hℓ F F' e N.Jy N.Sy))

variable {𝒬 : Type*} [TopologicalSpace 𝒬] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {π : 𝒬 → P} {q₀ : 𝒬} {z₀ : V}

/-- **The filled section after the shear has a uniform derivative** which depends on the gluing only. -/
theorem hasUnif_fillSh (hπ : ContinuousAt π q₀) (hD : π q₀ ∈ N.D) {c : 𝒬 → V → P × ℝ} (hc : HasUnif π c q₀ z₀) {h : 𝒬 → V → (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} (hh : HasUnif π h q₀ z₀) :
    HasUnif π (fun q z => fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e (π q) (c q z) (h q z)) q₀ z₀ := by
  have hB : N.D ∈ 𝓝 (π q₀) := N.isOpen_D.mem_nhds hD
  have s1 : StrongAt (fun b => rhoOp (ℓ + 1) δ h0.le hmono (ι := Option ι) hβ (N.a b) m) (π q₀) := StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rhoOp (ℓ + 1) δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  have s2 : StrongAt (fun b => rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ (N.a b) m) (π q₀) := StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  have s3 : StrongAt (fun b => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a b) m) (π q₀) :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m)
  have s4 : StrongAt (fun b => ctOp ℓ δ h0.le hmono (ι := Option ι) (isStep_deriv hβ) (N.a b) m) (π q₀) := StrongAt.of_continuousOn hB ((N.isScFam_a le_rfl (isScFam_ctOp ℓ δ h0.le hmono (ι := Option ι) (isStep_deriv hβ) (by norm_num) 0)).famC m)
  have s5 : StrongAt (fun b => rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_F3 hβ) (ℓ + 1) (by omega) (N.a b) m) (π q₀) :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_F3 hβ) (ℓ + 1) (by omega) h0 0)).famC m)
  have s6 : StrongAt (fun b => rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_deriv hβ) ℓ (by omega) (N.a b) m) (π q₀) :=
    StrongAt.of_continuousOn hB ((N.isScFam_a (by norm_num) (isScFam_rkOp (ℓ + 1) δ h0.le hmono (κ := κ) (isStep_deriv hβ) ℓ (by omega) h0 0)).famC m)
  have g0 := hc.prodMk hh
  have gy := g0.smooth (contDiff_yOp N δ h0 hmono (ℓ := ℓ + 1) (by omega))
  have g1 : HasUnif π (fun q z => projSh N hℓ δ h0 hmono hβ F' e (π q) (c q z) (h q z)) q₀ z₀ :=
    (hh.clm s1 hπ).add ((((hc.prodMk (gy.clm s5 hπ)).smooth (contDiff_xSh N δ h0 hmono e (by omega) F'))).smul (-(1 / 2)))
  have g2 := g1.clm s3 hπ
  have g3 : HasUnif π (fun q z => dcSh N hℓ δ h0 hmono hβ F F' e (π q) (c q z) (h q z)) q₀ z₀ :=
    (g0.smooth (contDiff_dSh N hℓ δ h0 hmono F F' e)).add ((((hh.map (NeckData.inPair hℓ δ h0.le hmono m)).clm s4 hπ).add (((hc.prodMk (gy.clm s6 hπ)).smooth (contDiff_xSh N δ h0 hmono e hℓ F)).smul (-1))).map (NeckData.sgnOp δ h0.le hmono m))
  exact (((hc.prodMk g2).smooth (contDiff_crSh Dx Dy hℓ δ h0 hmono F F' e)).clm s2 hπ).add (g3.add ((g3.clm s2 hπ).smul (-1)))

/-- `R(a)` tends to `∞` for `a → 0`. -/
theorem eventually_length_ge {b₀ : P} (hD : b₀ ∈ N.D) (ha : N.a b₀ = 0) (L : ℝ) : ∀ᶠ b in 𝓝 b₀, N.a b ≠ 0 → L ≤ glLength (N.a b) / 2 - 3 := by
  have h1 : Tendsto expProfile (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero)
  have h2 := h1.eventually_ge_atTop (2 * (L + 3))
  rw [eventually_nhdsWithin_iff] at h2
  have h3 : Tendsto (fun b => ‖N.a b‖) (𝓝 b₀) (𝓝 0) := by
    have h4 := ((N.smooth_a.continuousOn.continuousAt (N.isOpen_D.mem_nhds hD)).norm).tendsto
    rwa [ha, norm_zero] at h4
  filter_upwards [h3.eventually h2] with b h4 h5
  have h6 : 2 * (L + 3) ≤ glLength (N.a b) := h4 (norm_pos_iff.2 h5)
  linarith

section Final

variable {N Dx Dy δ h0 hmono e} (he : IsShearDir N Dx Dy e) (hχ : IsShearProfile χ) {L : ℝ} (hL : ∀ s ≤ -L, χ s = 1) {b₀ : P} (hD : b₀ ∈ N.D) (hlong : ∀ᶠ b in 𝓝 b₀, N.a b ≠ 0 → L ≤ glLength (N.a b) / 2 - 3)
  {T : P → (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m} {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m}

include he hχ hL hD hlong

/-- The section after the shear, for the parameters near `b₀` and all `θ`. -/
lemma eventually_fillSh : ∀ᶠ b in 𝓝 b₀, ∀ (c : P), N.a c = N.a b → ∀ (θ : ℝ) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m),
    pairShear ℓ δ h0.le hmono (Option ι) χ (-θ) m (fillLvl N Dx Dy hℓ δ h0 hmono hβ m (c + θ • e) (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ θ m h)) = fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e b (c, θ) h := by
  filter_upwards [N.isOpen_D.mem_nhds hD, hlong] with b h1 h2 c hc θ h
  rw [shear_fillSh (F := F) (F' := F') hℓ hβ he hχ hc (N.small b h1) (fun ha s hs => hL s (hs.trans (neg_le_neg (h2 ha)))) θ h, ← pairShear_add _ hχ, neg_add_cancel, pairShear_zero _ hχ]

lemma eventually_fillSh_zero : ∀ᶠ b in 𝓝 b₀, ∀ h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, fillLvl N Dx Dy hℓ δ h0 hmono hβ m b h = fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e b (b, 0) h := by
  filter_upwards [eventually_fillSh hℓ hβ F F' he hχ hL hD hlong] with b h1 h
  have h2 := h1 b rfl 0 h
  rw [neg_zero, pairShear_zero _ hχ, pairShear_zero _ hχ, zero_smul, add_zero] at h2
  exact h2

/-- **The filled section after the shear has the estimate with the family `𝓛_v` of `ϑ = ϑ₀`**: if `𝐟(v, h₀ + ·)` has the estimate `Contracts` with a family `T_v` at `v = b₀`, then `Sh_{-θ} 𝐟(v + θe, Sh_θ (h₀ + ·))` has it with
the family `T_v`, which does not depend on `θ`, for `(v, θ)` near `(b₀, 0)`. -/
theorem contracts_shear (hT : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) T b₀) :
    Contracts (fun (q : P × ℝ) k => pairShear ℓ δ h0.le hmono (Option ι) χ (-q.2) m (fillLvl N Dx Dy hℓ δ h0 hmono hβ m (q.1 + q.2 • e) (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ q.2 m (h₀ + k)))) (fun q => T q.1) (b₀, 0) := by
  obtain ⟨F⟩ := nonempty_shearFns ℓ δ h0.le hmono hχ hL m
  obtain ⟨F'⟩ := nonempty_shearFns (ℓ + 1) δ h0.le hmono hχ hL m
  obtain ⟨T', _, h1⟩ := hasUnif_fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e (𝒬 := P × ℝ) (π := Prod.fst) (q₀ := (b₀, 0)) (z₀ := h₀) continuousAt_fst hD (c := fun q _ => q) (HasUnif.param continuousAt_id)
    (h := fun _ z => z) (HasUnif.lin (ContinuousLinearMap.id ℝ _))
  have h2 : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) T' b₀ := by
    refine contracts_congr (h1.contracts.comap (g := fun b : P => (b, (0 : ℝ))) (q₀ := b₀) (Continuous.prodMk_left (0 : ℝ)).continuousAt) ?_
    filter_upwards [eventually_fillSh_zero hℓ hβ F F' he hχ hL hD hlong] with b h3
    exact funext fun k => (h3 (h₀ + k)).symm
  have h3 : Contracts (fun (q : P × ℝ) k => fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e q.1 q (h₀ + k)) (fun q => T q.1) (b₀, 0) := h1.contracts.perturb ((tendsto_of_contracts h2 hT).comp (continuousAt_fst (p := (b₀, (0 : ℝ)))))
  refine contracts_congr h3 ?_
  filter_upwards [(continuousAt_fst (p := (b₀, (0 : ℝ)))).eventually (eventually_fillSh hℓ hβ F F' he hχ hL hD hlong)] with q h4
  exact funext fun k => (h4 q.1 rfl q.2 (h₀ + k)).symm

/-- **The same with `θ`, and with parameters `w ∈ C` which do not change the gluing, as variables**: `a(b + j w) = a(b)`, as for the phase `m` at a periodic orbit.  The family is `(w, θ, k) ↦ K_b(w, θ) + T_b k` with a strongly
continuous family `K` on the finitely many variables. -/
theorem contracts_shear_vars {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (j : C →L[ℝ] P) (hj : ∀ b w, N.a (b + j w) = N.a b) (hT : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) T b₀) :
    ∃ K : P → (C × ℝ) →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m, StrongAt K b₀ ∧
      Contracts (fun b (x : (C × ℝ) × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) => pairShear ℓ δ h0.le hmono (Option ι) χ (-x.1.2) m
        (fillLvl N Dx Dy hℓ δ h0 hmono hβ m (b + j x.1.1 + x.1.2 • e) (pairShear (ℓ + 1) δ h0.le hmono (Option ι) χ x.1.2 m (h₀ + x.2)))) (fun b => (K b).coprod (T b)) b₀ := by
  obtain ⟨F⟩ := nonempty_shearFns ℓ δ h0.le hmono hχ hL m
  obtain ⟨F'⟩ := nonempty_shearFns (ℓ + 1) δ h0.le hmono hχ hL m
  let X := (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m
  let A₁ : ((C × ℝ) × X) →L[ℝ] C × ℝ := ContinuousLinearMap.fst ℝ (C × ℝ) X
  have hc : HasUnif (id : P → P) (fun b (z : (C × ℝ) × X) => (b + j z.1.1, z.1.2)) b₀ ((0, 0), h₀) :=
    ((HasUnif.param continuousAt_id).add (HasUnif.lin (j.comp ((ContinuousLinearMap.fst ℝ C ℝ).comp A₁)))).prodMk (HasUnif.lin ((ContinuousLinearMap.snd ℝ C ℝ).comp A₁))
  obtain ⟨T', h0', h1⟩ := hasUnif_fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e (𝒬 := P) (π := id) (q₀ := b₀) (z₀ := (((0 : C), (0 : ℝ)), h₀)) continuousAt_id hD hc
    (h := fun _ z => z.2) (HasUnif.lin (ContinuousLinearMap.snd ℝ (C × ℝ) X))
  have h1' : Contracts (fun b (x : (C × ℝ) × X) => fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e b (b + j x.1.1, x.1.2) (h₀ + x.2)) T' b₀ := by
    refine contracts_congr h1.contracts (Eventually.of_forall fun b => funext fun x => ?_)
    simp only [Prod.fst_add, Prod.snd_add, zero_add, id]
  have h2 : Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b (h₀ + k)) (fun b => (T' b).comp (ContinuousLinearMap.inr ℝ (C × ℝ) X)) b₀ := by
    refine contracts_congr (h1'.comp (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.inr ℝ (C × ℝ) X)) ?_
    filter_upwards [eventually_fillSh_zero hℓ hβ F F' he hχ hL hD hlong] with b h3
    refine funext fun k => ((h3 (h₀ + k)).trans ?_).symm
    simp
  have h4 := tendsto_of_contracts h2 hT
  refine ⟨fun b => (T' b).comp (ContinuousLinearMap.inl ℝ (C × ℝ) X), h0'.comp (StrongAt.const _), ?_⟩
  have h5 : Contracts (fun b (x : (C × ℝ) × X) => fillSh N Dx Dy hℓ δ h0 hmono hβ F F' e b (b + j x.1.1, x.1.2) (h₀ + x.2)) (fun b => ((T' b).comp (ContinuousLinearMap.inl ℝ (C × ℝ) X)).coprod (T b)) b₀ := by
    refine h1'.perturb (squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) h4)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have e1 : (((T' b).comp (ContinuousLinearMap.inl ℝ (C × ℝ) X)).coprod (T b) - T' b) x = (T b - (T' b).comp (ContinuousLinearMap.inr ℝ (C × ℝ) X)) x.2 := by
      have e2 : T' b x = T' b (x.1, 0) + T' b (0, x.2) := by rw [← map_add]; simp
      rw [_root_.sub_apply, _root_.sub_apply, e2]
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      abel
    rw [e1]
    exact ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))
  refine contracts_congr h5 ?_
  filter_upwards [eventually_fillSh hℓ hβ F F' he hχ hL hD hlong] with b h6
  exact funext fun x => (h6 (b + j x.1.1) (hj b x.1.1) x.1.2 (h₀ + x.2)).symm

end Final

/-- **The estimate at a parameter with `a = 0`** (`fill_contraction`, on the level `m`): the family is `linFill`. -/
theorem contracts_fillLvl {k₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, k₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (hD : (0 : P) ∈ N.D) (ha : N.a 0 = 0) (m : ℕ) :
    Contracts (fun b k => fillLvl N Dx Dy hℓ δ h0 hmono hβ m b ((hh m).choose + k)) (fun b => linFill N Dx Dy hℓ δ h0 hmono hβ hh b m) 0 := fun ε hε => by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  let T : P → ScOperator X X := fun v => (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v)).comp (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v)
  let ρ : P → ScOperator Y Y := fun v => rhoOp ℓ δ h0.le hmono hβ (N.a v)
  have hT := (isScFam_cutProj N hℓ δ h0 hmono hβ 0).famC m
  have hρ := (N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m
  obtain ⟨r, hr, h2⟩ := contraction_aux (contDiff_crPair Dx Dy hℓ δ h0 hmono m) (N.isOpen_D.mem_nhds hD) (T := fun v => T v m) hT (ρ := fun v => ρ v m) hρ (hh m).choose hε
  have hT0 : T 0 m (hh m).choose = (hh m).choose := by
    change gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 m _) = _
    rw [N.projOp_of_zero _ hβ ha, ha, gluCut_zero]
  refine ⟨r, hr, eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun v hv k k' hk hk' => ?_⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (h2 v (mem_ball_zero_iff.1 hv) k k' hk hk')
  have hL : linFill N Dx Dy hℓ δ h0 hmono hβ hh v m (k - k') = ρ v m (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (0, T 0 m (hh m).choose) (0, T v m (k - k'))) +
      N.fillOp hℓ δ h0.le hmono hβ v m (k - k') := by rw [hT0]; rfl
  have key : ∀ j : X m, fillLvl N Dx Dy hℓ δ h0 hmono hβ m v ((hh m).choose + j) = ρ v m (crPair Dx Dy hℓ δ h0 hmono m (v, T v m ((hh m).choose + j))) + N.fillOp hℓ δ h0.le hmono hβ v m ((hh m).choose + j) := fun j => rfl
  beta_reduce
  rw [hL, key k, key k']
  simp only [map_add, map_sub]
  abel

end Main

end SFT.Filler
