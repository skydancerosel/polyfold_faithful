import SFT.Orbit.SmoothFamily
import SFT.Orbit.OrbitSpaceManifold
import GWMemoir.NeckModelsSolve
import Polyfold.Chapter6.SmoothFiniteDimRanges

/-!
# Exponential terms at an interface

Blueprint for the stable buildings, Lemma 12.3.  A change of the holomorphic polar coordinates at a
nodal pair or at a periodic orbit, for a finite-dimensional family of domains, produces on the glued
neck functions of `Z = e^{-2π(s+it)}` and `ζ = c/Z`, `c = e^{-2π(R+iϑ)}`, i.e. of the two coordinates
of the neck `Z ζ = c`.  Here `a = |a| e^{-2πiϑ}` is the gluing parameter and `R = φ(|a|)`, which is not
smooth in `a` in the coordinates of the neck; the statement is that nevertheless the terms are smooth
functions of `(θ, a)`, at `a = 0` as well.

Let `F(θ, t, Z, ζ)` be smooth, `1`-periodic in `t`, for `θ` in an open set `O` of a finite-dimensional
space and `(Z, ζ)` in a neighbourhood of the product of the closed unit discs, with
`F(θ, t, 0, 0) = 0`.  Put

`T(θ, a)(s, t) = β(s - R/2 - 2) F(θ, t, Z, c/Z)`  on `ℝ⁺ × S¹` for `a ≠ 0`,  `T(θ, 0)(s, t) = F(θ, t, Z, 0)`.

* **`exists_expTerm_pos`**: `(θ, a) ↦ T(θ, a)`, `|a| < 1/4`, is sc-smooth into the scale
  `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)`, and of class `C^∞` into every level, for all `ℓ ≥ 2` and all strictly increasing
  sequences `0 ≤ δ₀ < δ₁ < ⋯ < 2π`.  Since the source is finite-dimensional, `C^∞` into every level is the
  ssc-smoothness of the source.
* **`exists_expTerm_neg`**: the same at the lower end, on `ℝ⁻ × S¹`, for
  `β(-s' - R/2 - 2) F(θ, t', Ẑ, c/Ẑ)`, `Ẑ = e^{2π(s'+it')}`.

A single space `H^{k,δ}`, `k ≥ 2`, `0 ≤ δ < 2π`, is the level `0` for `ℓ = k`, `δ₀ = δ`.

**Proof.** No derivative of `R` is estimated here.  The functions `Z` on `ℝ⁺ × S¹` and `Ẑ` on `ℝ⁻ × S¹`
are smooth points of the scales, since `δ_m < 2π` (`exists_expPos`, `exists_expNeg`), and
`c/Z = Ẑ(s - R, t - ϑ)`.  So `ζ` times a cut-off is a value of the operator `cutPN` of (M5) at a fixed
smooth point, and is sc-smooth in `a`.  Then the theorem on composition with parameters and the
operator `cutPP` of (M4) are applied.

The formulas `fnP_cutPP`, `fnN_cutNN`, `fnP_cutPN`, `fnN_cutNP` for the continuous representatives of
the four families of cut-off terms are proved first.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open SFT.Orbit (SobModel composition_restr_open)

/-! ## 1. The values of the four families of cut-off terms -/

section Values

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{ℓ+m,δ_m}(ℝ⁺ × S¹)` as a scale of Sobolev spaces. -/
abbrev mPos (ℓ : ℕ) : SobModel (Ioi 0) (scHalfPosOff ℓ δ h0 hmono) :=
  SobModel.restr ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi

/-- `H^{ℓ+m,δ_m}(ℝ⁻ × S¹)` as a scale of Sobolev spaces. -/
abbrev mNeg (ℓ : ℕ) : SobModel (Iio 0) (scHalfNegOff ℓ δ h0 hmono) :=
  SobModel.restr ℓ δ h0 hmono (Iio 0) measurableSet_Iio

/-- The continuous representative on `[0,∞) × S¹` of an element of level `m`. -/
abbrev fnP {m : ℕ} (w : (scHalfPosOff ℓ δ h0 hmono) m) : Ici (0 : ℝ) × S1 → ℝ :=
  fnC (Ici 0) (mPos δ h0 hmono ℓ) (m := m) (hℓ.trans (Nat.le_add_right ℓ m)) w

/-- The continuous representative on `(-∞,0] × S¹` of an element of level `m`. -/
abbrev fnN {m : ℕ} (w : (scHalfNegOff ℓ δ h0 hmono) m) : Iic (0 : ℝ) × S1 → ℝ :=
  fnC (Iic 0) (mNeg δ h0 hmono ℓ) (m := m) (hℓ.trans (Nat.le_add_right ℓ m)) w

variable {δ h0 hmono}

lemma fnP_mk {m : ℕ} (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : Ici (0 : ℝ) × S1) :
    fnP hℓ δ h0 hmono (qPo ℓ δ h0 hmono m u) p =
      repC (hℓ.trans (Nat.le_add_right ℓ m)) u (p.1, p.2) :=
  congrFun (fnC_π (mPos δ h0 hmono ℓ) halfPos (hℓ.trans (Nat.le_add_right ℓ m)) u) p

lemma fnN_mk {m : ℕ} (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : Iic (0 : ℝ) × S1) :
    fnN hℓ δ h0 hmono (qNo ℓ δ h0 hmono m u) p =
      repC (hℓ.trans (Nat.le_add_right ℓ m)) u (p.1, p.2) :=
  congrFun (fnC_π (mNeg δ h0 hmono ℓ) halfNeg (hℓ.trans (Nat.le_add_right ℓ m)) u) p

variable {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) {m : ℕ}

/-- `(f(s - R/2) h)(s, t)`, `a ≠ 0`. -/
theorem fnP_cutPP {a : ℂ} (ha : a ≠ 0) (w : (scHalfPosOff ℓ δ h0 hmono) m) (p : Ici (0 : ℝ) × S1) :
    fnP hℓ δ h0 hmono (cutPP ℓ δ h0 hmono hf a m w) p =
      f (p.1 - glLength a / 2) * fnP hℓ δ h0 hmono w p := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
  refine (congrArg (fun w => fnP hℓ δ h0 hmono w p) (cutPP_mk hf ha m u)).trans ?_
  exact (fnP_mk hℓ _ p).trans ((repC_mulHL _ _ _ _).trans
    (congrArg (f (p.1 - glLength a / 2) * ·) (fnP_mk hℓ u p).symm))

/-- `(f(-s' - R/2) h)(s', t')`, `a ≠ 0`. -/
theorem fnN_cutNN {a : ℂ} (ha : a ≠ 0) (w : (scHalfNegOff ℓ δ h0 hmono) m) (p : Iic (0 : ℝ) × S1) :
    fnN hℓ δ h0 hmono (cutNN ℓ δ h0 hmono hf a m w) p =
      f (-p.1 - glLength a / 2) * fnN hℓ δ h0 hmono w p := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
  refine (congrArg (fun w => fnN hℓ δ h0 hmono w p) (cutNN_mk hf ha m u)).trans ?_
  exact (fnN_mk hℓ _ p).trans ((repC_mulHL _ _ _ _).trans
    (congrArg (f (-p.1 - glLength a / 2) * ·) (fnN_mk hℓ u p).symm))

/-- `f(s - R/2) h(s - R, t - ϑ)` for `0 ≤ s ≤ R`, `0 < |a| < stepRad N`. -/
theorem fnP_cutPN {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad N) (w : (scHalfNegOff ℓ δ h0 hmono) m)
    (p : Ici (0 : ℝ) × S1) (hp : (p.1 : ℝ) - glLength a ≤ 0) :
    fnP hℓ δ h0 hmono (cutPN ℓ δ h0 hmono hf a m w) p =
      f (p.1 - glLength a / 2) *
        fnN hℓ δ h0 hmono w (⟨p.1 - glLength a, hp⟩, p.2 - (glTwist a : S1)) := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
  refine (congrArg (fun w => fnP hℓ δ h0 hmono w p) (cutPN_mk hf ha ha' m u)).trans ?_
  refine (fnP_mk hℓ _ p).trans ((repC_mulHL _ _ _ _).trans (congrArg _ ?_))
  exact (repC_shH' _ _ _ _ _).trans (fnN_mk hℓ u (⟨p.1 - glLength a, hp⟩, p.2 - (glTwist a : S1))).symm

/-- `f(-s' - R/2) h(s' + R, t' + ϑ)` for `-R ≤ s' ≤ 0`, `0 < |a| < stepRad N`. -/
theorem fnN_cutNP {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad N) (w : (scHalfPosOff ℓ δ h0 hmono) m)
    (p : Iic (0 : ℝ) × S1) (hp : 0 ≤ (p.1 : ℝ) + glLength a) :
    fnN hℓ δ h0 hmono (cutNP ℓ δ h0 hmono hf a m w) p =
      f (-p.1 - glLength a / 2) *
        fnP hℓ δ h0 hmono w (⟨p.1 + glLength a, hp⟩, p.2 + (glTwist a : S1)) := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
  refine (congrArg (fun w => fnN hℓ δ h0 hmono w p) (cutNP_mk hf ha ha' m u)).trans ?_
  refine (fnN_mk hℓ _ p).trans ((repC_mulHL _ _ _ _).trans (congrArg _ ?_))
  refine (repC_shH' _ _ _ _ _).trans (Eq.trans ?_
    (fnP_mk hℓ u (⟨p.1 + glLength a, hp⟩, p.2 + (glTwist a : S1))).symm)
  simp only [sub_neg_eq_add, AddCircle.coe_neg]

end Values

/-! ## 2. Composition with parameters, for the continuous representatives -/

section Comp

variable {I J : Set ℝ} (hI : HalfSet I J) (hIm : MeasurableSet I) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι κ : Type} [Fintype ι] [Fintype κ]

include hI in
/-- `composition_restr_open` with the values at every point of `J × S¹`. -/
theorem exists_comp_fnC {O : Set P} (hO : IsOpen O) {Ψ : κ → P × ℝ × (ι → ℝ) → ℝ}
    (hs : ∀ j, ContDiffOn ℝ ∞ (Ψ j) (O ×ˢ univ))
    (hp : ∀ j, ∀ p ∈ O, ∀ t z, Ψ j (p, t + 1, z) = Ψ j (p, t, z))
    (hz : ∀ j, ∀ p ∈ O, ∀ t, Ψ j (p, t, 0) = 0) :
    ∃ N : ((ScBanach.const P).prod (vecSc ι (scRestrOff ℓ δ h0 hmono I hIm))) 0 →
        (vecSc κ (scRestrOff ℓ δ h0 hmono I hIm)) 0,
      IsScSmooth (famDom (vecSc ι (scRestrOff ℓ δ h0 hmono I hIm)) O) N ∧
      ∀ p ∈ O, ∀ (h : (vecSc ι (scRestrOff ℓ δ h0 hmono I hIm)) 0) (j : κ) (s : J) (t : ℝ),
        fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (N (p, h) j) (s, (t : S1)) =
          Ψ j (p, t, fun i =>
            fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (h i) (s, (t : S1))) := by
  obtain ⟨N, hN, -, hv⟩ := composition_restr_open (ℓ := ℓ) (δ := δ) (h0 := h0) (hmono := hmono)
    (I := I) (hI := hIm) hℓ hO hs hp hz
  set M := SobModel.restr ℓ δ h0 hmono I hIm with hM
  have e : famDom (vecSc ι (scRestrOff ℓ δ h0 hmono I hIm)) O = O ×ˢ univ :=
    Set.ext fun q => ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  refine ⟨N, by rw [e]; exact hN, fun p hpO h j => ?_⟩
  have hf0 : ContinuousOn (Ψ j) (O ×ˢ univ) := (hs j).continuousOn
  have hFc : Continuous fun x : J × S1 => Periodic.lift (f := fun t : ℝ => Ψ j (p, t, fun i =>
      fnC J M (m := 0) hℓ (h i) (x.1, (t : S1)))) (c := 1) (fun t =>
        (congrArg (fun y : S1 => Ψ j (p, t + 1, fun i => fnC J M (m := 0) hℓ (h i) (x.1, y)))
          (AddCircle.coe_add_period 1 t)).trans (hp j p hpO t _)) x.2 := by
    have hq : IsOpenQuotientMap (Prod.map (id : J → J) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]
    have hg : Continuous fun x : J × ℝ => ((p, x.2, fun i =>
        fnC J M (m := 0) hℓ (h i) (x.1, (x.2 : S1))) : P × ℝ × (ι → ℝ)) :=
      continuous_const.prodMk (continuous_snd.prodMk (continuous_pi fun i =>
        (continuous_restrC (J := J) (M.δ_nonneg 0) hℓ (M.lift (h i))).comp hq.continuous))
    exact hf0.comp_continuous hg fun x => ⟨hpO, mem_univ _⟩
  have key := hI.eq_of_ae (continuous_restrC (J := J) (M.δ_nonneg 0) hℓ (M.lift (N (p, h) j))) hFc (by
    have h2 : ∀ᵐ y ∂cyl, ∀ i, H.val (M.lift (m := 0) (h i)) y =
        repC (k := M.k 0) hℓ (M.lift (m := 0) (h i)) (y.1, (y.2 : S1)) :=
      ae_all_iff.2 fun i => repC_ae (k := M.k 0) hℓ _
    filter_upwards [hv p hpO h j, h2, repC_ae (k := M.k 0) hℓ (M.lift (m := 0) (N (p, h) j))]
      with y h1 h2 h6 hy
    refine h6.symm.trans ((h1 hy).trans ?_)
    exact congrArg (fun z => Ψ j (p, y.2, z)) (funext fun i => h2 i))
  intro s t
  exact congrFun key (s, (t : S1))

end Comp

/-! ## 3. The functions `Z` and `Ẑ` as smooth points -/

/-- `Ẑ(s', t') = e^{2π(s'+it')}`. -/
def expNeg (p : ℝ × ℝ) : ℂ := Complex.exp (2 * Real.pi * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))

lemma norm_expNeg (p : ℝ × ℝ) : ‖expNeg p‖ = Real.exp (2 * Real.pi * p.1) := by
  rw [expNeg, Complex.norm_exp]
  congr 1
  simp

lemma conj_expPolar (s t : ℝ) : (starRingEnd ℂ) (expPolar (-s, t)) = expNeg (s, t) := by
  simp only [expPolar, expNeg, ← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp

/-- `c/Z = Ẑ(s - R, t - ϑ)`, `c = e^{-2π(R+iϑ)}`. -/
lemma expNeg_sub (R ϑ s t : ℝ) :
    expNeg (s - R, t - ϑ) = expPolar (R, ϑ) / expPolar (s, t) := by
  simp only [expPolar, expNeg, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- `c/Ẑ = Z(s' + R, t' + ϑ)`. -/
lemma expPolar_add (R ϑ s t : ℝ) :
    expPolar (s + R, t + ϑ) = expPolar (R, ϑ) / expNeg (s, t) := by
  simp only [expPolar, expNeg, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

section Points

/-- A smooth function on `ℂ`, `1` for `|w| ≤ e^{-2π}` and `0` for `|w| ≥ 1`. -/
def discCut (w : ℂ) : ℝ := Real.smoothTransition ((1 - ‖w‖ ^ 2) / (1 - Real.exp (-2 * Real.pi) ^ 2))

lemma discCut_den : 0 < 1 - Real.exp (-2 * Real.pi) ^ 2 := by
  have h : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  nlinarith [Real.exp_pos (-2 * Real.pi)]

lemma contDiff_discCut : ContDiff ℝ ∞ discCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

lemma discCut_one {w : ℂ} (h : ‖w‖ ≤ Real.exp (-2 * Real.pi)) : discCut w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div discCut_den]
  have := pow_le_pow_left₀ (norm_nonneg w) h 2
  linarith

lemma discCut_zero {w : ℂ} (h : 1 < ‖w‖) : discCut w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ discCut_den.le)
  nlinarith

/-- `w ↦ χ(w) L(e^{2π} w)` is in the neck class. -/
lemma neckCls_discCut (L : ℂ →L[ℝ] ℝ) :
    NeckCls 1 fun w => discCut w * L ((Real.exp (2 * Real.pi) : ℝ) • w) where
  smooth := contDiff_discCut.mul (L.contDiff.comp (contDiff_id.const_smul _))
  zero := by simp
  vanish w hw := by rw [discCut_zero hw, zero_mul]

/-- The representative of a function of the class `SmoothW`. -/
lemma repC_mkH {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) {g : ℝ × ℝ → ℝ} (hg : SmoothW d g) (s t : ℝ) :
    repC hk (mkH k hd hg) (s, (t : S1)) = g (s, t) := by
  have hc : Continuous fun x : ℝ × S1 => Periodic.lift (f := fun t => g (x.1, t)) (c := 1)
      (fun t => hg.smPer.2 x.1 t) x.2 := by
    have h : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← h.continuous_comp_iff]
    exact hg.smPer.1.continuous
  exact congrFun (repC_eq hk _ hc (val_mkH hg)) (s, (t : S1))

/-- An element of `H^{k,d}(ℝ × S¹)`, `d < 2π`, which is `L(Z)` on `ℝ⁺ × S¹`. -/
lemma exists_repC_pos (L : ℂ →L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (hd' : d < 2 * Real.pi) :
    ∃ u : H k hd, ∀ s t : ℝ, 0 ≤ s → repC hk u (s, (t : S1)) = L (expPolar (s, t)) := by
  refine ⟨shH (-1) 0 (mkH k hd ((neckCls_discCut L).smoothW hd')), fun s t hs => ?_⟩
  rw [repC_shH']
  simp only [sub_neg_eq_add, AddCircle.coe_zero, sub_zero]
  rw [repC_mkH]
  simp only [comp_apply, ePol_zero_eq]
  rw [discCut_one, one_mul]
  · congr 1
    rw [Complex.real_smul, Complex.ofReal_exp, expPolar, expPolar, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [GWMemoir.norm_expPolar]
    refine Real.exp_le_exp.2 ?_
    simp only
    nlinarith [Real.pi_pos]

/-- An element of `H^{k,d}(ℝ × S¹)`, `d < 2π`, which is `L(Ẑ)` on `ℝ⁻ × S¹`. -/
lemma exists_repC_neg (L : ℂ →L[ℝ] ℝ) {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (hd' : d < 2 * Real.pi) :
    ∃ u : H k hd, ∀ s t : ℝ, s ≤ 0 → repC hk u (s, (t : S1)) = L (expNeg (s, t)) := by
  refine ⟨shH 1 0 (mkH k hd ((neckCls_discCut
    (L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))).smoothW hd').refl), fun s t hs => ?_⟩
  rw [repC_shH']
  simp only [AddCircle.coe_zero, sub_zero]
  rw [repC_mkH]
  simp only [comp_apply, ePol_zero_eq, reflS]
  rw [discCut_one, one_mul]
  · change L ((starRingEnd ℂ) _) = _
    rw [← conj_expPolar]
    congr 2
    rw [Complex.real_smul, Complex.ofReal_exp, expPolar, expPolar, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [GWMemoir.norm_expPolar]
    refine Real.exp_le_exp.2 ?_
    simp only
    nlinarith [Real.pi_pos]

variable {I J : Set ℝ} (hI : HalfSet I J) {E : ScBanach} (M : SobModel I E)

include hI in
/-- Representatives with the same values on all levels define a smooth point. -/
lemma mem_smooth_of_restrC (hk : ∀ m, 2 ≤ M.k m) (g : J × S1 → ℝ)
    (h : ∀ m, ∃ u : H (M.k m) (M.δ_nonneg m), restrC J (M.δ_nonneg m) (hk m) u = g) :
    ∃ z ∈ E.smooth, fnC J M (hk 0) z = g := by
  choose u hu using h
  refine ⟨M.π 0 (u 0), E.mem_smooth_iff.2 fun m => ⟨M.π m (u m), ?_⟩,
    (fnC_π M hI (hk 0) (u 0)).trans (hu 0)⟩
  exact (restrC_eq_iff M hI (hk m) (hk 0) (u m) (u 0)).1 ((hu m).trans (hu 0).symm)

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hδ : ∀ m, δ m < 2 * Real.pi)
include hδ

/-- **`L(Z)`, `Z = e^{-2π(s+it)}`, is a smooth point of the scale on `ℝ⁺ × S¹`** if all `δ_m < 2π`. -/
theorem exists_expPos (L : ℂ →L[ℝ] ℝ) : ∃ z ∈ (scHalfPosOff ℓ δ h0 hmono).smooth,
    ∀ (s : Ici (0 : ℝ)) (t : ℝ), fnP hℓ δ h0 hmono (m := 0) z (s, (t : S1)) = L (expPolar (s, t)) := by
  have hk : ∀ m, 2 ≤ (mPos δ h0 hmono ℓ).k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
  have hu := fun m => exists_repC_pos L (hk m) ((mPos δ h0 hmono ℓ).δ_nonneg m) (hδ m)
  choose u hu using hu
  have e : ∀ m, restrC (Ici 0) ((mPos δ h0 hmono ℓ).δ_nonneg m) (hk m) (u m) =
      restrC (Ici 0) ((mPos δ h0 hmono ℓ).δ_nonneg 0) (hk 0) (u 0) := fun m => by
    funext ⟨s, x⟩
    obtain ⟨t, rfl⟩ := coeCircle_surj x
    exact (hu m s t s.2).trans (hu 0 s t s.2).symm
  obtain ⟨z, hz, hv⟩ := mem_smooth_of_restrC halfPos (mPos δ h0 hmono ℓ) hk _ fun m => ⟨u m, e m⟩
  exact ⟨z, hz, fun s t => (congrFun hv (s, (t : S1))).trans (hu 0 s t s.2)⟩

/-- **`L(Ẑ)`, `Ẑ = e^{2π(s'+it')}`, is a smooth point of the scale on `ℝ⁻ × S¹`** if all `δ_m < 2π`. -/
theorem exists_expNeg (L : ℂ →L[ℝ] ℝ) : ∃ z ∈ (scHalfNegOff ℓ δ h0 hmono).smooth,
    ∀ (s : Iic (0 : ℝ)) (t : ℝ), fnN hℓ δ h0 hmono (m := 0) z (s, (t : S1)) = L (expNeg (s, t)) := by
  have hk : ∀ m, 2 ≤ (mNeg δ h0 hmono ℓ).k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
  have hu := fun m => exists_repC_neg L (hk m) ((mNeg δ h0 hmono ℓ).δ_nonneg m) (hδ m)
  choose u hu using hu
  have e : ∀ m, restrC (Iic 0) ((mNeg δ h0 hmono ℓ).δ_nonneg m) (hk m) (u m) =
      restrC (Iic 0) ((mNeg δ h0 hmono ℓ).δ_nonneg 0) (hk 0) (u 0) := fun m => by
    funext ⟨s, x⟩
    obtain ⟨t, rfl⟩ := coeCircle_surj x
    exact (hu m s t s.2).trans (hu 0 s t s.2).symm
  obtain ⟨z, hz, hv⟩ := mem_smooth_of_restrC halfNeg (mNeg δ h0 hmono ℓ) hk _ fun m => ⟨u m, e m⟩
  exact ⟨z, hz, fun s t => (congrFun hv (s, (t : S1))).trans (hu 0 s t s.2)⟩

end Points

/-! ## 4. The exponential terms -/

section Terms

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {κ : Type} [Fintype κ]

/-- The product of the closed unit discs, the values of `(Z, ζ)` on the neck. -/
def biDisc : Set (ℂ × ℂ) := {q | ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1}

/-- **The functions `F(θ, t, Z, ζ)` of Lemma 12.3**: smooth for `θ ∈ O` and `(Z, ζ)` in the open set
`V`, which contains the product of the closed unit discs, `1`-periodic in `t`, and `0` for
`Z = ζ = 0`. -/
structure IsExpSymbol (O : Set P) (V : Set (ℂ × ℂ)) (F : P × ℝ × ℂ × ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F {q | q.1 ∈ O ∧ q.2.2 ∈ V}
  periodic : ∀ θ ∈ O, ∀ t, ∀ q ∈ V, F (θ, t + 1, q) = F (θ, t, q)
  zero : ∀ θ ∈ O, ∀ t, F (θ, t, 0, 0) = 0

/-- The functions of the lemma, extended to all `(Z, ζ)` by a cut-off. -/
lemma IsExpSymbol.exists_extension {O : Set P} {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hVD : biDisc ⊆ V)
    {F : P × ℝ × ℂ × ℂ → ℝ} (hF : IsExpSymbol O V F) :
    ∃ G, IsExpSymbol O univ G ∧ ∀ θ t, ∀ q ∈ biDisc, G (θ, t, q) = F (θ, t, q) := by
  have hc : IsClosed biDisc :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ × ℂ)
    hV.isClosed_compl hc (disjoint_compl_left_iff_subset.2 hVD)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχ0 : ∀ q ∉ V, ∀ᶠ q' in 𝓝 q, χ q' = 0 := fun q hq =>
    (eventually_nhdsSet_iff_forall.1 h0) q hq
  refine ⟨fun x => χ x.2.2 * F x, ⟨?_, ?_, ?_⟩, fun θ t q hq => ?_⟩
  · intro x hx
    by_cases hq : x.2.2 ∈ V
    · have hopen : {q : P × ℝ × ℂ × ℂ | q.2.2 ∈ V} ∈ 𝓝 x :=
        (hV.preimage (by fun_prop : Continuous fun q : P × ℝ × ℂ × ℂ => q.2.2)).mem_nhds hq
      have h2 : ContDiffWithinAt ℝ ∞ F ({q | q.1 ∈ O ∧ q.2.2 ∈ univ} ∩ {q | q.2.2 ∈ V}) x :=
        (hF.smooth x ⟨hx.1, hq⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩
      exact (hχ.comp (by fun_prop : ContDiff ℝ ∞ fun q : P × ℝ × ℂ × ℂ => q.2.2)).contDiffWithinAt.mul
        ((contDiffWithinAt_inter hopen).1 h2)
    · have h3 : ∀ᶠ y in 𝓝 x, χ y.2.2 * F y = 0 :=
        ((by fun_prop : Continuous fun q : P × ℝ × ℂ × ℂ => q.2.2).continuousAt.eventually
          (hχ0 _ hq)).mono fun y hy => by rw [hy, zero_mul]
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h3).contDiffWithinAt
  · intro θ hθ t q _
    by_cases hq : q ∈ V
    · exact congrArg (χ q * ·) (hF.periodic θ hθ t q hq)
    · have h : χ q = 0 := (hχ0 q hq).self_of_nhds
      simp only [h, zero_mul]
  · intro θ hθ t
    exact (congrArg (χ (0, 0) * ·) (hF.zero θ hθ t)).trans (mul_zero _)
  · have := (eventually_nhdsSet_iff_forall.1 h1 q hq).self_of_nhds
    simp only [this, one_mul]

/-- The real and the imaginary part. -/
def cmpL : Fin 2 → (ℂ →L[ℝ] ℝ) := ![Complex.reCLM, Complex.imCLM]

/-- The pair of complex numbers with given real and imaginary parts. -/
def pairC (z : Fin 2 ⊕ Fin 2 → ℝ) : ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm (z (Sum.inl 0), z (Sum.inl 1)),
    Complex.equivRealProdCLM.symm (z (Sum.inr 0), z (Sum.inr 1)))

lemma contDiff_pairC : ContDiff ℝ ∞ pairC := by
  have h : ∀ i, ContDiff ℝ ∞ fun z : Fin 2 ⊕ Fin 2 → ℝ => z i := fun i => contDiff_apply ℝ ℝ i
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h _).prodMk (h _))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((h _).prodMk (h _)))

lemma pairC_zero : pairC 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> exact map_zero Complex.equivRealProdCLM.symm

lemma pairC_elim (r : ℝ) (z w : ℂ) :
    pairC (Sum.elim (fun i => cmpL i z) fun i => r * cmpL i w) = (z, (r : ℂ) * w) := by
  refine Prod.ext (Complex.ext rfl rfl) (Complex.ext ?_ ?_)
  · exact (Complex.re_ofReal_mul r w).symm
  · exact (Complex.im_ofReal_mul r w).symm

variable {I J : Set ℝ} (hI : HalfSet I J) (hIm : MeasurableSet I) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma isScDomain_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {B : Set W} (hB : IsOpen B) : IsScDomain (ScBanach.const W) B :=
  (⟨isPartialQuadrant_univ _, B, hB, (inter_univ _).symm⟩ :
    IsRelOpenInQuadrant (ScBanach.const W) univ B).isScDomain

lemma mem_smooth_finPi {ι : Type} [Fintype ι] {F : ι → ScBanach} {x : (finPiSc F) 0}
    (h : ∀ i, x i ∈ (F i).smooth) : x ∈ (finPiSc F).smooth := by
  refine (finPiSc F).mem_smooth_iff.2 fun m => ?_
  choose y hy using fun i => (F i).mem_smooth_iff.1 (h i) m
  exact ⟨y, funext fun i =>
    (congrFun (finPiScale_toBase (fun i => (F i).toScScale) m y) i).trans (hy i)⟩

include hI in
/-- The common part of the two ends: `(θ, a) ↦ A(a) G(θ, t, z, B(a) ζ)` for families `A`, `B` of
operators in the class `IsScFam` and smooth points `z`, `ζ`. -/
theorem exists_expCore {Y : ScBanach} {O : Set P} (hO : IsOpen O) {U : Set ℂ} (hU : IsOpen U)
    {G : κ → P × ℝ × ℂ × ℂ → ℝ} (hG : ∀ j, IsExpSymbol O univ (G j))
    {A : ℂ → ScOperator (scRestrOff ℓ δ h0 hmono I hIm) (scRestrOff ℓ δ h0 hmono I hIm)}
    {B : ℂ → ScOperator Y (scRestrOff ℓ δ h0 hmono I hIm)}
    (hA : ∀ n, IsScFam n ℂ _ _ U A) (hB : ∀ n, IsScFam n ℂ _ _ U B)
    {z : Fin 2 → (scRestrOff ℓ δ h0 hmono I hIm) 0}
    (hz : ∀ i, z i ∈ (scRestrOff ℓ δ h0 hmono I hIm).smooth)
    {ζ : Fin 2 → Y 0} (hζ : ∀ i, ζ i ∈ Y.smooth) :
    ∃ N : P × ℂ → (vecSc κ (scRestrOff ℓ δ h0 hmono I hIm)) 0,
      IsScSmooth (E := ScBanach.const (P × ℂ)) (F := vecSc κ (scRestrOff ℓ δ h0 hmono I hIm))
        (O ×ˢ U) (fun x => fun j => A x.2 0 (N x j)) ∧
      ∀ θ ∈ O, ∀ a, ∀ (j : κ) (s : J) (t : ℝ),
        fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (N (θ, a) j) (s, (t : S1)) =
          G j (θ, t, pairC (Sum.elim
            (fun i => fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (z i) (s, (t : S1)))
            fun i => fnC J (SobModel.restr ℓ δ h0 hmono I hIm) (m := 0) hℓ (B a 0 (ζ i))
              (s, (t : S1)))) := by
  let X := scRestrOff ℓ δ h0 hmono I hIm
  obtain ⟨M, hM, hv⟩ := exists_comp_fnC (ι := Fin 2 ⊕ Fin 2) (κ := κ) hI hIm hℓ (δ := δ) (h0 := h0)
    (hmono := hmono) hO (Ψ := fun j q => G j (q.1, q.2.1, pairC q.2.2))
    (fun j => (hG j).smooth.comp ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_pairC.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn)
      fun q hq => ⟨hq.1, mem_univ _⟩)
    (fun j p hp t z => (hG j).periodic p hp t _ (mem_univ _))
    (fun j p hp t => by
      change G j (p, t, pairC 0) = 0
      rw [pairC_zero]; exact (hG j).zero p hp t)
  set S : ℂ → ScOperator ((vecSc (Fin 2) X).prod (vecSc (Fin 2) Y)) (vecSc (Fin 2 ⊕ Fin 2) X) :=
    fun a => piOp fun o => Sum.rec (fun i => (projOp (fun _ => X) i).comp (fstSc _ _))
      (fun i => (B a).comp ((projOp (fun _ => Y) i).comp (sndSc _ _))) o
  have hS : ∀ n, IsScFam n ℂ _ _ U S := fun n => isScFam_pi fun o => by
    cases o with
    | inl i => exact isScFam_const n U _
    | inr i => exact (hB n).sandwich (ScOperator.id X) _
  have hd := isScDomain_const (W := P × ℂ) (hO.prod hU)
  have hpt : ((z, ζ) : ((vecSc (Fin 2) X).prod (vecSc (Fin 2) Y)) 0) ∈
      ((vecSc (Fin 2) X).prod (vecSc (Fin 2) Y)).smooth := by
    refine (((vecSc (Fin 2) X).prod (vecSc (Fin 2) Y)).mem_smooth_iff).2 fun m => ?_
    obtain ⟨z', hz'⟩ := ((vecSc (Fin 2) X).mem_smooth_iff).1 (mem_smooth_finPi (F := fun _ => X) hz) m
    obtain ⟨ζ', hζ'⟩ := ((vecSc (Fin 2) Y).mem_smooth_iff).1 (mem_smooth_finPi (F := fun _ => Y) hζ) m
    exact ⟨(z', ζ'), by rw [ScBanach.prod_toBase]; exact Prod.ext hz' hζ'⟩
  have h1 : IsScSmooth (E := ScBanach.const (P × ℂ)) (F := ScBanach.const P) (O ×ˢ U) Prod.fst :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd contDiff_fst.contDiffOn
  have h2 : IsScSmooth (E := ScBanach.const (P × ℂ)) (F := ScBanach.const ℂ) (O ×ˢ U) Prod.snd :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd contDiff_snd.contDiffOn
  have h3 : IsScSmooth (E := ScBanach.const (P × ℂ)) (F := vecSc (Fin 2 ⊕ Fin 2) X) (O ×ˢ U)
      fun x => S x.2 0 (z, ζ) :=
    isScSmooth_family_comp hd hU hS h2 (isScSmooth_const_of_mem_smooth hd hpt) fun x hx => hx.2
  have h4 : IsScSmooth (E := ScBanach.const (P × ℂ)) (F := vecSc κ X) (O ×ˢ U)
      fun x => M (x.1, S x.2 0 (z, ζ)) :=
    IsScSmooth.comp hd (isScDomain_famDom hO) hM (h1.scPair hd h3) fun x hx => hx.1
  refine ⟨fun x => M (x.1, S x.2 0 (z, ζ)), isScSmooth_family_comp hd hU
    (fun n => isScFam_vec (ι := κ) (hA n)) h2 h4 fun x hx => hx.2, fun θ hθ a j s t => ?_⟩
  refine (hv θ hθ _ j s t).trans (congrArg (fun v => G j (θ, t, pairC v)) (funext fun o => ?_))
  cases o <;> rfl

variable (hδ : ∀ m, δ m < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The cut-off `β(· - 4)`, which is `1` on the support of `β(· - 2)`. -/
lemma isStep_β4 (hβ : IsCutoff β) : IsStep (fun s => β (s - 4)) 1 5 := by
  have h := (IsStep.of_cutoff hβ).translate 4
  rwa [show (1 : ℝ) + |4| = 5 by norm_num] at h

lemma fnP_zero (p : Ici (0 : ℝ) × S1) :
    fnP hℓ δ h0 hmono (m := 0) (0 : (scHalfPosOff ℓ δ h0 hmono) 0) p = 0 :=
  congrFun (congrArg Subtype.val (map_zero (fnEquiv (mPos δ h0 hmono ℓ) halfPos 0 hℓ))) p

lemma fnN_zero (p : Iic (0 : ℝ) × S1) :
    fnN hℓ δ h0 hmono (m := 0) (0 : (scHalfNegOff ℓ δ h0 hmono) 0) p = 0 :=
  congrFun (congrArg Subtype.val (map_zero (fnEquiv (mNeg δ h0 hmono ℓ) halfNeg 0 hℓ))) p

/-- `c(a) = e^{-2π(R + iϑ)}`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`, the parameter of the neck `Z ζ = c`. -/
def neckConst (a : ℂ) : ℂ := expPolar (glLength a, glTwist a)

/-- **The exponential term at the upper end**: `β(s - R/2 - 2) F(θ, t, Z, c/Z)`, `Z = e^{-2π(s+it)}`,
for `a ≠ 0`, and `F(θ, t, Z, 0)` for `a = 0`. -/
def expTermPos (β : ℝ → ℝ) (F : P × ℝ × ℂ × ℂ → ℝ) (θ : P) (a : ℂ) (s t : ℝ) : ℝ :=
  if a = 0 then F (θ, t, expPolar (s, t), 0) else
    β (s - glLength a / 2 - 2) * F (θ, t, expPolar (s, t), neckConst a / expPolar (s, t))

/-- **The exponential term at the lower end**: `β(-s' - R/2 - 2) F(θ, t', Ẑ, c/Ẑ)`,
`Ẑ = e^{2π(s'+it')}`, for `a ≠ 0`, and `F(θ, t', Ẑ, 0)` for `a = 0`. -/
def expTermNeg (β : ℝ → ℝ) (F : P × ℝ × ℂ × ℂ → ℝ) (θ : P) (a : ℂ) (s t : ℝ) : ℝ :=
  if a = 0 then F (θ, t, expNeg (s, t), 0) else
    β (-s - glLength a / 2 - 2) * F (θ, t, expNeg (s, t), neckConst a / expNeg (s, t))

lemma norm_expPolar_le_one {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : ‖expPolar (s, t)‖ ≤ 1 := by
  rw [GWMemoir.norm_expPolar]
  refine Real.exp_le_one_iff.2 ?_
  simp only
  nlinarith [Real.pi_pos]

lemma norm_expNeg_le_one {s : ℝ} (hs : s ≤ 0) (t : ℝ) : ‖expNeg (s, t)‖ ≤ 1 := by
  rw [norm_expNeg]
  refine Real.exp_le_one_iff.2 ?_
  simp only
  nlinarith [Real.pi_pos]

include hδ hβ

/-- **Lemma 12.3 at the upper end.**  For functions `F_j` as in `IsExpSymbol` there is a map `T` from
`O × {|a| < 1/4}` to the tuples of elements of `H^{ℓ,δ}(ℝ⁺ × S¹)`, `ℓ ≥ 2`, `0 ≤ δ₀ < δ₁ < ⋯ < 2π`, which is
sc-smooth and `C^∞` into every level `H^{ℓ+m,δ_m}`, and whose values are
`T(θ, a)_j(s, t) = β(s - R/2 - 2) F_j(θ, t, Z, c/Z)` for `a ≠ 0`, `T(θ, 0)_j(s, t) = F_j(θ, t, Z, 0)`. -/
theorem exists_expTerm_pos {O : Set P} (hO : IsOpen O) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVD : biDisc ⊆ V) {F : κ → P × ℝ × ℂ × ℂ → ℝ} (hF : ∀ j, IsExpSymbol O V (F j)) :
    ∃ T : P × ℂ → (vecSc κ (scHalfPosOff ℓ δ h0 hmono)) 0,
      IsScSmooth (E := ScBanach.const (P × ℂ)) (F := vecSc κ (scHalfPosOff ℓ δ h0 hmono))
        (O ×ˢ Metric.ball 0 (1 / 4)) T ∧
      (∀ m, ContDiffOn ℝ ∞ (fun x : P × ℂ => levelMap (E := ScBanach.const (P × ℂ))
        (F := vecSc κ (scHalfPosOff ℓ δ h0 hmono)) T m x) (O ×ˢ Metric.ball 0 (1 / 4))) ∧
      ∀ θ ∈ O, ∀ a ∈ Metric.ball (0 : ℂ) (1 / 4), ∀ (j : κ) (s : Ici (0 : ℝ)) (t : ℝ),
        fnP hℓ δ h0 hmono (m := 0) (T (θ, a) j) (s, (t : S1)) = expTermPos β (F j) θ a s t := by
  choose G hG hGF using fun j => (hF j).exists_extension hV hVD
  choose z hz hzv using fun i => exists_expPos hℓ (h0 := h0) (hmono := hmono) hδ (cmpL i)
  choose ζ hζ hζv using fun i => exists_expNeg hℓ (h0 := h0) (hmono := hmono) hδ (cmpL i)
  have hs2 : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  obtain ⟨N, hN, hv⟩ := exists_expCore halfPos measurableSet_Ioi hℓ hO
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4)) hG
    (fun n => (isScFam_cutPP (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_β2 hβ) n).mono hs2)
    (fun n => (isScFam_cutPN (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_β4 hβ) n).mono
      (ball_quarter_subset (by norm_num))) hz hζ
  refine ⟨_, hN, fun m => hN.contDiffOn_levelMap_const
    (isScDomain_const (hO.prod Metric.isOpen_ball)) m, fun θ hθ a ha j s t => ?_⟩
  have hv' := hv θ hθ a j s t
  have hZ : ∀ i, fnP hℓ δ h0 hmono (m := 0) (z i) (s, (t : S1)) = cmpL i (expPolar (s, t)) :=
    fun i => hzv i s t
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [expTermPos, if_pos rfl]
    refine (congrArg (fun w => fnP hℓ δ h0 hmono (m := 0) w (s, (t : S1)))
      ((cutPP_zero (isStep_β2 hβ) 0 (N (θ, 0) j)).trans (one_smul ℝ _))).trans (hv'.trans ?_)
    rw [← hGF j θ t _ ⟨norm_expPolar_le_one s.2 t, by simp⟩]
    refine congrArg (fun q => G j (θ, t, q)) (Eq.trans ?_ ((pairC_elim 0 (expPolar (s, t)) 0).trans
      (by simp)))
    refine congrArg pairC (congrArg₂ Sum.elim (funext hZ) (funext fun i => ?_))
    rw [zero_mul]
    exact (congrArg (fun w => fnP hℓ δ h0 hmono (m := 0) w (s, (t : S1)))
      (cutPN_zero (isStep_β4 hβ) 0 (ζ i))).trans (fnP_zero hℓ _)
  · rw [expTermPos, if_neg ha0]
    refine (fnP_cutPP hℓ (isStep_β2 hβ) ha0 _ _).trans ?_
    rcases le_total 1 ((s : ℝ) - glLength a / 2 - 2) with h | h
    · simp only [hβ.zero_of_ge h, zero_mul]
    have ha4 := ball_quarter_subset (N := 5) (by norm_num) ha
    rw [mem_ball_zero_iff] at ha4
    have hR := lt_half_glLength ha0 ha4
    have hsR : (s : ℝ) - glLength a ≤ 0 := by linarith
    refine congrArg (β (s - glLength a / 2 - 2) * ·) (hv'.trans ?_)
    have hc : neckConst a / expPolar (s, t) = expNeg (s - glLength a, t - glTwist a) :=
      (expNeg_sub _ _ _ _).symm
    rw [hc, ← hGF j θ t _ ⟨norm_expPolar_le_one s.2 t, norm_expNeg_le_one hsR _⟩]
    refine congrArg (fun q => G j (θ, t, q)) (Eq.trans ?_
      ((pairC_elim 1 (expPolar (s, t)) (expNeg (s - glLength a, t - glTwist a))).trans (by simp)))
    refine congrArg pairC (congrArg₂ Sum.elim (funext hZ) (funext fun i => ?_))
    refine (fnP_cutPN hℓ (isStep_β4 hβ) ha0 ha4 (ζ i) (s, (t : S1)) hsR).trans ?_
    refine congrArg₂ (· * ·) (hβ.one_of_le _ (by linarith)) ?_
    exact hζv i ⟨_, hsR⟩ (t - glTwist a)

/-- **Lemma 12.3 at the lower end.**  The same on `ℝ⁻ × S¹` for
`T(θ, a)_j(s', t') = β(-s' - R/2 - 2) F_j(θ, t', Ẑ, c/Ẑ)`, `T(θ, 0)_j(s', t') = F_j(θ, t', Ẑ, 0)`,
`Ẑ = e^{2π(s'+it')}`. -/
theorem exists_expTerm_neg {O : Set P} (hO : IsOpen O) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVD : biDisc ⊆ V) {F : κ → P × ℝ × ℂ × ℂ → ℝ} (hF : ∀ j, IsExpSymbol O V (F j)) :
    ∃ T : P × ℂ → (vecSc κ (scHalfNegOff ℓ δ h0 hmono)) 0,
      IsScSmooth (E := ScBanach.const (P × ℂ)) (F := vecSc κ (scHalfNegOff ℓ δ h0 hmono))
        (O ×ˢ Metric.ball 0 (1 / 4)) T ∧
      (∀ m, ContDiffOn ℝ ∞ (fun x : P × ℂ => levelMap (E := ScBanach.const (P × ℂ))
        (F := vecSc κ (scHalfNegOff ℓ δ h0 hmono)) T m x) (O ×ˢ Metric.ball 0 (1 / 4))) ∧
      ∀ θ ∈ O, ∀ a ∈ Metric.ball (0 : ℂ) (1 / 4), ∀ (j : κ) (s : Iic (0 : ℝ)) (t : ℝ),
        fnN hℓ δ h0 hmono (m := 0) (T (θ, a) j) (s, (t : S1)) = expTermNeg β (F j) θ a s t := by
  choose G hG hGF using fun j => (hF j).exists_extension hV hVD
  choose z hz hzv using fun i => exists_expNeg hℓ (h0 := h0) (hmono := hmono) hδ (cmpL i)
  choose ζ hζ hζv using fun i => exists_expPos hℓ (h0 := h0) (hmono := hmono) hδ (cmpL i)
  have hs2 : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  obtain ⟨N, hN, hv⟩ := exists_expCore halfNeg measurableSet_Iio hℓ hO
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1 / 4)) hG
    (fun n => (isScFam_cutNN (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_β2 hβ) n).mono hs2)
    (fun n => (isScFam_cutNP (ℓ := ℓ) (h0 := h0) (hmono := hmono) (isStep_β4 hβ) n).mono
      (ball_quarter_subset (by norm_num))) hz hζ
  refine ⟨_, hN, fun m => hN.contDiffOn_levelMap_const
    (isScDomain_const (hO.prod Metric.isOpen_ball)) m, fun θ hθ a ha j s t => ?_⟩
  have hv' := hv θ hθ a j s t
  have hZ : ∀ i, fnN hℓ δ h0 hmono (m := 0) (z i) (s, (t : S1)) = cmpL i (expNeg (s, t)) :=
    fun i => hzv i s t
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [expTermNeg, if_pos rfl]
    refine (congrArg (fun w => fnN hℓ δ h0 hmono (m := 0) w (s, (t : S1)))
      ((cutNN_zero (isStep_β2 hβ) 0 (N (θ, 0) j)).trans (one_smul ℝ _))).trans (hv'.trans ?_)
    rw [← hGF j θ t _ ⟨norm_expNeg_le_one s.2 t, by simp⟩]
    refine congrArg (fun q => G j (θ, t, q)) (Eq.trans ?_ ((pairC_elim 0 (expNeg (s, t)) 0).trans
      (by simp)))
    refine congrArg pairC (congrArg₂ Sum.elim (funext hZ) (funext fun i => ?_))
    rw [zero_mul]
    exact (congrArg (fun w => fnN hℓ δ h0 hmono (m := 0) w (s, (t : S1)))
      (cutNP_zero (isStep_β4 hβ) 0 (ζ i))).trans (fnN_zero hℓ _)
  · rw [expTermNeg, if_neg ha0]
    refine (fnN_cutNN hℓ (isStep_β2 hβ) ha0 _ _).trans ?_
    rcases le_total 1 (-(s : ℝ) - glLength a / 2 - 2) with h | h
    · simp only [hβ.zero_of_ge h, zero_mul]
    have ha4 := ball_quarter_subset (N := 5) (by norm_num) ha
    rw [mem_ball_zero_iff] at ha4
    have hR := lt_half_glLength ha0 ha4
    have hsR : 0 ≤ (s : ℝ) + glLength a := by linarith
    refine congrArg (β (-s - glLength a / 2 - 2) * ·) (hv'.trans ?_)
    have hc : neckConst a / expNeg (s, t) = expPolar (s + glLength a, t + glTwist a) :=
      (expPolar_add _ _ _ _).symm
    rw [hc, ← hGF j θ t _ ⟨norm_expNeg_le_one s.2 t, norm_expPolar_le_one hsR _⟩]
    refine congrArg (fun q => G j (θ, t, q)) (Eq.trans ?_
      ((pairC_elim 1 (expNeg (s, t)) (expPolar (s + glLength a, t + glTwist a))).trans (by simp)))
    refine congrArg pairC (congrArg₂ Sum.elim (funext hZ) (funext fun i => ?_))
    refine (fnN_cutNP hℓ (isStep_β4 hβ) ha0 ha4 (ζ i) (s, (t : S1)) hsR).trans ?_
    refine congrArg₂ (· * ·) (hβ.one_of_le _ (by linarith)) ?_
    exact hζv i ⟨_, hsR⟩ (t + glTwist a)

end Terms

/-- Examples of functions as in the lemma: the real parts of the products `γ(θ) Z^{p} ζ^{q}` with
`p + q ≥ 1`, `γ` smooth; these are the terms of the power series of a change of coordinates. -/
theorem isExpSymbol_monomial {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {γ : P → ℂ}
    (hγ : ContDiff ℝ ∞ γ) (L : ℂ →L[ℝ] ℝ) {p q : ℕ} (hpq : p + q ≠ 0) :
    IsExpSymbol (univ : Set P) univ fun x => L (γ x.1 * (x.2.2.1 ^ p * x.2.2.2 ^ q)) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun x : P × ℝ × ℂ × ℂ => x.2.2.1 := by fun_prop
    have h2 : ContDiff ℝ ∞ fun x : P × ℝ × ℂ × ℂ => x.2.2.2 := by fun_prop
    exact (L.contDiff.comp ((hγ.comp contDiff_fst).mul ((h1.pow p).mul (h2.pow q)))).contDiffOn
  periodic _ _ _ _ _ := rfl
  zero θ _ t := by
    have : (0 : ℂ) ^ p * (0 : ℂ) ^ q = 0 := by rw [← pow_add, zero_pow hpq]
    simp only [this, mul_zero, map_zero]

end SFT
