import SFT.Filler.NeckContraction
import SFT.Filler.GluedOperator

/-!
# The linearization at the glued curve

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.8; Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, §4.4–4.5, for a node.

`SFT.Filler.NeckContraction` contains the contraction estimate for the filled operator with the linear operators `𝓛_v = π̂_a A₀ 𝒞_a π_v + G_v`, `a = a(v)`.  The coefficients of `𝓛_v` are those of
the broken curve `h₀`; on the glued cylinder they are convex combinations, and the square of the endomorphism in front of `∂_t` is not `-1` there.  Here `𝓛_v` is replaced by

  `𝓛'_v = π̂_a D𝐋(a, v, ·)(h₀) + G_v`.

* `linPairAt`: the linearization of the pair of the Cauchy–Riemann operators at a smooth `w`, for the parameter `v`; `linPair` is the case `v = 0`, `w = h₀`.
* **`linGlued`**: the family `𝓛'_v`; `linGlued_of_zero`: its value for `a(v) = 0`.
* **`glueZ_linGlued`**: for `a ≠ 0`: `⊕̂_a(𝓛'_v k) = ½ (∂_s + J(v, w̄_v) ∂_t + (DJ(v, w̄_v) ·) ∂_t w_v)(⊕_a k)`, `w_v = q_v + ⊕_a h₀` the glued curve.  There is one coefficient on the glued cylinder, so
  its square is `-1` where `J² = -1`, and there is no correction by asymptotic constants on the right side.
* `conLvl`, `glueZ_conPair`: the operator applied to the loops `X_j` in the kernel of the operator over the orbit, as elements of the spaces on the half-cylinders which depend smoothly on `(v, k)`.
* **`exists_lam_bound`**: `|λ(v, k)| ≤ C e^{-δ_m R/2} ‖k‖_m`.
* **`cutProj_defect`**: `‖π̂_a D𝐋(a, v, ·)(h₀)(k - π_v k)‖_m ≤ C e^{-δ_m R/2} ‖k‖_m`: the contribution of the constants which `π_v` removes.
* **`linGlued_close`**: `‖𝓛_v - 𝓛'_v‖_m → 0` for `v → 0`, on every level `m`, `a = 0` included; **`fill_contraction_glued`**: the contraction estimate with `𝓛'_v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## 1. The operator on the loops `X_j` -/

section Con

/-- The column `X_j(p, t)`, with values in `ℝ × ℝ^ι`. -/
def colV (X : LoopMat P (Option ι) κ) (j : κ) (x : P × ℝ) : SFT.Orbit.Tgt ι := vecE ι fun i => X.B i j x

lemma contDiff_colV (X : LoopMat P (Option ι) κ) (j : κ) : ContDiff ℝ ∞ (colV X j) :=
  (vecE ι).contDiff.comp (contDiff_pi.2 fun i => X.smooth i j)

lemma colV_periodic (X : LoopMat P (Option ι) κ) (j : κ) (p : P) (t : ℝ) : colV X j (p, t + 1) = colV X j (p, t) := by
  simp only [colV, X.periodic]

/-- The derivative `∂_t X_j`. -/
def colT (X : LoopMat P (Option ι) κ) (j : κ) (x : P × ℝ) : SFT.Orbit.Tgt ι := fderiv ℝ (colV X j) x (0, 1)

lemma contDiff_colT (X : LoopMat P (Option ι) κ) (j : κ) : ContDiff ℝ ∞ (colT X j) :=
  ((contDiff_colV X j).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma hasDerivAt_colV (X : LoopMat P (Option ι) κ) (j : κ) (p : P) (t : ℝ) : HasDerivAt (fun t => colV X j (p, t)) (colT X j (p, t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (p, t)) ((0 : P), (1 : ℝ)) t := (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  exact (((contDiff_colV X j).differentiable (by simp)) (p, t)).hasFDerivAt.comp_hasDerivAt t h1

lemma colT_periodic (X : LoopMat P (Option ι) κ) (j : κ) (p : P) (t : ℝ) : colT X j (p, t + 1) = colT X j (p, t) := by
  have h1 := (hasDerivAt_colV X j p (t + 1)).comp_add_const t 1
  simp only [colV_periodic] at h1
  exact h1.unique (hasDerivAt_colV X j p t)

variable (D : CRData P ι) (X : LoopMat P (Option ι) κ)

/-- The linearized operator applied to `X_j`: `½ [J(p, q̄ + z̄) ∂_t X_j + (DJ(p, q̄ + z̄) X̄_j)((0, ∂_t q̄) + z')]`, for the values `z` of `k` and `z'` of `∂_t k`. -/
def conExpr (j : κ) (p : P) (t : ℝ) (z z' : SFT.Orbit.Tgt ι) : SFT.Orbit.Tgt ι :=
  (1 / 2 : ℝ) • (D.J (p, D.q (p, t) + z.2) (colT X j (p, t)) + fderiv ℝ D.J (p, D.q (p, t) + z.2) (0, (colV X j (p, t)).2) ((0, D.qt (p, t)) + z'))

/-- The components of `conExpr`, as functions of `(p, t, (z, z'))`. -/
def conFun (j : κ) (i : Option ι) (x : P × ℝ × (Option ι ⊕ Option ι → ℝ)) : ℝ :=
  (vecE ι).symm (conExpr D X j x.1 x.2.1 (vecE ι fun o => x.2.2 (.inl o)) (vecE ι fun o => x.2.2 (.inr o))) i

lemma smT_conFun (j : κ) (i : Option ι) : SmT (conFun D X j i) where
  smooth := by
    have z1 : ContDiff ℝ ∞ fun x : P × ℝ × (Option ι ⊕ Option ι → ℝ) => vecE ι fun o => x.2.2 (.inl o) :=
      (vecE ι).contDiff.comp (contDiff_pi.2 fun o => (contDiff_apply ℝ ℝ (Sum.inl o)).comp (contDiff_snd.comp contDiff_snd))
    have z2 : ContDiff ℝ ∞ fun x : P × ℝ × (Option ι ⊕ Option ι → ℝ) => vecE ι fun o => x.2.2 (.inr o) :=
      (vecE ι).contDiff.comp (contDiff_pi.2 fun o => (contDiff_apply ℝ ℝ (Sum.inr o)).comp (contDiff_snd.comp contDiff_snd))
    have pt : ContDiff ℝ ∞ fun x : P × ℝ × (Option ι ⊕ Option ι → ℝ) => (x.1, x.2.1) := by fun_prop
    have w : ContDiff ℝ ∞ fun x : P × ℝ × (Option ι ⊕ Option ι → ℝ) => (x.1, D.q (x.1, x.2.1) + (vecE ι fun o => x.2.2 (.inl o)).2) :=
      contDiff_fst.prodMk ((D.smooth_q.comp pt).add (contDiff_snd.comp z1))
    have h1 := (D.smooth_J.comp w).clm_apply ((contDiff_colT X j).comp pt)
    have h2 := (((D.smooth_J.fderiv_right (m := ∞) le_rfl).comp w).clm_apply
      ((contDiff_const (c := (0 : P))).prodMk (contDiff_snd.comp ((contDiff_colV X j).comp pt)))).clm_apply
      (((contDiff_const (c := (0 : ℝ))).prodMk (D.smooth_qt.comp pt)).add z2)
    exact contDiff_pi.1 ((vecE ι).symm.contDiff.comp ((contDiff_const (c := (1 / 2 : ℝ))).smul (h1.add h2))) i
  periodic p t z := by simp only [conFun, conExpr, D.periodic, D.periodic_qt, colV_periodic, colT_periodic]

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {K : SobModel I F} (h : DerivPair M K)

/-- **The operator on `X_j`, minus its value for `k = 0`**, as an element of the space on the half-cylinder. -/
def conLvl (m : ℕ) (x : P × (Option ι → E m)) (j : κ) : Option ι → F m := fun i =>
  K.comp (smT_conFun D X j i).shiftZ (h.two_le m) (x.1, Sum.elim (fun o => h.incl m (x.2 o)) fun o => h.dt m (x.2 o))

/-- `(p, k) ↦ conLvl` is smooth on every level. -/
theorem contDiff_conLvl (m : ℕ) (j : κ) : ContDiff ℝ ∞ fun x : P × (Option ι → E m) => conLvl D X h m x j := by
  have hc : ∀ o, ContDiff ℝ ∞ fun x : P × (Option ι → E m) => x.2 o := fun o => (contDiff_apply ℝ (E m) o).comp contDiff_snd
  refine contDiff_pi.2 fun i => (K.contDiff_comp (smT_conFun D X j i).shiftZ (h.two_le m)).comp (contDiff_fst.prodMk (contDiff_pi.2 fun o => ?_))
  rcases o with o | o
  · exact (h.incl m).contDiff.comp (hc o)
  · exact (h.dt m).contDiff.comp (hc o)

/-- The values of `conLvl`. -/
theorem vfn_conLvl {m : ℕ} (p : P) (k : Option ι → E m) (j : κ) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    K.vfn (conLvl D X h m (p, k) j) y = conExpr D X j p y.2 (M.vfn k y) (K.vfn (fun o => h.dt m (k o)) y) - conExpr D X j p y.2 0 0 := by
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → K.fn (conLvl D X h m (p, k) j i) y =
      shiftZ (conFun D X j i) (p, y.2, fun l => K.fn (Sum.elim (fun o => h.incl m (k o)) (fun o => h.dt m (k o)) l) y) :=
    ae_all_iff.2 fun i => K.fn_comp (smT_conFun D X j i).shiftZ (h.two_le m) _
  have h2 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ I → K.fn (h.incl m (k o)) y = M.fn (k o) y := ae_all_iff.2 fun o => h.fn_incl _
  filter_upwards [h1, h2] with y e1 e2 hy
  have e3 : (fun o => K.fn (h.incl m (k o)) y) = fun o => M.fn (k o) y := funext fun o => e2 o hy
  have e4 : (fun _ : Option ι => (0 : ℝ)) = 0 := rfl
  apply (vecE ι).symm.injective
  funext i
  rw [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply, e1 i hy, map_sub, Pi.sub_apply]
  simp only [shiftZ, conFun, Sum.elim_inl, Sum.elim_inr, e3, Pi.zero_apply, e4, map_zero, SobModel.vfn]

end Con

/-! ## 2. The values on the glued cylinder -/

section Glue

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {p : P} {a : ℂ}

/-- **The values of `𝒞(a, h)` and of its derivative in `t`**: let `G` be continuous on `(0,R) × (0,1)` and represent `⊕_a(h)`.  Then `𝒞(a, h)^x = G`, `∂_t 𝒞(a, h)^x = ∂_t G` for
`s < R/2 + 1`, and `𝒞(a, h)^y(s - R, t - ϑ) = G(s, t)`, with the same for `∂_t`, for `s > R/2 - 1`. -/
theorem vfn_cutC_dt (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {m : ℕ} (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) {G : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ Ioo 0 1))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h) y = G y) :
    let k := gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ G y ∧
      (y.1 < glLength a / 2 + 1 → (SFT.Orbit.modP (ℓ + 1) δ h0 hmono).vfn (m := m) k.1 y = G y ∧
        (SFT.Orbit.modP ℓ δ h0 hmono).vfn (fun o => (dpP hℓ δ h0 hmono).dt m (k.1 o)) y = fderiv ℝ G y (0, 1)) ∧
      (glLength a / 2 - 1 < y.1 → (SFT.Orbit.modN (ℓ + 1) δ h0 hmono).vfn (m := m) k.2 (Neck.shT (glLength a) (glTwist a) y) = G y ∧
        (SFT.Orbit.modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k.2 o)) (Neck.shT (glLength a) (glTwist a) y) = fderiv ℝ G y (0, 1)) := by
  intro k
  set R := glLength a with hR
  set ϑ := glTwist a with hϑ
  have hR3 : 3 < R / 2 := three_lt_glLength ha ha'
  have hX : ∀ᵐ y ∂cyl, y ∈ Ioo 0 (R / 2 + 1) ×ˢ Ioo (0 : ℝ) 1 → (SFT.Orbit.modP (ℓ + 1) δ h0 hmono).vfn (m := m) k.1 y = G y := by
    filter_upwards [vfn_cutC_fst hβ ha ha' h, hh] with y e1 e2 hy
    have hy' : y.1 ∈ Ioo 0 R := ⟨hy.1.1, by linarith [hy.1.2]⟩
    rw [e1 hy', e2 hy', hβ.one_of_le _ (by linarith [hy.1.2]), one_smul]
  have hX' := (dpP hℓ δ h0 hmono).hasFDerivAt_vfn (isOpen_Ioo.prod isOpen_Ioo) (Set.prod_mono (fun s hs => hs.1) subset_rfl) k.1
    (hG.mono (Set.prod_mono (Ioo_subset_Ioo_right (by linarith)) subset_rfl)) hX
  have hY : ∀ᵐ y ∂cyl, ∀ n : ℤ, y ∈ (Ioo (-(R / 2) - 1) 0 ×ˢ Ioo (0 : ℝ) 1) ∩
        (fun y : ℝ × ℝ => y + (R, ϑ - n)) ⁻¹' (Ioo 0 R ×ˢ Ioo 0 1) →
      (SFT.Orbit.modN (ℓ + 1) δ h0 hmono).vfn (m := m) k.2 y = G (y + (R, ϑ - n)) ∧ DifferentiableAt ℝ (fun y => G (y + (R, ϑ - n))) y ∧
      (SFT.Orbit.modN ℓ δ h0 hmono).vfn (fun o => (dpN hℓ δ h0 hmono).dt m (k.2 o)) y = fderiv ℝ G (y + (R, ϑ - n)) (0, 1) := by
    refine ae_all_iff.2 fun n => ?_
    have hc : Continuous fun y : ℝ × ℝ => y + (R, ϑ - n) := by fun_prop
    have hrep : ∀ᵐ y ∂cyl, y ∈ (Ioo (-(R / 2) - 1) 0 ×ˢ Ioo (0 : ℝ) 1) ∩
        (fun y : ℝ × ℝ => y + (R, ϑ - n)) ⁻¹' (Ioo 0 R ×ˢ Ioo 0 1) →
        (SFT.Orbit.modN (ℓ + 1) δ h0 hmono).vfn (m := m) k.2 y = G (y + (R, ϑ - n)) := by
      filter_upwards [vfn_cutC_snd hβ ha ha' h,
        (measurePreserving_shT (-R) (-ϑ)).quasiMeasurePreserving.ae hh] with y e1 e2 hy
      have hy1 : y.1 ∈ Ioo (-R) 0 := ⟨by linarith [hy.1.1.1], hy.1.1.2⟩
      have e3 : Neck.shT (-R) (-ϑ) y = y + (R, ϑ - n) := by
        obtain ⟨j, hj⟩ := rot_int (-ϑ) y.2
        have h1 := rot_mem (-ϑ) y.2
        have h2 := hy.2.2
        simp only [Prod.snd_add, mem_Ioo] at h2
        have h3 : j = -n := by
          have a1 : (j : ℝ) + n < 1 := by linarith [h1.2, h2.1]
          have a2 : (-1 : ℝ) < (j : ℝ) + n := by linarith [h1.1, h2.2]
          have b1 : j + n < 1 := by exact_mod_cast a1
          have b2 : -1 < j + n := by exact_mod_cast a2
          omega
        refine Prod.ext ?_ ?_
        · simp only [Neck.shT, Prod.fst_add]; ring
        · simp only [Neck.shT, Prod.snd_add]; rw [hj, h3]; push_cast; ring
      have hy2 : (Neck.shT (-R) (-ϑ) y).1 ∈ Ioo 0 R := by rw [e3]; exact hy.2.1
      rw [e1 hy1, e2 hy2, hβ.one_of_le _ (by linarith [hy.1.1.1]), one_smul, e3]
    filter_upwards [(dpN hℓ δ h0 hmono).hasFDerivAt_vfn ((isOpen_Ioo.prod isOpen_Ioo).inter ((isOpen_Ioo.prod isOpen_Ioo).preimage hc))
      (inter_subset_left.trans (Set.prod_mono (fun s hs => hs.2) subset_rfl)) k.2
      (G := fun y => G (y + (R, ϑ - n))) (hG.comp hc.continuousOn fun y hy => hy.2) hrep, hrep] with y e e' hy
    obtain ⟨d1, -, d3⟩ := e hy
    exact ⟨e' hy, d1, by rw [← d3, fderiv_comp_add_right]⟩
  have hq' := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [hX, hX', hq'.ae hY, SFT.Orbit.ae_openStrip, hq'.ae SFT.Orbit.ae_openStrip] with y e1 e1' e2 e4 e5 hy
  obtain ⟨n, hn⟩ := rot_int ϑ y.2
  have e6 : Neck.shT R ϑ y + (R, ϑ - n) = y := by
    refine Prod.ext ?_ ?_
    · simp [Neck.shT]
    · simp only [Neck.shT, Prod.snd_add]; rw [hn]; ring
  have f1 : y.1 < R / 2 + 1 → _ := fun hs => e1' ⟨⟨hy.1, hs⟩, e4.2⟩
  have f2 : R / 2 - 1 < y.1 → _ := fun hs => e2 n ⟨⟨⟨by simp only [Neck.shT]; linarith, by simp only [Neck.shT]; linarith [hy.2]⟩, e5.2⟩, by
      rw [mem_preimage, e6]; exact ⟨hy, e4.2⟩⟩
  refine ⟨?_, fun hs => ⟨e1 ⟨⟨hy.1, hs⟩, e4.2⟩, (f1 hs).2.2.symm⟩, fun hs => ?_⟩
  · rcases lt_or_ge y.1 (R / 2 + 1) with hs | hs
    · exact (f1 hs).1
    · have h2 := (f2 (by linarith)).2.1
      rwa [differentiableAt_comp_add_right, e6] at h2
  · have h2 := f2 hs
    rw [e6] at h2
    exact ⟨h2.1, h2.2.2⟩

variable {Dx Dy : CRData P ι} {X Y : LoopMat P (Option ι) κ}

/-- The two expressions agree for matching data. -/
lemma conExpr_match {ϑ : ℝ} (hm : Matching Dx Dy p ϑ) (hX : ∀ i j t, X.B i j (p, t) = Y.B i j (p, t - ϑ)) (j : κ) (t : ℝ) (n : ℤ) (z z' : SFT.Orbit.Tgt ι) :
    conExpr Dy Y j p (t - ϑ + n) z z' = conExpr Dx X j p t z z' := by
  have hV : ∀ t, colV Y j (p, t - ϑ) = colV X j (p, t) := fun t => by simp only [colV, hX]
  have hT : colT Y j (p, t - ϑ) = colT X j (p, t) := by
    have h1 := (hasDerivAt_colV Y j p (t - ϑ)).comp_sub_const t ϑ
    simp only [hV] at h1
    exact h1.unique (hasDerivAt_colV X j p t)
  have pV : colV Y j (p, t - ϑ + n) = colV Y j (p, t - ϑ) := by
    have h : Function.Periodic (fun t => colV Y j (p, t)) 1 := colV_periodic Y j p
    simpa using h.int_mul n (t - ϑ)
  have pT : colT Y j (p, t - ϑ + n) = colT Y j (p, t - ϑ) := by
    have h : Function.Periodic (fun t => colT Y j (p, t)) 1 := colT_periodic Y j p
    simpa using h.int_mul n (t - ϑ)
  have pq : Dy.qt (p, t - ϑ + n) = Dy.qt (p, t - ϑ) := by
    have h : Function.Periodic (fun t => Dy.qt (p, t)) 1 := Dy.periodic_qt p
    simpa using h.int_mul n (t - ϑ)
  have hdJ : ∀ (D : CRData P ι) x v, fderiv ℝ D.J (p, x) (0, v) = fderiv ℝ (fun x => D.J (p, x)) x v := fun D x v => by
    have h1 : HasFDerivAt D.J (fderiv ℝ D.J (p, x)) (p, x) := (D.smooth_J.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun x => D.J (p, x)) ((fderiv ℝ D.J (p, x)).comp (ContinuousLinearMap.inr ℝ P (ι → ℝ))) x :=
      h1.comp x (hasFDerivAt_prodMk_right p x)
    rw [h2.fderiv]; rfl
  have hJ : (fun x => Dy.J (p, x)) = fun x => Dx.J (p, x) := funext fun x => (hm.J_eq x).symm
  rw [conExpr, conExpr, Dy.q_add_int, ← hm.q_eq, pV, pT, hV, hT, pq, ← hm.qt_eq, hdJ, hdJ, hJ, ← hm.J_eq]

/-- **The condition on the loops**: `X_j` is in the kernel of the operator `J ∂_t + S` over the orbit. -/
def IsKer (D : CRData P ι) (X : LoopMat P (Option ι) κ) (p : P) : Prop := ∀ j t, D.J (p, D.q (p, t)) (colT X j (p, t)) + D.zeroOrd (p, t) (colV X j (p, t)) = 0

lemma IsKer.conExpr_zero {D : CRData P ι} (h : IsKer D X p) (j : κ) (t : ℝ) : conExpr D X j p t 0 0 = 0 := by
  have h1 := h j t
  rw [CRData.zeroOrd_apply] at h1
  rw [conExpr, Prod.snd_zero, add_zero, add_zero, h1, smul_zero]

/-- **`⊕̂_a` of the pair of the elements `conLvl`** is the linearization at the glued curve, applied to `X_j`. -/
theorem glueZ_conPair (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hm : Matching Dx Dy p (glTwist a)) (hX : ∀ i j t, X.B i j (p, t) = Y.B i j (p, t - glTwist a))
    (hk : IsKer Dx X p) (T c : ℝ) {m : ℕ} (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) {G : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ Ioo 0 1))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h) y = G y) (j : κ) :
    let k := gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ G y ∧
      (modZ ℓ δ h0 hmono (glLength a)).vfn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m
        (conLvl Dx X (dpP hℓ δ h0 hmono) m (p, k.1) j, conLvl Dy Y (dpN hℓ δ h0 hmono) m (p, k.2) j)) y =
          SFT.Orbit.linAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) (fun y => colV X j (p, y.2)) y := by
  intro k
  set R := glLength a with hR
  set ϑ := glTwist a with hϑ
  have hR3 : 3 < R / 2 := three_lt_glLength ha ha'
  have hq' := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [vfn_glueZ hβ R ϑ (ℓ := ℓ) (h0 := h0) (hmono := hmono) (m := m) (conLvl Dx X (dpP hℓ δ h0 hmono) m (p, k.1) j, conLvl Dy Y (dpN hℓ δ h0 hmono) m (p, k.2) j),
    vfn_conLvl Dx X (dpP hℓ δ h0 hmono) p k.1 j, hq'.ae (vfn_conLvl Dy Y (dpN hℓ δ h0 hmono) p k.2 j), vfn_cutC_dt hℓ hβ ha ha' h hG hh] with y e1 e2 e3 e4 hy
  obtain ⟨d, f1, f2⟩ := e4 hy
  refine ⟨d, ?_⟩
  rw [e1 hy]
  set A := conExpr Dx X j p y.2 (G y) (fderiv ℝ G y (0, 1)) with hA
  have hAe : SFT.Orbit.linAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) (fun y => colV X j (p, y.2)) y = A := by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => colV X j (p, y.2)) ((ContinuousLinearMap.toSpanSingleton ℝ (colT X j (p, y.2))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
      (hasDerivAt_colV X j p y.2).hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h3 : HasFDerivAt (fun x => Dx.J (p, x)) ((fderiv ℝ Dx.J (p, ((Dx.cylMap T c p + G) y).2)).comp (ContinuousLinearMap.inr ℝ P (ι → ℝ))) ((Dx.cylMap T c p + G) y).2 :=
      (Dx.smooth_J.differentiable (by simp) (p, ((Dx.cylMap T c p + G) y).2)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right p _)
    rw [SFT.Orbit.linAt, h1.fderiv, h3.fderiv, (Dx.fderiv_cylMap_add T c p d).2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, zero_smul, one_smul, zero_add]
    rfl
  rw [hAe]
  have g1 : y.1 < R / 2 + 1 → (SFT.Orbit.modP ℓ δ h0 hmono).vfn (m := m) (conLvl Dx X (dpP hℓ δ h0 hmono) m (p, k.1) j) y = A := fun hs => by
    rw [e2 hy.1, (f1 hs).1, (f1 hs).2, hk.conExpr_zero, sub_zero]
  have g2 : R / 2 - 1 < y.1 → (SFT.Orbit.modN ℓ δ h0 hmono).vfn (m := m) (conLvl Dy Y (dpN hℓ δ h0 hmono) m (p, k.2) j) (Neck.shT R ϑ y) = A := fun hs => by
    have h1 : (Neck.shT R ϑ y).1 ∈ Iio (0 : ℝ) := by simp only [Neck.shT, mem_Iio]; linarith [hy.2]
    obtain ⟨n, hn⟩ := rot_int ϑ y.2
    have h2 : (Neck.shT R ϑ y).2 = y.2 - ϑ + n := by simp only [Neck.shT]; rw [hn]
    rw [e3 h1, (f2 hs).1, (f2 hs).2, h2, conExpr_match hm hX, conExpr_match hm hX, hk.conExpr_zero, sub_zero]
  rcases lt_or_ge y.1 (R / 2 + 1) with hs | hs
  · rw [g1 hs]
    rcases lt_or_ge (R / 2 - 1) y.1 with hs' | hs'
    · rw [g2 hs', ← add_smul, add_sub_cancel, one_smul]
    · rw [hβ.one_of_le _ (by linarith), sub_self, zero_smul, add_zero, one_smul]
  · rw [g2 (by linarith), hβ.zero_of_ge (by linarith), zero_smul, zero_add, sub_zero, one_smul]

end Glue

/-! ## 3. The constants which `π_v` removes -/

namespace NeckData

variable [DecidableEq κ] (N : NeckData P (Option ι) κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma vfn_plat_fst (p : P) (m : ℕ) (c : κ → ℝ) : ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) →
    (SFT.Orbit.modP ℓ δ h0 hmono).vfn (m := m) (N.plat hℓ δ h0 hmono hβ p m c).1 y =
      F3 (β (y.1 - glLength (N.a p) / 2)) • ∑ j, c j • colV N.Xx j (p, y.2) := by
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0 hmono).fn (m := m) ((N.plat hℓ δ h0 hmono hβ p m c).1 i) y =
      ∑ j, N.Xx.B i j (p, y.2) * (SFT.Orbit.modP ℓ δ h0 hmono).fn (m := m) ((stepPair δ h0 hmono (isStep_F3 hβ) ℓ (N.a p) m c).1 j) y :=
    ae_all_iff.2 fun i => N.Xx.fn_lvl (SFT.Orbit.modP ℓ δ h0 hmono) (two_le_P δ h0 hmono hℓ) p m _ i
  have h2 : ∀ᵐ y ∂cyl, ∀ j, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0 hmono).fn (m := m) ((stepPair δ h0 hmono (isStep_F3 hβ) ℓ (N.a p) m c).1 j) y =
      c j * F3 (β (y.1 - glLength (N.a p) / 2)) := ae_all_iff.2 fun j => by
    set w := stepVec (isStep_F3 hβ) (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)
    filter_upwards [(SFT.Orbit.modP ℓ δ h0 hmono).fn_smul (m := m) (c j) ((SFT.Orbit.modP ℓ δ h0 hmono).π m w), (SFT.Orbit.modP ℓ δ h0 hmono).fn_π (m := m) w,
      val_stepVec (n := ℓ + m) (hd := δ_nonneg δ h0 hmono m) (isStep_F3 hβ) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)] with y e1 e2 e3 hy
    refine (e1 hy).trans (congrArg (c j * ·) ((e2 hy).trans ((e3 (by simpa using hy)).trans ?_)))
    rw [one_mul]
  filter_upwards [h1, h2] with y e1 e2 hy
  apply (vecE ι).symm.injective
  funext i
  refine (congrFun ((vecE ι).symm_apply_apply _) i).trans ((e1 i hy).trans ?_)
  rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e2 j hy, map_smul, Pi.smul_apply, colV, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
  ring

lemma vfn_plat_snd (p : P) (m : ℕ) (c : κ → ℝ) : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) →
    (SFT.Orbit.modN ℓ δ h0 hmono).vfn (m := m) (N.plat hℓ δ h0 hmono hβ p m c).2 y =
      F3 (β (-y.1 - glLength (N.a p) / 2)) • ∑ j, c j • colV N.Xy j (p, y.2) := by
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (m := m) ((N.plat hℓ δ h0 hmono hβ p m c).2 i) y =
      ∑ j, N.Xy.B i j (p, y.2) * (SFT.Orbit.modN ℓ δ h0 hmono).fn (m := m) ((stepPair δ h0 hmono (isStep_F3 hβ) ℓ (N.a p) m c).2 j) y :=
    ae_all_iff.2 fun i => N.Xy.fn_lvl (SFT.Orbit.modN ℓ δ h0 hmono) (two_le_N δ h0 hmono hℓ) p m _ i
  have h2 : ∀ᵐ y ∂cyl, ∀ j, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).fn (m := m) ((stepPair δ h0 hmono (isStep_F3 hβ) ℓ (N.a p) m c).2 j) y =
      c j * F3 (β (-y.1 - glLength (N.a p) / 2)) := ae_all_iff.2 fun j => by
    set w := stepVec (isStep_F3 hβ) (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)
    filter_upwards [(SFT.Orbit.modN ℓ δ h0 hmono).fn_smul (m := m) (c j) ((SFT.Orbit.modN ℓ δ h0 hmono).π m w), (SFT.Orbit.modN ℓ δ h0 hmono).fn_π (m := m) w,
      val_stepVec (n := ℓ + m) (hd := δ_nonneg δ h0 hmono m) (isStep_F3 hβ) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)] with y e1 e2 e3 hy
    refine (e1 hy).trans (congrArg (c j * ·) ((e2 hy).trans ((e3 (by simpa using hy)).trans ?_)))
    rw [neg_one_mul]
  filter_upwards [h1, h2] with y e1 e2 hy
  apply (vecE ι).symm.injective
  funext i
  refine (congrFun ((vecE ι).symm_apply_apply _) i).trans ((e1 i hy).trans ?_)
  rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e2 j hy, map_smul, Pi.smul_apply, colV, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
  ring

/-- **`⊕_a(plat c) = ∑ c_j X_j`.** -/
theorem glueZ_plat {p : P} (hp : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) (m : ℕ) (c : κ → ℝ) : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (N.a p)) →
    (modZ ℓ δ h0 hmono (glLength (N.a p))).vfn (glueZ ℓ δ h0 hmono hβ (glLength (N.a p)) (glTwist (N.a p)) m (N.plat hℓ δ h0 hmono hβ p m c)) y =
      ∑ j, c j • colV N.Xx j (p, y.2) := by
  set R := glLength (N.a p)
  set ϑ := glTwist (N.a p)
  filter_upwards [vfn_glueZ hβ R ϑ (N.plat hℓ δ h0 hmono hβ p m c), N.vfn_plat_fst hℓ hβ p m c,
    (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae (N.vfn_plat_snd hℓ hβ p m c)] with y e1 e2 e3 hy
  have h1 : (Neck.shT R ϑ y).1 ∈ Iio (0 : ℝ) := by simp only [Neck.shT, mem_Iio]; linarith [hy.2]
  obtain ⟨n, hn⟩ := rot_int ϑ y.2
  have h2 : (Neck.shT R ϑ y).2 = y.2 - ϑ + n := by simp only [Neck.shT]; rw [hn]
  have h3 : ∀ j, colV N.Xy j (p, y.2 - ϑ + n) = colV N.Xx j (p, y.2) := fun j => by
    have h : Function.Periodic (fun t => colV N.Xy j (p, t)) 1 := colV_periodic N.Xy j p
    have h4 : colV N.Xy j (p, y.2 - ϑ + n) = colV N.Xy j (p, y.2 - ϑ) := by simpa using h.int_mul n (y.2 - ϑ)
    rw [h4]; simp only [colV, N.match_X p hp ha]; rfl
  rw [e1 hy, e2 hy.1, e3 h1, h2]
  simp only [h3]
  rw [show -(Neck.shT R ϑ y).1 - glLength (N.a p) / 2 = -(y.1 - R / 2) by simp only [Neck.shT]; ring, smul_smul, smul_smul, ← add_smul]
  have h5 := beta_F3_add hβ (y.1 - R / 2)
  rw [show 1 - β (y.1 - R / 2) = β (-(y.1 - R / 2)) by have := hβ.symm (y.1 - R / 2); linarith]
  rw [h5, one_smul]

/-- The bound for the averages: `|∮ u(±R/2, t) dt| ≤ C e^{-δ_m R/2} ‖u‖_m`. -/
lemma exists_av_bound (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 →
    (∀ x : (scHalfPosOff ℓ δ h0 hmono) m, |(show ℝ from avX ℓ δ h0 hmono hℓ a m x)| ≤ C * Real.exp (-(δ m * (glLength a / 2))) * ‖x‖) ∧
    ∀ x : (scHalfNegOff ℓ δ h0 hmono) m, |(show ℝ from avY ℓ δ h0 hmono hℓ a m x)| ≤ C * Real.exp (-(δ m * (glLength a / 2))) * ‖x‖ := by
  obtain ⟨K, hK, h⟩ := Glue249.trH_abs_le (hd := δ_nonneg δ h0 hmono m) (by omega : 1 ≤ ℓ + m)
  refine ⟨K * Real.exp (δ m), by positivity, fun a ha ha' => ?_⟩
  have hR := glLength_half_pos ha ha'
  have e : ∀ σ : ℝ, |σ| = glLength a / 2 → K * Real.exp (-(δ m * (|σ| - 1))) = K * Real.exp (δ m) * Real.exp (-(δ m * (glLength a / 2))) := fun σ hσ => by
    rw [hσ, mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set B := K * Real.exp (δ m) * Real.exp (-(δ m * (glLength a / 2)))
    have hB : 0 ≤ B := by positivity
    obtain ⟨u, hu, hu'⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < ε / (B + 1) by positivity)
    have hu2 : qPo ℓ δ h0 hmono m u = x := hu
    have h1 := h (glLength a / 2) u
    rw [e _ (abs_of_pos hR), ← avX_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m u, hu2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hu'.le hB).trans ?_)
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set B := K * Real.exp (δ m) * Real.exp (-(δ m * (glLength a / 2)))
    have hB : 0 ≤ B := by positivity
    obtain ⟨u, hu, hu'⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < ε / (B + 1) by positivity)
    have hu2 : qNo ℓ δ h0 hmono m u = x := hu
    have h1 := h (-(glLength a / 2)) u
    rw [e _ (by rw [abs_neg, abs_of_pos hR]), ← avY_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha ha' m u, hu2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left hu'.le hB).trans ?_)
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- **`|λ(v, k)| ≤ C e^{-δ_m R/2} ‖k‖_m`** for `v` near `0`. -/
theorem exists_lam_bound (h1 : (0 : P) ∈ N.D) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∃ r > 0, ∀ v ∈ N.D, ‖v‖ < r → N.a v ≠ 0 → ∀ k : (pairSc ℓ δ h0 hmono (Option ι)) m,
    ‖N.lam hℓ δ h0 hmono v m k‖ ≤ C * Real.exp (-(δ m * (glLength (N.a v) / 2))) * ‖k‖ := by
  obtain ⟨K, hK, h⟩ := exists_av_bound (h0 := h0) (hmono := hmono) hℓ m
  obtain ⟨C, hC, r, hr, h2⟩ := exists_uniform_bound (N.isOpen_D.mem_nhds h1) (T := fun v => N.yOp hℓ δ h0 hmono v m) ((N.isScFam_yOp hℓ 0).famC m)
  refine ⟨K * C, by positivity, r, hr, fun v hv hvr ha k => ?_⟩
  have ha' : ‖N.a v‖ < 1 / 2 := (N.small v hv).trans (by norm_num)
  obtain ⟨g1, g2⟩ := h (N.a v) ha ha'
  set e := Real.exp (-(δ m * (glLength (N.a v) / 2)))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  set y := N.yOp hℓ δ h0 hmono v m k with hy
  have hyn : ‖y‖ ≤ C * ‖k‖ := h2 v hvr k
  have b1 : ‖y.1 j‖ ≤ C * ‖k‖ := (norm_le_pi_norm y.1 j).trans ((norm_fst_le y).trans hyn)
  have b2 : ‖y.2 j‖ ≤ C * ‖k‖ := (norm_le_pi_norm y.2 j).trans ((norm_snd_le y).trans hyn)
  rw [lam_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have c1 := (g1 (y.1 j)).trans (mul_le_mul_of_nonneg_left b1 (by positivity))
  have c2 := (g2 (y.2 j)).trans (mul_le_mul_of_nonneg_left b2 (by positivity))
  have c3 := abs_add_le (show ℝ from avX ℓ δ h0 hmono hℓ (N.a v) m (y.1 j)) (show ℝ from avY ℓ δ h0 hmono hℓ (N.a v) m (y.2 j))
  calc _ ≤ 1 / 2 * (K * e * (C * ‖k‖) + K * e * (C * ‖k‖)) := by gcongr; exact c3.trans (add_le_add c1 c2)
    _ = K * C * e * ‖k‖ := by ring

end NeckData

/-! ## 4. The family `𝓛'_v` -/

section Aux

lemma vfn_sum_smul {I : Set ℝ} {E : ScBanach} (M : SobModel I E) {m : ℕ} (s : Finset κ) (c : κ → ℝ) (w : κ → Option ι → E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn (∑ j ∈ s, c j • w j) y = ∑ j ∈ s, c j • M.vfn (w j) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.vfn_zero (ι := ι) m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm]
    filter_upwards [ih, M.vfn_add_smul (∑ j ∈ s, c j • w j) (w a) (c a)] with y e1 e2 hy
    rw [e2 hy, e1 hy, Finset.sum_insert ha, add_comm]

lemma linAt_sum {J : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} {w : ℝ × ℝ → SFT.Orbit.Tgt ι} {g : κ → ℝ × ℝ → SFT.Orbit.Tgt ι} {y : ℝ × ℝ}
    (hg : ∀ j, DifferentiableAt ℝ (g j) y) (c : κ → ℝ) :
    SFT.Orbit.linAt J w (fun y => ∑ j, c j • g j y) y = ∑ j, c j • SFT.Orbit.linAt J w (g j) y := by
  have h1 : fderiv ℝ (fun y => ∑ j, c j • g j y) y = ∑ j, c j • fderiv ℝ (g j) y :=
    (HasFDerivAt.fun_sum fun j _ => (hg j).hasFDerivAt.const_smul (c j)).fderiv
  simp only [SFT.Orbit.linAt, h1, _root_.sum_apply, _root_.smul_apply, Prod.snd_sum, Prod.smul_snd, map_sum, map_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← smul_add, smul_comm]

end Aux

section Neck

variable [DecidableEq κ] (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The linearization of the pair of the Cauchy–Riemann operators** at a smooth `w`, for the parameter `p`, as an sc-operator. -/
def linPairAt (p : P) {w : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hw : ∀ m, w ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) :
    ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)) where
  lvl m := (fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m) (p, (hw m).choose)).comp (ContinuousLinearMap.inr ℝ P _)
  incl_comm m x := by
    have e : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m (hw (m + 1)).choose = (hw m).choose := (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase_injective m (by
      rw [← ScScale.toBase_succ, (hw (m + 1)).choose_spec, (hw m).choose_spec])
    have g1 := ((pairSc ℓ δ h0.le hmono (Option ι)).incl m).hasFDerivAt.comp (p, (hw (m + 1)).choose)
      ((contDiff_crPair Dx Dy hℓ δ h0 hmono (m + 1)).differentiable (by simp) _).hasFDerivAt
    have g2 := ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).differentiable (by simp) (p, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m (hw (m + 1)).choose)).hasFDerivAt.comp (p, (hw (m + 1)).choose)
      (hasFDerivAt_fst.prodMk (((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m).hasFDerivAt.comp (p, (hw (m + 1)).choose) hasFDerivAt_snd))
    have g3 : (pairSc ℓ δ h0.le hmono (Option ι)).incl m ∘ crPair Dx Dy hℓ δ h0 hmono (m + 1) =
        crPair Dx Dy hℓ δ h0 hmono m ∘ fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (m + 1) => (x.1, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).incl m x.2) := funext fun x => incl_crPair Dx Dy hℓ δ h0 hmono m x.1 x.2
    rw [g3] at g1
    have g4 := congrArg (fun L : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (m + 1) →L[ℝ] _ => L (0, x)) (g1.unique g2)
    rw [e] at g4
    exact g4

variable {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- `linPair` is the case `p = 0`, `w = h₀`. -/
lemma linPairAt_zero : linPairAt Dx Dy hℓ δ h0 hmono 0 hh = linPair Dx Dy hℓ δ h0 hmono hh := rfl

include hh in
/-- `𝒞(a, h₀)` is smooth. -/
lemma cut_mem (a : ℂ) (m : ℕ) : gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a 0 h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m) :=
  ⟨gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m (hh m).choose, by rw [ScOperator.toBase_comm, (hh m).choose_spec]⟩

/-- **The family `𝓛'_v = π̂_{a(v)} D𝐋(a(v), v, ·)(h₀) + G_v`**: the linearization at the glued curve. -/
def linGlued (v : P) : ScOperator (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) (pairSc ℓ δ h0.le hmono (Option ι)) :=
  (rhoOp ℓ δ h0.le hmono hβ (N.a v)).comp ((linPairAt Dx Dy hℓ δ h0 hmono v (cut_mem δ h0 hmono hβ hh (N.a v))).comp
    (gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v))) + N.fillOp hℓ δ h0.le hmono hβ v

lemma choose_cut (a : ℂ) (m : ℕ) : (cut_mem δ h0 hmono hβ hh a m).choose = gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m (hh m).choose :=
  (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase_injective m (by
    rw [(cut_mem δ h0 hmono hβ hh a m).choose_spec, ScOperator.toBase_comm, (hh m).choose_spec])

/-- The derivative of `𝐋(a, p, ·)` in terms of `crPair`. -/
lemma fderiv_crGlue_eq (a : ℂ) (m : ℕ) (p : P) (h h' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fderiv ℝ (crGlue hℓ δ h0.le hmono hβ Dx Dy a m) (p, h) (0, h') = fderiv ℝ (crPair Dx Dy hℓ δ h0 hmono m)
      (p, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m h) (0, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m h') := by
  let C := gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) a m
  have hC : HasFDerivAt (fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => (x.1, C x.2))
      ((ContinuousLinearMap.fst ℝ P _).prod (C.comp (ContinuousLinearMap.snd ℝ P ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)))) (p, h) :=
    hasFDerivAt_fst.prodMk (C.hasFDerivAt.comp (p, h) hasFDerivAt_snd)
  have h1 := ((contDiff_crPair Dx Dy hℓ δ h0 hmono m).differentiable (by simp) (p, C h)).hasFDerivAt.comp (p, h) hC
  exact congrArg (fun A => A (0, h')) h1.fderiv

/-- **`𝓛'_v` on the level `m`.** -/
theorem linGlued_apply (v : P) (m : ℕ) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k = rhoOp ℓ δ h0.le hmono hβ (N.a v) m
      (fderiv ℝ (crGlue hℓ δ h0.le hmono hβ Dx Dy (N.a v) m) (v, (hh m).choose) (0, k)) + N.fillOp hℓ δ h0.le hmono hβ v m k := by
  rw [fderiv_crGlue_eq, ← choose_cut δ h0 hmono hβ hh (N.a v) m]; rfl

/-- **For `a(v) = 0`** the operator `𝓛'_v` is the linearization of the pair of operators at the broken curve `h₀`. -/
theorem linGlued_of_zero {v : P} (ha : N.a v = 0) (m : ℕ) (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k = linPairAt Dx Dy hℓ δ h0 hmono v hh m k := by
  rw [linGlued_apply, fderiv_crGlue_eq, ha, gluCut_zero, gluCut_zero, rhoOp_zero, N.fillOp_of_zero hℓ hβ ha, add_zero]; rfl

variable {Dx Dy}

/-- **The conditions on the data**, at the parameters with `a ≠ 0` over which the coefficients match: the Cauchy–Riemann data on the two half-cylinders agree, the cylinders are solutions, and the
loops `X_j` are in the kernel of the operator over the orbit. -/
structure IsCRNeck (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) (T : ℝ) : Prop where
  matching : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → Matching Dx Dy v (glTwist (N.a v))
  isHol : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → Dx.IsHol T v
  ker : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → IsKer Dx N.Xx v

variable {N} {T : ℝ} (hN : IsCRNeck N Dx Dy T)

/-- **The values of `𝓛'_v` on the glued cylinder.**  Let `a(v) ≠ 0`, and let `G`, `G'` be continuous on `(0,R) × (0,1)` and represent `⊕_a(h₀)`, `⊕_a(k)`.  Then `⊕̂_a(𝓛'_v k)` is
`½ (∂_s G' + J(v, w̄) ∂_t G' + (DJ(v, w̄) Ḡ') ∂_t w)`, `w = q_v + G`. -/
theorem glueZ_linGlued (hN : IsCRNeck N Dx Dy T) {v : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0) (c : ℝ) {m : ℕ} (k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) {G G' : ℝ × ℝ → SFT.Orbit.Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength (N.a v)) ×ˢ Ioo 0 1)) (hG' : ContinuousOn G' (Ioo 0 (glLength (N.a v)) ×ˢ Ioo 0 1))
    (hg : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (N.a v)) →
      (modZ (ℓ + 1) δ h0.le hmono (glLength (N.a v))).vfn (glueZ (ℓ + 1) δ h0.le hmono hβ (glLength (N.a v)) (glTwist (N.a v)) m (hh m).choose) y = G y)
    (hg' : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (N.a v)) →
      (modZ (ℓ + 1) δ h0.le hmono (glLength (N.a v))).vfn (glueZ (ℓ + 1) δ h0.le hmono hβ (glLength (N.a v)) (glTwist (N.a v)) m k) y = G' y) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (N.a v)) →
      (modZ ℓ δ h0.le hmono (glLength (N.a v))).vfn (glueZ ℓ δ h0.le hmono hβ (glLength (N.a v)) (glTwist (N.a v)) m (linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k)) y =
        SFT.Orbit.linAt (fun z => Dx.J (v, z)) (Dx.cylMap T c v + G) G' y := by
  have h1 := N.lt_half hv
  have h2 : glueZ ℓ δ h0.le hmono hβ (glLength (N.a v)) (glTwist (N.a v)) m (N.fillOp hℓ δ h0.le hmono hβ v m k) = 0 := by
    rw [← glueZ_rhoOp hβ ha h1, N.rhoOp_fillOp hℓ hβ hv, map_zero]
  rw [linGlued_apply, map_add, h2, add_zero, glueZ_rhoOp hβ ha h1]
  exact glueZ_fderiv_crGlue hℓ hβ ha (N.small v hv.1) (hN.matching v hv ha) (hN.isHol v hv ha) c _ k hG hG' hg hg'

/-- The pair of the elements `conLvl` for `X_j`. -/
def conPair (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) (m : ℕ) (x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) (j : κ) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  (conLvl Dx N.Xx (dpP hℓ δ h0.le hmono) m (x.1, x.2.1) j, conLvl Dy N.Xy (dpN hℓ δ h0.le hmono) m (x.1, x.2.2) j)

lemma contDiff_conPair (m : ℕ) (j : κ) : ContDiff ℝ ∞ fun x => conPair hℓ δ h0 hmono N Dx Dy m x j := by
  have h1 : ContDiff ℝ ∞ fun x : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => x.2 := contDiff_snd
  exact ((contDiff_conLvl Dx N.Xx (dpP hℓ δ h0.le hmono) m j).comp (contDiff_fst.prodMk (contDiff_fst.comp h1))).prodMk
    ((contDiff_conLvl Dy N.Xy (dpN hℓ δ h0.le hmono) m j).comp (contDiff_fst.prodMk (contDiff_snd.comp h1)))

/-- **The linearization at the glued curve on the part `k - π_v k` which the projection removes**: it is `∑ λ_j(v, k) π̂_a(conPair_j)`. -/
theorem rhoOp_fderiv_defect (hN : IsCRNeck N Dx Dy T) {v : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0) (m : ℕ) (h k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    rhoOp ℓ δ h0.le hmono hβ (N.a v) m (fderiv ℝ (crGlue hℓ δ h0.le hmono hβ Dx Dy (N.a v) m) (v, h) (0, k - N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m k)) =
      rhoOp ℓ δ h0.le hmono hβ (N.a v) m (∑ j, N.lam (ℓ := ℓ + 1) (by omega) δ h0.le hmono v m k j •
        conPair hℓ δ h0 hmono N Dx Dy m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) j) := by
  have h1 := N.lt_half hv
  have h4 := N.small v hv.1
  set c := N.lam (ℓ := ℓ + 1) (by omega) δ h0.le hmono v m k with hc
  set R := glLength (N.a v)
  set ϑ := glTwist (N.a v)
  refine eq_of_glueZ_eq hβ ha h1 m (rhoOp_idem hβ h1 m _) (rhoOp_idem hβ h1 m _) ?_
  rw [glueZ_rhoOp hβ ha h1, glueZ_rhoOp hβ ha h1]
  obtain ⟨G, hG, -, hg⟩ := exists_rep_glueZ (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (by omega) hβ R ϑ h
  have e1 : glueZ (ℓ + 1) δ h0.le hmono hβ R ϑ m (k - N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m k) =
      glueZ (ℓ + 1) δ h0.le hmono hβ R ϑ m (N.plat (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m c) := by
    rw [N.projOp_eq, map_sub, map_sub, glueZ_rhoOp hβ ha h1, sub_sub_cancel]
  have hV : ∀ j, ContDiff ℝ ∞ fun y : ℝ × ℝ => colV N.Xx j (v, y.2) := fun j => (contDiff_colV N.Xx j).comp (contDiff_const.prodMk contDiff_snd)
  have hG' : Continuous fun y : ℝ × ℝ => ∑ j, c j • colV N.Xx j (v, y.2) := continuous_finsetSum _ fun j _ => (hV j).continuous.const_smul (c j)
  have e2 := glueZ_fderiv_crGlue hℓ hβ ha h4 (hN.matching v hv ha) (hN.isHol v hv ha) 0 h (k - N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m k)
    hG.continuousOn hG'.continuousOn hg (by rw [e1]; exact N.glueZ_plat (by omega) hβ hv ha m c)
  have e3 : ∀ᵐ y ∂cyl, ∀ j, y.1 ∈ Ioo 0 R → _ := ae_all_iff.2 fun j => glueZ_conPair hℓ hβ ha h4 (hN.matching v hv ha) (N.match_X v hv ha) (hN.ker v hv ha) T 0 h hG.continuousOn hg j
  refine SobModel.vfn_ext (modZ ℓ δ h0.le hmono R) ?_
  rw [map_sum]
  simp only [map_smul]
  filter_upwards [e2, e3, vfn_sum_smul (modZ ℓ δ h0.le hmono R) (m := m) Finset.univ c fun j => glueZ ℓ δ h0.le hmono hβ R ϑ m
    (conPair hℓ δ h0 hmono N Dx Dy m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) j)] with y f1 f2 f3 hy
  rw [f1 hy, f3 hy, linAt_sum fun j => (hV j).differentiable (by simp) y]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (f2 j hy).2.symm

/-! ## 5. The comparison of the two families -/

/-- **`‖π̂_a D𝐋(a, v, ·)(h₀)(k - π_v k)‖_m ≤ C e^{-δ_m R/2} ‖k‖_m`** for `v` near `0`, `a = a(v)`, `R = φ(|a|)`: on every level the operator at the glued curve is small on the constants which
`π_v` removes, because the constants are in the kernel of the operator over the orbit and `|λ(v, k)| ≤ C e^{-δ_m R/2} ‖k‖_m`. -/
theorem cutProj_defect (hN : IsCRNeck N Dx Dy T) (h1 : (0 : P) ∈ N.D) (m : ℕ) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : ∃ C, 0 ≤ C ∧ ∃ r > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < r → N.a v ≠ 0 →
    ∀ k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m,
      ‖rhoOp ℓ δ h0.le hmono hβ (N.a v) m (fderiv ℝ (crGlue hℓ δ h0.le hmono hβ Dx Dy (N.a v) m) (v, h) (0, k - N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m k))‖ ≤
        C * Real.exp (-(δ m * (glLength (N.a v) / 2))) * ‖k‖ := by
  obtain ⟨C₁, hC₁, r₁, hr₁, g1⟩ := N.exists_lam_bound (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (by omega) h1 m
  obtain ⟨C₂, hC₂, r₂, hr₂, g2⟩ := exists_uniform_bound (N.isOpen_D.mem_nhds h1) (T := fun v => rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ (N.a v) m)
    ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  -- the elements `conPair_j` are bounded near `v = 0`
  have h2 : ContinuousAt (fun v => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) 0 := by
    have c1 := (N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m
    have c2 : ContinuousAt (fun q : P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a q.1) m q.2) (0, h) :=
      c1.continuousAt (prod_mem_nhds (N.isOpen_D.mem_nhds h1) univ_mem)
    exact ContinuousAt.comp (f := fun v : P => (v, h)) (x := 0) c2 (by fun_prop)
  have h3 : ∀ᶠ v in 𝓝 (0 : P), ∀ j, ‖conPair hℓ δ h0 hmono N Dx Dy m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) j‖ <
      ‖conPair hℓ δ h0 hmono N Dx Dy m (0, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m h) j‖ + 1 := by
    refine eventually_all.2 fun j => ?_
    have c3 : ContinuousAt (fun v => conPair hℓ δ h0 hmono N Dx Dy m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) j) 0 :=
      ContinuousAt.comp (f := fun v : P => (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h)) (x := 0)
        (contDiff_conPair hℓ δ h0 hmono m j).continuous.continuousAt (continuousAt_id.prodMk h2)
    exact c3.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r₃, hr₃, g3⟩ := Metric.eventually_nhds_iff.1 h3
  set B : κ → ℝ := fun j => ‖conPair hℓ δ h0 hmono N Dx Dy m (0, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m h) j‖ + 1
  refine ⟨C₂ * (C₁ * ∑ j, B j), by positivity, min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun v hv hvr ha k => ?_⟩
  have hv1 := hvr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 := hvr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv3 := hvr.trans_le (min_le_right _ _)
  rw [rhoOp_fderiv_defect hℓ δ h0 hmono hβ hN hv ha]
  set e := Real.exp (-(δ m * (glLength (N.a v) / 2)))
  have g4 := g1 v hv.1 hv1 ha k
  refine (g2 v hv2 _).trans ?_
  have g5 : ‖∑ j, N.lam (ℓ := ℓ + 1) (by omega) δ h0.le hmono v m k j • conPair hℓ δ h0 hmono N Dx Dy m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m h) j‖ ≤
      ∑ j, C₁ * e * ‖k‖ * B j := by
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans g4) (g3 (by rwa [dist_zero_right]) j).le (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left g5 hC₂.le).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

/-- `R(v) → ∞` for `v → 0`, `a(v) ≠ 0`. -/
lemma exists_exp_small (N : NeckData P (Option ι) κ) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0) {d : ℝ} (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ v, ‖v‖ < r → N.a v ≠ 0 → Real.exp (-(d * (glLength (N.a v) / 2))) ≤ η := by
  set S := -Real.log η / d
  have h2 : ∀ᶠ v in 𝓝 (0 : P), ‖N.a v‖ < stepRad S := by
    have h3 : ContinuousAt N.a 0 := (N.smooth_a.continuousOn).continuousAt (N.isOpen_D.mem_nhds h1)
    exact h3.norm.eventually (gt_mem_nhds (by change ‖N.a 0‖ < _; rw [ha, norm_zero]; exact stepRad_pos S))
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r, hr, fun v hv hav => ?_⟩
  have h5 := lt_half_glLength hav (h4 (by rwa [dist_zero_right]))
  rw [← Real.le_log_iff_exp_le hη]
  have h6 : S * d = -Real.log η := div_mul_cancel₀ _ hd.ne'
  nlinarith

/-- **`‖𝓛_v - 𝓛'_v‖_m → 0` for `v → 0`, on every level `m`.**  For every `ε > 0` there is an `r > 0` such that `‖𝓛_v k - 𝓛'_v k‖_m ≤ ε ‖k‖_m` for all `k` and all `v` in the partial quadrant with
`‖v‖ < r`, `a(v) = 0` included. -/
theorem linGlued_close (hN : IsCRNeck N Dx Dy T) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < r → ∀ k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m,
      ‖linFill N Dx Dy hℓ δ h0 hmono hβ hh v m k - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k‖ ≤ ε * ‖k‖ := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let F := crPair Dx Dy hℓ δ h0 hmono m
  let Γ : P → X m →L[ℝ] X m := fun v => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m
  let π : P → X m →L[ℝ] X m := fun v => N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m
  let ρ : P → (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m := fun v => rhoOp ℓ δ h0.le hmono hβ (N.a v) m
  set h := (hh m).choose
  have hD := N.isOpen_D.mem_nhds h1
  obtain ⟨C, hC, r₁, hr₁, g1⟩ := exists_uniform_bound hD (T := fun v => (Γ v).comp (π v)) ((isScFam_cutProj N hℓ δ h0 hmono hβ 0).famC m)
  obtain ⟨C', hC', r₂, hr₂, g2⟩ := exists_uniform_bound hD (T := ρ) ((N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ 0)).famC m)
  obtain ⟨K, hK, r₃, hr₃, g3⟩ := cutProj_defect hℓ δ h0 hmono hβ hN h1 m h
  obtain ⟨r₄, hr₄, g4⟩ := exists_exp_small N h1 ha (h0.trans_le (hmono.monotone (Nat.zero_le m))) (show 0 < ε / 2 / (K + 1) by positivity)
  -- the coefficients
  have hΓ : ContinuousAt (fun v => Γ v h) 0 := by
    have c1 := (N.isScFam_a (quarter_le_stepRad (by norm_num)) (isScFam_gluCut (ℓ := ℓ + 1) (h0 := h0.le) (hmono := hmono) (ι := Option ι) hβ 0)).famC m
    have c2 : ContinuousAt (fun q : P × X m => gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a q.1) m q.2) (0, h) := c1.continuousAt (prod_mem_nhds hD univ_mem)
    exact ContinuousAt.comp (f := fun v : P => (v, h)) (x := 0) c2 (by fun_prop)
  have hΓ0 : Γ 0 h = h := by change gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a 0) m h = h; rw [ha, gluCut_zero]
  have h3 : ContinuousAt (fun v => fderiv ℝ F (v, Γ v h)) 0 :=
    ContinuousAt.comp (f := fun v : P => (v, Γ v h)) (x := 0) (((contDiff_crPair Dx Dy hℓ δ h0 hmono m).continuous_fderiv (by simp)).continuousAt) (continuousAt_id.prodMk hΓ)
  set η := ε / 2 / (C' * C)
  have hη : 0 < η := by positivity
  have h4 : ∀ᶠ v in 𝓝 (0 : P), ‖fderiv ℝ F (0, h) - fderiv ℝ F (v, Γ v h)‖ < η := by
    have g := (h3.const_sub (fderiv ℝ F (0, h))).norm.eventually (gt_mem_nhds (a := η) (by change ‖_ - fderiv ℝ F (0, Γ 0 h)‖ < η; rw [hΓ0, sub_self, norm_zero]; exact hη))
    exact g
  obtain ⟨r₅, hr₅, g5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨min (min (min r₁ r₂) (min r₃ r₄)) r₅, by positivity, fun v hv hvr k => ?_⟩
  have hv0 := hvr.trans_le (min_le_left _ _)
  have hv1 := hv0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 := hv0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hv3 := hv0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv4 := hv0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hv5 := hvr.trans_le (min_le_right _ _)
  set A := fderiv ℝ F (0, h)
  set A' := fderiv ℝ F (v, Γ v h)
  -- the part from the constants
  have hE : ‖ρ v (A' (0, Γ v (k - π v k)))‖ ≤ ε / 2 * ‖k‖ := by
    by_cases hav : N.a v = 0
    · have e : π v k = k := N.projOp_of_zero _ hβ hav m k
      have e2 : ((0 : P), Γ v (k - π v k)) = 0 := by rw [e, sub_self, map_zero]; rfl
      rw [e2, map_zero, map_zero, norm_zero]; positivity
    · have e1 := g3 v hv hv3 hav k
      rw [fderiv_crGlue_eq] at e1
      refine e1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg k))
      refine (mul_le_mul_of_nonneg_left (g4 v hv4 hav) hK).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have e3 : linFill N Dx Dy hℓ δ h0 hmono hβ hh v m k - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k =
      ρ v ((A - A') (0, Γ v (π v k))) - ρ v (A' (0, Γ v (k - π v k))) := by
    have f1 : linFill N Dx Dy hℓ δ h0 hmono hβ hh v m k = ρ v (A (0, Γ v (π v k))) + N.fillOp hℓ δ h0.le hmono hβ v m k := rfl
    have f3 : A' (0, Γ v k) = A' (0, Γ v (π v k)) + A' (0, Γ v (k - π v k)) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, ← map_add, add_sub_cancel]
    have f2 : linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k = ρ v (A' (0, Γ v k)) + N.fillOp hℓ δ h0.le hmono hβ v m k := by
      rw [linGlued_apply, fderiv_crGlue_eq]
    have f4 : ρ v ((A - A') (0, Γ v (π v k))) = ρ v (A (0, Γ v (π v k))) - ρ v (A' (0, Γ v (π v k))) := by rw [_root_.sub_apply, map_sub]
    rw [f1, f2, f3, (ρ v).map_add, f4]; abel
  rw [e3]
  have h6 : ‖(A - A') ((0 : P), Γ v (π v k))‖ ≤ η * (C * ‖k‖) := by
    refine ((A - A').le_opNorm _).trans (mul_le_mul (g5 (by rwa [dist_zero_right])).le ?_ (norm_nonneg _) hη.le)
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact g1 v hv1 k
  have h7 : ‖ρ v ((A - A') (0, Γ v (π v k)))‖ ≤ ε / 2 * ‖k‖ := by
    refine (g2 v hv2 _).trans ((mul_le_mul_of_nonneg_left h6 hC'.le).trans (le_of_eq ?_))
    simp only [η]; field_simp
  refine (norm_sub_le _ _).trans ((add_le_add h7 hE).trans (le_of_eq (by ring)))

/-- **The contraction estimate with the family `𝓛'_v`**: on every level `m`, for every `ε > 0`, for `v` in the partial quadrant near `0` and small `k`, `k'`:
`𝐟(v, k) - 𝐟(v, k') = 𝓛'_v(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`. -/
theorem fill_contraction_glued (hN : IsCRNeck N Dx Dy T) (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (h1 : (0 : P) ∈ N.D) (ha : N.a 0 = 0) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v ∈ N.D ∩ N.C, ‖v‖ < r → ∀ k k' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m, ‖k‖ < r → ‖k'‖ < r → ∃ e : (pairSc ℓ δ h0.le hmono (Option ι)) m, ‖e‖ ≤ ε * ‖k - k'‖ ∧
      (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k) -
        (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, (pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m k') =
      linGlued N Dx Dy hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m (k - k')) + (pairSc ℓ δ h0.le hmono (Option ι)).toBase m e := by
  obtain ⟨r, hr, g1⟩ := fill_contraction N Dx Dy hℓ δ h0 hmono hβ hh hF h1 ha m (half_pos hε)
  obtain ⟨r', hr', g2⟩ := linGlued_close hℓ δ h0 hmono hβ hh hN h1 ha m (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv hvr k k' hk hk' => ?_⟩
  obtain ⟨e, he, e1⟩ := g1 v (hvr.trans_le (min_le_left _ _)) k k' (hk.trans_le (min_le_left _ _)) (hk'.trans_le (min_le_left _ _))
  have g3 := g2 v hv (hvr.trans_le (min_le_right _ _)) (k - k')
  refine ⟨e + (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m (k - k') - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m (k - k')), ?_, ?_⟩
  · exact (norm_add_le _ _).trans ((add_le_add he g3).trans (le_of_eq (by ring)))
  · have g4 : ∀ z, (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (linFill N Dx Dy hℓ δ h0 hmono hβ hh v m z - linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m z) =
        linFill N Dx Dy hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m z) -
          linGlued N Dx Dy hℓ δ h0 hmono hβ hh v 0 ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m z) := fun z => by
      rw [map_sub, (linFill N Dx Dy hℓ δ h0 hmono hβ hh v).toBase_comm, (linGlued N Dx Dy hℓ δ h0 hmono hβ hh v).toBase_comm]
    rw [e1, map_add, g4]
    abel

end Neck

end SFT.Filler
