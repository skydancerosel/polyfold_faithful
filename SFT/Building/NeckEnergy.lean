import SFT.Building.FiltrationPeriods
import SFT.Orbit.CylinderDecayTarget
import GWMemoir.General.LoopInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A bound for the energy of holomorphic cylinders from the area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.3 (the energies) and Lemma 5.15 in the sense that a bound of the `ω`-area and
of the periods bounds the `λ`-energy. The argument is ours.

`(a, u)` is a `J̃`-holomorphic cylinder in `ℝ × Q`, `Q` closed. For an increasing function `φ` with values in a bounded interval
`d(φ(a) u^*λ) = φ'(a) |∇a|² ds dt + φ(a) u^*dλ`, and `|u^*dλ| ≤ C u^*ω`, as `R` is in the kernel of `dλ`. Here `φ = arctan(· - c)`, so that `φ' = 1/(1 + (· - c)²)`.

* `exists_prim_at`: the form `λ` extended to the space in which `Q` is embedded.
* `green_normed`: Stokes' theorem on a rectangle.
* `cylOm`: the density of `u^*ω`; `exists_dlam_le`: `|u^*dλ| ≤ C u^*ω`.
* **`exists_energy_bound`**: `∫ |∇a|²/(1 + (a - c)²) ≤ C (∫ u^*ω + ∫ |a_s(s₀, t)| dt + ∫ |a_s(s₁, t)| dt)`, over `[s₀, s₁] × S¹`, with `C` which depends on `(λ, ω)` and `J` only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Stokes' theorem -/

section Green

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Stokes' theorem on a rectangle**, for maps to a normed space. -/
theorem green_normed (P : AreaPrim V) {F : ℝ × ℝ → V} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O) {a b c d : ℝ} (hsub : uIcc a b ×ˢ uIcc c d ⊆ O) :
    ∫ s in a..b, ∫ t in c..d, P.om (F (s, t)) (fderiv ℝ F (s, t) (1, 0)) (fderiv ℝ F (s, t) (0, 1)) =
      ((∫ t in c..d, P.lam (F (b, t)) (fderiv ℝ F (b, t) (0, 1))) - ∫ t in c..d, P.lam (F (a, t)) (fderiv ℝ F (a, t) (0, 1))) -
      ((∫ s in a..b, P.lam (F (s, d)) (fderiv ℝ F (s, d) (1, 0))) - ∫ s in a..b, P.lam (F (s, c)) (fderiv ℝ F (s, c) (1, 0))) := by
  let T := toEuclidean (E := V)
  let P' := primPull (T.symm : EuclideanSpace ℝ (Fin (finrank ℝ V)) →L[ℝ] V) P
  have hF' : ContDiffOn ℝ 2 (fun x => T (F x)) O := T.contDiff.comp_contDiffOn hF
  have h := AreaPrimGreen.green P' hO hF' hsub
  have h1 : ∀ x ∈ O, ∀ v, fderiv ℝ (fun x => T (F x)) x v = T (fderiv ℝ F x v) := fun x hx v => by
    have := (T.hasFDerivAt.comp x ((hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] _ => L v) this
  have h2 : ∀ x ∈ O, ∀ v, P'.lam (T (F x)) (fderiv ℝ (fun x => T (F x)) x v) = P.lam (F x) (fderiv ℝ F x v) := fun x hx v => by
    rw [h1 x hx]
    change P.lam (T.symm (T (F x))) (T.symm (T _)) = _
    rw [T.symm_apply_apply, T.symm_apply_apply]
  have h3 : ∀ x ∈ O, P'.om (T (F x)) (fderiv ℝ (fun x => T (F x)) x (1, 0)) (fderiv ℝ (fun x => T (F x)) x (0, 1)) = P.om (F x) (fderiv ℝ F x (1, 0)) (fderiv ℝ F x (0, 1)) := fun x hx => by
    rw [h1 x hx, h1 x hx]
    change P.om (T.symm (T (F x))) (T.symm (T _)) (T.symm (T _)) = _
    rw [T.symm_apply_apply, T.symm_apply_apply, T.symm_apply_apply]
  have e1 : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc c d, (s, t) ∈ O := fun s hs t ht => hsub ⟨hs, ht⟩
  rw [intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht => h3 _ (e1 s hs t ht),
    intervalIntegral.integral_congr fun t ht => h2 _ (e1 b right_mem_uIcc t ht) _, intervalIntegral.integral_congr fun t ht => h2 _ (e1 a left_mem_uIcc t ht) _,
    intervalIntegral.integral_congr fun s hs => h2 _ (e1 s hs d right_mem_uIcc) _, intervalIntegral.integral_congr fun s hs => h2 _ (e1 s hs c left_mem_uIcc) _] at h
  exact h

/-- An iterated integral over a rectangle. -/
theorem integral_rect {g : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    ∫ s in a..b, ∫ t in c..d, g (s, t) = ∫ p in Icc a b ×ˢ Icc c d, g p := by
  rw [Measure.volume_eq_prod, setIntegral_prod _ (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)), intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

end Green

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 2. The extension of `λ` -/

section Global

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {l : Form E Q 1}

/-- **A primitive on `V` which extends `λ`**, at the points of `Q`: `e^*λ_V = λ`, `e^*dλ_V = dλ`. -/
theorem exists_prim_at [CompactSpace Q] [Nonempty Q] (hl : IsSmoothForm l) {e : Q → V} (he : IsProperEmbedding E e) : ∃ A : AreaPrim V,
    (∀ q (v : E), A.lam (e q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = l q ![v]) ∧
      ∀ q (v w : E), A.om (e q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) w) = dForm l q ![v, w] := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction he
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e := he.contMDiff
  have hπ : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y := fun y hy => a3.contMDiffAt (hO.mem_nhds hy)
  have hA : IsCompact (range e) := isCompact_range hes.continuous
  have hAO : range e ⊆ O := by rintro _ ⟨q, rfl⟩; exact a1 q
  obtain ⟨K, hK, hAK, hKO⟩ := exists_compact_between hA hO hAO
  obtain ⟨K', hK', hKK', hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ V) (n := ⊤) isOpen_interior hK.isClosed hKK'
  have hχ : ContDiff ℝ ∞ χ := h1.contDiff
  have hχs : tsupport χ ⊆ O := (closure_minimal (h3.1.subset.trans interior_subset) hK'.isClosed).trans hKO'
  set lV : V → V →L[ℝ] ℝ := fun y => χ y • oneL V (pullV π l y) with hlV
  have hs : ContDiff ℝ ∞ lV := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((oneL V).contDiff.contDiffAt.comp y (contDiffAt_pullV hl (hπ y (hχs hy))))
    · refine contDiffAt_const (c := (0 : V →L[ℝ] ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp only [hlV, hz, Pi.zero_apply, zero_smul]
  have hnear : ∀ q, lV =ᶠ[𝓝 (e q)] fun y => oneL V (pullV π l y) := fun q => by
    filter_upwards [isOpen_interior.mem_nhds (hAK ⟨q, rfl⟩)] with y hy
    simp only [hlV, (h3.2 y).1 (interior_subset hy), one_smul]
  have hom : ∀ q a b, (primOf hs).om (e q) a b = pullV π (dForm l) (e q) ![a, b] := fun q a b => by
    have hd : DifferentiableAt ℝ (pullV π l) (e q) := (contDiffAt_pullV hl (hπ _ (a1 q))).differentiableAt (by simp)
    have b1 : ∀ a b, fderiv ℝ lV (e q) a b = fderiv ℝ (pullV π l) (e q) a ![b] := fun a b => by
      have b2 : fderiv ℝ lV (e q) = (oneL V).comp (fderiv ℝ (pullV π l) (e q)) := by
        rw [(hnear q).fderiv_eq]; exact ((oneL V).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
      rw [b2]; exact oneL_apply _ _
    rw [primOf_om, b1, b1, ← extDeriv_one_apply hd, extDeriv_pullV hl (hπ _ (a1 q))]
  have hinv : ∀ q (v : E), (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (e q) : V →L[ℝ] E) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e q : E →L[ℝ] V) v) = v := fun q v => by
    have b3 := ((hπ _ (a1 q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hes q).mdifferentiableAt (by simp)).hasMFDerivAt
    have b4 : π ∘ e = id := funext a2
    rw [b4] at b3
    exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b3 (hasMFDerivAt_id q))
  refine ⟨primOf hs, fun q v => ?_, fun q v w => ?_⟩
  · have b1 : (primOf hs).lam (e q) = oneL V (pullV π l (e q)) := (hnear q).self_of_nhds
    rw [b1]
    refine (oneL_apply _ _).trans ((pullV_one _ _ _ _).trans ?_)
    rw [a2]
    exact congrArg (fun x : E => l q ![x]) (hinv q v)
  · refine (hom _ _ _).trans ((pullV_two _ _ _ _ _).trans ?_)
    rw [a2]
    exact congrArg₂ (fun x y : E => dForm l q ![x, y]) (hinv q v) (hinv q w)

end Global

/-! ## 3. The densities -/

/-- The differential of a map on the plane. -/
def dPl (u : ℝ × ℝ → Q) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p

theorem hasMFDerivAt_dPl {u : ℝ × ℝ → Q} {p : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p (dPl u p : ℝ × ℝ →L[ℝ] E) := hu.hasMFDerivAt

variable (H) in
/-- The density `ω(u_s, u_t)` of `u^*ω`. -/
def cylOm (u : ℝ × ℝ → Q) (p : ℝ × ℝ) : ℝ :=
  H.om (u p) ![(dPl u p (1, 0) : E), (dPl u p (0, 1) : E)]

/-- **`|dλ(v, Jv)| ≤ C ω(v, Jv)`**, also for vectors with a component in the direction of `R`. -/
theorem exists_dlam_le [CompactSpace Q] (J : H.CompatibleJ) : ∃ C, 0 < C ∧ ∀ (q : Q) (v : E) (r : ℝ),
    |dForm H.lam q ![r • H.reeb q - J.J q v, v]| ≤ C * H.om q ![r • H.reeb q - J.J q v, v] ∧ 0 ≤ H.om q ![r • H.reeb q - J.J q v, v] := by
  obtain ⟨ε, hε, h⟩ := J.exists_isAdmissibleFor
  refine ⟨ε⁻¹, inv_pos.2 hε, fun q v r => ?_⟩
  set k := H.lam q ![v] with hk
  set w := v - k • H.reeb q with hw
  have hwx : w ∈ H.xi q := H.sub_mem_xi q v
  have hJ : J.J q v = J.J q w := by rw [hw, map_sub, map_smul, J.reeb, smul_zero, sub_zero]
  have hv : v = w + k • H.reeb q := by rw [hw]; abel
  have red : ∀ B : E [⋀^Fin 2]→L[ℝ] ℝ, (∀ x, B ![H.reeb q, x] = 0) → (∀ x, B ![x, H.reeb q] = 0) → B ![r • H.reeb q - J.J q v, v] = B ![w, J.J q w] := fun B h1 h2 => by
    have h3 : B ![w, J.J q w] = -B ![J.J q w, w] := two_swap _ _ _
    simp only [← twoL_apply] at h1 h2 h3 ⊢
    rw [hJ, h3]
    conv_lhs => rw [hv]
    simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.smul_apply, h1, h2, smul_zero, zero_sub, neg_zero, add_zero]
  rw [red _ (H.dlam_reeb q) (H.dlam_reeb' q), red _ (H.om_reeb q) (H.om_reeb' q)]
  rcases eq_or_ne w 0 with h0 | h0
  · have : ∀ B : E [⋀^Fin 2]→L[ℝ] ℝ, B ![w, J.J q w] = 0 := fun B => by rw [← twoL_apply, h0, map_zero]; rfl
    rw [this, this]; simp
  · have h1 := h ε (abs_of_pos hε).le q w hwx h0
    have h2 := h (-ε) (by rw [abs_neg, abs_of_pos hε]) q w hwx h0
    refine ⟨?_, (J.pos q w hwx h0).le⟩
    rw [← div_eq_inv_mul, le_div_iff₀ hε, show ∀ x : ℝ, |x| * ε = |ε * x| from fun x => by rw [abs_mul, abs_of_pos hε, mul_comm]]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## 4. The bound -/

theorem IsJCyl.jeq {J : H.CompatibleJ} {I : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) {p : ℝ × ℝ} (hp : p.1 ∈ I) :
    ∃ D : ℝ × ℝ →L[ℝ] E, D = dPl u p ∧ fderiv ℝ a p (1, 0) = H.lam (u p) ![D (0, 1)] ∧ fderiv ℝ a p (0, 1) = -H.lam (u p) ![D (1, 0)] ∧
      D (1, 0) = (-fderiv ℝ a p (0, 1)) • H.reeb (u p) - J.J (u p) (D (0, 1)) := by
  refine ⟨dPl u p, rfl, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] E, D = dPl u p := ⟨_, rfl⟩
  have h := hu.eq p ⟨hp, mem_univ _⟩
  rw [J.Jtilde_apply] at h
  rw [← hD]
  have h1 : fderiv ℝ a p (1, 0) + -H.lam (u p) ![D (0, 1)] = 0 := by rw [hD]; exact congrArg Prod.fst h
  have h2 : D (1, 0) + (fderiv ℝ a p (0, 1) • H.reeb (u p) + J.J (u p) (D (0, 1))) = 0 := by rw [hD]; exact congrArg Prod.snd h
  have h3 : D (1, 0) = (-fderiv ℝ a p (0, 1)) • H.reeb (u p) - J.J (u p) (D (0, 1)) := by
    rw [eq_neg_of_add_eq_zero_left h2, neg_smul]; abel
  refine ⟨by linarith, ?_, h3⟩
  have h4 : H.lam (u p) ![J.J (u p) (D (0, 1))] = 0 := H.mem_xi.1 (J.mem_xi _ _)
  rw [h3, ← oneL_apply, map_sub, map_smul, oneL_apply, oneL_apply, H.lam_reeb, h4]; simp

/-- **The bound for the energy.** -/
theorem exists_energy_bound [T2Space Q] [CompactSpace Q] (J : H.CompatibleJ) : ∃ C, 0 < C ∧ ∀ (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q), IsOpen I → IsJCyl J I a u → ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ → Icc s₀ s₁ ⊆ I →
    ∀ τ c : ℝ, ∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), (1 + (a p - c) ^ 2)⁻¹ * (fderiv ℝ a p (1, 0) ^ 2 + fderiv ℝ a p (0, 1) ^ 2) ≤
      C * ((∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u p) + (∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)|) + ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)|) := by
  obtain ⟨C, hC, hle⟩ := exists_dlam_le J
  refine ⟨2 * (C + 1), by positivity, fun I a u hI hu s₀ s₁ hs hsI τ c => ?_⟩
  have : Nonempty Q := ⟨u 0⟩
  obtain ⟨N, e, he⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨A, hA1', hA2'⟩ := exists_prim_at H.smooth_lam he
  have hA1 : ∀ q (v : E), A.lam (e q) (dEmb (V := RN N) E e q v) = H.lam q ![v] := hA1'
  have hA2 : ∀ q (v w : E), A.om (e q) (dEmb (V := RN N) E e q v) (dEmb (V := RN N) E e q w) = dForm H.lam q ![v, w] := hA2'
  set O : Set (ℝ × ℝ) := I ×ˢ univ with hO
  have hOo : IsOpen O := hI.prod isOpen_univ
  set F : ℝ × ℝ → ℝ × RN N := fun p => (Real.arctan (a p - c), e (u p)) with hF
  have hes : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ e := he.contMDiff
  have hus : ContDiffOn ℝ ∞ (fun p => e (u p)) O := (hes.comp_contMDiffOn hu.smooth_u).contDiffOn
  have hFs : ContDiffOn ℝ ∞ F O := (Real.contDiff_arctan.comp_contDiffOn (hu.smooth_a.sub contDiffOn_const)).prodMk hus
  have hφ : ∀ x, |Real.arctan x| ≤ 2 := fun x => by
    have h1 := Real.arctan_lt_pi_div_two x
    have h2 := Real.neg_pi_div_two_lt_arctan x
    have h3 := Real.pi_le_four
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsub : Icc s₀ s₁ ×ˢ Icc τ (τ + 1) ⊆ O := prod_mono hsI (subset_univ _)
  -- the derivative of `F`
  have hdF : ∀ p ∈ O, ∀ v, fderiv ℝ F p v = ((1 + (a p - c) ^ 2)⁻¹ * fderiv ℝ a p v, dEmb (V := RN N) E e (u p) (dPl u p v)) := fun p hp v => by
    have h1 : HasFDerivAt a (fderiv ℝ a p) p := ((hu.smooth_a.contDiffAt (hOo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 := (Real.hasDerivAt_arctan (a p - c)).comp_hasFDerivAt p (h1.sub_const c)
    have h3 : HasFDerivAt (fun p => e (u p)) ((dEmb (V := RN N) E e (u p)).comp (dPl u p)) p :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hes (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p ((hu.smooth_u.contMDiffAt (hOo.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt)
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × RN N => L v) (h2.prodMk h3).fderiv).trans (Prod.ext ?_ rfl)
    simp
  -- the two sides
  set P := mulPrim A with hP
  set G : ℝ × ℝ → ℝ := fun p => (1 + (a p - c) ^ 2)⁻¹ * (fderiv ℝ a p (1, 0) ^ 2 + fderiv ℝ a p (0, 1) ^ 2) with hG
  set Λ : ℝ × ℝ → ℝ := fun p => P.om (F p) (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, 1)) with hΛ
  have hlam : ∀ p ∈ O, ∀ v, P.lam (F p) (fderiv ℝ F p v) = Real.arctan (a p - c) * H.lam (u p) ![(dPl u p v : E)] := fun p hp v => by
    rw [hdF p hp, ← hA1]; rfl
  have hpt : ∀ p ∈ O, G p ≤ Λ p + 2 * C * cylOm H u p := fun p hp => by
    obtain ⟨D, hD, d1, d2, d3⟩ := hu.jeq hp.1
    have h1 : Λ p = G p + Real.arctan (a p - c) * dForm H.lam (u p) ![D (1, 0), D (0, 1)] := by
      rw [hΛ, hG]
      simp only
      rw [hdF p hp, hdF p hp, ← hD]
      refine (mulPrim_om A _ _ _ _ _ _).trans ?_
      rw [hA1, hA1, hA2, ← d1, show H.lam (u p) ![D (1, 0)] = -fderiv ℝ a p (0, 1) by linarith]
      ring
    have h2 : cylOm H u p = H.om (u p) ![D (1, 0), D (0, 1)] := by rw [cylOm, ← hD]
    have h3 := hle (u p) (D (0, 1)) (-fderiv ℝ a p (0, 1))
    rw [← d3] at h3
    rw [h1, h2]
    have h4 : |Real.arctan (a p - c) * dForm H.lam (u p) ![D (1, 0), D (0, 1)]| ≤ 2 * (C * H.om (u p) ![D (1, 0), D (0, 1)]) := by
      rw [abs_mul]; exact mul_le_mul (hφ _) h3.1 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.1 h4).1]
  -- continuity
  have hda : ContinuousOn (fderiv ℝ a) O := hu.smooth_a.continuousOn_fderiv_of_isOpen hOo (by simp)
  have hdFc : ContinuousOn (fderiv ℝ F) O := hFs.continuousOn_fderiv_of_isOpen hOo (by simp)
  have cG : ContinuousOn G O := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ (continuousOn_const.add ((hu.smooth_a.continuousOn.sub continuousOn_const).pow 2)) fun p _ => by positivity) ?_
    exact ((hda.clm_apply continuousOn_const).pow 2).add ((hda.clm_apply continuousOn_const).pow 2)
  have cΛ : ContinuousOn Λ O := ((P.cont_om.comp_continuousOn hFs.continuousOn).clm_apply (hdFc.clm_apply continuousOn_const)).clm_apply (hdFc.clm_apply continuousOn_const)
  have cω : ContinuousOn (cylOm H u) O := by
    obtain ⟨Oπ, π, hOπ, b1, b2, b3⟩ := exists_open_retraction he
    have h1 : ∀ p ∈ O, cylOm H u p = pullV π H.om (e (u p)) ![fderiv ℝ (fun p => e (u p)) p (1, 0), fderiv ℝ (fun p => e (u p)) p (0, 1)] := fun p hp => by
      have h3 : HasFDerivAt (fun p => e (u p)) ((dEmb (V := RN N) E e (u p)).comp (dPl u p)) p :=
        hasMFDerivAt_iff_hasFDerivAt.1 (((hes (u p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p ((hu.smooth_u.contMDiffAt (hOo.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt)
      have hinv : ∀ q (v : E), (mfderiv 𝓘(ℝ, RN N) 𝓘(ℝ, E) π (e q) : RN N →L[ℝ] E) (dEmb (V := RN N) E e q v) = v := fun q v => by
        have b4 := ((b3.contMDiffAt (hOπ.mem_nhds (b1 q))).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hes q).mdifferentiableAt (by simp)).hasMFDerivAt
        have b5 : π ∘ e = id := funext b2
        rw [b5] at b4
        exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b4 (hasMFDerivAt_id q))
      rw [h3.fderiv]
      refine Eq.trans ?_ (pullV_two _ _ _ _ _).symm
      rw [b2]
      exact (congrArg₂ (fun x y : E => H.om (u p) ![x, y]) (hinv (u p) _) (hinv (u p) _)).symm
    have h2 : ContinuousOn (fun p => twoL (RN N) (pullV π H.om (e (u p)))) O := fun p hp => by
      have h3 : ContinuousAt (pullV π H.om) (e (u p)) := (contDiffAt_pullV H.smooth_om (b3.contMDiffAt (hOπ.mem_nhds (b1 _)))).continuousAt
      exact ((twoL (RN N)).continuous.continuousAt.comp_continuousWithinAt (h3.comp_continuousWithinAt (f := fun p => e (u p)) (hus.continuousOn p hp)))
    have hduc : ContinuousOn (fderiv ℝ fun p => e (u p)) O := hus.continuousOn_fderiv_of_isOpen hOo (by simp)
    refine ((h2.clm_apply (hduc.clm_apply (continuousOn_const (c := (1, 0))))).clm_apply (hduc.clm_apply (continuousOn_const (c := (0, 1))))).congr fun p hp => ?_
    rw [h1 p hp]; exact (twoL_apply _ _ _).symm
  have hcpt : IsCompact (Icc s₀ s₁ ×ˢ Icc τ (τ + 1)) := isCompact_Icc.prod isCompact_Icc
  have hi : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g O → IntegrableOn g (Icc s₀ s₁ ×ˢ Icc τ (τ + 1)) := fun h => (h.mono hsub).integrableOn_compact hcpt
  -- Stokes
  have hτ : τ ≤ τ + 1 := by linarith
  have hst := green_normed P hOo (hFs.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)) (a := s₀) (b := s₁) (c := τ) (d := τ + 1) (by rwa [uIcc_of_le hs, uIcc_of_le hτ])
  rw [integral_rect hs hτ (cΛ.mono hsub)] at hst
  have hper : ∀ s, P.lam (F (s, τ + 1)) (fderiv ℝ F (s, τ + 1) (1, 0)) = P.lam (F (s, τ)) (fderiv ℝ F (s, τ) (1, 0)) := fun s => by
    have h1 : ∀ p : ℝ × ℝ, F (p + (0, 1)) = F p := fun p => by
      have h2 : p + (0, 1) = (p.1, p.2 + 1) := by ext <;> simp
      rw [h2, hF]; simp only [hu.per_a, hu.per_u]
    have h2 : fderiv ℝ F ((s, τ) + (0, 1)) = fderiv ℝ F (s, τ) := by rw [← fderiv_comp_add_right]; exact congrArg (fun f => fderiv ℝ f (s, τ)) (funext h1)
    have h3 : ((s, τ) + (0, 1) : ℝ × ℝ) = (s, τ + 1) := by ext <;> simp
    rw [← h3, h2, h1]
  rw [intervalIntegral.integral_congr fun s _ => hper s, sub_self, sub_zero] at hst
  -- the terms on the boundary
  have hbd : ∀ s ∈ Icc s₀ s₁, |∫ t in τ..τ + 1, P.lam (F (s, t)) (fderiv ℝ F (s, t) (0, 1))| ≤ 2 * ∫ t in τ..τ + 1, |fderiv ℝ a (s, t) (1, 0)| := fun s hs' => by
    have h1 : ∀ t, P.lam (F (s, t)) (fderiv ℝ F (s, t) (0, 1)) = Real.arctan (a (s, t) - c) * fderiv ℝ a (s, t) (1, 0) := fun t => by
      obtain ⟨D, hD, d1, -, -⟩ := hu.jeq (p := (s, t)) (hsI hs')
      rw [hlam _ ⟨hsI hs', mem_univ _⟩, ← hD, d1]
    have hline : Continuous fun t : ℝ => fderiv ℝ a (s, t) (1, 0) := continuousOn_univ.1 ((hda.clm_apply continuousOn_const).comp (by fun_prop) fun t _ => ⟨hsI hs', mem_univ _⟩)
    simp only [h1]
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hτ (Eventually.of_forall fun t _ => ?_) ((hline.abs.const_mul 2).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hφ _) (abs_nonneg _)
  have h1 : ∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), G p ≤ ∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), (Λ p + 2 * C * cylOm H u p) :=
    setIntegral_mono_on (hi cG) ((hi cΛ).add ((hi cω).const_mul _)) (measurableSet_Icc.prod measurableSet_Icc) fun p hp => hpt p (hsub hp)
  rw [integral_add (hi cΛ) ((hi cω).const_mul _), integral_const_mul, hst] at h1
  have h2 := hbd s₀ (left_mem_Icc.2 hs)
  have h3 := hbd s₁ (right_mem_Icc.2 hs)
  have h4 : 0 ≤ ∫ p in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u p := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p hp => by
    obtain ⟨D, hD, d1, d2, d3⟩ := hu.jeq (hsub hp).1
    have h3 := (hle (u p) (D (0, 1)) (-fderiv ℝ a p (0, 1))).2
    rw [← d3] at h3
    rw [cylOm, ← hD]; exact h3
  have h5 : ∀ s, 0 ≤ ∫ t in τ..τ + 1, |fderiv ℝ a (s, t) (1, 0)| := fun s => intervalIntegral.integral_nonneg hτ fun _ _ => abs_nonneg _
  nlinarith [(abs_le.1 h2).1, (abs_le.1 h3).2, h5 s₀, h5 s₁, mul_nonneg hC.le (h5 s₀), mul_nonneg hC.le (h5 s₁)]

end SFT
