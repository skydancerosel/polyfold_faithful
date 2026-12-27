import SFT.Building.PunctureTransition
import SFT.Orbit.StraightenVary
import SFT.Perturbation.StdStraightening

/-!
# The straightening of one end of a family of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 13; blueprint for the consistent perturbations, 4.2 and B3.

A family of maps `v_x : D ∖ 0 → ℝ × Q`, `x` in an sc-Banach space, is straightened at the depth `L` in the coordinate `z = e^{-2π(s + it)}`.  The result depends on `v_x` for `s ≤ L + 3` only, so the family has to be sc-smooth near the points of a compact annulus only.

* **`exists_orbRhoZ`**: the straightened family is sc-smooth near all points `z ≠ 0` of the closed disc, and it is an orbit cylinder with sc-smooth constants for `s ≥ L + 3`.
* `exists_sliceData`, `exists_sliceAverages`: the averages over the circle `s = L` are sc-smooth functions of `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

section Slice

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-- **The circle `s = L`**: an sc-smooth family of elements of `H^{3,δ}` whose middle values are the values of `v_x` on the circle `s = L`. -/
theorem exists_sliceData {v : X 0 → ℂ → Tgt N} {x₀ : X 0} {L : ℝ} (hL : 26 ≤ L) (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * L) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z)
    {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ g : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth O₁ g ∧
      ∀ x ∈ O₁, (∀ t : ℝ, avgCurve δ h0 hmono (depthPar L) (g x) (t : S¹) = (v x (expPolar (L, t))).2) ∧ avgShift δ h0 hmono (depthPar L) (g x) = ∫ t in (0 : ℝ)..1, (v x (expPolar (L, t))).1 := by
  have hL0 : 0 < L := by linarith
  have c1 : IsScSmooth (F := ScBanach.const ℝ) O fun _ : X 0 => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hO) (0 : ℝ)
  obtain ⟨O₁, hO₁, hx₁, hs₁, g, hg, hgv⟩ := exists_collarData (vx := fun x z => (2 : ℝ) • v x z) (vy := fun _ _ => 0) (P := ℝ) hL0.le
    (fun z h1 h2 => (hv z h1 h2).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ (Tgt N))) (fun z _ _ => scAt_const hO hx₀ c1 (Φ := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const)) hO hx₀ c1
    (Qx := fun _ => 0) (Qy := fun _ => 0) contDiff_const contDiff_const (fun _ _ _ => rfl) fun _ _ _ => rfl
  have key : ∀ x ∈ O₁, ∀ t : ℝ, midVal (depthPar_ne hL0) (norm_depthPar_lt hL) (g x) (t : S¹) = v x (expPolar (L, t)) := fun x hx t => by
    obtain ⟨t', ht'⟩ := coeCircle_surj (-((t : S¹) - (glTwist (depthPar L) : S¹)))
    have e1 : midP (glLength_nonneg' (depthPar_ne hL0) (norm_depthPar_lt hL)) (t : S¹) = upP (L, t) := Prod.ext (Subtype.ext (by
      change glLength _ / 2 = max L 0; rw [glLength_depthPar hL0, max_eq_left hL0.le]; ring)) rfl
    have e2 : midN (glLength_nonneg' (depthPar_ne hL0) (norm_depthPar_lt hL)) ((t : S¹) - (glTwist (depthPar L) : S¹)) = dnP (L, t') := Prod.ext (Subtype.ext (by
      have h1 : -((clampN L : Iic (0 : ℝ)) : ℝ) = L := (neg_neg _).trans (max_eq_left hL0.le)
      change -(glLength _ / 2) = ((clampN L : Iic (0 : ℝ)) : ℝ); rw [glLength_depthPar hL0]; linarith)) (by
      change _ = ((-t' : ℝ) : S¹); rw [AddCircle.coe_neg, ht', neg_neg]; rfl)
    have h1 := (hgv x hx (L, t) hL0.le le_rfl).1
    have h2 := (hgv x hx (L, t') hL0.le le_rfl).2
    rw [zero_add] at h1 h2
    rw [midVal, e1, e2, ← h1, ← h2, add_zero, smul_smul]; norm_num
  exact ⟨O₁, hO₁, hx₁, hs₁, g, hg, fun x hx => ⟨fun t => by rw [avgCurve_apply (depthPar_ne hL0) (norm_depthPar_lt hL), key x hx], by
    rw [avgShift_eq (depthPar_ne hL0) (norm_depthPar_lt hL)]; exact intervalIntegral.integral_congr fun t _ => congrArg Prod.fst (key x hx t)⟩⟩

/-- **The mean and the phase over the circle `s = L`** are sc-smooth functions near `x₀`, if the loop of `x₀` is in the domain of the averages. -/
theorem exists_sliceAverages {γ : S¹ → RN N} (A : AveragingCoordinate γ) (κ : ℤ) {v : X 0 → ℂ → Tgt N} {x₀ : X 0} {L : ℝ} (hL : 26 ≤ L)
    (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * L) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono v x₀ z) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {g₀ : C(S¹, RN N)} (h₀ : g₀ ∈ degreeLoops A.toFun A.domain κ) (hg₀ : ∀ t : ℝ, g₀ (t : S¹) = (v x₀ (expPolar (L, t))).2) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ (c m : X 0 → ℝ) (ℓ : X 0 → C(S¹, RN N)), IsScSmooth (F := ScBanach.const ℝ) O₁ c ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ m ∧
      ∀ x ∈ O₁, c x = ∫ t in (0 : ℝ)..1, (v x (expPolar (L, t))).1 ∧ ℓ x ∈ degreeLoops A.toFun A.domain κ ∧ (∀ t : ℝ, ℓ x (t : S¹) = (v x (expPolar (L, t))).2) ∧ (m x : S¹) = loopAverage A.toFun κ (ℓ x) := by
  obtain ⟨O₂, hO₂, hx₂, hs₂, g, hg, hgv⟩ := exists_sliceData (h0 := h0) (hmono := hmono) hL hv hO hx₀
  set ℓ : X 0 → C(S¹, RN N) := fun x => avgCurve δ h0 hmono (depthPar L) (g x) with hℓ
  have hℓ0 : ℓ x₀ = g₀ := ContinuousMap.ext fun t => by
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    exact ((hgv x₀ hx₂).1 t).trans (hg₀ t).symm
  set c := chartAt ℝ (loopAverage A.toFun κ g₀)
  have hd := isOpen_degreeLoops A.isOpen_domain A.contMDiffOn.continuousOn κ
  have hLa := contMDiffOn_loopAverage A.isOpen_domain A.contMDiffOn κ
  set Ω₁ : Set C(S¹, RN N) := degreeLoops A.toFun A.domain κ ∩ loopAverage A.toFun κ ⁻¹' c.source
  have hΩ₁ : IsOpen Ω₁ := hLa.continuousOn.isOpen_inter_preimage hd c.open_source
  have hf : ContDiffOn ℝ ∞ (fun w => c (loopAverage A.toFun κ w)) Ω₁ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_chart.comp (hLa.mono inter_subset_left) fun w hw => hw.2
  let S : C(S¹, Option (Fin N) → ℝ) →L[ℝ] C(S¹, RN N) := (tgtMap N).compLeftContinuous ℝ S¹
  set Ω₂ : Set (ℂ × C(S¹, Option (Fin N) → ℝ)) := (fun x => S x.2) ⁻¹' Ω₁
  have hΩ₂ : IsOpen Ω₂ := hΩ₁.preimage (S.continuous.comp continuous_snd)
  have hG : ContDiffOn ℝ ∞ (fun x : ℂ × C(S¹, Option (Fin N) → ℝ) => c (loopAverage A.toFun κ (S x.2))) Ω₂ := hf.comp (S.contDiff.comp contDiff_snd).contDiffOn fun _ hx => hx
  have cℓ : ContinuousOn ℓ O₂ := continuousOn_avgCurve_comp (f := fun _ => depthPar L) continuousOn_const (continuousOn_of_isScSmooth hg) fun _ _ => norm_depthPar_lt hL
  have hO₁ : IsOpen (O₂ ∩ ℓ ⁻¹' Ω₁) := cℓ.isOpen_inter_preimage hO₂ hΩ₁
  have hd₁ := isScDomain_open (X := X) hO₁
  have hg₁ : IsScSmooth (O₂ ∩ ℓ ⁻¹' Ω₁) g := IsScSmooth.of_subset hd₁ inter_subset_left hg
  have g1 : IsScSmooth (E := X) (F := ScBanach.const ℂ) (O₂ ∩ ℓ ⁻¹' Ω₁) fun _ => depthPar L := isScSmooth_const_val hd₁ (depthPar L)
  have g2 : IsScSmooth (E := X) (F := pairSc 3 δ h0 hmono (Option (Fin N))) (O₂ ∩ ℓ ⁻¹' Ω₁) fun x => unswapSc N δ h0 hmono 0 (g x) :=
    IsScSmooth.comp hd₁ (isScDomain_univ _) ((unswapSc N δ h0 hmono).isScSmooth (isScDomain_univ _)) hg₁ (mapsTo_univ _ _)
  have g3 : IsScSmooth (E := X) (F := vecSc (Option (Fin N)) loopSc) (O₂ ∩ ℓ ⁻¹' Ω₁) fun x => midLoop 3 δ h0 hmono (by norm_num) (Option (Fin N)) (depthPar L) 0 (unswapSc N δ h0 hmono 0 (g x)) :=
    isScSmooth_family_comp hd₁ Metric.isOpen_ball (fun n => isScFam_midLoop _ n) g1 g2 fun v hv => by simpa using (norm_depthPar_lt hL).trans (by norm_num)
  have g4 := isScSmooth_loop_functional hΩ₂ hG hd₁ g1 g3 fun v hv => hv.2
  refine ⟨_, hO₁, ⟨hx₂, ?_⟩, inter_subset_left.trans hs₂, fun x => avgShift δ h0 hmono (depthPar L) (g x), fun x => c (loopAverage A.toFun κ (ℓ x)), ℓ,
    isScSmooth_avgShift hd₁ g1 (fun _ _ => norm_depthPar_lt hL) hg₁, g4, fun x hx => ⟨(hgv x hx.1).2, hx.2.1, (hgv x hx.1).1, coe_chart_apply (chart_mem_atlas ℝ _) hx.2.2⟩⟩
  rw [mem_preimage, hℓ0]
  exact ⟨h₀, mem_chart_source ℝ (loopAverage A.toFun κ g₀)⟩

end Slice

/-! ## 2. The straightened family -/

lemma isScSmooth_zero' {X F : ScBanach} {O : Set (X 0)} (hO : IsOpen O) : IsScSmooth (E := X) (F := F) O fun _ => (0 : F 0) :=
  ((ScOperator.zeroOp X F).isScSmooth (isScDomain_open hO)).congr (isScDomain_open hO) fun _ _ => rfl

lemma halfP_add' {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (h h' : (posSc N δ h0 hmono) 0) (p : HalfP) : halfP (h + h') p = halfP h p + halfP h' p := by
  have h1 : posOp 0 (h + h') = posOp 0 h + posOp 0 h' := map_add _ _ _
  have h2 := valP_add_sc (posOp 0 h) (posOp 0 h') p
  rw [← h1] at h2
  exact h2

lemma tShift_zero' {N : ℕ} (v : Tgt N) : tShift 0 v = v := Prod.ext (add_zero _) rfl

/-- A local inverse of `(s, t) ↦ e^{-2π(s + it)}`. -/
lemma exists_polSec (p₀ : ℝ × ℝ) : ∃ g : ℂ → ℝ × ℝ, g (expPolar p₀) = p₀ ∧ ∀ᶠ z in 𝓝 (expPolar p₀), ContDiffAt ℝ ∞ g z ∧ expPolar (g z) = z := by
  have hz₀ : expPolar p₀ ≠ 0 := expPolar_ne_zero p₀
  have hsl : ∀ᶠ z in 𝓝 (expPolar p₀), z / expPolar p₀ ∈ Complex.slitPlane :=
    (continuousAt_id.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz₀, Complex.one_mem_slitPlane]))
  refine ⟨fun z => p₀ + polL (Complex.log (z / expPolar p₀)), by simp only [div_self hz₀, Complex.log_one, map_zero, add_zero], hsl.mono fun z hz => ⟨?_, ?_⟩⟩
  · exact contDiffAt_const.add (polL.contDiff.contDiffAt.comp z (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z (contDiffAt_id.div_const _)))
  · rw [expPolar_add_polL, Complex.exp_log (Complex.slitPlane_ne_zero hz), mul_div_cancel₀ _ hz₀]

section Rho

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {C : StdChoice E Q} {P : PeriodicOrbit E Q}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-- The values between `s = L + 1` and `s = L + 3`, before the retraction. -/
def joinVal (G : StdLoop C P) (ε : ℤ) (L : ℝ) (w : ℝ × ℝ → ℝ × Q) (p : ℝ × ℝ) : RN C.N :=
  C.emb (endCyl G ε L w p).2 + C.β (p.1 - L - 2) • (C.emb (w p).2 - C.emb (endCyl G ε L w p).2)

/-- `ρ_L(w)` as a function of `z = e^{-2π(s + it)}`. -/
def orbRhoZ (G : StdLoop C P) (ε : ℤ) (L : ℝ) (v : ℂ → ℝ × Q) (z : ℂ) : ℝ × Q := if h : z = 0 then v 0 else orbRho G ε L (fun p => v (expPolar p)) (General.exists_expPolar h).choose

theorem orbRho_per (G : StdLoop C P) (ε : ℤ) (L : ℝ) (v : ℂ → ℝ × Q) {p q : ℝ × ℝ} (h : expPolar p = expPolar q) : orbRho G ε L (fun p => v (expPolar p)) p = orbRho G ε L (fun p => v (expPolar p)) q := by
  obtain ⟨j, rfl⟩ := eq_add_int_of_expPolar_eq h
  have h1 := orbRho_rotate (G := G) (ε := ε) (L := L) (w := fun p => v (expPolar p)) (-(j : ℝ)) q
  have h2 : ∀ p : ℝ × ℝ, expPolar (p.1, p.2 - -(j : ℝ)) = expPolar p := fun p => by rw [sub_neg_eq_add]; exact GWMemoir.expPolar_add_int p.1 p.2 j
  simp only [h2] at h1
  rw [h1]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem orbRhoZ_expPolar (G : StdLoop C P) (ε : ℤ) (L : ℝ) (v : ℂ → ℝ × Q) (p : ℝ × ℝ) : orbRhoZ G ε L v (expPolar p) = orbRho G ε L (fun p => v (expPolar p)) p := by
  have h := expPolar_ne_zero p
  rw [orbRhoZ, dif_neg h]
  exact orbRho_per G ε L v (General.exists_expPolar h).choose_spec

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The straightening of an sc-smooth family.** Let `(a, C.emb u)`, `v_x = (a, u)`, be sc-smooth near `x₀` and the points with `0 ≤ s ≤ L + 4`, let the loop `v_{x₀}(L, ·)` be in the domain of the averages, and let the values which are joined lie in the tube of the retraction for `x₀`.
Then near `x₀` the straightened maps are sc-smooth near all points `z ≠ 0` of the closed disc, and they are orbit cylinders with sc-smooth constants for `s ≥ L + 3`. -/
theorem exists_orbRhoZ (G : StdLoop C P) (ε : ℤ) {L : ℝ} (hL : 26 ≤ L) {v : X 0 → ℂ → ℝ × Q} {x₀ : X 0}
    (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono (fun x z => (((v x z).1, C.emb (v x z).2) : Tgt C.N)) x₀ z) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hD : StrDom G ε L fun p => v x₀ (expPolar p)) (hT : ∀ p : ℝ × ℝ, L + 1 ≤ p.1 → p.1 ≤ L + 3 → joinVal G ε L (fun p => v x₀ (expPolar p)) p ∈ C.tube) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ c m : X 0 → ℝ, IsScSmooth (F := ScBanach.const ℝ) O₁ c ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ m ∧
      (∀ x ∈ O₁, StrDom G ε L (fun p => v x (expPolar p)) ∧ ∀ p : ℝ × ℝ, L + 3 ≤ p.1 → orbRhoZ G ε L (v x) (expPolar p) = strCyl G ε (c x) (m x : S¹) p) ∧
      ∀ {N' : ℕ} {e : Q → RN N'}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N') ∞ e → ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
        ScAt δ h0 hmono (fun x z => (((orbRhoZ G ε L (v x) z).1, e (orbRhoZ G ε L (v x) z).2) : Tgt N')) x₀ z := by
  have hpi := Real.pi_pos
  obtain ⟨g₀, hg₀, hg₀'⟩ := hD.loop
  have hv' : ∀ z : ℂ, Real.exp (-2 * Real.pi * L) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono (fun x z => (((v x z).1, C.emb (v x z).2) : Tgt C.N)) x₀ z := fun z h1 h2 =>
    hv z ((Real.exp_le_exp.2 (by nlinarith)).trans h1) h2
  -- the slice depends continuously on `t`
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ sphere (0 : ℂ) (Real.exp (-2 * Real.pi * L)), ScAt δ h0 hmono (fun x z => (((v x z).1, C.emb (v x z).2) : Tgt C.N)) x z :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun z hz => (hv' z (mem_sphere_zero_iff_norm.1 hz).ge
      ((mem_sphere_zero_iff_norm.1 hz).le.trans (Real.exp_le_one_iff.2 (by nlinarith)))).eventually
  obtain ⟨O₂, hO₂s, hO₂, hx₂⟩ := _root_.mem_nhds_iff.1 ((hO.eventually_mem hx₀).and hev)
  obtain ⟨O₁, hO₁, hx₁, hs₁, c, m, ℓ, hc, hm, key⟩ := exists_sliceAverages (h0 := h0) (hmono := hmono) G.avg (ε * P.k) hL hv' hO₂ hx₂ hg₀ hg₀'
  have hSD : ∀ x ∈ O₁, StrDom G ε L (fun p => v x (expPolar p)) := fun x hx => by
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun t => congrArg (fun z => (v x z).1) (expPolar_add_one L t), ℓ x, (key x hx).2.1, (key x hx).2.2.1⟩
    have h1 := ((hO₂s (hs₁ hx)).2 (expPolar (L, t)) (by rw [mem_sphere_zero_iff_norm, General.norm_expPolar'])).continuousAt
    have h2 : ContinuousAt (fun z => (((v x z).1, C.emb (v x z).2) : Tgt C.N)) (expPolar (L, t)) := ContinuousAt.comp (f := fun z : ℂ => (x, z)) h1 (Continuous.prodMk_right x).continuousAt
    exact (continuousAt_fst.comp h2).comp (f := fun t : ℝ => expPolar (L, t)) (continuous_expPolar.comp (Continuous.prodMk_right L)).continuousAt
  have hd₁ := isScDomain_open (X := X) hO₁
  have hc' : IsScSmooth (F := ScBanach.const ℝ) O₁ fun x => c x - ε * P.T * L := isScSmooth_contDiff_comp hd₁ hc (g := fun q : ℝ => q - ε * P.T * L) (by fun_prop)
  have hcm : IsScSmooth (F := ScBanach.const (ℝ × ℝ)) O₁ fun x => (c x - ε * P.T * L, m x) := isScSmooth_pairConst hd₁ hc' hm
  have hcyl : ∀ x ∈ O₁, endCyl G ε L (fun p => v x (expPolar p)) = strCyl G ε (c x - ε * P.T * L) (m x : S¹) := fun x hx => by
    obtain ⟨k1, -, k3, k4⟩ := key x hx
    rw [endCyl, slicePhase_eq k3, ← k4]
    congr 1
    exact congrArg (· - _) k1.symm
  refine ⟨O₁, hO₁, hx₁, fun x hx => (hO₂s (hs₁ hx)).1, _, m, hc', hm, fun x hx => ⟨hSD x hx, fun p hp => ?_⟩, fun {N' e} he z₀ hz₀ hz₁ => ?_⟩
  · rw [orbRhoZ_expPolar, orbRho_of_ge (hSD x hx) hp, hcyl x hx]
  -- the values near `z₀`
  obtain ⟨p₀, rfl⟩ := General.exists_expPolar hz₀
  obtain ⟨g, hg0, hg⟩ := exists_polSec p₀
  have gc : ContinuousAt g (expPolar p₀) := hg.self_of_nhds.1.continuousAt
  have hp₀ : 0 ≤ p₀.1 := by
    rw [General.norm_expPolar', Real.exp_le_one_iff] at hz₁; nlinarith
  let γ : ℝ → RN C.N := fun t => C.emb (G.γ.1 (t : S¹))
  have hγ : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.1 (C.isEmb.contMDiff.comp G.γ.2.smooth)
  have γm : ∀ t, γ t ∈ C.tube := fun t => C.mem_tube _
  have hE : ∀ y ∈ C.tube, ContDiffAt ℝ ∞ (fun y => e (C.ret y)) y := fun y hy =>
    contMDiffAt_iff_contDiffAt.1 (he.contMDiffAt.comp y ((C.contMDiffOn_ret y hy).contMDiffAt (C.isOpen_tube.mem_nhds hy)))
  have cylE : ∀ (c m : ℝ) (p : ℝ × ℝ), strCyl G ε c (m : S¹) p = (ε * P.T * p.1 + c, G.γ.1 ((((ε * P.k : ℤ) : ℝ) * p.2 + m : ℝ) : S¹)) := fun c m p => by
    rw [strCyl]; congr 2
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  -- the two coordinates of the cylinder as functions of `((c, m), z)`
  let q1 : (ℝ × ℝ) × ℂ → ℝ := fun y => ε * P.T * (g y.2).1 + y.1.1
  let q2 : (ℝ × ℝ) × ℂ → RN C.N := fun y => γ (((ε * P.k : ℤ) : ℝ) * (g y.2).2 + y.1.2)
  have gd : ∀ᶠ y : (ℝ × ℝ) × ℂ in 𝓝 ((c x₀ - ε * P.T * L, m x₀), expPolar p₀), ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℂ => g y.2) y ∧ expPolar (g y.2) = y.2 :=
    (continuousAt_snd (p := ((c x₀ - ε * P.T * L, m x₀), expPolar p₀))).eventually hg |>.mono fun y hy => ⟨ContDiffAt.comp (g := g) y hy.1 contDiffAt_snd, hy.2⟩
  have hq1 : ∀ y, ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℂ => g y.2) y → ContDiffAt ℝ ∞ q1 y := fun y hy => (contDiffAt_const.mul (contDiffAt_fst.comp y hy)).add (contDiffAt_fst.comp y contDiffAt_fst)
  have hq2 : ∀ y, ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℂ => g y.2) y → ContDiffAt ℝ ∞ q2 y := fun y hy =>
    hγ.contDiffAt.comp y ((contDiffAt_const.mul (contDiffAt_snd.comp y hy)).add (contDiffAt_snd.comp y contDiffAt_fst))
  have xz : Tendsto (fun y : X 0 × ℂ => y.1) (𝓝 (x₀, expPolar p₀)) (𝓝 x₀) := continuousAt_fst
  have zz : Tendsto (fun y : X 0 × ℂ => y.2) (𝓝 (x₀, expPolar p₀)) (𝓝 (expPolar p₀)) := continuousAt_snd
  have g1 : ContinuousAt (fun z => (g z).1) (expPolar p₀) := continuousAt_fst.comp gc
  rcases lt_or_ge p₀.1 (L + 7 / 2) with h | h
  · -- `s < L + 7/2`
    have hvz := hv (expPolar p₀) (by rw [General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith)) hz₁
    let Y : ((ℝ × ℝ) × ℂ) × Tgt C.N → RN C.N := fun y => q2 y.1 + C.β ((g y.1.2).1 - L - 2) • (y.2.2 - q2 y.1)
    let Φ : ((ℝ × ℝ) × ℂ) × Tgt C.N → Tgt N' := fun y => (q1 y.1 + C.β ((g y.1.2).1 - L - 2) * (y.2.1 - q1 y.1), e (C.ret (Y y)))
    have hY : ∀ y : ((ℝ × ℝ) × ℂ) × Tgt C.N, ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℂ => g y.2) y.1 → ContDiffAt ℝ ∞ Y y := fun y hy => by
      have h2 := (hq2 _ hy).comp y (f := Prod.fst) contDiffAt_fst
      have h3 : ContDiffAt ℝ ∞ (fun y : ((ℝ × ℝ) × ℂ) × Tgt C.N => C.β ((g y.1.2).1 - L - 2)) y :=
        C.isCutoff.smooth.contDiffAt.comp y (((contDiffAt_fst.comp y (hy.comp y (f := Prod.fst) contDiffAt_fst)).sub contDiffAt_const).sub contDiffAt_const)
      exact h2.add (h3.smul ((contDiffAt_snd.comp y contDiffAt_snd).sub h2))
    have Y0 : Y ((((c x₀ - ε * P.T * L, m x₀)), expPolar p₀), (((v x₀ (expPolar p₀)).1, C.emb (v x₀ (expPolar p₀)).2) : Tgt C.N)) = joinVal G ε L (fun p => v x₀ (expPolar p)) p₀ := by
      simp only [Y, q2, joinVal, hcyl x₀ hx₁, cylE, hg0, γ]
    have Yt : Y ((((c x₀ - ε * P.T * L, m x₀)), expPolar p₀), (((v x₀ (expPolar p₀)).1, C.emb (v x₀ (expPolar p₀)).2) : Tgt C.N)) ∈ C.tube := by
      rw [Y0]
      rcases le_total p₀.1 (L + 1) with h1 | h1
      · rw [joinVal, C.isCutoff.one_of_le _ (by linarith), one_smul, add_sub_cancel]; exact C.mem_tube _
      rcases le_total p₀.1 (L + 3) with h2 | h2
      · exact hT p₀ h1 h2
      · rw [joinVal, C.isCutoff.zero_of_ge (by linarith), zero_smul, add_zero]; exact C.mem_tube _
    have hΦ : ∀ᶠ y in 𝓝 ((((c x₀ - ε * P.T * L, m x₀)), expPolar p₀), (((v x₀ (expPolar p₀)).1, C.emb (v x₀ (expPolar p₀)).2) : Tgt C.N)), ContDiffAt ℝ ∞ Φ y := by
      have t1 : Tendsto (fun y : ((ℝ × ℝ) × ℂ) × Tgt C.N => y.1) (𝓝 ((((c x₀ - ε * P.T * L, m x₀)), expPolar p₀), (((v x₀ (expPolar p₀)).1, C.emb (v x₀ (expPolar p₀)).2) : Tgt C.N))) (𝓝 (((c x₀ - ε * P.T * L, m x₀)), expPolar p₀)) := continuousAt_fst
      filter_upwards [t1.eventually gd, (hY _ gd.self_of_nhds.1).continuousAt.eventually (C.isOpen_tube.mem_nhds Yt)] with y a1 a2
      have h3 : ContDiffAt ℝ ∞ (fun y : ((ℝ × ℝ) × ℂ) × Tgt C.N => C.β ((g y.1.2).1 - L - 2)) y :=
        C.isCutoff.smooth.contDiffAt.comp y (((contDiffAt_fst.comp y (a1.1.comp y (f := Prod.fst) contDiffAt_fst)).sub contDiffAt_const).sub contDiffAt_const)
      have h4 := (hq1 _ a1.1).comp y (f := Prod.fst) contDiffAt_fst
      exact (h4.add (h3.mul ((contDiffAt_fst.comp y contDiffAt_snd).sub h4))).prodMk ((hE _ a2).comp y (hY y a1.1))
    refine (hvz.smooth hO₁ hx₁ hcm (Φ := Φ) hΦ).congr ?_
    filter_upwards [xz.eventually (hO₁.mem_nhds hx₁), zz.eventually hg] with y a1 a2
    rw [← a2.2, orbRhoZ_expPolar, orbRho_of_dom (hSD _ a1), joinCyl, hcyl _ a1, cylE, a2.2]
  · -- `s > L + 3`
    have e1 : ∀ᶠ z in 𝓝 (expPolar p₀), L + 3 ≤ (g z).1 := g1.eventually (by simp only [hg0]; exact (lt_mem_nhds (by linarith : L + 3 < p₀.1)).mono fun _ h => h.le)
    refine (scAt_const hO₁ hx₁ hcm (z₀ := expPolar p₀) (Φ := fun y => (((q1 y, e (C.ret (q2 y))) : Tgt N'))) (gd.mono fun y hy => (hq1 y hy.1).prodMk (ContDiffAt.comp (g := fun y => e (C.ret y)) (f := q2) y (hE _ (γm _)) (hq2 y hy.1)))).congr ?_
    filter_upwards [xz.eventually (hO₁.mem_nhds hx₁), zz.eventually hg, zz.eventually e1] with y a1 a2 a3
    rw [← a2.2, orbRhoZ_expPolar, orbRho_of_ge (hSD _ a1) a3, hcyl _ a1, cylE, a2.2]
    simp only [q1, q2, γ, C.ret_emb]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {OW : Set W}

lemma DiscFamily.deriv_ne (Γ : DiscFamily W OW) {w : W} (hw : w ∈ OW) : deriv (fun z => Γ.G (w, z)) 0 ≠ 0 := fun h => by
  have a1 : HasDerivAt (fun z => Γ.G (w, z)) (deriv (fun z => Γ.G (w, z)) 0) 0 := (Γ.holo w hw).self_of_nhds.hasDerivAt
  have a2 : fderiv ℝ (fun z => Γ.G (w, z)) 0 1 = 0 := by
    rw [(a1.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [h]
  exact one_ne_zero (Γ.imm w hw 0 (a2.trans (map_zero _).symm))

/-- **The straightening in a coordinate `h_x = G_w(z)` which varies with the parameter `w = θ(x)`.** The maps `v_x` are functions of `h_x`; they are straightened at the depth `L` in the coordinate `h_x`. In the fixed coordinate `z = e^{-2π(s + it)}` the result is sc-smooth near all points
`z ≠ 0` of the closed disc, and it is `(ε T s + c', e(γ(ε k t + m'))) + h'` for `s ≥ 0`, with sc-smooth `c'`, `m'` and `h' ∈ H^{3,δ}(ℝ⁺ × S¹)`. Here `e` is a smooth map of `Q` into a space `ℝᴺ`. -/
theorem exists_straightEnd (hδ : ∀ m, δ m < 2 * Real.pi) (G : StdLoop C P) (ε : ℤ) {L : ℝ} (hL : 26 ≤ L) {v : X 0 → ℂ → ℝ × Q} {x₀ : X 0}
    (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * (L + 4)) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScAt δ h0 hmono (fun x z => (((v x z).1, C.emb (v x z).2) : Tgt C.N)) x₀ z) {O : Set (X 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hD : StrDom G ε L fun p => v x₀ (expPolar p)) (hT : ∀ p : ℝ × ℝ, L + 1 ≤ p.1 → p.1 ≤ L + 3 → joinVal G ε L (fun p => v x₀ (expPolar p)) p ∈ C.tube)
    (Γ : DiscFamily W OW) (hOW : IsOpen OW) {θ : X 0 → W} (hθ : IsScSmooth (F := ScBanach.const W) O θ) (hθ₀ : θ x₀ ∈ OW) {N' : ℕ} {e : Q → RN N'} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N') ∞ e) :
    ∃ O₁ : Set (X 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ (∀ x ∈ O₁, StrDom G ε L fun p => v x (expPolar p)) ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono (fun x z => (((orbRhoZ G ε L (v x) (Γ.G (θ x, z))).1, e (orbRhoZ G ε L (v x) (Γ.G (θ x, z))).2) : Tgt N')) x₀ z) ∧
      ∃ (c m : X 0 → ℝ) (h : X 0 → (posSc N' δ h0 hmono) 0), IsScSmooth (F := ScBanach.const ℝ) O₁ c ∧ IsScSmooth (F := ScBanach.const ℝ) O₁ m ∧ IsScSmooth O₁ h ∧ ∀ x ∈ O₁, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        (((orbRhoZ G ε L (v x) (Γ.G (θ x, expPolar p))).1, e (orbRhoZ G ε L (v x) (Γ.G (θ x, expPolar p))).2) : Tgt N') =
          stdEnd (fun t => e (G.γ.1 (t : S¹))) (ε * P.T) (ε * P.k) (c x) (m x) p + halfP (h x) (upP p) := by
  have hpi := Real.pi_pos
  obtain ⟨O₁, hO₁, hx₁, hs₁, c, m, hc, hm, key, sm⟩ := exists_orbRhoZ (h0 := h0) (hmono := hmono) G ε hL hv hO hx₀ hD hT
  have hθ₁ : IsScSmooth (F := ScBanach.const W) O₁ θ := IsScSmooth.of_subset (isScDomain_open hO₁) hs₁ hθ
  have cθ := continuousAt_of_isScSmooth hO₁ hx₁ hθ₁
  have hsc : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt δ h0 hmono (fun x z => (((orbRhoZ G ε L (v x) (Γ.G (θ x, z))).1, e (orbRhoZ G ε L (v x) (Γ.G (θ x, z))).2) : Tgt N')) x₀ z := fun z h1 h2 =>
    (sm he (Γ.G (θ x₀, z)) (Γ.ne_zero _ hθ₀ _ h1) (by
      rcases le_total ‖z‖ (radS 4) with h | h
      · exact (Γ.maps _ hθ₀ z h).trans (by rw [radS, Real.exp_le_one_iff]; nlinarith)
      · rwa [Γ.eq_self _ hθ₀ z h])).comp hO₁ hx₁ hθ₁ (G := Γ.G) ((continuousAt_fst (p := (θ x₀, z))).eventually (hOW.mem_nhds hθ₀) |>.mono fun y hy => Γ.smooth _ hy _) rfl (Γ.imm _ hθ₀ z)
  have z1 : IsScSmooth (F := ScBanach.const ℝ) O₁ fun _ : X 0 => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hO₁) (0 : ℝ)
  obtain ⟨d, rfl, rfl, dσ, rfl, hd, T₀, O₂, hO₂, hx₂, hs₂, hf⟩ := exists_freeData (N := N') hO₁ hx₁ hc hm z1 hθ₁ (f := Γ.G) ((continuousAt_fst (p := (θ x₀, (0 : ℂ)))).eventually (hOW.mem_nhds hθ₀) |>.mono fun y hy => Γ.smooth _ hy _)
    (Γ.holo _ hθ₀) (Filter.mem_of_superset (hOW.mem_nhds hθ₀) fun w hw => Γ.zero w hw) (Γ.deriv_ne hθ₀)
  -- deep in the disc `|h_x|` is small
  have hG0 : ContinuousAt Γ.G (d.θ x₀, (0 : ℂ)) := (Γ.smooth _ hθ₀ 0).continuousAt
  have hsmall : ∀ᶠ y : W × ℂ in 𝓝 (d.θ x₀, (0 : ℂ)), ‖Γ.G y‖ < Real.exp (-2 * Real.pi * (L + 3)) := hG0.norm.eventually (gt_mem_nhds (by simp only [Γ.zero _ hθ₀, norm_zero]; exact Real.exp_pos _))
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  have lim : Tendsto (fun S : ℝ => Real.exp (-2 * Real.pi * S)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  obtain ⟨T₁, hT₁⟩ := (lim.eventually (gt_mem_nhds hr)).exists
  obtain ⟨O₃, hO₃s, hO₃, hx₃⟩ := _root_.mem_nhds_iff.1 ((hO₂.eventually_mem hx₂).and (cθ.eventually (Metric.ball_mem_nhds _ hr)))
  have hs₃ : O₃ ⊆ O₁ := fun x hx => hs₂ (hO₃s hx).1
  have hd₃ : d.SmoothAt O₃ x₀ := by
    have h := isScDomain_open (X := X) hO₃
    exact ⟨hO₃, hx₃, IsScSmooth.of_subset h hs₃ hd.c, IsScSmooth.of_subset h hs₃ hd.m, IsScSmooth.of_subset h hs₃ hd.θ, IsScSmooth.of_subset h hs₃ hd.σ, hd.A, hd.U, hd.U_zero⟩
  have hγ : ContDiff ℝ ∞ fun t : ℝ => e (G.γ.1 (t : S¹)) := contMDiff_iff_contDiff.1 (he.comp G.γ.2.smooth)
  have hper : ∀ t : ℝ, e (G.γ.1 ((t + 1 : ℝ) : S¹)) = e (G.γ.1 (t : S¹)) := fun t => by rw [AddCircle.coe_add_period]
  have h00 : ∀ p, halfP (0 : (posSc N' δ h0 hmono) 0) p = 0 := fun p => by
    have h1 := halfP_add' (0 : (posSc N' δ h0 hmono) 0) 0 p
    rw [add_zero] at h1; exact left_eq_add.1 h1
  obtain ⟨O₄, hO₄, hx₄, hs₄, sc, sm', h, hh, hhv⟩ := exists_freeLift_pos (N := N') (h0 := h0) (hmono := hmono) (γ := fun t => e (G.γ.1 (t : S¹))) hγ hper (ε * P.T) (ε * P.k) hδ hd₃ (h := fun _ => 0)
    (isScSmooth_zero' hO₃) (u := fun x => stdEnd (fun t => e (G.γ.1 (t : S¹))) (ε * P.T) (ε * P.k) (d.c x) (d.m x))
    (v := fun x z => (((orbRhoZ G ε L (v x) (Γ.G (d.θ x, z))).1, e (orbRhoZ G ε L (v x) (Γ.G (d.θ x, z))).2) : Tgt N')) (fun x _ q _ => by rw [h00, add_zero]) (max T₀ T₁) (fun x hx p hp => by
      have a1 := (hf x (hO₃s hx).1).1 p ((le_max_left _ _).trans hp)
      have a2 : L + 3 ≤ (freeMap d.A d.U (d.θ x) p).1 := by
        have h1 := hB (d.θ x, expPolar p) (by
          rw [← ball_prod_same]
          refine ⟨(hO₃s hx).2, mem_ball_zero_iff.2 ?_⟩
          rw [General.norm_expPolar']
          exact (Real.exp_le_exp.2 (by nlinarith [(le_max_right T₀ T₁).trans hp])).trans_lt hT₁)
        rw [a1, General.norm_expPolar', Real.exp_lt_exp] at h1
        by_contra h2
        nlinarith [not_le.1 h2]
      beta_reduce
      rw [a1, (key x (hs₃ hx)).2 _ a2, congrFun dσ x, neg_zero, tShift_zero']
      refine Prod.ext rfl ?_
      change e (G.γ.1 _) = e (G.γ.1 _)
      congr 2
      rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]) hsc
  exact ⟨O₄, hO₄, hx₄, hs₄.trans (hs₃.trans hs₁), fun x hx => (key x (hs₃ (hs₄ hx))).1, hsc, _, _, h, sc, sm', hh, fun x hx p hp => by
    have := hhv x hx p hp
    exact this⟩

end Rho

end SFT
