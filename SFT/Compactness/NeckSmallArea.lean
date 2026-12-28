import SFT.Compactness.NeckForm
import SFT.Compactness.BuildingCylinders
import SFT.Building.NeckCylinder

/-!
# The form of a building on a cylinder with small area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.5 to 5.7.  The statement in this form and the proof are ours.

* **`exists_form_of_windows`**: the form on a cylinder, and the decay of the area, from a bound for the gradient and small areas of the windows of the cylinder.
* **`exists_form_of_small_area`**: there are finitely many kinds (an orbit with a sign, or a point) and constants, which depend on `J`, `Φ` and the bound for the energy only, such that a holomorphic building has the form of a model of one of these kinds on each cylinder with small area, also if the cylinder is infinite.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Φ : Q → RN N}

/-- The polar coordinates of a holomorphic chart, which need not be centred. -/
theorem holStrip_polar_chart {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) : HolStrip X.j (X.polar φ) p := by
  set y := φ.symm (expPolar p) with hy
  have hys : y ∈ φ.source := φ.map_target hp
  set ψ : OpenPartialHomeomorph X.S ℂ := φ.trans (Homeomorph.addRight (-expPolar p)).toOpenPartialHomeomorph with hψ
  have hψs : ψ.source = φ.source := (OpenPartialHomeomorph.trans_source _ _).trans (inter_eq_left.2 fun _ _ => trivial)
  have hψy : ∀ z, ψ.symm z = φ.symm (z + expPolar p) := fun z => by
    have h : (Homeomorph.addRight (-expPolar p)).symm z = z + expPolar p := congrArg (z + ·) (neg_neg _)
    exact congrArg φ.symm h
  have hH : X.IsHolChart ψ y := by
    refine ⟨by rw [hψs]; exact hys, ?_, fun z hz => ?_⟩
    · change φ y + -expPolar p = 0
      rw [hy, φ.right_inv hp, add_neg_cancel]
    · rw [hψs] at hz
      have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z) := ((hφ.smooth z hz).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w + -expPolar p) (φ z) (ContinuousLinearMap.id ℝ ℂ) := ((hasFDerivAt_id (𝕜 := ℝ) (φ z)).add_const (-expPolar p)).hasMFDerivAt
      have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ z ((ContinuousLinearMap.id ℝ ℂ).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z)) := h2.comp z h1
      refine ⟨h3.mdifferentiableAt, fun v => ?_⟩
      rw [h3.mfderiv]
      exact hφ.holo z hz v
  have hys' : y ∈ ψ.source := hH.1
  have e0 : (X.polar φ) = fun q => ψ.symm (expPolar q - expPolar p) := funext fun q => by rw [hψy, sub_add_cancel]; rfl
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (X.polar φ) p := (hφ.smooth_symm _ hp).comp p GWMemoir.contDiff_expPolar.contMDiff.contMDiffAt
  have h1 := hH.hasMFDerivAt_symm hys'
  rw [hH.2.1, ← sub_self (expPolar p)] at h1
  have h2 : HasFDerivAt (fun q => expPolar q - expPolar p) (expPolar p • areaPLin) p := (areaP_hasFDerivAt_expPolar p).sub_const _
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p = (X.vec ψ y).comp (expPolar p • areaPLin) := by
    rw [e0]
    exact (HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E2)) (g := ψ.symm) (f := fun q => expPolar q - expPolar p) p h1 h2.hasMFDerivAt).mfderiv
  have e : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p : ℝ × ℝ →L[ℝ] E2) v = X.vec ψ y (expPolar p * areaPLin v) := fun v => by rw [key]; rfl
  refine ⟨hs, (e _).trans (Eq.trans ?_ (congrArg _ (e _)).symm)⟩
  refine Eq.trans (congrArg _ ?_) (hH.J_vec hys' _).symm
  rw [areaPLin_apply, areaPLin_apply]
  push_cast; ring

/-- The phase of a model may be taken in `[0, 1]`. -/
theorem exists_phase (κ : EndKind H) (c m : ℝ) (q : Q) : ∃ m' ∈ Icc (0 : ℝ) 1, neckModel Φ κ c m' q = neckModel Φ κ c m q :=
  ⟨Int.fract m, ⟨Int.fract_nonneg m, (Int.fract_lt_one m).le⟩, by rw [← neckModel_int κ c (Int.fract m) ⌊m⌋, Int.fract_add_floor]⟩

/-- **The form of a building on a cylinder, from a bound for the gradient and small areas of the windows.**  For each bound `C₁` of the gradient there are `ħ, W, L, ν`, rates `μ` and finitely many kinds, such that: if the gradient is at most `C₁` at the centre of each holomorphic disc which avoids a set `P` with
all punctures, and a holomorphic cylinder avoids `P`, and each window of length `2W` in it has area less than `ħ`, then the map has the form of a model of one of the kinds, with exponential decay from the ends, and the area at distance at least `s` from the ends is at most `A e^{-νs}`. -/
theorem exists_form_of_windows (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (C₁ : ℝ) :
    ∃ (ħ W L ν : ℝ) (μ : orbits H → Bool → ℝ) (K : Set (EndKind H)), 0 < ħ ∧ 0 < W ∧ 0 < L ∧ 0 < ν ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ K.Finite ∧ ∀ S₀ : ℝ, ∃ C A : ℝ, 0 ≤ A ∧ ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → ∀ Z : Set X.S, B.punct ⊆ Z →
      (∀ ψ : OpenPartialHomeomorph X.S ℂ, HolChart X.j ψ → ball 0 1 ⊆ ψ.target → (∀ z ∈ ball (0 : ℂ) 1, ψ.symm z ∉ Z) → ‖fderiv ℝ (ambC Φ (fun z => B.a (ψ.symm z)) fun z => B.u (ψ.symm z)) 0‖ ≤ C₁) →
      ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ∀ (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L ≤ R) →
        (∀ p : ℝ × ℝ, p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → expPolar p ∈ φ.target ∧ X.polar φ p ∉ Z) →
        (∀ s, Ioo (s - W) (s + W) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → B.areaMeasure (X.polar φ '' (Ioo (s - W) (s + W) ×ˢ univ)) < ENNReal.ofReal ħ) →
            (∃ κ ∈ K, ∃ c, ∃ m ∈ Icc (0 : ℝ) 1, ∃ q : Q, DecaysBoth (S₀ + L) C (κ.rate μ μ₀) fin R (fun p => ((B.a (X.polar φ p), Φ (B.u (X.polar φ p))) : SFT.Tgt N)) (neckModel Φ κ c m q)) ∧
            ∀ s, S₀ + L ≤ s → B.areaMeasure (X.polar φ '' {p | s < p.1 ∧ (fin → p.1 < R - s)}) ≤ ENNReal.ofReal (A * Real.exp (-(ν * s))) := by
  obtain ⟨ħ, W, L, ν, μ, hħ, hW, hL, hν, hμ, key⟩ := exists_small_area_decay J hn hN hΦ δ h0 h2 (C₁ * (4 * Real.pi))
  choose M A hM hA key using key
  refine ⟨ħ, W, L + 1, ν, μ, insert none ((fun x : orbits H × Bool => some x) '' ({P : orbits H | P.1.T ≤ C₁ * (4 * Real.pi)} ×ˢ univ)), hħ, hW, by linarith, hν, hμ, (((finite_orbits_le hN _).prod finite_univ).image _).insert _, fun S₀ => ⟨M (S₀ + 1), A (S₀ + 1), hA _, fun X _ _ B hB Z hZ hgrad φ hφ fin R hR hav hA' => ?_⟩⟩
  have hsub : cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R) ⊆ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s hs => by
    rw [mem_cylI_top] at hs ⊢
    exact ⟨by linarith [hs.1], fun hf => by linarith [hs.2 hf]⟩
  have hnear : ∀ s ∈ cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R), ∀ s', |s' - s| < 1 → s' ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun s hs s' hs' => by
    rw [mem_cylI_top] at hs ⊢
    have := abs_lt.1 hs'
    exact ⟨by linarith [hs.1], fun hf => by linarith [hs.2 hf]⟩
  have hhol : ∀ x ∉ Z, CylHol J.Jtilde X.j B.a B.u x := fun x hx => hB.cylHol fun h => hx (hZ h)
  have hJ : IsJCyl J (cylI ((S₀ + 1 : ℝ) : WithBot ℝ) (cylTop fin (S₀ + 1) R)) (fun p => B.a (X.polar φ p)) fun p => B.u (X.polar φ p) :=
    isJCyl_of_curveHol (fun p hp => (hhol _ (hav p (hsub hp)).2).strip (holStrip_polar_chart hφ (hav p (hsub hp)).1)) (fun s t => by rw [NodedSurface.polar_add_one]) fun s t => by rw [NodedSurface.polar_add_one]
  have h5 := key (S₀ + 1) _ _ fin R (fun hf => by linarith [hR hf]) hJ (fun p hp => norm_fderiv_polar_le hΦ hhol hgrad hφ fun p' hp' => hav p' (hnear _ hp.1 _ hp')) fun s hs => by
    rw [← hB.areaMeasure_polar hφ measurableSet_Ioo fun p (hp : p.1 ∈ Ioo (s - W) (s + W)) => ⟨(hav p (hsub (hs hp))).1, fun h => (hav p (hsub (hs hp))).2 (hZ h)⟩]
    exact hA' s (hs.trans hsub)
  refine ⟨?_, fun s hs => ?_⟩
  · rcases h5.1 with ⟨P, hP, b, c, m, h⟩ | ⟨c, q, h⟩
    · obtain ⟨m', hm', e⟩ := exists_phase (Φ := Φ) (some (P, b)) c m ((rep P.1).1 0)
      refine ⟨some (P, b), Or.inr ⟨(P, b), ⟨hP, trivial⟩, rfl⟩, c, m', hm', (rep P.1).1 0, ?_⟩
      rw [e]; exact h.mono (by linarith) le_rfl
    · exact ⟨none, Or.inl rfl, c, 0, ⟨le_rfl, zero_le_one⟩, q, h.mono (by linarith) le_rfl⟩
  · set I : Set ℝ := {s' | s < s' ∧ (fin → s' < R - s)} with hI
    have hIm : MeasurableSet I := by
      by_cases hf : fin
      · have : I = Ioo s (R - s) := by ext x; simp [hI, hf]
        rw [this]; exact measurableSet_Ioo
      · have : I = Ioi s := by ext x; simp [hI, hf]
        rw [this]; exact measurableSet_Ioi
    have hIs : ∀ p : ℝ × ℝ, p.1 ∈ I → p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun p hp => by
      rw [mem_cylI_top]; exact ⟨by linarith [hp.1], fun hf => by linarith [hp.2 hf]⟩
    have e1 : ({p | s < p.1 ∧ (fin → p.1 < R - s)} : Set (ℝ × ℝ)) = I ×ˢ univ := by ext p; simp [hI]
    rw [e1, hB.areaMeasure_polar hφ hIm fun p (hp : p.1 ∈ I) => ⟨(hav p (hIs p hp)).1, fun h => (hav p (hIs p hp)).2 (hZ h)⟩]
    refine le_trans ?_ (h5.2 s (by linarith))
    have e2 : I ×ˢ Ioc (0 : ℝ) 1 = {p : ℝ × ℝ | s < p.1 ∧ (fin → p.1 < R - s) ∧ p.2 ∈ Ioc (0 : ℝ) 1} := by ext p; simp [hI, and_assoc]
    rw [e2]
    exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **The form of a building on a cylinder with small area.** -/
theorem exists_form_of_small_area (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hΦ : IsProperEmbedding E Φ) (δ : WeightSelector J) {μ₀ : ℝ} (h0 : 0 < μ₀) (h2 : μ₀ < 2 * Real.pi) (Λ : ℝ) :
    ∃ (ħ L : ℝ) (μ : orbits H → Bool → ℝ) (K : Set (EndKind H)), 0 < ħ ∧ 0 < L ∧ (∀ P b, δ.δ (some P) < μ P b) ∧ K.Finite ∧ ∀ S₀ : ℝ, ∃ C : ℝ, ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
      ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ∀ (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 2 * L ≤ R) →
        (∀ p : ℝ × ℝ, p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) → expPolar p ∈ φ.target ∧ X.polar φ p ∉ B.punct) →
          B.areaMeasure (X.polar φ '' {p | p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R)}) < ENNReal.ofReal ħ →
            ∃ κ ∈ K, ∃ c, ∃ m ∈ Icc (0 : ℝ) 1, ∃ q : Q, DecaysBoth (S₀ + L) C (κ.rate μ μ₀) fin R (fun p => ((B.a (X.polar φ p), Φ (B.u (X.polar φ p))) : SFT.Tgt N)) (neckModel Φ κ c m q) := by
  obtain ⟨ħ₁, hħ₁, C₁, hC₁⟩ := exists_gradient_bound_building hn hN J hΦ Λ
  obtain ⟨ħ₂, W, L, ν, μ, K, hħ₂, hW, hL, hν, hμ, hK, key⟩ := exists_form_of_windows J hn hN hΦ δ h0 h2 C₁
  choose M A hA key using key
  refine ⟨min ħ₁ ħ₂, L, μ, K, lt_min hħ₁ hħ₂, hL, hμ, hK, fun S₀ => ⟨M S₀, fun X _ _ B hB hΛ φ hφ fin R hR hav hA => ?_⟩⟩
  set Z : Set X.S := X.polar φ '' {p | p.1 ∈ cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R)} with hZ
  have hZp : ∀ x ∈ Z, x ∉ B.punct := by rintro _ ⟨p, hp, rfl⟩; exact (hav p hp).2
  refine (key S₀ X B hB Zᶜ (fun x hx hxZ => hZp x hxZ hx) (fun ψ hψ ht hp => ?_) φ hφ fin R hR (fun p hp => ⟨(hav p hp).1, fun h => h ⟨p, hp, rfl⟩⟩) fun s hs => ?_).1
  · have h3 : ball (0 : ℂ) (1 / 2) ⊆ ψ.target := (ball_subset_ball (by norm_num)).trans ht
    refine hC₁ X B hB hΛ ψ hψ ht (fun z hz => hZp _ (not_not.1 (hp z hz))) ?_
    rw [← hB.areaMeasure_image hψ measurableSet_ball h3]
    refine (measure_mono ?_).trans_lt (hA.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    rintro _ ⟨z, hz, rfl⟩
    exact not_not.1 (hp z (ball_subset_ball (by norm_num) hz))
  · exact (measure_mono (image_mono fun (p : ℝ × ℝ) hp => hs hp.1)).trans_lt (hA.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

end SFT.Compactness
