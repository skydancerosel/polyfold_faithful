import GWMemoir.P1BunU1

/-!
# The far parts on the two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52, and Theorem 2.55, pp. 57–60), Theorem 5.1 (pp. 135–147) and Lemma 3.17 (pp. 72–74).

The far part of `GWMemoir.P1BunU1` for a cut-off `Ω` supported away from the node, written on the
sphere where it is used: `μ₂ = Ω · (K')⁻¹ dg (K F₂)(D ·) dD`, `μ₁ = 0` for the second sphere, and
`M' μ₁ = Ω · dg (M F₁)(D ·) dD`, `μ₂ = 0` for the first.  No gluing parameter occurs.

* **`p1buc2_far1`**, **`p1buc2_far2`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The values -/

section Val

variable {g : HolAutS2} {D : S2D} {c : ℂ} (hc : c ∈ t4kΛ) {η η' : Section E2 twoSpheres}
  {Ω : S2 → ℝ} (F : Form E2 twoSpheres)

lemma p1buc2_G_van {D : S2D} {z : S2} (h : Ω z = 0) : p1bx8G hc η g Ω D F z = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ((Ω z) • _ : E2) = 0
  rw [h, zero_smul]

/-- The far form on the first sphere, where `β_c ∘ D = 1` on the support of `Ω`. -/
lemma p1buc2_G1 {z : S2} (h : Ω z ≠ 0 → zyB c (D z) = 1) :
    p1bx8G hc η g Ω D F z = Ω z • p1bxOmP g D 0 η F z := by
  by_cases h0 : Ω z = 0
  · rw [p1buc2_G_van hc F h0, h0, zero_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    change Ω z • g.d (p1bu1G c η (D z)) ((p1bu1TrN hc η (p1bu1_hU η)).H F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) =
      Ω z • g.d (p1bxMP 0 η (D z)) (p1bxWP 0 η F (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v))
    rw [p1bx10_G_one η (h h0), p1bx10_H_one hc η (h h0) F, p1bx11_MP_far η (Or.inl rfl),
      p1bx11_WP_far η (by norm_num) (Or.inl rfl) F]

/-- The far form of the second sphere, read on the first by `I_c`. -/
lemma p1buc2_G2 {w : S2} (h : Ω w ≠ 0 → zyB c (t4kI c (D w)) = 0) :
    zwPull (t4kI c) (p1bx8G hc η g (fun z => Ω (t4kI c z)) (p1bxHat c D) F) w =
      Ω w • p1bxOmM g D 0 η F w := by
  have hI : t4kI c (t4kI c w) = w := t4kI_invol hc w
  have e0 : zwPull (t4kI c) (p1bx8G hc η g (fun z => Ω (t4kI c z)) (p1bxHat c D) F) w =
      (Ω (t4kI c (t4kI c w)) • g.d (p1bu1G c η (p1bxHat c D (t4kI c w)))).comp
        (zwPull (t4kI c) (zwPull (p1bxHat c D) ((p1bu1TrN hc η (p1bu1_hU η)).H F)) w) :=
    ContinuousLinearMap.ext fun v => rfl
  have e1 : p1bxHat c D (t4kI c w) = t4kI c (D w) := by
    change t4kI c (D (t4kI c (t4kI c w))) = _; rw [hI]
  have e2 : zwPull (t4kI c) (zwPull (p1bxHat c D) ((p1bu1TrN hc η (p1bu1_hU η)).H F)) =
      zwPull D (zwPull (t4kI c) ((p1bu1TrN hc η (p1bu1_hU η)).H F)) := by
    rw [p1bxHat, zwPull_trans, zwPull_trans, zwPull_I_I hc]
  rw [e0, e1, e2, hI]
  by_cases h0 : Ω w = 0
  · refine ContinuousLinearMap.ext fun v => ?_
    change ((Ω w) • _ : E2) = ((Ω w) • _ : E2)
    rw [h0, zero_smul, zero_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    change Ω w • g.d (p1bu1G c η (t4kI c (D w)))
        (zwPull (t4kI c) ((p1bu1TrN hc η (p1bu1_hU η)).H F) (D w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D w v)) =
      Ω w • g.d (p1bxMM 0 η (D w)) (p1bxWM 0 η F (D w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D w v))
    rw [p1bx10_G_zero hc η (h h0), p1bx10_H_zero hc η (h h0) F, p1bx11_MM_far η (by norm_num)
      (Or.inl rfl), p1bx11_WM_far η (by norm_num) (Or.inl rfl) F]

end Val

/-! ## 2. The far parts -/

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

set_option hygiene false in
local notation "EU" => p1NEuSc hA δ h0 hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA δ h0 hmono hD
set_option hygiene false in
local notation "QQ" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- A fixed small gluing parameter. -/
lemma p1buc2_exists_c {r : ℝ} (hr : 0 < r) (S : ℝ) : ∃ c ∈ t4kΛ, ‖c‖ < r ∧ ‖c‖ < ntSpA1 C ∧
    (∀ z, p1nsHt z ≤ p1nnHs S → zyB c z = 1) ∧
      ∀ w, p1nsHt w ≤ p1nnHs S → zyB c (t4kI c w) = 0 := by
  obtain ⟨ε, hε, hεb⟩ := p1bx17_small_b S
  set m : ℝ := min (min ε r) (min (ntSpA1 C) (1 / 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hε hr) (lt_min (ntSpA1_pos C) (by norm_num))
  have hcn : ‖((m / 2 : ℝ) : ℂ)‖ = m / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcm' : ‖((m / 2 : ℝ) : ℂ)‖ < m := by rw [hcn]; linarith
  have hcΛ : ((m / 2 : ℝ) : ℂ) ∈ t4kΛ := ⟨fun h => by rw [h, norm_zero] at hcn; linarith,
    hcm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have h := hεb _ hcΛ (hcm'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  exact ⟨_, hcΛ, hcm'.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
    hcm'.trans_le ((min_le_right _ _).trans (min_le_left _ _)), h.1, h.2⟩

variable (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} (hr : P1bx6Rad hA δ h0 hmono hD As r) {u₀ : QQ}
    {G : Set QQ} (hGo : IsOpen G) (hu₀ : u₀ ∈ G) {x x' : QQ → (EU) 0}
    (hx : IsScSmooth (E := parDom V W) (F := EU) G x)
    (hx' : IsScSmooth (E := parDom V W) (F := EU) G x')
    (hx₀ : ‖x u₀‖ < r) (hx₀' : ‖x' u₀‖ < r)
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω) {S : ℝ}
    (hΩS : ∀ z, Ω z ≠ 0 → p1nsHt z ≤ p1nnHs S)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : QQ → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) (hfix : D (κ u₀) (pt 2) = pt 2)

include hG hs1 hAs h1 hr hGo hu₀ hx hx' hx₀ hx₀' hΩ hΩS hΛ hNf hD' hhol hκ hκ₀ hfix

/-- **The far part of the first sphere.** -/
theorem p1buc2_far1 :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 → g.φ (p1bxPre (ηe (x u)) (Sum.inl (D (κ u) y))) =
            p1bxPre (ηe (x' u)) (Sum.inl y)) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 → ∃ μ : Form E2 twoSpheres,
              repC (μ : Form E2 sphTree2.X) (T u w).1 ∧
              (∀ z, (p1bu1M (ηe (x' u)) z).comp (μ (Sum.inl z)) =
                Ω z • p1bxOmP g (D (κ u)) 0 (ηe (x u)) F z) ∧
              (∀ z, Ω z = 0 → μ (Sum.inl z) = 0) ∧ ∀ z, μ (Sum.inr z) = 0 := by
  obtain ⟨S', hS', hev⟩ := p1bx17_maps hΛ hNf hD' hκ₀ hfix S
  obtain ⟨c, hc, hcr, hcA, c1, c2⟩ := p1buc2_exists_c C ((norm_nonneg _).trans_lt hx₀) S'
  obtain ⟨G₁, hG₁, hu₁, hs₁, hm₁, T, hT, HT⟩ := p1buc1_exists_far C hAs hA δ h0 hmono hD hG hs1 h1
    hr hc hcr hcA hGo hu₀ hx hx' hx₀ hx₀' g hΩ hΛ hNf hD' hhol hκ hκ₀
  have hκc : ContinuousAt κ u₀ := (hκ.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  obtain ⟨G₂, hG₂, hG₂o, hu₂⟩ := _root_.mem_nhds_iff.1 (hκc.eventually hev)
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂o, ⟨hu₁, hu₂⟩, fun u hu => hs₁ hu.1, fun u hu => hm₁ hu.1, T,
    hT.mono (hG₁.inter hG₂o) inter_subset_left, fun u hu hrel F w hF hw => ?_⟩
  have low : ∀ z, Ω z ≠ 0 → zyB c z = 1 := fun z hz =>
    c1 z ((hΩS z hz).trans (p1nnHs_mono' hS'))
  have low' : ∀ z, Ω z ≠ 0 → zyB c (D (κ u) z) = 1 := fun z hz => c1 _ (hG₂ hu.2 z (hΩS z hz))
  have h := HT u hu.1 (fun y hy => by
    rw [p1bx10_G_one _ (low' y hy), p1bx10_G_one _ (low y hy)]; exact hrel y hy) F w hF hw
  refine ⟨_, h, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : Ω z = 0
    · rw [p1bx10_B_van hc _ (p1buc2_G_van hc F hz), hz, zero_smul, ContinuousLinearMap.comp_zero]
    · rw [p1bx10_B_one hc _ (low z hz), p1buc2_G1 hc F fun _ => low' z hz]
  · exact p1bx10_B_van hc _ (p1buc2_G_van hc F hz)
  · refine p1bx10_B_van2 hc _ ?_
    by_cases hz : Ω (t4kI c z) = 0
    · exact Or.inl (p1buc2_G_van hc F hz)
    · exact Or.inr (low _ hz)

/-- **The far part of the second sphere.** -/
theorem p1buc2_far2 :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 → g.φ (p1bxPre (ηe (x u)) (Sum.inr (D (κ u) y))) =
            p1bxPre (ηe (x' u)) (Sum.inr y)) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 → ∃ μ : Form E2 twoSpheres,
              repC (μ : Form E2 sphTree2.X) (T u w).1 ∧
              (∀ z, (p1bxKM (ηe (x' u)) z).comp (μ (Sum.inr z)) =
                Ω z • p1bxOmM g (D (κ u)) 0 (ηe (x u)) F z) ∧
              (∀ z, Ω z = 0 → μ (Sum.inr z) = 0) ∧ ∀ z, μ (Sum.inl z) = 0 := by
  obtain ⟨S', hS', hev⟩ := p1bx17_maps hΛ hNf hD' hκ₀ hfix S
  obtain ⟨c, hc, hcr, hcA, c1, c2⟩ := p1buc2_exists_c C ((norm_nonneg _).trans_lt hx₀) S'
  obtain ⟨G₁, hG₁, hu₁, hs₁, hm₁, T, hT, HT⟩ := p1buc1_exists_far C hAs hA δ h0 hmono hD hG hs1 h1
    hr hc hcr hcA hGo hu₀ hx hx' hx₀ hx₀' g (Ω := fun z => Ω (t4kI c z))
    (hΩ.comp (t4kI c).contMDiff) hΛ
    (Nf := fun p => t4kI c (Nf (p.1, t4kI c p.2)))
    (fun κ hκ y => by
      have h1 : ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) ∞
          (fun p : Pa × S2 => (p.1, t4kI c p.2)) (κ, y) :=
        contMDiffAt_fst.prodMk ((t4kI c).contMDiff.contMDiffAt.comp (κ, y) contMDiffAt_snd)
      exact (t4kI c).contMDiff.contMDiffAt.comp (κ, y)
        (ContMDiffAt.comp (κ, y) (hNf κ hκ (t4kI c y)) h1))
    (D := fun κ => p1bxHat c (D κ))
    (fun κ hκ y => congrArg (t4kI c) (hD' κ hκ (t4kI c y)))
    (fun κ hκ => p1bx17_holo_trans (p1bx17_holo_trans (p1bx17_I_holo c) (hhol κ hκ))
      (p1bx17_I_holo c)) hκ hκ₀
  have hκc : ContinuousAt κ u₀ := (hκ.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  obtain ⟨G₂, hG₂, hG₂o, hu₂⟩ := _root_.mem_nhds_iff.1 (hκc.eventually hev)
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂o, ⟨hu₁, hu₂⟩, fun u hu => hs₁ hu.1, fun u hu => hm₁ hu.1, T,
    hT.mono (hG₁.inter hG₂o) inter_subset_left, fun u hu hrel F w hF hw => ?_⟩
  have low : ∀ z, Ω z ≠ 0 → zyB c (t4kI c z) = 0 := fun z hz =>
    c2 z ((hΩS z hz).trans (p1nnHs_mono' hS'))
  have low' : ∀ z, Ω z ≠ 0 → zyB c (t4kI c (D (κ u) z)) = 0 := fun z hz =>
    c2 _ (hG₂ hu.2 z (hΩS z hz))
  have h := HT u hu.1 (fun y hy => by
    have e1 := p1bx10_G_zero hc (ηe (x' u)) (low _ hy)
    rw [t4kI_invol hc] at e1
    have e2 : p1bu1G c (ηe (x u)) (p1bxHat c (D (κ u)) y) =
        p1bxPre (ηe (x u)) (Sum.inr (D (κ u) (t4kI c y))) := p1bx10_G_zero hc _ (low' _ hy)
    rw [e1]
    exact (congrArg g.φ e2).trans (hrel _ hy)) F w hF hw
  have van : ∀ z, Ω z = 0 →
      p1bx8G hc (ηe (x u)) g (fun z => Ω (t4kI c z)) (p1bxHat c (D (κ u))) F (t4kI c z) = 0 :=
    fun z hz => p1buc2_G_van hc F (Ω := fun z => Ω (t4kI c z)) (by
      change Ω (t4kI c (t4kI c z)) = 0; rw [t4kI_invol hc]; exact hz)
  refine ⟨_, h, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : Ω z = 0
    · rw [p1bx10_B_van2 hc _ (Or.inl (van z hz)), hz, zero_smul, ContinuousLinearMap.comp_zero]
    · rw [p1bx10_B_zero hc _ (low z hz), p1buc2_G2 hc F fun _ => low' z hz]
  · exact p1bx10_B_van2 hc _ (Or.inl (van z hz))
  · by_cases hz : Ω (t4kI c z) = 0
    · exact p1bx10_B_van hc _ (p1buc2_G_van hc F (Ω := fun z => Ω (t4kI c z)) hz)
    · refine p1bx10_B_van' hc _ ?_ _
      have := low _ hz
      rwa [t4kI_invol hc] at this

end Far

end GWMemoir
