import SFT.Invariance.PathReadStrong
import SFT.Orientation.PathIndep

/-!
# The reading along a path for given columns and conditions which vary

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8.

* **`PathData.eventually_read_sub_of`**: as `PathData.eventually_read_sub`, for a given independent selection `j` of the sections with `T ⊕ φ_j` onto at the parameter `0`.
* **`PathData.eventually_read_sub_strong`**: the same for conditions `π_q` such that `q ↦ π_q v` is continuous for each vector `v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X))
    (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]

/-- If the selected sections are independent, the selection has no repetition. -/
theorem PathData.injective_of_phiSub {hf : B.IsScFredholmSection f} {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hf c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet) {m : ℕ} (j : Fin m → Fin D.k) (q : Icc (0 : Fin 1 → ℝ) 1)
    (hinj : Injective (D.phiSub hs j q)) : Injective j := fun i i' hii => by
  have h1 : (Pi.single i 1 : Fin m → ℝ) = Pi.single i' 1 := hinj (Subtype.ext (by
    rw [D.coe_phiSub, D.coe_phiSub, Finset.sum_eq_single i, Finset.sum_eq_single i', Pi.single_eq_same, Pi.single_eq_same, hii]
    · intro l _ hl; rw [Pi.single_eq_of_ne hl, zero_smul]
    · intro hl; exact absurd (Finset.mem_univ _) hl
    · intro l _ hl; rw [Pi.single_eq_of_ne hl, zero_smul]
    · intro hl; exact absurd (Finset.mem_univ _) hl))
  by_contra hne
  have h2 := congrFun h1 i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
  exact one_ne_zero h2

variable (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
include hX hbump hsec

/-- **The readings along a path near `0`** for given independent sections `s_{j(1)}, …, s_{j(m)}` with `T₀ ⊕ φ₀` onto: if `(φ, π)` stabilizes at the parameter `0`, then also near `0`, and the transport does not change the reading. -/
theorem PathData.eventually_read_sub_of {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hγc : Continuous γ) (hs : ∀ q, γ q ∈ PX.smoothSet)
    {m : ℕ} (j : Fin m → Fin D.k) (hinj : Injective (D.phiSub hs j par0)) (hsurj : Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0))) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : c.φ.model.E 0 →L[ℝ] K} (h : (D.stabSub hs j π par0).Good (D.op hs par0)) :
      ∀ᶠ b in 𝓝 par0, ∃ h' : (D.stabSub hs j π b).Good (D.op hs b),
        ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = γ par0) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ par0) (hs par0)),
          Stab.read h' (D.orAt hs b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ (hs par0) (hs b) o))) =
            Stab.read h (D.orAt hs par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o)) := by
  obtain ⟨N, hN, hext⟩ := IsStabKernels.exists_subfamily D.isStab hft.toIsScFredholmSection (fun q => hs q) par0 j (D.injective_of_phiSub hs j par0 hinj) hsurj
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hN
  let Q' : Type := Metric.ball par0 ε₁
  let ι : C(Q', Icc (0 : Fin 1 → ℝ) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let q₀ : Q' := ⟨par0, Metric.mem_ball_self hε₁⟩
  obtain ⟨Λ₁, hΛ₁⟩ := hext ι fun q => hball₁ q.2
  have hev : ∀ᶠ b in 𝓝 par0, (D.stabSub hs j π b).Good (D.op hs b) := by
    have h1 := IsStabKernels.eventually_good hΛ₁ hft.toIsScFredholmSection (fun q => hs (ι q)) (q₀ := q₀) (π := π) h
    have h2 := (Metric.isOpen_ball (x := par0) (ε := ε₁)).isOpenEmbedding_subtypeVal.map_nhds_eq q₀
    have h3 : ∀ᶠ b in map ι (𝓝 q₀), (D.stabSub hs j π b).Good (D.op hs b) := h1
    exact h2 ▸ h3
  obtain ⟨G, hGn, hG⟩ : ∃ G ∈ 𝓝 (γ par0), (orLocalTransport hX hbump hft hsec).Good G := by
    obtain ⟨G, hG, hx⟩ := (orLocalTransport hX hbump hft hsec).exists_good _ (hs par0)
    exact ⟨G, ((orLocalTransport hX hbump hft hsec).isOpen hG).mem_nhds hx, hG⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (Filter.Eventually.and hN ((hγc.comp continuous_subtype_val).continuousAt.eventually_mem hGn)))
  filter_upwards [Metric.ball_mem_nhds par0 hε] with b hb
  have hall : ∀ q, dist (scaleI b q) par0 < ε := fun q => by
    refine lt_of_le_of_lt ?_ hb
    have e0 : ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) = 0 := rfl
    rw [Subtype.dist_eq, Subtype.dist_eq, e0, dist_zero_right, dist_zero_right]
    change ‖(q : Fin 1 → ℝ) 0 • (b : Fin 1 → ℝ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (q.2.1 0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (q.2.2 0)
  -- the data along `q ↦ γ(q b)`
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q => q 0 • (b : Fin 1 → ℝ)
  let A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (b : Fin 1 → ℝ)
  have hgA : (fun q => A q + 0) = g := funext fun q => add_zero _
  have hg : MapsTo g (Icc 0 1) (Icc 0 1) := fun q hq => (scaleI b ⟨q, hq⟩).2
  have hgc : Continuous g := (continuous_apply 0).smul continuous_const
  obtain ⟨Λ', hΛ'⟩ := hext (scaleI b) fun q => (hball (hall q)).2.1
  have hrep : ∀ {T : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (hT : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection T), (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (reparamSection g T hT.1) := fun {T} hT => by
    have h1 := hT.reparam A 0
    simp only [hgA] at h1
    exact h1
  let D' : PathData hft.toIsScFredholmSection c hc (fun q => γ (g q)) (fun q => hγ (g q)) :=
    { S := reparamSection g D.S D.isScPlus_S.1
      isScPlus_S := hrep D.isScPlus_S
      zero := ((hgc.tendsto_nhdsSet hg).eventually D.zero).mono fun q hq => (isZeroAt_sectionAdd_reparamSection _ g D.isScPlus_S.1 q _).2 hq
      k := m
      s := fun i => reparamSection g (D.s (j i)) (D.isScPlus_s (j i)).1
      isScPlus_s := fun i => hrep (D.isScPlus_s (j i))
      Λ := Λ'
      isStab := hΛ' }
  let one : Icc (0 : Fin 1 → ℝ) 1 := ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩
  have e0 : scaleI b par0 = par0 := Subtype.ext (zero_smul ℝ (b : Fin 1 → ℝ))
  have e1 : scaleI b one = b := Subtype.ext (one_smul ℝ (b : Fin 1 → ℝ))
  have hgood : ∀ q, (IsStabKernels.stab D'.isStab (fun q => hs (g q)) π q).Good (IsStabKernels.opT D'.isStab hft.toIsScFredholmSection (fun q => hs (g q)) q) := fun q => (hball (hall q)).1
  have hGq : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ (g q) ∈ G := fun q hq => (hball (hall ⟨q, hq⟩)).2.2
  have key : ∀ (a₀ a₁ : Icc (0 : Fin 1 → ℝ) 1), scaleI b par0 = a₀ → scaleI b one = a₁ → ∀ (h₀ : (D.stabSub hs j π a₀).Good (D.op hs a₀)) (h₁ : (D.stabSub hs j π a₁).Good (D.op hs a₁))
      (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (g q)) (k₀ : γ (g (pt1 0)) = γ a₀) (k₁ : γ (g (pt1 1)) = γ a₁) (o : Orx f hft.toIsScFredholmSection (γ a₀) (hs a₀)),
      Stab.read h₁ (D.orAt hs a₁ (toChartOr hft.toIsScFredholmSection (hs a₁) c hc (hγ a₁) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (g q)) hγg k₀ k₁ (hs a₀) (hs a₁) o))) =
        Stab.read h₀ (D.orAt hs a₀ (toChartOr hft.toIsScFredholmSection (hs a₀) c hc (hγ a₀) o)) := by
    rintro _ _ rfl rfl h₀ h₁ hγg k₀ k₁ o
    have h2 := D'.toChartOr_transport hX hbump hft hsec (fun q => hs (g q)) hG hGq id (ContinuousLinearMap.id ℝ _) 0 (fun q => (add_zero _).symm) (mapsTo_id _) hγg par0 one rfl rfl k₀ k₁ o
    have h3 := IsStabKernels.read_push D'.isStab hft.toIsScFredholmSection (fun q => hs (g q)) hgood par0 one (toChartOr hft.toIsScFredholmSection (hs _) c hc (hγ _) o)
    rw [← h2] at h3
    exact h3
  exact ⟨(hball hb).1, fun hγg h₀ h₁ o => key par0 b e0 e1 h _ hγg h₀ h₁ o⟩

/-- **The reading along a path for given columns and strongly continuous conditions.** -/
theorem PathData.eventually_read_sub_strong {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hγc : Continuous γ) (hs : ∀ q, γ q ∈ PX.smoothSet)
    {m : ℕ} (j : Fin m → Fin D.k) (hinj : Injective (D.phiSub hs j par0)) (hsurj : Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0))) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] K} (hπ : ∀ v, Continuous fun q => π q v)
    (h : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) par0).Good (D.op hs par0)) :
      ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∃ h' : (D.stabSub hs j (π b) b).Good (D.op hs b),
        ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = γ par0) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ par0) (hs par0)),
          Stab.read h' (D.orAt hs b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ (hs par0) (hs b) o))) =
            Stab.read h (D.orAt hs par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o)) := by
  have h0 := D.eventually_read_sub_of hX hbump hft hsec hγc hs j hinj hsurj h
  obtain ⟨N, hN, hext⟩ := IsStabKernels.exists_subfamily D.isStab hft.toIsScFredholmSection (fun q => hs q) par0 j (D.injective_of_phiSub hs j par0 hinj) hsurj
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hN
  let Q' : Type := Metric.ball par0 ε₁
  let ι : C(Q', Icc (0 : Fin 1 → ℝ) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let q₀ : Q' := ⟨par0, Metric.mem_ball_self hε₁⟩
  obtain ⟨Λ₁, hΛ₁⟩ := hext ι fun q => hball₁ q.2
  obtain ⟨N₁, hN₁⟩ := eventually_bounded_of_continuous hπ (par0 : Icc (0 : Fin 1 → ℝ) 1)
  have hιc : Continuous fun q : Q' => ((ι q : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) := continuous_subtype_val.comp ι.continuous
  have hN₂ : ∀ᶠ q in 𝓝 q₀, ‖π (ι q)‖ ≤ N₁ := (hιc.tendsto q₀).eventually hN₁
  have h1 := IsStabKernels.eventually_read_strong_var hΛ₁ hft.toIsScFredholmSection (fun q => hs (ι q)) (q₀ := q₀) (π := fun q : Q' => π (ι q)) (fun v => ((hπ v).comp hιc).continuousAt) hN₂ h
  have h2 := (Metric.isOpen_ball (x := par0) (ε := ε₁)).isOpenEmbedding_subtypeVal.map_nhds_eq q₀
  have h3 : ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in map ι (𝓝 q₀), ∃ (h1 : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) b).Good (D.op hs b)) (h2 : (D.stabSub hs j (π b) b).Good (D.op hs b)), ∀ r : Or (D.op hs b), Stab.read h2 r = Stab.read h1 r := h1
  have h4 : ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝 par0, ∃ (h1 : (D.stabSub hs j (π (par0 : Icc (0 : Fin 1 → ℝ) 1)) b).Good (D.op hs b)) (h2 : (D.stabSub hs j (π b) b).Good (D.op hs b)), ∀ r : Or (D.op hs b), Stab.read h2 r = Stab.read h1 r := h2 ▸ h3
  filter_upwards [h0, h4] with b ⟨g1, k1⟩ ⟨g2, g3, k2⟩
  exact ⟨g3, fun hγg h₀ h₁ o => (k2 _).trans (k1 hγg h₀ h₁ o)⟩

end SFT.Orientation
