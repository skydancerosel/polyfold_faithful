import SFT.Orientation.PathPush
import SFT.Orientation.PathSub

/-!
# The readings along a path with independent sections

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3, Lemmas 6.6.4, 6.6.5 and Theorem 6.6.11.

Let `s₁, …, s_k` be the sc⁺-sections along a path `γ`. From them sections `s_{j(1)}, …, s_{j(m)}` can be chosen with independent values at `γ(0)`, which still have the property of the stabilized kernels near `0`. The inclusion of `ℝᵐ` by these values is injective, so the map `π` of the stabilization can be taken on the space of
the variations alone.

* `PathData.op`, `PathData.phiSub`, `PathData.stabSub`: the linearizations, and the stabilizations by chosen sections. `PathData.exists_good_sub`: a stabilization at one parameter.
* **`PathData.eventually_read_sub`**: near the parameter `0` the reading by the chosen sections does not change under the transport.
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

namespace PathData

variable {hf : B.IsScFredholmSection f} {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hf c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet)

/-- The linearization `T_q` of `f + S_q` at `γ(q)`. -/
def op (q : Icc (0 : Fin 1 → ℝ) 1) : FredholmOp (chartPtOf c hc (hγ q) (hs q)).T (chartPtOf c hc (hγ q) (hs q)).K := IsStabKernels.opT D.isStab hf (fun q => hs q) q

/-- The orientation `o` at `γ(q)`, at the operator `T_q`. -/
def orAt (q : Icc (0 : Fin 1 → ℝ) 1) (o : (chartPtOf c hc (hγ q) (hs q)).Or f hf) : Or (D.op hs q) := IsStabKernels.orT D.isStab hf (fun q => hs q) q o

/-- The map `μ ↦ ∑ μ_i s_{j(i)}(γ(q))`. -/
def phiSub {m : ℕ} (j : Fin m → Fin D.k) (q : Icc (0 : Fin 1 → ℝ) 1) : (Fin m → ℝ) →L[ℝ] (chartPtOf c hc (hγ q) (hs q)).K :=
  (chartPtOf c hc (hγ q) (hs q)).stabPhi (fun i => Polyfold.pullbackSlice (D.s (j i)) q) fun i => D.isStab.isSection (j i) q

/-- `(φ_q, π)` with the sections `s_{j(i)}`. -/
def stabSub {m : ℕ} (j : Fin m → Fin D.k) {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : c.φ.model.E 0 →L[ℝ] K) (q : Icc (0 : Fin 1 → ℝ) 1) : Stab (chartPtOf c hc (hγ q) (hs q)).T (chartPtOf c hc (hγ q) (hs q)).K (Fin m → ℝ) K :=
  ⟨D.phiSub hs j q, π.comp (chartPtOf c hc (hγ q) (hs q)).T.subtypeL⟩

/-- For independent sections with `T_q ⊕ φ_q` onto there is a map `π` on the variations such that `(φ_q, π)` stabilizes `T_q`. -/
theorem exists_good_sub {k : ℕ} (j : Fin k → Fin D.k) (q : Icc (0 : Fin 1 → ℝ) 1) (hi : Injective (D.phiSub hs j q)) (ho : Surjective ((D.op hs q).1.coprod (D.phiSub hs j q))) :
    ∃ (m : ℕ) (π : c.φ.model.E 0 →L[ℝ] (Fin m → ℝ)), (D.stabSub hs j π q).Good (D.op hs q) :=
  exists_stab_of_independent (chartPtOf c hc (hγ q) (hs q)).T.subtypeL Subtype.val_injective (D.op hs q) (D.phiSub hs j q) ho hi

theorem coe_phiSub {m : ℕ} (j : Fin m → Fin D.k) (q : Icc (0 : Fin 1 → ℝ) 1) (μ : Fin m → ℝ) : ((D.phiSub hs j q μ).1 : c.F 0) = ∑ i, μ i • c.principal (Polyfold.pullbackSlice (D.s (j i)) q) (c.φ (γ q)) :=
  ChartPoint.coe_stabPhi (chartPtOf c hc (hγ q) (hs q)) (fun i => Polyfold.pullbackSlice (D.s (j i)) q) (fun i => D.isStab.isSection (j i) q) μ

include hc hγ in
/-- The values `S_q(γ(q))` of an sc⁺-section vary continuously with `q`. -/
theorem _root_.SFT.Orientation.continuous_principal_path (hγc : Continuous γ) {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)} (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S) :
    Continuous fun q : Fin 1 → ℝ => c.principal (Polyfold.pullbackSlice S q) (c.φ (γ q)) := by
  set pc := (PullbackChartData.ofProd c 0).toChart (S (0, γ 0)) with hpc
  have hpcc : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsChart pc := (PullbackChartData.ofProd c 0).isChart_toChart B _ hc _
  have h1 : Continuous fun q : Fin 1 → ℝ => S (q, γ q) := (hS.continuousOn_source hpcc).comp_continuous (continuous_id.prodMk hγc) fun q => ⟨mem_univ _, hγ q⟩
  have h2 : Continuous fun q : Fin 1 → ℝ => pc (S (q, γ q)) := by
    refine pc.continuousOn_toFun.comp_continuous h1 fun q => ?_
    change (S (q, γ q)).1.1 ∈ pc.φ.source
    rw [show (S (q, γ q)).1.1 = (q, γ q) from hS.1 (q, γ q)]
    exact ⟨mem_univ _, hγ q⟩
  refine (continuous_snd.comp h2).congr fun q => ?_
  change (c (S (q, γ q)).1.2).2 = (c (S (q, c.φ.symm (c.φ (γ q)))).1.2).2
  rw [c.φ.symm_apply_apply (hγ q)]

theorem continuous_phiSub (hγc : Continuous γ) {m : ℕ} (j : Fin m → Fin D.k) (μ : Fin m → ℝ) : Continuous (show Icc (0 : Fin 1 → ℝ) 1 → c.F 0 from fun q => (D.phiSub hs j q μ).1) := by
  change Continuous fun q : Icc (0 : Fin 1 → ℝ) 1 => (show c.F 0 from (D.phiSub hs j q μ).1)
  simp only [coe_phiSub]
  exact continuous_finset_sum _ fun i _ => ((continuous_principal_path (hc := hc) (hγ := hγ) hγc (D.isScPlus_s (j i))).comp continuous_subtype_val).const_smul (μ i)

end PathData

variable (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough)
include hX hbump hsec

/-- **The readings along a path near `0`** with independent sections: there are `s_{j(1)}, …, s_{j(m)}` with independent values at `γ(0)` and `T₀ ⊕ φ₀` onto; and if `(φ, π)` stabilizes at the parameter `0`, then for `b` near `0` it stabilizes at `b`, and the transport along `γ|[0, b]` does not change the reading. -/
theorem PathData.eventually_read_sub {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hγc : Continuous γ) (hs : ∀ q, γ q ∈ PX.smoothSet) :
    ∃ (m : ℕ) (j : Fin m → Fin D.k), Injective (D.phiSub hs j par0) ∧ Surjective ((D.op hs par0).1.coprod (D.phiSub hs j par0)) ∧
      ∀ {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : c.φ.model.E 0 →L[ℝ] K} (h : (D.stabSub hs j π par0).Good (D.op hs par0)),
      ∀ᶠ b in 𝓝 par0, ∃ h' : (D.stabSub hs j π b).Good (D.op hs b),
        ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = γ par0) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ par0) (hs par0)),
          Stab.read h' (D.orAt hs b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ (hs par0) (hs b) o))) =
            Stab.read h (D.orAt hs par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o)) := by
  obtain ⟨m, j, hli, N, hN, hext⟩ := IsStabKernels.exists_independent D.isStab hft.toIsScFredholmSection (fun q => hs q) par0
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hN
  let Q' : Type := Metric.ball par0 ε₁
  let ι : C(Q', Icc (0 : Fin 1 → ℝ) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let q₀ : Q' := ⟨par0, Metric.mem_ball_self hε₁⟩
  obtain ⟨Λ₁, hΛ₁⟩ := hext ι fun q => hball₁ q.2
  refine ⟨m, j, ?_, ?_, fun {K} _ _ _ {π} h => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun μ hμ => funext fun i => Fintype.linearIndependent_iff.1 hli μ ?_ i
    exact (ChartPoint.coe_stabPhi (chartPtOf c hc (hγ par0) (hs par0)) (fun i => Polyfold.pullbackSlice (D.s (j i)) par0) (fun i => D.isStab.isSection (j i) par0) μ).symm.trans (congrArg Subtype.val hμ)
  · exact IsStabKernels.surj_opT hΛ₁ hft.toIsScFredholmSection (fun q => hs (ι q)) q₀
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

end SFT.Orientation
