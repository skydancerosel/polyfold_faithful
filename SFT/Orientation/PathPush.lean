import SFT.Orientation.PathRead

/-!
# The transport along a path with the sc⁺-sections through the values of the section

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3, Lemmas 6.6.4, 6.6.5 and Theorem 6.6.11.

Let `γ` be an sc-smooth path in the domain of a chart `c`, with `γ([0, 1])` in a set with the local propagation property. In Section 6.6 the transport along `γ` is computed with sc⁺-sections `S_q` with `(f + S_q)(γ(q)) = 0`. An example is `S_q(y) = -R(y, f(γ(q)))` near `γ(q)`, `R` the strong retraction of the chart.

* `PathData`: these sections, sections `s₁, …, s_k` with property (P) and the kernels of the stabilized linearizations.
* **`exists_pathData_of_section`**: they exist for all given sections `S_q`. `exists_pathData`: for the sections of the example.
* **`PathData.toChartOr_transport`**: the transport of the local orientation sets along `γ ∘ g`, `g` affine, is the transport of the kernels.
* **`PathData.eventually_read`**: near the parameter `0` the reading by `(φ, π)` does not change under the transport.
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

/-- **The data along a path `γ`** in the domain of the chart `c`. -/
structure PathData (hf : B.IsScFredholmSection f) (c : StrongBundleChart PX P) (hc : B.IsChart c) (γ : (Fin 1 → ℝ) → X) (hγ : ∀ q, γ q ∈ c.φ.source) where
  S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)
  isScPlus_S : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S
  zero : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd) (paramLift f hf.isScSmooth.1) S) (q, γ q)
  k : ℕ
  s : Fin k → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)
  isScPlus_s : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection (s i)
  Λ : SubspaceFamily (Icc (0 : Fin 1 → ℝ) 1) (c.φ.model.E 0 × (Fin k → ℝ))
  isStab : IsStabKernels f c hc (fun q : Icc (0 : Fin 1 → ℝ) 1 => γ q) (fun q => hγ q) (fun q => Polyfold.pullbackSlice S q) (fun i q => Polyfold.pullbackSlice (s i) q) Λ

/-- A section with `S(y) = -R(y, f(x))` at `y = x` is `-f(x)` there. -/
theorem isZeroAt_of_principal {c : StrongBundleChart PX P} (hf : IsSection P f) {S : X → Y} (hS : IsSection P S) {x : X} (hx : x ∈ c.φ.source) (h : c.principal S (c.φ x) = -(c.R (c.φ x, c.principal f (c.φ x))).2) : IsZeroAt P (sectionAdd P f S) x := by
  refine (c.isZeroAt_iff (hf.sectionAdd hS) hx).2 ?_
  have h1 : c.principal (sectionAdd P f S) (c.φ x) = c.principal f (c.φ x) + c.principal S (c.φ x) := by
    change (c (sectionAdd P f S (c.φ.symm (c.φ x)))).2 = (c (f (c.φ.symm (c.φ x)))).2 + (c (S (c.φ.symm (c.φ x)))).2
    rw [c.φ.symm_apply_apply hx, sectionAdd_apply hf hS, c.snd_add hx]
  have hK : (c.φ x, c.principal f (c.φ x)) ∈ c.R '' (c.U ×ˢ univ) := by
    have h2 := c.toPartialEquiv.map_source (c.mem_source_of_proj (by rw [hf]; exact hx) : f x ∈ c.toPartialEquiv.source)
    rw [c.target_eq] at h2
    have e : c (f x) = (c.φ x, c.principal f (c.φ x)) := c.apply_section' hf hx
    exact e ▸ h2
  have h3 := StrongRetr.ρ_eq_self_of_mem_K c.isRetraction (StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ c.φ.mapsTo_model _ hx)) hK
  change (c.R (c.φ x, c.principal f (c.φ x))).2 = c.principal f (c.φ x) at h3
  rw [h1, h, h3, add_neg_cancel]

/-- **The readings do not change along `g : Q' → Q`** when `(φ, π)` stabilizes at all points of the image of `g`. -/
theorem read_push_comp {Q Q' : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q] [TopologicalSpace Q'] [SimplyConnectedSpace Q'] [LocallyPathConnectedSpace Q'] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet) {π : c.φ.model.E 0 →L[ℝ] K} (g : C(Q', Q))
    (hg : ∀ q, (IsStabKernels.stab hΛ hs π (g q)).Good (IsStabKernels.opT hΛ hf hs (g q))) (a b : Q') (o : (chartPtOf c hc (hy (g a)) (hs (g a))).Or f hf) :
    Stab.read (hg b) (IsStabKernels.orT hΛ hf hs (g b) (IsStabKernels.pushQ hΛ hf hs (g a) (g b) o)) = Stab.read (hg a) (IsStabKernels.orT hΛ hf hs (g a) o) := by
  have h1 := IsStabKernels.read_push (hΛ.comp g) hf (fun q => hs (g q)) hg a b o
  have h2 : IsStabKernels.pushQ (hΛ.comp g) hf (fun q => hs (g q)) a b o = IsStabKernels.pushQ hΛ hf hs (g a) (g b) o :=
    congrArg (fun e => e o) (hΛ.push_comp g hf a b rfl rfl (hs (g a)) (hs (g b)) _ (exists_lift_of_smooth c (hy (g a)) (hs (g a))).choose_spec _ (exists_lift_of_smooth c (hy (g b)) (hs (g b))).choose_spec)
  rw [h2] at h1
  exact h1

variable (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hft : B.IsScFredholmSectionTame f)
include hX hbump

/-- **The data exist for all sc⁺-sections `S_q`** with `(f + S_q)(γ(q)) = 0` for `q` near `[0, 1]`. -/
theorem exists_pathData_of_section {c : StrongBundleChart PX P} (hc : B.IsChart c) {γ : (Fin 1 → ℝ) → X} (hγs : (rnPolyfold 1).IsScSmoothMap PX γ) (hγ : ∀ q, γ q ∈ c.φ.source) {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)}
    (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S) (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (γ q)) :
    ∃ D : PathData hft.toIsScFredholmSection c hc γ hγ, D.S = S := by
  have hz' : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd) (paramLift f hft.toIsScFredholmSection.isScSmooth.1) S) (q, γ q) := by
    filter_upwards [hz] with q hq
    have hG : IsSection (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd) (paramLift (n := 1) f hft.toIsScFredholmSection.isScSmooth.1) S) := (isSection_pullbackLift _).sectionAdd hS.1
    rw [isZeroAt_pullback_iff_pullbackSlice hG q (γ q), pullbackSlice_sectionAdd_paramLift hft.toIsScFredholmSection.isScSmooth.1 hS.1 q]
    exact hq
  obtain ⟨k, s, hs, hP⟩ := lemma_6_6_4 hX hbump hft hγs hS hz'
  obtain ⟨Λ, hΛ⟩ := exists_isStabKernels hft hγs hc (fun q _ => hγ q) hS hz' hs hP
  exact ⟨⟨S, hS, hz', k, s, hs, Λ, hΛ⟩, rfl⟩

/-- **The data exist** along every sc-smooth path in the domain of a chart, with `S_q = -R(·, f(γ(q)))` near `γ(q)`. -/
theorem exists_pathData {c : StrongBundleChart PX P} (hc : B.IsChart c) {γ : (Fin 1 → ℝ) → X} (hγs : (rnPolyfold 1).IsScSmoothMap PX γ) (hγ : ∀ q, γ q ∈ c.φ.source) :
    ∃ D : PathData hft.toIsScFredholmSection c hc γ hγ, ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ᶠ y in 𝓝 (γ q), y ∈ c.φ.source → c.principal (Polyfold.pullbackSlice D.S q) (c.φ y) = -(c.R (c.φ y, c.principal f (c.φ (γ q)))).2 := by
  have hγc : Continuous γ := continuousOn_univ.1 hγs.continuousOn
  have hK : IsCompact (γ '' Icc (0 : Fin 1 → ℝ) 1) := isCompact_Icc.image hγc
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hK c.φ.isOpen_source (by rintro _ ⟨q, -, rfl⟩; exact hγ q)
  obtain ⟨S, hS, hp⟩ := exists_isScPlusSection_principal hft.isScSmooth hγs hc hγ hβ hβs
  obtain ⟨D, rfl⟩ := exists_pathData_of_section hX hbump hft hc hγs hγ hS (by
    filter_upwards [(hγc.tendsto_nhdsSet (mapsTo_image γ _)).eventually hβ1] with q hq
    exact isZeroAt_of_principal hft.isScSmooth.1 (hS.1.pullbackSlice q) (hγ q) (hp q _ (hγ q) hq))
  refine ⟨D, fun q hq => ?_⟩
  filter_upwards [hβ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem γ hq))] with y hy hyc
  exact hp q y hyc hy

variable (hsec : B.HasScPlusSectionsThrough)
include hsec

/-- **The transport of the local orientation sets along `γ ∘ g`** is the transport of the kernels from `a = g(0)` to `b = g(1)`. -/
theorem PathData.toChartOr_transport {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet)
    {G : Set X} (hG : (orLocalTransport hX hbump hft hsec).Good G) (hγG : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ G) (g : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (d : Fin 1 → ℝ) (hgA : ∀ q, g q = A q + d) (hg : MapsTo g (Icc 0 1) (Icc 0 1))
    (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (g q)) (a b : Icc (0 : Fin 1 → ℝ) 1) (ha : g (pt1 0) = a) (hb : g (pt1 1) = b)
    (h₀ : γ (g (pt1 0)) = γ a) (h₁ : γ (g (pt1 1)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ a) (hs a)) :
    toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (g q)) hγg h₀ h₁ (hs a) (hs b) o) =
      IsStabKernels.pushQ D.isStab hft.toIsScFredholmSection (fun q => hs q) a b (toChartOr hft.toIsScFredholmSection (hs a) c hc (hγ a) o) := by
  obtain rfl : a = ⟨g (pt1 0), hg (pt1_mem_Icc (left_mem_Icc.2 zero_le_one))⟩ := Subtype.ext ha.symm
  obtain rfl : b = ⟨g (pt1 1), hg (pt1_mem_Icc (right_mem_Icc.2 zero_le_one))⟩ := Subtype.ext hb.symm
  have he := isPush_reparam (hf := hft.toIsScFredholmSection) (hγ := fun q _ => hγ q) D.isScPlus_S D.zero D.isScPlus_s D.isStab g A d hgA hg (fun q _ => hγ (g q)) h₀ h₁ (hγ _) (hγ _) (hs _) (hs _)
  rw [p1g_transport_eq_of_isPush hX hbump hft hsec hG hc hγg (fun q hq => hγG _ (hg hq)) (fun q _ => hγ (g q)) h₀ h₁ (hs _) (hs _) (hγ _) (hγ _) he]
  exact Equiv.apply_symm_apply _ _

/-- The parameter `0`. -/
def par0 : Icc (0 : Fin 1 → ℝ) 1 := ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩

/-- `q ↦ q b` on `[0, 1]`. -/
def scaleI (b : Icc (0 : Fin 1 → ℝ) 1) : C(Icc (0 : Fin 1 → ℝ) 1, Icc (0 : Fin 1 → ℝ) 1) :=
  ⟨fun q => ⟨(q : Fin 1 → ℝ) 0 • (b : Fin 1 → ℝ), smul_nonneg (q.2.1 0) b.2.1, fun i => mul_le_one₀ (q.2.2 0) (b.2.1 i) (b.2.2 i)⟩, (((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).subtype_mk _⟩

/-- **The readings along a path near `0`**: if `(φ, π)` stabilizes at the parameter `0`, then for `b` near `0` it stabilizes at `b`, and the transport along `γ|[0, b]` does not change the reading. -/
theorem PathData.eventually_read {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hft.toIsScFredholmSection c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet)
    {G : Set X} (hG : (orLocalTransport hX hbump hft hsec).Good G) (hγG : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, γ q ∈ G) {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {π : c.φ.model.E 0 →L[ℝ] K}
    (h : (IsStabKernels.stab D.isStab (fun q => hs q) π par0).Good (IsStabKernels.opT D.isStab hft.toIsScFredholmSection (fun q => hs q) par0)) :
    ∀ᶠ b in 𝓝 par0, ∃ h' : (IsStabKernels.stab D.isStab (fun q => hs q) π b).Good (IsStabKernels.opT D.isStab hft.toIsScFredholmSection (fun q => hs q) b),
      ∀ (hγg : (rnPolyfold 1).IsScSmoothMap PX fun q => γ (q 0 • (b : Fin 1 → ℝ))) (h₀ : γ (pt1 0 0 • (b : Fin 1 → ℝ)) = γ par0) (h₁ : γ (pt1 1 0 • (b : Fin 1 → ℝ)) = γ b) (o : Orx f hft.toIsScFredholmSection (γ par0) (hs par0)),
        Stab.read h' (IsStabKernels.orT D.isStab hft.toIsScFredholmSection (fun q => hs q) b (toChartOr hft.toIsScFredholmSection (hs b) c hc (hγ b) ((orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • (b : Fin 1 → ℝ))) hγg h₀ h₁ (hs par0) (hs b) o))) =
          Stab.read h (IsStabKernels.orT D.isStab hft.toIsScFredholmSection (fun q => hs q) par0 (toChartOr hft.toIsScFredholmSection (hs par0) c hc (hγ par0) o)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (IsStabKernels.eventually_good D.isStab hft.toIsScFredholmSection (fun q => hs q) h)
  filter_upwards [Metric.ball_mem_nhds par0 hε] with b hb
  have hall : ∀ q, (IsStabKernels.stab D.isStab (fun q => hs q) π (scaleI b q)).Good (IsStabKernels.opT D.isStab hft.toIsScFredholmSection (fun q => hs q) (scaleI b q)) := fun q => by
    refine hball (lt_of_le_of_lt ?_ hb)
    have e0 : ((par0 : Icc (0 : Fin 1 → ℝ) 1) : Fin 1 → ℝ) = 0 := rfl
    rw [Subtype.dist_eq, Subtype.dist_eq, e0, dist_zero_right, dist_zero_right]
    change ‖(q : Fin 1 → ℝ) 0 • (b : Fin 1 → ℝ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (q.2.1 0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (q.2.2 0)
  have e0 : scaleI b par0 = par0 := Subtype.ext (zero_smul ℝ (b : Fin 1 → ℝ))
  let one : Icc (0 : Fin 1 → ℝ) 1 := ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩
  have e1 : scaleI b one = b := Subtype.ext (one_smul ℝ (b : Fin 1 → ℝ))
  have key : ∀ (a₀ a₁ : Icc (0 : Fin 1 → ℝ) 1), scaleI b par0 = a₀ → scaleI b one = a₁ → ∀ (h₀ : (IsStabKernels.stab D.isStab (fun q => hs q) π a₀).Good (IsStabKernels.opT D.isStab hft.toIsScFredholmSection (fun q => hs q) a₀)) (h₁ : (IsStabKernels.stab D.isStab (fun q => hs q) π a₁).Good (IsStabKernels.opT D.isStab hft.toIsScFredholmSection (fun q => hs q) a₁)) (o : (chartPtOf c hc (hγ a₀) (hs a₀)).Or f hft.toIsScFredholmSection),
      Stab.read h₁ (IsStabKernels.orT D.isStab hft.toIsScFredholmSection (fun q => hs q) a₁ (IsStabKernels.pushQ D.isStab hft.toIsScFredholmSection (fun q => hs q) a₀ a₁ o)) = Stab.read h₀ (IsStabKernels.orT D.isStab hft.toIsScFredholmSection (fun q => hs q) a₀ o) := by
    rintro _ _ rfl rfl h₀ h₁ o
    exact read_push_comp D.isStab hft.toIsScFredholmSection (fun q => hs q) (scaleI b) hall par0 one o
  refine ⟨e1 ▸ hall one, fun hγg h₀ h₁ o => ?_⟩
  have h2 := D.toChartOr_transport hX hbump hft hsec hs hG hγG (fun q => q 0 • (b : Fin 1 → ℝ)) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (b : Fin 1 → ℝ)) 0 (fun q => (add_zero _).symm) (fun q hq => (scaleI b ⟨q, hq⟩).2) hγg par0 b (congrArg Subtype.val e0) (congrArg Subtype.val e1) h₀ h₁ o
  rw [h2]
  exact key par0 b e0 e1 _ _ _

end SFT.Orientation
