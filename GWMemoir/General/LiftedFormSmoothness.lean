import GWMemoir.General.LiftedFormNecks

/-!
# The solution `ξ'(q, ξ)` is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof of Proposition 3.39,
pp. 95–98.

* `SmoothLiftsAt.comp_map`: families of maps between glued surfaces after a map into the parameters;
* **`GoodData.isScForms_transition`**: let `q(z)`, `q'(z)` be sc-smooth families of parameters of two good
  uniformizing families and `Φ_z : α_{q(z)} → α'_{q'(z)}` isomorphisms such that `Φ_z⁻¹` is a core-smooth family which is
  smooth in the coordinates of the necks.  If the forms `ξ(z)` depend sc-smoothly on `z`, then so do the solutions
  `ξ'(z)` of `Ξ'(q'(z), ξ'(z)) ∘ TΦ_z = Ξ(q(z), ξ(z))`, `⊖̂_{a'(z)} ξ'(z) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-- The lifts of a family of maps after a map into the parameters. -/
theorem SmoothLiftsAt.comp_map {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure Y} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {T T' : Type*}
    [TopologicalSpace T] [TopologicalSpace T'] {θ : T → W} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y}
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {ρ : T' → T} {t₀ : T'}
    (h : SmoothLiftsAt 𝒟 𝒟' θ c c' f (ρ t₀)) (hρ : ContinuousAt ρ t₀) :
    SmoothLiftsAt 𝒟 𝒟' (fun t => θ (ρ t)) (fun t => c (ρ t)) (fun t => c' (ρ t)) (fun t => f (ρ t)) t₀ := by
  intro p₀ hp hn
  obtain ⟨F, h1, h2, h3⟩ := h p₀ hp hn
  refine ⟨F, h1, h2, ?_⟩
  have k : ContinuousAt (fun z : T' × X.S => (ρ z.1, z.2)) (t₀, p₀) :=
    (ContinuousAt.comp (g := ρ) (f := fun z : T' × X.S => z.1) hρ continuousAt_fst).prodMk continuousAt_snd
  exact k.eventually h3

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} {J : AlmostComplexStructure E Q} {X : ScBanach} {N : Set (X 0)}

/-- **Proposition 3.39, the sc-smoothness of `ξ'`**, for families of parameters in an open set `N` of any sc-Banach
space and for the levels `m ↦ H^{k+m, ε_m}`, `k = 2, 3`. -/
theorem isScForms_transition (hN : IsOpen N) {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1)
    {q' : X 0 → D'.params o' hβ'} (hq' : IsScSmooth N fun z => (q' z).1)
    {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)
    (hU : D.IsShort J) (hU' : D'.IsShort J)
    {g : ∀ z, D'.𝒟.Glued (gl (q' z)).toPlumbing → D.𝒟.Glued (gl (q z)).toPlumbing}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ)
    (hg : ∀ z ∈ N, SmoothLiftsAt D'.𝒟 D.𝒟 θ (fun z => (gl (q' z)).toPlumbing) (fun z => (gl (q z)).toPlumbing) g z)
    (hn : ∀ z ∈ N, ∀ x', (gl (q' z)).toPlumbing.at' x' = 0 → ∃ x, IsNeckGerm N id q q' g z x' x)
    {w : X 0 → D.Fu J 0} {w' : X 0 → D'.Fu J 0} (hw' : ∀ z ∈ N, w' z ∈ hatFibre J (q' z) 0)
    (hiso : ∀ z ∈ N, ∃ Φ : StableMap.Iso (fam hT (q z)) (fam hT' (q' z)), (∀ ζ, Φ.φ.symm.φ ζ = g z ζ) ∧
      Φ.φ.pullbackForm (liftForm hT' (q' z) (w' z)) = liftForm hT (q z) (w z))
    (hw : IsScForms D.A ε e0 emono k N fun z => D.formOf J (w z)) :
    IsScForms D'.A ε e0 emono k N fun z => D'.formOf J (w' z) := by
  have hd := isScDomain_open hN
  have hiso' : ∀ z₀ ∈ N, ∀ᶠ z in 𝓝 z₀, ∃ Φ : StableMap.Iso (fam hT (q z)) (fam hT' (q' z)),
      (∀ ζ, Φ.φ.symm.φ ζ = g z ζ) ∧ Φ.φ.pullbackForm (liftForm hT' (q' z) (w' z)) = liftForm hT (q z) (w z) :=
    fun z₀ hz₀ => Filter.eventually_of_mem (hN.mem_nhds hz₀) hiso
  have hF : ∀ z₀ ∈ N, ∀ y ∉ nodalPts α'.dom,
      SurfFormAt k ε e0 emono (fun _ => α'.u) (fun z => D'.formOf J (w' z)) z₀ y := fun z₀ hz₀ y hy =>
    surfFormAt_transition hN hz₀ hq hq' hk2 hk3 hT hT' hU hU' hθ (hg z₀ hz₀) hw' (hiso' z₀ hz₀)
      (fun y hy => IsScForms.surfFormAt (J := J) (h := D.centre) hk2 hk3 hN hz₀ (fun z _ => D.isForm_formOf J (w z)) hw hy) hy
  refine ⟨fun i => IsScCyl.of_locally hd fun z₀ hz₀ => ?_, fun x' => IsScCyl.of_locally hd fun z₀ hz₀ => ?_⟩
  · obtain ⟨O, hO, hzO, h1⟩ := exists_isScCyl_discBlock (A := D'.A) hk2 hk3 D'.centre.smooth (hF z₀ hz₀) i
    exact ⟨O, hO, hzO, h1.restrict (isScDomain_open (hN.inter hO)) inter_subset_right⟩
  · obtain ⟨O, hO, hzO, h1⟩ := exists_isScCyl_neckBlock hN hz₀ hq hq' hk2 hk3 hT hT' hU hU' hw' (hiso' z₀ hz₀)
      (hn z₀ hz₀ x') hw.neck (hF z₀ hz₀)
    exact ⟨O, hO, hzO, h1.restrict (isScDomain_open (hN.inter hO)) inter_subset_right⟩

end GoodData

end GWMemoir.General
