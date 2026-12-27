import SFT.Orientation.FaceRead
import SFT.Orientation.BuildingAlong
import SFT.Orientation.FloorPath
import SFT.Orientation.PointContinuous
import SFT.Orientation.StabStrong

/-!
# The transport from a building to the objects near it

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3, Lemmas 6.6.4, 6.6.5, Theorem 6.6.11 and §12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4.

Let `x` be a building in a chart and `γ` a path from `x` to smooth objects `γ(t)` with positive gluing parameters. There are two ways to carry an orientation from `x` to `γ(t)`: the transport of the local orientation sets of `∂̄_J̃` along `γ`, and the gluing map `M`, which continues the orientations of the linearization `L` of the filled section at `x` along a path of
Fredholm operators to the linearization at `γ(t)` and removes the filler there. Both are the transport through the operators stabilized by `𝒮`, for any `𝒮` which is good at `L`, and `t` small.

* `ChartTriv.exists_stab_transport`: the transport along `γ`, with a stabilization by sc⁺-sections.
* **`ChartTriv.eventually_transport_eq`**: the two agree.
* `ChartTriv.exists_floorPath_smooth`: there are such paths `γ`, with one floor and no nodes for `t > 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation


/-! ## 0. Two general facts -/

section General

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

/-- The reading of the orientations at a point of the path by a stabilization is injective. -/
theorem Orientation.PathData.eq_of_read {hf : B.IsScFredholmSection f} {c : StrongBundleChart PX P} {hc : B.IsChart c} {γ : (Fin 1 → ℝ) → X} {hγ : ∀ q, γ q ∈ c.φ.source} (D : PathData hf c hc γ hγ) (hs : ∀ q, γ q ∈ PX.smoothSet) (q : Icc (0 : Fin 1 → ℝ) 1)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {𝒮 : Stab (chartPtOf c hc (hγ q) (hs q)).T (chartPtOf c hc (hγ q) (hs q)).K A₀ B₀} (h : 𝒮.Good (D.op hs q)) {o o' : Orx f hf (γ q) (hs q)}
    (e : Stab.read h (D.orAt hs q (toChartOr hf (hs q) c hc (hγ q) o)) = Stab.read h (D.orAt hs q (toChartOr hf (hs q) c hc (hγ q) o'))) : o = o' :=
  (toChartOr hf (hs q) c hc (hγ q)).injective (((chartPtOf c hc (hγ q) (hs q)).orEquivRay hf (IsStabKernels.mem_linSet D.isStab hf (fun q => hs q) q)).injective ((Stab.read_bijective h).1 e))

/-- The transport of the local orientation sets, from a statement on the transport of the orientations `Or_x`. -/
theorem Orientation.transportLoc_of_transport {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {f : X → Y}
    [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)] [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))] [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × X))]
    [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj P (Prod.snd : (Fin n → ℝ) × X → X)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × X) → (Fin n → ℝ) × X))]
    (hX : PX.IsTame) (hbump : PX.AdmitsBumpFunctions) (hf : B.IsScFredholmSectionTame f) (hsec : B.HasScPlusSectionsThrough) {γ : (Fin 1 → ℝ) → X} (hγ : (rnPolyfold 1).IsScSmoothMap PX γ) {x₀ x₁ : X} (h₀ : γ (pt1 0) = x₀) (h₁ : γ (pt1 1) = x₁) (hs₀ : x₀ ∈ PX.smoothSet) (hs₁ : x₁ ∈ PX.smoothSet)
    {o₀ : Orx f hf.toIsScFredholmSection x₀ hs₀} {o₁ : Orx f hf.toIsScFredholmSection x₁ hs₁} (e : (orLocalTransport hX hbump hf hsec).transport γ hγ h₀ h₁ hs₀ hs₁ o₀ = o₁) :
    (orLocalTransportLoc hX hf).transport γ hγ h₀ h₁ hs₀ hs₁ (orxLocEquiv hf hsec x₀ hs₀ o₀) = orxLocEquiv hf hsec x₁ hs₁ o₁ := by
  have e2 := Equiv.congr_fun (orxLocEquiv_transport hX hbump hf hsec hγ h₀ h₁ hs₀ hs₁) (orxLocEquiv hf hsec x₀ hs₀ o₀)
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at e2
  exact e2.symm.trans (congrArg _ e)

end General

/-- An sc-smooth map from `ℝ` is continuous into the level `2`. -/
theorem Orientation.exists_level_two (K : ScBanach) {v : (Fin 1 → ℝ) → K 1} (hvs : IsScSmooth (E := rnSc 1) (F := K) univ fun q => K.toBase 1 (v q)) : ∃ v₂ : (Fin 1 → ℝ) → K 2, Continuous v₂ ∧ ∀ q, K.incl 1 (v₂ q) = v q := by
  have hlv : ∀ k, (rnSc 1).lvlSet (univ : Set ((rnSc 1) 0)) k = univ := fun k => by ext z; exact ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩
  have hv2c : Continuous (levelMap (E := rnSc 1) (F := K) (fun q => K.toBase 1 (v q)) 2) := by
    have := hvs.isSc1.isSc0.continuousOn 2
    rwa [hlv, continuousOn_univ] at this
  refine ⟨_, hv2c, fun q => K.toBase_injective 1 ?_⟩
  have h1 := IsSc0.toBase_levelMap (hvs.isSc1.isSc0) (m := 2) (x := q) (by rw [hlv]; exact mem_univ _)
  rw [ScBanach.const_toBase] at h1
  exact h1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

/-- **The readings by a stabilization `𝒮` and by stabilizations `𝒮_i` which converge to it** are the same at the operators `D(f - s_p)(p)` for the points `p = c + v_i` near a building. -/
theorem _root_.SFT.Filler.BuildingNecks.eventually_read_near {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {O : Set ((KSrc X 𝒜 h) 0)}
    {r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)} (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O) [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU r)) (hrO : r.retract ⊆ O) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ (trU r))
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = dShift f r 𝓜 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU r))
    {𝒮' : I → Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ e, Tendsto (fun i => (𝒮' i).π e) l (𝓝 (𝒮.π e))) (hN : ∃ N : ℝ, ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ N) :
    ∀ᶠ i in l, ∀ hF : (dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i))).IsFredholm, ∃ (h₀ : 𝒮.Good ⟨dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)), hF⟩) (h₁ : (𝒮' i).Good ⟨dShift f r 𝓜 ((KSrc X 𝒜 h).incl 1 (v i)), hF⟩), ∀ o, Stab.read h₁ o = Stab.read h₀ o := by
  obtain ⟨ρ, M, hρ, hM, hball, hlim⟩ := 𝔅.exists_ball 𝓜 hrO h0 hf hT 𝒮 h𝒮 hv hvs hvr
  obtain ⟨N, hN⟩ := hN
  exact Stab.eventually_read_strong h𝒮 hρ hM hball hlim hc hπ hN

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')

theorem smooth_filled_add {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen T.i.X 𝒜 h + q) :=
  IsScSmooth.comp (trRetr Fch.r kcen_mem_smooth kcen_add_mem).isScDomain Fch.r.isScDomain (smooth_filled Fch hf hW) ((isScSmooth_const_of_mem_smooth (trRetr Fch.r kcen_mem_smooth kcen_add_mem).isScDomain kcen_mem_smooth).add (trRetr Fch.r kcen_mem_smooth kcen_add_mem).isScDomain (isScSmooth_id (trRetr Fch.r kcen_mem_smooth kcen_add_mem).isScDomain)) fun q hq => hq

theorem zero_mem_trU : (0 : (KSrc T.i.X 𝒜 h) 0) ∈ trU Fch.r := by
  change kcen T.i.X 𝒜 h + 0 ∈ Fch.r.U
  rw [add_zero]; exact Fch.r.retract_subset Fch.cen_mem

section Path

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

variable {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)
  (hv : ∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q))

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)

/-! ## 1. The transport for the parameters of the path -/

include hV hv hγV hγN hγs in
/-- The points `v(b)` in the level `2` near the parameter `0`. -/
theorem exists_params (hvs : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) (hv0 : v par0.1 = 0) (hvr : ∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r)) :
    Continuous v ∧ ∃ v₂ : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 2, (∀ q, (KSrc T.i.X 𝒜 h).incl 1 (v₂ q) = v q) ∧ Tendsto (fun b : Icc (0 : Fin 1 → ℝ) 1 => v₂ b.1) (𝓝[{b | 0 < b.1 0}] par0) (𝓝 0) ∧
      (∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝[{b | 0 < b.1 0}] par0, (KSrc T.i.X 𝒜 h).toBase 2 (v₂ b.1) ∈ (KSrc T.i.X 𝒜 h).smooth) ∧
      ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝[{b | 0 < b.1 0}] par0, (KSrc T.i.X 𝒜 h).incl 1 (v₂ b.1) ∈ rayPts (trU Fch.r) := by
  obtain ⟨v₂, hv₂, hv₂b⟩ := Orientation.exists_level_two (KSrc T.i.X 𝒜 h) hvs
  refine ⟨(((KSrc T.i.X 𝒜 h).incl 1).continuous.comp hv₂).congr hv₂b, v₂, hv₂b, ?_, Eventually.of_forall fun b => ?_, ?_⟩
  · have v0 : v₂ par0.1 = 0 := by
      refine (KSrc T.i.X 𝒜 h).toBase_injective 2 ?_
      have h1 : (KSrc T.i.X 𝒜 h).toBase 1 ((KSrc T.i.X 𝒜 h).incl 1 (v₂ par0.1)) = (KSrc T.i.X 𝒜 h).toBase 1 0 := congrArg _ ((hv₂b _).trans hv0)
      exact h1.trans ((map_zero ((KSrc T.i.X 𝒜 h).toBase 1)).trans (map_zero ((KSrc T.i.X 𝒜 h).toBase 2)).symm)
    have h2 := (hv₂.comp continuous_subtype_val).tendsto (par0 : Icc (0 : Fin 1 → ℝ) 1)
    rw [Function.comp_apply, v0] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : (KSrc T.i.X 𝒜 h).toBase 2 (v₂ b.1) = (KSrc T.i.X 𝒜 h).toBase 1 (v b.1) := congrArg ((KSrc T.i.X 𝒜 h).toBase 1) (hv₂b b.1)
    have h2 := (faceData Fch hV (hγV b.1) (hγs b.1) (hγN b.1)).z_smooth
    rw [faceData_z Fch hV (hγV b.1) (hγs b.1) (hγN b.1) (hv b.1)] at h2
    rw [h1]; exact h2
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hz : b.1 = pt1 (b.1 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [hv₂b, hz]; exact hvr _ hb

section Tot

variable {f' : a.S.A.Obj → a.S.A.W} {hf' : a.S.A.B.IsScFredholmSection f'} (D : PathData hf' T.chart T.isChart_chart γ (path_source hγV)) {m : ℕ} (j : Fin m → Fin D.k) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : T.i.X.Sp 0 →L[ℝ] K)

include hv in
/-- The maps `π Dg_q` converge at each vector and are bounded. -/
theorem tendsto_totAt_π (hvc : Continuous v) :
    (∀ w, Tendsto (fun b => (totAt Fch hV hγV hγN hγs D j π b).π w) (𝓝 par0) (𝓝 ((totAt Fch hV hγV hγN hγs D j π par0).π w))) ∧ ∃ N, ∀ᶠ b in 𝓝 par0, ‖(totAt Fch hV hγV hγN hγs D j π b).π‖ ≤ N := by
  have g1 : IsSc1 (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (fun u => C.fwd (inclK (kcen T.i.X 𝒜 h + trRetr Fch.r kcen_mem_smooth kcen_add_mem u))) := (faceData Fch hV (hγV par0) (hγs par0) (hγN par0)).param.smooth_gr.isSc1
  have g2 : Tendsto (fun b : Icc (0 : Fin 1 → ℝ) 1 => v b) (𝓝 par0) (𝓝 (v (par0 : Icc (0 : Fin 1 → ℝ) 1))) := (hvc.comp continuous_subtype_val).tendsto par0
  have g3 : ∀ b : Icc (0 : Fin 1 → ℝ) 1, (KSrc T.i.X 𝒜 h).toBase 1 (v b) ∈ (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U := fun b => Fch.r.retract_subset (path_mem_U Fch hγN hv b)
  constructor
  · intro w
    simp only [totAt_π Fch hV hγV hγN hγs hv D j π]
    exact (π.continuous.tendsto _).comp (tendsto_scDeriv_apply g1 (g3 par0) g2 (Eventually.of_forall g3) w)
  · obtain ⟨N, hN⟩ := exists_bound_scDeriv g1 (g3 par0) g2 (Eventually.of_forall g3)
    refine ⟨‖π‖ * N, hN.mono fun b hb => ?_⟩
    rw [totAt_π Fch hV hγV hγN hγs hv D j π]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end Tot

include ha hf hW hv in
set_option maxHeartbeats 1600000 in
/-- **The transport of the orientations near `γ(0)`**: there are a stabilization `𝒮`, good at `L`, and a neighbourhood of the parameter `0`, such that for its `b` with positive gluing parameters the transport along `γ|[0, b]` corresponds to `Stab.move` by `𝒮`. -/
theorem exists_stab_transport [DecidableEq (Pr T.i.X.B)] (hX : a.S.A.X.PObj.IsTame) (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (𝔅 : BuildingNecks C f (trU Fch.r))
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hvs : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) (hv0 : v par0.1 = 0) (hvr : ∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r))
    {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 0)
    (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV (hγV par0.1) (hγs _) (hγN _)).param.dr) (hq₀ : d₀.q = (faceData Fch hV (hγV par0.1) (hγs _) (hγN _)).param.dq) (hR₀ : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF L.2 d₀ hp₀ hq₀) :
    ∃ (k m : ℕ) (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) (Fin k → ℝ) (Fin m → ℝ)) (h𝒮 : 𝒮.Good L), ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝[{b | 0 < b.1 0}] par0, ∀ (d : FillData (dShift f Fch.r Fch.𝓜 (v b.1))) (hp : d.p = (faceData Fch hV (hγV b.1) (hγs _) (hγN _)).param.dr) (hq : d.q = (faceData Fch hV (hγV b.1) (hγs _) (hγN _)).param.dq)
      (hA : (dShift f Fch.r Fch.𝓜 (v b.1)).IsFredholm) (hR : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF hA d hp hq), ∃ h' : 𝒮.Good ⟨dShift f Fch.r Fch.𝓜 (v b.1), hA⟩,
        ∀ (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (q 0 • b.1)) (h₀ : γ (pt1 0 0 • b.1) = γ par0.1) (h₁ : γ (pt1 1 0 • b.1) = γ b.1) (o : Orientation.Or L),
          (orLocalTransport hX hbump hft hsec).transport (fun q => γ (q 0 • b.1)) hγt h₀ h₁ (hγs _) (hγs _) (Reads.toOrx hR₀ (hγs _) hsec (d₀.orn L.2 o)) = Reads.toOrx hR (hγs _) hsec (d.orn hA (Stab.move h𝒮 h' o)) := by
  have hγc : Continuous γ := continuousOn_univ.1 hγ.continuousOn
  have H₀ := exists_params Fch hV hγV hγN hγs hv hvs hv0 hvr
  have hvc := H₀.1
  refine H₀.2.elim fun v₂ H => ?_
  have hv₂b := H.1
  have tv := H.2.1
  have hsm := H.2.2.1
  have hray := H.2.2.2
  refine (exists_facePathData Fch hV hγV hγN hγs hv ha hf hW hX hbump hft hγ hvs).elim fun D hD => ?_
  refine (D.eventually_read_sub hX hbump hft hsec hγc hγs).elim fun k H => H.elim fun j Hr => ?_
  have hinj := Hr.1
  have hsurj := Hr.2.1
  refine (D.exists_good_sub hγs j par0 hinj hsurj).elim fun m H => H.elim fun π hg0 => ?_
  have hL0 : L.1 = dShift f Fch.r Fch.𝓜 (v par0.1) := by rw [hv0]; exact hL
  have h𝒮 : (totAt Fch hV hγV hγN hγs D j π par0).Good L := totAt_good Fch hV hγV hγN hγs hv ha hf hW hF D j π (hD _ par0.2) hL0 d₀ hp₀ hq₀ hg0
  refine ⟨k, m, totAt Fch hV hγV hγN hγs D j π par0, h𝒮, ?_⟩
  have hπ := tendsto_totAt_π Fch hV hγV hγN hγs hv D j π hvc
  have strong := 𝔅.eventually_read_near Fch.𝓜 Fch.hrO (zero_mem_trU Fch) (smooth_filled_add Fch hf hW) hL (totAt Fch hV hγV hγN hγs D j π par0) h𝒮 tv hsm hray (𝒮' := fun b => totAt Fch hV hγV hγN hγs D j π b)
    (fun μ => ((continuous_totAt_c Fch hV hγV hγN hγs hv D j hγc hvc π μ).tendsto par0).mono_left nhdsWithin_le_nhds) (fun w => (hπ.1 w).mono_left nhdsWithin_le_nhds) (hπ.2.imp fun N hN => hN.filter_mono nhdsWithin_le_nhds)
  filter_upwards [strong, (Hr.2.2 hg0).filter_mono nhdsWithin_le_nhds] with b p1 p23 d hp hq hA hR
  refine p23.elim fun p2 p3 => ?_
  rw [hv₂b] at p1
  refine (p1 hA).elim fun h₀' H => H.elim fun h₁' p4 => ?_
  refine ⟨h₀', fun hγt h₀ h₁ o => ?_⟩
  have e1 := p3 hγt h₀ h₁ (Reads.toOrx hR₀ (hγs _) hsec (d₀.orn L.2 o))
  have e2 := read_totAt Fch hV hγV hγN hγs hv ha hf hW hF D j π (hD _ par0.2) hL0 d₀ hp₀ hq₀ hsec hR₀ hg0 h𝒮 o
  have e3 := read_totAt Fch hV hγV hγN hγs hv ha hf hW hF D j π (q := b) (hD _ b.2) (L := ⟨dShift f Fch.r Fch.𝓜 (v b.1), hA⟩) rfl d hp hq hsec hR p2 h₁' (Stab.move h𝒮 h₀' o)
  have e4 := (e1.trans (e2.symm.trans ((Stab.read_move h𝒮 h₀' o).symm.trans ((p4 (Stab.move h𝒮 h₀' o)).symm.trans e3))))
  exact PathData.eq_of_read D hγs b (𝒮 := D.stabSub hγs j π b) p2 e4

end Path

/-! ## 2. The theorem -/

section Final

variable [DecidableEq (Pr T.i.X.B)] (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W) (𝔅 : BuildingNecks C f (trU Fch.r))
  {γ : (Fin 1 → ℝ) → a.S.A.Obj} {v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1} (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγV : ∀ q, γ q ∈ T.V) (hγN : ∀ q, (T.pt (γ q)).1 ∈ Fch.N) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)
  (hv : ∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) (hvs : IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) (hv0 : v (pt1 0) = 0) (hvr : ∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r))

/-- A property of the parameters `b` near `0` of a path, for `b = t ∈ ℝ`. -/
theorem _root_.SFT.Orientation.eventually_of_params {P : Icc (0 : Fin 1 → ℝ) 1 → Prop} (hP : ∀ᶠ b : Icc (0 : Fin 1 → ℝ) 1 in 𝓝[{b | 0 < b.1 0}] par0, P b) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ ht : pt1 t ∈ Icc (0 : Fin 1 → ℝ) 1, P ⟨pt1 t, ht⟩ := by
  obtain ⟨ε, hε, hP⟩ := Metric.mem_nhdsWithin_iff.1 hP
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos : (0 : ℝ) < min ε 1)] with t ht
  refine ⟨pt1_mem_Icc ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩, hP ⟨?_, ht.1⟩⟩
  rw [mem_ball, Subtype.dist_eq]
  refine (dist_pi_lt_iff hε).2 fun i => ?_
  change dist t 0 < ε
  rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
  exact ht.2.trans_le (min_le_left _ _)

include ha hf hW hv hvs hv0 hvr hγ in
set_option maxHeartbeats 1600000 in
/-- **The transport from a building to the objects near it, and the gluing map.** Let `γ` be a path from the building `γ(0)` to smooth objects `γ(t)` with positive gluing parameters `v(t)`, and let `L = D(f̂ - s_0)(0)`, with the orientations of `(∂̄_J̃, γ(0))` read by the data `d₀` of the filler at `L`. Let `𝒮` be any stabilization which is good at `L`. For all
small `t > 0`, with `A_t = D(f̂ - s_{v(t)})(v(t))`: the transport of the orientations of `L` along the path `𝔅.path` to `A_t` is `Stab.move` by `𝒮`; for all data `d` of the filler at `A_t` the gluing map `M` along this path is `o ↦ (d.orn (Stab.move o)) ⊕ (1 ⊗ 1*)`; and the transport of the local orientation sets along `γ|[0, t]` is the same map
`Stab.move` in the readings by `d₀` and `d`. -/
theorem eventually_transport_eq {L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL : L.1 = dShift f Fch.r Fch.𝓜 0)
    (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dr) (hq₀ : d₀.q = (faceData Fch hV (hγV (pt1 0)) (hγs _) (hγN _)).param.dq) (hR₀ : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF L.2 d₀ hp₀ hq₀)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good L) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ hP : ∀ s : unitInterval, (𝔅.path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s).IsFredholm, GoodAlong L (toPath _ (𝔅.continuous_path _ _ _) hP) 𝒮 h𝒮 ∧
      ∀ (d : FillData (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) (hp : d.p = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dr) (hq : d.q = (faceData Fch hV (hγV (pt1 t)) (hγs _) (hγN _)).param.dq),
      ∃ (hA : (dShift f Fch.r Fch.𝓜 (v (pt1 t))).IsFredholm) (hR : FaceReads Fch hV (hγV _) (hγs _) (hγN _) hF hA d hp hq) (h' : 𝒮.Good ⟨dShift f Fch.r Fch.𝓜 (v (pt1 t)), hA⟩) (M : PathNear d.totA d.totG L (SFT.Orientation.prodOp (d.resOp hA) d.isoOp)),
        (∀ s : unitInterval, (M.path s).1 = 𝔅.path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))) s) ∧ (∀ o : Orientation.Or L, M.map o = sumRay (d.orn hA (Stab.move h𝒮 h' o)) (unitOr d.isIso_isoOp)) ∧
        ∀ (hγt : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj fun q => γ (pt1 (q 0 * t))) (h₀ : γ (pt1 (pt1 0 0 * t)) = γ (pt1 0)) (h₁ : γ (pt1 (pt1 1 0 * t)) = γ (pt1 t)) (o : Orientation.Or L),
          (orLocalTransportLoc hX hft).transport (fun q => γ (pt1 (q 0 * t))) hγt h₀ h₁ (hγs _) (hγs _) (orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR₀ (hγs _) hsec (d₀.orn L.2 o))) =
            orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR (hγs _) hsec (d.orn hA (Stab.move h𝒮 h' o))) := by
  have := paracompactSpace_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_pullback a.S.A.B
  have := paracompactSpace_rn_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback a.S.A.B
  have hbump := admitsBumpFunctions_obj a
  refine (exists_stab_transport Fch hV hγV hγN hγs hv ha hf hW hX hbump hF hft hsec 𝔅 hγ hvs hv0 hvr hL d₀ hp₀ hq₀ hR₀).elim fun k H => H.elim fun m H => H.elim fun 𝒯 H => H.elim fun h𝒯 key => ?_
  refine (exists_params Fch hV hγV hγN hγs hv hvs hv0 hvr).2.elim fun v₂ H => ?_
  have hv₂b := H.1
  have tv := H.2.1
  have hsm := H.2.2.1
  have hray := H.2.2.2
  have path₁ := 𝔅.eventually_goodAlong Fch.𝓜 Fch.hrO (zero_mem_trU Fch) (smooth_filled_add Fch hf hW) hL 𝒮 h𝒮 tv hsm hray
  have path₂ := 𝔅.eventually_goodAlong Fch.𝓜 Fch.hrO (zero_mem_trU Fch) (smooth_filled_add Fch hf hW) hL 𝒯 h𝒯 tv hsm hray
  refine (eventually_of_params (key.and (path₁.and path₂))).mono ?_
  intro t H
  refine H.elim fun ht H => ?_
  have p1 := H.1
  have p2 := H.2.1
  have p3 := H.2.2
  rw [hv₂b] at p2 p3
  refine p2.elim fun hP p2 => p3.elim fun hP' p3 => ?_
  refine ⟨hP, p2, fun d hp hq => ?_⟩
  refine (p2.exists_pathNear (𝔅.path_one _ _ _) d).elim fun hA H => H.elim fun h' H => H.elim fun M H => ?_
  have m1 := H.1
  have m2 := H.2
  have hR : FaceReads Fch hV (hγV (pt1 t)) (hγs _) (hγN _) hF hA d hp hq := faceReads_dShift Fch hV (hγV _) (hγs _) (hγN _) (hv _) ha hF hf hW hA d hp hq
  refine (p1 d hp hq hA hR).elim fun h'' p4 => ?_
  refine ⟨hA, hR, h', M, m1, m2, fun hγt h₀ h₁ o => ?_⟩
  have e3 : toPath _ (𝔅.continuous_path L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t)))) hP 1 = ⟨dShift f Fch.r Fch.𝓜 (v (pt1 t)), hA⟩ := Subtype.ext (𝔅.path_one L.1 (v (pt1 t)) (dShift f Fch.r Fch.𝓜 (v (pt1 t))))
  have e0 : Stab.move h𝒮 h' o = Stab.move h𝒯 h'' o := GoodAlong.move_eq p2 p3 e3 h' h'' o
  have e1 := p4 hγt h₀ h₁ o
  exact (transportLoc_of_transport hX hbump hft hsec hγt h₀ h₁ (hγs _) (hγs _) e1).trans (congrArg (fun z => orxLocEquiv hft hsec _ (hγs _) (Reads.toOrx hR (hγs _) hsec (d.orn hA z))) e0.symm)

end Final

include hV in
/-- **There are paths as in `eventually_transport_eq`** in every neighbourhood `N` of the centre `x` of the chart, with one floor and no nodes for `t > 0`. -/
theorem exists_floorPath_smooth (hc : (T.pt x).1 = T.i.X.center) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) :
    ∃ (γ : (Fin 1 → ℝ) → a.S.A.Obj) (v : (Fin 1 → ℝ) → (KSrc T.i.X 𝒜 h) 1), (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ ∧ (∀ q, γ q ∈ T.V) ∧ (∀ q, (T.pt (γ q)).1 ∈ Fch.N) ∧ (∀ q, γ q ∈ a.S.A.X.PObj.smoothSet) ∧
      (∀ q, projK (C.inv (T.pt (γ q)).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ IsScSmooth (E := rnSc 1) (F := KSrc T.i.X 𝒜 h) univ (fun q => (KSrc T.i.X 𝒜 h).toBase 1 (v q)) ∧ v (pt1 0) = 0 ∧ (∀ t : ℝ, 0 < t → v (pt1 t) ∈ rayPts (trU Fch.r)) ∧
      γ (pt1 0) = x ∧ (∀ q, γ q ∈ N) ∧ ∀ t : ℝ, 0 < t → γ (pt1 t) ∈ floorSet a := by
  obtain ⟨γ, v, h1, h2, h3, h4, h5, -, h6, h7, h8⟩ := Fch.exists_floorPath hV hc (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen (zero_mem_trU Fch) hN hx
  exact ⟨γ, v, h1, fun q => (h3 q).1.2, fun q => (h3 q).2, fun q => mem_smoothSet_of_isScSmoothMap h1 q, h8, h5, h6, h7, h2, fun q => (h3 q).1.1, h4⟩

end ChartTriv

end SFT
