import GWMemoir.General.LiftedFormFamily
import GWMemoir.General.GluedFamily

/-!
# Forms and families of isomorphisms between glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57, Remark 2.58 and the proof of
Proposition 3.39: the forms `Ξ'(z) = Ξ(z) ∘ Tg_z` for a core-smooth family of isomorphisms `g_z : S'_{c'(z)} → S_{c(z)}`
and sc-smooth forms `Ξ(z)` on `S_{c(z)}` are sc-smooth near every point which is not nodal.

* `SmoothLiftsAt`: the family `f_t` is read through lifts which are smooth in a neighbourhood;
* **`CoreSmoothAt.smoothLiftsAt`**: a family over an open set of a normed space which is core-smooth at every
  parameter has such lifts, since lifts are locally unique;
* `SmoothLiftsAt.transfer`: the same after a map `θ` into the parameters;
* `SmallDiskStructure.pullForm_comp`: the pull-back of `Z ∘ Tg` to `S°`;
* **`SurfFormAt.pull`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module Function
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

private instance finrankE2' : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

variable {m m' : ℕ} {X : NodalSurface m} {Y : NodalSurface m'} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}

/-! ## 1. Lifts which are smooth near a point -/

section Lifts

variable {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (𝒟 𝒟') in
/-- **Lifts of `f_t : S_{c(t)} → S'_{c'(t)}` near `t₀`** which are smooth in the parameter `θ(t)` and the point
in a neighbourhood of `(θ(t₀), p₀)`. -/
def SmoothLiftsAt (θ : T → W) (c : T → PlumbingPar X) (c' : T → PlumbingPar Y)
    (f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)) (t₀ : T) : Prop :=
  ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X → ∃ F : W × X.S → Y.S,
    (∀ᶠ y in 𝓝 (θ t₀, p₀), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F y) ∧
    F (θ t₀, p₀) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₀), F (θ z.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
      𝒟'.proj (c' z.1) (F (θ z.1, z.2)) = f z.1 (𝒟.proj (c z.1) z.2)

/-- **A family over a neighbourhood of `w₀` in a normed space which is core-smooth at every parameter has lifts
which are smooth in a neighbourhood.** -/
theorem CoreSmoothAt.smoothLiftsAt {c : W → PlumbingPar X} {c' : W → PlumbingPar Y}
    {f : ∀ w, 𝒟.Glued (c w) → 𝒟'.Glued (c' w)} {w₀ : W}
    (h : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' f w) (hc : ContinuousAt c w₀)
    (hc' : ∀ᶠ w in 𝓝 w₀, SmoothPar id c' w) : SmoothLiftsAt 𝒟 𝒟' id c c' f w₀ := by
  intro p₀ hp hn
  obtain ⟨F, hF, hF0, he⟩ := h.self_of_nhds p₀ hp hn
  refine ⟨F, ?_, hF0, he⟩
  simp only [id] at hF hF0 he
  have hFc : ∀ᶠ y in 𝓝 (w₀, p₀), ContinuousAt F y := by
    have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    haveI : IsManifold 𝓘(ℝ, E2) 1 X.S := IsManifold.of_le (n := ∞) hle
    haveI : IsManifold 𝓘(ℝ, E2) 1 Y.S := IsManifold.of_le (n := ∞) hle
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hF.of_le hle)).mono fun y hy => hy.continuousAt
  have hdom : ∀ᶠ y : W × X.S in 𝓝 (w₀, p₀), y.2 ∈ 𝒟.dom (c y.1) := by
    have k : ContinuousAt (fun y : W × X.S => (c y.1, y.2)) (w₀, p₀) :=
      (hc.comp (x := (w₀, p₀)) continuousAt_fst).prodMk continuousAt_snd
    exact k.eventually (eventually_mem_dom hp hn)
  have hnn : ∀ᶠ y : W × X.S in 𝓝 (w₀, p₀), y.2 ∉ nodalPts X :=
    (continuousAt_snd : ContinuousAt (Prod.snd : W × X.S → X.S) (w₀, p₀)).eventually
      ((show IsOpen (nodalPts X)ᶜ from (finite_nodalPts X).isClosed.isOpen_compl).mem_nhds hn)
  have t1 : Tendsto (Prod.fst : W × X.S → W) (𝓝 (w₀, p₀)) (𝓝 w₀) := continuousAt_fst
  filter_upwards [hFc, hdom, hnn, he.eventually_nhds, t1.eventually h, t1.eventually hc'] with y h1 h2 h3 h4 h5 h6
  obtain ⟨h7, h8⟩ := h4.self_of_nhds
  obtain ⟨F₁, g1, g2, g3⟩ := h5.exists_lift continuousAt_id h6 h2 h3 h7 h8
  simp only [id] at g1 g2 g3
  refine g1.congr_of_eventuallyEq ?_
  have k : ContinuousAt (fun z => (F z, F₁ z)) y := h1.prodMk g1.continuousAt
  have k0 : (F y, F₁ y) = (F y, F y) := by rw [show F₁ y = F y from g2]
  have k1 : ∀ᶠ z in 𝓝 y, _ := (k0 ▸ k : Tendsto (fun z => (F z, F₁ z)) (𝓝 y) (𝓝 (F y, F y))).eventually
    (𝒟'.eventually_lift_unique (F y))
  filter_upwards [k1, h4, g3] with z a1 a2 a3
  exact a1 (c' z.1) a2.1 a3.1 (a2.2.trans a3.2.symm)

/-- **Change of the parameters** by a map `θ : T → W`, for families whose surfaces agree. -/
theorem SmoothLiftsAt.transfer {c₀ : W → PlumbingPar X} {c₀' : W → PlumbingPar Y}
    {f₀ : ∀ w, 𝒟.Glued (c₀ w) → 𝒟'.Glued (c₀' w)} {θ : T → W} {t₀ : T}
    (h : SmoothLiftsAt 𝒟 𝒟' id c₀ c₀' f₀ (θ t₀)) (hθ : ContinuousAt θ t₀)
    {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    (hc₀ : c t₀ = c₀ (θ t₀)) (hf : ∀ᶠ t in 𝓝 t₀, ∀ p, ∀ q ∈ 𝒟'.dom (c₀' (θ t)),
      𝒟'.proj (c₀' (θ t)) q = f₀ (θ t) (𝒟.proj (c₀ (θ t)) p) →
        q ∈ 𝒟'.dom (c' t) ∧ 𝒟'.proj (c' t) q = f t (𝒟.proj (c t) p)) :
    SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀ := by
  intro p₀ hp hn
  obtain ⟨F, h1, h2, h3⟩ := h p₀ (hc₀ ▸ hp) hn
  refine ⟨F, h1, h2, ?_⟩
  have t1 : Tendsto (Prod.fst : T × X.S → T) (𝓝 (t₀, p₀)) (𝓝 t₀) := continuousAt_fst
  filter_upwards [(continuousAt_family hθ p₀).eventually h3, t1.eventually hf] with z a1 a2
  exact a2 _ _ a1.1 a1.2

end Lifts

/-! ## 2. The pull-back of the forms -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The pull-back of `Z ∘ Tg` to `S°`**: if `σ` lifts `g` near `p`, then `(Z ∘ Tg) ∘ Tπ' = (Z ∘ Tπ) ∘ Tσ` at `p`. -/
theorem SmallDiskStructure.pullForm_comp {c : PlumbingPar X} {c' : PlumbingPar Y} {g : 𝒟'.Glued c' → 𝒟.Glued c}
    (Z : 𝒟.Glued c → E2 →L[ℝ] E) {Z' : 𝒟'.Glued c' → E2 →L[ℝ] E} {p : Y.S} (hp : p ∈ 𝒟'.dom c')
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' p))
    (hZ : Z' (𝒟'.proj c' p) = (Z (g (𝒟'.proj c' p))).comp
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' p)))
    {σ : Y.S → X.S} (hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p) (hd : σ p ∈ 𝒟.dom c)
    (he : ∀ᶠ y in 𝓝 p, 𝒟.proj c (σ y) = g (𝒟'.proj c' y)) :
    𝒟'.pullForm c' Z' p = (𝒟.pullForm c Z (σ p)).comp
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p) := by
  have a1 := mfderiv_comp p (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hd) hσ
  have a2 := mfderiv_comp p hg (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hp)
  have a3 : (𝒟.proj c ∘ σ) =ᶠ[𝓝 p] (g ∘ 𝒟'.proj c') := he
  rw [a3.mfderiv_eq] at a1
  have a4 := a2.symm.trans a1
  have a5 := he.self_of_nhds
  ext v
  have a6 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' p) ((𝒟'.plumb c').dproj p v) =
      (𝒟.plumb c).dproj (σ p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p v) :=
    congrArg (fun L : E2 →L[ℝ] E2 => L v) a4
  change Z' (𝒟'.proj c' p) ((𝒟'.plumb c').dproj p v) =
    Z (𝒟.proj c (σ p)) ((𝒟.plumb c).dproj (σ p) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p v))
  rw [hZ, a5, ← a6]
  rfl

/-- The derivative of a lift of a local diffeomorphism is injective. -/
theorem SmallDiskStructure.injective_mfderiv_lift {c : PlumbingPar X} {c' : PlumbingPar Y}
    {g : 𝒟'.Glued c' → 𝒟.Glued c} {p : Y.S} (hp : p ∈ 𝒟'.dom c')
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' p))
    (hi : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (𝒟'.proj c' p)))
    {σ : Y.S → X.S} (hσ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p) (hd : σ p ∈ 𝒟.dom c)
    (he : ∀ᶠ y in 𝓝 p, 𝒟.proj c (σ y) = g (𝒟'.proj c' y)) :
    Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ p) := by
  have a1 := mfderiv_comp p (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hd) hσ
  have a2 := mfderiv_comp p hg (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hp)
  have a3 : (𝒟.proj c ∘ σ) =ᶠ[𝓝 p] (g ∘ 𝒟'.proj c') := he
  rw [a3.mfderiv_eq] at a1
  have a4 := a2.symm.trans a1
  have a5 := (GluingRel.mfderiv_proj_bijective (G := 𝒟'.plumb c') hp).1
  intro u v huv
  have b1 := congrArg (fun K : E2 →L[ℝ] E2 => K u) a4
  have b2 := congrArg (fun K : E2 →L[ℝ] E2 => K v) a4
  refine a5 (hi (b1.trans (Eq.trans ?_ b2.symm)))
  exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj c) (σ p)) huv

variable {V : ScBanach} {N : Set (V 0)} {x₀ : V 0} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Theorem 2.57 for the forms, away from the nodes.**  Let `g_z : S'_{c'(z)} → S_{c(z)}` be a core-smooth family
of isomorphisms and `Z(z)` forms on `S_{c(z)}` along maps `w(z)` which are sc-smooth near every point of `S°` which is
not nodal.  Then so are the forms `Z(z) ∘ Tg_z` along the maps `w(z) ∘ g_z`. -/
theorem SurfFormAt.pull [FiniteDimensional ℝ P] (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : V 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {c : V 0 → PlumbingPar X} {c' : V 0 → PlumbingPar Y}
    {g : ∀ z, 𝒟'.Glued (c' z) → 𝒟.Glued (c z)} (hg : SmoothLiftsAt 𝒟' 𝒟 θ c' c g x₀)
    (hgd : ∀ᶠ z in 𝓝 x₀, ∀ ζ, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g z) ζ)
    (hgi : ∀ ζ, Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g x₀) ζ))
    {w : ∀ z, 𝒟.Glued (c z) → Q} {w' : ∀ z, 𝒟'.Glued (c' z) → Q} (hw : ∀ᶠ z in 𝓝 x₀, ∀ ζ, w' z ζ = w z (g z ζ))
    {Z : ∀ z, 𝒟.Glued (c z) → E2 →L[ℝ] E} {Z' : ∀ z, 𝒟'.Glued (c' z) → E2 →L[ℝ] E}
    (hZ : ∀ᶠ z in 𝓝 x₀, ∀ ζ, Z' z ζ = (Z z (g z ζ)).comp
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g z) ζ))
    (hF : ∀ p ∈ 𝒟.dom (c x₀), p ∉ nodalPts X → SurfFormAt k δ h0 hmono (fun z p => w z (𝒟.proj (c z) p))
      (fun z p => 𝒟.pullForm (c z) (Z z) p) x₀ p)
    {y₀ : Y.S} (hy : y₀ ∈ 𝒟'.dom (c' x₀)) (hn : y₀ ∉ nodalPts Y)
    (hdom : ∀ᶠ v : V 0 × Y.S in 𝓝 (x₀, y₀), v.2 ∈ 𝒟'.dom (c' v.1)) :
    SurfFormAt k δ h0 hmono (fun z p => w' z (𝒟'.proj (c' z) p)) (fun z p => 𝒟'.pullForm (c' z) (Z' z) p) x₀ y₀ := by
  obtain ⟨F, h1, h2, h3⟩ := hg y₀ hy hn
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hx₀)
  have slice : ∀ (a : P) (y : Y.S), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (a, y) →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => F (a, y)) y := fun a y h =>
    (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) y (f := fun p : Y.S => (a, p)) h
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have sl : ∀ v : V 0 × Y.S, Tendsto (fun y : Y.S => (v.1, y)) (𝓝 v.2) (𝓝 v) := fun v =>
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : Y.S => (v.1, y)) v.2)
  have h4 := h3.self_of_nhds
  have hinj := SmallDiskStructure.injective_mfderiv_lift (𝒟 := 𝒟) (𝒟' := 𝒟') hy (hgd.self_of_nhds _) (hgi _)
    (σ := fun y => F (θ x₀, y)) (slice _ _ h1.self_of_nhds) h4.1 (((sl (x₀, y₀)).eventually h3).mono fun y hy => hy.2)
  have k1 := (hF _ h4.1 h2).comp hk2 hk3 hN hx₀ hθ (G := F) h1 rfl hinj (SmoothTangent.mfderiv h1)
  refine k1.congr ?_
  have t1 : Tendsto (Prod.fst : V 0 × Y.S → V 0) (𝓝 (x₀, y₀)) (𝓝 x₀) := continuousAt_fst
  filter_upwards [h3.eventually_nhds, (continuousAt_family hθc y₀).eventually h1, t1.eventually hgd, t1.eventually hw,
    t1.eventually hZ, hdom] with v a1 a2 a3 a4 a5 a6
  have a7 := a1.self_of_nhds
  refine ⟨?_, ?_⟩
  · rw [a4, ← a7.2]
  · exact (SmallDiskStructure.pullForm_comp (𝒟 := 𝒟) (𝒟' := 𝒟') (Z v.1) a6 (a3 _) (a5 _)
      (σ := fun y => F (θ v.1, y)) (slice _ _ a2) a7.1 (((sl v).eventually a1).mono fun y hy => hy.2)).symm

end GWMemoir.General
