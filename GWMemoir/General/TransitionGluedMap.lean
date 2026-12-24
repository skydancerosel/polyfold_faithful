import GWMemoir.General.TransitionSurface
import GWMemoir.General.GoodFamily
import GWMemoir.General.GluingConstantSmooth

/-!
# The glued maps depend sc-smoothly on the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13.  Let `(a, v, η)` be the
parameters of a good uniformizing family.  The map of the stable map `α_{(a,v,η)}` is `⊕_a exp_u(η)`; its lift to
`S` is `exp_u(η)` off the necks and the interpolation of `exp_u(η)` at the two lifts on the necks.

* `SurfScAt.prodMk`, `SurfScAt.smooth`, `surfScAt_const`: operations with families near a point;
* `IsScCyl.surfScAt`: a sc-smooth family over the strip, read in a smooth family of coordinates;
* **`HolAtlas.exists_surfScAt_secRead`**: for sc-smooth `x ↦ η(x)` the reading of `η(x)` in a chart of `Q` is sc-smooth
  near every point which is not nodal;
* **`HolAtlas.surfScAt_expMap`**: so is `exp_u(η(x))`;
* **`SmallDiskStructure.surfScAt_preGlue`**: so is the lift of the glued map `⊕_{a(x)} exp_u(η(x))`, at every non-nodal point
  of the domain `dom(a(x₀))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

private instance finrankC : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
private instance finrankE2 : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

/-! ## 1. Operations -/

section Ops

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {Q₁ : Type*} [TopologicalSpace Q₁] [ChartedSpace E₁ Q₁] [IsManifold 𝓘(ℝ, E₁) ∞ Q₁]
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {x₀ : X 0} {y₀ : S}

lemma surfScAt_vec {F : X 0 → S → V} : SurfScAt (A := E2) (E := V) δ h0 hmono F x₀ y₀ ↔
    ScAt δ h0 hmono (fun x z => F x (ofPlane (A := E2) y₀ z)) x₀ (toPlane (A := E2) y₀ y₀) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : ContinuousAt (fun y : X 0 × S => ((y.1, toPlane (A := E2) y₀ y.2) : X 0 × ℂ)) (x₀, y₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := toPlane (A := E2) y₀) (f := fun y : X 0 × S => y.2)
      (continuousAt_toPlane y₀) continuousAt_snd)
  have h2 := ContinuousAt.comp (g := fun y : X 0 × ℂ => F y.1 (ofPlane (A := E2) y₀ y.2))
    (f := fun y : X 0 × S => ((y.1, toPlane (A := E2) y₀ y.2) : X 0 × ℂ)) (x := (x₀, y₀)) h.continuousAt h1
  refine h2.congr ?_
  have h3 : ∀ᶠ y : X 0 × S in 𝓝 (x₀, y₀), y.2 ∈ (extChartAt 𝓘(ℝ, E2) y₀).source :=
    continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀)
  filter_upwards [h3] with y hy
  change F y.1 (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y.2)) = _
  rw [ofPlane_toPlane hy]

lemma SurfScAt.prodMk {F : X 0 → S → V} {G : X 0 → S → W}
    (hF : SurfScAt (A := E2) (E := V) δ h0 hmono F x₀ y₀)
    (hG : SurfScAt (A := E2) (E := W) δ h0 hmono G x₀ y₀) :
    SurfScAt (A := E2) (E := V × W) δ h0 hmono (fun x y => (F x y, G x y)) x₀ y₀ :=
  surfScAt_vec.2 ((surfScAt_vec.1 hF).prodMk (surfScAt_vec.1 hG))

/-- **Substitution in a smooth function.** -/
theorem SurfScAt.smooth {F : X 0 → S → Q} (hF : SurfScAt (A := E2) (E := E) δ h0 hmono F x₀ y₀)
    {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {Φ : (P × S) × Q → Q₁}
    (hΦ : ∀ᶠ y in 𝓝 ((θ x₀, y₀), F x₀ y₀),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E₁) ∞ Φ y) :
    SurfScAt (A := E2) (E := E₁) δ h0 hmono (fun x y => Φ ((θ x, y), F x y)) x₀ y₀ := by
  refine hF.comp hN' hx₀ hθ (G := fun y : P × S => y.2) (Eventually.of_forall fun y => contMDiffAt_snd) rfl
    ?_ hΦ
  change Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S → S) y₀)
  rw [mfderiv_id]
  exact fun v w h => h

/-- A smooth family with finite dimensional parameters. -/
theorem surfScAt_const {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {Φ : P × S → Q₁}
    (hΦ : ∀ᶠ y in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E₁) ∞ Φ y) :
    SurfScAt (A := E2) (E := E₁) δ h0 hmono (fun x y => Φ (θ x, y)) x₀ y₀ := by
  have h1 : SurfScAt (A := E2) (E := ℝ) δ h0 hmono (fun _ : X 0 => fun _ : S => (0 : ℝ)) x₀ y₀ :=
    surfScAt_vec.2 (scAt_const (Φ := fun _ : P × ℂ => (0 : ℝ)) hN' hx₀ hθ
      (Eventually.of_forall fun _ => contDiffAt_const))
  refine h1.smooth hN' hx₀ hθ (Φ := fun y : (P × S) × ℝ => Φ y.1) ?_
  have h2 : Tendsto (fun y : (P × S) × ℝ => y.1) (𝓝 ((θ x₀, y₀), (0 : ℝ))) (𝓝 (θ x₀, y₀)) := continuousAt_fst
  filter_upwards [h2.eventually hΦ] with y hy
  exact ContMDiffAt.comp y hy contMDiffAt_fst

/-- The coordinates of the strip as a complex coordinate. -/
private def pairC : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

private lemma injective_mfderiv_equiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃L[ℝ] B) {f : S → A} {y : S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, A) f y)
    (h : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, A) f y)) :
    Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, B) (fun z => L (f z)) y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, B) L (f y) := L.differentiableAt.mdifferentiableAt
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, A)) (I'' := 𝓘(ℝ, B)) (g := L) (f := f) y h1 hf
  have h3 : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) L (f y) = (L : A →L[ℝ] B) := by
    rw [mfderiv_eq_fderiv]; exact L.fderiv
  intro v w hvw
  have e : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, B) (fun z => L (f z)) y v =
      L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, A) f y v) := fun v => by
    refine (congrArg (fun T : E2 →L[ℝ] B => T v) h2).trans ?_
    exact congrArg (fun T : A →L[ℝ] B => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, A) f y v)) h3
  exact h (L.injective ((e v).symm.trans (hvw.trans (e w))))

/-- **A sc-smooth family over the strip, read in a smooth family of coordinates.** -/
theorem _root_.GWMemoir.General.IsScCyl.surfScAt {N : Set (X 0)} (hN : IsOpen N) {R : X 0 → ℝ × ℝ → V}
    (hR : IsScCyl δ h0 hmono 3 N R) (hRc : ∀ x ∈ N, ContinuousOn (R x) openStrip) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) (hx₀ : x₀ ∈ N) {g : P × S → ℝ × ℝ}
    (hg : ∀ᶠ y in 𝓝 (θ x₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × ℝ) ∞ g y)
    (hg0 : g (θ x₀, y₀) ∈ openStrip)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun y => g (θ x₀, y)) y₀)) :
    SurfScAt (A := E2) (E := V) δ h0 hmono (fun x y => R x (g (θ x, y))) x₀ y₀ := by
  set z₀ : ℂ := pairC (g (θ x₀, y₀)) with hz₀
  have h1 : ScAt δ h0 hmono (fun x z => R x (pairC.symm z)) x₀ z₀ := by
    refine hR.scAt hN hRc hθ hx₀ (g := fun y : P × ℂ => pairC.symm y.2)
      (Eventually.of_forall fun y => (pairC.symm.contDiff.comp contDiff_snd).contDiffAt) ?_ ?_
    · change pairC.symm (pairC (g (θ x₀, y₀))) ∈ openStrip
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    · change Function.Injective (fderiv ℝ (pairC.symm) z₀)
      rw [pairC.symm.fderiv]; exact pairC.symm.injective
  have h2 := (surfScAt_iff_scAt.2 h1).comp (S₁ := S) (A₁ := E2) (y₁ := y₀) hN hx₀ hθ
    (G := fun y : P × S => pairC (g y))
    (hg.mono fun y hy => ContMDiffAt.comp y pairC.contDiff.contMDiff.contMDiffAt hy) rfl
    (by
      have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun y => g (θ x₀, y)) y₀ := by
        have h4 : ContMDiffAt 𝓘(ℝ, E2) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun y : S => ((θ x₀, y) : P × S)) y₀ :=
          contMDiffAt_const.prodMk contMDiffAt_id
        exact (ContMDiffAt.comp (g := g) (f := fun y : S => ((θ x₀, y) : P × S)) y₀ hg.self_of_nhds
          h4).mdifferentiableAt (by simp)
      exact injective_mfderiv_equiv pairC h3 hinj)
    (Φ := fun y : (P × S) × V => y.2) (Eventually.of_forall fun y => contMDiffAt_snd)
  refine h2.congr (Eventually.of_forall fun y => ?_)
  change R y.1 (pairC.symm (pairC (g (θ y.1, y.2)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

end Ops

/-! ## 2. Sections -/

private lemma injective_of_leftInverse {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : S → V} {σ : V → S} {y₀ : S}
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g y₀) (hσ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E2) σ (g y₀))
    (h : ∀ᶠ y in 𝓝 y₀, σ (g y) = y) : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g y₀) := by
  have h1 := mfderiv_comp y₀ hσ hg
  have h2 : σ ∘ g =ᶠ[𝓝 y₀] id := h
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  have e : ∀ v : E2, v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E2) σ (g y₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) g y₀ v) :=
    fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  intro v w hvw
  exact (e v).trans ((congrArg _ hvw).trans (e w).symm)

/-- The coordinate of the strip on a disc. -/
private def planeStrip (z : ℂ) : ℝ × ℝ := (z.re / 4, z.im / 4 + 1 / 2)

private lemma stripDisc_planeStrip (z : ℂ) : stripDisc (planeStrip z) = z := by
  apply Complex.ext <;> simp [stripDisc, planeStrip] <;> ring

private lemma contDiff_planeStrip : ContDiff ℝ ∞ planeStrip :=
  (Complex.reCLM.contDiff.div_const _).prodMk ((Complex.imCLM.contDiff.div_const _).add contDiff_const)

private lemma contDiff_stripDisc' : ContDiff ℝ ∞ stripDisc := by
  unfold stripDisc
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul contDiff_const))

private lemma planeStrip_sq (z : ℂ) :
    (planeStrip z).1 ^ 2 + ((planeStrip z).2 - 1 / 2) ^ 2 = ‖z‖ ^ 2 / 16 := by
  have h := norm_stripDisc_sq (planeStrip z)
  rw [stripDisc_planeStrip] at h
  linarith

section Shift

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {N : Set (X 0)}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The rotation of the cylinder by `τ`. -/
lemma _root_.GWMemoir.General.IsScCyl.rotate (hN : IsScDomain X N) {F : X 0 → ℝ × ℝ → V}
    (hF : IsScCyl δ h0 hmono k N F) (hper : ∀ x ∈ N, ∀ s t, F x (s, t + 1) = F x (s, t)) (τ : ℝ) :
    IsScCyl δ h0 hmono k N fun x p => F x (p.1, p.2 + τ) := by
  have hNF : c51_NormalForm (univ : Set ℝ) (fun _ => ((0, τ) : ℝ × ℝ)) (fun _ => (0 : ℝ × ℝ)) := by
    have e : ∀ p : ℝ, (fun x : ℝ × ℝ => c51_nf (fun _ : ℝ => ((0, τ) : ℝ × ℝ))
        (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ × ℝ)) (p, x)) = fun x => x + (0, τ) := fun p =>
      funext fun x => add_zero _
    refine ⟨isOpen_univ, contDiff_const, contDiff_const, fun _ _ _ => rfl, c51_Bdd.const _ _,
      fun p₀ _ ε hε => ⟨0, Eventually.of_forall fun p x _ => ?_⟩, fun p _ => ?_, fun p _ x => ?_⟩
    · simpa using hε.le
    · rw [e]
      exact fun x y k hk => ⟨k, by
        have h1 := congrArg Prod.fst hk
        have h2 := congrArg Prod.snd hk
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        ext
        · simpa using h1
        · simp only [Prod.snd_add]; linarith⟩
    · rw [e, fderiv_add_const, fderiv_fun_id]
      change LinearMap.det (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ≠ 0
      rw [LinearMap.det_id]; exact one_ne_zero
  refine (hF.compCyl hN hper (P := ℝ) (θ := fun _ => 0) (isScSmooth_const_val hN (0 : ℝ))
    (fun _ _ => mem_univ _) hNF.mapHyp).congr fun x _ => funext fun p => ?_
  rw [c51_nf, add_zero]
  exact congrArg (F x) (Prod.ext (add_zero _) rfl)

end Shift

namespace HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}
  (h : IsCentre A δ) {Y : ScBanach} {N : Set (Y 0)} (hN : IsOpen N) {q : Y 0 → h.sections 0}
  (hq : IsScSmooth N q) {x₀ : Y 0} (hx₀ : x₀ ∈ N) {y₀ : X.S}

lemma continuousOn_secRead {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hu : Continuous u) {η : Section E X} (hη : IsContSection u η) :
    ContinuousOn (secRead u ψ η) (u ⁻¹' ψ.source) := by
  have h1 := continuous_vecAt hu hη
  have h2 : ContinuousOn (vecCoord ψ) {x : TangentBundle 𝓘(ℝ, E) Q | x.proj ∈ ψ.source} :=
    (contMDiffOn_vecCoord hψ).continuousOn
  exact h2.comp h1.continuousOn fun y hy => hy

include hN hq hx₀ in
/-- On the discs. -/
private lemma surfScAt_disc (i : A.ι) (hy : y₀ ∈ (A.disc i).source) (hy1 : ‖A.disc i y₀‖ ≤ 1) :
    SurfScAt (A := E2) (E := E) δ h.pos.le h.mono
      (fun x y => secRead u (A.discQ i) (h.sec (q x)) y) x₀ y₀ := by
  have hND := isScDomain_open hN
  have hc : ∀ x ∈ N, ContinuousOn (A.discSec (h.sec (q x)) i) openStrip := fun x _ p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hp : p ∈ KP
    · have h1 : ‖stripDisc p‖ ≤ 2 := norm_stripDisc_le_two (le_trans hp (by norm_num))
      have h2 : stripDisc p ∈ (A.disc i).target := A.disc_target i (mem_closedBall_zero_iff.2 h1)
      have h3 : ContinuousAt (A.discPt i) p :=
        ContinuousAt.comp (g := (A.disc i).symm) ((A.disc i).continuousAt_symm h2)
          contDiff_stripDisc'.continuous.continuousAt
      have h4 : A.discPt i p ∈ (A.disc i).source := (A.disc i).map_target h2
      refine contDiff_chiP.continuous.continuousAt.smul
        (ContinuousAt.comp (g := secRead u (A.discQ i) (h.sec (q x))) ?_ h3)
      exact (continuousOn_secRead (A.discQ_mem i) h.smooth.continuous (h.isContSection_sec _)).continuousAt
        (((A.discQ i).open_source.preimage h.smooth.continuous).mem_nhds (A.disc_image i _ h4))
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [isClosed_KP.isOpen_compl.mem_nhds hp] with p' hp'
      rw [discSec, chiP_eq_zero_of hp', zero_smul]
  have hd : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.disc i) y₀ := (A.disc_hol i).smooth y₀ hy
  have hg : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => planeStrip (A.disc i y)) y := by
    filter_upwards [(A.disc i).open_source.mem_nhds hy] with y hy
    exact ContMDiffAt.comp y contDiff_planeStrip.contMDiff.contMDiffAt ((A.disc_hol i).smooth y hy)
  have hsq : ∀ᶠ y in 𝓝 y₀, chiP (planeStrip (A.disc i y)) = 1 := by
    have h1 : ∀ᶠ y in 𝓝 y₀, ‖A.disc i y‖ ^ 2 < 2 := (hd.continuousAt.norm.pow 2).eventually_lt
      continuousAt_const (lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hy1) one_lt_two)
    filter_upwards [h1] with y hy
    exact chiP_eq_one_of_le (by rw [planeStrip_sq]; linarith)
  have hinv : ∀ᶠ y in 𝓝 y₀, A.discPt i (planeStrip (A.disc i y)) = y := by
    filter_upwards [(A.disc i).open_source.mem_nhds hy] with y hy
    rw [discPt, stripDisc_planeStrip, (A.disc i).left_inv hy]
  have hs2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.disc i).symm (stripDisc (planeStrip (A.disc i y₀))) := by
    rw [stripDisc_planeStrip]
    exact (A.disc_hol i).smooth_symm _ ((A.disc i).map_source hy)
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (A.discPt i) (planeStrip (A.disc i y₀)) :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (planeStrip (A.disc i y₀)) hs2
      contDiff_stripDisc'.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have k := (isScCyl_discSec h hND hq i).surfScAt hN hc (P := ℝ) (θ := fun _ => 0)
    (isScSmooth_const_val hND (0 : ℝ)) hx₀ (g := fun y : ℝ × X.S => planeStrip (A.disc i y.2)) (y₀ := y₀)
    (by
      have h2 : Tendsto (fun y : ℝ × X.S => y.2) (𝓝 ((0 : ℝ), y₀)) (𝓝 y₀) := continuousAt_snd
      filter_upwards [h2.eventually hg] with y hy
      exact ContMDiffAt.comp y hy contMDiffAt_snd)
    (mem_openStrip_of_sq (by
      change (planeStrip (A.disc i y₀)).1 ^ 2 + ((planeStrip (A.disc i y₀)).2 - 1 / 2) ^ 2 ≤ _
      rw [planeStrip_sq]; have := pow_le_one₀ (n := 2) (norm_nonneg _) hy1; linarith))
    (injective_of_leftInverse (hg.self_of_nhds.mdifferentiableAt (by simp)) hσ hinv)
  refine k.congr ?_
  have h2 : Tendsto (fun y : Y 0 × X.S => y.2) (𝓝 (x₀, y₀)) (𝓝 y₀) := continuousAt_snd
  filter_upwards [h2.eventually hsq, h2.eventually hinv] with y h3 h4
  change chiP (planeStrip (A.disc i y.2)) • secRead u (A.discQ i) (h.sec (q y.1))
    (A.discPt i (planeStrip (A.disc i y.2))) = _
  rw [h3, h4, one_smul]

lemma saGLog_div_mem {w₀ : ℂ} (h0 : w₀ ≠ 0) : ∀ᶠ w in 𝓝 w₀, w / w₀ ∈ Complex.slitPlane ∧ w ≠ 0 := by
  have h1 : ContinuousAt (fun w : ℂ => w / w₀) w₀ := (continuous_id.div_const _).continuousAt
  have h2 : ∀ᶠ w in 𝓝 w₀, w / w₀ ∈ Complex.slitPlane :=
    h1.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
      rw [div_self h0]; exact Complex.one_mem_slitPlane))
  exact h2.and (isOpen_ne.mem_nhds h0)

include hN hq hx₀ in
/-- On the necks. -/
private lemma surfScAt_neck (x : nodalPts X) (hy : y₀ ∈ (A.neck x).source)
    (hy1 : ‖A.neck x y₀‖ ≤ Real.exp (-2 * Real.pi)) (hyx : y₀ ≠ x.1) :
    SurfScAt (A := E2) (E := E) δ h.pos.le h.mono
      (fun z y => secRead u (A.neckQ x) (h.sec (q z)) y) x₀ y₀ := by
  have hND := isScDomain_open hN
  have hw0 : A.neck x y₀ ≠ 0 := fun h0 => hyx ((A.neck x).injOn hy (A.neck_mem x)
    (h0.trans (A.neck_zero x).symm))
  obtain ⟨p₀, hp₀, hp1⟩ := exists_expPolar_eq hw0
  have hp1' : 1 ≤ p₀.1 := by
    have h1 := (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hy1
    rw [hp1, le_div_iff₀ (by positivity)]; linarith
  set τ : ℝ := p₀.2 - 1 / 2 with hτ
  let g : X.S → ℝ × ℝ := fun y => saGLog p₀ (A.neck x y) - (0, τ)
  have hnk : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.neck x) y₀ := (A.neck_hol x).smooth y₀ hy
  have hslit : ∀ᶠ y in 𝓝 y₀, A.neck x y / expPolar p₀ ∈ Complex.slitPlane ∧ A.neck x y ≠ 0 := by
    rw [hp₀]; exact hnk.continuousAt.eventually (saGLog_div_mem hw0)
  have hgs : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ g y := by
    filter_upwards [(A.neck x).open_source.mem_nhds hy, hslit] with y hy h1
    exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) y (contDiffAt_saGLog p₀ h1.1).contMDiffAt
      ((A.neck_hol x).smooth y hy)).sub contMDiffAt_const
  have hg0 : g y₀ = (p₀.1, 1 / 2) := by
    change saGLog p₀ (A.neck x y₀) - (0, τ) = _
    rw [← hp₀, saGLog_expPolar]
    ext
    · simp
    · simp [hτ]
  have hinv : ∀ᶠ y in 𝓝 y₀, A.neckPt x (g y + (0, τ)) = y := by
    filter_upwards [(A.neck x).open_source.mem_nhds hy, hslit] with y hy h1
    change (A.neck x).symm (expPolar (saGLog p₀ (A.neck x y) - (0, τ) + (0, τ))) = y
    rw [sub_add_cancel, expPolar_saGLog p₀ h1.2, (A.neck x).left_inv hy]
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun p => A.neckPt x (p + (0, τ))) (g y₀) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => expPolar (p + (0, τ)) :=
      contDiff_expPolar.comp (contDiff_id.add contDiff_const)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.neck x).symm (expPolar (g y₀ + (0, τ))) := by
      have e : g y₀ + (0, τ) = p₀ := by rw [hg0]; ext <;> simp [hτ]
      rw [e, hp₀]
      exact (A.neck_hol x).smooth_symm _ ((A.neck x).map_source hy)
    exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g y₀) h2 h1.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcyl := (isScCyl_neckPairRem h hND hq x).rotate hND
    (fun z _ s t => neckPairRem_periodic x s t) τ
  have hc : ∀ z ∈ N, ContinuousOn (fun p : ℝ × ℝ => A.neckPairRem (h.sec (q z)) x (p.1, p.2 + τ))
      openStrip := fun z _ => by
    refine Continuous.continuousOn ?_
    exact (contDiff_neckPairRem h.smooth h.pos.le (h.lt 0) (h.secClass_sec _) h.sep x).continuous.comp
      (by fun_prop)
  have k := hcyl.surfScAt hN hc (P := ℝ) (θ := fun _ => 0) (isScSmooth_const_val hND (0 : ℝ)) hx₀
    (g := fun y : ℝ × X.S => g y.2) (y₀ := y₀)
    (by
      have h2 : Tendsto (fun y : ℝ × X.S => y.2) (𝓝 ((0 : ℝ), y₀)) (𝓝 y₀) := continuousAt_snd
      filter_upwards [h2.eventually hgs] with y hy
      exact ContMDiffAt.comp y hy contMDiffAt_snd)
    (by
      change g y₀ ∈ openStrip
      rw [hg0]; exact ⟨mem_univ _, by norm_num, by norm_num⟩)
    (injective_of_leftInverse (hgs.self_of_nhds.mdifferentiableAt (by simp)) hσ hinv)
  -- the asymptotic constant
  let f : h.sections 0 →L[ℝ] E := ⟨{
      toFun := fun v => rd (A.neckQ x) (u x.1) (h.sec v x.1)
      map_add' := fun v w => by
        have e : h.sec (v + w) x.1 = h.sec v x.1 + h.sec w x.1 := by rw [map_add]; rfl
        rw [e, map_add]
      map_smul' := fun c v => by
        have e : h.sec (c • v) x.1 = c • h.sec v x.1 := by rw [map_smul]; rfl
        rw [e, map_smul, RingHom.id_apply] }, (rd (A.neckQ x) _).continuous.comp (h.continuous_sec _)⟩
  obtain ⟨T, hT⟩ := exists_scOp_const f
  have hcs : IsScSmooth (F := ScBanach.const E) N fun z => T 0 (q z) :=
    IsScSmooth.comp hND (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _)
  have k2 := k.smooth hN hx₀ hcs (Φ := fun w : (E × X.S) × (E × E) => w.1.1 + w.2.2)
    (Eventually.of_forall fun w => by
      have h1 : ContMDiffAt ((𝓘(ℝ, E).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
        (fun w : (E × X.S) × (E × E) => w.1.1) w := ContMDiffAt.comp w contMDiffAt_fst contMDiffAt_fst
      have h2 : ContMDiffAt ((𝓘(ℝ, E).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
        (fun w : (E × X.S) × (E × E) => w.2.2) w :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w contDiff_snd.contMDiff.contMDiffAt contMDiffAt_snd
      exact h1.add h2)
  refine k2.congr ?_
  have h2 : Tendsto (fun y : Y 0 × X.S => y.2) (𝓝 (x₀, y₀)) (𝓝 y₀) := continuousAt_snd
  have h3 : ∀ᶠ y in 𝓝 y₀, 0 ≤ (g y).1 := by
    have h4 : ContinuousAt (fun y => (g y).1) y₀ := continuousAt_fst.comp hgs.self_of_nhds.continuousAt
    have h5 : (0 : ℝ) < (g y₀).1 := by rw [hg0]; exact one_pos.trans_le hp1'
    exact (continuousAt_const.eventually_lt h4 h5).mono fun _ h => h.le
  filter_upwards [h2.eventually hinv, h2.eventually h3] with y h4 h5
  have e1 : ((g y.2).1, (g y.2).2 + τ) = g y.2 + (0, τ) := by ext <;> simp
  change T 0 (q y.1) + (A.neckPairRem (h.sec (q y.1)) x ((g y.2).1, (g y.2).2 + τ)).2 = _
  have e2 := congrArg Prod.snd (A.neckPair_eq (η := h.sec (q y.1)) x (p := g y.2 + (0, τ)) (by simpa using h5))
  rw [e1, hT]
  refine e2.symm.trans ?_
  change rd (A.neckQ x) (u (A.neckPt x (g y.2 + (0, τ)))) (h.sec (q y.1) (A.neckPt x (g y.2 + (0, τ)))) = _
  rw [h4]; rfl

include hN hq hx₀ in
/-- **The reading of `η(x)` in a chart of `Q` is sc-smooth near every point which is not nodal.** -/
theorem exists_surfScAt_secRead (hy : y₀ ∉ nodalPts X) :
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y₀ ∈ ψ.source ∧ SurfScAt (A := E2) (E := E) δ h.pos.le h.mono
      (fun z y => secRead u ψ (h.sec (q z)) y) x₀ y₀ := by
  rcases A.cover y₀ with ⟨i, h1, h2⟩ | ⟨x, h1, h2⟩
  · exact ⟨_, A.discQ_mem i, A.disc_image i _ h1, surfScAt_disc h hN hq hx₀ i h1 h2⟩
  · exact ⟨_, A.neckQ_mem x, A.neck_image x _ h1, surfScAt_neck h hN hq hx₀ x h1 h2
      fun e => hy (e ▸ x.2)⟩

include hN hq hx₀ in
/-- **`exp_u(η(x))` is sc-smooth near every point which is not nodal.** -/
theorem surfScAt_expMap {L : LocalAddition E Q} (hy : y₀ ∉ nodalPts X)
    (hO : vecAt u (h.sec (q x₀)) y₀ ∈ L.O) :
    SurfScAt (A := E2) (E := E) δ h.pos.le h.mono (fun z y => expMap L u (h.sec (q z)) y) x₀ y₀ := by
  obtain ⟨ψ, hψ, hu0, hs⟩ := exists_surfScAt_secRead h hN hq hx₀ hy
  have hND := isScDomain_open hN
  set T := tangentChart ψ hψ
  have hTs : ∀ {z : Y 0} {y : X.S}, u y ∈ ψ.source →
      T.symm (ψ (u y), secRead u ψ (h.sec (q z)) y) = vecAt u (h.sec (q z)) y := fun {z y} hy =>
    T.left_inv (x := vecAt u (h.sec (q z)) y) hy
  let Ψ : (ℝ × X.S) × E → E × E := fun w => (ψ (u w.1.2), w.2)
  have hc : ContinuousAt (fun w : (ℝ × X.S) × E => u w.1.2) (((0 : ℝ), y₀), secRead u ψ (h.sec (q x₀)) y₀) :=
    (h.smooth.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt
  have hΨ : ∀ w : (ℝ × X.S) × E, u w.1.2 ∈ ψ.source →
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞ Ψ w := fun w hw => by
    have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E2) ∞
        (fun w : (ℝ × X.S) × E => w.1.2) w := ContMDiffAt.comp w contMDiffAt_snd contMDiffAt_fst
    have h2 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun w : (ℝ × X.S) × E => u w.1.2) w := ContMDiffAt.comp w h.smooth.contMDiffAt h1
    exact (ContMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas hψ hw) h2).prodMk_space contMDiffAt_snd
  have hΦ : ∀ᶠ w in 𝓝 (((0 : ℝ), y₀), secRead u ψ (h.sec (q x₀)) y₀),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun w : (ℝ × X.S) × E => L.ex (T.symm (Ψ w))) w := by
    have h0 : T.symm (Ψ (((0 : ℝ), y₀), secRead u ψ (h.sec (q x₀)) y₀)) ∈ L.O := by
      change T.symm (ψ (u y₀), secRead u ψ (h.sec (q x₀)) y₀) ∈ L.O
      rw [hTs hu0]; exact hO
    have h1 : ContinuousAt (fun w => T.symm (Ψ w)) (((0 : ℝ), y₀), secRead u ψ (h.sec (q x₀)) y₀) :=
      ContinuousAt.comp (g := T.symm) (T.continuousAt_symm ⟨ψ.map_source hu0, mem_univ _⟩)
        (hΨ _ hu0).continuousAt
    filter_upwards [h1.preimage_mem_nhds (L.isOpen.mem_nhds h0),
      hc.preimage_mem_nhds (ψ.open_source.mem_nhds hu0)] with w h2 h3
    exact ContMDiffAt.comp w (contMDiffAt_ex_of_mem L h2) (ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w
      ((contMDiffOn_tangentChart_symm hψ).contMDiffAt (T.open_target.mem_nhds
        ⟨ψ.map_source h3, mem_univ _⟩)) (hΨ w h3))
  have k := hs.smooth hN hx₀ (P := ℝ) (θ := fun _ => 0) (isScSmooth_const_val hND (0 : ℝ))
    (Φ := fun w : (ℝ × X.S) × E => L.ex (T.symm (Ψ w))) hΦ
  refine k.congr ?_
  have h2 : Tendsto (fun y : Y 0 × X.S => u y.2) (𝓝 (x₀, y₀)) (𝓝 (u y₀)) :=
    (h.smooth.continuous.comp continuous_snd).continuousAt
  filter_upwards [h2.eventually (ψ.open_source.mem_nhds hu0)] with y hy
  exact congrArg L.ex (hTs hy)

end HolAtlas

/-! ## 3. The glued maps -/

namespace SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {Y : ScBanach} {N : Set (Y 0)} (hN : IsOpen N) {x₀ : Y 0} (hx₀ : x₀ ∈ N)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {θ : Y 0 → P}
  (hθ : IsScSmooth (F := ScBanach.const P) N θ) {C : P → (X.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
  {c : Y 0 → PlumbingPar X} (hc : ∀ z ∈ N, (c z).1 = C (θ z)) (hcL : LongNecks (c x₀))
  {β : ℝ → ℝ} (hβ : IsCutoff β) {ψ : nodalPts X → OpenPartialHomeomorph Q E} {F : Y 0 → X.S → Q}
  (hψ : ∀ z ∈ N, 𝒟.GlueCharts ψ (F z))
  (hF : ∀ y ∉ nodalPts X, SurfScAt (A := E2) (E := E) δ h0 hmono F x₀ y)

lemma exp_radius_half {w : ℂ} (hw : w ≠ 0) :
    Real.exp (-2 * Real.pi * (radius w / 2 - 1)) = √‖w‖ * Real.exp (2 * Real.pi) := by
  rw [show -2 * Real.pi * (radius w / 2 - 1) = Real.log ‖w‖ / 2 + 2 * Real.pi by
    have := Real.pi_pos
    rw [radius]; field_simp; ring, Real.exp_add, ← Real.log_sqrt (norm_nonneg _),
    Real.exp_log (Real.sqrt_pos.2 (norm_pos_iff.2 hw))]

include hN hx₀ hθ hC hc in
lemma continuousAt_plumbing (x : nodalPts X) : ContinuousAt (fun z => (c z).at' x) x₀ := by
  have h1 : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hx₀)
  have h2 : ContinuousAt (fun z => C (θ z) (nodeOf x)) x₀ :=
    ((continuous_apply (nodeOf x)).comp hC.continuous).continuousAt.comp h1
  refine h2.congr ?_
  filter_upwards [hN.mem_nhds hx₀] with z hz
  rw [← hc z hz]; rfl

include hN hx₀ hθ hC hc hcL in
/-- Off the necks, uniformly in the parameters, the weight is `1`. -/
theorem eventually_radius_le_family {p₀ : X.S} (hp : ∀ x, (c x₀).at' x ≠ 0 → p₀ ∉ 𝒟.disk x 1)
    (hn : p₀ ∉ nodalPts X) : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), ∀ x, (c w.1).at' x ≠ 0 →
      w.2 ∈ 𝒟.disk x 1 → radius (𝒟.chart x w.2) ≤ radius ((c w.1).at' x) / 2 - 1 := by
  refine eventually_all.2 fun x => ?_
  have hcx := continuousAt_plumbing hN hx₀ hθ hC hc x
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r, √‖(c x₀).at' x‖ * Real.exp (2 * Real.pi) < r ∧ r < 1 ∧
      p₀ ∉ 𝒟.cdisk x r := by
    by_cases h0 : (c x₀).at' x = 0
    · by_cases hx : p₀ ∈ 𝒟.disk x 1
      · have h1 : 0 < ‖𝒟.chart x p₀‖ := norm_pos_iff.2 fun h1 => hn (by
          have h2 := (𝒟.chart x).injOn hx.1 (𝒟.mem x) (h1.trans (𝒟.zero x).symm)
          rw [h2]; exact x.2)
        refine ⟨‖𝒟.chart x p₀‖ / 2, by rw [h0]; simpa using h1, by linarith [hx.2], fun h2 => ?_⟩
        linarith [h2.2]
      · refine ⟨1 / 2, by rw [h0]; norm_num, by norm_num, fun h2 => hx (cdisk_subset_disk (by norm_num) h2)⟩
    · have h1 : √‖(c x₀).at' x‖ * Real.exp (2 * Real.pi) < 1 := by
        rw [← exp_radius_half h0, Real.exp_lt_one_iff]
        nlinarith [hcL x h0, Real.pi_pos]
      obtain ⟨r, h2, h3⟩ := exists_between h1
      exact ⟨r, h2, h3, fun h4 => hp x h0 (cdisk_subset_disk h3 h4)⟩
  have e1 : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), √‖(c w.1).at' x‖ * Real.exp (2 * Real.pi) < r := by
    have h1 : ContinuousAt (fun z => √‖(c z).at' x‖ * Real.exp (2 * Real.pi)) x₀ :=
      (Real.continuous_sqrt.continuousAt.comp hcx.norm).mul_const _
    exact (ContinuousAt.comp (g := fun z => √‖(c z).at' x‖ * Real.exp (2 * Real.pi))
      (f := fun w : Y 0 × X.S => w.1) (x := (x₀, p₀)) h1 continuousAt_fst).eventually_lt
        continuousAt_const hr0
  have e2 : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), w.2 ∉ 𝒟.cdisk x r := by
    have h1 : ∀ᶠ p in 𝓝 p₀, p ∉ 𝒟.cdisk x r := (isClosed_cdisk x hr1.le).isOpen_compl.mem_nhds hr2
    exact (continuousAt_snd (p := (x₀, p₀))).eventually h1
  filter_upwards [e1, e2] with w h1 h2 h3 h4
  have h5 : r < ‖𝒟.chart x w.2‖ := not_le.1 fun h6 => h2 ⟨h4.1, h6⟩
  rw [← exp_radius_half h3] at h1
  exact ((radius_lt_iff (norm_pos_iff.1 ((Real.exp_pos _).trans (h1.trans h5)))).2 (h1.trans h5)).le

include hβ in
private lemma contDiffAt_weight_joint {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => weight β q.1 q.2) (w, z) :=
  hβ.smooth.contDiffAt.comp (w, z) (((contDiffAt_radius hz).comp (w, z) contDiffAt_snd).sub
    (((contDiffAt_radius hw).comp (w, z) contDiffAt_fst).div_const _))

include hN hx₀ hθ hC hc hcL hβ hψ hF in
/-- **The lift of the glued map depends sc-smoothly on the parameters** near every non-nodal point. -/
theorem surfScAt_preGlue {p₀ : X.S} (hp : p₀ ∈ 𝒟.dom (c x₀)) (hn : p₀ ∉ nodalPts X) :
    SurfScAt (A := E2) (E := E) δ h0 hmono (fun z p => 𝒟.preGlue (c z) β ψ (F z) p) x₀ p₀ := by
  have hNx : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), w.1 ∈ N := continuousAt_fst.eventually (hN.mem_nhds hx₀)
  by_cases hcase : ∀ x, (c x₀).at' x ≠ 0 → p₀ ∉ 𝒟.disk x 1
  · refine (hF p₀ hn).congr ?_
    filter_upwards [hNx, eventually_radius_le_family hN hx₀ hθ hC hc hcL hcase hn] with w h1 h2
    exact (preGlue_eq_self hβ (hψ _ h1) h2).symm
  push Not at hcase
  obtain ⟨x, h0x, hx⟩ := hcase
  have hlt := (mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0x
  have hR := relAt_trans h0x hx hlt
  have ht : 𝒟.trans (c x₀) x p₀ ∉ nodalPts X := nodal_notMem_disk hR.symm.1 hR.symm.mem_dom hR.symm.2.1
  have e0 : C (θ x₀) = (c x₀).1 := (hc x₀ hx₀).symm
  -- nearby parameters and points
  have hcθ : ContinuousAt (fun w : P × X.S => C w.1 (nodeOf x)) (θ x₀, p₀) :=
    ((continuous_apply (nodeOf x)).comp (hC.continuous.comp continuous_fst)).continuousAt
  have hch : ContinuousAt (fun w : P × X.S => 𝒟.chart x w.2) (θ x₀, p₀) :=
    ContinuousAt.comp (g := 𝒟.chart x) (contMDiffAt_chart hx.1).continuousAt continuousAt_snd
  have hnear : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ∃ c' : PlumbingPar X, c'.1 = C w.1 ∧
      𝒟.RelAt c' x w.2 (𝒟.trans c' x w.2) := by
    have h1 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ∀ e, ‖C w.1 e‖ < 1 := eventually_all.2 fun e => by
      have h2 : ContinuousAt (fun w : P × X.S => ‖C w.1 e‖) (θ x₀, p₀) :=
        ((continuous_apply e).comp (hC.continuous.comp continuous_fst)).norm.continuousAt
      exact h2.eventually_lt continuousAt_const (by change ‖C (θ x₀) e‖ < 1; rw [e0]; exact (c x₀).2 e)
    have h2 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), C w.1 (nodeOf x) ≠ 0 := hcθ.eventually_ne (by
      change C (θ x₀) (nodeOf x) ≠ 0; rw [e0]; exact h0x)
    have h3 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), ‖C w.1 (nodeOf x)‖ < ‖𝒟.chart x w.2‖ :=
      hcθ.norm.eventually_lt hch.norm (by
        change ‖C (θ x₀) (nodeOf x)‖ < ‖𝒟.chart x p₀‖; rw [e0]; exact hlt)
    have h4 : ∀ᶠ w : P × X.S in 𝓝 (θ x₀, p₀), w.2 ∈ 𝒟.disk x 1 :=
      continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
    filter_upwards [h1, h2, h3, h4] with w h1 h2 h3 h4
    exact ⟨⟨C w.1, h1⟩, rfl, relAt_trans (c := ⟨C w.1, h1⟩) h2 h4 h3⟩
  let G : P × X.S → X.S := fun w => 𝒟.pt (partner x) (C w.1 (nodeOf x) / 𝒟.chart x w.2)
  have hGt : ∀ z ∈ N, ∀ p, G (θ z, p) = 𝒟.trans (c z) x p := fun z hz p => by
    change 𝒟.pt (partner x) (C (θ z) (nodeOf x) / _) = _
    rw [← hc z hz]; rfl
  have hG : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    exact contMDiffAt_trans_family hC.contDiffAt h1 h2
  have hinvG : ∀ᶠ p in 𝓝 p₀, 𝒟.trans (c x₀) (partner x) (𝒟.trans (c x₀) x p) = p := by
    filter_upwards [eventually_relAt_trans hR] with p h1
    exact h1.symm.eq_trans.symm
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => G (θ x₀, p)) p₀) := by
    have e : (fun p => G (θ x₀, p)) = 𝒟.trans (c x₀) x := funext fun p => hGt x₀ hx₀ p
    rw [e]
    have d1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) x) p₀ :=
      (contMDiffAt_trans hR).mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) (partner x)) (𝒟.trans (c x₀) x p₀) :=
      (contMDiffAt_trans hR.symm).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp p₀ d2 d1
    have h2 : 𝒟.trans (c x₀) (partner x) ∘ 𝒟.trans (c x₀) x =ᶠ[𝓝 p₀] id := hinvG
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    have e : ∀ v : E2, v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) (partner x)) (𝒟.trans (c x₀) x p₀)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.trans (c x₀) x) p₀ v) :=
      fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
    intro v w hvw
    exact (e v).trans ((congrArg _ hvw).trans (e w).symm)
  -- the two readings
  have hread : ∀ᶠ w : (P × X.S) × Q in 𝓝 ((θ x₀, p₀), F x₀ (G (θ x₀, p₀))),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun w : (P × X.S) × Q => ψ x w.2) w := by
    have h1 : F x₀ (G (θ x₀, p₀)) ∈ (ψ x).source := by
      rw [hGt x₀ hx₀, ← (hψ x₀ hx₀).partner x]
      exact (hψ x₀ hx₀).maps (partner x) _ (disk_subset_cdisk _ _ hR.symm.2.1)
    filter_upwards [continuousAt_snd.eventually ((ψ x).open_source.mem_nhds h1)] with w hw
    exact ContMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas ((hψ x₀ hx₀).atlas x) hw) contMDiffAt_snd
  have k1 : SurfScAt (A := E2) (E := E) δ h0 hmono (fun z p => ψ x (F z (G (θ z, p)))) x₀ p₀ :=
    (hF (G (θ x₀, p₀)) (by rw [hGt x₀ hx₀]; exact ht)).comp hN hx₀ hθ hG rfl hinj
      (Φ := fun w : (P × X.S) × Q => ψ x w.2) hread
  have k0 : SurfScAt (A := E2) (E := E) δ h0 hmono (fun z p => ψ x (F z p)) x₀ p₀ := by
    refine (hF p₀ hn).smooth hN hx₀ hθ (Φ := fun w : (P × X.S) × Q => ψ x w.2) ?_
    have h1 : F x₀ p₀ ∈ (ψ x).source := (hψ x₀ hx₀).maps x _ (disk_subset_cdisk _ _ hx)
    filter_upwards [continuousAt_snd.eventually ((ψ x).open_source.mem_nhds h1)] with w hw
    exact ContMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas ((hψ x₀ hx₀).atlas x) hw) contMDiffAt_snd
  -- the interpolation
  let wt : P × X.S → ℝ := fun w => weight β (C w.1 (nodeOf x)) (𝒟.chart x w.2)
  have hwt : ∀ᶠ w in 𝓝 (θ x₀, p₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ wt w := by
    filter_upwards [hnear] with w ⟨c', h1, h2⟩
    have a1 : C w.1 (nodeOf x) ≠ 0 := by rw [← h1]; exact h2.1
    have a2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × X.S => C w.1 (nodeOf x)) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (g := fun w => C w (nodeOf x)) w
        (contDiff_pi.1 hC _).contMDiff.contMDiffAt contMDiffAt_fst
    have a3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun w : P × X.S => 𝒟.chart x w.2) w :=
      ContMDiffAt.comp w (contMDiffAt_chart h2.2.1.1) contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => weight β q.1 q.2)
      (f := fun w : P × X.S => (C w.1 (nodeOf x), 𝒟.chart x w.2)) w
      (contDiffAt_weight_joint hβ a1 h2.chart_ne_zero).contMDiffAt (a2.prodMk_space a3)
  have k2 := (k0.prodMk k1).smooth hN hx₀ hθ (Φ := fun w : (P × X.S) × (E × E) =>
      (ψ x).symm (wt w.1 • w.2.1 + (1 - wt w.1) • w.2.2)) (by
    have h1 : Tendsto (fun w : (P × X.S) × (E × E) => w.1)
        (𝓝 ((θ x₀, p₀), (ψ x (F x₀ p₀), ψ x (F x₀ (G (θ x₀, p₀)))))) (𝓝 (θ x₀, p₀)) := continuousAt_fst
    filter_upwards [h1.eventually hwt] with w hw
    have a0 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, ℝ) ∞
      (fun w : (P × X.S) × (E × E) => wt w.1) w := ContMDiffAt.comp (g := wt) (f := Prod.fst) w hw contMDiffAt_fst
    have a1 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
      (fun w : (P × X.S) × (E × E) => w.2.1) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w contDiff_fst.contMDiff.contMDiffAt contMDiffAt_snd
    have a2 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
      (fun w : (P × X.S) × (E × E) => w.2.2) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w contDiff_snd.contMDiff.contMDiffAt contMDiffAt_snd
    have a3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ x).symm (wt w.1 • w.2.1 + (1 - wt w.1) • w.2.2) :=
      (contMDiffOn_symm_of_mem_maximalAtlas ((hψ x₀ hx₀).atlas x)).contMDiffAt
        ((ψ x).open_target.mem_nhds (by rw [(hψ x₀ hx₀).onto]; trivial))
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (ψ x).symm) w a3
      ((a0.smul a1).add ((contMDiffAt_const.sub a0).smul a2)))
  refine k2.congr ?_
  have h0' : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), (c w.1).at' x ≠ 0 :=
    (continuousAt_fst (p := (x₀, p₀))).eventually
      ((continuousAt_plumbing hN hx₀ hθ hC hc x).eventually_ne h0x)
  have h1' : ∀ᶠ w : Y 0 × X.S in 𝓝 (x₀, p₀), w.2 ∈ 𝒟.disk x 1 :=
    continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
  filter_upwards [hNx, h0', h1'] with w h1 h2 h3
  rw [preGlue_of_mem h2 h3, ← hGt _ h1]
  have e : wt (θ w.1, w.2) = weight β ((c w.1).at' x) (𝒟.chart x w.2) := by
    change weight β (C (θ w.1) (nodeOf x)) _ = _
    rw [← hc _ h1]; rfl
  simp only [e]

end SmallDiskStructure

end GWMemoir.General
