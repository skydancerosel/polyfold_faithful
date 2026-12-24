import GWMemoir.General.TransitionDomain
import GWMemoir.General.LiftedFormNecks
import GWMemoir.GwIsoFibBun
import GWMemoir.P1NN34

/-!
# Families of sections which depend sc-smoothly on a parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13, Lemma 3.17.
A family `η(x)` of sections along `u : S → Q`, `x` in an open set of an sc-Banach space, is a sc-smooth map into
`H^{3+n,δ_n}_c(S, u^*TQ)` if this holds for its readings in the discs of an atlas along `u` and in the necks.

* `SecScAt`: the family is sc-smooth near a point `(x₀, y₀)`; `SecScAt.read`: in every chart of `Q`;
* `IsCentre.exists_isScSmooth_of_blocks`: a family with sc-smooth blocks is a sc-smooth map into the space of sections;
* **`IsCentre.exists_isScSmooth_of_local`**: it suffices that the family is sc-smooth near the points which are not nodal
  and that the blocks far out in the necks and the values at the nodal points are sc-smooth;
* **`GoodData.exists_isScSmooth_projSec`**: then the projections `π_{a(x)} η(x)` are sc-smooth in `E_u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart

private instance finrankE2S : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩
private instance finrankCS : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- A family of class `3` in the sense of `ScAt` is one in the sense of `ScFormAt`. -/
lemma ScAt.scFormAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {X : ScBanach} {F : X 0 → ℂ → V} {x₀ : X 0} {z₀ : ℂ} (h : ScAt δ h0 hmono F x₀ z₀) :
    ScFormAt 3 δ h0 hmono F x₀ z₀ := by
  obtain ⟨N, ρ, hx, h1⟩ := h
  exact ⟨N, ρ, hx, h1.isOpen, h1.pos, h1.cyl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {η : X 0 → Section E S} {x₀ : X 0} {y₀ : S.S}

/-! ## 1. Families of sections near a point -/

section Local

variable (δ h0 hmono) (u) in
/-- **The family of sections `η(x)` along `u` is sc-smooth near `(x₀, y₀)`**: its reading in a chart of `Q` at `u(y₀)`
is. -/
def SecScAt (η : X 0 → Section E S) (x₀ : X 0) (y₀ : S.S) : Prop :=
  ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y₀ ∈ ψ.source ∧
    SurfScAt (A := E2) (E := E) δ h0 hmono (fun x y => secRead u ψ (η x) y) x₀ y₀

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hu in
/-- **The reading in every chart of `Q`** is sc-smooth. -/
theorem SecScAt.read (h : SecScAt u δ h0 hmono η x₀ y₀) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hs : u y₀ ∈ ψ.source) :
    SurfScAt (A := E2) (E := E) δ h0 hmono (fun x y => secRead u ψ (η x) y) x₀ y₀ := by
  obtain ⟨φ, hφ, hs', hF⟩ := h
  set T := tangentChart φ hφ
  set T' := tangentChart ψ hψ
  let Ψ : (ℝ × S.S) × E → E × E := fun w => (φ (u w.1.2), w.2)
  have hΨ : ∀ w : (ℝ × S.S) × E, u w.1.2 ∈ φ.source →
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞ Ψ w := fun w hw => by
    have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E2) ∞
        (fun w : (ℝ × S.S) × E => w.1.2) w := ContMDiffAt.comp w contMDiffAt_snd contMDiffAt_fst
    have h2 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun w : (ℝ × S.S) × E => u w.1.2) w := ContMDiffAt.comp w hu.contMDiffAt h1
    exact (ContMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas hφ hw) h2).prodMk_space contMDiffAt_snd
  have hT : ∀ {y : S.S} (e : E), u y ∈ φ.source → (T.symm (φ (u y), e)).proj = u y := fun {y} e hy =>
    φ.left_inv hy
  have hc : ∀ᶠ w : (ℝ × S.S) × E in 𝓝 (((0 : ℝ), y₀), secRead u φ (η x₀) y₀),
      u w.1.2 ∈ φ.source ∧ u w.1.2 ∈ ψ.source := by
    have h1 : ContinuousAt (fun w : (ℝ × S.S) × E => u w.1.2) (((0 : ℝ), y₀), secRead u φ (η x₀) y₀) :=
      (hu.continuous.comp (continuous_snd.comp continuous_fst)).continuousAt
    exact h1.eventually ((φ.open_source.inter ψ.open_source).mem_nhds ⟨hs', hs⟩)
  have k := hF.smooth isOpen_univ (mem_univ x₀) (P := ℝ) (θ := fun _ => 0)
    (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ)) (E₁ := E)
    (Φ := fun w : (ℝ × S.S) × E => (T' (T.symm (Ψ w))).2) (by
      filter_upwards [hc] with w ⟨h1, h2⟩
      have a1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm (Ψ w) :=
        (contMDiffOn_tangentChart_symm hφ).contMDiffAt
          (T.open_target.mem_nhds ⟨φ.map_source h1, mem_univ _⟩)
      have a2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞ T' (T.symm (Ψ w)) :=
        (contMDiffOn_tangentChart hψ).contMDiffAt (T'.open_source.mem_nhds (by
          change (T.symm (φ (u w.1.2), w.2)).proj ∈ ψ.source
          rw [hT _ h1]; exact h2))
      have a3 := ContMDiffAt.comp w a2 (ContMDiffAt.comp w a1 (hΨ w h1))
      exact ContMDiffAt.comp (g := fun e : E × E => e.2) w contDiff_snd.contMDiff.contMDiffAt a3)
  refine k.congr ?_
  have ht : Tendsto (fun y : X 0 × S.S => y.2) (𝓝 (x₀, y₀)) (𝓝 y₀) := continuousAt_snd
  filter_upwards [ht.eventually (hu.continuous.continuousAt.eventually (φ.open_source.mem_nhds hs'))] with y hy
  have e : T.symm (φ (u y.2), secRead u φ (η y.1) y.2) = (⟨u y.2, η y.1 y.2⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    T.left_inv (x := (⟨u y.2, η y.1 y.2⟩ : TangentBundle 𝓘(ℝ, E) Q)) hy
  exact congrArg (fun t => (T' t).2) e

include hu in
/-- **The reading in coordinates `(s, t) ↦ κ⁻¹(e(s, t))` of the surface.** -/
theorem SecScAt.scAt_param {κ : OpenPartialHomeomorph S.S ℂ} (hκ : P1soHolChart S κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {e : ℝ × ℝ → ℂ} (he : ContDiff ℝ ∞ e) {p : ℝ × ℝ}
    (hp : e p ∈ κ.target) (hinj : Function.Injective (fderiv ℝ e p)) (hs : u (κ.symm (e p)) ∈ ψ.source)
    (h : SecScAt u δ h0 hmono η x₀ (κ.symm (e p))) :
    ScAt δ h0 hmono (fun x z => secRead u ψ (η x) (κ.symm (e (z.re, z.im)))) x₀ (p.1 + p.2 * Complex.I) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  have hL0 : L ((p.1 : ℂ) + p.2 * Complex.I) = p := by simp [L]
  have hLi : Function.Injective L := fun v w hvw =>
    Complex.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw)
  have hg : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + p.2 * Complex.I), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => κ.symm (e (L z))) z := by
    have h1 : ContinuousAt (fun z => e (L z)) ((p.1 : ℂ) + p.2 * Complex.I) :=
      (he.continuous.comp L.continuous).continuousAt
    filter_upwards [h1.eventually (κ.open_target.mem_nhds (show e (L _) ∈ _ by rw [hL0]; exact hp))] with z hz
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) z (hκ.smooth_symm _ hz) (he.comp L.contDiff).contMDiff.contMDiffAt
  have k := (h.read hu hψ hs).comp isOpen_univ (mem_univ x₀) (P := ℝ) (θ := fun _ => 0)
    (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ)) (A₁ := ℂ) (E₁ := E)
    (G := fun y : ℝ × ℂ => κ.symm (e (L y.2))) (y₁ := (p.1 : ℂ) + p.2 * Complex.I) (by
      have h2 : Tendsto (fun y : ℝ × ℂ => y.2) (𝓝 ((0 : ℝ), (p.1 : ℂ) + p.2 * Complex.I))
        (𝓝 ((p.1 : ℂ) + p.2 * Complex.I)) := continuousAt_snd
      filter_upwards [h2.eventually hg] with y hy
      exact ContMDiffAt.comp (g := fun z => κ.symm (e (L z))) (f := fun y : ℝ × ℂ => y.2) y hy
        contMDiffAt_snd) (by simp only [hL0]) (by
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) κ (κ.symm (e (L ((p.1 : ℂ) + p.2 * Complex.I)))) :=
        (hκ.smooth _ (κ.map_target (by rw [hL0]; exact hp))).mdifferentiableAt (by simp)
      have h2 := hg.self_of_nhds.mdifferentiableAt (by simp)
      have h3 := mfderiv_comp ((p.1 : ℂ) + p.2 * Complex.I) (g := κ) (f := fun z => κ.symm (e (L z))) h1 h2
      have h4 : (κ ∘ fun z => κ.symm (e (L z))) =ᶠ[𝓝 ((p.1 : ℂ) + p.2 * Complex.I)] fun z => e (L z) := by
        have h1 : ContinuousAt (fun z => e (L z)) ((p.1 : ℂ) + p.2 * Complex.I) :=
          (he.continuous.comp L.continuous).continuousAt
        filter_upwards [h1.eventually (κ.open_target.mem_nhds (show e (L _) ∈ _ by rw [hL0]; exact hp))] with z hz
        exact κ.right_inv hz
      rw [h4.mfderiv_eq, mfderiv_eq_fderiv] at h3
      have h5 : fderiv ℝ (fun z => e (L z)) ((p.1 : ℂ) + p.2 * Complex.I) = (fderiv ℝ e p).comp L := by
        have := fderiv_comp ((p.1 : ℂ) + p.2 * Complex.I) (g := e) (f := L)
          ((he.differentiable (by simp)) _) L.differentiableAt
        rw [hL0, L.fderiv] at this; exact this
      have h6 : Function.Injective (fderiv ℝ (fun z => e (L z)) ((p.1 : ℂ) + p.2 * Complex.I)) := by
        rw [h5]; exact hinj.comp hLi
      intro v w hvw
      refine h6 ?_
      have d1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h3
      have d2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h3
      exact d1.trans ((congrArg _ hvw).trans d2.symm))
    (Φ := fun w : (ℝ × ℂ) × E => w.2) (Eventually.of_forall fun w => contMDiffAt_snd)
  exact surfScAt_iff_scAt.1 k

end Local

/-! ## 2. The blocks -/

variable {A : HolAtlas (E := E) S u}

/-- The value of a section at a nodal point, in the chart of `Q`. -/
def nodeVal (A : HolAtlas (E := E) S u) (η : Section E S) (x : nodalPts S) : E := rd (A.neckQ x) (u x.1) (η x.1)

section Blocks

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hF : ∀ y ∉ nodalPts S, SecScAt u δ h0 hmono η x₀ y)

include hu hF

/-- **The blocks on the discs are sc-smooth.** -/
theorem exists_isScCyl_discRead (i : A.ι) : ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧
    IsScCyl δ h0 hmono 3 N fun x p => discCut p • secRead u (A.discQ i) (η x) (A.discPt i p) := by
  refine exists_isScCyl_of_scFormAt isCompact_closedDisc closedDisc_sub (fun p hp => ?_) contDiff_discCut
    fun p hp => discCut_eq_zero hp
  have ht : stripDisc p ∈ (A.disc i).target := A.disc_target i (mem_closedBall_zero_iff.2
    (norm_stripDisc_le_two (by have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp; linarith)))
  have hsrc := (A.disc i).map_target ht
  have hd : fderiv ℝ stripDisc p = (4 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I) := by
    have e : stripDisc = fun p : ℝ × ℝ => ((4 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I)) p + -2 * Complex.I :=
      funext fun p => by simp [stripDisc]; ring
    rw [e, fderiv_add_const, ContinuousLinearMap.fderiv]
  refine (SecScAt.scAt_param hu (A.disc_hol i) (A.discQ_mem i) contDiff_stripDisc ht ?_
    (A.disc_image i _ hsrc) (hF _ fun hn => (A.disc_avoid i).le_bot ⟨hsrc, hn⟩)).scFormAt
  rw [hd]
  intro v w hvw
  have h1 := congrArg Complex.re hvw
  have h2 := congrArg Complex.im hvw
  simp at h1 h2
  exact Prod.ext h1 h2

/-- **The blocks on a compact part of a neck are sc-smooth**, also after the subtraction of a constant which depends
sc-smoothly on `x`. -/
theorem exists_isScCyl_neckRead_compact (hS : A.IsSeparated) (x : nodalPts S) {a c : ℝ} (ha : 0 ≤ a) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbs : ∀ s, s ∉ Icc a c → b s = 0) {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N')
    {θ : X 0 → E} (hθ : IsScSmooth (F := ScBanach.const E) N' θ) :
    ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ IsScCyl δ h0 hmono 3 N fun y p => b p.1 • (A.nv (η y) x p - θ y) := by
  refine exists_isScCyl_of_periodic (F := fun y p => A.nv (η y) x p - θ y)
    (fun y s t => by simp only [nv_periodic]) (fun p hp => ?_) hb hbs
  have h1 : 0 ≤ p.1 := ha.trans hp.1
  have ht := A.mem_neck_target (x := x) h1
  have k := SecScAt.scAt_param hu (A.neck_hol x) (A.neckQ_mem x) contDiff_polarCoord ht (by
    rw [(areaP_hasFDerivAt_expPolar p).fderiv]
    intro v w hvw
    have h2 : areaPLin v = areaPLin w := mul_left_cancel₀ (expPolar_ne_zero p) hvw
    rw [areaPLin_apply, areaPLin_apply] at h2
    have h3 : ((v.1 : ℂ) + v.2 * Complex.I) = w.1 + w.2 * Complex.I :=
      mul_left_cancel₀ neg_two_pi_ne_zero (by linear_combination h2)
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp at h4 h5
    exact Prod.ext h4 h5) (A.neck_image x _ ((A.neck x).map_target ht)) (hF _ (A.neckPt_off hS h1))
  exact (k.smooth hN' hx₀ hθ (Φ := fun w : (E × ℂ) × E => w.2 - w.1.1)
    (Eventually.of_forall fun w => (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)).contDiffAt)).scFormAt

end Blocks

/-! ## 3. The space of the sections -/

namespace IsCentre

variable (h : IsCentre A δ)

/-- **A family of sections with sc-smooth blocks** is a sc-smooth map into `H^{3+n,δ_n}_c(S, u^*TQ)`. -/
theorem exists_isScSmooth_of_blocks {N : Set (X 0)} (hN : IsOpen N) (hc : ∀ x ∈ N, IsContSection u (η x))
    (hm : ∀ x ∈ N, IsMatchingSection S (η x))
    (hd : ∀ i, IsScCyl δ h.pos.le h.mono 3 N fun x p => discCut p • secRead u (A.discQ i) (η x) (A.discPt i p))
    (hk : ∀ y, IsScSmooth (F := ScBanach.const E) N fun x => nodeVal A (η x) y)
    (hn : ∀ y, IsScCyl δ h.pos.le h.mono 3 N fun x p =>
      Real.smoothTransition p.1 • (A.nv (η x) y p - nodeVal A (η x) y)) :
    ∃ r : X 0 → h.sections 0, IsScSmooth N r ∧ ∀ x ∈ N, h.sec (r x) = η x := by
  classical
  have hdom := isScDomain_open hN
  choose rd' hrd hrdv using fun (ik : A.ι × Fin (finrank ℝ E)) => hd ik.1 (crdL ik.2)
  choose rn hrn hrnv using fun (xk : nodalPts S × Fin (finrank ℝ E)) => hn xk.1 (crdL xk.2)
  have hrc : ∀ xk : nodalPts S × Fin (finrank ℝ E), IsScSmooth (F := ScBanach.const ℝ) N
      fun x => crdL xk.2 (nodeVal A (η x) xk.1) := fun xk => isScSmooth_clm_comp hdom (crdL xk.2) (hk xk.1)
  let v : X 0 → (A.blocks δ h.pos.le h.mono) 0 := fun x =>
    (fun ik => rd' ik x, fun xk => (crdL xk.2 (nodeVal A (η x) xk.1), rn xk x))
  have hv : IsScSmooth N v := by
    have h1 := gwIsoFib_isScSmooth_pi (F := fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h.pos.le h.mono) hdom hrd
    have h2 := gwIsoFib_isScSmooth_pi (F := fun _ : nodalPts S × Fin (finrank ℝ E) => Neck.scCylC δ h.pos.le h.mono)
      hdom fun xk => (hrc xk).scPair hdom (hrn xk)
    exact h1.scPair hdom h2
  have hrep : ∀ x ∈ N, HolAtlas.IsRep (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) (η x) (v x) := fun x hx =>
    by
    refine ⟨fun i k => (hrdv (i, k) x hx).trans (Eventually.of_forall fun p => ?_), fun y k => ⟨rfl,
      (hrnv (y, k) x hx).trans (Eventually.of_forall fun p => ?_)⟩⟩
    · exact map_smul (crdL k) _ _
    · exact (map_smul (crdL k) _ _).trans (congrArg (_ * ·) (map_sub (crdL k) _ _))
  have hmem : ∀ x ∈ N, v x ∈ A.sectionSpace δ h.pos.le h.mono := fun x hx =>
    (mem_sectionSpace h.smooth.continuous).2 ⟨η x, hc x hx, hm x hx, hrep x hx⟩
  have hA : (A.blocks δ h.pos.le h.mono).IsScSubspace (A.sectionSpace δ h.pos.le h.mono) :=
    sectionsDense h.sep h.regular h.lt h.pos.le h.mono
  refine ⟨scCod hA v, isScSmooth_scCod hA hN hv hmem, fun x hx => ?_⟩
  refine toSec_eq (A := A) (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous (hc x hx) ?_
  have e : (scCod hA v x).1 = v x := scCod_val hA (hmem x hx)
  exact e ▸ hrep x hx

/-- **A family of sections is a sc-smooth map into `H^{3+n,δ_n}_c(S, u^*TQ)` near `x₀`** if it is sc-smooth near the
points of `S` which are not nodal, if the values at the nodal points are sc-smooth and if for large `T` the readings
`1_{s ≥ T} (η(x)(s, t) - η(x)(∞))` in the necks are sc-smooth. -/
theorem exists_isScSmooth_of_local {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N)
    (hc : ∀ x ∈ N, IsContSection u (η x)) (hm : ∀ x ∈ N, IsMatchingSection S (η x))
    (hF : ∀ y ∉ nodalPts S, SecScAt u δ h.pos.le h.mono η x₀ y)
    (hk : ∀ y, IsScSmooth (F := ScBanach.const E) N fun x => nodeVal A (η x) y)
    (hn : ∀ y, ∃ T : ℝ, 1 ≤ T ∧ IsScCyl δ h.pos.le h.mono 3 N fun x p =>
      Real.smoothTransition (p.1 - T) • (A.nv (η x) y p - nodeVal A (η x) y)) :
    ∃ (N₁ : Set (X 0)) (r : X 0 → h.sections 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ N ∧ IsScSmooth N₁ r ∧
      ∀ x ∈ N₁, h.sec (r x) = η x := by
  classical
  choose Nd hNd hxd hd using fun i => exists_isScCyl_discRead (A := A) h.smooth hF i
  have key : ∀ y : nodalPts S, ∃ N' : Set (X 0), IsOpen N' ∧ x₀ ∈ N' ∧ N' ⊆ N ∧ IsScCyl δ h.pos.le h.mono 3 N'
      fun x p => Real.smoothTransition p.1 • (A.nv (η x) y p - nodeVal A (η x) y) := fun y => by
    obtain ⟨T, hT1, h1⟩ := hn y
    obtain ⟨N₂, hN₂, hx₂, h2⟩ := exists_isScCyl_neckRead_compact (A := A) h.smooth hF h.sep y
      (a := 0) (c := T + 1) le_rfl (b := fun s => Real.smoothTransition s * (1 - Real.smoothTransition (s - T)))
      (Real.smoothTransition.contDiff.mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))) (fun s hs => by
        rcases not_and_or.1 hs with h | h
        · rw [Real.smoothTransition.zero_of_nonpos (not_le.1 h).le, zero_mul]
        · rw [Real.smoothTransition.one_of_one_le (x := s - T) (by linarith [not_le.1 h]), sub_self, mul_zero])
      hN hx₀ (hk y)
    have hdm := isScDomain_open (X := X) (hN.inter hN₂)
    refine ⟨N ∩ N₂, hN.inter hN₂, ⟨hx₀, hx₂⟩, inter_subset_left, ((h2.restrict hdm inter_subset_right).add hdm
      (h1.restrict hdm inter_subset_left)).congr fun z _ => funext fun p => ?_⟩
    rw [← add_smul]
    congr 1
    rcases le_or_gt p.1 T with hp | hp
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp)]; ring
    · rw [Real.smoothTransition.one_of_one_le (hT1.trans hp.le)]; ring
  choose Nn hNn hxn hsub hn' using key
  set N₁ : Set (X 0) := N ∩ ((⋂ i, Nd i) ∩ ⋂ y, Nn y) with hN₁
  have ho : IsOpen N₁ := hN.inter ((isOpen_iInter_of_finite hNd).inter (isOpen_iInter_of_finite hNn))
  have hdm := isScDomain_open (X := X) ho
  have s1 : N₁ ⊆ N := inter_subset_left
  obtain ⟨r, hr, hr'⟩ := exists_isScSmooth_of_blocks h ho (fun x hx => hc x (s1 hx)) (fun x hx => hm x (s1 hx))
    (fun i => (hd i).restrict hdm fun x hx => mem_iInter.1 hx.2.1 i) (fun y => IsScSmooth.of_subset hdm s1 (hk y))
    fun y => (hn' y).restrict hdm fun x hx => mem_iInter.1 hx.2.2 y
  exact ⟨N₁, r, ho, ⟨hx₀, mem_iInter.2 hxd, mem_iInter.2 hxn⟩, s1, hr, hr'⟩

end IsCentre

/-! ## 4. The projection `π_a` onto the splicing core -/

/-- The projections of a splicing on an invariant subspace, applied to sc-smooth families. -/
lemma Insertion.exists_isScSmooth_projOn {P B : ScBanach} {S' : ScSplicing (ScBanach.const ℂ) P univ} {N₀ : Type}
    [Fintype N₀] (I : Insertion S' B N₀) {A' : Submodule ℝ (B 0)} (hA : B.IsScSubspace A') {r : ℝ} (hr : r ≤ 1 / 2)
    (hinv : ∀ a : N₀ → ℂ, ‖a‖ < r → ∀ v ∈ A', I.proj a v ∈ A') {N : Set (X 0)} (hN : IsScDomain X N)
    {a : X 0 → N₀ → ℂ} (ha : IsScSmooth (F := ScBanach.const (N₀ → ℂ)) N a) (ha' : ∀ x ∈ N, ‖a x‖ < r)
    {w₁ : X 0 → (B.ofSubspace hA) 0} (hw₁ : IsScSmooth N w₁) :
    ∃ w : X 0 → (B.ofSubspace hA) 0, IsScSmooth N w ∧ ∀ x ∈ N, (w x).1 = I.proj (a x) (w₁ x).1 :=
  by
  let g : X 0 → (parDom (N₀ → ℂ) (B.ofSubspace hA)) 0 := fun x => (a x, w₁ x)
  have hg : IsScSmooth N g := ha.scPair hN hw₁
  have hm : MapsTo g N (parU (N₀ → ℂ) (B.ofSubspace hA) r) := fun x hx => ha' x hx
  have h1 : IsScSmooth (parU (N₀ → ℂ) (B.ofSubspace hA) r)
      fun p : (parDom (N₀ → ℂ) (B.ofSubspace hA)) 0 => I.projOn hA hinv p.1 p.2 := I.isScSmooth_projOn hA hr hinv
  have h2 := IsScSmooth.comp hN isScDomain_parU h1 hg hm
  exact ⟨_, h2, fun x hx => I.projOn_val hA hinv (ha' x hx) (w₁ x)⟩

namespace GoodData

variable {om : SymplecticForm E Q} {α : StableMap om m 3 (δ 0)} (D : GoodData α) (o : NodeOrder α.dom) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

include o hβ in
/-- **`π_{a(x)} η(x)` is a sc-smooth map into `E_u`**, if `η(x)` is one into the space of all sections and
`η(x)(z) ∈ H_{u(z)}` for `z ∈ Σ`. -/
theorem exists_isScSmooth_projSec {N : Set (X 0)} (hN : IsOpen N) {a : X 0 → α.dom.nodes → ℂ}
    (ha : IsScSmooth (F := ScBanach.const (α.dom.nodes → ℂ)) N a)
    (ha' : ∀ x ∈ N, ‖a x‖ < HolAtlas.neckRadius D.σ) {r : X 0 → D.centre.sections 0} (hr : IsScSmooth N r)
    (ht : ∀ x ∈ N, ∀ z ∈ D.stabSet, (D.centre.sec (r x) z : E) ∈ D.T.tangent (α.u z) (α.u z)) :
    ∃ w : X 0 → D.Eu 0, IsScSmooth N w ∧
      ∀ x ∈ N, D.sec (w x) = HolAtlas.projSec D.A β (a x) (D.centre.sec (r x)) := by
  have hd := isScDomain_open hN
  have hA : (D.A.blocks δ D.centre.pos.le D.centre.mono).IsScSubspace
      (D.A.sectionSpace δ D.centre.pos.le D.centre.mono) :=
    sectionsDense D.centre.sep D.centre.regular D.centre.lt D.centre.pos.le D.centre.mono
  let v : X 0 → (D.A.blocks δ D.centre.pos.le D.centre.mono) 0 := fun x => (r x).1
  have hv : IsScSmooth N v :=
    IsScSmooth.comp hd (isScDomain_univ _) ((p1ncbIncl hA).isScSmooth (isScDomain_univ _)) hr (mapsTo_univ _ _)
  have hmem : ∀ x ∈ N, v x ∈ D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr := fun x hx =>
    (mem_constraintSpace α.continuous D.constr).2 ⟨D.centre.sec (r x), D.centre.isContSection_sec _,
      D.centre.isMatching_sec _, D.centre.isRep_sec _, (D.constr_iff _).2 (ht x hx)⟩
  let w₁ : X 0 → D.Eu 0 := scCod D.constr_dense v
  have hw₁ : IsScSmooth N w₁ := isScSmooth_scCod D.constr_dense hN hv hmem
  have hinv := constraintSpace_invariant (o := o) (hβ := hβ) (hδ := D.centre.pos) α.continuous α.matching D.deep
    D.constr_pt_mem (h0 := D.centre.pos.le) (hmono := D.centre.mono)
  have hw : ∃ w : X 0 → D.Eu 0, IsScSmooth N w ∧ ∀ x ∈ N, (w x).1 =
      D.A.splicingProj δ D.centre.pos.le D.centre.mono o hβ D.centre.pos (a x) (w₁ x).1 := by
    exact Insertion.exists_isScSmooth_projOn (D.A.sectionInsertion δ D.centre.pos.le D.centre.mono o hβ D.centre.pos)
      D.constr_dense (neckRadius_le D.σ) hinv hd ha ha' hw₁
  obtain ⟨w, hw, e⟩ := hw
  refine ⟨w, hw, fun x hx => ?_⟩
  have hs := smallFor_of_lt (ha' x hx)
  have h1 := isRep_projSec D.deep hs hβ (o := o) (hδ := D.centre.pos) α.continuous α.matching
    (D.centre.isContSection_sec (r x)) (D.centre.isMatching_sec (r x)) (D.centre.isRep_sec (r x))
  refine (IsRep.section_unique α.continuous (isContSection_projSec D.deep hs hβ
    α.continuous (D.centre.isContSection_sec (r x))) (D.isContSection_sec (w x)) h1 ?_).symm
  have e1 : (w₁ x).1 = (r x).1 := scCod_val D.constr_dense (hmem x hx)
  rw [← e1, ← e x hx]
  exact D.isRep_sec (w x)

end GoodData

end GWMemoir.General
