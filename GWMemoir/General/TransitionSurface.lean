import GWMemoir.General.TransitionZeros

/-!
# Families of maps of a surface which are sc-smooth near a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13.  For a
surface `S` and a manifold `Q`, a family `F(x) : S → Q` is *sc-smooth near `(x₀, y₀)`*, `SurfScAt F x₀ y₀`, if its
reading in charts of `S` at `y₀` and of `Q` at `F(x₀)(y₀)` is.

* **`SurfScAt.comp`**: the family `Φ(θ(x), y, F(x)(G(θ(x), y)))` with `G(θ, ·)` a smooth family of local
  diffeomorphisms and `Φ` smooth; this contains the independence of the charts;
* `surfScAt_iff_scAt`: for maps of `ℂ` into a vector space it is `ScAt`;
* `SurfScAt.eventually`, `SurfScAt.congr`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [hA : Fact (Module.finrank ℝ A = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S]
  {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [hA₁ : Fact (Module.finrank ℝ A₁ = 2)]
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace A₁ S₁] [IsManifold 𝓘(ℝ, A₁) ∞ S₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {Q₁ : Type*} [TopologicalSpace Q₁] [ChartedSpace E₁ Q₁] [IsManifold 𝓘(ℝ, E₁) ∞ Q₁]

/-! ## 1. Complex coordinates -/

variable (A) in
/-- A linear isomorphism of the model space with `ℂ`. -/
def planeC : A ≃L[ℝ] ℂ :=
  haveI : FiniteDimensional ℝ A := Module.finite_of_finrank_eq_succ (n := 1) hA.out
  ContinuousLinearEquiv.ofFinrankEq (hA.out.trans Complex.finrank_real_complex.symm)

/-- The coordinate at `y₀` with values in `ℂ`. -/
def toPlane (y₀ y : S) : ℂ := planeC A (extChartAt 𝓘(ℝ, A) y₀ y)

/-- The inverse coordinate. -/
def ofPlane (y₀ : S) (z : ℂ) : S := (extChartAt 𝓘(ℝ, A) y₀).symm ((planeC A).symm z)

lemma ofPlane_toPlane {y₀ y : S} (hy : y ∈ (extChartAt 𝓘(ℝ, A) y₀).source) : ofPlane (A := A) y₀ (toPlane (A := A) y₀ y) = y := by
  rw [ofPlane, toPlane, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt 𝓘(ℝ, A) y₀).left_inv hy

lemma ofPlane_toPlane_self (y₀ : S) : ofPlane (A := A) y₀ (toPlane (A := A) y₀ y₀) = y₀ := ofPlane_toPlane (mem_extChartAt_source y₀)

lemma eventually_toPlane_ofPlane (y₀ : S) : ∀ᶠ z in 𝓝 (toPlane (A := A) y₀ y₀),
    toPlane (A := A) y₀ (ofPlane (A := A) y₀ z) = z := by
  have h : ∀ᶠ w in 𝓝 ((planeC A).symm (toPlane (A := A) y₀ y₀)), w ∈ (extChartAt 𝓘(ℝ, A) y₀).target := by
    rw [toPlane, ContinuousLinearEquiv.symm_apply_apply]
    exact extChartAt_target_mem_nhds y₀
  filter_upwards [(planeC A).symm.continuous.continuousAt.eventually h] with z hz
  rw [toPlane, ofPlane, (extChartAt 𝓘(ℝ, A) y₀).right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

lemma contMDiffAt_toPlane (y₀ : S) : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ (toPlane (A := A) y₀) y := by
  filter_upwards [(chartAt A y₀).open_source.mem_nhds (mem_chart_source A y₀)] with y hy
  exact (planeC A).contDiff.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)

lemma contMDiffAt_ofPlane (y₀ : S) : ∀ᶠ z in 𝓝 (toPlane (A := A) y₀ y₀),
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A) ∞ (ofPlane (A := A) y₀) z := by
  have h : ∀ᶠ w in 𝓝 ((planeC A).symm (toPlane (A := A) y₀ y₀)), w ∈ (extChartAt 𝓘(ℝ, A) y₀).target := by
    rw [toPlane, ContinuousLinearEquiv.symm_apply_apply]
    exact extChartAt_target_mem_nhds y₀
  have h2 := h.eventually_nhds
  filter_upwards [(planeC A).symm.continuous.continuousAt.eventually h2] with z hz
  exact ((contMDiffOn_extChartAt_symm y₀).contMDiffAt hz).comp z
    (planeC A).symm.contDiff.contMDiff.contMDiffAt

lemma tendsto_ofPlane (y₀ : S) : Tendsto (ofPlane (A := A) y₀) (𝓝 (toPlane (A := A) y₀ y₀)) (𝓝 y₀) := by
  have h := (contMDiffAt_ofPlane (A := A) y₀).self_of_nhds.continuousAt
  rwa [ContinuousAt, ofPlane_toPlane_self] at h

lemma continuousAt_toPlane (y₀ : S) : ContinuousAt (toPlane (A := A) y₀) y₀ :=
  (contMDiffAt_toPlane (A := A) y₀).self_of_nhds.continuousAt

lemma injective_mfderiv_toPlane (y₀ : S) :
    Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀) y₀) := by
  have h1 := (contMDiffAt_toPlane (A := A) y₀).self_of_nhds.mdifferentiableAt (by simp)
  have h2 := (contMDiffAt_ofPlane (A := A) y₀).self_of_nhds.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp_of_eq (x := y₀) h2 h1 rfl
  have h4 : ofPlane (A := A) y₀ ∘ toPlane (A := A) y₀ =ᶠ[𝓝 y₀] id := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, A)) y₀] with y hy using ofPlane_toPlane hy
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  refine Function.LeftInverse.injective
    (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (ofPlane (A := A) y₀) (toPlane (A := A) y₀ y₀)) fun v => ?_
  exact (congrArg (fun L => L v) h3).symm

lemma injective_mfderiv_ofPlane (y₀ : S) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (ofPlane (A := A) y₀) (toPlane (A := A) y₀ y₀)) := by
  have h1 := (contMDiffAt_toPlane (A := A) y₀).self_of_nhds.mdifferentiableAt (by simp)
  have h2 := (contMDiffAt_ofPlane (A := A) y₀).self_of_nhds.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp_of_eq (x := toPlane (A := A) y₀ y₀) h1 h2 (ofPlane_toPlane_self y₀)
  have h4 : toPlane (A := A) y₀ ∘ ofPlane (A := A) y₀ =ᶠ[𝓝 (toPlane (A := A) y₀ y₀)] id := eventually_toPlane_ofPlane y₀
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro v w hvw
  have h5 := congrArg (fun L => L v) h3
  have h6 := congrArg (fun L => L w) h3
  refine h5.trans (Eq.trans ?_ h6.symm)
  change (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀) _) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (ofPlane (A := A) y₀) _ v) =
    (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀) _) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (ofPlane (A := A) y₀) _ w)
  exact congrArg _ hvw

/-! ## 2. Families near a point of a surface -/

section Defs

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X : ScBanach}

/-- **The family `F(x) : S → Q` is sc-smooth near `(x₀, y₀)`.** -/
def SurfScAt (F : X 0 → S → Q) (x₀ : X 0) (y₀ : S) : Prop :=
  ContinuousAt (fun y : X 0 × S => F y.1 y.2) (x₀, y₀) ∧
    ScAt δ h0 hmono (fun x z => extChartAt 𝓘(ℝ, E) (F x₀ y₀) (F x (ofPlane (A := A) y₀ z))) x₀
      (toPlane (A := A) y₀ y₀)

end Defs

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : X 0 → S → Q} {x₀ : X 0} {y₀ : S}

lemma tendsto_pair_ofPlane {T : Type*} [TopologicalSpace T] (p₀ : T) (y₁ : S₁) :
    Tendsto (fun w : T × ℂ => ((w.1, ofPlane (A := A₁) y₁ w.2) : T × S₁)) (𝓝 (p₀, toPlane (A := A₁) y₁ y₁))
      (𝓝 (p₀, y₁)) := by
  rw [nhds_prod_eq, nhds_prod_eq]
  exact tendsto_fst.prodMk ((tendsto_ofPlane y₁).comp tendsto_snd)

lemma contMDiffAt_pair_ofPlane (p₀ : P) (y₁ : S₁) :
    ∀ᶠ w : P × ℂ in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁), ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) ∞
      (fun w : P × ℂ => ((w.1, ofPlane (A := A₁) y₁ w.2) : P × S₁)) w := by
  have h1 : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, toPlane (A := A₁) y₁ y₁)) (𝓝 (toPlane (A := A₁) y₁ y₁)) :=
    continuousAt_snd
  filter_upwards [h1.eventually (contMDiffAt_ofPlane (A := A₁) y₁)] with w hw
  exact (contDiff_fst.contMDiff.contMDiffAt (x := w)).prodMk
    (ContMDiffAt.comp (g := ofPlane (A := A₁) y₁) (f := fun w : P × ℂ => w.2) w hw
      contDiff_snd.contMDiff.contMDiffAt)

/-- The reading of a smooth family of maps between surfaces. -/
private lemma contDiffAt_readSource {G : P × S₁ → S} {p₀ : P} {y₀ : S} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (p₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y)
    (hG0 : G (p₀, y₁) = y₀) :
    ∀ᶠ w in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁), ContDiffAt ℝ ∞
      (fun w : P × ℂ => toPlane (A := A) y₀ (G (w.1, ofPlane (A := A₁) y₁ w.2))) w := by
  have hGt : Tendsto G (𝓝 (p₀, y₁)) (𝓝 y₀) := by
    have := hG.self_of_nhds.continuousAt
    rwa [ContinuousAt, hG0] at this
  have hι := tendsto_pair_ofPlane (A₁ := A₁) p₀ y₁
  filter_upwards [hι.eventually hG, contMDiffAt_pair_ofPlane (A₁ := A₁) p₀ y₁,
    (hGt.comp hι).eventually (contMDiffAt_toPlane (A := A) y₀)] with w h1 h2 h3
  have h4 : ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, A) ∞ (G ∘ fun w : P × ℂ => (w.1, ofPlane (A := A₁) y₁ w.2)) w :=
    ContMDiffAt.comp (g := G) (f := fun w : P × ℂ => ((w.1, ofPlane (A := A₁) y₁ w.2) : P × S₁)) w h1 h2
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := toPlane (A := A) y₀)
    (f := G ∘ fun w : P × ℂ => (w.1, ofPlane (A := A₁) y₁ w.2)) w h3 h4)

private lemma injective_readSource {g : S₁ → S} {y₀ : S} {y₁ : S₁}
    (h2 : MDifferentiableAt 𝓘(ℝ, A₁) 𝓘(ℝ, A) g y₁) (hG0 : g y₁ = y₀)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) g y₁)) :
    Function.Injective (fderiv ℝ (fun z => toPlane (A := A) y₀ (g (ofPlane (A := A₁) y₁ z)))
      (toPlane (A := A₁) y₁ y₁)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A₁) (ofPlane (A := A₁) y₁) (toPlane (A := A₁) y₁ y₁) :=
    (contMDiffAt_ofPlane (A := A₁) y₁).self_of_nhds.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀) y₀ :=
    (contMDiffAt_toPlane (A := A) y₀).self_of_nhds.mdifferentiableAt (by simp)
  have h5 := mfderiv_comp_of_eq (x := toPlane (A := A₁) y₁ y₁) h2 h1 (ofPlane_toPlane_self y₁)
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (g ∘ ofPlane (A := A₁) y₁) (toPlane (A := A₁) y₁ y₁) :=
    MDifferentiableAt.comp_of_eq (x := toPlane (A := A₁) y₁ y₁) h2 h1 (ofPlane_toPlane_self y₁)
  have h7 := mfderiv_comp_of_eq (x := toPlane (A := A₁) y₁ y₁) h4 h6 (by
    change g (ofPlane (A := A₁) y₁ (toPlane (A := A₁) y₁ y₁)) = y₀
    rw [ofPlane_toPlane_self, hG0])
  have i1 : Function.Injective (mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) g
      (ofPlane (A := A₁) y₁ (toPlane (A := A₁) y₁ y₁))) := by
    rw [ofPlane_toPlane_self]; exact hinj
  have i2 : Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀)
      ((g ∘ ofPlane (A := A₁) y₁) (toPlane (A := A₁) y₁ y₁))) := by
    have e : (g ∘ ofPlane (A := A₁) y₁) (toPlane (A := A₁) y₁ y₁) = y₀ := by
      rw [Function.comp_apply, ofPlane_toPlane_self, hG0]
    rw [e]; exact injective_mfderiv_toPlane y₀
  have h9 : fderiv ℝ (fun z => toPlane (A := A) y₀ (g (ofPlane (A := A₁) y₁ z))) (toPlane (A := A₁) y₁ y₁) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀ ∘ (g ∘ ofPlane (A := A₁) y₁))
        (toPlane (A := A₁) y₁ y₁) := mfderiv_eq_fderiv.symm
  rw [h5] at h7
  have h10 := h9.trans h7
  intro v w hvw
  have e1 := fun v : ℂ => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h10
  exact injective_mfderiv_ofPlane (A := A₁) y₁ (i1 (i2 ((e1 v).symm.trans (hvw.trans (e1 w)))))

lemma contMDiffAt_extSymm (q₀ : Q) : ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E) q₀ q₀),
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q₀).symm v := by
  filter_upwards [eventually_mem_nhds_iff.2 (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q₀)] with v hv
    using (contMDiffOn_extChartAt_symm q₀).contMDiffAt hv

lemma tendsto_extSymm (q₀ : Q) :
    Tendsto (extChartAt 𝓘(ℝ, E) q₀).symm (𝓝 (extChartAt 𝓘(ℝ, E) q₀ q₀)) (𝓝 q₀) := by
  have := (contMDiffAt_extSymm (E := E) q₀).self_of_nhds.continuousAt
  rwa [ContinuousAt, extChartAt_to_inv] at this

/-- The reading of the smooth map `Φ`. -/
private lemma contDiffAt_readTarget {Φ : (P × S₁) × Q → Q₁} {p₀ : P} {y₁ : S₁} {q₀ : Q}
    (hΦ : ∀ᶠ y in 𝓝 ((p₀, y₁), q₀),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A₁)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E₁) ∞ Φ y) :
    ∀ᶠ w in 𝓝 ((p₀, toPlane (A := A₁) y₁ y₁), extChartAt 𝓘(ℝ, E) q₀ q₀), ContDiffAt ℝ ∞
      (fun w : (P × ℂ) × E => extChartAt 𝓘(ℝ, E₁) (Φ ((p₀, y₁), q₀))
        (Φ ((w.1.1, ofPlane (A := A₁) y₁ w.1.2), (extChartAt 𝓘(ℝ, E) q₀).symm w.2))) w := by
  let κ : (P × ℂ) × E → (P × S₁) × Q := fun w =>
    ((w.1.1, ofPlane (A := A₁) y₁ w.1.2), (extChartAt 𝓘(ℝ, E) q₀).symm w.2)
  have f1 : Tendsto (fun w : (P × ℂ) × E => w.1) (𝓝 ((p₀, toPlane (A := A₁) y₁ y₁), extChartAt 𝓘(ℝ, E) q₀ q₀))
    (𝓝 (p₀, toPlane (A := A₁) y₁ y₁)) := continuousAt_fst
  have f2 : Tendsto (fun w : (P × ℂ) × E => w.2) (𝓝 ((p₀, toPlane (A := A₁) y₁ y₁), extChartAt 𝓘(ℝ, E) q₀ q₀))
    (𝓝 (extChartAt 𝓘(ℝ, E) q₀ q₀)) := continuousAt_snd
  have hκ : Tendsto κ (𝓝 ((p₀, toPlane (A := A₁) y₁ y₁), extChartAt 𝓘(ℝ, E) q₀ q₀)) (𝓝 ((p₀, y₁), q₀)) := by
    rw [nhds_prod_eq (x := (p₀, y₁))]
    exact ((tendsto_pair_ofPlane (A₁ := A₁) p₀ y₁).comp f1).prodMk ((tendsto_extSymm q₀).comp f2)
  have hΦt : Tendsto Φ (𝓝 ((p₀, y₁), q₀)) (𝓝 (Φ ((p₀, y₁), q₀))) := hΦ.self_of_nhds.continuousAt
  filter_upwards [hκ.eventually hΦ, f1.eventually (contMDiffAt_pair_ofPlane (A₁ := A₁) p₀ y₁),
    f2.eventually (contMDiffAt_extSymm (E := E) q₀), (hΦt.comp hκ).eventually
      ((chartAt E₁ (Φ ((p₀, y₁), q₀))).open_source.mem_nhds (mem_chart_source E₁ _))] with w h1 h2 h3 h4
  have a1 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × E) (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) ∞
      ((fun w : P × ℂ => ((w.1, ofPlane (A := A₁) y₁ w.2) : P × S₁)) ∘ fun w : (P × ℂ) × E => w.1) w :=
    ContMDiffAt.comp w h2 contDiff_fst.contMDiff.contMDiffAt
  have a2 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × E) 𝓘(ℝ, E) ∞
      ((extChartAt 𝓘(ℝ, E) q₀).symm ∘ fun w : (P × ℂ) × E => w.2) w :=
    ContMDiffAt.comp w h3 contDiff_snd.contMDiff.contMDiffAt
  have h5 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × E) ((𝓘(ℝ, P).prod 𝓘(ℝ, A₁)).prod 𝓘(ℝ, E)) ∞ κ w := a1.prodMk a2
  have h6 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × E) 𝓘(ℝ, E₁) ∞ (Φ ∘ κ) w := ContMDiffAt.comp w h1 h5
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E₁) (Φ ((p₀, y₁), q₀)))
    (f := Φ ∘ κ) w (contMDiffAt_extChartAt' h4) h6)

/-- **Composition with a smooth family of local diffeomorphisms and with a smooth map.** -/
theorem SurfScAt.comp (hF : SurfScAt (A := A) (E := E) δ h0 hmono F x₀ y₀) {N' : Set (X 0)}
    (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ)
    {G : P × S₁ → S} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (θ x₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y)
    (hG0 : G (θ x₀, y₁) = y₀)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y => G (θ x₀, y)) y₁))
    {Φ : (P × S₁) × Q → Q₁}
    (hΦ : ∀ᶠ y in 𝓝 ((θ x₀, y₁), F x₀ y₀),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A₁)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E₁) ∞ Φ y) :
    SurfScAt (A := A₁) (E := E₁) δ h0 hmono
      (fun x y => Φ ((θ x, y), F x (G (θ x, y)))) x₀ y₁ := by
  subst hG0
  obtain ⟨hFc, hFs⟩ := hF
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)
  have hpc : ContinuousAt (fun y : X 0 × S₁ => ((θ y.1, y.2) : P × S₁)) (x₀, y₁) :=
    (hθc.comp (x := (x₀, y₁)) continuousAt_fst).prodMk continuousAt_snd
  have hGc : ContinuousAt (fun y : X 0 × S₁ => G (θ y.1, y.2)) (x₀, y₁) :=
    ContinuousAt.comp (g := G) (f := fun y : X 0 × S₁ => ((θ y.1, y.2) : P × S₁))
      hG.self_of_nhds.continuousAt hpc
  have hFG : ContinuousAt (fun y : X 0 × S₁ => F y.1 (G (θ y.1, y.2))) (x₀, y₁) :=
    ContinuousAt.comp (g := fun y : X 0 × S => F y.1 y.2)
      (f := fun y : X 0 × S₁ => ((y.1, G (θ y.1, y.2)) : X 0 × S)) hFc (continuousAt_fst.prodMk hGc)
  have hΦc : ContinuousAt (fun y : X 0 × S₁ => Φ ((θ y.1, y.2), F y.1 (G (θ y.1, y.2)))) (x₀, y₁) :=
    ContinuousAt.comp (g := Φ)
      (f := fun y : X 0 × S₁ => (((θ y.1, y.2), F y.1 (G (θ y.1, y.2))) : (P × S₁) × Q))
      hΦ.self_of_nhds.continuousAt (hpc.prodMk hFG)
  refine ⟨hΦc, ?_⟩
  set y₀ := G (θ x₀, y₁) with hy₀
  set q₀ := F x₀ y₀ with hq₀
  have h2 : MDifferentiableAt 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y => G (θ x₀, y)) y₁ := by
    have h3 : ContMDiffAt 𝓘(ℝ, A₁) (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) ∞ (fun y : S₁ => ((θ x₀, y) : P × S₁)) y₁ :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (ContMDiffAt.comp (g := G) (f := fun y : S₁ => ((θ x₀, y) : P × S₁)) y₁ hG.self_of_nhds
      h3).mdifferentiableAt (by simp)
  have e0 : toPlane (A := A) y₀ (G (θ x₀, ofPlane (A := A₁) y₁ (toPlane (A := A₁) y₁ y₁))) = toPlane (A := A) y₀ y₀ := by
    rw [ofPlane_toPlane_self]
  have k1 := hFs.comp (z₀ := toPlane (A := A₁) y₁ y₁) hN' hx₀ hθ
    (G := fun w : P × ℂ => toPlane (A := A) y₀ (G (w.1, ofPlane (A := A₁) y₁ w.2)))
    (contDiffAt_readSource hG rfl) e0 (injective_readSource h2 rfl hinj)
  have hv0 : extChartAt 𝓘(ℝ, E) q₀ (F x₀ (ofPlane (A := A) y₀
      (toPlane (A := A) y₀ (G (θ x₀, ofPlane (A := A₁) y₁ (toPlane (A := A₁) y₁ y₁)))))) =
      extChartAt 𝓘(ℝ, E) q₀ q₀ := by rw [e0, ofPlane_toPlane_self]
  have k2 := k1.smooth hN' hx₀ hθ (Φ := fun w : (P × ℂ) × E =>
      extChartAt 𝓘(ℝ, E₁) (Φ ((θ x₀, y₁), q₀))
        (Φ ((w.1.1, ofPlane (A := A₁) y₁ w.1.2), (extChartAt 𝓘(ℝ, E) q₀).symm w.2)))
    (by rw [hv0]; exact contDiffAt_readTarget hΦ)
  refine k2.congr ?_
  have hz := tendsto_pair_ofPlane (A₁ := A₁) x₀ y₁
  have c1 := (Tendsto.comp hGc hz).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, A)) y₀)
  have c2 := (Tendsto.comp hFG hz).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q₀)
  filter_upwards [c1, c2] with w h1 h2
  have e1 : ofPlane (A := A) y₀ (toPlane (A := A) y₀ (G (θ w.1, ofPlane (A := A₁) y₁ w.2))) =
      G (θ w.1, ofPlane (A := A₁) y₁ w.2) := ofPlane_toPlane h1
  have e2 : (extChartAt 𝓘(ℝ, E) q₀).symm (extChartAt 𝓘(ℝ, E) q₀
      (F w.1 (G (θ w.1, ofPlane (A := A₁) y₁ w.2)))) = F w.1 (G (θ w.1, ofPlane (A := A₁) y₁ w.2)) :=
    (extChartAt 𝓘(ℝ, E) q₀).left_inv h2
  simp only [e1, e2]
  rfl

/-! ## 3. Consequences -/

lemma SurfScAt.congr {F' : X 0 → S → Q} (hF : SurfScAt (A := A) (E := E) δ h0 hmono F x₀ y₀)
    (h : ∀ᶠ y : X 0 × S in 𝓝 (x₀, y₀), F y.1 y.2 = F' y.1 y.2) :
    SurfScAt (A := A) (E := E) δ h0 hmono F' x₀ y₀ := by
  refine ⟨hF.1.congr h, ?_⟩
  have e : F' x₀ y₀ = F x₀ y₀ := h.self_of_nhds.symm
  rw [e]
  refine hF.2.congr ?_
  filter_upwards [(tendsto_pair_ofPlane (A₁ := A) x₀ y₀).eventually h] with w hw
  rw [show F w.1 (ofPlane (A := A) y₀ w.2) = F' w.1 (ofPlane (A := A) y₀ w.2) from hw]

/-- **For maps of `ℂ` into a vector space** the two notions agree. -/
theorem surfScAt_iff_scAt [Fact (Module.finrank ℝ ℂ = 2)] {f : X 0 → ℂ → E} {z₀ : ℂ} :
    SurfScAt (A := ℂ) (E := E) δ h0 hmono f x₀ z₀ ↔ ScAt δ h0 hmono f x₀ z₀ := by
  have hc : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (X 0)) fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_univ X) (0 : ℝ)
  constructor
  · rintro ⟨-, h⟩
    have h' : ScAt δ h0 hmono (fun x z => f x ((planeC ℂ).symm z)) x₀ (planeC ℂ z₀) := h
    have := h'.comp (z₀ := z₀) isOpen_univ (mem_univ x₀) hc (G := fun y : ℝ × ℂ => planeC ℂ y.2)
      (Eventually.of_forall fun y => ((planeC ℂ).contDiff.comp contDiff_snd).contDiffAt) rfl
      (by
        change Function.Injective (fderiv ℝ (planeC ℂ) z₀)
        rw [(planeC ℂ).fderiv]; exact (planeC ℂ).injective)
    simpa using this
  · intro h
    refine ⟨h.continuousAt, ?_⟩
    have := h.comp (z₀ := planeC ℂ z₀) isOpen_univ (mem_univ x₀) hc
      (G := fun y : ℝ × ℂ => (planeC ℂ).symm y.2)
      (Eventually.of_forall fun y => ((planeC ℂ).symm.contDiff.comp contDiff_snd).contDiffAt)
      ((planeC ℂ).symm_apply_apply z₀)
      (by
        change Function.Injective (fderiv ℝ (planeC ℂ).symm (planeC ℂ z₀))
        rw [(planeC ℂ).symm.fderiv]; exact (planeC ℂ).symm.injective)
    exact this

end GWMemoir.General
