import GWMemoir.General.TransitionSurface
import GWMemoir.General.FormFamiliesLocal
import GWMemoir.General.TransportForms

/-!
# Families of forms on a surface which are sc-smooth near a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Remark 2.58 and the proof of
Proposition 3.39.  Let `w(x) : S → Q` be a family of maps and `Ξ(x)` a family of forms along `w(x)`, that is
of linear maps `T_yS → T_{w(x)(y)}Q`, with `x` in a sc-Banach space.  The family `Ξ` is *sc-smooth of class
`k` near `(x₀, y₀)`*, `SurfFormAt`, if its reading in charts of `S` at `y₀` and of `Q` at `w(x₀)(y₀)` is.

* **`SurfFormAt.comp`**: the forms `Ξ(x)(G(θ(x), y)) ∘ R(θ(x), y)`, with `G(θ, ·)` a smooth family of local
  diffeomorphisms and `R` a smooth family of linear maps between the tangent spaces, `SmoothTangent`;
  the case `R = T G(θ, ·)`, `SmoothTangent.mfderiv`, is the pull-back of the forms;
* **`SurfFormAt.push`**: the forms `T(θ(x), y, b(x)(y)) ∘ Ξ(x)(y)`, with `T` a smooth family of linear maps
  between tangent spaces of `Q` and `b` a family of class `3`: the maps `Γ` of (3.9) and their inverses;
* `SurfFormAt.congr`, `SurfFormAt.add`.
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
  {A₂ : Type*} [NormedAddCommGroup A₂] [NormedSpace ℝ A₂] [hA₂ : Fact (Module.finrank ℝ A₂ = 2)]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace A₂ S₂] [IsManifold 𝓘(ℝ, A₂) ∞ S₂]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## 1. The derivatives of the coordinates -/

/-- The derivative of the coordinate at `y₀`. -/
def dTo (y₀ y : S) : A →L[ℝ] ℂ := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) y₀) y

/-- The derivative of the inverse coordinate. -/
def dOf (y₀ : S) (z : ℂ) : ℂ →L[ℝ] A := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, A) (ofPlane (A := A) y₀) z

lemma eventually_dTo_dOf (y₀ : S) : ∀ᶠ z in 𝓝 (toPlane (A := A) y₀ y₀),
    (dTo (A := A) y₀ (ofPlane (A := A) y₀ z)).comp (dOf (A := A) y₀ z) = ContinuousLinearMap.id ℝ ℂ := by
  filter_upwards [(eventually_toPlane_ofPlane (A := A) y₀).eventually_nhds, contMDiffAt_ofPlane (A := A) y₀,
    (tendsto_ofPlane (A := A) y₀).eventually (contMDiffAt_toPlane (A := A) y₀)] with z h1 h2 h3
  have h4 := mfderiv_comp z (h3.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  have h5 : toPlane (A := A) y₀ ∘ ofPlane (A := A) y₀ =ᶠ[𝓝 z] id := h1
  rw [h5.mfderiv_eq, mfderiv_id] at h4
  exact h4.symm

lemma eventually_dOf_dTo (y₀ : S) : ∀ᶠ y in 𝓝 y₀,
    (dOf (A := A) y₀ (toPlane (A := A) y₀ y)).comp (dTo (A := A) y₀ y) = ContinuousLinearMap.id ℝ A := by
  have h0 : ∀ᶠ y in 𝓝 y₀, ofPlane (A := A) y₀ (toPlane (A := A) y₀ y) = y := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, A)) y₀] with y hy using ofPlane_toPlane hy
  filter_upwards [h0.eventually_nhds, contMDiffAt_toPlane (A := A) y₀,
    (continuousAt_toPlane (A := A) y₀).eventually (contMDiffAt_ofPlane (A := A) y₀)] with y h1 h2 h3
  have h4 := mfderiv_comp y (h3.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
  have h5 : ofPlane (A := A) y₀ ∘ toPlane (A := A) y₀ =ᶠ[𝓝 y] id := h1
  rw [h5.mfderiv_eq, mfderiv_id] at h4
  exact h4.symm

/-- A smooth function on `P × S₁` read in the coordinate at `y₁`. -/
lemma contDiffAt_read_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P × S₁ → V} {p₀ : P}
    {y₁ : S₁} (hf : ∀ᶠ y in 𝓝 (p₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, V) ∞ f y) :
    ∀ᶠ w in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁),
      ContDiffAt ℝ ∞ (fun w : P × ℂ => f (w.1, ofPlane (A := A₁) y₁ w.2)) w := by
  filter_upwards [(tendsto_pair_ofPlane (A₁ := A₁) p₀ y₁).eventually hf,
    contMDiffAt_pair_ofPlane (A₁ := A₁) p₀ y₁] with w h1 h2
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := f)
    (f := fun w : P × ℂ => ((w.1, ofPlane (A := A₁) y₁ w.2) : P × S₁)) w h1 h2)

/-! ## 2. Smooth families of linear maps between the tangent spaces of surfaces -/

/-- **The linear maps `R(p, y) : T_yS₁ → T_{G(p, y)}S` depend smoothly on `(p, y)`** near `(p₀, y₁)`, read in
the coordinates at `y₁` and at `G(p₀, y₁)`. -/
def SmoothTangent (G : P × S₁ → S) (R : P × S₁ → A₁ →L[ℝ] A) (p₀ : P) (y₁ : S₁) : Prop :=
  ∀ᶠ w in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁), ContDiffAt ℝ ∞ (fun w : P × ℂ =>
    (dTo (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ w.2))).comp
      ((R (w.1, ofPlane (A := A₁) y₁ w.2)).comp (dOf (A := A₁) y₁ w.2))) w

/-- The reading of a smooth family of maps between surfaces. -/
lemma contDiffAt_read_map {G : P × S₁ → S} {p₀ : P} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (p₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y) :
    ∀ᶠ w in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁), ContDiffAt ℝ ∞
      (fun w : P × ℂ => toPlane (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ w.2))) w := by
  refine contDiffAt_read_pair (f := fun y => toPlane (A := A) (G (p₀, y₁)) (G y)) ?_
  filter_upwards [hG, hG.self_of_nhds.continuousAt.eventually (contMDiffAt_toPlane (A := A) (G (p₀, y₁)))]
    with y h1 h2
  exact ContMDiffAt.comp (g := toPlane (A := A) (G (p₀, y₁))) y h2 h1

/-- The derivative of the reading. -/
lemma fderiv_read_map {G : P × S₁ → S} {p₀ : P} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (p₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y) :
    ∀ᶠ w : P × ℂ in 𝓝 (p₀, toPlane (A := A₁) y₁ y₁),
      fderiv ℝ (fun z => toPlane (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ z))) w.2 =
        (dTo (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ w.2))).comp
          ((mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y => G (w.1, y)) (ofPlane (A := A₁) y₁ w.2)).comp
            (dOf (A := A₁) y₁ w.2)) := by
  have hι := tendsto_pair_ofPlane (A₁ := A₁) p₀ y₁
  have hs : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, toPlane (A := A₁) y₁ y₁)) (𝓝 (toPlane (A := A₁) y₁ y₁)) :=
    continuousAt_snd
  filter_upwards [hι.eventually hG, hs.eventually (contMDiffAt_ofPlane (A := A₁) y₁),
    (hG.self_of_nhds.continuousAt.tendsto.comp hι).eventually
      (contMDiffAt_toPlane (A := A) (G (p₀, y₁)))] with w h1 h2 h3
  have a1 : MDifferentiableAt 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y => G (w.1, y)) (ofPlane (A := A₁) y₁ w.2) := by
    have h4 : ContMDiffAt 𝓘(ℝ, A₁) (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) ∞ (fun y : S₁ => ((w.1, y) : P × S₁))
      (ofPlane (A := A₁) y₁ w.2) := contMDiffAt_const.prodMk contMDiffAt_id
    exact (ContMDiffAt.comp (g := G) (f := fun y : S₁ => ((w.1, y) : P × S₁))
      (ofPlane (A := A₁) y₁ w.2) h1 h4).mdifferentiableAt (by simp)
  have a2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A₁) (ofPlane (A := A₁) y₁) w.2 := h2.mdifferentiableAt (by simp)
  have a3 : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ℂ) (toPlane (A := A) (G (p₀, y₁)))
    (G (w.1, ofPlane (A := A₁) y₁ w.2)) := h3.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp w.2 a1 a2
  have e2 := mfderiv_comp (g := toPlane (A := A) (G (p₀, y₁)))
    (f := (fun y => G (w.1, y)) ∘ ofPlane (A := A₁) y₁) w.2 a3 (a1.comp w.2 a2)
  rw [e1] at e2
  exact mfderiv_eq_fderiv.symm.trans e2

/-- **The derivatives of a smooth family of maps.** -/
theorem SmoothTangent.mfderiv {G : P × S₁ → S} {p₀ : P} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (p₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y) :
    SmoothTangent (A := A) (A₁ := A₁) G
      (fun y => _root_.mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y' => G (y.1, y')) y.2) p₀ y₁ := by
  filter_upwards [contDiffAt_read_map (A := A) hG, (fderiv_read_map (A := A) hG).eventually_nhds] with w h1 h2
  have h3 : ContDiffAt ℝ ∞ (fun w : P × ℂ =>
      fderiv ℝ (fun z => toPlane (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ z))) w.2) w := by
    refine ContDiffAt.fderiv (f := fun (w : P × ℂ) (z : ℂ) =>
      toPlane (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ z))) (g := fun w => w.2) (n := ∞) ?_
      contDiffAt_snd (by simp)
    exact ContDiffAt.comp (g := fun w : P × ℂ => toPlane (A := A) (G (p₀, y₁)) (G (w.1, ofPlane (A := A₁) y₁ w.2)))
      (f := fun q : (P × ℂ) × ℂ => ((q.1.1, q.2) : P × ℂ)) (w, w.2) h1
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact h3.congr_of_eventuallyEq (h2.mono fun w' hw' => hw'.symm)

/-- **The composition of two smooth families of linear maps.** -/
theorem SmoothTangent.comp {G : P × S₁ → S} {R : P × S₁ → A₁ →L[ℝ] A} {p₀ : P} {y₂ : S₂}
    {G' : P × S₂ → S₁} {R' : P × S₂ → A₂ →L[ℝ] A₁}
    (hR : SmoothTangent (A := A) (A₁ := A₁) G R p₀ (G' (p₀, y₂)))
    (hR' : SmoothTangent (A := A₁) (A₁ := A₂) G' R' p₀ y₂)
    (hG' : ∀ᶠ y in 𝓝 (p₀, y₂), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₂)) 𝓘(ℝ, A₁) ∞ G' y) :
    SmoothTangent (A := A) (A₁ := A₂) (fun y => G (y.1, G' y))
      (fun y => (R (y.1, G' y)).comp (R' y)) p₀ y₂ := by
  have hι := tendsto_pair_ofPlane (A₁ := A₂) p₀ y₂
  have hc := hG'.self_of_nhds.continuousAt.tendsto.comp hι
  have hm : Tendsto (fun w : P × ℂ => ((w.1, toPlane (A := A₁) (G' (p₀, y₂))
      (G' (w.1, ofPlane (A := A₂) y₂ w.2))) : P × ℂ)) (𝓝 (p₀, toPlane (A := A₂) y₂ y₂))
      (𝓝 (p₀, toPlane (A := A₁) (G' (p₀, y₂)) (G' (p₀, y₂)))) := by
    have h1 : Tendsto (fun w : P × ℂ => w.1) (𝓝 (p₀, toPlane (A := A₂) y₂ y₂)) (𝓝 p₀) := continuousAt_fst
    rw [nhds_prod_eq (x := p₀) (y := toPlane (A := A₁) (G' (p₀, y₂)) (G' (p₀, y₂)))]
    exact h1.prodMk ((continuousAt_toPlane (A := A₁) (G' (p₀, y₂))).tendsto.comp hc)
  have e0 := (hc.eventually (eventually_dOf_dTo (A := A₁) (G' (p₀, y₂)))).and
    (hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, A₁)) (G' (p₀, y₂))))
  filter_upwards [hm.eventually hR, hR', contDiffAt_read_map (A := A₁) hG', e0.eventually_nhds]
    with w h1 h2 h3 h4
  have h5 := (ContDiffAt.comp (g := fun w : P × ℂ =>
    (dTo (A := A) (G (p₀, G' (p₀, y₂))) (G (w.1, ofPlane (A := A₁) (G' (p₀, y₂)) w.2))).comp
      ((R (w.1, ofPlane (A := A₁) (G' (p₀, y₂)) w.2)).comp (dOf (A := A₁) (G' (p₀, y₂)) w.2)))
    (f := fun w : P × ℂ => ((w.1, toPlane (A := A₁) (G' (p₀, y₂))
      (G' (w.1, ofPlane (A := A₂) y₂ w.2))) : P × ℂ)) w h1 (contDiffAt_fst.prodMk h3)).clm_comp h2
  refine h5.congr_of_eventuallyEq (h4.mono fun w' hw' => ?_)
  have e1 : ofPlane (A := A₁) (G' (p₀, y₂)) (toPlane (A := A₁) (G' (p₀, y₂))
      (G' (w'.1, ofPlane (A := A₂) y₂ w'.2))) = G' (w'.1, ofPlane (A := A₂) y₂ w'.2) := ofPlane_toPlane hw'.2
  have e2 := hw'.1
  simp only [Function.comp_apply] at e2 ⊢
  rw [e1]
  ext v
  have e3 := congrArg (fun L : A₁ →L[ℝ] A₁ => L (R' (w'.1, ofPlane (A := A₂) y₂ w'.2)
    (dOf (A := A₂) y₂ w'.2 v))) e2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e3 ⊢
  rw [e3]

/-! ## 3. Families of forms along maps -/

section Forms

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {M₀ : Type*} [NormedAddCommGroup M₀] [NormedSpace ℝ M₀] [FiniteDimensional ℝ M₀]
  {M : Type*} [TopologicalSpace M] [ChartedSpace M₀ M] [IsManifold 𝓘(ℝ, M₀) ∞ M]

/-- **The reading of the form `ξ` along `w`** in the coordinate at `y₀` and the chart of `Q` at `q₀`. -/
def surfRead (w : S → Q) (ξ : S → A →L[ℝ] E) (q₀ : Q) (y₀ : S) (z : ℂ) : ℂ →L[ℝ] E :=
  (rd (chartAt E q₀) (w (ofPlane (A := A) y₀ z))).comp
    ((ξ (ofPlane (A := A) y₀ z)).comp (dOf (A := A) y₀ z))

section Defs

variable (k : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X : ScBanach}

/-- **The family of forms `Ξ(x)` along `w(x) : S → Q` is sc-smooth of class `k` near `(x₀, y₀)`.** -/
def SurfFormAt (w : X 0 → S → Q) (Ξ : X 0 → S → A →L[ℝ] E) (x₀ : X 0) (y₀ : S) : Prop :=
  ContinuousAt (fun y : X 0 × S => w y.1 y.2) (x₀, y₀) ∧
    ScFormAt k δ h0 hmono (fun x => surfRead (w x) (Ξ x) (w x₀ y₀) y₀) x₀ (toPlane (A := A) y₀ y₀)

end Defs

variable {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {w : X 0 → S → Q} {Ξ : X 0 → S → A →L[ℝ] E} {x₀ : X 0} {y₀ : S}

lemma SurfFormAt.congr {w' : X 0 → S → Q} {Ξ' : X 0 → S → A →L[ℝ] E}
    (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀)
    (h : ∀ᶠ y : X 0 × S in 𝓝 (x₀, y₀), w y.1 y.2 = w' y.1 y.2 ∧ Ξ y.1 y.2 = Ξ' y.1 y.2) :
    SurfFormAt k δ h0 hmono w' Ξ' x₀ y₀ := by
  refine ⟨hF.1.congr (h.mono fun _ hy => hy.1), ?_⟩
  have e : w' x₀ y₀ = w x₀ y₀ := h.self_of_nhds.1.symm
  rw [e]
  refine hF.2.congr ?_
  filter_upwards [(tendsto_pair_ofPlane (A₁ := A) x₀ y₀).eventually h] with y hy
  simp only [surfRead]
  rw [show w y.1 (ofPlane (A := A) y₀ y.2) = w' y.1 (ofPlane (A := A) y₀ y.2) from hy.1,
    show Ξ y.1 (ofPlane (A := A) y₀ y.2) = Ξ' y.1 (ofPlane (A := A) y₀ y.2) from hy.2]

lemma SurfFormAt.add {Ξ' : X 0 → S → A →L[ℝ] E} (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀)
    (hF' : SurfFormAt k δ h0 hmono w Ξ' x₀ y₀) :
    SurfFormAt k δ h0 hmono w (fun x y => Ξ x y + Ξ' x y) x₀ y₀ := by
  refine ⟨hF.1, (hF.2.add hF'.2).congr (Eventually.of_forall fun y => ?_)⟩
  simp only [surfRead, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- **The forms `Ξ(x)(G(θ(x), y)) ∘ R(θ(x), y)`** for a smooth family `G` of local diffeomorphisms and a
smooth family `R` of linear maps `T_yS₁ → T_{G(θ, y)}S`. -/
theorem SurfFormAt.comp (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀)
    {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {G : P × S₁ → S} {y₁ : S₁}
    (hG : ∀ᶠ y in 𝓝 (θ x₀, y₁), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, A₁)) 𝓘(ℝ, A) ∞ G y)
    (hG0 : G (θ x₀, y₁) = y₀)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A₁) 𝓘(ℝ, A) (fun y => G (θ x₀, y)) y₁))
    {R : P × S₁ → A₁ →L[ℝ] A} (hR : SmoothTangent (A := A) (A₁ := A₁) G R (θ x₀) y₁) :
    SurfFormAt k δ h0 hmono (fun x y => w x (G (θ x, y)))
      (fun x y => (Ξ x (G (θ x, y))).comp (R (θ x, y))) x₀ y₁ := by
  subst hG0
  obtain ⟨hwc, hFs⟩ := hF
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)
  have hpc : ContinuousAt (fun y : X 0 × S₁ => ((θ y.1, y.2) : P × S₁)) (x₀, y₁) :=
    (hθc.comp (x := (x₀, y₁)) continuousAt_fst).prodMk continuousAt_snd
  have hGc : ContinuousAt (fun y : X 0 × S₁ => G (θ y.1, y.2)) (x₀, y₁) :=
    ContinuousAt.comp (g := G) (f := fun y : X 0 × S₁ => ((θ y.1, y.2) : P × S₁))
      hG.self_of_nhds.continuousAt hpc
  refine ⟨ContinuousAt.comp (g := fun y : X 0 × S => w y.1 y.2)
      (f := fun y : X 0 × S₁ => ((y.1, G (θ y.1, y.2)) : X 0 × S)) hwc (continuousAt_fst.prodMk hGc), ?_⟩
  set y₀ := G (θ x₀, y₁) with hy₀
  have e0 : toPlane (A := A) y₀ (G (θ x₀, ofPlane (A := A₁) y₁ (toPlane (A := A₁) y₁ y₁))) =
      toPlane (A := A) y₀ y₀ := by rw [ofPlane_toPlane_self]
  have hinj' : Function.Injective (fderiv ℝ (fun z => toPlane (A := A) y₀
      (G (θ x₀, ofPlane (A := A₁) y₁ z))) (toPlane (A := A₁) y₁ y₁)) := by
    have h1 := (fderiv_read_map (A := A) hG).self_of_nhds
    dsimp only at h1
    rw [ofPlane_toPlane_self] at h1
    rw [h1]
    exact (injective_mfderiv_toPlane (A := A) y₀).comp (hinj.comp (injective_mfderiv_ofPlane (A := A₁) y₁))
  have k1 := hFs.comp (z₀ := toPlane (A := A₁) y₁ y₁) hN' hx₀ hθ
    (G := fun w : P × ℂ => toPlane (A := A) y₀ (G (w.1, ofPlane (A := A₁) y₁ w.2)))
    (contDiffAt_read_map hG) e0 hinj'
  have hB : ScAt δ h0 hmono (fun (_ : X 0) (_ : ℂ) => (0 : ℝ)) x₀ (toPlane (A := A₁) y₁ y₁) :=
    scAt_const hN' hx₀ hθ (Φ := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
  have k2 := k1.mulSmooth hk2 hk3 hB hN' hx₀ hθ
    (Φ := fun v : (P × ℂ) × ℝ => (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip
      ((dTo (A := A) y₀ (G (v.1.1, ofPlane (A := A₁) y₁ v.1.2))).comp
        ((R (v.1.1, ofPlane (A := A₁) y₁ v.1.2)).comp (dOf (A := A₁) y₁ v.1.2)))) (by
      have hf : Tendsto (fun v : (P × ℂ) × ℝ => v.1) (𝓝 ((θ x₀, toPlane (A := A₁) y₁ y₁), (0 : ℝ)))
        (𝓝 (θ x₀, toPlane (A := A₁) y₁ y₁)) := continuousAt_fst
      filter_upwards [hf.eventually hR] with v hv
      exact (ContinuousLinearMap.compL ℝ ℂ ℂ E).flip.contDiff.contDiffAt.comp v
        (ContDiffAt.comp v hv contDiffAt_fst))
  refine k2.congr ?_
  have hz := tendsto_pair_ofPlane (A₁ := A₁) x₀ y₁
  have c1 := (Tendsto.comp hGc hz).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, A)) y₀)
  have c2 := (Tendsto.comp hGc hz).eventually (eventually_dOf_dTo (A := A) y₀)
  filter_upwards [c1, c2] with v h1 h2
  have e1 : ofPlane (A := A) y₀ (toPlane (A := A) y₀ (G (θ v.1, ofPlane (A := A₁) y₁ v.2))) =
      G (θ v.1, ofPlane (A := A₁) y₁ v.2) := ofPlane_toPlane h1
  simp only [Function.comp_apply] at h2
  simp only [surfRead, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [e1]
  ext c
  have e3 := congrArg (fun L : A →L[ℝ] A => L (R (θ v.1, ofPlane (A := A₁) y₁ v.2)
    (dOf (A := A₁) y₁ v.2 c))) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e3 ⊢
  rw [e3]

/-- The reading of a family of linear maps between tangent spaces of `Q`. -/
lemma contDiffAt_read_transport {f g : (P × S) × M → Q} {T : (P × S) × M → E →L[ℝ] E} {p₀ : P} {m₀ : M}
    (hf : ∀ᶠ n in 𝓝 ((p₀, y₀), m₀), ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀)) 𝓘(ℝ, E) ∞ f n)
    (hg : ∀ᶠ n in 𝓝 ((p₀, y₀), m₀), ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀)) 𝓘(ℝ, E) ∞ g n)
    (hT : ∀ᶠ n in 𝓝 ((p₀, y₀), m₀), ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀))
      𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g T n) n) :
    ∀ᶠ v in 𝓝 ((p₀, toPlane (A := A) y₀ y₀), extChartAt 𝓘(ℝ, M₀) m₀ m₀), ContDiffAt ℝ ∞
      (fun v : (P × ℂ) × M₀ =>
        let n := ((v.1.1, ofPlane (A := A) y₀ v.1.2), (extChartAt 𝓘(ℝ, M₀) m₀).symm v.2)
        (rd (chartAt E (g ((p₀, y₀), m₀))) (g n)).comp
          ((T n).comp (rdInv (chartAt E (f ((p₀, y₀), m₀))) (f n)))) v := by
  let κ : (P × ℂ) × M₀ → (P × S) × M := fun v =>
    ((v.1.1, ofPlane (A := A) y₀ v.1.2), (extChartAt 𝓘(ℝ, M₀) m₀).symm v.2)
  have f1 : Tendsto (fun v : (P × ℂ) × M₀ => v.1) (𝓝 ((p₀, toPlane (A := A) y₀ y₀), extChartAt 𝓘(ℝ, M₀) m₀ m₀))
    (𝓝 (p₀, toPlane (A := A) y₀ y₀)) := continuousAt_fst
  have f2 : Tendsto (fun v : (P × ℂ) × M₀ => v.2) (𝓝 ((p₀, toPlane (A := A) y₀ y₀), extChartAt 𝓘(ℝ, M₀) m₀ m₀))
    (𝓝 (extChartAt 𝓘(ℝ, M₀) m₀ m₀)) := continuousAt_snd
  have hκ : Tendsto κ (𝓝 ((p₀, toPlane (A := A) y₀ y₀), extChartAt 𝓘(ℝ, M₀) m₀ m₀)) (𝓝 ((p₀, y₀), m₀)) := by
    rw [nhds_prod_eq (x := (p₀, y₀))]
    exact ((tendsto_pair_ofPlane (A₁ := A) p₀ y₀).comp f1).prodMk ((tendsto_extSymm m₀).comp f2)
  have hr : ∀ᶠ n in 𝓝 ((p₀, y₀), m₀), ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀))
      𝓘(ℝ, E →L[ℝ] E) ∞ (fun n => (rd (chartAt E (g ((p₀, y₀), m₀))) (g n)).comp
        ((T n).comp (rdInv (chartAt E (f ((p₀, y₀), m₀))) (f n)))) n := by
    filter_upwards [hf, hg, hT,
      hf.self_of_nhds.continuousAt.eventually_mem ((chartAt E (f ((p₀, y₀), m₀))).open_source.mem_nhds
        (mem_chart_source E _)),
      hg.self_of_nhds.continuousAt.eventually_mem ((chartAt E (g ((p₀, y₀), m₀))).open_source.mem_nhds
        (mem_chart_source E _))] with n h1 h2 h3 h4 h5
    exact contMDiffAt_read h1 h2 h3 (chartAt_mem _) (chartAt_mem _) h4 h5
  filter_upwards [hκ.eventually hr, f1.eventually (contMDiffAt_pair_ofPlane (A₁ := A) p₀ y₀),
    f2.eventually (contMDiffAt_extSymm (E := M₀) m₀)] with v h1 h2 h3
  have a1 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × M₀) (𝓘(ℝ, P).prod 𝓘(ℝ, A)) ∞
      ((fun w : P × ℂ => ((w.1, ofPlane (A := A) y₀ w.2) : P × S)) ∘ fun v : (P × ℂ) × M₀ => v.1) v :=
    ContMDiffAt.comp v h2 contDiff_fst.contMDiff.contMDiffAt
  have a2 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × M₀) 𝓘(ℝ, M₀) ∞
      ((extChartAt 𝓘(ℝ, M₀) m₀).symm ∘ fun v : (P × ℂ) × M₀ => v.2) v :=
    ContMDiffAt.comp v h3 contDiff_snd.contMDiff.contMDiffAt
  have h5 : ContMDiffAt 𝓘(ℝ, (P × ℂ) × M₀) ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀)) ∞ κ v := a1.prodMk a2
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := κ) v h1 h5)

/-- **The forms `T(θ(x), y, b(x)(y)) ∘ Ξ(x)(y)`** for a smooth family `T` of linear maps
`T_{f(n)}Q → T_{g(n)}Q` and a family `b` of maps of class `3`, if `w(x)(y) = f(θ(x), y, b(x)(y))`.  The weights
of `b` and `Ξ` are arbitrary. -/
theorem SurfFormAt.push (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀)
    {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} {b : X 0 → S → M}
    (hb : SurfScAt (A := A) (E := M₀) ε e0 emono b x₀ y₀) {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N')
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {f g : (P × S) × M → Q}
    {T : (P × S) × M → E →L[ℝ] E}
    (hf : ∀ᶠ n in 𝓝 ((θ x₀, y₀), b x₀ y₀),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀)) 𝓘(ℝ, E) ∞ f n)
    (hg : ∀ᶠ n in 𝓝 ((θ x₀, y₀), b x₀ y₀),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀)) 𝓘(ℝ, E) ∞ g n)
    (hT : ∀ᶠ n in 𝓝 ((θ x₀, y₀), b x₀ y₀), ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, A)).prod 𝓘(ℝ, M₀))
      𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g T n) n)
    (hw : ∀ᶠ y : X 0 × S in 𝓝 (x₀, y₀), w y.1 y.2 = f ((θ y.1, y.2), b y.1 y.2)) :
    SurfFormAt k δ h0 hmono (fun x y => g ((θ x, y), b x y))
      (fun x y => (T ((θ x, y), b x y)).comp (Ξ x y)) x₀ y₀ := by
  obtain ⟨hbc, hbs⟩ := hb
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)
  have hpc : ContinuousAt (fun y : X 0 × S => (((θ y.1, y.2), b y.1 y.2) : (P × S) × M)) (x₀, y₀) :=
    ((hθc.comp (x := (x₀, y₀)) continuousAt_fst).prodMk continuousAt_snd).prodMk hbc
  have hgc : ContinuousAt (fun y : X 0 × S => g ((θ y.1, y.2), b y.1 y.2)) (x₀, y₀) :=
    ContinuousAt.comp (g := g) (f := fun y : X 0 × S => (((θ y.1, y.2), b y.1 y.2) : (P × S) × M))
      hg.self_of_nhds.continuousAt hpc
  have hfc : ContinuousAt (fun y : X 0 × S => f ((θ y.1, y.2), b y.1 y.2)) (x₀, y₀) :=
    ContinuousAt.comp (g := f) (f := fun y : X 0 × S => (((θ y.1, y.2), b y.1 y.2) : (P × S) × M))
      hf.self_of_nhds.continuousAt hpc
  refine ⟨hgc, ?_⟩
  have ew : w x₀ y₀ = f ((θ x₀, y₀), b x₀ y₀) := hw.self_of_nhds
  have hv0 : extChartAt 𝓘(ℝ, M₀) (b x₀ y₀) (b x₀ (ofPlane (A := A) y₀ (toPlane (A := A) y₀ y₀))) =
      extChartAt 𝓘(ℝ, M₀) (b x₀ y₀) (b x₀ y₀) := by rw [ofPlane_toPlane_self]
  have k2 := hF.2.mulSmooth hk2 hk3 hbs hN' hx₀ hθ
    (Φ := fun v : (P × ℂ) × M₀ => ContinuousLinearMap.compL ℝ ℂ E E
      ((rd (chartAt E (g ((θ x₀, y₀), b x₀ y₀)))
          (g ((v.1.1, ofPlane (A := A) y₀ v.1.2), (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)).symm v.2))).comp
        ((T ((v.1.1, ofPlane (A := A) y₀ v.1.2), (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)).symm v.2)).comp
          (rdInv (chartAt E (f ((θ x₀, y₀), b x₀ y₀)))
            (f ((v.1.1, ofPlane (A := A) y₀ v.1.2), (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)).symm v.2)))))) (by
      rw [hv0]
      filter_upwards [contDiffAt_read_transport hf hg hT] with v hv
      exact (ContinuousLinearMap.compL ℝ ℂ E E).contDiff.contDiffAt.comp v hv)
  refine k2.congr ?_
  have hz := tendsto_pair_ofPlane (A₁ := A) x₀ y₀
  have c1 := (Tendsto.comp hbc hz).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, M₀)) (b x₀ y₀))
  have c2 := (Tendsto.comp hfc hz).eventually
    ((chartAt E (f ((θ x₀, y₀), b x₀ y₀))).open_source.mem_nhds (mem_chart_source E _))
  filter_upwards [c1, c2, hz.eventually hw] with v h1 h2 h3
  have e1 : (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)).symm (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)
      (b v.1 (ofPlane (A := A) y₀ v.2))) = b v.1 (ofPlane (A := A) y₀ v.2) :=
    (extChartAt 𝓘(ℝ, M₀) (b x₀ y₀)).left_inv h1
  have h2' : f ((θ v.1, ofPlane (A := A) y₀ v.2), b v.1 (ofPlane (A := A) y₀ v.2)) ∈
    (chartAt E (f ((θ x₀, y₀), b x₀ y₀))).source := h2
  have h3' : w v.1 (ofPlane (A := A) y₀ v.2) =
    f ((θ v.1, ofPlane (A := A) y₀ v.2), b v.1 (ofPlane (A := A) y₀ v.2)) := h3
  simp only [surfRead, ContinuousLinearMap.compL_apply]
  rw [e1, h3', ew]
  ext c
  simp only [ContinuousLinearMap.comp_apply]
  rw [rdInv_rd (chartAt_mem _) h2']

end Forms

end GWMemoir.General
