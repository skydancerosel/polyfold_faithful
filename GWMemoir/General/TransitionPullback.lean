import GWMemoir.General.TransitionParameters
import GWMemoir.General.TransitionInverse
import GWMemoir.General.LiftedFormNeckCoefficients
import GWMemoir.General.GluedLinearGauge

/-!
# The maps of a good family on the glued surfaces of another one

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the proof of Theorem 3.13.

Let `T` be the data of Lemmas 3.14–3.16 for an isomorphism `Φ₀ : α_{q₀} → α'_{q₀'}`, with the isomorphisms
`f_w : S_{a(w)} → S'_{a'(w)}` and their inverses `g_w`, and let `x ↦ q(x)` be a sc-smooth family of parameters of the
good family at `α`.  The maps

  `V_x = u_{q(x)} ∘ g_{θ(q(x))} : S'_{a'(x)} → Q`,   `u_q = ⊕_a exp_u(η)`,

lifted to `S'`, are a family as in Lemma 3.17.  This follows from the smoothness of the lifts of `g_w` near the points
which are not nodal, and from Theorem 5.1 for the maps `g_w` in the necks.

## Main results

* `DomainTransition.srcMap`, `DomainTransition.pullMap`: the maps `u_q` and `V`;
* `DomainTransition.pullMap_zero`: `V` at `q₀` is the lift of the map of `α'_{q₀'}`;
* **`DomainTransition.surfScAt_pullMap`**: `V` is sc-smooth near the points which are not nodal.

The necks are treated in `TransitionPullbackNeck`, and the application of Lemma 3.17 in `TransitionParameterMap`.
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

open HolAtlas SmallDiskStructure NearSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-! ## 1. The lifted glued map in the necks -/

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- On the discs the lifted glued map takes values in the domain of the chart, and its reading there is the sum of the
readings of `⊕_a u` and of `⊕_a η`. -/
theorem chart_liftMap (q : D.params o hβ) {x : nodalPts α.dom} {y : α.dom.S} (hx : y ∈ D.𝒟.disk x 1)
    (hy : y ∈ D.𝒟.dom (gl q).toPlumbing) : D.liftMap β q.1 y ∈ (D.A.neckQ x).source ∧
      D.A.neckQ x (D.liftMap β q.1 y) =
        D.A.neckQ x (gmap q y) + rd (D.A.neckQ x) (gmap q y) (gsec q y) := by
  have hψ := D.ψ_eq
  have hsm : D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf q.1) := by rw [← hψ]; exact small_secOf q
  have hu := D.centre.smooth.continuous
  have h := D.isGluingData
  rw [liftMap, glOn_eq, hψ]
  refine ⟨preGlue_mem_source (glueCharts_expMap hsm) (disk_subset_cdisk _ _ hx), ?_⟩
  by_cases h0 : (gl q).toPlumbing.at' x = 0
  · have hc : ∀ x', (gl q).toPlumbing.at' x' ≠ 0 → y ∉ D.𝒟.disk x' 1 := fun x' h1 h2 => by
      obtain rfl := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h2) (disk_subset_cdisk _ _ hx)
      exact h1 h0
    have g1 : gsec q y = D.secOf q.1 y := glueSection_core (η := D.secOf q.1) h hβ hu
      (D.isContSection_sec _) (D.isMatching_sec _) ((HolAtlas.mem_glueCore_iff_disk h).2 hc)
    have g2 : gmap q y = α.u y := gluedMap_core hβ h.glueCharts hc
    rw [preGlue_of_notMem hc, (hsm.chart_expMap (disk_subset_cdisk _ _ hx)).2, g1, g2]
  · have e := chart_gluedMap_expMap hβ hsm h0 hx hy
    rw [gluedMap_proj hβ (glueCharts_expMap hsm) hy] at e
    rw [e]
    congr 1
    exact (rd_glueSection h hβ hu (D.isContSection_sec _) (D.isMatching_sec _) h0 hx hy).symm

end GoodData

/-! ## 2. The maps `u_q` and `V` -/

private lemma injective_mfderiv_diffeo {S₁ S₂ : Type*} [TopologicalSpace S₁] [ChartedSpace E2 S₁]
    [TopologicalSpace S₂] [ChartedSpace E2 S₂] (φ : S₁ ≃ₘ⟮𝓘(ℝ, E2), 𝓘(ℝ, E2)⟯ S₂) (y : S₁) :
    Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y) :=
  (φ.mfderivToContinuousLinearEquiv (by simp) y).injective

/-- If `P ∘ G = φ ∘ P'` with immersions `P'` and `φ`, then `G` is an immersion. -/
private lemma injective_mfderiv_of_comp {S₁ S₂ S₃ S₄ : Type*} [TopologicalSpace S₁] [ChartedSpace E2 S₁]
    [TopologicalSpace S₂] [ChartedSpace E2 S₂] [TopologicalSpace S₃] [ChartedSpace E2 S₃]
    [TopologicalSpace S₄] [ChartedSpace E2 S₄] {G : S₁ → S₂} {P : S₂ → S₃} {P' : S₁ → S₄} {φ : S₄ → S₃} {y : S₁}
    (hP : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (G y)) (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y)
    (hP' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) P' y) (hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (P' y))
    (hiP : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) P' y))
    (hiφ : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ (P' y))) (e : P ∘ G =ᶠ[𝓝 y] φ ∘ P') :
    Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y) := by
  have a2 := mfderiv_comp y hP hG
  have a3 := mfderiv_comp y hφ hP'
  rw [e.mfderiv_eq, a3] at a2
  intro v w hvw
  have b1 := congrArg (fun K : E2 →L[ℝ] E2 => K v) a2
  have b2 := congrArg (fun K : E2 →L[ℝ] E2 => K w) a2
  refine hiP (hiφ (b1.trans (Eq.trans ?_ b2.symm)))
  exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (G y)) hvw

namespace DomainTransition

open GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
  {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
  {Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')} (T : DomainTransition hT hT' Φ₀)
  (g : ∀ w, D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing)

/-- The gluing parameter `a(θ(q))`, on the noded surface `S`. -/
def srcPar (p : D.ParSp 0) : GluingPar α.dom := T.src (T.θ p)

/-- The gluing parameter of `θ(q)` is that of `q`. -/
lemma src_θ {q : D.params o hβ} (hq : q.1 ∈ T.N) : T.srcPar q.1 = gl q :=
  Subtype.ext (T.par_θ _ hq)

/-- The map `u_q = ⊕_a exp_u(η)` on the surface `S_{a(θ(q))}`. -/
def srcMap (p : D.ParSp 0) : D.𝒟.Glued (T.srcPar p).toPlumbing → Q :=
  D.𝒟.gluedMap (T.srcPar p).toPlumbing β D.ψ (expMap D.L α.u (D.secOf p))

/-- **The map `V = u_q ∘ g_{θ(q)}`**, lifted to `S'`. -/
def pullMap (p : D.ParSp 0) (y : α'.dom.S) : Q :=
  T.srcMap p (g (T.θ p) (D'.family.𝒟.proj (T.tgt (T.θ p)).toPlumbing y))

variable {T g}

lemma srcMap_proj {q : D.params o hβ} (hq : q.1 ∈ T.N) {y : α.dom.S} (hy : y ∈ D.𝒟.dom (gl q).toPlumbing) :
    T.srcMap q.1 (D.𝒟.proj (T.srcPar q.1).toPlumbing y) = D.liftMap β q.1 y := by
  have e := src_θ T hq
  rw [srcMap, gluedMap_proj hβ (glueCharts_expMap (small_secOf q)) (by rw [e]; exact hy), e, liftMap, glOn_eq]

lemma continuous_srcMap {q : D.params o hβ} : Continuous (T.srcMap q.1) := by
  have hc : Continuous (expMap D.L α.u (D.secOf q.1)) :=
    continuous_expMap D.centre.smooth.continuous (D.isContSection_sec _) (inDomain_secOf q)
  exact (continuous_gluedMap_family (T := Unit) (H := fun _ => expMap D.L α.u (D.secOf q.1)) hβ
    (fun _ => glueCharts_expMap (small_secOf q)) (longNecks_toPlumbing _) (hc.comp continuous_snd)).comp
      (continuous_const.prodMk continuous_id : Continuous fun z => ((), z))

/-- The value of `V` through a lift. -/
lemma pullMap_eq {q : D.params o hβ} (hq : q.1 ∈ T.N) {y' : α'.dom.S} {y : α.dom.S}
    (hy : y ∈ D.𝒟.dom (gl q).toPlumbing)
    (h : g (T.θ q.1) (D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing y') =
      D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing y) : T.pullMap g q.1 y' = D.liftMap β q.1 y := by
  rw [← srcMap_proj hq hy]
  exact congrArg (T.srcMap q.1) h

variable (hg : T.IsInverse g)
include hg

/-- The maps `g_w` are continuous. -/
lemma continuous_inv {w : T.B} (hw : w ∈ T.W) : Continuous (g w) := by
  obtain ⟨φ, hφ⟩ := T.iso w hw
  have e : g w = φ.symm.φ := funext fun ζ => by
    have h1 : φ.φ (g w ζ) = ζ := (hφ _).trans ((hg w hw).2 ζ)
    exact ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm.φ h1))
  rw [e]; exact φ.symm.φ.continuous

lemma continuousAt_pullMap {q : D.params o hβ} (hq : q.1 ∈ T.N) {y : α'.dom.S}
    (hy : y ∈ D'.family.𝒟.dom (T.tgt (T.θ q.1)).toPlumbing) : ContinuousAt (T.pullMap g q.1) y := by
  have h1 := GluingRel.continuousAt_proj (G := D'.family.𝒟.plumb (T.tgt (T.θ q.1)).toPlumbing) hy
  exact ((continuous_srcMap (T := T) (q := q)).comp (continuous_inv hg (T.mapsTo_θ hq))).continuousAt.comp h1

/-- At `q₀` the map `V` is the lift of the map of `α'_{q₀'}`. -/
theorem pullMap_zero {y' : α'.dom.S} (hy' : y' ∈ D'.𝒟.dom (gl q₀').toPlumbing) :
    T.pullMap g q₀.1 y' = D'.liftMap β' q₀'.1 y' := by
  obtain ⟨y, hy, he⟩ : ∃ y ∈ D.𝒟.dom (gl q₀).toPlumbing, pr hT q₀ y = Φ₀.φ.symm.φ (pr hT' q₀' y') :=
    GluingRel.exists_rep (G := D.𝒟.plumb (gl q₀).toPlumbing) _
  have he' : Φ₀.φ.φ (pr hT q₀ y) = pr hT' q₀' y' := by rw [he]; exact Φ₀.φ.apply_symm_apply _
  have h1 := T.f_zero y hy y' hy' he'
  have h2 : T.tgt (T.θ q₀.1) = D'.family.a (base q₀') := congrArg D'.family.a T.μ_zero
  have h3 : g (T.θ q₀.1) (D'.family.𝒟.proj (T.tgt (T.θ q₀.1)).toPlumbing y') =
      D.family.𝒟.proj (T.src (T.θ q₀.1)).toPlumbing y := by
    rw [← (hg _ (T.mapsTo_θ T.mem_N)).1 (D.family.𝒟.proj (T.src (T.θ q₀.1)).toPlumbing y)]
    exact congrArg (g (T.θ q₀.1)) h1.symm
  rw [pullMap_eq T.mem_N hy h3, ← fam_u_pr hT q₀ hy, ← fam_u_pr hT' q₀' hy', ← he']
  exact (Φ₀.comm _).symm

/-! ## 3. Points which are not nodal -/

variable {X : ScBanach} {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)
  {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1) (hqN : ∀ z ∈ N, (q z).1 ∈ T.N)

include hN hx₀ hq hqN in
/-- **`V` is sc-smooth near the points which are not nodal.** -/
theorem surfScAt_pullMap {y : α'.dom.S} (hy : y ∈ D'.family.𝒟.dom (T.tgt (T.θ (q x₀).1)).toPlumbing)
    (hn : y ∉ nodalPts α'.dom) : SurfScAt (A := E2) (E := E) δ D'.centre.pos.le D'.centre.mono
      (fun z y => T.pullMap g (q z).1 y) x₀ y := by
  have hdm := isScDomain_open (X := X) hN
  have hqc : ContinuousAt (fun z => (q z).1) x₀ := (continuousOn_of_isScSmooth hq).continuousAt (hN.mem_nhds hx₀)
  have hθ : IsScSmooth (F := ScBanach.const T.B) N fun z => T.θ (q z).1 :=
    IsScSmooth.comp hdm (isScDomain_open T.isOpen_N) T.smooth_θ hq hqN
  obtain ⟨G, hG, hGn, hGe⟩ := (T.smoothIsoAt_θ hg (hqN x₀ hx₀)).lifts' y hy hn
  have hG0 := hGe.self_of_nhds
  have hw := T.mapsTo_θ (hqN x₀ hx₀)
  -- the lift is a local diffeomorphism
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (T.θ (q x₀).1, y)) y) := by
    obtain ⟨φ, hφ⟩ := T.iso _ hw
    set c := (T.src (T.θ (q x₀).1)).toPlumbing
    set c' := (T.tgt (T.θ (q x₀).1)).toPlumbing
    have hgφ : ∀ ζ, g (T.θ (q x₀).1) ζ = φ.symm.φ ζ := fun ζ => by
      have h1 : φ.φ (g _ ζ) = ζ := (hφ _).trans ((hg _ hw).2 ζ)
      exact ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm.φ h1))
    have a0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun p => G (T.θ (q x₀).1, p)) y :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, T.B).prod 𝓘(ℝ, E2)) y (f := fun p => (T.θ (q x₀).1, p)) hG.self_of_nhds
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have a1 : (D.family.𝒟.proj c ∘ fun p => G (T.θ (q x₀).1, p)) =ᶠ[𝓝 y] (φ.symm.φ ∘ D'.family.𝒟.proj c') := by
      have : ContinuousAt (fun p : α'.dom.S => ((q x₀).1, p)) y := continuousAt_const.prodMk continuousAt_id
      filter_upwards [this.eventually hGe] with p hp'
      exact hp'.2.trans (hgφ _)
    exact injective_mfderiv_of_comp (GluingRel.mdifferentiableAt_proj (G := D.family.𝒟.plumb c) hG0.1)
      (a0.mdifferentiableAt (by simp)) (GluingRel.mdifferentiableAt_proj (G := D'.family.𝒟.plumb c') hy)
      (φ.symm.φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (GluingRel.mfderiv_proj_bijective (G := D'.family.𝒟.plumb c') hy).1
      (injective_mfderiv_diffeo φ.symm.φ _) a1
  have hdG : G (T.θ (q x₀).1, y) ∈ D.𝒟.dom (gl (q x₀)).toPlumbing := by
    rw [← src_θ T (hqN x₀ hx₀)]; exact hG0.1
  -- the glued map at the lifted point
  have k1 : SurfScAt (A := E2) (E := E) δ D'.centre.pos.le D'.centre.mono (fun z y => D.liftMap β (q z).1 y) x₀
      (G (T.θ (q x₀).1, y)) := by
    refine SmallDiskStructure.surfScAt_preGlue hN hx₀ (θ := fun z => (q z).1.1)
      (IsScSmooth.comp hdm (isScDomain_open D.isOpen_parOpen) isScSmooth_gluing hq fun z _ => params_subset (q z))
      (C := fun a e => gluingConst (a e)) (contDiff_pi.2 fun e => contDiff_gluingConst.comp (contDiff_apply ℝ ℂ e))
      (c := fun z => (D.glOn (q z).1).toPlumbing) (fun z _ => ?_) (longNecks_toPlumbing _) hβ
      (fun z _ => glueCharts_expMap (small_secOf (q z))) (fun y hy => ?_) (by rw [glOn_eq]; exact hdG) hGn
    · funext e
      change gluingConst ((D.glOn (q z).1).1 e) = _
      rw [glOn_val (params_subset (q z))]
    · exact HolAtlas.surfScAt_expMap D.centre hN
        (IsScSmooth.comp hdm (isScDomain_open D.isOpen_parOpen) isScSmooth_section hq fun z _ => params_subset (q z))
        hx₀ hy (inDomain_secOf (q x₀) y)
  refine (k1.comp hN hx₀ hθ hG rfl hinj (Φ := fun w => w.2) (Eventually.of_forall fun w => contMDiffAt_snd)).congr ?_
  have h2 : ContinuousAt (fun w : X 0 × α'.dom.S => ((q w.1).1, w.2)) (x₀, y) :=
    (ContinuousAt.comp (g := fun z => (q z).1) (f := fun w : X 0 × α'.dom.S => w.1) hqc continuousAt_fst).prodMk
      continuousAt_snd
  filter_upwards [h2.eventually hGe, continuousAt_fst.eventually (hN.mem_nhds hx₀)] with w b1 b2
  refine (pullMap_eq (hqN _ b2) ?_ b1.2.symm).symm
  rw [← src_θ T (hqN _ b2)]; exact b1.1

end DomainTransition

end GWMemoir.General
