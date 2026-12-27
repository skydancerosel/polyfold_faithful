import SFT.Orientation.PathMultiply
import SFT.Orientation.SegmentNear

/-!
# The multiplications of the sections along a path

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

For one floor without nodes the map of the point `p` of the chart is `F(χ(y), Φ(u₀(y)), w_p(y))`, where `w_p` is the field and the section of `p`. Its derivative in the direction of a section `h` of the bundle of the centre is `D F(w_p(y)) h(y)`.

* `Orientation.addD`: this derivative, with the component in `ℝ`; `Orientation.aP_addD`: its values are tangent to `Φ(Q)`.
* `Orientation.secCoef`: the inverse, on the fibre at `u₀(y)`, of `N(u₀, u') N(u_p, u')⁻¹ D F(w_p)`; **`Orientation.addD_secCoef`**: `D F(w_p) secCoef (N(u₀, u') v) = N(u_p, u') v`.
* `CentreSetup.diffCoeff_arg`: the arguments of `F` along a segment.
* **`CentreSetup.exists_mulSecs`**: the multiplications of the sections by `secCoef` along a segment are isomorphisms and continuous in the norm.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

/-! ## 1. The derivative of the map `F` -/

namespace Orientation

section Add

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {P : Type} [Fintype P] (F : FibreAdd E Φ P)

/-- The derivative of a map with values in `Φ(Q)` is tangent to `Φ(Q)`. -/
theorem fderiv_mem_tan (hΦ : IsProperEmbedding E Φ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ι → ℝ} {f' : V →L[ℝ] (ι → ℝ)} {w : V} (hf : HasFDerivAt f f' w) (h : ∀ᶠ w' in 𝓝 w, f w' ∈ range Φ) {q : Q} (hq : f w = Φ q) (x : V) :
    ∃ v : E, f' x = tanMap E Φ q v := by
  obtain ⟨ℛ, O, h1, -, -, h4, -, -, h7⟩ := exists_tanRetr hΦ
  have k1 : HasFDerivAt ℛ (fderiv ℝ ℛ (f w)) (f w) := (h1.differentiable (by simp) _).hasFDerivAt
  have k2 : (fun w' => ℛ (f w')) =ᶠ[𝓝 w] f := h.mono fun w' hw' => by
    obtain ⟨q', hq'⟩ := hw'
    change ℛ (f w') = f w'
    rw [← hq', h4]
  have k3 := (k1.comp w hf).unique (hf.congr_of_eventuallyEq k2)
  obtain ⟨v, hv⟩ := h7 q (f' x)
  refine ⟨v, ?_⟩
  rw [← hv, ← hq]
  exact (congrArg (fun L : V →L[ℝ] (ι → ℝ) => L x) k3).symm

/-- `(r, w) ↦ (r, D₃F(z) w)`. -/
def addD (z : (P → ℝ) × (ι → ℝ) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
  ContinuousLinearMap.inl ℝ ℝ (ι → ℝ) ∘L ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) +
    ContinuousLinearMap.inr ℝ ℝ (ι → ℝ) ∘L fderiv ℝ F.e z ∘L (ContinuousLinearMap.inr ℝ (P → ℝ) ((ι → ℝ) × (ι → ℝ)) ∘L ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ) ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

lemma addD_apply (z : (P → ℝ) × (ι → ℝ) × (ι → ℝ)) (v : ℝ × (ι → ℝ)) : addD F z v = (v.1, fderiv ℝ F.e z (0, 0, v.2)) := Prod.ext (add_zero _) (zero_add _)

theorem contDiff_addD : ContDiff ℝ ∞ (addD F) :=
  contDiff_const.add (contDiff_const.clm_comp ((F.smooth.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const))

/-- At `w = 0` it is the identity on the fibre. -/
theorem addD_zero (c : P → ℝ) (q : Q) (v : ℝ × (ι → ℝ)) : addD F (c, Φ q, 0) (𝒜.aP (Φ q) v) = 𝒜.aP (Φ q) v := by
  obtain ⟨e, he⟩ := 𝒜.pr_mem q v.2
  have h1 : 𝒜.aP (Φ q) v = (v.1, tanMap E Φ q e) := (idProd_apply _ _).trans (Prod.ext rfl he)
  rw [h1, addD_apply]
  exact Prod.ext rfl (F.deriv c q e)

/-- **The values are tangent to `Φ(Q)`**, if `F` has its values in `Φ(Q)` near the point. -/
theorem aP_addD {z : (P → ℝ) × (ι → ℝ) × (ι → ℝ)} {q : Q} (hq : F.e z = Φ q) {ρ : ℝ} (hρ : ‖z.2.2‖ < ρ) (h : ∀ w, ‖w‖ < ρ → F.e (z.1, z.2.1, w) ∈ range Φ) (v : ℝ × (ι → ℝ)) : 𝒜.aP (Φ q) (addD F z v) = addD F z v := by
  let L : (ι → ℝ) →L[ℝ] (P → ℝ) × (ι → ℝ) × (ι → ℝ) := ContinuousLinearMap.inr ℝ (P → ℝ) ((ι → ℝ) × (ι → ℝ)) ∘L ContinuousLinearMap.inr ℝ (ι → ℝ) (ι → ℝ)
  have h1 : HasFDerivAt (fun w : ι → ℝ => (z.1, z.2.1, w)) L z.2.2 := by
    have := ((hasFDerivAt_const z.1 z.2.2).prodMk ((hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2.2)))
    exact this
  have h2 : HasFDerivAt F.e (fderiv ℝ F.e z) (z.1, z.2.1, z.2.2) := (F.smooth.differentiable (by simp) z).hasFDerivAt
  have h3 : HasFDerivAt (fun w : ι → ℝ => F.e (z.1, z.2.1, w)) (fderiv ℝ F.e z ∘L L) z.2.2 := h2.comp z.2.2 h1
  have h4 : ∀ᶠ w in 𝓝 z.2.2, F.e (z.1, z.2.1, w) ∈ range Φ := (continuous_norm.continuousAt.eventually (gt_mem_nhds hρ)).mono fun w hw => h w hw
  obtain ⟨e, he⟩ := fderiv_mem_tan 𝒜.emb h3 h4 hq v.2
  have h5 : fderiv ℝ F.e z (0, 0, v.2) = tanMap E Φ q e := he
  rw [addD_apply, h5]
  exact aP_tan 𝒜 q _ e

/-! ## 2. The coefficient -/

/-- `N(u, u') N(F(z), u')⁻¹ D₃F(z)` for `z = (c, u, w)`. -/
def secPre (z : ((P → ℝ) × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := cxNear 𝒜 (z.1.2.1, z.2) ∘L cxInv 𝒜 (F.e z.1, z.2) ∘L addD F z.1

/-- The same on the fibre at `u`, completed by the identity on the normal part. -/
def secFull (z : ((P → ℝ) × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := secPre 𝒜 F z ∘L 𝒜.aP z.1.2.1 + (1 - 𝒜.aP z.1.2.1)

/-- The inverse of `secPre` on the fibre at `u`. -/
def secCoef (z : ((P → ℝ) × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := 𝒜.aP z.1.2.1 ∘L nearInv ι (secFull 𝒜 F z) ∘L 𝒜.aP z.1.2.1

theorem contDiff_secPre : ContDiff ℝ ∞ (secPre 𝒜 F) :=
  ((contDiff_cxNear 𝒜).comp (contDiff_fst.snd.fst.prodMk contDiff_snd)).clm_comp
    (((contDiff_cxInv 𝒜).comp ((F.smooth.comp contDiff_fst).prodMk contDiff_snd)).clm_comp ((contDiff_addD F).comp contDiff_fst))

theorem contDiff_aPu : ContDiff ℝ ∞ fun z : ((P → ℝ) × (ι → ℝ) × (ι → ℝ)) × (ι → ℝ) => 𝒜.aP z.1.2.1 := 𝒜.contDiff_aP.comp contDiff_fst.snd.fst

theorem contDiff_secFull : ContDiff ℝ ∞ (secFull 𝒜 F) := ((contDiff_secPre 𝒜 F).clm_comp (contDiff_aPu 𝒜)).add (contDiff_const.sub (contDiff_aPu 𝒜))

theorem contDiff_secCoef : ContDiff ℝ ∞ (secCoef 𝒜 F) := (contDiff_aPu 𝒜).clm_comp ((contDiff_nearInv.comp (contDiff_secFull 𝒜 F)).clm_comp (contDiff_aPu 𝒜))

lemma secPre_apply (c : P → ℝ) (u w u' : ι → ℝ) (v : ℝ × (ι → ℝ)) : secPre 𝒜 F ((c, u, w), u') v = cxNear 𝒜 (u, u') (cxInv 𝒜 (F.e (c, u, w), u') (addD F (c, u, w) v)) := rfl
lemma secFull_apply (c : P → ℝ) (u w u' : ι → ℝ) (v : ℝ × (ι → ℝ)) : secFull 𝒜 F ((c, u, w), u') v = secPre 𝒜 F ((c, u, w), u') (𝒜.aP u v) + (v - 𝒜.aP u v) := rfl
lemma secCoef_apply (c : P → ℝ) (u w u' : ι → ℝ) (v : ℝ × (ι → ℝ)) : secCoef 𝒜 F ((c, u, w), u') v = 𝒜.aP u (nearInv ι (secFull 𝒜 F ((c, u, w), u')) (𝒜.aP u v)) := rfl

section Point

variable {c : P → ℝ} {q₀ q₁ q₂ : Q} {w : ι → ℝ} (v : ℝ × (ι → ℝ))

lemma aP_secCoef : 𝒜.aP (Φ q₀) (secCoef 𝒜 F ((c, Φ q₀, w), Φ q₂) v) = secCoef 𝒜 F ((c, Φ q₀, w), Φ q₂) v := by rw [secCoef_apply, 𝒜.aP_aP]

lemma aP_secPre : 𝒜.aP (Φ q₀) (secPre 𝒜 F ((c, Φ q₀, w), Φ q₂) v) = secPre 𝒜 F ((c, Φ q₀, w), Φ q₂) v := by rw [secPre_apply, aP_cxNear]

/-- At the centre it is the identity. -/
theorem secFull_centre : secFull 𝒜 F ((c, Φ q₀, 0), Φ q₀) = 1 := ContinuousLinearMap.ext fun v => by
  rw [secFull_apply, secPre_apply, F.zero, addD_zero 𝒜, cxInv_self, cxNear_self, 𝒜.aP_aP, 𝒜.aP_aP, add_sub_cancel]
  rfl

/-- It respects the splitting into the fibre and the normal part. -/
lemma secFull_aP : secFull 𝒜 F ((c, Φ q₀, w), Φ q₂) (𝒜.aP (Φ q₀) v) = 𝒜.aP (Φ q₀) (secFull 𝒜 F ((c, Φ q₀, w), Φ q₂) v) := by
  rw [secFull_apply, secFull_apply, map_add, map_sub, aP_secPre, 𝒜.aP_aP, sub_self]

/-- On the fibre it is `secPre`. -/
lemma secFull_fibre (hv : 𝒜.aP (Φ q₀) v = v) : secFull 𝒜 F ((c, Φ q₀, w), Φ q₂) v = secPre 𝒜 F ((c, Φ q₀, w), Φ q₂) v := by rw [secFull_apply, hv, sub_self, add_zero]

variable (hn : ‖secFull 𝒜 F ((c, Φ q₀, w), Φ q₂) - 1‖ ≤ 1 / 2)

include hn in
theorem secCoef_secPre (hv : 𝒜.aP (Φ q₀) v = v) : secCoef 𝒜 F ((c, Φ q₀, w), Φ q₂) (secPre 𝒜 F ((c, Φ q₀, w), Φ q₂) v) = v := by
  rw [secCoef_apply, aP_secPre, ← secFull_fibre 𝒜 F v hv, (nearInv_spec hn).1, hv]

include hn in
theorem secPre_secCoef (hv : 𝒜.aP (Φ q₀) v = v) : secPre 𝒜 F ((c, Φ q₀, w), Φ q₂) (secCoef 𝒜 F ((c, Φ q₀, w), Φ q₂) v) = v := by
  rw [← secFull_fibre 𝒜 F _ (aP_secCoef 𝒜 F v), secCoef_apply, secFull_aP, (nearInv_spec hn).2, 𝒜.aP_aP, hv]

include hn in
/-- **The derivative of the map after the multiplication** by `secCoef` is the projection between the fibres. -/
theorem addD_secCoef (hq : F.e (c, Φ q₀, w) = Φ q₁) (h02 : ‖cxFull 𝒜 (Φ q₀, Φ q₂) - 1‖ ≤ 1 / 2) (h12 : ‖cxFull 𝒜 (Φ q₁, Φ q₂) - 1‖ ≤ 1 / 2) {ρ : ℝ} (hρ : ‖w‖ < ρ) (h : ∀ w, ‖w‖ < ρ → F.e (c, Φ q₀, w) ∈ range Φ) (hv : 𝒜.aP (Φ q₂) v = v) :
    addD F (c, Φ q₀, w) (secCoef 𝒜 F ((c, Φ q₀, w), Φ q₂) (cxNear 𝒜 (Φ q₀, Φ q₂) v)) = cxNear 𝒜 (Φ q₁, Φ q₂) v := by
  have h1 := secPre_secCoef 𝒜 F _ hn (aP_cxNear 𝒜 (q₁ := q₀) (q₀ := q₂) v)
  rw [secPre_apply, hq] at h1
  have h2 := congrArg (cxInv 𝒜 (Φ q₀, Φ q₂)) h1
  rw [cxInv_cxNear 𝒜 _ h02 (aP_cxInv 𝒜 _), cxInv_cxNear 𝒜 _ h02 hv] at h2
  have h3 := congrArg (cxNear 𝒜 (Φ q₁, Φ q₂)) h2
  rwa [cxNear_cxInv 𝒜 _ h12 (aP_addD (z := (c, Φ q₀, w)) 𝒜 F hq hρ h _)] at h3

end Point

/-- **Uniform bounds near the centre.** -/
theorem exists_near_secFull [CompactSpace Q] {C : Set (P → ℝ)} (hC : IsCompact C) : ∃ d > 0, ∀ c ∈ C, ∀ q₀ q₂ : Q, ∀ w, ‖w‖ < d → dist (Φ q₂) (Φ q₀) < d → ‖secFull 𝒜 F ((c, Φ q₀, w), Φ q₂) - 1‖ ≤ 1 / 2 := by
  have hK : IsCompact (range Φ) := isCompact_range 𝒜.emb.contMDiff.continuous
  have hK' : IsCompact ((C ×ˢ (range Φ ×ˢ closedBall (0 : ι → ℝ) 1)) ×ˢ range Φ) := (hC.prod (hK.prod (isCompact_closedBall _ _))).prod hK
  obtain ⟨d, hd, h1⟩ := Metric.uniformContinuousOn_iff.1 (hK'.uniformContinuousOn_of_continuous (contDiff_secFull 𝒜 F).continuous.continuousOn) (1 / 2) (by norm_num)
  refine ⟨min d 1, lt_min hd one_pos, fun c hc q₀ q₂ w hw hq => ?_⟩
  have h2 := h1 ((c, Φ q₀, w), Φ q₂) ⟨⟨hc, ⟨q₀, rfl⟩, mem_closedBall_zero_iff.2 (hw.trans_le (min_le_right _ _)).le⟩, ⟨q₂, rfl⟩⟩ ((c, Φ q₀, 0), Φ q₀) ⟨⟨hc, ⟨q₀, rfl⟩, mem_closedBall_zero_iff.2 (by simp)⟩, ⟨q₀, rfl⟩⟩ ?_
  · rw [secFull_centre, dist_eq_norm] at h2
    exact h2.le
  · rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, dist_zero_right]
    exact max_lt (max_lt hd (max_lt hd (hw.trans_le (min_le_left _ _)))) (hq.trans_le (min_le_left _ _))

end Add

end Orientation

/-! ## 3. The sections along a segment -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- **The argument of `F`** at the point `p`: the cut-off functions, the map of the centre, and the field and the section of `p`. -/
def arg (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : (S.C.P → ℝ) × (Fin S.T.i.X.N → ℝ) × (Fin S.T.i.X.N → ℝ) :=
  (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (SecSp.par (S.ξL p)) y) + (SecSp.val (S.ξL p) y).2)

theorem coreW_arg (p : (KSrc S.T.i.X S.𝒜 S.h) 0) (y : S.T.i.X.Srf.S) : (coreW S.C p y).2 = S.C.S.F.e (S.arg p y) := S.coreW_snd p y

/-- **The arguments along a segment of smooth points** are a family of coefficients with a derivative in `t`. -/
theorem diffCoeff_arg {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} (h₀ : z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (h₁ : z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) :
    DiffCoeff (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart fun t y => S.arg (S.seg z₀ z₁ t) y := by
  classical
  have := S.node; have := S.iface
  have hφ : ∀ x ∈ (endSystem δ S.T.i.X.hB).pts, S.T.i.X.Srf.IsHolChart (S.T.i.X.𝓕.𝔅.chart x) x := fun x hx => (S.T.i.X.𝓕.𝔅.isDisk S.T.i.X.hB hx).hol
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have c₁ := DiffCoeff.of_isCoeff hφ (S.h.coeff S.𝒜 contDiff_id)
  have c₂ : DiffCoeff (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart fun _ => S.C.S.χ := .of_isCoeff hφ (.of_smooth S.C.S.smooth_χ)
  have c₃ := S.C.D.std_D.diffCoeff S.T.i.X.hB S.T.i.X.nodalPts_eq_empty (m := fun t => SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀))) (contDiff_const.add (hτ.smul contDiff_const))
  have c₄ := (DiffCoeff.of_isCoeff hφ (S.isCoeff_val h₀)).add hφ (DiffCoeff.smul_const hφ hτ (S.isCoeff_val (Submodule.sub_mem _ h₁ h₀)))
  have hg : ContDiff ℝ ∞ fun q : ((S.C.P → ℝ) × (Fin S.T.i.X.N → ℝ)) × ((PEnd S.T.i.X.B → Fin (finrank ℝ E) → ℝ) × (ℝ × (Fin S.T.i.X.N → ℝ))) => (q.1.1, q.1.2, S.C.D.lam S.𝒜 q.1.2 q.2.1 + q.2.2.2) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk (((S.C.D.contDiff_lam S.𝒜).comp (contDiff_fst.snd.prodMk contDiff_snd.fst)).add contDiff_snd.snd.snd))
  have c := ((c₂.prodMk hφ c₁).prodMk hφ (c₃.prodMk hφ c₄)).comp hφ hg
  have e : (fun t y => S.arg (S.seg z₀ z₁ t) y) = fun (t : ℝ) (y : S.T.i.X.Srf.S) => (S.C.S.χ y, emC S.T.i.X.L (S.T.i.X.B.u y), S.C.D.lam S.𝒜 (emC S.T.i.X.L (S.T.i.X.B.u y)) (S.C.D.D (SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀))) y) + (SecSp.val (S.ξL z₀) y + Real.smoothTransition t • SecSp.val (S.ξL (z₁ - z₀)) y).2) := by
    funext t y
    have e1 : SecSp.par (S.ξL (S.seg z₀ z₁ t)) = SecSp.par (S.ξL z₀) + Real.smoothTransition t • SecSp.par (S.ξL (z₁ - z₀)) := by rw [S.ξL_seg]; rfl
    have e2 : SecSp.val (S.ξL (S.seg z₀ z₁ t)) y = SecSp.val (S.ξL z₀) y + Real.smoothTransition t • SecSp.val (S.ξL (z₁ - z₀)) y := by
      rw [S.ξL_seg]; exact (map_add (SecSp.valL S.𝒜 S.h y) _ _).trans (congrArg _ (map_smul (SecSp.valL S.𝒜 S.h y) _ _))
    rw [arg, e1, e2]
  rw [e]
  exact c

/-- **The multiplications of the sections along a segment.** For a family `e_t` of rotations the multiplications by `secCoef` are isomorphisms of the sections of the bundle of the centre, continuous in the norm. -/
theorem exists_mulSecs {z₀ z₁ : (KSrc S.T.i.X S.𝒜 S.h) 0} (h₀ : z₀ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) (h₁ : z₁ ∈ (KSrc S.T.i.X S.𝒜 S.h).smooth) {e e' : ℝ → S.T.i.X.Srf.S → S.T.i.X.Srf.S}
    (he : StrongSubst (endSystem δ S.T.i.X.hB) S.T.i.X.𝓕.𝔅.chart e e') (hD : (endSystem δ S.T.i.X.hB).D = ∅)
    (hn : ∀ t, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, ‖secFull S.𝒜 S.C.S.F (S.arg (S.seg z₀ z₁ t) y, emC S.T.i.X.L (S.T.i.X.B.u (e t y))) - 1‖ ≤ 1 / 2) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ N : ℝ → (sec (isMatched_mapBundle S.𝒜 S.h) ℓ hℓ) m ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) ℓ hℓ) m,
      (∀ t ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 S.h) hℓ m y (N t ζ) = secCoef S.𝒜 S.C.S.F (S.arg (S.seg z₀ z₁ t) y, emC S.T.i.X.L (S.T.i.X.B.u (e t y))) (sev (isMatched_mapBundle S.𝒜 S.h) hℓ m y ζ)) ∧
      Continuous fun t => (N t : (sec (isMatched_mapBundle S.𝒜 S.h) ℓ hℓ) m →L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) ℓ hℓ) m) := by
  have hφ := he.chart
  have c := (S.diffCoeff_arg h₀ h₁).prodMk hφ (DiffCoeff.subst_const (S.h.coeff S.𝒜 (M := id) contDiff_id) he)
  have c₁ := c.comp hφ (contDiff_secCoef S.𝒜 S.C.S.F)
  have c₂ := c.comp hφ (contDiff_secPre S.𝒜 S.C.S.F)
  obtain ⟨N, hN, -⟩ := exists_isoSecs (isMatched_mapBundle S.𝒜 S.h) hD (strongSubst_id hφ) c₁.1 c₂.1 (fun t y _ v _ => aP_secCoef S.𝒜 S.C.S.F v) (fun t y _ v _ => aP_secPre S.𝒜 S.C.S.F v)
    (fun t y hy v hv => secPre_secCoef S.𝒜 S.C.S.F v (hn t y hy) hv) (fun t y hy v hv => secCoef_secPre S.𝒜 S.C.S.F v (hn t y hy) hv) hℓ m
  exact ⟨N, hN, c₁.continuous_secs hφ (isMatched_mapBundle S.𝒜 S.h) hD hN⟩

end CentreSetup

end SFT
