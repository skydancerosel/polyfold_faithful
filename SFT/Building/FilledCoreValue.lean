import SFT.Filler.SectionReading
import SFT.Filler.SectionFilled
import SFT.Building.CRFibre
import SFT.Building.BundleTransitionCore
import SFT.Building.CoreCorrection
import SFT.Filler.AverageNorm

/-!
# The values of the filled section on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4;
HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 3.1.11.

* **`FibreChange.value_sec`**: at the points with `s < R/2 + 1` the change of the fibres, applied to the form `A(p) s(p)`, is `½ (T w + K(w) T w j_v)`, with `w` the glued map of `p`, in the coordinates of `ℝ × ℝᴺ`.
* `glW_core`: for `s < R/2 - 1` the glued map of `F(p)` is `e_y(E_n + h)`, up to the shift of the floor.
* `eventually_kfix`: near the centre the retraction with fixed parameters has values in the model.
* **`IsReadSection.value_core`**: the value of the filled section at the points of the core, with the map `coreW C p y = e_y(E_n(y) + h'(y))`, `h'` the section after the retraction with fixed parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The value of the Cauchy–Riemann section in the changed fibre -/

variable (X) in
/-- **The glued map of `p`** at the points of the surface before gluing, in the coordinates of `ℝ × ℝᴺ`. -/
def glW (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : ℝ × (Fin X.N → ℝ) := (cvT X.N).symm (gluedAt X.𝓕.𝔅 X.L X.hB X.β (X.𝓕.agrees_parO p) p.1 y)

variable (X) in
/-- The complex structure `j_v` of the domain with the parameters of `p`. -/
abbrev jP (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : E2 →L[ℝ] E2 := (MultiDisks.withK (X.str p)).j.J y

variable (X) in
/-- The map `χ_v` with `χ_v j_v = j χ_v`. -/
abbrev chP (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : E2 →L[ℝ] E2 := shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y

lemma glW_snd (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : (glW X p y).2 = wC X p y := rfl

/-- The vectors `T(id × Φ)(a, ξ)` in the coordinates. -/
lemma cvT_symm_hatV (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb) (q : Q) (v : ℝ × E) : (cvT X.N).symm (hatV E X.L.emb q v) = Fredholm.Ambient.tv (emC X.L) q v.1 v.2 := by
  have h1 : dEmb E (emC X.L) q = (crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)).comp (dEmb E X.L.emb q) := by
    have h2 := mfderiv_comp q ((crdN X.N).differentiable (X.L.emb q)).mdifferentiableAt (hφ q)
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at h2
    exact h2
  rw [hatV_apply]
  exact Prod.ext rfl (congrArg (fun T : E →L[ℝ] (Fin X.N → ℝ) => T v.2) h1).symm

/-- The derivative after a linear isomorphism. -/
lemma d_cle {Y : NodedSurface} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (f : Y.S → V) (y : Y.S) (v : E2) :
    Y.d (fun z => L (f z)) y v = L (Y.d f y v) := by
  have k0 : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W) (f : Y.S → V), MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) f y →
      HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, W) (fun z => L (f z)) y ((L : V →L[ℝ] W) ∘L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f y : E2 →L[ℝ] V)) := fun L f hf =>
    (L.hasFDerivAt.hasMFDerivAt).comp y hf.hasMFDerivAt
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) f y
  · exact DFunLike.congr_fun (k0 L f hf).mfderiv v
  · have h1 : ¬MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, W) (fun z => L (f z)) y := fun h => hf (by
      have := (k0 L.symm _ h).mdifferentiableAt
      simpa using this)
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, W) (fun z => L (f z)) y : E2 →L[ℝ] W) v = L ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, V) f y : E2 →L[ℝ] V) v)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt h1]
    exact (map_zero L).symm

/-- The derivative does not change under a translation. -/
lemma d_shift {Y : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : Y.S → ℝ × V} {y : Y.S} (c : ℝ) (e : ∀ᶠ z in 𝓝 y, f z = ((g z).1 + c, (g z).2)) : Y.d f y = Y.d g y := by
  have k0 : ∀ {f g : Y.S → ℝ × V} (c : ℝ), (∀ᶠ z in 𝓝 y, f z = ((g z).1 + c, (g z).2)) → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) g y →
      HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) f y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) g y) := fun {f g} c e hg => by
    have h1 : HasFDerivAt (fun x : ℝ × V => (x.1 + c, x.2)) (ContinuousLinearMap.id ℝ (ℝ × V)) (g y) := by
      have := (hasFDerivAt_id (𝕜 := ℝ) (g y)).add_const ((c, 0) : ℝ × V)
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => Prod.ext rfl (add_zero _).symm)
    exact ((h1.hasMFDerivAt.comp y hg.hasMFDerivAt).congr_of_eventuallyEq e).congr_mfderiv (ContinuousLinearMap.id_comp _)
  by_cases hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) g y
  · exact (k0 c e hg).mfderiv
  · have h2 : ¬MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) f y := fun hf => hg (k0 (f := g) (g := f) (-c) (e.mono fun z hz => by rw [hz]; exact Prod.ext (add_neg_cancel_right _ _).symm rfl) hf).mdifferentiableAt
    exact (mfderiv_zero_of_not_mdifferentiableAt h2).trans (mfderiv_zero_of_not_mdifferentiableAt hg).symm

/-- **The derivative of the glued map** is the derivative of the glued building, in the coordinates. -/
lemma d_glW (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (e : E2) :
    (NodedSurface.sigma X.Y).d (glW X p) y e = (cvT X.N).symm (hatV E X.L.emb ((glued p hp).data.u (ChartData.pr p y)) ((glued p hp).dom.tmap (glued p hp).data.a (glued p hp).data.u (ChartData.pr p y)
      (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y e))) :=
  (d_cle (cvT X.N).symm _ y e).trans (congrArg (cvT X.N).symm (d_gluedAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good p hp) (isBuilding hp) (wAt_mem hp) hy hym e))

/-- The Cauchy–Riemann form of the glued building at the image of `y`, in the coordinates. -/
lemma tv_crSection (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2) :
    (cvT X.N).symm (hatV E X.L.emb ((glued p hp).data.u (ChartData.pr p y)) ((glued p hp).crSection δ (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v))) =
      (1 / 2 : ℝ) • ((NodedSurface.sigma X.Y).d (glW X p) y v + 𝒜.aK (wC X p y) ((NodedSurface.sigma X.Y).d (glW X p) y (jP X p y v))) := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  have hx := mem_hatDom hp
  have hqw : emC X.L ((glued p hp).data.u (ChartData.pr p y)) = wC X p y := congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp y hy (mid_subset_kept X.𝓕.𝔅 X.hB hx hym)))
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := below_eq_dom X.𝓕.𝔅 X.hB hx ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx) hym
  obtain ⟨n1, n2⟩ := proj_notMem (β := X.β) X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) hx (D.good p hp) (isBuilding hp) hy hym
  have h9 := Building.crSection_apply (α := glued p hp) (d := δ) (x := ChartData.pr p y) n1 n2 (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v)
  have h10 : MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y (jP X p y v) = _ := MultiDisks.D_J (X.𝓕.agrees_parO p) hd v
  rw [d_glW D hp hy hym, d_glW D hp hy hym, h9, h10, map_smul, map_add, map_smul, map_add, ← hqw]
  refine congrArg (fun z => (1 / 2 : ℝ) • (_ + z)) ?_
  rw [cvT_symm_hatV hφ, cvT_symm_hatV hφ, 𝒜.aK_of (𝒜.aP_tv _ _), 𝒜.A_tv]
  rfl

/-- The value of the section `s(p)`. -/
lemma evF_sec (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2) :
    evF 0 y (D.s p) (chP X p y v) = embC X.L.emb J.Jtilde ((glued p hp).data.u (ChartData.pr p y))
      ((glued p hp).crSection δ (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v)) := by
  refine (D.fibreEquiv_apply ⟨p, hp⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) ⟨D.s p, D.mem_fib ⟨p, hp⟩⟩ hym v).symm.trans ?_
  exact congrArg (fun ζ : (glued p hp).dom.S → E2 →L[ℝ] ℝ × E => embC X.L.emb J.Jtilde ((glued p hp).data.u (ChartData.pr p y)) (ζ (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v))) (D.cr ⟨p, hp⟩)

/-- The algebra at one point: a value `b` in the fibre at `u`, whose image under the change of the fibres has the same `(P, -K)` as the tangent vector `t`, is mapped to `t`. -/
lemma fibG_eq_of_upC (C : SecCoord X 𝒜 h) {w : Fin X.N → ℝ} {q q' : Q} (hw : emC X.L q = w) {χ : Pr X.B → ℝ} {b t : ℝ × (Fin X.N → ℝ)} (hb : 𝒜.aP (emC X.L q') b = b) (ht : 𝒜.aP w t = t)
    (e : upC 𝒜.aP 𝒜.aK w (fibG C w (emC X.L q') χ b) = upC 𝒜.aP 𝒜.aK w t) : fibG C w (emC X.L q') χ b = t := by
  subst hw
  have h0 : ∀ z z' : ℝ × (Fin X.N → ℝ), upC 𝒜.aP 𝒜.aK (emC X.L q) z = upC 𝒜.aP 𝒜.aK (emC X.L q) z' → 𝒜.aP (emC X.L q) z = 𝒜.aP (emC X.L q) z' := fun z z' e => by
    rw [upC_apply, upC_apply] at e; exact (Prod.mk.inj e).1
  have h4 := h0 _ _ e
  have h6 : ∀ G : (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ), 𝒜.aP (emC X.L q) * G = G * 𝒜.aP (emC X.L q') → 𝒜.aP (emC X.L q) (G b) = G b := fun G hG =>
    (DFunLike.congr_fun hG b).trans (congrArg G hb)
  have h7 := h6 _ (fibM_comm (M := chM C) (fibLaw_ambient 𝒜 q) (fibLaw_ambient 𝒜 q') χ)
  rw [← h7, h4, ht]

/-- The values of `A(p) s(p)`, in terms of the Cauchy–Riemann form of the glued building. -/
theorem FibreChange.value_sec_aux (Fc : FibreChange C) (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O ∩ Fc.𝒱) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2)
    (hv : Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z ∧ chP X p y v = (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y) :
    fibG C (wC X p y) (emC X.L (X.B.u y)) (Fc.χ y) (evM 𝒜 h y (Fc.A p (D.s p)) (chP X p y v)) = (cvT X.N).symm (hatV E X.L.emb ((glued p hp.1).data.u (ChartData.pr p y))
      ((glued p hp.1).crSection δ (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y v))) := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  have hyk := mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom hp.1) hym
  have hBA : Fc.B p (Fc.A p (D.s p)) = D.s p := Fc.B_A_fib D hp (D.mem_fib ⟨p, hp.1⟩)
  have hqw : emC X.L ((glued p hp.1).data.u (ChartData.pr p y)) = wC X p y := congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO p) (wAt_mem hp.1 y hy hyk))
  have h1 : crdL X.N (evF 0 y (Fc.B p (Fc.A p (D.s p))) (chP X p y v)) = upC 𝒜.aP 𝒜.aK (wC X p y) (fibG C (wC X p y) (emC X.L (X.B.u y)) (Fc.χ y) (evM 𝒜 h y (Fc.A p (D.s p)) (chP X p y v))) := by
    rcases hv with h0 | ⟨x, hx', z, hz, e, hv⟩
    · rw [h0]; exact Fc.B_core p hp _ y hy hyk h0 _
    · rw [hv]; exact Fc.B_disc p hp _ x hx' z hz y e hyk
  rw [hBA, evF_sec D hp.1 hym] at h1
  refine fibG_eq_of_upC C hqw (((mapBundle 𝒜 h).ev_mem_forms _).1.proj hy _) ?_ (h1.symm.trans ?_)
  · rw [cvT_symm_hatV hφ, ← hqw]; exact 𝒜.aP_tv _ _
  · rw [cvT_symm_hatV hφ, ← hqw]; exact crdL_embC hφ 𝒜 _ _

/-- **The values of `A(p) s(p)`** at the points with `s < R/2 + 1`: `fibG (η(χ_v v)) = ½ (T w(v) + K(w) T w(j_v v))`, on the core for every `v`, and on the discs for `v = ∂_s`. -/
theorem FibreChange.value_sec (Fc : FibreChange C) (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O ∩ Fc.𝒱) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (v : E2)
    (hv : Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z ∧ chP X p y v = (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y) :
    fibG C (wC X p y) (emC X.L (X.B.u y)) (Fc.χ y) (evM 𝒜 h y (Fc.A p (D.s p)) (chP X p y v)) =
      (1 / 2 : ℝ) • ((NodedSurface.sigma X.Y).d (glW X p) y v + 𝒜.aK (wC X p y) ((NodedSurface.sigma X.Y).d (glW X p) y (jP X p y v))) :=
  (Fc.value_sec_aux D hp hy hym v hv).trans (tv_crSection D hp.1 hy hym v)

/-! ## 2. The glued map on the core -/

variable (X) in
/-- **The points `y` of the core for the gluing parameters `a_i`**: `s < R/2 - 1` on every neck with `a_i ≠ 0`; compare `IsReadSection.eq_core`. -/
def IsLow (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : Prop :=
  ∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar p.1 i ≠ 0 → z.1 < glLength (hatPar p.1 i) / 2 - 1

/-- Points of a closed disc in polar coordinates. -/
lemma exists_polar_image {Y : NodedSurface} (φ : OpenPartialHomeomorph Y.S ℂ) {r : ℝ} {y : Y.S} (hy : y ∈ φ.symm '' closedBall 0 (Real.exp (-2 * Real.pi * r))) (h0 : y ≠ φ.symm 0) :
    ∃ z : ℝ × ℝ, r ≤ z.1 ∧ y = Y.polar φ z := by
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq (fun e : w = 0 => h0 (by rw [e]))
  refine ⟨p, ?_, by rw [← hp]; rfl⟩
  rw [mem_closedBall_zero_iff, ← hp, show ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) from by rw [expPolar, Complex.norm_exp]; simp, Real.exp_le_exp] at hw
  nlinarith [Real.pi_pos]

lemma neck_pt_ne {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) : y ≠ ((X.𝓕.𝔅.necks X.hB).φ (i, b)).symm 0 := fun e => hy (by
  rw [e, ← ((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.2.1, OpenPartialHomeomorph.left_inv _ ((X.𝓕.𝔅.necks X.hB).disk (i, b)).hol.1]; exact (X.𝓕.𝔅.necks X.hB).mem (i, b))

/-- These points satisfy `s < R/2 + 1`. -/
lemma IsLow.mid {p : X.Sp 0} {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X p y) : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1) := by
  by_contra hcon
  obtain ⟨i, h0, b, hz⟩ := Necks.of_notMem_below hcon
  obtain ⟨z, h2, e⟩ := exists_polar_image _ hz (neck_pt_ne hy i b)
  have := hl i b z e h0
  linarith

/-- The condition is open. -/
lemma IsLow.eventually {p : X.Sp 0} (hp : p.1 ∈ hatDom X.hB) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hl : IsLow X p y) : ∀ᶠ z in 𝓝 y, z ∉ (endSystem δ X.hB).pts ∧ IsLow X p z := by
  have h1 : y ∈ (X.𝓕.𝔅.necks X.hB).below (hatPar p.1) fun i => glLength (hatPar p.1 i) / 2 - 1 := by
    by_contra hcon
    obtain ⟨i, h0, b, hz⟩ := Necks.of_notMem_below hcon
    obtain ⟨z, h2, e⟩ := exists_polar_image _ hz (neck_pt_ne hy i b)
    have := hl i b z e h0
    linarith
  filter_upwards [(Necks.isOpen_below fun i h0 => by linarith [ten_lt (hatPar_mem hp) h0]).mem_nhds h1, (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl.mem_nhds hy] with y' h2 h3
  refine ⟨h3, fun i b z e h0 => ?_⟩
  by_contra hcon
  refine h2 i h0 b ⟨expPolar z, ?_, e.symm⟩
  rw [mem_closedBall_zero_iff, show ‖expPolar z‖ = Real.exp (-2 * Real.pi * z.1) from by rw [expPolar, Complex.norm_exp]; simp, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

/-- **On the core the coretraction with the average does not change the sections.** -/
theorem tot_coS {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ} (hρ : ∀ m, 0 ≤ ρ m) {ξ : (SecSp 𝒜 h) 0} (hd : ∀ j, C.T.rd j ξ ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j)
    {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hl : ∀ j b, ∀ z : ℝ × ℝ, y = pairPol X j b z → glE C.Λ (toRN (finrank ℝ E)) ρ α j (C.T.rd j ξ) ≠ 0 → z.1 ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) ρ α j (C.T.rd j ξ)) / 2 - 1) :
    SecSp.tot C.D (C.T.coS X.hβ ρ α ξ) y = SecSp.tot C.D ξ y := by
  by_cases hy' : ∀ q, y ∉ X.𝓕.𝔅.disc (pairPt (B := X.B) q)
  · exact C.T.tot_md_off _ _ y (fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))) hy'
  push Not at hy'
  obtain ⟨⟨j, b⟩, hq⟩ := hy'
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ × ℝ, 0 ≤ z.1 ∧ y = pairPol X j b z := by
    have h1 := chart_hol (𝔅 := X.𝓕.𝔅) (pairPt (j, b))
    exact exists_polar_image _ (by simpa using hq) fun e => hy (by rw [e, ← h1.2.1, OpenPartialHomeomorph.left_inv _ h1.1]; exact pairPt_mem_pts X (j, b))
  refine (C.T.tot_md _ _ j b z hz (fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h)))).trans ?_
  have h1 : hlf C.Λ (toRN (finrank ℝ E)) j b (coE C.Λ (toRN (finrank ℝ E)) X.hβ ρ α j (C.T.rd j ξ)) z = hlf C.Λ (toRN (finrank ℝ E)) j b (C.T.rd j ξ) z := by
    by_cases h0 : glE C.Λ (toRN (finrank ℝ E)) ρ α j (C.T.rd j ξ) = 0
    · rw [coE_zero X.hβ hρ (hd j) h0]
    · have h2 := hl j b z rfl h0
      have h3 := hlf_coE X.hβ hρ (hd j) h0 hz (by linarith)
      cases b
      · rw [h3.1, nkE, nk_low X.hβ _ _ _ _ h2]
      · refine tShift_injective _ (h3.2.trans ?_)
        rw [nkE, nk_up X.hβ _ _ _ _ h2]
  rw [h1, sub_self, show kL C.Λ (toRN (finrank ℝ E)) 𝒜 j (pairPol X j b z) 0 = 0 from by simpa using kL_smul (Λ := C.Λ) (c := toRN (finrank ℝ E)) (𝒜 := 𝒜) j (pairPol X j b z) 0 0, smul_zero, add_zero]

/-- For `s ≤ R/2 - 1` the glued map is the map before gluing. -/
theorem glueMap_low {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ X.hB X.N) 0} (hx' : x ∈ glueDom X.hB) {y : (NodedSurface.sigma X.Y).S}
    (hy : y ∉ (endSystem δ X.hB).pts) (hl : ∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar x i ≠ 0 → z.1 ≤ glLength (hatPar x i) / 2 - 1) :
    glueAt X.β X.𝓕.𝔅 X.L hk x y = shiftedMap X.𝓕.𝔅 X.L x y := by
  by_cases ha : y ∈ (X.𝓕.𝔅.necks X.hB).active (hatPar x)
  · obtain ⟨i, h0, b, hz⟩ : ∃ i, hatPar x i ≠ 0 ∧ ∃ b, y ∈ (X.𝓕.𝔅.necks X.hB).disc (i, b) := by
      simp only [Necks.active, mem_iUnion] at ha
      obtain ⟨i, h0, h1 | h1⟩ := ha
      exacts [⟨i, h0, true, h1⟩, ⟨i, h0, false, h1⟩]
    obtain ⟨z, h2, rfl⟩ := exists_polar_image (r := 0) ((X.𝓕.𝔅.necks X.hB).φ (i, b)) (by simpa [Necks.disc] using hz) (neck_pt_ne hy i b)
    have h3 := hl i b z rfl h0
    refine (glueMap_neckT X.𝓕.𝔅 X.L X.hB X.hβ hk hx' i h0 b (s := z.1) (t := z.2) h2 (by linarith)).trans ?_
    rw [X.hβ.one_of_le _ (by linarith), X.hβ.zero_of_ge (by linarith), one_smul, zero_smul, add_zero]
  · exact glueMap_core X.𝓕.𝔅 X.L hk X.hβ x (mem_core_of_notMem_active X.𝓕.𝔅 hx' ha)

/-- **On the core the glued map of `F(p)` is `e_y(E_n + h)`**, up to the shift of the floor. -/
theorem glW_core {p : (KSrc X 𝒜 h) 0} (hp : p ∈ kquad X 𝒜 h) {ρ₀ ρ₁ : ℝ} (hs : C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK p).1) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts)
    (hl : IsLow X (C.fwd (inclK p)) y) :
    glW X (C.fwd (inclK p)) y = ((C.S.map X.B.a y (SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y)).1 + gluedShift p.1.1 (flo X.hB y), (C.S.map X.B.a y (SecSp.tot C.D (kerIncl X 𝒜 h 0 p.1.2.2) y)).2) := by
  have hyp : y ∉ X.B.punct := fun h => hy ((mem_pts_iff X.hB).2 (Or.inl h))
  set ξ := kerIncl X 𝒜 h 0 p.1.2.2 with hξ
  have hO : SecSp.par (C.T.coS X.hβ p.1.1 p.1.2.1 ξ) ∈ C.M.O := hs.dom.1.1.2
  have h1 : SecSp.tot C.D (C.T.coS X.hβ p.1.1 p.1.2.1 ξ) y = SecSp.tot C.D ξ y := tot_coS hp hs.dom.1.1.1.2 hy fun j b z e h0 => by
    obtain ⟨i, b', e1, e2⟩ := exists_side (C := C) j b
    have := hl i b' z (e.trans (e1 z).symm) (by rwa [e2 p])
    rw [e2 p] at this; exact this.le
  have h2 := C.M.mapOf_fwd _ hO y hyp
  have hw := C.T.pre_mem X.hβ C.M hs.dom
  have hw' := mem_glueDom_of_tauDom hw
  have hx' := tauDom_subset_hatDom X.𝓕.𝔅 X.L X.hB X.hβ hw
  have e3 : ∀ i, hatPar (C.T.pre X.hβ C.M (inclK p).1) i = hatPar (C.fwd (inclK p)).1 i := fun i => (glPar_tau (hβ := X.hβ) i.1).symm
  have hl' : ∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.T.pre X.hβ C.M (inclK p).1) i ≠ 0 → z.1 ≤ glLength (hatPar (C.T.pre X.hβ C.M (inclK p).1) i) / 2 - 1 := fun i b z e h0 => by
    rw [e3] at h0 ⊢; exact (hl i b z e h0).le
  have hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (C.T.pre X.hβ C.M (inclK p).1)) := below_eq_dom X.𝓕.𝔅 X.hB hx' ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx') (IsLow.mid (p := (C.T.pre X.hβ C.M (inclK p).1, p.2)) hy fun i b z e h0 => by change hatPar (C.T.pre X.hβ C.M (inclK p).1) i ≠ 0 at h0; change z.1 < glLength (hatPar (C.T.pre X.hβ C.M (inclK p).1) i) / 2 - 1; rw [e3] at h0 ⊢; exact hl i b z e h0)
  have h3 : gluedAt X.𝓕.𝔅 X.L X.hB X.β (X.𝓕.agrees_parO (C.fwd (inclK p))) (C.fwd (inclK p)).1 y = _ := (glueAt_tau (hβ := X.hβ) (X.𝓕.agrees_parO (C.fwd (inclK p))) hw hd hyp).trans (glueMap_low _ hw' hy hl')
  rw [glW, h3, shiftedMap_apply X.𝓕.𝔅 X.L _ hyp]
  refine (congrArg (fun w => (cvT X.N).symm (tShift (gluedShift p.1.1 (flo X.hB y)) w)) (h2.trans (congrArg (fun t => cvT X.N (C.S.map X.B.a y t)) h1))).trans ?_
  rfl

/-! ## 3. The value of the filled section -/

variable (C) in
/-- **The map with the value `e_y(E_n + h')`** for the section `h'` after the retraction with fixed parameters. -/
def coreW (p : (KSrc X 𝒜 h) 0) (y : (NodedSurface.sigma X.Y).S) : ℝ × (Fin X.N → ℝ) := C.S.map X.B.a y (SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C p).1.2.2) y)

/-- The gluing parameters of the necks do not change under the retraction with fixed parameters. -/
theorem hatPar_kfix (p : (KSrc X 𝒜 h) 0) : hatPar (C.fwd (inclK (kfix C p))).1 = hatPar (C.fwd (inclK p)).1 := by
  refine funext fun i => glPar_congr (fun j => ?_) i.1
  refine (C.T.pairGl_toG X.hβ C.M (inclK (kfix C p)).1 j).trans (Eq.trans ?_ (C.T.pairGl_toG X.hβ C.M (inclK p).1 j).symm)
  rw [inclK_kfix]
  exact (C.T.glE_rd_md _ _ j).trans (glE_pjE C)

variable (X) in
/-- The complex structure `j_v` for the parameter `v`. -/
abbrev jV (v : X.𝓕.DefPar) (y : (NodedSurface.sigma X.Y).S) : E2 →L[ℝ] E2 := (X.strJ v).J y

variable (X) in
/-- The map `χ_v` with `χ_v j_v = j χ_v`. -/
abbrev chV (v : X.𝓕.DefPar) (y : (NodedSurface.sigma X.Y).S) : E2 →L[ℝ] E2 := shiftJ (NodedSurface.sigma X.Y).j (X.strJ v) y

/-- **Near the centre the retraction with fixed parameters has values in the model, and `F` of these values is in the domain of the change of the fibres.** -/
theorem eventually_kfix (Fc : FibreChange C) {ρ₀ ρ₁ : ℝ} (h1 : 0 < ρ₀) (h2 : 0 < ρ₁) {N : Set (X.Sp 0)} (hN : N ∈ 𝓝 X.center) : ∀ᶠ p in 𝓝[kquad X 𝒜 h] (kcen X 𝒜 h),
    kfix C p ∈ C.kcore ∧ C.fwd (inclK (kfix C p)) ∈ X.O ∩ Fc.𝒱 ∧ C.fwd (inclK (kfix C p)) ∈ N ∧ C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1 := by
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (inclK (X := X) (𝒜 := 𝒜) (h := h)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[quad X 𝒜 h] (cen X 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := continuous_inclK.tendsto (kcen X 𝒜 h)
    rw [inclK_kcen C] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨R, W, w1, w2, w3, -, r1, r2, r3, r4, -⟩ := exists_retraction_fix C (𝒰' := univ) univ_mem
  have hR : ContinuousWithinAt R (W ∩ kquad X 𝒜 h) (kcen X 𝒜 h) := by
    have := (R.isScSmooth 1).isSc0.continuousOn_base
    rw [← w2]; exact this _ (by rw [w2]; exact ⟨w3, fun _ => le_rfl⟩)
  have hR0 : R (kcen X 𝒜 h) = kcen X 𝒜 h := (r1 _).trans (kfix_eq_self C (C.projK_mem_kcore C.cen_mem_core))
  have hk : Tendsto (kfix C) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 : Tendsto R (𝓝[W ∩ kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 (kcen X 𝒜 h)) := by have := hR.tendsto; rwa [hR0] at this
    rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (w1.mem_nhds w3))] at h1
    exact h1.congr r1
  have hc : ∀ᶠ p in 𝓝[kquad X 𝒜 h] (kcen X 𝒜 h), kfix C p ∈ C.kcore := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (w1.mem_nhds w3)] with p a1 a2
    have h1 : R p ∈ R.retract := R.apply_mem_retract (by rw [w2]; exact ⟨a2, a1⟩)
    rw [r4, r1] at h1; exact h1.2
  have hF : Tendsto (fun p => C.fwd (inclK p)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 X.center) := by
    have h3 : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (C.T.toG X.hβ C.M (inclK p).1, (inclK p).2)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 (ctr X.v₀, (cen X 𝒜 h).2)) :=
      ((C.T.tendsto_toG X.hβ C.M X.h₀).comp ht).prodMk_nhds ((continuous_snd.tendsto _).comp (hi.mono_right nhdsWithin_le_nhds))
    exact h3
  filter_upwards [hc, (hi.comp hk).eventually C.eventually_fwd, (hF.comp hk).eventually (inter_mem Fc.nhds hN), (ht.comp hk).eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ h1 h2)] with p b1 b2 b3 b4
  exact ⟨b1, ⟨(b2.2 (C.mem_kcore_iff.1 b1)).1, b3.1⟩, b3.2, b4⟩

/-- **The value formula for the filled section on the core.** Near the centre, for `y` off the discs, or with `s < R/2 - 1` on every neck with `a ≠ 0`: `fibG(w, u, χ) (f(p)(y)(χ_v e)) = ½ (T W(e) + K(w) T W(j_v e))`, with `W(y) = e_y(E_n(y) + h'(y))` and
`h'` the section after the retraction with fixed parameters, `w` the component of `W(y)` in `ℝᴺ`. On the core this holds for every `e`, and on the discs for `e = ∂_s`. -/
theorem IsReadSection.value_core {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) :
    ∀ᶠ p in 𝓝[kquad X 𝒜 h] (kcen X 𝒜 h), ∀ y ∉ (endSystem δ X.hB).pts, IsLow X (C.fwd (inclK p)) y → ∀ v : E2,
      (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z ∧ chV X p.2 y v = (NodedSurface.sigma X.Y).ds (X.𝓕.𝔅.chart x) y) →
      fibG C (coreW C p y).2 (emC X.L (X.B.u y)) (Fc.χ y) (evM 𝒜 h y (f p) (chV X p.2 y v)) =
        (1 / 2 : ℝ) • ((NodedSurface.sigma X.Y).d (coreW C p) y v + 𝒜.aK (coreW C p y).2 ((NodedSurface.sigma X.Y).d (coreW C p) y (jV X p.2 y v))) := by
  filter_upwards [eventually_kfix Fc one_pos one_pos univ_mem, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hf.isOpen.mem_nhds hf.cen_mem)] with p ⟨a1, a2, _, a3⟩ a4 a5 y hy hl v hv
  have hl' : IsLow X (C.fwd (inclK (kfix C p))) y := by rw [IsLow, hatPar_kfix]; exact hl
  rw [hf.eq_core p ⟨a5, a4⟩ y hy fun i b z e h0 => (hl i b z e h0).le]
  have hq : (MultiDisks.withK (X.str (C.fwd (inclK (kfix C p))))).j = X.strJ p.2 := withK_str a2.1
  have h1 := Fc.value_sec D a2 hy (hl'.mid hy) v (by rw [chP, hq]; exact hv)
  rw [chP, jP, hq] at h1
  have h2 : wC X (C.fwd (inclK (kfix C p))) y = (coreW C p y).2 := congrArg Prod.snd (glW_core (C := C) a1.1 a3 hy hl')
  have h3 : ∀ e, (NodedSurface.sigma X.Y).d (glW X (C.fwd (inclK (kfix C p)))) y e = (NodedSurface.sigma X.Y).d (coreW C p) y e := by
    have h4 : ∀ᶠ z in 𝓝 y, glW X (C.fwd (inclK (kfix C p))) z = ((coreW C p z).1 + gluedShift p.1.1 (flo X.hB y), (coreW C p z).2) := by
      filter_upwards [hl'.eventually (mem_hatDom a2.1) hy, flo_near X.hB y] with z b1 b2
      refine (glW_core (C := C) a1.1 a3 b1.1 b1.2).trans ?_
      rw [b2]; rfl
    exact fun e => DFunLike.congr_fun (d_shift _ h4) e
  rw [h2, h3, h3] at h1
  exact h1

end SFT.Filler
