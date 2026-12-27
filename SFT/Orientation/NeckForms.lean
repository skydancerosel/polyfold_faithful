import SFT.Orientation.NeckSections
import SFT.Building.EndParametrix

/-!
# The gluing map of the forms on a surface with necks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4.

`X'` is a surface with necks, obtained from `X` (`NeckSurf`). A form on `X` is read at a puncture by its value on `∂_s`, multiplied by `2`. On the neck with the coordinate `(s, t)` the vector field `∂_s` is `∂_s` at the first puncture and `-∂_s` at the second one. The two functions are glued by the matrix of the cut-off functions, without constants.

* `NeckSurf.vs`: the vector field `∂_s` on the necks; **`NeckSurf.D_vs`**: its image under `τ`.
* `NeckSurf.exists_glueF`, `NeckSurf.exists_unglueF`, `NeckSurf.exists_readNeckF`: forms with given values.
* **`NeckSurf.exists_Γ`**: the linear isomorphism `ξ ↦ (glued form, anti-glued forms)`, with its values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}

/-- An anti-linear map is determined by its value on `∂_s`. -/
theorem anti_ext {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (h0 : φ y ≠ 0) {K : F →L[ℝ] F} {T T' : E2 →L[ℝ] F} (hT : ∀ v, T (X.j.J y v) = -K (T v)) (hT' : ∀ v, T' (X.j.J y v) = -K (T' v)) (h : T (X.ds φ y) = T' (X.ds φ y)) : T = T' :=
  ContinuousLinearMap.ext fun v => by
    have hc : (-2 * Real.pi * φ y : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) h0
    have e : v = X.vec φ y (X.dφ φ y v / (-2 * Real.pi * φ y) * (-2 * Real.pi * φ y)) := by rw [div_mul_cancel₀ _ hc, hφ.vec_dφ hy]
    rw [e, anti_mul hT hφ hy, anti_mul hT' hφ hy]; exact congrArg _ h

theorem BunLoc.pullF_anti (c : BunLoc B B') {ξ : X.S → E2 →L[ℝ] F} (hξ : B.IsForm ξ) {y : X'.S} (hy : y ∈ c.τ.source) (hW : y ∉ W'.pts) (v : E2) : c.pullF ξ y (X'.j.J y v) = -B'.K y (c.pullF ξ y v) := by
  have hW1 := c.notMem hy hW
  change c.M y (ξ (c.τ y) (c.D y (X'.j.J y v))) = -B'.K y (c.M y (ξ (c.τ y) (c.D y v)))
  rw [c.D_J hy, hξ.anti _ hW1, map_neg, c.K y hy hW _ (hξ.proj hW1 _)]

/-- `pullF`, as a linear map of the value. -/
def BunLoc.pullL (c : BunLoc B B') (y : X'.S) : (E2 →L[ℝ] F) →L[ℝ] E2 →L[ℝ] F := ContinuousLinearMap.postcomp E2 (c.M y) ∘L ContinuousLinearMap.precomp F (c.D y)

open Classical in
/-- `pushF`, as a linear map of the function. -/
def _root_.SFT.EndSystem.EndBundle.Frame.pushL {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : X.S → ℝ) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (y : X.S) : Mdl.Sp V k hd →L[ℝ] E2 →L[ℝ] F :=
  if y ∈ W.pts then 0 else B.antiForm Φ.φ y ∘L (χ y • (Φ.Λ y ∘L Mdl.pvalL hk (Φ.φ y)))

theorem _root_.SFT.EndSystem.EndBundle.Frame.pushL_apply {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : X.S → ℝ) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (y : X.S) : Φ.pushL χ hk y u = Φ.pushF χ hk u y := by
  unfold Frame.pushL Frame.pushF; split_ifs <;> rfl

lemma val_smul' {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (c : ℝ) (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (c • u) p = c • Mdl.val hk u p := map_smul (Mdl.valL hk p) c u

/-- The sign of `∂_s` at the two punctures. -/
def sg (b : Bool) : ℝ := bif b then 1 else -1

lemma sg_sg (b : Bool) {T : Type*} [AddCommGroup T] [Module ℝ T] (v : T) : sg b • sg b • v = v := by cases b <;> simp [sg]

namespace NeckSurf

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type*} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {b : Bool} {i : 𝒩} {q : ℝ × ℝ}

/-! ## 1. The vector field `∂_s` on the necks -/

/-- The vector field `∂_s` on the neck `i`. -/
def vs (i : 𝒩) (y : X'.S) : E2 := (N.θ i).symm.D ((N.θ i).τ y) (X.ds (Φ true i).φ ((N.θ i).τ y))

variable {N}

lemma D_θ {y : X'.S} (hy : y ∈ (N.θ i).τ.source) : (N.θ i).D y (N.vs i y) = X.ds (Φ true i).φ ((N.θ i).τ y) := by
  have h := (N.θ i).D_symm ((N.θ i).τ.map_source hy) (X.ds (Φ true i).φ ((N.θ i).τ y))
  rwa [(N.θ i).τ.left_inv hy] at h

lemma θ_ne {y : X'.S} (hy : y ∈ (N.θ i).τ.source) : (Φ true i).φ ((N.θ i).τ y) ≠ 0 := (Φ true i).ne_zero (θ_mem hy).1 (θ_mem hy).2

/-- An anti-linear map at a point of a neck is determined by its value on `∂_s`. -/
theorem ext_vs {y : X'.S} (hy : y ∈ (N.θ i).τ.source) {K : F →L[ℝ] F} {T T' : E2 →L[ℝ] F} (hT : ∀ v, T (X'.j.J y v) = -K (T v)) (hT' : ∀ v, T' (X'.j.J y v) = -K (T' v)) (h : T (N.vs i y) = T' (N.vs i y)) : T = T' := by
  have hz := (N.θ i).τ.map_source hy
  have key : ∀ {T : E2 →L[ℝ] F}, (∀ v, T (X'.j.J y v) = -K (T v)) → ∀ v, (T ∘L (N.θ i).symm.D ((N.θ i).τ y)) (X.j.J ((N.θ i).τ y) v) = -K ((T ∘L (N.θ i).symm.D ((N.θ i).τ y)) v) := fun {T} hT v => by
    have h1 := (N.θ i).symm.D_J hz v
    rw [show (N.θ i).symm.τ ((N.θ i).τ y) = y from (N.θ i).τ.left_inv hy] at h1
    change T ((N.θ i).symm.D _ _) = _
    rw [h1, hT]; rfl
  have e := anti_ext (Φ true i).hφ ((Φ true i).sub (θ_mem hy).1) (θ_ne hy) (key hT) (key hT') h
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := congrArg (fun S : E2 →L[ℝ] F => S ((N.θ i).D y v)) e
  change T ((N.θ i).symm.D _ _) = T' ((N.θ i).symm.D _ _) at h2
  rwa [(N.θ i).symm_D hy] at h2

/-- **`τ` takes `∂_s` to `∂_s` at the first and to `-∂_s` at the second puncture.** -/
theorem D_vs (hq : |q.1| < 6) (h2 : (pos b (R i) q).1 < R i - 1) : a.D (N.pt i q) (N.vs i (N.pt i q)) = sg b • X.ds (Φ b i).φ (N.ed b i q) := by
  have hy := pt_mem (N := N) (i := i) hq
  obtain ⟨c0, c1, -⟩ := N.core b i q (lt_pos hq b) h2
  have hT := lt_pos (i := i) (R := R) hq true
  cases b
  · have hF := lt_pos (i := i) (R := R) hq false
    have hU : (N.θ i).τ (N.pt i q) ∈ cap (Φ true i) (R i + 1) := by
      rw [θ_pt hq]; refine (ed_mem_cap hT).2 ?_
      have h3 : R i - q.1 < R i - 1 := h2
      change _ < q.1 + R i; linarith
    have hs : a.τ (N.pt i q) = N.ed false i q := c1
    have hsF : N.ed false i q ∈ (Φ false i).φ.source := (Φ false i).sub (ed_mem_U hF)
    have hsT : (N.θ i).τ (N.pt i q) ∈ (Φ true i).φ.source := (Φ true i).sub (θ_mem hy).1
    set c := expPolar (2 * R i, 0) with hc
    have e : (a.τ.trans (Φ false i).φ) =ᶠ[𝓝 (N.pt i q)] fun z => c * ((N.θ i).τ.trans (Φ true i).φ z)⁻¹ := by
      filter_upwards [(N.θ i).τ.open_source.mem_nhds hy, ((N.θ i).τ.continuousAt hy).preimage_mem_nhds ((isOpen_cap _).mem_nhds hU)] with z h3 h4
      obtain ⟨r, hr, rfl⟩ := exists_pt h3
      have h5 : (N.θ i).τ (N.pt i r) ∈ cap (Φ true i) (R i + 1) := h4
      rw [θ_pt hr] at h5
      have h6 : R i + 1 < r.1 + R i := (ed_mem_cap (lt_pos hr true)).1 h5
      have h7 := (N.core false i r (lt_pos hr false) (by change R i - r.1 < R i - 1; linarith)).2.1
      change (Φ false i).φ (a.τ (N.pt i r)) = c * ((Φ true i).φ ((N.θ i).τ (N.pt i r)))⁻¹
      rw [show a.τ (N.pt i r) = N.ed false i r from h7, θ_pt hr, φ_ed (lt_pos hr false), φ_ed (lt_pos hr true), eq_mul_inv_iff_mul_eq₀ (expPolar_ne_zero _), ← GWMemoir.General.expPolar_add]
      refine congrArg expPolar (Prod.ext ?_ (neg_add_cancel _))
      change R i - r.1 + (r.1 + R i) = _; ring
    have d1 := a.hasD_chart (Φ false i).hφ c0 (show a.τ (N.pt i q) ∈ _ by rw [hs]; exact hsF)
    have d2 := (N.θ i).triv.hasD_chart (Φ true i).hφ hy hsT
    have n0 : (Φ true i).φ ((N.θ i).τ (N.pt i q)) ≠ 0 := θ_ne hy
    have d3 : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => c * z⁻¹) ((ContinuousLinearMap.toSpanSingleton ℂ (c * -(((Φ true i).φ ((N.θ i).τ (N.pt i q))) ^ 2)⁻¹)).restrictScalars ℝ) ((Φ true i).φ ((N.θ i).τ (N.pt i q))) := ((hasDerivAt_inv n0).const_mul c).hasFDerivAt.restrictScalars ℝ
    have d4 := (d3.hasMFDerivAt.comp (N.pt i q) d2).congr_of_eventuallyEq e
    have d5 := congrArg (fun T : E2 →L[ℝ] ℂ => T (N.vs i (N.pt i q))) (hasMFDerivAt_unique d1 d4)
    change X.dφ (Φ false i).φ (a.τ (N.pt i q)) (a.D (N.pt i q) (N.vs i (N.pt i q))) = X.dφ (Φ true i).φ ((N.θ i).τ (N.pt i q)) ((N.θ i).D (N.pt i q) (N.vs i (N.pt i q))) • (c * -(((Φ true i).φ ((N.θ i).τ (N.pt i q))) ^ 2)⁻¹) at d5
    rw [D_θ hy, NodedSurface.ds, (Φ true i).hφ.dφ_vec hsT, hs] at d5
    have e1 : (Φ false i).φ (N.ed false i q) = c * ((Φ true i).φ ((N.θ i).τ (N.pt i q)))⁻¹ := by rw [← hs]; exact e.self_of_nhds
    have d6 := (Φ false i).hφ.vec_dφ hsF (a.D (N.pt i q) (N.vs i (N.pt i q)))
    rw [← d6, d5, NodedSurface.ds, e1, ← map_smul]
    congr 1
    simp only [sg, cond_false, smul_eq_mul, neg_smul, one_smul]
    field_simp
  · have hU : ‖(Φ true i).φ ((N.θ i).τ (N.pt i q))‖ > Real.exp (-2 * Real.pi * (R i - 1)) := by
      rw [θ_pt hq, φ_ed hT, GWMemoir.norm_expPolar]
      exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    have hsT : (N.θ i).τ (N.pt i q) ∈ (Φ true i).φ.source := (Φ true i).sub (θ_mem hy).1
    have e : a.τ =ᶠ[𝓝 (N.pt i q)] (N.θ i).τ := by
      have hc : ContinuousAt (fun z => ‖(Φ true i).φ ((N.θ i).τ z)‖) (N.pt i q) := (((Φ true i).φ.continuousAt hsT).comp ((N.θ i).τ.continuousAt hy)).norm
      filter_upwards [(N.θ i).τ.open_source.mem_nhds hy, hc.eventually (lt_mem_nhds hU)] with z h3 h4
      obtain ⟨r, hr, rfl⟩ := exists_pt h3
      rw [θ_pt hr, φ_ed (lt_pos hr true), GWMemoir.norm_expPolar, Real.exp_lt_exp] at h4
      have h5 : (pos true (R i) r).1 < R i - 1 := by nlinarith [Real.pi_pos]
      rw [θ_pt hr]; exact (N.core true i r (lt_pos hr true) h5).2.1
    have h3 : a.D (N.pt i q) = (N.θ i).D (N.pt i q) := e.mfderiv_eq
    rw [h3, D_θ hy, θ_pt hq]; exact (one_smul ℝ _).symm

/-! ## 2. Forms with given values -/

section Values

variable {ℓ m k : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i)

theorem pushF_mem' {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (e : k = ℓ + m) {δ : ℝ} (eδ : W.w m Φ.x = δ) {hδ : 0 ≤ δ} (hk : 2 ≤ k) (u : Mdl.Sp V k hδ) :
    Φ.pushF χ.χ hk u ∈ B.forms ℓ m := by subst e eδ; exact Φ.pushF_mem χ hℓ u

/-- The value of the form `Λ u ds` at a puncture. -/
lemma pushF_ed (hk : 2 ≤ k) (u : Mdl.Sp (V i) k (hδ i)) (hq : R i - 6 < (pos b (R i) q).1) : (Φ b i).pushF (N.χ b i).χ hk (toEnd (V i) k (hδ i) b (R i) u) (N.ed b i q) (X.ds (Φ b i).φ (N.ed b i q)) = (Φ b i).Λ (N.ed b i q) (Mdl.val hk u q) := by
  rw [(Φ b i).pushF_ds _ hk _ (ed_mem_U hq) (ed_notMem hq), Frame.push, N.χ_one b i _ ((ed_mem_cap hq).2 hq), one_smul, pval_ed hδ hk u hq]

/-- `Λ u ds` on the neck, as a form which is carried along `θ`. -/
lemma pullF_pushF (hk : 2 ≤ k) (u : Mdl.Sp (V i) k (hδ i)) (hq : |q.1| < 6) :
    (N.loc i).pullF ((Φ true i).pushF (N.χ true i).χ hk (toEnd (V i) k (hδ i) true (R i) u)) (N.pt i q) (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val hk u q) := by
  have h := lt_pos (i := i) (R := R) hq true
  change N.Λ i _ ((Φ true i).Λ' ((N.θ i).τ (N.pt i q)) ((Φ true i).pushF _ hk _ ((N.θ i).τ (N.pt i q)) ((N.θ i).D (N.pt i q) (N.vs i (N.pt i q))))) = _
  rw [D_θ (pt_mem hq), θ_pt hq, pushF_ed hδ hk u h, (Φ true i).inv _ (ed_mem_U h) (ed_notMem h)]

variable (hℓ : 2 ≤ ℓ) (ek : k = ℓ + m) (hk : 2 ≤ k) (eδ : ∀ b i, W.w m (Φ b i).x = δ i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

include N ek eδ in
/-- **Gluing of forms**, as `exists_glue`. -/
theorem exists_glueF (H : E →L[ℝ] (B.sp ℓ hℓ) m) (u : ∀ i, E →L[ℝ] Mdl.Sp (V i) k (hδ i)) (hu : ∀ x b i q, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u i x) q) = sg b • B.ev hℓ m (N.ed b i q) (H x) (X.ds (Φ b i).φ (N.ed b i q))) :
    ∃ G : E →L[ℝ] (B'.sp ℓ hℓ) m, (∀ x, ∀ y ∈ a.τ.source, B'.ev hℓ m y (G x) = B.ev hℓ m (a.τ y) (H x) ∘L a.D y) ∧ ∀ x i q, |q.1| < 6 → B'.ev hℓ m (N.pt i q) (G x) (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val hk (u i x) q) := by
  let f : Option 𝒩 → X'.S → E →L[ℝ] E2 →L[ℝ] F := fun o y => o.elim (ContinuousLinearMap.precomp F (a.D y) ∘L B.ev hℓ m (a.τ y) ∘L H) fun i => (N.loc i).pullL y ∘L (Φ true i).pushL (N.χ true i).χ hk ((N.θ i).τ y) ∘L toEnd (V i) k (hδ i) true (R i) ∘L u i
  let P : ∀ i, E → X.S → E2 →L[ℝ] F := fun i x => (Φ true i).pushF (N.χ true i).χ hk (toEnd (V i) k (hδ i) true (R i) (u i x))
  have hP : ∀ i x, P i x ∈ B.forms ℓ m := fun i x => pushF_mem' _ _ hℓ ek (eδ true i) hk _
  have hf : ∀ i x y, f (some i) y x = (N.loc i).pullF (P i x) y := fun i x y => congrArg ((N.loc i).pullL y) ((Φ true i).pushL_apply _ hk _ _)
  have key : ∀ x i, ∀ y ∈ a.τ.source, y ∈ (N.θ i).τ.source → f none y x = f (some i) y x := fun x i y hy hi => by
    have hW : y ∉ W'.pts := N.free i y hi
    rw [hf]
    refine ext_vs hi (K := B'.K y) ((BunLoc.ofSurf a).pullF_anti (B.ev_mem_forms (H x)).1 hy hW) ((N.loc i).pullF_anti (hP i x).1 hi hW) ?_
    obtain ⟨q, hq, rfl⟩ := exists_pt hi
    obtain ⟨b, hb⟩ := side hq hy
    obtain ⟨-, c1, c2⟩ := N.core b i q (lt_pos hq b) hb
    refine Eq.trans ?_ (pullF_pushF hδ hk (u i x) hq).symm
    change B.ev hℓ m (a.τ (N.pt i q)) (H x) (a.D _ _) = _
    rw [D_vs hq hb, map_smul, show a.τ (N.pt i q) = N.ed b i q from c1, ← hu x b i q (lt_pos hq b) hb, show N.Λ i (N.pt i q) = _ from c2]; rfl
  obtain ⟨G, hG⟩ := exists_clm_patch (O := fun o : Option 𝒩 => o.elim a.τ.source fun i => (N.θ i).τ.source) N.cover' f (fun y => B'.ev hℓ m y) (fun u v h => B'.ev_inj h) fun x => by
    refine exists_form_patch hℓ N.cover' N.isOpen_cover (f := fun o y => f o y x) (fun o o' y hy hy' => ?_) fun o y hy => ?_
    · rcases o with _ | i <;> rcases o' with _ | i'
      · rfl
      · exact key x i' y hy hy'
      · exact (key x i y hy' hy).symm
      · by_cases h : i = i'
        · subst h; rfl
        · exact absurd hy' (disjoint_left.1 (N.disj i i' h) hy)
    · rcases o with _ | i
      · exact (BunLoc.ofSurf a).formAt_pullF (fun z hz v => (B.ev_mem_forms (H x)).1.proj hz v) hy (formAt_of_mem (B.ev_mem_forms (H x)) _)
      · exact ((N.loc i).formAt_pullF (fun z hz v => (hP i x).1.proj hz v) hy (formAt_of_mem (hP i x) _)).congr (Eventually.of_forall fun z => hf i x z)
  refine ⟨G, fun x y hy => hG x none y hy, fun x i q hq => ?_⟩
  rw [hG x (some i) _ (pt_mem hq), hf]; exact pullF_pushF hδ hk _ hq

include N ek eδ in
/-- **The way back for forms**, as `exists_unglue`. -/
theorem exists_unglueF (g : E →L[ℝ] (B'.sp ℓ hℓ) m) (u : Bool → ∀ i, E →L[ℝ] Mdl.Sp (V i) k (hδ i)) (hu : ∀ x b i q, R i - 3 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → N.Λ i (N.pt i q) (Mdl.val hk (u b i x) q) = B'.ev hℓ m (N.pt i q) (g x) (N.vs i (N.pt i q))) :
    ∃ H : E →L[ℝ] (B.sp ℓ hℓ) m, (∀ x, ∀ y ∈ a.τ.target, B.ev hℓ m y (H x) = B'.ev hℓ m (a.τ.symm y) (g x) ∘L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm y : E2 →L[ℝ] E2)) ∧
      ∀ x b i q, R i - 3 < (pos b (R i) q).1 → sg b • B.ev hℓ m (N.ed b i q) (H x) (X.ds (Φ b i).φ (N.ed b i q)) = (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u b i x) q) := by
  let f : Option (Bool × 𝒩) → X.S → E →L[ℝ] E2 →L[ℝ] F := fun o y => o.elim (ContinuousLinearMap.precomp F (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm y : E2 →L[ℝ] E2) ∘L B'.ev hℓ m (a.τ.symm y) ∘L g) fun c =>
    sg c.1 • ((Φ c.1 c.2).pushL (N.χ c.1 c.2).χ hk y ∘L toEnd (V c.2) k (hδ c.2) c.1 (R c.2) ∘L u c.1 c.2)
  let P : Bool → ∀ i, E → X.S → E2 →L[ℝ] F := fun b i x => sg b • (Φ b i).pushF (N.χ b i).χ hk (toEnd (V i) k (hδ i) b (R i) (u b i x))
  have hP : ∀ b i x, P b i x ∈ B.forms ℓ m := fun b i x => Submodule.smul_mem _ _ (pushF_mem' _ _ hℓ ek (eδ b i) hk _)
  have hf : ∀ b i x y, f (some (b, i)) y x = P b i x y := fun b i x y => congrArg (sg b • ·) ((Φ b i).pushL_apply _ hk _ _)
  have fs : ∀ x b i q, R i - 3 < (pos b (R i) q).1 → P b i x (N.ed b i q) (X.ds (Φ b i).φ (N.ed b i q)) = sg b • (Φ b i).Λ (N.ed b i q) (Mdl.val hk (u b i x) q) := fun x b i q hq => by
    have h := pushF_ed (N := N) hδ hk (u b i x) (b := b) (q := q) (by linarith)
    rw [← h]; rfl
  have key : ∀ x b i, ∀ y ∈ a.τ.target, y ∈ cap (Φ b i) (R i - 3) → f none y x = f (some (b, i)) y x := fun x b i y hy hi => by
    obtain ⟨q, h1, h2, h3, rfl, h5⟩ := N.exists_ed hy (by linarith) hi
    have hq : R i - 6 < (pos b (R i) q).1 := by linarith
    have hW : N.ed b i q ∉ W.pts := ed_notMem hq
    rw [hf]
    refine anti_ext (Φ b i).hφ ((Φ b i).sub (ed_mem_U hq)) ((Φ b i).ne_zero (ed_mem_U hq) hW) (K := B.K (N.ed b i q)) ((BunLoc.ofSurf a).symm.pullF_anti (B'.ev_mem_forms (g x)).1 hy hW) (fun v => (hP b i x).1.anti _ hW v) ?_
    rw [fs x b i q h2]
    obtain ⟨c0, c1, c2⟩ := N.core b i q hq h3
    have d1 := D_vs (N := N) h1 h3
    have d2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (a.τ (N.pt i q)) : E2 →L[ℝ] E2) (a.D (N.pt i q) (N.vs i (N.pt i q))) = N.vs i (N.pt i q) := a.symm_D c0 _
    rw [d1, show a.τ (N.pt i q) = N.ed b i q from c1] at d2
    have d3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (N.ed b i q) : E2 →L[ℝ] E2) (X.ds (Φ b i).φ (N.ed b i q)) = sg b • N.vs i (N.pt i q) := by
      have e := ContinuousLinearMap.map_smul (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (N.ed b i q) : E2 →L[ℝ] E2) (sg b) (X.ds (Φ b i).φ (N.ed b i q))
      exact (sg_sg b _).symm.trans (congrArg (sg b • ·) (e.symm.trans d2))
    change B'.ev hℓ m (a.τ.symm _) (g x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm (N.ed b i q) : E2 →L[ℝ] E2) _) = _
    rw [d3, h5, map_smul, ← hu x b i q h2 h3, show N.Λ i (N.pt i q) = _ from c2]; rfl
  obtain ⟨H, hH⟩ := exists_clm_patch (O := fun o : Option (Bool × 𝒩) => o.elim a.τ.target fun c => cap (Φ c.1 c.2) (R c.2 - 3)) N.cover'' f (fun y => B.ev hℓ m y) (fun u v h => B.ev_inj h) fun x => by
    refine exists_form_patch hℓ N.cover'' (fun o => ?_) (f := fun o y => f o y x) (fun o o' y hy hy' => ?_) fun o y hy => ?_
    · cases o
      · exact a.τ.open_target
      · exact isOpen_cap _
    · rcases o with _ | c <;> rcases o' with _ | c'
      · rfl
      · exact key x c'.1 c'.2 y hy hy'
      · exact (key x c.1 c.2 y hy' hy).symm
      · by_cases h : c = c'
        · subst h; rfl
        · exact absurd (cap_anti (by linarith) hy') (disjoint_left.1 (N.sep c.1 c.2 c'.1 c'.2 h) (cap_anti (by linarith) hy))
    · rcases o with _ | c
      · exact (BunLoc.ofSurf a).symm.formAt_pullF (fun z hz v => (B'.ev_mem_forms (g x)).1.proj hz v) hy (formAt_of_mem (B'.ev_mem_forms (g x)) _)
      · exact (formAt_of_mem (hP c.1 c.2 x) y).congr (Eventually.of_forall fun z => hf c.1 c.2 x z)
  refine ⟨H, fun x y hy => hH x none y hy, fun x b i q hq => ?_⟩
  rw [hH x (some (b, i)) _ ((ed_mem_cap (by linarith)).2 hq), hf, fs x b i q hq, sg_sg]

/-! ## 3. The neck, read on the cylinder -/

include N ek in
/-- **A form on `X'`, read on a neck** by its value on `∂_s`. -/
theorem exists_readNeckF (i : 𝒩) : ∃ r : (B'.sp ℓ hℓ) m →L[ℝ] Mdl.Sp (V i) k (hδ i), ∀ g (q : ℝ × ℝ), |q.1| < 6 → Mdl.val hk (r g) q = Psi q.1 • N.Λ' i (N.pt i q) (B'.ev hℓ m (N.pt i q) g (N.vs i (N.pt i q))) := by
  classical
  let f : ℝ × ℝ → (B'.sp ℓ hℓ) m →L[ℝ] V i := fun q => Psi q.1 • if |q.1| < 6 then N.Λ' i (N.pt i q) ∘L ContinuousLinearMap.apply ℝ F (N.vs i (N.pt i q)) ∘L B'.ev hℓ m (N.pt i q) else 0
  obtain ⟨r, hr⟩ := exists_clm f (fun q => Mdl.valL (V := V i) (hd := hδ i) hk q) (fun u v h => Mdl.val_injective hk h) fun g => by
    have hg := B'.ev_mem_forms g
    have hpt : ∀ z ∈ (N.θ i).τ.target, z ∉ W.pts := fun z hz => by
      have := (θ_mem ((N.θ i).τ.map_target hz)).2; rwa [(N.θ i).τ.right_inv hz] at this
    let ξ : X.S → E2 →L[ℝ] F := fun z => if z ∈ (N.θ i).τ.target then (N.loc i).symm.pullF (fun y => B'.ev hℓ m y g) z else 0
    have hξ : B.IsForm ξ := ⟨fun z hz v => by
      by_cases h : z ∈ (N.θ i).τ.target
      · simp only [ξ, if_pos h]; exact (N.loc i).symm.pullF_anti hg.1 h hz v
      · simp only [ξ, if_neg h]; simp, fun z hz => if_neg fun h => hpt z h hz⟩
    obtain ⟨u, hu⟩ := N.exists_readAnn hδ hk i (f := fun z => (Φ true i).Λ' z (ξ z (X.ds (Φ true i).φ z))) fun q hq => by
      have hU := lt_pos (i := i) (R := R) hq true
      have : Nonempty X.S := ⟨N.ed true i q⟩
      have hW := ed_notMem (N := N) hU
      have h0 := ((N.loc i).symm.formAt_pullF (ξ := fun y => B'.ev hℓ m y g) (fun z hz v => hg.1.proj hz v) (ed_mem_target hq) (formAt_of_mem hg _)).congr (ξ' := ξ) (by
        filter_upwards [(N.θ i).τ.open_target.mem_nhds (ed_mem_target (N := N) hq)] with z hz using if_pos hz)
      obtain ⟨φ', hφ', h1⟩ := h0.2.1 hW
      have hs := (Φ true i).sub (ed_mem_U (N := N) hU)
      have h2 := hξ.hloc_change hW hφ' (Φ true i).hφ hφ'.1 hs (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero (smooth_ds (Φ true i).hφ hs) h1
      subst ek
      refine sobInvHloc_mul (X := X.conn) (M := (Φ true i).Λ') ?_ h2
      filter_upwards [(Φ true i).isOpen.mem_nhds (ed_mem_U (N := N) hU), EndSystem.eventually_notMem hW] with z h1 h2 using (Φ true i).smooth' z h1 h2
    refine ⟨u, fun q => (hu q).trans ?_⟩
    change _ = Psi q.1 • (if |q.1| < 6 then _ else _ : (B'.sp ℓ hℓ) m →L[ℝ] V i) g
    split_ifs with hq
    · have hU := lt_pos (i := i) (R := R) hq true
      simp only [ξ, if_pos (ed_mem_target (N := N) hq)]
      change Psi q.1 • (Φ true i).Λ' _ ((Φ true i).Λ ((N.θ i).τ (N.pt i q)) (N.Λ' i (N.pt i q) (B'.ev hℓ m (N.pt i q) g ((N.θ i).symm.D (N.ed true i q) (X.ds (Φ true i).φ (N.ed true i q)))))) = Psi q.1 • N.Λ' i (N.pt i q) (B'.ev hℓ m (N.pt i q) g (N.vs i (N.pt i q)))
      rw [θ_pt hq, (Φ true i).inv _ (ed_mem_U hU) (ed_notMem hU), vs, θ_pt hq]
    · rfl
  exact ⟨r, fun g q hq => (hr g q).trans (by change (Psi q.1 • (if |q.1| < 6 then _ else _ : (B'.sp ℓ hℓ) m →L[ℝ] V i)) g = _; rw [if_pos hq]; rfl)⟩

end Values

/-! ## 4. The gluing map -/

/-- `exists_readForm` with the weight as a parameter. -/
theorem exists_readForm' {ℓ : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) (m : ℕ) {δ : ℝ} (eδ : W.w m Φ.x = δ) (hδ : 0 ≤ δ) :
    ∃ r : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp V (ℓ + m) hδ, ∀ ξ p, Mdl.val (show 2 ≤ ℓ + m by omega) (r ξ) p = Frame.rd Φ.φ (fun y => (2 * χ.χ y) • Φ.Λ' y (B.ev hℓ m y ξ (X.ds Φ.φ y))) p := by
  subst eδ; exact Φ.exists_readForm χ hℓ m

variable {ℓ m : ℕ} {δ : 𝒩 → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hℓ : 2 ≤ ℓ) (eδ : ∀ b i, W.w m (Φ b i).x = δ i)

variable (N)

/-- The form, read at a puncture of a pair: `2 Λ' ξ(∂_s)`. -/
def rdF (b : Bool) (i : 𝒩) : (B.sp ℓ hℓ) m →L[ℝ] Mdl.Sp (V i) (ℓ + m) (hδ i) := (exists_readForm' (Φ b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose

theorem val_rdF (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m by omega) (N.rdF hδ hℓ eδ b i h) (pos b (R i) q) = (2 : ℝ) • (Φ b i).Λ' (N.ed b i q) (B.ev hℓ m (N.ed b i q) h (X.ds (Φ b i).φ (N.ed b i q))) := by
  refine ((exists_readForm' (Φ b i) (N.χ b i) hℓ m (eδ b i) (hδ i)).choose_spec h _).trans ?_
  rw [Frame.rd, if_pos (N.mem b i _ hq)]
  exact congrArg (fun c : ℝ => (2 * c) • _) (N.χ_one b i _ ((ed_mem_cap (N := N) hq).2 hq)) |>.trans (by rw [mul_one]; rfl)

/-- The form on the two half-cylinders of the neck. The second component has the sign of `∂_s`. -/
def nz (i : 𝒩) : (B.sp ℓ hℓ) m →L[ℝ] P (finrank ℝ (V i)) (ℓ + m) (hδ i) := (N.rdF hδ hℓ eδ true i).prod (-(reflN (finrank ℝ (V i)) (ℓ + m) (hδ i) ∘L N.rdF hδ hℓ eδ false i))

theorem val_nz (b : Bool) (i : 𝒩) (h) {q : ℝ × ℝ} (hq : R i - 6 < (pos b (R i) q).1) : Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i h))) q = sg b • (2 : ℝ) • (Φ b i).Λ' (N.ed b i q) (B.ev hℓ m (N.ed b i q) h (X.ds (Φ b i).φ (N.ed b i q))) := by
  have hk : 2 ≤ ℓ + m := by omega
  rw [← N.val_rdF hδ hℓ eδ b i h hq]
  cases b
  · refine (val_B hk (R i) _ q).2.trans ((map_neg (Mdl.valL hk (q.1 - R i, q.2)) _).trans ?_)
    refine Eq.trans ?_ (neg_one_smul ℝ _).symm
    refine congrArg Neg.neg ((val_reflN hk _ _).trans (congrArg _ (Prod.ext ?_ rfl)))
    change -(q.1 - R i) = R i - q.1; ring
  · exact (val_B hk (R i) _ q).1.trans (one_smul ℝ _).symm

variable [Fintype 𝒩] {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ)

/-- The gluing matrix of the neck `i`, at `ξ`. -/
def ntF (i : 𝒩) : (B.sp ℓ hℓ) m →L[ℝ] P (finrank ℝ (V i)) (ℓ + m) (hδ i) :=
  ((SFT.Orientation.B (finrank ℝ (V i)) (ℓ + m) (hδ i) (R i)).trans (mulM (finrank ℝ (V i)) (ℓ + m) (hδ i) hM)).toContinuousLinearMap ∘L N.nz hδ hℓ eδ i

/-- The anti-glued forms. -/
abbrev AntiF (V : 𝒩 → Type) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] (k : ℕ) (hδ : ∀ i, 0 ≤ δ i) : Type _ := ∀ i, Mdl.Sp (V i) k (hδ i)

theorem mulM_side {k : ℕ} (hk : 2 ≤ k) {d : ℝ} {hd : 0 ≤ d} (y : P (finrank ℝ (V i)) k hd) (h2 : (pos b (R i) q).1 < R i - 1) : Mdl.val hk (mulM _ k hd hM y).1 q = Mdl.val hk (cmp b y) q := by
  rw [(val_mulM hk hM y q).1]
  cases b
  · have := (pos_bd.2 rfl).1 h2
    rw [fc_right hM this.le, fs_right hM this.le, zero_smul, one_smul, zero_add]; rfl
  · have := (pos_bd.1 rfl).1 h2
    rw [fc_left hM this.le, fs_left hM this.le, zero_smul, one_smul, add_zero]; rfl

lemma frame_ev (b : Bool) (i : 𝒩) (h : (B.sp ℓ hℓ) m) (hq : R i - 6 < (pos b (R i) q).1) (v : E2) : (Φ b i).Λ (N.ed b i q) ((Φ b i).Λ' (N.ed b i q) (B.ev hℓ m (N.ed b i q) h v)) = B.ev hℓ m (N.ed b i q) h v := by
  rw [(Φ b i).proj _ (ed_mem_U hq) (ed_notMem hq)]; exact (B.ev_mem_forms h).1.proj (ed_notMem hq) v

theorem exists_GF : ∃ G : (B.sp ℓ hℓ) m →L[ℝ] (B'.sp ℓ hℓ) m, (∀ x, ∀ y ∈ a.τ.source, B'.ev hℓ m y (G x) = B.ev hℓ m (a.τ y) x ∘L a.D y) ∧
    ∀ x i q, |q.1| < 6 → (2 : ℝ) • B'.ev hℓ m (N.pt i q) (G x) (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (N.ntF hδ hℓ eδ hM i x).1 q) := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨G, h1, h2⟩ := exists_glueF (N := N) hδ hℓ rfl hk eδ (ContinuousLinearMap.id ℝ _) (fun i => (2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ _ _ ∘L N.ntF hδ hℓ eδ hM i)) fun x b i q h1 h2 => by
    change (Φ b i).Λ _ (Mdl.val hk ((2⁻¹ : ℝ) • (N.ntF hδ hℓ eδ hM i x).1) q) = _
    rw [val_smul']
    change (Φ b i).Λ _ ((2⁻¹ : ℝ) • Mdl.val hk (mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))).1 q) = sg b • B.ev hℓ m _ x _
    rw [mulM_side hM hk _ h2, N.val_nz hδ hℓ eδ b i x h1, map_smul, map_smul, map_smul, N.frame_ev hℓ b i x h1, smul_comm (sg b), inv_smul_smul₀ two_ne_zero]
  refine ⟨G, h1, fun x i q hq => ?_⟩
  rw [h2 x i q hq]
  change (2 : ℝ) • N.Λ i (N.pt i q) (Mdl.val hk ((2⁻¹ : ℝ) • (N.ntF hδ hℓ eδ hM i x).1) q) = _
  rw [val_smul', map_smul, smul_inv_smul₀ two_ne_zero]

include N in
/-- A form on `X` is determined by its values where `τ⁻¹` is defined and near the punctures of the pairs. -/
theorem form_ext' {h h' : (B.sp ℓ hℓ) m} (h1 : ∀ y ∈ a.τ.target, B.ev hℓ m y h = B.ev hℓ m y h') (h2 : ∀ b i q, R i - 3 < (pos b (R i) q).1 → B.ev hℓ m (N.ed b i q) h (X.ds (Φ b i).φ (N.ed b i q)) = B.ev hℓ m (N.ed b i q) h' (X.ds (Φ b i).φ (N.ed b i q))) : h = h' := B.ev_inj fun y => by
  by_cases hy : y ∈ a.τ.target
  · exact h1 y hy
  · obtain ⟨b, i, hi⟩ := (N.target y).1 hy
    rcases cases_polar hi.1 with rfl | ⟨p, hp, rfl⟩
    · exact ((B.ev_mem_forms h).1.zero _ (Or.inl (N.x_mem b i))).trans ((B.ev_mem_forms h').1.zero _ (Or.inl (N.x_mem b i))).symm
    · obtain ⟨q, rfl⟩ := pos_surj b (R i) p
      have h3 := (polar_mem_ccap hp).1 hi
      have hq : R i - 6 < (pos b (R i) q).1 := by linarith
      have hW := ed_notMem (N := N) hq
      exact anti_ext (Φ b i).hφ ((Φ b i).sub (ed_mem_U (N := N) hq)) ((Φ b i).ne_zero (ed_mem_U (N := N) hq) hW) ((B.ev_mem_forms h).1.anti _ hW) ((B.ev_mem_forms h').1.anti _ hW) (h2 b i q (by linarith))

set_option maxHeartbeats 1000000 in
-- the two directions are proved together
/-- **The gluing map of the forms is a linear isomorphism**: `ξ ↦ (η, (the second components of the matrices)_i)`. -/
theorem exists_Γ : ∃ T : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ, (∀ x, ∀ y ∈ a.τ.source, B'.ev hℓ m y (T x).1 = B.ev hℓ m (a.τ y) x ∘L a.D y) ∧
    (∀ x i q, |q.1| < 6 → (2 : ℝ) • B'.ev hℓ m (N.pt i q) (T x).1 (N.vs i (N.pt i q)) = N.Λ i (N.pt i q) (Mdl.val (show 2 ≤ ℓ + m by omega) (N.ntF hδ hℓ eδ hM i x).1 q)) ∧
    ∀ x i, (T x).2 i = (N.ntF hδ hℓ eδ hM i x).2 := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨G, hG1, hG2⟩ := N.exists_GF (B' := B') hδ hℓ eδ hM
  let T : (B.sp ℓ hℓ) m →L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ := G.prod (ContinuousLinearMap.pi fun i => ContinuousLinearMap.snd ℝ _ _ ∘L N.ntF hδ hℓ eδ hM i)
  have hT : ∀ x i, (T x).2 i = (N.ntF hδ hℓ eδ hM i x).2 := fun x i => rfl
  have back : ∀ (x : (B.sp ℓ hℓ) m) b i q, R i - 6 < (pos b (R i) q).1 → B.ev hℓ m (N.ed b i q) x (X.ds (Φ b i).φ (N.ed b i q)) = (2⁻¹ : ℝ) • sg b • (Φ b i).Λ (N.ed b i q) (Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))) q) := fun x b i q hq => by
    rw [N.val_nz hδ hℓ eδ b i x hq, map_smul, map_smul, N.frame_ev hℓ b i x hq, sg_sg, inv_smul_smul₀ two_ne_zero]
  have inj : Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    have g0 : G x = 0 := congrArg Prod.fst hx
    have key := fun i => mulM_loc hk hM (y := SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x)) (by have := congrFun (congrArg Prod.snd hx) i; exact this) fun p hp => by
      have hp6 : |p.1| < 6 := by linarith
      have h1 := hG2 x i p hp6
      rw [g0, map_zero] at h1
      have h2 := congrArg (N.Λ' i (N.pt i p)) h1
      rw [N.inv i _ (pt_mem hp6)] at h2
      refine h2.symm.trans ?_
      change N.Λ' i _ ((2 : ℝ) • (0 : F)) = 0
      rw [smul_zero, map_zero]
    refine N.form_ext' hℓ (fun y hy => ?_) fun b i q hq => ?_
    · have h1 := hG1 x _ (a.τ.map_target hy)
      rw [g0, a.τ.right_inv hy, map_zero] at h1
      refine ContinuousLinearMap.ext fun v => ?_
      have h3 := congrArg (fun S : E2 →L[ℝ] F => S (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) a.τ.symm y v)) h1
      have h4 := DomLoc.D_symm (t := (BunLoc.ofSurf a).toDomLoc) hy v
      change (0 : F) = B.ev hℓ m y x ((BunLoc.ofSurf a).toDomLoc.D _ ((BunLoc.ofSurf a).toDomLoc.symm.D y v)) at h3
      exact ((congrArg (B.ev hℓ m y x) h4).symm.trans h3.symm).trans (by rw [map_zero]; rfl)
    · have h0 : Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i x))) q = 0 := by
        cases b
        · exact (key i).2 q ((pos_bd'.2 rfl).1 hq)
        · exact (key i).1 q ((pos_bd'.1 rfl).1 hq)
      rw [back x b i q (by linarith), h0, map_zero, smul_zero, smul_zero, map_zero]; rfl
  have surj : Surjective T := by
    choose r hr using fun i => N.exists_readNeckF (m := m) hδ hℓ rfl hk i
    let Y := ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ
    let x : ∀ i, Y →L[ℝ] P (finrank ℝ (V i)) (ℓ + m) (hδ i) := fun i => (mulM (finrank ℝ (V i)) (ℓ + m) (hδ i) hM).symm.toContinuousLinearMap ∘L (((2 : ℝ) • (r i ∘L ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ _ _))
    have hx : ∀ i z, mulM (finrank ℝ (V i)) (ℓ + m) (hδ i) hM (x i z) = ((2 : ℝ) • r i z.1, z.2 i) := fun i z => (mulM (finrank ℝ (V i)) (ℓ + m) (hδ i) hM).apply_symm_apply _
    have h6 : ∀ {b i} {q : ℝ × ℝ}, R i - 6 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → |q.1| < 6 := fun {b i q} h1 h2 => by
      cases b
      · exact abs_lt.2 ⟨by linarith [(pos_bd.2 rfl).1 h2], (pos_bd'.2 rfl).1 h1⟩
      · exact abs_lt.2 ⟨(pos_bd'.1 rfl).1 h1, by linarith [(pos_bd.1 rfl).1 h2]⟩
    have near : ∀ b i (q : ℝ × ℝ), R i - 3 < (pos b (R i) q).1 → (pos b (R i) q).1 < R i - 1 → |q.1| ≤ 3 := fun b i q h1 h2 => by
      cases b
      · exact abs_le.2 ⟨by linarith [(pos_bd.2 rfl).1 h2], ((pos_bd'.2 rfl).1 h1).le⟩
      · exact abs_le.2 ⟨((pos_bd'.1 rfl).1 h1).le, by linarith [(pos_bd.1 rfl).1 h2]⟩
    have hval : ∀ (z : Y) i (q : ℝ × ℝ), |q.1| ≤ 3 → N.Λ i (N.pt i q) (Mdl.val hk ((2 : ℝ) • r i z.1) q) = (2 : ℝ) • B'.ev hℓ m (N.pt i q) z.1 (N.vs i (N.pt i q)) := fun z i q hq => by
      have h1 : |q.1| < 6 := by linarith
      refine (congrArg _ (map_smul (Mdl.valL hk q) _ _)).trans ?_
      rw [map_smul]
      refine congrArg ((2 : ℝ) • ·) ?_
      change N.Λ i _ (Mdl.val hk (r i z.1) q) = _
      rw [hr i z.1 q h1, Psi_one hq, one_smul, N.proj i _ (pt_mem h1)]
      exact (B'.ev_mem_forms z.1).1.proj (N.free i _ (pt_mem h1)) _
    obtain ⟨H, c1, c2⟩ := exists_unglueF (N := N) hδ hℓ rfl hk eδ (ContinuousLinearMap.fst ℝ _ _) (fun b i => (2⁻¹ : ℝ) • (cmpL b ∘L x i)) fun z b i q h1 h2 => by
      have h1' : R i - 6 < (pos b (R i) q).1 := by linarith
      have e1 := mulM_side hM hk (x i z) h2
      rw [hx] at e1
      have e2 := hval z i q (near b i q h1 h2)
      rw [show Mdl.val hk ((2 : ℝ) • r i z.1) q = _ from e1] at e2
      change N.Λ i _ (Mdl.val hk ((2⁻¹ : ℝ) • cmpL b (x i z)) q) = _
      rw [val_smul', map_smul, cmpL_apply, e2, inv_smul_smul₀ two_ne_zero]; rfl
    intro z
    refine ⟨H z, ?_⟩
    have hy : ∀ b i q, R i - 3 < (pos b (R i) q).1 → Mdl.val hk (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (H z)))) q = Mdl.val hk (cmp b (x i z)) q := fun b i q hq => by
      have hq6 : R i - 6 < (pos b (R i) q).1 := by linarith
      refine (N.val_nz hδ hℓ eδ b i (H z) hq6).trans ?_
      have h3 := congrArg (fun v => (2 : ℝ) • (Φ b i).Λ' (N.ed b i q) v) (c2 z b i q hq)
      beta_reduce at h3
      rw [N.frame_inv hq6, map_smul, smul_comm (2 : ℝ)] at h3
      refine h3.trans ?_
      change (2 : ℝ) • Mdl.val hk ((2⁻¹ : ℝ) • cmpL b (x i z)) q = _
      rw [val_smul', smul_inv_smul₀ two_ne_zero]
      exact congrArg (fun w => Mdl.val hk w q) (cmpL_apply b _)
    have core : ∀ y ∈ a.τ.source, B'.ev hℓ m y (G (H z)) = B'.ev hℓ m y z.1 := fun y h1 => by
      rw [hG1 _ y h1, c1 z _ (a.τ.map_source h1), a.τ.left_inv h1]
      exact ContinuousLinearMap.ext fun v => congrArg (B'.ev hℓ m y z.1) (a.symm_D h1 v)
    have e2 : ∀ i, (mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (H z)))).2 = z.2 i := fun i => by
      refine Eq.trans (Mdl.val_injective hk fun p => ?_) (congrArg Prod.snd (hx i z))
      rw [(val_mulM hk hM _ p).2, (val_mulM hk hM _ p).2]
      congr 1
      · by_cases hp : p.1 < 3
        · exact congrArg _ (hy false i p ((pos_bd'.2 rfl).2 hp))
        · rw [fc_right hM (by linarith), zero_smul, zero_smul]
      · by_cases hp : -3 < p.1
        · exact congrArg _ (hy true i p ((pos_bd'.1 rfl).2 hp))
        · rw [fs_left hM (by linarith), zero_smul, zero_smul]
    refine Prod.ext (B'.ev_inj fun y => ?_) (funext fun i => (hT _ i).trans (e2 i))
    by_cases h1 : y ∈ a.τ.source
    · exact core y h1
    · obtain ⟨i, hi⟩ := N.cover y h1
      have hW : y ∉ W'.pts := N.free i y hi
      refine ext_vs hi ((B'.ev_mem_forms _).1.anti y hW) ((B'.ev_mem_forms _).1.anti y hW) ?_
      obtain ⟨q, hq, rfl⟩ := exists_pt hi
      have hq1 : |q.1| < 3 := by
        by_contra hc
        rcases le_abs.1 (not_lt.1 hc) with h | h
        · exact h1 (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 (by linarith))).1
        · exact h1 (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
      refine smul_right_injective F (two_ne_zero (α := ℝ)) ((hG2 _ i q hq).trans (Eq.trans (congrArg _ ?_) (hval z i q hq1.le)))
      change Mdl.val hk (mulM _ _ _ hM (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i (H z)))).1 q = _
      rw [show (2 : ℝ) • r i z.1 = _ from (congrArg Prod.fst (hx i z)).symm, (val_mulM hk hM _ q).1, (val_mulM hk hM _ q).1]
      exact congrArg₂ (fun u v => _ • u + _ • v) (hy true i q ((pos_bd'.1 rfl).2 (abs_lt.1 hq1).1)) (hy false i q ((pos_bd'.2 rfl).2 (abs_lt.1 hq1).2))
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 inj) (LinearMap.range_eq_top.2 surj), hG1, hG2, hT⟩

end NeckSurf

end SFT.Orientation
