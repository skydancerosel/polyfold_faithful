import SFT.Building.IndexAdd
import SFT.Building.CylRegular
import SFT.Building.FormsAlong

/-!
# The linearized operator and isomorphisms of the surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. Let `e : X → Y` be a holomorphic isomorphism of surfaces which respects the punctures, the nodal pairs and the
weights, and let `u = u' ∘ e`, `a = a' ∘ e + c₀` off these points. Then the linearized operators of `(a, u)` and `(a', u')` with asymptotic constants are conjugate.

* `EndSystem.CompatOn.mem_secs_iff`, `mem_forms`: the sections and the forms of all levels.
* **`EndSystem.CompatOn.exists_conj`**: two Cauchy–Riemann operators with asymptotic constants on `X` and `Y`, which correspond under `e`, are conjugate by isomorphisms.
* `PunctData.pull`: the choice at a puncture carried back by `e`.
* **`exists_conj_map`**: the conjugation for the linearized operators of `(a, u)` and `(a', u')`, for choices at the punctures which correspond.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The differential, the sections and the forms -/

section Basic

variable {X Y : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The chain rule. -/
theorem NodedSurface.Iso.d_comp (e : X.Iso Y) {h : Y.S → F} {y : X.S} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (e.φ y)) :
    X.d (fun x => h (e.φ x)) y = (Y.d h (e.φ y)).comp (e.D y) :=
  mfderiv_comp y hh (e.mdiff y)

/-- An isomorphism which maps the points of `W` with their weights to those of `W'`; the weights at the other points have no meaning. -/
structure EndSystem.CompatOn (e : X.Iso Y) (W : EndSystem X) (W' : EndSystem Y) : Prop where
  Γ : ∀ x, x ∈ W.Γ ↔ e.φ x ∈ W'.Γ
  D : ∀ x y, s(x, y) ∈ W.D ↔ s(e.φ x, e.φ y) ∈ W'.D
  w : ∀ m, ∀ x ∈ W.pts, W.w m x = W'.w m (e.φ x)

namespace EndSystem.CompatOn

open NodedSurface EndSystem.EndBundle

variable {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {ℓ m : ℕ}
include hc

theorem pts (x : X.S) : x ∈ W.pts ↔ e.φ x ∈ W'.pts := by
  refine or_congr (hc.Γ x) ⟨?_, ?_⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨_, (hc.D x y).1 hp, Sym2.mem_mk_left _ _⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    obtain ⟨y, rfl⟩ := e.φ.surjective y
    exact ⟨_, (hc.D x y).2 hp, Sym2.mem_mk_left _ _⟩

theorem comp_mem {hℓ : 2 ≤ ℓ} {f : Y.S → F} (hf : f ∈ W'.maps F ℓ hℓ m) : (fun x => f (e.φ x)) ∈ W.maps F ℓ hℓ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨h1.comp e.φ.continuous, fun x hx => h2 _ ((hc.Γ x).1 hx), fun x y hxy => h3 _ _ ((hc.D x y).1 hxy), fun x hx => ?_, fun x hx => ?_⟩
  · rw [hc.w m x hx]; exact NodedSurface.IsClassNear.comp_iso e (h4 _ ((hc.pts x).1 hx))
  · exact NodedSurface.IsHlocNear.comp_iso e (Eventually.of_forall fun y => h1.continuousAt) (h5 _ fun hx' => hx ((hc.pts x).2 hx'))

theorem symm : CompatOn e.symm W' W where
  Γ y := by rw [hc.Γ, e.φ_symm_apply]
  D x y := by rw [hc.D, e.φ_symm_apply, e.φ_symm_apply]
  w m y hy := by rw [hc.w m _ ((hc.pts _).2 (by rwa [e.φ_symm_apply])), e.φ_symm_apply]

theorem mem_maps_iff {hℓ : 2 ≤ ℓ} {f : Y.S → F} : (fun x => f (e.φ x)) ∈ W.maps F ℓ hℓ m ↔ f ∈ W'.maps F ℓ hℓ m := by
  refine ⟨fun h => ?_, hc.comp_mem⟩
  have h1 := hc.symm.comp_mem h
  simpa only [e.φ_symm_apply] using h1

variable {B : W.EndBundle F} {B' : W'.EndBundle F}

/-- **The sections of level `m`.** -/
theorem mem_secs_iff (hP : ∀ y ∉ W.pts, B.P y = B'.P (e.φ y)) {hℓ : 2 ≤ ℓ} {f : Y.S → F} : (fun x => f (e.φ x)) ∈ B.secs ℓ hℓ m ↔ f ∈ B'.secs ℓ hℓ m := by
  refine and_congr hc.mem_maps_iff ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ W.pts := fun h1 => hy ((hc.pts x).1 h1)
    have := h x hx
    rwa [hP x hx] at this
  · rw [hP x hx]; exact h _ fun h1 => hx ((hc.pts x).2 h1)

/-- **The forms of level `m`** are carried to forms of level `m`. -/
theorem mem_forms (hK : ∀ y ∉ W.pts, B.K y = B'.K (e.φ y)) {ξ : X.S → E2 →L[ℝ] F} (h : ξ ∈ B.forms ℓ m) : pushForm F e ξ ∈ B'.forms ℓ m := by
  have key : ∀ {χ : OpenPartialHomeomorph Y.S ℂ} {y : Y.S} (_ : Y.IsHolChart χ y) {x : X.S} (_ : e.φ x ∈ χ.source) (c : ℂ),
      pushForm F e ξ (e.φ x) (Y.vec χ (e.φ x) c) = ξ x (X.vec (e.chart χ) x c) := fun hχ x hx c => by
    rw [← e.D_vec hχ hx, pushForm_φ]
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ W.pts := fun h1 => hy ((hc.pts x).1 h1)
    rw [← e.D_apply_symm x v, ← e.D_J, pushForm_φ, pushForm_φ, h.1.anti x hx, hK x hx]
  · obtain ⟨x, rfl⟩ := e.surjective y
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← e.D_apply_symm x v, pushForm_φ, h.1.zero x ((hc.pts x).2 hy)]; rfl
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx := (hc.pts x).2 hy
    obtain ⟨χ, hχ⟩ := Y.exists_isHolChart (e.φ x)
    have hχ' : X.IsHolChart (e.chart χ) x := NodedSurface.IsHolChart.comp_iso e hχ
    obtain ⟨s, hs⟩ := hχ'.exists_polar_mem (U := univ) univ_mem
    refine ⟨χ, hχ, ?_⟩
    rw [← hc.w m x hx]
    refine (EndBundle.forms_end h hx hχ').congr (s₁ := s) fun p hp => ?_
    have h3 : e.φ (X.polar (e.chart χ) p) ∈ χ.source := by
      have := (e.chart χ).map_target (hs p hp).1
      rwa [e.chart_source] at this
    rw [← e.φ_polar, show Y.ds χ (e.φ (X.polar (e.chart χ) p)) = Y.vec χ _ _ from rfl, key hχ h3]
    rfl
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ W.pts := fun h1 => hy ((hc.pts x).1 h1)
    obtain ⟨χ, hχ⟩ := Y.exists_isHolChart (e.φ x)
    have hχ' : X.IsHolChart (e.chart χ) x := NodedSurface.IsHolChart.comp_iso e hχ
    have h1 := EndBundle.forms_hloc h hx hχ' hχ'.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const)
    have h2 : SobInvHloc (ℓ + m) (fun z => ξ z (X.vec (e.chart χ) z 1)) (e.φ.symm (e.φ x)) := by rwa [e.φ.symm_apply_apply]
    refine ⟨χ, hχ, NodedSurface.hloc_congr (sobInvHloc_diffeo e.φ.symm h2) ?_⟩
    filter_upwards [χ.open_source.mem_nhds hχ.1] with y hys
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [key hχ hys, e.φ.symm_apply_apply]

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : Y.S → F →L[ℝ] E2 →L[ℝ] F}

/-- The operator in the coordinates of `Y`. -/
theorem cr_comp (hP : ∀ y ∉ W.pts, B.P y = B'.P (e.φ y)) (hK : ∀ y ∉ W.pts, B.K y = B'.K (e.φ y)) (hA : ∀ y ∉ W.pts, ∀ v w, A y v w = A' (e.φ y) v (e.D y w)) {f : X.S → F} {g : Y.S → F} {y : X.S}
    (hfg : ∀ y ∉ W.pts, f y = g (e.φ y)) (hg : e.φ y ∉ W'.pts → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) g (e.φ y)) (v : E2) :
    B.cr A f y v = B'.cr A' g (e.φ y) (e.D y v) := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt _ _ hy, cr_pt _ _ ((hc.pts y).1 hy)]; rfl
  · have hy' : e.φ y ∉ W'.pts := fun h1 => hy ((hc.pts y).2 h1)
    have h1 : f =ᶠ[𝓝 y] fun y => g (e.φ y) := (EndSystem.eventually_notMem hy).mono fun z hz => hfg z hz
    have h2 : X.d f y = (Y.d g (e.φ y)).comp (e.D y) := (show X.d f y = X.d (fun y => g (e.φ y)) y from h1.mfderiv_eq).trans (e.d_comp (hg hy'))
    rw [cr_off _ _ hy, cr_off _ _ hy', _root_.add_apply, _root_.add_apply, hA y hy, hfg y hy, EndBundle.dbar, EndBundle.dbar, if_neg hy, if_neg hy', hP y hy, hK y hy, h2]
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, e.D_J]

variable {C C' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C']

/-- **Cauchy–Riemann operators which correspond under an isomorphism of the surfaces are conjugate**, with asymptotic constants, on every level. The fields with asymptotic constants may be chosen
independently; they have to agree up to sections which decay. -/
theorem exists_conj (hP : ∀ y ∉ W.pts, B.P y = B'.P (e.φ y)) (hK : ∀ y ∉ W.pts, B.K y = B'.K (e.φ y)) (hA : ∀ y ∉ W.pts, ∀ v w, A y v w = A' (e.φ y) v (e.D y w))
    (hB : B.IsMatched) (hB' : B'.IsMatched) (hz : B.IsZeroOrder A) (hz' : B'.IsZeroOrder A') (Z : B.EndFields A C) (Z' : B'.EndFields A' C') (σ : C ≃ₗ[ℝ] C') (hℓ : 2 ≤ ℓ) (m : ℕ)
    (hr : ∀ z, ∃ r ∈ B.secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m, ∀ y ∉ W.pts, r y = Z.X z y - Z'.X (σ z) (e.φ y)) :
    ∃ (S : ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m ≃L[ℝ] ((ScBanach.const C').prod (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m)
      (T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m), (∀ x, T (Z.crFull hB hz hℓ m x) = Z'.crFull hB' hz' hℓ m (S x)) ∧
        (∀ x, ∀ y ∉ W.pts, sev hB (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + Z.X x.1 y = sev hB' (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S x).2 + Z'.X (S x).1 (e.φ y)) ∧
        ∀ x y v, B'.ev hℓ m (e.φ y) (T x) (e.D y v) = B.ev hℓ m y x v := by
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  -- the forms
  obtain ⟨T, hT⟩ : ∃ T : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m, ∀ x y, B'.ev hℓ m y (T x) = pushForm F e (fun y => B.ev hℓ m y x) y := by
    have hK' : ∀ y ∉ W'.pts, B'.K y = B.K (e.symm.φ y) := fun y hy => by
      rw [hK _ fun h1 => hy ((hc.symm.pts y).2 h1), e.φ_symm_apply]
    let D' : Y.S → (E2 →L[ℝ] F) →L[ℝ] E2 →L[ℝ] F := fun y => ContinuousLinearMap.precomp F (e.symm.D y)
    have hD' : ∀ (ξ : X.S → E2 →L[ℝ] F) y, D' y (ξ (e.symm.φ y)) = pushForm F e ξ y := fun ξ y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      refine ContinuousLinearMap.ext fun v => ?_
      rw [← e.D_apply_symm x v, pushForm_φ]
      change ξ _ (e.symm.D _ _) = _
      rw [e.D_symm_apply, e.symm_φ_apply]
    obtain ⟨T, hT⟩ := CylEnd.exists_equiv (E := (B.sp ℓ hℓ) m) (E' := (B'.sp ℓ hℓ) m) (V := E2 →L[ℝ] F) (Y := Y.S) (fun y => D' y ∘L B.ev hℓ m (e.symm.φ y)) (fun y => B'.ev hℓ m y)
      (fun x x' h => B.ev_inj fun y => by
        have h1 := h (e.φ y)
        simp only [ContinuousLinearMap.comp_apply] at h1
        refine ContinuousLinearMap.ext fun v => ?_
        have h2 := congrArg (fun L : E2 →L[ℝ] F => L (e.D y v)) h1
        rw [hD' (fun y => B.ev hℓ m y x), hD' (fun y => B.ev hℓ m y x')] at h2
        simpa only [pushForm_φ] using h2)
      (fun x x' h => B'.ev_inj h)
      (fun x => by
        obtain ⟨v, hv⟩ := B'.exists_form (hℓ := hℓ) (hc.mem_forms hK (B.ev_mem_forms x))
        exact ⟨v, fun y => (hv y).trans (hD' (fun y => B.ev hℓ m y x) y).symm⟩)
      (fun x => by
        obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) (hc.symm.mem_forms hK' (B'.ev_mem_forms x))
        refine ⟨v, fun y => ?_⟩
        obtain ⟨z, rfl⟩ := e.surjective y
        refine ContinuousLinearMap.ext fun w => ?_
        change B.ev hℓ m _ v (e.symm.D _ w) = _
        rw [hv, pushForm_φ])
    exact ⟨T, fun x y => (hT x y).trans (hD' (fun y => B.ev hℓ m y x) y)⟩
  have hT' : ∀ x y v, B'.ev hℓ m (e.φ y) (T x) (e.D y v) = B.ev hℓ m y x v := fun x y v => by rw [hT, pushForm_φ]
  -- the sections with the constants
  let f : Option {y : X.S // y ∉ W.pts} → (C × (sec hB (ℓ + 1) hℓ') m) →L[ℝ] C' × F := fun o => ContinuousLinearMap.prod (LinearMap.toContinuousLinearMap (σ : C →ₗ[ℝ] C') ∘L ContinuousLinearMap.fst ℝ _ _)
    (o.elim 0 fun q => (sev hB hℓ' m q.1 ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj q.1 ∘ₗ Z.X) ∘L ContinuousLinearMap.fst ℝ _ _))
  let g : Option {y : X.S // y ∉ W.pts} → (C' × (sec hB' (ℓ + 1) hℓ') m) →L[ℝ] C' × F := fun o => ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ _ _)
    (o.elim 0 fun q => (sev hB' hℓ' m (e.φ q.1) ∘L ContinuousLinearMap.snd ℝ _ _ + LinearMap.toContinuousLinearMap (LinearMap.proj (e.φ q.1) ∘ₗ Z'.X) ∘L ContinuousLinearMap.fst ℝ _ _))
  have f1 : ∀ y (hy : y ∉ W.pts) x, (f (some ⟨y, hy⟩) x).2 = sev hB hℓ' m y x.2 + Z.X x.1 y := fun _ _ _ => rfl
  have g1 : ∀ y (hy : y ∉ W.pts) x, (g (some ⟨y, hy⟩) x).2 = sev hB' hℓ' m (e.φ y) x.2 + Z'.X x.1 (e.φ y) := fun _ _ _ => rfl
  have ext' : ∀ {p q : C' × F}, p.1 = q.1 → p.2 = q.2 → p = q := fun h h' => Prod.ext h h'
  obtain ⟨S, hS⟩ := CylEnd.exists_equiv f g (fun x x' h => by
      have h1 : x.1 = x'.1 := σ.injective (congrArg Prod.fst (h none))
      refine Prod.ext h1 (sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB x.2).1 (sev_mem hB x'.2).1 fun y hy => ?_) y)
      have h2 := congrArg Prod.snd (h (some ⟨y, hy⟩))
      rw [f1, f1, h1] at h2
      exact add_right_cancel h2) (fun x x' h => by
      have h1 : x.1 = x'.1 := congrArg (fun q : C' × F => q.1) (h none)
      refine Prod.ext h1 (sev_inj hB' fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB' x.2).1 (sev_mem hB' x'.2).1 fun y hy => ?_) y)
      obtain ⟨y, rfl⟩ := e.surjective y
      have h2 := congrArg Prod.snd (h (some ⟨y, fun h' => hy ((hc.pts y).1 h')⟩))
      rw [g1, g1, h1] at h2
      exact add_right_cancel h2) (fun x => by
      obtain ⟨r, hr1, hr2⟩ := hr x.1
      have h0 : (fun y => (sev hB hℓ' m (e.symm.φ y) x.2 + r (e.symm.φ y))) ∈ B'.secs (ℓ + 1) hℓ' m := by
        refine (hc.mem_secs_iff hP).1 ?_
        simp only [e.symm_φ_apply]
        exact Submodule.add_mem _ (sev_mem hB x.2) hr1
      obtain ⟨w, hw⟩ := exists_sec hB' h0
      refine ⟨(σ x.1, w), fun o => ?_⟩
      rcases o with - | ⟨y, hy⟩
      · rfl
      · refine ext' rfl ?_
        have h1 : sev hB' hℓ' m (e.φ y) w = sev hB hℓ' m y x.2 + (Z.X x.1 y - Z'.X (σ x.1) (e.φ y)) := by rw [hw, e.symm_φ_apply, hr2 y hy]
        refine (congrArg (· + Z'.X (σ x.1) (e.φ y)) h1).trans ?_
        rw [f1]; abel) fun x => by
      obtain ⟨r, hr1, hr2⟩ := hr (σ.symm x.1)
      obtain ⟨w, hw⟩ := exists_sec hB (Submodule.sub_mem _ ((hc.mem_secs_iff hP).2 (sev_mem hB' x.2)) hr1)
      refine ⟨(σ.symm x.1, w), fun o => ?_⟩
      rcases o with - | ⟨y, hy⟩
      · exact ext' (σ.apply_symm_apply _) rfl
      · refine ext' (σ.apply_symm_apply _) ?_
        have h1 : sev hB hℓ' m y w = sev hB' hℓ' m (e.φ y) x.2 - r y := hw y
        refine (congrArg (· + Z.X (σ.symm x.1) y) h1).trans ?_
        rw [g1, hr2 y hy, σ.apply_symm_apply]; abel
  have hS3 : ∀ x, ∀ y ∉ W.pts, sev hB hℓ' m y x.2 + Z.X x.1 y = sev hB' hℓ' m (e.φ y) (S x).2 + Z'.X (S x).1 (e.φ y) := fun x y hy =>
    (congrArg Prod.snd (hS x (some ⟨y, hy⟩))).symm
  refine ⟨S, T, fun x => B'.ev_inj fun y => ?_, hS3, hT'⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← e.D_apply_symm y v, hT']
  refine (congrArg (fun L : E2 →L[ℝ] F => L _) (Z.crFull_ev hB hz hℓ m x.1 x.2 y)).trans (Eq.trans ?_ (congrArg (fun L : E2 →L[ℝ] F => L _) (Z'.crFull_ev hB' hz' hℓ m (S x).1 (S x).2 (e.φ y))).symm)
  exact hc.cr_comp hP hK hA (hS3 x) (fun hy => (mdiff_of_maps (by omega) (sev_mem hB' (S x).2).1 hy).add ((Z'.smooth (S x).1 _ hy).mdifferentiableAt (by simp))) _

end EndSystem.CompatOn

end Basic

/-! ## 2. The linearized operators -/

section Maps

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : EndSystem.CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q}
  {c₀ : ℝ} (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c₀) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))

include hc ha hu in
theorem CylEndAt.pull {J : Q → ℝ × E →L[ℝ] ℝ × E} {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph Y.S ℂ} {A c : ℝ} {q : ℝ → Q} (h : CylEndAt W' J a' u' (e.φ x) φ A c q) :
    CylEndAt W J a u x (e.chart φ) A (c + c₀) q := by
  have hχ : X.IsHolChart (e.chart φ) x := h.hol.comp_iso e
  obtain ⟨s, hs⟩ := hχ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨hχ, h.smooth, h.per, h.eq, fun k m => ?_, fun f hf k m => ?_⟩
  · rw [hc.w m x hx]
    exact (h.a_cls k m).congr (s₁ := s) fun p hp => by rw [ha _ (hs p hp).2, e.φ_polar]; ring
  · rw [hc.w m x hx]
    exact (h.u_cls f hf k m).congr (s₁ := s) fun p hp => by rw [hu _ (hs p hp).2, e.φ_polar]

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The choice at a puncture, carried back by the isomorphism.** -/
def PunctData.pull {x : X.S} (hx : x ∈ W.pts) (D : PunctData W' J a' u' (e.φ x)) : PunctData W J a u x where
  φ := e.chart D.φ
  A := D.A
  c := D.c + c₀
  q := D.q
  end_ := D.end_.pull hc ha hu hx
  χ y := D.χ (e.φ y)
  smooth := D.smooth.comp e.φ.contMDiff
  supp y hy := by
    have h1 : tsupport (fun y => D.χ (e.φ y)) ⊆ e.φ ⁻¹' tsupport D.χ := closure_minimal (fun z hz => subset_tsupport D.χ hz) ((isClosed_tsupport D.χ).preimage e.φ.continuous)
    rw [e.chart_source]; exact D.supp (h1 hy)
  near := e.φ.continuous.continuousAt.eventually D.near
  off x' hx' hne := e.φ.continuous.continuousAt.eventually (D.off _ ((hc.pts x').1 hx') fun h' => hne (e.φ.injective h'))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

include hc ha hu 𝒜 in
/-- The term of order zero. -/
theorem mapTerm_pull (h' : W'.IsSmoothCylMap J.Jtilde a' u') {y : X.S} (hy : y ∉ W.pts) (v : ℝ × (ι → ℝ)) (w : E2) :
    mapTerm 𝒜 a u y v w = mapTerm 𝒜 a' u' (e.φ y) v (e.D y w) := by
  have hy' : e.φ y ∉ W'.pts := fun h1 => hy ((hc.pts y).2 h1)
  have h0 : ambMap Φ a u =ᶠ[𝓝 y] fun y => ambMap Φ a' u' (e.φ y) + (c₀, 0) := (EndSystem.eventually_notMem hy).mono fun z hz => Prod.ext (ha z hz) ((congrArg Φ (hu z hz)).trans (add_zero _).symm)
  have hd := (smooth_ambMap 𝒜 (h'.smooth _ hy').1 (h'.smooth _ hy').2).mdifferentiableAt (by simp)
  have h1 : X.d (ambMap Φ a u) y = (Y.d (ambMap Φ a' u') (e.φ y)).comp (e.D y) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun y => ambMap Φ a' u' (e.φ y)) y (X.d (fun y => ambMap Φ a' u' (e.φ y)) y) := (hd.comp y (e.mdiff y)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun y => ambMap Φ a' u' (e.φ y) + ((c₀, 0) : ℝ × (ι → ℝ))) y (X.d (fun y => ambMap Φ a' u' (e.φ y)) y) := ⟨h2.1.add continuousAt_const, h2.2.add_const _⟩
    exact (h0.mfderiv_eq.trans h3.mfderiv).trans (e.d_comp hd)
  rw [mapTerm_apply, mapTerm_apply, h1, hu y hy, ← e.D_J]
  rfl

include hc ha hu in
/-- The map on `X` has the properties of the map on `Y`. -/
theorem EndSystem.IsSmoothCylMap.pull {J : Q → ℝ × E →L[ℝ] ℝ × E} (h : W'.IsSmoothCylMap J a' u') (hD : W.D = ∅) : W.IsSmoothCylMap J a u where
  smooth y hy := by
    have h1 := h.smooth _ fun h1 => hy ((hc.pts y).2 h1)
    exact ⟨((h1.1.comp y e.φ.contMDiff.contMDiffAt).add (contMDiffAt_const (c := c₀))).congr_of_eventuallyEq ((EndSystem.eventually_notMem hy).mono fun z hz => ha z hz),
      (h1.2.comp y e.φ.contMDiff.contMDiffAt).congr_of_eventuallyEq ((EndSystem.eventually_notMem hy).mono fun z hz => hu z hz)⟩
  punct x hx := by
    obtain ⟨φ, A, c, q, h1⟩ := h.punct _ ((hc.Γ x).1 hx)
    exact ⟨_, A, c + c₀, q, h1.pull hc ha hu (Or.inl hx)⟩
  node x hx hx' := by
    rcases hx with hx | ⟨p, hp, -⟩
    · exact absurd hx hx'
    · rw [hD] at hp; exact hp.elim
  pair x y hxy := by rw [hD] at hxy; exact hxy.elim

/-- The fields of the asymptotic constants of the choice carried back. -/
theorem PunctData.field_pull {x : X.S} (hx : x ∈ W.pts) (D : PunctData W' J a' u' (e.φ x)) (z : ℝ × ℝ) {y : X.S} (hy : y ∉ W.pts) : (D.pull hc ha hu hx).field 𝒜 z y = D.field 𝒜 z (e.φ y) := by
  rw [PunctData.field, PunctData.field, hu y hy]
  rfl

include ha hu in
/-- **The linearized operators of `(a, u) = (a' ∘ e + c₀, u' ∘ e)` and `(a', u')` are conjugate**, with all asymptotic constants, on every level; the fields of the choices
at the punctures have to correspond. The isomorphism `S` is the composition with `e⁻¹`. -/
theorem exists_conj_map (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ] (D : PunctChoice W J a u) (D' : PunctChoice W' J a' u')
    (hD : ∀ (x : W.Γ) z, ∀ y ∉ W.pts, (D x).field 𝒜 z y = (D' ⟨e.φ x.1, (hc.Γ x.1).1 x.2⟩).field 𝒜 z (e.φ y)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ (S : ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m ≃L[ℝ]
        ((ScBanach.const (W'.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m)
      (T : ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h').sp ℓ hℓ) m),
      (∀ x, T ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m x) = (D'.fields 𝒜 h').crFull (isMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h') hℓ m (S x)) ∧
        ∀ x, ∀ y ∉ W.pts, EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y x.2 + (D.fields 𝒜 h).X x.1 y =
          EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S x).2 + (D'.fields 𝒜 h').X (S x).1 (e.φ y) := by
  classical
  let ε : W.Γ ≃ W'.Γ := { toFun := fun x => ⟨e.φ x.1, (hc.Γ x.1).1 x.2⟩
                          invFun := fun y => ⟨e.symm.φ y.1, (hc.Γ _).2 (by rw [e.φ_symm_apply]; exact y.2)⟩
                          left_inv := fun x => Subtype.ext (e.symm_φ_apply x.1)
                          right_inv := fun y => Subtype.ext (e.φ_symm_apply y.1) }
  let σ : (W.Γ → ℝ × ℝ) ≃ₗ[ℝ] (W'.Γ → ℝ × ℝ) := LinearEquiv.funCongrLeft ℝ (ℝ × ℝ) ε.symm
  have hσ : ∀ z x, σ z (ε x) = z x := fun z x => by change z (ε.symm (ε x)) = z x; rw [ε.symm_apply_apply]
  have e1 : ∀ z y, (D.fields 𝒜 h).X z y = ∑ x', (D x').field 𝒜 (z x') y := fun z y => by
    change ((∑ i, ((D i).fields 𝒜 h (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W.Γ → ℝ × ℝ) →ₗ[ℝ] X.S → ℝ × (ι → ℝ)) z) y = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have e2 : ∀ z y, (D'.fields 𝒜 h').X z y = ∑ x', (D' x').field 𝒜 (z x') y := fun z y => by
    change ((∑ i, ((D' i).fields 𝒜 h' (Or.inl i.2)).X ∘ₗ LinearMap.proj i : (W'.Γ → ℝ × ℝ) →ₗ[ℝ] Y.S → ℝ × (ι → ℝ)) z) y = _
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  obtain ⟨S, T, h1, h2, -⟩ := hc.exists_conj (B := mapBundle 𝒜 h) (B' := mapBundle 𝒜 h') (A := mapTerm 𝒜 a u) (A' := mapTerm 𝒜 a' u') (fun y hy => by rw [mapBundle_P, mapBundle_P, hu y hy])
    (fun y hy => by rw [mapBundle_K, mapBundle_K, hu y hy]) (fun y hy v w => mapTerm_pull hc ha hu 𝒜 h' hy v w) (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h)
    (isZeroOrder_mapTerm 𝒜 h') (D.fields 𝒜 h) (D'.fields 𝒜 h') σ hℓ m fun z => ⟨0, zero_mem _, fun y hy => by
      rw [Pi.zero_apply, eq_comm, sub_eq_zero, e1, e2, ← ε.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hσ]
      exact hD x _ y hy⟩
  exact ⟨S, T, h1, h2⟩

include hc ha hu in
/-- Every choice at the punctures of `X` comes from a choice at the punctures of `Y`. -/
theorem exists_choice_push (D : PunctChoice W J a u) : ∃ D' : PunctChoice W' J a' u', ∀ (x : W.Γ) z, ∀ y ∉ W.pts, (D x).field 𝒜 z y = (D' ⟨e.φ x.1, (hc.Γ x.1).1 x.2⟩).field 𝒜 z (e.φ y) := by
  have ha' : ∀ y ∉ W'.pts, a' y = a (e.symm.φ y) + -c₀ := fun y hy => by
    rw [ha _ fun h1 => hy ((hc.symm.pts y).2 h1), e.φ_symm_apply]; ring
  have hu' : ∀ y ∉ W'.pts, u' y = u (e.symm.φ y) := fun y hy => by rw [hu _ fun h1 => hy ((hc.symm.pts y).2 h1), e.φ_symm_apply]
  refine ⟨fun y => (D ⟨e.symm.φ y.1, (hc.symm.Γ y.1).1 y.2⟩).pull hc.symm ha' hu' (Or.inl y.2), fun x z y hy => ?_⟩
  refine Eq.trans ?_ (PunctData.field_pull hc.symm ha' hu' 𝒜 (show e.φ x.1 ∈ W'.pts from Or.inl ((hc.Γ x.1).1 x.2)) (D ⟨e.symm.φ (e.φ x.1), (hc.symm.Γ _).1 ((hc.Γ x.1).1 x.2)⟩) z fun h1 => hy ((hc.pts y).2 h1)).symm
  have h1 : ∀ (x' : W.Γ) (y' : X.S), x' = x → y' = y → (D x).field 𝒜 z y = (D x').field 𝒜 z y' := by rintro _ _ rfl rfl; rfl
  exact h1 _ _ (Subtype.ext (e.symm_φ_apply x.1)) (e.symm_φ_apply y)

end Maps

end SFT
