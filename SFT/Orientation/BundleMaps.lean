import SFT.Orientation.SurfaceExchange
import SFT.Building.IndexBundleFrame

/-!
# Complex linear maps of bundles and the operators `∂̄ + A`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the operators on the surfaces are determined by their ends up to compact operators); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`B`, `B'` are two bundles over a surface with ends, with fibres in `F` and `F'`, `G` a complex linear map from `B` to `B'` with bounded derivatives in the coordinates of the ends, which has limits at the nodal points.

* `DecaysTo`, `IsTermTo`: terms of order zero with values in another fibre; `exists_form_of_decaysTo`.
* `BunMap`: these maps; `BunMap.one`: the identity of `B`; `BunMap.J`: the complex structure of `B`, if it has limits at the nodal points (`IsCxMatched`).
* `BunMap.secMap`, `BunMap.formMap`: the operators `h ↦ G h`, `ξ ↦ G ξ`.
* `BunMap.term`: the term of order zero `N` with `(∂̄ + A') G h - G (∂̄ + A) h = N h` (`cr_map`); `isZeroOrder_term`.
* **`BunMap.decays_term`**: `N` decays at all ends if at every puncture `G` tends in the frames to a constant `γ₀` with `S' γ₀ = γ₀ S`.
* `BunMap.isCompactOperator_comm`: then `(∂̄ + A') G - G (∂̄ + A)` is a compact operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B : W.EndBundle F} {B' : W.EndBundle F'} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}

/-! ## 1. The maps -/

/-- The smoothness of a term of order zero in another holomorphic coordinate. -/
theorem smooth_chart (hA : B.IsZeroOrder A) {x x' z : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x')
    (h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => ContinuousLinearMap.apply ℝ F (X.vec φ' z 1) ∘L A z) z) (hz : z ∉ W.pts) (hs : z ∈ φ.source) (hs' : z ∈ φ'.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => ContinuousLinearMap.apply ℝ F (X.vec φ z 1) ∘L A z) z := by
  let q : X.S → ℂ := fun z => X.dφ φ' z (X.vec φ z 1)
  have hq : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ q z := hφ'.smooth_factor hφ hs' hs (contMDiffAt_const (c := (1 : ℂ)))
  have h1 := ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z hq).smul (contMDiffAt_const (I := 𝓘(ℝ, E2)) (c := ContinuousLinearMap.id ℝ F))).sub
    ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hq).smul (B.K_coeff.smooth z hz))
  refine (h1.clm_comp h).congr_of_eventuallyEq ?_
  filter_upwards [φ'.open_source.mem_nhds hs', EndSystem.eventually_notMem hz] with w hw hwW
  ext1 u
  have h2 := anti_mul (η := A w u) (fun v => hA.anti w hwW u v) hφ' hw (q w) 1
  rw [mul_one, hφ'.vec_dφ hw] at h2
  exact h2

/-! ### Terms with values in another fibre -/

/-- **The term `a` with values in the fibre `F'` decays at `x`** faster than all weights of the system, with all derivatives. For `F' = F` this is `DecaysAt`. -/
def DecaysAtTo (W : EndSystem X) (a : X.S → F →L[ℝ] E2 →L[ℝ] F') (x : X.S) : Prop := ∃ φ, X.IsHolChart φ x ∧
    ∀ k m, P1WiEnd k (W.w m x) fun p => ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L a (X.polar φ p)

/-- The term `a` decays at all ends. -/
def DecaysTo (W : EndSystem X) (a : X.S → F →L[ℝ] E2 →L[ℝ] F') : Prop := ∀ x ∈ W.pts, DecaysAtTo W a x

/-- **Terms of order zero** on maps with values in `F`, with values in the forms of `B'`. For `F' = F` this is `IsZeroOrder`. -/
structure IsTermTo (B' : W.EndBundle F') (a : X.S → F →L[ℝ] E2 →L[ℝ] F') : Prop where
  anti : ∀ y ∉ W.pts, ∀ u v, a y u (X.j.J y v) = -B'.K y (a y u v)
  smooth : ∀ y ∉ W.pts, ∃ φ, X.IsHolChart φ y ∧
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F') ∞ (fun z => ContinuousLinearMap.apply ℝ F' (X.vec φ z 1) ∘L a z) z
  bdd : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧
    BddEnd (fun p => ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L a (X.polar φ p)) ∧
    (x ∉ W.Γ → ∀ k m, P1WiEnd k (W.w m x) fun p => ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L a (X.polar φ p))

variable (F) in
/-- The bundle `0 ⊕ B'` in `F × F'`. -/
def zeroSum (B' : W.EndBundle F') : W.EndBundle (F × F') :=
  let L : (F' →L[ℝ] F') →L[ℝ] (F × F') →L[ℝ] F × F' := ContinuousLinearMap.compL ℝ (F × F') F' (F × F') (.inr ℝ F F') ∘L (ContinuousLinearMap.compL ℝ (F × F') F' F').flip (.snd ℝ F F')
  ⟨fun y => L (B'.P y), fun y => L (B'.K y), fun y hy v => Prod.ext rfl (B'.P_P y hy v.2), fun y hy v => Prod.ext (neg_zero (G := F)).symm (B'.K_K y hy v.2), fun y hy v => Prod.ext rfl (B'.P_K y hy v.2), fun y hy v => Prod.ext rfl (B'.K_P y hy v.2),
    B'.P_coeff.clm L, B'.K_coeff.clm L⟩

/-- **`a h` is a form of the next level**, if `a` decays. -/
theorem exists_form_of_decaysTo {a : X.S → F →L[ℝ] E2 →L[ℝ] F'} (ha : IsTermTo B' a) (hd : DecaysTo W a) {h : X.S → F} (hh : h ∈ W.maps F (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m) :
    ∃ w : (B'.sp ℓ hℓ) (m + 1), ∀ y ∉ W.pts, B'.ev hℓ (m + 1) y w = a y (h y) := by
  let L : (F →L[ℝ] F') →L[ℝ] (F × F') →L[ℝ] F × F' := ContinuousLinearMap.compL ℝ (F × F') F' (F × F') (.inr ℝ F F') ∘L (ContinuousLinearMap.compL ℝ (F × F') F F').flip (.fst ℝ F F')
  let b : X.S → (F × F') →L[ℝ] E2 →L[ℝ] F × F' := fun y => ContinuousLinearMap.compL ℝ E2 F' (F × F') (.inr ℝ F F') ∘L (a y ∘L .fst ℝ F F')
  have hb : (zeroSum F B').IsZeroOrder b := by
    refine ⟨fun y hy u v => Prod.ext (neg_zero (G := F)).symm (ha.anti y hy u.1 v), fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨φ, hφ, h1⟩ := ha.smooth y hy
      exact ⟨φ, hφ, h1.mono fun z hz => L.contDiff.contMDiff.contMDiffAt.comp z hz⟩
    · obtain ⟨φ, hφ, h1, h2⟩ := ha.bdd x hx
      exact ⟨φ, hφ, h1.clm L, fun hΓ k m => (h2 hΓ k m).clm L⟩
  have db : Decays W (b - 0) := fun x hx => by
    obtain ⟨φ, hφ, h1⟩ := hd x hx
    rw [sub_zero]; exact ⟨φ, hφ, fun k m => (h1 k m).clm L⟩
  have hh' : (fun y => ContinuousLinearMap.inl ℝ F F' (h y)) ∈ W.maps (F × F') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m :=
    mul_maps (.const _) (fun x hx _ => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      exact ⟨φ, hφ, fun k m _ => EndClass.const (W.w_pos m x).le _⟩) (fun _ _ _ => rfl) hh
  obtain ⟨w, hw⟩ := exists_form_of_decays hb (isZeroOrder_zero (zeroSum F B')) db (hℓ := hℓ) hh'
  obtain ⟨T, hT⟩ := (zeroSum F B').exists_mapOp B' (C := fun _ => .snd ℝ F F') (.const _) (fun _ _ _ => rfl) hℓ
  refine ⟨T (m + 1) w, fun y hy => ContinuousLinearMap.ext fun u => ?_⟩
  rw [hT, hw y hy]
  exact congrArg (fun q : F × F' => q.2) (sub_zero (b y (h y, 0) u))

variable (B B') in
/-- **A complex linear map of bundles** with bounded derivatives at the ends and with limits at the nodal points, which agree at the two points of a pair. -/
structure BunMap where
  G : X.S → F →L[ℝ] F'
  coeff : W.IsCoeff G
  cplx : ∀ y ∉ W.pts, ∀ v, G y (B.K y v) = B'.K y (G y v)
  lim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => G (X.polar φ p)) (G x)
  pair : ∀ x y, s(x, y) ∈ W.D → G x = G y

/-- **The complex structure at the nodes**: it has limits there, which agree at the two points of a pair. -/
structure IsCxMatched (B : W.EndBundle F) : Prop where
  lim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => B.K (X.polar φ p)) (B.K x)
  pair : ∀ x y, s(x, y) ∈ W.D → B.K x = B.K y

namespace BunMap

/-- The identity of `B`, which is the projection `P`. -/
def one (hB : B.IsMatched) : BunMap B B := ⟨B.P, B.P_coeff, fun y hy v => by rw [B.P_K y hy, B.K_P y hy], hB.lim, hB.pair⟩

/-- The complex structure of `B`. -/
def J (h : IsCxMatched B) : BunMap B B := ⟨B.K, B.K_coeff, fun _ _ _ => rfl, h.lim, h.pair⟩

variable (g : BunMap B B')

lemma map_P {y : X.S} (hy : y ∉ W.pts) (v : F) : g.G y (B.P y v) = B'.P y (g.G y v) := by
  have h := g.cplx y hy (B.K y v)
  rw [B.K_K y hy, g.cplx y hy, B'.K_K y hy, map_neg, neg_inj] at h
  exact h

lemma map_mem {h : X.S → F} (hh : h ∈ B.secs ℓ hℓ m) : (fun y => g.G y (h y)) ∈ B'.secs ℓ hℓ m :=
  ⟨mul_maps g.coeff g.lim g.pair hh.1, fun y hy => by rw [← g.map_P hy, hh.2 y hy]⟩

variable (hB hB') in
theorem exists_secMap (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB ℓ hℓ) (sec hB' ℓ hℓ), ∀ m v y, sev hB' hℓ m y (T m v) = g.G y (sev hB hℓ m y v) := by
  obtain ⟨T, hT⟩ := exists_opToSec hB' (E := sec hB ℓ hℓ) (hℓ := hℓ) (fun y => g.G y ∘L sev hB hℓ 0 y) fun m v => by
    simp only [ContinuousLinearMap.comp_apply, sev_base]; exact g.map_mem (sev_mem hB v)
  exact ⟨T, fun m v y => by rw [hT, ContinuousLinearMap.comp_apply, sev_base]⟩

variable (m hB hB') in
/-- **`h ↦ G h`** on the sections. -/
def secMap (hℓ : 2 ≤ ℓ) : (sec hB ℓ hℓ) m →L[ℝ] (sec hB' ℓ hℓ) m := (g.exists_secMap hB hB' hℓ).choose m

lemma secMap_apply (v : (sec hB ℓ hℓ) m) (y : X.S) : sev hB' hℓ m y (g.secMap m hB hB' hℓ v) = g.G y (sev hB hℓ m y v) := (g.exists_secMap hB hB' hℓ).choose_spec m v y

variable (m) in
/-- **`ξ ↦ G ξ`** on the forms. -/
def formMap (hℓ : 2 ≤ ℓ) : (B.sp ℓ hℓ) m →L[ℝ] (B'.sp ℓ hℓ) m := (B.exists_mapOp B' g.coeff g.cplx hℓ).choose m

lemma formMap_apply (v : (B.sp ℓ hℓ) m) (y : X.S) : B'.ev hℓ m y (g.formMap m hℓ v) = g.G y ∘L B.ev hℓ m y v := (B.exists_mapOp B' g.coeff g.cplx hℓ).choose_spec m v y

/-- Two sections which agree off the points of `W` are equal. -/
lemma sev_ext {v w : (sec hB ℓ hℓ) m} (h : ∀ y ∉ W.pts, sev hB hℓ m y v = sev hB hℓ m y w) : v = w :=
  sev_inj hB fun y => congrFun (maps_eq_of_off (sev_mem hB v).1 (sev_mem hB w).1 h) y

lemma ev_ext {v w : (B.sp ℓ hℓ) m} (h : ∀ y ∉ W.pts, ∀ u, B.ev hℓ m y v u = B.ev hℓ m y w u) : v = w := B.ev_inj fun y => by
  by_cases hy : y ∈ W.pts
  · rw [(B.ev_mem_forms v).1.zero y hy, (B.ev_mem_forms w).1.zero y hy]
  · exact ContinuousLinearMap.ext (h y hy)

/-- The values of a form are in the fibre. -/
lemma ev_P (v : (B.sp ℓ hℓ) m) {y : X.S} (hy : y ∉ W.pts) (w : E2) : B.P y (B.ev hℓ m y v w) = B.ev hℓ m y v w := (B.ev_mem_forms v).1.proj hy w

/-! ## 2. The term of order zero -/

/-- `½ (P' (dG · v) + K' (dG j · v))` for `v` replaced by `P v`. -/
def dG (y : X.S) : F →L[ℝ] E2 →L[ℝ] F' :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E2 F' F' (B'.P y) ∘L (X.d g.G y).flip + ContinuousLinearMap.compL ℝ E2 F' F' (B'.K y) ∘L (X.d g.G y ∘L X.j.J y).flip)

lemma dG_apply (y : X.S) (v : F) (w : E2) : g.dG y v w = (1 / 2 : ℝ) • (B'.P y (X.d g.G y w v) + B'.K y (X.d g.G y (X.j.J y w) v)) := rfl

/-- **The term `N` with `(∂̄ + A') G h - G (∂̄ + A) h = N h`.** -/
def term (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (A' : X.S → F' →L[ℝ] E2 →L[ℝ] F') (y : X.S) : F →L[ℝ] E2 →L[ℝ] F' :=
  (A' y ∘L g.G y + g.dG y - ContinuousLinearMap.compL ℝ E2 F F' (g.G y) ∘L A y) ∘L B.P y

lemma term_apply (y : X.S) (v : F) (w : E2) : g.term A A' y v w = A' y (g.G y (B.P y v)) w + g.dG y (B.P y v) w - g.G y (A y (B.P y v) w) := rfl

lemma dG_anti {y : X.S} (hy : y ∉ W.pts) (v : F) (w : E2) : g.dG y v (X.j.J y w) = -B'.K y (g.dG y v w) := by
  rw [dG_apply, dG_apply, EndBundle.J_J, map_smul, map_add, B'.K_P y hy, B'.K_K y hy, map_neg, _root_.neg_apply, map_neg, ← smul_neg]
  congr 1; abel

lemma smooth_G {y : X.S} (hy : y ∉ W.pts) : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F') ∞ g.G z :=
  (EndSystem.eventually_notMem hy).mono fun z hz => g.coeff.smooth z hz

/-- **`(∂̄ + A') (G h) = G (∂̄ + A) h + N h`** for maps with values in `B`. -/
theorem cr_map {h : X.S → F} {y : X.S} (hy : y ∉ W.pts) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h y) (hP : B.P y (h y) = h y) :
    B'.cr A' (fun z => g.G z (h z)) y = g.G y ∘L B.cr A h y + g.term A A' y (h y) := by
  have hG := (g.smooth_G hy).self_of_nhds.mdifferentiableAt (by simp)
  ext w
  rw [cr_off A' _ hy, cr_off A _ hy, _root_.add_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.add_apply, dbar_apply B' _ hy, dbar_apply B _ hy, d_clm hG hh, d_clm hG hh, term_apply, hP, dG_apply]
  simp only [map_add, map_smul, g.map_P hy, g.cplx y hy, smul_add]
  abel

/-- The value of `N` on `∂_s`, in polar coordinates. -/
theorem term_ds {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 →
    ((ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L A' (X.polar φ p)) ∘L g.G (X.polar φ p) +
      (1 / 2 : ℝ) • (B'.P (X.polar φ p) ∘L fderiv ℝ (fun q => g.G (X.polar φ q)) p (1, 0) + B'.K (X.polar φ p) ∘L fderiv ℝ (fun q => g.G (X.polar φ q)) p (0, 1)) -
      g.G (X.polar φ p) ∘L (ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p))) ∘L B.P (X.polar φ p) =
    ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L g.term A A' (X.polar φ p) := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨s, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hs p hp
  obtain ⟨h3, h4⟩ := hφ.fderiv_st h1 ((g.smooth_G h2).self_of_nhds.mdifferentiableAt (by simp))
  rw [h3, h4]; rfl

theorem isZeroOrder_term (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') : IsTermTo B' (g.term A A') := by
  refine ⟨fun y hy u v => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [term_apply, term_apply, g.dG_anti hy, hA.anti y hy, hA'.anti y hy, map_neg, g.cplx y hy, map_sub, map_add]; abel
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    refine ⟨φ, hφ, ?_⟩
    have a1 : ∀ {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀] {B₀ : W.EndBundle F₀} {A₀ : X.S → F₀ →L[ℝ] E2 →L[ℝ] F₀}, B₀.IsZeroOrder A₀ → ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F₀) ∞ (fun z => ContinuousLinearMap.apply ℝ F₀ (X.vec φ z 1) ∘L A₀ z) z := fun {F₀ _ _ _ B₀ A₀} h₀ => by
      obtain ⟨φ', hφ', h1⟩ := h₀.smooth y hy
      filter_upwards [h1, EndSystem.eventually_notMem hy, φ.open_source.eventually_mem hφ.1, φ'.open_source.eventually_mem hφ'.1] with z hz hzW hzs hzs'
      exact smooth_chart h₀ hφ hφ' hz hzW hzs hzs'
    filter_upwards [a1 hA, a1 hA', EndSystem.eventually_notMem hy, φ.open_source.eventually_mem hφ.1] with z hz hz' hzW hzs
    have h2 := ((hz'.clm_comp (g.coeff.smooth z hzW)).add ((contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((B'.P_coeff.smooth z hzW).clm_comp (smooth_vec (g.smooth_G hzW) hφ hzs 1)).add ((B'.K_coeff.smooth z hzW).clm_comp (smooth_vec (g.smooth_G hzW) hφ hzs Complex.I))))).sub
      ((g.coeff.smooth z hzW).clm_comp hz)
    refine (h2.clm_comp (B.P_coeff.smooth z hzW)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hzs] with w hw
    ext1 u
    change g.term A A' w u (X.vec φ w 1) = _
    rw [term_apply, dG_apply, hφ.J_vec hw, mul_one]; rfl
  · by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := g.term_ds (A := A) (A' := A') hφ
      let C := ContinuousLinearMap.compL ℝ F F' F'
      let C' := ContinuousLinearMap.compL ℝ F F F'
      have bG := g.coeff.bdd x hx φ hφ
      have b1 := (hA'.bdd_any hx hφ).bilin C bG
      have b2 := (B'.P_coeff.bdd x hx φ hφ).bilin C (bG.fderiv_end (1, 0)).1
      have b3 := (B'.K_coeff.bdd x hx φ hφ).bilin C (bG.fderiv_end (0, 1)).1
      have b4 := (bG.bilin C' (hA.bdd_any hx hφ)).clm (-ContinuousLinearMap.id ℝ (F →L[ℝ] F'))
      have b5 := ((b1.add ((b2.add b3).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℝ] F')))).add b4).bilin C' (B.P_coeff.bdd x hx φ hφ)
      exact ⟨φ, hφ, b5.congr fun p hp => (by rw [← hs p hp, sub_eq_add_neg]; rfl), fun h => absurd hΓ h⟩
    · obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
      obtain ⟨φ'', hφ'', h1', h2'⟩ := hA'.bdd x hx
      obtain ⟨φ', hφ', h3⟩ := g.lim x hx hΓ
      obtain ⟨s, hs⟩ := g.term_ds (A := A) (A' := A') hφ
      have hw : ∀ m, 0 ≤ W.w m x := fun m => (W.w_pos m x).le
      have bG := g.coeff.bdd x hx φ hφ
      have aG : Asy (fun m => W.w m x) (fun p => g.G (X.polar φ p)) fun _ => g.G x :=
        ⟨bG, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change hφ' hφ (h3 (k + 2) m (by omega)))⟩
      have aA : Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) fun _ => 0 :=
        ⟨h1, .const _, fun k m => (h2 hΓ k m).congr (s₁ := 0) fun p _ => (sub_zero _).symm⟩
      have aA' : Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ F' (X.ds φ (X.polar φ p)) ∘L A' (X.polar φ p)) fun _ => 0 := by
        obtain ⟨M, hM, s', hs'⟩ := hA'.change hx hφ'' hφ
        exact ⟨hA'.bdd_any hx hφ, .const _, fun k m => (end_change hφ hφ'' (g := fun y => ContinuousLinearMap.apply ℝ F' (X.ds φ'' y) ∘L A' y) hM (fun k => h2' hΓ k m) k).congr (s₁ := s') fun p hp => by rw [sub_zero, ← hs' p hp]⟩
      have aP : Asy (fun m => W.w m x) (fun p => B'.P (X.polar φ p)) fun p => B'.P (X.polar φ p) := .refl hw (B'.P_coeff.bdd x hx φ hφ)
      have aQ : Asy (fun m => W.w m x) (fun p => B.P (X.polar φ p)) fun p => B.P (X.polar φ p) := .refl hw (B.P_coeff.bdd x hx φ hφ)
      have aK : Asy (fun m => W.w m x) (fun p => B'.K (X.polar φ p)) fun p => B'.K (X.polar φ p) := .refl hw (B'.K_coeff.bdd x hx φ hφ)
      obtain ⟨d1, d2⟩ := aG.fderiv
      have key := ((((aA'.comp aG).add (((aP.comp d1).add (aK.comp d2)).smul (1 / 2))).sub (aG.comp aA)).comp aQ).congr (s := s) hs (f₀' := fun _ => 0) fun p _ => by
        ext v; simp
      exact ⟨φ, hφ, key.bdd, fun _ k m => (key.cls k m).congr (s₁ := 0) fun p _ => sub_zero _⟩

/-! ## 3. The decay at the punctures -/

variable {g}

section Frames

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The term of order zero in a frame is bounded with all derivatives. -/
theorem bdd_zo (Φ : B.Frame V A) (hA : B.IsZeroOrder A) (hU : Φ.x ∈ Φ.U) (hx : Φ.x ∈ W.pts) : BddEnd fun p => Φ.zo (X.polar Φ.φ p) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  have bG := Φ.bdd hx
  have b1 := ((hA.bdd_any hx Φ.hφ).bilin (ContinuousLinearMap.compL ℝ V F F) bG).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ (V →L[ℝ] F))
  have b2 := (B.P_coeff.bdd Φ.x hx Φ.φ Φ.hφ).bilin (ContinuousLinearMap.compL ℝ V F F) (bG.fderiv_end (1, 0)).1
  have b3 := (B.K_coeff.bdd Φ.x hx Φ.φ Φ.hφ).bilin (ContinuousLinearMap.compL ℝ V F F) (bG.fderiv_end (0, 1)).1
  refine ((Φ.bdd' hx).bilin (ContinuousLinearMap.compL ℝ V F V) ((b2.add b3).add b1)).congr (s₁ := s) fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hs p hp
  obtain ⟨h4, h5⟩ := Φ.fderiv_polar ⟨h1, h2⟩ ((Φ.smooth _ h2 h3).mdifferentiableAt (by simp))
  rw [h4, h5]; rfl

/-- The values of `∂̄ + A` lie in the bundle. -/
lemma cr_proj (hA : B.IsZeroOrder A) (h : X.S → F) {y : X.S} (hy : y ∉ W.pts) (w : E2) : B.P y (B.cr A h y w) = B.cr A h y w := by
  have h1 : B.cr A h y w = B.K y (B.cr A h y (X.j.J y w)) := by
    have h2 : ∀ w, B.cr A h y (X.j.J y w) = -B.K y (B.cr A h y w) := fun w => by
      rw [cr_off A h hy, _root_.add_apply, _root_.add_apply, (B.isForm_dbar h).anti y hy, hA.anti y hy, map_add, neg_add]
    have h3 := h2 (X.j.J y w)
    rw [EndBundle.J_J, map_neg, neg_inj] at h3
    exact h3
  rw [h1, B.P_K y hy]

variable (g) in
/-- The map `G` in the frames. -/
def inFrames (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (y : X.S) : V →L[ℝ] V' := Φ'.Λ' y ∘L (g.G y ∘L Φ.Λ y)

/-- **The term `N` in the frames**: `2 N(∂_s) = Λ₁ (∂_s γ + J' ∂_t γ + Z' γ - γ Z) Λ⁻¹`, where `γ` is `G` in the frames. -/
theorem term_frames (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') {p : ℝ × ℝ} (hp : p ∈ EndBundle.cyl X Φ.φ Φ.U) (hp' : p ∈ EndBundle.cyl X Φ.φ Φ'.U) :
    ContinuousLinearMap.apply ℝ F' (X.ds Φ.φ (X.polar Φ.φ p)) ∘L g.term A A' (X.polar Φ.φ p) =
      (1 / 2 : ℝ) • (Φ'.Λ (X.polar Φ.φ p) ∘L ((fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p (1, 0) + Φ'.J₀.J ∘L fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p (0, 1) +
        Φ'.zo (X.polar Φ.φ p) ∘L g.inFrames Φ Φ' (X.polar Φ.φ p) - g.inFrames Φ Φ' (X.polar Φ.φ p) ∘L Φ.zo (X.polar Φ.φ p)) ∘L Φ.Λ' (X.polar Φ.φ p))) := by
  set y := X.polar Φ.φ p with hy
  have hW : y ∉ W.pts := Φ.polar_notMem hp
  have m1 := Φ.smooth y hp.2 hW
  have m2 := Φ'.smooth' y hp'.2 hW
  have m3 := g.coeff.smooth y hW
  have mγ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V') (g.inFrames Φ Φ') y := (m2.clm_comp (m3.clm_comp m1)).mdifferentiableAt (by simp)
  have dγ : DifferentiableAt ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p := (NodedSurface.d_polar Φ.hφ hp.1 mγ).differentiableAt
  have near : ∀ᶠ q in 𝓝 p, X.polar Φ.φ q ∈ Φ.U ∧ X.polar Φ.φ q ∈ Φ'.U ∧ X.polar Φ.φ q ∉ W.pts := by
    have c : ContinuousAt (X.polar Φ.φ) p := NodedSurface.continuousAt_polar hp.1
    exact (c.eventually_mem (Φ.isOpen.mem_nhds hp.2)).and ((c.eventually_mem (Φ'.isOpen.mem_nhds hp'.2)).and (c.eventually (EndSystem.eventually_notMem hW)))
  ext u
  set v := Φ.Λ' y u with hv
  have hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => Φ.Λ z v) y := (m1.clm_apply contMDiffAt_const).mdifferentiableAt (by simp)
  have hh' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F') (fun z => g.G z (Φ.Λ z v)) y := (m3.clm_apply (m1.clm_apply contMDiffAt_const)).mdifferentiableAt (by simp)
  have k1 := Φ.cr_frame (h := fun z => Φ.Λ z v) (v := fun _ => v) hp hh (differentiableAt_const v) (Eventually.of_forall fun _ => rfl)
  have k2 := Φ'.cr_frame (h := fun z => g.G z (Φ.Λ z v)) (v := fun q => g.inFrames Φ Φ' (X.polar Φ.φ q) v) (p := p) (hφ.symm ▸ hp') (hφ.symm ▸ hh') (dγ.clm_apply (differentiableAt_const v)) (by
    rw [hφ]
    filter_upwards [near] with q hq
    change _ = Φ'.Λ _ (Φ'.Λ' _ (g.G _ (Φ.Λ _ v)))
    rw [Φ'.proj _ hq.2.1 hq.2.2, ← g.map_P hq.2.2, Φ.proj_frame hq.1 hq.2.2])
  rw [hφ] at k2
  have e1 : ∀ w, fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q) v) p w = fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p w v := fun w => by
    rw [fderiv_clm_apply dγ (differentiableAt_const v)]; simp
  rw [e1, e1, ← hy] at k2
  rw [← hy] at k1
  simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, map_zero, add_zero, zero_add] at k1
  have k3 := congrArg (fun T : E2 →L[ℝ] F' => T (X.ds Φ.φ y)) (g.cr_map (A := A) (A' := A') hW hh (Φ.proj_frame hp.2 hW v))
  have e2 : g.term A A' y (Φ.Λ y v) = g.term A A' y u := by
    ext w; rw [term_apply, term_apply, hv, Φ.proj y hp.2 hW, B.P_P y hW]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply] at k3
  rw [e2] at k3
  have k4 : B.cr A (fun z => Φ.Λ z v) y (X.ds Φ.φ y) = (1 / 2 : ℝ) • Φ.Λ y (Φ.zo y v) := by
    rw [← k1, map_smul, Φ.proj y hp.2 hW, cr_proj hA _ hW, smul_smul]; norm_num
  have k5 : B'.cr A' (fun z => g.G z (Φ.Λ z v)) y (X.ds Φ.φ y) = (1 / 2 : ℝ) • Φ'.Λ y (fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p (1, 0) v + Φ'.J₀.J (fderiv ℝ (fun q => g.inFrames Φ Φ' (X.polar Φ.φ q)) p (0, 1) v) + Φ'.zo y (g.inFrames Φ Φ' y v)) := by
    rw [← k2, map_smul, Φ'.proj y hp'.2 hW, cr_proj hA' _ hW, smul_smul]; norm_num
  have k6 : Φ'.Λ y (g.inFrames Φ Φ' y (Φ.zo y v)) = g.G y (Φ.Λ y (Φ.zo y v)) := by
    change Φ'.Λ _ (Φ'.Λ' _ (g.G _ (Φ.Λ _ _))) = _
    rw [Φ'.proj _ hp'.2 hW, ← g.map_P hW, Φ.proj_frame hp.2 hW]
  change g.term A A' y u (X.ds Φ.φ y) = (1 / 2 : ℝ) • Φ'.Λ y (_ + _ + _ - g.inFrames Φ Φ' y (Φ.zo y v))
  rw [map_sub, k6, smul_sub, ← map_smul (g.G y), ← k4]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (k3.symm.trans k5))

/-- **The term `N` decays at a puncture** if `G` tends in the frames to a constant `γ₀` with `S' γ₀ = γ₀ S`. -/
theorem decaysAt_term (Φ : B.Frame V A) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hU : Φ.x ∈ Φ.U) (hU' : Φ'.x ∈ Φ'.U) (hW : Φ.x ∈ W.pts)
    {γ₀ : V →L[ℝ] V'} (hγ : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => g.inFrames Φ Φ' (X.polar Φ.φ p) - γ₀) (hS : ∀ t, Φ'.S t ∘L γ₀ = γ₀ ∘L Φ.S t) : DecaysAtTo W (g.term A A') Φ.x := by
  have hw : ∀ m, 0 ≤ W.w m Φ.x := fun m => (W.w_pos m Φ.x).le
  have hW' : Φ'.x ∈ W.pts := hx ▸ hW
  obtain ⟨s, hs⟩ := Φ.exists_ge (Filter.inter_mem (Φ.isOpen.mem_nhds hU) (Φ'.isOpen.mem_nhds (hx ▸ hU')))
  have b1 : BddEnd fun p => Φ'.Λ (X.polar Φ.φ p) := hφ ▸ Φ'.bdd hW'
  have b2 : BddEnd fun p => Φ'.Λ' (X.polar Φ.φ p) := hφ ▸ Φ'.bdd' hW'
  have b3 : BddEnd fun p => g.inFrames Φ Φ' (X.polar Φ.φ p) := b2.bilin (ContinuousLinearMap.compL ℝ V F' V') ((g.coeff.bdd Φ.x hW Φ.φ Φ.hφ).bilin (ContinuousLinearMap.compL ℝ V F F') (Φ.bdd hW))
  have b4 : BddEnd fun p => Φ'.zo (X.polar Φ.φ p) := by have := bdd_zo Φ' hA' hU' hW'; rwa [hφ] at this
  have r4 : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => Φ'.zo (X.polar Φ.φ p) - Φ'.S (p.2 : AddCircle (1 : ℝ)) := fun k m => by have := Φ'.rest hW' k m; rw [hx, hφ] at this; simpa only [Frame.zo, hφ] using this
  have per : ∀ (S : C(AddCircle (1 : ℝ), V →L[ℝ] V)) (t : ℝ), S ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = S (t : AddCircle (1 : ℝ)) := fun S t => by rw [AddCircle.coe_add_period]
  have per' : ∀ (S : C(AddCircle (1 : ℝ), V' →L[ℝ] V')) (t : ℝ), S ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = S (t : AddCircle (1 : ℝ)) := fun S t => by rw [AddCircle.coe_add_period]
  have aγ : Asy (fun m => W.w m Φ.x) (fun p => g.inFrames Φ Φ' (X.polar Φ.φ p)) fun _ => γ₀ := ⟨b3, .const _, hγ⟩
  have aZ : Asy (fun m => W.w m Φ.x) (fun p => Φ.zo (X.polar Φ.φ p)) fun p => Φ.S (p.2 : AddCircle (1 : ℝ)) := ⟨bdd_zo Φ hA hU hW, bddEnd_loop (w := fun t : ℝ => Φ.S (t : AddCircle (1 : ℝ))) Φ.smooth_S (per _), Φ.rest hW⟩
  have aZ' : Asy (fun m => W.w m Φ.x) (fun p => Φ'.zo (X.polar Φ.φ p)) fun p => Φ'.S (p.2 : AddCircle (1 : ℝ)) := ⟨b4, bddEnd_loop (w := fun t : ℝ => Φ'.S (t : AddCircle (1 : ℝ))) Φ'.smooth_S (per' _), r4⟩
  have aJ : Asy (fun m => W.w m Φ.x) (fun _ => Φ'.J₀.J) fun _ => Φ'.J₀.J := .refl hw (.const _)
  have aΛ : Asy (fun m => W.w m Φ.x) (fun p => Φ'.Λ (X.polar Φ.φ p)) fun p => Φ'.Λ (X.polar Φ.φ p) := .refl hw b1
  have aL : Asy (fun m => W.w m Φ.x) (fun p => Φ.Λ' (X.polar Φ.φ p)) fun p => Φ.Λ' (X.polar Φ.φ p) := .refl hw (Φ.bdd' hW)
  obtain ⟨d1, d2⟩ := aγ.fderiv
  have key := ((aΛ.comp ((((d1.add (aJ.comp d2)).add (aZ'.comp aγ)).sub (aγ.comp aZ)).comp aL)).smul (1 / 2)).congr (s := s) (f₀' := fun _ => 0)
    (fun p hp => (term_frames Φ Φ' hφ hA hA' ⟨(hs p hp).1, (hs p hp).2.1.1⟩ ⟨(hs p hp).1, (hs p hp).2.1.2⟩).symm) fun p _ => by
      rw [hS]; ext v; simp
  exact ⟨Φ.φ, Φ.hφ, fun k m => (key.cls k m).congr (s₁ := 0) fun p _ => sub_zero _⟩

end Frames

/-! ## 4. The commutator with the operators -/

/-- **`(∂̄ + A') G - G (∂̄ + A)` is a compact operator**, if the term `N` decays. -/
theorem isCompactOperator_comm (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hd : DecaysTo W (g.term A A'))
    {D : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B.sp ℓ hℓ) m} {D' : (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m →L[ℝ] (B'.sp ℓ hℓ) m}
    (hD : ∀ v y, B.ev hℓ m y (D v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ v y, B'.ev hℓ m y (D' v) = B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    IsCompactOperator (D' ∘L g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) - g.formMap m hℓ ∘L D) := by
  refine EndBundle.Frame.isCompactOperator_of_raises (SFT.Fredholm.raises_of_forall fun v => ?_)
  obtain ⟨w, hw⟩ := exists_form_of_decaysTo (g.isZeroOrder_term hA hA') hd (hℓ := hℓ) (sev_mem hB v).1
  refine ⟨w, ev_ext fun y hy u => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y := mdiff_of_maps (show 3 ≤ ℓ + 1 by omega) (sev_mem hB v).1 hy
  change _ = B'.ev hℓ m y (D' (g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v) - g.formMap m hℓ (D v)) u
  rw [ev_incl_form, hw y hy, map_sub (B'.ev hℓ m y), hD', formMap_apply, hD]
  simp only [secMap_apply]
  rw [g.cr_map (A := A) hy h1 (sev_proj hB v y), add_sub_cancel_left]

/-- With the operators as Fredholm operators. -/
theorem isCompactOperator_crF (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (hd : DecaysTo W (g.term A A')) :
    IsCompactOperator ((crF m hB' hℓ hA' hE').1 ∘L g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) - g.formMap m hℓ ∘L (crF m hB hℓ hA hE).1) :=
  g.isCompactOperator_comm hA hA' hd (crF_apply hA hE) (crF_apply hA' hE')

/-! ## 5. Isomorphisms -/

variable (g)

/-- `g'` is the inverse of `g` on the fibres. -/
def IsInv (g' : BunMap B' B) : Prop := ∀ y ∉ W.pts, ∀ v, B.P y v = v → g'.G y (g.G y v) = v

variable {g} {g' : BunMap B' B}

lemma secMap_secMap (h : IsInv g g') (hℓ : 2 ≤ ℓ) (v : (sec hB ℓ hℓ) m) : g'.secMap m hB' hB hℓ (g.secMap m hB hB' hℓ v) = v := sev_ext fun y hy => by
  rw [secMap_apply, secMap_apply, h y hy _ (sev_proj hB v y)]

lemma formMap_formMap (h : IsInv g g') (hℓ : 2 ≤ ℓ) (v : (B.sp ℓ hℓ) m) : g'.formMap m hℓ (g.formMap m hℓ v) = v := ev_ext fun y hy u => by
  rw [formMap_apply, formMap_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h y hy _ (ev_P v hy u)]

variable (hB hB' m) in
/-- **`h ↦ G h` as an isomorphism.** -/
def secE (h : IsInv g g') (h' : IsInv g' g) (hℓ : 2 ≤ ℓ) : (sec hB ℓ hℓ) m ≃L[ℝ] (sec hB' ℓ hℓ) m :=
  .equivOfInverse (g.secMap m hB hB' hℓ) (g'.secMap m hB' hB hℓ) (secMap_secMap h hℓ) (secMap_secMap h' hℓ)

variable (m) in
/-- **`ξ ↦ G ξ` as an isomorphism.** -/
def formE (h : IsInv g g') (h' : IsInv g' g) (hℓ : 2 ≤ ℓ) : (B.sp ℓ hℓ) m ≃L[ℝ] (B'.sp ℓ hℓ) m :=
  .equivOfInverse (g.formMap m hℓ) (g'.formMap m hℓ) (formMap_formMap h hℓ) (formMap_formMap h' hℓ)

/-- **An isomorphism of the bundles takes the operators to each other**, up to compact operators. -/
theorem near_crF (h : IsInv g g') (h' : IsInv g' g) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (hE hE') (hd : DecaysTo W (g.term A A')) :
    Near (secE m hB hB' h h' (hℓ.trans (Nat.le_succ ℓ))) (formE m h h' hℓ) (crF m hB hℓ hA hE) (crF m hB' hℓ hA' hE') :=
  near_of_isCompact (g.isCompactOperator_crF hA hA' hE hE' hd)

end BunMap

end SFT.Orientation
