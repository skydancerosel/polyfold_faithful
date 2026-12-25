import SFT.Building.HatNecks
import SFT.Building.MapMultiplier

/-!
# The projection to the bundle after the hat retraction

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.7.

Let `w_p` be the glued map. The fibre over `p` consists of the forms `ξ` with `ρ_p ξ = ξ` and `Pr(w_p) ξ = ξ`, where `ρ_p = 𝑓̂_{a(p)} ∘ ⊕̂_{a(p)}` is the hat retraction and `Pr(q)`
is a smooth family of complex linear projections. The projection is `ξ ↦ 𝑓̂(Pr(w_p) · ⊕̂(ξ))`. On the surface before gluing it is the multiplication by `Pr(ŵ_p)` after `ρ_p`, for every
family `ŵ_p` of maps which is equal to `w_p` in both coordinates of the necks for `s ≤ R/2 + 3`; beyond these points `ρ_p ξ = 0`.

* `Necks.kept a`: the points of the surface which are used: `s ≤ R/2 + 3` on the necks with `a_i ≠ 0`.
* `Necks.fixed_iff`: the equations of the forms with `ρ_a ξ = ξ`; `Necks.ev_eq_zero`: they vanish off `kept a`.
* **`EndSystem.PullData`**: the triple `(O, a, ŵ_p)` over a retraction `r` with image `O`.
* **`PullData.hatOp_mul`**: `ρ_p` maps `c(ŵ_p) ξ` to itself if `ρ_p ξ = ξ`.
* **`PullData.isStrongBundleRetraction`**: `(p, ξ) ↦ (r(p), Pr(ŵ_{r(p)}) ρ_{r(p)} ξ)` is a strong bundle retraction. The regularity: `Pr(ŵ_p)` is of class `(3 + m, δ_m)` over `p` of
  level `m`, and it acts on the forms of class `(2 + m + 1, δ_{m+1})`, `H^{3+m} · H^{2+m+1} ⊂ H^{2+m+1}`.
* `PullData.proj_eq_self_iff`: the fibre over `p ∈ O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open Orbit in
/-- `𝑓̂_a(⊕̂_a ξ)` vanishes on the second half-cylinder for `s' ≤ -R/2 - 3`. -/
theorem fnC_gluCut_snd_zero {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {ι : Type} [Fintype ι]
    {a : ℂ} (h : a ≠ 0) (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι)
    (p : Iic (0 : ℝ) × S1) (hp : glLength a / 2 + 3 ≤ -p.1.1) :
    fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).2 i) p = 0 := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p = _
  rw [fnC_modN_mk, repC_mulHL, hβ.zero_of_ge (by linarith), zero_mul]

/-- **The composition of strong bundle maps** is a strong bundle map. -/
theorem isStrongBundleMap_comp {E E' E'' F F' F'' : ScBanach} {U : Set (E 0)} {U' : Set (E' 0)} {U'' : Set (E'' 0)} {Φ : E 0 × F 0 → E' 0 × F' 0}
    {Ψ : E' 0 × F' 0 → E'' 0 × F'' 0} (hΦ : IsStrongBundleMap U U' Φ) (hd : ∀ G : ScBanach, IsScDomain (E.prod G) (U ×ˢ univ))
    (hd' : ∀ G : ScBanach, IsScDomain (E'.prod G) (U' ×ˢ univ)) (hΨ : IsStrongBundleMap U' U'' Ψ) : IsStrongBundleMap U U'' (Ψ ∘ Φ) := by
  have h1 : ∀ x ∈ U, ∀ h h', (Φ (x, h)).1 = (Φ (x, h')).1 := hΦ.fst_independent
  have h2 : ∀ x ∈ U, ∀ h, (Φ (x, h)).1 ∈ U' := fun x hx h => (hΦ.mapsTo (show (x, h) ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩)).1
  refine ⟨hΨ.mapsTo.comp hΦ.mapsTo, fun x hx h h' => ?_, fun x hx => ⟨fun h h' => ?_, fun c h => ?_⟩, fun m k hk x hx hxm h hh => ?_, ?_, ?_⟩
  · change (Ψ (Φ (x, h))).1 = (Ψ (Φ (x, h'))).1
    rw [← Prod.mk.eta (p := Φ (x, h)), ← Prod.mk.eta (p := Φ (x, h')), h1 x hx h h']
    exact hΨ.fst_independent _ (h2 x hx h') _ _
  · change (Ψ ((Φ (x, h + h')).1, (Φ (x, h + h')).2)).2 = (Ψ ((Φ (x, h)).1, (Φ (x, h)).2)).2 + (Ψ ((Φ (x, h')).1, (Φ (x, h')).2)).2
    rw [h1 x hx (h + h') h, h1 x hx h' h, (hΦ.fiber_linear x hx).map_add]
    exact (hΨ.fiber_linear _ (h2 x hx h)).map_add _ _
  · change (Ψ ((Φ (x, c • h)).1, (Φ (x, c • h)).2)).2 = c • (Ψ ((Φ (x, h)).1, (Φ (x, h)).2)).2
    rw [h1 x hx (c • h) h, (hΦ.fiber_linear x hx).map_smul]
    exact (hΨ.fiber_linear _ (h2 x hx h)).map_smul _ _
  · obtain ⟨h3, h4⟩ := hΦ.preserves_filtration m k hk x hx hxm h hh
    exact hΨ.preserves_filtration m k hk _ (h2 x hx h) h3 _ h4
  · exact IsScSmooth.comp (hd F) (hd' F') hΨ.isScSmooth_zero hΦ.isScSmooth_zero hΦ.mapsTo
  · refine IsScSmooth.congr (hd F.shift) (fun y hy => ?_) (IsScSmooth.comp (hd F.shift) (hd' F'.shift) hΨ.isScSmooth_one hΦ.isScSmooth_one
      fun y hy => ⟨h2 y.1 hy.1 _, mem_univ _⟩)
    have h3 : F'.toBase 1 (Function.invFun (F'.toBase 1) (Φ (y.1, F.toBase 1 y.2)).2) = (Φ (y.1, F.toBase 1 y.2)).2 :=
      Function.invFun_eq (hΦ.preserves_filtration 0 1 le_rfl y.1 hy.1 ⟨y.1, rfl⟩ _ ⟨_, rfl⟩).2
    simp only [Function.comp_apply, shiftFiber]
    rw [h3]

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {I : Type} [Fintype I] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι]

/-! ## 1. The forms with `ρ_a ξ = ξ` -/

namespace Necks

variable (N : W.Necks I)

/-- **The points which are used for the glued surface**: `s < R_i/2 + 3` on both sides of the necks with `a_i ≠ 0`. -/
def kept (a : I → ℂ) : Set X.S :=
  {y | ∀ i, a i ≠ 0 → ∀ b, ∀ p : ℝ × ℝ, 0 ≤ p.1 → y = X.polar (N.φ (i, b)) p → p.1 < glLength (a i) / 2 + 3}

variable {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "BJ" => EndBundle.const W J₀ hJ

/-- The coordinates of `ξ(∂_s)` on the side `x_i`. -/
def sideP (i : I) (ξ : ((BJ).sp 2 le_rfl) 0) (p : ℝ × ℝ) : ι → ℝ :=
  e ((BJ).ev le_rfl 0 (X.polar (N.φ (i, true)) p) ξ (X.ds (N.φ (i, true)) (X.polar (N.φ (i, true)) p)))

/-- The coordinates of `-ξ(∂_s)` on the side `y_i`, at the point `p = -(s', t')`. This is the value on `∂_{s'}`. -/
def sideN (i : I) (ξ : ((BJ).sp 2 le_rfl) 0) (p : ℝ × ℝ) : ι → ℝ :=
  -e ((BJ).ev le_rfl 0 (X.polar (N.φ (i, false)) p) ξ (X.ds (N.φ (i, false)) (X.polar (N.φ (i, false)) p)))

lemma res_fst (i : I) (ξ : ((BJ).sp 2 le_rfl) 0) (j : ι) (s : Ici (0 : ℝ)) (t : ℝ) :
    fnC (Ici 0) (Orbit.modP 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add le_rfl 0) ((N.res BJ le_rfl e i 0 ξ).1 j) (s, (t : S1)) = N.sideP hJ e i ξ (s, t) j := by
  refine ((N.opsP BJ le_rfl e i).ρ_apply 0 ξ j s t).trans ?_
  rw [one_mul, one_mul, one_mul]; rfl

lemma res_snd (i : I) (ξ : ((BJ).sp 2 le_rfl) 0) (j : ι) (s : Iic (0 : ℝ)) (t : ℝ) :
    fnC (Iic 0) (Orbit.modN 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add le_rfl 0) ((N.res BJ le_rfl e i 0 ξ).2 j) (s, (t : S1)) =
      N.sideN hJ e i ξ (-s, -t) j := by
  refine ((N.opsN BJ le_rfl e i).ρ_apply 0 ξ j s t).trans ?_
  rw [neg_one_mul, neg_one_mul, neg_one_mul]; rfl

variable {a : I → ℂ} (ha : a ∈ polydisc I)
include ha

omit [Fintype I] in
/-- **The equations of the forms with `ρ_a ξ = ξ`** on the necks with `a_i ≠ 0`: `ξ = 𝑓̂(⊕̂ ξ)` in both coordinates of the neck, and `ξ = 0` for `s ≥ R/2 + 3`. -/
def NeckEq (i : I) (a : ℂ) (β : ℝ → ℝ) (ξ : ((BJ).sp 2 le_rfl) 0) : Prop :=
  (∀ s t : ℝ, glLength a / 2 + 3 ≤ s → N.sideP hJ e i ξ (s, t) = 0 ∧ N.sideN hJ e i ξ (s, t) = 0) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ glLength a →
    N.sideP hJ e i ξ (s, t) = β (s - glLength a / 2 - 2) •
      (β (s - glLength a / 2) • N.sideP hJ e i ξ (s, t) + (1 - β (s - glLength a / 2)) • N.sideN hJ e i ξ (glLength a - s, glTwist a - t)) ∧
    N.sideN hJ e i ξ (s, t) = β (s - glLength a / 2 - 2) •
      (β (glLength a / 2 - s) • N.sideP hJ e i ξ (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • N.sideN hJ e i ξ (s, t))

theorem fixed_iff (ξ : ((BJ).sp 2 le_rfl) 0) :
    N.hatOp BJ le_rfl e hβ a 0 ξ = ξ ↔ ∀ i, a i ≠ 0 → N.NeckEq hJ e i (a i) β ξ := by
  rw [N.hatOp_eq_self_iff le_rfl e hβ (fun _ _ _ => rfl) ha]
  refine forall_congr' fun i => ?_
  by_cases hi : a i = 0
  · rw [hi, gluCut_zero]; simp
  have hR : 3 < glLength (a i) / 2 := Orbit.three_lt_glLength hi (ha i)
  have hk : 2 ≤ 2 + 0 := le_rfl
  set R := glLength (a i) with hRd
  set θ := glTwist (a i)
  set g := N.res BJ le_rfl e i 0 ξ
  -- the values of the two sides
  have v1 : ∀ j (s t : ℝ) (h0 : 0 ≤ s) (_ : s ≤ R), fnC (Ici 0) (Orbit.modP 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut 2 _ _ _ hβ ι (a i) 0 g).1 j) (⟨s, h0⟩, (t : S1)) =
      (β (s - R / 2 - 2) • (β (s - R / 2) • N.sideP hJ e i ξ (s, t) + (1 - β (s - R / 2)) • N.sideN hJ e i ξ (R - s, θ - t))) j := fun j s t h0 h1 => by
    rw [fnC_gluCut_fst' hβ hi (ha i) hk g j (⟨s, h0⟩, (t : S1)) h1]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have e1 := N.res_fst hJ e i ξ j ⟨s, h0⟩ t
    have e2 := N.res_snd hJ e i ξ j ⟨s - R, sub_nonpos.2 h1⟩ (t - θ)
    rw [AddCircle.coe_sub] at e2
    rw [e1, e2, neg_sub, neg_sub]
  have v2 : ∀ j (s t : ℝ) (h0 : 0 ≤ s) (_ : s ≤ R), fnC (Iic 0) (Orbit.modN 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut 2 _ _ _ hβ ι (a i) 0 g).2 j)
      (⟨-s, neg_nonpos.2 h0⟩, ((-t : ℝ) : S1)) =
      (β (s - R / 2 - 2) • (β (R / 2 - s) • N.sideP hJ e i ξ (R - s, θ - t) + (1 - β (R / 2 - s)) • N.sideN hJ e i ξ (s, t))) j := fun j s t h0 h1 => by
    have h2 : 0 ≤ -s + R := by linarith
    rw [fnC_gluCut_snd' hβ hi (ha i) hk g j (⟨-s, neg_nonpos.2 h0⟩, ((-t : ℝ) : S1)) h2]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have e1 := N.res_fst hJ e i ξ j ⟨-s + R, h2⟩ (-t + θ)
    have e2 := N.res_snd hJ e i ξ j ⟨-s, neg_nonpos.2 h0⟩ (-t)
    rw [AddCircle.coe_add] at e1
    rw [e1, e2, neg_neg, neg_neg]
    dsimp only
    rw [neg_add_eq_sub, neg_add_eq_sub, neg_add_eq_sub]
  have w1 : ∀ j (s t : ℝ) (h0 : 0 ≤ s), fnC (Ici 0) (Orbit.modP 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk (g.1 j) (⟨s, h0⟩, (t : S1)) = N.sideP hJ e i ξ (s, t) j :=
    fun j s t h0 => N.res_fst hJ e i ξ j ⟨s, h0⟩ t
  have w2 : ∀ j (s t : ℝ) (h0 : 0 ≤ s), fnC (Iic 0) (Orbit.modN 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk (g.2 j) (⟨-s, neg_nonpos.2 h0⟩, ((-t : ℝ) : S1)) =
      N.sideN hJ e i ξ (s, t) j := fun j s t h0 => by
    have e2 := N.res_snd hJ e i ξ j ⟨-s, neg_nonpos.2 h0⟩ (-t)
    rwa [neg_neg, neg_neg] at e2
  constructor
  · intro h _
    refine ⟨fun s t hs => ?_, fun s t h0 h1 => ⟨funext fun j => ?_, funext fun j => ?_⟩⟩
    · have h0 : 0 ≤ s := by linarith
      refine ⟨funext fun j => ?_, funext fun j => ?_⟩
      · rw [← w1 j s t h0, ← h]
        exact fnC_gluCut_fst_zero hβ hi (ha i) hk g j (⟨s, h0⟩, (t : S1)) hs
      · rw [← w2 j s t h0, ← h]
        exact fnC_gluCut_snd_zero hβ hi (ha i) hk g j (⟨-s, neg_nonpos.2 h0⟩, ((-t : ℝ) : S1)) (by change _ ≤ - -s; rwa [neg_neg])
    · rw [← w1 j s t h0, ← h, v1 j s t h0 h1]
    · rw [← w2 j s t h0, ← h, v2 j s t h0 h1]
  · intro h
    obtain ⟨h1, h2⟩ := h hi
    refine Prod.ext (funext fun j => fnC_injective (Orbit.modP 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) halfPos (two_le_add le_rfl) 0 (funext fun p => ?_))
      (funext fun j => fnC_injective (Orbit.modN 2 (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) halfNeg (two_le_add le_rfl) 0 (funext fun p => ?_))
    · obtain ⟨⟨s, h0⟩, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      refine Eq.trans ?_ (w1 j s t h0).symm
      by_cases hs : s ≤ R
      · exact (v1 j s t h0 hs).trans (congrFun (h2 s t h0 hs).1 j).symm
      · have hs' : R / 2 + 3 ≤ s := by linarith [not_le.1 hs]
        rw [(h1 s t hs').1]
        exact fnC_gluCut_fst_zero hβ hi (ha i) hk g j (⟨s, h0⟩, (t : S1)) hs'
    · obtain ⟨⟨s, h0⟩, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      obtain ⟨s, rfl⟩ : ∃ s', s = -s' := ⟨-s, (neg_neg s).symm⟩
      obtain ⟨t, rfl⟩ : ∃ t', t = -t' := ⟨-t, (neg_neg t).symm⟩
      have h0' : 0 ≤ s := by simpa using h0
      refine Eq.trans ?_ (w2 j s t h0').symm
      by_cases hs : s ≤ R
      · exact (v2 j s t h0' hs).trans (congrFun (h2 s t h0' hs).2 j).symm
      · have hs' : R / 2 + 3 ≤ s := by linarith [not_le.1 hs]
        rw [(h1 s t hs').2]
        exact fnC_gluCut_snd_zero hβ hi (ha i) hk g j (⟨-s, h0⟩, ((-t : ℝ) : S1)) (by change _ ≤ - -s; rwa [neg_neg])

/-- **The forms with `ρ_a ξ = ξ` vanish at the points which are not used.** -/
theorem ev_eq_zero {ξ : ((BJ).sp 2 le_rfl) 0} (h : N.hatOp BJ le_rfl e hβ a 0 ξ = ξ) {y : X.S} (hy : y ∉ N.kept a) : (BJ).ev le_rfl 0 y ξ = 0 := by
  simp only [kept, mem_ofPred_eq, not_forall, not_lt] at hy
  obtain ⟨i, hi, b, p, hp, rfl, h1⟩ := hy
  have h2 := (((N.fixed_iff hJ e hβ ha ξ).1 h i hi).1 p.1 p.2 h1)
  have hd := N.disk (i, b)
  have h3 : (BJ).ev le_rfl 0 (X.polar (N.φ (i, b)) p) ξ (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) p)) = 0 := by
    cases b
    · exact e.map_eq_zero_iff.1 (neg_eq_zero.1 h2.2)
    · exact e.map_eq_zero_iff.1 h2.1
  rw [← EndBundle.antiForm_eq ((BJ).ev_mem_forms ξ).1 (hd.polar_notMem hp) hd.hol (hd.polar_mem hp) (by rw [hd.apply_polar hp]; exact expPolar_ne_zero p), h3, map_zero]

end Necks

/-! ## 2. The triple `(O, a, w_p)` -/

/-- **The data of the bundle over `O = r(U)`**: a family of maps `ŵ_p`, the gluing parameters `a(p)`, `|a_i(p)| < 1/4`, for the necks `N`, and a set `A` of values. For `p ∈ O` the
map `ŵ_p` has equal values at the points of the two half-cylinders which are identified, in the middle part `|s - R/2| ≤ 3` of the necks with `a_i(p) ≠ 0`; and its values at the
points which are used for the glued surface lie in `A`. So `ŵ_p` is a map on the glued surface, `w_p`, in both coordinates of the necks. -/
structure PullData (N : W.Necks I) {Z : ScBanach} {C : Set (Z 0)} (r : ScRetraction Z C) (V P : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] extends W.MapFamily Z r.U V P where
  a : Z 0 → I → ℂ
  a_smooth : IsScSmooth (E := Z) (F := ScBanach.const (I → ℂ)) r.U a
  a_mem : MapsTo a r.U (polydisc I)
  matched : ∀ p ∈ r.U, r p = p → ∀ i, a p i ≠ 0 → ∀ s t : ℝ, |s - glLength (a p i) / 2| ≤ 3 →
    w p (X.polar (N.φ (i, true)) (s, t)) = w p (X.polar (N.φ (i, false)) (glLength (a p i) - s, glTwist (a p i) - t))
  A : Set V
  w_mem : ∀ p ∈ r.U, r p = p → ∀ y ∉ W.pts, y ∈ N.kept (a p) → w p y ∈ A

namespace PullData

variable {N : W.Necks I} {Z : ScBanach} {C : Set (Z 0)} {r : ScRetraction Z C}
  {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (𝒟 : PullData N r V P) {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {c : V → F →L[ℝ] F} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (J₀ v) = J₀ (c q v))

local notation "BJ" => EndBundle.const W J₀ hJ

/-- **The multiplication by `c(ŵ_p)`.** -/
def mul : Z 0 × ((BJ).sp 2 le_rfl) 0 → ((BJ).sp 2 le_rfl) 0 := 𝒟.toMapFamily.mulFam hJ hc hcJ r.relOpen

theorem ev_mul {p : Z 0} (hp : p ∈ r.U) (ξ : ((BJ).sp 2 le_rfl) 0) {y : X.S} (hy : y ∉ W.pts) :
    (BJ).ev le_rfl 0 y (𝒟.mul hJ hc hcJ (p, ξ)) = c (𝒟.w p y) ∘L (BJ).ev le_rfl 0 y ξ := 𝒟.toMapFamily.ev_mulFam hJ hc hcJ r.relOpen hp ξ hy

/-- **If `ρ_p ξ = ξ`, then `ρ_p` maps `c(ŵ_p) ξ` to itself.** -/
theorem hatOp_mul {p : Z 0} (hp : p ∈ r.U) (hpr : r p = p) {ξ : ((BJ).sp 2 le_rfl) 0} (h : N.hatOp BJ le_rfl e hβ (𝒟.a p) 0 ξ = ξ) :
    N.hatOp BJ le_rfl e hβ (𝒟.a p) 0 (𝒟.mul hJ hc hcJ (p, ξ)) = 𝒟.mul hJ hc hcJ (p, ξ) := by
  have ha := 𝒟.a_mem hp
  rw [N.fixed_iff hJ e hβ ha] at h ⊢
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  have hR : 3 < glLength (𝒟.a p i) / 2 := Orbit.three_lt_glLength hi (ha i)
  -- the coefficients in the coordinates
  let L : V → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := fun q => (e : F →ₗ[ℝ] (ι → ℝ)) ∘ₗ (c q : F →ₗ[ℝ] F) ∘ₗ (e.symm : (ι → ℝ) →ₗ[ℝ] F)
  have eP : ∀ s t : ℝ, 0 ≤ s → N.sideP hJ e i (𝒟.mul hJ hc hcJ (p, ξ)) (s, t) = L (𝒟.w p (X.polar (N.φ (i, true)) (s, t))) (N.sideP hJ e i ξ (s, t)) := fun s t hs => by
    have h3 := 𝒟.ev_mul hJ hc hcJ hp ξ ((N.disk (i, true)).polar_notMem (p := (s, t)) hs)
    refine (congrArg (fun T : E2 →L[ℝ] F => e (T (X.ds (N.φ (i, true)) (X.polar (N.φ (i, true)) (s, t))))) h3).trans ?_
    exact (congrArg (fun v => e (c (𝒟.w p (X.polar (N.φ (i, true)) (s, t))) v)) (e.symm_apply_apply _)).symm
  have eN : ∀ s t : ℝ, 0 ≤ s → N.sideN hJ e i (𝒟.mul hJ hc hcJ (p, ξ)) (s, t) = L (𝒟.w p (X.polar (N.φ (i, false)) (s, t))) (N.sideN hJ e i ξ (s, t)) := fun s t hs => by
    have h3 := 𝒟.ev_mul hJ hc hcJ hp ξ ((N.disk (i, false)).polar_notMem (p := (s, t)) hs)
    refine Eq.trans ?_ (map_neg (L _) _).symm
    refine congrArg Neg.neg ((congrArg (fun T : E2 →L[ℝ] F => e (T (X.ds (N.φ (i, false)) (X.polar (N.φ (i, false)) (s, t))))) h3).trans ?_)
    exact (congrArg (fun v => e (c (𝒟.w p (X.polar (N.φ (i, false)) (s, t))) v)) (e.symm_apply_apply _)).symm
  set R := glLength (𝒟.a p i)
  set θ := glTwist (𝒟.a p i)
  have hm := 𝒟.matched p hp hpr i hi
  refine ⟨fun s t hs => ?_, fun s t h0 hsR => ?_⟩
  · rw [eP s t (by linarith), eN s t (by linarith), (h1 s t hs).1, (h1 s t hs).2, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  obtain ⟨h3, h4⟩ := h2 s t h0 hsR
  by_cases hs : R / 2 + 3 ≤ s
  · rw [eP s t h0, eN s t h0, (h1 s t hs).1, (h1 s t hs).2, map_zero, map_zero, hβ.zero_of_ge (by linarith : 1 ≤ s - R / 2 - 2), zero_smul, zero_smul]
    exact ⟨rfl, rfl⟩
  have hs := not_le.1 hs
  by_cases hs' : s < R / 2 - 3
  · -- away from the middle
    have b1 : β (s - R / 2 - 2) = 1 := hβ.one_of_le _ (by linarith)
    have b2 : β (s - R / 2) = 1 := hβ.one_of_le _ (by linarith)
    have b3 : β (R / 2 - s) = 0 := hβ.zero_of_ge (by linarith)
    rw [b1, b2, b3]
    constructor <;> simp
  · -- the middle part
    have hs' := not_lt.1 hs'
    have m1 := hm s t (abs_le.2 ⟨by linarith, by linarith⟩)
    have m2 := hm (R - s) (θ - t) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [sub_sub_cancel, sub_sub_cancel] at m2
    have hsR' : 0 ≤ R - s := by linarith
    constructor
    · rw [eP s t h0, eN _ _ hsR', ← m1, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← h3]
    · rw [eN s t h0, eP _ _ hsR', m2, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← h4]

/-- The multiplication is a projection on these forms. -/
theorem mul_mul (hcc : ∀ q ∈ 𝒟.A, ∀ v, c q (c q v) = c q v) {p : Z 0} (hp : p ∈ r.U) (hpr : r p = p) {ξ : ((BJ).sp 2 le_rfl) 0}
    (h : N.hatOp BJ le_rfl e hβ (𝒟.a p) 0 ξ = ξ) : 𝒟.mul hJ hc hcJ (p, 𝒟.mul hJ hc hcJ (p, ξ)) = 𝒟.mul hJ hc hcJ (p, ξ) := by
  refine ev_ext hJ fun y hy => ?_
  rw [𝒟.ev_mul hJ hc hcJ hp _ hy, 𝒟.ev_mul hJ hc hcJ hp _ hy]
  by_cases hk : y ∈ N.kept (𝒟.a p)
  · exact ContinuousLinearMap.ext fun v => hcc _ (𝒟.w_mem p hp hpr y hy hk) _
  · rw [N.ev_eq_zero hJ e hβ (𝒟.a_mem hp) h hk, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- The multiplication as a strong bundle map over the identity. -/
theorem isStrongBundleMap_mul : IsStrongBundleMap (E := Z) (F := (BJ).sp 2 le_rfl) r.U r.U fun y => (y.1, 𝒟.mul hJ hc hcJ y) where
  mapsTo _ hy := hy
  fst_independent _ _ _ _ := rfl
  fiber_linear p hp := 𝒟.toMapFamily.isLinearMap_mulFam hJ hc hcJ r.relOpen hp
  preserves_filtration m k hk p hp hpm ξ hξ := ⟨hpm, 𝒟.toMapFamily.mulFam_mem hJ hc hcJ r.relOpen hk hp hpm hξ⟩
  isScSmooth_zero := by
    have hd := (r.relOpen.prod_univ ((BJ).sp 2 le_rfl)).isScDomain
    exact ((fstSc _ _).isScSmooth hd).scPair hd (𝒟.toMapFamily.isScSmooth_mulFam hJ hc hcJ r.relOpen)
  isScSmooth_one := by
    have hd := (r.relOpen.prod_univ ((BJ).sp 2 le_rfl).shift).isScDomain
    obtain ⟨T, hT, hT'⟩ := 𝒟.toMapFamily.isScSmooth_mulFam_shift hJ hc hcJ r.relOpen
    refine IsScSmooth.congr hd (fun y hy => ?_) (((fstSc _ _).isScSmooth hd).scPair hd hT)
    refine Prod.ext rfl ?_
    change T y = Function.invFun (((BJ).sp 2 le_rfl).toBase 1) (𝒟.toMapFamily.mulFam hJ hc hcJ r.relOpen (y.1, ((BJ).sp 2 le_rfl).toBase 1 y.2))
    rw [← hT' y.1 hy.1 y.2]
    exact (Function.leftInverse_invFun (((BJ).sp 2 le_rfl).toBase_injective 1) _).symm

/-- **The projection to the fibre**: `ξ ↦ c(ŵ_p) ρ_p ξ`. For `c = Pr` this is `𝑓̂(Pr(w_p) · ⊕̂(ξ))`. -/
def proj (y : Z 0 × ((BJ).sp 2 le_rfl) 0) : Z 0 × ((BJ).sp 2 le_rfl) 0 :=
  (r y.1, 𝒟.mul hJ hc hcJ (r y.1, N.hatOp BJ le_rfl e hβ (𝒟.a (r y.1)) 0 y.2))

/-- **The hat retraction followed by the projection to the bundle is a strong bundle retraction** over every sc-smooth retraction `r` of the base, if the values `c(q)`, `q ∈ A`,
are projections. -/
theorem isStrongBundleRetraction (hcc : ∀ q ∈ 𝒟.A, ∀ v, c q (c q v) = c q v) :
    IsStrongBundleRetraction (E := Z) (F := (BJ).sp 2 le_rfl) r.U (𝒟.proj hJ e hβ hc hcJ) := by
  have h1 := N.isStrongBundleRetraction_hat (B := BJ) le_rfl e hβ (fun _ _ _ => rfl) r 𝒟.a_smooth 𝒟.a_mem
  have h2 := 𝒟.isStrongBundleMap_mul hJ hc hcJ
  refine { isStrongBundleMap_comp h1.toIsStrongBundleMap (fun G => (r.relOpen.prod_univ G).isScDomain) (fun G => (r.relOpen.prod_univ G).isScDomain) h2 with idem := ?_ }
  rintro ⟨p, ξ⟩ ⟨hp, -⟩
  have hrp := r.mapsTo hp
  have hrr := r.idem p hp
  set η := N.hatOp BJ le_rfl e hβ (𝒟.a (r p)) 0 ξ with hη
  have h3 : N.hatOp BJ le_rfl e hβ (𝒟.a (r p)) 0 η = η := N.hatOp_idem le_rfl e hβ (fun _ _ _ => rfl) (𝒟.a_mem hrp) 0 ξ
  refine Prod.ext hrr ?_
  change 𝒟.mul hJ hc hcJ (r (r p), N.hatOp BJ le_rfl e hβ (𝒟.a (r (r p))) 0 (𝒟.mul hJ hc hcJ (r p, η))) = 𝒟.mul hJ hc hcJ (r p, η)
  rw [hrr, 𝒟.hatOp_mul hJ e hβ hc hcJ hrp hrr h3]
  exact 𝒟.mul_mul hJ e hβ hc hcJ hcc hrp hrr h3

/-- **The fibre over `p`**: the image of the retraction consists of the `(p, ξ)` with `p ∈ O`, `ρ_p ξ = ξ`, and `Pr(ŵ_p) ξ = ξ` at the points which are used for the glued surface. -/
theorem proj_eq_self_iff {p : Z 0} (hp : p ∈ r.U) (ξ : ((BJ).sp 2 le_rfl) 0) :
    𝒟.proj hJ e hβ hc hcJ (p, ξ) = (p, ξ) ↔ r p = p ∧ N.hatOp BJ le_rfl e hβ (𝒟.a p) 0 ξ = ξ ∧
      ∀ y ∉ W.pts, y ∈ N.kept (𝒟.a p) → c (𝒟.w p y) ∘L (BJ).ev le_rfl 0 y ξ = (BJ).ev le_rfl 0 y ξ := by
  constructor
  · intro h
    have h1 : r p = p := congrArg Prod.fst h
    have h2 : 𝒟.mul hJ hc hcJ (r p, N.hatOp BJ le_rfl e hβ (𝒟.a (r p)) 0 ξ) = ξ := congrArg Prod.snd h
    rw [h1] at h2
    have h3 : N.hatOp BJ le_rfl e hβ (𝒟.a p) 0 ξ = ξ := by
      conv_lhs => rw [← h2]
      rw [𝒟.hatOp_mul hJ e hβ hc hcJ hp h1 (N.hatOp_idem le_rfl e hβ (fun _ _ _ => rfl) (𝒟.a_mem hp) 0 ξ), h2]
    rw [h3] at h2
    refine ⟨h1, h3, fun y hy _ => ?_⟩
    rw [← 𝒟.ev_mul hJ hc hcJ hp ξ hy, h2]
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 ?_
    change 𝒟.mul hJ hc hcJ (r p, N.hatOp BJ le_rfl e hβ (𝒟.a (r p)) 0 ξ) = ξ
    rw [h1, h2]
    refine ev_ext hJ fun y hy => ?_
    rw [𝒟.ev_mul hJ hc hcJ hp ξ hy]
    by_cases hk : y ∈ N.kept (𝒟.a p)
    · exact h3 y hy hk
    · rw [N.ev_eq_zero hJ e hβ (𝒟.a_mem hp) h2 hk, ContinuousLinearMap.comp_zero]

end PullData

end EndSystem

end SFT
