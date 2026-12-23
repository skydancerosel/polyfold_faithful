import GWMemoir.P1Zb9
import GWMemoir.Torus4ZB3

/-!
# The strong bundle glued from bundle charts with forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 and Proposition 3.39
(p. 98), for charts with trivial groups whose bundles carry the relation "`k` represents `ξ`".

* `p1zbU`: the bundle chart with forms of bundle data `D i` over a chart `Ψ i` of a GCT;
* `P1zbGeo`: a linear map `L_i(x) → L_j(y)` is the pull-back of forms;
* `p1zbGeo_unique`, `p1zbGeo_exists`, `p1zbGeo_refl`, `p1zbGeo_comp`: it exists between comparable
  charts at isomorphic objects, it is unique, and it is compatible with compositions;
* **`p1zbT`**: the cocycle of the pull-backs, `p1zbT_geo`;
* **`p1zbT_trans`**: it is given by strong bundle maps and local strong bundle isomorphisms on the
  transition sets (`MBTrans`), if all pairs of charts are comparable;
* `p1zbGeo_sec`: it carries sections which represent `∂̄_J` to one another.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

section Glue

variable {d : ℝ} {C : GCT.{1}} {ι : Type} (Ψ : ι → C.LocalUniformizer)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i))
  (ob : ∀ i, (Ψ i).O → StableMap omS2 3 3 d)
  (Rep : ∀ i (k : (D i).K), Form E2 (ob i ((D i).p k)).dom → Prop)

/-- **The bundle chart with forms** of the bundle data `D i`. -/
def p1zbU (i : ι) : P1zbB d where
  O := (Ψ i).O
  P := (Ψ i).P
  ob := ob i
  K := (D i).K
  p := (D i).p
  B := (D i).B
  Rep := Rep i

/-- **The map `t : L_i(x) → L_j(y)` is the pull-back of forms**: if `k` over `x` represents `ξ`
then the vector `t k` over `y` represents `(f⁻¹)*ξ`, for all isomorphisms `f`. -/
def P1zbGeo {i j : ι} {x : (Ψ i).O} {y : (Ψ j).O} (t : (D i).rep.L x →L[ℝ] (D j).rep.L y) :
    Prop :=
  ∀ (k : (D i).K) (hk : (D i).p k = x) (k' : (D j).K) (hk' : (D j).p k' = y),
    (D j).fiber y ⟨k', hk'⟩ = t ((D i).fiber x ⟨k, hk⟩) →
      ∀ (f : (ob i ((D i).p k)).Iso (ob j ((D j).p k'))) (ξ), Rep i k ξ →
        Rep j k' (f.symm.φ.pullbackForm ξ)

variable {Ψ D ob Rep}

lemma p1zb_fiber_lift {i : ι} (x : (Ψ i).O) (v : (D i).rep.L x) :
    (D i).fiber x ⟨(D i).lift x v, (D i).p_lift x v⟩ = v := gwIsoBun_fiber_lift (D i) x v

/-- **Uniqueness.** -/
theorem p1zbGeo_unique {i j : ι} (hi : (p1zbU Ψ D ob Rep i).Good) (hj : (p1zbU Ψ D ob Rep j).Good)
    {x : (Ψ i).O} {y : (Ψ j).O} (h : Nonempty ((ob i x).Iso (ob j y)))
    {t t' : (D i).rep.L x →L[ℝ] (D j).rep.L y} (ht : P1zbGeo Ψ D ob Rep t)
    (ht' : P1zbGeo Ψ D ob Rep t') : t = t' := by
  ext1 v
  have hk := (D i).p_lift x v
  have h1 := (D j).p_lift y (t v)
  have h2 := (D j).p_lift y (t' v)
  obtain ⟨ξ, hξ⟩ := hi.ex ((D i).lift x v)
  obtain ⟨f₁⟩ : Nonempty ((ob i ((D i).p ((D i).lift x v))).Iso
      (ob j ((D j).p ((D j).lift y (t v))))) := by rw [hk, h1]; exact h
  obtain ⟨f₂⟩ : Nonempty ((ob i ((D i).p ((D i).lift x v))).Iso
      (ob j ((D j).p ((D j).lift y (t' v))))) := by rw [hk, h2]; exact h
  have r₁ := ht _ hk _ h1 (by rw [p1zb_fiber_lift, p1zb_fiber_lift]) f₁ ξ hξ
  have r₂ := ht' _ hk _ h2 (by rw [p1zb_fiber_lift, p1zb_fiber_lift]) f₂ ξ hξ
  rw [p1zb_pull_via f₁ f₂ ξ] at r₂
  have e : (D j).lift y (t v) = (D j).lift y (t' v) :=
    hj.uniq _ _ (h1.trans h2.symm) (f₁.symm.trans f₂) _ r₁ r₂
  have e' := congrArg (D j).ι e
  rw [(D j).ι_lift, (D j).ι_lift] at e'
  exact Subtype.ext e'

/-- **Existence** between comparable charts, from the local comparison. -/
theorem p1zbGeo_of_loc {i j : ι} {x : (Ψ i).O} {y : (Ψ j).O} {Θ : (D i).K → (D j).K}
    (t : (D i).p ⁻¹' {x} →L[ℝ] (D j).p ⁻¹' {y}) (ht : ∀ k, (t k : (D j).K) = Θ k)
    (hr : ∀ k, (D i).p k = x → ∀ f : (ob i ((D i).p k)).Iso (ob j ((D j).p (Θ k))),
      ∀ ξ, Rep i k ξ → Rep j (Θ k) (f.symm.φ.pullbackForm ξ)) :
    ∃ s : (D i).rep.L x →L[ℝ] (D j).rep.L y, P1zbGeo Ψ D ob Rep s ∧
      ∀ k (hk : (D i).p k = x), Θ k = (D j).lift y (s ((D i).fiber x ⟨k, hk⟩)) := by
  let a : (D i).rep.L x →L[ℝ] (D i).p ⁻¹' {x} := ((D i).fiber x).symm
  let b : (D j).p ⁻¹' {y} →L[ℝ] (D j).rep.L y := (D j).fiber y
  have key : ∀ k (hk : (D i).p k = x),
      Θ k = (D j).lift y ((b.comp (t.comp a)) ((D i).fiber x ⟨k, hk⟩)) := fun k hk => by
    have e : a ((D i).fiber x ⟨k, hk⟩) = ⟨k, hk⟩ := ((D i).fiber x).symm_apply_apply _
    change Θ k = (((D j).fiber y).symm ((D j).fiber y (t (a ((D i).fiber x ⟨k, hk⟩))))).1
    rw [((D j).fiber y).symm_apply_apply, e, ht]
  refine ⟨b.comp (t.comp a), fun k hk k' hk' h f ξ hξ => ?_, key⟩
  have e : Θ k = k' := by
    rw [key k hk, ← h]
    exact congrArg Subtype.val (((D j).fiber y).symm_apply_apply ⟨k', hk'⟩)
  subst e
  exact hr k hk f ξ hξ

theorem p1zbGeo_exists {i j : ι} (hL : P1zbLoc (p1zbU Ψ D ob Rep i) (p1zbU Ψ D ob Rep j))
    {x : (Ψ i).O} {y : (Ψ j).O} (h : Nonempty ((ob i x).Iso (ob j y))) :
    ∃ t : (D i).rep.L x →L[ℝ] (D j).rep.L y, P1zbGeo Ψ D ob Rep t := by
  obtain ⟨V, V', τ, Θ, hx, rfl, hl, hi, ht, hr⟩ := hL x y h
  obtain ⟨t, ht⟩ := ht x hx
  obtain ⟨s, hs, -⟩ := p1zbGeo_of_loc (ob := ob) (Rep := Rep) t ht
    fun k hk f => (hr k (by change (D i).p k ∈ V; rw [hk]; exact hx) f).1
  exact ⟨s, hs⟩

/-- **The identity.** -/
theorem p1zbGeo_refl {i : ι} (hi : (p1zbU Ψ D ob Rep i).Good) (x : (Ψ i).O) :
    P1zbGeo Ψ D ob Rep (ContinuousLinearMap.id ℝ ((D i).rep.L x)) := by
  intro k hk k' hk' h f ξ hξ
  have e : k' = k := congrArg Subtype.val (((D i).fiber x).injective h)
  subst e
  obtain rfl := hi.rigid _ f
  have e : (StableMap.Iso.refl (ob i ((D i).p k'))).symm.φ.pullbackForm ξ = ξ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
  exact e.symm ▸ hξ

/-- **Composition.** -/
theorem p1zbGeo_comp {i j l : ι} {x : (Ψ i).O} {y : (Ψ j).O} {z : (Ψ l).O}
    (h : Nonempty ((ob i x).Iso (ob j y))) {t : (D i).rep.L x →L[ℝ] (D j).rep.L y}
    {s : (D j).rep.L y →L[ℝ] (D l).rep.L z} (ht : P1zbGeo Ψ D ob Rep t)
    (hs : P1zbGeo Ψ D ob Rep s) : P1zbGeo Ψ D ob Rep (s.comp t) := by
  intro k hk k' hk' e f ξ hξ
  have h1 := (D j).p_lift y (t ((D i).fiber x ⟨k, hk⟩))
  obtain ⟨g⟩ : Nonempty ((ob i ((D i).p k)).Iso
      (ob j ((D j).p ((D j).lift y (t ((D i).fiber x ⟨k, hk⟩)))))) := by rw [hk, h1]; exact h
  rw [p1zb_pull_via g f ξ]
  refine hs _ h1 k' hk' ?_ _ _ (ht k hk _ h1 (p1zb_fiber_lift _ _) g ξ hξ)
  rw [p1zb_fiber_lift]
  exact e

/-! ## The cocycle -/

section Coc

variable (hob : ∀ i x j y, MBRel Ψ i x j y ↔ Nonempty ((ob i x).Iso (ob j y)))
  (hgood : ∀ i, (p1zbU Ψ D ob Rep i).Good)
  (hL : ∀ i j, P1zbLoc (p1zbU Ψ D ob Rep i) (p1zbU Ψ D ob Rep j))

open scoped Classical in
include hob hgood in
/-- **The cocycle of the pull-backs of forms**: `T_{ij}(x, y)` is the pull-back at isomorphic
objects, and `0` otherwise. -/
def p1zbT : MBCocycle Ψ D where
  T i j x y := if h : Nonempty ((ob i x).Iso (ob j y)) then
    (p1zbGeo_exists (hL i j) h).choose else 0
  T_self i x v := by
    have h : Nonempty ((ob i x).Iso (ob i x)) := ⟨StableMap.Iso.refl _⟩
    rw [dif_pos h, p1zbGeo_unique (hgood i) (hgood i) h (p1zbGeo_exists (hL i i) h).choose_spec
      (p1zbGeo_refl (hgood i) x)]
    rfl
  T_comp i j l x y z h h' v := by
    have h1 := (hob _ _ _ _).1 h
    have h2 := (hob _ _ _ _).1 h'
    have h3 : Nonempty ((ob i x).Iso (ob l z)) := ⟨h1.some.trans h2.some⟩
    rw [dif_pos h1, dif_pos h2, dif_pos h3, p1zbGeo_unique (hgood i) (hgood l) h3
      (p1zbGeo_exists (hL i l) h3).choose_spec (p1zbGeo_comp h1
        (p1zbGeo_exists (hL i j) h1).choose_spec (p1zbGeo_exists (hL j l) h2).choose_spec)]
    rfl

/-- **`T_{ij}(x, y)` is the pull-back of forms.** -/
theorem p1zbT_geo {i j : ι} {x : (Ψ i).O} {y : (Ψ j).O} (h : Nonempty ((ob i x).Iso (ob j y))) :
    P1zbGeo Ψ D ob Rep ((p1zbT hob hgood hL).T i j x y) := by
  classical
  have e : (p1zbT hob hgood hL).T i j x y = (p1zbGeo_exists (hL i j) h).choose := dif_pos h
  rw [e]
  exact (p1zbGeo_exists (hL i j) h).choose_spec

variable [∀ i, CompleteSpace (F i)]

/-- **The transitions are strong bundle maps and local strong bundle isomorphisms.** -/
theorem p1zbT_trans (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α) :
    MBTrans (p1zbT hob hgood hL) S hmemS := by
  have hrel : ∀ {i j} (b : S.Tr (mbU S hmemS i) (mbU S hmemS j)), MBRel Ψ i b.src j b.tgt := by
    intro i j b
    have h := mb_π_src_tgt b.mor
    rw [b.src_mor, b.tgt_mor] at h
    exact h
  refine mb_trans_of_local fun i j a => ?_
  obtain ⟨V, V', τ, Θ, hx, -, hl, hi, ht, hr⟩ := hL i j a.src a.tgt ((hob _ _ _ _).1 (hrel a))
  refine ⟨V, V', τ, Θ, hl.isOpen, hx, hl, fun b hb => ?_⟩
  have hb1 : Nonempty ((ob i b.src).Iso (ob j b.tgt)) := (hob _ _ _ _).1 (hrel b)
  obtain ⟨f⟩ := hi b.src hb
  obtain ⟨f'⟩ := hb1
  have e : τ b.src = b.tgt := (hgood j).inj _ _ ⟨f.symm.trans f'⟩
  refine ⟨e.symm, fun k hk => ?_⟩
  obtain ⟨t, ht⟩ := ht b.src hb
  have key : ∀ y (_ : τ b.src = y), Θ k =
      (D j).lift y ((p1zbT hob hgood hL).T i j b.src y ((D i).fiber _ ⟨k, hk⟩)) := by
    rintro _ rfl
    obtain ⟨s, hs, hs'⟩ := p1zbGeo_of_loc (ob := ob) (Rep := Rep) t ht
      fun k hk f => (hr k (by change (D i).p k ∈ V; rw [hk]; exact hb) f).1
    rw [hs' k hk, p1zbGeo_unique (hgood i) (hgood j) ⟨f⟩ hs (p1zbT_geo hob hgood hL ⟨f⟩)]
  exact key _ e

/-- **Sections which represent `∂̄_J` correspond.** -/
theorem p1zbGeo_sec {i j : ι} (hj : (p1zbU Ψ D ob Rep j).Good) {x : (Ψ i).O} {y : (Ψ j).O}
    (h : Nonempty ((ob i x).Iso (ob j y))) {t : (D i).rep.L x →L[ℝ] (D j).rep.L y}
    (ht : P1zbGeo Ψ D ob Rep t) {v : (D i).rep.L x} {w : (D j).rep.L y}
    (hv : Rep i ((D i).lift x v) ((ob i ((D i).p ((D i).lift x v))).dbar jStd))
    (hw : Rep j ((D j).lift y w) ((ob j ((D j).p ((D j).lift y w))).dbar jStd)) : t v = w := by
  have hk := (D i).p_lift x v
  have h1 := (D j).p_lift y (t v)
  have h2 := (D j).p_lift y w
  obtain ⟨f⟩ : Nonempty ((ob i ((D i).p ((D i).lift x v))).Iso
      (ob j ((D j).p ((D j).lift y (t v))))) := by rw [hk, h1]; exact h
  obtain ⟨g⟩ : Nonempty ((ob j ((D j).p ((D j).lift y (t v)))).Iso
      (ob j ((D j).p ((D j).lift y w)))) := by rw [h1, h2]; exact ⟨StableMap.Iso.refl _⟩
  have r := ht _ hk _ h1 (by rw [p1zb_fiber_lift, p1zb_fiber_lift]) f _ hv
  rw [f.symm.pullbackForm_dbar jStd] at r
  have e : (D j).lift y (t v) = (D j).lift y w := by
    have hw' : Rep j ((D j).lift y w) (g.symm.φ.pullbackForm
        ((ob j ((D j).p ((D j).lift y (t v)))).dbar jStd)) := by
      rw [g.symm.pullbackForm_dbar jStd]
      exact hw
    exact hj.uniq _ _ (h1.trans h2.symm) g _ r hw'
  have e' := congrArg (D j).ι e
  rw [(D j).ι_lift, (D j).ι_lift] at e'
  exact Subtype.ext e'

end Coc

end Glue

end GWMemoir
