import GWMemoir.P1Hp1
import GWMemoir.P1Hs16

/-!
# Complex structures on bundle charts with forms, and local data from smooth centres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation), §4.4 (p. 101: the fibres of `W → Z` are spaces of
`(0,1)`-forms), for stable maps of genus `0` with three marked points and class `[ℙ¹]`.

Let `A` be a bundle chart with forms (`GWMemoir.P1zbB`).

* `P1hpRep A x v ξ`: the vector `v` of the fibre over `x` represents the form `ξ` along `o(x)`;
* `p1hpNj ξ = -ξ ∘ j = j ∘ ξ` (for `(0,1)`-forms); **`P1hpIsJ A x L`**: `L` is the operator of the
  fibre which represents `ξ ↦ -ξ ∘ j`; `P1hpIsJ.unique`; **`p1hpJ A x`**: this
  operator, if there is one;
* **`p1hp_fibre`**: a comparison of two bundle charts at `(q, q')` gives an isomorphism of the
  fibres which is the pull-back of forms; `P1hpIsJ.of_loc`: it carries `ξ ↦ -ξ ∘ j` to itself;
* **`p1hp_main`**: the local data `P1olMd` at every point of the model at a smooth centre
  `u` with `TS² ≅ u*TS²` (`GWMemoir.P1olbGg`), by `GWMemoir.p1hs_exists_gg` at every smooth `u` of
  the class `[ℙ¹]`;
* **`p1hp_md_of_loc`**: a bundle chart which is comparable at a smooth point `x₀` to a smooth chart
  (`GWMemoir.p1hsB`) has local data at `x₀`, for every section which represents `∂̄_J`, for the
  evaluations and for `ξ ↦ -ξ ∘ j`.

There is no condition that `o(x₀)` is near a holomorphic map: the operators of `p1hp_main` are
`g ∘ D₀ ∘ g⁻¹ ∘ C_ξ` with `D₀` the linearization at the identity, and they differ from the
linearization at the point by an sc⁺-operator.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The local data at a smooth centre -/

/-- **The local data at the points of the model at a smooth centre `u`** with a smooth
complex isomorphism `TS² ≅ u*TS²`, `0 < δ₀`, on a ball of radius at most `p1olbRad C`; the chart
lies in a given neighbourhood. -/
theorem p1hp_main (C : P1ggCentre) (G : GlueData C.A) (hδ : 0 < C.δ 0) (Γ : P1olbGg C) {R : ℝ}
    (hR : 0 < R) (hRr : R ≤ p1olbRad C) (x₀ : p1ggcO C.W R)
    {N : Set (p1ggcO C.W R)} (hN : IsOpen N)
    (hxN : x₀ ∈ N) :
    ∃ M : P1olMd (p1olbBun C hR) (p1olbSec C G) (fun w v => crossL w v) (p1olbT C) (p1olbJF C) x₀,
      M.c.φ.source ⊆ N := by
  obtain ⟨N', hN', e⟩ := isOpen_induced_iff.1 (hN.preimage continuous_uliftUp)
  have hx1 : x₀.down.1 ∈ N' ∩ ball (0 : C.W 0) R := by
    refine ⟨?_, x₀.down.2⟩
    have h : x₀.down ∈ (Subtype.val ⁻¹' N' : Set (ball (0 : C.W 0) R)) := by
      rw [e]; exact hxN
    exact h
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hN'.inter isOpen_ball) _ hx1
  have hb : ball x₀.down.1 ρ ⊆ ball (0 : C.W 0) R := fun u hu => (hball hu).2
  obtain ⟨D, hDJ, hDI⟩ := p1olb_local C hR hb G Γ hRr hδ
  refine ⟨⟨p1olbBc C hR hb, p1olbBc_isChart C hR hb, mem_ball_self hρ, ρ, hρ, D,
    fun z u v => p1olbDe C z u v, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z y hy hs _ => p1olb_ev C hR hb z y hy hs
  · exact fun y hy hs _ v v' h => p1olbDe_inj
      (p1olbGd_of C hb hRr (u := y.down.1) hy (p1olbBc_smooth C hR hs)) h
  · intro z y hy hs _ v
    rw [hDJ]
    exact p1olbDe_J (x := y.down.1) Γ (p1olbGd_of C hb hRr (u := y.down.1) hy
      (p1olbBc_smooth C hR hs)) z v
  · intro y hy hs _ v
    rw [hDI]
    rfl
  · intro y hy
    have h1 : y.down ∈ (Subtype.val ⁻¹' N' : Set (ball (0 : C.W 0) R)) :=
      (hball (show y.down.1 ∈ ball x₀.down.1 ρ from hy)).1
    rw [e] at h1
    exact h1

/-! ## 2. The complex structure of the fibres -/

section Nj

variable {m : ℕ} {X Y : NodalSurface m}

/-- **The form `-ξ ∘ j`**. -/
def p1hpNj (ξ : Form E2 X) : Form E2 X := fun p => -(ξ p).comp (X.j.J p)

theorem p1hpNj_sq (ξ : Form E2 X) : p1hpNj (p1hpNj ξ) = fun p => -(ξ p) := by
  funext p
  ext1 w
  have hj := congrArg (fun L : E2 →L[ℝ] E2 => L w) (X.j.sq p)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at hj
  simp only [p1hpNj, ContinuousLinearMap.comp_apply, neg_apply, neg_neg]
  rw [hj, map_neg]

/-- The pull-back by an isomorphism commutes with `ξ ↦ -ξ ∘ j`. -/
theorem p1hpNj_pull (f : X.Iso Y) (ξ : Form E2 Y) :
    f.pullbackForm (p1hpNj ξ) = p1hpNj (f.pullbackForm ξ) := by
  funext p
  ext1 w
  simp only [p1hpNj, NodalSurface.Iso.pullbackForm, ContinuousLinearMap.comp_apply, neg_apply,
    f.T_j]

end Nj

variable {d : ℝ}

/-- **The vector `v` over `x` represents the form `ξ` along `o(x)`.** -/
def P1hpRep (A : P1zbB d) (x : A.O) (v : A.p ⁻¹' {x}) (ξ : Form E2 (A.ob x).dom) : Prop :=
  ∀ f : (A.ob x).Iso (A.ob (A.p v)), A.Rep v (f.symm.φ.pullbackForm ξ)

section Rep

variable {A : P1zbB d}

theorem p1hp_refl_pull {α : StableMap omS2 3 3 d} (ξ : Form E2 α.dom) :
    (StableMap.Iso.refl α).symm.φ.pullbackForm ξ = ξ :=
  NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ

theorem p1hp_refl_pull' {α : StableMap omS2 3 3 d} (ξ : Form E2 α.dom) :
    (StableMap.Iso.refl α).φ.pullbackForm ξ = ξ :=
  NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ

theorem p1hpRep_iff (hA : A.Good) (k : A.K) (ξ : Form E2 (A.ob (A.p k)).dom) :
    P1hpRep A (A.p k) ⟨k, rfl⟩ ξ ↔ A.Rep k ξ := by
  constructor
  · intro h
    have h1 := h (StableMap.Iso.refl _)
    rw [p1hp_refl_pull] at h1
    exact h1
  · intro h f
    obtain rfl := hA.rigid _ f
    rw [p1hp_refl_pull]
    exact h

theorem P1hpRep.ex (hA : A.Good) {x : A.O} (v : A.p ⁻¹' {x}) : ∃ ξ, P1hpRep A x v ξ := by
  obtain ⟨k, rfl⟩ := v
  obtain ⟨ξ, h⟩ := hA.ex k
  exact ⟨ξ, (p1hpRep_iff hA k ξ).2 h⟩

theorem P1hpRep.uniq (hA : A.Good) {x : A.O} {v w : A.p ⁻¹' {x}} {ξ : Form E2 (A.ob x).dom}
    (h : P1hpRep A x v ξ) (h' : P1hpRep A x w ξ) : v = w := by
  obtain ⟨k, rfl⟩ := v
  obtain ⟨k', hk'⟩ := w
  have e : A.p k' = A.p k := hk'
  obtain ⟨f⟩ : Nonempty ((A.ob (A.p k)).Iso (A.ob (A.p k'))) := by
    rw [e]; exact ⟨StableMap.Iso.refl _⟩
  exact Subtype.ext (hA.uniq k k' e.symm f ξ ((p1hpRep_iff hA k ξ).1 h) (h' f))

/-- **`L` is the operator of the fibre over `x` which represents `ξ ↦ -ξ ∘ j`.** -/
def P1hpIsJ (A : P1zbB d) (x : A.O) (L : (A.p ⁻¹' {x}) →L[ℝ] (A.p ⁻¹' {x})) : Prop :=
  ∀ v ξ, P1hpRep A x v ξ → P1hpRep A x (L v) (p1hpNj ξ)

theorem P1hpIsJ.unique (hA : A.Good) {x : A.O} {L L' : (A.p ⁻¹' {x}) →L[ℝ] (A.p ⁻¹' {x})}
    (h : P1hpIsJ A x L) (h' : P1hpIsJ A x L') : L = L' := ContinuousLinearMap.ext fun v => by
  obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA v
  exact (h v ξ hξ).uniq hA (h' v ξ hξ)

variable (A) in
/-- **The operator which represents `ξ ↦ -ξ ∘ j`** on the fibre over `x`, if there is one, and `0`
otherwise. -/
def p1hpJ (x : A.O) : (A.p ⁻¹' {x}) →L[ℝ] (A.p ⁻¹' {x}) := by
  classical
  exact if h : ∃ L, P1hpIsJ A x L then h.choose else 0

theorem p1hpJ_spec {x : A.O} (h : ∃ L, P1hpIsJ A x L) : P1hpIsJ A x (p1hpJ A x) := by
  rw [p1hpJ, dif_pos h]
  exact h.choose_spec

theorem p1hpJ_eq (hA : A.Good) {x : A.O} {L : (A.p ⁻¹' {x}) →L[ℝ] (A.p ⁻¹' {x})}
    (h : P1hpIsJ A x L) : p1hpJ A x = L := (p1hpJ_spec ⟨L, h⟩).unique hA h

theorem p1hpJ_zero {x : A.O} (h : ¬ ∃ L, P1hpIsJ A x L) : p1hpJ A x = 0 := by
  rw [p1hpJ, dif_neg h]

end Rep

/-! ## 3. The comparison on the fibres -/

section Fib

variable {A A' : P1zbB d}

/-- Pull-back along an isomorphism and back. -/
theorem p1hp_pull_symm {α β : StableMap omS2 3 3 d} (f : α.Iso β) (ξ : Form E2 α.dom) :
    f.φ.pullbackForm (f.symm.φ.pullbackForm ξ) = ξ := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => f.φ.φ.symm_apply_apply y) ξ

theorem p1hp_pull_symm' {α β : StableMap omS2 3 3 d} (f : α.Iso β) (ξ : Form E2 β.dom) :
    f.symm.φ.pullbackForm (f.φ.pullbackForm ξ) = ξ := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => f.φ.φ.apply_symm_apply y) ξ

/-- One direction of the comparison on the fibres. -/
theorem p1hp_fibre_half {q : A.O} {q' : A'.O} (h : P1zbLocAt A A' q q') (hA : A.Good) :
    ∃ t : (A.p ⁻¹' {q}) →L[ℝ] (A'.p ⁻¹' {q'}), ∀ (f : (A.ob q).Iso (A'.ob q')) v ξ,
      P1hpRep A q v ξ → P1hpRep A' q' (t v) (f.symm.φ.pullbackForm ξ) := by
  obtain ⟨V, V', τ, Θ, hq, rfl, hl, hi, ht, hr⟩ := h
  obtain ⟨t, ht⟩ := ht q hq
  refine ⟨t, fun f v ξ hξ => ?_⟩
  obtain ⟨k, rfl⟩ := v
  intro g
  have e : ((t ⟨k, rfl⟩ : A'.p ⁻¹' {τ (A.p k)}) : A'.K) = Θ k := ht _
  revert g
  rw [e]
  intro g
  have h1 := (hr k hq (f.trans g)).1 ξ ((p1hpRep_iff hA k ξ).1 hξ)
  rw [p1zb_pull_via f (f.trans g) ξ] at h1
  have e2 : (f.symm.trans (f.trans g)).symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) =
      g.symm.φ.pullbackForm (f.symm.φ.pullbackForm ξ) :=
    p1zb_pull_congr _ _ (fun y => f.φ.φ.apply_symm_apply (g.φ.φ.symm y)) _
  rwa [e2] at h1

/-- **The comparison on the fibres**: an isomorphism of the fibres over `q` and `q'` which is the
pull-back of forms. -/
theorem p1hp_fibre {q : A.O} {q' : A'.O} (h : P1zbLocAt A A' q q') (hA : A.Good) (hA' : A'.Good) :
    ∃ t : (A.p ⁻¹' {q}) ≃L[ℝ] (A'.p ⁻¹' {q'}), ∀ (f : (A.ob q).Iso (A'.ob q')),
      (∀ v ξ, P1hpRep A q v ξ → P1hpRep A' q' (t v) (f.symm.φ.pullbackForm ξ)) ∧
        ∀ w ξ, P1hpRep A' q' w ξ → P1hpRep A q (t.symm w) (f.φ.pullbackForm ξ) := by
  obtain ⟨t, ht⟩ := p1hp_fibre_half h hA
  obtain ⟨s, hs⟩ := p1hp_fibre_half h.symm hA'
  obtain ⟨f₀⟩ : Nonempty ((A.ob q).Iso (A'.ob q')) := by
    obtain ⟨V, V', τ, Θ, hq, rfl, -, hi, -, -⟩ := h
    exact hi q hq
  have h1 : ∀ v, s (t v) = v := fun v => by
    obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA v
    refine (hs f₀.symm _ _ (ht f₀ v ξ hξ)).uniq hA ?_
    have e : f₀.symm.symm.φ.pullbackForm (f₀.symm.φ.pullbackForm ξ) = ξ := p1hp_pull_symm f₀ ξ
    rw [e]; exact hξ
  have h2 : ∀ w, t (s w) = w := fun w => by
    obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA' w
    refine (ht f₀ _ _ (hs f₀.symm w ξ hξ)).uniq hA' ?_
    have e : f₀.symm.φ.pullbackForm (f₀.symm.symm.φ.pullbackForm ξ) = ξ := p1hp_pull_symm' f₀ ξ
    rw [e]; exact hξ
  exact ⟨ContinuousLinearEquiv.equivOfInverse t s h1 h2, fun f => ⟨ht f, hs f.symm⟩⟩

/-- The structure `ξ ↦ -ξ ∘ j` carried along an isomorphism of the fibres which is the pull-back of
forms. -/
theorem P1hpIsJ.conj {q : A.O} {q' : A'.O} (f : (A.ob q).Iso (A'.ob q'))
    {t : (A.p ⁻¹' {q}) →L[ℝ] (A'.p ⁻¹' {q'})} {s : (A'.p ⁻¹' {q'}) →L[ℝ] (A.p ⁻¹' {q})}
    (ht : ∀ v ξ, P1hpRep A q v ξ → P1hpRep A' q' (t v) (f.symm.φ.pullbackForm ξ))
    (hs : ∀ w ξ, P1hpRep A' q' w ξ → P1hpRep A q (s w) (f.φ.pullbackForm ξ))
    {L' : (A'.p ⁻¹' {q'}) →L[ℝ] (A'.p ⁻¹' {q'})} (h : P1hpIsJ A' q' L') :
    P1hpIsJ A q (s.comp (L'.comp t)) := fun v ξ hξ => by
  have h1 := hs _ _ (h _ _ (ht v ξ hξ))
  rw [p1hpNj_pull, p1hp_pull_symm] at h1
  exact h1

/-- **The structure exists on the fibre over `q`** if it exists over `q'` and the charts are
comparable at `(q, q')`. -/
theorem P1hpIsJ.of_loc {q : A.O} {q' : A'.O} (h : P1zbLocAt A A' q q') (hA : A.Good)
    (hA' : A'.Good) (hJ : ∃ L', P1hpIsJ A' q' L') : ∃ L, P1hpIsJ A q L := by
  obtain ⟨t, ht⟩ := p1hp_fibre h hA hA'
  obtain ⟨f⟩ : Nonempty ((A.ob q).Iso (A'.ob q')) := by
    obtain ⟨V, V', τ, Θ, hq, rfl, -, hi, -, -⟩ := h
    exact hi q hq
  obtain ⟨L', hL'⟩ := hJ
  exact ⟨_, hL'.conj f (t := t) (s := t.symm) (ht f).1 (ht f).2⟩

/-- **Isomorphisms of the fibres which are the pull-back of forms commute with the structures.** -/
theorem p1hpJ_comm (hA : A.Good) (hA' : A'.Good) {q : A.O} {q' : A'.O}
    (f : (A.ob q).Iso (A'.ob q')) (t : (A.p ⁻¹' {q}) →L[ℝ] (A'.p ⁻¹' {q'}))
    (s : (A'.p ⁻¹' {q'}) →L[ℝ] (A.p ⁻¹' {q}))
    (ht : ∀ v ξ, P1hpRep A q v ξ → P1hpRep A' q' (t v) (f.symm.φ.pullbackForm ξ))
    (hs : ∀ w ξ, P1hpRep A' q' w ξ → P1hpRep A q (s w) (f.φ.pullbackForm ξ)) (v) :
    t (p1hpJ A q v) = p1hpJ A' q' (t v) := by
  by_cases h : ∃ L, P1hpIsJ A q L
  · have h' : ∃ L, P1hpIsJ A' q' L := by
      obtain ⟨L, hL⟩ := h
      exact ⟨_, hL.conj f.symm (t := s) (s := t) hs ht⟩
    obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA v
    have h1 := ht _ _ (p1hpJ_spec h v ξ hξ)
    rw [p1hpNj_pull] at h1
    exact h1.uniq hA' (p1hpJ_spec h' _ _ (ht v ξ hξ))
  · have h' : ¬ ∃ L, P1hpIsJ A' q' L := fun ⟨L, hL⟩ =>
      h ⟨_, hL.conj f (t := t) (s := s) ht hs⟩
    rw [p1hpJ_zero h, p1hpJ_zero h']
    exact map_zero t

end Fib

/-! ## 4. The smooth charts -/

section Smooth

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R)

/-- `ζ ↦ -ζ ∘ j` in the blocks of the forms along `u`. -/
theorem p1hp_mod_cx {C : P1ggCentre} {R : ℝ} {z : p1ggcO C.W R} {α : StableMap omS2 3 3 d}
    {w : (p1olbFb C) 0} {ζ : Form E2 α.dom}
    (h : P1ollMod C z.down.1 w α ζ) : P1ollMod C z.down.1 (p1olbI C w) α (p1hpNj ζ) := by
  have h3 := h.cx.cx.cx
  have e1 : -(p1olbI C (-(p1olbI C (-(p1olbI C w))))) = p1olbI C w := by
    simp only [map_neg, neg_neg, p1olbI_sq]
  have e2 : (fun p => (((ζ p).comp (α.dom.j.J p)).comp (α.dom.j.J p)).comp (α.dom.j.J p)) =
      p1hpNj ζ := by
    funext p
    ext1 v
    have hj := congrArg (fun L : E2 →L[ℝ] E2 => L (α.dom.j.J p v)) (α.dom.j.sq p)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at hj
    simp only [p1hpNj, ContinuousLinearMap.comp_apply, neg_apply]
    rw [hj, map_neg]
  rw [e1] at h3
  exact e2 ▸ h3

/-- **On the smooth charts `p1olbJF` represents `ξ ↦ -ξ ∘ j`.** -/
theorem p1hp_smooth_isJ (x : (p1hsB K hR d).O) :
    ∃ L, P1hpIsJ (p1hsB K hR d) x L ∧ ∀ v, (L v : (p1hsB K hR d).K) = (p1olbJF K.C x v).1 := by
  have key : ∃ t : ((p1hsB K hR d).p ⁻¹' {x}) →L[ℝ] ((p1hsB K hR d).p ⁻¹' {x}), ∀ v,
      (t v : (p1hsB K hR d).K) = p1hsTb (Ψ := p1ollUni (p1ggcPoly K.C.W hR))
        (Ψ' := p1ollUni (p1ggcPoly K.C.W hR)) (E := K.C.W) (E' := K.C.W)
        (fun _ => p1olbI K.C) id v.1 :=
    p1hsTb_fib (Ψ := p1ollUni (p1ggcPoly K.C.W hR)) (Ψ' := p1ollUni (p1ggcPoly K.C.W hR))
      (E := K.C.W) (E' := K.C.W) (fun _ => p1olbI K.C) id x
  obtain ⟨t, ht⟩ := key
  have ht' : ∀ v : (p1hsB K hR d).p ⁻¹' {x}, (t v : (p1hsB K hR d).K) = (p1olbJF K.C x v).1 :=
    fun v => (ht v).trans (p1olbK_ext (show (v.1 : (p1hsB K hR d).K).1.1 = x from v.2) rfl)
  refine ⟨t, fun v ξ hξ => ?_, ht'⟩
  obtain ⟨k, rfl⟩ := v
  have h1 := (p1hpRep_iff p1hsB_good k ξ).1 hξ
  have h2 : (p1hsB K hR d).Rep (p1olbMk ((p1hsB K hR d).p k) (p1olbI K.C (p1olbCo k)))
      (p1hpNj ξ) := p1hp_mod_cx h1
  have h3 := (p1hpRep_iff p1hsB_good (A := p1hsB K hR d)
    (p1olbMk ((p1hsB K hR d).p k) (p1olbI K.C (p1olbCo k))) (p1hpNj ξ)).2 h2
  have e : t ⟨k, rfl⟩ =
      (⟨p1olbMk ((p1hsB K hR d).p k) (p1olbI K.C (p1olbCo k)), rfl⟩ :
        (p1hsB K hR d).p ⁻¹' {(p1hsB K hR d).p k}) := Subtype.ext (ht' _)
  exact e.symm ▸ h3

theorem p1hpJ_smooth (x : (p1hsB K hR d).O) (v) :
    (p1hpJ (p1hsB K hR d) x v : (p1hsB K hR d).K) = (p1olbJF K.C x v).1 := by
  obtain ⟨L, hL, h⟩ := p1hp_smooth_isJ (d := d) K hR x
  rw [p1hpJ_eq p1hsB_good hL]
  exact h v

end Smooth

/-! ## 5. Local data from a comparison with a smooth chart -/

/-- The evaluation `T_z(x) = o(x)(z)` of the objects of a bundle chart, for the points with domain
`S²` (`GWMemoir.p1olEvS`). -/
abbrev p1hpT (A : P1zbB d) (z : S2) (x : A.O) : E3 := p1olEvS (A.ob x) z

/-- **Local data at a point comparable to a smooth chart**: for a bundle chart `A` with forms and a
section `f` which represents `∂̄_J`, if `A` is comparable at the smooth point `x₀` to the smooth
chart at some centre and some radius, then there are complex linear operators near `x₀` for the
evaluations and for `ξ ↦ -ξ ∘ j`. -/
theorem p1hp_md_of_loc {A : P1zbB d} (hA : A.Good) {f : A.O → A.K} (hf : IsSection A.p f)
    (hrep : ∀ x, A.Rep (f x) ((A.ob (A.p (f x))).dbar jStd)) {x₀ : A.O}
    (hs : x₀ ∈ A.P.smoothSet) (K : P1hsCen) (hδ : 0 < K.C.δ 0) {R : ℝ} (hR : 0 < R)
    {y : (p1hsB K hR d).O} (h : P1zbLocAt A (p1hsB K hR d) x₀ y) :
    Nonempty (P1olMd A.B f (fun w v => crossL w v) (p1hpT A) (fun x v => p1hpJ A x v) x₀) := by
  -- the centre `ex(u, η)` at the point
  have hy : y ∈ (p1ggcPoly K.C.W hR).smoothSet := by
    obtain ⟨V, V', τ, Θ, hq, rfl, hl, -, ht, -⟩ := h
    obtain ⟨L, hLϕ, -⟩ := p1hs_exists_localIso hl fun x hx =>
      (ht x hx).imp' ContinuousLinearMap.toLinearMap fun t h => h
    have h1 := (L.mem_smoothSet_iff hq).1 hs
    rw [hLϕ] at h1
    exact h1
  have hsx : y.down.1 ∈ K.C.W.smooth := p1olbBc_smooth K.C hR hy
  have hw := p1hsU_smooth K.C hsx
  have hcl : P1soClass sphere3 (p1hsU K.C y.down.1) := (p1hsU_class K.C _).2 K.cls
  let K' : P1hsCen := p1hsAt hw hcl K.C.δ K.C.h0 K.C.hmono
  have hr' : 0 < p1olbRad K'.C := p1olbRad_pos K'.C
  let q' : p1ggcO K'.C.W (p1olbRad K'.C) := ULift.up ⟨0, mem_ball_self hr'⟩
  have hi : Nonempty ((p1hsMap K R d y).Iso (p1hsMap K' (p1olbRad K'.C) d q')) :=
    p1hsStable_iso_iff.2 (p1hsU_zero K'.C).symm
  obtain ⟨V, V', τ, Θ, hq, hqq, hl, hio, ht, hr⟩ := h.trans (p1hsB_loc K K' hR hr' d y q' hi)
  have hgood : (p1hsB K' hr' d).Good := p1hsB_good
  have hcomp := p1hsSec_compat hgood hf (p1hsSec_isSection K' hr') hrep
    (p1hsSec_rep K' hr' d) hl hio hr
  obtain ⟨L, hLϕ, hLΦ⟩ := p1hs_exists_localIso hl fun x hx =>
    (ht x hx).imp' ContinuousLinearMap.toLinearMap fun t h => h
  subst hLϕ hLΦ
  have hc : ∀ x ∈ V, L.Φ (f x) = p1olbSec K'.C (p1hsGd K') (L.ϕ x) := fun x hx =>
    (hcomp x hx).trans (p1hsSec_eq K' hr' (p1hsGd K') le_rfl _)
  obtain ⟨Γ⟩ := p1hs_exists_gg K'.C hcl
  obtain ⟨M, hM⟩ := p1hp_main K'.C (p1hsGd K') hδ Γ hr' le_rfl (L.ϕ x₀) hl.isOpen'
    (hl.mapsTo hq)
  refine P1olMd.pull L (p1hs_pull_eq L hf hc) (p1olbSec_isSection K'.C _) (fun z b hb => ?_)
    (fun a ha v w hvw => ?_) hq M hM
  · obtain ⟨g⟩ := hio b hb
    exact (p1olEvS_iso g z).trans (p1olbT_rep K'.C (p1hs_rep _) z)
  · -- both vectors represent the same form
    have hloc : P1zbLocAt A (p1hsB K' hr' d) a (L.ϕ a) :=
      ⟨V, V', L.ϕ, L.Φ, ha, rfl, hl, hio, ht, hr⟩
    obtain ⟨L', hL', hLF⟩ := p1hp_smooth_isJ (d := d) K' hr' (L.ϕ a)
    have hJ := p1hpJ_spec (P1hpIsJ.of_loc hloc hA hgood ⟨L', hL'⟩)
    obtain ⟨t, ht'⟩ := ht a ha
    obtain ⟨g⟩ := hio a ha
    have hfw : ∀ v ξ, P1hpRep A a v ξ →
        P1hpRep (p1hsB K' hr' d) (L.ϕ a) (t v) (g.symm.φ.pullbackForm ξ) := by
      intro v ξ hξ
      obtain ⟨k, rfl⟩ := v
      intro g'
      have e : ((t ⟨k, rfl⟩ : (p1hsB K' hr' d).p ⁻¹' {L.ϕ (A.p k)}) : (p1hsB K' hr' d).K) =
        L.Φ k := ht' _
      revert g'
      rw [e]
      intro g'
      have h1 := (hr k ha (g.trans g')).1 ξ ((p1hpRep_iff hA k ξ).1 hξ)
      rw [p1zb_pull_via g (g.trans g') ξ] at h1
      have e2 : (g.symm.trans (g.trans g')).symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) =
          g'.symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) :=
        p1zb_pull_congr _ _ (fun y => g.φ.φ.apply_symm_apply (g'.φ.φ.symm y)) _
      rwa [e2] at h1
    obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA v
    have h1 := hfw _ _ (hJ v ξ hξ)
    rw [p1hpNj_pull] at h1
    have hwt : t v = w := Subtype.ext ((ht' v).trans hvw)
    have h2 := hL' _ _ (hfw v ξ hξ)
    rw [hwt] at h2
    exact (ht' _).symm.trans ((congrArg Subtype.val (h1.uniq hgood h2)).trans (hLF w))

end GWMemoir
