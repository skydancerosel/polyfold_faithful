import GWMemoir.P1Hp2
import GWMemoir.P1Hs17

/-!
# The natural orientation of `∂̄_J` over one bundle chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation), for stable maps of genus `0` with three marked points
and class `[ℙ¹]`; read through the 2021 book, Definition 6.6.16.

Let `A` be a bundle chart with forms and `f` a section which represents `∂̄_J`.

* `p1hpGl A`: the points `x` for which the domain of `o(x)` is `S²` with its three marked points;
* **`P1hpOr A`**: the condition on the chart: the points with a nodal domain are thin, and `A` is
  comparable at every smooth point of `p1hpGl A` to a smooth chart `p1hsB K hR d` with `0 < δ₀`;
  `P1hpOr.of_smooth`: the second part holds if `A` is comparable to all smooth charts and its
  objects have genus `0` and the class `[ℙ¹]`; `p1hpOr_smooth`: the smooth charts satisfy it;
* **`P1hpNat o`**: `o` is an orientation of `f` which is complex at every smooth point `x` of
  `p1hpGl A`, for the structure with `dT_z(J v) = T_z × dT_z v` on the tangent space and
  `ξ ↦ -ξ ∘ j` on the fibre;
* **`p1hpNat_exists`**, **`p1hpNat_unique`**: there is exactly one such orientation;
* `P1hpCmp Λ`: the local strong bundle isomorphism `Λ` is a comparison with forms;
  **`p1hp_agree`**: the natural orientations of two charts correspond under every comparison.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {d : ℝ}

/-! ## 1. The condition on a chart -/

/-- **The points with a smooth domain**: the domain of `o(x)` is `S²` with three marked points. -/
def p1hpGl (A : P1zbB d) : Set A.O := {x | Nonempty ((A.ob x).dom.Iso sphere3)}

theorem p1hpGl_iff_of_iso {A A' : P1zbB d} {x : A.O} {x' : A'.O} (f : (A.ob x).Iso (A'.ob x')) :
    x ∈ p1hpGl A ↔ x' ∈ p1hpGl A' :=
  ⟨fun ⟨φ⟩ => ⟨f.symm.φ.trans φ⟩, fun ⟨φ⟩ => ⟨f.φ.trans φ⟩⟩

/-- **The condition on a bundle chart for the natural orientation**: the points with a nodal domain
are thin, and at every smooth point with a smooth domain the chart is comparable, with forms, to a
smooth chart `Ψ_u` at a smooth map `u` of the class `[ℙ¹]`, of some radius, with a weight
`δ₀ > 0`. -/
structure P1hpOr (A : P1zbB d) : Prop where
  thin : P1ohThin (p1hpGl A)
  loc : ∀ x ∈ p1hpGl A, x ∈ A.P.smoothSet → ∃ (K : P1hsCen) (R : ℝ) (hR : 0 < R)
    (y : (p1hsB K hR d).O), 0 < K.C.δ 0 ∧ P1zbLocAt A (p1hsB K hR d) x y

theorem p1hp_nodes_of_iso {X : NodalSurface 3} (φ : X.Iso sphere3) : X.nodes = ∅ :=
  image_eq_empty.1 (φ.nodes.trans rfl)

/-- **The condition from comparisons with all smooth charts**: if the points with a nodal domain are
thin, the objects have genus `0` and the class `[ℙ¹]`, and the chart is comparable to all smooth
charts, then `P1hpOr`. -/
theorem P1hpOr.of_smooth {A : P1zbB d} (ht : P1ohThin (p1hpGl A))
    (hg : ∀ x, (A.ob x).dom.arithGenus = 0) (hc : ∀ x, P1soClass (A.ob x).dom (A.ob x).u)
    {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (h : ∀ (K : P1hsCen) {R : ℝ} (hR : 0 < R), K.C.δ = δ → P1zbLoc A (p1hsB K hR d)) :
    P1hpOr A where
  thin := ht
  loc x hx _ := by
    obtain ⟨φ⟩ := hx
    obtain ⟨K, R, hR, z, hK, hz⟩ := p1hs_prop_3_10 (A.ob x) (hg x) (p1hp_nodes_of_iso φ) (hc x) δ
      h0.le hmono
    exact ⟨K, R, hR, z, by rw [hK]; exact h0, h K hR hK x z hz⟩

/-- **The smooth charts satisfy the condition.** -/
theorem p1hpOr_smooth (K : P1hsCen) (hδ : 0 < K.C.δ 0) {R : ℝ} (hR : 0 < R) :
    P1hpOr (p1hsB K hR d) where
  thin := by
    have e : p1hpGl (p1hsB K hR d) = univ :=
      eq_univ_of_forall fun x => ⟨NodalSurface.Iso.refl sphere3⟩
    rw [e]
    exact p1ohThin_univ (p1hsB K hR d).P
  loc x _ _ := ⟨K, R, hR, x, hδ, p1zbLocAt_self p1hsB_good x⟩

/-! ## 2. The natural orientation -/

section Nat

variable {A : P1zbB d} {f : A.O → A.K} (hft : A.B.IsScFredholmSectionTame f)

/-- The families `x ↦ o_x ∈ Or_x^f` over a chart. -/
abbrev P1hpFam (hft : A.B.IsScFredholmSectionTame f) : Type 1 :=
  ∀ x (hs : x ∈ A.P.smoothSet), Orx f hft.toIsScFredholmSection x hs

/-- **`o` is an orientation of `f` which is complex at the smooth points with a smooth domain.** -/
def P1hpNat (o : P1hpFam hft) : Prop :=
  P1onIsSectionOr hft o ∧ ∀ x ∈ p1hpGl A, ∀ hs,
    P1zbCx (B := A.B) hft.toIsScFredholmSection (fun w v => crossL w v) (p1hpT A) (p1hpJ A) x hs
      (o x hs)

variable (hX : A.P.IsTame) (hb : A.P.AdmitsBumpFunctions)

include hX hb in
/-- **There is at most one natural orientation.** -/
theorem p1hpNat_unique (hO : P1ohThin (p1hpGl A)) {o o' : P1hpFam hft} (h : P1hpNat hft o)
    (h' : P1hpNat hft o') : o = o' := p1hp_unique hX hb hft hO h.1 h'.1 h.2 h'.2

include hX hb in
/-- **The natural orientation of a section which represents `∂̄_J` exists.** -/
theorem p1hpNat_exists (hA : A.Good) (hf : IsSection A.p f)
    (hrep : ∀ x, A.Rep (f x) ((A.ob (A.p (f x))).dbar jStd)) (hO : P1hpOr A) :
    ∃ o : P1hpFam hft, P1hpNat hft o :=
  p1hp_exists hX hb hft hO.thin fun x hx hs => by
    obtain ⟨K, R, hR, y, hδ, h⟩ := hO.loc x hx hs
    exact p1hp_md_of_loc hA hf hrep hs K hδ hR h

end Nat

/-! ## 3. Comparisons -/

section Cmp

variable {A A' : P1zbB d} {V : Set A.O} {V' : Set A'.O}

/-- **The local strong bundle isomorphism `Λ` is a comparison with forms.** -/
structure P1hpCmp (Λ : StrongBundle.LocalIso A.B A'.B V V') : Prop where
  loc : ∀ x ∈ V, P1zbLocAt A A' x (Λ.ϕ x)
  rep : ∀ k, A.p k ∈ V → ∀ g : (A.ob (A.p k)).Iso (A'.ob (A'.p (Λ.Φ k))),
    ∀ ξ, A.Rep k ξ → A'.Rep (Λ.Φ k) (g.symm.φ.pullbackForm ξ)

/-- The local comparison at a pair of points as a local strong bundle isomorphism. -/
theorem P1zbLocAt.exists_cmp {q : A.O} {q' : A'.O} (h : P1zbLocAt A A' q q') :
    ∃ (V : Set A.O) (V' : Set A'.O) (Λ : StrongBundle.LocalIso A.B A'.B V V'), q ∈ V ∧
      Λ.ϕ q = q' ∧ P1hpCmp Λ := by
  obtain ⟨V, V', τ, Θ, hq, hqq, hl, hio, ht, hr⟩ := h
  obtain ⟨L, hLϕ, hLΦ⟩ := p1hs_exists_localIso hl fun x hx =>
    (ht x hx).imp' ContinuousLinearMap.toLinearMap fun t h => h
  subst hLϕ hLΦ
  exact ⟨V, V', L, hq, hqq, fun x hx => ⟨V, V', L.ϕ, L.Φ, hx, rfl, hl, hio, ht, hr⟩,
    fun k hk g => (hr k hk g).1⟩

namespace P1hpCmp

variable {Λ : StrongBundle.LocalIso A.B A'.B V V'} (C : P1hpCmp Λ)
include C

theorem iso {x : A.O} (hx : x ∈ V) : Nonempty ((A.ob x).Iso (A'.ob (Λ.ϕ x))) := by
  obtain ⟨W, W', τ, Θ, hq, e, -, hi, -, -⟩ := C.loc x hx
  rw [← e]
  exact hi x hq

/-- `Λ` on the fibres is the pull-back of forms. -/
theorem fwd (hA : A.Good) {a : A.O} (ha : a ∈ V) (g : (A.ob a).Iso (A'.ob (Λ.ϕ a)))
    {v : A.p ⁻¹' {a}} {w : A'.p ⁻¹' {Λ.ϕ a}} (hw : Λ.Φ v = w) {ξ : Form E2 (A.ob a).dom}
    (h : P1hpRep A a v ξ) : P1hpRep A' (Λ.ϕ a) w (g.symm.φ.pullbackForm ξ) := by
  obtain ⟨k, rfl⟩ := v
  obtain ⟨w, hw'⟩ := w
  change Λ.Φ k = w at hw
  subst hw
  intro g'
  have h1 := C.rep k ha (g.trans g') ξ ((p1hpRep_iff hA k ξ).1 h)
  rw [p1zb_pull_via g (g.trans g') ξ] at h1
  have e2 : (g.symm.trans (g.trans g')).symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) =
      g'.symm.φ.pullbackForm (g.symm.φ.pullbackForm ξ) :=
    p1zb_pull_congr _ _ (fun y => g.φ.φ.apply_symm_apply (g'.φ.φ.symm y)) _
  rwa [e2] at h1

/-- **`Λ` commutes with the structures `ξ ↦ -ξ ∘ j`.** -/
theorem comm (hA : A.Good) (hA' : A'.Good) {a : A.O} (ha : a ∈ V) (v : A.p ⁻¹' {a})
    (w : A'.p ⁻¹' {Λ.ϕ a}) (hw : Λ.Φ v = w) : Λ.Φ (p1hpJ A a v) = p1hpJ A' (Λ.ϕ a) w := by
  obtain ⟨g⟩ := C.iso ha
  obtain ⟨t, ht⟩ := p1hp_fibre (C.loc a ha) hA hA'
  have key : ∀ v : A.p ⁻¹' {a}, (t v : A'.K) = Λ.Φ v := fun v => by
    obtain ⟨ξ, hξ⟩ := P1hpRep.ex hA v
    have hp : A'.p (Λ.Φ v) = Λ.ϕ a := by
      rw [Λ.covers _ (by rw [show A.p v = a from v.2]; exact ha), show A.p v = a from v.2]
    exact congrArg Subtype.val (((ht g).1 v ξ hξ).uniq hA'
      (C.fwd hA ha g (w := ⟨Λ.Φ v, hp⟩) rfl hξ))
  have e : t v = w := Subtype.ext ((key v).trans hw)
  have h := p1hpJ_comm hA hA' g (t := t) (s := t.symm) (ht g).1 (ht g).2 v
  rw [← key]
  exact congrArg Subtype.val (h.trans (congrArg _ e))

/-- Sections which represent `∂̄_J` correspond. -/
theorem sec (hA' : A'.Good) {f : A.O → A.K} {f' : A'.O → A'.K} (hf : IsSection A.p f)
    (hf' : IsSection A'.p f') (rf : ∀ x, A.Rep (f x) ((A.ob (A.p (f x))).dbar jStd))
    (rf' : ∀ x, A'.Rep (f' x) ((A'.ob (A'.p (f' x))).dbar jStd)) :
    EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) V := by
  refine p1hs_pull_eq Λ hf fun x hx => ?_
  have hx' : A.p (f x) ∈ V := by rw [hf]; exact hx
  have hc : A'.p (Λ.Φ (f x)) = Λ.ϕ x := by rw [Λ.covers _ hx', hf]
  obtain ⟨g⟩ : Nonempty ((A.ob (A.p (f x))).Iso (A'.ob (A'.p (Λ.Φ (f x))))) := by
    rw [Λ.covers _ hx']; exact C.iso hx'
  have h1 := C.rep _ hx' g _ (rf x)
  rw [g.symm.pullbackForm_dbar jStd] at h1
  have e : A'.p (Λ.Φ (f x)) = A'.p (f' (Λ.ϕ x)) := hc.trans (hf' _).symm
  obtain ⟨g'⟩ : Nonempty ((A'.ob (A'.p (Λ.Φ (f x)))).Iso (A'.ob (A'.p (f' (Λ.ϕ x))))) := by
    rw [e]; exact ⟨StableMap.Iso.refl _⟩
  refine hA'.uniq _ _ e g' _ h1 ?_
  rw [g'.symm.pullbackForm_dbar jStd]
  exact rf' _

end P1hpCmp

variable {Λ : StrongBundle.LocalIso A.B A'.B V V'} (C : P1hpCmp Λ) (hA : A.Good) (hA' : A'.Good)
  {f : A.O → A.K} {f' : A'.O → A'.K} (hft : A.B.IsScFredholmSectionTame f)
  (hft' : A'.B.IsScFredholmSectionTame f') (hfΛ : EqOn f (Λ.Ψ ∘ f' ∘ Λ.ϕ) V)
  (hX : A.P.IsTame) (hb : A.P.AdmitsBumpFunctions) (hX' : A'.P.IsTame)
  (hb' : A'.P.AdmitsBumpFunctions)

include C hA hA' in
/-- A comparison carries complex orientations to complex orientations. -/
theorem p1hp_cx_via {a : A.O} (ha : a ∈ V) (hs : a ∈ A.P.smoothSet)
    {o' : Orx f' hft'.toIsScFredholmSection (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)}
    (h : P1zbCx (B := A'.B) hft'.toIsScFredholmSection (fun w v => crossL w v) (p1hpT A')
      (p1hpJ A') (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs) o') :
    P1zbCx (B := A.B) hft.toIsScFredholmSection (fun w v => crossL w v) (p1hpT A) (p1hpJ A) a hs
      (Λ.orxVia hft.toIsScFredholmSection hft'.toIsScFredholmSection hfΛ
        hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough ha hs o') :=
  P1zbCx.via hft.toIsScFredholmSection Λ hfΛ hb.hasScPlusSectionsThrough
    hb'.hasScPlusSectionsThrough (fun z _ hbV => (C.iso hbV).elim fun g => p1olEvS_iso g z)
    (fun _ haV v w hw => C.comm hA hA' haV v w hw) ha hs h

include C hA hA' hX hX' in
/-- **The natural orientations of two charts correspond under every comparison**, at the nodal
points included. -/
theorem p1hp_agree (hO : P1ohThin (p1hpGl A)) {o : P1hpFam hft} {o' : P1hpFam hft'}
    (h : P1hpNat hft o) (h' : P1hpNat hft' o') {a : A.O} (ha : a ∈ V) (hs : a ∈ A.P.smoothSet) :
    o a hs = Λ.orxVia hft.toIsScFredholmSection hft'.toIsScFredholmSection hfΛ
      hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough ha hs
      (o' (Λ.ϕ a) ((Λ.mem_smoothSet_iff ha).1 hs)) := by
  have c := (p1on_isSectionOr_iff hX hb hft o).1 h.1
  have c' := p1on_isContOrOn_pullOrx hX hb hft hX' hb' hft' Λ hfΛ h'.1
  have e : ∀ b (hbV : b ∈ V) (hbs : b ∈ A.P.smoothSet),
      Λ.pullOrx hft.toIsScFredholmSection hft'.toIsScFredholmSection hfΛ
        hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough o' b hbs =
      Λ.orxVia hft.toIsScFredholmSection hft'.toIsScFredholmSection hfΛ
        hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough hbV hbs
        (o' (Λ.ϕ b) ((Λ.mem_smoothSet_iff hbV).1 hbs)) := fun b hbV hbs => dif_pos hbV
  obtain ⟨W, hWo, haW, hWV, hWc⟩ := (p1ohThin_univ A.P).conn a V Λ.isOpen_U ha
  rw [inter_univ] at hWc
  obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := A.P) (hWo.inter hO.isOpen)
    (hO.dense.inter_open_nonempty W hWo ⟨a, haW⟩)
  refine (p1oh_or_eq_of_eq _ c c' hWo hWc (subset_univ _) hWV hz.1 haW (A.P.smoothVal_mem z) hs
    ?_).trans (e a ha hs)
  rw [e _ (hWV hz.1)]
  obtain ⟨g⟩ := C.iso (hWV hz.1)
  exact (h.2 _ hz.2 _).unique (p1hp_cx_via C hA hA' hft hft' hfΛ hb hb' (hWV hz.1) _
    (h'.2 _ ((p1hpGl_iff_of_iso g).1 hz.2) _))

end Cmp

end GWMemoir
