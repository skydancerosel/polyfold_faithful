import GWMemoir.P1SmSm
import GWMemoir.P1NP312Unif
import GWMemoir.P1NMarkSa

/-!
# The ghost-bubble chart and the smooth chart: the objects they share

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 3.13 and Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked
points and `Q = ℙ¹ = S²`: the overlap of a ghost-bubble chart `N_s` (`p1npUnif`, objects
`p1nfObj s h x`) with the smooth chart `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` (`p1SmUnif`).

Over `a = 0` the domain of an object of `N_s` has a nodal pair and the domain `sphere3` of the
smooth chart has none; so no object of `N_s` over `a = 0` is isomorphic to an object of the smooth
chart (`p1nst_isEmpty_zero`).  Over `a ≠ 0` the domain of an object of `N_s` is the sphere model
`(S², w(a))` of `S_a`, whose three marked points `w(a) = nodeSa_marked a ∘ p1NLab s` form a point
`W(a)` of `Conf₃(S²)` (`p1nstW`).  A domain isomorphism `(S², w(a)) → sphere3` is a holomorphic
automorphism of `S²` sending `w(a)ᵢ` to `eᵢ`, hence `M_{W(a)}⁻¹` (`p1nst_domIso_apply`, by
`p1Mob_unique`), and `M_{W(a)}⁻¹` is one (`p1nstDomIso`).  So:

* **`p1nst_iso_iff_ne`**: for `a ≠ 0`, `N_s(x) ≅ Ψ_sm(p, ξ)` iff
  `M_p ∘ ex_id(ξ) = u_x ∘ M_{W(a)}`, `u_x` the map of `N_s(x)` on the sphere model (`p1nstU`).
* **`p1nst_iso_iff`**: `N_s(x) ≅ Ψ_sm(p, ξ)` iff `a ≠ 0`, `p` is the triple of values of `u_x` at
  the marked points (`p1nfEv`), and `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W(a)}` (`p1nstNorm`, the
  normalization of `u_x` by the Möbius maps fixing the three marked points of source and target).
* `p1nst_iso_ev`, `p1nst_iso_ex`: the two halves of the forward direction.
* **`p1nst_iso_unique`**: an object of `N_s` is isomorphic to at most one object of the smooth
  chart.
* `p1nst_iso_of_norm`: the converse in the form used for the chart map.

The witness `p1nst_iso_witness` gives, for the standard triple, the isomorphism of
`(S², w)` with `sphere3` for `w` the standard marking.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The marked points of `S_a` as a point of `Conf₃(S²)` -/

section Conf

variable {a : ℂ}

lemma p1nst_lab_ne (s : Fin 3) {i j : Fin 3} (hij : i ≠ j) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_marked a (p1NLab s i) ≠ nodeSa_marked a (p1NLab s j) := fun e =>
  hij ((p1NLab s).injective (nodeSa_marked_injective ha0 ha e))

/-- **The three marked points of the sphere model of `S_a`** (stratum `s`) as a point of
`Conf₃(S²)`: `w(a)ᵢ = nodeSa_marked a (p1NLab s i)`. -/
def p1nstW (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : p1Conf3 :=
  ⟨(nodeSa_marked a (p1NLab s 0), nodeSa_marked a (p1NLab s 1), nodeSa_marked a (p1NLab s 2)),
    p1nst_lab_ne s (by decide) ha0 ha, p1nst_lab_ne s (by decide) ha0 ha,
    p1nst_lab_ne s (by decide) ha0 ha⟩

lemma p1Pt_p1nstW (s : Fin 3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (i : Fin 3) :
    p1Pt (p1nstW s a ha0 ha) i = nodeSa_marked a (p1NLab s i) := by
  fin_cases i <;> rfl

/-- The points of `W(a)` are the marked points of the glued surface `p1NDomSa s a`. -/
lemma p1Pt_p1nstW_dom (s : Fin 3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (i : Fin 3) :
    p1Pt (p1nstW s a ha0 ha) i = (p1NDomSa s a ha0 ha).marked i :=
  p1Pt_p1nstW s ha0 ha i

end Conf

/-! ## 2. Isomorphisms of a marked sphere with `sphere3` -/

section Dom

variable {w : Fin 3 → S2} {hw : Injective w}

/-- **The holomorphic automorphism of a domain isomorphism** `(S², w) → sphere3`. -/
def p1nstAut (f : (p1nmSph w hw).Iso sphere3) : HolAutS2 where
  φ := f.φ
  ψ := f.φ.symm
  smooth_φ := f.φ.contMDiff
  smooth_ψ := f.φ.symm.contMDiff
  left := f.φ.symm_apply_apply
  right := f.φ.apply_symm_apply
  holo y v := (congrArg (fun L => L v) (f.holo y)).symm

/-- **A domain isomorphism `(S², w) → sphere3` is `M_W⁻¹`**, `W` the triple `w`: its inverse is a
holomorphic automorphism with `eᵢ ↦ wᵢ`, hence `M_W` (`p1Mob_unique`). -/
theorem p1nst_domIso_apply (W : p1Conf3) (hW : ∀ i, p1Pt W i = w i)
    (f : (p1nmSph w hw).Iso sphere3) (y : S2) : f.φ y = p1MobInv W y := by
  have hs : ∀ i, (p1nstAut f).symm.φ (pt i) = p1Pt W i := fun i => by
    have hm : f.φ (w i) = pt i := f.marked i
    change f.φ.symm (pt i) = p1Pt W i
    rw [hW i, ← hm]
    exact f.φ.symm_apply_apply _
  have h := congrFun (p1Mob_unique W (p1nstAut f).symm hs) (f.φ y)
  change f.φ.symm (f.φ y) = p1Mob W (f.φ y) at h
  exact (p1MobInv_p1Mob W _).symm.trans
    (congrArg (p1MobInv W) (h.symm.trans (f.φ.symm_apply_apply y)))

/-- **`M_W⁻¹` as an isomorphism `(S², w) → sphere3`**, `W` the triple `w`. -/
def p1nstDomIso (W : p1Conf3) (hW : ∀ i, p1Pt W i = w i) : (p1nmSph w hw).Iso sphere3 where
  φ := p1MAutDiffeo (p1MobAut W).symm
  holo x := ContinuousLinearMap.ext fun v => ((p1MobAut W).symm.holo x v).symm
  marked i := by
    change p1MobInv W (w i) = pt i
    rw [← hW i, p1MobInv_eval]
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 S2)) = ∅
    exact image_empty _

@[simp] lemma p1nstDomIso_apply (W : p1Conf3) (hW : ∀ i, p1Pt W i = w i) (y : S2) :
    (p1nstDomIso (hw := hw) W hW).φ y = p1MobInv W y := rfl

end Dom

/-! ## 3. The objects of `N_s` and of the smooth chart -/

section Obj

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

variable (hA δ h0 hmono hD hG hσ hδ0 hβ) in
/-- `|a| < 1/2` at a point of `O`. -/
lemma p1nst_half (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : ‖x.1.1‖ < 1 / 2 :=
  saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1

variable (c β) in
/-- **The map of the object of `x = (a, η)` on the sphere model of `S_a`**:
`u_x = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` (`p1NMapSa` with the local addition `p1NLoc`). -/
def p1nstU (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) : S2 → S2 :=
  p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)

/-- The triple `W(a)` of the point `x = (a, η)`, `a ≠ 0`. -/
abbrev p1nstWx (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    p1Conf3 :=
  p1nstW s x.1.1 ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x)

variable (c β) in
/-- **The normalized map** `M_p⁻¹ ∘ u_x ∘ M_{W(a)}`: the map of `N_s(x)` read on `sphere3` and
moved by the Möbius map with `pᵢ ↦ eᵢ`. -/
def p1nstNorm (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (y : S2) : S2 :=
  p1MobInv p (p1nstU c β x (p1Mob (p1nstWx s x ha0) y))

variable (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r)

/-- **Over `a = 0` an object of `N_s` is isomorphic to no stable map without nodal pairs**: the
domain `p1NDom0 s` has the nodal pair of `twoSpheres`. -/
theorem p1nst_isEmpty_zero (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 = 0)
    {α : StableMap omS2 3 3 (δ 0)} (hα : α.dom.nodes = ∅) : IsEmpty ((p1nfObj s h x).Iso α) := by
  refine ⟨fun f => ?_⟩
  have hn := f.φ.nodes
  rw [hα] at hn
  have hne : (p1nfObj s h x).dom.nodes.Nonempty := by
    rw [p1nfObj_of_zero s h x ha0]
    exact ⟨_, mem_singleton _⟩
  exact (hne.image _).ne_empty hn

/-- The domain `sphere3` of the smooth chart has no nodal pairs. -/
lemma p1nst_sm_nodes (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0)
    (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) (d : ℝ) :
    (p1SmStableMap hAs δs h0s hmonos p ξ hξ d).dom.nodes = ∅ := rfl

/-- **The object of `N_s` over `a ≠ 0`**: domain the sphere model with marking `W(a)`, map
`u_x`. -/
lemma p1nst_obj_ne (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    (p1nfObj s h x).dom = p1nmSph (nodeSa_marked x.1.1 ∘ p1NLab s)
        ((nodeSa_marked_injective ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x)).comp
          (p1NLab s).injective) ∧
      HEq (p1nfObj s h x).u (p1nstU c β x) := by
  rw [p1nfObj_of_ne s h x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- **The isomorphisms `N_s(x) → Ψ_sm(p, ξ)` over `a ≠ 0`** (Proposition 3.12 across the two
charts): they exist iff `M_p ∘ ex_id(ξ) = u_x ∘ M_{W(a)}`. -/
theorem p1nst_iso_iff_ne (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) ↔
      ∀ y, p1SmU hAs δs h0s hmonos p ξ y = p1nstU c β x (p1Mob (p1nstWx s x ha0) y) := by
  have hW := p1Pt_p1nstW s ha0 (p1nst_half hA δ h0 hmono hD hG hσ hδ0 hβ x)
  rw [p1nfObj_of_ne s h x ha0]
  constructor
  · rintro ⟨f⟩ y
    have e : f.φ.φ (p1Mob (p1nstWx s x ha0) y) = y :=
      (p1nst_domIso_apply (w := nodeSa_marked x.1.1 ∘ p1NLab s) _ hW f.φ _).trans
        (p1MobInv_p1Mob _ _)
    have hc := f.comm (p1Mob (p1nstWx s x ha0) y)
    exact (congrArg (p1SmU hAs δs h0s hmonos p ξ) e).symm.trans hc
  · intro hu
    refine ⟨⟨p1nstDomIso (w := nodeSa_marked x.1.1 ∘ p1NLab s) _ hW, fun z => ?_⟩⟩
    exact (hu _).trans (congrArg (p1nstU c β x) (p1Mob_p1MobInv _ _))

/-- The value of the map of a smooth-chart object at `eᵢ`, read from an isomorphism: the values
at the marked points are preserved. -/
lemma p1nst_iso_marked {m k : ℕ} {d : ℝ} {α β' : StableMap omS2 m k d} (f : α.Iso β')
    (i : Fin m) : β'.u (β'.dom.marked i) = α.u (α.dom.marked i) := by
  rw [← f.φ.marked i]
  exact f.comm _

/-- **An isomorphism `N_s(x) → Ψ_sm(p, ξ)` forces `p` to be the triple of values at the marked
points** (`p1nfEv`). -/
theorem p1nst_iso_ev (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) (i : Fin 3) :
    p1Pt p i = p1nfEv hA δ h0 hmono hD s c x.1.2 i := by
  have e := p1nst_iso_marked f i
  rw [p1nfObj_ev s h x i] at e
  rw [← e]
  exact (p1SmU_eval hAs δs h0s hmonos p ξ i).symm

/-- **An isomorphism `N_s(x) → Ψ_sm(p, ξ)` forces `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W(a)}`.** -/
theorem p1nst_iso_ex (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) (y : S2) :
    p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1nstNorm c β s x ha0 p y := by
  have hu := (p1nst_iso_iff_ne s h x ha0 p ξ hξ).1 ⟨f⟩ y
  rw [p1nstNorm, ← hu]
  exact (p1MobInv_p1Mob p _).symm

/-- **The isomorphisms `N_s(x) → Ψ_sm(p, ξ)`**: they exist iff `a ≠ 0`, `p` is the triple of
values of `u_x` at the marked points, and `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W(a)}`. -/
theorem p1nst_iso_iff (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) ↔
      ∃ ha0 : x.1.1 ≠ 0, (∀ i, p1Pt p i = p1nfEv hA δ h0 hmono hD s c x.1.2 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1nstNorm c β s x ha0 p y := by
  constructor
  · rintro ⟨f⟩
    have ha0 : x.1.1 ≠ 0 := fun ha0 =>
      (p1nst_isEmpty_zero s h x ha0 (p1nst_sm_nodes p ξ hξ (δ 0))).false f
    exact ⟨ha0, p1nst_iso_ev s h x p ξ hξ f, p1nst_iso_ex s h x ha0 p ξ hξ f⟩
  · rintro ⟨ha0, -, hex⟩
    refine (p1nst_iso_iff_ne s h x ha0 p ξ hξ).2 fun y => ?_
    change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
    rw [hex, p1nstNorm, p1Mob_p1MobInv]

/-- **The converse in the form used for the chart map**: over `a ≠ 0`, `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘
M_{W(a)}` gives `N_s(x) ≅ Ψ_sm(p, ξ)` (the values at the marked points follow). -/
theorem p1nst_iso_of_norm (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1nstNorm c β s x ha0 p y) :
    Nonempty ((p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) := by
  refine (p1nst_iso_iff_ne s h x ha0 p ξ hξ).2 fun y => ?_
  change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
  rw [hex, p1nstNorm, p1Mob_p1MobInv]

/-- **An object of `N_s` is isomorphic to at most one object of the smooth chart.** -/
theorem p1nst_iso_unique (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) {p p' : p1Conf3}
    {ξ ξ' : (p1H0 hAs δs h0s hmonos) 0} {hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos}
    {hξ' : ‖ξ'‖ < p1SmRad hAs δs h0s hmonos}
    (f : (p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0)))
    (f' : (p1nfObj s h x).Iso (p1SmStableMap hAs δs h0s hmonos p' ξ' hξ' (δ 0))) :
    p = p' ∧ ξ = ξ' :=
  p1ss_iso_iff.1 ⟨f.symm.trans f'⟩

end Obj

/-! ## 4. Witness -/

/-- **Witness for `p1nstDomIso`**: for the standard triple, `M_{p1Std}⁻¹` is an isomorphism of
`(S², e)` with `sphere3`, and it is the identity. -/
theorem p1nst_iso_witness (y : S2) :
    (@p1nstDomIso (p1Pt p1Std) (p1Pt_injective p1Std) p1Std fun _ => rfl).φ y = y := by
  rw [p1nstDomIso_apply]
  have h := p1MobInv_p1Mob p1Std y
  rw [p1Mob_std] at h
  exact h

end GWMemoir
