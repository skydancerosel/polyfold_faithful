import GWMemoir.General.StableCurvesCategory
import GWMemoir.G1YC1

/-!
# The transitions between uniformizing families of stable noded Riemann surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorems 2.14, 2.16 and 2.19;
J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §§17.1, 19.2.

* `exists_familyTransition`: the universal property for the surfaces of another family.
* `IsTransition.comp`: the composition of transition germs; `isTransition_canon`: the canonical isomorphisms.
* **`stableCurveUniformizers L κ`**: the uniformizer construction of all families with the universal property.
* `IsUniformizing.CurveGerm`, **`curveCS`**: core-smoothness of a family of transitions `o ↦ (o, φ_o, μ(o))`: near every
  parameter `μ` is smooth and `φ_o` is core-smooth in `(a, v)`.
* **`stableCurves_thm313`**: every isomorphism `α_{o₀} → α'_{o₀'}` belongs to a germ of transitions, a local
  diffeomorphism, which is unique (Theorems 2.14 and 2.16, in the form of Theorem 3.13).
* **`stableCurves_csClosed`**: these germs may be composed, inverted and translated by the automorphism groups.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface
open GroupoidStr (TransitionSet)

variable {L : Type} {κ : GluingProfile} {α β γ : MarkedSurface L}

/-! ## 1. Transition germs -/

/-- **The universal property for the surfaces of another family**: an isomorphism `ψ : α_{o₀} → α'_{o₀'}`, for short `α_{o₀}`,
extends to a smooth germ of isomorphisms `f_o : α_o → α'_{μ(o)}`. -/
theorem exists_familyTransition {F : LocalFamily α} {F' : LocalFamily β} (hα : α.Admissible) (hu : ShortUniversalProperty κ F')
    {o₀ : F.O} (hs : IsShort twoScale (F.c κ o₀)) {o₀' : F'.O} (ψ : MarkedSurface.Iso (F.surf κ o₀) (F'.surf κ o₀')) :
    ∃ (μ : F.O → F'.O) (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))),
      μ o₀ = o₀' ∧
      (∀ ζ, ∀ q ∈ F'.𝒟.dom (F'.c κ o₀'), ψ.φ ζ = F'.𝒟.proj (F'.c κ o₀') q →
        f o₀ ζ = F'.𝒟.proj (F'.c κ (μ o₀)) q) ∧
      ∀ᶠ o in 𝓝 o₀, IsTransition κ F F' μ f o := by
  have : Finite α.marks := hα.finite
  obtain ⟨μ, f, h1, h2, h3⟩ := hu α.X F.𝒟 α.marks (markLabel α) (F.toDomainPar o₀)
    (F.goodPoints hα o₀) hs o₀' ((F.toDomIso hα o₀).trans ψ)
  have hsc : ∀ o, ContinuousAt F.toDomainPar o := fun o =>
    (F.smoothVia o).continuousAt continuousAt_subtype_val
  refine ⟨fun o => μ (F.toDomainPar o), fun o => f (F.toDomainPar o), h1, h2, ?_⟩
  filter_upwards [(hsc o₀).eventually h3] with o ho
  obtain ⟨a1, a2⟩ := ho.coreSmoothAt (F.smoothVia o) continuousAt_subtype_val
  obtain ⟨φ, hφ⟩ := ho.iso
  exact ⟨⟨(F.toDomIso hα o).symm.trans φ, hφ⟩,
    ContinuousAt.comp (g := μ) ho.continuousAt (hsc o), a1, a2⟩

/-- The canonical isomorphisms `g_a : α_o → α_{g ∗ o}`. -/
theorem isTransition_canon (κ : GluingProfile) (F : LocalFamily α) (g : α.Aut) (o : F.O) :
    IsTransition κ F F (fun o => g • o) (fun o => (F.canon κ g o).φ) o where
  iso := ⟨F.canon κ g o, fun _ => rfl⟩
  continuousAt := (F.continuous_smul g).continuousAt
  smooth := ⟨F.act g, (F.contDiff_act g).contDiffAt, Eventually.of_forall fun _ => rfl⟩
  coreSmooth := F.coreSmoothAt_canon κ g o

/-- **The composition of transition germs.** -/
theorem IsTransition.comp {F : LocalFamily α} {F' : LocalFamily β} {F'' : LocalFamily γ} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {μ' : F'.O → F''.O}
    {f' : ∀ o, F'.𝒟.Glued (F'.c κ o) → F''.𝒟.Glued (F''.c κ (μ' o))} {o₀ : F.O}
    (h' : IsTransition κ F' F'' μ' f' (μ o₀)) (h : IsTransition κ F F' μ f o₀) :
    IsTransition κ F F'' (fun o => μ' (μ o)) (fun o ζ => f' (μ o) (f o ζ)) o₀ where
  iso := by
    obtain ⟨φ, hφ⟩ := h.iso
    obtain ⟨φ', hφ'⟩ := h'.iso
    exact ⟨φ.trans φ', fun ζ => (hφ' _).trans (congrArg _ (hφ ζ))⟩
  continuousAt := ContinuousAt.comp (g := μ') h'.continuousAt h.continuousAt
  smooth := by
    obtain ⟨m, hm, he⟩ := h.smooth
    obtain ⟨m', hm', he'⟩ := h'.smooth
    refine ⟨m' ∘ m, ContDiffAt.comp _ (by rw [← he.self_of_nhds]; exact hm') hm, ?_⟩
    filter_upwards [he, h.continuousAt.eventually he'] with o a1 a2
    rw [a2, a1]; rfl
  coreSmooth := by
    obtain ⟨m, hm, he⟩ := h.smooth
    have h1 := (h'.coreSmooth.pullback (s := μ) h.continuousAt).mono (θ' := (Subtype.val : F.O → F.Param))
      (τ := m) hm he
    exact h1.comp' h.coreSmooth continuousAt_subtype_val

/-- A map which is smooth near every point, as a map between M-polyfolds. -/
theorem LocalFamily.isScSmoothOn_of_smoothAt {F : LocalFamily α} {F' : LocalFamily β} {μ : F.O → F'.O}
    {V : Set F.O} (hV : IsOpen V) (h : ∀ o ∈ V, ∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o.1 ∧
      ∀ᶠ o' in 𝓝 o, (μ o').1 = m o'.1) :
    F.curvePolyfold.IsScSmoothOn F'.curvePolyfold (fun x => ULift.up (μ x.down)) (ULift.down ⁻¹' V) := by
  classical
  let m₀ : F.Param → F'.Param := fun x => if hx : x ∈ F.O then (μ ⟨x, hx⟩).1 else 0
  have h0 : ∀ o : F.O, m₀ o.1 = (μ o).1 := fun o => dif_pos o.2
  refine F.isScSmoothOn_curvePolyfold hV (m := m₀) ?_ fun o _ => (h0 o).symm
  rintro _ ⟨o, ho, rfl⟩
  obtain ⟨m, hm, he⟩ := h o ho
  refine (hm.congr_of_eventuallyEq ?_).contDiffWithinAt
  have h1 : 𝓝 o.1 = map Subtype.val (𝓝 o) := (F.isOpen_O.isOpenEmbedding_subtypeVal.map_nhds_eq o).symm
  change ∀ᶠ x in 𝓝 o.1, m₀ x = m x
  rw [h1]
  exact eventually_map.2 (he.mono fun o' h' => (h0 o').trans h')

/-! ## 2. Germs of transitions between two families -/

namespace IsUniformizing

variable {F : LocalFamily α} {F' : LocalFamily β} {F'' : LocalFamily γ} (h : IsUniformizing κ F)
  (h' : IsUniformizing κ F') (h'' : IsUniformizing κ F'')

/-- The transition `Φ(o)` is the isomorphism `f_o : α_o → α'_{μ(o)}`. -/
def Represents (Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer) (μ : F.O → F'.O)
    (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))) (o : F.O) : Prop :=
  ∃ φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ (μ o)), (∀ ζ, φ.φ ζ = f o ζ) ∧
    Φ (ULift.up o : ULift.{1} F.O) = h.curveTrans h' φ

/-- **Core-smoothness of a family of transitions** `o ↦ (o, φ_o, μ(o))` on a set `V`. -/
def CurveGerm (Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer) (V : Set h.uniformizer.O) : Prop :=
  ∀ o₀ : F.O, (ULift.up o₀ : ULift.{1} F.O) ∈ V → ∃ (μ : F.O → F'.O)
    (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))),
      ∀ᶠ o in 𝓝 o₀, IsTransition κ F F' μ f o ∧ h.Represents h' Φ μ f o

/-- The parameter `(a, v)` of a point of `O`. -/
def curvePar (q : h.uniformizer.O) : F.O := ULift.down (show ULift.{1} F.O from q)

lemma continuous_curvePar : Continuous h.curvePar := continuous_uliftDown

lemma up_curvePar (q : h.uniformizer.O) : (ULift.up (h.curvePar q) : ULift.{1} F.O) = q := rfl

variable {h h' h''}

lemma Represents.tgt {Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer} {μ : F.O → F'.O}
    {f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))} {o : F.O} (hr : h.Represents h' Φ μ f o) :
    (Φ (ULift.up o : ULift.{1} F.O)).tgt = (ULift.up (μ o) : ULift.{1} F'.O) := by
  obtain ⟨φ, -, e⟩ := hr
  rw [e]; rfl

lemma eventually_up {V : Set (ULift.{1} F.O)} (hV : IsOpen V) {o₀ : F.O} (h0 : ULift.up o₀ ∈ V) :
    ∀ᶠ o in 𝓝 o₀, (ULift.up o : ULift.{1} F.O) ∈ V :=
  (continuous_uliftUp.continuousAt (x := o₀)).eventually (hV.mem_nhds h0)

/-- **The canonical isomorphisms are core-smooth.** -/
theorem curveGerm_hat (g : h.uniformizer.G) :
    CurveGerm h h (fun q => h.uniformizer.hat (g, q)) univ := fun _ _ =>
  ⟨fun o => (show F.CurveGrp from g).down • o, fun o => (F.canon κ (show F.CurveGrp from g).down o).φ,
    Eventually.of_forall fun o => ⟨isTransition_canon κ F _ o, F.canon κ _ o, fun _ => rfl, rfl⟩⟩

/-- **The composition of core-smooth families of transitions.** -/
theorem CurveGerm.comp {Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer} {V : Set h.uniformizer.O}
    {Φ' : h'.uniformizer.O → h'.uniformizer.Trans h''.uniformizer} {V' : Set h'.uniformizer.O}
    (hΦ' : CurveGerm h' h'' Φ' V') (hΦ : CurveGerm h h' Φ V)
    {Ξ : h.uniformizer.O → h.uniformizer.Trans h''.uniformizer} {W : Set h.uniformizer.O} (hW : IsOpen W)
    (h1 : ∀ q ∈ W, q ∈ V ∧ (Φ q).tgt ∈ V')
    (h2 : ∀ q ∈ W, ∀ hc, Ξ q = TransitionSet.comp (Φ' (Φ q).tgt) (Φ q) hc) :
    CurveGerm h h'' Ξ W := fun o₀ ho₀ => by
  obtain ⟨μ, f, e1⟩ := hΦ o₀ (h1 _ ho₀).1
  have ht := e1.self_of_nhds.2.tgt
  obtain ⟨μ', f', e2⟩ := hΦ' (μ o₀) (by rw [← ht]; exact (h1 _ ho₀).2)
  refine ⟨fun o => μ' (μ o), fun o ζ => f' (μ o) (f o ζ), ?_⟩
  filter_upwards [e1, e1.self_of_nhds.1.continuousAt.eventually e2, eventually_up hW ho₀] with o a1 a2 a3
  refine ⟨a2.1.comp a1.1, ?_⟩
  obtain ⟨φ, b1, b2⟩ := a1.2
  obtain ⟨φ', c1, c2⟩ := a2.2
  refine ⟨φ.trans φ', fun ζ => (c1 _).trans (congrArg _ (b1 ζ)), ?_⟩
  have b3 := a1.2.tgt
  have hc : (stableCurves L).toGroupoidStr.src (Φ' (Φ (ULift.up o : ULift.{1} F.O)).tgt).mor =
      (stableCurves L).toGroupoidStr.tgt (Φ (ULift.up o : ULift.{1} F.O)).mor := by
    rw [b3, c2, b2]; rfl
  refine (h2 _ a3 hc).trans (TransitionSet.ext ?_ ?_ ?_)
  · rw [TransitionSet.src_comp, b2]; rfl
  · rw [TransitionSet.mor_comp, b3, c2, b2]
    exact h.curveMor_comp h' h'' φ φ'
  · rw [TransitionSet.tgt_comp, b3, c2]; rfl

/-- **The inverse family of transitions.** -/
theorem CurveGerm.inv (hu : ShortUniversalProperty κ F) (hs' : F'.Short κ) {Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer}
    {V : Set h.uniformizer.O} (hΦ : CurveGerm h h' Φ V) {ginv : h'.uniformizer.O → h.uniformizer.O}
    (hV : IsOpen ((fun q => (Φ q).tgt) '' V)) (hg : ContinuousOn ginv ((fun q => (Φ q).tgt) '' V))
    (h1 : ∀ p ∈ (fun q => (Φ q).tgt) '' V, ginv p ∈ V ∧ (Φ (ginv p)).tgt = p)
    (h2 : ∀ q ∈ V, ginv (Φ q).tgt = q) :
    CurveGerm h' h (fun p => (Φ (ginv p)).inv) ((fun q => (Φ q).tgt) '' V) := by
  rintro o₀' hp₀
  obtain ⟨⟨o₀⟩, hq, he₀⟩ := id hp₀
  obtain ⟨μ, f, e1⟩ := hΦ o₀ hq
  have ht := e1.self_of_nhds.2.tgt
  obtain rfl : o₀' = μ o₀ := congrArg ULift.down (he₀.symm.trans ht)
  obtain ⟨φ₀, b1, b2⟩ := e1.self_of_nhds.2
  obtain ⟨ν, f', c1, c2, c3⟩ := exists_familyTransition h'.adm hu (hs' _) φ₀.symm
  have hsy := transition_symm h (e1.mono fun _ a => a.1) c3 fun p hp => by
    exact c2 _ p hp ((congrArg φ₀.symm.φ (b1 _).symm).trans (φ₀.symm_apply_apply _))
  refine ⟨ν, f', ?_⟩
  -- `ginv` near `μ(o₀)`
  have hg0 : ginv (ULift.up (μ o₀) : ULift.{1} F'.O) = (ULift.up o₀ : ULift.{1} F.O) := by
    rw [← ht]; exact h2 _ hq
  have hg1 : ContinuousAt (fun o' : F'.O => h.curvePar (ginv (ULift.up o' : ULift.{1} F'.O)))
      (μ o₀) := by
    have a1 : ContinuousAt ginv (ULift.up (μ o₀) : ULift.{1} F'.O) := hg.continuousAt (hV.mem_nhds hp₀)
    exact h.continuous_curvePar.continuousAt.comp (ContinuousAt.comp (g := ginv) a1 continuous_uliftUp.continuousAt)
  have hg2 : h.curvePar (ginv (ULift.up (μ o₀) : ULift.{1} F'.O)) = o₀ := by rw [hg0]; rfl
  have hn : ∀ᶠ o' in 𝓝 (μ o₀), (ULift.up o' : ULift.{1} F'.O) ∈ (fun q => (Φ q).tgt) '' V := eventually_up hV hp₀
  have hg3 : Tendsto (fun o' : F'.O => h.curvePar (ginv (ULift.up o' : ULift.{1} F'.O))) (𝓝 (μ o₀)) (𝓝 o₀) := by
    have := hg1.tendsto
    rwa [hg2] at this
  filter_upwards [c3, hg3.eventually hsy, hg3.eventually e1, hn]
    with o' a1 a2 a3 a4
  refine ⟨a1, ?_⟩
  generalize hod : h.curvePar (ginv (ULift.up o' : ULift.{1} F'.O)) = o at a2 a3
  have ho : ginv (ULift.up o' : ULift.{1} F'.O) = (ULift.up o : ULift.{1} F.O) := by rw [← hod]; rfl
  have h3 := a3.2.tgt
  have h4 := (h1 _ a4).2
  rw [ho] at h4
  obtain rfl : o' = μ o := congrArg ULift.down (h4.symm.trans h3)
  obtain ⟨φ, d1, d2⟩ := a3.2
  obtain ⟨ψ, d3⟩ := a1.iso
  refine ⟨ψ, d3, ?_⟩
  change (Φ (ginv (ULift.up (μ o) : ULift.{1} F'.O))).inv = _
  rw [ho, d2]
  refine TransitionSet.ext rfl ?_ (congrArg (ULift.up : F.O → ULift.{1} F.O) a2.1.symm)
  refine h'.curveMor_eq_of_proj h (φ₁ := φ.symm) a2.1.symm fun ζ q hq e => ?_
  have e3 : ζ = φ.φ (F.𝒟.proj (F.c κ o) q) := by rw [← φ.apply_symm_apply ζ, e]
  refine (d3 ζ).trans ((congrArg (f' (μ o)) (e3.trans (d1 _))).trans (a2.2 q hq))

/-- **The uniqueness of the germ through a transition.** -/
theorem CurveGerm.eventuallyEq {Φ₁ Φ₂ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer}
    {V₁ V₂ : Set h.uniformizer.O} (h₁ : CurveGerm h h' Φ₁ V₁) (h₂ : CurveGerm h h' Φ₂ V₂) {o₀ : F.O}
    (hV₁ : (ULift.up o₀ : ULift.{1} F.O) ∈ V₁) (hV₂ : (ULift.up o₀ : ULift.{1} F.O) ∈ V₂)
    (h0 : Φ₁ (ULift.up o₀ : ULift.{1} F.O) = Φ₂ (ULift.up o₀ : ULift.{1} F.O)) :
    ∀ᶠ o in 𝓝 o₀, Φ₁ (ULift.up o : ULift.{1} F.O) = Φ₂ (ULift.up o : ULift.{1} F.O) := by
  obtain ⟨μ₁, f₁, e₁⟩ := h₁ o₀ hV₁
  obtain ⟨μ₂, f₂, e₂⟩ := h₂ o₀ hV₂
  obtain ⟨φ₁, a1, a2⟩ := e₁.self_of_nhds.2
  obtain ⟨φ₂, b1, b2⟩ := e₂.self_of_nhds.2
  have hμ : μ₁ o₀ = μ₂ o₀ := congrArg ULift.down
    (e₁.self_of_nhds.2.tgt.symm.trans ((congrArg TransitionSet.tgt h0).trans e₂.self_of_nhds.2.tgt))
  have hm : h.curveMor h' φ₁ = h.curveMor h' φ₂ := by
    have := congrArg TransitionSet.mor h0
    rw [a2, b2] at this; exact this
  have hdom : ∀ c : PlumbingPar β.X, ∀ q, q ∉ F'.𝒟.union → q ∈ F'.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have key := h'.germ_unique e₁.self_of_nhds.1.continuousAt e₂.self_of_nhds.1.continuousAt
    e₁.self_of_nhds.1.coreContinuousAt e₂.self_of_nhds.1.coreContinuousAt (by
      filter_upwards [e₁, e₂] with o c1 c2
      obtain ⟨ψ₁, d1⟩ := c1.1.iso
      obtain ⟨ψ₂, d2⟩ := c2.1.iso
      refine ⟨ψ₁.symm.trans ψ₂, fun ζ => ?_⟩
      exact (congrArg (ψ₁.symm.trans ψ₂).φ (d1 ζ).symm).trans
        ((congrArg ψ₂.φ (ψ₁.symm_apply_apply ζ)).trans (d2 ζ))) (fun p hp => by
      have hpn : p ∉ nodalPts β.X := fun hn =>
        hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)
      obtain ⟨p', k1, k2, k3⟩ := exists_lift_of_iso φ₁.1 hpn (hdom (F'.c κ (μ₁ o₀)) p hp)
      exact ⟨p', k1, k2, (a1 _).symm.trans k3, (b1 _).symm.trans (h.proj_of_curveMor_eq h' hμ hm k3)⟩)
  filter_upwards [key, e₁, e₂] with o c0 c1 c2
  obtain ⟨ψ₁, d1, d1'⟩ := c1.2
  obtain ⟨ψ₂, d2, d2'⟩ := c2.2
  rw [d1', d2']
  refine h.curveTrans_congr h' c0.1.symm (h.curveMor_eq_of_proj h' c0.1.symm fun ζ q hq e => ?_)
  exact (d2 ζ).trans (c0.2 ζ q hq ((d1 ζ).symm.trans e))

/-- **The germ through a transition** (Theorems 2.14 and 2.16). -/
theorem exists_curveGerm (hu : ShortUniversalProperty κ F) (hu' : ShortUniversalProperty κ F') (hs : F.Short κ) (hs' : F'.Short κ)
    (a : h.uniformizer.Trans h'.uniformizer) :
    ∃ (V : Set h.uniformizer.O) (Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer),
      IsOpen V ∧ a.src ∈ V ∧ Φ a.src = a ∧ (∀ q ∈ V, (Φ q).src = q) ∧
      (∃ g, h.uniformizer.P.IsScDiffeoOn h'.uniformizer.P (fun q => (Φ q).tgt) g V ((fun q => (Φ q).tgt) '' V)) ∧
      CurveGerm h h' Φ V := by
  classical
  obtain ⟨o₀, o₀', ψ, rfl⟩ := h.exists_curveTrans h' a
  obtain ⟨μ, f, rfl, m2, m3⟩ := exists_familyTransition h.adm hu' (hs _) ψ
  obtain ⟨ν, f', n1, n2, n3⟩ := exists_familyTransition h'.adm hu (hs' _) ψ.symm
  have hψ : ∀ ζ, f o₀ ζ = ψ.φ ζ := fun ζ => by
    obtain ⟨q, hq, e⟩ := GluingRel.exists_rep (G := F'.𝒟.plumb (F'.c κ (μ o₀))) (ψ.φ ζ)
    exact (m2 ζ q hq e.symm).trans e
  have hsy := transition_symm h m3 n3 fun p hp => by
    exact n2 _ p hp ((congrArg ψ.symm.φ (hψ _)).trans (ψ.symm_apply_apply _))
  have hsy' := transition_symm h' n3 (by rw [n1]; exact m3) fun p' hp' => by
    have h0 : ∀ o₁, o₁ = o₀ → ∀ (ζ : F.𝒟.Glued (F.c κ o₁)), ∀ q, ζ = F.𝒟.proj (F.c κ o₁) q →
        ψ.φ (F.𝒟.proj (F.c κ o₀) q) = F'.𝒟.proj (F'.c κ (μ o₀)) p' →
        f o₁ ζ = F'.𝒟.proj (F'.c κ (μ o₁)) p' := by
      rintro _ rfl _ q rfl e
      exact m2 _ p' hp' e
    obtain ⟨q, hq, e⟩ := GluingRel.exists_rep (G := F.𝒟.plumb (F.c κ o₀)) (ψ.symm.φ (F'.𝒟.proj (F'.c κ (μ o₀)) p'))
    exact h0 _ n1 _ q (n2 _ q hq e.symm) ((congrArg ψ.φ e).trans (ψ.apply_symm_apply _))
  obtain ⟨U, hUm, hU, hUo⟩ := _root_.eventually_nhds_iff.1 (m3.and hsy)
  obtain ⟨U', hUm', hU', hUo'⟩ := _root_.eventually_nhds_iff.1 (n3.and hsy')
  have hμc : ContinuousOn μ U := fun o ho => (hUm o ho).1.continuousAt.continuousWithinAt
  have hνc : ContinuousOn ν U' := fun o ho => (hUm' o ho).1.continuousAt.continuousWithinAt
  let V : Set F.O := U ∩ μ ⁻¹' U'
  let V' : Set F'.O := U' ∩ ν ⁻¹' U
  have hV : IsOpen V := hμc.isOpen_inter_preimage hU hU'
  have hV' : IsOpen V' := hνc.isOpen_inter_preimage hU' hU
  -- the family of transitions
  let Φ : h.uniformizer.O → h.uniformizer.Trans h'.uniformizer := fun q =>
    if hq : ∃ φ : MarkedSurface.Iso (F.surf κ (h.curvePar q)) (F'.surf κ (μ (h.curvePar q))),
      ∀ ζ, φ.φ ζ = f (h.curvePar q) ζ then h.curveTrans h' hq.choose else h.curveTrans h' ψ
  have hΦ : ∀ (o : F.O) (φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ (μ o))), (∀ ζ, φ.φ ζ = f o ζ) →
      Φ (ULift.up o : ULift.{1} F.O) = h.curveTrans h' φ := fun o φ hφ => by
    have hq : ∃ φ : MarkedSurface.Iso (F.surf κ o) (F'.surf κ (μ o)), ∀ ζ, φ.φ ζ = f o ζ := ⟨φ, hφ⟩
    have e : hq.choose = φ := MarkedSurface.Iso.ext fun ζ => (hq.choose_spec ζ).trans (hφ ζ).symm
    exact (dif_pos hq).trans (congrArg (h.curveTrans h') e)
  have hR : ∀ o ∈ V, h.Represents h' Φ μ f o := fun o ho => by
    obtain ⟨φ, hφ⟩ := (hUm o ho.1).1.iso
    exact ⟨φ, hφ, hΦ o φ hφ⟩
  have ht : ∀ o ∈ V, (Φ (ULift.up o : ULift.{1} F.O)).tgt = (ULift.up (μ o) : ULift.{1} F'.O) := fun o ho =>
    (hR o ho).tgt
  let W : Set h.uniformizer.O := h.curvePar ⁻¹' V
  let W' : Set h'.uniformizer.O := h'.curvePar ⁻¹' V'
  have hW : IsOpen W := hV.preimage h.continuous_curvePar
  have hd : F.curvePolyfold.IsScDiffeoOn F'.curvePolyfold (fun x => ULift.up (μ x.down)) (fun x => ULift.up (ν x.down))
      (ULift.down ⁻¹' V) (ULift.down ⁻¹' V') := by
    refine ⟨LocalFamily.isScSmoothOn_of_smoothAt hV fun o ho => (hUm o ho.1).1.smooth,
      LocalFamily.isScSmoothOn_of_smoothAt hV' fun o ho => (hUm' o ho.1).1.smooth, ?_, ?_, ?_, ?_⟩
    · rintro ⟨o⟩ ho
      exact ⟨ho.2, show ν (μ o) ∈ U by rw [(hUm o ho.1).2.1]; exact ho.1⟩
    · rintro ⟨o⟩ ho
      exact ⟨ho.2, show μ (ν o) ∈ U' by rw [(hUm' o ho.1).2.1]; exact ho.1⟩
    · rintro ⟨o⟩ ho
      exact congrArg ULift.up (hUm o ho.1).2.1
    · rintro ⟨o⟩ ho
      exact congrArg ULift.up (hUm' o ho.1).2.1
  have hd' := hd.congr_left (f' := fun q : ULift.{1} F.O => (show ULift.{1} F'.O from
    (Φ (show h.uniformizer.O from q)).tgt)) fun x hx => (ht x.down hx).symm
  refine ⟨W, Φ, hW, ⟨hUo, hUo'⟩, hΦ o₀ ψ fun ζ => (hψ ζ).symm, ?_,
    ⟨fun p => (ULift.up (ν (h'.curvePar p)) : ULift.{1} F.O), ?_⟩, ?_⟩
  · rintro ⟨o⟩ ho
    obtain ⟨φ, -, e⟩ := hR o ho
    rw [e]; rfl
  · rw [← hd'.image_eq] at hd'
    exact hd'
  · rintro o₁ ho₁
    exact ⟨μ, f, Filter.Eventually.mono (hV.mem_nhds ho₁) fun o ho => ⟨(hUm o ho.1).1, hR o ho⟩⟩

end IsUniformizing

/-! ## 3. The uniformizer construction -/

variable (L κ) in
/-- **The uniformizer construction of the uniformizing families** with the universal property: to an object belong
the families which have it as a member. -/
def stableCurveUniformizers : (stableCurves L).UniformizerConstruction where
  F a := {Ψ | Ψ.IsAt a ∧ ∃ (α : MarkedSurface L) (F : LocalFamily α) (h : IsUniversalFamily κ F),
    Ψ = h.toIsUniformizing.uniformizer}
  isAt _ _ h := h.1

/-- A family which represents a uniformizer. -/
structure CurveRep (κ : GluingProfile) (Ψ : (stableCurves L).Uniformizer) where
  α : MarkedSurface L
  F : LocalFamily α
  isUniversal : IsUniversalFamily κ F
  eq : Ψ = isUniversal.toIsUniformizing.uniformizer

/-- The family of a member of the construction. -/
def curveRep (Ψ : (stableCurveUniformizers L κ).Unif) : CurveRep κ Ψ.1 :=
  have h : Nonempty (CurveRep κ Ψ.1) := by
    obtain ⟨Ψ, a, -, α, F, h, e⟩ := Ψ
    exact ⟨⟨α, F, h, e⟩⟩
  h.some

/-- Core-smoothness of a family of transitions, for families which represent the uniformizers. -/
def CurveRep.Germ : ∀ {A B : (stableCurves L).Uniformizer}, CurveRep κ A → CurveRep κ B →
    (A.O → A.Trans B) → Set A.O → Prop
  | _, _, ⟨_, _, h, rfl⟩, ⟨_, _, h', rfl⟩, Φ, V => h.toIsUniformizing.CurveGerm h'.toIsUniformizing Φ V

variable (L κ) in
/-- **Core-smoothness of the transitions between the uniformizing families.** -/
def curveCS : CSPred (stableCurveUniformizers L κ) := fun Ψ Ψ' Φ V => IsOpen V ∧ (curveRep Ψ).Germ (curveRep Ψ') Φ V

section Reps

variable {A B D : (stableCurves L).Uniformizer}

lemma CurveRep.germ_hat (rA : CurveRep κ A) (g : A.G) : rA.Germ rA (fun q => A.hat (g, q)) univ := by
  obtain ⟨α, F, h, rfl⟩ := rA
  exact IsUniformizing.curveGerm_hat g

lemma CurveRep.Germ.comp {rA : CurveRep κ A} {rB : CurveRep κ B} {rD : CurveRep κ D} {Φ : A.O → A.Trans B}
    {V : Set A.O} {Φ' : B.O → B.Trans D} {V' : Set B.O} (h' : rB.Germ rD Φ' V') (h : rA.Germ rB Φ V)
    {Ξ : A.O → A.Trans D} {W : Set A.O} (hW : IsOpen W) (h1 : ∀ q ∈ W, q ∈ V ∧ (Φ q).tgt ∈ V')
    (h2 : ∀ q ∈ W, ∀ hc, Ξ q = TransitionSet.comp (Φ' (Φ q).tgt) (Φ q) hc) : rA.Germ rD Ξ W := by
  obtain ⟨α, F, hF, rfl⟩ := rA
  obtain ⟨β, F', hF', rfl⟩ := rB
  obtain ⟨γ, F'', hF'', rfl⟩ := rD
  exact IsUniformizing.CurveGerm.comp h' h hW h1 h2

lemma CurveRep.Germ.inv {rA : CurveRep κ A} {rB : CurveRep κ B} {Φ : A.O → A.Trans B} {V : Set A.O}
    (h : rA.Germ rB Φ V) {ginv : B.O → A.O} (hV : IsOpen ((fun q => (Φ q).tgt) '' V))
    (hg : ContinuousOn ginv ((fun q => (Φ q).tgt) '' V))
    (h1 : ∀ p ∈ (fun q => (Φ q).tgt) '' V, ginv p ∈ V ∧ (Φ (ginv p)).tgt = p)
    (h2 : ∀ q ∈ V, ginv (Φ q).tgt = q) :
    rB.Germ rA (fun p => (Φ (ginv p)).inv) ((fun q => (Φ q).tgt) '' V) := by
  obtain ⟨α, F, hF, rfl⟩ := rA
  obtain ⟨β, F', hF', rfl⟩ := rB
  exact IsUniformizing.CurveGerm.inv hF.universal hF'.short h hV hg h1 h2

lemma CurveRep.Germ.eventuallyEq {rA : CurveRep κ A} {rB : CurveRep κ B} {Φ₁ Φ₂ : A.O → A.Trans B}
    {V₁ V₂ : Set A.O} (h₁ : rA.Germ rB Φ₁ V₁) (h₂ : rA.Germ rB Φ₂ V₂) {q : A.O} (hV₁ : q ∈ V₁) (hV₂ : q ∈ V₂)
    (h0 : Φ₁ q = Φ₂ q) : ∀ᶠ q' in 𝓝 q, Φ₁ q' = Φ₂ q' := by
  obtain ⟨α, F, hF, rfl⟩ := rA
  obtain ⟨β, F', hF', rfl⟩ := rB
  exact (hF.toIsUniformizing.continuous_curvePar.tendsto q).eventually
    (IsUniformizing.CurveGerm.eventuallyEq h₁ h₂ (o₀ := hF.toIsUniformizing.curvePar q) hV₁ hV₂ h0)

lemma CurveRep.exists_germ (rA : CurveRep κ A) (rB : CurveRep κ B) (a : A.Trans B) :
    ∃ (V : Set A.O) (Φ : A.O → A.Trans B), IsOpen V ∧ a.src ∈ V ∧ Φ a.src = a ∧ (∀ q ∈ V, (Φ q).src = q) ∧
      (∃ g, A.P.IsScDiffeoOn B.P (fun q => (Φ q).tgt) g V ((fun q => (Φ q).tgt) '' V)) ∧ rA.Germ rB Φ V := by
  obtain ⟨α, F, hF, rfl⟩ := rA
  obtain ⟨β, F', hF', rfl⟩ := rB
  exact IsUniformizing.exists_curveGerm hF.universal hF'.universal hF.short hF'.short a

end Reps

/-- **The germs of transitions between uniformizing families** (Theorems 2.14 and 2.16, in the form of Theorem 3.13):
existence, uniqueness, and `μ` is a local diffeomorphism. -/
theorem stableCurves_thm313 : Thm313 (stableCurveUniformizers L κ) (curveCS L κ) := by
  intro Ψ Ψ' a
  constructor
  · obtain ⟨V, Φ, h1, h2, h3, h4, h5, h6⟩ := (curveRep Ψ).exists_germ (curveRep Ψ') a
    exact ⟨V, Φ, h1, h2, h3, h4, h5, h1, h6⟩
  rintro V₁ Φ₁ V₂ Φ₂ ⟨hV₁, h₁, hF₁, -, -, -, hc₁⟩ ⟨hV₂, h₂, hF₂, -, -, -, hc₂⟩
  obtain ⟨W, hWe, hW, hWa⟩ := _root_.eventually_nhds_iff.1
    (((CurveRep.Germ.eventuallyEq hc₁ hc₂ h₁ h₂ (hF₁.trans hF₂.symm)).and (hV₁.mem_nhds h₁)).and (hV₂.mem_nhds h₂))
  exact ⟨W, hW, hWa, fun q hq => ⟨(hWe q hq).1.2, (hWe q hq).2⟩, fun q hq => (hWe q hq).1.1⟩

/-- **The germs of transitions may be composed, inverted and translated.** -/
theorem stableCurves_csClosed : CSClosed (stableCurveUniformizers L κ) (curveCS L κ) where
  hat Ψ g := ⟨isOpen_univ, (curveRep Ψ).germ_hat g⟩
  transl Ψ Ψ' Φ V g h := ⟨h.1, CurveRep.Germ.comp ((curveRep Ψ').germ_hat g) h.2 h.1
    (fun q hq => ⟨hq, mem_univ _⟩) fun _ _ _ => rfl⟩
  inv Ψ Ψ' Φ V ginv h _ _ hd := ⟨hd.isOpen_target, CurveRep.Germ.inv h.2 hd.isOpen_target
    hd.isScSmoothOn_inv.continuousOn (fun p hp => ⟨hd.mapsTo_inv hp, hd.right_inv p hp⟩)
    fun q hq => hd.left_inv q hq⟩
  comp Ψ Ψ' Ψ'' Φ Φ' V V' d h h' hV hV' _ _ hc :=
    ⟨hc.isOpen_inter_preimage hV hV', CurveRep.Germ.comp h'.2 h.2 (hc.isOpen_inter_preimage hV hV')
      (fun q hq => hq) fun q _ hc => compGerm_eq _ Φ' Φ d q hc⟩

end GWMemoir.General
