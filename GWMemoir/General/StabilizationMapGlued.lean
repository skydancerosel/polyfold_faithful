import GWMemoir.General.StabilizationMapGluing
import GWMemoir.General.StabilizationGerms

/-!
# The stabilization of a glued surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Lemma 2.17 and Proposition 2.18.
Let the sphere `S²` be attached to the marked noded surface `β` at `x`.  The surface which is glued from the result with the
parameters `A` at the new pair and `B` at the pair of `0 ∈ S²` has as a stabilization the surface which is glued from `β`
with the parameter `A B / 4` at the pair of `x`.  The inclusion depends continuously on the parameters, also at `A = B = 0`,
where the sphere is contracted, at the points which are not mapped to nodal points.

## Main results

* `DetachesTo`: the inclusion of the glued surface in terms of points of `S ⊔ S²`.
* **`exists_stabilizesTo_glued`**: the stabilization of the glued surface.
* `PartContinuousAt`: continuity of a family of inclusions of glued surfaces.
* **`partContinuousAt_of_detachesTo`**: the inclusions depend continuously on the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open MarkedSurface

private lemma etaS_right_inv (z : ℂ) : etaS (etaS.symm z) = z := etaS.right_inv (by rw [etaS_target]; trivial)

private lemma etaS_symm_mem (z : ℂ) : etaS.symm z ∈ etaS.source := etaS.map_target (by rw [etaS_target]; trivial)

/-! ## 1. The stabilization of the glued surface -/

section Stab

variable {L : Type} {β : MarkedSurface L} {𝒟 : SmallDiskStructure β.X} {x : β.X.S} {ψ : OpenPartialHomeomorph β.X.S ℂ}

/-- **The inclusion `E` of the surface after the contraction** in terms of points of `S ⊔ S²`: a point of `S` which survives is
mapped to itself; the points of the disc at `x` with the coordinate `A ζ / 2` are mapped to the points `ζ` of the sphere, and
the points of the disc at the partner of `x` with the coordinate `B η / 2` to the points with the coordinate `η = 1 / ζ`. -/
structure DetachesTo (h : AttachDisk 𝒟 x ψ) (c₁ : PlumbingPar (attach β.X x)) (c : PlumbingPar β.X)
    (E : 𝒟.Glued c → (attachDisks 𝒟 twoScale h).Glued c₁) : Prop where
  inl : ∀ q, (Sum.inl q : β.X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
    E (𝒟.proj c q) = (attachDisks 𝒟 twoScale h).proj c₁ (Sum.inl q)
  base : c₁.at' (nodeBase β.X x) ≠ 0 → ∀ p, (Sum.inr p : β.X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
    E (𝒟.proj c (ψ.symm (c₁.at' (nodeBase β.X x) * zetaS p / 2))) = (attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p)
  other : ∀ y : nodalPts β.X, y.1 = x → c₁.at' (nodeOld x y) ≠ 0 → ∀ p, p ≠ zeroS →
    (Sum.inr p : β.X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
      E (𝒟.proj c (𝒟.pt (partner y) (c₁.at' (nodeOld x y) * etaS p / 2))) =
        (attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p)

private lemma image_marks_glued {h : AttachDisk 𝒟 x ψ} {c₁ : PlumbingPar (attach β.X x)} {Z : NodalSurface 0}
    {Θ : (attachDisks 𝒟 twoScale h).Glued c₁ → Z.S} {G : β.X.S → Z.S}
    (hm : ∀ a ∈ β.marks, Θ ((attachDisks 𝒟 twoScale h).proj c₁ (attachPt β.X x a)) = G a) (l : L) :
    Θ '' ((attachDisks 𝒟 twoScale h).proj c₁ '' (attachPt β.X x '' β.P l)) = G '' β.P l := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, (hm a (mem_iUnion.2 ⟨l, ha⟩)).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hm a (mem_iUnion.2 ⟨l, ha⟩)⟩

/-- **The stabilization of the glued surface.**  Let a sphere be attached to the marked surface `β` at a point `x` which is
not both marked and nodal, and let the marked points lie outside of the discs.  Then the surface which is glued from the
result has, after the contraction of the sphere if it is not glued, the surface which is glued from `β` with the parameters of
`IsDetachPar` as a stabilization, with the inclusion described by `DetachesTo`. -/
theorem exists_stabilizesTo_glued (h : AttachDisk 𝒟 x ψ) (hx : x ∈ β.marks → x ∉ nodalPts β.X)
    (hM : Disjoint (attachDisks 𝒟 twoScale h).union (attachMarked β x).marks) (c₁ : PlumbingPar (attach β.X x))
    {c : PlumbingPar β.X} (hc : IsDetachPar x c₁ c) {k : AlmostComplexStructure E2 β.X.S} (hk : 𝒟.AgreesOn k)
    (hkψ : ∀ q ∈ ψ.symm '' closedBall 0 1, k.J q = β.X.j.J q)
    (hk₁ : (attachDisks 𝒟 twoScale h).AgreesOn (k.sum jStd)) :
    ∃ E, DetachesTo h c₁ c E ∧
      StabilizesTo ((attachMarked β x).glue (attachDisks 𝒟 twoScale h) c₁ (k.sum jStd) hk₁) (β.glue 𝒟 c k hk) E := by
  have hoff : ∀ a ∈ β.marks, attachPt β.X x a ∉ (attachDisks 𝒟 twoScale h).union := fun a ha hu =>
    disjoint_left.1 hM hu (by
      obtain ⟨l, hl⟩ := mem_iUnion.1 ha
      exact mem_iUnion.2 ⟨l, a, hl, rfl⟩)
  have hdom : ∀ a ∈ β.marks, attachPt β.X x a ∈ (attachDisks 𝒟 twoScale h).dom c₁ := fun a ha =>
    SmallDiskStructure.mem_dom_of_not_mem fun ξ hξ => hoff a ha
      (SmallDiskStructure.mem_union.2 ⟨ξ, SmallDiskStructure.disk_subset_cdisk _ _ hξ⟩)
  by_cases hA : c₁.at' (nodeBase β.X x) = 0
  · by_cases hB : ∀ y : nodalPts β.X, y.1 = x → c₁.at' (nodeOld x y) = 0
    · -- the sphere is contracted
      obtain ⟨hxd, hl, hr, Θ, h1, h2⟩ := exists_attachGlueIso h c₁ hA hB hc hk hk₁
      have hne : ∀ a ∈ β.marks, a ≠ x → 𝒟.proj c a ≠ 𝒟.proj c x := fun a ha hax e => by
        have ha1 := hdom a ha
        rw [attachPt_of_ne hax] at ha1
        rcases (SmallDiskStructure.proj_eq_iff ((hl a).1 ha1) hxd).1 e with e | ⟨y, hy⟩
        · exact hax e
        · by_cases hyx : y.1 = x
          · exact hy.1 (by rw [hc.of_eq (Or.inl hyx), hA]; simp)
          · refine hoff a ha ?_
            rw [attachPt_of_ne hax]
            exact SmallDiskStructure.mem_union.2 ⟨nodeOld x y, (mem_cdisk_old_ne h hyx).2
              ⟨a, rfl, SmallDiskStructure.disk_subset_cdisk _ _ hy.2.1⟩⟩
      have hm : ∀ a ∈ β.marks, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (attachPt β.X x a)) =
          attachPt (𝒟.glueC c k hk) (𝒟.proj c x) (𝒟.proj c a) := fun a ha => by
        by_cases hax : a = x
        · rw [hax, attachPt_self, attachPt_self]; exact h2 _
        · have ha1 := hdom a ha
          rw [attachPt_of_ne hax] at ha1
          rw [attachPt_of_ne hax, attachPt_of_ne (hne a ha hax)]
          exact h1 a ((hl a).1 ha1)
      let g : MarkedSurface.Iso ((attachMarked β x).glue (attachDisks 𝒟 twoScale h) c₁ (k.sum jStd) hk₁)
          (attachMarked (β.glue 𝒟 c k hk) (𝒟.proj c x)) :=
        ⟨Θ, fun l => (image_marks_glued hm l).trans (image_image _ _ _).symm⟩
      have hyy : (𝒟.proj c x : (β.glue 𝒟 c k hk).X.S) ∈ (β.glue 𝒟 c k hk).marks →
          (𝒟.proj c x : (β.glue 𝒟 c k hk).X.S) ∉ nodalPts (β.glue 𝒟 c k hk).X := by
        intro h3 h4
        obtain ⟨l, a, ha, e⟩ := mem_iUnion.1 h3
        have hax : a = x := by
          by_contra hax
          exact hne a (mem_iUnion.2 ⟨l, ha⟩) hax e
        obtain ⟨y, h0, e⟩ := (SmallDiskStructure.mem_nodalPts_glueC hk).1 h4
        have := (SmallDiskStructure.proj_nodal_eq_iff h0 hxd).1 e
        exact hx (mem_iUnion.2 ⟨l, hax ▸ ha⟩) (this ▸ y.2)
      have hC := (isContraction_attachMarked (β.glue 𝒟 c k hk) (𝒟.proj c x) hyy)
      have hS : StabilizesTo (attachMarked (β.glue 𝒟 c k hk) (𝒟.proj c x)) (β.glue 𝒟 c k hk)
          (Sum.inl : 𝒟.Glued c → 𝒟.Glued c ⊕ S2) := StabilizesTo.step hC (StabilizesTo.iso (MarkedSurface.Iso.refl _))
      have hS' := hS.iso_left g.symm
      refine ⟨fun ζ => Θ.symm.φ (Sum.inl ζ), ⟨fun q hq => ?_, fun h0 => absurd hA h0, fun y hy h0 => absurd (hB y hy) h0⟩, hS'⟩
      change Θ.φ.symm (Sum.inl (𝒟.proj c q)) = _
      rw [← h1 q ((hl q).1 hq)]
      exact Θ.φ.symm_apply_apply _
    · -- the sphere is glued at the partner of `x`
      push Not at hB
      obtain ⟨y, rfl, hB⟩ := hB
      obtain ⟨Θ, h1, h2⟩ := exists_detachIso_swap y h c₁ hB hc hk hk₁
      have hm : ∀ a ∈ β.marks, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (attachPt β.X y.1 a)) = 𝒟.proj c a := fun a ha => by
        have hay : a ≠ y.1 := fun e => hx (e ▸ ha) y.2
        have ha1 := hdom a ha
        rw [attachPt_of_ne hay] at ha1 ⊢
        exact h1 a ha1
      let g : MarkedSurface.Iso ((attachMarked β y.1).glue (attachDisks 𝒟 twoScale h) c₁ (k.sum jStd) hk₁) (β.glue 𝒟 c k hk) :=
        ⟨Θ, fun l => image_marks_glued hm l⟩
      refine ⟨g.symm.φ, ⟨fun q hq => ?_, fun h0 => absurd hA h0, fun z hz h0 p hp hd => ?_⟩, StabilizesTo.iso g.symm⟩
      · change Θ.φ.symm (𝒟.proj c q) = _
        rw [← h1 q hq]; exact Θ.φ.symm_apply_apply _
      · obtain rfl : z = y := Subtype.ext hz
        change Θ.φ.symm (𝒟.proj c _) = _
        rw [← (h2 p hp hd).2]; exact Θ.φ.symm_apply_apply _
  · -- the sphere is glued at `x`
    obtain ⟨Θ, h1, h2⟩ := exists_detachIso_explicit h c₁ hA hc hk hkψ hk₁
    have hm : ∀ a ∈ β.marks, Θ.φ ((attachDisks 𝒟 twoScale h).proj c₁ (attachPt β.X x a)) = 𝒟.proj c a := fun a ha => by
      have ha1 := hdom a ha
      by_cases hax : a = x
      · rw [hax, attachPt_self] at ha1
        have h3 := (h2 _ ha1).2
        rw [zetaS_zeroS, mul_zero, zero_div, ← h.zero, ψ.left_inv h.mem] at h3
        rw [hax, attachPt_self]; exact h3
      · rw [attachPt_of_ne hax] at ha1 ⊢
        exact (h1 a ha1).2
    let g : MarkedSurface.Iso ((attachMarked β x).glue (attachDisks 𝒟 twoScale h) c₁ (k.sum jStd) hk₁) (β.glue 𝒟 c k hk) :=
      ⟨Θ, fun l => image_marks_glued hm l⟩
    have hbase : ∀ p, (Sum.inr p : β.X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom c₁ →
        g.symm.φ (𝒟.proj c (ψ.symm (c₁.at' (nodeBase β.X x) * zetaS p / 2))) =
          (attachDisks 𝒟 twoScale h).proj c₁ (Sum.inr p) := fun p hd => by
      change Θ.φ.symm (𝒟.proj c _) = _
      rw [← (h2 p hd).2]; exact Θ.φ.symm_apply_apply _
    refine ⟨g.symm.φ, ⟨fun q hq => ?_, fun _ => hbase, fun y hy hB p hp hd => ?_⟩, StabilizesTo.iso g.symm⟩
    · change Θ.φ.symm (𝒟.proj c q) = _
      rw [← (h1 q hq).2]; exact Θ.φ.symm_apply_apply _
    · refine Eq.trans (congrArg _ ?_) (hbase p hd)
      obtain ⟨b1, b2⟩ := (inr_mem_dom h).1 hd
      have hη := mem_etaS_source.2 hp
      have c1 : ‖c₁.at' (nodeBase β.X x)‖ < 2 * ‖etaS p‖ := by
        by_contra hcon; exact b1 hA ⟨hη, not_lt.1 hcon⟩
      have hpi : p ≠ inftyS := fun e => by
        rw [e, etaS_inftyS, norm_zero, mul_zero] at c1; exact absurd c1 (not_lt.2 (norm_nonneg _))
      have hζ := mem_zetaS_source.2 hpi
      have c2 : ‖c₁.at' (nodeOld x y)‖ < 2 * ‖zetaS p‖ := by
        by_contra hcon; exact b2 y hy hB ⟨hζ, not_lt.1 hcon⟩
      have hprod := stereo_mul hζ hη
      have hn : ‖zetaS p‖ * ‖etaS p‖ = 1 := by rw [← norm_mul, hprod, norm_one]
      have d1 : ‖c₁.at' (nodeBase β.X x) * zetaS p / 2‖ < 1 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        nlinarith [norm_nonneg (zetaS p), norm_nonneg (etaS p), norm_pos_iff.2 (zetaS_ne_zero hζ hp)]
      have d2 : ‖c₁.at' (nodeOld x y) * etaS p / 2‖ < 1 := by
        have : 0 < ‖etaS p‖ := by
          rcases (norm_nonneg (etaS p)).lt_or_eq with h | h
          · exact h
          · rw [← h, mul_zero] at hn; exact absurd hn zero_ne_one
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        nlinarith [norm_nonneg (zetaS p)]
      have e1 : ψ.symm (c₁.at' (nodeBase β.X x) * zetaS p / 2) = 𝒟.pt y (c₁.at' (nodeBase β.X x) * zetaS p / 2) := by
        rw [← h.nodal y hy]; rfl
      rw [e1]
      refine (SmallDiskStructure.RelAt.proj_eq (x := y) ⟨?_, SmallDiskStructure.pt_mem_disk d1.le d1,
        SmallDiskStructure.pt_mem_disk d2.le d2, ?_⟩).symm
      · rw [hc.of_eq (Or.inl hy)]
        exact div_ne_zero (mul_ne_zero hA hB) (by norm_num)
      · rw [SmallDiskStructure.chart_pt d1.le, SmallDiskStructure.chart_pt d2.le, hc.of_eq (Or.inl hy)]
        linear_combination (c₁.at' (nodeBase β.X x) * c₁.at' (nodeOld x y) / 4) * hprod

end Stab

/-! ## 2. Continuity -/

section Continuity

variable {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure X')
  {T : Type*} [TopologicalSpace T] (c : T → PlumbingPar X) (c' : T → PlumbingPar X')
  (E : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t))

/-- **Continuity of a family of inclusions** `E_t : S_{c(t)} → S'_{c'(t)}` at `t₀`, at the points which are not nodal and are
not mapped to nodal points. -/
def PartContinuousAt (t₀ : T) : Prop :=
  ∀ q ∈ 𝒟.dom (c t₀), q ∉ nodalPts X → ¬ IsNode 𝒟' (c' t₀) (E t₀ (𝒟.proj (c t₀) q)) →
    ∃ e : T × X.S → X'.S, ContinuousAt e (t₀, q) ∧ e (t₀, q) ∉ nodalPts X' ∧ ∀ᶠ z in 𝓝 (t₀, q),
      e z ∈ 𝒟'.dom (c' z.1) ∧ 𝒟'.proj (c' z.1) (e z) = E z.1 (𝒟.proj (c z.1) z.2)

end Continuity

section Detach

variable {L : Type} {β : MarkedSurface L} {𝒟 : SmallDiskStructure β.X} {x : β.X.S} {ψ : OpenPartialHomeomorph β.X.S ℂ}
  {T : Type*} [TopologicalSpace T]

private lemma continuous_zeta_symm : Continuous (zetaS.symm : ℂ → S2) := by
  have := zetaS.continuousOn_symm
  rwa [zetaS_target, continuousOn_univ] at this

private lemma continuous_eta_symm : Continuous (etaS.symm : ℂ → S2) := by
  have := etaS.continuousOn_symm
  rwa [etaS_target, continuousOn_univ] at this

/-- **The inclusions depend continuously on the parameters.** -/
theorem partContinuousAt_of_detachesTo (h : AttachDisk 𝒟 x ψ) {c₁ : T → PlumbingPar (attach β.X x)}
    {c : T → PlumbingPar β.X} {t₀ : T} (hc : IsDetachPar x (c₁ t₀) (c t₀))
    {E : ∀ t, 𝒟.Glued (c t) → (attachDisks 𝒟 twoScale h).Glued (c₁ t)} (hE : ∀ᶠ t in 𝓝 t₀, DetachesTo h (c₁ t) (c t) (E t))
    (hc₁ : ContinuousAt c₁ t₀) : PartContinuousAt 𝒟 (attachDisks 𝒟 twoScale h) c c₁ E t₀ := by
  intro q hq hqn hnode
  have hat : ∀ ξ, ContinuousAt (fun t => (c₁ t).at' ξ) t₀ := fun ξ => (PlumbingPar.continuous_at' ξ).continuousAt.comp hc₁
  have hE0 := hE.self_of_nhds
  have hEz : ∀ᶠ z : T × β.X.S in 𝓝 (t₀, q), DetachesTo h (c₁ z.1) (c z.1) (E z.1) :=
    (continuousAt_fst (p := (t₀, q))).eventually hE
  -- the general conclusion
  have key : ∀ e : T × β.X.S → β.X.S ⊕ S2, ContinuousAt e (t₀, q) → e (t₀, q) ∈ (attachDisks 𝒟 twoScale h).dom (c₁ t₀) →
      e (t₀, q) ∉ nodalPts (attach β.X x) → (∀ᶠ z in 𝓝 (t₀, q), e z ∈ (attachDisks 𝒟 twoScale h).dom (c₁ z.1) →
        E z.1 (𝒟.proj (c z.1) z.2) = (attachDisks 𝒟 twoScale h).proj (c₁ z.1) (e z)) →
      ∃ e : T × β.X.S → (attach β.X x).S, ContinuousAt e (t₀, q) ∧ e (t₀, q) ∉ nodalPts (attach β.X x) ∧ ∀ᶠ z in 𝓝 (t₀, q),
        e z ∈ (attachDisks 𝒟 twoScale h).dom (c₁ z.1) ∧
          (attachDisks 𝒟 twoScale h).proj (c₁ z.1) (e z) = E z.1 (𝒟.proj (c z.1) z.2) := by
    intro e h1 h2 h3 h4
    refine ⟨e, h1, h3, ?_⟩
    have h5 : ContinuousAt (fun z : T × β.X.S => (c₁ z.1, e z)) (t₀, q) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (t₀, q)) hc₁ continuousAt_fst).prodMk h1
    filter_upwards [h5.eventually (SmallDiskStructure.eventually_mem_dom h2 h3), h4] with z a1 a2
    exact ⟨a1, (a2 a1).symm⟩
  by_cases hl : (Sum.inl q : β.X.S ⊕ S2) ∈ (attachDisks 𝒟 twoScale h).dom (c₁ t₀)
  · refine key (fun z => Sum.inl z.2) (continuous_inl.continuousAt.comp continuousAt_snd) hl ?_
      (hEz.mono fun z h4 hz => h4.inl z.2 hz)
    intro hn
    rcases (mem_nodalPts_attach x).1 hn with e | e | ⟨a, ha, e⟩
    · have hqx : q = x := Sum.inl_injective e
      have hA : (c₁ t₀).at' (nodeBase β.X x) = 0 := by
        by_contra hA
        refine ((inl_mem_dom h).1 hl).1 hA ⟨hqx ▸ h.mem, ?_⟩
        rw [hqx, h.zero, norm_zero]; exact norm_nonneg _
      refine hnode ⟨nodeBase β.X x, hA, ?_⟩
      rw [hE0.inl q hl, hqx]; rfl
    · exact Sum.inl_ne_inr e
    · exact hqn ((show a = q from (attachPt_eq_inl.1 e.symm).1) ▸ ha)
  · rw [inl_mem_dom, not_and_or] at hl
    rcases hl with hl | hl
    · -- in the disc at `x`
      push Not at hl
      obtain ⟨hA, hqs, hqA⟩ := hl
      set A := (c₁ t₀).at' (nodeBase β.X x) with hAdef
      have hA1 : ‖A‖ < 1 := (c₁ t₀).norm_lt _
      have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hA
      set p₀ := zetaS.symm (2 * ψ q / A) with hp₀
      have hζ : zetaS p₀ = 2 * ψ q / A := zetaS_symm_apply _
      have hpi : p₀ ∈ zetaS.source := zetaS.map_target (by rw [zetaS_target]; trivial)
      have hnζ : ‖zetaS p₀‖ * ‖A‖ = 2 * ‖ψ q‖ := by
        rw [hζ, norm_div, norm_mul, Complex.norm_ofNat, div_mul_cancel₀ _ hA0.ne']
      have hcA : ContinuousAt (fun z : T × β.X.S => (c₁ z.1).at' (nodeBase β.X x)) (t₀, q) :=
        ContinuousAt.comp (f := Prod.fst) (x := (t₀, q)) (hat _) continuousAt_fst
      have hψq : ContinuousAt (fun z : T × β.X.S => ψ z.2) (t₀, q) :=
        ContinuousAt.comp (f := Prod.snd) (x := (t₀, q)) (ψ.continuousAt hqs) continuousAt_snd
      refine key (fun z => Sum.inr (zetaS.symm (2 * ψ z.2 / (c₁ z.1).at' (nodeBase β.X x)))) ?_ ?_ ?_ ?_
      · exact (continuous_inr.comp continuous_zeta_symm).continuousAt.comp ((continuousAt_const.mul hψq).div hcA hA)
      · refine (inr_mem_dom h).2 ⟨fun _ ⟨h1, h2⟩ => ?_, fun y hy hB ⟨_, h2⟩ => ?_⟩
        · have h3 := norm_zeta_mul_eta hpi h1
          have h2 : 2 * ‖etaS p₀‖ ≤ ‖A‖ := h2
          nlinarith [norm_nonneg (zetaS p₀), norm_nonneg (etaS p₀)]
        · have h2 : 2 * ‖zetaS p₀‖ ≤ ‖(c₁ t₀).at' (nodeOld x y)‖ := h2
          have e := hc.of_eq (Or.inl hy)
          refine hq y (by rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (by norm_num)) ⟨?_, ?_⟩
          · rw [h.nodal y hy]; exact hqs
          · rw [h.nodal y hy, e, norm_div, norm_mul, Complex.norm_ofNat]
            change _ ≤ ‖A‖ * _ / 4
            nlinarith [norm_nonneg (zetaS p₀)]
      · intro hn
        rcases (mem_nodalPts_attach x).1 hn with e | e | ⟨a, ha, e⟩
        · exact Sum.inr_ne_inl e
        · exact mem_zetaS_source.1 hpi (Sum.inr_injective e)
        · obtain ⟨hax, e⟩ := attachPt_eq_inr.1 e.symm
          have h0 : zetaS p₀ = 0 := by
            have : p₀ = zeroS := e
            rw [this, zetaS_zeroS]
          rw [h0, norm_zero, zero_mul] at hnζ
          have h1 : ψ q = 0 := norm_eq_zero.1 (by linarith)
          have : q = x := ψ.injOn hqs h.mem (h1.trans h.zero.symm)
          exact hqn (this.trans hax.symm ▸ ha)
      · have h1 : ∀ᶠ z : T × β.X.S in 𝓝 (t₀, q), z.2 ∈ ψ.source := continuousAt_snd.eventually (ψ.open_source.mem_nhds hqs)
        filter_upwards [h1, hcA.eventually_ne hA, hEz] with z a1 a2 a4 a3
        rw [← a4.base a2 _ a3, zetaS_symm_apply]
        congr 2
        rw [show (c₁ z.1).at' (nodeBase β.X x) * (2 * ψ z.2 / (c₁ z.1).at' (nodeBase β.X x)) / 2 = ψ z.2 by field_simp,
          ψ.left_inv a1]
    · -- in the disc at the partner of `x`
      push Not at hl
      obtain ⟨y, hyx, hB, hqy⟩ := hl
      have hyx' : (partner y).1 = x := by
        by_contra hcon
        have e := hc.of_ne (y := y) (by rintro (h | h); exacts [hyx h, hcon h])
        exact hq y (by rwa [e]) (by rwa [e])
      have hBo : ∀ t, (c₁ t).at' (nodeOld x (partner y)) = (c₁ t).at' (nodeOld x y) := fun t => by
        rw [← partner_nodeOld, PlumbingPar.at_partner]
      set B := (c₁ t₀).at' (nodeOld x y) with hBdef
      have hB1 : ‖B‖ < 1 := (c₁ t₀).norm_lt _
      have hB0 : 0 < ‖B‖ := norm_pos_iff.2 hB
      obtain ⟨hqs, hqB⟩ := hqy
      set p₀ := etaS.symm (2 * 𝒟.chart y q / B) with hp₀
      have hη : etaS p₀ = 2 * 𝒟.chart y q / B := etaS_right_inv _
      have hpi : p₀ ∈ etaS.source := etaS_symm_mem _
      have hnη : ‖etaS p₀‖ * ‖B‖ = 2 * ‖𝒟.chart y q‖ := by
        rw [hη, norm_div, norm_mul, Complex.norm_ofNat, div_mul_cancel₀ _ hB0.ne']
      have hcB : ContinuousAt (fun z : T × β.X.S => (c₁ z.1).at' (nodeOld x y)) (t₀, q) :=
        ContinuousAt.comp (f := Prod.fst) (x := (t₀, q)) (hat _) continuousAt_fst
      have hψq : ContinuousAt (fun z : T × β.X.S => 𝒟.chart y z.2) (t₀, q) :=
        ContinuousAt.comp (f := Prod.snd) (x := (t₀, q)) ((𝒟.chart y).continuousAt hqs) continuousAt_snd
      refine key (fun z => Sum.inr (etaS.symm (2 * 𝒟.chart y z.2 / (c₁ z.1).at' (nodeOld x y)))) ?_ ?_ ?_ ?_
      · exact (continuous_inr.comp continuous_eta_symm).continuousAt.comp ((continuousAt_const.mul hψq).div hcB hB)
      · refine (inr_mem_dom h).2 ⟨fun hA ⟨_, h2⟩ => ?_, fun y' hy' _ ⟨h1, h2⟩ => ?_⟩
        · have h2 : 2 * ‖etaS p₀‖ ≤ ‖(c₁ t₀).at' (nodeBase β.X x)‖ := h2
          have e := hc.of_eq (Or.inr hyx')
          refine hq y (by rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (by norm_num)) ⟨hqs, ?_⟩
          rw [e, norm_div, norm_mul, Complex.norm_ofNat]
          change _ ≤ _ * ‖B‖ / 4
          nlinarith [norm_nonneg (etaS p₀)]
        · have e : y' = partner y := Subtype.ext (hy'.trans hyx'.symm)
          rw [e, hBo] at h2
          have h2 : 2 * ‖zetaS p₀‖ ≤ ‖B‖ := h2
          have h3 := norm_zeta_mul_eta h1 hpi
          nlinarith [norm_nonneg (zetaS p₀), norm_nonneg (etaS p₀)]
      · intro hn
        rcases (mem_nodalPts_attach x).1 hn with e | e | ⟨a, ha, e⟩
        · exact Sum.inr_ne_inl e
        · have h0 : etaS p₀ = 0 := by rw [show p₀ = inftyS from Sum.inr_injective e, etaS_inftyS]
          rw [h0, norm_zero, zero_mul] at hnη
          have h1 : 𝒟.chart y q = 0 := norm_eq_zero.1 (by linarith)
          have : q = y.1 := (𝒟.chart y).injOn hqs (𝒟.mem y) (h1.trans (𝒟.zero y).symm)
          exact hqn (this ▸ y.2)
        · obtain ⟨-, e⟩ := attachPt_eq_inr.1 e.symm
          exact mem_etaS_source.1 hpi (e)
      · have h1 : ∀ᶠ z : T × β.X.S in 𝓝 (t₀, q), z.2 ∈ (𝒟.chart y).source :=
          continuousAt_snd.eventually ((𝒟.chart y).open_source.mem_nhds hqs)
        filter_upwards [h1, hcB.eventually_ne hB, hEz] with z a1 a2 a4 a3
        rw [← a4.other (partner y) hyx' (by rwa [hBo]) _ (mem_etaS_source.1 (etaS_symm_mem _)) a3, etaS_right_inv,
          hBo, partner_partner]
        congr 2
        rw [show (c₁ z.1).at' (nodeOld x y) * (2 * 𝒟.chart y z.2 / (c₁ z.1).at' (nodeOld x y)) / 2 = 𝒟.chart y z.2 by
          field_simp, SmallDiskStructure.pt_chart a1]

end Detach

end GWMemoir.General
