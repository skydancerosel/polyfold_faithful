import SFT.Building.MovingPoints

/-!
# The germs which move the marked points are equivariant

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.4 and Section 9; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§2.1, Theorem 2.13 (iii) and Theorem 2.19.

Let `θ : α c → α c'` be an isomorphism between two pieces, for example a piece of an automorphism, and `φ_{o,x} : (S_a, j(v), x) → α_{μ(o,x)}` the germ of `MovingPoints.lean`.
The germs for `(o, x)` and for `(θ ∗ o, θ(x))` differ by the canonical isomorphisms of `θ`:

  `μ(θ ∗ o, θ(x)) = θ ∗ μ(o, x)`, `φ_{θ∗o, θ(x)} ∘ θ_o = θ_{μ(o,x)} ∘ φ_{o,x}`.

* `marksEquiv`, `actPar`, `actPt`: `θ` on the marked points, on `o` and on `x`.
* **`MovingGerm.equivariant`**: the statement, for all `(o, x)` near `(0, z)`. It follows from the uniqueness of the germs.
* **`MovingGerm.equivariant_inv`**: the same for `φ_{o,x}⁻¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α}

open ParamSystem

/-- The marked points under an isomorphism. -/
def marksEquiv {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) : α.marks ≃ β.marks :=
  θ.φ.toEquiv.subtypeEquiv fun x => by
    change x ∈ α.marks ↔ θ.φ x ∈ β.marks
    rw [← θ.image_marks]; exact (θ.φ.injective.mem_set_image).symm

theorem marksEquiv_val {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) (i : α.marks) : (marksEquiv θ i).1 = θ.φ i.1 := rfl

theorem markLabel_marksEquiv {α β : MarkedSurface L} (hβ : β.Admissible) (θ : MarkedSurface.Iso α β) (i : α.marks) :
    markLabel β (marksEquiv θ i) = markLabel α i := by
  by_contra hne
  refine disjoint_left.1 (hβ.disjoint _ _ hne) (mem_markLabel β (marksEquiv θ i)) ?_
  rw [← θ.2 (markLabel α i)]
  exact mem_image_of_mem _ (mem_markLabel α i)

/-- The points `θ(x)`. -/
def actPt {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) (x : α.marks → α.X.S) : β.marks → β.X.S := fun i => θ.φ (x ((marksEquiv θ).symm i))

theorem actPt_apply {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) (x : α.marks → α.X.S) (i : α.marks) : actPt θ x (marksEquiv θ i) = θ.φ (x i) := by
  rw [actPt, Equiv.symm_apply_apply]

theorem actPt_val {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) : actPt θ Subtype.val = Subtype.val := funext fun i => by
  obtain ⟨i, rfl⟩ := (marksEquiv θ).surjective i
  rw [actPt_apply]; rfl

theorem continuous_actPt {α β : MarkedSurface L} (θ : MarkedSurface.Iso α β) : Continuous (actPt θ) :=
  continuous_pi fun _ => θ.φ.continuous.comp (continuous_apply _)

section

variable {T : ParamSystem S} {c c' : I} (θ : MarkedSurface.Iso (α c) (α c'))

/-- The parameter `θ ∗ o`. -/
def actPar (o : (T.F c).O) : (T.F c').O := ⟨S.act θ o.1, T.mem_O θ _ o.2⟩

theorem actPar_zero : actPar (T := T) θ 0 = 0 := Subtype.ext (S.act_zero θ)

theorem continuous_actPar : Continuous (actPar (T := T) θ) :=
  Topology.IsInducing.subtypeVal.continuous_iff.2 ((S.contDiff_act θ).continuous.comp continuous_subtype_val)

/-- The canonical isomorphism `α_{c,o} → α_{c',θ∗o}`. -/
abbrev actIso (o : (T.F c).O) : MarkedSurface.Iso ((T.F c).surf .exponential o) ((T.F c').surf .exponential (actPar (T := T) θ o)) := canonTo (T := T) θ rfl

theorem coreContinuousAt_actIso (o₀ : (T.F c).O) : CoreContinuousAt (S.G c).𝒟 (S.G c').𝒟 ((T.F c).c .exponential) (fun o => (T.F c').c .exponential (actPar (T := T) θ o))
    (fun o => (actIso (T := T) θ o).φ) o₀ := fun p₀ h1 h2 => by
  have hid : CoreContinuousAt (S.G c).𝒟 (S.G c).𝒟 ((T.F c).c .exponential) ((T.F c).c .exponential) (fun _ ζ => ζ) o₀ :=
    (coreSmoothAt_id (S.G c).𝒟 (Subtype.val : (T.F c).O → (T.F c).Param) ((T.F c).continuous_c .exponential).continuousAt).coreContinuousAt continuousAt_subtype_val
  obtain ⟨Φ, a1, a2, a3⟩ := hid p₀ h1 h2
  refine ⟨fun z => θ.φ (Φ z), ContinuousAt.comp (g := θ.φ) θ.φ.continuous.continuousAt a1, fun h => a2 ?_, a3.mono fun z hz => ?_⟩
  · have h3 := (nodalMap θ.symm.1 ⟨_, h⟩).2
    have h4 : (nodalMap θ.symm.1 ⟨_, h⟩).1 = Φ (o₀, p₀) := θ.symm_apply_apply _
    rwa [h4] at h3
  · refine ⟨(mem_dom_iff (T := T) θ rfl (Φ z)).2 hz.1, ?_⟩
    exact (canonTo_proj (T := T) θ rfl hz.1).symm.trans (congrArg (actIso (T := T) θ z.1).φ hz.2)

theorem continuousAt_movePar (F : LocalFamily (α c)) (hF : ContinuousAt F.toDomainPar 0) :
    ContinuousAt (fun z : F.O × ((α c).marks → (α c).X.S) => movePar F z.1 z.2) (0, Subtype.val) := by
  have h1 : ContinuousAt (fun z : F.O × ((α c).marks → (α c).X.S) => F.toDomainPar z.1) (0, Subtype.val) :=
    ContinuousAt.comp (f := Prod.fst) (g := F.toDomainPar) (x := ((0 : F.O), (Subtype.val : (α c).marks → (α c).X.S))) hF continuousAt_fst
  exact (continuousAt_fst.comp h1).prodMk ((continuousAt_fst.comp (continuousAt_snd.comp h1)).prodMk continuousAt_snd)

/-- The canonical isomorphism with the marked points `x` and `θ(x)`. -/
def moveIso (hα : ∀ c, (α c).Admissible) (o : (T.F c).O) {x : (α c).marks → (α c).X.S} (hx : ∀ i, x i ∈ (S.G c).𝒟.dom ((T.F c).c .exponential o)) :
    MarkedSurface.Iso (domSurf .exponential (markLabel (α c)) (movePar (T.F c) o x))
      (domSurf .exponential (markLabel (α c')) (movePar (T.F c') (actPar (T := T) θ o) (actPt θ x))) :=
  ⟨(actIso (T := T) θ o).1, fun l => by
    change (actIso (T := T) θ o).φ '' ((S.G c).𝒟.proj ((T.F c).c .exponential o) '' (x '' {i | markLabel (α c) i = l})) =
      (S.G c').𝒟.proj ((T.F c').c .exponential (actPar (T := T) θ o)) '' (actPt θ x '' {i | markLabel (α c') i = l})
    ext ζ
    constructor
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨marksEquiv θ i, (markLabel_marksEquiv (hα c') θ i).trans hi, actPt_apply θ x i⟩, (canonTo_proj (T := T) θ rfl (hx i)).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := (marksEquiv θ).surjective i
      refine ⟨_, ⟨_, ⟨i, (markLabel_marksEquiv (hα c') θ i).symm.trans hi, rfl⟩, rfl⟩, ?_⟩
      rw [actPt_apply]; exact canonTo_proj (T := T) θ rfl (hx i)⟩

theorem moveIso_apply (hα : ∀ c, (α c).Admissible) (o : (T.F c).O) {x : (α c).marks → (α c).X.S} (hx : ∀ i, x i ∈ (S.G c).𝒟.dom ((T.F c).c .exponential o))
    (ζ : (S.G c).𝒟.Glued ((T.F c).c .exponential o)) : (moveIso (T := T) θ hα o hx).φ ζ = (actIso (T := T) θ o).φ ζ := rfl

variable (hα : ∀ c, (α c).Admissible) (hT : ∀ c, IsUniformizing .exponential (T.F c)) (g : MovingGerm (T.F c)) (g' : MovingGerm (T.F c'))
include hα hT

/-- **The germs `φ_x` are equivariant**: `μ(θ ∗ o, θ(x)) = θ ∗ μ(o, x)` and `φ_{θ∗o, θ(x)} ∘ θ_o = θ_{μ(o,x)} ∘ φ_{o,x}`, for `(o, x)` near `(0, z)`. -/
theorem MovingGerm.equivariant : ∀ᶠ z : (T.F c).O × ((α c).marks → (α c).X.S) in 𝓝 (0, Subtype.val),
    g'.μ (movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2)) = actPar (T := T) θ (g.μ (movePar (T.F c) z.1 z.2)) ∧
    ∀ ζ, ∀ q ∈ (S.G c).𝒟.dom ((T.F c).c .exponential (g.μ (movePar (T.F c) z.1 z.2))),
      g.φ (movePar (T.F c) z.1 z.2) ζ = (S.G c).𝒟.proj ((T.F c).c .exponential (g.μ (movePar (T.F c) z.1 z.2))) q →
      g'.φ (movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2)) ((actIso (T := T) θ z.1).φ ζ) =
        (S.G c').𝒟.proj ((T.F c').c .exponential (g'.μ (movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2)))) (θ.φ q) := by
  have hfin : Finite (α c).marks := (hα c).finite
  let Z := (T.F c).O × ((α c).marks → (α c).X.S)
  let z₀ : Z := (0, Subtype.val)
  let s : Z → DomainPar (S.G c).𝒟 (α c).marks := fun z => movePar (T.F c) z.1 z.2
  let r : Z → (T.F c').O × ((α c').marks → (α c').X.S) := fun z => (actPar (T := T) θ z.1, actPt θ z.2)
  let s' : Z → DomainPar (S.G c').𝒟 (α c').marks := fun z => movePar (T.F c') (r z).1 (r z).2
  have hs : ContinuousAt s z₀ := continuousAt_movePar _ (((T.F c).smoothVia 0).continuousAt continuousAt_subtype_val)
  have hr : Continuous r := ((continuous_actPar θ).comp continuous_fst).prodMk ((continuous_actPt θ).comp continuous_snd)
  have hr0 : r z₀ = (0, Subtype.val) := Prod.ext (actPar_zero θ) (actPt_val θ)
  have hs' : ContinuousAt s' z₀ := by
    have h1 : ContinuousAt (fun y : (T.F c').O × ((α c').marks → (α c').X.S) => movePar (T.F c') y.1 y.2) (r z₀) := by
      rw [hr0]; exact continuousAt_movePar _ (((T.F c').smoothVia 0).continuousAt continuousAt_subtype_val)
    exact ContinuousAt.comp (f := r) (g := fun y : (T.F c').O × ((α c').marks → (α c').X.S) => movePar (T.F c') y.1 y.2) h1 hr.continuousAt
  have hs0' : s' z₀ = (T.F c').toDomainPar 0 := congrArg (fun y : (T.F c').O × ((α c').marks → (α c').X.S) => movePar (T.F c') y.1 y.2) hr0
  have g1 : ∀ᶠ z in 𝓝 z₀, IsSmoothGermAt .exponential (markLabel (α c)) (T.F c) g.μ g.φ (s z) := hs.eventually g.smooth
  have g2 : ∀ᶠ z in 𝓝 z₀, IsSmoothGermAt .exponential (markLabel (α c')) (T.F c') g'.μ g'.φ (s' z) := hs'.eventually (by rw [hs0']; exact g'.smooth)
  have m1 : ContinuousAt (fun z => g.μ (s z)) z₀ := ContinuousAt.comp (g := g.μ) g1.self_of_nhds.continuousAt hs
  have k1 := ((coreContinuousAt_actIso (T := T) θ (g.μ (s z₀))).pullback (s := fun z => g.μ (s z)) m1).comp (g1.self_of_nhds.coreContinuousAt.pullback (s := s) hs)
  have k2 := (g2.self_of_nhds.coreContinuousAt.pullback (s := s') hs').comp ((coreContinuousAt_actIso (T := T) θ 0).pullback (s := fun z : Z => z.1) (t₀ := z₀) continuousAt_fst)
  have hdom : ∀ (d : I) (c₀ : PlumbingPar (α d).X), ∀ q, q ∉ (S.G d).𝒟.union → q ∈ (S.G d).𝒟.dom c₀ := fun d c₀ q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hx : ∀ᶠ z : Z in 𝓝 z₀, ∀ i, z.2 i ∉ (S.G c).𝒟.union := eventually_all.2 fun i => by
    have h1 : ContinuousAt (fun z : Z => z.2 i) z₀ := ((continuous_apply i).comp continuous_snd).continuousAt
    exact h1.eventually ((isClosed_union.isOpen_compl).mem_nhds (disjoint_right.1 (T.F c).off_marks i.2))
  have hun : ∀ q, q ∉ (S.G c').𝒟.union → θ.symm.φ q ∉ (S.G c).𝒟.union := fun q hq h => hq (by
    rw [← S.mapsDisks θ]; exact ⟨_, h, θ.apply_symm_apply q⟩)
  have key := (hT c').germ_unique (T := Z) (t₀ := z₀) (𝒟' := (S.G c).𝒟) (c' := fun z => (T.F c).c .exponential z.1) (μ := fun z => actPar (T := T) θ (g.μ (s z)))
    (μ' := fun z => g'.μ (s' z)) (f := fun z ζ => (actIso (T := T) θ (g.μ (s z))).φ (g.φ (s z) ζ)) (f' := fun z ζ => g'.φ (s' z) ((actIso (T := T) θ z.1).φ ζ))
    (ContinuousAt.comp (g := actPar (T := T) θ) (continuous_actPar θ).continuousAt m1) (ContinuousAt.comp (g := g'.μ) g2.self_of_nhds.continuousAt hs') k1 k2 (by
      filter_upwards [g1, g2, hx] with z a1 a2 a3
      obtain ⟨χ, hχ⟩ := a1.iso
      obtain ⟨χ', hχ'⟩ := a2.iso
      let e := moveIso (T := T) θ hα z.1 (x := z.2) fun i => hdom _ _ _ (a3 i)
      refine ⟨((χ.trans (actIso (T := T) θ (g.μ (s z)))).symm.trans e).trans χ', fun ζ => ?_⟩
      rw [← hχ ζ]
      refine (congrArg (fun y => χ'.φ (e.φ y)) ((χ.trans (actIso (T := T) θ (g.μ (s z)))).symm_apply_apply ζ)).trans ?_
      exact hχ' _) (fun p hp => by
      have hp' := hun p hp
      refine ⟨θ.symm.φ p, hdom _ _ _ hp', fun hn => hp' (mem_union.2 ⟨⟨_, hn⟩, self_mem_cdisk ⟨_, hn⟩ zero_le_one⟩), ?_, ?_⟩
      · have e1 := g.ident.self_of_nhds.2 _ (hdom _ ((T.F c).c .exponential 0) _ hp')
        refine (congrArg (actIso (T := T) θ (g.μ (s z₀))).φ e1).trans ((canonTo_proj (T := T) θ rfl (hdom _ _ _ hp')).trans ?_)
        exact congrArg _ (θ.apply_symm_apply p)
      · have e1 : (actIso (T := T) θ z₀.1).φ ((S.G c).𝒟.proj ((T.F c).c .exponential z₀.1) (θ.symm.φ p)) = (S.G c').𝒟.proj ((T.F c').c .exponential (actPar (T := T) θ 0)) p :=
          (canonTo_proj (T := T) θ rfl (hdom _ _ _ hp')).trans (congrArg _ (θ.apply_symm_apply p))
        refine (congrArg (g'.φ (s' z₀)) e1).trans ?_
        have e2 : ∀ (y : (T.F c').O × ((α c').marks → (α c').X.S)) (_ : y = (0, Subtype.val)),
            g'.φ (movePar (T.F c') y.1 y.2) ((S.G c').𝒟.proj ((T.F c').c .exponential y.1) p) =
              (S.G c').𝒟.proj ((T.F c').c .exponential (g'.μ (movePar (T.F c') y.1 y.2))) p := by
          rintro _ rfl; exact g'.ident.self_of_nhds.2 _ (hdom _ _ _ hp)
        exact e2 _ hr0)
  filter_upwards [key] with z hz
  refine ⟨hz.1, fun ζ q hq h => hz.2 ζ (θ.φ q) ((mem_dom_iff (T := T) θ rfl q).2 hq) ?_⟩
  exact (congrArg (actIso (T := T) θ (g.μ (s z))).φ h).trans (canonTo_proj (T := T) θ rfl hq)

/-- **The inverse germs are equivariant**: `φ_{θ∗o, θ(x)}⁻¹[θ(q)] = θ_o(φ_{o,x}⁻¹[q])`. -/
theorem MovingGerm.equivariant_inv : ∀ᶠ z : (T.F c).O × ((α c).marks → (α c).X.S) in 𝓝 (0, Subtype.val),
    ∀ q ∈ (S.G c).𝒟.dom ((T.F c).c .exponential (g.μ (movePar (T.F c) z.1 z.2))),
      g'.inv (movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2))
        ((S.G c').𝒟.proj ((T.F c').c .exponential (g'.μ (movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2)))) (θ.φ q)) =
      (actIso (T := T) θ z.1).φ (g.inv (movePar (T.F c) z.1 z.2) ((S.G c).𝒟.proj ((T.F c).c .exponential (g.μ (movePar (T.F c) z.1 z.2))) q)) := by
  have hs : ContinuousAt (fun z : (T.F c).O × ((α c).marks → (α c).X.S) => movePar (T.F c) z.1 z.2) (0, Subtype.val) :=
    continuousAt_movePar _ (((T.F c).smoothVia 0).continuousAt continuousAt_subtype_val)
  have hr0 : ((actPar (T := T) θ 0, actPt θ Subtype.val) : (T.F c').O × ((α c').marks → (α c').X.S)) = (0, Subtype.val) := Prod.ext (actPar_zero θ) (actPt_val θ)
  have hs' : Tendsto (fun z : (T.F c).O × ((α c).marks → (α c).X.S) => movePar (T.F c') (actPar (T := T) θ z.1) (actPt θ z.2)) (𝓝 (0, Subtype.val)) (𝓝 ((T.F c').toDomainPar 0)) := by
    have h1 : Tendsto (fun z : (T.F c).O × ((α c).marks → (α c).X.S) => ((actPar (T := T) θ z.1, actPt θ z.2) : (T.F c').O × ((α c').marks → (α c').X.S)))
        (𝓝 (0, Subtype.val)) (𝓝 (0, Subtype.val)) := by
      have h2 := (((continuous_actPar (T := T) θ).comp continuous_fst).prodMk ((continuous_actPt θ).comp continuous_snd)).tendsto ((0 : (T.F c).O), (Subtype.val : (α c).marks → (α c).X.S))
      exact hr0 ▸ h2
    exact Tendsto.comp (g := fun y : (T.F c').O × ((α c').marks → (α c').X.S) => movePar (T.F c') y.1 y.2)
      (continuousAt_movePar _ (((T.F c').smoothVia 0).continuousAt continuousAt_subtype_val)) h1
  filter_upwards [MovingGerm.equivariant θ hα hT g g', hs.eventually g.inv_apply, hs'.eventually g'.inv_apply] with z a1 a2 a3 q hq
  rw [← a1.2 _ q hq (a2.2 _)]
  exact a3.1 _

end

end SFT
