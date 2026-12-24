import SFT.Orbit.StrongBundleMapOn

/-!
Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), Definition 5.8, Exercise 15 and Theorem 5.9.

# Imprinting for strong bundles

`B₀` is a strong bundle `p₀ : Z → X` over the M-polyfold `X`, `q : E → Y` is a map with vector space structures on
its fibres, `π : X → Y` and `Π : Z → E`.

* `SFT.IsSBImprinting B₀ q π Π` (**Definition 5.8**): `π` and `Π` are quotient maps, `E` is metrizable, `Π` is linear
  from the fibre over `x` to the fibre over `π(x)`, and every point of `Y` has an open neighbourhood `V` with sections
  `H : V → X` of `π` and `H♯ : q⁻¹(V) → Z` of `Π` such that `H♯ ∘ Π` is a strong bundle map covering `H ∘ π`
  (`SFT.IsSBCoretraction`).  That `H♯` covers `H` and is linear on the fibres follows
  (`SFT.IsSBImprinting.covers_section`, `SFT.IsSBImprinting.fiber_linear_section`).
* `SFT.IsSBImprinting.isImprinting` (**Exercise 15**): `π` is an imprinting; `Y` is metrizable because the zero section
  `Y → E` is an embedding.
* `SFT.IsSBCoretraction.chart`: the strong bundle chart `c ∘ H♯` of `E`, for a strong bundle chart `c` of `Z`.
* `SFT.IsSBImprinting.toStrongBundle`: the strong bundle structure on `q : E → Y`, over any M-polyfold structure on `Y`
  imprinted by `π`.
* `SFT.isSBImprinting_coinduced`: Definition 5.8 for sets `E` and `Y`, which get the quotient topologies.
* `SFT.IsSBImprinting.isOpenMap_proj`, `.isQuotientMap_proj` (**Exercise 15 (1), (2)**): `q` is open, and `Y` has the quotient
  topology for `q`; `SFT.isOpenMap_strongBundle_proj`: the projection of a strong bundle is open.
* `SFT.IsSBImprintedStructure B₀ π Π B`: `Π` is a strong bundle map onto the strong bundle `B`, and has local sections
  which are strong bundle maps.
* `SFT.IsSBImprinting.theorem_5_9`: existence and uniqueness.  `SFT.IsSBImprintedStructure.isStrongBundleMapOn_iff`:
  a map `Ψ` out of `E` is a strong bundle map iff `Ψ ∘ Π` is; `SFT.IsSBImprintedStructure.isStrongBundleMapOn_into_iff`
  and `.isStrongBundleMapOn_of_lift`: maps into `E`.
* Examples: `SFT.isSBImprintedStructure_id`, `SFT.isSBImprinting_id`.

The vector space structures on the fibres of `q` are given; the text's fibres are Banach spaces, and that the fibres of
`q` are Banachable is proved (`SFT.IsSBImprinting.isBanachable_fiber`).
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle

noncomputable section

namespace SFT

/-! ### Local models -/

section Local

variable {E F E' F' : ScBanach} {U : Set (E 0)}

/-- A map `Φ(u, h) = (φ(u), Γ(u, h))` which is sc-smooth on `[0]` and `[1]` preserves the double filtration. -/
theorem preserves_filtration_of_isScSmooth {Φ : E 0 × F 0 → E' 0 × F' 0}
    (hfst : ∀ u ∈ U, ∀ h h', (Φ (u, h)).1 = (Φ (u, h')).1)
    (h0 : IsScSmooth (E := E.prod F) (F := E'.prod F') (U ×ˢ univ) Φ)
    (h1 : IsScSmooth (E := E.prod F.shift) (F := E'.prod F'.shift) (U ×ˢ univ) (shiftFiber Φ))
    (hr : ∀ u ∈ U, ∀ h ∈ range (F.toBase 1), (Φ (u, h)).2 ∈ range (F'.toBase 1)) (m k : ℕ)
    (hk : k ≤ m + 1) (u : E 0) (hu : u ∈ U) (hum : u ∈ range (E.toBase m)) (h : F 0)
    (hh : h ∈ range (F.toBase k)) :
    (Φ (u, h)).1 ∈ range (E'.toBase m) ∧ (Φ (u, h)).2 ∈ range (F'.toBase k) := by
  have key : ∀ j, u ∈ range (E.toBase j) → ∀ h ∈ range (F.toBase j),
      (Φ (u, h)).1 ∈ range (E'.toBase j) ∧ (Φ (u, h)).2 ∈ range (F'.toBase j) := by
    rintro j ⟨a, ha⟩ _ ⟨b, rfl⟩
    have hab : (E.prod F).toBase j ((a, b) : (E.prod F) j) = (u, F.toBase j b) := by
      rw [ScBanach.prod_toBase]; exact Prod.ext ha rfl
    obtain ⟨w, hw⟩ := h0.isSc1.isSc0.mem_range j ((a, b) : (E.prod F) j) (by
      rw [ScBanach.mem_lvlSet, hab]; exact ⟨hu, mem_univ _⟩)
    rw [hab, ScBanach.prod_toBase] at hw
    exact ⟨⟨w.1, congrArg Prod.fst hw⟩, ⟨w.2, congrArg Prod.snd hw⟩⟩
  constructor
  · rw [hfst u hu h 0]
    exact (key m hum 0 ⟨0, map_zero _⟩).1
  · rcases Nat.lt_or_ge m k with hmk | hmk
    · obtain rfl : k = m + 1 := by omega
      obtain ⟨b, rfl⟩ := hh
      obtain ⟨a, ha⟩ := hum
      have hb : F.toBase 1 (F.shift.toBase m b) = F.toBase (m + 1) b :=
        (ScBanach.shiftScale_toBase F.toScScale m b).symm
      have hab : (E.prod F.shift).toBase m ((a, b) : (E.prod F.shift) m) = (u, F.shift.toBase m b) := by
        rw [ScBanach.prod_toBase]; exact Prod.ext ha rfl
      obtain ⟨w, hw⟩ := h1.isSc1.isSc0.mem_range m ((a, b) : (E.prod F.shift) m) (by
        rw [ScBanach.mem_lvlSet, hab]; exact ⟨hu, mem_univ _⟩)
      rw [hab, ScBanach.prod_toBase] at hw
      refine ⟨w.2, ?_⟩
      rw [ScBanach.shiftScale_toBase F'.toScScale m w.2]
      change F'.toBase 1 (F'.shift.toBase m w.2) = _
      rw [show F'.shift.toBase m w.2 =
        Function.invFun (F'.toBase 1) (Φ (u, F.toBase 1 (F.shift.toBase m b))).2 from
          congrArg Prod.snd hw, hb]
      exact Function.invFun_eq (hr u hu _ ⟨F.shift.toBase m b, hb⟩)
    · obtain ⟨n, rfl⟩ : ∃ n, m = k + n := ⟨m - k, by omega⟩
      obtain ⟨a, rfl⟩ := hum
      exact (key k ⟨E.inclK k n a, E.toBase_inclK k n a⟩ h hh).2

end Local

/-- A continuous linear retract of a Banachable space is Banachable. -/
theorem isBanachable_of_retract {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (hW : IsBanachable W) (i : V →L[ℝ] W) (r : W →L[ℝ] V)
    (hr : ∀ v, r (i v) = v) : IsBanachable V := by
  obtain ⟨A, _, _, _, ⟨e⟩⟩ := hW
  let i' : V →L[ℝ] A := (e : W →L[ℝ] A).comp i
  let r' : A →L[ℝ] V := r.comp (e.symm : A →L[ℝ] W)
  have hr' : ∀ v, r' (i' v) = v := fun v => by
    change r (e.symm (e (i v))) = v
    rw [e.symm_apply_apply, hr]
  let S : Submodule ℝ A := LinearMap.ker ((ContinuousLinearMap.id ℝ A - i'.comp r' : A →L[ℝ] A) : A →ₗ[ℝ] A)
  have hS : ∀ a : A, a ∈ S ↔ i' (r' a) = a := fun a => by
    change a - i' (r' a) = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  have hSc : IsClosed (S : Set A) :=
    (ContinuousLinearMap.id ℝ A - i'.comp r' : A →L[ℝ] A).isClosed_ker
  have : CompleteSpace S := hSc.completeSpace_coe
  refine ⟨S, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toFun := fun v => ⟨i' v, (hS _).2 (by rw [hr'])⟩
      map_add' := fun v w => Subtype.ext (map_add i' v w)
      map_smul' := fun a v => Subtype.ext (map_smul i' a v)
      invFun := fun a => r' a
      left_inv := hr'
      right_inv := fun a => Subtype.ext ((hS a).1 a.2)
      continuous_toFun := i'.continuous.subtype_mk _
      continuous_invFun := r'.continuous.comp continuous_subtype_val }

section Rep

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Z : Type*} [TopologicalSpace Z] {p₀ : Z → X}
  [∀ x, AddCommGroup (p₀ ⁻¹' {x})] [∀ x, Module ℝ (p₀ ⁻¹' {x})]

/-- For `p ∈ U_s ◁ F`, `R(p) = c(z)` for a point `z` over `s`. -/
theorem exists_eq_R (c : StrongBundleChart PX p₀) {s : Set X} (hs : s ⊆ c.φ.source) (hso : IsOpen s)
    {p : c.φ.model.E 0 × c.F 0} (hp : p ∈ (c.restrictBase hs hso).U ×ˢ (univ : Set (c.F 0))) :
    ∃ z, p₀ z ∈ s ∧ c z = c.R p := by
  have h1 := (c.mem_restrict_K_iff hs hso).1 (mem_image_of_mem c.R hp)
  have h2 : c.R p ∈ c.toPartialEquiv '' (p₀ ⁻¹' s) := by
    rw [c.image_preimage_eq hs (c.image_eq_restrictOpen hs hso)]
    refine ⟨h1.1, ?_, mem_univ _⟩
    have := h1.2
    rw [c.image_eq_restrictOpen hs hso] at this
    exact this.2
  exact h2

/-- A point `z` over `s` has `c(z) ∈ U_s ◁ F`, fixed by `R`. -/
theorem mem_restrictBase (c : StrongBundleChart PX p₀) {s : Set X} (hs : s ⊆ c.φ.source) (hso : IsOpen s)
    {z : Z} (hz : p₀ z ∈ s) :
    c z ∈ (c.restrictBase hs hso).U ×ˢ (univ : Set (c.F 0)) ∧ c.R (c z) = c z := by
  have hzs := c.mem_source_of_mem_base (hs hz)
  refine ⟨⟨(c.restrictBase hs hso).retract_subset ?_, mem_univ _⟩, c.R_eq_self_of_mem_K ?_⟩
  · rw [c.restrictBase_retract hs hso, c.covers z hzs]; exact ⟨_, hz, rfl⟩
  · rw [← c.image_source]; exact ⟨z, hzs, rfl⟩

/-- The local representative `c ∘ Ψ ∘ c⁻¹ ∘ R` of an idempotent strong bundle map `Ψ` over `s`. -/
def repRetraction (c : StrongBundleChart PX p₀) (Ψ : Z → Z) :
    c.φ.model.E 0 × c.F 0 → c.φ.model.E 0 × c.F 0 :=
  (c ∘ Ψ ∘ c.toPartialEquiv.symm) ∘ c.R

theorem repRetraction_apply (c : StrongBundleChart PX p₀) (Ψ : Z → Z) {p : c.φ.model.E 0 × c.F 0} {z : Z}
    (hz : z ∈ c.toPartialEquiv.source) (hzp : c z = c.R p) : repRetraction c Ψ p = c (Ψ z) := by
  change c (Ψ (c.toPartialEquiv.symm (c.R p))) = _
  rw [← hzp, c.toPartialEquiv.left_inv hz]

/-- **An idempotent strong bundle map `Ψ` over an open set `s ⊆ X` with `f(s) ⊆ s` is a strong bundle retraction in a
strong bundle chart.** -/
theorem isStrongBundleRetraction_rep (c : StrongBundleChart PX p₀) {s : Set X} (hs : s ⊆ c.φ.source)
    (hso : IsOpen s) {f : X → X} {Ψ : Z → Z} (hf : MapsTo f s s) (hcov : ∀ z, p₀ z ∈ s → p₀ (Ψ z) = f (p₀ z))
    (hlin : ∀ x ∈ s, ∃ L : p₀ ⁻¹' {x} →ₗ[ℝ] p₀ ⁻¹' {f x}, ∀ v, (L v : Z) = Ψ v)
    (hrep : IsStrongRep c c Ψ s) (hidem : ∀ z, p₀ z ∈ s → Ψ (Ψ z) = Ψ z) :
    IsStrongBundleRetraction (c.restrictBase hs hso).U (repRetraction c Ψ) := by
  have hsrc : ∀ z, p₀ z ∈ s → z ∈ c.toPartialEquiv.source := fun z hz => c.mem_source_of_mem_base (hs hz)
  have hΨs : ∀ z, p₀ z ∈ s → p₀ (Ψ z) ∈ s := fun z hz => by rw [hcov z hz]; exact hf hz
  have hR := c.isRetraction.restrict c.relOpen (c.isOpen_restrictOpen hs hso)
  have hUo := (c.restrictBase hs hso).relOpen
  have hret0 : (hR.toScRetraction hUo).retract = c.toPartialEquiv '' (p₀ ⁻¹' s) := by
    rw [hR.toScRetraction_retract hUo]
    ext k
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact exists_eq_R c hs hso hp
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := mem_restrictBase c hs hso hz
      exact ⟨_, h1, h2⟩
  have hret1 : (hR.toScRetractionOne hUo).retract = strongShiftOne (c.toPartialEquiv '' (p₀ ⁻¹' s)) := by
    rw [hR.toScRetractionOne_retract hUo, ← hret0]; rfl
  -- the point of the bundle over the retracted base point
  have hbase : ∀ u ∈ (c.restrictBase hs hso).U, ∃ x ∈ s, ∀ h, ∃ v : p₀ ⁻¹' {x}, c v = c.R (u, h) := by
    intro u hu
    obtain ⟨z, hz, hzu⟩ := exists_eq_R c hs hso (p := (u, 0)) ⟨hu, mem_univ _⟩
    refine ⟨p₀ z, hz, fun h => ?_⟩
    obtain ⟨z', hz', hzh⟩ := exists_eq_R c hs hso (p := (u, h)) ⟨hu, mem_univ _⟩
    refine ⟨⟨z', ?_⟩, hzh⟩
    refine c.φ.toPartialEquiv.injOn (hs hz') (hs hz) ?_
    rw [← c.covers _ (hsrc _ hz'), ← c.covers _ (hsrc _ hz), hzu, hzh]
    exact hR.fst_independent u hu h 0
  have hfst : ∀ u ∈ (c.restrictBase hs hso).U, ∀ h h',
      (repRetraction c Ψ (u, h)).1 = (repRetraction c Ψ (u, h')).1 := by
    intro u hu h h'
    obtain ⟨x, hx, hv⟩ := hbase u hu
    have key : ∀ h, (repRetraction c Ψ (u, h)).1 = c.φ (f x) := fun h => by
      obtain ⟨v, hvh⟩ := hv h
      have hvs : p₀ v ∈ s := by rw [show p₀ v = x from v.2]; exact hx
      rw [repRetraction_apply c Ψ (hsrc _ hvs) hvh, c.covers _ (hsrc _ (hΨs _ hvs)), hcov _ hvs,
        show p₀ v = x from v.2]
    rw [key, key]
  have hzero : IsScSmooth (E := c.φ.model.E.prod c.F) (F := c.φ.model.E.prod c.F)
      ((c.restrictBase hs hso).U ×ˢ univ) (repRetraction c Ψ) :=
    hrep.zero.comp_isScSmooth (hR.toScRetraction hUo) hret0
  have hrange : ∀ u ∈ (c.restrictBase hs hso).U, ∀ h ∈ range (c.F.toBase 1),
      (repRetraction c Ψ (u, h)).2 ∈ range (c.F.toBase 1) := by
    rintro u hu _ ⟨h, rfl⟩
    obtain ⟨z, hz, hzu⟩ := exists_eq_R c hs hso (p := (u, c.F.toBase 1 h)) ⟨hu, mem_univ _⟩
    rw [repRetraction_apply c Ψ (hsrc _ hz) hzu]
    refine hrep.range z hz ?_
    rw [hzu]; exact hR.snd_mem_range (p := (u, h)) hu
  have hone : IsScSmooth (E := c.φ.model.E.prod c.F.shift) (F := c.φ.model.E.prod c.F.shift)
      ((c.restrictBase hs hso).U ×ˢ univ) (shiftFiber (repRetraction c Ψ)) := by
    refine IsScSmooth.congr (hUo.prod_univ c.F.shift).isScDomain (fun p hp => ?_)
      (hrep.one.comp_isScSmooth (hR.toScRetractionOne hUo) hret1)
    change ((c (Ψ (c.toPartialEquiv.symm ((shiftFiber c.R p).1, c.F.toBase 1 (shiftFiber c.R p).2)))).1,
      Function.invFun (c.F.toBase 1)
        (c (Ψ (c.toPartialEquiv.symm ((shiftFiber c.R p).1, c.F.toBase 1 (shiftFiber c.R p).2)))).2) = _
    rw [hR.toBase_shiftFiber_snd hp.1]
    rfl
  refine ⟨⟨?_, hfst, ?_, preserves_filtration_of_isScSmooth hfst hzero hone hrange, hzero, hone⟩, ?_⟩
  · intro p hp
    obtain ⟨z, hz, hzp⟩ := exists_eq_R c hs hso hp
    rw [repRetraction_apply c Ψ (hsrc _ hz) hzp]
    exact (mem_restrictBase c hs hso (hΨs z hz)).1
  · intro u hu
    obtain ⟨x, hx, hv⟩ := hbase u hu
    choose v hv using hv
    obtain ⟨L, hL⟩ := hlin x hx
    have hvs : ∀ w : p₀ ⁻¹' {x}, p₀ w ∈ s := fun w => by rw [show p₀ w = x from w.2]; exact hx
    have hval : ∀ h, (repRetraction c Ψ (u, h)).2 = (c (L (v h))).2 := fun h => by
      rw [repRetraction_apply c Ψ (hsrc _ (hvs _)) (hv h), hL]
    have hlc := c.fiber_linear x (hs hx)
    have hlc' := c.fiber_linear (f x) (hs (hf hx))
    have hlR := hR.fiber_linear u hu
    have hinj : ∀ w w' : p₀ ⁻¹' {x}, (c w).2 = (c w').2 → w = w' := fun w w' h => by
      refine Subtype.ext (c.toPartialEquiv.injOn (hsrc _ (hvs w)) (hsrc _ (hvs w')) (Prod.ext ?_ h))
      rw [c.covers _ (hsrc _ (hvs w)), c.covers _ (hsrc _ (hvs w')), show p₀ w = x from w.2,
        show p₀ w' = x from w'.2]
    refine ⟨fun h h' => ?_, fun a h => ?_⟩
    · have h1 : v (h + h') = v h + v h' := hinj _ _ (by
        rw [hlc.map_add, hv, hv, hv]; exact hlR.map_add h h')
      rw [hval, hval, hval, h1, map_add]; exact hlc'.map_add _ _
    · have h1 : v (a • h) = a • v h := hinj _ _ (by
        rw [hlc.map_smul, hv, hv]; exact hlR.map_smul a h)
      rw [hval, hval, h1, map_smul]; exact hlc'.map_smul _ _
  · intro p hp
    obtain ⟨z, hz, hzp⟩ := exists_eq_R c hs hso hp
    rw [repRetraction_apply c Ψ (hsrc _ hz) hzp,
      repRetraction_apply c Ψ (hsrc _ (hΨs z hz)) (mem_restrictBase c hs hso (hΨs z hz)).2.symm, hidem z hz]

end Rep

/-! ### Definition 5.8 -/

section Def

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {p₀ : Z → X}
  [∀ x, AddCommGroup (p₀ ⁻¹' {x})] [∀ x, Module ℝ (p₀ ⁻¹' {x})]
  {Y : Type*} [TopologicalSpace Y] {E : Type*} [TopologicalSpace E]

/-- **Local sections of an SB-imprinting** (**Definition 5.8**, *Notes I*): sections `H` of `π` on the open set `V ⊆ Y`
and `H♯` of `Π` on `q⁻¹(V)`, such that `H♯ ∘ Π` is a strong bundle map over `π⁻¹(V)` covering `H ∘ π`.  Only the
values of `H` on `V` and of `H♯` on `q⁻¹(V)` matter. -/
structure IsSBCoretraction (B₀ : StrongBundle PX p₀) (q : E → Y) (π : X → Y) (Pi : Z → E) (V : Set Y)
    (H : Y → X) (Hs : E → Z) : Prop where
  isOpen : IsOpen V
  right_inv : ∀ y ∈ V, π (H y) = y
  right_inv' : ∀ e, q e ∈ V → Pi (Hs e) = e
  isStrongBundleMapOn : IsStrongBundleMapOn B₀ B₀ (H ∘ π) (Hs ∘ Pi) (π ⁻¹' V)

/-- **Definition 5.8** (*Notes I*): `(Π, π)` is an **SB-imprinting** onto `q : E → Y`: `π` and `Π` are quotient maps, `E`
is metrizable, `Π` maps the fibre over `x` linearly to the fibre over `π(x)`, and there are local sections `(H♯, H)`
with `H♯ ∘ Π` a strong bundle map. -/
structure IsSBImprinting (B₀ : StrongBundle PX p₀) (q : E → Y) [∀ y, AddCommGroup (q ⁻¹' {y})]
    [∀ y, Module ℝ (q ⁻¹' {y})] (π : X → Y) (Pi : Z → E) : Prop where
  isQuotientMap : IsQuotientMap π
  isQuotientMap' : IsQuotientMap Pi
  metrizable : TopologicalSpace.MetrizableSpace E
  fiber_linear : ∀ x, ∃ L : p₀ ⁻¹' {x} →ₗ[ℝ] q ⁻¹' {π x}, ∀ v, (L v : E) = Pi v
  exists_coretraction : ∀ y : Y, ∃ (V : Set Y) (H : Y → X) (Hs : E → Z), y ∈ V ∧
    IsSBCoretraction B₀ q π Pi V H Hs

variable {B₀ : StrongBundle PX p₀} {q : E → Y} [∀ y, AddCommGroup (q ⁻¹' {y})]
  [∀ y, Module ℝ (q ⁻¹' {y})] {π : X → Y} {Pi : Z → E} {V V' : Set Y} {H H' : Y → X} {Hs Hs' : E → Z}

omit [TopologicalSpace E] [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] in
/-- The section of the base is a section as in Definition 3.1. -/
theorem IsSBCoretraction.isCoretraction (h : IsSBCoretraction B₀ q π Pi V H Hs) : IsCoretraction PX π V H :=
  ⟨h.isOpen, h.right_inv, h.isStrongBundleMapOn.isScSmoothOn_base⟩

theorem IsSBImprinting.covers (h : IsSBImprinting B₀ q π Pi) (z : Z) : q (Pi z) = π (p₀ z) := by
  obtain ⟨L, hL⟩ := h.fiber_linear (p₀ z)
  rw [← hL ⟨z, rfl⟩]; exact (L ⟨z, rfl⟩).2

/-- `q : E → Y` is continuous. -/
theorem IsSBImprinting.continuous_proj (h : IsSBImprinting B₀ q π Pi) : Continuous q := by
  refine h.isQuotientMap'.continuous_iff.2 ?_
  rw [show q ∘ Pi = π ∘ p₀ from funext h.covers]
  exact h.isQuotientMap.continuous.comp B₀.continuous

theorem IsSBImprinting.surjective_proj (h : IsSBImprinting B₀ q π Pi) : Surjective q := by
  have h1 : Surjective (q ∘ Pi) := by
    rw [show q ∘ Pi = π ∘ p₀ from funext h.covers]
    exact h.isQuotientMap.surjective.comp B₀.surjective
  exact h1.of_comp

/-- `H♯` covers `H`. -/
theorem IsSBImprinting.covers_section (h : IsSBImprinting B₀ q π Pi)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) {e : E} (he : q e ∈ V) : p₀ (Hs e) = H (q e) := by
  obtain ⟨z, rfl⟩ := h.isQuotientMap'.surjective e
  have := hH.isStrongBundleMapOn.covers (y := z) (by rw [mem_preimage, ← h.covers]; exact he)
  rw [h.covers]; exact this

/-- `H♯` is linear on the fibres. -/
theorem IsSBImprinting.fiber_linear_section (h : IsSBImprinting B₀ q π Pi)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) {y : Y} (hy : y ∈ V) :
    ∃ L : q ⁻¹' {y} →ₗ[ℝ] p₀ ⁻¹' {H y}, ∀ v, (L v : Z) = Hs v := by
  have hqV : ∀ v : q ⁻¹' {y}, q v ∈ V := fun v => by rw [show q v = y from v.2]; exact hy
  let g : q ⁻¹' {y} → p₀ ⁻¹' {H y} := fun v => ⟨Hs v, by
    rw [mem_preimage, h.covers_section hH (hqV v), show q v = y from v.2]; rfl⟩
  obtain ⟨M, hM⟩ := h.fiber_linear (H y)
  obtain ⟨N, hN⟩ := hH.isStrongBundleMapOn.fiber_linear (H y) (by
    rw [mem_preimage, hH.right_inv y hy]; exact hy)
  -- `Π(H♯ v) = v` and `H♯(Π w)` is linear in `w`
  have hπy := hH.right_inv y hy
  obtain ⟨M', hM'⟩ : ∃ M' : p₀ ⁻¹' {H y} →ₗ[ℝ] q ⁻¹' {y}, ∀ v, (M' v : E) = Pi v :=
    exists_linear_congr hπy (fun _ _ => rfl) ⟨M, hM⟩
  obtain ⟨N', hN'⟩ : ∃ N' : p₀ ⁻¹' {H y} →ₗ[ℝ] p₀ ⁻¹' {H y}, ∀ v, (N' v : Z) = Hs (Pi v) :=
    exists_linear_congr (congrArg H hπy) (fun _ _ => rfl) ⟨N, hN⟩
  have h1 : ∀ v, M' (g v) = v := fun v => Subtype.ext (by
    rw [hM']; exact hH.right_inv' v (hqV v))
  have h2 : ∀ w, g (M' w) = N' w := fun w => Subtype.ext (by
    rw [hN']; change Hs (M' w : E) = _; rw [hM'])
  have h3 : ∀ v, N' (g v) = g v := fun v => by rw [← h2, h1]
  refine ⟨{ toFun := g, map_add' := fun v w => ?_, map_smul' := fun a v => ?_ }, fun _ => rfl⟩
  · conv_lhs => rw [← h1 v, ← h1 w, ← map_add, h2, map_add, h3, h3]
  · conv_lhs => rw [← h1 v, ← map_smul, h2, map_smul, h3]
    rfl

omit [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] in
/-- `H♯` is continuous. -/
theorem IsSBCoretraction.continuousOn_section (hH : IsSBCoretraction B₀ q π Pi V H Hs) (hq : Continuous q)
    (hPi : IsQuotientMap Pi) (hcov : ∀ z, q (Pi z) = π (p₀ z)) : ContinuousOn Hs (q ⁻¹' V) := by
  refine (hPi.continuousOn_isOpen_iff (hH.isOpen.preimage hq)).2 ?_
  refine hH.isStrongBundleMapOn.isScSmoothOn.continuousOn.mono fun z hz => ?_
  change π (p₀ z) ∈ V
  rw [← hcov]; exact hz

/-- `Y` is metrizable: the zero section `Y → E` is an embedding. -/
theorem IsSBImprinting.metrizableSpace_base (h : IsSBImprinting B₀ q π Pi) :
    TopologicalSpace.MetrizableSpace Y := by
  have := h.metrizable
  have hz : (fiberZero q) ∘ π = Pi ∘ fiberZero p₀ := funext fun x => by
    obtain ⟨L, hL⟩ := h.fiber_linear x
    change ((0 : q ⁻¹' {π x}) : E) = Pi ((0 : p₀ ⁻¹' {x}) : Z)
    rw [← hL, map_zero]
  have hc : Continuous (fiberZero q) := by
    refine h.isQuotientMap.continuous_iff.2 ?_
    rw [hz]
    exact h.isQuotientMap'.continuous.comp (continuousOn_univ.1 (isScSmoothMap_fiberZero B₀).continuousOn)
  have hemb : IsEmbedding (fiberZero q) :=
    IsEmbedding.of_leftInverse (f := q) (proj_fiberZero q) h.continuous_proj hc
  exact hemb.metrizableSpace

/-- **Exercise 15, Theorem 5.9 (1)** (*Notes I*): the base map `π` of an SB-imprinting is an imprinting. -/
theorem IsSBImprinting.isImprinting (h : IsSBImprinting B₀ q π Pi) : IsImprinting PX π where
  isQuotientMap := h.isQuotientMap
  metrizable := h.metrizableSpace_base
  exists_coretraction y := by
    obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction y
    exact ⟨V, H, hy, hH.isCoretraction⟩

/-- The fibres of `q` are Banachable: `H♯` identifies them with complemented subspaces of fibres of `p₀`. -/
theorem IsSBImprinting.isBanachable_fiber (h : IsSBImprinting B₀ q π Pi) (y : Y) : IsBanachable (q ⁻¹' {y}) := by
  obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction y
  obtain ⟨L, hL⟩ := h.fiber_linear_section hH hy
  obtain ⟨M, hM⟩ : ∃ M : p₀ ⁻¹' {H y} →ₗ[ℝ] q ⁻¹' {y}, ∀ v, (M v : E) = Pi v :=
    exists_linear_congr (hH.right_inv y hy) (fun _ _ => rfl) (h.fiber_linear (H y))
  have hqV : ∀ v : q ⁻¹' {y}, q v ∈ V := fun v => by rw [show q v = y from v.2]; exact hy
  have hLc : Continuous L := by
    refine continuous_induced_rng.2 ?_
    refine ((hH.continuousOn_section h.continuous_proj h.isQuotientMap' h.covers).comp_continuous
      continuous_subtype_val hqV).congr fun v => (hL v).symm
  have hMc : Continuous M := by
    refine continuous_induced_rng.2 ?_
    exact (h.isQuotientMap'.continuous.comp continuous_subtype_val).congr fun v => (hM v).symm
  refine isBanachable_of_retract (B₀.banachable (H y)) ⟨L, hLc⟩ ⟨M, hMc⟩ fun v => Subtype.ext ?_
  change (M (L v) : E) = v
  rw [hM, hL]; exact hH.right_inv' v (hqV v)

/-! ### The strong bundle charts of `E` -/

/-- The open set `s = {x ∈ dom φ | π(x) ∈ V, H(π(x)) ∈ dom φ}` of the base of the chart `c`. -/
def sbDomain (c : StrongBundleChart PX p₀) (π : X → Y) (V : Set Y) (H : Y → X) : Set X :=
  (π ⁻¹' V ∩ c.φ.source) ∩ (H ∘ π) ⁻¹' c.φ.source

omit [T2Space Z] [ParacompactSpace Z] [TopologicalSpace Y] in
theorem sbDomain_subset (c : StrongBundleChart PX p₀) : sbDomain c π V H ⊆ c.φ.source := fun _ hx => hx.1.2

omit [TopologicalSpace E] [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] in
/-- `H'(π(x)) ∈ dom φ'` is an open condition on `x ∈ dom φ ∩ π⁻¹(V')`. -/
theorem IsSBCoretraction.isOpen_dom (hH : IsSBCoretraction B₀ q π Pi V H Hs) (φ φ' : MChart X) :
    IsOpen ((π ⁻¹' V ∩ φ.source) ∩ (H ∘ π) ⁻¹' φ'.source) :=
  (hH.isCoretraction.isScSmoothOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hH.isStrongBundleMapOn.isOpen.inter φ.isOpen_source) φ'.isOpen_source

omit [TopologicalSpace E] [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] in
/-- The representative of `H♯ ∘ Π` in two charts. -/
theorem IsSBCoretraction.isStrongRep (hH : IsSBCoretraction B₀ q π Pi V H Hs) {c c' : StrongBundleChart PX p₀}
    (hc : c ∈ B₀.atlas.charts) (hc' : c' ∈ B₀.atlas.charts) :
    IsStrongRep c c' (Hs ∘ Pi) ((π ⁻¹' V ∩ c.φ.source) ∩ (H ∘ π) ⁻¹' c'.φ.source) :=
  hH.isStrongBundleMapOn.isStrongRep hc hc' (hH.isOpen_dom c.φ c'.φ) (fun _ hx => hx.1.2)
    (fun _ hx => hx.1.1) fun _ hx => hx.2

omit [TopologicalSpace E] [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] in
theorem IsSBCoretraction.mapsTo_sbDomain (hH : IsSBCoretraction B₀ q π Pi V H Hs) (c : StrongBundleChart PX p₀) :
    MapsTo (H ∘ π) (sbDomain c π V H) (sbDomain c π V H) := by
  rintro x ⟨⟨hxV, hxs⟩, hxH⟩
  have h1 : π (H (π x)) = π x := hH.right_inv _ hxV
  refine ⟨⟨?_, hxH⟩, ?_⟩
  · change π (H (π x)) ∈ V; rw [h1]; exact hxV
  · change H (π (H (π x))) ∈ c.φ.source; rw [h1]; exact hxH

/-- The retraction `c ∘ (H♯ ∘ Π) ∘ c⁻¹ ∘ R` is a strong bundle retraction. -/
theorem IsSBImprinting.isStrongBundleRetraction (h : IsSBImprinting B₀ q π Pi)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) {c : StrongBundleChart PX p₀} (hc : c ∈ B₀.atlas.charts) :
    IsStrongBundleRetraction (c.restrictBase (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ)).U
      (repRetraction c (Hs ∘ Pi)) :=
  isStrongBundleRetraction_rep (s := sbDomain c π V H) (f := H ∘ π) c (sbDomain_subset c)
    (hH.isOpen_dom c.φ c.φ) (hH.mapsTo_sbDomain c)
    (fun z (hz : p₀ z ∈ sbDomain c π V H) => hH.isStrongBundleMapOn.covers hz.1.1)
    (fun x (hx : x ∈ sbDomain c π V H) => hH.isStrongBundleMapOn.fiber_linear x hx.1.1) (hH.isStrongRep hc hc)
    fun z (hz : p₀ z ∈ sbDomain c π V H) =>
      congrArg Hs (hH.right_inv' (Pi z) (by rw [h.covers]; exact hz.1.1))

/-- Over `{y ∈ V | H(y) ∈ dom φ}`, `H♯` takes values over the open set `s`. -/
theorem IsSBImprinting.section_mem_sbDomain (h : IsSBImprinting B₀ q π Pi)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) (c : StrongBundleChart PX p₀) {e : E}
    (he : q e ∈ V ∩ H ⁻¹' c.φ.source) : p₀ (Hs e) ∈ sbDomain c π V H := by
  have h1 : π (p₀ (Hs e)) = q e := by rw [← h.covers, hH.right_inv' e he.1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_preimage, h1]; exact he.1
  · rw [h.covers_section hH he.1]; exact he.2
  · change H (π (p₀ (Hs e))) ∈ c.φ.source; rw [h1]; exact he.2

variable [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}

/-- **The strong bundle chart `c ∘ H♯` of `E`** over `{y ∈ V | H(y) ∈ dom φ}`, with the inverse `Π ∘ c⁻¹`; it covers the
chart `φ ∘ H` of `Y`. -/
def IsSBImprinting.chart (h : IsSBImprinting B₀ q π Pi) (hQ : IsImprintedStructure PX π Q)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) {c : StrongBundleChart PX p₀} (hc : c ∈ B₀.atlas.charts) :
    StrongBundleChart Q q where
  φ := hH.isCoretraction.chart h.isQuotientMap c.isChart
  isChart := (isChart_congr (hQ.isImprinting.isImprintedStructure.atlas_equiv hQ) _).1
    (hQ.isImprinting.isChart_chart hH.isCoretraction c.isChart)
  F := c.F
  U := (c.restrictBase (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ)).U
  R := repRetraction c (Hs ∘ Pi)
  relOpen := (c.restrictBase (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ)).relOpen
  isRetraction := h.isStrongBundleRetraction hH hc
  base_retract := by
    have hs := sbDomain_subset (V := V) (H := H) (π := π) c
    have hso := hH.isOpen_dom c.φ c.φ
    change (fun u => (repRetraction c (Hs ∘ Pi) (u, 0)).1) '' (c.restrictBase hs hso).U =
      c.φ '' (H '' (V ∩ H ⁻¹' c.φ.source))
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz, hzu⟩ := exists_eq_R c hs hso (p := (u, 0)) ⟨hu, mem_univ _⟩
      have hcov := hH.isStrongBundleMapOn.covers (y := z) hz.1.1
      refine ⟨H (π (p₀ z)), ⟨_, ⟨hz.1.1, hz.2⟩, rfl⟩, ?_⟩
      dsimp only
      rw [repRetraction_apply c _ (c.mem_source_of_mem_base (hs hz)) hzu,
        c.covers _ (c.mem_source_of_mem_base (by rw [hcov]; exact hz.2)), hcov]
      rfl
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hπ := hH.right_inv y hy.1
      have hzs : p₀ (fiberZero p₀ (H y)) ∈ sbDomain c π V H := by
        rw [proj_fiberZero p₀]
        refine ⟨⟨?_, hy.2⟩, ?_⟩
        · rw [mem_preimage, hπ]; exact hy.1
        · change H (π (H y)) ∈ c.φ.source; rw [hπ]; exact hy.2
      obtain ⟨h1, h2⟩ := mem_restrictBase c hs hso hzs
      have hcov := hH.isStrongBundleMapOn.covers (y := fiberZero p₀ (H y)) hzs.1.1
      refine ⟨(c (fiberZero p₀ (H y))).1, h1.1, ?_⟩
      have h3 := (h.isStrongBundleRetraction hH hc).fst_independent _ h1.1 0 (c (fiberZero p₀ (H y))).2
      dsimp only
      rw [h3, Prod.mk.eta, repRetraction_apply c _ (c.mem_source_of_mem_base (hs hzs)) h2.symm,
        c.covers _ (c.mem_source_of_mem_base (by rw [hcov]; exact hzs.2)), hcov]
      simp only [Function.comp_apply]
      rw [proj_fiberZero p₀, hπ]
  toPartialEquiv :=
    { toFun := fun e => c (Hs e)
      invFun := fun k => Pi (c.toPartialEquiv.symm k)
      source := q ⁻¹' (V ∩ H ⁻¹' c.φ.source)
      target := repRetraction c (Hs ∘ Pi) ''
        ((c.restrictBase (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ)).U ×ˢ univ)
      map_source' := fun e he => by
        have hz := h.section_mem_sbDomain hH c he
        obtain ⟨h1, h2⟩ := mem_restrictBase c (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ) hz
        refine ⟨_, h1, ?_⟩
        rw [repRetraction_apply c _ (c.mem_source_of_mem_base (sbDomain_subset c hz)) h2.symm]
        exact congrArg (fun e => c (Hs e)) (hH.right_inv' e he.1)
      map_target' := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, hz, hzp⟩ := exists_eq_R c (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ) hp
        have hzV : q (Pi z) ∈ V := by rw [h.covers]; exact hz.1.1
        rw [repRetraction_apply c _ (c.mem_source_of_mem_base (sbDomain_subset c hz)) hzp]
        simp only [Function.comp_apply]
        rw [c.toPartialEquiv.left_inv (c.mem_source_of_mem_base (by
          rw [h.covers_section hH hzV, h.covers]; exact hz.2)), hH.right_inv' _ hzV]
        exact ⟨hzV, by rw [h.covers]; exact hz.2⟩
      left_inv' := fun e he => by
        rw [c.toPartialEquiv.left_inv (c.mem_source_of_mem_base
          (sbDomain_subset c (h.section_mem_sbDomain hH c he))), hH.right_inv' e he.1]
      right_inv' := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, hz, hzp⟩ := exists_eq_R c (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ) hp
        have hzV : q (Pi z) ∈ V := by rw [h.covers]; exact hz.1.1
        rw [repRetraction_apply c _ (c.mem_source_of_mem_base (sbDomain_subset c hz)) hzp]
        simp only [Function.comp_apply]
        rw [c.toPartialEquiv.left_inv (c.mem_source_of_mem_base (by
          rw [h.covers_section hH hzV, h.covers]; exact hz.2)), hH.right_inv' _ hzV] }
  source_eq := rfl
  target_eq := rfl
  continuousOn_toFun := c.continuousOn_toFun.comp
    ((hH.continuousOn_section h.continuous_proj h.isQuotientMap' h.covers).mono fun _ he => he.1)
    fun _ he => c.mem_source_of_mem_base (sbDomain_subset c (h.section_mem_sbDomain hH c he))
  continuousOn_invFun := by
    refine h.isQuotientMap'.continuous.comp_continuousOn (c.continuousOn_invFun.mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hzp⟩ := exists_eq_R c (sbDomain_subset c) (hH.isOpen_dom c.φ c.φ) hp
    rw [repRetraction_apply c _ (c.mem_source_of_mem_base (sbDomain_subset c hz)) hzp]
    exact c.toPartialEquiv.map_source (c.mem_source_of_mem_base (by
      rw [hH.isStrongBundleMapOn.covers hz.1.1]; exact hz.2))
  covers e he := by
    change (c (Hs e)).1 = c.φ (H (q e))
    rw [c.covers _ (c.mem_source_of_mem_base (sbDomain_subset c (h.section_mem_sbDomain hH c he))),
      h.covers_section hH he.1]
  fiber_linear y hy := by
    obtain ⟨L, hL⟩ := h.fiber_linear_section hH hy.1
    have hl := c.fiber_linear (H y) hy.2
    refine ⟨fun v w => ?_, fun a v => ?_⟩
    · change (c (Hs (v + w : q ⁻¹' {y}))).2 = (c (Hs v)).2 + (c (Hs w)).2
      rw [← hL, ← hL, ← hL, map_add]; exact hl.map_add _ _
    · change (c (Hs (a • v : q ⁻¹' {y}))).2 = a • (c (Hs v)).2
      rw [← hL, ← hL, map_smul]; exact hl.map_smul _ _

/-- In the charts, `c' ∘ (H'♯ ∘ Π) ∘ c⁻¹` represents the transition map. -/
theorem IsSBImprinting.chart_compatible (h : IsSBImprinting B₀ q π Pi) (hQ : IsImprintedStructure PX π Q)
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) (hH' : IsSBCoretraction B₀ q π Pi V' H' Hs')
    {c c' : StrongBundleChart PX p₀} (hc : c ∈ B₀.atlas.charts) (hc' : c' ∈ B₀.atlas.charts) :
    (h.chart hQ hH hc).Compatible (h.chart hQ hH' hc') := by
  have key : ∀ {V V' : Set Y} {H H' : Y → X} {Hs Hs' : E → Z} (hH : IsSBCoretraction B₀ q π Pi V H Hs)
      (hH' : IsSBCoretraction B₀ q π Pi V' H' Hs') {c c' : StrongBundleChart PX p₀}
      (hc : c ∈ B₀.atlas.charts) (hc' : c' ∈ B₀.atlas.charts),
      IsScSmoothRetractMap (c.φ.model.E.prod c.F) (c.φ.model.C ×ˢ univ)
        ((h.chart hQ hH hc).overlap (h.chart hQ hH' hc')) (c'.φ.model.E.prod c'.F) (c'.φ.model.C ×ˢ univ)
        ((h.chart hQ hH' hc').overlap (h.chart hQ hH hc))
        ((h.chart hQ hH hc).transition (h.chart hQ hH' hc')) ∧
      IsScSmoothRetractMap (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ)
        (strongShiftOne ((h.chart hQ hH hc).overlap (h.chart hQ hH' hc'))) (c'.φ.model.E.prod c'.F.shift)
        (c'.φ.model.C ×ˢ univ) (strongShiftOne ((h.chart hQ hH' hc').overlap (h.chart hQ hH hc)))
        (shiftFiber ((h.chart hQ hH hc).transition (h.chart hQ hH' hc'))) ∧
      (∀ x ∈ (h.chart hQ hH hc).overlap (h.chart hQ hH' hc'), x.2 ∈ range (c.F.toBase 1) →
        ((h.chart hQ hH hc).transition (h.chart hQ hH' hc') x).2 ∈ range (c'.F.toBase 1)) := by
    intro V V' H H' Hs Hs' hH hH' c c' hc hc'
    have hrep := hH'.isStrongRep hc hc'
    have hto := hH'.isOpen_dom c.φ c'.φ
    -- the points `H♯(e)` of the overlap lie over the domain of the representative
    have hmem : ∀ e, q e ∈ V ∩ H ⁻¹' c.φ.source → q e ∈ V' ∩ H' ⁻¹' c'.φ.source →
        p₀ (Hs e) ∈ (π ⁻¹' V' ∩ c.φ.source) ∩ (H' ∘ π) ⁻¹' c'.φ.source := by
      intro e he he'
      have h1 : π (p₀ (Hs e)) = q e := by rw [← h.covers, hH.right_inv' e he.1]
      refine ⟨⟨?_, (h.section_mem_sbDomain hH c he).1.2⟩, ?_⟩
      · rw [mem_preimage, h1]; exact he'.1
      · change H' (π (p₀ (Hs e))) ∈ c'.φ.source; rw [h1]; exact he'.2
    have hsub : (h.chart hQ hH hc).overlap (h.chart hQ hH' hc') ⊆ c.toPartialEquiv ''
        (p₀ ⁻¹' ((π ⁻¹' V' ∩ c.φ.source) ∩ (H' ∘ π) ⁻¹' c'.φ.source)) := by
      rintro _ ⟨e, ⟨he, he'⟩, rfl⟩
      exact ⟨Hs e, hmem e he he', rfl⟩
    have h5 : ∀ x ∈ (h.chart hQ hH hc).overlap (h.chart hQ hH' hc'), x.2 ∈ range (c.F.toBase 1) →
        ((h.chart hQ hH hc).transition (h.chart hQ hH' hc') x).2 ∈ range (c'.F.toBase 1) := by
      rintro _ ⟨e, ⟨he, he'⟩, rfl⟩ hx
      rw [(h.chart hQ hH hc).transition_apply (h.chart hQ hH' hc') he]
      have := hrep.range (Hs e) (hmem e he he') hx
      simp only [Function.comp_apply] at this
      rw [hH.right_inv' e he.1] at this
      exact this
    exact ⟨((hrep.zero.mono_source (c.isScRetract_image_preimage (fun _ hx => hx.1.2) hto) hsub).mono_target
        ((h.chart hQ hH hc).transition_mapsTo (h.chart hQ hH' hc'))).congr fun _ _ => rfl,
      ((hrep.one.mono_source (c.isScRetract_one_image_preimage (fun _ hx => hx.1.2) hto)
        (strongShiftOne_mono hsub)).mono_target
          ((h.chart hQ hH hc).shiftFiber_transition_mapsTo (h.chart hQ hH' hc') h5)).congr fun _ _ => rfl, h5⟩
  obtain ⟨k1, k3, k5⟩ := key hH hH' hc hc'
  obtain ⟨k2, k4, k6⟩ := key hH' hH hc' hc
  exact ⟨k1, k2, k3, k4, k5, k6⟩

/-- The strong bundle atlas of `q : E → Y`: all charts `c ∘ H♯`. -/
def IsSBImprinting.atlas (h : IsSBImprinting B₀ q π Pi) (hQ : IsImprintedStructure PX π Q) :
    StrongBundleAtlas Q q where
  charts := {χ | ∃ (V : Set Y) (H : Y → X) (Hs : E → Z) (hH : IsSBCoretraction B₀ q π Pi V H Hs)
    (c : StrongBundleChart PX p₀) (hc : c ∈ B₀.atlas.charts), χ = h.chart hQ hH hc}
  compatible := by
    rintro _ ⟨V, H, Hs, hH, c, hc, rfl⟩ _ ⟨V', H', Hs', hH', c', hc', rfl⟩
    exact h.chart_compatible hQ hH hH' hc hc'
  cover e := by
    obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction (q e)
    obtain ⟨c, hc, hyc⟩ := B₀.atlas.cover (Hs e)
    refine ⟨_, ⟨V, H, Hs, hH, c, hc, rfl⟩, hy, ?_⟩
    rw [mem_preimage, ← h.covers_section hH hy]; exact c.mem_base_of_mem_source hyc

variable [T2Space E] [ParacompactSpace E]

/-- **The strong bundle structure imprinted on `q : E → Y`** (**Theorem 5.9**, *Notes I*), over an M-polyfold structure
`Q` on `Y` imprinted by `π`. -/
def IsSBImprinting.toStrongBundle (h : IsSBImprinting B₀ q π Pi) (hQ : IsImprintedStructure PX π Q) :
    StrongBundle Q q where
  continuous := h.continuous_proj
  surjective := h.surjective_proj
  banachable := h.isBanachable_fiber
  atlas := h.atlas hQ

/-- **Theorem 5.9 (2)** (*Notes I*): `Π` is a strong bundle map covering `π`. -/
theorem IsSBImprinting.isStrongBundleMapOn (h : IsSBImprinting B₀ q π Pi) (hQ : IsImprintedStructure PX π Q) :
    IsStrongBundleMapOn B₀ (h.toStrongBundle hQ) π Pi univ := by
  refine isStrongBundleMapOn_of_rep isOpen_univ (fun x _ => h.fiber_linear x) fun x _ => ?_
  obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction (π x)
  obtain ⟨z, rfl⟩ := B₀.surjective x
  obtain ⟨c, hc, hzc⟩ := B₀.atlas.cover z
  obtain ⟨c', hc', hzc'⟩ := B₀.atlas.cover (Hs (Pi z))
  have hrep := hH.isStrongRep hc hc'
  -- `(c' ∘ H♯) ∘ Π ∘ c⁻¹` is the representative of `H♯ ∘ Π`
  have hsrc : ∀ z', p₀ z' ∈ (π ⁻¹' V ∩ c.φ.source) ∩ (H ∘ π) ⁻¹' c'.φ.source →
      Pi z' ∈ (h.chart hQ hH hc').toPartialEquiv.source := fun z' hz' =>
    ⟨by rw [h.covers]; exact hz'.1.1, by rw [h.covers]; exact hz'.2⟩
  refine ⟨c, hc, h.chart hQ hH hc', ⟨V, H, Hs, hH, c', hc', rfl⟩, _, hH.isOpen_dom c.φ c'.φ,
    ⟨⟨hy, c.mem_base_of_mem_source hzc⟩, ?_⟩, fun _ hx => hx.1.2, subset_univ _,
    fun x hx => ⟨hx.1.1, hx.2⟩, ?_, ?_, fun z' hz' hr => hrep.range z' hz' hr⟩
  · change H (π (p₀ z)) ∈ c'.φ.source
    rw [← h.covers, ← h.covers_section hH (by rw [h.covers]; exact hy)]
    exact c'.mem_base_of_mem_source hzc'
  · refine (hrep.zero.mono_target ?_).congr fun _ _ => rfl
    rintro _ ⟨z', hz', rfl⟩
    rw [← StrongBundleChart.image_source]
    refine ⟨Pi z', hsrc z' hz', ?_⟩
    change c' (Hs (Pi z')) = c' (Hs (Pi (c.toPartialEquiv.symm (c z'))))
    rw [c.toPartialEquiv.left_inv (c.mem_source_of_mem_base hz'.1.2)]
  · refine (hrep.one.mono_target ?_).congr fun _ _ => rfl
    rintro p ⟨z', hz', hzp⟩
    have hz's := c.mem_source_of_mem_base hz'.1.2
    have hr := hrep.range z' hz' (by rw [hzp]; exact ⟨p.2, rfl⟩)
    rw [shiftFiber_rep c c' (Hs ∘ Pi) hz's hzp]
    change ((c' ((Hs ∘ Pi) z')).1, c'.F.toBase 1 (Function.invFun (c'.F.toBase 1) (c' ((Hs ∘ Pi) z')).2)) ∈
      (h.chart hQ hH hc').K
    rw [Function.invFun_eq hr, ← StrongBundleChart.image_source]
    exact ⟨Pi z', hsrc z' hz', rfl⟩

/-- **The given sections `H♯` are strong bundle maps** covering `H`. -/
theorem IsSBImprinting.isStrongBundleMapOn_section (h : IsSBImprinting B₀ q π Pi)
    (hQ : IsImprintedStructure PX π Q) (hH : IsSBCoretraction B₀ q π Pi V H Hs) :
    IsStrongBundleMapOn (h.toStrongBundle hQ) B₀ H Hs V := by
  refine isStrongBundleMapOn_of_rep hH.isOpen (fun y hy => h.fiber_linear_section hH hy) fun y hy => ?_
  obtain ⟨e, rfl⟩ := h.surjective_proj y
  obtain ⟨c, hc, hec⟩ := B₀.atlas.cover (Hs e)
  have hrep := hH.isStrongRep hc hc
  have hto := hH.isOpen_dom c.φ c.φ
  have hsub : (h.chart hQ hH hc).toPartialEquiv '' (q ⁻¹' (V ∩ H ⁻¹' c.φ.source)) ⊆
      c.toPartialEquiv '' (p₀ ⁻¹' ((π ⁻¹' V ∩ c.φ.source) ∩ (H ∘ π) ⁻¹' c.φ.source)) := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨Hs e, h.section_mem_sbDomain hH c he, rfl⟩
  refine ⟨h.chart hQ hH hc, ⟨V, H, Hs, hH, c, hc, rfl⟩, c, hc, V ∩ H ⁻¹' c.φ.source,
    (h.chart hQ hH hc).φ.isOpen_source, ⟨hy, ?_⟩, subset_rfl, inter_subset_left, fun _ hz => hz.2, ?_, ?_,
    fun e _ hr => hr⟩
  · rw [mem_preimage, ← h.covers_section hH hy]; exact c.mem_base_of_mem_source hec
  · exact (hrep.zero.mono_source (c.isScRetract_image_preimage (fun _ hx => hx.1.2) hto) hsub).congr
      fun _ _ => rfl
  · exact (hrep.one.mono_source (c.isScRetract_one_image_preimage (fun _ hx => hx.1.2) hto)
      (strongShiftOne_mono hsub)).congr fun _ _ => rfl

end Def

/-! ### Theorem 5.9: characterization and mapping properties -/

section Structure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {p₀ : Z → X}
  [∀ x, AddCommGroup (p₀ ⁻¹' {x})] [∀ x, Module ℝ (p₀ ⁻¹' {x})]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {E : Type*} [TopologicalSpace E] [T2Space E] [ParacompactSpace E] {q : E → Y}
  [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Z' : Type*} [TopologicalSpace Z'] [T2Space Z'] [ParacompactSpace Z'] {p' : Z' → X'}
  [∀ x, AddCommGroup (p' ⁻¹' {x})] [∀ x, Module ℝ (p' ⁻¹' {x})]

/-- The properties characterizing the strong bundle structure `B` on `q : E → Y` in **Theorem 5.9** (*Notes I*): `Π` is a
strong bundle map covering `π`, and every point of `Y` has an open neighbourhood `V` with a section `H♯ : q⁻¹(V) → Z` of
`Π` which is a strong bundle map covering a section `H` of `π`. -/
structure IsSBImprintedStructure (B₀ : StrongBundle PX p₀) (π : X → Y) (Pi : Z → E) (B : StrongBundle Q q) :
    Prop where
  isStrongBundleMapOn : IsStrongBundleMapOn B₀ B π Pi univ
  exists_section : ∀ y : Y, ∃ (V : Set Y) (H : Y → X) (Hs : E → Z), y ∈ V ∧ IsStrongBundleMapOn B B₀ H Hs V ∧
    (∀ y ∈ V, π (H y) = y) ∧ ∀ e, q e ∈ V → Pi (Hs e) = e

variable {B₀ : StrongBundle PX p₀} {π : X → Y} {Pi : Z → E} {B : StrongBundle Q q} {B' : StrongBundle PX' p'}

theorem IsSBImprinting.isSBImprintedStructure (h : IsSBImprinting B₀ q π Pi)
    (hQ : IsImprintedStructure PX π Q) : IsSBImprintedStructure B₀ π Pi (h.toStrongBundle hQ) where
  isStrongBundleMapOn := h.isStrongBundleMapOn hQ
  exists_section y := by
    obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction y
    exact ⟨V, H, Hs, hy, h.isStrongBundleMapOn_section hQ hH, hH.right_inv, hH.right_inv'⟩

namespace IsSBImprintedStructure

/-- The structure of the base is imprinted by `π`. -/
theorem isImprintedStructure (h : IsSBImprintedStructure B₀ π Pi B) : IsImprintedStructure PX π Q where
  isScSmoothMap := h.isStrongBundleMapOn.isScSmoothOn_base
  exists_section y := by
    obtain ⟨V, H, Hs, hy, hs, hr, -⟩ := h.exists_section y
    exact ⟨V, H, hy, hs.isScSmoothOn_base, hr⟩

/-- The total space `E[0]` is imprinted by `Π : Z[0] → E[0]`. -/
theorem isImprintedStructure_total (h : IsSBImprintedStructure B₀ π Pi B) :
    IsImprintedStructure B₀.toMPolyfold0 Pi B.toMPolyfold0 where
  isScSmoothMap := h.isStrongBundleMapOn.isScSmoothOn
  exists_section e := by
    obtain ⟨V, H, Hs, hy, hs, -, hr⟩ := h.exists_section (q e)
    exact ⟨q ⁻¹' V, Hs, hy, hs.isScSmoothOn, hr⟩

/-- Sections which are strong bundle maps are sections as in Definition 5.8. -/
theorem isSBCoretraction (h : IsSBImprintedStructure B₀ π Pi B) {V : Set Y} {H : Y → X} {Hs : E → Z}
    (hs : IsStrongBundleMapOn B B₀ H Hs V) (hr : ∀ y ∈ V, π (H y) = y) (hr' : ∀ e, q e ∈ V → Pi (Hs e) = e) :
    IsSBCoretraction B₀ q π Pi V H Hs :=
  ⟨hs.isOpen, hr, hr', hs.comp (h.isStrongBundleMapOn.mono
    (hs.isOpen.preimage h.isImprintedStructure.continuous) (subset_univ _)) fun _ hx => hx⟩

/-- The converse of Theorem 5.9: a strong bundle map `Π` with local sections is an SB-imprinting. -/
theorem isSBImprinting (h : IsSBImprintedStructure B₀ π Pi B) : IsSBImprinting B₀ q π Pi where
  isQuotientMap := h.isImprintedStructure.isImprinting.isQuotientMap
  isQuotientMap' := h.isImprintedStructure_total.isImprinting.isQuotientMap
  metrizable := B.toMPolyfold0.metrizableSpace
  fiber_linear x := h.isStrongBundleMapOn.fiber_linear x (mem_univ _)
  exists_coretraction y := by
    obtain ⟨V, H, Hs, hy, hs, hr, hr'⟩ := h.exists_section y
    exact ⟨V, H, Hs, hy, h.isSBCoretraction hs hr hr'⟩

/-- **Theorem 5.9, maps out of `E`**: `Ψ : q⁻¹(W) → Z'` is a strong bundle map covering `g` iff `Ψ ∘ Π` is a strong
bundle map covering `g ∘ π`. -/
theorem isStrongBundleMapOn_iff (h : IsSBImprintedStructure B₀ π Pi B) {g : Y → X'} {Ψ : E → Z'} {W : Set Y}
    (hW : IsOpen W) :
    IsStrongBundleMapOn B B' g Ψ W ↔ IsStrongBundleMapOn B₀ B' (g ∘ π) (Ψ ∘ Pi) (π ⁻¹' W) := by
  refine ⟨fun hg => hg.comp (h.isStrongBundleMapOn.mono (hW.preimage h.isImprintedStructure.continuous)
    (subset_univ _)) fun _ hx => hx, fun hg => IsStrongBundleMapOn.of_locally hW fun y hy => ?_⟩
  obtain ⟨V, H, Hs, hyV, hs, hr, hr'⟩ := h.exists_section y
  refine ⟨V ∩ W, ⟨hyV, hy⟩, (hg.comp (hs.mono (hs.isOpen.inter hW) inter_subset_left) fun z hz => ?_).congr
    (fun z hz => ?_) fun e he => ?_⟩
  · change π (H z) ∈ W; rw [hr z hz.1]; exact hz.2
  · simp only [Function.comp_apply, hr z hz.1]
  · simp only [Function.comp_apply, hr' e he.1]

/-- The sections of Definition 5.8 are strong bundle maps for every structure with the two properties. -/
theorem isStrongBundleMapOn_section (h : IsSBImprintedStructure B₀ π Pi B) {V : Set Y} {H : Y → X} {Hs : E → Z}
    (hH : IsSBCoretraction B₀ q π Pi V H Hs) : IsStrongBundleMapOn B B₀ H Hs V :=
  (h.isStrongBundleMapOn_iff hH.isOpen).2 hH.isStrongBundleMapOn

/-- **Maps into `E`**: `Θ` is a strong bundle map over `U` covering `θ` if near every point of `U` it has a lift
`Θ = Π ∘ Λ`, `θ = π ∘ l`, with `Λ` a strong bundle map covering `l`. -/
theorem isStrongBundleMapOn_of_lift (h : IsSBImprintedStructure B₀ π Pi B) {θ : X' → Y} {Θ : Z' → E}
    {U : Set X'} (hU : IsOpen U) (hf : ∀ x ∈ U, ∃ (N : Set X') (l : X' → X) (Λ : Z' → Z), x ∈ N ∧
      IsStrongBundleMapOn B' B₀ l Λ N ∧ (∀ w ∈ N, π (l w) = θ w) ∧ ∀ z, p' z ∈ N → Pi (Λ z) = Θ z) :
    IsStrongBundleMapOn B' B θ Θ U := by
  refine IsStrongBundleMapOn.of_locally hU fun x hx => ?_
  obtain ⟨N, l, Λ, hxN, hΛ, h1, h2⟩ := hf x hx
  exact ⟨N, hxN, (h.isStrongBundleMapOn.comp hΛ (mapsTo_univ _ _)).congr h1 fun z hz => h2 z hz⟩

/-- **Theorem 5.9, maps into `E`**: `Θ` is a strong bundle map over the open set `U` covering `θ` iff `θ` is continuous
on `U` and near every point of `U` there are sections `(H♯, H)` with `H♯ ∘ Θ` a strong bundle map covering
`H ∘ θ`. -/
theorem isStrongBundleMapOn_into_iff (h : IsSBImprintedStructure B₀ π Pi B) {θ : X' → Y} {Θ : Z' → E}
    {U : Set X'} (hU : IsOpen U) (hcov : ∀ z, p' z ∈ U → q (Θ z) = θ (p' z)) :
    IsStrongBundleMapOn B' B θ Θ U ↔ ContinuousOn θ U ∧ ∀ x ∈ U, ∃ (V : Set Y) (H : Y → X) (Hs : E → Z),
      θ x ∈ V ∧ IsSBCoretraction B₀ q π Pi V H Hs ∧
        IsStrongBundleMapOn B' B₀ (H ∘ θ) (Hs ∘ Θ) (U ∩ θ ⁻¹' V) := by
  refine ⟨fun hΘ => ⟨hΘ.isScSmoothOn_base.continuousOn, fun x hx => ?_⟩, fun hΘ =>
    h.isStrongBundleMapOn_of_lift hU fun x hx => ?_⟩
  · obtain ⟨V, H, Hs, hxV, hs, hr, hr'⟩ := h.exists_section (θ x)
    exact ⟨V, H, Hs, hxV, h.isSBCoretraction hs hr hr', hs.comp (hΘ.mono
      (hΘ.isScSmoothOn_base.continuousOn.isOpen_inter_preimage hU hs.isOpen) inter_subset_left)
      fun _ hw => hw.2⟩
  · obtain ⟨V, H, Hs, hxV, hH, hc⟩ := hΘ.2 x hx
    exact ⟨U ∩ θ ⁻¹' V, H ∘ θ, Hs ∘ Θ, ⟨hx, hxV⟩, hc, fun w hw => hH.right_inv _ hw.2, fun z hz =>
      hH.right_inv' _ (by rw [hcov z hz.1]; exact hz.2)⟩

/-- **Uniqueness in Theorem 5.9**: two strong bundle structures on `q : E → Y` with the two properties are equal. -/
theorem atlas_equiv {B₁ B₂ : StrongBundle Q q} (h₁ : IsSBImprintedStructure B₀ π Pi B₁)
    (h₂ : IsSBImprintedStructure B₀ π Pi B₂) : B₁.atlas.Equiv B₂.atlas :=
  strongBundle_atlas_equiv ((h₁.isStrongBundleMapOn_iff isOpen_univ).2 h₂.isStrongBundleMapOn)
    ((h₂.isStrongBundleMapOn_iff isOpen_univ).2 h₁.isStrongBundleMapOn)

end IsSBImprintedStructure

/-- **Theorem 5.9** (*Notes I*): for an SB-imprinting `(Π, π)` onto `q : E → Y`, the map `π` is an imprinting, and over
the M-polyfold structure which it imprints on `Y` there is a unique strong bundle structure on `q` for which `Π` is a
strong bundle map with local sections which are strong bundle maps. -/
theorem IsSBImprinting.theorem_5_9 (h : IsSBImprinting B₀ q π Pi) :
    ∃ B : StrongBundle h.isImprinting.toMPolyfold q, IsSBImprintedStructure B₀ π Pi B ∧
      ∀ B' : StrongBundle h.isImprinting.toMPolyfold q, IsSBImprintedStructure B₀ π Pi B' →
        B.atlas.Equiv B'.atlas :=
  ⟨h.toStrongBundle h.isImprinting.isImprintedStructure,
    h.isSBImprintedStructure h.isImprinting.isImprintedStructure, fun _ hB' =>
      (h.isSBImprintedStructure h.isImprinting.isImprintedStructure).atlas_equiv hB'⟩

/-! ### Examples -/

/-- The identity of a strong bundle imprints the given structure. -/
theorem isSBImprintedStructure_id (B : StrongBundle Q q) :
    IsSBImprintedStructure B (id : Y → Y) (id : E → E) B where
  isStrongBundleMapOn := isStrongBundleMapOn_id B isOpen_univ
  exists_section _ := ⟨univ, id, id, mem_univ _, isStrongBundleMapOn_id B isOpen_univ, fun _ _ => rfl,
    fun _ _ => rfl⟩

theorem isSBImprinting_id (B : StrongBundle Q q) : IsSBImprinting B q (id : Y → Y) (id : E → E) :=
  (isSBImprintedStructure_id B).isSBImprinting

end Structure

/-! ### The topologies (Exercise 15) and the definition for sets -/

section Topologies

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {p₀ : Z → X}
  [∀ x, AddCommGroup (p₀ ⁻¹' {x})] [∀ x, Module ℝ (p₀ ⁻¹' {x})]

/-- The projection of a strong bundle is an open map: through every point `z` there is the continuous local section
`x ↦ c⁻¹(R(φ(x), pr₂ c(z)))`. -/
theorem isOpenMap_strongBundle_proj (B₀ : StrongBundle PX p₀) : IsOpenMap p₀ := by
  intro W hW
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc, hzc⟩ := B₀.atlas.cover z
  have hzφ := c.mem_base_of_mem_source hzc
  have hφU : ∀ x ∈ c.φ.source, (c.φ x, (c z).2) ∈ c.U ×ˢ (univ : Set (c.F 0)) := fun x hx =>
    ⟨(c.isRetraction.baseRetraction c.relOpen).retract_subset (by
      rw [c.base_retract]; exact c.φ.mapsTo_model x hx), mem_univ _⟩
  have hRt : ∀ x ∈ c.φ.source, c.R (c.φ x, (c z).2) ∈ c.toPartialEquiv.target := fun x hx => by
    rw [c.target_eq]; exact mem_image_of_mem _ (hφU x hx)
  have hσ : ContinuousOn (fun x => c.toPartialEquiv.symm (c.R (c.φ x, (c z).2))) c.φ.source := by
    refine c.continuousOn_invFun.comp ?_ hRt
    exact (c.isRetraction.toScRetraction c.relOpen).isScSmooth.isSc1.isSc0.continuousOn_base.comp
      (c.φ.continuousOn_toFun.prodMk continuousOn_const) hφU
  have hσp : ∀ x ∈ c.φ.source, p₀ (c.toPartialEquiv.symm (c.R (c.φ x, (c z).2))) = x := fun x hx => by
    have hs := c.toPartialEquiv.map_target (hRt x hx)
    refine c.φ.toPartialEquiv.injOn (c.mem_base_of_mem_source hs) hx ?_
    refine (c.covers _ hs).symm.trans ?_
    rw [c.toPartialEquiv.right_inv (hRt x hx), c.isRetraction.apply_fst (hφU x hx).1]
    exact (c.isRetraction.baseRetraction c.relOpen).apply_eq_self_of_mem_retract (by
      rw [c.base_retract]; exact c.φ.mapsTo_model x hx)
  have hσz : c.toPartialEquiv.symm (c.R (c.φ (p₀ z), (c z).2)) = z := by
    rw [← c.covers z hzc, Prod.mk.eta, c.R_eq_self_of_mem_K (by rw [← c.image_source]; exact ⟨z, hzc, rfl⟩),
      c.toPartialEquiv.left_inv hzc]
  refine Filter.mem_of_superset ((hσ.isOpen_inter_preimage c.φ.isOpen_source hW).mem_nhds
    ⟨hzφ, by rw [mem_preimage, hσz]; exact hz⟩) fun x hx => ⟨_, hx.2, hσp x hx.1⟩

/-- **Exercise 15 (2)** (*Notes I*): `q : E → Y` is an open map. -/
theorem IsSBImprinting.isOpenMap_proj {B₀ : StrongBundle PX p₀} {Y : Type*} [TopologicalSpace Y] {E : Type*}
    [TopologicalSpace E] {q : E → Y} [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] {π : X → Y}
    {Pi : Z → E} (h : IsSBImprinting B₀ q π Pi) : IsOpenMap q := by
  intro W hW
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨V, H, Hs, hy, hH⟩ := h.exists_coretraction (q e)
  have hO : IsOpen (p₀ '' (Pi ⁻¹' W)) :=
    isOpenMap_strongBundle_proj B₀ _ (hW.preimage h.isQuotientMap'.continuous)
  refine Filter.mem_of_superset (((hH.isCoretraction.continuousOn h.isQuotientMap).isOpen_inter_preimage
    hH.isOpen hO).mem_nhds ⟨hy, Hs e, ?_, h.covers_section hH hy⟩) ?_
  · rw [mem_preimage, hH.right_inv' e hy]; exact he
  · rintro y ⟨hyV, z, hz, hzy⟩
    exact ⟨Pi z, hz, by rw [h.covers, hzy, hH.right_inv y hyV]⟩

/-- **Exercise 15 (1)** (*Notes I*): the topology of `Y` is also the quotient topology for `q : E → Y`. -/
theorem IsSBImprinting.isQuotientMap_proj {B₀ : StrongBundle PX p₀} {Y : Type*} [TopologicalSpace Y] {E : Type*}
    [TopologicalSpace E] {q : E → Y} [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] {π : X → Y}
    {Pi : Z → E} (h : IsSBImprinting B₀ q π Pi) : IsQuotientMap q :=
  h.isOpenMap_proj.isQuotientMap h.continuous_proj h.surjective_proj

/-- **Definition 5.8 for sets**: `E` and `Y` get the quotient topologies of `Π` and `π`; `Π` is surjective and linear on the
fibres over `π`, the topology of `E` is assumed to be metrizable, and near every `y` there is a section `H♯` of `Π` with
`H♯ ∘ Π` a strong bundle map covering a map `H ∘ π`.  That `H` is a section of `π` follows. -/
theorem isSBImprinting_coinduced (B₀ : StrongBundle PX p₀) {Y E : Type*} {q : E → Y}
    [∀ y, AddCommGroup (q ⁻¹' {y})] [∀ y, Module ℝ (q ⁻¹' {y})] {π : X → Y} {Pi : Z → E} (hPi : Surjective Pi)
    (hm : @TopologicalSpace.MetrizableSpace E (TopologicalSpace.coinduced Pi inferInstance))
    (hlin : ∀ x, ∃ L : p₀ ⁻¹' {x} →ₗ[ℝ] q ⁻¹' {π x}, ∀ v, (L v : E) = Pi v)
    (hH : ∀ y : Y, ∃ (V : Set Y) (H : Y → X) (Hs : E → Z), y ∈ V ∧ (∀ e, q e ∈ V → Pi (Hs e) = e) ∧
      IsStrongBundleMapOn B₀ B₀ (H ∘ π) (Hs ∘ Pi) (π ⁻¹' V)) :
    @IsSBImprinting X _ _ _ PX Z _ _ _ p₀ _ _ Y (TopologicalSpace.coinduced π inferInstance) E
      (TopologicalSpace.coinduced Pi inferInstance) B₀ q _ _ π Pi := by
  let _ : TopologicalSpace Y := TopologicalSpace.coinduced π inferInstance
  let _ : TopologicalSpace E := TopologicalSpace.coinduced Pi inferInstance
  have hcov : ∀ z, q (Pi z) = π (p₀ z) := fun z => by
    obtain ⟨L, hL⟩ := hlin (p₀ z)
    rw [← hL ⟨z, rfl⟩]; exact (L ⟨z, rfl⟩).2
  have hlift : ∀ y : Y, ∃ z, q (Pi z) = y := fun y => by
    obtain ⟨z, hz⟩ := hPi (0 : q ⁻¹' {y})
    exact ⟨z, by rw [hz]; exact (0 : q ⁻¹' {y}).2⟩
  refine ⟨⟨⟨rfl⟩, fun y => ?_⟩, ⟨⟨rfl⟩, hPi⟩, hm, hlin, fun y => ?_⟩
  · obtain ⟨z, hz⟩ := hlift y
    exact ⟨p₀ z, by rw [← hcov, hz]⟩
  · obtain ⟨V, H, Hs, hy, hr, hs⟩ := hH y
    refine ⟨V, H, Hs, hy, isOpen_coinduced.2 hs.isOpen, fun y' hy' => ?_, hr, hs⟩
    obtain ⟨z, rfl⟩ := hlift y'
    have h1 := hs.covers (y := z) (by rw [mem_preimage, ← hcov]; exact hy')
    have h2 := congrArg q (hr (Pi z) hy')
    rw [hcov, show p₀ (Hs (Pi z)) = H (π (p₀ z)) from h1, ← hcov z] at h2
    exact h2

end Topologies

end SFT
