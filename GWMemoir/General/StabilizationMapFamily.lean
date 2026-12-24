import GWMemoir.General.StabilizationMapGerm
import GWMemoir.General.StabilizationLabels
import GWMemoir.General.DomainFamilyStableComponents
import GWMemoir.General.DomainFamilyGluedIsomorphisms
import GWMemoir.General.CompactnessContractionFamily
import GWMemoir.General.CompactnessContractionTransport

/-!
# Stabilization in families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 2.17 and Proposition 2.18.
Let `α` be a stable surface, with a uniformizing family `F`, and forget some of its marked points.  If one marked point is
forgotten and the surface `α` becomes unstable, then the unstable component is a sphere with two special points, and `α` is
isomorphic to a surface with an attached sphere.  The surfaces of the family are, by the isomorphisms between glued surfaces
of Chapter 2, glued from this surface with coordinates and structures which are adapted to the sphere; the parameters depend
smoothly on `(a, v)`.  By the explicit description of the stabilization of such a surface and the universal property the
stabilizations are the members of a uniformizing family, with smooth parameters.

## Main results

* **`isStable_of_attachMarked`**: if a stable surface becomes unstable without one marked point, the surface after the
  contraction is stable.
* `exists_adapted_discs`: discs and an effective family of structures adapted to the sphere.
* `exists_transported_family`: the family transported along an isomorphism of the centre.
* **`hasStabilizationGerm_of_attach`**: the germ of the stabilization in the unstable case.
* **`exists_hasStabilizationGerm_single`**: one marked point is forgotten.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily MarkedSurface

variable {L : Type}

/-! ## 1. Stability after the contraction -/

/-- **Stability after the contraction.**  Let `α` be stable, and let `α` without the marked point `z` be the surface `β` with
a sphere attached at `y`, where `z` lies on the sphere.  Then `β` is stable, and `y` is a marked or a nodal point. -/
theorem isStable_of_attachMarked {α β : MarkedSurface L} (hα : α.Admissible) (hst : α.IsStable) {l : L} {z : α.X.S}
    (hz : α.P l = {z}) {y : β.X.S} (hy : y ∈ β.marks → y ∉ nodalPts β.X)
    (Φ : MarkedSurface.Iso (attachMarked β y) (α.eraseSet {l}))
    (hΦ : z ∈ Φ.φ '' (range Sum.inr : Set (β.X.S ⊕ S2))) : β.Admissible ∧ β.IsStable := by
  have hX' : (attachMarked β y).Admissible := (hα.eraseSet {l}).of_iso Φ.symm
  have hβ : β.Admissible := (isContraction_attachMarked β y hy).admissible hX'
  refine ⟨hβ, isStable_of_components hβ ?_⟩
  have hsc := hasStableComponents_of_isStable hα hst
  have hαf : (α.marks ∪ nodalPts α.X).Finite := hα.finite.union (finite_nodalPts α.X)
  have hsp : ∀ p, p ∈ α.marks ∪ nodalPts α.X → p ≠ z →
      ∃ a, Φ.φ a = p ∧ a ∈ (attachMarked β y).marks ∪ nodalPts (attachMarked β y).X := by
    rintro p (hp | hp) hpz
    · obtain ⟨l', hl'⟩ := mem_iUnion.1 hp
      have hne : l' ∉ ({l} : Set L) := by
        rintro rfl; rw [hz] at hl'; exact hpz hl'
      have h1 : p ∈ (α.eraseSet {l}).P l' := mem_eraseSet.2 ⟨hne, hl'⟩
      rw [← Φ.2 l'] at h1
      obtain ⟨a, ha, h2⟩ := h1
      exact ⟨a, h2, Or.inl (mem_iUnion.2 ⟨l', ha⟩)⟩
    · refine ⟨Φ.φ.symm p, Φ.φ.apply_symm_apply p, Or.inr ?_⟩
      exact (mem_nodalPts_iso Φ.symm.1).2 hp
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hΦ
  -- the component of `z`
  have hem := isHolEmb_iso Φ.1
  have hK : connectedComponent z = Φ.φ '' (range Sum.inr : Set (β.X.S ⊕ S2)) := by
    rw [← ht₀, ← component_inr β.X y t₀]
    exact (hem.image_component (Sum.inr t₀ : β.X.S ⊕ S2)).symm
  have hys : y ∈ β.marks ∪ nodalPts β.X := by
    by_contra hy'
    refine hsc z (Or.inl ⟨?_, ?_⟩)
    · have h1 : SimplyConnectedSpace (connectedComponent (Sum.inr t₀ : (attach β.X y).S)) := by
        rw [component_inr β.X y t₀]; exact simplyConnected_range_inr β.X
      have h2 := (hem.simplyConnected_iff (Sum.inr t₀ : β.X.S ⊕ S2)).2 h1
      rw [show Φ.1.φ (Sum.inr t₀ : β.X.S ⊕ S2) = z from ht₀] at h2; exact h2
    · refine (ncard_le_ncard (t := {Φ.φ (Sum.inr inftyS : β.X.S ⊕ S2), z}) ?_ ((finite_singleton _).insert _)).trans
        ((ncard_insert_le _ _).trans (by rw [ncard_singleton]))
      rintro p ⟨hp, hpK⟩
      by_cases hpz : p = z
      · exact Or.inr hpz
      obtain ⟨a, rfl, ha⟩ := hsp p hp hpz
      have hpK : Φ.φ a ∈ connectedComponent z := hpK
      rw [hK] at hpK
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hpK
      obtain rfl : (Sum.inr t : β.X.S ⊕ S2) = a := Φ.φ.injective ht
      left
      rcases ha with ha | ha
      · obtain ⟨l', b, hb, hbt⟩ := mem_iUnion.1 ha
        exact absurd (Or.inl (mem_iUnion.2 ⟨l', (attachPt_eq_inr.1 hbt).1 ▸ hb⟩)) hy'
      · rcases (mem_nodalPts_attach y).1 ha with h | h | ⟨b, hb, hbt⟩
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Φ.φ h
        · exact absurd (Or.inr ((attachPt_eq_inr.1 hbt.symm).1 ▸ hb)) hy'
  -- the components of `β`
  intro x hx
  have hG : IsHolEmb β.X α.X (Φ.1.φ ∘ (Sum.inl : β.X.S → β.X.S ⊕ S2)) := hem.comp (isHolEmb_inl β.X y)
  rcases hx with ⟨h1, h2⟩ | ⟨-, h2⟩
  · refine hsc (Φ.φ (Sum.inl x : β.X.S ⊕ S2)) (Or.inl ⟨(hG.simplyConnected_iff x).2 h1, ?_⟩)
    have hfin : ((β.marks ∪ nodalPts β.X) ∩ connectedComponent x).Finite :=
      (hβ.finite.union (finite_nodalPts β.X)).subset inter_subset_left
    refine le_trans (ncard_le_ncard (t := (Φ.1.φ ∘ (Sum.inl : β.X.S → β.X.S ⊕ S2)) ''
      ((β.marks ∪ nodalPts β.X) ∩ connectedComponent x)) ?_ (hfin.image _)) ((ncard_image_le hfin).trans h2)
    rintro p ⟨hp, hpK⟩
    have hpK : p ∈ connectedComponent ((Φ.1.φ ∘ (Sum.inl : β.X.S → β.X.S ⊕ S2)) x) := hpK
    replace hpK := (hG.image_component x).symm ▸ hpK
    obtain ⟨a, ha, rfl⟩ := hpK
    have hne : (Φ.1.φ ∘ (Sum.inl : β.X.S → β.X.S ⊕ S2)) a ≠ z := fun e =>
      Sum.inl_ne_inr (Φ.φ.injective (e.trans ht₀.symm))
    obtain ⟨b, hb, hbs⟩ := hsp _ hp hne
    obtain rfl : b = (Sum.inl a : β.X.S ⊕ S2) := Φ.φ.injective hb
    refine ⟨a, ⟨?_, ha⟩, rfl⟩
    rcases hbs with hbs | hbs
    · obtain ⟨l', b, hb, hbt⟩ := mem_iUnion.1 hbs
      exact Or.inl (mem_iUnion.2 ⟨l', (attachPt_eq_inl.1 hbt).1 ▸ hb⟩)
    · rcases (mem_nodalPts_attach y).1 hbs with h | h | ⟨b, hb, hbt⟩
      · rw [show a = y from Sum.inl_injective h]; exact hys
      · exact absurd h Sum.inl_ne_inr
      · exact Or.inr ((attachPt_eq_inl.1 hbt.symm).1 ▸ hb)
  · have hKc : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, p1ut_isOpen_comp β.X x⟩
    have hu : connectedComponent x = univ := eq_univ_of_isClopen_saturated hKc ⟨x, mem_connectedComponent⟩ fun a b hab ha =>
      absurd (⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩ : a ∈ (β.marks ∪ nodalPts β.X) ∩ connectedComponent x)
        fun h => (Set.eq_empty_iff_forall_notMem.1 h2) a h
    have : y ∈ (β.marks ∪ nodalPts β.X) ∩ connectedComponent x := ⟨hys, hu ▸ mem_univ y⟩
    exact (Set.eq_empty_iff_forall_notMem.1 h2) y this

/-! ## 2. The adapted discs -/

/-- **Discs and an effective family adapted to the sphere**: the family is constant on the discs, on the sphere, and near the
marked points, and the marked points lie outside of the discs. -/
theorem exists_adapted_discs {β : MarkedSurface L} (hβ : β.Admissible) (hst : β.IsStable) (y : β.X.S)
    (hy : y ∈ β.marks → y ∉ nodalPts β.X) :
    ∃ (𝒟 : SmallDiskStructure β.X) (ψ : OpenPartialHomeomorph β.X.S ℂ) (h : AttachDisk 𝒟 y ψ) (Z : Set (attach β.X y).S)
      (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (κ : V → AlmostComplexStructure E2 β.X.S) (hκ : ∀ᶠ v in 𝓝 (0 : V), SmoothJ (sumFamily y κ) v),
      Z.Finite ∧ nodalPts (attach β.X y) ⊆ Z ∧ (attachMarked β y).marks ⊆ Z ∧ κ 0 = β.X.j ∧
        (∀ᶠ v in 𝓝 (0 : V), SmoothJ κ v) ∧ Represents Z (ksHalf (sumFamily y κ) hκ.self_of_nhds) ∧
        (∀ᶠ v in 𝓝 (0 : V), 𝒟.AgreesOn (κ v) ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, (κ v).J q = β.X.j.J q) ∧
        Disjoint (attachDisks 𝒟 twoScale h).union (attachMarked β y).marks := by
  classical
  set P : Set β.X.S := (β.marks ∪ {y}) \ nodalPts β.X with hP
  have hPf : P.Finite := (hβ.finite.union (finite_singleton _)).subset sdiff_subset
  have hPd : Disjoint P (nodalPts β.X) := disjoint_sdiff_left
  have hmP : β.marks ⊆ P := fun q hq => ⟨Or.inl hq, disjoint_left.1 hβ.off_nodes hq⟩
  have hstP : HasStableComponents β.X P := fun q hq =>
    hasStableComponents_of_isStable hβ hst q (IsUnstableOn.anti hq hmP hPf)
  obtain ⟨V, i1, i2, i3, κ, hκ, U, hUo, hZU, hκ0, hrep, hU⟩ := exists_effective_family β.X hPf hPd hstP
  have hPZ : ∀ q, q ∈ β.marks ∪ {y} → q ∈ P ∪ nodalPts β.X := fun q hq => by
    by_cases h : q ∈ nodalPts β.X
    · exact Or.inr h
    · exact Or.inl ⟨hq, h⟩
  have hyU : y ∈ U := hZU (hPZ y (Or.inr rfl))
  -- the discs
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure β.X (N := fun w => (U ∩ ({y} \ {w.1})ᶜ) ∩ β.marksᶜ) fun w =>
    inter_mem (inter_mem (hUo.mem_nhds (hZU (Or.inr w.2)))
      (((finite_singleton y).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
      (hβ.finite.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hβ.off_nodes h w.2)
  have hcs : ∀ w, 𝒟.cdisk w 1 ⊆ (U ∩ ({y} \ {w.1})ᶜ) ∩ β.marksᶜ := fun w q hq => h𝒟 w hq.1
  have hψ : ∃ ψ, AttachDisk 𝒟 y ψ ∧ ψ.symm '' closedBall 0 1 ⊆ U ∧ ∀ q ∈ β.marks, q ≠ y → q ∉ ψ.symm '' closedBall 0 1 := by
    by_cases h : y ∈ nodalPts β.X
    · have h1 : (𝒟.chart ⟨y, h⟩).symm '' closedBall 0 1 ⊆ 𝒟.cdisk ⟨y, h⟩ 1 := fun q hq =>
        (attachDisk_nodal (𝒟 := 𝒟) ⟨y, h⟩).norm_image.1 hq
      exact ⟨𝒟.chart ⟨y, h⟩, attachDisk_nodal ⟨y, h⟩, fun q hq => (hcs _ (h1 hq)).1.1, fun q hq _ h2 => (hcs _ (h1 h2)).2 hq⟩
    · have hy𝒟 : y ∉ 𝒟.union := fun hx => by
        obtain ⟨w, hw⟩ := SmallDiskStructure.mem_union.1 hx
        exact (hcs w hw).1.2 ⟨rfl, fun e => h ((show y = w.1 from e) ▸ w.2)⟩
      set C : Set β.X.S := 𝒟.union ∪ (β.marks \ {y}) with hC
      have hCc : IsClosed C := SmallDiskStructure.isClosed_union.union (hβ.finite.subset sdiff_subset).isClosed
      have hyC : y ∉ C := fun h => h.elim hy𝒟 fun h => h.2 rfl
      obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := exists_unit_chart (k := β.X.j) y ((hUo.inter hCc.isOpen_compl).mem_nhds ⟨hyU, hyC⟩)
      have hs : ψ.symm '' closedBall 0 1 ⊆ U ∩ Cᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact a5 (ψ.map_target (a4 hz))
      exact ⟨ψ, ⟨⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, a3, a4, fun w hw => absurd (hw ▸ w.2) h,
        fun w _ => disjoint_left.2 fun q hq hq' => (hs hq').2 (Or.inl (SmallDiskStructure.mem_union.2 ⟨w, hq⟩)),
        fun i => i.elim0⟩, hs.trans inter_subset_left, fun q hq hqy h2 => (hs h2).2 (Or.inr ⟨hq, hqy⟩)⟩
  obtain ⟨ψ, hψ, hψU, hψm⟩ := hψ
  have hpt : ∀ q, q ∈ P ∪ nodalPts β.X →
      attachPt β.X y q ∈ (Sum.inl '' (P ∪ nodalPts β.X) ∪ Sum.inr '' threePts : Set (β.X.S ⊕ S2)) := fun q hq => by
    by_cases h : q = y
    · rw [h, attachPt_self]; exact Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · rw [attachPt_of_ne h]; exact Or.inl ⟨q, hq, rfl⟩
  refine ⟨𝒟, ψ, hψ, (Sum.inl '' (P ∪ nodalPts β.X) ∪ Sum.inr '' threePts : Set (β.X.S ⊕ S2)), V, i1, i2, i3, κ,
    hκ.mono fun v hv => smoothJ_sum y hv,
    ((hPf.union (finite_nodalPts β.X)).image _).union ((finite_of_ncard_ne_zero (by rw [ncard_threePts]; norm_num)).image _),
    ?_, ?_, hκ0, hκ, represents_attach hκ.self_of_nhds ncard_threePts hrep, ?_, ?_⟩
  · intro ξ hξ
    rcases nodal_cases y ⟨ξ, hξ⟩ with h | h | ⟨w, h⟩
    · rw [show ξ = Sum.inl y from congrArg Subtype.val h]
      exact Or.inl ⟨y, hPZ y (Or.inr rfl), rfl⟩
    · rw [show ξ = Sum.inr inftyS from congrArg Subtype.val h]
      exact Or.inr ⟨_, Or.inl rfl, rfl⟩
    · rw [show ξ = attachPt β.X y w.1 from congrArg Subtype.val h]
      exact hpt _ (Or.inr w.2)
  · intro ξ hξ
    obtain ⟨l, b, hb, rfl⟩ := mem_iUnion.1 hξ
    exact hpt _ (hPZ _ (Or.inl (mem_iUnion.2 ⟨l, hb⟩)))
  · filter_upwards [hU] with v hv
    exact ⟨fun w q hq => hv q (hcs w hq).1.1, fun q hq => hv q (hψU hq)⟩
  · refine disjoint_left.2 fun ξ h1 h2 => ?_
    obtain ⟨l, b, hb, rfl⟩ := mem_iUnion.1 h2
    have hbm : b ∈ β.marks := mem_iUnion.2 ⟨l, hb⟩
    obtain ⟨η, hη⟩ := SmallDiskStructure.mem_union.1 h1
    by_cases hby : b = y
    · rw [hby, attachPt_self] at hη
      rcases nodal_cases y η with rfl | rfl | ⟨w, rfl⟩
      · obtain ⟨q, e, -⟩ := (mem_cdisk_base hψ).1 hη
        exact Sum.inr_ne_inl e
      · obtain ⟨q, e, h3, -⟩ := (mem_cdisk_infty hψ).1 hη
        exact mem_etaS_source.1 h3 (Sum.inr_injective e).symm
      · by_cases hw : w.1 = y
        · exact hy (hby ▸ hbm) (hw ▸ w.2)
        · obtain ⟨q, e, -⟩ := (mem_cdisk_old_ne hψ hw).1 hη
          exact Sum.inr_ne_inl e
    · rw [attachPt_of_ne hby] at hη
      rcases nodal_cases y η with rfl | rfl | ⟨w, rfl⟩
      · obtain ⟨q, e, h3, h4⟩ := (mem_cdisk_base hψ).1 hη
        obtain rfl := Sum.inl_injective e
        exact hψm _ hbm hby (hψ.norm_image.2 ⟨h3, h4⟩)
      · obtain ⟨q, e, -⟩ := (mem_cdisk_infty hψ).1 hη
        exact Sum.inl_ne_inr e
      · by_cases hw : w.1 = y
        · obtain ⟨q, e, -⟩ := (mem_cdisk_old_eq hψ hw).1 hη
          exact Sum.inl_ne_inr e
        · obtain ⟨q, e, h3⟩ := (mem_cdisk_old_ne hψ hw).1 hη
          obtain rfl := Sum.inl_injective e
          exact (hcs w h3).2 hbm

/-! ## 3. The parameters after the contraction -/

section Parameters

private lemma nodeOf_surjective {m : ℕ} {X : NodalSurface m} (e : X.nodes) : ∃ y : nodalPts X, nodeOf y = e := by
  obtain ⟨e, he⟩ := e
  induction e with
  | h a b => exact ⟨⟨a, _, he, Sym2.mem_mk_left _ _⟩, Subtype.ext (eq_nodeOf he (Sym2.mem_mk_left _ _)).symm⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The parameters `A B / 4` as gluing parameters for the logarithmic profile. -/
lemma exists_gluingPar {X : NodalSurface 0} {x : X.S} {c₁ : PlumbingPar (attach X x)}
    (h : ∀ ξ, ‖c₁.at' ξ‖ < 1 / 2) : ∃ a : GluingPar X, IsDetachPar x c₁ (GluingProfile.logarithmic.par a) := by
  obtain ⟨c, hc⟩ := exists_isDetachPar x c₁
  have h1 : ∀ y, ‖c.at' y‖ < 1 / 2 := fun y => by
    by_cases hy : y.1 = x ∨ (partner y).1 = x
    · rw [hc.of_eq hy, norm_div, norm_mul, Complex.norm_ofNat]
      nlinarith [h (nodeBase X x), h (nodeOld x y), norm_nonneg (c₁.at' (nodeBase X x)), norm_nonneg (c₁.at' (nodeOld x y))]
    · rw [hc.of_ne hy]; exact h _
  refine ⟨⟨c.1, fun e => ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := nodeOf_surjective e
    exact h1 y
  · have : GluingProfile.logarithmic.par (⟨c.1, fun e => by obtain ⟨y, rfl⟩ := nodeOf_surjective e; exact h1 y⟩ : GluingPar X) = c :=
      Subtype.ext (funext fun e => GluingProfile.logarithmic.par_val _ e)
    rw [this]; exact hc

/-- The parameters `A B / 4` depend smoothly on the parameters `A, B, …`. -/
lemma contDiffAt_detachPar {X : NodalSurface 0} {x : X.S} {c₁ : W → PlumbingPar (attach X x)} {a : W → GluingPar X} {w : W}
    (hc : ContDiffAt ℝ ∞ (fun w => (c₁ w).1) w)
    (ha : ∀ᶠ w in 𝓝 w, IsDetachPar x (c₁ w) (GluingProfile.logarithmic.par (a w))) :
    ContDiffAt ℝ ∞ (fun w => (a w).1) w := by
  have hξ : ∀ ξ, ContDiffAt ℝ ∞ (fun w => (c₁ w).at' ξ) w := fun ξ => contDiffAt_pi.1 hc _
  refine contDiffAt_pi.2 fun e => ?_
  obtain ⟨y, rfl⟩ := nodeOf_surjective e
  have he : ∀ w, (a w).1 (nodeOf y) = (GluingProfile.logarithmic.par (a w)).at' y := fun w =>
    (GluingProfile.logarithmic.par_val _ _).symm
  by_cases hy : y.1 = x ∨ (partner y).1 = x
  · refine (((hξ (nodeBase X x)).mul (hξ (nodeOld x y))).div_const 4).congr_of_eventuallyEq ?_
    filter_upwards [ha] with w hw
    rw [he, hw.of_eq hy]
  · refine (hξ (nodeOld x y)).congr_of_eventuallyEq ?_
    filter_upwards [ha] with w hw
    rw [he, hw.of_ne hy]

end Parameters

/-- The surface of the parameter `(a, k, M)` is the surface glued from `β`. -/
lemma exists_iso_domSurf {κ : GluingProfile} {β : MarkedSurface L} (hβ : β.Admissible) {𝒟 : SmallDiskStructure β.X}
    (t : DomainPar 𝒟 β.marks) (ht : t.2.2 = Subtype.val) {k : AlmostComplexStructure E2 β.X.S} (hk : 𝒟.AgreesOn k)
    (e : t.2.1.1 = k) : ∃ g : MarkedSurface.Iso (domSurf κ (markLabel β) t) (β.glue 𝒟 (κ.par t.1) k hk), ∀ ζ, g.φ ζ = ζ := by
  obtain ⟨a, ⟨k', hk'⟩, σ⟩ := t
  obtain rfl : k' = k := e
  obtain rfl : σ = Subtype.val := ht
  refine ⟨⟨NodalSurface.Iso.refl _, fun l => ?_⟩, fun ζ => rfl⟩
  change (fun ζ => ζ) '' (𝒟.proj _ '' (Subtype.val '' {i | markLabel β i = l})) = _
  rw [image_markLabel hβ, image_id']; rfl

/-! ## 4. The germ in the unstable case -/

/-- **The transported family.**  Let `g : X' → α` be an isomorphism.  With the transported coordinates and structures the
surfaces `α_{(a, v)}` are glued from `X'`, with parameters which depend smoothly on `(a, v)`. -/
theorem exists_transported_family {α : MarkedSurface L} (F : LocalFamily α) {X' : NodalSurface 0} (g : X'.Iso α.X) :
    ∃ t : F.Param → GluePar (F.𝒟.pull g), (t 0).1.1 = X'.j ∧ (t 0).2.1 = 0 ∧
      (∀ o : F.O, SmoothJ (fun w => (t w).1.1) o.1 ∧ ContDiffAt ℝ ∞ (fun w => (t w).2.1) o.1) ∧
      ∀ o : F.O, ∃ Ψ : ((F.𝒟.pull g).glueC (t o.1).2 (t o.1).1.1 (t o.1).1.2).Iso (F.surf .logarithmic o).X,
        ∀ p ∈ (F.𝒟.pull g).dom (t o.1).2, g.φ p ∈ F.𝒟.dom (F.c .logarithmic o) ∧
          Ψ.φ ((F.𝒟.pull g).proj (t o.1).2 p) = F.𝒟.proj (F.c .logarithmic o) (g.φ p) := by
  classical
  have hc₀ : ∀ o : F.O, ∃ c : PlumbingPar X', ∀ ξ, c.at' ξ = (F.c .logarithmic o).at' (nodalMap g ξ) := fun o =>
    PlumbingPar.exists_of_at (X := X') (fun ξ => (F.c .logarithmic o).at' (nodalMap g ξ))
      (fun ξ => by rw [nodalMap_partner, PlumbingPar.at_partner]) (fun ξ => (F.c .logarithmic o).norm_lt _)
  choose c₀ hc₀ using hc₀
  have hag : ∀ o : F.O, (F.𝒟.pull g).AgreesOn (pushJ g.φ.symm (F.𝔡.j o.1.2)) := fun o x q hq =>
    pushJ_symm_eq g (F.agreesOn o _ _ (mem_cdisk_pull.1 hq))
  let tO : F.O → GluePar (F.𝒟.pull g) := fun o => (⟨pushJ g.φ.symm (F.𝔡.j o.1.2), hag o⟩, c₀ o)
  let t : F.Param → GluePar (F.𝒟.pull g) := fun w => if h : w ∈ F.O then tO ⟨w, h⟩ else tO 0
  have ht : ∀ o : F.O, t o.1 = tO o := fun o => dif_pos o.2
  have hev : ∀ o : F.O, ∀ᶠ w in 𝓝 o.1, w ∈ F.O := fun o => F.isOpen_O.mem_nhds o.2
  have h0 : t 0 = tO 0 := ht 0
  refine ⟨t, ?_, ?_, fun o => ⟨?_, ?_⟩, fun o => ?_⟩
  · rw [h0]
    refine acs_ext fun q => ?_
    exact pushJ_symm_eq g (congrArg (fun k => k.J (g.φ q)) F.𝔡.j_zero)
  · rw [h0]
    funext e
    obtain ⟨ξ, rfl⟩ := nodeOf_surjective e
    refine (hc₀ 0 ξ).trans ?_
    have : F.c .logarithmic 0 = 0 := GluingProfile.logarithmic.par_zero
    rw [this]; rfl
  · have h1 : SmoothJ (fun w : F.Param => F.𝔡.j w.2) o.1 :=
      SmoothFamilyAt.comp (τ := Prod.snd) (F.smoothJ o) contDiffAt_snd
    have h2 : SmoothJ (fun w : F.Param => pushJ g.φ.symm (F.𝔡.j w.2)) o.1 :=
      smoothJ_of_intertwines h1 fun y₀ => ⟨fun z => g.φ z.2, g.φ.contMDiffAt.comp _ contMDiffAt_snd, immersive_diffeo _,
        Eventually.of_forall fun z => intertwines_pull _ _ _⟩
    refine smoothJ_congr_germ h2 ?_
    filter_upwards [hev o] with w hw
    rw [ht ⟨w, hw⟩]
  · refine contDiffAt_pi.2 fun e => ?_
    obtain ⟨ξ, rfl⟩ := nodeOf_surjective e
    have h1 : ContDiffAt ℝ ∞ (fun w : F.Param => w.1 (nodeOf (nodalMap g ξ))) o.1 :=
      (contDiff_apply ℝ ℂ (nodeOf (nodalMap g ξ))).contDiffAt.comp _ contDiffAt_fst
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev o] with w hw
    rw [ht ⟨w, hw⟩]
    exact (hc₀ ⟨w, hw⟩ ξ).trans (GluingProfile.logarithmic.par_val _ _)
  · rw [ht o]
    have hT : Transports g (F.𝒟.pull g) F.𝒟 (c₀ o) (F.c .logarithmic o) := fun ξ => by
      rw [twist, rot_pull, rot_pull, one_mul, one_mul, hc₀]
    exact ⟨glueCIso (hag o) (F.agreesOn o) mapsDisks_pull hT (isHolDiffeo_pushJ_symm g.φ (F.𝔡.j o.1.2)),
      fun p hp => ⟨(hT.mem_dom_iff mapsDisks_pull p).2 hp, glueCIso_proj mapsDisks_pull hT _ hp⟩⟩

/-- **The germ of the stabilization in the unstable case.**  Let `β` be a stable surface, and let `α` without the marked
points with labels in `S` be the surface `β` with a sphere attached at `y`.  Then near the centre of a uniformizing family of
`α` the stabilizations of the surfaces without these marked points are the members of a uniformizing family of `β`, with
smooth parameters. -/
theorem hasStabilizationGerm_of_attach {α β : MarkedSurface L} {F : LocalFamily α} {S : Set L}
    (hβ : β.Admissible) (hst : β.IsStable) {y : β.X.S} (Φ : MarkedSurface.Iso (attachMarked β y) (α.eraseSet S))
    {F' : LocalFamily β} (hF' : ShortUniversalProperty .logarithmic F') : HasStabilizationGerm .logarithmic F F' S := by
  classical
  have hy : y ∈ β.marks → y ∉ nodalPts β.X := fun h => disjoint_left.1 hβ.off_nodes h
  obtain ⟨𝒟, ψ, h, Z, V, i1, i2, i3, κ, hκ, hZ, hnZ, hmZ, hκ0, hκs, hrep, hag, hoff⟩ := exists_adapted_discs hβ hst y hy
  let g : (attach β.X y).Iso α.X := Φ.1
  obtain ⟨t, ht1, ht2, hts, hΨ⟩ := exists_transported_family F g
  choose Ψ hΨ using hΨ
  set 𝒟₁ := attachDisks 𝒟 twoScale h with h𝒟₁
  have hJ0 : sumFamily y κ 0 = (attach β.X y).j := by
    change (κ 0).sum jStd = β.X.j.sum jStd
    rw [hκ0]
  have hag₁ : ∀ᶠ v in 𝓝 (0 : V), 𝒟₁.AgreesOn (sumFamily y κ v) := hag.mono fun v hv => attach_agreesOn h hv.1 hv.2
  have hne : Nonempty (attach β.X y).S := ⟨(Sum.inl y : β.X.S ⊕ S2)⟩
  obtain ⟨ν, lam, c', f, hν0, -, hev⟩ := exists_isomorphisms_glued (X := attach β.X y) (𝒟 := (F.𝒟.pull g)) (𝒟₁ := 𝒟₁) (Z := Z)
    (J := sumFamily y κ) hZ hnZ (fun i => i.elim0) hJ0 hκ hrep hag₁ (t₀ := t 0) ht1 ht2
  -- the parameters
  have htc : ∀ o : F.O, ContinuousAt t o.1 := fun o =>
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hts o).1.continuousAt).prodMk
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hts o).2.continuousAt)
  have htc0 : ContinuousAt t 0 := htc 0
  have hevw : ∀ᶠ w in 𝓝 (0 : F.Param), IsGluedGermAt (F.𝒟.pull g) 𝒟₁ Z (sumFamily y κ) ν lam c' f (t w) := htc0.eventually hev
  let c₁ : F.Param → PlumbingPar (attach β.X y) := fun w => c' (t w)
  let v : F.Param → V := fun w => ν (t w)
  have hsm : ∀ o : F.O, (∀ᶠ w in 𝓝 o.1, IsGluedGermAt (F.𝒟.pull g) 𝒟₁ Z (sumFamily y κ) ν lam c' f (t w)) →
      ContDiffAt ℝ ∞ v o.1 ∧ ContDiffAt ℝ ∞ (fun w => (c₁ w).1) o.1 ∧
        CoreSmoothAt (F.𝒟.pull g) 𝒟₁ id (fun w => (t w).2) c₁ (fun w => f (t w)) o.1 := fun o ho => by
    obtain ⟨a1, a2, a3⟩ := ho.self_of_nhds.smooth F.Param t o.1 rfl (hts o).1 (hts o).2
    refine ⟨a1, ?_, a3⟩
    refine contDiffAt_pi.2 fun e => ((contDiffAt_pi.1 (hts o).2 e).mul (contDiffAt_pi.1 a2 e)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with w hw using hw.par e
  have hc₁0 : (c₁ 0).1 = 0 := funext fun e => by
    have := hevw.self_of_nhds.par e
    rw [ht2] at this
    exact this.trans (zero_mul _)
  have hc₁c : ContinuousAt c₁ 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hsm 0 hevw).2.1.continuousAt
  have hvc : ContinuousAt v 0 := (hsm 0 hevw).1.continuousAt
  have hv0 : v 0 = 0 := hν0
  have hsmall : ∀ᶠ w in 𝓝 (0 : F.Param), ∀ ξ, ‖(c₁ w).at' ξ‖ < 1 / 2 := by
    refine eventually_all.2 fun ξ => ?_
    have h1 : ContinuousAt (fun w => ‖(c₁ w).at' ξ‖) 0 :=
      ((PlumbingPar.continuous_at' ξ).continuousAt.comp hc₁c).norm
    refine h1.eventually (gt_mem_nhds ?_)
    have : (c₁ 0).at' ξ = 0 := congrFun hc₁0 _
    change ‖(c₁ 0).at' ξ‖ < 1 / 2
    rw [this, norm_zero]; norm_num
  let a : F.Param → GluingPar β.X := fun w =>
    if h : ∃ a : GluingPar β.X, IsDetachPar y (c₁ w) (GluingProfile.logarithmic.par a) then h.choose else 0
  have ha : ∀ w, (∀ ξ, ‖(c₁ w).at' ξ‖ < 1 / 2) → IsDetachPar y (c₁ w) (GluingProfile.logarithmic.par (a w)) := fun w hw => by
    have h1 := exists_gluingPar (x := y) hw
    have h2 : a w = h1.choose := dif_pos h1
    rw [h2]; exact h1.choose_spec
  let T : F.Param → DomainPar 𝒟 β.marks := fun w =>
    (a w, if h : 𝒟.AgreesOn (κ (v w)) then ⟨κ (v w), h⟩ else ⟨β.X.j, fun _ _ _ => rfl⟩, Subtype.val)
  have hT2 : ∀ w, 𝒟.AgreesOn (κ (v w)) → (T w).2.1.1 = κ (v w) := fun w hw => congrArg Subtype.val (dif_pos hw)
  have hagw : ∀ᶠ w in 𝓝 (0 : F.Param), 𝒟.AgreesOn (κ (v w)) ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, (κ (v w)).J q = β.X.j.J q :=
    hvc.eventually (by rw [hv0]; exact hag)
  have hκw : ∀ᶠ w in 𝓝 (0 : F.Param), SmoothJ κ (v w) := hvc.eventually (by rw [hv0]; exact hκs)
  have hT0 : T 0 = (0, ⟨β.X.j, fun _ _ _ => rfl⟩, Subtype.val) := by
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) (Prod.ext (Subtype.ext ?_) rfl)
    · obtain ⟨x, rfl⟩ := nodeOf_surjective e
      have h1 := ha 0 hsmall.self_of_nhds
      have h2 : ∀ ξ, (c₁ 0).at' ξ = 0 := fun ξ => congrFun hc₁0 _
      refine (GluingProfile.logarithmic.par_val (a 0) (nodeOf x)).symm.trans (Eq.trans (?_ : _ = (0 : ℂ)) rfl)
      change (GluingProfile.logarithmic.par (a 0)).at' x = 0
      by_cases hx : x.1 = y ∨ (partner x).1 = y
      · rw [h1.of_eq hx, h2, zero_mul, zero_div]
      · rw [h1.of_ne hx, h2]
    · refine (hT2 0 hagw.self_of_nhds.1).trans ?_
      rw [hv0]; exact hκ0
  -- the conditions near the centre
  have hgood := (hevw.and (hsmall.and (hagw.and hκw))).eventually_nhds
  have hval : ContinuousAt (Subtype.val : F.O → F.Param) 0 := continuousAt_subtype_val
  have hgoodO : ∀ᶠ o : F.O in 𝓝 0, ∀ᶠ w in 𝓝 o.1, IsGluedGermAt (F.𝒟.pull g) 𝒟₁ Z (sumFamily y κ) ν lam c' f (t w) ∧
      (∀ ξ, ‖(c₁ w).at' ξ‖ < 1 / 2) ∧ (𝒟.AgreesOn (κ (v w)) ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, (κ (v w)).J q = β.X.j.J q) ∧
        SmoothJ κ (v w) := hval.eventually hgood
  -- the inclusion after the contraction
  let P : ∀ w, (𝒟.Glued (GluingProfile.logarithmic.par (T w).1) → 𝒟₁.Glued (c₁ w)) → Prop := fun w E' =>
    DetachesTo h (c₁ w) (GluingProfile.logarithmic.par (T w).1) E' ∧ ∃ (hk : 𝒟.AgreesOn (κ (v w)))
      (hk₁ : 𝒟₁.AgreesOn ((κ (v w)).sum jStd)), StabilizesTo ((attachMarked β y).glue 𝒟₁ (c₁ w) ((κ (v w)).sum jStd) hk₁)
        (β.glue 𝒟 (GluingProfile.logarithmic.par (T w).1) (κ (v w)) hk) E'
  have hne₁ : ∀ w, Nonempty (𝒟₁.Glued (c₁ w)) := fun w => glued_nonempty 𝒟₁ _
  let E' : ∀ w, 𝒟.Glued (GluingProfile.logarithmic.par (T w).1) → 𝒟₁.Glued (c₁ w) := fun w =>
    if h : ∃ E', P w E' then h.choose else fun _ => (hne₁ w).some
  have hE' : ∀ w, (∀ ξ, ‖(c₁ w).at' ξ‖ < 1 / 2) →
      (𝒟.AgreesOn (κ (v w)) ∧ ∀ q ∈ ψ.symm '' closedBall 0 1, (κ (v w)).J q = β.X.j.J q) → P w (E' w) := fun w h1 h2 => by
    obtain ⟨E₀, h3, h4⟩ := exists_stabilizesTo_glued h hy hoff (c₁ w) (ha w h1) h2.1 h2.2 (attach_agreesOn h h2.1 h2.2)
    have h5 : ∃ E', P w E' := ⟨E₀, h3, h2.1, _, h4⟩
    have h6 : E' w = h5.choose := dif_pos h5
    rw [h6]; exact h5.choose_spec
  -- the inverse of the isomorphisms
  have hne₀ : ∀ w, Nonempty ((F.𝒟.pull g).Glued (t w).2) := fun w => glued_nonempty (F.𝒟.pull g) _
  let r : ∀ w, 𝒟₁.Glued (c₁ w) → (F.𝒟.pull g).Glued (t w).2 := fun w => @invFun _ _ (hne₀ w) (f (t w))
  have hrφ : ∀ w {k' : AlmostComplexStructure E2 (attach β.X y).S} {hk' : 𝒟₁.AgreesOn k'}
      (φ : ((F.𝒟.pull g).glueC (t w).2 (t w).1.1 (t w).1.2).Iso (𝒟₁.glueC (c₁ w) k' hk')), (∀ ζ, φ.φ ζ = f (t w) ζ) →
      ∀ ζ, r w ζ = φ.φ.symm ζ := fun w k' hk' φ hφ ζ => by
    have hinj : Injective (f (t w)) := fun a b hab => φ.φ.injective ((hφ a).trans (hab.trans (hφ b).symm))
    have e : f (t w) (φ.φ.symm ζ) = ζ := (hφ _).symm.trans (φ.φ.apply_symm_apply ζ)
    have := @leftInverse_invFun _ _ (hne₀ w) _ hinj (φ.φ.symm ζ)
    exact (congrArg (r w) e).symm.trans this
  refine hasStabilizationGerm_of_family (T := fun o : F.O => T o.1) hβ hF' hT0 ?_
    (fun o ζ => (Ψ o).φ (r o.1 (E' o.1 ζ))) ?_
  · -- the parameters are smooth
    filter_upwards [hgoodO] with o ho
    obtain ⟨b1, b2, -⟩ := hsm o (ho.mono fun w hw => hw.1)
    refine ⟨T, ⟨?_, ?_, fun i => contMDiffAt_const⟩, Eventually.of_forall fun _ => rfl⟩
    · exact contDiffAt_detachPar b2 (ho.mono fun w hw => ha w hw.2.1)
    · have h1 : SmoothJ (fun w => κ (v w)) o.1 := SmoothFamilyAt.comp (τ := v) ho.self_of_nhds.2.2.2 b1
      refine smoothJ_congr_germ h1 ?_
      filter_upwards [ho] with w hw using hT2 w hw.2.2.1.1
  · filter_upwards [hgoodO] with o ho
    obtain ⟨g1, g2, g3, -⟩ := ho.self_of_nhds
    obtain ⟨b1, b2, b3⟩ := hsm o (ho.mono fun w hw => hw.1)
    obtain ⟨hk', φ, hφ⟩ := g1.iso
    obtain ⟨p1, hk, hk₁, p2⟩ := hE' o.1 g2 g3
    refine ⟨?_, ?_⟩
    · -- the stabilization
      let φM : MarkedSurface.Iso ((attachMarked β y).glue (F.𝒟.pull g) (t o.1).2 (t o.1).1.1 (t o.1).1.2)
          ((attachMarked β y).glue 𝒟₁ (c₁ o.1) ((κ (v o.1)).sum jStd) hk₁) := ⟨φ, fun l => by
        refine (image_image _ _ _).trans (image_congr fun p hp => (hφ _).trans (g1.fix p (hmZ (mem_iUnion.2 ⟨l, hp⟩)) ?_))
        intro x hx
        have h1 : Φ.φ p ∈ (α.eraseSet S).P l := by rw [← Φ.2 l]; exact ⟨p, hp, rfl⟩
        exact disjoint_left.1 F.off_marks (SmallDiskStructure.mem_union.2 ⟨_, mem_cdisk_pull.1 hx⟩)
          (marks_eraseSet_subset (mem_iUnion.2 ⟨l, h1⟩))⟩
      let ΨM : MarkedSurface.Iso ((attachMarked β y).glue (F.𝒟.pull g) (t o.1).2 (t o.1).1.1 (t o.1).1.2)
          ((F.surf .logarithmic o).eraseSet S) := ⟨Ψ o, fun l => by
        have hd : ∀ p ∈ (attachMarked β y).P l, p ∈ (F.𝒟.pull g).dom (t o.1).2 := fun p hp =>
          SmallDiskStructure.mem_dom_of_not_mem fun x hx => by
            have h1 : Φ.φ p ∈ (α.eraseSet S).P l := by rw [← Φ.2 l]; exact ⟨p, hp, rfl⟩
            exact disjoint_left.1 F.off_marks (SmallDiskStructure.mem_union.2 ⟨_, mem_cdisk_pull.1
              (SmallDiskStructure.disk_subset_cdisk _ _ hx)⟩) (marks_eraseSet_subset (mem_iUnion.2 ⟨l, h1⟩))
        have h2 : (Ψ o).φ '' ((F.𝒟.pull g).proj (t o.1).2 '' (attachMarked β y).P l) =
            F.𝒟.proj (F.c .logarithmic o) '' (α.eraseSet S).P l := by
          rw [← Φ.2 l]
          exact (image_image _ _ _).trans ((image_congr fun p hp => (hΨ o p (hd p hp)).2).trans (image_image _ _ _).symm)
        refine h2.trans ?_
        by_cases hl : l ∈ S
        · exact ((congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c .logarithmic o) '' A) (eraseSet_P_of_mem hl)).trans
            (image_empty _)).trans (eraseSet_P_of_mem (α := F.surf .logarithmic o) hl).symm
        · exact (congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c .logarithmic o) '' A) (eraseSet_P_of_notMem hl)).trans
            (eraseSet_P_of_notMem (α := F.surf .logarithmic o) hl).symm⟩
      obtain ⟨g₀, hg₀⟩ := exists_iso_domSurf (κ := .logarithmic) hβ (T o.1) rfl hk (hT2 o.1 g3.1)
      have q1 := (p2.iso_left (φM.symm.trans ΨM)).iso_right g₀
      have e : (fun ζ => (Ψ o).φ (r o.1 (E' o.1 ζ))) = ((φM.symm.trans ΨM).φ ∘ E' o.1) ∘ g₀.φ := funext fun ζ =>
        (congrArg (Ψ o).φ (hrφ o.1 φ hφ _)).trans (congrArg (fun ζ' => (Ψ o).φ (φ.φ.symm (E' o.1 ζ'))) (hg₀ ζ).symm)
      rw [e]; exact q1
    · -- continuity
      have hcv : ContinuousAt (Subtype.val : F.O → F.Param) o := continuousAt_subtype_val
      have hc₁o : ContinuousAt c₁ o.1 := Topology.IsInducing.subtypeVal.continuousAt_iff.2 b2.continuousAt
      have k1 : PartContinuousAt 𝒟 𝒟₁ (fun w => GluingProfile.logarithmic.par (T w).1) c₁ E' o.1 :=
        partContinuousAt_of_detachesTo h (ha o.1 g2) (ho.mono fun w hw => (hE' w hw.2.1 hw.2.2.1).1) hc₁o
      have hcore : CoreSmoothAt 𝒟₁ (F.𝒟.pull g) id c₁ (fun w => (t w).2) r o.1 := by
        refine CoreSmoothAt.inv b3 continuousAt_id (continuousAt_snd.comp (htc o)) ⟨_, b2, Eventually.of_forall fun _ => rfl⟩ φ.φ
          (fun ζ => (hφ ζ).symm) (fun p hp hn => ?_) ?_
        · have h6 : ((F.𝒟.pull g).proj _ p : (F.𝒟.pull g).Glued (t o.1).2) ∈ nodalPts ((F.𝒟.pull g).glueC (t o.1).2 (t o.1).1.1 (t o.1).1.2) :=
            (mem_nodalPts_glueC (t o.1).1.2).2 ⟨⟨p, hn⟩, (nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩
          obtain ⟨x, h7, h8⟩ := (mem_nodalPts_glueC hk').1 ((mem_nodalPts_iso φ).2 h6)
          exact ⟨x.1, (nodal_mem_dom_iff x).2 h7, x.2, h8.trans (hφ _)⟩
        · filter_upwards [ho] with w hw ζ
          obtain ⟨hk'', φ', hφ'⟩ := hw.1.iso
          exact (hrφ w φ' hφ' _).trans ((congrArg φ'.φ.symm (hφ' ζ).symm).trans (φ'.φ.symm_apply_apply ζ))
      have k2 : PartContinuousAt 𝒟 (F.𝒟.pull g) (fun w => GluingProfile.logarithmic.par (T w).1) (fun w => (t w).2)
          (fun w ζ => r w (E' w ζ)) o.1 := by
        refine PartContinuousAt.coreContinuousAt_comp (hcore.coreContinuousAt continuousAt_id) k1 fun ζ hζ => ?_
        have h1 := (isNode_iff hk').1 hζ
        refine (isNode_iff (t o.1).1.2).2 ?_
        rw [hrφ o.1 φ hφ]
        exact (mem_nodalPts_iso φ.symm).2 h1
      have k3 : CoreContinuousAt (F.𝒟.pull g) F.𝒟 (fun o : F.O => (t o.1).2) (F.c .logarithmic) (fun o => (Ψ o).φ) o := by
        refine (coreSmoothAt_of_proj (θ := (Subtype.val : F.O → F.Param)) g (Eventually.of_forall fun o' p hp => hΨ o' p hp)
          ?_).coreContinuousAt hcv
        exact continuousAt_snd.comp (ContinuousAt.comp (g := t) (htc o) hcv)
      refine PartContinuousAt.coreContinuousAt_comp k3 (PartContinuousAt.pullback (s := (Subtype.val : F.O → F.Param))
        (t₁ := o) k2 hcv) fun ζ hζ => ?_
      exact (isNode_iff (F.agreesOn o)).2 ((mem_nodalPts_iso (Ψ o)).2 ((isNode_iff (t o.1).1.2).1 hζ))

/-! ## 5. One marked point -/

/-- **One marked point is forgotten** (Lemma 2.17, Proposition 2.18): let `α` be stable, let `z` be the marked point with the
label `l`, and let `2g + m ≥ 3` for the number `m` of the other marked points.  Then the stabilizations of the surfaces of a
uniformizing family of `α` without the marked point with the label `l` are near the centre the members of a uniformizing
family, with smooth parameters. -/
theorem exists_hasStabilizationGerm_single (hU : HasUniversalFamilies L .logarithmic) {α : MarkedSurface L} {l : L}
    {z : α.X.S} (hα : α.Admissible) (hst : α.IsStable) (hz : α.P l = {z})
    (h3 : 3 ≤ 2 * α.X.arithGenus + (α.eraseSet {l}).marks.ncard) (F : LocalFamily α) :
    ∃ (γ : MarkedSurface L) (F' : LocalFamily γ), IsUniversalFamily .logarithmic F' ∧
      HasStabilizationGerm .logarithmic F F' {l} := by
  have hα' := hα.eraseSet {l}
  by_cases hs : HasStableComponents α.X (α.eraseSet {l}).marks
  · obtain ⟨F', hF'⟩ := hU _ hα' (isStable_of_components hα' hs)
    exact ⟨_, F', hF', hasStabilizationGerm_of_isStable hα hF'.universal⟩
  simp only [HasStableComponents, not_forall, not_not] at hs
  obtain ⟨x, hx⟩ := hs
  have hx : IsUnstableOn α.X (α.eraseSet {l}).marks (connectedComponent x) := hx
  have hzm : z ∈ α.marks := mem_iUnion.2 ⟨l, by rw [hz]; rfl⟩
  have hmz : α.marks ⊆ insert z (α.eraseSet {l}).marks := fun p hp => by
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hp
    by_cases h : l' ∈ ({l} : Set L)
    · obtain rfl : l' = l := h
      rw [hz] at hl'; exact Or.inl hl'
    · exact Or.inr (mem_iUnion.2 ⟨l', mem_eraseSet.2 ⟨h, hl'⟩⟩)
  have hzx : z ∈ connectedComponent x := by
    by_contra hcon
    refine hasStableComponents_of_isStable hα hst x ?_
    have e : (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x =
        ((α.eraseSet {l}).marks ∪ α.X.nodalPts) ∩ connectedComponent x := by
      ext p
      constructor
      · rintro ⟨hp | hp, hpx⟩
        · rcases hmz hp with rfl | hp
          · exact absurd hpx hcon
          · exact ⟨Or.inl hp, hpx⟩
        · exact ⟨Or.inr hp, hpx⟩
      · rintro ⟨hp | hp, hpx⟩
        · exact ⟨Or.inl (marks_eraseSet_subset hp), hpx⟩
        · exact ⟨Or.inr hp, hpx⟩
    change IsUnstableOn α.X α.marks (connectedComponent x)
    rw [IsUnstableOn, e]; exact hx
  have hne : connectedComponent x ≠ univ := fun e => by
    have := le_two_of_unstable hα' hx e
    have h3' : 3 ≤ 2 * (α.eraseSet {l}).X.arithGenus + (α.eraseSet {l}).marks.ncard := h3
    omega
  have hsx : SimplyConnectedSpace (connectedComponent x) ∧
      (((α.eraseSet {l}).marks ∪ nodalPts α.X) ∩ connectedComponent x).ncard ≤ 2 := by
    rcases hx with hx | ⟨-, hx⟩
    · exact hx
    · refine absurd (eq_univ_of_isClopen_saturated ⟨isClosed_connectedComponent, p1ut_isOpen_comp α.X x⟩
        ⟨x, mem_connectedComponent⟩ fun a b hab ha => ?_) hne
      exact absurd (⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩ :
        a ∈ ((α.eraseSet {l}).marks ∪ nodalPts α.X) ∩ connectedComponent x) fun h => (Set.eq_empty_iff_forall_notMem.1 hx) a h
  obtain ⟨β, y, Φ, h1, h2⟩ := exists_attach_of_unstable (α := α.eraseSet {l}) hα' hsx.1 hsx.2 hne
  obtain ⟨hβ, hβs⟩ := isStable_of_attachMarked hα hst hz h2 Φ (by rw [h1]; exact hzx)
  obtain ⟨F', hF'⟩ := hU β hβ hβs
  exact ⟨β, F', hF', hasStabilizationGerm_of_attach hβ hβs Φ hF'.universal⟩

end GWMemoir.General
