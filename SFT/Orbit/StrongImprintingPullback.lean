import SFT.Orbit.StrongImprinting

/-!
Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), Definition 5.8 and Theorem 5.9; the situation of *Notes II*
(arXiv 1808.04939), §3.7, where the strong bundle over the glued space is a pull-back.

# SB-imprinting by a pull-back bundle

Let `B` be a strong bundle `P : Y → X`.

* `SFT.isStrongBundleMapOn_to_pullback`: the universal property of the pull-back bundle `f*Y → Z` for strong bundle maps
  over an open set: `Λ` is a strong bundle map covering `l` if `l` is sc-smooth and `P' ∘ Λ` is a strong bundle map
  covering `f ∘ l`, where `P' : f*Y → Y`.  `SFT.isStrongBundleMapOn_to_pullback_iff` is the equivalence.
* `SFT.isSBImprintedStructure_pullback`: if `π : Z → X` imprints the M-polyfold structure of `X`, then `(P', π)` is an
  SB-imprinting of `π*Y → Z` onto `P : Y → X`, and imprints `B`.  So for a strong bundle over an imprinted M-polyfold, a
  map out of `Y` is a strong bundle map iff its composition with `P' : π*Y → Y` is, and maps into `Y` can be tested with
  the sections `y ↦ (H(P(y)), y)`.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle

noncomputable section

namespace SFT

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {PZ : MPolyfold Z}
  {f : Z → X} [ParacompactSpace (pullbackSpace P f)]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {p' : Y' → X'}
  [∀ x, AddCommGroup (p' ⁻¹' {x})] [∀ x, Module ℝ (p' ⁻¹' {x})]

/-- **The universal property of the pull-back bundle** for strong bundle maps over an open set `U`: `Λ` is a strong
bundle map into `f*Y` covering `l`, if `l` is sc-smooth on `U` and `P' ∘ Λ` is a strong bundle map covering
`f ∘ l`. -/
theorem isStrongBundleMapOn_to_pullback (B : StrongBundle PX P) (hf : PZ.IsScSmoothMap PX f)
    {B' : StrongBundle PX' p'} {l : X' → Z} {Λ : Y' → pullbackSpace P f} {U : Set X'}
    (hl : PX'.IsScSmoothOn PZ l U) (hcov : ∀ z, p' z ∈ U → pullbackProj P f (Λ z) = l (p' z))
    (hΛ : IsStrongBundleMapOn B' B (f ∘ l) (pullbackProj' P f ∘ Λ) U) :
    IsStrongBundleMapOn B' (B.pullback hf) l Λ U := by
  refine isStrongBundleMapOn_of_rep hl.isOpen (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨L, hL⟩ := hΛ.fiber_linear x hx
    refine ⟨((pullbackFiberCLE (P := P) (f := f) (l x)).symm.toLinearEquiv.toLinearMap).comp L, fun v => ?_⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have h1 := hcov v (by rw [show p' v = x from v.2]; exact hx)
      rw [show p' v = x from v.2] at h1
      exact h1.symm
    · exact hL v
  · obtain ⟨z, rfl⟩ := B'.surjective x
    obtain ⟨c, hc, hzc⟩ := B'.atlas.cover z
    obtain ⟨d, hd, hq⟩ := PullbackChartData.exists_mem_atlas B hf (Λ z)
    have hto : IsOpen ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source) :=
      (hl.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (hl.isOpen.inter c.φ.isOpen_source) d.ψ.isOpen_source
    have hts : (U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source ⊆ c.φ.source := fun _ hx => hx.1.2
    have hrep := hΛ.isStrongRep hc hd hto hts (fun _ hx => hx.1.1) fun x hx => d.mapsTo hx.2
    have hbase := hl.smooth c.φ d.ψ c.isChart d.isChart _ hto (fun x hx => hx.1) fun x hx => hx.2
    have hbO : IsScRetract c.φ.model.E c.φ.model.C (c.φ '' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source)) :=
      c.φ.isScRetract_image hts hto
    have hsrc : ∀ z, p' z ∈ (U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source → z ∈ c.toPartialEquiv.source :=
      fun z hz => c.mem_source_of_mem_base (hts hz)
    have hΛs : ∀ z', p' z' ∈ (U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source →
        Λ z' ∈ (d.toChart (Λ z)).toPartialEquiv.source := fun z' hz' => by
      change pullbackProj P f (Λ z') ∈ d.ψ.source
      rw [hcov z' hz'.1.1]; exact hz'.2
    -- the value of the representative
    have hval : ∀ z', p' z' ∈ (U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source → d.toChart (Λ z) (Λ z') =
        (d.ψ (l (c.φ.symm (c z').1)), (d.c (pullbackProj' P f (Λ z'))).2) := fun z' hz' => by
      rw [c.covers z' (hsrc z' hz'), c.φ.symm_apply_apply (hts hz'), ← hcov z' hz'.1.1]
      rfl
    refine ⟨c, hc, d.toChart (Λ z), B.toChart_mem_pullback_atlas hf hd (Λ z), _, hto,
      ⟨⟨hx, c.mem_base_of_mem_source hzc⟩, ?_⟩, hts, fun _ hx => hx.1.1, fun _ hx => hx.2, ?_, ?_,
      fun z' hz' hr => hrep.range z' hz' hr⟩
    · rw [mem_preimage, ← hcov z hx]; exact hq
    · have hO := c.isScRetract_image_preimage hts hto
      have hfst : IsScSmoothRetractMap (c.φ.model.E.prod c.F) (c.φ.model.C ×ˢ univ)
          (c.toPartialEquiv '' (p' ⁻¹' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source))) c.φ.model.E c.φ.model.C
          (c.φ '' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source)) Prod.fst :=
        (c.φ.model.E.prodFstOp c.F).isScSmoothRetractMap hO (by
          rintro _ ⟨z', hz', rfl⟩
          exact ⟨p' z', hz', (c.covers z' (hsrc z' hz')).symm⟩)
      have hsnd : IsScSmoothRetractMap (d.c.φ.model.E.prod d.c.F) (d.c.φ.model.C ×ˢ univ) d.c.K
          d.c.F univ univ Prod.snd :=
        (d.c.φ.model.E.prodSndOp d.c.F).isScSmoothRetractMap d.c.isScRetract (mapsTo_univ _ _)
      refine (IsScSmoothRetractMap.scPair (hbase.comp hfst hbO) (hsnd.comp hrep.zero d.c.isScRetract)
        ?_).congr ?_
      · rintro _ ⟨z', hz', rfl⟩
        have h1 : d.toChart (Λ z) (Λ z') ∈ (d.toChart (Λ z)).K := by
          rw [← StrongBundleChart.image_source]; exact ⟨_, hΛs z' hz', rfl⟩
        rw [hval z' hz'] at h1
        change (d.ψ (l (c.φ.symm (c z').1)),
          (d.c (pullbackProj' P f (Λ (c.toPartialEquiv.symm (c z'))))).2) ∈ (d.toChart (Λ z)).K
        rw [c.toPartialEquiv.left_inv (hsrc z' hz')]; exact h1
      · rintro _ ⟨z', hz', rfl⟩
        change (d.ψ (l (c.φ.symm (c z').1)),
          (d.c (pullbackProj' P f (Λ (c.toPartialEquiv.symm (c z'))))).2) =
            d.toChart (Λ z) (Λ (c.toPartialEquiv.symm (c z')))
        rw [c.toPartialEquiv.left_inv (hsrc z' hz'), hval z' hz']
    · have hO := c.isScRetract_one_image_preimage hts hto
      have hfst : IsScSmoothRetractMap (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ)
          (strongShiftOne (c.toPartialEquiv '' (p' ⁻¹' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source))))
          c.φ.model.E c.φ.model.C (c.φ '' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source)) Prod.fst :=
        (c.φ.model.E.prodFstOp c.F.shift).isScSmoothRetractMap hO (by
          rintro p ⟨z', hz', hzp⟩
          exact ⟨p' z', hz', ((c.covers z' (hsrc z' hz')).symm).trans (congrArg Prod.fst hzp)⟩)
      have hsnd : IsScSmoothRetractMap (d.c.φ.model.E.prod d.c.F.shift) (d.c.φ.model.C ×ˢ univ)
          (strongShiftOne d.c.K) d.c.F.shift univ univ Prod.snd :=
        (d.c.φ.model.E.prodSndOp d.c.F.shift).isScSmoothRetractMap d.c.isScRetract_one (mapsTo_univ _ _)
      have key : ∀ p : (c.φ.model.E.prod c.F.shift) 0, p ∈ strongShiftOne (c.toPartialEquiv ''
          (p' ⁻¹' ((U ∩ c.φ.source) ∩ l ⁻¹' d.ψ.source))) →
          ((d.ψ (l (c.φ.symm p.1)), (shiftFiber (d.c ∘ (pullbackProj' P f ∘ Λ) ∘ c.toPartialEquiv.symm) p).2) :
            (d.ψ.model.E.prod d.c.F.shift) 0) =
            shiftFiber (d.toChart (Λ z) ∘ Λ ∘ c.toPartialEquiv.symm) p := by
        rintro p ⟨z', hz', hzp⟩
        rw [shiftFiber_rep c d.c (pullbackProj' P f ∘ Λ) (hsrc z' hz') hzp,
          shiftFiber_rep c (d.toChart (Λ z)) Λ (hsrc z' hz') hzp, hval z' hz', hzp]
        rfl
      refine (IsScSmoothRetractMap.scPair (hbase.comp hfst hbO) (hsnd.comp hrep.one d.c.isScRetract_one)
        ?_).congr key
      intro p hp
      have h2 := key p hp
      obtain ⟨z', hz', hzp⟩ := hp
      change ((d.ψ (l (c.φ.symm p.1)),
        (shiftFiber (d.c ∘ (pullbackProj' P f ∘ Λ) ∘ c.toPartialEquiv.symm) p).2) :
          (d.ψ.model.E.prod d.c.F.shift) 0) ∈ strongShiftOne (d.toChart (Λ z)).K
      rw [h2, shiftFiber_rep c (d.toChart (Λ z)) Λ (hsrc z' hz') hzp]
      have hr := hrep.range z' hz' (by rw [hzp]; exact ⟨p.2, rfl⟩)
      change ((d.toChart (Λ z) (Λ z')).1, d.c.F.toBase 1 (Function.invFun (d.c.F.toBase 1)
        (d.toChart (Λ z) (Λ z')).2)) ∈ (d.toChart (Λ z)).K
      rw [Function.invFun_eq (show (d.toChart (Λ z) (Λ z')).2 ∈ range (d.c.F.toBase 1) from hr),
        ← StrongBundleChart.image_source]
      exact ⟨Λ z', hΛs z' hz', rfl⟩

/-- A map into `f*Y` is a strong bundle map over `U` covering `l` iff `l` is sc-smooth, the map covers `l`, and its
composition with `P' : f*Y → Y` is a strong bundle map covering `f ∘ l`. -/
theorem isStrongBundleMapOn_to_pullback_iff (B : StrongBundle PX P) (hf : PZ.IsScSmoothMap PX f)
    {B' : StrongBundle PX' p'} {l : X' → Z} {Λ : Y' → pullbackSpace P f} {U : Set X'} :
    IsStrongBundleMapOn B' (B.pullback hf) l Λ U ↔ PX'.IsScSmoothOn PZ l U ∧
      (∀ z, p' z ∈ U → pullbackProj P f (Λ z) = l (p' z)) ∧
        IsStrongBundleMapOn B' B (f ∘ l) (pullbackProj' P f ∘ Λ) U :=
  ⟨fun h => ⟨h.isScSmoothOn_base, fun _ hz => h.covers hz,
    (isStrongBundleMapOn_univ.2 (B.isStrongBundleMap_pullbackProj' hf)).comp h (mapsTo_univ _ _)⟩,
    fun h => isStrongBundleMapOn_to_pullback B hf h.1 h.2.1 h.2.2⟩

/-- **The pull-back bundle along an imprinting is an SB-imprinting**: if `π : Z → X` imprints the structure of `X`, then
`P' : π*Y → Y`, `(z, y) ↦ y`, covering `π`, imprints the strong bundle `P : Y → X`, with the local sections
`y ↦ (H(P(y)), y)`. -/
theorem isSBImprintedStructure_pullback (B : StrongBundle PX P) (h : IsImprintedStructure PZ f PX) :
    IsSBImprintedStructure (B.pullback h.isScSmoothMap) f (pullbackProj' P f) B where
  isStrongBundleMapOn := isStrongBundleMapOn_univ.2 (B.isStrongBundleMap_pullbackProj' h.isScSmoothMap)
  exists_section x := by
    classical
    obtain ⟨V, H, hx, hs, hr⟩ := h.exists_section x
    obtain ⟨y₀, hy₀⟩ := B.surjective x
    have hmem : ∀ y, P y ∈ V → P y = f (H (P y)) := fun y hy => (hr _ hy).symm
    set Hs : Y → pullbackSpace P f := fun y =>
      if hy : P y ∈ V then ⟨(H (P y), y), hmem y hy⟩ else ⟨(H (P y₀), y₀), hmem y₀ (by rw [hy₀]; exact hx)⟩
      with hHs
    have hval : ∀ y, P y ∈ V → (Hs y : Z × Y) = (H (P y), y) := fun y hy => by
      rw [hHs]; dsimp only; rw [dif_pos hy]
    refine ⟨V, H, Hs, hx, isStrongBundleMapOn_to_pullback B h.isScSmoothMap hs
      (fun y hy => congrArg Prod.fst (hval y hy)) ?_, hr, fun y hy => congrArg Prod.snd (hval y hy)⟩
    exact (isStrongBundleMapOn_id B hs.isOpen).congr (fun y hy => (hr y hy).symm)
      fun y hy => (congrArg Prod.snd (hval y hy)).symm

theorem isSBImprinting_pullback (B : StrongBundle PX P) (h : IsImprintedStructure PZ f PX) :
    IsSBImprinting (B.pullback h.isScSmoothMap) P f (pullbackProj' P f) :=
  (isSBImprintedStructure_pullback B h).isSBImprinting

end SFT
