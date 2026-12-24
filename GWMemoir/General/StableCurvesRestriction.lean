import GWMemoir.General.StableCurvesOrbifold

/-!
# Restriction of uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12, Theorems 2.13 and 2.19.

* `LocalFamily.restrict`: the family over a smaller invariant open set of parameters; **`IsUniformizing.restrict`**,
  **`ShortUniversalProperty.restrict`**: it is again uniformizing, with the universal property.
* **`IsUniversalFamily.exists_within`**: a uniformizing family with all its classes in a given neighbourhood of `[α]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure NodalSurface LocalFamily

variable {L : Type} {κ : GluingProfile} {α : MarkedSurface L}

/-! ## 1. Restriction of a family -/

/-- **The family over a smaller invariant open set of parameters.** -/
def LocalFamily.restrict (F : LocalFamily α) (V : Set F.Param) (hV : IsOpen V) (h0 : (0 : F.Param) ∈ V) (hVO : V ⊆ F.O)
    (hinv : ∀ g : α.Aut, ∀ o ∈ V, F.act g o ∈ V) : LocalFamily α where
  toGluingData := F.toGluingData
  O := V
  isOpen_O := hV
  zero_mem := h0
  subset := hVO.trans F.subset
  invariant := hinv

section Restrict

variable {F : LocalFamily α} {V : Set F.Param} (hV : IsOpen V) (h0 : (0 : F.Param) ∈ V) (hVO : V ⊆ F.O)
  (hinv : ∀ g : α.Aut, ∀ o ∈ V, F.act g o ∈ V)

/-- The inclusion of the parameters. -/
def LocalFamily.inclO (o : (F.restrict V hV h0 hVO hinv).O) : F.O := ⟨o.1, hVO o.2⟩

lemma LocalFamily.continuous_inclO : Continuous (F.inclO hV h0 hVO hinv) := continuous_subtype_val.subtype_mk _

lemma LocalFamily.isOpenEmbedding_inclO : Topology.IsOpenEmbedding (F.inclO hV h0 hVO hinv) := by
  have h1 : Topology.IsOpenEmbedding (Subtype.val : F.O → F.Param) := F.isOpen_O.isOpenEmbedding_subtypeVal
  refine Topology.IsOpenEmbedding.of_comp _ h1 ?_
  exact hV.isOpenEmbedding_subtypeVal

/-- The inclusion of the frozen parameters. -/
def LocalFamily.inclFrozen (o₀ : (F.restrict V hV h0 hVO hinv).O) (t : (F.restrict V hV h0 hVO hinv).FrozenPar o₀) :
    F.FrozenPar (F.inclO hV h0 hVO hinv o₀) := ⟨t.1, hVO t.2⟩

lemma LocalFamily.continuous_inclFrozen (o₀ : (F.restrict V hV h0 hVO hinv).O) :
    Continuous (F.inclFrozen hV h0 hVO hinv o₀) := continuous_subtype_val.subtype_mk _

/-- The restriction of a frozen family. -/
def LocalFamily.FrozenFamily.restrict {o₀ : (F.restrict V hV h0 hVO hinv).O}
    (S : F.FrozenFamily κ (F.inclO hV h0 hVO hinv o₀)) : (F.restrict V hV h0 hVO hinv).FrozenFamily κ o₀ where
  k := S.k
  k_zero := S.k_zero
  smooth := S.smooth
  f t := S.f (F.inclFrozen hV h0 hVO hinv o₀ t)
  iso := by
    have h : Tendsto (F.inclFrozen hV h0 hVO hinv o₀) (𝓝 ((F.restrict V hV h0 hVO hinv).frozenZero o₀))
        (𝓝 (F.frozenZero (F.inclO hV h0 hVO hinv o₀))) :=
      (F.continuous_inclFrozen hV h0 hVO hinv o₀).continuousAt
    exact h.eventually S.iso
  core t p hp := S.core (F.inclFrozen hV h0 hVO hinv o₀ t) p hp
  f_zero p hp := S.f_zero p hp
  coreSmooth p₀ hp hp' := by
    obtain ⟨G, h1, h2, h3⟩ := S.coreSmooth p₀ hp hp'
    refine ⟨G, h1, h2, ?_⟩
    have h4 : ContinuousAt (fun z : (F.restrict V hV h0 hVO hinv).FrozenPar o₀ × α.X.S =>
        (F.inclFrozen hV h0 hVO hinv o₀ z.1, z.2)) ((F.restrict V hV h0 hVO hinv).frozenZero o₀, p₀) :=
      (((F.continuous_inclFrozen hV h0 hVO hinv o₀).comp continuous_fst).prodMk continuous_snd).continuousAt
    exact h4.eventually h3

/-- **The restriction of a uniformizing family is uniformizing.** -/
theorem IsUniformizing.restrict (h : IsUniformizing κ F) : IsUniformizing κ (F.restrict V hV h0 hVO hinv) where
  adm := h.adm
  stable o := h.stable (F.inclO hV h0 hVO hinv o)
  isOpenMap := by
    have h1 := h.isOpenMap.comp (F.isOpenEmbedding_inclO hV h0 hVO hinv).isOpenMap
    exact h1
  continuous := by
    have h1 := h.continuous.comp (F.continuous_inclO hV h0 hVO hinv)
    exact h1
  iso o o' φ := by
    obtain ⟨g, h1, h2⟩ := h.iso (F.inclO hV h0 hVO hinv o) (F.inclO hV h0 hVO hinv o') φ
    have h3 : o'.1 = F.act g o.1 := congrArg Subtype.val h1
    exact ⟨g, Subtype.ext h3, h2⟩
  kodaira o₀ := by
    obtain ⟨S, h1, h2⟩ := h.kodaira (F.inclO hV h0 hVO hinv o₀)
    refine ⟨S.restrict hV h0 hVO hinv, ?_, ?_⟩
    · exact h1
    · exact h2

section Lift

variable {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} {ℓ : I → L}
  (μ : DomainPar 𝒟' I → F.O) (f : ∀ t : DomainPar 𝒟' I, 𝒟'.Glued (κ.par t.1) → F.𝒟.Glued (F.c κ (μ t)))
  (o₀ : (F.restrict V hV h0 hVO hinv).O)

open Classical in
/-- The parameter and the map in the restricted family. -/
def LocalFamily.liftPair (t : DomainPar 𝒟' I) : Σ o : (F.restrict V hV h0 hVO hinv).O,
    (𝒟'.Glued (κ.par t.1) → (F.restrict V hV h0 hVO hinv).𝒟.Glued ((F.restrict V hV h0 hVO hinv).c κ o)) :=
  if ht : (μ t).1 ∈ V then ⟨⟨(μ t).1, ht⟩, f t⟩
  else ⟨o₀, fun _ => F.𝒟.proj _ (F.𝒟.plumb ((F.restrict V hV h0 hVO hinv).c κ o₀)).nonempty_dom.some⟩

lemma LocalFamily.liftPair_eq {t : DomainPar 𝒟' I} (ht : (μ t).1 ∈ V) :
    F.liftPair hV h0 hVO hinv μ f o₀ t = ⟨⟨(μ t).1, ht⟩, f t⟩ := dif_pos ht

lemma LocalFamily.liftPair_smoothGerm {t : DomainPar 𝒟' I} (ht : (μ t).1 ∈ V) (h : IsSmoothGermAt κ ℓ F μ f t) :
    IsSmoothGermAt κ ℓ (F.restrict V hV h0 hVO hinv) (fun t => (F.liftPair hV h0 hVO hinv μ f o₀ t).1)
      (fun t => (F.liftPair hV h0 hVO hinv μ f o₀ t).2) t := by
  have h1 : ∀ᶠ s in 𝓝 t, (μ s).1 ∈ V :=
    (continuous_subtype_val.continuousAt.comp h.continuousAt).eventually (hV.mem_nhds ht)
  refine ⟨?_, ?_, fun p₀ hp hp' => ?_, fun W _ _ _ τ w₀ hw hτ => ?_⟩
  · change ∃ φ : MarkedSurface.Iso (domSurf κ ℓ t)
      ((F.restrict V hV h0 hVO hinv).surf κ (F.liftPair hV h0 hVO hinv μ f o₀ t).1),
      ∀ ζ : 𝒟'.Glued (κ.par t.1), φ.φ ζ = (F.liftPair hV h0 hVO hinv μ f o₀ t).2 ζ
    rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ ht]
    exact h.iso
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine (continuous_subtype_val.continuousAt.comp h.continuousAt).congr ?_
    filter_upwards [h1] with s hs
    dsimp only [comp_apply]
    rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ hs]
  · obtain ⟨G, a1, a2, a3⟩ := h.coreContinuousAt p₀ hp hp'
    refine ⟨G, a1, a2, ?_⟩
    filter_upwards [a3, (continuousAt_fst (p := (t, p₀))).eventually h1] with z b1 b2
    rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ b2]
    exact b1
  · obtain ⟨c1, c2⟩ := h.smooth W τ w₀ hw hτ
    have c3 : ∀ᶠ w in 𝓝 w₀, (μ (τ w)).1 ∈ V := by
      have := hτ.continuousAt
      rw [ContinuousAt, hw] at this
      exact this.eventually h1
    refine ⟨c1.congr_of_eventuallyEq ?_, fun p₀ hp hp' => ?_⟩
    · filter_upwards [c3] with w hs
      rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ hs]
    · obtain ⟨G, a1, a2, a3⟩ := c2 p₀ hp hp'
      refine ⟨G, a1, a2, ?_⟩
      filter_upwards [a3, (continuousAt_fst (p := (w₀, p₀))).eventually c3] with z b1 b2
      rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ b2]
      exact b1

end Lift

/-- **The restriction of a family with the universal property has the universal property.** -/
theorem ShortUniversalProperty.restrict (h : ShortUniversalProperty κ F) :
    ShortUniversalProperty κ (F.restrict V hV h0 hVO hinv) := by
  intro X' 𝒟' I _ ℓ t₀ ht₀ hs₀ o₀ ψ
  obtain ⟨μ, f, h1, h2, h3⟩ := h X' 𝒟' I ℓ t₀ ht₀ hs₀ (F.inclO hV h0 hVO hinv o₀) ψ
  have ht : (μ t₀).1 ∈ V := by rw [h1]; exact o₀.2
  refine ⟨fun t => (F.liftPair hV h0 hVO hinv μ f o₀ t).1, fun t => (F.liftPair hV h0 hVO hinv μ f o₀ t).2, ?_, ?_, ?_⟩
  · dsimp only
    rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ ht]
    exact Subtype.ext (show (μ t₀).1 = o₀.1 from congrArg Subtype.val h1)
  · intro ζ q hq hζ
    dsimp only
    rw [F.liftPair_eq hV h0 hVO hinv μ f o₀ ht]
    exact h2 ζ q hq hζ
  · have h4 : ∀ᶠ t in 𝓝 t₀, (μ t).1 ∈ V :=
      (continuous_subtype_val.continuousAt.comp h3.self_of_nhds.continuousAt).eventually (hV.mem_nhds ht)
    filter_upwards [h3, h4] with t b1 b2
    exact F.liftPair_smoothGerm hV h0 hVO hinv μ f o₀ b2 b1

/-- **The restriction of a universal uniformizing family.** -/
theorem IsUniversalFamily.restrict (h : IsUniversalFamily κ F) : IsUniversalFamily κ (F.restrict V hV h0 hVO hinv) :=
  ⟨h.toIsUniformizing.restrict hV h0 hVO hinv, fun o => h.short (F.inclO hV h0 hVO hinv o), h.universal.restrict hV h0 hVO hinv⟩

end Restrict

/-- **A uniformizing family at `α` with all its classes in a given open set** which contains `[α]`. -/
theorem IsUniversalFamily.exists_within {F : LocalFamily α} (h : IsUniversalFamily κ F) {W : Set (Moduli L)}
    (hW : IsOpen W) (hα : Moduli.mk α h.adm h.toIsUniformizing.stable_center ∈ W) :
    ∃ (F' : LocalFamily α) (h' : IsUniversalFamily κ F'), ∀ o, F'.cls κ h'.adm h'.stable o ∈ W := by
  let V : Set F.Param := Subtype.val '' (F.cls κ h.adm h.stable ⁻¹' W)
  have hV : IsOpen V := F.isOpen_O.isOpenMap_subtype_val _ (hW.preimage h.continuous)
  have h0 : (0 : F.Param) ∈ V := ⟨0, by rw [mem_preimage, h.toIsUniformizing.cls_zero]; exact hα, rfl⟩
  have hVO : V ⊆ F.O := by rintro _ ⟨o, -, rfl⟩; exact o.2
  have hinv : ∀ g : α.Aut, ∀ o ∈ V, F.act g o ∈ V := by
    rintro g _ ⟨o, ho, rfl⟩
    refine ⟨g • o, ?_, rfl⟩
    have e : F.cls κ h.adm h.stable o = F.cls κ h.adm h.stable (g • o) := h.toIsUniformizing.cls_eq_iff.2 ⟨g, rfl⟩
    change F.cls κ h.adm h.stable (g • o) ∈ W
    rw [← e]; exact ho
  refine ⟨F.restrict V hV h0 hVO hinv, h.restrict hV h0 hVO hinv, ?_⟩
  rintro ⟨_, o, ho, rfl⟩
  exact ho

end GWMemoir.General
