import GWMemoir.FilledSection
import GWMemoir.LinearModel
import Polyfold.Chapter3.GlobalIFTNearbyKernel
import Polyfold.Chapter3.GlobalIFTNearbyOntoXi
import Polyfold.Chapter3.NonVacuity

/-!
# Transversality at all zeros near the centre of a filled section with onto linearization

HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 3.6.8 (1) (preprint 3.54) and Corollary 3.5.3,
in the chart; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
Proposition 4.8 (p. 104) and Theorem 1.12 (p. 9).

Let `f` be sc-smooth on an open `U ∋ 0` with `f(0) = 0`, conjugated near `0` to a basic germ
(Proposition 4.8 of the memoir, `Prop_4_8`), and with `Df(0)` onto.  With the identity strong
bundle retraction on `U ∩ V` (`V` the neighbourhood of the conjugation) `f` is its own filled
version (`Polyfold.isFilledVersion_id`), and the germ is in good position at `0` (the partial
cone is the whole space).  Theorem 3.6.8 (1) of the book in the chart
(`Polyfold.theorem_3_6_8_chart_graph_wholeChart`, `Polyfold.theorem_3_6_8_chart_kernel_wholeChart`)
then gives a neighbourhood of `0` in which `Df(z)` is onto at every zero `z`: the zeros near `0`
are carried by the conjugation onto the graph `v + σ(v)` of the solution set of the basic germ,
where the linearization is onto (Corollary 3.5.3).

Unlike `GWMemoir.nt_transversal` (zeros over the parameter `0` only, from Proposition 4.25), this
covers the zeros at every parameter near `0`.

## Main results

* **`p1oric_onto_near`**: there is `ρ > 0` such that at every smooth level-`1` point `x` of `U`
  with `‖x‖₀ < ρ` and `f(x) = 0` the linearization `Df(x)` is onto.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section Near

variable {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0}

/-- **The linearization is onto at every zero near `0`**: for `f` sc-smooth on the open `U ∋ 0`
with `f(0) = 0`, Proposition 4.8 (conjugation to a basic germ near `0`) and `Df(0)` onto, there is
`ρ > 0` such that `Df(x)` is onto at every smooth level-`1` point `x` of `U` with `‖x‖₀ < ρ` and
`f(x) = 0` (Theorem 3.6.8 (1) of the book in the chart, with the identity retraction). -/
theorem p1oric_onto_near (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) (hgs : IsScSmooth U f)
    (h48 : Prop_4_8 U f) (hf0 : f 0 = 0) (hsurj : Surjective (scDeriv U f (0 : E 1))) :
    ∃ ρ > 0, ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      ‖E.toBase 1 x‖ < ρ → f (E.toBase 1 x) = 0 → Surjective (derivOpAt hgs hx hs 0) := by
  obtain ⟨-, V, hVo, h0V, hconj⟩ := h48
  set U₂ := U ∩ V with hU₂def
  have hU₂o : IsOpen U₂ := hU.inter hVo
  have hU₂ : IsRelOpenInQuadrant E univ U₂ := relOpen_of_isOpen hU₂o
  have h0₂ : (0 : E 0) ∈ U₂ := ⟨h0, h0V⟩
  have hsub : U₂ ⊆ U := inter_subset_left
  have hg₂ : IsScSmooth U₂ f := hgs.of_subset hU₂.isScDomain hsub
  have hR := isStrongBundleRetraction_id_of_relOpen (F := F) hU₂
  have hfill : IsFilledVersion hU₂ hR h0₂ f f := isFilledVersion_id hU₂ h0₂ hg₂
  have hconj' : IsConjugateToBasicGerm U₂ f := hconj.congr fun u _ => by rw [hf0, sub_zero]
  obtain ⟨Pn, Q, i1, i2, i3, i4, i5, i6, W, Ct, U', Ψ, Ψ', G, h, Bc, hCt, hU', hΨ, hψ0, hG, hh,
    hev⟩ := hconj'
  obtain ⟨n, Wc, T, hT⟩ := hU₂.isPartialQuadrant
  have h0O : (0 : E 0) ∈ StrongRetr.r (id : E 0 × F 0 → E 0 × F 0) '' U₂ := ⟨0, h0₂, rfl⟩
  have hfK : ∀ x ∈ StrongRetr.r (id : E 0 × F 0 → E 0 × F 0) '' U₂,
      (x, f x) ∈ (id : E 0 × F 0 → E 0 × F 0) '' (U₂ ×ˢ univ) := by
    rintro x ⟨u, hu, rfl⟩
    exact ⟨(u, f u), ⟨hu, mem_univ _⟩, rfl⟩
  have h0₂1 : (0 : E 1) ∈ E.lvlSet U₂ 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0₂
  have hD0 : scDeriv U₂ (StrongRetr.r (id : E 0 × F 0 → E 0 × F 0)) (0 : E 1) =
      ContinuousLinearMap.id ℝ (E 0) := by
    have hid : StrongRetr.r (id : E 0 × F 0 → E 0 × F 0) = (_root_.id : E 0 → E 0) := rfl
    rw [hid]
    exact IsSc1.scDeriv_eqOn (isSc1With_id U₂) (hU₂.isScDomain.uniqueDiffWithinAt 1) h0₂1
  have hrange : rangeS (scDeriv U₂ (StrongRetr.r (id : E 0 × F 0 → E 0 × F 0)) (0 : E 1)) = ⊤ := by
    rw [rangeS, hD0]
    exact LinearMap.range_id
  have hK : LinearMap.range (ContinuousLinearMap.id ℝ (E 0) -
      scDeriv U₂ (StrongRetr.r (id : E 0 × F 0 → E 0 × F 0)) 0 : E 0 →ₗ[ℝ] E 0) ≤
      minimalSubspaceWith T 0 := by
    rw [hD0, sub_self]
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    exact (minimalSubspaceWith T 0).zero_mem
  have ht₀ : IsScSmooth (F := F.shift) U₂ (fun _ => (0 : F 1)) :=
    isScSmooth_const_of_smooth hU₂.isScDomain (by rw [map_zero]; exact F.smooth.zero_mem)
  have ht₀0 : F.toBase 1 ((fun _ : E 0 => (0 : F 1)) 0) = f 0 := by
    rw [map_zero, hf0]
  have hev' : ∀ᶠ u in 𝓝 (0 : E 0), u ∈ U₂ →
      (Ψ (u, f u - F.toBase 1 ((fun _ : E 0 => (0 : F 1)) u))).2 =
        h (IsStrongBundleMap.base Ψ u) :=
    hev.mono fun u hu huU => by rw [map_zero, sub_zero]; exact hu huU
  have hDf : scDeriv U₂ f (0 : E 1) = scDeriv U f (0 : E 1) :=
    IsSc1.scDeriv_eqOn (hgs.isSc1.isSc1With_scDeriv.of_subset hsub)
      (hU₂.isScDomain.uniqueDiffWithinAt 1) h0₂1
  have hgp : IsGoodPositionAt hU₂ hR h0₂ f := by
    refine ⟨fun y _ => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hsurj y
      refine ⟨x, by rw [hrange]; exact Submodule.mem_top, ?_⟩
      rw [hDf]; exact hx
    · rw [hrange]
      exact TrivialBundle.isInGoodPositionIn_univ _
  obtain ⟨𝒮, h', Yc, V', σ, W', N₁, N₂, h𝒮G, hh', hsurj', hpos, hW'o, -, hagree, hYc, hYcc,
    hV'rel, h0V', hσY, -, hσC, hσ0, hDσ, hsol, hlift, -, -, -, -, hN₂o, h0N₂, -, hN₂ψ, -, -,
    himage⟩ := theorem_3_6_8_chart_graph_wholeChart hU₂ hR h0₂ h0O hfill hf0 hfK ht₀ ht₀0 hCt
      hU' hΨ hψ0 hG hh hev' T hT hK hgp
  have hG' : 𝒮.G.U 0 ⊆ U' := by rw [h𝒮G]; exact hG
  obtain ⟨N₃, hN₃o, h0N₃, -, H⟩ := theorem_3_6_8_chart_kernel_wholeChart hU₂ hR h0₂ h0O hfill hf0
    hCt hU' hΨ hψ0 T hT 𝒮 h' Yc V' σ W' N₂ hG' hh' hsurj' hpos hW'o hagree hYc hYcc hV'rel h0V'
    hσY hσC hσ0 hDσ hsol hlift hN₂o h0N₂ hN₂ψ himage
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hN₃o.inter hVo) 0 ⟨h0N₃, h0V⟩
  refine ⟨ρ, hρ, fun x hx hs hxr hz => ?_⟩
  have hzU : E.toBase 1 x ∈ U := (ScBanach.mem_lvlSet ..).1 hx
  have hzb := hball (mem_ball_zero_iff.2 hxr)
  have hz₂ : E.toBase 1 x ∈ U₂ := ⟨hzU, hzb.2⟩
  obtain ⟨-, -, z₀₁, -, hz₁, hz₁U, -, -, -, -, -, -, -, -, -, -, hS, -⟩ :=
    H (E.toBase 1 x) ⟨⟨E.toBase 1 x, hz₂, rfl⟩, hzb.1⟩ hz
  obtain rfl : z₀₁ = x := E.toBase_injective 1 hz₁
  have e : derivOpAt hgs hx hs 0 = scDeriv U₂ f z₀₁ := by
    rw [derivOpAt_zero]
    exact (IsSc1.scDeriv_eqOn (hgs.isSc1.isSc1With_scDeriv.of_subset hsub)
      (hU₂.isScDomain.uniqueDiffWithinAt 1) hz₁U).symm
  rw [e]
  exact hS

end Near

end GWMemoir
