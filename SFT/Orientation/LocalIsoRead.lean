import SFT.Orientation.CentreRead
import Polyfold.Chapter12.OrientationGermSquare

/-!
# Local isomorphisms of strong bundles and orientations, read in parametrizations

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 6.2.1 and 6.6.2, §12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

Let `L` be a local isomorphism of strong bundles from a neighbourhood of `a` to a neighbourhood of `x = ϕ(a)`, such that the sections `f`, `f'` correspond to each other. It carries the orientations of `DET (f', x)` to those of `DET (f, a)`
(`LocalIso.orxViaAt`), by the derivative of `L⁻¹` and the map of the fibres, read in chart points as `mmorT`, `mmorK`.

* **`mmorT_eq_scDeriv`**: if `L⁻¹`, read in two charts, is the restriction of an sc¹-map `g`, then `mmorT v = Dg(z) v`.
* **`mmorK_snd`**: `mmorK` carries the fibre coordinate of `w` to that of `Ψ(w)`.
* **`ChartParam.toOrx_orxViaAt`**: if `A`, `Γ` are these maps read in parametrizations at `x` and `a`, then the orientation given by an orientation `o` of an operator goes to the one given by `glue o`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace SFT

universe u v u' v'

open SFT.Orientation

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'} {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f : X → Y} {f' : X' → Y'} {U : Set X} {U' : Set X'} (L : LocalIso B B' U U') {a : X} {x : X'}
  (p' : ChartPoint B' x) (p : ChartPoint B a) (c : ChartPoint B' x) (hc : c.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : L.ϕ a = x)

/-! ## 1. The derivative through an extension of the map -/

/-- **The derivative of `L⁻¹` is the derivative of every extension**, read in the charts. -/
theorem mmorT_eq_scDeriv {C U₀ : Set (p'.c.φ.model.E 0)} (hU : IsRelOpenInQuadrant p'.c.φ.model.E C U₀) {g : p'.c.φ.model.E 0 → p.c.φ.model.E 0} (hg : IsSc1 U₀ g)
    (h : ∀ᶠ y in 𝓝 x, p'.c.φ y ∈ U₀ ∧ p.c.φ (L.g y) = g (p'.c.φ y)) (v : ↥p'.T) :
    (L.mmorT p' p c hc ha hϕ v : p.c.φ.model.E 0) = scDeriv U₀ g p'.z v := by
  have hxS : x ∈ U' := L.mem_of_ϕ_eq ha hϕ
  rw [StrongBundle.LocalIso.mmorT_apply]
  set a' := L.mpullPt c hc ha hϕ with ha'
  change a'.baseDeriv p (p'.baseDeriv c v) = _
  -- a neighbourhood of `x` on which all maps are defined
  have hhat : L.g x = a := by rw [← hϕ]; exact L.base.left_inv a ha
  have hct : ContinuousAt L.g x := L.base.isScSmoothOn_inv.continuousOn.continuousAt (L.isOpen_U'.mem_nhds hxS)
  have hc' : Tendsto L.g (𝓝 x) (𝓝 a) := by have := hct.tendsto; rwa [hhat] at this
  obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 ((h.and (hc'.eventually (p.c.φ.isOpen_source.eventually_mem p.mem_source))).and ((p'.c.φ.isOpen_source.eventually_mem p'.mem_source).and (c.c.φ.isOpen_source.eventually_mem c.mem_source)))
  have hNs : N ⊆ p'.c.φ.source := fun y hy => (n1 hy).2.1
  obtain ⟨O, o1, o2⟩ := p'.c.φ.exists_isOpen_image_eq hNs n2
  let R := (p'.baseRet c).restrict o1
  have hzO : p'.c.φ.model.E.toBase 1 p'.z ∈ O := by
    have h1 : p'.c.φ x ∈ p'.c.φ.model.O ∩ O := o2 ▸ mem_image_of_mem _ n3
    rw [p'.toBase_z]; exact h1.2
  have hzR : p'.z ∈ p'.c.φ.model.E.lvlSet R.U 1 := ⟨p'.z_mem_baseRet c, by
    change r p'.c.R (p'.c.φ.model.E.toBase 1 p'.z) ∈ O
    rw [p'.r_toBase_z]; exact hzO⟩
  have hsub : R.U ⊆ (p'.baseRet c).U := inter_subset_left
  have hpts : ∀ u ∈ R.U, ∃ y ∈ N, r p'.c.R u = p'.c.φ y := fun u hu => by
    obtain ⟨y, hy, -, hyu⟩ := p'.exists_eq_of_mem_baseRet c (hsub hu)
    have h1 : p'.c.φ y ∈ p'.c.φ.model.O ∩ O := ⟨p'.c.φ.mapsTo_model y hy, by rw [← hyu]; exact hu.2⟩
    rw [← o2] at h1
    obtain ⟨y', hy', e⟩ := h1
    exact ⟨y', hy', hyu.trans e.symm⟩
  have hyS : ∀ y ∈ N, y ∈ U' := fun y hy => hc (n1 hy).2.2
  -- the transition of the carried chart
  have hat : ∀ y ∈ N, L.g y ∈ a'.c.φ.source ∧ a'.c.φ (L.g y) = c.c.φ y := fun y hy => by
    have h1 : L.ϕ (L.g y) = y := L.base.right_inv y (hyS y hy)
    refine ⟨⟨L.base.mapsTo_inv (hyS y hy), ?_⟩, congrArg c.c.φ h1⟩
    change L.ϕ (L.g y) ∈ c.c.φ.source
    rw [h1]; exact (n1 hy).2.2
  have hf := (p'.isSc1_transition c).of_subset hsub
  have hG := a'.isSc1_transition p
  have hmaps : MapsTo (p'.c.φ.transition c.c.φ ∘ p'.baseRet c) R.U (a'.baseRet p).U := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    refine (a'.baseRet p).retract_subset ?_
    rw [ChartPoint.baseRet_retract]
    change p'.c.φ.transition c.c.φ (r p'.c.R u) ∈ _
    rw [e, p'.c.φ.transition_apply c.c.φ (hNs hy)]
    have h1 := a'.c.φ.mem_overlap p.c.φ (hat y hy).1 (n1 hy).1.2
    rwa [(hat y hy).2] at h1
  have heq : EqOn ((a'.c.φ.transition p.c.φ ∘ a'.baseRet p) ∘ (p'.c.φ.transition c.c.φ ∘ p'.baseRet c)) (g ∘ r p'.c.R) R.U := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    have h1 : a'.baseRet p (c.c.φ y) = c.c.φ y := (a'.baseRet p).apply_eq_self_of_mem_retract (by
      rw [ChartPoint.baseRet_retract, ← (hat y hy).2]; exact a'.c.φ.mem_overlap p.c.φ (hat y hy).1 (n1 hy).1.2)
    change a'.c.φ.transition p.c.φ (a'.baseRet p (p'.c.φ.transition c.c.φ (r p'.c.R u))) = g (r p'.c.R u)
    rw [e, p'.c.φ.transition_apply c.c.φ (hNs hy), h1, ← (hat y hy).2, a'.c.φ.transition_apply p.c.φ (hat y hy).1]
    exact (n1 hy).1.1.2
  have hr1 : IsSc1 R.U (r p'.c.R) := ((r_isScSmooth p'.c.relOpen p'.c.isRetraction).isSc1).of_subset (hsub.trans (p'.baseRet_U_subset c))
  have hrU : MapsTo (r p'.c.R) R.U U₀ := fun u hu => by
    obtain ⟨y, hy, e⟩ := hpts u hu
    rw [e]; exact (n1 hy).1.1.1
  have hgr := (theorem_1_3_1' R.isScDomain hU.isScDomain hr1 hg hrU).1
  have hcomp := (theorem_1_3_1' R.isScDomain (a'.baseRet p).isScDomain hf hG hmaps).1
  have k1 := scDeriv_comp_apply' R.relOpen (a'.baseRet p).relOpen hf hG hmaps hzR v
  have k2 := scDeriv_comp_apply' R.relOpen hU hr1 hg hrU hzR v
  have k3 : levelMap (p'.c.φ.transition c.c.φ ∘ p'.baseRet c) 1 p'.z = a'.z := p'.levelMap_transition c
  have k4 : levelMap (r p'.c.R) 1 p'.z = p'.z := levelMap_eq_of_toBase_eq p'.r_toBase_z.symm
  replace k1 := (congrArg (fun w : a'.c.φ.model.E 1 => scDeriv (a'.baseRet p).U (a'.c.φ.transition p.c.φ ∘ a'.baseRet p) w (scDeriv R.U (p'.c.φ.transition c.c.φ ∘ p'.baseRet c) p'.z v)) k3).symm.trans k1
  rw [k4] at k2
  have k5 : scDeriv R.U (p'.c.φ.transition c.c.φ ∘ p'.baseRet c) p'.z = p'.baseDeriv c := scDeriv_eq_of_eqOn_relOpen R.relOpen hf (p'.isSc1_transition c) subset_rfl hsub (fun _ _ => rfl) hzR
  have k6 : scDeriv R.U (r p'.c.R) p'.z (v : p'.c.φ.model.E 0) = v := by
    have e1 : scDeriv R.U (r p'.c.R) p'.z = p'.baseDeriv p' := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [p'.baseDeriv_self]
      exact congrArg (fun L : p'.c.φ.model.E 0 →L[ℝ] p'.c.φ.model.E 0 => L w) (scDeriv_eq_of_eqOn_relOpen R.relOpen hr1 (r_isScSmooth p'.c.relOpen p'.c.isRetraction).isSc1 subset_rfl (hsub.trans (p'.baseRet_U_subset c)) (fun _ _ => rfl) hzR)
    rw [e1]
    have e2 := p'.baseDeriv_baseDeriv p' v.2
    rwa [← p'.baseDeriv_trans p' p'] at e2
  rw [k5] at k1
  rw [k6] at k2
  refine k1.trans (Eq.trans ?_ k2.symm)
  exact congrArg (fun L : p'.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0 => L v) (scDeriv_eq_of_eqOn_relOpen R.relOpen hcomp hgr subset_rfl subset_rfl heq hzR)

/-! ## 2. The map of the fibres -/

/-- The fibre coordinate of a vector over `x` is in `K`, and the change of the chart carries it to the coordinate in the second chart. -/
theorem fiberMap_snd_of (q q' : ChartPoint B' x) {w : Y'} (hw : P' w = x) : (q.c w).2 ∈ q.K ∧ q.fiberMap q' (q.c w).2 = (q'.c w).2 := by
  have h1 : w ∈ q.c.toPartialEquiv.source := by rw [q.c.source_eq, mem_preimage, hw]; exact q.mem_source
  have h2 : (q.c.φ.model.E.toBase 1 q.z, (q.c w).2) = q.c w := Prod.ext (by rw [q.toBase_z, q.c.covers w h1, hw]) rfl
  have h3 : (q.c.φ.model.E.toBase 1 q.z, (q.c w).2) ∈ q.c.K := by rw [h2, ← q.c.image_source]; exact mem_image_of_mem _ h1
  have h4 : (q.c w).2 ∈ q.K := ⟨(q.c w).2, ρ_eq_self_of_mem_K q.c.isRetraction q.mem_U h3⟩
  refine ⟨h4, ?_⟩
  rw [q.fiberMap_apply_of_mem q' h4, h2]
  change (q'.c (q.c.toPartialEquiv.symm (q.c w))).2 = _
  rw [q.c.toPartialEquiv.left_inv h1]

/-- **The map of the fibres in the fibre coordinates**: the coordinate of `w` goes to the coordinate of `Ψ(w)`. -/
theorem mmorK_snd {w : Y'} (hw : P' w = x) (k : ↥p'.K) (hk : k.1 = (p'.c w).2) : (L.mmorK p' p c hc ha hϕ k).1 = (p.c (L.Ψ w)).2 := by
  have hxS : x ∈ U' := L.mem_of_ϕ_eq ha hϕ
  have hwU : P' w ∈ U' := by rw [hw]; exact hxS
  have hg : L.g x = a := by rw [← hϕ]; exact L.base.left_inv a ha
  have h1 : P (L.Ψ w) = a := by rw [L.covers_inv w hwU, hw, hg]
  have h2 : L.Φ (L.Ψ w) = w := L.zero.right_inv w hwU
  rw [StrongBundle.LocalIso.mmorK_apply]
  change (L.mpullPt c hc ha hϕ).fiberMap p (p'.fiberMap c k.1) = _
  rw [hk, (fiberMap_snd_of p' c hw).2, ← (fiberMap_snd_of (L.mpullPt c hc ha hϕ) p h1).2]
  exact congrArg (fun u : Y' => (L.mpullPt c hc ha hϕ).fiberMap p (c.c u).2) h2.symm

/-! ## 3. Orientations -/

/-- The value of an orientation which is carried along `L⁻¹`, in arbitrary chart points. -/
theorem morVia_value (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f') (hlin : (L.mpullPt c hc ha hϕ).linSet f = c.linSet f') (hxs : x ∈ PX'.smoothSet) (has : a ∈ PX.smoothSet) (r' : p'.Or f' hf')
    {T₁ : ↥p'.T →L[ℝ] ↥p'.K} (h₁ : T₁ ∈ p'.linSet f') {T₂ : ↥p.T →L[ℝ] ↥p.K} (h₂ : T₂ ∈ p.linSet f) (e : ∀ v, T₂ (L.mmorT p' p c hc ha hϕ v) = L.mmorK p' p c hc ha hϕ (T₁ v)) :
    L.morVia hf hf' p' p c hc ha hϕ hlin hxs has r' ⟨T₂, h₂⟩ = conjOr (L.mmorT p' p c hc ha hϕ) (L.mmorK p' p c hc ha hϕ) (T := ⟨T₁, p'.isFredholm_of_mem_linSet hf' T₁ h₁⟩) (T' := ⟨T₂, p.isFredholm_of_mem_linSet hf T₂ h₂⟩) e (r' ⟨T₁, h₁⟩) := by
  rw [StrongBundle.LocalIso.morVia_apply]
  exact LineOrientation.conj_apply (hC' := p.isFredholm_of_mem_linSet hf) _ _ _ r' h₁ h₂ e

/-- The conjugate of an operator of `Lin(f', x)` is in `Lin(f, a)`. -/
theorem conj_mem_linSet_mmor (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f') (hlin : (L.mpullPt c hc ha hϕ).linSet f = c.linSet f') (hxs : x ∈ PX'.smoothSet) (has : a ∈ PX.smoothSet)
    {T₁ : ↥p'.T →L[ℝ] ↥p'.K} (h₁ : T₁ ∈ p'.linSet f') : ∃ T₂ ∈ p.linSet f, ∀ v, T₂ (L.mmorT p' p c hc ha hϕ v) = L.mmorK p' p c hc ha hϕ (T₁ v) := by
  have h2 := p'.conj_mem_linSet c hf' hxs h₁
  rw [← hlin] at h2
  have h3 := (L.mpullPt c hc ha hϕ).conj_mem_linSet p hf has h2
  refine ⟨_, h3, fun v => ?_⟩
  exact ((L.mpullPt c hc ha hϕ).transfer_conj_apply p _ (p'.transferT c v)).trans (congrArg ((L.mpullPt c hc ha hϕ).transferK p) (p'.transfer_conj_apply c T₁ v))

/-- `morVia` in the chosen charts and in other chart points. -/
theorem morVia_orTransfer (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f') (hlin : (L.mpullPt c hc ha hϕ).linSet f = c.linSet f') (hxs : x ∈ PX'.smoothSet) (has : a ∈ PX.smoothSet) (q' : ChartPoint B' x) (q : ChartPoint B a) (r' : p'.Or f' hf') :
    L.morVia hf hf' q' q c hc ha hϕ hlin hxs has (p'.orTransfer q' hf' hxs r') = p.orTransfer q hf has (L.morVia hf hf' p' p c hc ha hϕ hlin hxs has r') := by
  have h1 := Equiv.ext_iff.1 (p'.orTransfer_trans q' c hf' hxs) r'
  have h2 := fun o => Equiv.ext_iff.1 ((L.mpullPt c hc ha hϕ).orTransfer_trans p q hf has) o
  change (L.mpullPt c hc ha hϕ).orTransfer q hf has (L.morPull hf hf' c hc ha hϕ hlin (q'.orTransfer c hf' hxs (p'.orTransfer q' hf' hxs r'))) = p.orTransfer q hf has ((L.mpullPt c hc ha hϕ).orTransfer p hf has (L.morPull hf hf' c hc ha hϕ hlin (p'.orTransfer c hf' hxs r')))
  exact (congrArg (fun o => (L.mpullPt c hc ha hϕ).orTransfer q hf has (L.morPull hf hf' c hc ha hϕ hlin o)) h1).trans (h2 _).symm

namespace ChartParam

variable {p p'} {G F' G₁ F₁ : ScBanach} {C : Set (G 0)} {C₁ : Set (G₁ 0)} [CompleteSpace (G 0)] [CompleteSpace (G₁ 0)] (M' : ChartParam p' G₁ F₁ C₁) (M : ChartParam p G F' C) {T' : FredholmOp (G₁ 0) (F₁ 0)} {T : FredholmOp (G 0) (F' 0)}

/-- **A local isomorphism and the orientations given by operators**, in parametrizations at `x = ϕ(a)` and `a`. -/
theorem toOrx_orxViaAt (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f') (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hsec : B.HasScPlusSectionsThrough) (hsec' : B'.HasScPlusSectionsThrough) (has : a ∈ PX.smoothSet)
    (h' : IsCompactOperator (T'.1 - M'.lin f')) (h : IsCompactOperator (T.1 - M.lin f)) {A : G₁ 0 ≃L[ℝ] G 0} {Γ : F₁ 0 ≃L[ℝ] F' 0} (hA : ∀ v, M.tan (L.mmorT p' p c hc ha hϕ v) = A (M'.tan v))
    (hΓ : ∀ k, M.fibre (L.mmorK p' p c hc ha hϕ k) = Γ (M'.fibre k)) (hN : Orientation.Near A Γ T' T) (o : Orientation.Or T') :
    L.orxViaAt hf hf' hfL hsec hsec' ha has hϕ (M'.toOrx hf' (L.mem_smoothSet_of_ϕ_eq ha has hϕ) hsec' h' o) = M.toOrx hf has hsec h (glue hN o) := by
  have hxs := L.mem_smoothSet_of_ϕ_eq ha has hϕ
  have hlin := StrongBundle.LocalIso.linSet_mpullPt hf hf' hfL hsec hsec' has hxs (hsub := hc) (ha := ha) (hϕ := hϕ)
  obtain ⟨T₁, hT₁⟩ := p'.linSet_nonempty hf' hxs hsec'
  obtain ⟨r, rfl⟩ := (M'.readOr hf' hT₁ h').surjective o
  obtain ⟨T₂, hT₂, e⟩ := conj_mem_linSet_mmor L p' p c hc ha hϕ hf hf' hlin hxs has hT₁
  have e0 := (M'.toOrx_eq_iff hf' hxs hsec' h' _ r hT₁).2 (M'.readOr_apply hf' hT₁ hT₁ h' r).symm
  have e2 := morVia_value L p' p c hc ha hϕ hf hf' hlin hxs has r hT₁ hT₂ e
  rw [L.orxViaAt_eq_morVia hf hf' hfL hsec hsec' ha has hϕ c hc]
  refine (congrArg _ e0).trans ((morVia_orTransfer L p' p c hc ha hϕ hf hf' hlin hxs has _ _ r).trans ((M.toOrx_eq_iff hf has hsec h _ _ hT₂).2 ?_).symm)
  have n'' := M'.near hf' hT₁ h'
  have n' := M.near hf hT₂ h
  have n : Orientation.Near (L.mmorT p' p c hc ha hϕ) (L.mmorK p' p c hc ha hϕ) ⟨T₁, p'.isFredholm_of_mem_linSet hf' T₁ hT₁⟩ ⟨T₂, p.isFredholm_of_mem_linSet hf T₂ hT₂⟩ := near_of_eq e
  refine (congrArg (glue n') (e2.trans (glue_eq_conjOr n e _).symm)).trans ((glue_glue n n' (n.trans n') _).trans ?_)
  rw [M'.readOr_apply hf' hT₁ hT₁ h' r]
  exact (Orientation.glue_congr _ _ hA hΓ _).trans (glue_glue n'' hN (n''.trans hN) _).symm

end ChartParam

end SFT
