import SFT.Orientation.CentreRead
import SFT.Orientation.GlueFamily
import Polyfold.Chapter12.OrientationBundleEp

/-!
# The action of a morphism on orientations, read in parametrizations

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 12.5.2 and Lemma 12.5.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

A morphism `σ : x → x'` acts on the orientations of `DET (f, ·)` by the conjugation with `Tσ` and `μ(σ, ·)`. Let parametrizations of neighbourhoods of `x` and `x'` be given (`ChartParam`).

* `crossT`, `crossK`: the maps `Tσ` and `μ(σ, ·)` read in arbitrary chart points at `x` and `x'`; `crossT_eq`, `crossK_eq`: they can be computed through any chart in the domain of the sheet of `σ`.
* **`ChartParam.toOrx_orMor`**: if `A`, `Γ` are `Tσ` and `μ(σ, ·)` read in the parametrizations, then the orientation given by an orientation `o` of an operator `T` goes to the one given by `glue o`, the orientation of an operator `T'` which corresponds to `T` up to a compact operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace SFT

universe u

open SFT.Orientation

/-- Three conjugations in a row. -/
theorem conjOr_three {E₀ F₀ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [CompleteSpace F₃]
    {T₀ : FredholmOp E₀ F₀} {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T₃ : FredholmOp E₃ F₃} {A₁ : E₀ ≃L[ℝ] E₁} {Γ₁ : F₀ ≃L[ℝ] F₁} {A₂ : E₁ ≃L[ℝ] E₂} {Γ₂ : F₁ ≃L[ℝ] F₂} {A₃ : E₂ ≃L[ℝ] E₃} {Γ₃ : F₂ ≃L[ℝ] F₃} {A : E₀ ≃L[ℝ] E₃} {Γ : F₀ ≃L[ℝ] F₃}
    (s1 : ∀ v, T₁.1 (A₁ v) = Γ₁ (T₀.1 v)) (s2 : ∀ v, T₂.1 (A₂ v) = Γ₂ (T₁.1 v)) (s3 : ∀ v, T₃.1 (A₃ v) = Γ₃ (T₂.1 v)) (hA : ∀ v, A₃ (A₂ (A₁ v)) = A v) (hΓ : ∀ v, Γ₃ (Γ₂ (Γ₁ v)) = Γ v) (e : ∀ v, T₃.1 (A v) = Γ (T₀.1 v))
    {r₀ : Orientation.Or T₀} {r₁ : Orientation.Or T₁} {r₂ : Orientation.Or T₂} {r₃ : Orientation.Or T₃} (v1 : r₁ = conjOr A₁ Γ₁ s1 r₀) (v2 : r₂ = conjOr A₂ Γ₂ s2 r₁) (v3 : r₃ = conjOr A₃ Γ₃ s3 r₂) : r₃ = conjOr A Γ e r₀ := by
  subst v1 v2 v3
  have s12 : ∀ v, T₂.1 ((A₁.trans A₂) v) = (Γ₁.trans Γ₂) (T₀.1 v) := fun v => (s2 _).trans (congrArg Γ₂ (s1 v))
  rw [conjOr_conjOr_congr s1 s2 s12 (fun _ => rfl) (fun _ => rfl)]
  exact conjOr_conjOr_congr s12 s3 e hA hΓ _

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet) (p : ChartPoint B x) (p' : ChartPoint B x')

/-- **`Tσ`** read in chart points at `x` and `x'`. -/
def crossT : ↥p.T ≃L[ℝ] ↥p'.T := (p.transferT (orPt B x hs)).trans ((E.morTx σ hx hx' hs hs').trans ((orPt B x' hs').transferT p'))

/-- **`μ(σ, ·)`** read in chart points at `x` and `x'`. -/
def crossK : ↥p.K ≃L[ℝ] ↥p'.K := (p.transferK (orPt B x hs)).trans ((E.morKx σ hx hx' hs hs').trans ((orPt B x' hs').transferK p'))

/-- `Tσ` through a chart in the domain of the sheet of `σ`. -/
theorem crossT_eq (a : ChartPoint B x) (ha : a.c.φ.source ⊆ (X.sheetAt σ).srcSet) (v : ↥p.T) :
    crossT E σ hx hx' hs hs' p p' v = ((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferT p' (p.transferT a v) := by
  change (orPt B x' hs').transferT p' (E.morTx σ hx hx' hs hs' (p.transferT (orPt B x hs) v)) = _
  rw [E.morTx_eq σ hx hx' hs hs' a ha, LocalIso.morT_apply]
  exact (((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferT_trans_apply (orPt B x' hs') p' _).trans <| congrArg (((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferT p') (p.transferT_trans_apply (orPt B x hs) a v)

/-- `μ(σ, ·)` through a chart in the domain of the sheet of `σ`. -/
theorem crossK_eq (a : ChartPoint B x) (ha : a.c.φ.source ⊆ (X.sheetAt σ).srcSet) (k : ↥p.K) :
    crossK E σ hx hx' hs hs' p p' k = ((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferK p' (p.transferK a k) := by
  change (orPt B x' hs').transferK p' (E.morKx σ hx hx' hs hs' (p.transferK (orPt B x hs) k)) = _
  rw [E.morKx_eq σ hx hx' hs hs' a ha, LocalIso.morK_apply]
  exact (((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferK_trans_apply (orPt B x' hs') p' _).trans <| congrArg (((E.morIso σ).pullPt a ha (EpStrongBundle.mem_tgtSet hx') (E.morIso_ϕ_eq hx hx')).transferK p') (p.transferK_trans_apply (orPt B x hs) a k)

/-- The value of a conjugated orientation, for chart points at two points. -/
theorem conj_value {q : ChartPoint B x} {q' : ChartPoint B x'} (hf : B.IsScFredholmSection f) (A : ↥q.T ≃L[ℝ] ↥q'.T) (Γ : ↥q.K ≃L[ℝ] ↥q'.K)
    (hmem : ∀ S' ∈ q'.linSet f, ((Γ.symm : ↥q'.K →L[ℝ] ↥q.K) ∘L S' ∘L (A : ↥q.T →L[ℝ] ↥q'.T)) ∈ q.linSet f) (r : q.Or f hf) (r' : q'.Or f hf) (hr : r' = r.conj (hC' := q'.isFredholm_of_mem_linSet hf) A Γ hmem)
    {L : ↥q.T →L[ℝ] ↥q.K} (hL : L ∈ q.linSet f) {L₁ : ↥q'.T →L[ℝ] ↥q'.K} (h₁ : L₁ ∈ q'.linSet f) (e : ∀ v, L₁ (A v) = Γ (L v)) :
    r' ⟨L₁, h₁⟩ = conjOr A Γ (T := ⟨L, q.isFredholm_of_mem_linSet hf L hL⟩) (T' := ⟨L₁, q'.isFredholm_of_mem_linSet hf L₁ h₁⟩) e (r ⟨L, hL⟩) := by
  subst hr
  exact LineOrientation.conj_apply (hC' := q'.isFredholm_of_mem_linSet hf) _ _ hmem r hL h₁ e

/-- `σ_* S` corresponds to `S`. -/
theorem linMor_morTx (L : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K) (v : ↥(orPt B x hs).T) : E.linMor σ hx hx' hs hs' L (E.morTx σ hx hx' hs hs' v) = E.morKx σ hx hx' hs hs' (L v) := by
  rw [EpStrongBundle.linMor_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The value of `σ_* r` at `σ_* L`. -/
theorem orMor_value (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough) (r : (orPt B x hs).Or f hF.2) (r' : (orPt B x' hs').Or f hF.2) (hr : r' = E.orMor hF hsec σ hx hx' hs hs' r) {L : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K} (hL : L ∈ (orPt B x hs).linSet f)
    {L₁ : ↥(orPt B x' hs').T →L[ℝ] ↥(orPt B x' hs').K} (h₁ : L₁ ∈ (orPt B x' hs').linSet f) (e : ∀ v, L₁ (E.morTx σ hx hx' hs hs' v) = E.morKx σ hx hx' hs hs' (L v)) :
    r' ⟨L₁, h₁⟩ = conjOr (E.morTx σ hx hx' hs hs') (E.morKx σ hx hx' hs hs') (T := ⟨L, (orPt B x hs).isFredholm_of_mem_linSet hF.2 L hL⟩) (T' := ⟨L₁, (orPt B x' hs').isFredholm_of_mem_linSet hF.2 L₁ h₁⟩) e (r ⟨L, hL⟩) :=
  conj_value hF.2 (E.morTx σ hx hx' hs hs') (E.morKx σ hx hx' hs hs') (E.morTx_mem hF hsec σ hx hx' hs hs') r r' (hr.trans (E.orMor_apply hF hsec σ hx hx' hs hs' r)) hL h₁ e

/-- `r'` is `σ_* r`, read in chart points at `x` and `x'`: the transfers to the chosen charts are applied one after the other. -/
structure IsCross (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough) (r : p.Or f hF.2) (r₁ : (orPt B x hs).Or f hF.2) (r₂ : (orPt B x' hs').Or f hF.2) (r' : p'.Or f hF.2) : Prop where
  fst : r₁ = p.orTransfer (orPt B x hs) hF.2 hs r
  mid : r₂ = E.orMor hF hsec σ hx hx' hs hs' r₁
  lst : r' = (orPt B x' hs').orTransfer p' hF.2 hs' r₂

theorem IsCross.value {hF : E.IsScFredholmSectionFunctor f} {hsec : B.HasScPlusSectionsThrough} {r : p.Or f hF.2} {r₁ : (orPt B x hs).Or f hF.2} {r₂ : (orPt B x' hs').Or f hF.2} {r' : p'.Or f hF.2}
    (H : IsCross E σ hx hx' hs hs' p p' hF hsec r r₁ r₂ r') {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) {L₁ : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K} (h₁ : L₁ ∈ (orPt B x hs).linSet f) {L₂ : ↥(orPt B x' hs').T →L[ℝ] ↥(orPt B x' hs').K} (h₂ : L₂ ∈ (orPt B x' hs').linSet f)
    {L₃ : ↥p'.T →L[ℝ] ↥p'.K} (h₃ : L₃ ∈ p'.linSet f) (s1 : ∀ v, L₁ (p.transferT (orPt B x hs) v) = p.transferK (orPt B x hs) (L v)) (s2 : ∀ v, L₂ (E.morTx σ hx hx' hs hs' v) = E.morKx σ hx hx' hs hs' (L₁ v))
    (s3 : ∀ v, L₃ ((orPt B x' hs').transferT p' v) = (orPt B x' hs').transferK p' (L₂ v)) :
    r' ⟨L₃, h₃⟩ = conjOr (crossT E σ hx hx' hs hs' p p') (crossK E σ hx hx' hs hs' p p') (T := ⟨L, p.isFredholm_of_mem_linSet hF.2 L hL⟩) (T' := ⟨L₃, p'.isFredholm_of_mem_linSet hF.2 L₃ h₃⟩) (fun v => (s3 _).trans (congrArg _ ((s2 _).trans (congrArg _ (s1 v))))) (r ⟨L, hL⟩) :=
  conjOr_three (T₀ := ⟨L, p.isFredholm_of_mem_linSet hF.2 L hL⟩) (T₁ := ⟨L₁, (orPt B x hs).isFredholm_of_mem_linSet hF.2 L₁ h₁⟩) (T₂ := ⟨L₂, (orPt B x' hs').isFredholm_of_mem_linSet hF.2 L₂ h₂⟩)
    (T₃ := ⟨L₃, p'.isFredholm_of_mem_linSet hF.2 L₃ h₃⟩) s1 s2 s3 (fun _ => rfl) (fun _ => rfl) _
    (conj_value hF.2 _ _ (p.transfer_mem_linSet (orPt B x hs) hF.2 hs) r r₁ H.fst hL h₁ s1) (orMor_value E σ hx hx' hs hs' hF hsec r₁ r₂ H.mid h₁ h₂ s2) (conj_value hF.2 _ _ ((orPt B x' hs').transfer_mem_linSet p' hF.2 hs') r₂ r' H.lst h₂ h₃ s3)

/-- **The value of `σ_* r`** in arbitrary chart points at `x` and `x'`. -/
theorem IsCross.exists_value {hF : E.IsScFredholmSectionFunctor f} {hsec : B.HasScPlusSectionsThrough} {r : p.Or f hF.2} {r₁ : (orPt B x hs).Or f hF.2} {r₂ : (orPt B x' hs').Or f hF.2} {r' : p'.Or f hF.2}
    (H : IsCross E σ hx hx' hs hs' p p' hF hsec r r₁ r₂ r') {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) :
    ∃ (L' : ↥p'.T →L[ℝ] ↥p'.K) (h' : L' ∈ p'.linSet f) (e : ∀ v, L' (crossT E σ hx hx' hs hs' p p' v) = crossK E σ hx hx' hs hs' p p' (L v)),
      r' ⟨L', h'⟩ = conjOr (crossT E σ hx hx' hs hs' p p') (crossK E σ hx hx' hs hs' p p') (T := ⟨L, p.isFredholm_of_mem_linSet hF.2 L hL⟩) (T' := ⟨L', p'.isFredholm_of_mem_linSet hF.2 L' h'⟩) e (r ⟨L, hL⟩) := by
  have h₁ := p.conj_mem_linSet (orPt B x hs) hF.2 hs hL
  have h₂ := E.lemma_12_5_1_one hF hsec σ hx hx' hs hs' h₁
  have h₃ := (orPt B x' hs').conj_mem_linSet p' hF.2 hs' h₂
  exact ⟨_, h₃, _, IsCross.value E σ hx hx' hs hs' p p' H hL h₁ h₂ h₃ (p.transfer_conj_apply (orPt B x hs) L) (linMor_morTx E σ hx hx' hs hs' _) ((orPt B x' hs').transfer_conj_apply p' _)⟩

theorem IsCross.eq {hF : E.IsScFredholmSectionFunctor f} {hsec : B.HasScPlusSectionsThrough} {r : p.Or f hF.2} {r₁ : (orPt B x hs).Or f hF.2} {r₂ : (orPt B x' hs').Or f hF.2} {r' : p'.Or f hF.2} (H : IsCross E σ hx hx' hs hs' p p' hF hsec r r₁ r₂ r') :
    r₂ = p'.orTransfer (orPt B x' hs') hF.2 hs' r' := by
  rw [H.lst]
  exact (((orPt B x' hs').orTransfer p' hF.2 hs').symm_apply_apply r₂).symm

namespace ChartParam

variable (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
  {G F' G₁ F₁ : ScBanach} {C : Set (G 0)} {C₁ : Set (G₁ 0)} [CompleteSpace (G 0)] [CompleteSpace (G₁ 0)] (M : ChartParam p G F' C) (M' : ChartParam p' G₁ F₁ C₁) {T : FredholmOp (G 0) (F' 0)} {T' : FredholmOp (G₁ 0) (F₁ 0)}

/-- **The action of a morphism on the orientations**, in parametrizations at `x` and `x'`. -/
theorem toOrx_orMor (h : IsCompactOperator (T.1 - M.lin f)) (h' : IsCompactOperator (T'.1 - M'.lin f)) {A : G 0 ≃L[ℝ] G₁ 0} {Γ : F' 0 ≃L[ℝ] F₁ 0} (hA : ∀ v, M'.tan (crossT E σ hx hx' hs hs' p p' v) = A (M.tan v))
    (hΓ : ∀ k, M'.fibre (crossK E σ hx hx' hs hs' p p' k) = Γ (M.fibre k)) (hN : Orientation.Near A Γ T T') (o : Orientation.Or T) :
    E.orMor hF hsec σ hx hx' hs hs' (M.toOrx hF.2 hs hsec h o) = M'.toOrx hF.2 hs' hsec h' (glue hN o) := by
  obtain ⟨L, hL⟩ := p.linSet_nonempty hF.2 hs hsec
  obtain ⟨r, rfl⟩ := (M.readOr hF.2 hL h).surjective o
  have e0 : M.toOrx hF.2 hs hsec h (M.readOr hF.2 hL h r) = p.orTransfer (orPt B x hs) hF.2 hs r := (M.toOrx_eq_iff hF.2 hs hsec h _ r hL).2 (M.readOr_apply hF.2 hL hL h r).symm
  obtain ⟨r₁, r₂, r', H⟩ : ∃ r₁ r₂ r', IsCross E σ hx hx' hs hs' p p' hF hsec r r₁ r₂ r' := ⟨_, _, _, rfl, rfl, rfl⟩
  obtain ⟨L', hL', e, e2⟩ := IsCross.exists_value E σ hx hx' hs hs' p p' H hL
  refine (congrArg (E.orMor hF hsec σ hx hx' hs hs') (e0.trans H.fst.symm)).trans (H.mid.symm.trans ((IsCross.eq E σ hx hx' hs hs' p p' H).trans ((M'.toOrx_eq_iff hF.2 hs' hsec h' _ r' hL').2 ?_).symm))
  have n'' := M.near hF.2 hL h
  have n' := M'.near hF.2 hL' h'
  have n : Orientation.Near (crossT E σ hx hx' hs hs' p p') (crossK E σ hx hx' hs hs' p p') ⟨L, p.isFredholm_of_mem_linSet hF.2 L hL⟩ ⟨L', p'.isFredholm_of_mem_linSet hF.2 L' hL'⟩ := near_of_eq e
  refine (congrArg (glue n') (e2.trans (glue_eq_conjOr n e _).symm)).trans ((glue_glue n n' (n.trans n') _).trans ?_)
  rw [M.readOr_apply hF.2 hL hL h r]
  exact (Orientation.glue_congr _ _ hA hΓ _).trans (glue_glue n'' hN (n''.trans hN) _).symm

end ChartParam

end SFT
