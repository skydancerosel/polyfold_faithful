import SFT.Invariance.FloorGermAssembly
import SFT.Invariance.FloorCoordChange
import SFT.Invariance.FacePathVanish
import Polyfold.Examples.SignDimZeroPush

/-!
# Related operators for two germs of variations with the same floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), Definition 12.5.1.

Let `Δ` be a change of germs (`GermChange`) from `𝔤'` to `𝔤`, and let `S` be an operator at the object, `S_b` operators at the parts, which are related along `𝔤`. Then the operators which correspond to them in the charts of `𝔤'` are related along `𝔤'`.

* `exists_crossOp_symm`: the operator at the source of a morphism which corresponds to a given one at the target.
* `GermChange.exists_dg`, `GermChange.dgb_j`: every variation of `𝔤'` has the vectors of one of `𝔤`.
* `GermChange.related_back_u`, `GermChange.related_back_v`: the restrictions to the floors.
* **`GermChange.val_back`**: the values over the trivial cylinders, from one operator with the unperturbed values for both germs.
* **`GermChange.exists_related`**: the operators along `𝔤'` which correspond to related operators along `𝔤`, and are related.
* **`GermChange.isFloorCoord`**: coordinates at the face for `𝔤'` give coordinates for `𝔤`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.SBLocalization SFT.Orientation

noncomputable section

namespace SFT

universe u

/-! ## 1. Operators at the source of a morphism -/

section Cross

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The operator at the source of `σ` which corresponds to a given operator at the target.** -/
theorem exists_crossOp_symm (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x x' : A.X.PObj.Level 1} {σ : A.Mor} (h1 : A.X.src σ = A.X.PObj.levelVal 1 x) (h2 : A.X.tgt σ = A.X.PObj.levelVal 1 x')
    (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {p' : ChartPoint A.B (A.X.PObj.levelVal 1 x')} {S' : ↥p'.T →L[ℝ] ↥p'.K} (hS' : S' ∈ p'.linSet f) :
    ∃ S : ↥p.T →L[ℝ] ↥p.K, S ∈ p.linSet f ∧ ∀ v, S' (crossT A.E σ h1 h2 hs hs' p p' v) = crossK A.E σ h1 h2 hs hs' p p' (S v) := by
  have m₁ := A.E.morTx_mem hF hsec σ h1 h2 hs hs' _ (p'.conj_mem_linSet (orPt A.B _ hs') hF.2 hs' hS')
  refine ⟨_, (orPt A.B _ hs).conj_mem_linSet p hF.2 hs m₁, fun v => ?_⟩
  let o := orPt A.B _ hs
  let o' := orPt A.B _ hs'
  let w := A.E.morTx σ h1 h2 hs hs' (p.transferT o v)
  symm
  change o'.transferK p' (A.E.morKx σ h1 h2 hs hs' (p.transferK o (o.transferK p ((A.E.morKx σ h1 h2 hs hs').symm (p'.transferK o' (S' (o'.transferT p' (A.E.morTx σ h1 h2 hs hs' (p.transferT o v))))))))) = S' (o'.transferT p' w)
  rw [ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply, ContinuousLinearEquiv.apply_symm_apply, ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply]

end Cross

/-! ## 2. The change of the germ, from `𝔤` to `𝔤'` -/

namespace GermChange

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B B' : Type} {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}
  {𝔤 : PartGerm A f x xb G} {𝔤' : PartGerm A f x xb' G'} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')
include Δ

/-- Every vector `Dg'(0) v'` is a vector `Dg(0) v`. -/
theorem exists_dg (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t) (v' : 𝔤'.V 0) : ∃ v, 𝔤.dg hx v = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx v') :=
  (hρ _).1 ((Δ.ρ_eq _).trans (by rw [(hρ' _).2 ⟨v', rfl⟩, mul_zero]))

theorem dg_j {v : 𝔤.V 0} {v' : 𝔤'.V 0} (h : 𝔤.dg hx v = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx v')) : 𝔤'.dg hx (Δ.j v) = 𝔤'.dg hx v' := ((𝔤'.point hx).transferT (𝔤.point hx)).injective ((Δ.dg_eq v).symm.trans h)

/-- The variations of the parts are the same. -/
theorem dgb_j (h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0) {v : 𝔤.V 0} {v' : 𝔤'.V 0} (h : 𝔤.dg hx v = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx v')) (b : B') : 𝔤'.dgb hxb' b (Δ.j v) = 𝔤'.dgb hxb' b v' :=
  sub_eq_zero.1 ((map_sub (𝔤'.dgb hxb' b) _ _).symm.trans (h0' _ ((map_sub (𝔤'.dg hx) _ _).trans (sub_eq_zero.2 (Δ.dg_j h))) b))

variable {S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t))
  (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t)
include e hρ hρ'

/-- **The restriction to the part `u`** for the corresponding operators. -/
theorem related_back_u (h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0) {Su' : ↥(𝔤'.pointb hxb' bu').T →L[ℝ] ↥(𝔤'.pointb hxb' bu').K} {Su : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K} (eu : ∀ t, Su (Δ.Tu t) = Δ.Ku (Su' t))
    (h : ∀ v, 𝔤.res hx hxb bu (S (𝔤.dg hx v)) = Su (𝔤.dgb hxb bu v)) (v' : 𝔤'.V 0) : 𝔤'.res hx hxb' bu' (S' (𝔤'.dg hx v')) = Su' (𝔤'.dgb hxb' bu' v') := by
  obtain ⟨v, hv⟩ := Δ.exists_dg hρ hρ' v'
  refine Δ.Ku.injective ((Δ.res_u _).symm.trans ((congrArg (𝔤.res hx hxb bu) ((e _).symm.trans (congrArg S hv.symm))).trans ((h v).trans ?_)))
  exact (congrArg Su (Δ.dgb_u v)).trans ((eu _).trans (congrArg (fun t => Δ.Ku (Su' t)) (Δ.dgb_j h0' hv bu')))

/-- **The restriction to the part `v`** for the corresponding operators. -/
theorem related_back_v (h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0) {Sv' : ↥(𝔤'.pointb hxb' bv').T →L[ℝ] ↥(𝔤'.pointb hxb' bv').K} {Sv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K} (ev : ∀ t, Sv (Δ.Tv t) = Δ.Kv (Sv' t))
    (h : ∀ v, 𝔤.res hx hxb bv (S (𝔤.dg hx v)) = Sv (𝔤.dgb hxb bv v)) (v' : 𝔤'.V 0) : 𝔤'.res hx hxb' bv' (S' (𝔤'.dg hx v')) = Sv' (𝔤'.dgb hxb' bv' v') := by
  obtain ⟨v, hv⟩ := Δ.exists_dg hρ hρ' v'
  refine Δ.Kv.injective ((Δ.res_v _).symm.trans ((congrArg (𝔤.res hx hxb bv) ((e _).symm.trans (congrArg S hv.symm))).trans ((h v).trans ?_)))
  exact (congrArg Sv (Δ.dgb_v v)).trans ((ev _).trans (congrArg (fun t => Δ.Kv (Sv' t)) (Δ.dgb_j h0' hv bv')))

/-- **The values over the trivial cylinders.** Let `S₁`, `S₁'` be corresponding operators which have the unperturbed values for `𝔤` and `𝔤'`. We assume that there are forms with given restrictions to the parts of `𝔤'` and with the value `0` over the cylinders, and that the forms with the value `0` for `𝔤'` have the value `0` for `𝔤`.
If `S` has the unperturbed values for `𝔤`, then so has `S'` for `𝔤'`. -/
theorem val_back (hall : ∀ b, b = bu ∨ b = bv) {S₁' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S₁ : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e₁ : ∀ t, S₁ ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S₁' t))
    (h₁ : ∀ v y, 𝔤.val hx y (S₁ (𝔤.dg hx v)) = 𝔤.dY f y v) (h₁' : ∀ v y, 𝔤'.val hx y (S₁' (𝔤'.dg hx v)) = 𝔤'.dY f y v) (hext : ∀ κ : ∀ b, ↥(𝔤'.pointb hxb' b).K, ∃ k, (∀ b, 𝔤'.res hx hxb' b k = κ b) ∧ ∀ y, 𝔤'.val hx y k = 0)
    (hcol : ∀ k, (∀ y, 𝔤'.val hx y k = 0) → ∀ y, 𝔤.val hx y ((𝔤'.point hx).transferK (𝔤.point hx) k) = 0) (h : ∀ v y, 𝔤.val hx y (S (𝔤.dg hx v)) = 𝔤.dY f y v) (v' : 𝔤'.V 0) (y : Y') : 𝔤'.val hx y (S' (𝔤'.dg hx v')) = 𝔤'.dY f y v' := by
  obtain ⟨v, hv⟩ := Δ.exists_dg hρ hρ' v'
  let K₀ := (𝔤'.point hx).transferK (𝔤.point hx)
  let k := S' (𝔤'.dg hx v') - S₁' (𝔤'.dg hx v')
  have h2 : K₀ k = S (𝔤.dg hx v) - S₁ (𝔤.dg hx v) := (map_sub K₀ _ _).trans (congrArg₂ (· - ·) ((e _).symm.trans (congrArg S hv.symm)) ((e₁ _).symm.trans (congrArg S₁ hv.symm)))
  obtain ⟨k₀, h3, h4⟩ := hext fun b => 𝔤'.res hx hxb' b k
  have h5 : K₀ (k₀ - k) = 0 := by
    refine 𝔤.res_val_injective hx hxb _ (funext fun b => ?_) (funext fun z => ?_)
    · change 𝔤.res hx hxb b (K₀ (k₀ - k)) = 0
      rcases hall b with rfl | rfl
      · refine (Δ.res_u _).trans ((congrArg _ ((map_sub (𝔤'.res hx hxb' bu') _ _).trans (sub_eq_zero.2 (h3 bu')))).trans (map_zero _))
      · refine (Δ.res_v _).trans ((congrArg _ ((map_sub (𝔤'.res hx hxb' bv') _ _).trans (sub_eq_zero.2 (h3 bv')))).trans (map_zero _))
    · change 𝔤.val hx z (K₀ (k₀ - k)) = 0
      have h6 : 𝔤.val hx z (K₀ k) = 0 := (congrArg (𝔤.val hx z) h2).trans ((map_sub (𝔤.val hx z) _ _).trans (sub_eq_zero.2 ((h v z).trans (h₁ v z).symm)))
      exact (congrArg (𝔤.val hx z) (map_sub K₀ _ _)).trans ((map_sub (𝔤.val hx z) _ _).trans ((congrArg₂ (· - ·) (hcol k₀ h4 z) h6).trans (sub_zero _)))
  have h7 : k₀ = k := sub_eq_zero.1 (K₀.injective (h5.trans (map_zero K₀).symm))
  have h8 : 𝔤'.val hx y k = 0 := h7 ▸ h4 y
  exact (sub_eq_zero.1 ((map_sub (𝔤'.val hx y) _ _).symm.trans h8)).trans (h₁' v' y)

end GermChange

/-! ## 3. The coordinates at the face -/

namespace GermChange

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B B' : Type} [Fintype B] [Fintype B'] {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}
  {𝔤 : PartGerm A f x xb G} {𝔤' : PartGerm A f x xb' G'} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')
  {S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t))
  {EE FF L₂ L₁ F₂ F₁ C₂ C₁ D₂ D₁ : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [NormedAddCommGroup FF] [NormedSpace ℝ FF] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [CompleteSpace C₂] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [CompleteSpace D₂] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]
include Δ e

/-- **Coordinates at the face for `𝔤'` give coordinates for `𝔤`.** Those of the building are the same coordinates `t'`, `k'` of the tangent space and of the forms, composed with the transition of the charts at `x`; those of the floors are composed with `Tσ_u`, `μ(σ_u, ·)` and `Tσ_v`, `μ(σ_v, ·)`. -/
theorem isFloorCoord {honto : 𝔤.Onto} {honto' : 𝔤'.Onto} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0}
    (hall' : ∀ b, b = bu' ∨ b = bv') {t' : ↥(𝔤'.point hx).T ≃L[ℝ] EE} {k' : ↥(𝔤'.point hx).K ≃L[ℝ] FF} {t : ↥(𝔤.point hx).T ≃L[ℝ] EE} {k : ↥(𝔤.point hx).K ≃L[ℝ] FF} (ht : ∀ w, t ((𝔤'.point hx).transferT (𝔤.point hx) w) = t' w) (hk : ∀ w, k ((𝔤'.point hx).transferK (𝔤.point hx) w) = k' w)
    {s : EE ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : FF ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Au : L₂ ≃L[ℝ] (↥(𝔤'.pointb hxb' bu').T × C₂)} {Av : L₁ ≃L[ℝ] (↥(𝔤'.pointb hxb' bv').T × C₁)} {Gu : F₂ ≃L[ℝ] (↥(𝔤'.pointb hxb' bu').K × D₂)} {Gv : F₁ ≃L[ℝ] (↥(𝔤'.pointb hxb' bv').K × D₁)}
    {Cc : (C₂ × C₁) →L[ℝ] (D₂ × D₁)} {r : ℝ}
    (H : BlockData.IsFloorCoord (X := fun b => ↥(𝔤'.pointb hxb' b).T) (W := fun b => ↥(𝔤'.pointb hxb' b).K) (C := C₂ × C₁) (D := D₂ × D₁) (𝔤'.blockData hx hxb' honto' ρ' hρ' h0') bu' bv' (Orientation.faceE (t'.trans s) Au Av) (Orientation.faceF (k'.trans sF) Gu Gv) S' Cc r) :
    BlockData.IsFloorCoord (X := fun b => ↥(𝔤.pointb hxb b).T) (W := fun b => ↥(𝔤.pointb hxb b).K) (C := C₂ × C₁) (D := D₂ × D₁) (𝔤.blockData hx hxb honto ρ hρ h0) bu bv
      (Orientation.faceE (t.trans s) (Au.trans (Δ.Tu.prodCongr (ContinuousLinearEquiv.refl ℝ C₂))) (Av.trans (Δ.Tv.prodCongr (ContinuousLinearEquiv.refl ℝ C₁))))
      (Orientation.faceF (k.trans sF) (Gu.trans (Δ.Ku.prodCongr (ContinuousLinearEquiv.refl ℝ D₂))) (Gv.trans (Δ.Kv.prodCongr (ContinuousLinearEquiv.refl ℝ D₁)))) S Cc (Δ.c * r) := by
  have h1 := H.change (𝔅 := 𝔤.blockData hx hxb honto ρ hρ h0) (S := S) hall' ((𝔤'.point hx).transferT (𝔤.point hx)) ((𝔤'.point hx).transferK (𝔤.point hx)) Δ.j Δ.Tu Δ.Tv Δ.Ku Δ.Kv Δ.ρ_eq Δ.dg_eq Δ.dgb_u Δ.dgb_v Δ.res_u Δ.res_v e
  refine h1.congr (fun w => ?_) fun w => ?_
  · let aT := (𝔤'.point hx).transferT (𝔤.point hx)
    have h2 : t w = t' (aT.symm w) := (congrArg t (aT.apply_symm_apply w).symm).trans (ht _)
    exact (congrArg (fun z => Orientation.faceE ((ContinuousLinearEquiv.refl ℝ EE).trans s) (Au.trans (Δ.Tu.prodCongr (ContinuousLinearEquiv.refl ℝ C₂))) (Av.trans (Δ.Tv.prodCongr (ContinuousLinearEquiv.refl ℝ C₁))) z) h2).trans
      (Orientation.faceE_change aT (t'.trans s) Au Av Δ.Tu Δ.Tv w)
  · let aK := (𝔤'.point hx).transferK (𝔤.point hx)
    have h2 : k w = k' (aK.symm w) := (congrArg k (aK.apply_symm_apply w).symm).trans (hk _)
    exact (congrArg (fun z => Orientation.faceF ((ContinuousLinearEquiv.refl ℝ FF).trans sF) (Gu.trans (Δ.Ku.prodCongr (ContinuousLinearEquiv.refl ℝ D₂))) (Gv.trans (Δ.Kv.prodCongr (ContinuousLinearEquiv.refl ℝ D₁))) z) h2).trans
      (Orientation.faceF_change aK (k'.trans sF) Gu Gv Δ.Ku Δ.Kv w)

/-! ## 4. The corresponding related operators -/

section Exists

include Δ
omit e in
/-- **The operators along `𝔤'` which correspond to related operators along `𝔤`.** `S₀` is a perturbation with `(f + S₀)(x) = 0` whose values over the cylinders are `0` along both germs; the hypotheses `hext`, `hcol` are those of `GermChange.val_back`. -/
theorem exists_related (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hall : ∀ b, b = bu ∨ b = bv) (hne' : bu' ≠ bv') (hall' : ∀ b, b = bu' ∨ b = bv')
    {honto : 𝔤.Onto} {honto' : 𝔤'.Onto} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0}
    {S₀ : A.Obj → A.W} (s1 : A.B.IsScPlusSection S₀) (s3 : IsZeroAt A.P (sectionAdd A.P f S₀) (A.X.PObj.levelVal 1 x)) (hY : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y w (𝔤.c.principal S₀ (𝔤.g w)) = 0) (hY' : ∀ᶠ w in 𝓝 (0 : 𝔤'.V 0), ∀ y, 𝔤'.nY y w (𝔤'.c.principal S₀ (𝔤'.g w)) = 0)
    (hext : ∀ κ : ∀ b, ↥(𝔤'.pointb hxb' b).K, ∃ k, (∀ b, 𝔤'.res hx hxb' b k = κ b) ∧ ∀ y, 𝔤'.val hx y k = 0) (hcol : ∀ k, (∀ y, 𝔤'.val hx y k = 0) → ∀ y, 𝔤.val hx y ((𝔤'.point hx).transferK (𝔤.point hx) k) = 0)
    {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (hS : S ∈ (𝔤.point hx).linSet f) {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hxb b).linSet f) (hrel : (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb)) :
    ∃ (S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K) (Sb' : ∀ b, ↥(𝔤'.pointb hxb' b).T →L[ℝ] ↥(𝔤'.pointb hxb' b).K), S' ∈ (𝔤'.point hx).linSet f ∧ (∀ b, Sb' b ∈ (𝔤'.pointb hxb' b).linSet f) ∧
      (∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t)) ∧ (∀ t, Sb bu (Δ.Tu t) = Δ.Ku (Sb' bu' t)) ∧ (∀ t, Sb bv (Δ.Tv t) = Δ.Kv (Sb' bv' t)) ∧
      (𝔤'.blockData hx hxb' honto' ρ' hρ' h0').Related S' (ContinuousLinearMap.piMap Sb') := by
  classical
  -- the operators
  let S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K := ((𝔤.point hx).transferK (𝔤'.point hx) : ↥(𝔤.point hx).K →L[ℝ] ↥(𝔤'.point hx).K) ∘L S ∘L ((𝔤'.point hx).transferT (𝔤.point hx) : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤.point hx).T)
  have hS' : S' ∈ (𝔤'.point hx).linSet f := (𝔤.point hx).conj_mem_linSet (𝔤'.point hx) hF.2 hx hS
  have e1 : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t) := fun t => (((𝔤.point hx).transferK_trans_apply (𝔤'.point hx) (𝔤.point hx) _).trans ((𝔤.point hx).transferK_self_apply _)).symm
  obtain ⟨Su', m1, eu⟩ := exists_crossOp_symm hF hsec Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) (p := 𝔤'.pointb hxb' bu') (hSb bu)
  obtain ⟨Sv', m2, ev⟩ := exists_crossOp_symm hF hsec Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) (p := 𝔤'.pointb hxb' bv') (hSb bv)
  obtain ⟨Sb', hSb', rfl, rfl⟩ : ∃ Sb' : ∀ b, ↥(𝔤'.pointb hxb' b).T →L[ℝ] ↥(𝔤'.pointb hxb' b).K, (∀ b, Sb' b ∈ (𝔤'.pointb hxb' b).linSet f) ∧ Sb' bu' = Su' ∧ Sb' bv' = Sv' := by
    have h1 : ∀ b, ∃ L : ↥(𝔤'.pointb hxb' b).T →L[ℝ] ↥(𝔤'.pointb hxb' b).K, L ∈ (𝔤'.pointb hxb' b).linSet f ∧ (∀ h : b = bu', h ▸ L = Su') ∧ ∀ h : b = bv', h ▸ L = Sv' := fun b => by
      rcases hall' b with rfl | rfl
      · exact ⟨Su', m1, fun _ => rfl, fun h => absurd h hne'⟩
      · exact ⟨Sv', m2, fun h => absurd h.symm hne', fun _ => rfl⟩
    choose L h2 h3 h4 using h1
    exact ⟨L, h2, h3 bu' rfl, h4 bv' rfl⟩
  refine ⟨S', Sb', hS', hSb', e1, eu, ev, fun w => ⟨funext fun b => ?_, funext fun z => ?_⟩⟩
  · rcases hall' b with rfl | rfl
    · exact Δ.related_back_u e1 hρ hρ' h0' eu (fun w => congrFun (hrel w).1 bu) w
    · exact Δ.related_back_v e1 hρ hρ' h0' ev (fun w => congrFun (hrel w).1 bv) w
  · exact Δ.val_back e1 hρ hρ' hall (fun t => (𝔤'.point hx).stabT_transferT (𝔤.point hx) hF.2 s1 s3 t) (𝔤.val_stabT hx hF.2 s1 s3 hY) (𝔤'.val_stabT hx hF.2 s1 s3 hY') hext hcol (fun w y => congrFun (hrel w).2 y) w z

end Exists

end GermChange

end SFT
