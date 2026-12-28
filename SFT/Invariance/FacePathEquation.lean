import SFT.Invariance.FaceBlockExt
import SFT.Invariance.FaceGood
import SFT.Invariance.GermStab
import SFT.Hamiltonian.FaceBlockBranches
import SFT.Invariance.PathReadStrong

/-!
# The equation at a face for two germs with equal readings

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

A germ of variations `𝔤` over a building with two floors has two parts `u`, `v`. `IsFaceStab` collects a split stabilization at `𝔤` and operators `S`, `S_u`, `S_v` which are related along `𝔤`.

* **`IsFaceStab.onto_and_const`**: if all three operators are stabilized, then `𝔤.Onto` holds, and a variation which is constant on the parts and on the cylinders is `0`.
* **`IsFaceStab.nonempty_faceBlock`**: then the coordinates `FaceBlock` exist. The object need not be a solution.
* `IsFaceStab.exists_eq_one`: the linear form `ρ` takes the value `1`; `even_par_of_mem_linSet`: the operators of the parts at two germs have the same parity.
* **`IsFaceStab.equation_transfer`**: the equation at a face passes from one germ to another one with equal readings of the three orientations, for all coordinates and all related operators there.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Filter Topology

noncomputable section

namespace SFT

open Polyfold SFT.Orientation Polyfold.SBLocalization Polyfold.MPolyfold

/-- A family over an index set with two elements, from its two members. -/
theorem exists_family_of_two {B : Type*} {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) {α : B → Type*} (P : ∀ b, α b → Prop) {a : α u} {a' : α v} (h : P u a) (h' : P v a') : ∃ s : ∀ b, α b, s u = a ∧ s v = a' ∧ ∀ b, P b (s b) := by
  classical
  have h1 : ∀ b, ∃ y : α b, P b y := fun b => by
    rcases hall b with rfl | rfl
    exacts [⟨a, h⟩, ⟨a', h'⟩]
  let s : ∀ b, α b := update (update (fun b => (h1 b).choose) u a) v a'
  have e1 : s u = a := (update_of_ne huv _ _).trans (update_self _ _ _)
  have e2 : s v = a' := update_self _ _ _
  refine ⟨s, e1, e2, fun b => ?_⟩
  rcases hall b with rfl | rfl
  · rw [e1]; exact h
  · rw [e2]; exact h'

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **A split stabilization with related operators** at a germ with the parts `u`, `v`: `S` restricts to `S_u`, `S_v` along the variations, and its values over the cylinders are the unperturbed ones. -/
structure IsFaceStab {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv]
    (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (bu bv : B) (S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K)
    (Su : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K) (Sv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K)
    (𝒮 : Stab ↥(𝔤.point hx).T ↥(𝔤.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ)) (𝒮u : Stab ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K Cu Lu) (𝒮v : Stab ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K Cv Lv) : Prop where
  split : IsSplitStab (𝔤.dg hx) (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (ContinuousLinearMap.pi fun y => 𝔤.val hx y) ρ bu bv 𝒮 𝒮u 𝒮v
  rel_u : ∀ w, 𝔤.res hx hxb bu (S (𝔤.dg hx w)) = Su (𝔤.dgb hxb bu w)
  rel_v : ∀ w, 𝔤.res hx hxb bv (S (𝔤.dg hx w)) = Sv (𝔤.dgb hxb bv w)
  value : ∀ w y, 𝔤.val hx y (S (𝔤.dg hx w)) = 𝔤.dY f y w

namespace IsFaceStab

variable [Fintype B] {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
  {𝔤 : PartGerm A f x xb G} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {bu bv : B} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K}
  {Su : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K} {Sv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K}
  {𝒮 : Stab ↥(𝔤.point hx).T ↥(𝔤.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K Cu Lu} {𝒮v : Stab ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K Cv Lv}
  (h : IsFaceStab 𝔤 hx hxb ρ bu bv S Su Sv 𝒮 𝒮u 𝒮v) {hf : A.B.IsScFredholmSection f}
include h

/-- **From the stabilizations to the conditions on the variations.** -/
theorem onto_and_const (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hx w = t) {hS : S ∈ (𝔤.point hx).linSet f} {hSu : Su ∈ (𝔤.pointb hxb bu).linSet f} {hSv : Sv ∈ (𝔤.pointb hxb bv).linSet f} (g : 𝒮.Good (ptOpr hf (𝔤.point hx) hS)) (gu : 𝒮u.Good (ptOpr hf (𝔤.pointb hxb bu) hSu)) (gv : 𝒮v.Good (ptOpr hf (𝔤.pointb hxb bv) hSv))
    (ext : ∀ κ : ∀ b, ↥(𝔤.pointb hxb b).K, ∃ k, (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) k = κ ∧ (ContinuousLinearMap.pi fun y => 𝔤.val hx y) k = 0) :
    𝔤.Onto ∧ ∀ w, (∀ b, 𝔤.dgb hxb b w = 0) → (∀ y, 𝔤.dY f y w = 0) → 𝔤.dg hx w = 0 := by
  have key := IsSplitStab.onto_and_const (X := fun b => ↥(𝔤.pointb hxb b).T) (W := fun b => ↥(𝔤.pointb hxb b).K) (S := ptOpr hf (𝔤.point hx) hS) (Su := ptOpr hf (𝔤.pointb hxb bu) hSu) (Sv := ptOpr hf (𝔤.pointb hxb bv) hSv)
    (Y := LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) h.split hne hall h.rel_u h.rel_v (fun w => funext fun y => h.value w y) hρ (𝔤.res_val_injective hx hxb) g gu gv ext
  refine ⟨fun τ w => ?_, fun w h1 h2 => key.2 w (funext h1) (funext h2)⟩
  let τ' : ∀ b, ↥(𝔤.pointb hxb b).T := fun b => ⟨chartVec (𝔤.cb b).isChart (τ b).1, chartVec_mem_T (𝔤.pointb hxb b) (congrArg (A.X.PObj.levelVal 1) (τ b).2)⟩
  obtain ⟨v, h1, h2⟩ := key.1 τ' ⟨𝔤.c.fiberLin 𝔤.mem w, fiberLin_mem_K (𝔤.point hx) w⟩
  exact ⟨v, fun b => congrArg Subtype.val (congrFun h1 b), fun y => congrFun h2 y⟩

/-- The same for a family of operators. -/
theorem related {Sb : ∀ b, ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K} (hu : Sb bu = Su) (hv : Sb bv = Sv) (hall : ∀ b, b = bu ∨ b = bv) (honto : 𝔤.Onto) (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hx w = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) :
    (𝔤.blockData hx hxb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) := fun w => by
  refine ⟨funext fun b => ?_, funext fun y => h.value w y⟩
  rcases hall b with rfl | rfl
  · exact (h.rel_u w).trans (congrArg (fun L => L (𝔤.dgb hxb b w)) hu).symm
  · exact (h.rel_v w).trans (congrArg (fun L => L (𝔤.dgb hxb b w)) hv).symm

/-- **The coordinates at the face exist**, if there are forms with given restrictions to the parts and the values `0` over the cylinders. -/
theorem nonempty_faceBlock (hf : A.B.IsScFredholmSection f) (hS : S ∈ (𝔤.point hx).linSet f) (hSu : Su ∈ (𝔤.pointb hxb bu).linSet f) (hSv : Sv ∈ (𝔤.pointb hxb bv).linSet f) (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    (ext : ∀ κ : ∀ b, ↥(𝔤.pointb hxb b).K, ∃ k, (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) k = κ ∧ (ContinuousLinearMap.pi fun y => 𝔤.val hx y) k = 0)
    (honto : 𝔤.Onto) (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hx w = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) {t : ↥(𝔤.point hx).T} (ht : ρ t = 1) : Nonempty (FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) t) := by
  obtain ⟨Sb, e1, e2, -⟩ := exists_family_of_two hne hall (α := fun b => ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K) (fun b L => L ∈ (𝔤.pointb hxb b).linSet f) hSu hSv
  exact (𝔤.blockData hx hxb honto ρ hρ h0).nonempty_faceBlock_of_ext (h.related e1 e2 hall honto hρ h0) ext ((𝔤.point hx).isFredholm_of_mem_linSet hf S hS).finite_ker ht

/-- **The linear form of a split stabilization which is good takes the value `1`.** -/
theorem exists_eq_one {hS : S ∈ (𝔤.point hx).linSet f} (g : 𝒮.Good (ptOpr hf (𝔤.point hx) hS)) : ∃ t, ρ t = 1 := by
  obtain ⟨v, hv⟩ := g.2 (0, (0, 1))
  exact ⟨v.1, (h.split.out v.1).symm.trans (congrArg (fun p : ↥(𝔤.point hx).K × ((Lu × Lv) × ℝ) => p.2.2) hv)⟩

/-- **The equation passes from one germ to another one with equal readings.** At the first germ it is given in one system of coordinates, for the operators of the stabilization; at the second germ it holds in all coordinates and for all related operators. -/
theorem equation_transfer (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) {hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hx w = t} {hS : S ∈ (𝔤.point hx).linSet f} {hSu : Su ∈ (𝔤.pointb hxb bu).linSet f} {hSv : Sv ∈ (𝔤.pointb hxb bv).linSet f} (g : 𝒮.Good (ptOpr hf (𝔤.point hx) hS)) (gu : 𝒮u.Good (ptOpr hf (𝔤.pointb hxb bu) hSu)) (gv : 𝒮v.Good (ptOpr hf (𝔤.pointb hxb bv) hSv))
    {honto : 𝔤.Onto} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {t : ↥(𝔤.point hx).T} (𝔉 : FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) t) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥)
    {w : Orx f hf (A.X.PObj.levelVal 1 x) hx} {wu : Orx f hf (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)} {wv : Orx f hf (A.X.PObj.levelVal 1 (xb bv)) (hxb bv)} {j : ℕ}
    (heq : IsFaceEquation (𝔉.a₂ hne hall) (𝔉.g₂ hne hall) (𝔉.isIso_opC hc) (readOr hf hx w hS) (readOr hf (hxb bu) wu hSu) (readOr hf (hxb bv) wv hSv) j)
    {x' : A.X.PObj.Level 1} {B' : Type} [Fintype B'] {xb' : B' → A.X.PObj.Level 1} {Y' : Type} {G' : Y' → ScBanach} {𝔤' : PartGerm A f x' xb' G'} {hx' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
    {ρ' : ↥(𝔤'.point hx').T →L[ℝ] ℝ} {bu' bv' : B'} {S' : ↥(𝔤'.point hx').T →L[ℝ] ↥(𝔤'.point hx').K} {Su' : ↥(𝔤'.pointb hxb' bu').T →L[ℝ] ↥(𝔤'.pointb hxb' bu').K} {Sv' : ↥(𝔤'.pointb hxb' bv').T →L[ℝ] ↥(𝔤'.pointb hxb' bv').K}
    {𝒮' : Stab ↥(𝔤'.point hx').T ↥(𝔤'.point hx').K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u' : Stab ↥(𝔤'.pointb hxb' bu').T ↥(𝔤'.pointb hxb' bu').K Cu Lu} {𝒮v' : Stab ↥(𝔤'.pointb hxb' bv').T ↥(𝔤'.pointb hxb' bv').K Cv Lv}
    (h' : IsFaceStab 𝔤' hx' hxb' ρ' bu' bv' S' Su' Sv' 𝒮' 𝒮u' 𝒮v') (hne' : bu' ≠ bv') (hall' : ∀ b, b = bu' ∨ b = bv') {hS' : S' ∈ (𝔤'.point hx').linSet f} {hSu' : Su' ∈ (𝔤'.pointb hxb' bu').linSet f} {hSv' : Sv' ∈ (𝔤'.pointb hxb' bv').linSet f}
    (g' : 𝒮'.Good (ptOpr hf (𝔤'.point hx') hS')) (gu' : 𝒮u'.Good (ptOpr hf (𝔤'.pointb hxb' bu') hSu')) (gv' : 𝒮v'.Good (ptOpr hf (𝔤'.pointb hxb' bv') hSv'))
    {w' : Orx f hf (A.X.PObj.levelVal 1 x') hx'} {wu' : Orx f hf (A.X.PObj.levelVal 1 (xb' bu')) (hxb' bu')} {wv' : Orx f hf (A.X.PObj.levelVal 1 (xb' bv')) (hxb' bv')}
    (e : Stab.read g' (readOr hf hx' w' hS') = Stab.read g (readOr hf hx w hS)) (eu : Stab.read gu' (readOr hf (hxb' bu') wu' hSu') = Stab.read gu (readOr hf (hxb bu) wu hSu)) (ev : Stab.read gv' (readOr hf (hxb' bv') wv' hSv') = Stab.read gv (readOr hf (hxb bv) wv hSv))
    {honto' : 𝔤'.Onto} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx' v = t} {h0' : ∀ v, 𝔤'.dg hx' v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0} {t' : ↥(𝔤'.point hx').T} (𝔉' : FaceBlock (𝔤'.blockData hx' hxb' honto' ρ' hρ' h0') t') (hc' : (𝔤'.blockData hx' hxb' honto' ρ' hρ' h0').constVec = ⊥)
    {L : ↥(𝔤'.point hx').T →L[ℝ] ↥(𝔤'.point hx').K} (hL : L ∈ (𝔤'.point hx').linSet f) {Lb : ∀ b, ↥(𝔤'.pointb hxb' b).T →L[ℝ] ↥(𝔤'.pointb hxb' b).K} (hLb : ∀ b, Lb b ∈ (𝔤'.pointb hxb' b).linSet f) :
    IsFaceEquation (𝔉'.a₂ hne' hall') (𝔉'.g₂ hne' hall') (𝔉'.isIso_opC hc') (readOr hf hx' w' hL) (readOr hf (hxb' bu') wu' (hLb bu')) (readOr hf (hxb' bv') wv' (hLb bv')) j := by
  obtain ⟨Sb, e1, e2, -⟩ := exists_family_of_two hne hall (α := fun b => ↥(𝔤.pointb hxb b).T →L[ℝ] ↥(𝔤.pointb hxb b).K) (fun b L => L ∈ (𝔤.pointb hxb b).linSet f) hSu hSv
  obtain ⟨Sb', e1', e2', -⟩ := exists_family_of_two hne' hall' (α := fun b => ↥(𝔤'.pointb hxb' b).T →L[ℝ] ↥(𝔤'.pointb hxb' b).K) (fun b L => L ∈ (𝔤'.pointb hxb' b).linSet f) hSu' hSv'
  have k := isFaceEquation_transfer (X := fun b => ↥(𝔤.pointb hxb b).T) (W := fun b => ↥(𝔤.pointb hxb b).K) (X' := fun b => ↥(𝔤'.pointb hxb' b).T) (W' := fun b => ↥(𝔤'.pointb hxb' b).K) 𝔉 hne hall hc
    (S := ptOpr hf (𝔤.point hx) hS) (Su := ptOpr hf (𝔤.pointb hxb bu) hSu) (Sv := ptOpr hf (𝔤.pointb hxb bv) hSv) (h.related e1 e2 hall honto hρ h0) e1.symm e2.symm h.split g gu gv 𝔉' hne' hall' hc'
    (S' := ptOpr hf (𝔤'.point hx') hS') (Su' := ptOpr hf (𝔤'.pointb hxb' bu') hSu') (Sv' := ptOpr hf (𝔤'.pointb hxb' bv') hSv') (h'.related e1' e2' hall' honto' hρ' h0') e1'.symm e2'.symm h'.split g' gu' gv' e eu ev heq
  have cT : Cpt (ptOpr hf (𝔤'.point hx') hS') (ptOpr hf (𝔤'.point hx') hL) := ((𝔤'.point hx').isScPlusOp_sub_of_mem_linSet hf hL hS').isCompactOperator
  have cu : Cpt (ptOpr hf (𝔤'.pointb hxb' bu') hSu') (ptOpr hf (𝔤'.pointb hxb' bu') (hLb bu')) := ((𝔤'.pointb hxb' bu').isScPlusOp_sub_of_mem_linSet hf (hLb bu') hSu').isCompactOperator
  have cv : Cpt (ptOpr hf (𝔤'.pointb hxb' bv') hSv') (ptOpr hf (𝔤'.pointb hxb' bv') (hLb bv')) := ((𝔤'.pointb hxb' bv').isScPlusOp_sub_of_mem_linSet hf (hLb bv') hSv').isCompactOperator
  have k2 := k.cpt cT cu cv
  rwa [tr_readOr, tr_readOr, tr_readOr] at k2

end IsFaceStab

/-- **Operators at two points with stabilizations of the same size have the same parity.** -/
theorem even_par_of_mem_linSet {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] (hf : A.B.IsScFredholmSection f) {y y' : A.Obj} {p : ChartPoint A.B y} {p' : ChartPoint A.B y'}
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) {S' : ↥p'.T →L[ℝ] ↥p'.K} (hS' : S' ∈ p'.linSet f) {𝒮 : Stab ↥p.T ↥p.K C K} {𝒮' : Stab ↥p'.T ↥p'.K C K} (g : 𝒮.Good (ptOpr hf p hS)) (g' : 𝒮'.Good (ptOpr hf p' hS')) {L : ↥p'.T →L[ℝ] ↥p'.K} (hL : L ∈ p'.linSet f) :
    Even (Orientation.par (ptOpr hf p' hL) + Orientation.par (ptOpr hf p hS)) := by
  have c : Cpt (ptOpr hf p' hS') (ptOpr hf p' hL) := (p'.isScPlusOp_sub_of_mem_linSet hf hL hS').isCompactOperator
  have h1 := (near_refl c).even_par
  have h2 := g.even_par
  have h3 := g'.even_par
  rw [Nat.even_iff] at *
  omega

end SFT
