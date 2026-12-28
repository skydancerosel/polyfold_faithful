import SFT.Invariance.FloorGermTransfer
import SFT.Invariance.FaceGood
import SFT.Invariance.DecoOrientationLaws
import SFT.Orientation.NeckMatchStab
import SFT.Invariance.GermStab
import Polyfold.Examples.SignDimZeroPush

/-!
# Stabilizations at a face and the change of the germ

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

Two germs of variations of the same object, with the same floors as parts, differ by the transition of the charts and by one morphism for each part. Here a stabilization at one germ is carried to the other one.

* `Stab.push`: the stabilization `(Γ c, U π A⁻¹)` of `Γ T A⁻¹`; **`Stab.push_good_iff`**, **`Stab.read_push`**: the reading of an orientation is the same if `det U > 0`.
* **`IsSplitStab.push`**: if the maps of the two germs correspond to each other, the image of a split stabilization is a split stabilization.
* `lastScale`: the factor `c` for the last condition.
* **`readOr_transfer`**, **`readOr_orMor`**: the value of an orientation at the image of an operator, for another chart at `x` and for a morphism.
* **`pos_of_inward`**: the factor of two functionals which are not positive on the inward vectors is positive.
* `GermChange`: the change between two germs. **`IsFloorGerm.nonempty_germChange`**: it exists if the parts are the same floors.
* **`GermChange.isSplitStab`**: the image of a split stabilization; `GermChange.good_iff`, `GermChange.read_eq`, `GermChange.exists_u`, `GermChange.exists_v`: the operators, the stabilized ones, and the readings.
* `GermChange.res_u`, `GermChange.res_v`: related operators have related images. `IsFloorGerm.val_transferK`, `IsFloorGerm.eventually_value_section`: the image of a form which is `0` on the trivial cylinders has the value `0`, also along the germ.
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

/-! ## 1. The image of a stabilization -/

namespace Orientation

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
variable {C K : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- The stabilization `(Γ c, U π A⁻¹)`. -/
def Stab.push (A : E ≃L[ℝ] G) (Γ : F ≃L[ℝ] H) (U : K ≃L[ℝ] K) (𝒮 : Stab E F C K) : Stab G H C K := (𝒮.pull A.symm Γ.symm).mapK U

variable {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} {U : K ≃L[ℝ] K} {T : FredholmOp E F} {S : FredholmOp G H} {𝒮 : Stab E F C K}

theorem Stab.push_c (x : C) : (𝒮.push A Γ U).c x = Γ (𝒮.c x) := rfl

theorem Stab.push_π (t : E) : (𝒮.push A Γ U).π (A t) = U (𝒮.π t) := congrArg (fun z => U (𝒮.π z)) (A.symm_apply_apply t)

theorem conj_symm_apply (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (v : G) : T.1 (A.symm v) = Γ.symm (S.1 v) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, ← e, A.apply_symm_apply]

/-- **The image stabilizes `Γ T A⁻¹`** if and only if the given one stabilizes `T`. -/
theorem Stab.push_good_iff (e : ∀ v, S.1 (A v) = Γ (T.1 v)) : (𝒮.push A Γ U).Good S ↔ 𝒮.Good T :=
  (Stab.good_mapK (𝒮 := 𝒮.pull A.symm Γ.symm) (T := S) U).trans (Stab.pull_good_iff (conj_symm_apply e))

/-- **The reading in the image** is the reading in the given stabilization. -/
theorem Stab.read_push (hU : 0 < LinearMap.det (U : K →ₗ[ℝ] K)) (e : ∀ v, S.1 (A v) = Γ (T.1 v)) (h : 𝒮.Good T) (h' : (𝒮.push A Γ U).Good S) (r : Or T) : Stab.read h' (conjOr A Γ e r) = Stab.read h r := by
  have h1 : (𝒮.pull A.symm Γ.symm).Good S := (Stab.pull_good_iff (conj_symm_apply e)).2 h
  refine (Stab.read_mapK_of_det U hU h1 h' _).trans ((Stab.read_pull (conj_symm_apply e) h1 h _).symm.trans (congrArg (Stab.read h) ?_))
  exact (conjOr_conjOr_congr (A'' := ContinuousLinearEquiv.refl ℝ _) (Γ'' := ContinuousLinearEquiv.refl ℝ _) _ _ (fun _ => rfl) (fun v => A.symm_apply_apply v) (fun k => Γ.symm_apply_apply k) r).trans (conjOr_refl _ _)

end Orientation

theorem det_refl_pos (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] : 0 < LinearMap.det (ContinuousLinearEquiv.refl ℝ K : K →ₗ[ℝ] K) := by
  rw [show (ContinuousLinearEquiv.refl ℝ K : K →ₗ[ℝ] K) = LinearMap.id from rfl, LinearMap.det_id]
  exact one_pos

/-- The factor `c` for the last condition. -/
def lastScale (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] {c : ℝ} (hc : c ≠ 0) : (K × ℝ) ≃L[ℝ] (K × ℝ) := (ContinuousLinearEquiv.refl ℝ K).prodCongr (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc))

theorem lastScale_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {c : ℝ} (hc : c ≠ 0) (y : K × ℝ) : lastScale K hc y = (y.1, y.2 * c) := rfl

theorem det_lastScale_pos (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {c : ℝ} (hc : 0 < c) : 0 < LinearMap.det (lastScale K hc.ne' : (K × ℝ) →ₗ[ℝ] (K × ℝ)) := by
  have h : (lastScale K hc.ne' : (K × ℝ) →ₗ[ℝ] (K × ℝ)) = LinearMap.prodMap LinearMap.id (c • LinearMap.id) := LinearMap.ext fun y => Prod.ext rfl (mul_comm _ _)
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  simpa using hc

section Split

variable {V T K Z V' T' K' Z' Cu Cv Ku Kv : Type*} {B B' : Type} [Fintype B] [Fintype B'] {X W : B → Type*} {X' W' : B' → Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [NormedAddCommGroup T'] [NormedSpace ℝ T'] [CompleteSpace T'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K']
  [∀ b, NormedAddCommGroup (X' b)] [∀ b, NormedSpace ℝ (X' b)] [∀ b, CompleteSpace (X' b)] [∀ b, NormedAddCommGroup (W' b)] [∀ b, NormedSpace ℝ (W' b)] [∀ b, CompleteSpace (W' b)]
  [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [CompleteSpace Ku]
  [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv] [CompleteSpace Kv]
  [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z']

/-- **The image of a split stabilization is a split stabilization.** `a`, `Γ`, `a_u`, `Γ_u`, `a_v`, `Γ_v` are the changes of the coordinates, `j` is the change of the variations. It is not supposed that the operators are stabilized. The images of the columns have the value `0` over the cylinders by hypothesis, since the values of the two germs over the cylinders are not compared. -/
theorem IsSplitStab.push {D : V → T} {Dp : V → ∀ b, X b} {np : K → ∀ b, W b} {nz : K → Z} {ρ : T → ℝ} {u v : B} {D' : V' → T'} {Dp' : V' → ∀ b, X' b} {np' : K' → ∀ b, W' b} {nz' : K' → Z'} {ρ' : T' → ℝ} {u' v' : B'}
    {𝒮 : Stab T' K' (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u : Stab (X' u') (W' u') Cu Ku} {𝒮v : Stab (X' v') (W' v') Cv Kv} (h : IsSplitStab D' Dp' np' nz' ρ' u' v' 𝒮 𝒮u 𝒮v)
    {a : T' ≃L[ℝ] T} {Γ : K' ≃L[ℝ] K} {au : X' u' ≃L[ℝ] X u} {Γu : W' u' ≃L[ℝ] W u} {av : X' v' ≃L[ℝ] X v} {Γv : W' v' ≃L[ℝ] W v} {j : V → V'} (hD : ∀ w, D w = a (D' (j w))) (hu : ∀ w, Dp w u = au (Dp' (j w) u')) (hv : ∀ w, Dp w v = av (Dp' (j w) v'))
    (nu : ∀ k, np (Γ k) u = Γu (np' k u')) (nv : ∀ k, np (Γ k) v = Γv (np' k v')) (hz : ∀ x, nz (Γ (𝒮.c x)) = 0) {c : ℝ} (hc : c ≠ 0) (hρ : ∀ t, ρ (a t) = c * ρ' t) :
    IsSplitStab D Dp np nz ρ u v (𝒮.push a Γ (lastScale _ hc)) (𝒮u.push au Γu (ContinuousLinearEquiv.refl ℝ _)) (𝒮v.push av Γv (ContinuousLinearEquiv.refl ℝ _)) where
  col_u x := (nu _).trans (congrArg Γu (h.col_u x))
  col_v x := (nv _).trans (congrArg Γv (h.col_v x))
  col_z x := hz x
  cond w := by
    rw [hD, hu, hv, Stab.push_π, Stab.push_π, Stab.push_π]
    exact h.cond (j w)
  out t := by
    obtain ⟨t', rfl⟩ := a.surjective t
    rw [Stab.push_π, lastScale_apply, hρ, h.out, mul_comm]

end Split

/-! ## 2. The values of the orientations -/

section Values

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- **The value of an orientation at `x` in another chart point.** -/
theorem readOr_transfer {x : A.X.PObj.Level 1} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)}
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) {S' : ↥p'.T →L[ℝ] ↥p'.K} (hS' : S' ∈ p'.linSet f) (e : ∀ v, S' (p.transferT p' v) = p.transferK p' (S v)) :
    readOr hf hys o hS' = conjOr (p.transferT p') (p.transferK p') (T := ptOpr hf p hS) (T' := ptOpr hf p' hS') e (readOr hf hys o hS) := by
  have h1 : (orPt A.B _ hys).orTransfer p' hf hys o = p.orTransfer p' hf hys ((orPt A.B _ hys).orTransfer p hf hys o) := (Equiv.congr_fun ((orPt A.B _ hys).orTransfer_trans p p' hf hys) o).symm
  exact conj_value hf (p.transferT p') (p.transferK p') (p.transfer_mem_linSet p' hf hys) _ _ h1 hS hS' e

/-- **The value of `σ_* o`** at the image of an operator. -/
theorem readOr_orMor (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x x' : A.X.PObj.Level 1} {σ : A.Mor} (h1 : A.X.src σ = A.X.PObj.levelVal 1 x) (h2 : A.X.tgt σ = A.X.PObj.levelVal 1 x')
    (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hs) {o' : Orx f hF.2 (A.X.PObj.levelVal 1 x') hs'} (ho : A.E.orMor hF hsec σ h1 h2 hs hs' o = o')
    {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {p' : ChartPoint A.B (A.X.PObj.levelVal 1 x')} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) :
    ∃ (S' : ↥p'.T →L[ℝ] ↥p'.K) (hS' : S' ∈ p'.linSet f) (e : ∀ v, S' (crossT A.E σ h1 h2 hs hs' p p' v) = crossK A.E σ h1 h2 hs hs' p p' (S v)),
      readOr hF.2 hs' o' hS' = conjOr (crossT A.E σ h1 h2 hs hs' p p') (crossK A.E σ h1 h2 hs hs' p p') (T := ptOpr hF.2 p hS) (T' := ptOpr hF.2 p' hS') e (readOr hF.2 hs o hS) := by
  have h3 : o = p.orTransfer (orPt A.B _ hs) hF.2 hs ((orPt A.B _ hs).orTransfer p hF.2 hs o) := (((orPt A.B _ hs).orTransfer p hF.2 hs).symm_apply_apply o).symm
  have H : IsCross A.E σ h1 h2 hs hs' p p' hF hsec ((orPt A.B _ hs).orTransfer p hF.2 hs o) o o' ((orPt A.B _ hs').orTransfer p' hF.2 hs' o') := ⟨h3, ho.symm, rfl⟩
  exact H.exists_value A.E σ h1 h2 hs hs' p p' hS

/-- The image of an operator under a morphism. -/
theorem exists_crossOp (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x x' : A.X.PObj.Level 1} {σ : A.Mor} (h1 : A.X.src σ = A.X.PObj.levelVal 1 x) (h2 : A.X.tgt σ = A.X.PObj.levelVal 1 x')
    (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {p' : ChartPoint A.B (A.X.PObj.levelVal 1 x')} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) :
    ∃ S' : ↥p'.T →L[ℝ] ↥p'.K, S' ∈ p'.linSet f ∧ ∀ v, S' (crossT A.E σ h1 h2 hs hs' p p' v) = crossK A.E σ h1 h2 hs hs' p p' (S v) := by
  have m₁ := p.conj_mem_linSet (orPt A.B _ hs) hF.2 hs hS
  have m₂ := A.E.lemma_12_5_1_one hF hsec σ h1 h2 hs hs' m₁
  have m₃ := (orPt A.B _ hs').conj_mem_linSet p' hF.2 hs' m₂
  exact ⟨_, m₃, fun v => ((orPt A.B _ hs').transfer_conj_apply p' _ _).trans (congrArg _ ((linMor_morTx A.E σ h1 h2 hs hs' _ _).trans (congrArg _ (p.transfer_conj_apply (orPt A.B _ hs) S v))))⟩

/-- **A stabilization at a part and its image under a morphism**: the operators, and the readings of the orientations. -/
theorem exists_part (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x x' : A.X.PObj.Level 1} {σ : A.Mor} (h1 : A.X.src σ = A.X.PObj.levelVal 1 x) (h2 : A.X.tgt σ = A.X.PObj.levelVal 1 x')
    (hs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hs' : A.X.PObj.levelVal 1 x' ∈ A.X.PObj.smoothSet) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {p' : ChartPoint A.B (A.X.PObj.levelVal 1 x')} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f)
    {C L : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {𝒮 : Stab ↥p.T ↥p.K C L} :
    ∃ (S' : ↥p'.T →L[ℝ] ↥p'.K) (hS' : S' ∈ p'.linSet f), (∀ v, S' (crossT A.E σ h1 h2 hs hs' p p' v) = crossK A.E σ h1 h2 hs hs' p p' (S v)) ∧
      ((𝒮.push (crossT A.E σ h1 h2 hs hs' p p') (crossK A.E σ h1 h2 hs hs' p p') (ContinuousLinearEquiv.refl ℝ _)).Good (ptOpr hF.2 p' hS') ↔ 𝒮.Good (ptOpr hF.2 p hS)) ∧
      ∀ (o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hs) (o' : Orx f hF.2 (A.X.PObj.levelVal 1 x') hs'), A.E.orMor hF hsec σ h1 h2 hs hs' o = o' →
        ∀ (h' : (𝒮.push (crossT A.E σ h1 h2 hs hs' p p') (crossK A.E σ h1 h2 hs hs' p p') (ContinuousLinearEquiv.refl ℝ _)).Good (ptOpr hF.2 p' hS')) (h : 𝒮.Good (ptOpr hF.2 p hS)), Stab.read h' (readOr hF.2 hs' o' hS') = Stab.read h (readOr hF.2 hs o hS) := by
  obtain ⟨S', m₃, e⟩ := exists_crossOp hF hsec h1 h2 hs hs' (p' := p') hS
  refine ⟨S', m₃, e, Stab.push_good_iff (T := ptOpr hF.2 p hS) (S := ptOpr hF.2 p' m₃) e, fun o o' ho h' h => ?_⟩
  obtain ⟨S'', hS'', e'', h3⟩ := readOr_orMor hF hsec h1 h2 hs hs' o ho (p' := p') hS
  obtain rfl := ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := (crossT A.E σ h1 h2 hs hs' p p').surjective w
    exact (e'' v).trans (e v).symm
  rw [h3]
  exact Stab.read_push (T := ptOpr hF.2 p hS) (S := ptOpr hF.2 p' m₃) (det_refl_pos _) e h h' _

/-! ## 3. The factor of the functionals -/

/-- **The factor is positive**: if `ρ ∘ a = c ρ'`, where `a` is the transition of the charts, both functionals are not positive on the inward vectors, and `ρ'` is not `0` on one of them, then `c > 0`. -/
theorem pos_of_inward {x : A.X.PObj.Level 1} {p p' : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {ρ : ↥p.T →L[ℝ] ℝ} {ρ' : ↥p'.T →L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∀ t, ρ (p'.transferT p t) = c * ρ' t)
    (hρ : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥p.T), t.1 = chartVec p.c.isChart α.1 → 0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    (hρ' : ∀ (α : A.X.PObj.tangentFiber x) (t : ↥p'.T), t.1 = chartVec p'.c.isChart α.1 → 0 < ρ' t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    (hin : ∃ (α : A.X.PObj.tangentFiber x) (t : ↥p'.T), t.1 = chartVec p'.c.isChart α.1 ∧ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1 ∧ ρ' t ≠ 0) : 0 < c := by
  obtain ⟨α, t, ht, hα, hne⟩ := hin
  have h1 : ρ' t < 0 := lt_of_le_of_ne (not_lt.1 fun h2 => hρ' α t ht h2 hα) hne
  have h2 : (p'.transferT p t).1 = chartVec p.c.isChart α.1 := by
    rw [chartVec_transferT (p := p') (p' := p) (levelVal_mem x) (congrArg _ α.2)]
    exact congrArg (fun z => (p'.transferT p z).1) (Subtype.ext ht)
  have h4 : c * ρ' t ≤ 0 := by rw [← h]; exact not_lt.1 fun h5 => hρ α _ h2 h5 hα
  exact lt_of_le_of_ne (by nlinarith) hc.symm

end Values

/-! ## 4. The change of the germ -/

section Change

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B B' : Type} {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}

/-- **The change between two germs** `𝔤`, `𝔤'` of the same object with the parts `b_u`, `b_v` and `b_u'`, `b_v'`: the change `j` of the variations, one morphism for each part, and the factor `c > 0` of the functionals. -/
structure GermChange (𝔤 : PartGerm A f x xb G) (𝔤' : PartGerm A f x xb' G') (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet) (hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet)
    (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ) (bu bv : B) (bu' bv' : B') where
  j : 𝔤.V 0 →L[ℝ] 𝔤'.V 0
  σu : A.Mor
  srcu : A.X.src σu = A.X.PObj.levelVal 1 (xb' bu')
  tgtu : A.X.tgt σu = A.X.PObj.levelVal 1 (xb bu)
  σv : A.Mor
  srcv : A.X.src σv = A.X.PObj.levelVal 1 (xb' bv')
  tgtv : A.X.tgt σv = A.X.PObj.levelVal 1 (xb bv)
  dg_eq : ∀ w, 𝔤.dg hx w = (𝔤'.point hx).transferT (𝔤.point hx) (𝔤'.dg hx (j w))
  dgb_u : ∀ w, 𝔤.dgb hxb bu w = crossT A.E σu srcu tgtu (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.dgb hxb' bu' (j w))
  dgb_v : ∀ w, 𝔤.dgb hxb bv w = crossT A.E σv srcv tgtv (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.dgb hxb' bv' (j w))
  res_u : ∀ k, 𝔤.res hx hxb bu ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK A.E σu srcu tgtu (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu) (𝔤'.res hx hxb' bu' k)
  res_v : ∀ k, 𝔤.res hx hxb bv ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK A.E σv srcv tgtv (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv) (𝔤'.res hx hxb' bv' k)
  c : ℝ
  c_pos : 0 < c
  ρ_eq : ∀ t, ρ ((𝔤'.point hx).transferT (𝔤.point hx) t) = c * ρ' t

namespace GermChange

variable {𝔤 : PartGerm A f x xb G} {𝔤' : PartGerm A f x xb' G'} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')

/-- `Tσ_u`, in the charts of the germs. -/
def Tu : ↥(𝔤'.pointb hxb' bu').T ≃L[ℝ] ↥(𝔤.pointb hxb bu).T := crossT A.E Δ.σu Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu)

/-- `μ(σ_u, ·)`, in the charts of the germs. -/
def Ku : ↥(𝔤'.pointb hxb' bu').K ≃L[ℝ] ↥(𝔤.pointb hxb bu).K := crossK A.E Δ.σu Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) (𝔤'.pointb hxb' bu') (𝔤.pointb hxb bu)

/-- `Tσ_v`, in the charts of the germs. -/
def Tv : ↥(𝔤'.pointb hxb' bv').T ≃L[ℝ] ↥(𝔤.pointb hxb bv).T := crossT A.E Δ.σv Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv)

/-- `μ(σ_v, ·)`, in the charts of the germs. -/
def Kv : ↥(𝔤'.pointb hxb' bv').K ≃L[ℝ] ↥(𝔤.pointb hxb bv).K := crossK A.E Δ.σv Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) (𝔤'.pointb hxb' bv') (𝔤.pointb hxb bv)

variable {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu]
  [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
  (𝒮 : Stab ↥(𝔤'.point hx).T ↥(𝔤'.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ)) (𝒮u : Stab ↥(𝔤'.pointb hxb' bu').T ↥(𝔤'.pointb hxb' bu').K Cu Lu) (𝒮v : Stab ↥(𝔤'.pointb hxb' bv').T ↥(𝔤'.pointb hxb' bv').K Cv Lv)

/-- The image of a stabilization at `x`. -/
def stab : Stab ↥(𝔤.point hx).T ↥(𝔤.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ) := 𝒮.push ((𝔤'.point hx).transferT (𝔤.point hx)) ((𝔤'.point hx).transferK (𝔤.point hx)) (lastScale _ Δ.c_pos.ne')

/-- The image of a stabilization at the part `u`. -/
def stabu : Stab ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K Cu Lu := 𝒮u.push Δ.Tu Δ.Ku (ContinuousLinearEquiv.refl ℝ _)

/-- The image of a stabilization at the part `v`. -/
def stabv : Stab ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K Cv Lv := 𝒮v.push Δ.Tv Δ.Kv (ContinuousLinearEquiv.refl ℝ _)

variable {𝒮 𝒮u 𝒮v}

/-- **The image of a split stabilization**, if the images of the columns have the value `0` over the cylinders. No operator is stabilized by hypothesis. -/
theorem isSplitStab [Fintype B] [Fintype B'] (h : IsSplitStab (𝔤'.dg hx) (ContinuousLinearMap.pi fun b => 𝔤'.dgb hxb' b) (ContinuousLinearMap.pi fun b => 𝔤'.res hx hxb' b) (ContinuousLinearMap.pi fun y => 𝔤'.val hx y) ρ' bu' bv' 𝒮 𝒮u 𝒮v)
    (hz : ∀ q y, 𝔤.val hx y ((𝔤'.point hx).transferK (𝔤.point hx) (𝒮.c q)) = 0) :
    IsSplitStab (𝔤.dg hx) (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (ContinuousLinearMap.pi fun y => 𝔤.val hx y) ρ bu bv (Δ.stab 𝒮) (Δ.stabu 𝒮u) (Δ.stabv 𝒮v) :=
  h.push (j := Δ.j) Δ.dg_eq Δ.dgb_u Δ.dgb_v Δ.res_u Δ.res_v (fun q => funext fun y => hz q y) Δ.c_pos.ne' Δ.ρ_eq

section Whole

variable {hf : A.B.IsScFredholmSection f} {S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {hS' : S' ∈ (𝔤'.point hx).linSet f} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} {hS : S ∈ (𝔤.point hx).linSet f}
  (e : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t))
include e

theorem good_iff : (Δ.stab 𝒮).Good (ptOpr hf (𝔤.point hx) hS) ↔ 𝒮.Good (ptOpr hf (𝔤'.point hx) hS') := Stab.push_good_iff (T := ptOpr hf (𝔤'.point hx) hS') (S := ptOpr hf (𝔤.point hx) hS) e

/-- **The readings of an orientation at `x`** in the two charts are the same. -/
theorem read_eq (o : Orx f hf (A.X.PObj.levelVal 1 x) hx) (h : (Δ.stab 𝒮).Good (ptOpr hf (𝔤.point hx) hS)) (h' : 𝒮.Good (ptOpr hf (𝔤'.point hx) hS')) : Stab.read h (readOr hf hx o hS) = Stab.read h' (readOr hf hx o hS') := by
  rw [readOr_transfer hf hx o hS' hS e]
  exact Stab.read_push (T := ptOpr hf (𝔤'.point hx) hS') (S := ptOpr hf (𝔤.point hx) hS) (det_lastScale_pos _ Δ.c_pos) e h' h _

end Whole

variable (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough)

/-- **The part `u`**: the image of an operator, with the same reading of the orientations. -/
theorem exists_u {S' : ↥(𝔤'.pointb hxb' bu').T →L[ℝ] ↥(𝔤'.pointb hxb' bu').K} (hS' : S' ∈ (𝔤'.pointb hxb' bu').linSet f) :
    ∃ (S : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K) (hS : S ∈ (𝔤.pointb hxb bu).linSet f), (∀ t, S (Δ.Tu t) = Δ.Ku (S' t)) ∧ ((Δ.stabu 𝒮u).Good (ptOpr hF.2 (𝔤.pointb hxb bu) hS) ↔ 𝒮u.Good (ptOpr hF.2 (𝔤'.pointb hxb' bu') hS')) ∧
      ∀ (o' : Orx f hF.2 (A.X.PObj.levelVal 1 (xb' bu')) (hxb' bu')) (o : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)), A.E.orMor hF hsec Δ.σu Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) o' = o →
        ∀ (h : (Δ.stabu 𝒮u).Good (ptOpr hF.2 (𝔤.pointb hxb bu) hS)) (h' : 𝒮u.Good (ptOpr hF.2 (𝔤'.pointb hxb' bu') hS')), Stab.read h (readOr hF.2 (hxb bu) o hS) = Stab.read h' (readOr hF.2 (hxb' bu') o' hS') :=
  exists_part hF hsec Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) hS'

/-- **The part `v`**: the image of an operator, with the same reading of the orientations. -/
theorem exists_v {S' : ↥(𝔤'.pointb hxb' bv').T →L[ℝ] ↥(𝔤'.pointb hxb' bv').K} (hS' : S' ∈ (𝔤'.pointb hxb' bv').linSet f) :
    ∃ (S : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K) (hS : S ∈ (𝔤.pointb hxb bv).linSet f), (∀ t, S (Δ.Tv t) = Δ.Kv (S' t)) ∧ ((Δ.stabv 𝒮v).Good (ptOpr hF.2 (𝔤.pointb hxb bv) hS) ↔ 𝒮v.Good (ptOpr hF.2 (𝔤'.pointb hxb' bv') hS')) ∧
      ∀ (o' : Orx f hF.2 (A.X.PObj.levelVal 1 (xb' bv')) (hxb' bv')) (o : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bv)) (hxb bv)), A.E.orMor hF hsec Δ.σv Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) o' = o →
        ∀ (h : (Δ.stabv 𝒮v).Good (ptOpr hF.2 (𝔤.pointb hxb bv) hS)) (h' : 𝒮v.Good (ptOpr hF.2 (𝔤'.pointb hxb' bv') hS')), Stab.read h (readOr hF.2 (hxb bv) o hS) = Stab.read h' (readOr hF.2 (hxb' bv') o' hS') :=
  exists_part hF hsec Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) hS'

/-- **Related operators have related images**, for the part `u`. -/
theorem related_u {S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t))
    {Su' : ↥(𝔤'.pointb hxb' bu').T →L[ℝ] ↥(𝔤'.pointb hxb' bu').K} {Su : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K} (eu : ∀ t, Su (Δ.Tu t) = Δ.Ku (Su' t)) (h : ∀ w, 𝔤'.res hx hxb' bu' (S' (𝔤'.dg hx w)) = Su' (𝔤'.dgb hxb' bu' w)) (w : 𝔤.V 0) :
    𝔤.res hx hxb bu (S (𝔤.dg hx w)) = Su (𝔤.dgb hxb bu w) :=
  (congrArg (fun t => 𝔤.res hx hxb bu (S t)) (Δ.dg_eq w)).trans ((congrArg (𝔤.res hx hxb bu) (e _)).trans ((Δ.res_u _).trans ((congrArg Δ.Ku (h (Δ.j w))).trans ((eu _).symm.trans (congrArg Su (Δ.dgb_u w).symm)))))

/-- **Related operators have related images**, for the part `v`. -/
theorem related_v {S' : ↥(𝔤'.point hx).T →L[ℝ] ↥(𝔤'.point hx).K} {S : ↥(𝔤.point hx).T →L[ℝ] ↥(𝔤.point hx).K} (e : ∀ t, S ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (S' t))
    {Sv' : ↥(𝔤'.pointb hxb' bv').T →L[ℝ] ↥(𝔤'.pointb hxb' bv').K} {Sv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K} (ev : ∀ t, Sv (Δ.Tv t) = Δ.Kv (Sv' t)) (h : ∀ w, 𝔤'.res hx hxb' bv' (S' (𝔤'.dg hx w)) = Sv' (𝔤'.dgb hxb' bv' w)) (w : 𝔤.V 0) :
    𝔤.res hx hxb bv (S (𝔤.dg hx w)) = Sv (𝔤.dgb hxb bv w) :=
  (congrArg (fun t => 𝔤.res hx hxb bv (S t)) (Δ.dg_eq w)).trans ((congrArg (𝔤.res hx hxb bv) (e _)).trans ((Δ.res_v _).trans ((congrArg Δ.Kv (h (Δ.j w))).trans ((ev _).symm.trans (congrArg Sv (Δ.dgb_v w).symm)))))

end GermChange

/-- The coordinate of a vector over `x` in another chart. -/
theorem transferK_of_fibre {x : A.Obj} (p p' : ChartPoint A.B x) {w : A.W} (hw : A.P w = x) {k : ↥p.K} (h : (p.c w).2 = k.1) : (p'.c w).2 = (p.transferK p' k).1 := by
  have hs : w ∈ p.c.toPartialEquiv.source := p.c.mem_source_of_proj (by rw [hw]; exact p.mem_source)
  have h1 : p.c w = (p.c.φ.model.E.toBase 1 p.z, k.1) := Prod.ext ((p.c.fst_apply (by rw [hw]; exact p.mem_source)).trans ((congrArg p.c.φ hw).trans p.toBase_z.symm)) h
  refine Eq.trans ?_ (p.fiberMap_apply_of_mem p' k.2).symm
  change _ = (p'.c (p.c.toPartialEquiv.symm (p.c.φ.model.E.toBase 1 p.z, k.1))).2
  rw [← h1]
  exact congrArg (fun z => (p'.c z).2) (p.c.toPartialEquiv.left_inv hs).symm

theorem val_transferK_of (𝔤 : VarGerm A x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) {k : ↥p.K} {w : A.W} (hw : A.P w = A.X.PObj.levelVal 1 x) (hk : (p.c w).2 = k.1) {y : Y} (h : 𝔤.nY y 0 (𝔤.c w).2 = 0) :
    𝔤.val hx y (p.transferK (𝔤.point hx) k) = 0 := (congrArg (𝔤.nY y 0) (transferK_of_fibre p (𝔤.point hx) hw hk)).symm.trans h

end Change

/-! ## 5. The floors as parts -/

section Floors

open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold.CylinderSobolev Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 𝒥' : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1}
  {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {bv bu : 𝒥} {bv' bu' : 𝒥'} {f : R.S.A.Obj → R.S.A.W}

/-- **The change between two germs whose parts are the same floors.** The germ `𝔤` factors through `𝔤'` by `κ`; `ρ`, `ρ'` have the kernels `Dg(0)(V)`, `Dg'(0)(V')`, they are not positive on the inward vectors, and `ρ'` is not `0` on one of them. -/
theorem IsFloorGerm.nonempty_germChange (𝔤 : PartGerm R.S.A f x xb G) (𝔤' : PartGerm R.S.A f x xb' G') (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu')
    {U₁ : Set (𝔤.V 0)} (hU₁ : IsOpen U₁) (h0U : (0 : 𝔤.V 0) ∈ U₁) (hs : U₁ ⊆ 𝔤.U) {κ : 𝔤.V 0 → 𝔤'.V 0} (hκ : IsSc1 (E := 𝔤.V) (F := 𝔤'.V) U₁ κ) (hκU : MapsTo κ U₁ 𝔤'.U) (hκ0 : κ 0 = 0) (hκp : ∀ w ∈ U₁, 𝔤'.pt (κ w) = 𝔤.pt w)
    (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (hxb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet)
    {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} (hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t)
    (hin : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
    (hin' : ∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤'.point hx).T), t.1 = chartVec 𝔤'.c.isChart α.1 → 0 < ρ' t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1)
    (hex : ∃ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤'.point hx).T), t.1 = chartVec 𝔤'.c.isChart α.1 ∧ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1 ∧ ρ' t ≠ 0) :
    Nonempty (GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv') := by
  have hne : ρ' ≠ 0 := by rintro rfl; obtain ⟨_, _, -, -, h⟩ := hex; exact h rfl
  obtain ⟨j, σu, u1, u2, σv, v1, v2, h1, h2, h3, h4, h5, c, hc, h6⟩ := hg.exists_change 𝔤 𝔤' hg' hU₁ h0U hs hκ hκU hκ0 hκp hx hxb hxb' ρ hρ ρ' hρ' hne
  exact ⟨⟨j, σu, u1, u2, σv, v1, v2, h1, h2, h3, h4, h5, c, pos_of_inward (p := 𝔤.point hx) (p' := 𝔤'.point hx) hc h6 hin hin' hex, h6⟩⟩

/-- The image of a form under an isomorphism. -/
theorem vanishesOnCyl_of_act {α β : Building H 3 (δ.δ 0).δ} (g : Building.Iso α β) {e : α.mu δ 0} {e' : β.mu δ 0} (h : VanishesOnCyl (Forms.up _ e)) (h' : g.act 0 e = e') : VanishesOnCyl (Forms.up _ e') := by
  subst h'
  exact VanishesOnCyl.iso g h

/-- Being `0` on the trivial cylinders does not depend on the trivialization. -/
theorem vanishesOnCyl_triv {y₀ y₁ y : R.S.A.Obj} {S : ChartTriv R y₀} {S' : ChartTriv R y₁} (hy : y ∈ S.V) (hy' : y ∈ S'.V) {w : R.S.A.P ⁻¹' {y}} (h : VanishesOnCyl (Forms.up _ (S'.form _ w))) : VanishesOnCyl (Forms.up _ (S.form _ w)) := by
  have h1 := ChartTriv.isMorIso_morIso (T := S') (T' := S) (φ := R.S.A.X.unit y) (h1 := R.S.A.X.src_unit _) (h2 := R.S.A.X.tgt_unit _) (hy := hy') (hy' := hy)
  have h2 : R.S.A.P w.1 = R.S.A.X.src (R.S.A.X.unit y) := (show R.S.A.P w.1 = y from w.2).trans (R.S.A.X.src_unit _).symm
  have h3 : R.S.A.E.μ ⟨(R.S.A.X.unit y, w.1), h2⟩ = w.1 := by
    refine (R.S.A.E.μ_congr ?_).trans (R.S.A.E.μ_unit w.1)
    change (R.S.A.X.unit y, w.1) = (R.S.A.X.unit (R.S.A.P w.1), w.1)
    rw [show R.S.A.P w.1 = y from w.2]
  have h4 := h1 w.1 h2 w.2 ((congrArg R.S.A.P h3).trans w.2)
  exact vanishesOnCyl_of_act _ h (h4.trans (congrArg (S.form y) (Subtype.ext h3)))

/-- The values of a germ at `0` on the forms which are `0` on the trivial cylinders. -/
theorem IsFloorGerm.value_zero {𝔤 : VarGerm R.S.A x xb G} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) (h : VanishesOnCyl (Forms.up _ (T.form _ w))) (y : Y) : 𝔤.nY y 0 (𝔤.c w.1).2 = 0 := by
  have h1 : ∀ z, 𝔤.pt 0 = z → ∀ a : R.S.A.P ⁻¹' {z}, VanishesOnCyl (Forms.up _ (T.form z a)) → ∀ y, 𝔤.nY y 0 (𝔤.c a.1).2 = 0 := by
    rintro _ rfl
    exact hg.value.self_of_nhds
  exact h1 _ 𝔤.pt_zero w h y

/-- **The image of a form which is `0` on the trivial cylinders** has the value `0` over them, for every germ whose parts are the floors. -/
theorem IsFloorGerm.val_transferK {𝔤 : VarGerm R.S.A x xb G} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) (k : ↥p.K) (w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) (hk : (p.c w.1).2 = k.1)
    (h : VanishesOnCyl (Forms.up _ (T'.form _ w))) (y : Y) : 𝔤.val hx y (p.transferK (𝔤.point hx) k) = 0 := by
  have h1 : VanishesOnCyl (Forms.up _ (T.form _ w)) := vanishesOnCyl_triv T.mem T'.mem h
  have h2 := hg.value_zero w h1 y
  have h3 : R.S.A.P w.1 = R.S.A.X.PObj.levelVal 1 x := w.2
  clear h h1 hg
  exact val_transferK_of 𝔤 hx p h3 hk h2

/-- Being `0` on the trivial cylinders, for a section at two objects which are equal. -/
theorem vanishesOnCyl_section {y₀ y₁ z z' : R.S.A.Obj} {T₁ : ChartTriv R y₀} {T₂ : ChartTriv R y₁} (e : z' = z) (h₁ : z ∈ T₁.V) (h₂ : z ∈ T₂.V) {S : R.S.A.Obj → R.S.A.W} (hS : ∀ z, R.S.A.P (S z) = z) (h : VanishesOnCyl (Forms.up _ (T₂.form z' ⟨S z', hS z'⟩))) :
    VanishesOnCyl (Forms.up _ (T₁.form z ⟨S z, hS z⟩)) := by
  subst e
  exact vanishesOnCyl_triv h₁ h₂ h

/-- **The values of a perturbation along a germ**: if the forms of `S` are `0` on the trivial cylinders along the germ `𝔤'`, and `𝔤` factors through `𝔤'`, then the values of `S` along `𝔤` are `0`. This is the hypothesis of `PartGerm.val_stabT`. -/
theorem IsFloorGerm.eventually_value_section {𝔤 : VarGerm R.S.A x xb G} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) {𝔤' : VarGerm R.S.A x xb' G'} {κ : 𝔤.V 0 → 𝔤'.V 0} (cκ : Tendsto κ (𝓝 0) (𝓝 0)) (hκ : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤'.pt (κ w) = 𝔤.pt w)
    {S : R.S.A.Obj → R.S.A.W} (hS : ∀ z, R.S.A.P (S z) = z) (h : ∀ᶠ w in 𝓝 (0 : 𝔤'.V 0), VanishesOnCyl (Forms.up _ (T'.form (𝔤'.pt w) ⟨S (𝔤'.pt w), hS _⟩))) :
    ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y w (𝔤.c.principal S (𝔤.g w)) = 0 := by
  have cp : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := 𝔤.pt_zero ▸ 𝔤.continuousAt_pt.tendsto
  have b1 : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤.pt w ∈ T.V := cp.eventually (T.iso.base.isOpen_source.mem_nhds T.mem)
  have b2 : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), 𝔤.pt w ∈ T'.V := cp.eventually (T'.iso.base.isOpen_source.mem_nhds T'.mem)
  have b3 := cκ.eventually h
  refine (hg.value.and (hκ.and (b3.and (b1.and b2)))).mono ?_
  rintro w ⟨a1, a2, a3, a4, a5⟩ y
  exact a1 ⟨S (𝔤.pt w), hS _⟩ (vanishesOnCyl_section a2 a4 a5 hS a3) y

end Floors

end SFT

/-! The statements about the change of the germ are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermChange", "nonempty_germChange", "isSplitStab", "exists_u", "exists_v", "related_u", "related_v", "exists_part", "exists_crossOp", "readOr_orMor", "good_iff", "read_eq", "eventually_value_section", "val_transferK"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
