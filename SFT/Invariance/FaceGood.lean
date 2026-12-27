import SFT.Hamiltonian.FaceBlockBranches
import SFT.Invariance.FaceEquationRead
import SFT.Invariance.PathReadStrong

/-!
# Stabilizations of the parts and of the whole at a face

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

A building with two floors has two parts `u`, `v`. The columns `(c_u, c_v)`, which are `0` over the cylinders, and the conditions `(π_u, π_v, ρ)` form a stabilization of the operator `S` of the building (`IsSplitStab`).

* **`IsSplitStab.good`**: it stabilizes `S` if `(c_u, π_u)`, `(c_v, π_v)` stabilize `S_u`, `S_v` and the conditions of `BlockData` hold with `constVec = 0`.
* **`IsSplitStab.onto_and_const`**: conversely, if all three operators are stabilized, then every part of a variation occurs with every value over the cylinders, and `constVec = 0`. This is used at the points near a building with nodes, where these two conditions are not known before.
* **`isFaceEquation_transfer`**: the equation at a face passes from one building to another one, if the readings of the three orientations are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module

noncomputable section

namespace SFT

open Polyfold SFT.Orientation

variable {V T K Z Cu Cv Ku Kv : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)]
  [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [CompleteSpace Ku]
  [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv] [CompleteSpace Kv]
  [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]

/-- **The columns `(c_u, c_v)` and the conditions `(π_u, π_v, ρ)`**: the columns restrict to those of the parts and are `0` over the cylinders, the conditions on a variation are those on its parts, and the last condition is `ρ`. -/
structure IsSplitStab (D : V → T) (Dp : V → ∀ b, X b) (np : K → ∀ b, W b) (nz : K → Z) (ρ : T → ℝ) (u v : B) (𝒮 : Stab T K (Cu × Cv) ((Ku × Kv) × ℝ)) (𝒮u : Stab (X u) (W u) Cu Ku) (𝒮v : Stab (X v) (W v) Cv Kv) : Prop where
  col_u : ∀ x, np (𝒮.c x) u = 𝒮u.c x.1
  col_v : ∀ x, np (𝒮.c x) v = 𝒮v.c x.2
  col_z : ∀ x, nz (𝒮.c x) = 0
  cond : ∀ w, (𝒮.π (D w)).1 = (𝒮u.π (Dp w u), 𝒮v.π (Dp w v))
  out : ∀ t, (𝒮.π t).2 = ρ t

namespace IsSplitStab

variable {D : V →L[ℝ] T} {Dp : V →L[ℝ] ∀ b, X b} {Y : V →ₗ[ℝ] Z} {np : K →L[ℝ] ∀ b, W b} {nz : K →L[ℝ] Z} {ρ : T →L[ℝ] ℝ} {u v : B} {𝒮 : Stab T K (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u : Stab (X u) (W u) Cu Ku} {𝒮v : Stab (X v) (W v) Cv Kv}
  {S : FredholmOp T K} {Su : FredholmOp (X u) (W u)} {Sv : FredholmOp (X v) (W v)} (h : IsSplitStab D Dp np nz ρ u v 𝒮 𝒮u 𝒮v) (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)
  (hu : ∀ w, np (S.1 (D w)) u = Su.1 (Dp w u)) (hv : ∀ w, np (S.1 (D w)) v = Sv.1 (Dp w v)) (hz : ∀ w, nz (S.1 (D w)) = Y w) (hρ : ∀ t, ρ t = 0 ↔ ∃ w, D w = t) (inj : ∀ k, np k = 0 → nz k = 0 → k = 0)
include h huv hall hu hv hz hρ inj

/-- **The stabilization of the whole** from the ones of the parts. -/
theorem good (gu : 𝒮u.Good Su) (gv : 𝒮v.Good Sv) (onto : ∀ τ k, ∃ w, Dp w = τ ∧ Y w = nz k) (hc : ∀ w, Dp w = 0 → Y w = 0 → D w = 0) {t₁ : T} (h1 : ρ t₁ = 1) : 𝒮.Good S := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨t, x⟩ ht
    have e1 : S.1 t + 𝒮.c x = 0 := congrArg Prod.fst ht
    have e2 : 𝒮.π t = 0 := congrArg Prod.snd ht
    obtain ⟨w, rfl⟩ := (hρ t).1 (by rw [← h.out, e2]; rfl)
    have e3 : (𝒮u.π (Dp w u), 𝒮v.π (Dp w v)) = (0 : Ku × Kv) := (h.cond w).symm.trans (congrArg Prod.fst e2)
    have e3v : 𝒮v.π (Dp w v) = 0 := congrArg Prod.snd e3
    have e4 := congrArg np e1
    rw [map_add, map_zero] at e4
    have eu : (Dp w u, x.1) = 0 := (injective_iff_map_eq_zero _).1 gu.1 _ (Prod.ext (by
      change Su.1 (Dp w u) + 𝒮u.c x.1 = 0
      rw [← hu, ← h.col_u]; exact congrFun e4 u) (congrArg Prod.fst e3))
    have ev : (Dp w v, x.2) = 0 := (injective_iff_map_eq_zero _).1 gv.1 _ (Prod.ext (by
      change Sv.1 (Dp w v) + 𝒮v.c x.2 = 0
      rw [← hv, ← h.col_v]; exact congrFun e4 v) e3v)
    have xu : x.1 = 0 := congrArg Prod.snd eu
    have xv : x.2 = 0 := congrArg Prod.snd ev
    have hx : x = 0 := Prod.ext xu xv
    subst hx
    rw [map_zero, add_zero] at e1
    have hD : Dp w = 0 := funext fun b => by
      rcases hall b with rfl | rfl
      exacts [congrArg Prod.fst eu, congrArg Prod.fst ev]
    exact Prod.ext (hc w hD (by rw [← hz, e1, map_zero])) rfl
  · rintro ⟨k, β⟩
    let t₀ : T := β.2 • t₁
    have ht₀ : ρ t₀ = β.2 := by rw [map_smul, h1, smul_eq_mul, mul_one]
    obtain ⟨⟨τu, xu⟩, eu⟩ := gu.2 (np (k - S.1 t₀) u, β.1.1 - (𝒮.π t₀).1.1)
    obtain ⟨⟨τv, xv⟩, ev⟩ := gv.2 (np (k - S.1 t₀) v, β.1.2 - (𝒮.π t₀).1.2)
    let τ : ∀ b, X b := (pairEquiv X huv hall).symm (τu, τv)
    have hτ : (τ u, τ v) = (τu, τv) := (pairEquiv X huv hall).apply_symm_apply (τu, τv)
    have hτu : τ u = τu := congrArg Prod.fst hτ
    have hτv : τ v = τv := congrArg Prod.snd hτ
    obtain ⟨w, hw, hwY⟩ := onto τ (k - S.1 t₀)
    have a1 : Su.1 τu + 𝒮u.c xu = np (k - S.1 t₀) u := congrArg Prod.fst eu
    have a2 : 𝒮u.π τu = β.1.1 - (𝒮.π t₀).1.1 := congrArg Prod.snd eu
    have b1 : Sv.1 τv + 𝒮v.c xv = np (k - S.1 t₀) v := congrArg Prod.fst ev
    have b2 : 𝒮v.π τv = β.1.2 - (𝒮.π t₀).1.2 := congrArg Prod.snd ev
    have key : S.1 (D w) + 𝒮.c (xu, xv) - (k - S.1 t₀) = 0 := by
      refine inj _ (funext fun b => ?_) ?_
      · rcases hall b with rfl | rfl
        · rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hu, h.col_u, hw, hτu, a1, sub_self]; rfl
        · rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hv, h.col_v, hw, hτv, b1, sub_self]; rfl
      · rw [map_sub, map_add, hz, h.col_z, hwY, add_zero, sub_self]
    refine ⟨(t₀ + D w, (xu, xv)), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change S.1 (t₀ + D w) + 𝒮.c (xu, xv) = k
      rw [map_add, ← sub_eq_zero, ← key]; abel
    · change (𝒮.π (t₀ + D w)).1 = β.1
      rw [map_add, Prod.fst_add, h.cond, hw, hτu, hτv, a2, b2]
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    · change (𝒮.π (t₀ + D w)).2 = β.2
      rw [h.out, map_add, ht₀, (hρ (D w)).2 ⟨w, rfl⟩, add_zero]

/-- **The conditions of `BlockData` from the stabilizations**: every part of a variation occurs with every value over the cylinders, and a variation which is constant on the parts and on the cylinders is `0`. Forms with given restrictions to the parts and the values `0` over the cylinders are needed. -/
theorem onto_and_const (g : 𝒮.Good S) (gu : 𝒮u.Good Su) (gv : 𝒮v.Good Sv) (ext : ∀ κ : ∀ b, W b, ∃ k, np k = κ ∧ nz k = 0) : (∀ τ k, ∃ w, Dp w = τ ∧ Y w = nz k) ∧ ∀ w, Dp w = 0 → Y w = 0 → D w = 0 := by
  constructor
  · intro τ k
    -- the form which has to be attained
    obtain ⟨κ, hκ, hκz⟩ := ext (np k)
    let σ : ∀ b, W b := (pairEquiv W huv hall).symm (Su.1 (τ u), Sv.1 (τ v))
    have hσ : (σ u, σ v) = (Su.1 (τ u), Sv.1 (τ v)) := (pairEquiv W huv hall).apply_symm_apply _
    obtain ⟨κ', hκ', hκz'⟩ := ext σ
    obtain ⟨⟨t, x⟩, ht⟩ := g.2 (k - κ + κ', ((𝒮u.π (τ u), 𝒮v.π (τ v)), 0))
    have e1 : S.1 t + 𝒮.c x = k - κ + κ' := congrArg Prod.fst ht
    have e2 : 𝒮.π t = ((𝒮u.π (τ u), 𝒮v.π (τ v)), 0) := congrArg Prod.snd ht
    obtain ⟨w, rfl⟩ := (hρ t).1 (by rw [← h.out, e2])
    have e3 : (𝒮u.π (Dp w u), 𝒮v.π (Dp w v)) = (𝒮u.π (τ u), 𝒮v.π (τ v)) := (h.cond w).symm.trans (congrArg Prod.fst e2)
    have e3v : 𝒮v.π (Dp w v) = 𝒮v.π (τ v) := congrArg Prod.snd e3
    have e4 : np (S.1 (D w)) + np (𝒮.c x) = σ := by rw [← map_add, e1, map_add, map_sub, hκ, sub_self, zero_add, hκ']
    have eu : (Dp w u, x.1) = (τ u, 0) := gu.1 (Prod.ext (by
      change Su.1 (Dp w u) + 𝒮u.c x.1 = Su.1 (τ u) + 𝒮u.c 0
      rw [← hu, ← h.col_u, map_zero, add_zero]; exact (congrFun e4 u).trans (congrArg Prod.fst hσ)) (congrArg Prod.fst e3))
    have ev : (Dp w v, x.2) = (τ v, 0) := gv.1 (Prod.ext (by
      change Sv.1 (Dp w v) + 𝒮v.c x.2 = Sv.1 (τ v) + 𝒮v.c 0
      rw [← hv, ← h.col_v, map_zero, add_zero]; exact (congrFun e4 v).trans (congrArg Prod.snd hσ)) e3v)
    refine ⟨w, funext fun b => ?_, ?_⟩
    · rcases hall b with rfl | rfl
      exacts [congrArg Prod.fst eu, congrArg Prod.fst ev]
    · have e5 := congrArg nz e1
      rw [map_add, h.col_z, hz, map_add, map_sub, hκz, hκz'] at e5
      simpa using e5
  · intro w hw hwY
    have e1 : S.1 (D w) = 0 := inj _ (funext fun b => by
      rcases hall b with rfl | rfl
      · rw [hu, hw]; exact map_zero _
      · rw [hv, hw]; exact map_zero _) (by rw [hz, hwY])
    have e2 : 𝒮.π (D w) = 0 := Prod.ext (by rw [h.cond, hw]; exact Prod.ext (map_zero _) (map_zero _)) (by rw [h.out, (hρ (D w)).2 ⟨w, rfl⟩]; rfl)
    exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 g.1 (D w, 0) (Prod.ext (by
      change S.1 (D w) + 𝒮.c 0 = 0
      rw [e1, map_zero, add_zero]) e2))

end IsSplitStab

/-! ## The coordinates at the face -/

namespace IsSplitStab

variable [T1Space Z] {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h₁ : T} (𝔉 : FaceBlock 𝔅 h₁) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) {𝒮 : Stab T K (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u : Stab (X u) (W u) Cu Ku} {𝒮v : Stab (X v) (W v) Cv Kv}
  (h : IsSplitStab 𝔅.D 𝔅.Dp 𝔅.np 𝔅.nz 𝔅.ρ u v 𝒮 𝒮u 𝒮v)

include h in
theorem g₂_col (x : Cu × Cv) : 𝔉.g₂ huv hall (𝒮.c x) = ((𝒮u.c x.1, 𝒮v.c x.2), 0) := by
  have h1 : 𝒮.c x = 𝔉.g.symm (𝔅.np (𝒮.c x), 0) := by
    rw [← sub_eq_zero]
    refine 𝔅.inj _ ?_ ?_
    · rw [map_sub, ← 𝔉.g_part (𝔉.g.symm _), 𝔉.g.apply_symm_apply, sub_self]
    · rw [map_sub, h.col_z, 𝔉.g_symm, sub_self]
  have h2 : 𝔉.g (𝒮.c x) = (𝔅.np (𝒮.c x), 0) := (congrArg 𝔉.g h1).trans (𝔉.g.apply_symm_apply _)
  refine (congrArg ((pairEquiv W huv hall).prodCongr (ContinuousLinearEquiv.refl ℝ 𝔅.KC)) h2).trans (Prod.ext (Prod.ext (h.col_u x) (h.col_v x)) rfl)

include h in
theorem π_a₂ (y : (X u × X v) × 𝔅.TC) : (𝒮.π ((𝔉.a₂ huv hall).symm (0, y))).1 = (𝒮u.π y.1.1, 𝒮v.π y.1.2) := by
  obtain ⟨w, hw⟩ := (𝔅.range_D ((𝔉.a₂ huv hall).symm (0, y))).1 (by rw [← 𝔉.a₂_fst huv hall, ContinuousLinearEquiv.apply_symm_apply])
  have h1 : (𝔉.a₂ huv hall (𝔅.D w)).2.1 = (𝔅.Dp w u, 𝔅.Dp w v) := congrArg (fun p : ∀ b, X b => (p u, p v)) (𝔉.a_part w)
  rw [hw, ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [← hw, h.cond]
  exact Prod.ext (congrArg (fun p : X u × X v => 𝒮u.π p.1) h1.symm) (congrArg (fun p : X u × X v => 𝒮v.π p.2) h1.symm)

end IsSplitStab

/-- For `ρ = 0` a related operator is `S_u ⊕ S_v ⊕ L_C`. -/
theorem FaceBlock.g₂_a₂_symm [T1Space Z] {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h₁ : T} (𝔉 : FaceBlock 𝔅 h₁) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) (hc : 𝔅.constVec = ⊥) {S : T →L[ℝ] K} {Sb : ∀ b, X b →L[ℝ] W b} (hS : 𝔅.Related S (ContinuousLinearMap.piMap Sb))
    (Su : FredholmOp (X u) (W u)) (Sv : FredholmOp (X v) (W v)) (hu : Su.1 = Sb u) (hv : Sv.1 = Sb v) (y : (X u × X v) × 𝔅.TC) : 𝔉.g₂ huv hall (S ((𝔉.a₂ huv hall).symm (0, y))) = (Orientation.prodOp (Orientation.prodOp Su Sv) (𝔉.opC hc)).1 y := by
  rw [← 𝔉.apply₂ huv hall hc hS Su Sv hu hv, ContinuousLinearEquiv.apply_symm_apply, colsOp_apply, map_zero, zero_add]

/-- **The equation at a face passes from one building to another one** with equal readings of the three orientations. The coordinates at the two faces are arbitrary. -/
theorem isFaceEquation_transfer [T1Space Z] {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h₁ : T} (𝔉 : FaceBlock 𝔅 h₁) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v) (hc : 𝔅.constVec = ⊥)
    {S : FredholmOp T K} {Sb : ∀ b, X b →L[ℝ] W b} (hS : 𝔅.Related S.1 (ContinuousLinearMap.piMap Sb)) {Su : FredholmOp (X u) (W u)} {Sv : FredholmOp (X v) (W v)} (hu : Su.1 = Sb u) (hv : Sv.1 = Sb v)
    {𝒮 : Stab T K (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u : Stab (X u) (W u) Cu Ku} {𝒮v : Stab (X v) (W v) Cv Kv} (h : IsSplitStab 𝔅.D 𝔅.Dp 𝔅.np 𝔅.nz 𝔅.ρ u v 𝒮 𝒮u 𝒮v) (g : 𝒮.Good S) (gu : 𝒮u.Good Su) (gv : 𝒮v.Good Sv)
    {V' T' K' Z' : Type*} {B' : Type} [Fintype B'] {X' W' : B' → Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [NormedAddCommGroup T'] [NormedSpace ℝ T'] [CompleteSpace T'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K']
    [∀ b, NormedAddCommGroup (X' b)] [∀ b, NormedSpace ℝ (X' b)] [∀ b, CompleteSpace (X' b)] [∀ b, NormedAddCommGroup (W' b)] [∀ b, NormedSpace ℝ (W' b)] [∀ b, CompleteSpace (W' b)] [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z'] [T1Space Z']
    {𝔅' : BlockData V' T' K' (∀ b, X' b) (∀ b, W' b) Z'} {h₁' : T'} (𝔉' : FaceBlock 𝔅' h₁') {u' v' : B'} (huv' : u' ≠ v') (hall' : ∀ b, b = u' ∨ b = v') (hc' : 𝔅'.constVec = ⊥)
    {S' : FredholmOp T' K'} {Sb' : ∀ b, X' b →L[ℝ] W' b} (hS' : 𝔅'.Related S'.1 (ContinuousLinearMap.piMap Sb')) {Su' : FredholmOp (X' u') (W' u')} {Sv' : FredholmOp (X' v') (W' v')} (hu' : Su'.1 = Sb' u') (hv' : Sv'.1 = Sb' v')
    {𝒮' : Stab T' K' (Cu × Cv) ((Ku × Kv) × ℝ)} {𝒮u' : Stab (X' u') (W' u') Cu Ku} {𝒮v' : Stab (X' v') (W' v') Cv Kv} (h' : IsSplitStab 𝔅'.D 𝔅'.Dp 𝔅'.np 𝔅'.nz 𝔅'.ρ u' v' 𝒮' 𝒮u' 𝒮v') (g' : 𝒮'.Good S') (gu' : 𝒮u'.Good Su') (gv' : 𝒮v'.Good Sv')
    {w : Or S} {ou : Or Su} {ov : Or Sv} {w' : Or S'} {ou' : Or Su'} {ov' : Or Sv'} (e : Stab.read g' w' = Stab.read g w) (eu : Stab.read gu' ou' = Stab.read gu ou) (ev : Stab.read gv' ov' = Stab.read gv ov) {j : ℕ}
    (heq : IsFaceEquation (𝔉.a₂ huv hall) (𝔉.g₂ huv hall) (𝔉.isIso_opC hc) w ou ov j) : IsFaceEquation (𝔉'.a₂ huv' hall') (𝔉'.g₂ huv' hall') (𝔉'.isIso_opC hc') w' ou' ov' j :=
  heq.transfer_total (h.g₂_col 𝔉 huv hall) (h.π_a₂ 𝔉 huv hall) (fun t => (h.out t).trans (𝔉.a₂_fst huv hall t).symm) (𝔉.g₂_a₂_symm huv hall hc hS Su Sv hu hv) gu gv g
    (h'.g₂_col 𝔉' huv' hall') (h'.π_a₂ 𝔉' huv' hall') (fun t => (h'.out t).trans (𝔉'.a₂_fst huv' hall' t).symm) (𝔉'.g₂_a₂_symm huv' hall' hc' hS' Su' Sv' hu' hv') gu' gv' g' (Stab.even_par_of_good gu gu') (Stab.even_par_of_good gv gv') e eu ev

end SFT
