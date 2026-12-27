import SFT.Orientation.NeckMatchStab
import SFT.Orientation.MatchGluing

/-!
# The gluing map without variations, read by a stabilization

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Two operators `T : E → F` and `T' : E' → F` have the same restriction `T₀` to a subspace `G` of finite codimension in both. For the gluing map of the chart `E` contains the variations, and `E'` is the space of the sections without variations and without constraints; `G` consists of the sections without variations which satisfy the constraints.
Along a path in the first space the orientations are carried as by the stabilization `(c, (π, pr_N))`. Then a gluing map `Q` for `T'`, whose path agrees with the first one on `G` up to compact operators, takes an orientation `o` of `T'` to `r ⊕ (1 ⊗ 1*)`, and `r` is read on the glued surface as `o` is read by `(c, (π, pr_{N'}))`.

* `resK`: the restriction to `G`; `Stab.read_tr_of_res`: the reading does not see a change on a complement of `G`.
* `alongOr_cutOr`: the transport along a path and the restriction. **`carries_iff`**: the transport along a path is the one of the stabilization on `E` if and only if it is on `G`.
* **`PathNear.exists_read_of_restrict`**: the statement on `Q`.
* `exists_triK`: the conditions on the glued surface which correspond to `(π, pr_N)` only on `G` differ by a block triangular map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E E' F G C K N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']

/-! ## 1. The restriction to `G` -/

section Restrict

variable (e : E ≃L[ℝ] (G × N))

/-- `x ↦ e⁻¹(x, 0)`. -/
def inK : G →L[ℝ] E := (e.symm : (G × N) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ G N

theorem inK_apply (x : G) : inK e x = e.symm (x, 0) := rfl

/-- **The restriction of a Fredholm operator to `G`.** -/
def resK (T : FredholmOp E F) : FredholmOp G F := ⟨T.1 ∘L inK e, by
  refine isFredholm_of_zero_prodMap (N := N) ?_
  let U := conjOp (e.trans (ContinuousLinearEquiv.prodComm ℝ G N)) (punitE F) T
  have h1 := isFredholm_add_isCompactOperator U.2 (show IsCompactOperator ((0 : N →L[ℝ] PUnit.{1}).prodMap (T.1 ∘L inK e) - U.1) from isCompactOperator_of_ker _ (LinearMap.fst ℝ N G) fun w hw => by
    have hw' : w = (0, w.2) := Prod.ext hw rfl
    refine sub_eq_zero.2 (Prod.ext (Subsingleton.elim _ _) ?_)
    change T.1 (e.symm (w.2, 0)) = T.1 (e.symm (w.2, w.1))
    rw [hw'])
  rwa [add_sub_cancel] at h1⟩

theorem resK_apply (T : FredholmOp E F) (x : G) : (resK e T).1 x = T.1 (e.symm (x, 0)) := rfl

theorem continuous_resK : Continuous (resK (F := F) e) := Continuous.subtype_mk (continuous_subtype_val.clm_comp continuous_const) _

variable {e} {T S : FredholmOp E F} {T₀ S₀ : FredholmOp G F} (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) (hS : ∀ x, S.1 (e.symm (x, 0)) = S₀.1 x)

include hT hS in
/-- **Two operators differ by a compact one if their restrictions do.** -/
theorem cpt_of_res (k : Cpt T₀ S₀) : Cpt T S := by
  have k' : IsCompactOperator (S₀.1 - T₀.1) := k
  have h1 := k'.comp_clm (ContinuousLinearMap.fst ℝ G N ∘L (e : E →L[ℝ] (G × N)))
  have h2 : IsCompactOperator ((S.1 - T.1) - (S₀.1 - T₀.1) ∘L ContinuousLinearMap.fst ℝ G N ∘L (e : E →L[ℝ] (G × N))) := isCompactOperator_of_ker _ (LinearMap.snd ℝ G N ∘ₗ (e : E →ₗ[ℝ] (G × N))) fun v hv => by
    have hv' : v = e.symm ((e v).1, 0) := by
      rw [show ((e v).1, (0 : N)) = e v from Prod.ext rfl (Eq.symm hv), e.symm_apply_apply]
    change (S.1 v - T.1 v) - (S₀.1 (e v).1 - T₀.1 (e v).1) = 0
    rw [← hT, ← hS, ← hv', sub_self]
  refine (congrArg IsCompactOperator (funext fun v => ?_)).mp (h2.add h1)
  exact sub_add_cancel ((S.1 - T.1) v) _

include hT hS in
theorem cpt_res (k : Cpt T S) : Cpt T₀ S₀ := by
  have k' : IsCompactOperator (S.1 - T.1) := k
  refine (congrArg IsCompactOperator (funext fun x => ?_)).mp (k'.comp_clm (inK e))
  change S.1 (e.symm (x, 0)) - T.1 (e.symm (x, 0)) = S₀.1 x - T₀.1 x
  rw [hT, hS]

theorem cutOr_sgn (κ : Or (zK N)) (n : ℕ) (r : Or T₀) : cutOr hT κ (sgn n r) = sgn n (cutOr hT κ r) := by
  rw [cutOr, sumRay_sgn_left, glue_sgn]; rfl

/-- Every orientation of `T` is `r ⊕ κ`. -/
theorem cutOr_surjective (κ : Or (zK N)) : Function.Surjective (cutOr hT κ) := fun o => by
  have r₁ : Or T₀ := rayOfNeZero ℝ _ (stdVec_ne_zero T₀)
  rcases eq_or_eq_sgn (cutOr hT κ r₁) o with h | h
  · exact ⟨r₁, h.symm⟩
  · exact ⟨sgn 1 r₁, (cutOr_sgn hT κ 1 r₁).trans h.symm⟩

/-- **`r ⊕ κ` and the transport along compact perturbations.** -/
theorem tr_cutOr (κ : Or (zK N)) (k : Cpt T S) (k₀ : Cpt T₀ S₀) (r : Or T₀) : tr k (cutOr hT κ r) = cutOr hS κ (tr k₀ r) := by
  have a1 := tr_sum k₀ (Cpt.refl (zK N)) (k₀.sum (Cpt.refl (zK N))) r κ
  rw [tr_self] at a1
  rw [cutOr, cutOr, ← a1, ← glue_refl_eq_tr, ← glue_refl_eq_tr, glue_glue _ _ ((near_ker hT).trans (near_refl k)), glue_glue _ _ ((near_refl (k₀.sum (Cpt.refl (zK N)))).trans (near_ker hS))]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

include hT in
/-- **The reading does not see a change of the operator on a complement of `G`.** -/
theorem Stab.read_tr_of_res {𝒮 : Stab G F C K} (hS' : ∀ x, S.1 (e.symm (x, 0)) = T₀.1 x) (k : Cpt T S) (h : (𝒮.extK e).Good T) (h' : (𝒮.extK e).Good S) (o : Or T) : read h' (tr k o) = read h o := by
  let κ : Or (zK N) := rayOfNeZero ℝ _ (stdVec_ne_zero (zK N))
  obtain ⟨r, rfl⟩ := cutOr_surjective hT κ o
  have h₀ := (Stab.good_extK hT).1 h
  rw [tr_cutOr hT hS' κ k (Cpt.refl T₀), tr_self, read_extK hS' κ h' h₀, read_extK hT κ h h₀]

/-- **`r ⊕ κ` and the transport along a path.** -/
theorem alongOr_cutOr (P : C(I, FredholmOp E F)) (P₀ : C(I, FredholmOp G F)) (hP : ∀ t x, (P t).1 (e.symm (x, 0)) = (P₀ t).1 x) (κ : Or (zK N)) (r : Or (P₀ 0)) : alongOr P (cutOr (hP 0) κ r) = cutOr (hP 1) κ (alongOr P₀ r) := by
  obtain ⟨o, ho, h0⟩ := exists_isOrn P₀ 0 r
  have h1 : IsOrn (fun t => prodOp (P₀ t) (zK N)) fun t => sumRay (o t) κ := IsOrn.sum P₀.continuous continuous_const ho (isOrn_const κ)
  have h2 : IsOrn P fun t => cutOr (hP t) κ (o t) := IsOrn.glue (continuous_prodOp.comp (P₀.continuous.prodMk continuous_const)) P.continuous continuous_const continuous_const (fun t => near_ker (hP t)) h1
  subst h0
  rw [alongOr_eq P₀ ho]
  exact alongOr_eq P h2

include hT in
/-- **The transport along a path is the one of the stabilization on `E` if and only if it is on `G`.** -/
theorem carries_iff (P : C(I, FredholmOp E F)) (P₀ : C(I, FredholmOp G F)) (hP : ∀ t x, (P t).1 (e.symm (x, 0)) = (P₀ t).1 x) (k : Cpt T (P 0)) (k₀ : Cpt T₀ (P₀ 0)) {𝒮 : Stab G F C K} (h : (𝒮.extK e).Good T) (h' : (𝒮.extK e).Good (P 1)) (h₀ : 𝒮.Good T₀) (h₀' : 𝒮.Good (P₀ 1)) :
    (∀ o, alongOr P (tr k o) = Stab.move h h' o) ↔ ∀ r, alongOr P₀ (tr k₀ r) = Stab.move h₀ h₀' r := by
  let κ : Or (zK N) := rayOfNeZero ℝ _ (stdVec_ne_zero (zK N))
  have a1 : ∀ r, Stab.read h' (alongOr P (tr k (cutOr hT κ r))) = condOr κ (Stab.read h₀' (alongOr P₀ (tr k₀ r))) := fun r => by
    rw [tr_cutOr hT (hP 0) κ k k₀, alongOr_cutOr P P₀ hP, Stab.read_extK (hP 1) κ h' h₀']
  have a2 : ∀ r, Stab.read h' (Stab.move h h' (cutOr hT κ r)) = condOr κ (Stab.read h₀' (Stab.move h₀ h₀' r)) := fun r => by
    rw [Stab.read_move, Stab.read_move, Stab.read_extK hT κ h h₀]
  constructor
  · intro H r
    refine (Stab.read_bijective h₀').1 (condOr_injective κ ?_)
    rw [← a1, ← a2, H]
  · intro H o
    obtain ⟨r, rfl⟩ := cutOr_surjective hT κ o
    refine (Stab.read_bijective h').1 ?_
    rw [a1, a2, H]

end Restrict

/-! ## 2. The gluing map -/

section Main

variable {H H₀ L L₀ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀]
  {e : E ≃L[ℝ] (G × N)} {e' : E' ≃L[ℝ] (G × N')} {T : FredholmOp E F} {T' : FredholmOp E' F} {T₀ : FredholmOp G F} (hT : ∀ x, T.1 (e.symm (x, 0)) = T₀.1 x) (hT' : ∀ x, T'.1 (e'.symm (x, 0)) = T₀.1 x)

include hT hT' in
set_option maxHeartbeats 1600000 in
/-- **The gluing map `Q` without variations, read by a stabilization.** `P` is a path for the operator `T` with variations, along which the orientations are carried as by `(c, (π, pr_N))`. The path of `Q` agrees with `P` on `G` up to compact operators, and at the end the gluing map of `Q` intertwines `P 1` on `G` with the operator `S ⊕ Φ`.
The data `(c', π')` on the glued surface correspond to `(c, (π, pr_{N'}))`, the conditions up to a map `U` with positive determinant. Then `Q` takes `o` to `r ⊕ (1 ⊗ 1*)`, and `r` is read by `(c', π')` as `o` by `(c, (π, pr_{N'}))`. -/
theorem PathNear.exists_read_of_restrict (P : C(I, FredholmOp E F)) (k : Cpt T (P 0)) {𝒮 : Stab G F C K} (h : (𝒮.extK e).Good T) (h₁ : (𝒮.extK e).Good (P 1)) (hP : ∀ o, alongOr P (tr k o) = Stab.move h h₁ o)
    {A : E' ≃L[ℝ] (H × H₀)} {Γ : F ≃L[ℝ] (L × L₀)} {S : FredholmOp H L} {Φ : FredholmOp H₀ L₀} (Q : PathNear A Γ T' (prodOp S Φ)) (hΦ : IsIso Φ) (hQ : ∀ t, IsCompactOperator fun x : G => (P t).1 (e.symm (x, 0)) - (Q.path t).1 (e'.symm (x, 0)))
    (hs : ∀ x, (prodOp S Φ).1 (A (e'.symm (x, 0))) = Γ ((P 1).1 (e.symm (x, 0)))) {𝒮' : Stab H L C (K × N')} (U : (K × N') ≃L[ℝ] (K × N')) (hU : 0 < LinearMap.det (U : (K × N') →ₗ[ℝ] (K × N'))) (hc : ∀ x, Γ (𝒮.c x) = (𝒮'.c x, 0))
    (hπ : ∀ v, 𝒮'.π (A v).1 = U (𝒮.π (e' v).1, (e' v).2)) :
    ∃ (h₂ : (𝒮.extK e').Good T') (h' : 𝒮'.Good S), ∀ o, ∃ r, Q.map o = sumRay r (unitOr hΦ) ∧ Stab.read h' r = Stab.read h₂ o := by
  let P₀ : C(I, FredholmOp G F) := ⟨fun t => resK e (P t), (continuous_resK e).comp P.continuous⟩
  let P' : C(I, FredholmOp E' F) := PathNear.conjPath e'.symm (unitE F) ⟨fun t => prodOp (P₀ t) (zK N'), continuous_prodOp.comp (P₀.continuous.prodMk continuous_const)⟩
  have hP₀ : ∀ t x, (P t).1 (e.symm (x, 0)) = (P₀ t).1 x := fun _ _ => rfl
  have hP' : ∀ t x, (P' t).1 (e'.symm (x, 0)) = (P₀ t).1 x := fun t x => by
    change (P₀ t).1 (e' (e'.symm (x, 0))).1 = _
    rw [e'.apply_symm_apply]
  have k₀ : Cpt T₀ (P₀ 0) := cpt_res hT (hP₀ 0) k
  have k' : Cpt T' (P' 0) := cpt_of_res hT' (hP' 0) k₀
  have h₀ := (Stab.good_extK hT).1 h
  have h₀₁ : 𝒮.Good (P₀ 1) := (Stab.good_extK (hP₀ 1)).1 h₁
  have h₂ : (𝒮.extK e').Good T' := (Stab.good_extK hT').2 h₀
  have h₃ : (𝒮.extK e').Good (P' 1) := (Stab.good_extK (hP' 1)).2 h₀₁
  have b1 : ∀ o, alongOr P' (tr k' o) = Stab.move h₂ h₃ o := (carries_iff hT' P' P₀ hP' k' k₀ h₂ h₃ h₀ h₀₁).2 ((carries_iff hT P P₀ hP₀ k k₀ h h₁ h₀ h₀₁).1 hP)
  -- the path of `Q`
  have c : ∀ t, Cpt (Q.path t) (P' t) := fun t => cpt_of_res (T₀ := resK e' (Q.path t)) (fun _ => rfl) (hP' t) (hQ t)
  have n' : Near A Γ (P' 1) (prodOp S Φ) := (near_refl (c 1).symm).trans Q.stop
  let Q' : PathNear A Γ T' (prodOp S Φ) := ⟨P', k', n'⟩
  have b2 : ∀ o, Q.map o = glue n' (Stab.move h₂ h₃ o) := fun o => by
    rw [Q.map_congr Q' (fun _ => rfl) (fun _ => rfl) c, ← b1]; rfl
  -- the operator which corresponds exactly to `S ⊕ Φ`
  let R : FredholmOp E' F := conjOp A.symm Γ.symm (prodOp S Φ)
  have eR : ∀ v, (prodOp S Φ).1 (A v) = Γ (R.1 v) := fun v => (Γ.apply_symm_apply _).symm
  have hR : ∀ x, R.1 (e'.symm (x, 0)) = (P₀ 1).1 x := fun x => Γ.injective ((eR _).symm.trans (hs x))
  have kR : Cpt (P' 1) R := cpt_of_res (hP' 1) hR (Cpt.refl _)
  have gR : (𝒮.extK e').Good R := (Stab.good_extK hR).2 h₀₁
  have gU : ((𝒮.extK e').mapK U).Good R := (Stab.good_mapK U).2 gR
  have s : Stab.Compat A Γ ((𝒮.extK e').mapK U) 𝒮' := ⟨hc, fun v => (hπ v).symm⟩
  have h' : 𝒮'.Good S := (Stab.good_split s eR hΦ).1 gU
  refine ⟨h₂, h', fun o => ⟨totGlueOr (near_of_eq eR) hΦ (tr kR (Stab.move h₂ h₃ o)), ?_, ?_⟩⟩
  · rw [b2, sumRay_totGlueOr, ← glue_refl_eq_tr, glue_glue _ _ ((near_refl kR).trans (near_of_eq eR))]
    exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _
  · rw [Stab.read_totGlueOr s eR hΦ gU h', Stab.read_mapK_of_det U hU gR gU, Stab.read_tr_of_res (hP' 1) hR kR h₃ gR, Stab.read_move]

/-- **The conditions on the glued surface.** If `π'` corresponds to `(π, 0)` on `G`, and its second component to `B` on `N'`, then it corresponds to `(π, pr_{N'})` up to a block triangular map with the diagonal block `B`. -/
theorem exists_triK {A : E' ≃L[ℝ] (H × H₀)} (π : G →L[ℝ] K) (π' : H →L[ℝ] (K × N')) (B : N' ≃L[ℝ] N') (h₁ : ∀ x, (π' (A (e'.symm (x, 0))).1).1 = π x) (h₂ : ∀ v, (π' (A v).1).2 = B (e' v).2) :
    ∃ b : N' →L[ℝ] K, ∀ v, π' (A v).1 = triK B b (π (e' v).1, (e' v).2) := by
  let j : E' →L[ℝ] K := ContinuousLinearMap.fst ℝ K N' ∘L π' ∘L ContinuousLinearMap.fst ℝ H H₀ ∘L (A : E' →L[ℝ] (H × H₀))
  have hj : ∀ v, j v = (π' (A v).1).1 := fun _ => rfl
  refine ⟨j ∘L (e'.symm : (G × N') →L[ℝ] E') ∘L ContinuousLinearMap.inr ℝ G N', fun v => Prod.ext ?_ (h₂ v)⟩
  have hv : v = e'.symm ((e' v).1, 0) + e'.symm (0, (e' v).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, e'.symm_apply_apply]
  change j v = π (e' v).1 + j (e'.symm (0, (e' v).2))
  rw [← h₁, ← hj, ← map_add, ← hv]

end Main

end SFT.Orientation
