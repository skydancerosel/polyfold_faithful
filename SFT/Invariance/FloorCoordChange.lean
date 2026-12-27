import SFT.Hamiltonian.FaceCoordinates
import SFT.Orientation.FaceProduct
import SFT.Perturbation.ProductPosition
import Mathlib.GroupTheory.CosetCover

/-!
# The coordinates of the floors for different germs of variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and 18.4.

Two germs of variations of one building with parts on the same floors describe the same stratum. So the coordinates of the floors for one germ give coordinates for the other one.

* `exists_forall_eq_of_forall_exists`: if a linear map agrees at each vector with one of finitely many linear maps, then it agrees with one of them at all vectors.
* **`exists_index_scDeriv`**: finitely many isomorphisms of the floors, of which a different one may occur for each variation: one of them serves for all derivatives and for all forms.
* `BlockData.IsFloorCoord.congr`: the condition depends only on the values of the coordinates.
* **`BlockData.IsFloorCoord.change`**: the change of the germ.
* `Orientation.faceE_change`, `Orientation.faceF_change`: the changed coordinates are again made from coordinates of the two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Function Module Topology Set Filter

noncomputable section

namespace SFT

/-- **Finitely many linear maps**: if for each `m` there is an index `i` with `f m = g_i m`, then there is one index for all `m`. The space is the union of the finitely many subspaces `{f = g_i}`, and a vector space over an infinite field is not a finite union of proper subspaces. -/
theorem exists_forall_eq_of_forall_exists {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (g : ι → M →ₗ[ℝ] N) (h : ∀ m, ∃ i, f m = g i m) : ∃ i, ∀ m, f m = g i m := by
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun i => LinearMap.eqLocus f (g i)) (eq_univ_of_forall fun m => mem_iUnion.2 (h m))
  exact ⟨i, fun m => (show m ∈ LinearMap.eqLocus f (g i) from hi ▸ Submodule.mem_top)⟩

section Germ

open Polyfold

variable {ι : Type*} [Finite ι] {V F : ScBanach} {U : Set (V 0)} {K N : Type*} [AddCommGroup K] [Module ℝ K] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The derivative along a ray in the direction of a vector of level `1`. -/
theorem hasDerivAt_ray (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {f : V 0 → F 0} (hf : IsSc1 (E := V) (F := F) U f) (v : V 1) : HasDerivAt (fun t : ℝ => f (t • V.toBase 1 v)) (scDeriv (E := V) (F := F) U f 0 (V.toBase 1 v)) 0 := by
  have hz : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hO : IsOpen (V.lvlSet U 1) := hU.preimage (V.toBase 1).continuous
  have h1 : HasFDerivAt (f ∘ V.toBase 1) ((scDeriv (E := V) (F := F) U f 0).comp (V.toBase 1)) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact (hf.isSc1With_scDeriv.hasFDerivWithinAt 0 hz).hasFDerivAt (hO.mem_nhds hz)
  have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact congrArg f (map_smul (V.toBase 1) t v).symm

/-- **One isomorphism for all vectors and all forms.** Let `f`, `g_i` be sc¹ maps near `0 ∈ V`, `n(u)`, `m_i(u)` linear maps of the forms which are continuous along the rays, and let there be for each `u` near `0` an index `i`, which may depend on `u`, with `f(u) = g_i(u)` and `n(u) = m_i(u)`. Then there is one index `i` with `Df(0) = Dg_i(0)` on all
vectors and `n(0) = m_i(0)` on all forms.

In the application `f` is the variation of a floor in one germ, `n` its restriction of the forms, and `g_i`, `m_i` are those of another germ, moved by the finitely many germs of isomorphisms near the object over this floor. The argument: for a pair `(v, w)` of a vector `v` of level `1` and a form `w`, one index `i` occurs for a sequence `t_k → 0` at the points `t_k v`. This gives
`Df(0) v = Dg_i(0) v` and, with the same `i`, `n(0) w = m_i(0) w`. So the space of the pairs `(v, w)` is the union of the finitely many subspaces on which both equations hold with the index `i`. A real vector space is not a finite union of proper subspaces, so one of them is everything. The vectors of level `1` are dense, so the first equation holds for all `v`. It is
essential to take the union over the pairs, since the vectors and the forms must be moved by the same isomorphism. -/
theorem exists_index_scDeriv (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {f : V 0 → F 0} {g : ι → V 0 → F 0} (hf : IsSc1 (E := V) (F := F) U f) (hg : ∀ i, IsSc1 (E := V) (F := F) U (g i)) {n : V 0 → K →ₗ[ℝ] N} {m : ι → V 0 → K →ₗ[ℝ] N}
    (hn : ∀ (v : V 0) (w : K), Tendsto (fun t : ℝ => n (t • v) w) (𝓝 0) (𝓝 (n 0 w))) (hm : ∀ i (v : V 0) (w : K), Tendsto (fun t : ℝ => m i (t • v) w) (𝓝 0) (𝓝 (m i 0 w)))
    (h : ∀ᶠ u in 𝓝 (0 : V 0), ∃ i, f u = g i u ∧ ∀ w, n u w = m i u w) : ∃ i, (∀ v, scDeriv (E := V) (F := F) U f 0 v = scDeriv (E := V) (F := F) U (g i) 0 v) ∧ ∀ w, n 0 w = m i 0 w := by
  let a : (V 1 × K) →ₗ[ℝ] (F 0 × N) := (((scDeriv (E := V) (F := F) U f 0).comp (V.toBase 1)).toLinearMap).prodMap (n 0)
  let b : ι → (V 1 × K) →ₗ[ℝ] (F 0 × N) := fun i => (((scDeriv (E := V) (F := F) U (g i) 0).comp (V.toBase 1)).toLinearMap).prodMap (m i 0)
  obtain ⟨i, hi⟩ := exists_forall_eq_of_forall_exists a b fun p => by
    obtain ⟨v, w⟩ := p
    have c1 : Tendsto (fun t : ℝ => t • V.toBase 1 v) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun t : ℝ => t • V.toBase 1 v := continuous_id.smul continuous_const
      simpa using h3.tendsto 0
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ i, f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w := (c1.eventually h).filter_mono nhdsWithin_le_nhds
    -- one index occurs for a sequence of parameters
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ t : ℝ in 𝓝[≠] 0, f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w := by
      by_contra hc
      have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ¬ (f (t • V.toBase 1 v) = g i (t • V.toBase 1 v) ∧ ∀ w, n (t • V.toBase 1 v) w = m i (t • V.toBase 1 v) w) := eventually_all.2 fun i => not_frequently.1 fun h3 => hc ⟨i, h3⟩
      obtain ⟨t, ⟨i, h3⟩, h4⟩ := (h1.and h2).exists
      exact h4 i h3
    have d1 := hasDerivAt_ray hU h0 hf v
    have d2 := hasDerivAt_ray hU h0 (hg i) v
    have e0 : f ((0 : ℝ) • V.toBase 1 v) = g i ((0 : ℝ) • V.toBase 1 v) := tendsto_nhds_unique_of_frequently_eq (d1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (d2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hi.mono fun t ht => ht.1)
    refine ⟨i, Prod.ext ?_ ?_⟩
    · exact tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.1 d1) (hasDerivAt_iff_tendsto_slope.1 d2) (hi.mono fun t ht => by rw [slope_def_module, slope_def_module, ht.1, e0])
    · exact tendsto_nhds_unique_of_frequently_eq ((hn (V.toBase 1 v) w).mono_left nhdsWithin_le_nhds) ((hm i (V.toBase 1 v) w).mono_left nhdsWithin_le_nhds) (hi.mono fun t ht => ht.2 w)
  refine ⟨i, fun v => ?_, fun w => congrArg Prod.snd (hi (0, w))⟩
  exact congrFun ((V.denseRange_inclK 0 1).equalizer (scDeriv (E := V) (F := F) U f 0).continuous (scDeriv (E := V) (F := F) U (g i) 0).continuous (funext fun v => congrArg Prod.fst (hi (v, 0)))) v

end Germ

section Change

variable {V T K Z V' T' K' Z' : Type*} {B B' : Type} [Fintype B] [Fintype B'] {X W : B → Type*} {X' W' : B' → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V'] [NormedAddCommGroup T'] [NormedSpace ℝ T'] [CompleteSpace T'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K']
  [∀ b, NormedAddCommGroup (X' b)] [∀ b, NormedSpace ℝ (X' b)] [∀ b, CompleteSpace (X' b)] [∀ b, NormedAddCommGroup (W' b)] [∀ b, NormedSpace ℝ (W' b)] [∀ b, CompleteSpace (W' b)] [AddCommGroup Z'] [Module ℝ Z'] [TopologicalSpace Z'] [T1Space Z']
  {C D : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

namespace BlockData.IsFloorCoord

variable {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {u v : B} {S : T →L[ℝ] K} {Cc : C →L[ℝ] D} {r : ℝ}

/-- The condition depends only on the values of the coordinates. -/
theorem congr {E E₂ : T ≃L[ℝ] (ℝ × ((X u × X v) × C))} {G G₂ : K ≃L[ℝ] ((W u × W v) × D)} (H : 𝔅.IsFloorCoord u v E G S Cc r) (hE : ∀ t, E₂ t = E t) (hG : ∀ k, G₂ k = G k) : 𝔅.IsFloorCoord u v E₂ G₂ S Cc r where
  fst t := by rw [hE]; exact H.fst t
  part w := by rw [hE]; exact H.part w
  val w := by rw [hG]; exact H.val w
  op w hw := by rw [hE, hG]; exact H.op w hw

variable {𝔅' : BlockData V' T' K' (∀ b, X' b) (∀ b, W' b) Z'} {u' v' : B'} {S' : T' →L[ℝ] K'}

/-- **The change of the germ.** `aT`, `aK` are the transition maps at the building, `j` the derivative of the change of the variations, `τ_u`, `τ_v`, `κ_u`, `κ_v` the isomorphisms at the floors. -/
theorem change {E : T' ≃L[ℝ] (ℝ × ((X' u' × X' v') × C))} {G : K' ≃L[ℝ] ((W' u' × W' v') × D)} (H : 𝔅'.IsFloorCoord u' v' E G S' Cc r) (hall : ∀ b, b = u' ∨ b = v')
    (aT : T' ≃L[ℝ] T) (aK : K' ≃L[ℝ] K) (j : V → V') (τu : X' u' ≃L[ℝ] X u) (τv : X' v' ≃L[ℝ] X v) (κu : W' u' ≃L[ℝ] W u) (κv : W' v' ≃L[ℝ] W v) {c : ℝ} (hρ : ∀ t, 𝔅.ρ (aT t) = c * 𝔅'.ρ t) (hD : ∀ w, 𝔅.D w = aT (𝔅'.D (j w)))
    (hu : ∀ w, 𝔅.Dp w u = τu (𝔅'.Dp (j w) u')) (hv : ∀ w, 𝔅.Dp w v = τv (𝔅'.Dp (j w) v')) (hu' : ∀ k, 𝔅.np (aK k) u = κu (𝔅'.np k u')) (hv' : ∀ k, 𝔅.np (aK k) v = κv (𝔅'.np k v')) (hS : ∀ t, S (aT t) = aK (S' t)) :
    𝔅.IsFloorCoord u v ((aT.symm.trans E).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((τu.prodCongr τv).prodCongr (ContinuousLinearEquiv.refl ℝ C)))) ((aK.symm.trans G).trans ((κu.prodCongr κv).prodCongr (ContinuousLinearEquiv.refl ℝ D))) S Cc (c * r) where
  fst t := by
    obtain ⟨t, rfl⟩ := aT.surjective t
    rw [hρ, H.fst, mul_assoc]
    change _ = c * (r * (E (aT.symm (aT t))).1)
    rw [aT.symm_apply_apply]
  part w := by
    change (τu (E (aT.symm (𝔅.D w))).2.1.1, τv (E (aT.symm (𝔅.D w))).2.1.2) = _
    rw [hD, aT.symm_apply_apply, H.part, hu, hv]
  val k := by
    obtain ⟨k, rfl⟩ := aK.surjective k
    change (κu (G (aK.symm (aK k))).1.1, κv (G (aK.symm (aK k))).1.2) = _
    rw [aK.symm_apply_apply, H.val, hu', hv']
  op w hw := by
    have h1 : 𝔅'.Dp (j w) = 0 := funext fun b => by
      rcases hall b with rfl | rfl
      · exact (τu.map_eq_zero_iff).1 ((hu w).symm.trans (congrFun hw u))
      · exact (τv.map_eq_zero_iff).1 ((hv w).symm.trans (congrFun hw v))
    change (G (aK.symm (S (𝔅.D w)))).2 = Cc (E (aT.symm (𝔅.D w))).2.2
    rw [hD, hS, aK.symm_apply_apply, aT.symm_apply_apply]
    exact H.op _ h1

end BlockData.IsFloorCoord

end Change

namespace Orientation

variable {E E' F F' L₂ L₁ F₂ F₁ E₀ E₀' E₁ E₁' F₀ F₀' G₁ G₁' C C' D D' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₁'] [NormedSpace ℝ G₁']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D']

/-- **The changed coordinates of the vectors** are made from the coordinates of the floors with the curve parts changed by `τ_u`, `τ_v`. -/
theorem faceE_change (aT : E ≃L[ℝ] E') (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (Au : L₂ ≃L[ℝ] (E₀ × C)) (Av : L₁ ≃L[ℝ] (E₀' × C')) (τu : E₀ ≃L[ℝ] E₁) (τv : E₀' ≃L[ℝ] E₁') (t : E') :
    faceE (aT.symm.trans s) (Au.trans (τu.prodCongr (ContinuousLinearEquiv.refl ℝ C))) (Av.trans (τv.prodCongr (ContinuousLinearEquiv.refl ℝ C'))) t =
      ((aT.symm.trans (faceE s Au Av)).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((τu.prodCongr τv).prodCongr (ContinuousLinearEquiv.refl ℝ (C × C'))))) t := rfl

/-- **The changed coordinates of the forms.** -/
theorem faceF_change (aK : F ≃L[ℝ] F') (sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) (Gu : F₂ ≃L[ℝ] (F₀ × D)) (Gv : F₁ ≃L[ℝ] (F₀' × D')) (κu : F₀ ≃L[ℝ] G₁) (κv : F₀' ≃L[ℝ] G₁') (k : F') :
    faceF (aK.symm.trans sF) (Gu.trans (κu.prodCongr (ContinuousLinearEquiv.refl ℝ D))) (Gv.trans (κv.prodCongr (ContinuousLinearEquiv.refl ℝ D'))) k =
      ((aK.symm.trans (faceF sF Gu Gv)).trans ((κu.prodCongr κv).prodCongr (ContinuousLinearEquiv.refl ℝ (D × D')))) k := rfl

end Orientation

end SFT
