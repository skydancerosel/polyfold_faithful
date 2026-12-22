import GWMemoir.P1Ori31

/-!
# Orientations read as a moving frame of kernels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021 book,
Definition 6.6.12 and Theorem 6.6.13 (transport of orientations along sc-smooth paths).

`GWMemoir.P1Ori30` carries the ray of a *constant* frame of kernels along a path.  Here the kernels
move.

* `p1olW P M k`: for `M : E → F` with `(M, P) : E → F × K` invertible, the vector of `ker M` with
  `P`-component `k`; it depends continuously on `M` (`p1olW_continuousOn`), and `k ↦ p1olW P M k` is
  an isomorphism `K ≅ ker M` (`p1ol_finrank_ker`, `p1olW_li`);
* `p1olLam`: the family of subspaces spanned by a moving frame; **`p1olLam_cont_iff`**:
  the continuation in it carries the ray of the frame to the ray of the frame;
* **`p1ol_seg_iff`**: the ray of a moving frame is kept along a segment of operators which are onto;
* **`P1olRd`**: `o(T)` is the ray of the frame `v` of `ker T`;
* **`p1ol_cx_near`**: near a complex linear `L₀` which is onto, the complex orientation is the ray of
  the frame `p1olW P L b`, `b` the real family of a complex basis of `ker L₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. The kernels of operators near a given one -/

section Ker

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] (P : E →L[ℝ] K)

/-- The vector of `ker M` with the `P`-component `k`. -/
def p1olW (M : E →L[ℝ] F) (k : K) : E := (M.prod P).inverse (0, k)

variable {P} {M : E →L[ℝ] F} (h : (M.prod P).IsInvertible)
include h

theorem p1ol_prod_W (k : K) : M.prod P (p1olW P M k) = (0, k) := by
  obtain ⟨e, he⟩ := h
  rw [p1olW, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem p1olW_ker (k : K) : M (p1olW P M k) = 0 := congrArg Prod.fst (p1ol_prod_W h k)

theorem p1ol_P_W (k : K) : P (p1olW P M k) = k := congrArg Prod.snd (p1ol_prod_W h k)

theorem p1olW_of_ker {x : E} (hx : M x = 0) : p1olW P M (P x) = x := by
  obtain ⟨e, he⟩ := h
  rw [p1olW, ← he, ContinuousLinearMap.inverse_equiv]
  change e.symm (0, P x) = x
  rw [e.symm_apply_eq]
  change _ = (e : E →L[ℝ] F × K) x
  rw [he]
  exact Prod.ext hx.symm rfl

theorem p1ol_surj : Surjective M := fun y => by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm (y, 0), ?_⟩
  have := DFunLike.congr_fun he (e.symm (y, 0))
  exact (congrArg Prod.fst this).symm.trans (congrArg Prod.fst (e.apply_symm_apply (y, 0)))

/-- `K ≅ ker M`. -/
def p1olKe : K ≃ₗ[ℝ] LinearMap.ker (M : E →ₗ[ℝ] F) where
  toFun k := ⟨p1olW P M k, p1olW_ker h k⟩
  map_add' a b := Subtype.ext (by
    change (M.prod P).inverse (0, a + b) = (M.prod P).inverse (0, a) + (M.prod P).inverse (0, b)
    rw [← map_add, Prod.mk_add_mk, add_zero])
  map_smul' c a := Subtype.ext (by
    change (M.prod P).inverse (0, c • a) = c • (M.prod P).inverse (0, a)
    rw [← map_smul, Prod.smul_mk, smul_zero])
  invFun x := P x
  left_inv k := p1ol_P_W h k
  right_inv x := Subtype.ext (p1olW_of_ker h x.2)

theorem p1ol_finrank_ker : finrank ℝ (LinearMap.ker (M : E →ₗ[ℝ] F)) = finrank ℝ K :=
  (p1olKe h).finrank_eq.symm

theorem p1ol_ker_fd [FiniteDimensional ℝ K] :
    FiniteDimensional ℝ (LinearMap.ker (M : E →ₗ[ℝ] F)) := Module.Finite.equiv (p1olKe h)

theorem p1olW_li {n : ℕ} {k : Fin n → K} (hk : LinearIndependent ℝ k) :
    LinearIndependent ℝ fun j => p1olW P M (k j) :=
  (hk.map' (p1olKe h).toLinearMap (p1olKe h).ker).map' (Submodule.subtype _)
    (Submodule.ker_subtype _)

omit h

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem p1ol_prod_continuous : Continuous fun M : E →L[ℝ] F => M.prod P := by
  have e : (fun M : E →L[ℝ] F => M.prod P) = fun M => (ContinuousLinearMap.inl ℝ F K).comp M +
      (ContinuousLinearMap.inr ℝ F K).comp P := by
    funext M
    ext x <;> simp
  rw [e]
  exact (continuous_const.clm_comp continuous_id).add continuous_const

/-- The operators `M` with `(M, P)` invertible form an open set. -/
theorem p1ol_isOpen_inv : IsOpen {M : E →L[ℝ] F | (M.prod P).IsInvertible} := by
  exact (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := F × K)).preimage
    p1ol_prod_continuous

/-- `(M, k) ↦ p1olW P M k` is continuous where `(M, P)` is invertible. -/
theorem p1olW_continuousAt {M : E →L[ℝ] F} (h : (M.prod P).IsInvertible) (k : K) :
    ContinuousAt (fun q : (E →L[ℝ] F) × K => p1olW P q.1 q.2) (M, k) := by
  have h1 : Continuous fun q : (E →L[ℝ] F) × K => q.1.prod P :=
    p1ol_prod_continuous.comp continuous_fst
  obtain ⟨e, he⟩ := h
  have h2 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] F × K) → (F × K →L[ℝ] E))
      (M.prod P) := by
    rw [← he]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  have h3 : ContinuousAt (fun q : (E →L[ℝ] F) × K => (q.1.prod P).inverse) (M, k) :=
    ContinuousAt.comp (f := fun q : (E →L[ℝ] F) × K => q.1.prod P) (x := (M, k)) h2
      h1.continuousAt
  exact h3.clm_apply (continuousAt_const.prodMk continuousAt_snd)

omit [CompleteSpace E] in
/-- **For `M₀` onto with finite-dimensional kernel** there is `P : E → ker M₀` which is the identity
on `ker M₀`, with `(M₀, P)` invertible. -/
theorem p1ol_exists_P [CompleteSpace E] [CompleteSpace F] {M₀ : E →L[ℝ] F} (hs : Surjective M₀)
    [FiniteDimensional ℝ (LinearMap.ker (M₀ : E →ₗ[ℝ] F))] :
    ∃ P : E →L[ℝ] LinearMap.ker (M₀ : E →ₗ[ℝ] F), (∀ x : LinearMap.ker (M₀ : E →ₗ[ℝ] F),
      P x = x) ∧ (M₀.prod P).IsInvertible := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker (M₀ : E →ₗ[ℝ] F))
  refine ⟨P, hP, ?_⟩
  have hb : Bijective (M₀.prod P) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h1 : M₀ x = 0 := congrArg Prod.fst hx
      have h2 : P x = 0 := congrArg Prod.snd hx
      have h3 := hP ⟨x, h1⟩
      rw [h2] at h3
      exact (congrArg Subtype.val h3).symm
    · rintro ⟨y, k⟩
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x - P x + k, Prod.ext ?_ ?_⟩
      · change M₀ _ = y
        rw [map_add, map_sub, hx, show M₀ (P x) = 0 from (P x).2, show M₀ k = 0 from k.2, sub_zero,
          add_zero]
      · change P _ = k
        rw [map_add, map_sub, hP, hP, sub_self, zero_add]
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end Ker

/-! ## 2. The family spanned by a moving frame -/

section Lam

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : Type*} [TopologicalSpace Q]
  (N : Q → Submodule ℝ W) {n : ℕ} (v : Fin n → Q → W) (hvc : ∀ j, Continuous (v j))
  (hvN : ∀ q j, v j q ∈ N q) (hli : ∀ q, LinearIndependent ℝ fun j => v j q)
  (hn : ∀ q, n = finrank ℝ (N q)) (hfd : ∀ q, FiniteDimensional ℝ (N q))

/-- The family `N_q × 0`. -/
def p1olLam : SubspaceFamily Q (W × (Fin 0 → ℝ)) where
  L q := (N q).map (ContinuousLinearMap.inl ℝ W (Fin 0 → ℝ) : W →ₗ[ℝ] W × (Fin 0 → ℝ))
  n := n
  finiteDimensional q := haveI := hfd q; p1okEm_fd (N q)
  finrank_eq q := (p1okEm (N q)).finrank_eq.symm.trans (hn q).symm
  exists_frame _ := ⟨univ, isOpen_univ, mem_univ _, fun j q => (v j q, 0),
    fun j => ((hvc j).prodMk continuous_const).continuousOn, fun q _ =>
      ⟨fun j => ⟨v j q, hvN q j, rfl⟩, (hli q).map' (LinearMap.inl ℝ W (Fin 0 → ℝ))
        (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)⟩⟩

variable [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

/-- The frame as vectors of `N_q`. -/
def p1olV (q : Q) (j : Fin n) : N q := ⟨v j q, hvN q j⟩

include hli in
theorem p1olV_li (q : Q) : LinearIndependent ℝ (p1olV N v hvN q) :=
  LinearIndependent.of_comp (N q).subtype (hli q : LinearIndependent ℝ ((N q).subtype ∘ p1olV N v hvN q))

/-- **The continuation in the family carries the ray of the frame to the ray of the frame**, in both
directions. -/
theorem p1olLam_cont_iff (q₀ q₁ : Q) [FiniteDimensional ℝ (N q₀)] [FiniteDimensional ℝ (N q₁)]
    {r₀ : Module.Ray ℝ (maxPow (N q₀))} {r₁ : Module.Ray ℝ (maxPow (N q₁))}
    (h : (p1olLam N v hvc hvN hli hn hfd).cont q₀ q₁
        (Module.Ray.map (maxPowEquiv (p1okEm (N q₀))) r₀) =
      Module.Ray.map (maxPowEquiv (p1okEm (N q₁))) r₁) :
    r₀ = rayOfNeZero ℝ (wedge (p1olV N v hvN q₀) (hn q₀))
        ((wedge_ne_zero_iff _).2 (p1olV_li N v hvN hli q₀)) ↔
      r₁ = rayOfNeZero ℝ (wedge (p1olV N v hvN q₁) (hn q₁))
        ((wedge_ne_zero_iff _).2 (p1olV_li N v hvN hli q₁)) := by
  set Λ := p1olLam N v hvc hvN hli hn hfd with hΛ
  let ε : Λ.Frame := ⟨univ, isOpen_univ, fun j q => (v j q, 0),
    fun j => ((hvc j).prodMk continuous_const).continuousOn, fun q _ j => ⟨v j q, hvN q j, rfl⟩,
    fun q _ => (hli q).map' (LinearMap.inl ℝ W (Fin 0 → ℝ))
        (LinearMap.ker_eq_bot.2 LinearMap.inl_injective)⟩
  let o : LineOrientation Λ.det := ⟨_, ε.isLineOrientation rfl⟩
  have key := Λ.cont_eq o q₀ q₁
  have e : ∀ q [FiniteDimensional ℝ (N q)], o q = Module.Ray.map (maxPowEquiv (p1okEm (N q)))
      (rayOfNeZero ℝ (wedge (p1olV N v hvN q) (hn q))
        ((wedge_ne_zero_iff _).2 (p1olV_li N v hvN hli q))) := fun q _ => by
    have e1 : (ε.wedgeAt q : maxPow (Λ.L q)) =
        maxPowEquiv (p1okEm (N q)) (wedge (p1olV N v hvN q) (hn q)) :=
      (ε.wedgeAt_of_mem (mem_univ q)).trans
        (maxPowEquiv_wedge (p1okEm (N q)) (p1olV N v hvN q) (hn q)).symm
    exact (p1o3_ray_congr (M := maxPow (Λ.L q)) e1 _ _).trans (Module.Ray.map_apply _ _ _).symm
  rw [e q₀, e q₁] at key
  constructor
  · rintro rfl
    exact (Module.Ray.map (maxPowEquiv (p1okEm (N q₁)))).injective (h.symm.trans key)
  · rintro rfl
    exact (Module.Ray.map (maxPowEquiv (p1okEm (N q₀)))).injective
      ((Λ.contEquiv q₀ q₁).injective (h.trans key.symm))

end Lam

/-! ## 3. Rays of a frame of the kernel -/

section Rd

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
  (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i)

/-- **`o(T)` is the ray of the frame `v` of `i(ker T)`**, for `T ∈ C` onto. -/
def P1olRd {n : ℕ} (v : Fin n → V) (T : E →L[ℝ] F) : Prop :=
  ∃ (N : Submodule ℝ V) (_ : FiniteDimensional ℝ N) (w : Fin n → N) (hn : n = finrank ℝ N)
    (hw : LinearIndependent ℝ w), (∀ j, (w j : V) = v j) ∧ P1okRdG o i hi hn hw T

/-- `P1olRd` through any name `N` of the kernel. -/
theorem p1olRd_iff {n : ℕ} {v : Fin n → V} {T : E →L[ℝ] F} {N : Submodule ℝ V}
    [FiniteDimensional ℝ N] {w : Fin n → N} (hn : n = finrank ℝ N) (hw : LinearIndependent ℝ w)
    (hwv : ∀ j, (w j : V) = v j)
    (hN : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V) = N) :
    P1olRd o i hi v T ↔ P1okRdG o i hi hn hw T := by
  constructor
  · rintro ⟨N', _, w', hn', hw', hv', h⟩
    obtain rfl : N' = N := by
      obtain ⟨-, -, h1, -⟩ := id h
      exact h1.symm.trans hN
    obtain rfl : w' = w := funext fun j => Subtype.ext ((hv' j).trans (hwv j).symm)
    exact h
  · exact fun h => ⟨N, inferInstance, w, hn, hw, hwv, h⟩

/-- `P1olRd` for a frame `u` of `ker T` in `E`, read with the identity of `E`. -/
theorem p1olRd_iff_id {n : ℕ} {T : E →L[ℝ] F} (hTm : T ∈ C) (hTs : Surjective T) {u : Fin n → E}
    {N₀ : Submodule ℝ E} [FiniteDimensional ℝ N₀]
    (hN₀ : (LinearMap.ker (T : E →ₗ[ℝ] F)).map (ContinuousLinearMap.id ℝ E : E →ₗ[ℝ] E) = N₀)
    {w : Fin n → N₀} (hwu : ∀ j, (w j : E) = u j) (hn : n = finrank ℝ N₀)
    (hw : LinearIndependent ℝ w) :
    P1olRd o i hi (fun j => i (u j)) T ↔
      surjRay hTs (ContinuousLinearMap.id ℝ E) p1ok_id_inj hN₀ (o ⟨T, hTm⟩) =
        rayOfNeZero ℝ (wedge w hn) ((wedge_ne_zero_iff _).2 hw) := by
  let N : Submodule ℝ V := (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V)
  have h0 : N₀.map (i : E →ₗ[ℝ] V) = N := by rw [← hN₀, p1ok_map_id]
  let e : N₀ ≃ₗ[ℝ] N := (Submodule.equivMapOfInjective (i : E →ₗ[ℝ] V) hi N₀).trans
      (LinearEquiv.ofEq _ _ h0)
  have he : ∀ v, (e v : V) = i v := fun _ => rfl
  have : FiniteDimensional ℝ N := Module.Finite.equiv e
  have hn' : n = finrank ℝ N := hn.trans e.finrank_eq
  have hw' : LinearIndependent ℝ (fun j => e (w j)) := hw.map' e.toLinearMap e.ker
  rw [p1olRd_iff o i hi hn' hw' (fun j => (he (w j)).trans (congrArg i (hwu j))) rfl,
    p1okRdG_iff o i hi hn' hw' hTm hTs rfl]
  have h1 := p1ok_surjRay_id hTs i hi (N := N) rfl hN₀ e he (o ⟨T, hTm⟩)
  have hr : Module.Ray.map (maxPowEquiv e) (rayOfNeZero ℝ (wedge w hn)
      ((wedge_ne_zero_iff _).2 hw)) = rayOfNeZero ℝ (wedge (fun j => e (w j)) hn')
        ((wedge_ne_zero_iff _).2 hw') := by
    rw [Module.Ray.map_apply]
    exact p1o3_ray_congr (maxPowEquiv_wedge e _ hn) _ _
  constructor
  · intro h
    exact (Module.Ray.map (maxPowEquiv e)).injective (h1.symm.trans (h.trans hr.symm))
  · intro h
    exact h1.trans ((congrArg _ h).trans hr)

/-- **The ray of a moving frame `u` of kernels is kept along a segment** of operators in `C` which
are onto. -/
theorem p1ol_seg_iff {n : ℕ} (T : ℝ → E →L[ℝ] F) (hTc : ContinuousOn T (Icc 0 1))
    (hTC : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ C) (hTs : ∀ s ∈ Icc (0 : ℝ) 1, Surjective (T s))
    (u : Fin n → ℝ → E) (huc : ∀ j, ContinuousOn (u j) (Icc 0 1))
    (huk : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, T s (u j s) = 0)
    (hli : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun j => u j s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, n = finrank ℝ (LinearMap.ker (T s : E →ₗ[ℝ] F))) {s₀ s₁ : ℝ}
    (h₀ : s₀ ∈ Icc (0 : ℝ) 1) (h₁ : s₁ ∈ Icc (0 : ℝ) 1) :
    P1olRd o i hi (fun j => i (u j s₀)) (T s₀) ↔ P1olRd o i hi (fun j => i (u j s₁)) (T s₁) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let N : Icc (0 : ℝ) 1 → Submodule ℝ E := fun q => LinearMap.ker (T q : E →ₗ[ℝ] F)
  have hfd : ∀ q, FiniteDimensional ℝ (N q) := fun q => (hC _ (hTC q q.2)).finite_ker
  have hvc : ∀ j, Continuous fun q : Icc (0 : ℝ) 1 => u j q := fun j =>
    continuousOn_iff_continuous_domRestrict.1 (huc j)
  have hvN : ∀ (q : Icc (0 : ℝ) 1) j, u j q ∈ N q := fun q j => huk q q.2 j
  have hli' : ∀ q : Icc (0 : ℝ) 1, LinearIndependent ℝ fun j => u j q := fun q => hli q q.2
  have hn' : ∀ q : Icc (0 : ℝ) 1, n = finrank ℝ (N q) := fun q => hn q q.2
  let v : Fin n → Icc (0 : ℝ) 1 → E := fun j q => u j q
  let Λ := p1olLam N v hvc hvN hli' hn' hfd
  let φ : (Fin 0 → ℝ) →L[ℝ] F := 0
  have hφ : ∀ q : Icc (0 : ℝ) 1, Surjective ((T q).coprod φ) := fun q y => by
    obtain ⟨v, hv⟩ := hTs q q.2 y
    exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, hv, map_zero, add_zero]⟩
  have hL : ∀ q : Icc (0 : ℝ) 1, Λ.L q = LinearMap.ker
      (((T q).coprod φ : E × (Fin 0 → ℝ) →L[ℝ] F) : E × (Fin 0 → ℝ) →ₗ[ℝ] F) := fun q => by
    ext ⟨x, μ⟩
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 e
      change T q y + φ μ = 0
      rw [show φ μ = 0 from rfl, add_zero]
      exact hy
    · intro h
      have h' : T q x + φ μ = 0 := h
      rw [show φ μ = 0 from rfl, add_zero] at h'
      exact ⟨x, h', Prod.ext rfl (Subsingleton.elim _ _)⟩
  have key := isLineOrientation_stabRay o (fun q : Icc (0 : ℝ) 1 => T q)
    (continuousOn_iff_continuous_domRestrict.1 hTc) (fun q => hTC q q.2) (fun _ => φ)
    continuous_const hφ Λ hL
  let O : LineOrientation Λ.det := ⟨_, key⟩
  have hc := Λ.cont_eq O ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
  have hv : ∀ q : Icc (0 : ℝ) 1, O q = Module.Ray.map (maxPowEquiv (p1okEm (N q)))
      (surjRay (hTs q q.2) (ContinuousLinearMap.id ℝ E) p1ok_id_inj (p1ok_map_id (T q))
        (o ⟨T q, hTC q q.2⟩)) := fun q =>
    p1ok_stab_zero (hC _ (hTC q q.2)) (hTs q q.2) (hφ q) (N₀ := N q) (p1ok_map_id (T q))
      (L := Λ.L q) (p1okEm (N q)) (fun _ => rfl) (hL q) (o ⟨T q, hTC q q.2⟩)
  have hw := fun q : Icc (0 : ℝ) 1 => p1olRd_iff_id o i hi (hTC q q.2) (hTs q q.2)
    (u := fun j => u j q) (N₀ := N q) (p1ok_map_id (T q)) (w := p1olV N v hvN q) (fun _ => rfl)
    (hn' q) (p1olV_li N v hvN hli' q)
  refine (hw ⟨s₀, h₀⟩).trans (Iff.trans ?_ (hw ⟨s₁, h₁⟩).symm)
  exact p1olLam_cont_iff N v hvc hvN hli' hn' hfd ⟨s₀, h₀⟩ ⟨s₁, h₁⟩
    ((congrArg _ (hv ⟨s₀, h₀⟩)).symm.trans (hc.trans (hv ⟨s₁, h₁⟩)))

end Rd

/-! ## 4. The complex orientation read as a frame near a given operator -/

section Cx

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **At one complex linear operator `T` which is onto**, `o(T)` is the complex orientation exactly
when it is the ray of the real family of a complex basis of the kernel. -/
theorem p1olRd_cx {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) (i : E →L[ℝ] V) (hi : Injective i)
    {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v)
    (hJF : ∀ v, JF (JF v) = -v) {T : E →L[ℝ] F} (hTm : T ∈ C)
    (hS : ∀ v, T (JE v) = JF (T v)) (hTs : Surjective T) {n : ℕ}
    {c : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)}
    (hc : P1orcBasis (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hS) c) :
    P1olRd o i hi (fun k => i ((p1orcRe (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E))
      (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hS) c k : LinearMap.ker (T : E →ₗ[ℝ] F)) : E)) T ↔
      o ⟨T, hTm⟩ = p1ohDet hJE hJF (hC T hTm) hS := by
  have hfd : FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) := (hC T hTm).finite_ker
  let b := p1orcRe (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    (T : E →ₗ[ℝ] F) hS) c
  let N : Submodule ℝ V := (LinearMap.ker (T : E →ₗ[ℝ] F)).map (i : E →ₗ[ℝ] V)
  let e : LinearMap.ker (T : E →ₗ[ℝ] F) ≃ₗ[ℝ] N :=
    Submodule.equivMapOfInjective (i : E →ₗ[ℝ] V) hi _
  have : FiniteDimensional ℝ N := Module.Finite.equiv e
  have hb : LinearIndependent ℝ fun k => e (b k) := hc.li.map' e.toLinearMap e.ker
  have hn : n * 2 = finrank ℝ N := hc.card.trans e.finrank_eq
  refine ((p1olRd_iff o i hi (w := fun k => e (b k)) hn hb (fun _ => rfl) rfl).trans
    (p1okRdG_iff o i hi hn hb hTm hTs rfl)).trans ?_
  have h := p1ok_surjRay_det hJE hJF (hC T hTm) hS hTs i hi (N := N) rfl hc hb (fun _ => rfl) hn
  exact ⟨fun h' => (surjRay hTs i hi (N := N) rfl).injective (h'.trans h.symm),
    fun h' => (congrArg _ h').trans h⟩

/-- The kernel of `T : S → S'`, read in `E`, for `S = E`, `S' = F`. -/
theorem p1ol_ker_sub {S : Submodule ℝ E} (hS : ∀ v, v ∈ S) {S' : Submodule ℝ F} {T : S →L[ℝ] S'}
    {L : E →L[ℝ] F} (hT : ∀ v, (T v : F) = L v) :
    (LinearMap.ker (T : S →ₗ[ℝ] S')).map S.subtype = LinearMap.ker (L : E →ₗ[ℝ] F) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hT v).symm.trans (congrArg Subtype.val (show T v = 0 from hv))
  · intro hx
    exact ⟨⟨x, hS x⟩, Subtype.ext ((hT _).trans hx), rfl⟩

/-- **The complex orientation near a complex linear `L₀` which is onto.**  Let `b` be the real
family of a complex basis of `ker L₀`.  For `L` near `L₀` and `J` near `J₀`, with `L` complex linear
for `J`, an orientation is the complex one at `L` exactly when it is the ray of the frame
`p1olW P L b` of `ker L`.  The operators are read as operators `T` between the subspaces `S = E`,
`S' = F`. -/
theorem p1ol_cx_near {L₀ : E →L[ℝ] F} [FiniteDimensional ℝ (LinearMap.ker (L₀ : E →ₗ[ℝ] F))]
    {J₀ : E →L[ℝ] E} {I₀ : F →L[ℝ] F} (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (hcx : ∀ v, L₀ (J₀ v) = I₀ (L₀ v)) {P : E →L[ℝ] LinearMap.ker (L₀ : E →ₗ[ℝ] F)}
    (hP : ∀ x : LinearMap.ker (L₀ : E →ₗ[ℝ] F), P x = x) (hPi : (L₀.prod P).IsInvertible) :
    ∃ (m : ℕ) (b : Fin m → LinearMap.ker (L₀ : E →ₗ[ℝ] F)), LinearIndependent ℝ b ∧
      m = finrank ℝ (LinearMap.ker (L₀ : E →ₗ[ℝ] F)) ∧
      ∃ ε > 0, (∀ L ∈ ball L₀ ε, (L.prod P).IsInvertible) ∧
        ∀ L ∈ ball L₀ ε, ∀ J ∈ ball J₀ ε, ∀ (S : Submodule ℝ E) (S' : Submodule ℝ F)
          [CompleteSpace S] [CompleteSpace S'] (hS : ∀ v, v ∈ S) (T : S →L[ℝ] S')
          (hTL : ∀ v, (T v : F) = L v) (hTs : Surjective T) (JT : S →L[ℝ] S)
          (hJT : ∀ v, (JT v : E) = J v) (JK : S' →L[ℝ] S') (hJ : ∀ v, JT (JT v) = -v)
          (hI : ∀ v, JK (JK v) = -v) (h : ∀ v, T (JT v) = JK (T v)) (C : Set (S →L[ℝ] S'))
          (hC : ∀ T ∈ C, T.IsFredholm) (o : LineOrientation (DetOn C hC)) (hTm : T ∈ C),
          P1olRd o S.subtypeL Subtype.val_injective (fun k => p1olW P L (b k)) T ↔
            o ⟨T, hTm⟩ = p1ohDet hJ hI (hC T hTm) h := by
  let K := LinearMap.ker (L₀ : E →ₗ[ℝ] F)
  let JK := p1orcKerJ (JE := (J₀ : E →ₗ[ℝ] E)) (JF := (I₀ : F →ₗ[ℝ] F)) (L₀ : E →ₗ[ℝ] F) hcx
  obtain ⟨n, c, hc⟩ := p1orc_exists_basis (p1orcKerJ_sq (JE := (J₀ : E →ₗ[ℝ] E))
    (JF := (I₀ : F →ₗ[ℝ] F)) (L₀ : E →ₗ[ℝ] F) hcx (p1ord_sq hJ₀))
  let b : Fin (n * 2) → K := p1orcRe JK c
  obtain ⟨η, hη, hηb⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := K)
    (ι := Fin (n * 2))) b hc.li
  -- the open conditions on `(L, J)`
  have h1 : ∀ᶠ q : (E →L[ℝ] F) × (E →L[ℝ] E) in 𝓝 (L₀, J₀), (q.1.prod P).IsInvertible :=
    (continuous_fst.continuousAt (x := (L₀, J₀))).preimage_mem_nhds
      ((p1ol_isOpen_inv (P := P)).mem_nhds (x := L₀) hPi)
  have h2 : ∀ᶠ q : (E →L[ℝ] F) × (E →L[ℝ] E) in 𝓝 (L₀, J₀), ∀ j,
      dist (P (q.2 (p1olW P q.1 (c j)))) (JK (c j)) < η := by
    refine Filter.eventually_all.2 fun j => ?_
    have hw : ContinuousAt (fun q : (E →L[ℝ] F) × (E →L[ℝ] E) => p1olW P q.1 (c j)) (L₀, J₀) :=
      ContinuousAt.comp (f := fun q : (E →L[ℝ] F) × (E →L[ℝ] E) => (q.1, c j)) (x := (L₀, J₀))
        (p1olW_continuousAt hPi (c j)) (continuous_fst.prodMk continuous_const).continuousAt
    have ht : ContinuousAt (fun q : (E →L[ℝ] F) × (E →L[ℝ] E) => P (q.2 (p1olW P q.1 (c j))))
        (L₀, J₀) := P.continuous.continuousAt.comp (continuousAt_snd.clm_apply hw)
    have hv : P (J₀ (p1olW P L₀ (c j))) = JK (c j) := by
      have e1 : p1olW P L₀ (c j) = (c j : E) := by
        conv_lhs => rw [← hP (c j)]
        exact p1olW_of_ker hPi (c j).2
      rw [e1]
      exact hP (JK (c j))
    have := Metric.tendsto_nhds.1 ht η hη
    simpa only [hv] using this
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hin : ∀ L ∈ ball L₀ ε, ∀ J ∈ ball J₀ ε, (L, J) ∈ ball (L₀, J₀) ε := fun L hL J hJ => by
    rw [← ball_prod_same]; exact ⟨hL, hJ⟩
  refine ⟨n * 2, b, hc.li, hc.card, ε, hε,
    fun L hL => (hall _ (hin L hL J₀ (mem_ball_self hε))).1, ?_⟩
  intro L hL J hJb S S' _ _ hS T hTL hTs JT hJT I hJ hI h C hC o hLC
  obtain ⟨hinv, hd⟩ := hall _ (hin L hL J hJb)
  have hmap := p1ol_ker_sub hS hTL
  have hfr : finrank ℝ (LinearMap.ker (T : S →ₗ[ℝ] S')) = finrank ℝ K :=
    ((Submodule.finrank_map_subtype_eq S _).symm.trans (by rw [hmap])).trans
      (p1ol_finrank_ker hinv)
  let u : K → S := fun k => ⟨p1olW P L k, hS _⟩
  have hu : ∀ k, T (u k) = 0 := fun k => Subtype.ext ((hTL _).trans (p1olW_ker hinv k))
  let c' : Fin n → LinearMap.ker (T : S →ₗ[ℝ] S') := fun j => ⟨u (c j), hu _⟩
  let JL := p1orcKerJ (JE := (JT : S →ₗ[ℝ] S)) (JF := (I : S' →ₗ[ℝ] S')) (T : S →ₗ[ℝ] S') h
  -- the segment of frames of `K`
  let d : Fin (n * 2) → K := fun k => if (finProdFinEquiv.symm k).2 = 0 then 0 else
    P (J (p1olW P L (c (finProdFinEquiv.symm k).1))) - JK (c (finProdFinEquiv.symm k).1)
  have hdn : ∀ k, ‖d k‖ < η := fun k => by
    by_cases hk : (finProdFinEquiv.symm k).2 = 0
    · simp only [d, hk, if_true, norm_zero]; exact hη
    · simp only [d, hk, if_false]; rw [← dist_eq_norm]; exact hd _
  let g : ℝ → Fin (n * 2) → K := fun t k => b k + t • d k
  have hgli : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (g t) := fun t ht => by
    refine hηb (mem_ball.2 ((dist_pi_lt_iff hη).2 fun k => ?_))
    rw [dist_eq_norm, show g t k - b k = t • d k from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (hdn k)
  have hg1 : ∀ k, p1olW P L (g 1 k) =
      ((p1orcRe JL c' k : LinearMap.ker (T : S →ₗ[ℝ] S')) : S) := fun k => by
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hb : b (finProdFinEquiv (j, a)) = (JK ^ (a : ℕ)) (c j) := p1orcRe_apply JK c j a
    rw [p1orcRe_apply]
    fin_cases a
    · have : g 1 (finProdFinEquiv (j, 0)) = c j := by
        change b _ + (1 : ℝ) • d _ = _
        have hd0 : d (finProdFinEquiv (j, 0)) = 0 := by
          simp only [d, Equiv.symm_apply_apply, if_true]
        rw [hd0, smul_zero, add_zero]
        exact hb
      exact congrArg (p1olW P L) this
    · have : g 1 (finProdFinEquiv (j, 1)) = P (J (p1olW P L (c j))) := by
        change b _ + (1 : ℝ) • d _ = _
        have hd1 : d (finProdFinEquiv (j, 1)) = P (J (p1olW P L (c j))) - JK (c j) := by
          simp only [d, Equiv.symm_apply_apply]
          exact if_neg one_ne_zero
        have hb1 : b (finProdFinEquiv (j, 1)) = JK (c j) := by
          refine hb.trans ?_
          simp
        rw [hd1, one_smul, hb1, add_sub_cancel]
      refine (congrArg (p1olW P L) this).trans ?_
      have hk : L (J (p1olW P L (c j))) = 0 := by
        have e1 := congrArg Subtype.val (h (u (c j)))
        rw [hu, map_zero, hTL, hJT] at e1
        exact e1
      refine (p1olW_of_ker hinv hk).trans ?_
      change _ = (((JL ^ 1) (c' j) : LinearMap.ker (T : S →ₗ[ℝ] S')) : S).1
      rw [pow_one]
      exact (hJT (u (c j))).symm
  have hci : P1orcBasis JL c' := by
    refine ⟨?_, hc.card.trans hfr.symm⟩
    refine LinearIndependent.of_comp
      (S.subtype ∘ₗ (LinearMap.ker (T : S →ₗ[ℝ] S')).subtype) ?_
    have h3 := p1olW_li hinv (hgli 1 (right_mem_Icc.2 zero_le_one))
    rw [show ⇑(S.subtype ∘ₗ (LinearMap.ker (T : S →ₗ[ℝ] S')).subtype) ∘ p1orcRe JL c' =
      fun k => p1olW P L (g 1 k) from (funext hg1).symm]
    exact h3
  have hWc : ∀ k, Continuous fun t : ℝ => p1olW P L (g t k) := fun k =>
    ((L.prod P).inverse.continuous).comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
  have key := p1ol_seg_iff o S.subtypeL Subtype.val_injective (fun _ => T) continuousOn_const
    (fun _ _ => hLC) (fun _ _ => hTs) (fun k t => u (g t k))
    (fun k => ((hWc k).subtype_mk _).continuousOn) (fun t _ k => hu _)
    (fun t ht => LinearIndependent.of_comp S.subtype (p1olW_li hinv (hgli t ht)))
    (fun _ _ => hc.card.trans hfr.symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hg0 : (fun k => S.subtypeL (u (g 0 k))) = fun k => p1olW P L (b k) := funext fun k => by
    change p1olW P L (b k + (0 : ℝ) • d k) = _
    rw [zero_smul, add_zero]
  rw [hg0] at key
  refine key.trans ?_
  have e2 : (fun k => S.subtypeL (u (g 1 k))) = fun k =>
      S.subtypeL ((p1orcRe JL c' k : LinearMap.ker (T : S →ₗ[ℝ] S')) : S) :=
    funext fun k => hg1 k
  rw [e2]
  exact p1olRd_cx o S.subtypeL Subtype.val_injective hJ hI hLC h hTs hci

end Cx

end GWMemoir
