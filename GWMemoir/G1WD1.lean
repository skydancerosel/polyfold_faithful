import Polyfold.Examples.Classical.DetSign
import Polyfold.Examples.Classical.SignedWeight

/-!
# The orientation of the kernel at two surjective operators with the same kernel

For an orientation `o` of `DET` over a convex set of operators between finite-dimensional spaces
(Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Springer 2021, §6.6) and a surjective
operator `S`, `o(S)` is an orientation of `ker S` (`surjRay`, 2021 pp. 701–702).

## What is formalized (namespace `GWMemoir`)

* `g1wCoordSurj`: the coordinate of `(a₁ ∧ … ∧ aₙ) ⊗ 1*`, for a basis `a` of `ker S`, in the chart
  of `DET(E, F)` with `P = 0`.
* **`g1w_surjRay_eq_iff`**: for `T₁ = Γ ∘ T₀`, both surjective, the orientations of the common
  kernel given by `o(T₀)` and `o(T₁)` agree iff `0 < det Γ`; `g1w_surjRay_eq_neg`: they are
  opposite if `det Γ < 0`.
* `g1w_det_pos_of_complex`: a real linear map of a complex vector space which is complex linear
  and bijective has positive determinant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Module Topology Function Bundle TensorProduct Polyfold

noncomputable section

namespace GWMemoir

open Polyfold.Examples.Classical

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The element `(a₁ ∧ … ∧ aₙ) ⊗ 1*` of `det S`, for `S` onto and a family `a` in `ker S`. -/
def g1wDetElt {S : E →L[ℝ] F} (hS : Surjective S) {n : ℕ}
    (a : Fin n → LinearMap.ker (S : E →ₗ[ℝ] F))
    (hn : n = finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F))) : fredholmDet S :=
  wedge a hn ⊗ₜ dualVec (emptyWedge _ (finrank_coker_of_surjective hS))

theorem detEquivOfSurjective_g1wDetElt {S : E →L[ℝ] F} (hS : Surjective S) {n : ℕ}
    (a : Fin n → LinearMap.ker (S : E →ₗ[ℝ] F))
    (hn : n = finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F))) :
    detEquivOfSurjective hS (g1wDetElt hS a hn) = wedge a hn := by
  rw [g1wDetElt, detEquivOfSurjective_tmul,
    dualVec_self finrank_maxPow (emptyWedge_ne_zero _ _), one_smul]

/-- The determinant of the classes of `T b` in the frame of `F / R(P)` of a chart. -/
def g1wDetT (c : LocalDetChart E F) {j : ℕ}
    (h2 : finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) = 0 + j) (b : Fin j → E)
    (T : E →L[ℝ] F) : ℝ :=
  ((Module.finBasis ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F))).reindex (finCongr h2)).det
    (fun i => Submodule.Quotient.mk (T (b (Fin.cast (zero_add j) i))))

/-- The determinant of a family of vectors of `E` in the frame of `ker(P T)` of a chart. -/
def g1wDetD (c : LocalDetChart E F) {k : ℕ} (h1 : finrank ℝ c.K = k) (v : Fin k → E) : ℝ :=
  ((Module.finBasis ℝ c.K).reindex (finCongr h1)).det (fun i => c.kerProj (v i))

set_option maxHeartbeats 1000000 in
-- the determinant line of a composition is unfolded several times
/-- **The coordinate of `(a₁ ∧ … ∧ aₙ) ⊗ 1*` in the chart with `P = 0`**: for vectors `b` which
complete `a` to a basis of `E`, it is `det(S b)⁻¹ · det(a, b)`, the determinants taken in the
constant frames of the chart (formula (91)). -/
theorem g1wCoordSurj (c : LocalDetChart E F) {S : FredholmOp E F} (hS' : ‖S.1 - c.T‖ < c.ε)
    (hP0 : c.P = 0) (hs : Surjective S.1) {n j : ℕ}
    (a : Fin n → LinearMap.ker (S.1 : E →ₗ[ℝ] F)) (ha : LinearIndependent ℝ a)
    (hn : n = finrank ℝ (LinearMap.ker (S.1 : E →ₗ[ℝ] F))) (b : Fin j → E)
    (hab : LinearIndependent ℝ (Fin.append (fun i => (a i : E)) b))
    (h1 : finrank ℝ c.K = n + j)
    (h2 : finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) = 0 + j) :
    c.coord S (g1wDetElt hs a hn) =
      (g1wDetT c h2 b S.1)⁻¹ * g1wDetD c h1 (Fin.append (fun i => (a i : E)) b) := by
  unfold g1wDetT g1wDetD
  refine (c.coord_apply hS' _).trans ?_
  have hP := c.isGoodLeftProj_of_lt S.1 hS'
  have := c.finiteDimensional_coker S.1 hS'
  have := c.finiteDimensional_ker S.1 hS'
  have hj : n + j = finrank ℝ (LinearMap.ker ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
    rw [← h1]; exact (c.kerEquiv S.1 hS').finrank_eq
  have hC : 0 + j = finrank ℝ (F ⧸ LinearMap.range ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
    rw [← h2]; exact (cokerCompEquiv hP).symm.finrank_eq
  have hbk : ∀ i, b i ∈ LinearMap.ker ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F) := fun i => by
    rw [hP0]; simp
  set b' : Fin j → LinearMap.ker ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F) := fun i => ⟨b i, hbk i⟩
  have hcoe : ∀ i, ((Fin.append (projSeqJ S.1 c.P ∘ a) b' i :
      LinearMap.ker ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F)) : E) =
        Fin.append (fun i => (a i : E)) b i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; rfl
    · rw [Fin.append_right, Fin.append_right]
  have hb' : LinearIndependent ℝ (Fin.append (projSeqJ S.1 c.P ∘ a) b') := by
    refine LinearIndependent.of_comp (LinearMap.ker
      ((c.P ∘L S.1 : E →L[ℝ] F) : E →ₗ[ℝ] F)).subtype ?_
    convert hab using 1
    exact funext hcoe
  have key := gammaProj_wedge_tmul S.2 hP (a := a) ha hn (d := Fin.elim0)
    linearIndependent_empty_type (finrank_coker_of_surjective hs).symm hb' hj
    (c := Fin.elim0) (fun i => i.elim0) hC
  rw [show g1wDetElt hs a hn = wedge a hn ⊗ₜ dualVec (wedge
        (Fin.elim0 : Fin 0 → F ⧸ LinearMap.range (S.1 : E →ₗ[ℝ] F))
        (finrank_coker_of_surjective hs).symm) from rfl, key]
  have hfr : wedge (c.kerFrame S.1 hS') (c.kerEquiv S.1 hS').finrank_eq ⊗ₜ
      dualVec (wedge (c.cokerFrame S.1 hS') (cokerCompEquiv hP).symm.finrank_eq) =
        c.frame S.1 hS' := rfl
  rw [c.wedge_eq_det_smul_wedge_kerFrame S.1 hS' _ hj h1,
    c.dualVec_wedge_eq_inv_det_smul S.1 hS' _ hC h2, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', hfr, LinearMap.map_smul, LinearMap.map_smul,
    dualVec_self (finrank_fredholmDet (hP.isFredholm_comp S.2)) (c.frame_ne_zero S.1 hS'),
    smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  · congr 2
    funext i
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    rw [Fin.append_right]
    change Submodule.Quotient.mk (S.1 (b i)) = _
    congr 3
    ext; simp
  · congr 1
    funext i
    rw [hcoe]

/-- For `T₁ = Γ ∘ T₀` the determinant of `T₁ b` is `det Γ` times the one of `T₀ b`. -/
theorem g1wDetT_comp (c : LocalDetChart E F) (h2 : finrank ℝ (F ⧸ LinearMap.range (c.P :
      F →ₗ[ℝ] F)) = 0 + finrank ℝ F) (b : Fin (finrank ℝ F) → E) (T₀ T₁ : E →L[ℝ] F)
    (Γ : F →ₗ[ℝ] F) (hΓ : ∀ v, T₁ v = Γ (T₀ v)) (hb : LinearIndependent ℝ fun i => T₀ (b i)) :
    g1wDetT c h2 b T₁ = LinearMap.det Γ * g1wDetT c h2 b T₀ := by
  have hli : LinearIndependent ℝ fun i : Fin (0 + finrank ℝ F) =>
      T₀ (b (Fin.cast (zero_add _) i)) := hb.comp _ (Fin.cast_injective _)
  have := basis_det_comp_endo ((Module.finBasis ℝ (F ⧸ LinearMap.range
    (c.P : F →ₗ[ℝ] F))).reindex (finCongr h2)) (LinearMap.range (c.P : F →ₗ[ℝ] F)).mkQ hli
    (by rw [Fintype.card_fin, zero_add]) (LinearMap.id : F →ₗ[ℝ] F) Γ
  refine Eq.trans ?_ this
  unfold g1wDetT
  congr 1
  funext i
  exact congrArg _ (hΓ _)

theorem g1wDetElt_ne_zero {S : E →L[ℝ] F} (hS : Surjective S) {n : ℕ}
    {a : Fin n → LinearMap.ker (S : E →ₗ[ℝ] F)} (ha : LinearIndependent ℝ a)
    (hn : n = finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F))) : g1wDetElt hS a hn ≠ 0 := fun h =>
  (wedge_ne_zero_iff hn).2 ha
    (by rw [← detEquivOfSurjective_g1wDetElt hS, h, LinearEquiv.map_zero])

/-- `surjRay` maps the ray of `(a₁ ∧ … ∧ aₙ) ⊗ 1*` to the ray of the wedge of the images. -/
theorem surjRay_g1wDetElt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : E →L[ℝ] F}
    (hS : Surjective S) (j : E →L[ℝ] V) (hj : Injective j) {N : Submodule ℝ V}
    (hN : (LinearMap.ker (S : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) [FiniteDimensional ℝ N]
    {n : ℕ} (hn : n = finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] F))) (hn' : n = finrank ℝ N)
    (ν : Basis (Fin n) ℝ N) (h0) :
    surjRay hS j hj hN (rayOfNeZero ℝ
        (g1wDetElt hS (fun i => (kerEquivOfMap S j hj hN).symm (ν i)) hn) h0) =
      rayOfNeZero ℝ (wedge ν hn') (wedge_basis_ne_zero' ν hn') := by
  rw [surjRay, Equiv.trans_apply, Module.Ray.map_apply, Module.Ray.map_apply]
  refine rayOfNeZero_congr ?_ _ _
  rw [detEquivOfSurjective_g1wDetElt, maxPowEquiv_wedge]
  congr 1
  funext i
  exact (kerEquivOfMap S j hj hN).apply_symm_apply (ν i)

/-- **An orientation at two operators, read in the chart with `P = 0`**: for `x₀ ∈ det T₀` and
`x₁ ∈ det T₁` not zero, `o(T₁)` is the ray of `x₁` iff (`o(T₀)` is the ray of `x₀` iff the
coordinates of `x₀` and `x₁` have the same sign). -/
theorem g1w_ray_eq_iff_coord {C : Set (E →L[ℝ] F)} (hconv : Convex ℝ C)
    (hC : ∀ T ∈ C, T.IsFredholm) (o : LineOrientation (DetOn C hC)) {T₀ T₁ : E →L[ℝ] F}
    (h₀ : T₀ ∈ C) (h₁ : T₁ ∈ C) {ε : ℝ} (hε : 0 < ε) (hU₁ : ‖T₁ - T₀‖ < ε)
    {x₀ : fredholmDet T₀} (hz₀ : x₀ ≠ 0) {x₁ : fredholmDet T₁} (hz₁ : x₁ ≠ 0) {k₀ k₁ : ℝ}
    (c₀ : (zeroChart (hC T₀ h₀) ε hε).coord ⟨T₀, hC T₀ h₀⟩ x₀ = k₀)
    (c₁ : (zeroChart (hC T₀ h₀) ε hε).coord ⟨T₁, hC T₁ h₁⟩ x₁ = k₁) :
    k₀ ≠ 0 ∧ k₁ ≠ 0 ∧ (o ⟨T₁, h₁⟩ = rayOfNeZero ℝ x₁ hz₁ ↔
      (o ⟨T₀, h₀⟩ = rayOfNeZero ℝ x₀ hz₀ ↔ 0 < k₀ * k₁)) := by
  classical
  set ch := zeroChart (hC T₀ h₀) ε hε with hch
  have hmem : ch.pretriv ∈ (detPrebundle E F).pretrivializationAtlas := ⟨ch, rfl⟩
  let e := (detPrebundle E F).trivializationOfMemPretrivializationAtlas hmem
  have : e.IsLinear ℝ := (detPrebundle E F).linear_trivializationOfMemPretrivializationAtlas hmem
  let e' := e.pullback (fredholmIncl hC)
  have hbase : ∀ T (hT : T ∈ C), ‖T - T₀‖ < ε → (⟨T, hT⟩ : C) ∈ e'.baseSet :=
    fun _ _ h => h
  let U : Set C := {T | ‖T.1 - T₀‖ < ε}
  have hU : IsPreconnected U := by
    have himg : Subtype.val '' U = C ∩ Metric.ball T₀ ε := by
      ext T
      simp only [U, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        mem_inter_iff, Metric.mem_ball, dist_eq_norm]
      tauto
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact (hconv.inter (convex_ball T₀ ε)).isPreconnected
  have hcont : ContinuousOn (fun T : C => decide (PosRay e' T (o T))) U := by
    rintro ⟨T, hTC⟩ hT
    have := o.2.eventually_posRay_iff e' (hbase T hTC hT)
    have hev : ∀ᶠ T' in 𝓝 (⟨T, hTC⟩ : C), decide (PosRay e' ⟨T, hTC⟩ (o ⟨T, hTC⟩)) =
        decide (PosRay e' T' (o T')) :=
      this.mono fun T' hT' => (decide_eq_decide.2 hT').symm
    exact (continuousAt_const.congr hev).continuousWithinAt
  have hU₀ : ‖T₀ - T₀‖ < ε := by rw [sub_self, norm_zero]; exact hε
  have hconst := decide_eq_decide.1 (hU.constant hcont (x := ⟨T₀, h₀⟩) (y := ⟨T₁, h₁⟩) hU₀ hU₁)
  have n₀ : k₀ ≠ 0 := fun h => coord_ne_zero e' (hbase T₀ h₀ hU₀) hz₀ (c₀.trans h)
  have n₁ : k₁ ≠ 0 := fun h => coord_ne_zero e' (hbase T₁ h₁ hU₁) hz₁ (c₁.trans h)
  have p₀ : PosRay e' ⟨T₀, h₀⟩ (rayOfNeZero ℝ x₀ hz₀) ↔ 0 < k₀ := by
    refine (posRay_ray_iff e' (hbase T₀ h₀ hU₀) hz₀).trans ?_
    rw [← c₀]
    rfl
  have p₁ : PosRay e' ⟨T₁, h₁⟩ (rayOfNeZero ℝ x₁ hz₁) ↔ 0 < k₁ := by
    refine (posRay_ray_iff e' (hbase T₁ h₁ hU₁) hz₁).trans ?_
    rw [← c₁]
    rfl
  have i₀ := (eq_iff_posRay_iff e' (hbase T₀ h₀ hU₀) (o ⟨T₀, h₀⟩) (rayOfNeZero ℝ x₀ hz₀)).trans
    (iff_congr Iff.rfl p₀)
  have i₁ := (eq_iff_posRay_iff e' (hbase T₁ h₁ hU₁) (o ⟨T₁, h₁⟩) (rayOfNeZero ℝ x₁ hz₁)).trans
    (iff_congr Iff.rfl p₁)
  refine ⟨n₀, n₁, ?_⟩
  have fin : ∀ X₀ X₁ K₀ K₁ : Prop, (X₀ ↔ X₁) →
      ((X₁ ↔ K₁) ↔ ((X₀ ↔ K₀) ↔ (K₀ ↔ K₁))) := by
    intro X₀ X₁ K₀ K₁ h
    by_cases h1 : X₁ <;> by_cases h2 : K₀ <;> by_cases h3 : K₁ <;> simp [h, h1, h2, h3]
  exact i₁.trans ((fin _ _ _ _ hconst).trans (iff_congr i₀.symm (mul_pos_iff_of_ne n₀ n₁).symm))

/-- Independent vectors `a` of `ker T₀` and vectors `b` with `T₀ b` independent are together
independent. -/
theorem g1w_linearIndependent_append {T₀ : E →L[ℝ] F} {n : ℕ}
    {a : Fin n → LinearMap.ker (T₀ : E →ₗ[ℝ] F)} (ha : LinearIndependent ℝ a)
    {b : Fin (finrank ℝ F) → E} (hb : LinearIndependent ℝ fun i => T₀ (b i)) :
    LinearIndependent ℝ (Fin.append (fun i => (a i : E)) b) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right] at hg
  have h2 : ∀ i, g (Fin.natAdd n i) = 0 := by
    have h := congrArg T₀ hg
    rw [map_add, map_sum, map_sum, map_zero] at h
    simp only [map_smul] at h
    have h0 : ∀ i, T₀ (a i : E) = 0 := fun i => (a i).2
    simp only [h0, smul_zero, Finset.sum_const_zero, zero_add] at h
    exact Fintype.linearIndependent_iff.1 hb _ h
  have h1 : ∀ i, g (Fin.castAdd _ i) = 0 := by
    simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at hg
    refine Fintype.linearIndependent_iff.1 ha _ (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact hg
  exact fun i => Fin.addCases h1 h2 i

/-- In a line, two rays agree iff they agree with a third one simultaneously. -/
theorem g1w_ray_eq_iff_of_iff {L : Type*} [AddCommGroup L] [Module ℝ L] (hd : finrank ℝ L = 1)
    {v : L} (hv : v ≠ 0) {r₀ r₁ : Module.Ray ℝ L} {Q : Prop}
    (h : r₁ = rayOfNeZero ℝ v hv ↔ (r₀ = rayOfNeZero ℝ v hv ↔ Q)) : r₁ = r₀ ↔ Q := by
  have hne' := Module.Ray.ne_neg_self (rayOfNeZero ℝ v hv)
  have hne := hne'.symm
  rcases ray_eq_or_eq_neg_of_finrank_eq_one hd hv r₁ with e₁ | e₁ <;>
    rcases ray_eq_or_eq_neg_of_finrank_eq_one hd hv r₀ with e₀ | e₀ <;> rw [e₀, e₁] at h ⊢ <;>
    simp only [hne, hne', true_iff, false_iff, not_not] at h ⊢ <;> exact h

theorem g1w_linearIndependent_equiv {N K : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup K]
    [Module ℝ K] {n : ℕ} (ν : Basis (Fin n) ℝ N) (κ : N ≃ₗ[ℝ] K) :
    LinearIndependent ℝ fun i => κ (ν i) :=
  ν.linearIndependent.map' (κ : N →ₗ[ℝ] K) κ.ker

/-- **The orientation of the kernel at two surjective operators with the same kernel**: for an
orientation `o` of `DET` over a convex set `C`, and `T₀, T₁ ∈ C` onto with `T₁ = Γ ∘ T₀`, the
orientations of the common kernel given by `o(T₀)` and `o(T₁)` agree iff `0 < det Γ`. -/
theorem g1w_surjRay_eq_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set (E →L[ℝ] F)} (hconv : Convex ℝ C)
    (hC : ∀ T ∈ C, T.IsFredholm) (o : LineOrientation (DetOn C hC)) {T₀ T₁ : E →L[ℝ] F}
    (h₀ : T₀ ∈ C) (h₁ : T₁ ∈ C) (hs₀ : Surjective T₀) (hs₁ : Surjective T₁)
    (Γ : F →ₗ[ℝ] F) (hΓ : ∀ v, T₁ v = Γ (T₀ v)) (j : E →L[ℝ] V) (hj : Injective j)
    {N : Submodule ℝ V} (hN₀ : (LinearMap.ker (T₀ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N)
    (hN₁ : (LinearMap.ker (T₁ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) :
    surjRay hs₁ j hj hN₁ (o ⟨T₁, h₁⟩) = surjRay hs₀ j hj hN₀ (o ⟨T₀, h₀⟩) ↔
      0 < LinearMap.det Γ := by
  have hNfin : FiniteDimensional ℝ N := (kerEquivOfMap T₀ j hj hN₀).finiteDimensional
  have hε : 0 < ‖T₁ - T₀‖ + 1 := by positivity
  have hU₁ : ‖T₁ - T₀‖ < ‖T₁ - T₀‖ + 1 := by linarith
  have hU₀ : ‖T₀ - T₀‖ < ‖T₁ - T₀‖ + 1 := by rw [sub_self, norm_zero]; exact hε
  generalize ‖T₁ - T₀‖ + 1 = ε at hε hU₁ hU₀
  -- a basis of `N`, its lifts to the two kernels, and a complement
  obtain ⟨n, hn⟩ : ∃ n, n = finrank ℝ N := ⟨_, rfl⟩
  let ν : Basis (Fin n) ℝ N := (Module.finBasis ℝ N).reindex (finCongr hn.symm)
  have ha₀ : LinearIndependent ℝ fun i => (kerEquivOfMap T₀ j hj hN₀).symm (ν i) :=
    g1w_linearIndependent_equiv ν (kerEquivOfMap T₀ j hj hN₀).symm
  have ha₁ : LinearIndependent ℝ fun i => (kerEquivOfMap T₁ j hj hN₁).symm (ν i) :=
    g1w_linearIndependent_equiv ν (kerEquivOfMap T₁ j hj hN₁).symm
  have ha : (fun i => ((kerEquivOfMap T₁ j hj hN₁).symm (ν i) : E)) =
      fun i => ((kerEquivOfMap T₀ j hj hN₀).symm (ν i) : E) := funext fun i => hj <| by
    have e₀ := congrArg Subtype.val ((kerEquivOfMap T₀ j hj hN₀).apply_symm_apply (ν i))
    have e₁ := congrArg Subtype.val ((kerEquivOfMap T₁ j hj hN₁).apply_symm_apply (ν i))
    exact e₁.trans e₀.symm
  have hn₀ : n = finrank ℝ (LinearMap.ker (T₀ : E →ₗ[ℝ] F)) :=
    hn.trans (kerEquivOfMap T₀ j hj hN₀).symm.finrank_eq
  have hn₁ : n = finrank ℝ (LinearMap.ker (T₁ : E →ₗ[ℝ] F)) :=
    hn.trans (kerEquivOfMap T₁ j hj hN₁).symm.finrank_eq
  choose b hb using fun i => hs₀ (Module.finBasis ℝ F i)
  have hbl : LinearIndependent ℝ fun i => T₀ (b i) := by
    simp only [hb]; exact (Module.finBasis ℝ F).linearIndependent
  have hab := g1w_linearIndependent_append ha₀ hbl
  have hab₁ : LinearIndependent ℝ
      (Fin.append (fun i => ((kerEquivOfMap T₁ j hj hN₁).symm (ν i) : E)) b) := by
    rw [ha]; exact hab
  have h1 : finrank ℝ (zeroChart (hC T₀ h₀) ε hε).K = n + finrank ℝ F := by
    change finrank ℝ (LinearMap.ker (((0 : F →L[ℝ] F) ∘L T₀ : E →L[ℝ] F) : E →ₗ[ℝ] F)) = _
    rw [ker_zero_comp_eq_top, finrank_top, ← (T₀ : E →ₗ[ℝ] F).finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 hs₀, finrank_top, ← hn₀, add_comm]
  have h2 : finrank ℝ (F ⧸ LinearMap.range ((zeroChart (hC T₀ h₀) ε hε).P : F →ₗ[ℝ] F)) =
      0 + finrank ℝ F := by
    change finrank ℝ (F ⧸ LinearMap.range ((0 : F →L[ℝ] F) : F →ₗ[ℝ] F)) = _
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero,
      (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, zero_add]
  have c₀ := g1wCoordSurj (zeroChart (hC T₀ h₀) ε hε) (S := ⟨T₀, hC T₀ h₀⟩) hU₀ rfl hs₀ _ ha₀ hn₀
    b hab h1 h2
  have c₁ := g1wCoordSurj (zeroChart (hC T₀ h₀) ε hε) (S := ⟨T₁, hC T₁ h₁⟩) hU₁ rfl hs₁ _ ha₁ hn₁
    b hab₁ h1 h2
  rw [ha] at c₁
  have ht := g1wDetT_comp (zeroChart (hC T₀ h₀) ε hε) h2 b T₀ T₁ Γ hΓ hbl
  have hz₀ := g1wDetElt_ne_zero hs₀ ha₀ hn₀
  have hz₁ := g1wDetElt_ne_zero hs₁ ha₁ hn₁
  obtain ⟨k₀0, k₁0, hkey⟩ := g1w_ray_eq_iff_coord hconv hC o h₀ h₁ hε hU₁ hz₀ hz₁ c₀ c₁
  dsimp only at k₀0 k₁0 hkey
  rw [ht] at hkey
  generalize g1wDetT (zeroChart (hC T₀ h₀) ε hε) h2 b T₀ = t₀ at k₀0 hkey
  generalize g1wDetD (zeroChart (hC T₀ h₀) ε hε) h1 _ = D at k₀0 hkey
  have e2 : 0 < (t₀⁻¹ * D) * ((LinearMap.det Γ * t₀)⁻¹ * D) ↔ 0 < LinearMap.det Γ := by
    rw [show t₀⁻¹ * D * ((LinearMap.det Γ * t₀)⁻¹ * D) =
      (t₀⁻¹ * D) ^ 2 * (LinearMap.det Γ)⁻¹ by rw [mul_inv]; ring,
      mul_pos_iff_of_pos_left (by positivity), inv_pos]
  rw [e2] at hkey
  -- the reading of the rays of `det Tᵢ` in `Λ^max N`
  have q₀ : surjRay hs₀ j hj hN₀ (o ⟨T₀, h₀⟩) = rayOfNeZero ℝ (wedge ν hn)
      (wedge_basis_ne_zero' ν hn) ↔ o ⟨T₀, h₀⟩ = rayOfNeZero ℝ _ hz₀ := by
    rw [← surjRay_g1wDetElt hs₀ j hj hN₀ hn₀ hn ν hz₀]
    exact (surjRay hs₀ j hj hN₀).apply_eq_iff_eq
  have q₁ : surjRay hs₁ j hj hN₁ (o ⟨T₁, h₁⟩) = rayOfNeZero ℝ (wedge ν hn)
      (wedge_basis_ne_zero' ν hn) ↔ o ⟨T₁, h₁⟩ = rayOfNeZero ℝ _ hz₁ := by
    rw [← surjRay_g1wDetElt hs₁ j hj hN₁ hn₁ hn ν hz₁]
    exact (surjRay hs₁ j hj hN₁).apply_eq_iff_eq
  exact g1w_ray_eq_iff_of_iff finrank_maxPow (wedge_basis_ne_zero' ν hn)
    (q₁.trans (hkey.trans (iff_congr q₀.symm Iff.rfl)))

/-- For `det Γ < 0` the two orientations of the common kernel are opposite. -/
theorem g1w_surjRay_eq_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set (E →L[ℝ] F)} (hconv : Convex ℝ C)
    (hC : ∀ T ∈ C, T.IsFredholm) (o : LineOrientation (DetOn C hC)) {T₀ T₁ : E →L[ℝ] F}
    (h₀ : T₀ ∈ C) (h₁ : T₁ ∈ C) (hs₀ : Surjective T₀) (hs₁ : Surjective T₁)
    (Γ : F →ₗ[ℝ] F) (hΓ : ∀ v, T₁ v = Γ (T₀ v)) (j : E →L[ℝ] V) (hj : Injective j)
    {N : Submodule ℝ V} (hN₀ : (LinearMap.ker (T₀ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N)
    (hN₁ : (LinearMap.ker (T₁ : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N)
    (hdet : LinearMap.det Γ < 0) :
    surjRay hs₁ j hj hN₁ (o ⟨T₁, h₁⟩) = -surjRay hs₀ j hj hN₀ (o ⟨T₀, h₀⟩) := by
  have hNfin : FiniteDimensional ℝ N := (kerEquivOfMap T₀ j hj hN₀).finiteDimensional
  have h := (g1w_surjRay_eq_iff hconv hC o h₀ h₁ hs₀ hs₁ Γ hΓ j hj hN₀ hN₁).not.2 hdet.not_gt
  have hd : finrank ℝ (maxPow N) = 1 := finrank_maxPow
  have hw := wedge_basis_ne_zero' (Module.finBasis ℝ N) rfl
  generalize surjRay hs₁ j hj hN₁ (o ⟨T₁, h₁⟩) = r₁ at h ⊢
  generalize surjRay hs₀ j hj hN₀ (o ⟨T₀, h₀⟩) = r₀ at h ⊢
  rcases ray_eq_or_eq_neg_of_finrank_eq_one hd hw r₁ with e₁ | e₁ <;>
    rcases ray_eq_or_eq_neg_of_finrank_eq_one hd hw r₀ with e₀ | e₀ <;>
    simp_all

end Abstract

/-! ### Complex linear maps have positive determinant -/

/-- **A bijective complex linear endomorphism has positive real determinant**: it is
`|det_ℂ C|²`. -/
theorem g1w_det_pos_of_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : V →ₗ[ℂ] V) (hC : Bijective C) : 0 < LinearMap.det (C.restrictScalars ℝ) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  refine Complex.normSq_pos.2 fun h => ?_
  exact ((LinearEquiv.ofBijective C hC).isUnit_det').ne_zero h

end GWMemoir
