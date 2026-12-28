import SFT.Orientation.FourOperators
import SFT.Orientation.FillLift

/-!
# Frames of the kernels of four operators with a common part, for all dimensions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.4.

The operators `S`, `S₁`, `S₂`, `S₀` belong to `b₁ ⊔ c ⊔ b₂`, `b₁ ⊔ c`, `c ⊔ b₂` and `c`. They are onto, and `ker S` is the fibre product of `ker S₁` and `ker S₂` over `ker S₀`. The kernels can have any dimensions: `ker S₀` has a frame of length `m`, and `ker S₁`, `ker S₂` have in addition `p` and `q` vectors which are `0` on `c`.

* `IsTri.exists_correction`: for `L (x, y) = (L₀ x, P x + D y)` with `D` onto, a compact `M` with `D M = P` and given values on a frame of `ker L₀`.
* **`IsTri.glue_sumRay_frames`**: the sum of the frames of `ker L₀` and of `ker D` is the frame of `ker L` of the lifts of the first one, followed by the second one.
* **`kerOr_exchange`**: the exchange of the last two parts of a frame has the sign `(-1)^{pq}`.
* `even_of_common_frames`, **`even_of_split_frames`**: the product rule for the signs of the frames of the four kernels. If the kernels have the same dimension, this is `even_of_split`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Polyfold Topology Filter Function SFT.Fredholm

noncomputable section

namespace SFT.Orientation

section Wedge

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem wedge_exchange {m p q : ℕ} (a : Fin m → M) (c : Fin p → M) (b : Fin q → M) (h1 : m + p + q = finrank ℝ M) (h2 : m + q + p = finrank ℝ M) :
    Polyfold.wedge (Fin.append (Fin.append a c) b) h1 = (-1 : ℝ) ^ (p * q) • Polyfold.wedge (Fin.append (Fin.append a b) c) h2 := by
  apply Subtype.ext
  simp only [coe_wedge, SetLike.val_smul]
  rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, mul_assoc, mul_assoc, Polyfold.ιMulti_mul_comm c b, mul_smul_comm]

end Wedge

variable {E F Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- **The exchange of the last two parts of a frame** of the kernel. -/
theorem kerOr_exchange {T : FredholmOp E F} (hs : Surjective T.1) {m p q : ℕ} {a : Fin m → Ker T} {c : Fin p → Ker T} {b : Fin q → Ker T} (h1 : LinearIndependent ℝ (Fin.append (Fin.append a c) b)) (n1 : m + p + q = finrank ℝ (Ker T))
    (h2 : LinearIndependent ℝ (Fin.append (Fin.append a b) c)) (n2 : m + q + p = finrank ℝ (Ker T)) : kerOr hs h1 n1 = sgn (p * q) (kerOr hs h2 n2) := by
  have hz : LinearIndependent ℝ (Fin.elim0 : Fin 0 → Coker T) := linearIndependent_empty_type
  have n0 := vec_ne_zero_of h2 n2 hz (coker_of_surjective hs)
  have e : vec T (Fin.append (Fin.append a c) b) n1 Fin.elim0 (coker_of_surjective hs) = (-1 : ℝ) ^ (p * q) • vec T (Fin.append (Fin.append a b) c) n2 Fin.elim0 (coker_of_surjective hs) :=
    (congrArg (fun x => (show DetFiber T from (x ⊗ₜ dualVec (Polyfold.wedge (Fin.elim0 : Fin 0 → Coker T) (coker_of_surjective hs)) : fredholmDet T.1))) (wedge_exchange a c b n1 n2)).trans (TensorProduct.smul_tmul' _ _ _).symm
  exact (ray_congr e _ (smul_ne_zero (negOne_pow_ne _) n0)).trans (ray_sign_smul _ n0 _)

section One

variable {L₀ : FredholmOp E F} {P : E →L[ℝ] H} {D : FredholmOp Y H} {L : FredholmOp (E × Y) (F × H)}

/-- The second part is onto, if every element of `ker L₀` has a lift. -/
theorem IsTri.surjective_snd (h : IsTri L₀ P D L) (hs : Surjective L.1) (ho : ∀ x, L₀.1 x = 0 → ∃ v : Ker L, v.1.1 = x) : Surjective D.1 := fun z => by
  obtain ⟨⟨x, y⟩, hxy⟩ := hs (0, z)
  rw [h.eq] at hxy
  obtain ⟨v, rfl⟩ := ho x (congrArg Prod.fst hxy)
  have h1 : L.1 (v.1.1, v.1.2) = 0 := v.2
  rw [h.eq] at h1
  have h2 : P v.1.1 + D.1 v.1.2 = 0 := congrArg Prod.snd h1
  have h3 : P v.1.1 + D.1 y = z := congrArg Prod.snd hxy
  exact ⟨y - v.1.2, by rw [map_sub, ← h3, ← add_sub_add_left_eq_sub _ _ (P v.1.1), h2, sub_zero]⟩

/-- `(0, y) ∈ ker L` if and only if `y ∈ ker D`. -/
theorem IsTri.inr_mem (h : IsTri L₀ P D L) (y : Y) : L.1 (0, y) = 0 ↔ D.1 y = 0 := by
  rw [h.eq, map_zero, map_zero, zero_add]
  exact ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩

/-- `dim ker L = dim ker L₀ + dim ker D`, if every element of `ker L₀` has a lift. -/
theorem IsTri.finrank_ker (h : IsTri L₀ P D L) (ho : ∀ x, L₀.1 x = 0 → ∃ v : Ker L, v.1.1 = x) : finrank ℝ (Ker L₀) + finrank ℝ (Ker D) = finrank ℝ (Ker L) := by
  let φ : Ker L →ₗ[ℝ] Ker L₀ := { toFun := fun x => ⟨x.1.1, h.fst_mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hφ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun x => by
    obtain ⟨v, hv⟩ := ho x.1 x.2
    exact ⟨v, Subtype.ext hv⟩
  have h0 : ∀ x : LinearMap.ker φ, x.1.1.1 = 0 := fun x => congrArg Subtype.val (LinearMap.mem_ker.1 x.2)
  let ψ : LinearMap.ker φ ≃ₗ[ℝ] Ker D :=
    { toFun := fun x => ⟨x.1.1.2, (h.inr_mem _).1 (by
        have h1 : L.1 (x.1.1.1, x.1.1.2) = 0 := x.1.2
        rwa [h0 x] at h1)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨(0, y.1), (h.inr_mem _).2 y.2⟩, LinearMap.mem_ker.2 (Subtype.ext rfl)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext (h0 x).symm rfl))
      right_inv := fun _ => rfl }
  have e := LinearMap.finrank_range_add_finrank_ker φ
  rwa [hφ, finrank_top, ψ.finrank_eq] at e

set_option maxHeartbeats 1000000 in
/-- **A compact correction**: `D M = P`, and `M` has given values on a frame of `ker L₀`. -/
theorem IsTri.exists_correction (h : IsTri L₀ P D L) (hD : Surjective D.1) {n : ℕ} {a : Fin n → Ker L₀} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L₀)) {w : Fin n → Y} (hw : ∀ i, D.1 (w i) = P (a i).1) :
    ∃ M : E →L[ℝ] Y, IsCompactOperator M ∧ (∀ x, D.1 (M x) = P x) ∧ ∀ i, M (a i).1 = w i := by
  -- a right inverse of `D`
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (Ker D)
  let e : Y ≃L[ℝ] H × Ker D := ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl D.1 π (LinearMap.range_eq_top.2 hD) (LinearMap.range_eq_top.2 fun y => ⟨y, hπ y⟩) (LinearMap.isCompl_of_proj hπ)
  let R : H →L[ℝ] Y := (e.symm : (H × Ker D) →L[ℝ] Y) ∘L .inl ℝ H (Ker D)
  have hR : ∀ z, D.1 (R z) = z := fun z => congrArg Prod.fst (e.apply_symm_apply (z, 0))
  -- the frame
  let B : Basis (Fin n) ℝ (Ker L₀) := basisOfLinearIndependentOfCardEqFinrank' a ha ((Fintype.card_fin n).trans hn)
  have hB : ∀ i, B i = a i := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' a ha _) i
  obtain ⟨π₀, hπ₀⟩ := Submodule.ClosedComplemented.of_finiteDimensional (Ker L₀)
  let κ₀ : Ker L₀ →ₗ[ℝ] Y := B.constr ℝ fun i => w i - R (P (a i).1)
  have hκ₀ : ∀ i, κ₀ (a i) = w i - R (P (a i).1) := fun i => (congrArg κ₀ (hB i).symm).trans (B.constr_basis ℝ _ i)
  let κ : E →L[ℝ] Y := LinearMap.toContinuousLinearMap κ₀ ∘L π₀
  have hκ : ∀ x, D.1 (κ x) = 0 := fun x => by
    have h1 : (D.1 : Y →ₗ[ℝ] H) ∘ₗ κ₀ = 0 := B.ext fun i => by
      change D.1 (κ₀ (B i)) = 0
      rw [hB, hκ₀, map_sub, hw, hR, sub_self]
    exact LinearMap.congr_fun h1 (π₀ x)
  have hfin : FiniteDimensional ℝ (LinearMap.range (κ : E →ₗ[ℝ] Y)) := by
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range κ₀) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨π₀ x, rfl⟩
  refine ⟨R ∘L P + κ, (h.compact.clm_comp R).add (isCompactOperator_of_finiteRank κ), fun x => ?_, fun i => ?_⟩
  · change D.1 (R (P x) + κ x) = P x
    rw [map_add, hR, hκ, add_zero]
  · change R (P (a i).1) + κ₀ (π₀ (a i).1) = w i
    rw [hπ₀, hκ₀, add_sub_cancel]

variable (hs₀ : Surjective L₀.1) (hD : Surjective D.1)

set_option maxHeartbeats 2000000 in
/-- **The frame of the kernel of a triangular operator**: the lifts of a frame of `ker L₀`, followed by a frame of `ker D`. -/
theorem IsTri.glue_sumRay_frames (h : IsTri L₀ P D L) (hs : Surjective L.1) {n n' : ℕ} {a : Fin n → Ker L₀} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L₀)) {d : Fin n' → Ker D} (hd : LinearIndependent ℝ d) (hn' : n' = finrank ℝ (Ker D))
    {b : Fin (n + n') → Ker L} (hb : LinearIndependent ℝ b) (hm : n + n' = finrank ℝ (Ker L)) (e : ∀ i, (b (Fin.castAdd n' i)).1.1 = (a i).1) (e' : ∀ i, (b (Fin.natAdd n i)).1 = (0, (d i).1)) :
    glue h.near (sumRay (kerOr hs₀ ha hn) (kerOr hD hd hn')) = kerOr hs hb hm := by
  have hw : ∀ i, D.1 (-(b (Fin.castAdd n' i)).1.2) = P (a i).1 := fun i => by
    have h2 : L.1 ((b (Fin.castAdd n' i)).1.1, (b (Fin.castAdd n' i)).1.2) = 0 := (b _).2
    rw [h.eq, e] at h2
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left (congrArg Prod.snd h2)
  obtain ⟨M, hMc, hMD, hMa⟩ := h.exists_correction hD ha hn hw
  let N : (E × Y) →L[ℝ] (E × Y) := .inr ℝ E Y ∘L M ∘L .fst ℝ E Y
  have hN : ∀ q, N (N q) = 0 := fun q => by
    change (0, M 0) = (0 : E × Y)
    rw [map_zero]; rfl
  have hc : IsCompactOperator N := (hMc.comp_clm (.fst ℝ E Y)).clm_comp (.inr ℝ E Y)
  have hU : ∀ v, (prodOp L₀ D).1 (unip N hN v) = ContinuousLinearEquiv.refl ℝ (F × H) (L.1 v) := fun v => by
    change (L₀.1 (v.1 + 0), D.1 (v.2 + M v.1)) = L.1 (v.1, v.2)
    rw [h.eq, add_zero, map_add, hMD, add_comm]
  have hp : Surjective (prodOp L₀ D).1 := surjective_sum hs₀ hD
  -- the frame `(a, 0), (0, d)`
  let b₀ : Fin (n + n') → Ker (prodOp L₀ D) := fun i => conjKerEquiv (unip N hN) (ContinuousLinearEquiv.refl ℝ (F × H)) hU (b i)
  have hb₀ : LinearIndependent ℝ b₀ := hb.map' (conjKerEquiv (unip N hN) (ContinuousLinearEquiv.refl ℝ (F × H)) hU).toLinearMap (LinearEquiv.ker _)
  have hm₀ : n + n' = finrank ℝ (Ker (prodOp L₀ D)) := hm.trans (conjKerEquiv _ _ hU).finrank_eq
  have h1 := conjOr_kerOr (unip N hN) (ContinuousLinearEquiv.refl ℝ (F × H)) hU hs hp hb hm hb₀ hm₀ fun i => rfl
  rw [sumRay_kerOr hs₀ hD ha hn hd hn' hb₀ hm₀ (fun i => ?_) (fun i => ?_), ← h1, ← glue_eq_conjOr (near_of_eq hU)]
  · -- the composition is unipotent
    obtain ⟨k, hk⟩ := exists_glue_unip L hN hc
    refine glue_injective (near_of_eq hU) ?_
    rw [glue_glue _ (near_of_eq hU) (h.near.trans (near_of_eq hU))]
    obtain ⟨k', hk'⟩ := exists_glue_unip (prodOp L₀ D) hN hc
    exact (glue_congr _ k' (fun _ => rfl) (fun _ => rfl) _).trans (hk' _)
  · change ((b (Fin.castAdd n' i)).1.1 + 0, (b (Fin.castAdd n' i)).1.2 + M (b (Fin.castAdd n' i)).1.1) = ((a i).1, 0)
    rw [add_zero, e, hMa, add_neg_cancel]
  · change ((b (Fin.natAdd n i)).1.1 + 0, (b (Fin.natAdd n i)).1.2 + M (b (Fin.natAdd n i)).1.1) = (0, (d i).1)
    rw [e', add_zero, map_zero, add_zero]

/-- The lifts of a frame of `ker L₀` give lifts of all elements. -/
theorem IsTri.exists_lift (h : IsTri L₀ P D L) {n : ℕ} {a : Fin n → Ker L₀} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L₀)) {b : Fin n → Ker L} (e : ∀ i, (b i).1.1 = (a i).1) (x : E) (hx : L₀.1 x = 0) : ∃ v : Ker L, v.1.1 = x := by
  let φ : Ker L →ₗ[ℝ] Ker L₀ := { toFun := fun x => ⟨x.1.1, h.fst_mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hφ : Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ha.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hn), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, Subtype.ext (e i)⟩
  obtain ⟨v, hv⟩ := hφ ⟨x, hx⟩
  exact ⟨v, congrArg Subtype.val hv⟩

/-- **The frame of `ker D`** from the vectors of a frame of `ker L` with first component `0`. -/
theorem IsTri.exists_frame_snd (h : IsTri L₀ P D L) {n n' : ℕ} {a : Fin n → Ker L₀} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L₀)) {b : Fin (n + n') → Ker L} (hb : LinearIndependent ℝ b) (hm : n + n' = finrank ℝ (Ker L))
    (e : ∀ i, (b (Fin.castAdd n' i)).1.1 = (a i).1) (e' : ∀ i, (b (Fin.natAdd n i)).1.1 = 0) : ∃ d : Fin n' → Ker D, LinearIndependent ℝ d ∧ n' = finrank ℝ (Ker D) ∧ ∀ i, (b (Fin.natAdd n i)).1 = (0, (d i).1) := by
  have h1 : ∀ i, (b (Fin.natAdd n i)).1 = (0, (b (Fin.natAdd n i)).1.2) := fun i => Prod.ext (e' i) rfl
  refine ⟨fun i => ⟨(b (Fin.natAdd n i)).1.2, (h.inr_mem _).1 ((congrArg L.1 (h1 i)).symm.trans (b _).2)⟩, ?_, ?_, h1⟩
  · refine LinearIndependent.of_comp ((LinearMap.inr ℝ E Y).comp (Ker D).subtype) ?_
    have h2 := (hb.map' (Ker L).subtype (Submodule.ker_subtype _)).comp (Fin.natAdd n) (Fin.natAdd_injective n' n)
    have h3 : ((Ker L).subtype ∘ b) ∘ Fin.natAdd n = fun i => ((0 : E), (b (Fin.natAdd n i)).1.2) := funext h1
    rw [h3] at h2
    exact h2
  · have h2 := h.finrank_ker (h.exists_lift ha hn e)
    omega

end One

/-! ## 2. Four operators -/

section Common

variable {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  {L₁ : FredholmOp E₁ F₁} {P₁ : E₁ →L[ℝ] H} {L : FredholmOp (E₁ × Y) (F₁ × H)} {L₀ : FredholmOp E F} {P₀ : E →L[ℝ] H} {L₂ : FredholmOp (E × Y) (F × H)} {D : FredholmOp Y H}

set_option maxHeartbeats 2000000 in
/-- **The product rule for the signs**, for all dimensions. `L` at `x₁ ⊔ y`, `L₁` at `x₁`, `L₂` at `x₀ ⊔ y`, `L₀` at `x₀`; the second part `D` with its orientation `q` is the same for `L` and `L₂`. The frames of `ker L` and `ker L₂` end with the same vectors of `ker D`. -/
theorem even_of_common_frames (h : IsTri L₁ P₁ D L) (h' : IsTri L₀ P₀ D L₂) (hs : Surjective L.1) (hs₁ : Surjective L₁.1) (hs₂ : Surjective L₂.1) (hs₀ : Surjective L₀.1) {n m l : ℕ}
    {a : Fin (n + l) → Ker L} (ha : LinearIndependent ℝ a) (hn : n + l = finrank ℝ (Ker L)) {a₁ : Fin n → Ker L₁} (ha₁ : LinearIndependent ℝ a₁) (hn₁ : n = finrank ℝ (Ker L₁)) {a₂ : Fin (m + l) → Ker L₂} (ha₂ : LinearIndependent ℝ a₂) (hn₂ : m + l = finrank ℝ (Ker L₂))
    {a₀ : Fin m → Ker L₀} (ha₀ : LinearIndependent ℝ a₀) (hn₀ : m = finrank ℝ (Ker L₀)) (e : ∀ i, (a (Fin.castAdd l i)).1.1 = (a₁ i).1) (e' : ∀ i, (a₂ (Fin.castAdd l i)).1.1 = (a₀ i).1) (z : ∀ i, (a (Fin.natAdd n i)).1.1 = 0) (z' : ∀ i, (a₂ (Fin.natAdd m i)).1.1 = 0)
    (ez : ∀ i, (a₂ (Fin.natAdd m i)).1.2 = (a (Fin.natAdd n i)).1.2)
    {o : Or L} {o₁ : Or L₁} {o₂ : Or L₂} {o₀ : Or L₀} {q : Or D} {j j₁ j₂ j₀ s s' : ℕ} (ho : o = sgn j (kerOr hs ha hn)) (ho₁ : o₁ = sgn j₁ (kerOr hs₁ ha₁ hn₁)) (ho₂ : o₂ = sgn j₂ (kerOr hs₂ ha₂ hn₂)) (ho₀ : o₀ = sgn j₀ (kerOr hs₀ ha₀ hn₀))
    (g : glue h.near (sumRay o₁ q) = sgn s o) (g' : glue h'.near (sumRay o₀ q) = sgn s' o₂) : Even ((j + s) + (j₁ + (j₂ + s') + j₀)) := by
  obtain ⟨d, hd, hl, ed⟩ := h.exists_frame_snd ha₁ hn₁ ha hn e z
  have ed' : ∀ i, (a₂ (Fin.natAdd m i)).1 = (0, (d i).1) := fun i => Prod.ext (z' i) ((ez i).trans (congrArg Prod.snd (ed i)))
  have hD : Surjective D.1 := h.surjective_snd hs (h.exists_lift ha₁ hn₁ e)
  obtain ⟨k, hk⟩ : ∃ k, q = sgn k (kerOr hD hd hl) := (eq_or_eq_sgn (kerOr hD hd hl) q).elim (fun e => ⟨0, e.trans (sgn_of_even Even.zero _).symm⟩) fun e => ⟨1, e⟩
  subst hk ho₁ ho₀ ho ho₂
  rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, glue_sgn, h.glue_sumRay_frames hs₁ hD hs ha₁ hn₁ hd hl ha hn e ed, sgn_sgn] at g
  rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, glue_sgn, h'.glue_sumRay_frames hs₀ hD hs₂ ha₀ hn₀ hd hl ha₂ hn₂ e' ed', sgn_sgn] at g'
  have h1 := even_of_sgn_eq g
  have h2 := even_of_sgn_eq g'
  rw [Nat.even_add] at *
  simp only [Nat.even_add] at *
  tauto

end Common

section Four

variable {E K E₁ K₁ Z₁ G₁ Y H E₂ K₂ E₀ K₀ Z₀ G₀ Y' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [CompleteSpace K₂] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [CompleteSpace K₀]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [CompleteSpace Z₀] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
  {S : FredholmOp E K} {r : Or S} {S₁ : FredholmOp E₁ K₁} {r₁ : Or S₁} {T₁ : FredholmOp Z₁ G₁} {Q : FredholmOp Y H} {q : Or Q} {A : E ≃L[ℝ] Z₁ × Y} {Γ : K ≃L[ℝ] G₁ × H} {a₁ : E₁ ≃L[ℝ] Z₁} {g₁ : K₁ ≃L[ℝ] G₁} {s : ℕ}
  {S₂ : FredholmOp E₂ K₂} {r₂ : Or S₂} {S₀ : FredholmOp E₀ K₀} {r₀ : Or S₀} {T₀ : FredholmOp Z₀ G₀} {Q' : FredholmOp Y' H'} {q' : Or Q'} {A₂ : E₂ ≃L[ℝ] Z₀ × Y'} {Γ₂ : K₂ ≃L[ℝ] G₀ × H'} {a₀ : E₀ ≃L[ℝ] Z₀} {g₀ : K₀ ≃L[ℝ] G₀} {s' : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The product rule for the signs of the frames**, for all dimensions. The operators `S`, `S₁`, `S₂`, `S₀` are onto, and the second parts of `S` and `S₂` are the same. The first `n` vectors of the frame of `ker S` lift the frame of `ker S₁`, the last `l` vectors are `0` on the first part; the same for `S₂` and `S₀`, and the last `l` vectors of the two frames are the same. -/
theorem even_of_split_frames (h : IsSplit S r S₁ r₁ T₁ Q q A Γ a₁ g₁ s) (h₂ : IsSplit S₂ r₂ S₀ r₀ T₀ Q' q' A₂ Γ₂ a₀ g₀ s') {Θ : Y ≃L[ℝ] Y'} {Λ : H ≃L[ℝ] H'} (k : Near Θ Λ Q Q') (hq : glue k q = q')
    (hc : ∀ x x', (A x).1 = 0 → (A₂ x').1 = 0 → (A₂ x').2 = Θ (A x).2 → (Γ₂ (S₂.1 x')).2 = Λ (Γ (S.1 x)).2)
    (hs : Surjective S.1) (hs₁ : Surjective S₁.1) (hs₂ : Surjective S₂.1) (hs₀ : Surjective S₀.1) {n m l : ℕ} {v : Fin (n + l) → Ker S} (hv : LinearIndependent ℝ v) (hn : n + l = finrank ℝ (Ker S)) {v₁ : Fin n → Ker S₁} (hv₁ : LinearIndependent ℝ v₁) (hn₁ : n = finrank ℝ (Ker S₁))
    {v₂ : Fin (m + l) → Ker S₂} (hv₂ : LinearIndependent ℝ v₂) (hn₂ : m + l = finrank ℝ (Ker S₂)) {v₀ : Fin m → Ker S₀} (hv₀ : LinearIndependent ℝ v₀) (hn₀ : m = finrank ℝ (Ker S₀)) (e : ∀ i, a₁ (v₁ i).1 = (A (v (Fin.castAdd l i)).1).1) (e' : ∀ i, a₀ (v₀ i).1 = (A₂ (v₂ (Fin.castAdd l i)).1).1)
    (z : ∀ i, (A (v (Fin.natAdd n i)).1).1 = 0) (z' : ∀ i, (A₂ (v₂ (Fin.natAdd m i)).1).1 = 0) (ez : ∀ i, (A₂ (v₂ (Fin.natAdd m i)).1).2 = Θ (A (v (Fin.natAdd n i)).1).2)
    {j j₁ j₂ j₀ : ℕ} (ho : r = sgn j (kerOr hs hv hn)) (ho₁ : r₁ = sgn j₁ (kerOr hs₁ hv₁ hn₁)) (ho₂ : r₂ = sgn j₂ (kerOr hs₂ hv₂ hn₂)) (ho₀ : r₀ = sgn j₀ (kerOr hs₀ hv₀ hn₀)) : Even ((j + s) + (j₁ + (j₂ + s') + j₀)) := by
  have h₂' := h₂.rename k hq
  obtain ⟨m₁, -, -⟩ := h.or
  obtain ⟨m', -, -⟩ := h₂'.or
  have hD : IsSplit.sndOp m' = IsSplit.sndOp m₁ := Subtype.ext (ContinuousLinearMap.ext fun y => by
    change Λ.symm (Γ₂ (S₂.1 (A₂.symm (0, Θ.symm.symm y)))).2 = (Γ (S.1 (A.symm (0, y)))).2
    rw [hc (A.symm (0, y)) _ (by rw [A.apply_symm_apply]) (by rw [A₂.apply_symm_apply]) (by rw [A₂.apply_symm_apply, A.apply_symm_apply]; rfl), Λ.symm_apply_apply])
  obtain ⟨P, t, n₁, g⟩ := h.exists_tri m₁ rfl
  obtain ⟨P', t', n₂, g'⟩ := h₂'.exists_tri m' hD
  obtain ⟨w, a, ha, hm, f, o⟩ := glue_conj_kerOr A Γ hs hv hn
  obtain ⟨w₁, b₁, ha₁, hm₁, f₁, o₁⟩ := glue_conj_kerOr a₁ g₁ hs₁ hv₁ hn₁
  obtain ⟨w₂, b₂, ha₂, hm₂, f₂, o₂⟩ := glue_conj_kerOr (A₂.trans ((ContinuousLinearEquiv.refl ℝ Z₀).prodCongr Θ.symm)) (Γ₂.trans ((ContinuousLinearEquiv.refl ℝ G₀).prodCongr Λ.symm)) hs₂ hv₂ hn₂
  obtain ⟨w₀, b₀, ha₀, hm₀, f₀, o₀⟩ := glue_conj_kerOr a₀ g₀ hs₀ hv₀ hn₀
  exact even_of_common_frames t t' w w₁ w₂ w₀ ha hm ha₁ hm₁ ha₂ hm₂ ha₀ hm₀ (fun i => by rw [f, f₁, e]) (fun i => by rw [f₂, f₀, e']; rfl) (fun i => by rw [f, z]) (fun i => by rw [f₂]; exact z' i)
    (fun i => by rw [f, f₂]; exact (congrArg Θ.symm (ez i)).trans (Θ.symm_apply_apply _)) (by rw [ho, glue_sgn, o]) (by rw [ho₁, glue_sgn, o₁]) (by rw [ho₂, glue_sgn, o₂]) (by rw [ho₀, glue_sgn, o₀]) g g'

end Four

end SFT.Orientation
