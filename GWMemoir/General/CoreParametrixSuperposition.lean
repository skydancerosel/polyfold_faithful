import GWMemoir.General.CylinderClosedGraph
import GWMemoir.General.RegularityCylinder
import GWMemoir.General.GluedLinearCylinder
import GWMemoir.SaQFredJVCk

/-!
# Multiplication operators on the cylinder, continuous in the coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and Appendix 5: for a
smooth function `a : V → L(F, G)` the operators `g ↦ a(c + r) g` on `H^{j,δ}(ℝ × S¹, F)` depend
continuously, in the operator norm, on `c ∈ V` and `r ∈ H^{k,δ}(ℝ × S¹, V)`, `k ≥ 3`, `2 ≤ j ≤ k`.

* `valAt_ext`: tuples with the same values are equal.
* **`exists_superposition`**: these operators, by their values.
* **`exists_clm_bilin`**: products of functions of the classes `H^{j,δ}` and `H^{k,δ}`.
* `exists_clm_post`, `exists_clm_incl`, `exists_clm_fderiv`: linear maps of the values, the inclusion of
  a higher order, the partial derivatives.
* `exists_valAt_le`: the bound of the values by the norm; `CylClass.exists_tuple`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {V F G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {k j : ℕ} {δ : ℝ}

/-- Tuples with the same values are equal. -/
theorem valAt_ext (hk : 2 ≤ k) (hδ : 0 ≤ δ) {t t' : Fin (finrank ℝ V) → H k hδ}
    (h : ∀ p, valAt (E := V) hk hδ p t = valAt hk hδ p t') : t = t' :=
  funext fun i => H_ext_ae (((ae_valAt (E := V) hk t i).trans
    (Eventually.of_forall fun p => by simp only [h p])).trans (ae_valAt (E := V) hk t' i).symm)

/-- **The operators `g ↦ a(c + r) g`** depend continuously on `(c, r)` in the operator norm. -/
theorem exists_superposition (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)
    {a : V → F →L[ℝ] G} (ha : ContDiff ℝ ∞ a) :
    ∃ M : V × (Fin (finrank ℝ V) → H k hδ) →
        ((Fin (finrank ℝ F) → H j hδ) →L[ℝ] (Fin (finrank ℝ G) → H j hδ)), Continuous M ∧
      ∀ c r g p, valAt hj hδ p (M (c, r) g) =
        a (c + valAt (by omega) hδ p r) (valAt hj hδ p g) := by
  let e : (Fin (finrank ℝ V) → ℝ) → V := fun y => ∑ l, y l • finBasis ℝ V l
  have he : ContDiff ℝ ∞ e := ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).smul contDiff_const
  let b : Fin (finrank ℝ G) → Fin (finrank ℝ F) → (Fin (finrank ℝ V) → ℝ) → ℝ :=
    fun i l y => p1wiCo G i (a (e y) (finBasis ℝ F l))
  have hb : ∀ i l, ContDiff ℝ ∞ (b i l) := fun i l =>
    (p1wiCo G i).contDiff.comp ((ha.comp he).clm_apply contDiff_const)
  let co : V → Fin (finrank ℝ V) → ℝ := fun c l => p1wiCo V l c
  have hco : Continuous co := continuous_pi fun l => (p1wiCo V l).continuous
  let T : Fin (finrank ℝ G) → V × (Fin (finrank ℝ V) → H k hδ) →
      ((Fin (finrank ℝ F) → H j hδ) →L[ℝ] H j hδ) := fun i z =>
    saQJV_mulOp hk hj hjk hδ (hb i) (co z.1, z.2)
  have hT : ∀ i, Continuous (T i) := fun i =>
    (saQJVCk_contDiff_mulOp hk hj hjk hδ (hb i)).continuous.comp
      ((hco.comp continuous_fst).prodMk continuous_snd)
  let M : V × (Fin (finrank ℝ V) → H k hδ) →
      ((Fin (finrank ℝ F) → H j hδ) →L[ℝ] (Fin (finrank ℝ G) → H j hδ)) := fun z =>
    ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin (finrank ℝ G) => H j hδ) i).comp (T i z)
  have hM : ∀ z g i, M z g i = T i z g := fun z g i => by
    simp only [M, sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_apply,
      ContinuousLinearMap.single_apply]
    rw [Finset.sum_eq_single i (fun i' _ hne => Pi.single_eq_of_ne hne.symm _)
      (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
  refine ⟨M, continuous_finsetSum _ fun i _ => continuous_const.clm_comp (hT i), fun c r g p => ?_⟩
  have hr := cylClass_valAt (E := V) (hδ := hδ) (by omega : 2 ≤ k) r
  have hg := cylClass_valAt (E := F) (hδ := hδ) hj g
  refine valAt_eq (G := fun p => a (c + valAt (by omega : 2 ≤ k) hδ p r) (valAt hj hδ p g)) hj
    ((ha.continuous.comp (continuous_const.add hr.cont)).clm_apply hg.cont)
    (fun s t => by simp only [hr.per s t, hg.per s t]) (fun i => ?_) p
  rw [hM]
  filter_upwards [saQJV_val_mulOp hk hj hjk hδ (hb i) (co c, r) g,
    ae_all_iff.2 fun l => ae_valAt (E := V) (by omega : 2 ≤ k) r l,
    ae_all_iff.2 fun l => ae_valAt (E := F) hj g l] with x h1 h2 h3
  refine h1.trans ?_
  have h4 : e (co c + fun l => H.val (r l) x) = c + valAt (by omega : 2 ≤ k) hδ x r := by
    have h5 : (co c + fun l => H.val (r l) x) =
        fun l => p1wiCo V l (c + valAt (by omega : 2 ≤ k) hδ x r) := funext fun l => by
      rw [Pi.add_apply, h2 l, map_add]
    rw [h5]; exact p1wiCo_sum _
  simp only [b, h4, h3]
  conv_rhs => rw [← p1wiCo_sum (valAt hj hδ x g)]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]

/-- **Products** of functions of the classes `H^{j,δ}` and `H^{k,δ}`. -/
theorem exists_clm_bilin (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ)
    (b : V →L[ℝ] F →L[ℝ] G) :
    ∃ B : (Fin (finrank ℝ V) → H j hδ) →L[ℝ] (Fin (finrank ℝ F) → H k hδ) →L[ℝ]
        (Fin (finrank ℝ G) → H j hδ),
      ∀ r g p, valAt hj hδ p (B r g) = b (valAt hj hδ p r) (valAt (by omega) hδ p g) := by
  have h1 : ∀ r : Fin (finrank ℝ V) → H j hδ, ∃ T : (Fin (finrank ℝ F) → H k hδ) →L[ℝ]
      (Fin (finrank ℝ G) → H j hδ), ∀ g p, valAt hj hδ p (T g) =
        b (valAt hj hδ p r) (valAt (by omega : 2 ≤ k) hδ p g) := fun r => by
    let s : (Fin (finrank ℝ F) → H k hδ) →ₗ[ℝ] (ℝ × ℝ → G) :=
      { toFun := fun g p => b (valAt hj hδ p r) (valAt (by omega : 2 ≤ k) hδ p g)
        map_add' := fun g g' => funext fun p => by simp only [map_add, Pi.add_apply]
        map_smul' := fun c g => funext fun p => by
          simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
    obtain ⟨T, -, hT⟩ := exists_clm_cyl hj hδ s
      (fun p => (b (valAt hj hδ p r)).continuous.comp (valAt (by omega : 2 ≤ k) hδ p).continuous)
      fun g => ((cylClass_valAt (E := F) (hδ := hδ) (by omega : 2 ≤ k) g).bilin hk hj hjk
        (cylClass_valAt (E := V) (hδ := hδ) hj r) b.flip).mono le_rfl hδ (by linarith)
    exact ⟨T, hT⟩
  choose T hT using h1
  let B : (Fin (finrank ℝ V) → H j hδ) →ₗ[ℝ] ((Fin (finrank ℝ F) → H k hδ) →L[ℝ]
      (Fin (finrank ℝ G) → H j hδ)) :=
    { toFun := T
      map_add' := fun r r' => ContinuousLinearMap.ext fun g => valAt_ext hj hδ fun p => by
        simp only [hT, map_add, add_apply]
      map_smul' := fun c r => ContinuousLinearMap.ext fun g => valAt_ext hj hδ fun p => by
        simp only [hT, map_smul, smul_apply, RingHom.id_apply] }
  have hB : Continuous B := by
    refine LinearMap.continuous_of_seq_closed_graph B fun r x S hr hS =>
      ContinuousLinearMap.ext fun g => valAt_ext hj hδ fun p => ?_
    have h2 : Tendsto (fun n => valAt hj hδ p (B (r n) g)) atTop (𝓝 (valAt hj hδ p (S g))) :=
      ((valAt hj hδ p).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ _ g).continuous.tendsto S).comp hS)
    have h3 : Tendsto (fun n => b (valAt hj hδ p (r n)) (valAt (by omega : 2 ≤ k) hδ p g)) atTop
        (𝓝 (b (valAt hj hδ p x) (valAt (by omega : 2 ≤ k) hδ p g))) :=
      (((b.flip (valAt (by omega : 2 ≤ k) hδ p g)).continuous.comp
        (valAt hj hδ p).continuous).tendsto x).comp hr
    refine (tendsto_nhds_unique h2 (h3.congr fun n => (hT _ _ _).symm)).trans (hT _ _ _).symm
  exact ⟨⟨B, hB⟩, hT⟩

/-- Linear maps of the values. -/
theorem exists_clm_post (hk : 2 ≤ k) (hδ : 0 ≤ δ) (l : V →L[ℝ] F) :
    ∃ T : (Fin (finrank ℝ V) → H k hδ) →L[ℝ] (Fin (finrank ℝ F) → H k hδ),
      ∀ t p, valAt hk hδ p (T t) = l (valAt hk hδ p t) := by
  let s : (Fin (finrank ℝ V) → H k hδ) →ₗ[ℝ] (ℝ × ℝ → F) :=
    { toFun := fun t p => l (valAt hk hδ p t)
      map_add' := fun t t' => funext fun p => by simp only [map_add, Pi.add_apply]
      map_smul' := fun c t => funext fun p => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  obtain ⟨T, -, hT⟩ := exists_clm_cyl hk hδ s
    (fun p => l.continuous.comp (valAt hk hδ p).continuous) fun t => (cylClass_valAt hk t).clm l
  exact ⟨T, hT⟩

/-- The inclusion of a higher order. -/
theorem exists_clm_incl (hj : 2 ≤ j) (hjk : j ≤ k) (hδ : 0 ≤ δ) :
    ∃ T : (Fin (finrank ℝ V) → H k hδ) →L[ℝ] (Fin (finrank ℝ V) → H j hδ),
      ∀ t p, valAt (E := V) hj hδ p (T t) = valAt (hj.trans hjk) hδ p t := by
  let s : (Fin (finrank ℝ V) → H k hδ) →ₗ[ℝ] (ℝ × ℝ → V) :=
    { toFun := fun t p => valAt (hj.trans hjk) hδ p t
      map_add' := fun t t' => funext fun p => by simp only [map_add, Pi.add_apply]
      map_smul' := fun c t => funext fun p => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  obtain ⟨T, -, hT⟩ := exists_clm_cyl hj hδ s (fun p => (valAt (hj.trans hjk) hδ p).continuous)
    fun t => (cylClass_valAt (hj.trans hjk) t).mono hjk hδ le_rfl
  exact ⟨T, hT⟩

/-- **The partial derivatives** `(∂_s, ∂_t)`. -/
theorem exists_clm_fderiv (hk : 2 ≤ k) (hδ : 0 ≤ δ) :
    ∃ T : (Fin (finrank ℝ V) → H (k + 1) hδ) →L[ℝ] (Fin (finrank ℝ (V × V)) → H k hδ),
      ∀ t p, valAt (E := V × V) hk hδ p (T t) =
        (fderiv ℝ (fun p => valAt (E := V) (hk.trans (Nat.le_succ k)) hδ p t) p (1, 0),
          fderiv ℝ (fun p => valAt (E := V) (hk.trans (Nat.le_succ k)) hδ p t) p (0, 1)) := by
  have hk1 : 2 ≤ k + 1 := hk.trans (Nat.le_succ k)
  let s₀ : (Fin (finrank ℝ V) → H (k + 1) hδ) →ₗ[ℝ] (ℝ × ℝ → V) :=
    { toFun := fun t p => valAt hk1 hδ p t
      map_add' := fun t t' => funext fun p => by simp only [map_add, Pi.add_apply]
      map_smul' := fun c t => funext fun p => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hcl : ∀ t, CylClass (k + 1) δ (s₀ t) := fun t => cylClass_valAt hk1 t
  have hd : ∀ t p, DifferentiableAt ℝ (s₀ t) p := fun t p =>
    ((hcl t).contDiff_one (by omega)).differentiable (by simp) p
  have hf := fun p => continuous_fderiv_family hk hδ s₀ (fun p => (valAt hk1 hδ p).continuous) hcl p
  let s : (Fin (finrank ℝ V) → H (k + 1) hδ) →ₗ[ℝ] (ℝ × ℝ → V × V) :=
    { toFun := fun t p => (fderiv ℝ (s₀ t) p (1, 0), fderiv ℝ (s₀ t) p (0, 1))
      map_add' := fun t t' => funext fun p => by
        have : fderiv ℝ (s₀ (t + t')) p = fderiv ℝ (s₀ t) p + fderiv ℝ (s₀ t') p := by
          rw [map_add]; exact fderiv_add (hd t p) (hd t' p)
        rw [this]; rfl
      map_smul' := fun c t => funext fun p => by
        have : fderiv ℝ (s₀ (c • t)) p = c • fderiv ℝ (s₀ t) p := by
          rw [map_smul]; exact fderiv_const_smul (hd t p) c
        rw [this]; rfl }
  obtain ⟨T, -, hT⟩ := exists_clm_cyl hk hδ s (fun p => (hf p).1.prodMk (hf p).2) fun t => by
    have h1 := (((hcl t).fderiv_s hk).clm (ContinuousLinearMap.inl ℝ V V)).add
      (((hcl t).fderiv_t hk).clm (ContinuousLinearMap.inr ℝ V V))
    have e : (fun p => ContinuousLinearMap.inl ℝ V V (fderiv ℝ (s₀ t) p (1, 0)) +
        ContinuousLinearMap.inr ℝ V V (fderiv ℝ (s₀ t) p (0, 1))) = s t := funext fun p => by
      ext <;> simp [s]
    rwa [e] at h1
  exact ⟨T, hT⟩

/-- **The values are bounded by the norm**, uniformly on the cylinder. -/
theorem exists_valAt_le (hk : 2 ≤ k) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Fin (finrank ℝ V) → H k hδ) p, ‖valAt (E := V) hk hδ p t‖ ≤ C * ‖t‖ := by
  let ι := {t : Fin (finrank ℝ V) → H k hδ // ‖t‖ ≤ 1}
  obtain ⟨C, hC⟩ := (uniCyl_valAt (V := V) hk (hδ := hδ) (t := fun t : ι => t.1) (C := 1)
    fun t => t.2).exists_sup hk hδ
  have h1 : ∀ (t : ι) p, ‖valAt (E := V) hk hδ p t.1‖ ≤ C := fun t p => by
    refine le_trans ?_ (hC t p)
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    exact Real.one_le_exp (mul_nonneg hδ (abs_nonneg _))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h1 ⟨0, by rw [norm_zero]; exact zero_le_one⟩ 0)
  refine ⟨C, hC0, fun t p => ?_⟩
  have h2 : ‖valAt (E := V) hk hδ p‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun t ht => h1 ⟨t, ht.le⟩ p
  exact (ContinuousLinearMap.le_opNorm _ t).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- A function of the class `(k, δ)` is the value of a tuple. -/
theorem CylClass.exists_tuple (hk : 2 ≤ k) (hδ : 0 ≤ δ) {f : ℝ × ℝ → V} (hf : CylClass k δ f) :
    ∃ t : Fin (finrank ℝ V) → H k hδ, ∀ p, valAt hk hδ p t = f p := by
  choose t ht using fun i => (hf.cls (p1wiCo V i)).2
  exact ⟨t, valAt_eq hk hf.cont hf.per ht⟩

end GWMemoir.General
