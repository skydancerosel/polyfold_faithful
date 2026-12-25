import SFT.Building.EndFredholm

/-!
# The values at the nodes, split off from the sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (maps with matching asymptotic constants at a nodal pair) and §4.4; Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11.

A section of the bundle over a noded surface has a value at every nodal pair, and vanishes at the punctures. The sections which vanish also at the nodal points are the sections for the system
`EndSystem.free`; the gluing constructions for the necks use these. Here the two spaces are compared.

* `EndBundle.free`: the same bundle for the system `W.free`. The forms, the operator `cr` and the terms of order zero are the same (`mem_forms_free`, `cr_free`, `IsZeroOrder.free`), and the
  sections of `free` are the sections which vanish at all points with weights (`mem_secs_free`).
* **`EndBundle.nodVal`**: the values at the nodes, one element of the fibre for each nodal pair (`nodValEquiv`). It has finite dimension.
* `EndBundle.nodField`: smooth sections with given values at the nodes; they are sections of every level.
* **`EndBundle.splitNodes`**: the sc-isomorphism `nodVal ⊕ sec (free) ≅ sec`, `(c, v) ↦ v + nodField c`. `EndBundle.formsFree`: the sc-isomorphism of the spaces of forms.
* `EndFields.withNodes`: the asymptotic constants together with the values at the nodes, as constants for the system `W.free`.
* **`EndFields.crFull_split`**, **`EndFields.fredholmIndex_split`**: under these isomorphisms the operator with constants on the sections with values at the nodes is the operator with the larger space of
  constants on the sections which vanish at the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (B : W.EndBundle F) {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {h : X.S → F} {ξ : X.S → E2 →L[ℝ] F}

/-! ## 1. The same bundle for the system without nodal pairs -/

lemma isCoeff_free {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : X.S → V} (h : W.IsCoeff C) : W.free.IsCoeff C :=
  ⟨fun y hy => h.smooth y (by rwa [EndSystem.free_pts] at hy), fun x hx => h.bdd x (by rwa [EndSystem.free_pts] at hx)⟩

/-- **The same bundle, with punctures at all points with weights.** -/
def free : W.free.EndBundle F where
  P := B.P
  K := B.K
  P_P y hy := B.P_P y (by rwa [EndSystem.free_pts] at hy)
  K_K y hy := B.K_K y (by rwa [EndSystem.free_pts] at hy)
  P_K y hy := B.P_K y (by rwa [EndSystem.free_pts] at hy)
  K_P y hy := B.K_P y (by rwa [EndSystem.free_pts] at hy)
  P_coeff := isCoeff_free B.P_coeff
  K_coeff := isCoeff_free B.K_coeff

theorem isMatched_free : B.free.IsMatched where
  lim x hx hΓ := absurd (by rwa [EndSystem.free_pts] at hx) hΓ
  pair _ _ h := absurd h (notMem_empty _)

variable {B} in
theorem IsZeroOrder.free (hA : B.IsZeroOrder A) : B.free.IsZeroOrder A where
  anti y hy := hA.anti y (by rwa [EndSystem.free_pts] at hy)
  smooth y hy := hA.smooth y (by rwa [EndSystem.free_pts] at hy)
  bdd x hx := by
    have hx' : x ∈ W.pts := by rwa [EndSystem.free_pts] at hx
    obtain ⟨φ, h1, h2, -⟩ := hA.bdd x hx'
    exact ⟨φ, h1, h2, fun hΓ => absurd hx' hΓ⟩

theorem isForm_free : B.free.IsForm ξ ↔ B.IsForm ξ :=
  ⟨fun h => ⟨fun y hy => h.anti y (by rwa [EndSystem.free_pts]), fun y hy => h.zero y (by rwa [EndSystem.free_pts])⟩,
    fun h => ⟨fun y hy => h.anti y (by rwa [EndSystem.free_pts] at hy), fun y hy => h.zero y (by rwa [EndSystem.free_pts] at hy)⟩⟩

/-- **The forms are the same.** -/
theorem mem_forms_free : ξ ∈ B.free.forms ℓ m ↔ ξ ∈ B.forms ℓ m := by
  rw [mem_forms, mem_forms, isForm_free, EndSystem.free_pts]; rfl

theorem cr_free (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (h : X.S → F) (y : X.S) : B.free.cr A h y = B.cr A h y := by
  by_cases hy : y ∈ W.pts
  · rw [cr_pt A h hy, cr_pt A h (by rwa [EndSystem.free_pts])]
  · have hy' : y ∉ W.free.pts := by rwa [EndSystem.free_pts]
    rw [cr_off A h hy, cr_off A h hy']
    ext1 v
    rw [_root_.add_apply, _root_.add_apply, dbar_apply B h hy, dbar_apply B.free h hy']; rfl

/-- **The sections for `free` are the sections which vanish at all points with weights.** -/
theorem mem_secs_free : h ∈ B.free.secs ℓ hℓ m ↔ h ∈ B.secs ℓ hℓ m ∧ ∀ x ∈ W.pts, h x = 0 := by
  rw [mem_secs, mem_secs, EndSystem.mem_maps, EndSystem.mem_maps, EndSystem.free_pts]
  constructor
  · rintro ⟨⟨h1, h2, -, h4, h5⟩, h6⟩
    exact ⟨⟨⟨h1, fun x hx => h2 x (Or.inl hx), fun x y hxy => (h2 x (W.mem_pts_left hxy)).trans (h2 y (W.mem_pts_right hxy)).symm, h4, h5⟩, h6⟩, h2⟩
  · rintro ⟨⟨⟨h1, -, -, h4, h5⟩, h6⟩, h7⟩
    exact ⟨⟨h1, h7, fun x y hxy => absurd hxy (notMem_empty _), h4, h5⟩, h6⟩

/-! ## 2. The values at the nodes -/

/-- **The values at the nodes**: a vector of the fibre at each point with weights, zero at the punctures, and equal at the two points of a pair. -/
def nodVal : Submodule ℝ (W.pts → F) where
  carrier := {c | (∀ x : W.pts, x.1 ∈ W.Γ → c x = 0) ∧ (∀ x y : W.pts, s(x.1, y.1) ∈ W.D → c x = c y) ∧ ∀ x : W.pts, B.P x (c x) = c x}
  add_mem' {a b} ha hb := ⟨fun x hx => by rw [Pi.add_apply, ha.1 x hx, hb.1 x hx, add_zero], fun x y hxy => by rw [Pi.add_apply, Pi.add_apply, ha.2.1 x y hxy, hb.2.1 x y hxy],
    fun x => by rw [Pi.add_apply, map_add, ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => map_zero _⟩
  smul_mem' r a ha := ⟨fun x hx => by rw [Pi.smul_apply, ha.1 x hx, smul_zero], fun x y hxy => by rw [Pi.smul_apply, Pi.smul_apply, ha.2.1 x y hxy],
    fun x => by rw [Pi.smul_apply, map_smul, ha.2.2]⟩

variable {B}

/-- The values of a section at the points with weights. -/
theorem mem_nodVal (hB : B.IsMatched) (hh : h ∈ B.secs ℓ hℓ m) : (fun x : W.pts => h x) ∈ B.nodVal := by
  obtain ⟨-, h2, h3, -, -⟩ := EndSystem.mem_maps.1 hh.1
  exact ⟨fun x hx => h2 x hx, fun x y hxy => h3 x y hxy, fun x => secs_proj hB hh x⟩

variable (B) in
/-- **Smooth sections with given values at the nodes.** -/
def nodField : B.nodVal →ₗ[ℝ] X.S → F where
  toFun c y := B.P y (∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x)
  map_add' c c' := funext fun y => by
    rw [Pi.add_apply, ← map_add, ← Finset.sum_add_distrib]
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]
  map_smul' r c := funext fun y => by
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul, Finset.smul_sum]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_comm r]

lemma nodField_apply (c : B.nodVal) (y : X.S) : B.nodField c y = B.P y (∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) := rfl

lemma sum_part_near (c : W.pts → F) (x : W.pts) : ∀ᶠ y in 𝓝 x.1, ∑ x' : W.pts, W.part (Sum.inr x') y • c x' = c x := by
  classical
  filter_upwards [part_near x] with y hy
  rw [Finset.sum_eq_single x (fun x' _ hx' => by rw [hy.2.2 (Sum.inr x') fun h => hx' (Sum.inr_injective h), zero_smul]) (by simp), hy.1, one_smul]

theorem nodField_pt (c : B.nodVal) (x : W.pts) : B.nodField c x = (c : W.pts → F) x := by
  rw [nodField_apply, (sum_part_near _ x).self_of_nhds]; exact c.2.2.2 x

/-- **They are sections of every level.** -/
theorem nodField_mem (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (c : B.nodVal) : B.nodField c ∈ B.secs ℓ hℓ m := by
  refine hB.proj_mem_secs (h := fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) ?_
  have hpt : ∀ x : W.pts, ∑ x' : W.pts, W.part (Sum.inr x') x.1 • (c : W.pts → F) x' = (c : W.pts → F) x := fun x => (sum_part_near _ x).self_of_nhds
  have e1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => (fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) (X.polar φ p))
      ((fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) x) := fun x hx => by
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (sum_part_near (c : W.pts → F) ⟨x, hx⟩)
    refine ⟨φ, hφ, ?_⟩
    rw [show (fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) x = (c : W.pts → F) ⟨x, hx⟩ from hpt ⟨x, hx⟩]
    exact (EndClass.const (W.w_pos m x).le ((c : W.pts → F) ⟨x, hx⟩)).congr (s₁ := s) fun p hp => (hs p hp).2.symm
  have e2 : ∀ y ∉ W.pts, SobInvHloc (ℓ + m) (fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) y := fun y _ =>
    NodedSurface.hloc_sum _ fun x _ => NodedSurface.hloc_of_smooth (Eventually.of_forall fun z => (W.part (Sum.inr x)).contMDiff z) _
  exact EndSystem.mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ e1 e2, fun x hx => (hpt ⟨x, Or.inl hx⟩).trans (c.2.1 _ hx),
    fun x y hxy => (hpt ⟨x, W.mem_pts_left hxy⟩).trans ((c.2.2.1 ⟨x, W.mem_pts_left hxy⟩ ⟨y, W.mem_pts_right hxy⟩ hxy).trans (hpt ⟨y, W.mem_pts_right hxy⟩).symm), e1, e2⟩

theorem nodField_smooth (c : B.nodVal) {y : X.S} (hy : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (B.nodField c) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (c : W.pts → F) x) y :=
    ContMDiffAt.sum fun x _ => ((W.part (Sum.inr x)).contMDiff y).smul contMDiffAt_const
  exact (B.P_coeff.smooth y hy).clm_apply h1

/-- The operator maps sections of every level to forms of every level. -/
theorem cr_mem_of_secs (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (hh : h ∈ B.secs (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)) m) : B.cr A h ∈ B.forms ℓ m := by
  obtain ⟨T, hT⟩ := exists_crOp hB hA hℓ
  obtain ⟨v, hv⟩ := exists_sec hB hh
  have h1 := B.ev_mem_forms (T m v)
  simpa only [hT, hv] using h1

/-! ## 3. The isomorphisms -/

variable (hB : B.IsMatched)

/-- The value of `nodField` at `y`, as a continuous linear map. -/
def nodEv (B : W.EndBundle F) (y : X.S) : B.nodVal →L[ℝ] F := LinearMap.toContinuousLinearMap (LinearMap.proj y ∘ₗ B.nodField)

@[simp] lemma nodEv_apply (c : B.nodVal) (y : X.S) : nodEv B y c = B.nodField c y := rfl

theorem exists_join (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator ((ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)) (sec hB ℓ hℓ), ∀ m (c : B.nodVal) (v : (sec B.isMatched_free ℓ hℓ) m) y,
    sev hB hℓ m y (T m (c, v)) = sev B.isMatched_free hℓ m y v + B.nodField c y := by
  obtain ⟨T, hT⟩ := exists_opToSec hB (E := (ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)) (hℓ := hℓ)
    (fun y => (sev B.isMatched_free hℓ 0 y).comp (ContinuousLinearMap.snd ℝ B.nodVal ((sec B.isMatched_free ℓ hℓ) 0)) +
      (nodEv B y).comp (ContinuousLinearMap.fst ℝ B.nodVal ((sec B.isMatched_free ℓ hℓ) 0))) fun m v => by
    have e : ∀ y, ((sev B.isMatched_free hℓ 0 y).comp (ContinuousLinearMap.snd ℝ B.nodVal ((sec B.isMatched_free ℓ hℓ) 0)) +
        (nodEv B y).comp (ContinuousLinearMap.fst ℝ B.nodVal ((sec B.isMatched_free ℓ hℓ) 0))) (((ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)).toBase m v) =
        sev B.isMatched_free hℓ m y v.2 + B.nodField v.1 y := fun y => by
      rw [ScBanach.prod_toBase, ScBanach.const_toBase, ← sev_base]; rfl
    simp only [e]
    exact add_mem ((B.mem_secs_free).1 (sev_mem _ v.2)).1 (nodField_mem hB hℓ v.1)
  refine ⟨T, fun m c v y => ?_⟩
  rw [hT, ScBanach.prod_toBase, ScBanach.const_toBase, ← sev_base]; rfl

/-- The values at the points with weights, as a continuous linear map. -/
theorem exists_nodRes (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB ℓ hℓ) (ScBanach.const B.nodVal), ∀ m v (x : W.pts), (show B.nodVal from T m v : W.pts → F) x = sev hB hℓ m x v := by
  let R : (sec hB ℓ hℓ) 0 →L[ℝ] B.nodVal := (ContinuousLinearMap.pi fun x : W.pts => sev hB hℓ 0 x.1).codRestrict B.nodVal fun v => mem_nodVal hB (sev_mem hB v)
  refine ⟨⟨fun m => R.comp ((sec hB ℓ hℓ).toBase m), fun m x => ?_⟩, fun m v x => sev_base hB v x⟩
  rfl

theorem exists_vanish (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (sec hB ℓ hℓ) (sec B.isMatched_free ℓ hℓ), ∀ m v (c : B.nodVal), (∀ x : W.pts, (c : W.pts → F) x = sev hB hℓ m x v) → ∀ y,
    sev B.isMatched_free hℓ m y (T m v) = sev hB hℓ m y v - B.nodField c y := by
  obtain ⟨R, hR⟩ := exists_nodRes hB hℓ
  have e : ∀ m v (c : B.nodVal), (∀ x : W.pts, (c : W.pts → F) x = sev hB hℓ m x v) → R 0 ((sec hB ℓ hℓ).toBase m v) = c := fun m v c hc =>
    Subtype.ext (funext fun x => (hR 0 _ x).trans ((sev_base hB v x).trans (hc x).symm))
  obtain ⟨T, hT⟩ := exists_opToSec B.isMatched_free (E := sec hB ℓ hℓ) (hℓ := hℓ) (fun y => sev hB hℓ 0 y - (nodEv B y).comp (R 0)) fun m v => by
    obtain ⟨c, hc⟩ : ∃ c : B.nodVal, ∀ x : W.pts, (c : W.pts → F) x = sev hB hℓ m x v := ⟨⟨_, mem_nodVal hB (sev_mem hB v)⟩, fun x => rfl⟩
    have e1 : ∀ y, (sev hB hℓ 0 y - (nodEv B y).comp (R 0)) ((sec hB ℓ hℓ).toBase m v) = sev hB hℓ m y v - B.nodField c y := fun y => by
      rw [_root_.sub_apply, sev_base, ContinuousLinearMap.comp_apply, e m v c hc]; rfl
    simp only [e1]
    exact (B.mem_secs_free).2 ⟨sub_mem (sev_mem hB v) (nodField_mem hB hℓ c), fun x hx => by
      exact sub_eq_zero.2 ((hc ⟨x, hx⟩).symm.trans (nodField_pt c ⟨x, hx⟩).symm)⟩
  refine ⟨T, fun m v c hc y => ?_⟩
  rw [hT, _root_.sub_apply, sev_base, ContinuousLinearMap.comp_apply, e m v c hc]; rfl

/-- **The values at the nodes split off**: `(c, v) ↦ v + nodField c` is an sc-isomorphism. -/
theorem exists_splitNodes (hℓ : 2 ≤ ℓ) : ∃ T : ScIso ((ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)) (sec hB ℓ hℓ), ∀ m (c : B.nodVal) (v : (sec B.isMatched_free ℓ hℓ) m) y,
    sev hB hℓ m y (T m (c, v)) = sev B.isMatched_free hℓ m y v + B.nodField c y := by
  obtain ⟨T, hT⟩ := exists_join hB hℓ
  obtain ⟨R, hR⟩ := exists_nodRes hB hℓ
  obtain ⟨V, hV⟩ := exists_vanish hB hℓ
  have hz : ∀ {m} (v : (sec B.isMatched_free ℓ hℓ) m) (x : W.pts), sev B.isMatched_free hℓ m x.1 v = 0 := fun v x => ((B.mem_secs_free).1 (sev_mem _ v)).2 x x.2
  have h1 : ∀ m (c : B.nodVal) (v : (sec B.isMatched_free ℓ hℓ) m) (x : W.pts), (c : W.pts → F) x = sev hB hℓ m x (T m (c, v)) := fun m c v x => by rw [hT, hz, zero_add, nodField_pt]
  let I : ∀ m, (sec hB ℓ hℓ) m →L[ℝ] ((ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)) m := fun m => (R m).prod (V m)
  refine ⟨⟨fun m => ContinuousLinearEquiv.equivOfInverse (T m) (I m) (fun q => ?_) (fun w => ?_), T.incl_comm⟩, hT⟩
  · obtain ⟨c, v⟩ := q
    refine Prod.ext (Subtype.ext (funext fun x => (hR m _ x).trans (h1 m c v x).symm)) (sev_inj _ fun y => ?_)
    refine (hV m _ c (h1 m c v) y).trans ?_
    rw [hT, add_sub_cancel_right]
  · refine sev_inj hB fun y => ?_
    refine (hT m _ _ y).trans ?_
    exact (congrArg (· + B.nodField (show B.nodVal from R m w) y) (hV m w (R m w) (hR m w) y)).trans (sub_add_cancel _ _)

/-- The sc-isomorphism `nodVal ⊕ sec (free) ≅ sec`. -/
def splitNodes (hℓ : 2 ≤ ℓ) : ScIso ((ScBanach.const B.nodVal).prod (sec B.isMatched_free ℓ hℓ)) (sec hB ℓ hℓ) := (exists_splitNodes hB hℓ).choose

theorem splitNodes_sev (hℓ : 2 ≤ ℓ) (m : ℕ) (c : B.nodVal) (v : (sec B.isMatched_free ℓ hℓ) m) (y : X.S) :
    sev hB hℓ m y (splitNodes hB hℓ m (c, v)) = sev B.isMatched_free hℓ m y v + B.nodField c y := (exists_splitNodes hB hℓ).choose_spec m c v y

variable (B) in
/-- **The spaces of forms are isomorphic**, with the same forms. -/
theorem exists_formsFree (hℓ : 2 ≤ ℓ) : ∃ T : ScIso (B.free.sp ℓ hℓ) (B.sp ℓ hℓ), ∀ m v y, B.ev hℓ m y (T m v) = B.free.ev hℓ m y v := by
  have b1 : ∀ m (v : (B.free.sp ℓ hℓ) m), ∃ w : (B.sp ℓ hℓ) m, ∀ y, B.ev hℓ m y w = B.free.ev hℓ m y v := fun m v =>
    B.exists_form ((B.mem_forms_free).1 (B.free.ev_mem_forms v))
  have b2 : ∀ m (v : (B.sp ℓ hℓ) m), ∃ w : (B.free.sp ℓ hℓ) m, ∀ y, B.free.ev hℓ m y w = B.ev hℓ m y v := fun m v =>
    B.free.exists_form ((B.mem_forms_free).2 (B.ev_mem_forms v))
  obtain ⟨T, hT⟩ := B.exists_opForm (E := B.free.sp ℓ hℓ) (hℓ := hℓ) (fun y => B.free.ev hℓ 0 y) fun m v => by
    simp only [ev_base]; exact (B.mem_forms_free).1 (B.free.ev_mem_forms v)
  obtain ⟨R, hR⟩ := B.free.exists_opForm (E := B.sp ℓ hℓ) (hℓ := hℓ) (fun y => B.ev hℓ 0 y) fun m v => by
    simp only [ev_base]; exact (B.mem_forms_free).2 (B.ev_mem_forms v)
  simp only [ev_base] at hT hR
  exact ⟨⟨fun m => ContinuousLinearEquiv.equivOfInverse (T m) (R m) (fun v => B.free.ev_inj fun y => by rw [hR, hT]) (fun v => B.ev_inj fun y => by rw [hT, hR]), T.incl_comm⟩, hT⟩

variable (B) in
/-- The sc-isomorphism of the spaces of forms. -/
def formsFree (hℓ : 2 ≤ ℓ) : ScIso (B.free.sp ℓ hℓ) (B.sp ℓ hℓ) := (B.exists_formsFree hℓ).choose

theorem formsFree_ev (hℓ : 2 ≤ ℓ) (m : ℕ) (v : (B.free.sp ℓ hℓ) m) (y : X.S) : B.ev hℓ m y (B.formsFree hℓ m v) = B.free.ev hℓ m y v :=
  (B.exists_formsFree hℓ).choose_spec m v y

/-! ## 4. The constants and the operator -/

/-- The index does not change under isomorphisms. -/
theorem fredholmIndex_conj {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (e : E₁ ≃L[ℝ] E₂) (f : F₁ ≃L[ℝ] F₂) {T : E₂ →L[ℝ] F₂} {S : E₁ →L[ℝ] F₁} (h : ∀ q, T (e q) = f (S q)) (hT : T.IsFredholm) :
    fredholmIndex T = fredholmIndex S := by
  have h0 := Polyfold.IsFredholm.hasFiniteIndex hT
  have h1 := HasFiniteIndex.equiv e.toLinearEquiv
  have h2 := HasFiniteIndex.equiv f.symm.toLinearEquiv
  have h3 : (S : E₁ →ₗ[ℝ] F₁) = (f.symm.toLinearEquiv : F₂ →ₗ[ℝ] F₁) ∘ₗ (T : E₂ →ₗ[ℝ] F₂) ∘ₗ (e.toLinearEquiv : E₁ →ₗ[ℝ] E₂) :=
    LinearMap.ext fun q => (f.symm_apply_eq.2 (h q)).symm
  unfold fredholmIndex
  rw [h3, linIndex_comp (h1.comp h0) h2, linIndex_comp h1 h0, linIndex_equiv, linIndex_equiv]; ring

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The constants together with the values at the nodes**, for the system `W.free`. -/
def EndFields.withNodes (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) : B.free.EndFields A (C × B.nodVal) where
  X := Z.X ∘ₗ LinearMap.fst ℝ C B.nodVal + B.nodField ∘ₗ LinearMap.snd ℝ C B.nodVal
  smooth z y hy := by
    rw [EndSystem.free_pts] at hy
    exact (Z.smooth z.1 y hy).add (nodField_smooth z.2 hy)
  proj z y hy := by
    rw [EndSystem.free_pts] at hy
    refine (map_add (B.P y) _ _).trans ?_
    exact congrArg₂ (· + ·) (Z.proj z.1 y hy) (B.P_P y hy _)
  mem z ℓ m hℓ := by
    rw [mem_forms_free]
    have h1 := add_mem (Z.mem z.1 ℓ m hℓ) (cr_mem_of_secs (m := m) hB hA hℓ (nodField_mem hB (hℓ.trans (Nat.le_succ ℓ)) z.2))
    refine cast (congrArg (· ∈ B.forms ℓ m) (funext fun y => ?_)) h1
    rw [cr_free]
    exact (cr_add A (fun y hy => (Z.smooth z.1 y hy).mdifferentiableAt (by simp)) (fun y hy => (nodField_smooth z.2 hy).mdifferentiableAt (by simp)) y).symm

@[simp] lemma EndFields.withNodes_X (Z : B.EndFields A C) (hA : B.IsZeroOrder A) (z : C) (c : B.nodVal) (y : X.S) :
    (Z.withNodes hB hA).X (z, c) y = Z.X z y + B.nodField c y := rfl

variable (C) in
/-- The sc-isomorphism `(C ⊕ nodVal) ⊕ sec (free) ≅ C ⊕ sec`. -/
def splitConst (hℓ : 2 ≤ ℓ) : ScIso ((ScBanach.const (C × B.nodVal)).prod (sec B.isMatched_free ℓ hℓ)) ((ScBanach.const C).prod (sec hB ℓ hℓ)) where
  lvl m := (ContinuousLinearEquiv.prodAssoc ℝ C B.nodVal ((sec B.isMatched_free ℓ hℓ) m)).trans ((ContinuousLinearEquiv.refl ℝ C).prodCongr (splitNodes hB hℓ m))
  incl_comm m x := Prod.ext rfl ((splitNodes hB hℓ).incl_comm m (x.1.2, x.2))

@[simp] lemma splitConst_apply (hℓ : 2 ≤ ℓ) (m : ℕ) (z : C) (c : B.nodVal) (v : (sec B.isMatched_free ℓ hℓ) m) :
    splitConst hB C hℓ m ((z, c), v) = (z, splitNodes hB hℓ m (c, v)) := rfl

/-- **The operator with constants, on the sections with values at the nodes and on the sections which vanish at the ends.** -/
theorem EndFields.crFull_split (Z : B.EndFields A C) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (q) :
    Z.crFull hB hA hℓ m (splitConst hB C (hℓ.trans (Nat.le_succ ℓ)) m q) = B.formsFree hℓ m ((Z.withNodes hB hA).crFull B.isMatched_free hA.free hℓ m q) := by
  obtain ⟨⟨z, c⟩, v⟩ := q
  refine B.ev_inj fun y => ?_
  rw [formsFree_ev, crFull_ev, splitConst_apply, crFull_ev, cr_free]
  refine congrArg (B.cr A · y) (funext fun x => ?_)
  rw [splitNodes_sev, withNodes_X]; abel

/-- **One of the two operators is Fredholm if and only if the other one is, with the same index.** -/
theorem EndFields.fredholmIndex_split (Z : B.EndFields A C) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (m : ℕ) (h : (Z.crFull hB hA hℓ m).IsFredholm) :
    fredholmIndex (Z.crFull hB hA hℓ m) = fredholmIndex ((Z.withNodes hB hA).crFull B.isMatched_free hA.free hℓ m) :=
  fredholmIndex_conj (splitConst hB C (hℓ.trans (Nat.le_succ ℓ)) m) (B.formsFree hℓ m) (Z.crFull_split hB hA hℓ m) h

/-- At the nodal points the bundle map is a projection, too. -/
theorem IsMatched.proj_node (hB : B.IsMatched) {x : X.S} (hx : x ∈ W.pts) (hΓ : x ∉ W.Γ) (v : F) : B.P x (B.P x v) = B.P x v := by
  obtain ⟨φ, hφ, h1⟩ := hB.lim x hx hΓ
  have tP : Tendsto (fun p => B.P (X.polar φ p)) (comap Prod.fst atTop) (𝓝 (B.P x)) := tendsto_sub_nhds_zero_iff.1 (tendsto_of_end le_rfl (W.w_pos 0 x) (h1 2 0 le_rfl))
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  have ev : ∀ᶠ p in comap (Prod.fst : ℝ × ℝ → ℝ) atTop, X.polar φ p ∉ W.pts := mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => (hs p hp).2⟩
  have at' : ∀ {g : ℝ × ℝ → F} {g₀ : F}, Tendsto g (comap Prod.fst atTop) (𝓝 g₀) → Tendsto (fun p => B.P (X.polar φ p) (g p)) (comap Prod.fst atTop) (𝓝 (B.P x g₀)) :=
    fun {_ g₀} hg => ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.tendsto (B.P x, g₀)).comp (tP.prodMk_nhds hg)
  exact tendsto_nhds_unique ((at' (at' tendsto_const_nhds)).congr' (ev.mono fun p hp => B.P_P _ hp v)) (at' tendsto_const_nhds)

/-- **The values at the nodes are one element of the fibre for each nodal pair.** -/
theorem exists_nodValEquiv (hB : B.IsMatched) : ∃ x : W.D → W.pts, (∀ p, (x p).1 ∈ p.1) ∧ ∃ e : B.nodVal ≃ₗ[ℝ] ∀ p, B.fib (x p).1, ∀ c p, (e c p : F) = (c : W.pts → F) (x p) := by
  classical
  let x : W.D → W.pts := fun p => ⟨p.1.out.1, Or.inr ⟨p.1, p.2, Sym2.out_fst_mem _⟩⟩
  have hx : ∀ p, (x p).1 ∈ p.1 := fun p => Sym2.out_fst_mem _
  have key : ∀ (p : W.D) (y : W.pts), y.1 ∈ p.1 → y = x p ∨ s((x p).1, y.1) ∈ W.D := fun p y hy => by
    have h1 : s((x p).1, p.1.out.2) = p.1 := p.1.out_eq
    rw [← h1, Sym2.mem_iff] at hy
    rcases hy with h | h
    · exact Or.inl (Subtype.ext h)
    · right; rw [h, h1]; exact p.2
  have hc : ∀ (c : B.nodVal) (p : W.D) (y : W.pts), y.1 ∈ p.1 → (c : W.pts → F) y = (c : W.pts → F) (x p) := fun c p y hy => by
    rcases key p y hy with h | h
    · rw [h]
    · exact (c.2.2.1 _ _ h).symm
  have hP : ∀ (p : W.D) (y : W.pts), y.1 ∈ p.1 → B.P y = B.P (x p) := fun p y hy => by
    rcases key p y hy with h | h
    · rw [h]
    · exact (hB.pair _ _ h).symm
  let e : B.nodVal →ₗ[ℝ] ∀ p, B.fib (x p).1 :=
    { toFun := fun c p => ⟨(c : W.pts → F) (x p), ⟨_, c.2.2.2 (x p)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨x, hx, LinearEquiv.ofBijective e ⟨fun c c' h => Subtype.ext (funext fun y => ?_), fun d => ?_⟩, fun c p => rfl⟩
  · rcases y.2 with hy | ⟨p, hp, hy⟩
    · rw [c.2.1 y hy, c'.2.1 y hy]
    · rw [hc c ⟨p, hp⟩ y hy, hc c' ⟨p, hp⟩ y hy]; exact congrArg Subtype.val (congrFun h ⟨p, hp⟩)
  · let c : W.pts → F := fun y => if h : ∃ p : W.D, y.1 ∈ p.1 then (d h.choose : F) else 0
    have c1 : ∀ (p : W.D) (y : W.pts), y.1 ∈ p.1 → c y = d p := fun p y hy => by
      have h : ∃ p : W.D, y.1 ∈ p.1 := ⟨p, hy⟩
      have h2 : h.choose = p := Subtype.ext (X.disjoint _ (W.sub h.choose.2) _ (W.sub p.2) _ h.choose_spec hy)
      have h3 : ∀ q : W.D, q = p → (d q : F) = d p := by rintro _ rfl; rfl
      exact (dif_pos h).trans (h3 _ h2)
    have c2 : ∀ y : W.pts, y.1 ∈ W.Γ → c y = 0 := fun y hy => dif_neg fun ⟨p, hp⟩ => W.disj p.1 p.2 y.1 hp hy
    refine ⟨⟨c, c2, fun a b hab => ?_, fun y => ?_⟩, funext fun p => Subtype.ext (c1 p _ (hx p))⟩
    · rw [c1 ⟨_, hab⟩ a (Sym2.mem_mk_left _ _), c1 ⟨_, hab⟩ b (Sym2.mem_mk_right _ _)]
    · rcases y.2 with hy | ⟨p, hp, hy⟩
      · rw [c2 y hy, map_zero]
      · obtain ⟨v, hv⟩ := (d ⟨p, hp⟩).2
        have h1 : (x ⟨p, hp⟩).1 ∉ W.Γ := W.disj p hp _ (hx ⟨p, hp⟩)
        rw [c1 ⟨p, hp⟩ y hy, hP ⟨p, hp⟩ y hy, ← hv]
        exact hB.proj_node (x ⟨p, hp⟩).2 h1 v

end SFT.EndSystem.EndBundle
