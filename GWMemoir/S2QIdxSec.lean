import GWMemoir.S2QIdxSplit
import GWMemoir.S2QRegMain

/-!
# `H^{3,δ₀}_c(S², u*T(S² × S²)) ≅ H^{3,δ₀}_c(S², TS²) × H^{3,δ₀}_c(S², c*TS²)` at `u = (id, c)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
for `Q = S² × S²` and the centre `u = (id, c)`.  The tangent coordinate changes of `S² × S²` are
those of the factors side by side (`GWMemoir.S2Q.tcc_Q4`), so a section `η` of `u*T(S² × S²)`
splits as `(l₁ η, l₂ η)`, a section along `id` and a section along the constant map `c`.

* `cstAtlas c A`, `q4Atlas c A`: the atlases of the constant map `c` and of `u = (id, c)` with the
  discs of an atlas `A` of `id`; both have discs in the charts when `A` does;
* `mA`, `mB`, `nA`, `nB`: the coordinates of `l₁`, `l₂`, `ι₁`, `ι₂` in the bases of `E4` and `ℝ²`;
* `splitL1`, `splitL2`, `joinL`: the block operators on every level; `split1_isRep`,
  `split2_isRep`, `join_isRep`: they map representatives to representatives;
* **`q4SecIso`**: an sc-isomorphism from the section space at `u` onto the product of the section
  spaces at `id` and at `c`, mapping the representatives of `η` to those of `(l₁ η, l₂ η)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

/-! ## 1. The atlases -/

section Atlas

variable (c : S2) (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- The atlas of the constant map `c` with the discs of `A`. -/
abbrev cstAtlas : SectionAtlas (E := E2) sphere3 (fun _ : sphere3.S => c) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, mem_extChartAt_source _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, mem_extChartAt_source _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

/-- The chart domains of `Q4` at the points of `u = (id, c)`. -/
lemma u4_mem_source {y z : sphere3.S}
    (h : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source) :
    u4 c y ∈ (extChartAt 𝓘(ℝ, E4) (u4 c z)).source := by
  rw [extChartAt_source] at h ⊢
  exact ⟨h, mem_chart_source E2 c⟩

/-- The atlas of `u = (id, c)` with the discs of `A`. -/
abbrev q4Atlas : SectionAtlas (E := E4) sphere3 (u4 c) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, u4_mem_source c (A.disc_chart i p hp).2⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, u4_mem_source c (A.neck_chart j p hp).2⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

variable {A}

lemma discsInCharts_cst : DiscsInCharts (cstAtlas c A) := fun _ _ _ => mem_extChartAt_source _

lemma discsInCharts_q4 (hA : DiscsInCharts A) : DiscsInCharts (q4Atlas c A) :=
  fun i p hp => u4_mem_source c (hA i p hp)

end Atlas

/-! ## 2. Coordinates -/

section Crd

/-- `ℝ² → E4`, `a ↦ (a, 0)`. -/
def i1 : E2 →L[ℝ] E4 := (hE : E2 × E2 →L[ℝ] E4).comp (ContinuousLinearMap.inl ℝ E2 E2)

/-- `ℝ² → E4`, `b ↦ (0, b)`. -/
def i2 : E2 →L[ℝ] E4 := (hE : E2 × E2 →L[ℝ] E4).comp (ContinuousLinearMap.inr ℝ E2 E2)

lemma l1_hE (p : E2 × E2) : l1 (hE p) = p.1 := by
  simp [l1]

lemma l2_hE (p : E2 × E2) : l2 (hE p) = p.2 := by
  simp [l2]

lemma hE_l12 (v : E4) : hE (l1 v, l2 v) = v := by
  change hE ((hE.symm v).1, (hE.symm v).2) = v
  rw [Prod.mk.eta, hE.apply_symm_apply]

lemma hE_eq_i (p : E2 × E2) : hE p = i1 p.1 + i2 p.2 := by
  simp only [i1, i2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The coordinates of `l₁`. -/
def mA (a : Fin (Module.finrank ℝ E2)) (l : Fin (Module.finrank ℝ E4)) : ℝ :=
  crd a (l1 (Module.finBasis ℝ E4 l))

/-- The coordinates of `l₂`. -/
def mB (a : Fin (Module.finrank ℝ E2)) (l : Fin (Module.finrank ℝ E4)) : ℝ :=
  crd a (l2 (Module.finBasis ℝ E4 l))

/-- The coordinates of `ι₁`. -/
def nA (l : Fin (Module.finrank ℝ E4)) (a : Fin (Module.finrank ℝ E2)) : ℝ :=
  crd l (i1 (Module.finBasis ℝ E2 a))

/-- The coordinates of `ι₂`. -/
def nB (l : Fin (Module.finrank ℝ E4)) (a : Fin (Module.finrank ℝ E2)) : ℝ :=
  crd l (i2 (Module.finBasis ℝ E2 a))

lemma crd_l1 (v : E4) (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, mA a l * crd l v = crd a (l1 v) := s2_sum_crd l1 a v

lemma crd_l2 (v : E4) (a : Fin (Module.finrank ℝ E2)) :
    ∑ l, mB a l * crd l v = crd a (l2 v) := s2_sum_crd l2 a v

lemma crd_hE (v w : E2) (l : Fin (Module.finrank ℝ E4)) :
    ∑ a, nA l a * crd a v + ∑ a, nB l a * crd a w = crd l (hE (v, w)) := by
  rw [hE_eq_i, map_add]
  exact congrArg₂ (· + ·) (s2_sum_crd i1 l v) (s2_sum_crd i2 l w)

end Crd

/-! ## 3. Splitting the sections -/

section Split

variable {c : S2}

/-- `T_{(y, c) → (z, c)}` splits as `T_{y → z} × T_{c → c}`. -/
lemma tcc_u4 {y z : sphere3.S} (hy : ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source)
    (w : E4) :
    tangentCoordChange 𝓘(ℝ, E4) (u4 c y) (u4 c z) (u4 c y) w =
      hE (tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU z) (ncMU y) (l1 w),
        tangentCoordChange 𝓘(ℝ, E2) c c c (l2 w)) := by
  have h1 : u4 c y ∈ (chartAt E4 (u4 c y)).source := mem_chart_source E4 _
  have h2 : u4 c y ∈ (chartAt E4 (u4 c z)).source := by
    have := u4_mem_source c hy
    rwa [extChartAt_source] at this
  rw [tcc_Q4 h1 h2]
  rfl

/-- The first component of a section of `u*T(S² × S²)`. -/
def sec1 (η : Section E4 sphere3) : Section E2 sphere3 := fun y => l1 (η y)

/-- The second component. -/
def sec2 (η : Section E4 sphere3) : Section E2 sphere3 := fun y => l2 (η y)

/-- The section with components `η₁`, `η₂`. -/
def secJ (η₁ η₂ : Section E2 sphere3) : Section E4 sphere3 := fun y => hE (η₁ y, η₂ y)

lemma sec1_secJ (η₁ η₂ : Section E2 sphere3) : sec1 (secJ η₁ η₂) = η₁ :=
  funext fun _ => l1_hE _

lemma sec2_secJ (η₁ η₂ : Section E2 sphere3) : sec2 (secJ η₁ η₂) = η₂ :=
  funext fun _ => l2_hE _

lemma secJ_sec (η : Section E4 sphere3) : secJ (sec1 η) (sec2 η) = η :=
  funext fun _ => hE_l12 _

/-- Near `x`, the points `(y, c)` lie in the chart of `Q4` at `(x, c)`. -/
lemma eventually_mem_chart (x : sphere3.S) :
    ∀ᶠ y in 𝓝 x, ncMU y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU x)).source := by
  rw [extChartAt_source]
  exact (chartAt E2 x).open_source.mem_nhds (mem_chart_source E2 x)

lemma isCont_sec1 {η : Section E4 sphere3} (h : IsContSection (u4 c) η) :
    IsContSection ncMU (sec1 η) := fun x => by
  refine (l1.continuous.continuousAt.comp (h x)).congr ?_
  filter_upwards [eventually_mem_chart x] with y hy
  simp only [Function.comp_apply, tcc_u4 hy, l1_hE]
  rfl

lemma isCont_sec2 {η : Section E4 sphere3} (h : IsContSection (u4 c) η) :
    IsContSection (X := sphere3) (fun _ => c) (sec2 η) := fun x => by
  refine (l2.continuous.continuousAt.comp (h x)).congr ?_
  filter_upwards [eventually_mem_chart x] with y hy
  simp only [Function.comp_apply, tcc_u4 hy, l2_hE]
  rfl

lemma isCont_secJ {η₁ η₂ : Section E2 sphere3} (h₁ : IsContSection ncMU η₁)
    (h₂ : IsContSection (X := sphere3) (fun _ => c) η₂) :
    IsContSection (u4 c) (secJ η₁ η₂) := fun x => by
  refine (hE.continuous.continuousAt.comp ((h₁ x).prodMk (h₂ x))).congr ?_
  filter_upwards [eventually_mem_chart x] with y hy
  simp only [Function.comp_apply, secJ, tcc_u4 hy, l1_hE, l2_hE]

end Split

/-! ## 4. The block operators -/

section Blocks

variable (c : S2) (A : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The first component on the blocks of level `n`. -/
def splitL1 (n : ℕ) : (blocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ia : Fin A.nd × Fin (Module.finrank ℝ E2) =>
    ∑ l, mA ia.2 l • secProjL (A := q4Atlas c A) δ h0 hmono n (ia.1, l)).prod 0

/-- The second component on the blocks of level `n`. -/
def splitL2 (n : ℕ) :
    (blocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] (blocks (cstAtlas c A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ia : Fin A.nd × Fin (Module.finrank ℝ E2) =>
    ∑ l, mB ia.2 l • secProjL (A := q4Atlas c A) δ h0 hmono n (ia.1, l)).prod 0

/-- The component `il` of the joined blocks of level `n`. -/
def joinC (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E4)) :
    (blocks A δ h0 hmono) n × (blocks (cstAtlas c A) δ h0 hmono) n →L[ℝ]
      H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ a, nA il.2 a • (secProjL (A := A) δ h0 hmono n (il.1, a)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    ∑ a, nB il.2 a • (secProjL (A := cstAtlas c A) δ h0 hmono n (il.1, a)).comp
      (ContinuousLinearMap.snd ℝ _ _)

/-- The joined blocks of level `n`. -/
def joinL (n : ℕ) : (blocks A δ h0 hmono) n × (blocks (cstAtlas c A) δ h0 hmono) n →L[ℝ]
    (blocks (q4Atlas c A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun il => joinC c A δ h0 hmono n il).prod 0

variable {c A δ h0 hmono}

lemma val_splitL1 (n : ℕ) (v : (blocks (q4Atlas c A) δ h0 hmono) n)
    (ia : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((splitL1 c A δ h0 hmono n v).1 ia) =
      ∑ l, mA ia.2 l • H.val (v.1 (ia.1, l)) := by
  change H.val ((∑ l, mA ia.2 l • secProjL (A := q4Atlas c A) δ h0 hmono n (ia.1, l)) v) = _
  rw [_root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_splitL2 (n : ℕ) (v : (blocks (q4Atlas c A) δ h0 hmono) n)
    (ia : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((splitL2 c A δ h0 hmono n v).1 ia) =
      ∑ l, mB ia.2 l • H.val (v.1 (ia.1, l)) := by
  change H.val ((∑ l, mB ia.2 l • secProjL (A := q4Atlas c A) δ h0 hmono n (ia.1, l)) v) = _
  rw [_root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_joinL (n : ℕ)
    (w : (blocks A δ h0 hmono) n × (blocks (cstAtlas c A) δ h0 hmono) n)
    (il : Fin A.nd × Fin (Module.finrank ℝ E4)) :
    H.val ((joinL c A δ h0 hmono n w).1 il) =
      ∑ a, nA il.2 a • H.val (w.1.1 (il.1, a)) + ∑ a, nB il.2 a • H.val (w.2.1 (il.1, a)) := by
  change H.val (joinC c A δ h0 hmono n il w) = _
  unfold joinC
  rw [_root_.add_apply, _root_.sum_apply, _root_.sum_apply]
  refine (map_add (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  · refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma toBase_splitL1 (n : ℕ) (v : (blocks (q4Atlas c A) δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (splitL1 c A δ h0 hmono n v) =
      splitL1 c A δ h0 hmono 0 ((blocks (q4Atlas c A) δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ia => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ia).trans ?_).trans (val_splitL1 0 _ ia).symm
  rw [val_splitL1]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_splitL2 (n : ℕ) (v : (blocks (q4Atlas c A) δ h0 hmono) n) :
    (blocks (cstAtlas c A) δ h0 hmono).toBase n (splitL2 c A δ h0 hmono n v) =
      splitL2 c A δ h0 hmono 0 ((blocks (q4Atlas c A) δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ia => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ia).trans ?_).trans (val_splitL2 0 _ ia).symm
  rw [val_splitL2]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_joinL (n : ℕ)
    (w : (blocks A δ h0 hmono) n × (blocks (cstAtlas c A) δ h0 hmono) n) :
    (blocks (q4Atlas c A) δ h0 hmono).toBase n (joinL c A δ h0 hmono n w) =
      joinL c A δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n w.1,
        (blocks (cstAtlas c A) δ h0 hmono).toBase n w.2) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun il => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ il).trans ?_).trans (val_joinL 0 _ il).symm
  rw [val_joinL]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [val_blocks_toBase]
  · exact Finset.sum_congr rfl fun a _ => by rw [val_blocks_toBase]

lemma coeFn_splitL1 (v : (blocks (q4Atlas c A) δ h0 hmono) 0)
    (ia : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((splitL1 c A δ h0 hmono 0 v).1 ia) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mA ia.2 l * H.val (v.1 (ia.1, l)) x := by
  rw [val_splitL1]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mA ia.2 l • H.val (v.1 (ia.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mA ia.2 l) (H.val (v.1 (ia.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_splitL2 (v : (blocks (q4Atlas c A) δ h0 hmono) 0)
    (ia : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((splitL2 c A δ h0 hmono 0 v).1 ia) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mB ia.2 l * H.val (v.1 (ia.1, l)) x := by
  rw [val_splitL2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mB ia.2 l • H.val (v.1 (ia.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mB ia.2 l) (H.val (v.1 (ia.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_joinL (w : (blocks A δ h0 hmono) 0 × (blocks (cstAtlas c A) δ h0 hmono) 0)
    (il : Fin A.nd × Fin (Module.finrank ℝ E4)) :
    (H.val ((joinL c A δ h0 hmono 0 w).1 il) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ a, nA il.2 a * H.val (w.1.1 (il.1, a)) x +
        ∑ a, nB il.2 a * H.val (w.2.1 (il.1, a)) x := by
  rw [val_joinL]
  filter_upwards [Lp.coeFn_add (∑ a, nA il.2 a • H.val (w.1.1 (il.1, a)))
      (∑ a, nB il.2 a • H.val (w.2.1 (il.1, a))),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nA il.2 a • H.val (w.1.1 (il.1, a)),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nB il.2 a • H.val (w.2.1 (il.1, a)),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nA il.2 a) (H.val (w.1.1 (il.1, a))),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nB il.2 a) (H.val (w.2.1 (il.1, a)))]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [h4 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [h5 a]; rfl

/-! ### Representatives -/

lemma sum_split1_rep (η : Section E4 sphere3) (i : Fin A.nd) (a : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ l, mA a l * discRep (q4Atlas c A) i l η x = discRep A i a (sec1 η) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_u4 hy]
    simp only [mul_left_comm (mA a _) (discCut x), ← Finset.mul_sum, crd_l1, l1_hE, sec1]

lemma sum_split2_rep (η : Section E4 sphere3) (i : Fin A.nd) (a : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ l, mB a l * discRep (q4Atlas c A) i l η x = discRep (cstAtlas c A) i a (sec2 η) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_u4 hy]
    simp only [mul_left_comm (mB a _) (discCut x), ← Finset.mul_sum, crd_l2, l2_hE, sec2]

lemma sum_join_rep (η₁ η₂ : Section E2 sphere3) (i : Fin A.nd)
    (l : Fin (Module.finrank ℝ E4)) (x : ℝ × ℝ) :
    ∑ a, nA l a * discRep A i a η₁ x + ∑ a, nB l a * discRep (cstAtlas c A) i a η₂ x =
      discRep (q4Atlas c A) i l (secJ η₁ η₂) x := by
  unfold discRep
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [tcc_u4 hy, secJ, l1_hE, l2_hE, ← crd_hE, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable (c A δ h0 hmono)

theorem split1_isRep {η : Section E4 sphere3} {v : (blocks (q4Atlas c A) δ h0 hmono) 0}
    (hr : IsRep η v) : IsRep (sec1 η) (splitL1 c A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_splitL1 v (i, a), ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((splitL1 c A δ h0 hmono 0 v).1 (i, a)) x = _
  rw [h1, ← sum_split1_rep]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem split2_isRep {η : Section E4 sphere3} {v : (blocks (q4Atlas c A) δ h0 hmono) 0}
    (hr : IsRep η v) : IsRep (sec2 η) (splitL2 c A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_splitL2 v (i, a), ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((splitL2 c A δ h0 hmono 0 v).1 (i, a)) x = _
  rw [h1, ← sum_split2_rep]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem join_isRep {η₁ η₂ : Section E2 sphere3} {w₁ : (blocks A δ h0 hmono) 0}
    {w₂ : (blocks (cstAtlas c A) δ h0 hmono) 0} (h₁ : IsRep η₁ w₁) (h₂ : IsRep η₂ w₂) :
    IsRep (secJ η₁ η₂) (joinL c A δ h0 hmono 0 (w₁, w₂)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_joinL (w₁, w₂) (i, l), ae_all_iff.2 fun a => h₁.1 i a,
    ae_all_iff.2 fun a => h₂.1 i a] with x h1 h2 h3
  change H.val ((joinL c A δ h0 hmono 0 (w₁, w₂)).1 (i, l)) x = _
  rw [h1, ← sum_join_rep]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [← h2 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [← h3 a]; rfl

lemma split1_mem {v : (blocks (q4Atlas c A) δ h0 hmono) 0}
    (hv : v ∈ sectionSpace (q4Atlas c A) δ h0 hmono) :
    splitL1 c A δ h0 hmono 0 v ∈ sectionSpace A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty (contMDiff_u4 c).continuous rfl (q4Atlas c A) δ h0 hmono]
    at hv
  rw [sectionSpace_eq_of_nodes_empty contMDiff_ncMU.continuous rfl A δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isCont_sec1 hc, fun x y h => absurd h (notMem_empty _),
    split1_isRep c A δ h0 hmono hr⟩

lemma split2_mem {v : (blocks (q4Atlas c A) δ h0 hmono) 0}
    (hv : v ∈ sectionSpace (q4Atlas c A) δ h0 hmono) :
    splitL2 c A δ h0 hmono 0 v ∈ sectionSpace (cstAtlas c A) δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty (contMDiff_u4 c).continuous rfl (q4Atlas c A) δ h0 hmono]
    at hv
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (cstAtlas c A) δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isCont_sec2 hc, fun x y h => absurd h (notMem_empty _),
    split2_isRep c A δ h0 hmono hr⟩

lemma join_mem {w₁ : (blocks A δ h0 hmono) 0} {w₂ : (blocks (cstAtlas c A) δ h0 hmono) 0}
    (h₁ : w₁ ∈ sectionSpace A δ h0 hmono) (h₂ : w₂ ∈ sectionSpace (cstAtlas c A) δ h0 hmono) :
    joinL c A δ h0 hmono 0 (w₁, w₂) ∈ sectionSpace (q4Atlas c A) δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty contMDiff_ncMU.continuous rfl A δ h0 hmono] at h₁
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (cstAtlas c A) δ h0 hmono] at h₂
  rw [sectionSpace_eq_of_nodes_empty (contMDiff_u4 c).continuous rfl (q4Atlas c A) δ h0 hmono]
  obtain ⟨η₁, hc₁, -, hr₁⟩ := h₁
  obtain ⟨η₂, hc₂, -, hr₂⟩ := h₂
  exact ⟨_, isCont_secJ hc₁ hc₂, fun x y h => absurd h (notMem_empty _),
    join_isRep c A δ h0 hmono hr₁ hr₂⟩

end Blocks

/-! ## 5. The sc-isomorphism -/

section Sc

/-- Two sc-operators inverse to each other on level `0` give an sc-isomorphism. -/
def scIsoOf {E F : ScBanach} (T : ScOperator E F) (S : ScOperator F E)
    (hST : ∀ x, S 0 (T 0 x) = x) (hTS : ∀ y, T 0 (S 0 y) = y) : ScIso E F where
  lvl m := ContinuousLinearEquiv.equivOfInverse (T m) (S m)
    (fun x => E.toBase_injective m (by
      rw [S.toBase_comm, T.toBase_comm]
      exact hST _))
    (fun y => F.toBase_injective m (by
      rw [T.toBase_comm, S.toBase_comm]
      exact hTS _))
  incl_comm m x := T.incl_comm m x

variable (c : S2) {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{3,δ₀}_c(S², u*T(S² × S²))` at `u = (id, c)`. -/
abbrev sec4Sc : ScBanach := qSecSc (contMDiff_u4 c) (discsInCharts_q4 c hA) δ h0 hmono

/-- `H^{3,δ₀}_c(S², TS²)` at `id`. -/
abbrev secIdSc : ScBanach := S2DegLin.s2SecSc contMDiff_ncMU hA δ h0 hmono

variable (A) in
/-- `H^{3,δ₀}_c(S², c*TS²)` at the constant map `c`. -/
abbrev secCSc : ScBanach :=
  S2DegLin.s2SecSc (u := fun _ => c) contMDiff_const (discsInCharts_cst c (A := A)) δ h0 hmono

/-- The first component on level `m` of the section spaces. -/
def split1Lvl (m : ℕ) : (sec4Sc c hA δ h0 hmono) m →L[ℝ] (secIdSc hA δ h0 hmono) m :=
  ((splitL1 c A δ h0 hmono m).comp ((blocks (q4Atlas c A) δ h0 hmono).levelSub
    (sectionSpace (q4Atlas c A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (splitL1 c A δ h0 hmono m x.1) ∈
        sectionSpace A δ h0 hmono
      rw [toBase_splitL1]
      exact split1_mem c A δ h0 hmono x.2

/-- The second component on level `m` of the section spaces. -/
def split2Lvl (m : ℕ) : (sec4Sc c hA δ h0 hmono) m →L[ℝ] (secCSc c A δ h0 hmono) m :=
  ((splitL2 c A δ h0 hmono m).comp ((blocks (q4Atlas c A) δ h0 hmono).levelSub
    (sectionSpace (q4Atlas c A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks (cstAtlas c A) δ h0 hmono).toBase m (splitL2 c A δ h0 hmono m x.1) ∈
        sectionSpace (cstAtlas c A) δ h0 hmono
      rw [toBase_splitL2]
      exact split2_mem c A δ h0 hmono x.2

/-- The joined sections on level `m`. -/
def joinLvl (m : ℕ) :
    ((secIdSc hA δ h0 hmono).prod (secCSc c A δ h0 hmono)) m →L[ℝ] (sec4Sc c hA δ h0 hmono) m :=
  ((joinL c A δ h0 hmono m).comp
    ((((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).prodMap
      ((blocks (cstAtlas c A) δ h0 hmono).levelSub
        (sectionSpace (cstAtlas c A) δ h0 hmono) m).subtypeL)).codRestrict _
    fun x => by
      change (blocks (q4Atlas c A) δ h0 hmono).toBase m
          (joinL c A δ h0 hmono m (x.1.1, x.2.1)) ∈ sectionSpace (q4Atlas c A) δ h0 hmono
      rw [toBase_joinL]
      exact join_mem c A δ h0 hmono x.1.2 x.2.2

/-- **The splitting as an sc-operator.** -/
def splitSc : ScOperator (sec4Sc c hA δ h0 hmono)
    ((secIdSc hA δ h0 hmono).prod (secCSc c A δ h0 hmono)) where
  lvl m := (split1Lvl c hA δ h0 hmono m).prod (split2Lvl c hA δ h0 hmono m)
  incl_comm m x := Prod.ext
    (Subtype.ext ((blocks A δ h0 hmono).toBase_injective m (by
      change (blocks A δ h0 hmono).toBase (m + 1) (splitL1 c A δ h0 hmono (m + 1) x.1) =
        (blocks A δ h0 hmono).toBase m
          (splitL1 c A δ h0 hmono m ((blocks (q4Atlas c A) δ h0 hmono).incl m x.1))
      rw [toBase_splitL1, toBase_splitL1]
      rfl)))
    (Subtype.ext ((blocks (cstAtlas c A) δ h0 hmono).toBase_injective m (by
      change (blocks (cstAtlas c A) δ h0 hmono).toBase (m + 1)
          (splitL2 c A δ h0 hmono (m + 1) x.1) =
        (blocks (cstAtlas c A) δ h0 hmono).toBase m
          (splitL2 c A δ h0 hmono m ((blocks (q4Atlas c A) δ h0 hmono).incl m x.1))
      rw [toBase_splitL2, toBase_splitL2]
      rfl)))

/-- **The joining as an sc-operator.** -/
def joinSc : ScOperator ((secIdSc hA δ h0 hmono).prod (secCSc c A δ h0 hmono))
    (sec4Sc c hA δ h0 hmono) where
  lvl m := joinLvl c hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks (q4Atlas c A) δ h0 hmono).toBase_injective m (by
    change (blocks (q4Atlas c A) δ h0 hmono).toBase (m + 1)
        (joinL c A δ h0 hmono (m + 1) (x.1.1, x.2.1)) =
      (blocks (q4Atlas c A) δ h0 hmono).toBase m (joinL c A δ h0 hmono m
        ((blocks A δ h0 hmono).incl m x.1.1, (blocks (cstAtlas c A) δ h0 hmono).incl m x.2.1))
    rw [toBase_joinL, toBase_joinL]
    rfl))

lemma sec4_exists_rep (x : (sec4Sc c hA δ h0 hmono) 0) :
    ∃ η : Section E4 sphere3, IsContSection (u4 c) η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub (q4Atlas c A) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty (contMDiff_u4 c).continuous rfl (q4Atlas c A) δ h0
      hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma secId_exists_rep (x : (secIdSc hA δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection ncMU η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub A δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty contMDiff_ncMU.continuous rfl A δ h0 hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

variable (A) in
lemma secC_exists_rep (x : (secCSc c A δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection (X := sphere3) (fun _ => c) η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub (cstAtlas c A) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty continuous_const rfl (cstAtlas c A) δ h0 hmono]
    exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma join_split (x : (sec4Sc c hA δ h0 hmono) 0) :
    joinSc c hA δ h0 hmono 0 (splitSc c hA δ h0 hmono 0 x) = x := by
  obtain ⟨η, -, hr⟩ := sec4_exists_rep c hA δ h0 hmono x
  apply Subtype.ext
  change joinL c A δ h0 hmono 0 (splitL1 c A δ h0 hmono 0 x.1, splitL2 c A δ h0 hmono 0 x.1) =
    x.1
  have h1 := join_isRep c A δ h0 hmono (split1_isRep c A δ h0 hmono hr)
    (split2_isRep c A δ h0 hmono hr)
  rw [secJ_sec] at h1
  exact isRep_unique rfl h1 hr

lemma split_join (y : ((secIdSc hA δ h0 hmono).prod (secCSc c A δ h0 hmono)) 0) :
    splitSc c hA δ h0 hmono 0 (joinSc c hA δ h0 hmono 0 y) = y := by
  obtain ⟨η₁, -, hr₁⟩ := secId_exists_rep hA δ h0 hmono y.1
  obtain ⟨η₂, -, hr₂⟩ := secC_exists_rep c A δ h0 hmono y.2
  have hj := join_isRep c A δ h0 hmono hr₁ hr₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change splitL1 c A δ h0 hmono 0 (joinL c A δ h0 hmono 0 (y.1.1, y.2.1)) = y.1.1
    have h1 := split1_isRep c A δ h0 hmono hj
    rw [sec1_secJ] at h1
    exact isRep_unique rfl h1 hr₁
  · change splitL2 c A δ h0 hmono 0 (joinL c A δ h0 hmono 0 (y.1.1, y.2.1)) = y.2.1
    have h2 := split2_isRep c A δ h0 hmono hj
    rw [sec2_secJ] at h2
    exact isRep_unique rfl h2 hr₂

/-- **`H^{3,δ₀}_c(S², u*T(S² × S²)) ≅ H^{3,δ₀}_c(S², TS²) × H^{3,δ₀}_c(S², c*TS²)`** at
`u = (id, c)`, as an sc-isomorphism. -/
def q4SecIso : ScIso (sec4Sc c hA δ h0 hmono)
    ((secIdSc hA δ h0 hmono).prod (secCSc c A δ h0 hmono)) :=
  scIsoOf (splitSc c hA δ h0 hmono) (joinSc c hA δ h0 hmono) (join_split c hA δ h0 hmono)
    (split_join c hA δ h0 hmono)

/-- `q4SecIso` maps the representatives of `η` to those of `(l₁ η, l₂ η)`. -/
theorem q4SecIso_isRep {η : Section E4 sphere3} {x : (sec4Sc c hA δ h0 hmono) 0}
    (hr : IsRep η x.1) :
    IsRep (sec1 η) (q4SecIso c hA δ h0 hmono 0 x).1.1 ∧
      IsRep (sec2 η) (q4SecIso c hA δ h0 hmono 0 x).2.1 :=
  ⟨split1_isRep c A δ h0 hmono hr, split2_isRep c A δ h0 hmono hr⟩

end Sc

/-! ## 6. Splitting the forms -/

section Forms

variable {c : S2}

lemma l1_q4J (x : Q4) (w : E4) : l1 (q4JMap x w) = jStdMap (p1 x) (l1 w) := by
  rw [q4JMap_apply, l1_hE]
  rfl

lemma l2_q4J (x : Q4) (w : E4) : l2 (q4JMap x w) = jStdMap (p2 x) (l2 w) := by
  rw [q4JMap_apply, l2_hE]
  rfl

lemma q4J_hE (x : Q4) (a b : E2) :
    q4JMap x (hE (a, b)) = hE (jStdMap (p1 x) a, jStdMap (p2 x) b) := by
  rw [q4JMap_apply, hE.symm_apply_apply]

/-- The first component of a form along `u = (id, c)`. -/
def fsec1 (ξ : Form E4 sphere3) : Form E2 sphere3 := fun y => l1.comp (ξ y)

/-- The second component. -/
def fsec2 (ξ : Form E4 sphere3) : Form E2 sphere3 := fun y => l2.comp (ξ y)

/-- The form with components `ζ₁`, `ζ₂`. -/
def fsecJ (ζ₁ ζ₂ : Form E2 sphere3) : Form E4 sphere3 :=
  fun y => (hE : E2 × E2 →L[ℝ] E4).comp ((ζ₁ y).prod (ζ₂ y))

lemma fsec1_fsecJ (ζ₁ ζ₂ : Form E2 sphere3) : fsec1 (fsecJ ζ₁ ζ₂) = ζ₁ :=
  funext fun _ => ContinuousLinearMap.ext fun _ => l1_hE _

lemma fsec2_fsecJ (ζ₁ ζ₂ : Form E2 sphere3) : fsec2 (fsecJ ζ₁ ζ₂) = ζ₂ :=
  funext fun _ => ContinuousLinearMap.ext fun _ => l2_hE _

lemma fsecJ_fsec (ξ : Form E4 sphere3) : fsecJ (fsec1 ξ) (fsec2 ξ) = ξ :=
  funext fun _ => ContinuousLinearMap.ext fun _ => hE_l12 _

lemma anti_fsec1 {ξ : Form E4 sphere3} (h : IsAntiOff q4J sphere3 (u4 c) ξ) :
    IsAntiOff jStd sphere3 ncMU (fsec1 ξ) := fun x hx => by
  have h' : (q4J.J (u4 c x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (jStd.J (ncMU x)).comp (l1.comp (ξ x)) = -((l1.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l1 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l1_q4J (u4 c x) _).symm

lemma anti_fsec2 {ξ : Form E4 sphere3} (h : IsAntiOff q4J sphere3 (u4 c) ξ) :
    IsAntiOff jStd sphere3 (fun _ => c) (fsec2 ξ) := fun x hx => by
  have h' : (q4J.J (u4 c x)).comp (ξ x) = -((ξ x).comp (sphere3.j.J x)) := h x hx
  change (jStd.J c).comp (l2.comp (ξ x)) = -((l2.comp (ξ x)).comp (sphere3.j.J x))
  ext1 v
  have hv := congrArg (fun L : E2 →L[ℝ] E4 => l2 (L v)) h'
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, map_neg] at hv ⊢
  rw [← hv]
  exact (l2_q4J (u4 c x) _).symm

lemma anti_fsecJ {ζ₁ ζ₂ : Form E2 sphere3} (h₁ : IsAntiOff jStd sphere3 ncMU ζ₁)
    (h₂ : IsAntiOff jStd sphere3 (fun _ => c) ζ₂) :
    IsAntiOff q4J sphere3 (u4 c) (fsecJ ζ₁ ζ₂) := fun x hx => by
  have e₁ : (jStd.J (ncMU x)).comp (ζ₁ x) = -((ζ₁ x).comp (sphere3.j.J x)) := h₁ x hx
  have e₂ : (jStd.J c).comp (ζ₂ x) = -((ζ₂ x).comp (sphere3.j.J x)) := h₂ x hx
  change (q4JMap (u4 c x)).comp (fsecJ ζ₁ ζ₂ x) = -((fsecJ ζ₁ ζ₂ x).comp (sphere3.j.J x))
  ext1 v
  have hv₁ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₁
  have hv₂ := congrArg (fun L : E2 →L[ℝ] E2 => L v) e₂
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply] at hv₁ hv₂
  simp only [fsecJ, ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, q4J_hE]
  rw [← map_neg, Prod.neg_mk]
  exact congrArg hE (Prod.ext hv₁ hv₂)

end Forms

/-! ## 7. The block operators of the fibres -/

section FBlocks

variable (c : S2) (A : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The block `o` of the first component of a form, on level `n`. -/
def fsplit1Blk (n : ℕ) (o : Ix A) :
    (fibreBlocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, mA o.2.2 l • (ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix (q4Atlas c A))).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The block `o` of the second component of a form, on level `n`. -/
def fsplit2Blk (n : ℕ) (o : Ix A) :
    (fibreBlocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, mB o.2.2 l • (ContinuousLinearMap.proj ((o.1, o.2.1, l) : Ix (q4Atlas c A))).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- The block `o` of the joined form, on level `n`. -/
def fjoinBlk (n : ℕ) (o : Ix (q4Atlas c A)) :
    (fibreBlocks A δ h0 hmono) n × (fibreBlocks (cstAtlas c A) δ h0 hmono) n →L[ℝ]
      H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ a, nA o.2.2 a • ((ContinuousLinearMap.proj ((o.1, o.2.1, a) : Ix A)).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.fst ℝ _ _) +
    ∑ a, nB o.2.2 a • ((ContinuousLinearMap.proj ((o.1, o.2.1, a) : Ix (cstAtlas c A))).comp
      (ContinuousLinearMap.fst ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The first component on the fibre blocks of level `n`. -/
def fsplitL1 (n : ℕ) :
    (fibreBlocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fsplit1Blk c A δ h0 hmono n o).prod 0

/-- The second component on the fibre blocks of level `n`. -/
def fsplitL2 (n : ℕ) :
    (fibreBlocks (q4Atlas c A) δ h0 hmono) n →L[ℝ] (fibreBlocks (cstAtlas c A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fsplit2Blk c A δ h0 hmono n o).prod 0

/-- The joined fibre blocks of level `n`. -/
def fjoinL (n : ℕ) :
    (fibreBlocks A δ h0 hmono) n × (fibreBlocks (cstAtlas c A) δ h0 hmono) n →L[ℝ]
      (fibreBlocks (q4Atlas c A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fjoinBlk c A δ h0 hmono n o).prod 0

variable {c A δ h0 hmono}

lemma val_fsplitL1 (n : ℕ) (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) n) (o : Ix A) :
    H.val ((fsplitL1 c A δ h0 hmono n v).1 o) =
      ∑ l, mA o.2.2 l • H.val (v.1 (o.1, o.2.1, l)) := by
  change H.val (fsplit1Blk c A δ h0 hmono n o v) = _
  rw [fsplit1Blk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_fsplitL2 (n : ℕ) (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) n) (o : Ix A) :
    H.val ((fsplitL2 c A δ h0 hmono n v).1 o) =
      ∑ l, mB o.2.2 l • H.val (v.1 (o.1, o.2.1, l)) := by
  change H.val (fsplit2Blk c A δ h0 hmono n o v) = _
  rw [fsplit2Blk, _root_.sum_apply]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma val_fjoinL (n : ℕ)
    (w : (fibreBlocks A δ h0 hmono) n × (fibreBlocks (cstAtlas c A) δ h0 hmono) n)
    (o : Ix (q4Atlas c A)) :
    H.val ((fjoinL c A δ h0 hmono n w).1 o) =
      ∑ a, nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)) +
        ∑ a, nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a)) := by
  change H.val (fjoinBlk c A δ h0 hmono n o w) = _
  unfold fjoinBlk
  erw [_root_.add_apply, _root_.sum_apply, _root_.sum_apply]
  refine (map_add (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _
  · refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    exact map_smul (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _

lemma toBase_fsplitL1 (n : ℕ) (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (fsplitL1 c A δ h0 hmono n v) =
      fsplitL1 c A δ h0 hmono 0 ((fibreBlocks (q4Atlas c A) δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fsplitL1 0 _ o).symm
  rw [val_fsplitL1]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_fsplitL2 (n : ℕ) (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) n) :
    (fibreBlocks (cstAtlas c A) δ h0 hmono).toBase n (fsplitL2 c A δ h0 hmono n v) =
      fsplitL2 c A δ h0 hmono 0 ((fibreBlocks (q4Atlas c A) δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fsplitL2 0 _ o).symm
  rw [val_fsplitL2]
  exact Finset.sum_congr rfl fun l _ => by rw [val_fibre_toBase]

lemma toBase_fjoinL (n : ℕ)
    (w : (fibreBlocks A δ h0 hmono) n × (fibreBlocks (cstAtlas c A) δ h0 hmono) n) :
    (fibreBlocks (q4Atlas c A) δ h0 hmono).toBase n (fjoinL c A δ h0 hmono n w) =
      fjoinL c A δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n w.1,
        (fibreBlocks (cstAtlas c A) δ h0 hmono).toBase n w.2) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fjoinL 0 _ o).symm
  rw [val_fjoinL]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [val_fibre_toBase]
  · exact Finset.sum_congr rfl fun a _ => by rw [val_fibre_toBase]

lemma coeFn_fsplitL1 (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0) (o : Ix A) :
    (H.val ((fsplitL1 c A δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mA o.2.2 l * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_fsplitL1]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mA o.2.2 l • H.val (v.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mA o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_fsplitL2 (v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0) (o : Ix A) :
    (H.val ((fsplitL2 c A δ h0 hmono 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mB o.2.2 l * H.val (v.1 (o.1, o.2.1, l)) x := by
  rw [val_fsplitL2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => mB o.2.2 l • H.val (v.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (mB o.2.2 l) (H.val (v.1 (o.1, o.2.1, l)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; rfl

lemma coeFn_fjoinL
    (w : (fibreBlocks A δ h0 hmono) 0 × (fibreBlocks (cstAtlas c A) δ h0 hmono) 0)
    (o : Ix (q4Atlas c A)) :
    (H.val ((fjoinL c A δ h0 hmono 0 w).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ a, nA o.2.2 a * H.val (w.1.1 (o.1, o.2.1, a)) x +
        ∑ a, nB o.2.2 a * H.val (w.2.1 (o.1, o.2.1, a)) x := by
  rw [val_fjoinL]
  filter_upwards [Lp.coeFn_add (∑ a, nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)))
      (∑ a, nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a))),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nA o.2.2 a • H.val (w.1.1 (o.1, o.2.1, a)),
    Lp.coeFn_fun_finsetSum Finset.univ fun a => nB o.2.2 a • H.val (w.2.1 (o.1, o.2.1, a)),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nA o.2.2 a) (H.val (w.1.1 (o.1, o.2.1, a))),
    ae_all_iff.2 fun a => Lp.coeFn_smul (nB o.2.2 a) (H.val (w.2.1 (o.1, o.2.1, a)))]
    with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, h3]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [h4 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [h5 a]; rfl

/-! ### Representatives of forms -/

lemma sum_fsplit1_rep (ξ : Form E4 sphere3) (i : Fin A.nd) (d : Fin 2)
    (a : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ l, mA a l * formDiscRep (q4Atlas c A) i d l ξ x = formDiscRep A i d a (fsec1 ξ) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_u4 hy]
    simp only [mul_left_comm (mA a _) (discCut x), ← Finset.mul_sum, crd_l1, l1_hE, fsec1,
      ContinuousLinearMap.comp_apply]

lemma sum_fsplit2_rep (ξ : Form E4 sphere3) (i : Fin A.nd) (d : Fin 2)
    (a : Fin (Module.finrank ℝ E2)) (x : ℝ × ℝ) :
    ∑ l, mB a l * formDiscRep (q4Atlas c A) i d l ξ x =
      formDiscRep (cstAtlas c A) i d a (fsec2 ξ) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_u4 hy]
    simp only [mul_left_comm (mB a _) (discCut x), ← Finset.mul_sum, crd_l2, l2_hE, fsec2,
      ContinuousLinearMap.comp_apply]

lemma sum_fjoin_rep (ζ₁ ζ₂ : Form E2 sphere3) (i : Fin A.nd) (d : Fin 2)
    (l : Fin (Module.finrank ℝ E4)) (x : ℝ × ℝ) :
    ∑ a, nA l a * formDiscRep A i d a ζ₁ x +
        ∑ a, nB l a * formDiscRep (cstAtlas c A) i d a ζ₂ x =
      formDiscRep (q4Atlas c A) i d l (fsecJ ζ₁ ζ₂) x := by
  unfold formDiscRep formAt
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    simp only [ContinuousLinearMap.comp_apply]
    rw [tcc_u4 hy]
    simp only [fsecJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, l1_hE, l2_hE]
    rw [← crd_hE, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable (c A δ h0 hmono)

theorem fsplit1_isFormRep {ξ : Form E4 sphere3} {v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0}
    (hr : IsFormRep ξ v) : IsFormRep (fsec1 ξ) (fsplitL1 c A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fsplitL1 v (i, d, a), ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((fsplitL1 c A δ h0 hmono 0 v).1 (i, d, a)) x = _
  rw [h1, ← sum_fsplit1_rep]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem fsplit2_isFormRep {ξ : Form E4 sphere3} {v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0}
    (hr : IsFormRep ξ v) : IsFormRep (fsec2 ξ) (fsplitL2 c A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d a => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fsplitL2 v (i, d, a), ae_all_iff.2 fun l => hr.1 i d l] with x h1 h2
  change H.val ((fsplitL2 c A δ h0 hmono 0 v).1 (i, d, a)) x = _
  rw [h1, ← sum_fsplit2_rep]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

theorem fjoin_isFormRep {ζ₁ ζ₂ : Form E2 sphere3} {w₁ : (fibreBlocks A δ h0 hmono) 0}
    {w₂ : (fibreBlocks (cstAtlas c A) δ h0 hmono) 0} (h₁ : IsFormRep ζ₁ w₁)
    (h₂ : IsFormRep ζ₂ w₂) :
    IsFormRep (fsecJ ζ₁ ζ₂) (fjoinL c A δ h0 hmono 0 (w₁, w₂)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fjoinL (w₁, w₂) (i, d, l), ae_all_iff.2 fun a => h₁.1 i d a,
    ae_all_iff.2 fun a => h₂.1 i d a] with x h1 h2 h3
  change H.val ((fjoinL c A δ h0 hmono 0 (w₁, w₂)).1 (i, d, l)) x = _
  rw [h1, ← sum_fjoin_rep]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [← h2 a]; rfl
  · exact Finset.sum_congr rfl fun a _ => by rw [← h3 a]; rfl

lemma fsplit1_mem {v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0}
    (hv : v ∈ fibreSpace q4J (q4Atlas c A) δ h0 hmono) :
    fsplitL1 c A δ h0 hmono 0 v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_fsec1 ha, fsplit1_isFormRep c A δ h0 hmono hr⟩

lemma fsplit2_mem {v : (fibreBlocks (q4Atlas c A) δ h0 hmono) 0}
    (hv : v ∈ fibreSpace q4J (q4Atlas c A) δ h0 hmono) :
    fsplitL2 c A δ h0 hmono 0 v ∈ fibreSpace jStd (cstAtlas c A) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, anti_fsec2 ha, fsplit2_isFormRep c A δ h0 hmono hr⟩

lemma fjoin_mem {w₁ : (fibreBlocks A δ h0 hmono) 0}
    {w₂ : (fibreBlocks (cstAtlas c A) δ h0 hmono) 0} (h₁ : w₁ ∈ fibreSpace jStd A δ h0 hmono)
    (h₂ : w₂ ∈ fibreSpace jStd (cstAtlas c A) δ h0 hmono) :
    fjoinL c A δ h0 hmono 0 (w₁, w₂) ∈ fibreSpace q4J (q4Atlas c A) δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at h₁ h₂ ⊢
  obtain ⟨ζ₁, ha₁, hr₁⟩ := h₁
  obtain ⟨ζ₂, ha₂, hr₂⟩ := h₂
  exact ⟨_, anti_fsecJ ha₁ ha₂, fjoin_isFormRep c A δ h0 hmono hr₁ hr₂⟩

end FBlocks

/-! ## 8. The sc-isomorphism of the fibres -/

section FSc

variable (c : S2) {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The fibre at `u = (id, c)`, for the product structure `q4J`. -/
abbrev fib4Sc : ScBanach := qFibSc q4J (contMDiff_u4 c) (discsInCharts_q4 c hA) δ h0 hmono

/-- The fibre at `id`, for `jStd`. -/
abbrev fibIdSc : ScBanach := S2DegLin.s2FibSc jStd contMDiff_ncMU hA δ h0 hmono

variable (A) in
/-- The fibre at the constant map `c`, for `jStd`. -/
abbrev fibCSc : ScBanach :=
  S2DegLin.s2FibSc jStd (u := fun _ => c) contMDiff_const (discsInCharts_cst c (A := A)) δ h0
    hmono

/-- The first component on level `m` of the fibres. -/
def fsplit1Lvl (m : ℕ) : (fib4Sc c hA δ h0 hmono) m →L[ℝ] (fibIdSc hA δ h0 hmono) m :=
  ((fsplitL1 c A δ h0 hmono m).comp ((fibreBlocks (q4Atlas c A) δ h0 hmono).levelSub
    (fibreSpace q4J (q4Atlas c A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase m (fsplitL1 c A δ h0 hmono m x.1) ∈
        fibreSpace jStd A δ h0 hmono
      rw [toBase_fsplitL1]
      exact fsplit1_mem c A δ h0 hmono x.2

/-- The second component on level `m` of the fibres. -/
def fsplit2Lvl (m : ℕ) : (fib4Sc c hA δ h0 hmono) m →L[ℝ] (fibCSc c A δ h0 hmono) m :=
  ((fsplitL2 c A δ h0 hmono m).comp ((fibreBlocks (q4Atlas c A) δ h0 hmono).levelSub
    (fibreSpace q4J (q4Atlas c A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks (cstAtlas c A) δ h0 hmono).toBase m (fsplitL2 c A δ h0 hmono m x.1) ∈
        fibreSpace jStd (cstAtlas c A) δ h0 hmono
      rw [toBase_fsplitL2]
      exact fsplit2_mem c A δ h0 hmono x.2

/-- The joined forms on level `m`. -/
def fjoinLvl (m : ℕ) :
    ((fibIdSc hA δ h0 hmono).prod (fibCSc c A δ h0 hmono)) m →L[ℝ] (fib4Sc c hA δ h0 hmono) m :=
  ((fjoinL c A δ h0 hmono m).comp
    ((((fibreBlocks A δ h0 hmono).levelSub (fibreSpace jStd A δ h0 hmono) m).subtypeL).prodMap
      ((fibreBlocks (cstAtlas c A) δ h0 hmono).levelSub
        (fibreSpace jStd (cstAtlas c A) δ h0 hmono) m).subtypeL)).codRestrict _
    fun x => by
      change (fibreBlocks (q4Atlas c A) δ h0 hmono).toBase m
          (fjoinL c A δ h0 hmono m (x.1.1, x.2.1)) ∈ fibreSpace q4J (q4Atlas c A) δ h0 hmono
      rw [toBase_fjoinL]
      exact fjoin_mem c A δ h0 hmono x.1.2 x.2.2

/-- **The splitting of the fibres as an sc-operator.** -/
def fsplitSc : ScOperator (fib4Sc c hA δ h0 hmono)
    ((fibIdSc hA δ h0 hmono).prod (fibCSc c A δ h0 hmono)) where
  lvl m := (fsplit1Lvl c hA δ h0 hmono m).prod (fsplit2Lvl c hA δ h0 hmono m)
  incl_comm m x := Prod.ext
    (Subtype.ext ((fibreBlocks A δ h0 hmono).toBase_injective m (by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (fsplitL1 c A δ h0 hmono (m + 1) x.1) =
        (fibreBlocks A δ h0 hmono).toBase m
          (fsplitL1 c A δ h0 hmono m ((fibreBlocks (q4Atlas c A) δ h0 hmono).incl m x.1))
      rw [toBase_fsplitL1, toBase_fsplitL1]
      rfl)))
    (Subtype.ext ((fibreBlocks (cstAtlas c A) δ h0 hmono).toBase_injective m (by
      change (fibreBlocks (cstAtlas c A) δ h0 hmono).toBase (m + 1)
          (fsplitL2 c A δ h0 hmono (m + 1) x.1) =
        (fibreBlocks (cstAtlas c A) δ h0 hmono).toBase m
          (fsplitL2 c A δ h0 hmono m ((fibreBlocks (q4Atlas c A) δ h0 hmono).incl m x.1))
      rw [toBase_fsplitL2, toBase_fsplitL2]
      rfl)))

/-- **The joining of the fibres as an sc-operator.** -/
def fjoinSc : ScOperator ((fibIdSc hA δ h0 hmono).prod (fibCSc c A δ h0 hmono))
    (fib4Sc c hA δ h0 hmono) where
  lvl m := fjoinLvl c hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((fibreBlocks (q4Atlas c A) δ h0 hmono).toBase_injective m (by
    change (fibreBlocks (q4Atlas c A) δ h0 hmono).toBase (m + 1)
        (fjoinL c A δ h0 hmono (m + 1) (x.1.1, x.2.1)) =
      (fibreBlocks (q4Atlas c A) δ h0 hmono).toBase m (fjoinL c A δ h0 hmono m
        ((fibreBlocks A δ h0 hmono).incl m x.1.1,
          (fibreBlocks (cstAtlas c A) δ h0 hmono).incl m x.2.1))
    rw [toBase_fjoinL, toBase_fjoinL]
    rfl))

lemma fjoin_fsplit (x : (fib4Sc c hA δ h0 hmono) 0) :
    fjoinSc c hA δ h0 hmono 0 (fsplitSc c hA δ h0 hmono 0 x) = x := by
  have hx : x.1 ∈ formsSub q4J (q4Atlas c A) δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact x.2
  obtain ⟨ξ, -, hr⟩ := hx
  apply Subtype.ext
  change fjoinL c A δ h0 hmono 0 (fsplitL1 c A δ h0 hmono 0 x.1,
    fsplitL2 c A δ h0 hmono 0 x.1) = x.1
  have h1 := fjoin_isFormRep c A δ h0 hmono (fsplit1_isFormRep c A δ h0 hmono hr)
    (fsplit2_isFormRep c A δ h0 hmono hr)
  rw [fsecJ_fsec] at h1
  exact h1.unique hr

lemma fsplit_fjoin (y : ((fibIdSc hA δ h0 hmono).prod (fibCSc c A δ h0 hmono)) 0) :
    fsplitSc c hA δ h0 hmono 0 (fjoinSc c hA δ h0 hmono 0 y) = y := by
  have hy₁ : y.1.1 ∈ formsSub jStd A δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact y.1.2
  have hy₂ : y.2.1 ∈ formsSub jStd (cstAtlas c A) δ h0 hmono := by
    rw [← fibreSpace_eq_formsSub]; exact y.2.2
  obtain ⟨ζ₁, -, hr₁⟩ := hy₁
  obtain ⟨ζ₂, -, hr₂⟩ := hy₂
  have hj := fjoin_isFormRep c A δ h0 hmono hr₁ hr₂
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change fsplitL1 c A δ h0 hmono 0 (fjoinL c A δ h0 hmono 0 (y.1.1, y.2.1)) = y.1.1
    have h1 := fsplit1_isFormRep c A δ h0 hmono hj
    rw [fsec1_fsecJ] at h1
    exact h1.unique hr₁
  · change fsplitL2 c A δ h0 hmono 0 (fjoinL c A δ h0 hmono 0 (y.1.1, y.2.1)) = y.2.1
    have h2 := fsplit2_isFormRep c A δ h0 hmono hj
    rw [fsec2_fsecJ] at h2
    exact h2.unique hr₂

/-- **The fibre at `u = (id, c)` is the product of the fibres at `id` and at `c`**, as an
sc-isomorphism `ξ ↦ (l₁ ∘ ξ, l₂ ∘ ξ)`. -/
def q4FibIso : ScIso (fib4Sc c hA δ h0 hmono)
    ((fibIdSc hA δ h0 hmono).prod (fibCSc c A δ h0 hmono)) :=
  scIsoOf (fsplitSc c hA δ h0 hmono) (fjoinSc c hA δ h0 hmono) (fjoin_fsplit c hA δ h0 hmono)
    (fsplit_fjoin c hA δ h0 hmono)

/-- `q4FibIso` maps the representatives of `ξ` to those of `(l₁ ∘ ξ, l₂ ∘ ξ)`. -/
theorem q4FibIso_isFormRep {ξ : Form E4 sphere3} {x : (fib4Sc c hA δ h0 hmono) 0}
    (hr : IsFormRep ξ x.1) :
    IsFormRep (fsec1 ξ) (q4FibIso c hA δ h0 hmono 0 x).1.1 ∧
      IsFormRep (fsec2 ξ) (q4FibIso c hA δ h0 hmono 0 x).2.1 :=
  ⟨fsplit1_isFormRep c A δ h0 hmono hr, fsplit2_isFormRep c A δ h0 hmono hr⟩

end FSc

end S2Q

end GWMemoir
