import GWMemoir.General.DomainFamilyEquation

/-!
# The Cauchy–Riemann map between Hölder spaces and its linearization

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

Let `J(v)`, `v ∈ E`, be a family of complex structures, smooth near `0`, and `𝒜` an atlas of discs which are
holomorphic for `J(0)`.  For the readings `κ` of a structure of the source, `v ∈ E` and the readings
`(V, DV)` of a vector field let `F(κ, v, V) = ½ i π(B)`, `B` the field of `DomainFamilyEquation`.

## Main results

* `CRModel`: smooth functions which give `F` in the discs for small data; `nonempty_crModel`.
* `CRModel.map`, **`CRModel.contDiff_map`**: `F` is a smooth map between the Hölder spaces.
* `CRModel.map_smooth`: for smooth data `F` is the reading of a smooth antilinear field;
  **`CRModel.map_mem`**: so `F` takes its values in the space `FormSpace`.
* `ksHalf`: `e ↦ -½ i DJ(0)e`; **`CRModel.fderiv_map`**: the derivative at `(J(0), 0, 0)` in the direction
  `(0, e, V)` is `∂̄V - ½ i DJ(0)e`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ## 1. The space of the structures of the source -/

variable (X) in
/-- The smooth fields of endomorphisms. -/
def endSub : Submodule ℝ (X.S → E2 →L[ℝ] E2) where
  carrier := {A | SmoothField A}
  zero_mem' := smoothField_zero
  add_mem' hA hB := hA.add hB
  smul_mem' r _ hA := hA.smul r

lemma smooth_endSub (A : endSub X) : SmoothField A.1 := A.2

namespace DiscAtlas

variable {k : AlmostComplexStructure E2 X.S} (𝒜 : DiscAtlas k Z)

/-- The readings of the smooth fields of endomorphisms, a linear map. -/
def endRead : endSub X →ₗ[ℝ] 𝒜.FormAmb where
  toFun A := 𝒜.fieldRead (smooth_endSub A)
  map_add' A B := funext fun i => HolderSpace.ext fun z hz => by
    change _ = (𝒜.fieldRead (smooth_endSub A) i + 𝒜.fieldRead (smooth_endSub B) i).fn z
    rw [HolderSpace.fn_add, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz]
    refine ContinuousLinearMap.ext fun w => ?_
    exact map_add (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)) _ _
  map_smul' r A := funext fun i => HolderSpace.ext fun z hz => by
    change _ = (r • 𝒜.fieldRead (smooth_endSub A) i).fn z
    rw [HolderSpace.fn_smul, 𝒜.fieldRead_fn _ i hz, 𝒜.fieldRead_fn _ i hz]
    refine ContinuousLinearMap.ext fun w => ?_
    exact (dc (𝒜.ψ i) ((𝒜.ψ i).symm z)).map_smul r _

/-- **The fields of endomorphisms of class `C^{0,1/2}`**, the closure of the smooth ones. -/
def EndSpace : Submodule ℝ 𝒜.FormAmb := (LinearMap.range 𝒜.endRead).topologicalClosure

instance : CompleteSpace 𝒜.EndSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A smooth field of endomorphisms as an element of the space. -/
def toEnd : endSub X →ₗ[ℝ] 𝒜.EndSpace :=
  𝒜.endRead.codRestrict _ fun V => Submodule.le_topologicalClosure _ ⟨V, rfl⟩

lemma denseRange_toEnd : DenseRange 𝒜.toEnd := denseRange_codRestrict 𝒜.endRead

/-- A complex structure as an element of the space. -/
def toEndJ (k' : AlmostComplexStructure E2 X.S) : 𝒜.EndSpace := 𝒜.toEnd ⟨k'.J, smoothField_J k'⟩

lemma toEndJ_fn (k' : AlmostComplexStructure E2 X.S) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    ((𝒜.toEndJ k').1 i).fn z = readE (𝒜.ψ i) k'.J z := 𝒜.fieldRead_fn (smoothField_J k') i hz

end DiscAtlas

/-! ## 2. The antilinear part for an arbitrary structure -/

/-- `½ i π(B)`, for the structure `k`. -/
def halfProj (k : AlmostComplexStructure E2 X.S) {B : X.S → E2 →L[ℝ] E2} (hB : SmoothField B) :
    Omega01 k := (I / 2 : ℂ) • projForm (X := withJ X k) B hB

lemma readE_halfProj {k : AlmostComplexStructure E2 X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : HolChart k φ) {B : X.S → E2 →L[ℝ] E2} (hB : SmoothField B) {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (halfProj k hB).val z = (2⁻¹ : ℝ) • (mulI * piI (readE φ B z)) := by
  have h1 : readE φ (projForm (X := withJ X k) B hB).val z = piI (readE φ B z) :=
    readE_projForm (X := withJ X k) hφ hB hz
  rw [← h1]
  have hx := φ.map_target hz
  refine ContinuousLinearMap.ext fun w => ?_
  change dc φ (φ.symm z) ((halfProj k hB).val (φ.symm z) (dci φ (φ.symm z) w)) = _
  rw [halfProj, Omega01.smul_apply]
  have e1 : (I / 2 : ℂ).re = 0 := by simp
  have e2 : (I / 2 : ℂ).im = 2⁻¹ := by simp
  rw [e1, e2, zero_smul, zero_add, map_smul]
  congr 1
  exact hφ.holo _ hx _

/-! ## 3. The model of the equation in the discs -/

variable (L : LocalAddition E2 X.S) {J : E → AlmostComplexStructure E2 X.S} (𝒜 : DiscAtlas (J 0) Z)

/-- **The smooth functions `M_i`** of the data `(z, K, v, u, D)` which for data near those of the identity are
`½ i` times the antilinear part of the local formula for `B`. -/
structure CRModel where
  M : 𝒜.ι → CRData E → (ℂ →L[ℝ] ℂ)
  smooth : ∀ i, ContDiff ℝ ∞ (M i)
  ε : ℝ
  pos : 0 < ε
  spec : ∀ i, ∀ z ∈ Disc, ∀ a, dist a (crBase E z) < ε →
    a ∈ eqDom L J (𝒜.ψ i) ∧ M i a = (2⁻¹ : ℝ) • (mulI * piI (crB L J (𝒜.ψ i) a))

/-- `D ↦ ½ i D`. -/
def halfMul : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (2⁻¹ : ℝ) • ContinuousLinearMap.mul ℝ (ℂ →L[ℝ] ℂ) mulI

lemma halfMul_apply (D : ℂ →L[ℝ] ℂ) : halfMul D = (2⁻¹ : ℝ) • (mulI * D) := rfl

theorem nonempty_crModel [FiniteDimensional ℝ E] (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) :
    Nonempty (CRModel L 𝒜) := by
  have hb : Continuous (crBase E) := by unfold crBase; fun_prop
  have hK : IsCompact (crBase E '' Disc) := (isCompact_closedBall (0 : ℂ) 1).image hb
  choose g hg ε hε h using fun i => exists_contDiff_extension hK
    (isOpen_eqDom (L := L) (J := J) (𝒜.smooth i))
    (by
      rintro - ⟨z, hz, rfl⟩
      exact crBase_mem (𝒜.smooth i) hJ (𝒜.closedBall_subset_target i hz))
    (f := fun a => halfMul (DiscAtlas.antiPart (crB L J (𝒜.ψ i) a)))
    (fun a ha => (halfMul.contDiff.comp DiscAtlas.antiPart.contDiff).contDiffAt.comp a
      (contDiffAt_crB (𝒜.hol i) ha))
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ > 0, ∀ i, δ ≤ ε i := by
    cases isEmpty_or_nonempty 𝒜.ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun i _ => hε i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  exact ⟨⟨g, hg, δ, hδ, fun i z hz a ha => h i _ ⟨z, hz, rfl⟩ a (ha.trans_le (hδe i))⟩⟩

/-- The identity as a Hölder function. -/
def idHolder : HolderSpace ℂ := HolderSpace.mk (fun z => z) (by
  obtain ⟨b, -, hb⟩ := exists_holOn_of_contDiffOn isOpen_univ one_le_two (subset_univ _)
    (contDiff_id (𝕜 := ℝ) (E := ℂ) (n := ∞)).contDiffOn
  exact ⟨b, hb⟩)

lemma idHolder_fn {z : ℂ} (hz : z ∈ Disc) : idHolder.fn z = z := HolderSpace.fn_of_mem _ hz

namespace CRModel

variable {L} {𝒜} [FiniteDimensional ℝ E] (𝓜 : CRModel L 𝒜)

/-- The tuples `(κ, v, (V, DV))`. -/
abbrev Amb (𝒜 : DiscAtlas (J 0) Z) : Type := 𝒜.FormAmb × E × 𝒜.JetAmb

/-- The data in the disc `i` as a Hölder function. -/
def tup (i : 𝒜.ι) (p : Amb 𝒜) : HolderSpace (CRData E) :=
  HolderSpace.pair (idHolder, HolderSpace.pair (p.1 i, HolderSpace.pair (HolderSpace.const p.2.1,
    HolderSpace.pair (p.2.2 i))))

lemma tup_fn (i : 𝒜.ι) (p : Amb 𝒜) {z : ℂ} (hz : z ∈ Disc) :
    (tup i p).fn z = (z, (p.1 i).fn z, p.2.1, (p.2.2 i).1.fn z, (p.2.2 i).2.fn z) := by
  rw [tup, HolderSpace.pair_fn _ _ hz, HolderSpace.pair_fn _ _ hz, HolderSpace.pair_fn _ _ hz,
    HolderSpace.pair_fn _ _ hz, idHolder_fn hz, HolderSpace.const_fn _ hz]

lemma contDiff_tup (i : 𝒜.ι) : ContDiff ℝ ∞ (tup i : Amb 𝒜 → _) := by
  have h1 : ContDiff ℝ ∞ fun p : Amb 𝒜 => p.1 i := (contDiff_apply ℝ _ i).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : Amb 𝒜 => p.2.2 i := (contDiff_apply ℝ _ i).comp
    (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun p : Amb 𝒜 => (HolderSpace.const p.2.1 : HolderSpace E) :=
    HolderSpace.const.contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact HolderSpace.pair.contDiff.comp (contDiff_const.prodMk (HolderSpace.pair.contDiff.comp
    (h1.prodMk (HolderSpace.pair.contDiff.comp (h3.prodMk (HolderSpace.pair.contDiff.comp h2))))))

/-- **The Cauchy–Riemann map.** -/
def map (p : Amb 𝒜) : 𝒜.FormAmb := fun i =>
  HolderSpace.superpose (𝓜.M i) ((𝓜.smooth i).of_le (by simp)) (tup i p)

lemma map_fn (p : Amb 𝒜) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝓜.map p i).fn z = 𝓜.M i (z, (p.1 i).fn z, p.2.1, (p.2.2 i).1.fn z, (p.2.2 i).2.fn z) := by
  rw [map, HolderSpace.superpose_fn _ _ _ hz, tup_fn i p hz]

/-- **The map is smooth.** -/
theorem contDiff_map : ContDiff ℝ ∞ 𝓜.map :=
  contDiff_pi.2 fun i => (HolderSpace.contDiff_superpose (𝓜.smooth i)).comp (contDiff_tup i)

/-- The data are near those of the identity. -/
def Small (p : Amb 𝒜) : Prop := ‖p.1 - (𝒜.toEndJ (J 0)).1‖ < 𝓜.ε ∧ ‖p.2‖ < 𝓜.ε

lemma isOpen_small : IsOpen {p | 𝓜.Small p} :=
  (isOpen_lt (f := fun p : Amb 𝒜 => ‖p.1 - (𝒜.toEndJ (J 0)).1‖)
    (continuous_fst.sub continuous_const).norm continuous_const).inter
    (isOpen_lt (f := fun p : Amb 𝒜 => ‖p.2‖) continuous_snd.norm continuous_const)

/-- The point `(J(0), 0, 0)`. -/
def base (𝒜 : DiscAtlas (J 0) Z) : Amb 𝒜 := ((𝒜.toEndJ (J 0)).1, 0)

lemma small_base : 𝓜.Small (base 𝒜) := by
  refine ⟨?_, ?_⟩
  · change ‖(𝒜.toEndJ (J 0)).1 - (𝒜.toEndJ (J 0)).1‖ < _
    rw [sub_self, norm_zero]; exact 𝓜.pos
  · change ‖(0 : E × 𝒜.JetAmb)‖ < _
    rw [norm_zero]; exact 𝓜.pos

variable {𝓜} in
lemma Small.dist {p : Amb 𝒜} (h : 𝓜.Small p) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    dist ((z, (p.1 i).fn z, p.2.1, (p.2.2 i).1.fn z, (p.2.2 i).2.fn z) : CRData E) (crBase E z) <
      𝓜.ε := by
  have h1 : ‖(p.1 i).fn z - mulI‖ < 𝓜.ε := by
    refine lt_of_le_of_lt ?_ h.1
    have h2 := HolderSpace.norm_fn_le ((p.1 - (𝒜.toEndJ (J 0)).1) i) z
    change ‖(p.1 i - (𝒜.toEndJ (J 0)).1 i).fn z‖ ≤ _ at h2
    rw [HolderSpace.fn_sub, 𝒜.toEndJ_fn _ i hz,
      readE_j (𝒜.hol i) (𝒜.closedBall_subset_target i hz)] at h2
    exact h2.trans (norm_le_pi_norm _ i)
  have h3 : ‖p.2.1‖ < 𝓜.ε := (norm_fst_le p.2).trans_lt h.2
  have h4 : ‖p.2.2 i‖ < 𝓜.ε := (norm_le_pi_norm _ i).trans_lt ((norm_snd_le p.2).trans_lt h.2)
  have h5 := ((p.2.2 i).1.norm_fn_le z).trans_lt ((norm_fst_le _).trans_lt h4)
  have h6 := ((p.2.2 i).2.norm_fn_le z).trans_lt ((norm_snd_le _).trans_lt h4)
  simp only [crBase, Prod.dist_eq, dist_self, dist_zero_right, dist_eq_norm (_ : ℂ →L[ℝ] ℂ) mulI]
  exact max_lt 𝓜.pos (max_lt h1 (max_lt h3 (max_lt h5 h6)))

lemma map_apply_small {p : Amb 𝒜} (h : 𝓜.Small p) (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    (𝓜.map p i).fn z = (2⁻¹ : ℝ) • (mulI * piI (crB L J (𝒜.ψ i)
      (z, (p.1 i).fn z, p.2.1, (p.2.2 i).1.fn z, (p.2.2 i).2.fn z))) := by
  rw [𝓜.map_fn p i hz, (𝓜.spec i z hz _ (h.dist i hz)).2]

/-- **For smooth data** the map gives the reading of the antilinear field `½ i π(B)`. -/
theorem map_smooth (K : endSub X) (v : E) (V : gammaSub Z)
    (h : 𝓜.Small (𝒜.endRead K, v, 𝒜.jet V)) :
    ∃ A : Omega01 (J 0), 𝓜.map (𝒜.endRead K, v, 𝒜.jet V) = 𝒜.formRead A := by
  have key : ∀ i, ∀ z ∈ Disc, ((z, (𝒜.endRead K i).fn z, v, (𝒜.jet V i).1.fn z,
      (𝒜.jet V i).2.fn z) : CRData E) = dataAt (𝒜.ψ i) K.1 v V.1 z := fun i z hz => by
    rw [𝒜.jet_fst V i hz, 𝒜.jet_snd V i hz]
    rw [show (𝒜.endRead K i).fn z = readE (𝒜.ψ i) K.1 z from 𝒜.fieldRead_fn K.2 i hz]
    rfl
  have hdom : ∀ i, ∀ z ∈ Disc, dataAt (𝒜.ψ i) K.1 v V.1 z ∈ eqDom L J (𝒜.ψ i) := fun i z hz => by
    rw [← key i z hz]; exact (𝓜.spec i z hz _ (h.dist i hz)).1
  have hB : SmoothField (bField L J K.1 v V.1) := smoothField_bField K.2 V.2.1 fun x => by
    obtain ⟨i, hi, hx⟩ := 𝒜.cover x
    exact ⟨J 0, 𝒜.ψ i, 𝒜.hol i, hi, hdom i _ (mem_closedBall_zero_iff.2 hx.le)⟩
  refine ⟨halfProj (J 0) hB, funext fun i => HolderSpace.ext fun z hz => ?_⟩
  have ht := 𝒜.closedBall_subset_target i hz
  rw [𝓜.map_apply_small h i hz, 𝒜.formRead_fn _ i hz, readE_halfProj (𝒜.hol i) hB ht]
  have h1 := readE_bField (K := K.1) (v := v) (V := V.1) (J := J) (L := L) (𝒜.smooth i)
    ((𝒜.ψ i).map_target ht) (by
      rw [(𝒜.ψ i).right_inv ht]; exact 𝒜.readV_differentiableAt V.2.1 i hz)
    (by rw [(𝒜.ψ i).right_inv ht]; exact hdom i z hz)
  rw [(𝒜.ψ i).right_inv ht] at h1
  rw [h1, ← key i z hz]

/-- A closed condition on a dense subset of an open set. -/
lemma mem_of_denseRange {P Y D : Type*} [TopologicalSpace P] [TopologicalSpace Y] {d : D → P}
    (hd : DenseRange d) {F : P → Y} (hF : Continuous F) {C : Set Y} (hC : IsClosed C) {O : Set P}
    (hO : IsOpen O) (h : ∀ x, d x ∈ O → F (d x) ∈ C) {p : P} (hp : p ∈ O) : F p ∈ C :=
  closure_minimal (s := O ∩ range d) (t := F ⁻¹' C) (by rintro - ⟨hq, x, rfl⟩; exact h x hq)
    (hC.preimage hF) (Dense.open_subset_closure_inter hd hO hp)

/-- `(κ, V) ↦ (κ, v, V)`. -/
def paramIncl (v : E) (q : 𝒜.EndSpace × 𝒜.FieldSpace) : Amb 𝒜 := (q.1.1, v, q.2.1)

/-- **The values of the map** are antilinear forms of class `C^{0,1/2}`. -/
theorem map_mem (κ : 𝒜.EndSpace) (v : E) (V : 𝒜.FieldSpace) (h : 𝓜.Small (κ.1, v, V.1)) :
    𝓜.map (κ.1, v, V.1) ∈ 𝒜.FormSpace := by
  have hι : Continuous (paramIncl (𝒜 := 𝒜) v) := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  exact mem_of_denseRange (𝒜.denseRange_toEnd.prodMap 𝒜.denseRange_toField)
    (𝓜.contDiff_map.continuous.comp hι) (Submodule.isClosed_topologicalClosure _)
    (𝓜.isOpen_small.preimage hι) (fun q hq => by
      obtain ⟨A, hA⟩ := 𝓜.map_smooth q.1 v q.2 hq
      have h1 : 𝒜.formRead A ∈ 𝒜.FormSpace := Submodule.le_topologicalClosure _ ⟨A, rfl⟩
      rw [← hA] at h1
      exact h1) (p := (κ, V)) h

/-! ## 4. The derivative -/

lemma base_data (i : 𝒜.ι) {z : ℂ} (hz : z ∈ Disc) :
    ((z, ((base 𝒜).1 i).fn z, (base 𝒜).2.1, ((base 𝒜).2.2 i).1.fn z, ((base 𝒜).2.2 i).2.fn z) :
      CRData E) = crBase E z := by
  have h1 : ((base 𝒜).1 i).fn z = mulI := by
    rw [← readE_j (𝒜.hol i) (𝒜.closedBall_subset_target i hz)]; exact 𝒜.toEndJ_fn _ i hz
  have h2 : ((base 𝒜).2.2 i).1.fn z = 0 := HolderSpace.fn_zero z
  have h3 : ((base 𝒜).2.2 i).2.fn z = 0 := HolderSpace.fn_zero z
  rw [h1, h2, h3]; rfl

lemma crB_base {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart (J 0) φ) {z : ℂ} (hz : z ∈ φ.target) :
    crB L J φ (crBase E z) = 0 := by
  have e1 : crT L φ (crBase E z) = 1 := by
    rw [crBase, crT_base hφ.smoothChart hz, add_zero]
  have e2 : crJ L J φ (crBase E z) = mulI := by
    change readE φ (J 0).J (exR L φ (z, 0)) = _
    rw [exR_zero hz, readE_j hφ hz]
  rw [crB, e1, e2, show (crBase E z).2.1 = mulI from rfl, one_mul, mul_one, sub_self, mul_zero]

lemma piI_zero : piI 0 = 0 := by rw [piI, zero_mul, mul_zero, add_zero, smul_zero]

/-- The value at the identity. -/
theorem map_base : 𝓜.map (base 𝒜) = 0 := funext fun i => HolderSpace.ext fun z hz => by
  rw [𝓜.map_apply_small 𝓜.small_base i hz, base_data i hz,
    crB_base (𝒜.hol i) (𝒜.closedBall_subset_target i hz), piI_zero, mul_zero, smul_zero]
  exact (HolderSpace.fn_zero z).symm

end CRModel

/-- **`e ↦ -½ i DJ(0)e`**, the coefficient of the linearized equation. -/
def ksHalf (J : E → AlmostComplexStructure E2 X.S) (h : SmoothJ J 0) : E →ₗ[ℝ] Omega01 (J 0) where
  toFun e := (-(I / 2) : ℂ) • KSfield J h e
  map_add' e e' := by
    have : KSfield J h (e + e') = KSfield J h e + KSfield J h e' := Omega01.ext fun x w => by
      rw [Omega01.add_apply, KSfield_apply, KSfield_apply, KSfield_apply, map_add]; rfl
    rw [this, smul_add]
  map_smul' r e := by
    have : KSfield J h (r • e) = (r : ℂ) • KSfield J h e := Omega01.ext fun x w => by
      rw [Omega01.smul_apply, KSfield_apply, KSfield_apply, map_smul]; simp
    rw [this, smul_comm]; rfl

lemma readE_ksHalf {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart (J 0) φ) (h : SmoothJ J 0) (e : E)
    {z : ℂ} (hz : z ∈ φ.target) :
    readE φ (ksHalf J h e).val z = -((2⁻¹ : ℝ) • (mulI * readE φ (KSfield J h e).val z)) := by
  have hx := φ.map_target hz
  refine ContinuousLinearMap.ext fun w => ?_
  change dc φ (φ.symm z) (((-(I / 2) : ℂ) • KSfield J h e).val (φ.symm z) (dci φ (φ.symm z) w)) = _
  rw [Omega01.smul_apply]
  have e1 : (-(I / 2) : ℂ).re = 0 := by simp
  have e2 : (-(I / 2) : ℂ).im = -2⁻¹ := by simp
  rw [e1, e2, zero_smul, zero_add, map_smul, neg_smul]
  refine congrArg Neg.neg (congrArg _ ?_)
  exact hφ.holo _ hx _

/-- The family in a chart has the derivative `DJ(0)e` in the direction `(e, u)` at `(0, z)`. -/
lemma fderiv_readE_family {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart (J 0) φ) (h : SmoothJ J 0)
    {z : ℂ} (hz : z ∈ φ.target) (e : E) (u : ℂ) :
    fderiv ℝ (fun p : E × ℂ => readE φ (J p.1).J p.2) (0, z) (e, u) =
      readE φ (KSfield J h e).val z := by
  have hd := ((contDiffAt_readE_family hφ h hz).differentiableAt (by simp)).hasFDerivAt
  set T := fderiv ℝ (fun p : E × ℂ => readE φ (J p.1).J p.2) (0, z)
  have h1 : T.comp (ContinuousLinearMap.inr ℝ E ℂ) = 0 := by
    have h2 : HasFDerivAt (fun w : ℂ => readE φ (J 0).J w) (T.comp (ContinuousLinearMap.inr ℝ E ℂ)) z :=
      hd.comp z (hasFDerivAt_prodMk_right (0 : E) z)
    refine h2.unique ((hasFDerivAt_const (𝕜 := ℝ) mulI z).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_target.mem_nhds hz] with w hw using readE_j hφ hw
  have h3 : T.comp (ContinuousLinearMap.inl ℝ E ℂ) e = readE φ (KSfield J h e).val z := by
    have h4 : HasFDerivAt (fun v : E => readE φ (J v).J z) (T.comp (ContinuousLinearMap.inl ℝ E ℂ)) 0 :=
      hd.comp (0 : E) (f := fun e : E => (e, z)) (hasFDerivAt_prodMk_left (0 : E) z)
    let C : (E2 →L[ℝ] E2) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ ℂ E2 ℂ (dc φ (φ.symm z))).comp
        ((ContinuousLinearMap.compL ℝ ℂ E2 E2).flip (dci φ (φ.symm z)))
    have h5 : HasFDerivAt (fun v : E => C ((J v).J (φ.symm z)))
        (C.comp (fderiv ℝ (fun v => (J v).J (φ.symm z)) 0)) 0 :=
      HasFDerivAt.comp (0 : E) (g := C) C.hasFDerivAt
        ((SmoothFamilyAt.contDiffAt h (φ.symm z)).differentiableAt (by simp)).hasFDerivAt
    rw [h4.unique h5]; rfl
  have e1 : ((e, u) : E × ℂ) = (e, 0) + (0, u) := by simp
  rw [e1, map_add]
  have h6 : T (0, u) = 0 := congrArg (fun S : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) => S u) h1
  rw [h6, add_zero]; exact h3

/-- **The derivative of the local formula** at the data of the identity. -/
theorem hasDerivAt_crB {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart (J 0) φ)
    (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) {z : ℂ} (hz : z ∈ φ.target) (e : E) (u : ℂ) (D : ℂ →L[ℝ] ℂ) :
    HasDerivAt (fun t : ℝ => crB L J φ (z, mulI, t • e, t • u, t • D))
      (D * mulI - mulI * D - readE φ (KSfield J hJ.self_of_nhds e).val z) 0 := by
  have hs := hφ.smoothChart
  have hbase := crBase_mem (L := L) (J := J) hs hJ hz
  let c : ℝ → CRData E := fun t => (z, mulI, t • e, t • u, t • D)
  have hc0 : c 0 = crBase E z := by simp [c, crBase]
  have hc : ContDiff ℝ ∞ c := by fun_prop
  -- the four factors
  have hP : HasDerivAt (fun t => Ring.inverse (crP L φ (c t))) (deriv (fun t => Ring.inverse
      (crP L φ (c t))) 0) 0 := by
    refine DifferentiableAt.hasDerivAt (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp))
    have h1 : ContDiffAt ℝ ∞ (fun t => crP L φ (c t)) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := crP L φ) (by rw [hc0]; exact contDiffAt_crP hs hbase.1) hc.contDiffAt
    refine ContDiffAt.comp (0 : ℝ) (g := Ring.inverse) ?_ h1
    rw [hc0, crP_base hs hz]
    exact contDiffAt_ringInverse ℝ (1 : (ℂ →L[ℝ] ℂ)ˣ)
  have hT : HasDerivAt (fun t => crT L φ (c t)) D 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((z, t • u) : ℂ × ℂ)) (0, u) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const u
      rw [one_smul] at this
      exact (hasDerivAt_const (0 : ℝ) z).prodMk this
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ (exR L φ) (z, t • u))
        (fderiv ℝ (fderiv ℝ (exR L φ)) (z, 0) (0, u)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fderiv ℝ (exR L φ)) ?_ h1
      rw [zero_smul]
      exact (((contDiffAt_exR hs (zero_mem_addDom hz)).fderiv_right (m := ∞)
        (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => ContinuousLinearMap.inl ℝ ℂ ℂ +
        t • (ContinuousLinearMap.inr ℝ ℂ ℂ).comp D) ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp D) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp D)).const_add
        (ContinuousLinearMap.inl ℝ ℂ ℂ)
      rwa [one_smul] at this
    have h4 := h2.clm_comp h3
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · ext1 w
      have h5 := fderiv_fderiv_exR_zero (L := L) hs hz w u
      have h6 : fderiv ℝ (exR L φ) (z, (0 : ℝ) • u) =
          ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ := by
        rw [zero_smul, fderiv_exR_zero hs hz]
      rw [h6]
      simp [h5]
    · change (fderiv ℝ (exR L φ) (z, t • u)).comp _ = _
      refine congrArg _ (ContinuousLinearMap.ext fun w => ?_)
      change ((w, (t • D) w) : ℂ × ℂ) = (w, 0) + t • (0, D w)
      simp
  have hJd : HasDerivAt (fun t => crJ L J φ (c t)) (readE φ (KSfield J hJ.self_of_nhds e).val z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => exR L φ (z, t • u)) u 0 := by
      have h2 : HasDerivAt (fun t : ℝ => ((z, t • u) : ℂ × ℂ)) (0, u) 0 := by
        have := (hasDerivAt_id (0 : ℝ)).smul_const u
        rw [one_smul] at this
        exact (hasDerivAt_const (0 : ℝ) z).prodMk this
      have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := exR L φ) (l' := fderiv ℝ (exR L φ) (z, 0))
        (by
          rw [zero_smul]
          exact ((contDiffAt_exR hs (zero_mem_addDom hz)).differentiableAt (by simp)).hasFDerivAt) h2
      rw [fderiv_exR_zero hs hz] at h3
      exact h3.congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (t • e, exR L φ (z, t • u))) (e, u) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const e
      rw [one_smul] at this
      exact this.prodMk h1
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun p : E × ℂ => readE φ (J p.1).J p.2)
      (l' := fderiv ℝ (fun p : E × ℂ => readE φ (J p.1).J p.2) (0, z)) (by
        rw [zero_smul, zero_smul, exR_zero hz]
        exact ((contDiffAt_readE_family hφ hJ.self_of_nhds hz).differentiableAt
          (by simp)).hasFDerivAt) h2
    rw [fderiv_readE_family hφ hJ.self_of_nhds hz] at h3
    exact h3
  have hT0 : crT L φ (c 0) = 1 := by rw [hc0, crBase, crT_base hs hz, add_zero]
  have hP0 : Ring.inverse (crP L φ (c 0)) = 1 := by rw [hc0, crP_base hs hz, Ring.inverse_one]
  have hJ0 : crJ L J φ (c 0) = mulI := by
    rw [hc0]
    change readE φ (J 0).J (exR L φ (z, 0)) = _
    rw [exR_zero hz, readE_j hφ hz]
  have h := hP.mul ((hT.mul_const mulI).sub (hJd.mul hT))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, hT0, hP0, hJ0]
  noncomm_ring

namespace CRModel

variable {L} {𝒜} [FiniteDimensional ℝ E] (𝓜 : CRModel L 𝒜)

/-- **The derivative of the Cauchy–Riemann map** at `(J(0), 0, 0)` in the direction `(0, e, (V, DV))` is
`∂̄V - ½ i DJ(0) e`. -/
theorem fderiv_map (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) (e : E) (W : 𝒜.JetAmb) :
    fderiv ℝ 𝓜.map (base 𝒜) (0, e, W) =
      𝒜.crAmb (ksHalf J hJ.self_of_nhds) (W, e) := by
  set p₀ : Amb 𝒜 := base 𝒜 with hp₀
  refine funext fun i => HolderSpace.ext fun z hz => ?_
  have ht := 𝒜.closedBall_subset_target i hz
  have h1 : HasFDerivAt 𝓜.map (fderiv ℝ 𝓜.map p₀) p₀ :=
    (𝓜.contDiff_map.differentiable (by simp) p₀).hasFDerivAt
  let c : ℝ → Amb 𝒜 := fun t => p₀ + t • ((0, e, W) : Amb 𝒜)
  have hc : HasDerivAt c ((0, e, W) : Amb 𝒜) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((0, e, W) : Amb 𝒜)).const_add p₀
    rwa [one_smul] at this
  have hc0 : c 0 = p₀ := by simp [c]
  have h2 : HasDerivAt (fun t => 𝓜.map (c t)) (fderiv ℝ 𝓜.map p₀ (0, e, W)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := 𝓜.map) (by rw [hc0]; exact h1) hc
  let ev : 𝒜.FormAmb →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (HolderSpace.eval z).comp (ContinuousLinearMap.proj i)
  have h3 : HasDerivAt (fun t => ev (𝓜.map (c t))) (ev (fderiv ℝ 𝓜.map p₀ (0, e, W))) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 := (hasDerivAt_crB L (𝒜.hol i) hJ ht e ((W i).1.fn z) ((W i).2.fn z))
  have h5 : HasDerivAt (fun t => ev (𝓜.map (c t))) (halfMul (DiscAtlas.antiPart
      ((W i).2.fn z * mulI - mulI * (W i).2.fn z -
        readE (𝒜.ψ i) (KSfield J hJ.self_of_nhds e).val z))) 0 := by
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (halfMul.comp DiscAtlas.antiPart).hasFDerivAt
      h4).congr_of_eventuallyEq ?_
    have h6 : ∀ᶠ t in 𝓝 (0 : ℝ), 𝓜.Small (c t) :=
      hc.continuousAt.eventually_mem (𝓜.isOpen_small.mem_nhds (by rw [hc0]; exact 𝓜.small_base))
    filter_upwards [h6] with t ht'
    change (𝓜.map (c t) i).fn z = _
    rw [𝓜.map_apply_small ht' i hz]
    have e1 : ((c t).1 i).fn z = mulI := by
      change ((𝒜.toEndJ (J 0)).1 i + t • (0 : HolderSpace (ℂ →L[ℝ] ℂ))).fn z = _
      rw [smul_zero, add_zero, 𝒜.toEndJ_fn _ i hz, readE_j (𝒜.hol i) ht]
    have e2 : (c t).2.1 = t • e := zero_add _
    have e3 : ((c t).2.2 i).1.fn z = t • (W i).1.fn z := by
      change ((0 : HolderSpace ℂ) + t • (W i).1).fn z = _
      rw [zero_add, HolderSpace.fn_smul]
    have e4 : ((c t).2.2 i).2.fn z = t • (W i).2.fn z := by
      change ((0 : HolderSpace (ℂ →L[ℝ] ℂ)) + t • (W i).2).fn z = _
      rw [zero_add, HolderSpace.fn_smul]
    rw [e1, e2, e3, e4]
    change _ = halfMul (DiscAtlas.antiPart _)
    rw [antiPart_eq_piI, halfMul_apply]
  have h7 := h3.unique h5
  change (fderiv ℝ 𝓜.map p₀ (0, e, W) i).fn z = _ at h7
  rw [h7]
  change _ = (HolderSpace.map DiscAtlas.antiPart (W i).2 +
    𝒜.formRead (ksHalf J hJ.self_of_nhds e) i).fn z
  rw [HolderSpace.fn_add, HolderSpace.map_fn _ _ hz, 𝒜.formRead_fn _ i hz,
    readE_ksHalf (𝒜.hol i) _ e ht, map_sub, map_sub, antiPart_eq_piI, antiPart_eq_piI, antiPart_eq_piI]
  have h8 : piI (readE (𝒜.ψ i) (KSfield J hJ.self_of_nhds e).val z) =
      readE (𝒜.ψ i) (KSfield J hJ.self_of_nhds e).val z :=
    piI_of_anti (X := withJ X (J 0)) (𝒜.hol i) (KSfield J hJ.self_of_nhds e) ht
  rw [h8, halfMul_apply, halfMul_apply, ← sub_eq_add_neg]
  congr 1
  set D := (W i).2.fn z
  simp only [piI, mul_sub, mul_add, sub_mul, smul_smul, mul_smul_comm, ← mul_assoc, mulI_sq]
  have e5 : D * mulI * mulI = -D := by rw [mul_assoc, mulI_sq]; noncomm_ring
  simp only [mul_assoc, mulI_sq, neg_mul, one_mul, mul_neg, mul_one]
  module

end CRModel

end GWMemoir.General
