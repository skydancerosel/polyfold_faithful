import GWMemoir.NcNodeFilled

/-!
# Multiplication and zeroth-order terms supported on the cores, near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), on two spheres joined at a node (`twoSpheres`) at a constant map `u ≡ q`: the
operators from which the linearizations of the filled section near a nonconstant nodal map are
assembled, for coefficients which vanish near the polar regions of the necks and near the nodal
points (the coefficients live on the cores).

* **`ncFrMulL n c`**: multiplication by a smooth matrix function `c : S → End E` on the section
  blocks of level `n`, `(cv)_{i,k} = ∑_l χ_P · e_k*(c(z_p) e_l) · v_{i,l}`, and `0` on the neck
  blocks.  It represents `η ↦ cη` (`ncFr_isRep_mul`), maps `H^{3,δ₀}_c` into itself
  (`ncFr_mul_mem`), and `(1 + c')(1 + c) = 1` gives the same identity for `1 + M_c` on the
  section space (`ncFr_mul_inv`).
* **`ncFrZerL n Z`**: a zeroth-order term from the section blocks of level `n` to the fibre
  blocks of level `n + 1`, `0` on the neck blocks; it represents `ξ ↦ Zξ` (`ncFr_isFormRep_zer`)
  and, for `Z` anti-linear, maps the section space into the fibre (`ncFr_zer_mem`).
* `ncFrMulSc`, `ncFrZerSc`: `1 + M_c` as an sc-isomorphism and `K_Z` as an sc⁺-operator, for
  any sc-structure given by the density of the smooth points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Coefficients supported on the cores -/

section Coef

variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))

/-- The polar regions of the necks and the nodal points. -/
def ncFrPol : Set twoSpheres.S :=
  {y | (∃ j p, A.s0 j ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) ∨ (∃ j, y = A.node j) ∨
    ∃ x, s(x, y) ∈ twoSpheres.nodes}

lemma polar_mem_ncFrPol (j : Fin A.nn) {p : ℝ × ℝ} (hp : A.s0 j ≤ p.1) :
    twoSpheres.polar (A.hol j) p ∈ ncFrPol A := Or.inl ⟨j, p, hp, rfl⟩

lemma node_mem_ncFrPol (j : Fin A.nn) : A.node j ∈ ncFrPol A := Or.inr (Or.inl ⟨j, rfl⟩)

lemma pair_mem_ncFrPol {x y : twoSpheres.S} (h : s(x, y) ∈ twoSpheres.nodes) :
    x ∈ ncFrPol A ∧ y ∈ ncFrPol A :=
  ⟨Or.inr (Or.inr ⟨y, by rwa [Sym2.eq_swap]⟩), Or.inr (Or.inr ⟨x, h⟩)⟩

/-- **A matrix function on the cores**: smooth, and `0` near the polar regions and the nodal
points. -/
def NcFrCoreMat (c : twoSpheres.S → E →L[ℝ] E) : Prop :=
  ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c ∧ ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, c y' = 0

lemma NcFrCoreMat.zero {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
    {c : twoSpheres.S → E →L[ℝ] E} (hc : NcFrCoreMat A c) {y : twoSpheres.S}
    (hy : y ∈ ncFrPol A) : c y = 0 :=
  (hc.2 y hy).self_of_nhds

/-- The coefficient of multiplication by `c` in the disc chart `i`: `χ_P · e_k*(c(z_p) e_l)`. -/
def ncFrMulCoef (c : twoSpheres.S → E →L[ℝ] E) (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * Jc (c (twoSpheres.discPt (A.center i) (A.ε i) p)) k l

lemma contDiff_ncFrMulCoef {c : twoSpheres.S → E →L[ℝ] E}
    (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (ncFrMulCoef A c i k l) := by
  have h1 : ContDiff ℝ ∞ fun p => c (twoSpheres.discPt (A.center i) (A.ε i) p) :=
    contMDiff_iff_contDiff.1 (hc.comp (contMDiff_discPt twoSpheres_chartsOnto _ _))
  exact contDiff_chiP.mul ((crdL k).contDiff.comp (h1.clm_apply contDiff_const))

lemma tsupport_ncFrMulCoef (c : twoSpheres.S → E →L[ℝ] E) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E)) : tsupport (ncFrMulCoef A c i k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

/-- A zeroth-order coefficient `Z(y) : E → Hom(T_yS, E)` is **smooth in the disc charts**. -/
def NcFrDiscSmooth (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  ∀ (c : twoSpheres.S) (ε : ℝ), 0 < ε → ∀ (e : E) (w : E2), ContDiff ℝ ∞ fun p =>
    Z (twoSpheres.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c (twoSpheres.discPt c ε p)
      (twoSpheres.discPt c ε p) w)

/-- **A zeroth-order coefficient on the cores**: smooth in the disc charts and `0` on the polar
regions and at the nodal points. -/
def NcFrCoreZ (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  NcFrDiscSmooth Z ∧ ∀ y ∈ ncFrPol A, Z y = 0

/-- `Z` is **anti-linear** for `(j, J₀)`: `J₀ ∘ Z(y)e = -Z(y)e ∘ j`. -/
def NcFrAntiZ (J₀ : E →L[ℝ] E) (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  ∀ y e v, J₀ (Z y e v) = -Z y e (twoSpheres.j.J y v)

/-- The form `y ↦ Z(y)(η(y))`. -/
def ncFrZerForm (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) (η : Section E twoSpheres) :
    Form E twoSpheres :=
  fun y => Z y (η y)

/-- `e ↦ Z(y) e (w)`. -/
def ncFrZEval (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) (y : twoSpheres.S) (w : E2) : E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E w).comp (Z y)

/-- The coefficient of `Z` in the disc chart `i`, direction `d`. -/
def ncFrZerCoef (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  chiP p * Jc (ncFrZEval Z (twoSpheres.discPt (A.center i) (A.ε i) p)
    (tangentCoordChange 𝓘(ℝ, E2) (A.center i) (twoSpheres.discPt (A.center i) (A.ε i) p)
      (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) k l

lemma contDiff_ncFrZerCoef {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrDiscSmooth Z)
    (i : Fin A.nd) (d : Fin 2) (k l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (ncFrZerCoef A Z i d k l) :=
  contDiff_chiP.mul ((crdL k).contDiff.comp (hZ (A.center i) (A.ε i) (A.ε_pos i)
    (Module.finBasis ℝ E l) (EuclideanSpace.single d 1)))

lemma tsupport_ncFrZerCoef (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : tsupport (ncFrZerCoef A Z i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

end Coef

/-! ## 2. Multiplication on the section blocks -/

section Mul

variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {c : twoSpheres.S → E →L[ℝ] E} (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c)

/-- The block `(i, k)` of `M_c` on level `n`. -/
def ncFrMulBlock (n : ℕ) (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncFrMulCoef A hc ik.1 ik.2 l)
      (tsupport_ncFrMulCoef A c ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (ik.1, l))

/-- **Multiplication by `c` on the section blocks of level `n`**:
`(M_c v)_{i,k} = ∑_l χ_P · e_k*(c(z_p) e_l) · v_{i,l}`, `0` on the neck blocks. -/
def ncFrMulL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => ncFrMulBlock A δ h0 hmono hc n ik).prod 0

lemma ncFrMulL_snd (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (ncFrMulL A δ h0 hmono hc n v).2 = 0 := rfl

lemma val_ncFrMulL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    H.val ((ncFrMulL A δ h0 hmono hc n v).1 ik) =
      ∑ l, idCC.compMul (ncFrMulCoef A c ik.1 ik.2 l) (H.val (v.1 (ik.1, l))) := by
  change H.val (ncFrMulBlock A δ h0 hmono hc n ik v) = _
  rw [ncFrMulBlock, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_ncFrMulCoef A hc ik.1 ik.2 l)
    (tsupport_ncFrMulCoef A c ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono n) _

lemma coeFn_ncFrMul (v : (blocks A δ h0 hmono) 0) (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (H.val ((ncFrMulL A δ h0 hmono hc 0 v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, ncFrMulCoef A c ik.1 ik.2 l x * H.val (v.1 (ik.1, l)) x := by
  rw [val_ncFrMulL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (ncFrMulCoef A c ik.1 ik.2 l) (H.val (v.1 (ik.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_ncFrMulCoef A hc ik.1 ik.2 l).continuous
      (tsupport_ncFrMulCoef A c ik.1 ik.2 l) (H.val (v.1 (ik.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma blocks_toBase_snd_zero (n : ℕ) {w : (blocks A δ h0 hmono) n} (hw : w.2 = 0) :
    ((blocks A δ h0 hmono).toBase n w).2 = 0 := by
  funext jk
  rw [neck_blocks_toBase, hw]
  exact Prod.ext rfl (map_zero _)

/-- **`M_c` on level `n` agrees with `M_c` on level `0` along the inclusions.** -/
lemma toBase_ncFrMulL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (ncFrMulL A δ h0 hmono hc n v) =
      ncFrMulL A δ h0 hmono hc 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun ik => ?_)
    ((blocks_toBase_snd_zero A δ h0 hmono n (ncFrMulL_snd A δ h0 hmono hc n v)).trans rfl)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ik).trans ?_).trans (val_ncFrMulL A δ h0 hmono hc 0 _ ik).symm
  rw [val_ncFrMulL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma sum_ncFrMulCoef_rep (η : Section E twoSpheres) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ l, ncFrMulCoef A c i k l x * discRep A i l η x =
      discRep A i k (fun y => c y (η y)) x := by
  rw [discRep_const (X := twoSpheres) (fun _ => rfl), Finset.sum_congr rfl fun l _ => by
    rw [discRep_const (X := twoSpheres) (fun _ => rfl)]]
  simp only [ncFrMulCoef]
  rw [← sum_Jc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (c (twoSpheres.discPt (A.center i) (A.ε i) x)) k l *
    crd l (η (twoSpheres.discPt (A.center i) (A.ε i) x))) * this

lemma tcc_const_E (y : twoSpheres.S) (e : E) :
    tangentCoordChange 𝓘(ℝ, E) ((fun _ : twoSpheres.S => q) y) q
      ((fun _ : twoSpheres.S => q) y) e = e :=
  tangentCoordChange_self (mem_extChartAt_source q)

variable {A δ h0 hmono} in
/-- **`M_c` represents `η ↦ cη`** for `c` on the cores. -/
theorem ncFr_isRep_mul (hcc : NcFrCoreMat A c) {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsRep (fun y => c y (η y)) (ncFrMulL A δ h0 hmono hcc.1 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · filter_upwards [coeFn_ncFrMul A δ h0 hmono hcc.1 v (i, k),
      ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
    change H.val ((ncFrMulL A δ h0 hmono hcc.1 0 v).1 (i, k)) x = _
    rw [h1, ← sum_ncFrMulCoef_rep A]
    exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl
  · change (0 : ℝ) = crd k (c (A.node j) (η (A.node j)))
    rw [hcc.zero (node_mem_ncFrPol A j)]
    simp
  · change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp]
    simp only [neckRep, neckConst, tcc_const_E, Pi.zero_apply]
    rw [hcc.zero (node_mem_ncFrPol A j)]
    by_cases hp1 : 0 ≤ p.1
    · rw [hcc.zero (polar_mem_ncFrPol A j (by simpa using hp1))]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (le_of_lt (not_le.1 hp1))]
      simp

include hc in
lemma ncFr_isContSection_mul {η : Section E twoSpheres}
    (hη : IsContSection (fun _ => q) η) :
    IsContSection (X := twoSpheres) (fun _ => q) fun y => c y (η y) := fun x => by
  have hη' := continuous_of_isContSection (X := twoSpheres) (fun _ => rfl) hη
  simp only [tangentCoordChange_self (mem_extChartAt_source q)]
  exact ((ContMDiff.continuous hc).clm_apply hη').continuousAt

lemma ncFr_isMatching_mul (hcc : NcFrCoreMat A c) (η : Section E twoSpheres) :
    IsMatchingSection twoSpheres fun y => c y (η y) := fun x y h => by
  have h1 := pair_mem_ncFrPol A h
  change c x (η x) = c y (η y)
  rw [hcc.zero h1.1, hcc.zero h1.2]
  simp

/-- **`M_c` maps the sections into the sections.** -/
lemma ncFr_mul_mem_sub (hcc : NcFrCoreMat A c) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionsSub A δ h0 hmono) :
    ncFrMulL A δ h0 hmono hcc.1 0 v ∈ sectionsSub A δ h0 hmono := by
  obtain ⟨η, hη, -, hr⟩ := hv
  exact ⟨_, ncFr_isContSection_mul hcc.1 hη, ncFr_isMatching_mul A hcc η, ncFr_isRep_mul hcc hr⟩

/-- A continuous map sending the sections into a closed set sends their closure there. -/
lemma ncFr_closure_mapsTo {Y : Type*} [TopologicalSpace Y] {f : (blocks A δ h0 hmono) 0 → Y}
    (hf : Continuous f) {S : Set Y} (hS : IsClosed S)
    (h : ∀ v ∈ sectionsSub A δ h0 hmono, f v ∈ S) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) : f v ∈ S := by
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set _) := by
    rwa [← Submodule.topologicalClosure_coe]
  have := map_mem_closure hf hv' fun w hw => h w hw
  rwa [hS.closure_eq] at this

/-- **`M_c` maps `H^{3,δ₀}_c` into itself.** -/
theorem ncFr_mul_mem (hcc : NcFrCoreMat A c) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncFrMulL A δ h0 hmono hcc.1 0 v ∈ sectionSpace A δ h0 hmono :=
  ncFr_closure_mapsTo A δ h0 hmono (ncFrMulL A δ h0 hmono hcc.1 0).continuous
    (isClosed_sectionSpace A δ h0 hmono)
    (fun w hw => Submodule.le_topologicalClosure _ (ncFr_mul_mem_sub A δ h0 hmono hcc hw)) hv

/-- **The representatives of a section on the nodal surface are unique.** -/
lemma ncFr_isRep_unique {η : Section E twoSpheres} {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep η v) (hw : IsRep η w) : v = w := by
  refine Prod.ext (funext fun ik => H_ext_ae ((hv.1 ik.1 ik.2).trans (hw.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ?_ (H_ext_ae (((hv.2 jk.1 jk.2).2).trans ((hw.2 jk.1 jk.2).2).symm)))
  exact ((hv.2 jk.1 jk.2).1).trans ((hw.2 jk.1 jk.2).1).symm

/-- **The form representatives on the nodal surface are unique.** -/
lemma ncFr_isFormRep_unique {ξ : Form E twoSpheres} {v w : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) (hw : IsFormRep ξ w) : v = w :=
  Prod.ext (funext fun o => H_ext_ae ((hv.1 o.1 o.2.1 o.2.2).trans (hw.1 o.1 o.2.1 o.2.2).symm))
    (funext fun jk => H_ext_ae ((hv.2 jk.1 jk.2).trans (hw.2 jk.1 jk.2).symm))

/-- **`(1 + c')(1 + c) = 1` gives `(1 + M_{c'})(1 + M_c) = 1` on the section space.** -/
theorem ncFr_mul_inv (hcc : NcFrCoreMat A c) {c' : twoSpheres.S → E →L[ℝ] E}
    (hcc' : NcFrCoreMat A c')
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    (v + ncFrMulL A δ h0 hmono hcc.1 0 v) +
      ncFrMulL A δ h0 hmono hcc'.1 0 (v + ncFrMulL A δ h0 hmono hcc.1 0 v) = v := by
  set L : (blocks A δ h0 hmono) 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    (ContinuousLinearMap.id ℝ _ + ncFrMulL A δ h0 hmono hcc.1 0) +
      (ncFrMulL A δ h0 hmono hcc'.1 0).comp
        (ContinuousLinearMap.id ℝ _ + ncFrMulL A δ h0 hmono hcc.1 0) -
      ContinuousLinearMap.id ℝ _ with hL
  have hz : L v ∈ ({0} : Set _) := by
    refine ncFr_closure_mapsTo A δ h0 hmono L.continuous isClosed_singleton (fun w hw => ?_) hv
    obtain ⟨η, -, -, hr⟩ := hw
    have h1 := hr.add (ncFr_isRep_mul hcc hr)
    have h2 := h1.add (ncFr_isRep_mul hcc' h1)
    have e : ((η + fun y => c y (η y)) + fun y => c' y ((η + fun y => c y (η y)) y)) = η := by
      funext y
      have := congrArg (fun T => T (η y)) (h y)
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
        ContinuousLinearMap.id_apply, map_add] at this
      simp only [Pi.add_apply, map_add]
      convert this using 1
      abel
    rw [e] at h2
    have := ncFr_isRep_unique A δ h0 hmono h2 hr
    change L w = 0
    simp only [hL, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [this, sub_self]
  have hz' : L v = 0 := hz
  simp only [hL, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hz'
  exact sub_eq_zero.1 hz'

end Mul

/-! ## 3. A zeroth-order term, raising the level -/

section Zero

variable {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrDiscSmooth Z)

/-- The block `(i, d, k)` of `K_Z` on level `n`. -/
def ncFrZerBlock (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ l, ((inclH (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + (n + 1) ≤ 3 + n) le_rfl).comp
    (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_ncFrZerCoef A hZ o.1 o.2.1 o.2.2 l)
      (tsupport_ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)))).comp
        (secProjL δ h0 hmono n (o.1, l))

/-- **The zeroth-order term `K_Z`** from the section blocks of level `n` to the fibre blocks of
level `n + 1`, `0` on the neck blocks. -/
def ncFrZerL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => ncFrZerBlock A δ h0 hmono hZ n o).prod 0

lemma val_ncFrZerL (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((ncFrZerL A δ h0 hmono hZ n v).1 o) =
      ∑ l, idCC.compMul (ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))) := by
  change H.val (ncFrZerBlock A δ h0 hmono hZ n o v) = _
  rw [ncFrZerBlock, _root_.sum_apply]
  refine (map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_ncFrZerCoef A hZ o.1 o.2.1 o.2.2 l)
    (tsupport_ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)) _

/-- `K_Z` on level `0`, read in the fibre blocks of level `0`. -/
def ncFrZerB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((fibreBlocks A δ h0 hmono).incl 0).comp (ncFrZerL A δ h0 hmono hZ 0)

lemma ncFrZerB_eq (v : (blocks A δ h0 hmono) 0) :
    ncFrZerB A δ h0 hmono hZ v =
      (fibreBlocks A δ h0 hmono).toBase 1 (ncFrZerL A δ h0 hmono hZ 0 v) := rfl

lemma val_ncFrZerB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    H.val ((ncFrZerB A δ h0 hmono hZ v).1 o) =
      ∑ l, idCC.compMul (ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))) := by
  rw [ncFrZerB_eq, val_fibre_toBase, val_ncFrZerL]

lemma ncFrZerB_snd (v : (blocks A δ h0 hmono) 0) : (ncFrZerB A δ h0 hmono hZ v).2 = 0 := by
  rw [ncFrZerB_eq]
  funext jk
  rw [fibre_toBase_snd]
  exact map_zero _

/-- **`K_Z` on level `n` agrees with `K_Z` on level `0` along the inclusions.** -/
lemma toBase_ncFrZerL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncFrZerL A δ h0 hmono hZ n v) =
      ncFrZerB A δ h0 hmono hZ ((blocks A δ h0 hmono).toBase n v) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · refine ((val_fibre_toBase (n + 1) _ o).trans ?_).trans (val_ncFrZerB A δ h0 hmono hZ _ o).symm
    rw [val_ncFrZerL]
    exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]
  · rw [val_fibreNeck_toBase, ncFrZerB_snd]
    exact (map_zero (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)))).trans
      (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm

lemma coeFn_ncFrZerB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val ((ncFrZerB A δ h0 hmono hZ v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, ncFrZerCoef A Z o.1 o.2.1 o.2.2 l x * H.val (v.1 (o.1, l)) x := by
  rw [val_ncFrZerB]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul
      (contDiff_ncFrZerCoef A hZ o.1 o.2.1 o.2.2 l).continuous
      (tsupport_ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma sum_ncFrZerCoef_rep (η : Section E twoSpheres) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ l, ncFrZerCoef A Z i d k l x * discRep A i l η x =
      formDiscRep A i d k (ncFrZerForm Z η) x := by
  rw [Finset.sum_congr rfl fun l _ => by rw [discRep_const (X := twoSpheres) (fun _ => rfl)]]
  simp only [formDiscRep, formAt_of_const (X := twoSpheres) (u := fun _ => q) (q := q)
    (fun _ => rfl), ncFrZerForm, ncFrZerCoef, ContinuousLinearMap.comp_apply]
  set y := twoSpheres.discPt (A.center i) (A.ε i) x
  set w := tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1)
  have e : ∑ l, Jc (ncFrZEval Z y w) k l * crd l (η y) = crd k (Z y (η y) w) :=
    sum_Jc (ncFrZEval Z y w) k (η y)
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (ncFrZEval Z y w) k l * crd l (η y)) * this

variable {A δ h0 hmono} in
/-- **`K_Z` represents `η ↦ Zη`** for `Z` on the cores. -/
theorem ncFr_isFormRep_zer (hZc : NcFrCoreZ A Z) {η : Section E twoSpheres}
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsFormRep (ncFrZerForm Z η) (ncFrZerB A δ h0 hmono hZc.1 v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_ncFrZerB A δ h0 hmono hZc.1 v (i, d, k),
      ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
    change H.val ((ncFrZerB A δ h0 hmono hZc.1 v).1 (i, d, k)) x = _
    rw [h1, ← sum_ncFrZerCoef_rep A]
    exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl
  · have e0 : formNeckRep A j k (ncFrZerForm Z η) = 0 := by
      funext p
      by_cases hp : A.s0 j ≤ p.1
      · have hz := hZc.2 _ (polar_mem_ncFrPol A j hp)
        simp only [formNeckRep, NodalSurface.formInPolar, ncFrZerForm, hz,
          _root_.zero_apply, Pi.zero_apply]
        refine mul_eq_zero_of_right _ ?_
        erw [_root_.zero_apply, map_zero]
        exact map_zero (crd k)
      · have h : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hp])
        simp [formNeckRep, h]
    change (H.val ((ncFrZerB A δ h0 hmono hZc.1 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [ncFrZerB_snd, e0]
    filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with x hx
    exact hx

/-- **For `Z` anti-linear, `K_Z` maps `H^{3,δ₀}_c` into the fibre.** -/
theorem ncFr_zer_mem (J : AlmostComplexStructure E Q) (hZc : NcFrCoreZ A Z)
    (hA : NcFrAntiZ (J.J q) Z) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncFrZerB A δ h0 hmono hZc.1 v ∈ fibreSpace J A δ h0 hmono := by
  refine ncFr_closure_mapsTo A δ h0 hmono (ncFrZerB A δ h0 hmono hZc.1).continuous
    (isClosed_fibreSpace J A δ h0 hmono) (fun w hw => ?_) hv
  obtain ⟨η, -, -, hr⟩ := hw
  refine formsSub_le J A δ h0 hmono ⟨ncFrZerForm Z η, fun x _ => ?_, ncFr_isFormRep_zer hZc hr⟩
  exact (NodalSurface.mem_antiLinearForms J twoSpheres).2 fun w => hA x (η x) w

end Zero

/-! ## 4. The sc-isomorphism `1 + M_c` and the sc⁺-operator `K_Z` -/

section Sc

variable (J : AlmostComplexStructure E Q) {q : Q}
  (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : SectionsDense A δ h0 hmono)
  (hF : FormsDense J A δ h0 hmono)

local notation "SS" => sectionSc A δ h0 hmono hD
local notation "FS" => fibreSc J A δ h0 hmono hF

lemma ncFr_secSc_coe_toBase (m : ℕ) (x : SS m) :
    ((SS).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  (blocks A δ h0 hmono).ofSubspaceScale_coe_toBase (isClosed_sectionSpace A δ h0 hmono) m x

lemma ncFr_fibSc_coe_toBase (m : ℕ) (x : FS m) :
    ((FS).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  (fibreBlocks A δ h0 hmono).ofSubspaceScale_coe_toBase (isClosed_fibreSpace J A δ h0 hmono) m x

lemma ncFr_secSc_ext {m : ℕ} {x y : SS m}
    (h : (blocks A δ h0 hmono).toBase m x.1 = (blocks A δ h0 hmono).toBase m y.1) : x = y :=
  (SS).toBase_injective m
    (Subtype.ext (by rw [ncFr_secSc_coe_toBase, ncFr_secSc_coe_toBase]; exact h))

lemma ncFr_fibSc_ext {m : ℕ} {x y : FS m}
    (h : (fibreBlocks A δ h0 hmono).toBase m x.1 = (fibreBlocks A δ h0 hmono).toBase m y.1) :
    x = y :=
  (FS).toBase_injective m
    (Subtype.ext (by rw [ncFr_fibSc_coe_toBase, ncFr_fibSc_coe_toBase]; exact h))

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcFrCoreMat A c) (hc' : NcFrCoreMat A c')

/-- `1 + M_c` on the blocks of level `m`. -/
def ncFrOneMul (m : ℕ) : (blocks A δ h0 hmono) m →L[ℝ] (blocks A δ h0 hmono) m :=
  ContinuousLinearMap.id ℝ _ + ncFrMulL A δ h0 hmono hc.1 m

lemma toBase_ncFrOneMul (m : ℕ) (v : (blocks A δ h0 hmono) m) :
    (blocks A δ h0 hmono).toBase m (ncFrOneMul A δ h0 hmono hc m v) =
      ncFrOneMul A δ h0 hmono hc 0 ((blocks A δ h0 hmono).toBase m v) := by
  simp only [ncFrOneMul, _root_.add_apply, ContinuousLinearMap.id_apply, map_add,
    toBase_ncFrMulL]

/-- `1 + M_c` on level `m` of the section space. -/
def ncFrMulLvl (m : ℕ) : SS m →L[ℝ] SS m :=
  ((ncFrOneMul A δ h0 hmono hc m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (ncFrOneMul A δ h0 hmono hc m x.1) ∈
        sectionSpace A δ h0 hmono
      rw [toBase_ncFrOneMul]
      exact Submodule.add_mem _ x.2 (ncFr_mul_mem A δ h0 hmono hc x.2)

lemma ncFrMulLvl_val (m : ℕ) (x : SS m) :
    (ncFrMulLvl A δ h0 hmono hD hc m x).1 = ncFrOneMul A δ h0 hmono hc m x.1 := rfl

include hc hc' in
lemma ncFrMulLvl_inv
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E) (m : ℕ) (x : SS m) :
    ncFrMulLvl A δ h0 hmono hD hc' m (ncFrMulLvl A δ h0 hmono hD hc m x) = x :=
  ncFr_secSc_ext A δ h0 hmono hD (by
    rw [ncFrMulLvl_val, toBase_ncFrOneMul, ncFrMulLvl_val, toBase_ncFrOneMul]
    exact ncFr_mul_inv A δ h0 hmono hc hc' h x.2)

/-- **`1 + M_c` is an sc-isomorphism of `H^{3,δ₀}_c`**, with inverse `1 + M_{c'}`, for
`(1 + c')(1 + c) = (1 + c)(1 + c') = 1`. -/
def ncFrMulSc
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
      ContinuousLinearMap.id ℝ E) : ScIso SS SS where
  lvl m := ContinuousLinearEquiv.equivOfInverse (ncFrMulLvl A δ h0 hmono hD hc m)
    (ncFrMulLvl A δ h0 hmono hD hc' m) (ncFrMulLvl_inv A δ h0 hmono hD hc hc' h m)
    (ncFrMulLvl_inv A δ h0 hmono hD hc' hc h' m)
  incl_comm m x := ncFr_secSc_ext A δ h0 hmono hD (by
    change (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m
      (ncFrMulLvl A δ h0 hmono hD hc (m + 1) x).1) =
        (blocks A δ h0 hmono).toBase m (ncFrMulLvl A δ h0 hmono hD hc m ((SS).incl m x)).1
    rw [show (blocks A δ h0 hmono).toBase m ((blocks A δ h0 hmono).incl m
      (ncFrMulLvl A δ h0 hmono hD hc (m + 1) x).1) = (blocks A δ h0 hmono).toBase (m + 1)
        (ncFrMulLvl A δ h0 hmono hD hc (m + 1) x).1 from rfl, ncFrMulLvl_val, ncFrMulLvl_val,
      toBase_ncFrOneMul, toBase_ncFrOneMul]
    rfl)

lemma ncFrMulSc_zero_val
    (h : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
      ContinuousLinearMap.id ℝ E)
    (h' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
      ContinuousLinearMap.id ℝ E) (x : SS 0) :
    (ncFrMulSc A δ h0 hmono hD hc hc' h h' 0 x).1 = x.1 + ncFrMulL A δ h0 hmono hc.1 0 x.1 := rfl

variable {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrCoreZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

include hZa in
/-- `K_Z` on level `m`, into level `m + 1` of the fibre. -/
def ncFrZerLvl (m : ℕ) : SS m →L[ℝ] FS (m + 1) :=
  ((ncFrZerL A δ h0 hmono hZ.1 m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (fibreBlocks A δ h0 hmono).toBase (m + 1) (ncFrZerL A δ h0 hmono hZ.1 m x.1) ∈
        fibreSpace J A δ h0 hmono
      rw [toBase_ncFrZerL]
      exact ncFr_zer_mem A δ h0 hmono J hZ hZa x.2

lemma toBase_ncFrZerLvl (m : ℕ) (x : SS m) :
    (fibreBlocks A δ h0 hmono).toBase (m + 1) (ncFrZerLvl J A δ h0 hmono hD hF hZ hZa m x).1 =
      ncFrZerB A δ h0 hmono hZ.1 ((blocks A δ h0 hmono).toBase m x.1) :=
  toBase_ncFrZerL A δ h0 hmono hZ.1 m x.1

/-- **`K_Z` is an sc⁺-operator** `H^{3,δ₀}_c → H^{2,δ₀}`. -/
def ncFrZerSc : ScPlus SS FS where
  lvl m := ncFrZerLvl J A δ h0 hmono hD hF hZ hZa m
  incl_comm m x := ncFr_fibSc_ext J A δ h0 hmono hF (m := m + 1) (by
    change (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (ncFrZerLvl J A δ h0 hmono hD hF hZ hZa (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase (m + 1)
          (ncFrZerLvl J A δ h0 hmono hD hF hZ hZa m ((SS).incl m x)).1
    rw [show (fibreBlocks A δ h0 hmono).toBase (m + 1) ((fibreBlocks A δ h0 hmono).incl (m + 1)
      (ncFrZerLvl J A δ h0 hmono hD hF hZ hZa (m + 1) x).1) =
        (fibreBlocks A δ h0 hmono).toBase (m + 1 + 1)
          (ncFrZerLvl J A δ h0 hmono hD hF hZ hZa (m + 1) x).1 from rfl,
      toBase_ncFrZerLvl, toBase_ncFrZerLvl]
    rfl)

lemma ncFrZerSc_zero_val (x : SS 0) :
    ((ncFrZerSc J A δ h0 hmono hD hF hZ hZa).toScOperator 0 x).1 =
      ncFrZerB A δ h0 hmono hZ.1 x.1 := rfl

end Sc

end GWMemoir
