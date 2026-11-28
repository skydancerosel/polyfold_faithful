import GWMemoir.LevelRegularitySphere

/-!
# Cauchy–Riemann operators with variable coefficients on the three-pointed sphere: the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118): the linearizations `D₃f(η)` at smooth `η ≠ 0` are Cauchy–Riemann operators
`ξ ↦ Γ⁻¹ ½ (dξ + J(w) dξ j) + (zeroth order)ξ`, `w = u + η`, with a complex structure `J(w(z))`
varying with `z` even at a constant centre `u ≡ q` (design `GW-NONCONST-DESIGN.md`, P4).  This file
builds, on the section and fibre blocks of `sphere3` at a constant map, the two operators from
which these are assembled.

* **`mulSecL n C`**: multiplication by a smooth matrix function `C : S² → End E` on the section
  blocks of level `n`, `(Cv)_{i,k} = ∑_l χ · e_k*(C(z_p) e_l) · v_{i,l}`.  It represents
  `η ↦ Cη` (`isRep_mulSec`), maps `H^{3,δ₀}_c(S², u*TQ)` into itself (`mulSec_mem`), and
  `C' C = 1` gives `M_{C'} M_C = 1` there (`mulSec_mulSec`).
* **`zerOpL n Z`**: a zeroth-order term `ξ ↦ Z ξ`, `Z(y) : E → Hom(T_yS², E)` smooth in the disc
  charts (`IsDiscSmooth`), from the section blocks of level `n` (class `(3+n, δ_n)`) to the fibre
  blocks of level `n + 1` (class `(3+n, δ_{n+1})`): it raises the level, since it loses no
  derivative and the cut-off of the disc charts absorbs any weight.  It represents `ξ ↦ Zξ`
  (`isFormRep_zerOp`) and, for `Z` anti-linear, maps the section space into the fibre
  (`zerOp_mem`).
* Both agree with their level-`0` versions along the inclusions (`toBase_mulSecL`,
  `toBase_zerOpL`).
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

/-! ## 1. Coefficients in the disc charts -/

section Coef

variable {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))

/-- A matrix function `C : S² → End E` is **smooth**. -/
def IsSmoothMat (C : sphere3.S → E →L[ℝ] E) : Prop := ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ C

/-- The coefficient of multiplication by `C` in the disc chart `i`: `χ · e_k*(C(z_p) e_l)`. -/
def mulCoef (C : sphere3.S → E →L[ℝ] E) (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * Jc (C (sphere3.discPt (A.center i) (A.ε i) p)) k l

lemma contDiff_mulCoef {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (mulCoef A C i k l) := by
  have h1 : ContDiff ℝ ∞ fun p => C (sphere3.discPt (A.center i) (A.ε i) p) :=
    contMDiff_iff_contDiff.1 (hC.comp (contMDiff_discPt sphere3_chartsOnto _ _))
  exact contDiff_chiP.mul ((crdL k).contDiff.comp (h1.clm_apply contDiff_const))

lemma tsupport_mulCoef (C : sphere3.S → E →L[ℝ] E) (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E)) :
    tsupport (mulCoef A C i k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

/-- A zeroth-order coefficient `Z(y) : E → Hom(T_yS², E)` is **smooth in the disc charts**: read
in the disc chart at `c` of scale `ε`, `p ↦ Z(z_p) e (T_{c→z_p} w)` is smooth. -/
def IsDiscSmooth (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  ∀ (c : sphere3.S) (ε : ℝ), 0 < ε → ∀ (e : E) (w : E2), ContDiff ℝ ∞ fun p =>
    Z (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p)
      (sphere3.discPt c ε p) w)

/-- `Z` is **anti-linear** for `(j, J₀)`: `J₀ ∘ Z(y)e = -Z(y)e ∘ j`. -/
def IsAntiZ (J₀ : E →L[ℝ] E) (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  ∀ y e v, J₀ (Z y e v) = -Z y e (sphere3.j.J y v)

/-- The form `y ↦ Z(y)(η(y))`. -/
def zerForm (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) (η : Section E sphere3) : Form E sphere3 :=
  fun y => Z y (η y)

/-- `e ↦ Z(y) e (w)`. -/
def zEval (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) (y : sphere3.S) (w : E2) : E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E w).comp (Z y)

/-- The coefficient of `Z` in the disc chart `i`, direction `d`:
`χ · e_k*(Z(z_p) e_l (T_{zᵢ → z_p} ∂_d))`. -/
def zerCoef (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  chiP p * Jc (zEval Z (sphere3.discPt (A.center i) (A.ε i) p)
    (tangentCoordChange 𝓘(ℝ, E2) (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
      (sphere3.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) k l

lemma contDiff_zerCoef {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : IsDiscSmooth Z) (i : Fin A.nd)
    (d : Fin 2) (k l : Fin (Module.finrank ℝ E)) : ContDiff ℝ ∞ (zerCoef A Z i d k l) :=
  contDiff_chiP.mul ((crdL k).contDiff.comp (hZ (A.center i) (A.ε i) (A.ε_pos i)
    (Module.finBasis ℝ E l) (EuclideanSpace.single d 1)))

lemma tsupport_zerCoef (Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E) (i : Fin A.nd) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E)) : tsupport (zerCoef A Z i d k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

lemma isDiscSmooth_add {Z Z' : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (h : IsDiscSmooth Z)
    (h' : IsDiscSmooth Z') : IsDiscSmooth (Z + Z') := fun c ε hε e w =>
  (h c ε hε e w).add (h' c ε hε e w)

lemma isDiscSmooth_neg {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (h : IsDiscSmooth Z) :
    IsDiscSmooth (-Z) := fun c ε hε e w => (h c ε hε e w).neg

lemma isAntiZ_add {J₀ : E →L[ℝ] E} {Z Z' : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (h : IsAntiZ J₀ Z)
    (h' : IsAntiZ J₀ Z') : IsAntiZ J₀ (Z + Z') := fun y e v => by
  simp only [Pi.add_apply, add_apply, map_add, h y e v, h' y e v, neg_add]

lemma isAntiZ_neg {J₀ : E →L[ℝ] E} {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (h : IsAntiZ J₀ Z) :
    IsAntiZ J₀ (-Z) := fun y e v => by
  simp only [Pi.neg_apply, neg_apply, map_neg, h y e v]

end Coef

/-! ## 2. Multiplication by a matrix function on the section blocks -/

section Mul

variable {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)

/-- The block `(i, k)` of `M_C` on level `n`. -/
def mulBlockL (n : ℕ) (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_mulCoef A hC ik.1 ik.2 l)
      (tsupport_mulCoef A C ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (ik.1, l))

/-- **Multiplication by `C` on the section blocks of level `n`**:
`(M_C v)_{i,k} = ∑_l χ · e_k*(C(z_p) e_l) · v_{i,l}`, `0` on the neck blocks. -/
def mulSecL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => mulBlockL A δ h0 hmono hC n ik).prod 0

lemma val_mulSecL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    H.val ((mulSecL A δ h0 hmono hC n v).1 ik) =
      ∑ l, idCC.compMul (mulCoef A C ik.1 ik.2 l) (H.val (v.1 (ik.1, l))) := by
  change H.val (mulBlockL A δ h0 hmono hC n ik v) = _
  rw [mulBlockL, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_mulCoef A hC ik.1 ik.2 l) (tsupport_mulCoef A C ik.1 ik.2 l)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma coeFn_mulSec (v : (blocks A δ h0 hmono) 0) (ik : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (H.val ((mulSecL A δ h0 hmono hC 0 v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, mulCoef A C ik.1 ik.2 l x * H.val (v.1 (ik.1, l)) x := by
  rw [val_mulSecL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (mulCoef A C ik.1 ik.2 l) (H.val (v.1 (ik.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_mulCoef A hC ik.1 ik.2 l).continuous
      (tsupport_mulCoef A C ik.1 ik.2 l) (H.val (v.1 (ik.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **`M_C` on level `n` agrees with `M_C` on level `0` along the inclusions.** -/
lemma toBase_mulSecL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (mulSecL A δ h0 hmono hC n v) =
      mulSecL A δ h0 hmono hC 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ik).trans ?_).trans (val_mulSecL A δ h0 hmono hC 0 _ ik).symm
  rw [val_mulSecL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma sum_mulCoef_rep (η : Section E sphere3) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E))
    (x : ℝ × ℝ) :
    ∑ l, mulCoef A C i k l x * discRep A i l η x = discRep A i k (fun y => C y (η y)) x := by
  rw [discRep_const (X := sphere3) (fun _ => rfl), Finset.sum_congr rfl fun l _ => by
    rw [discRep_const (X := sphere3) (fun _ => rfl)]]
  simp only [mulCoef]
  rw [← sum_Jc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (C (sphere3.discPt (A.center i) (A.ε i) x)) k l *
    crd l (η (sphere3.discPt (A.center i) (A.ε i) x))) * this

/-- **`M_C` represents `η ↦ Cη`.** -/
theorem isRep_mulSec {η : Section E sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsRep (fun y => C y (η y)) (mulSecL A δ h0 hmono hC 0 v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_mulSec A δ h0 hmono hC v (i, k),
    ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((mulSecL A δ h0 hmono hC 0 v).1 (i, k)) x = _
  rw [h1, ← sum_mulCoef_rep A]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

include hC in
lemma isContSection_mul {η : Section E sphere3} (hc : IsContSection (fun _ => q) η) :
    IsContSection (X := sphere3) (fun _ => q) fun y => C y (η y) := fun x => by
  have hη := continuous_of_isContSection (X := sphere3) (fun _ => rfl) hc
  simp only [tangentCoordChange_self (mem_extChartAt_source q)]
  exact ((ContMDiff.continuous hC).clm_apply hη).continuousAt

/-- **`M_C` maps `H^{3,δ₀}_c(S², u*TQ)` into itself.** -/
theorem mulSec_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    mulSecL A δ h0 hmono hC 0 v ∈ sectionSpace A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv ⊢
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isContSection_mul hC hc, fun x y h => absurd h (notMem_empty _),
    isRep_mulSec A δ h0 hmono hC hr⟩

/-- **`C' C = 1` gives `M_{C'} M_C = 1` on the section space.** -/
theorem mulSec_mulSec {C' : sphere3.S → E →L[ℝ] E} (hC' : IsSmoothMat C')
    (h : ∀ y, (C' y).comp (C y) = ContinuousLinearMap.id ℝ E) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    mulSecL A δ h0 hmono hC' 0 (mulSecL A δ h0 hmono hC 0 v) = v := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  have h2 := isRep_mulSec A δ h0 hmono hC' (isRep_mulSec A δ h0 hmono hC hr)
  have e : (fun y => C' y (C y (η y))) = η := funext fun y => by
    have := congrArg (fun T => T (η y)) (h y)
    simpa using this
  have h3 : IsRep η (mulSecL A δ h0 hmono hC' 0 (mulSecL A δ h0 hmono hC 0 v)) := by
    convert h2 using 1; exact e.symm
  exact isRep_unique rfl h3 hr

end Mul

/-! ## 3. A zeroth-order term, raising the level -/

section Zero

variable {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : IsDiscSmooth Z)

/-- The block `(i, d, k)` of `K_Z` on level `n`. -/
def zerBlockL (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ l, ((inclH (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))
      (by omega : 2 + (n + 1) ≤ 3 + n) le_rfl).comp
    (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_zerCoef A hZ o.1 o.2.1 o.2.2 l)
      (tsupport_zerCoef A Z o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)))).comp
        (secProjL δ h0 hmono n (o.1, l))

/-- **The zeroth-order term `K_Z`** from the section blocks of level `n`, class `(3+n, δ_n)`, to
the fibre blocks of level `n + 1`, class `(3+n, δ_{n+1})`:
`(K_Z v)_{i,d,k} = ∑_l χ · e_k*(Z(z_p) e_l ∂_d) · v_{i,l}`, `0` on the neck blocks. -/
def zerOpL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => zerBlockL A δ h0 hmono hZ n o).prod 0

lemma val_zerOpL (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((zerOpL A δ h0 hmono hZ n v).1 o) =
      ∑ l, idCC.compMul (zerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))) := by
  change H.val (zerBlockL A δ h0 hmono hZ n o v) = _
  rw [zerBlockL, _root_.sum_apply]
  refine (map_sum (valCLM (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1))) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_zerCoef A hZ o.1 o.2.1 o.2.2 l)
    (tsupport_zerCoef A Z o.1 o.2.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono (n + 1)) _

/-- `K_Z` on level `0`, read in the fibre blocks of level `0`. -/
def zerOpB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((fibreBlocks A δ h0 hmono).incl 0).comp (zerOpL A δ h0 hmono hZ 0)

lemma zerOpB_eq (v : (blocks A δ h0 hmono) 0) :
    zerOpB A δ h0 hmono hZ v = (fibreBlocks A δ h0 hmono).toBase 1 (zerOpL A δ h0 hmono hZ 0 v) :=
  rfl

lemma val_zerOpB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    H.val ((zerOpB A δ h0 hmono hZ v).1 o) =
      ∑ l, idCC.compMul (zerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))) := by
  rw [zerOpB_eq, val_fibre_toBase, val_zerOpL]

/-- **`K_Z` on level `n` agrees with `K_Z` on level `0` along the inclusions.** -/
lemma toBase_zerOpL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (zerOpL A δ h0 hmono hZ n v) =
      zerOpB A δ h0 hmono hZ ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase (n + 1) _ o).trans ?_).trans (val_zerOpB A δ h0 hmono hZ _ o).symm
  rw [val_zerOpL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma coeFn_zerOpB (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val ((zerOpB A δ h0 hmono hZ v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, zerCoef A Z o.1 o.2.1 o.2.2 l x * H.val (v.1 (o.1, l)) x := by
  rw [val_zerOpB]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (zerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_zerCoef A hZ o.1 o.2.1 o.2.2 l).continuous
      (tsupport_zerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma sum_zerCoef_rep (η : Section E sphere3) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    ∑ l, zerCoef A Z i d k l x * discRep A i l η x = formDiscRep A i d k (zerForm Z η) x := by
  rw [Finset.sum_congr rfl fun l _ => by rw [discRep_const (X := sphere3) (fun _ => rfl)]]
  simp only [formDiscRep, formAt_of_const (X := sphere3) (u := fun _ => q) (q := q)
    (fun _ => rfl), zerForm, zerCoef, ContinuousLinearMap.comp_apply]
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y (EuclideanSpace.single d 1)
  have e : ∑ l, Jc (zEval Z y w) k l * crd l (η y) = crd k (Z y (η y) w) :=
    sum_Jc (zEval Z y w) k (η y)
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (Jc (zEval Z y w) k l * crd l (η y)) * this

/-- **`K_Z` represents `η ↦ Zη`.** -/
theorem isFormRep_zerOp {η : Section E sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsFormRep (zerForm Z η) (zerOpB A δ h0 hmono hZ v) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_zerOpB A δ h0 hmono hZ v (i, d, k),
    ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((zerOpB A δ h0 hmono hZ v).1 (i, d, k)) x = _
  rw [h1, ← sum_zerCoef_rep A]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

/-- **For `Z` anti-linear, `K_Z` maps `H^{3,δ₀}_c(S², u*TQ)` into the fibre.** -/
theorem zerOp_mem (J : AlmostComplexStructure E Q) (hA : IsAntiZ (J.J q) Z)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    zerOpB A δ h0 hmono hZ v ∈ fibreSpace J A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono] at hv
  obtain ⟨η, -, -, hr⟩ := hv
  refine formsSub_le J A δ h0 hmono ⟨zerForm Z η, fun x _ => ?_,
    isFormRep_zerOp A δ h0 hmono hZ hr⟩
  exact (NodalSurface.mem_antiLinearForms J sphere3).2 fun w => hA x (η x) w

end Zero

/-! ## 4. A variable complex structure in the derivative part, by conjugation -/

section Conj

variable (J₀ : E →L[ℝ] E)

/-- **`∂̄_J ξ = ½ (dξ + J ∘ dξ ∘ j)`** for a complex structure `J(y)` on `E` varying with
`y ∈ S²` (for `J(y) = J(w(y))`, `w = u + η`, the leading part of `D₃f(η)`). -/
def dbarVar (Jv : sphere3.S → E →L[ℝ] E) (ξ : Section E sphere3) : Form E sphere3 :=
  fun y => (1 / 2 : ℝ) • (dForm ξ y + (Jv y).comp ((dForm ξ y).comp (sphere3.j.J y)))

/-- The derivative `dC_y : T_yS² → End E` of a matrix function. -/
def dC (C : sphere3.S → E →L[ℝ] E) (y : sphere3.S) : E2 →L[ℝ] E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) C y

/-- `e ↦ (v ↦ dC_y(v) e)`. -/
def dCflip (C : sphere3.S → E →L[ℝ] E) (y : sphere3.S) : E →L[ℝ] E2 →L[ℝ] E := (dC C y).flip

/-- **The zeroth-order term of the conjugation**: `Z_C(y) e = ½ (dC_y(·) e + J₀ dC_y(j ·) e)`, the
anti-linear part of `d(Ce)`. -/
def zConj (C : sphere3.S → E →L[ℝ] E) (y : sphere3.S) : E →L[ℝ] E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • (dCflip C y + (ContinuousLinearMap.compL ℝ E2 E E J₀).comp
    ((ContinuousLinearMap.precomp E (sphere3.j.J y)).comp (dCflip C y)))

lemma zConj_apply (C : sphere3.S → E →L[ℝ] E) (y : sphere3.S) (e : E) (v : E2) :
    zConj J₀ C y e v = (1 / 2 : ℝ) • (dC C y v e + J₀ (dC C y (sphere3.j.J y v) e)) := rfl

variable {C : sphere3.S → E →L[ℝ] E} (hC : IsSmoothMat C)

include hC in
lemma mfderiv_apply_const (y : sphere3.S) (e : E) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y' => C y' e) y v = dC C y v e := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E →L[ℝ] E)) (I'' := 𝓘(ℝ, E)) y
    (ContinuousLinearMap.apply ℝ E e).mdifferentiableAt ((hC y).mdifferentiableAt (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact congrArg (fun L => L v) h

lemma discPt_center (y : sphere3.S) : sphere3.discPt y 1 (0, 1 / 2) = y := by
  have h : sphere3.place y 1 (0, 1 / 2) = extChartAt 𝓘(ℝ, E2) y y := by
    ext i; fin_cases i <;> simp [NodalSurface.place]
  change (extChartAt 𝓘(ℝ, E2) y).symm (sphere3.place y 1 (0, 1 / 2)) = y
  rw [h]
  exact (extChartAt 𝓘(ℝ, E2) y).left_inv (mem_extChartAt_source y)

lemma contDiff_comp_discPt' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : sphere3.S → F}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) (c : sphere3.S) (ε : ℝ) :
    ContDiff ℝ ∞ fun p => f (sphere3.discPt c ε p) :=
  contMDiff_iff_contDiff.1 (hf.comp (contMDiff_discPt sphere3_chartsOnto _ _))

include hC in
/-- **The product rule**: `d(Cξ) = (dC) ξ + C dξ`. -/
theorem dForm_mul {ξ : sphere3.S → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (y : sphere3.S) :
    dForm (X := sphere3) (fun y => C y (ξ y)) y =
      dCflip C y (ξ y) + (C y).comp (dForm (X := sphere3) ξ y) := by
  have hCd := contDiff_comp_discPt' hC y 1
  have hξd := contDiff_comp_discPt' hξ y 1
  have hd1 : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p) (ξ (sphere3.discPt y 1 p)))
      (0, 1 / 2) := (hCd.clm_apply hξd).differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p) (ξ y)) (0, 1 / 2) :=
    (hCd.clm_apply contDiff_const).differentiable (by simp) _
  have hd3 : DifferentiableAt ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2) :=
    hξd.differentiable (by simp) _
  have hCD : DifferentiableAt ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2) :=
    hCd.differentiable (by simp) _
  obtain ⟨-, h1⟩ := mfderiv_of_disc (f := fun y => C y (ξ y)) sphere3_chartsOnto one_ne_zero hd1
  obtain ⟨-, h2⟩ := mfderiv_of_disc (f := fun y' => C y' (ξ y)) sphere3_chartsOnto one_ne_zero hd2
  obtain ⟨-, h3⟩ := mfderiv_of_disc (f := ξ) sphere3_chartsOnto one_ne_zero hd3
  have f1 := (hCD.hasFDerivAt.clm_apply hd3.hasFDerivAt).fderiv
  have f2 := (hCD.hasFDerivAt.clm_apply (hasFDerivAt_const (ξ y) ((0 : ℝ) , (1 / 2 : ℝ)))).fderiv
  refine E2_ext fun d => ?_
  have e1 := h1 d
  have e2 := h2 d
  have e3 := h3 d
  have htc : tangentCoordChange 𝓘(ℝ, E2) (y : sphere3.S) y y (EuclideanSpace.single d 1) =
      EuclideanSpace.single d 1 := tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y)
  rw [discPt_center, inv_one, one_smul] at e1 e2 e3
  erw [htc] at e1 e2 e3
  rw [f1, discPt_center] at e1
  rw [f2, discPt_center] at e2
  have e4 := mfderiv_apply_const hC y (ξ y) (EuclideanSpace.single d 1)
  have hmid : ((C y).comp (fderiv ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2)) +
      (fderiv ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) =
      ((C y).comp (0 : ℝ × ℝ →L[ℝ] E) +
        (fderiv ℝ (fun p => C (sphere3.discPt y 1 p)) (0, 1 / 2)).flip (ξ y)) (dir2 d) +
        C y (fderiv ℝ (fun p => ξ (sphere3.discPt y 1 p)) (0, 1 / 2) (dir2 d)) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
    abel
  exact e1.trans (hmid.trans (congrArg₂ (· + ·) (e2.symm.trans e4) (congrArg (C y) e3.symm)))

variable {J₀}

include hC in
/-- **The conjugation identity**: if `J₀ C = C J`, then
`½ (d(Cξ) + J₀ d(Cξ) j) = C · ½ (dξ + J dξ j) + Z_C ξ`. So `C ∂̄_J ξ = ∂̄_{J₀}(Cξ) - Z_C ξ`: a
variable complex structure `J = C⁻¹ J₀ C` in the derivative part is the constant one after the
change of frame `C`, up to the zeroth-order term `Z_C`. -/
theorem projF_dForm_mul {ξ : sphere3.S → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)
    {Jv : sphere3.S → E →L[ℝ] E} (hJ : ∀ y, J₀.comp (C y) = (C y).comp (Jv y)) (y : sphere3.S) :
    projF J₀ (dForm (X := sphere3) fun y => C y (ξ y)) y =
      (C y).comp (dbarVar Jv ξ y) + zConj J₀ C y (ξ y) := by
  have h := dForm_mul hC hξ y
  have hJv := fun w => congrArg (fun T => T w) (hJ y)
  simp only [ContinuousLinearMap.comp_apply] at hJv
  have hL : projF J₀ (dForm (X := sphere3) fun y => C y (ξ y)) y = (1 / 2 : ℝ) •
      (dForm (X := sphere3) (fun y => C y (ξ y)) y + J₀.comp ((dForm (X := sphere3)
        (fun y => C y (ξ y)) y).comp (sphere3.j.J y))) := rfl
  rw [hL, h]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, dbarVar,
    zConj_apply, dCflip, ContinuousLinearMap.flip_apply, hJv]
  module

variable (J₀) in
include hC in
/-- **`Z_C` is anti-linear** for `(j, J₀)` when `J₀² = -1`. -/
theorem isAntiZ_zConj (hJ₀ : ∀ v, J₀ (J₀ v) = -v) : IsAntiZ J₀ (zConj J₀ C) := by
  intro y e v
  have hjj : sphere3.j.J y (sphere3.j.J y v) = -v := sphere3.j.J_J y v
  simp only [zConj_apply, map_smul, map_add, hJ₀, hjj, map_neg, neg_apply]
  module

/-- `L w = ∑_d w_d L(∂_d)`. -/
lemma clm_E2_expand {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E2 →L[ℝ] F)
    (w : E2) : L w = ∑ d : Fin 2, w d • L (EuclideanSpace.single d 1) := by
  conv_lhs => rw [← single_add_single_eq w, single_eq_smul 0 (w 0), single_eq_smul 1 (w 1)]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul]

variable (J₀) in
include hC in
/-- **`Z_C` is smooth in the disc charts.** -/
theorem isDiscSmooth_zConj : IsDiscSmooth (zConj J₀ C) := by
  intro c ε hε e w
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => C (sphere3.discPt c ε p) e
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_infty_iff_fderiv.1 ((contDiff_comp_discPt' hC c ε).clm_apply contDiff_const)).2
  have hm : ∀ p (w' : E2), dC C (sphere3.discPt c ε p)
      (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p) (sphere3.discPt c ε p) w') e =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => C (sphere3.discPt c ε p) e) p :=
      ((contDiff_comp_discPt' hC c ε).clm_apply contDiff_const).differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := fun y' => C y' e) sphere3_chartsOnto hε.ne' hd
    have hexp := clm_E2_expand (((ContinuousLinearMap.apply ℝ E e).comp
      (dC C (sphere3.discPt c ε p))).comp (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p)
        (sphere3.discPt c ε p))) w'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ =>
      congrArg (w' d • ·) ((mfderiv_apply_const hC _ e _).symm.trans (h d))
  have heq : (fun p => zConj J₀ C (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (sphere3.discPt c ε p) (sphere3.discPt c ε p) w)) = fun p => (1 / 2 : ℝ) •
        (∑ d : Fin 2, w d • (ε⁻¹ • F p (dir2 d)) + J₀ (∑ d : Fin 2,
          (jMat c (sphere3.discPt c ε p) w) d • (ε⁻¹ • F p (dir2 d)))) := by
    funext p
    rw [zConj_apply, ← tcc_jMat (discPt_mem_source sphere3_chartsOnto c ε p), hm, hm]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (sphere3.discPt c ε p) w :=
    (contDiff_jMat sphere3_chartsOnto c ε).clm_apply contDiff_const
  refine contDiff_const.smul (ContDiff.add (ContDiff.sum fun d _ => contDiff_const.smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))) (J₀.contDiff.comp
      (ContDiff.sum fun d _ => ?_)))
  exact ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hj).smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))

end Conj

end GWMemoir
