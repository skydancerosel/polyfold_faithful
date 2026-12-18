import GWMemoir.P1NSmTo3
import GWMemoir.Torus4GlobK6
import GWMemoir.Torus4GlobR4e

/-!
# The ghost-bubble chart and the smooth chart: constant atlases and block multipliers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemma 3.17 (p. 72), for the chart map
`N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The section part of the chart map is read through sections of constant maps into vector spaces,
for which the transfers `T4kTransOut` (`t4kk_transOut`) and the Möbius families
`t4r4_exists_blockFam` are available.  This file provides the linear algebra of that reading.

* `p1nsCst E' A`: an atlas of semi-norms with the discs and necks of `A`, for the constant map `0`
  into a vector space `E'`; `p1nsCst_isStdNeck`, `p1nsCst_glueCharts`, `p1nsCst_discsInCharts`.
* `p1nsMulOp`: the block operator `(Mv)_{o} = ∑_t a_{o,t} · v_t` on the disc blocks (`0` on the
  neck blocks) between the blocks of two atlases, at every level (`ChartChange.op` of `idCC`), an
  sc-operator (`p1nsMul`), with `coeFn_p1nsMul`; `p1nsNeck`: the identity on the neck blocks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Constant atlases with the discs and necks of a given atlas -/

section Cst

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

variable (E' : Type) [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The atlas of the constant map `0 : X → E'` with the discs and necks of `A`.** -/
abbrev p1nsCst (A : SectionAtlas (E := E) X u) : SectionAtlas (E := E') X (fun _ => (0 : E')) where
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

variable {E'}

lemma p1nsCst_discsInCharts (A : SectionAtlas (E := E) X u) :
    DiscsInCharts (p1nsCst E' A) := fun _ _ _ => mem_extChartAt_source _

lemma p1nsCst_isStdNeck {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
    (hA : IsStdNeck A) : IsStdNeck (p1nsCst E' A) := hA

lemma p1nsCst_glueCharts {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hG : GlueCharts A) :
    GlueCharts (p1nsCst E' A) :=
  ⟨hG.target, hG.smooth, hG.smooth_symm, hG.disjoint, hG.avoid⟩

end Cst

/-! ## 2. Block multipliers -/

section Mul

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q']
  {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {u : X.S → Q} {u' : X'.S → Q'}
  {A : SectionAtlas (E := E) X u} {A' : SectionAtlas (E := E') X' u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (a : SIx A' → SIx A → ℝ × ℝ → ℝ) (hc : ∀ o t, ContDiff ℝ ∞ (a o t))
  (hs : ∀ o t, tsupport (a o t) ⊆ KP)

variable (δ h0 hmono) in
/-- The disc block `o` of the multiplier: `v ↦ ∑_t a_{o,t} · v_t`. -/
def p1nsMulBlock (n : ℕ) (o : SIx A') :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _))

variable (δ h0 hmono) in
/-- **The multiplier on level `n`**: from the blocks of `A` to the blocks of `A'`, `0` on the
neck blocks. -/
def p1nsMulOp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A' δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => p1nsMulBlock δ h0 hmono a hc hs n o).prod 0

lemma val_p1nsMulOp (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : SIx A') :
    H.val ((p1nsMulOp δ h0 hmono a hc hs n v).1 o) =
      ∑ t, idCC.compMul (a o t) (H.val (v.1 t)) := by
  have e1 : (p1nsMulOp δ h0 hmono a hc hs n v).1 o = ∑ t, idCC.op (3 + n)
      (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) (v.1 t) := by
    change p1nsMulBlock δ h0 hmono a hc hs n o v = _
    rw [p1nsMulBlock, _root_.sum_apply]
    rfl
  rw [e1]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  exact ChartChange.val_op (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_p1nsMulOp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A' δ h0 hmono).toBase n (p1nsMulOp δ h0 hmono a hc hs n v) =
      p1nsMulOp δ h0 hmono a hc hs 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) ?_
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_blocks_toBase n _ o).trans ?_).trans (val_p1nsMulOp a hc hs 0 _ o).symm
    rw [val_p1nsMulOp]
    exact Finset.sum_congr rfl fun t _ => by rw [val_blocks_toBase]
  · have e1 := ScBanach.prod_toBase
      (finPiSc fun _ : SIx A' => Neck.scCyl δ h0 hmono)
      (finPiSc fun _ : Fin A'.nn × Fin (Module.finrank ℝ E') => Neck.scCylC δ h0 hmono) n
      (p1nsMulOp δ h0 hmono a hc hs n v)
    exact (congrArg Prod.snd e1).trans (map_zero _)

lemma coeFn_p1nsMulOp (v : (blocks A δ h0 hmono) 0) (o : SIx A') :
    (H.val ((p1nsMulOp δ h0 hmono a hc hs 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ t, a o t x * H.val (v.1 t) x := by
  rw [val_p1nsMulOp]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun t => idCC.compMul (a o t) (H.val (v.1 t)),
    ae_all_iff.2 fun t : SIx A => idCC.coeFn_compMul (hc o t).continuous (hs o t)
      (H.val (v.1 t))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun t _ => h2 t

variable (δ h0 hmono) in
/-- **The multiplier as an sc-operator.** -/
def p1nsMul : ScOperator (blocks A δ h0 hmono) (blocks A' δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1nsMulOp δ h0 hmono a hc hs 0)
    fun n => ⟨p1nsMulOp δ h0 hmono a hc hs n, toBase_p1nsMulOp a hc hs n⟩

lemma p1nsMul_zero : p1nsMul δ h0 hmono a hc hs 0 = p1nsMulOp δ h0 hmono a hc hs 0 :=
  IsScOperator.toScOperator_zero _

lemma coeFn_p1nsMul (v : (blocks A δ h0 hmono) 0) (o : SIx A') :
    (H.val ((p1nsMul δ h0 hmono a hc hs 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ t, a o t x * H.val (v.1 t) x := by
  rw [p1nsMul_zero]
  exact coeFn_p1nsMulOp a hc hs v o

lemma p1nsMul_neck (v : (blocks A δ h0 hmono) 0) : (p1nsMul δ h0 hmono a hc hs 0 v).2 = 0 := by
  rw [p1nsMul_zero]; rfl

end Mul

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (A δ h0 hmono) in
/-- **The neck blocks**: `v ↦ (0, v_neck)`. -/
def p1nsNeck : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) where
  lvl _ := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  incl_comm n x := by
    refine Prod.ext ?_ rfl
    exact map_zero ((finPiSc fun _ : SIx A => Neck.scCyl δ h0 hmono).incl n)

@[simp] lemma p1nsNeck_fst (v : (blocks A δ h0 hmono) 0) : (p1nsNeck A δ h0 hmono 0 v).1 = 0 :=
  rfl

@[simp] lemma p1nsNeck_snd (v : (blocks A δ h0 hmono) 0) : (p1nsNeck A δ h0 hmono 0 v).2 = v.2 :=
  rfl

end Neck

end GWMemoir
