import GWMemoir.G1XA1
import GWMemoir.NTTreeKer2

/-!
# The cokernel of `D`: a criterion for `D⁺`, and the count

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118), at
a constant map `u ≡ q` from any nodal surface `X` with charts onto `ℝ²`.

* **`g1xb_isClosed_range_crLv`**: the range of `D` is closed on every level (the estimate with a
  compact lower-order term and the kernel, Peetre); `D` need not be onto.
* **`g1xb_onto_of`**: for forms `W v`, `v ∈ V`, `V` finite-dimensional, the operator
  `(x, v) ↦ D x + W v` is onto on every level if every form of a dense class is of the form
  `D x + W v`.
* For `G1xGlobal J δ h0 hmono P V`: `D` and `W` have complementary ranges on level `0`
  (`g1xb_isCompl`); **`g1xb_finrank_coker`**: the cokernel of `D` on level `0` has dimension
  `dim V`; `g1xb_scIndex`: the index of `D` is `dim E - dim V`; **`g1xb_not_onto`**: `D` is not onto
  when `V ≠ 0`; **`g1xb_finrank_le`**: `dim V ≤ dim V'` whenever `D x + W' v'`, `v' ∈ V'`, is onto
  on level `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The criterion -/

section Onto

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {J : AlmostComplexStructure E Q} {m₀ : ℕ} {X : NodalSurface m₀} {hX : ChartsOnto X}
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The range of `D` is closed on every level**, given the kernel on level `0`: the estimate on
level `M` with a compact lower-order term. -/
theorem g1xb_isClosed_range_crLv (hj : NTJDiscConst X) (hk : NTKerConst J hX G δ h0 hmono)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) (M : ℕ) :
    IsClosed (range (ntCrLv J hX hsm G δ h0 hmono M)) := by
  have hpos : 0 < δ M := hδ0.trans_le (hmono.monotone (Nat.zero_le M))
  obtain ⟨C, hC⟩ := ntEllipticEstimateNL J hX G δ h0 hmono M hj hpos (hδ M)
  have hK : IsCompactOperator ((ntKOpNL (A := A) δ h0 hmono M).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) M).subtypeL) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (ntIsCompactOperator_kOpNL δ h0 hmono M hpos).comp_clm _
  have hle : LinearMap.ker (ntCrLv J hX hsm G δ h0 hmono M :
      (sectionScale A δ h0 hmono) M →ₗ[ℝ] (fibreScale J A δ h0 hmono) M) ≤
        LinearMap.range (ntCstLv (A := A) δ h0 hmono M) := fun c hc => by
    obtain ⟨e, he⟩ := ntCrLv_ker_cstLv hsm hk M c hc
    exact ⟨e, he.symm⟩
  have : FiniteDimensional ℝ (LinearMap.ker (ntCrLv J hX hsm G δ h0 hmono M :
      (sectionScale A δ h0 hmono) M →ₗ[ℝ] (fibreScale J A δ h0 hmono) M)) :=
    Submodule.finiteDimensional_of_le hle
  have h := isClosed_range_of_estimate (T := ntCrLv J hX hsm G δ h0 hmono M) hK this
    (C := C) fun x => hC x.1 x.2
  rwa [LinearMap.coe_range] at h

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **`(x, v) ↦ D x + W v` is onto on every level** for a finite-dimensional space of forms
`W v`, if every form of a class `S`, dense on every level, is `D x + W v`: the range is closed (a
closed range plus a finite-dimensional space) and dense. -/
theorem g1xb_onto_of (hj : NTJDiscConst X) (hk : NTKerConst J hX G δ h0 hmono)
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi)
    (W : ∀ n, V →ₗ[ℝ] (fibreScale J A δ h0 hmono) n) {S : Form E X → Prop}
    (hf : NTFormsDenseLv A δ h0 hmono J S)
    (hs : ∀ η, S η → ∀ (M : ℕ) (z : (fibreBlocks A δ h0 hmono) M),
      IsFormRep η ((fibreBlocks A δ h0 hmono).toBase M z) →
        ∃ x v, (ntCrLv J hX hsm G δ h0 hmono M x + W M v).1 = z)
    (M : ℕ) (y : (fibreScale J A δ h0 hmono) M) :
    ∃ x v, ntCrLv J hX hsm G δ h0 hmono M x + W M v = y := by
  set R : Submodule ℝ ((fibreScale J A δ h0 hmono) M) :=
    LinearMap.range (ntCrLv J hX hsm G δ h0 hmono M :
      (sectionScale A δ h0 hmono) M →ₗ[ℝ] (fibreScale J A δ h0 hmono) M) ⊔
    LinearMap.range (W M) with hR
  have hcl : IsClosed (R : Set ((fibreScale J A δ h0 hmono) M)) := by
    refine Submodule.isClosed_sup_finiteDimensional _ _ ?_
    rw [LinearMap.coe_range]
    exact g1xb_isClosed_range_crLv hsm hj hk hδ0 hδ M
  have key : ∀ (s : Set ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M))
      (y' : (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M),
      (y' : (fibreBlocks A δ h0 hmono) M) ∈ closure (Subtype.val '' s) → y' ∈ closure s :=
    fun s y' h => closure_subtype.2 h
  have hsub : ∀ x v, ntCrLv J hX hsm G δ h0 hmono M x + W M v ∈ R := fun x v =>
    Submodule.add_mem_sup ⟨x, rfl⟩ ⟨v, rfl⟩
  have hy : y ∈ closure (R : Set ((fibreScale J A δ h0 hmono) M)) := by
    refine key _ y (closure_mono ?_ (hf M y.1 y.2))
    rintro z ⟨η, hη, hz⟩
    obtain ⟨x, v, rfl⟩ := hs η hη M z hz
    exact ⟨_, hsub x v, rfl⟩
  rw [hcl.closure_eq] at hy
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨v, rfl⟩, h⟩ := Submodule.mem_sup.1 hy
  exact ⟨x, v, h⟩

end Onto

/-! ## 2. The cokernel of `D` from `G1xGlobal` -/

section Coker

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {J : AlmostComplexStructure E Q} {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {P : NTSmNode J A δ h0 hmono}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (P) in
/-- The range of `D` on level `0`. -/
def g1xbRg : Submodule ℝ ((fibreSc J A δ h0 hmono P.hdF) 0) :=
  LinearMap.range (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 :
    (sectionSc A δ h0 hmono P.hdS) 0 →ₗ[ℝ] (fibreSc J A δ h0 hmono P.hdF) 0)

variable (Gl : G1xGlobal J δ h0 hmono P V)

include Gl in
/-- `W` is injective on level `0`. -/
theorem g1xb_W_injective : Injective (Gl.W 0) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => (Gl.ker 0 v ?_).1
  rw [map_zero, zero_add, hv]

/-- **The ranges of `D` and of `W` are complementary** on level `0`. -/
theorem g1xb_isCompl : IsCompl (g1xbRg P) (LinearMap.range (Gl.W 0)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨v, hv⟩
    have h := (Gl.ker (-x) v (by rw [map_neg, hv]; exact neg_add_cancel _)).1
    rw [← hv, h, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    obtain ⟨x, v, h⟩ := Gl.onto 0 y
    rw [← h]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨v, rfl⟩

include Gl in
/-- **The cokernel of `D` on level `0` has dimension `dim V`.** -/
theorem g1xb_finrank_coker :
    Module.finrank ℝ ((fibreSc J A δ h0 hmono P.hdF) 0 ⧸ g1xbRg P) = Module.finrank ℝ V := by
  rw [(Submodule.quotientEquivOfIsCompl _ _ (g1xb_isCompl Gl)).finrank_eq,
    LinearMap.finrank_range_of_inj (g1xb_W_injective Gl)]

include Gl in
/-- **`D` is not onto** on level `0` when `V ≠ 0`. -/
theorem g1xb_not_onto [Nontrivial V] :
    ¬ Surjective (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0) := fun h => by
  have h1 := g1xb_finrank_coker Gl
  have h2 : g1xbRg P = ⊤ := LinearMap.range_eq_top.2 h
  have : Subsingleton ((fibreSc J A δ h0 hmono P.hdF) 0 ⧸ g1xbRg P) :=
    Submodule.Quotient.subsingleton_iff.2 h2
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact (Module.finrank_pos (R := ℝ) (M := V)).ne h1

include Gl in
/-- **No smaller space of forms suffices**: if `D x + W' v'`, `v' ∈ V'`, is onto on level `0` for a
linear `W'` on a finite-dimensional `V'`, then `dim V ≤ dim V'`. -/
theorem g1xb_finrank_le {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    (W' : V' →ₗ[ℝ] (fibreSc J A δ h0 hmono P.hdF) 0)
    (h : ∀ y, ∃ x v, ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 x + W' v = y) :
    Module.finrank ℝ V ≤ Module.finrank ℝ V' := by
  rw [← g1xb_finrank_coker Gl]
  refine LinearMap.finrank_le_finrank_of_surjective (f := (g1xbRg P).mkQ.comp W') fun y => ?_
  obtain ⟨y, rfl⟩ := (g1xbRg P).mkQ_surjective y
  obtain ⟨x, v, rfl⟩ := h y
  refine ⟨v, ?_⟩
  rw [map_add, LinearMap.comp_apply]
  have : (g1xbRg P).mkQ (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  rw [this, zero_add]

include Gl in
/-- **The index of `D` is `dim E - dim V`** on a surface with a node. -/
theorem g1xb_scIndex (hn : Xs.nodes.Nonempty) :
    scIndex (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF) =
      (Module.finrank ℝ E : ℤ) - Module.finrank ℝ V := by
  have hinj : Injective (ntCstSc (A := A) δ h0 hmono P.hdS) := fun e e' h => by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨j, -⟩ := A.nodal_node p hp _ (Sym2.out_fst_mem p)
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have h1 := congrArg (fun x : (sectionScale A δ h0 hmono) 0 =>
      ((blocks A δ h0 hmono).toBase 0 x.1).2 (j, k)) h
    simp only [ntCstSc] at h1
    exact congrArg Prod.fst h1
  have hker : LinearMap.ker ((ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 :
      (sectionSc A δ h0 hmono P.hdS) 0 →ₗ[ℝ] (fibreSc J A δ h0 hmono P.hdF) 0)) =
        LinearMap.range (ntCstSc δ h0 hmono P.hdS) := by
    ext c
    constructor
    · intro hc
      have hc' : ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 c = 0 := hc
      obtain ⟨-, e, he⟩ := Gl.ker c 0 (by rw [hc', map_zero, add_zero])
      exact ⟨e, he.symm⟩
    · rintro ⟨e, rfl⟩
      exact ntCrLv_cstLv J P.hX P.hsm P.G δ h0 hmono 0 e
  unfold scIndex
  rw [hker, LinearMap.finrank_range_of_inj hinj]
  congr 2
  exact g1xb_finrank_coker Gl

end Coker

end GWMemoir
