import GWMemoir.NTNodeTr
import GWMemoir.NTCompTr2
import GWMemoir.NTTreeCR

/-!
# The partition of the identity on the sections of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and (4.2) (p. 102), for genus `0`, `Q = ℙ¹ = S²`, at a normalized centre `c : NTCentre T` on a
tree of round spheres, with the data `C : NTChart T c` (`GWMemoir.NTSec`); the generalization of
`GWMemoir.p1ncr_partition` from `twoSpheres` (one node, one main sphere) to trees.

For each component `v` the transfer `S₁ᵥ R₁ᵥ` multiplies by `1 − Σ_{ends at v} χ₄` on `v`
(`GWMemoir.ntS₁R₁_rep`); for each node `j` the transfer `S₂ⱼ R₂ⱼ = χ₃ⱼ Γ ∘ χ₄ⱼ Γ⁻¹` multiplies by
`χ₄ⱼ` (`GWMemoir.nt_sum_S₂R₂_isRep`).

## Main results

* `ntPEnd T (j, a)`: the end `a` of the node `j`; injective, with range the ends
  (`ntPEnd_mem_iff`).  **`nt_sum_ends`**: a sum over the two ends of all nodes of a function
  vanishing off the component `v` is the sum over the ends at `v`.
* **`nt_cut_partition`**: `Σ_v ntCutSec T v η + (Σⱼ χ₄ⱼ) η = η`.
* **`nt_partition_rep`**: for a representative `x` of `η` in `C.ntAtlas`,
  `Σ_v S₁ᵥ R₁ᵥ x + Σⱼ S₂ⱼ R₂ⱼ x = x`; **`nt_partition`** on `H^{3,δ₀}_c(c*TS²) = ntFu C`, and
  **`nt_partition_lvl`** on every level for the points of level `m` lying in `ntFu C`.
* **`nt_partition_sc`**: on every sc-subspace `B ≤ ntFu C` (e.g. `E_c`), as an identity of
  sc-operators `Σ_v S₁ᵥ R₁ᵥ + Σⱼ S₂ⱼ R₂ⱼ = ι` on every level, with `R₁ᵥ` into
  `H^{3,δ₀}_c(S², (c.u v)*TS²)` and `R₂ⱼ` into the sections along the constant map.
* `ntR₂B_mem`, `ntR₂B_mem_eu`, `ntS₂B_mem`: `R₂ⱼ` maps `ntFu C` (and `E_c`) into the section
  space of the constant map, `S₂ⱼ` maps the converse; `ntPart_secDense`: that section space is
  an sc-subspace; `ntR₂Sc`, `ntS₂Sc`, `ntS₂Fu`: the restricted sc-operators.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sums over the ends of the nodes -/

section Ends

variable {m : ℕ}

/-- The end `a` of the node `j`: `(ends j).2` for `a = true`, `(ends j).1` otherwise. -/
def ntPEnd (T : SphTree m) (p : Fin T.k × Bool) : Fin (T.k + 1) × Bool :=
  bif p.2 then (T.ends p.1).2 else (T.ends p.1).1

variable {T : SphTree m}

lemma ntPEnd_injective : Injective (ntPEnd T) := fun p p' h => by
  obtain ⟨h1, h2⟩ := T.ends_inj (j := p.1) (j' := p'.1) (a := p.2) (a' := p'.2)
    (congrArg T.endPt h)
  exact Prod.ext h1 h2

lemma ntPEnd_mem_iff {v : Fin (T.k + 1)} {b : Bool} :
    (v, b) ∈ range (ntPEnd T) ↔ ntIsEnd T v b := by
  constructor
  · rintro ⟨⟨j, a⟩, h⟩
    refine ⟨j, ?_⟩
    cases a
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro ⟨j, h | h⟩
    · exact ⟨(j, false), h.symm⟩
    · exact ⟨(j, true), h.symm⟩

/-- **A sum over the two ends of all nodes** of a function vanishing off the component `v` is the
sum over the ends at `v`. -/
theorem nt_sum_ends {v : Fin (T.k + 1)} (g : Fin (T.k + 1) × Bool → ℝ)
    (hg : ∀ vb : Fin (T.k + 1) × Bool, vb.1 ≠ v → g vb = 0) :
    ∑ j, (g (T.ends j).1 + g (T.ends j).2) = ∑ b, ntEndW T v b * g (v, b) := by
  classical
  have e1 : ∑ j, (g (T.ends j).1 + g (T.ends j).2) = ∑ p : Fin T.k × Bool, g (ntPEnd T p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  have e2 : ∑ p : Fin T.k × Bool, g (ntPEnd T p) =
      ∑ vb : Fin (T.k + 1) × Bool, if vb ∈ range (ntPEnd T) then g vb else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (fun p _ q _ h => ntPEnd_injective h)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext vb
    simp [mem_range]
  rw [e1, e2, Fintype.sum_prod_type, Fintype.sum_eq_single v]
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : ntIsEnd T v b
    · rw [if_pos (ntPEnd_mem_iff.2 h), ntEndW, if_pos h, one_mul]
    · rw [if_neg (mt ntPEnd_mem_iff.1 h), ntEndW, if_neg h, zero_mul]
  · intro v' hv'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hg (v', b) hv']
    simp

/-- `Σⱼ χ₄ⱼ` on the component `v` is the sum of `χ₄` over the ends at `v`. -/
lemma ntNChi4_sum_comp (v : Fin (T.k + 1)) (z : S2) :
    ∑ j, ntNChi4 T j (NTSph.comp T.k v z) = ntCompChi T v z := by
  have h := nt_sum_ends (T := T) (v := v) (fun vb => ntChi4 T vb (NTSph.comp T.k v z))
    fun vb hvb => ntCut_comp_ne (Ne.symm hvb) z
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [ntChi4_comp_self]

/-- `(χ₄ⱼ)² = χ₄² + χ₄²` at the two ends of the node `j`. -/
lemma ntNChi4_sq (j : Fin T.k) (y : T.X.S) :
    ntNChi4 T j y ^ 2 = ntChi4 T (T.ends j).1 y ^ 2 + ntChi4 T (T.ends j).2 y ^ 2 := by
  have h := ntCut_mul_eq_zero (T := T) (a := 21 / 25) (c := 43 / 50) (a' := 21 / 25)
    (c' := 43 / 50) (by norm_num) (by norm_num) (by norm_num) (nt_ends_ne j) y
  change (ntCut T (21 / 25) (43 / 50) (T.ends j).1 y +
    ntCut T (21 / 25) (43 / 50) (T.ends j).2 y) ^ 2 = _
  unfold ntChi4
  linear_combination 2 * h

/-- `Σⱼ (χ₄ⱼ)²` on the component `v` is the sum of `χ₄²` over the ends at `v`. -/
lemma ntNChi4_sq_sum_comp (v : Fin (T.k + 1)) (z : S2) :
    ∑ j, ntNChi4 T j (NTSph.comp T.k v z) ^ 2 = ntCompChiSq T v z := by
  have h := nt_sum_ends (T := T) (v := v) (fun vb => ntChi4 T vb (NTSph.comp T.k v z) ^ 2)
    fun vb hvb => by
      change ntCut T _ _ vb _ ^ 2 = 0
      rw [ntCut_comp_ne (Ne.symm hvb) z]; ring
  simp only [ntNChi4_sq]
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [ntChi4_comp_self]

end Ends

/-! ## 2. The pointwise partition -/

section Point

variable {m : ℕ} {T : SphTree m}

/-- **`Σ_v ntCutSec T v η + (Σⱼ χ₄ⱼ) η = η`**: `(1 − Σ_{ends at v} χ₄) η` on each component `v`
and `χ₄ⱼ η` at each node `j` add up to `η`. -/
theorem nt_cut_partition (η : Section E2 T.X) :
    (∑ v, ntCutSec T v η) + (fun y => (∑ j, ntNChi4 T j y) • η y) = η := by
  funext y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [Fintype.sum_eq_single v (fun v' hv' => ntCutSec_comp_ne (Ne.symm hv') η z),
    ntCutSec_comp, ntNChi4_sum_comp, ← add_smul, sub_add_cancel, one_smul]

end Point

/-! ## 3. Sums of representatives -/

section Sum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A finite sum of representatives represents the sum. -/
lemma ntIsRep_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Section E X}
    {g : ι → (blocks A δ h0 hmono) 0}
    (h : ∀ i ∈ s, IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (f i) (g i)) :
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isRep_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

end Sum

/-! ## 4. The partition of the identity on the sections -/

section Part

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- The neck charts of `C.ntAtlas` are the charts `nodeChart`. -/
lemma ntPart_hA : ∀ j, C.ntAtlas.hol j = T.nodeChart (C.ntAtlas.node j) := C.hA

lemma ntPart_hs0 : ∀ j, 1 ≤ C.ntAtlas.s0 j := C.hs0

/-- The discs of `C.ntAtlas` lie in the charts of `S²`. -/
lemma ntPart_discsInCharts : DiscsInCharts C.ntAtlas := fun i p hp => C.hdisc i p hp

/-- `S₁ᵥ R₁ᵥ` on the blocks of the tree chart. -/
def ntPartS₁R₁ (v : Fin (T.k + 1)) (n : ℕ) (x : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono) n :=
  ntS₁B (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n
    (ntR₁B (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n x)

/-- `S₂ⱼ R₂ⱼ` on the blocks of the tree chart. -/
def ntPartS₂R₂ (j : Fin T.k) (n : ℕ) (x : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono) n :=
  ntS₂B C j n (ntR₂B C j n x)

/-- **The partition of the identity on representatives**: when `x` represents `η` in the atlas
at `c`, `Σ_v S₁ᵥ R₁ᵥ x + Σⱼ S₂ⱼ R₂ⱼ x = x`. -/
theorem nt_partition_rep {η : Section E2 T.X} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x) :
    (∑ v, ntPartS₁R₁ C hcap v 0 x) + ∑ j, ntPartS₂R₂ C j 0 x = x := by
  have h1 : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (∑ v, ntCutSec T v η) (∑ v, ntPartS₁R₁ C hcap v 0 x) :=
    ntIsRep_finsetSum _ fun v _ =>
      ntS₁R₁_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hr
  have h3 := h1.add (nt_sum_S₂R₂_isRep C hr)
  rw [nt_cut_partition] at h3
  have h4 := secRep_unique h3 hr
  exact h4

/-- **The partition of the identity on `H^{3,δ₀}_c(c*TS²)`**: `Σ_v S₁ᵥ R₁ᵥ + Σⱼ S₂ⱼ R₂ⱼ = id`
on `ntFu C`, in particular on `E_c`. -/
theorem nt_partition {x : (blocks C.A C.δ C.h0 C.hmono) 0} (hx : x ∈ ntFu C) :
    (∑ v, ntPartS₁R₁ C hcap v 0 x) + ∑ j, ntPartS₂R₂ C j 0 x = x := by
  obtain ⟨η, -, -, hr⟩ := (mem_ntFu_iff C).1 hx
  exact nt_partition_rep C hcap hr

lemma ntPartS₁R₁_toBase (v : Fin (T.k + 1)) (n : ℕ) (x : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono).toBase n (ntPartS₁R₁ C hcap v n x) =
      ntPartS₁R₁ C hcap v 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n x) := by
  have h1 := ScOperator.toBase_comm (ntS₁B (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono) n
    (ntR₁B (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n x)
  have h2 := ScOperator.toBase_comm (ntR₁B (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono) n x
  rw [h2] at h1
  exact h1

lemma ntPartS₂R₂_toBase (j : Fin T.k) (n : ℕ) (x : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono).toBase n (ntPartS₂R₂ C j n x) =
      ntPartS₂R₂ C j 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n x) := by
  rw [ntPartS₂R₂, ntPartS₂R₂, ScOperator.toBase_comm, ScOperator.toBase_comm]

/-- **The partition of the identity on every level**: for `x` of level `n` in `ntFu C`,
`Σ_v S₁ᵥ R₁ᵥ x + Σⱼ S₂ⱼ R₂ⱼ x = x` on level `n`. -/
theorem nt_partition_lvl (n : ℕ) {x : (blocks C.A C.δ C.h0 C.hmono) n}
    (hx : (blocks C.A C.δ C.h0 C.hmono).toBase n x ∈ ntFu C) :
    (∑ v, ntPartS₁R₁ C hcap v n x) + ∑ j, ntPartS₂R₂ C j n x = x := by
  apply (blocks C.A C.δ C.h0 C.hmono).toBase_injective n
  rw [map_add, map_sum, map_sum]
  simp only [ntPartS₁R₁_toBase, ntPartS₂R₂_toBase]
  exact nt_partition C hcap hx

/-! ### The restrictions of `R₂ⱼ` and `S₂ⱼ` -/

/-- **`R₂ⱼ` maps `H^{3,δ₀}_c(c*TS²)` into `H^{3,δ₀}_c` of the constant map.** -/
theorem ntR₂B_mem (j : Fin T.k) {x : (blocks C.A C.δ C.h0 C.hmono) 0} (hx : x ∈ ntFu C) :
    ntR₂B C j 0 x ∈ sectionSpace C.A C.δ C.h0 C.hmono := by
  rw [ntR₂B, ntDnB_zero]
  exact ntDown_mem C _ hx

/-- `R₂ⱼ` maps `E_c` into `H^{3,δ₀}_c` of the constant map. -/
theorem ntR₂B_mem_eu (j : Fin T.k) {x : (blocks C.A C.δ C.h0 C.hmono) 0} (hx : x ∈ ntEu C) :
    ntR₂B C j 0 x ∈ sectionSpace C.A C.δ C.h0 C.hmono :=
  ntR₂B_mem C j (ntEu_le C hx)

/-- **`S₂ⱼ` maps `H^{3,δ₀}_c` of the constant map into `H^{3,δ₀}_c(c*TS²)`.** -/
theorem ntS₂B_mem (j : Fin T.k) {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ sectionSpace C.A C.δ C.h0 C.hmono) : ntS₂B C j 0 w ∈ ntFu C := by
  rw [ntS₂B, ntUpB_zero]
  exact ntUp_mem C _ hw

/-- **The sections along the constant map form an sc-subspace** of the blocks of `A`
(`GWMemoir.SphTree.ntLevelsStd`). -/
theorem ntPart_secDense : SectionsDense C.A C.δ C.h0 C.hmono := by
  obtain ⟨-, h, -⟩ := T.ntLevelsStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ
  exact h

/-- **`R₂ⱼ`** on an sc-subspace `B ≤ ntFu C` (e.g. `E_c`), into the sections along the constant
map. -/
def ntR₂Sc (j : Fin T.k) {B : Submodule ℝ ((blocks C.A C.δ C.h0 C.hmono) 0)}
    (hB : (blocks C.A C.δ C.h0 C.hmono).IsScSubspace B) (hBF : B ≤ ntFu C) :
    ScOperator ((blocks C.A C.δ C.h0 C.hmono).ofSubspace hB)
      (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) :=
  (ntR₂B C j).restrict hB (ntPart_secDense C) fun _ hx => ntR₂B_mem C j (hBF hx)

/-- **`S₂ⱼ`** on the sections along the constant map, into the blocks. -/
def ntS₂Sc (j : Fin T.k) :
    ScOperator (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) (blocks C.A C.δ C.h0 C.hmono) :=
  (ntS₂B C j).comp (p1ncbIncl (ntPart_secDense C))

/-- **`S₂ⱼ`** on the sections along the constant map, into an sc-subspace `ntFu C`. -/
def ntS₂Fu (j : Fin T.k) (hF : (blocks C.A C.δ C.h0 C.hmono).IsScSubspace (ntFu C)) :
    ScOperator (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C))
      ((blocks C.A C.δ C.h0 C.hmono).ofSubspace hF) :=
  (ntS₂B C j).restrict (ntPart_secDense C) hF fun _ hw => ntS₂B_mem C j hw

/-- **The partition of the identity as sc-operators**: on an sc-subspace `B ≤ ntFu C`
(e.g. `E_c`), with `ι` its inclusion in the blocks, `R₁ᵥ` into `H^{3,δ₀}_c(S², (c.u v)*TS²)`
and `R₂ⱼ` into the sections along the constant map,
`Σ_v S₁ᵥ R₁ᵥ + Σⱼ S₂ⱼ R₂ⱼ = ι` on every level. -/
theorem nt_partition_sc {B : Submodule ℝ ((blocks C.A C.δ C.h0 C.hmono) 0)}
    (hB : (blocks C.A C.δ C.h0 C.hmono).IsScSubspace B) (hBF : B ≤ ntFu C) (n : ℕ)
    (x : ((blocks C.A C.δ C.h0 C.hmono).ofSubspace hB) n) :
    ((∑ v, ntS₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono (ntPart_discsInCharts C) n
        (ntR₁ (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono (ntPart_discsInCharts C) hB
          hBF n x) : (blocks C.A C.δ C.h0 C.hmono) n)) +
      ∑ j, ntS₂Sc C j n (ntR₂Sc C j hB hBF n x) = p1ncbIncl hB n x :=
  nt_partition_lvl C hcap n (hBF x.2)

end Part

end GWMemoir
