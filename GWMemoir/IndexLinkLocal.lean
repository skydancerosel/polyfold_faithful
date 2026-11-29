import GWMemoir.IndexNegSum
import GWMemoir.LinearModel
import GWMemoir.LevelRegularitySphere

/-!
# The index formula of Theorem 4.6 in the local models on the three-pointed sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101): on the
component `Z_{g,k,A}` the real Fredholm index of the Cauchy–Riemann section is

  `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k`,  `2n = dim Q`

(`memoirIndex`).  The library states it as the named proposition `GWMemoir.Index_4_6`: at every
smooth point of the Gromov–Witten polyfold, the section has index `d` in the sense of
`StrongBundle.IsIndexAt` (Definition 6.2.1 of the book).  This file proves the formula in the local
models of Chapter 4 at the stable map with domain `sphere3` (`g = 0`, `k = 3`, no automorphisms,
no Deligne–Mumford parameters), where `6g − 6 + 2k = 0`:

* **`index_4_6_local_const`**: at a constant map `u ≡ q` (`c₁ = 0`), in the local strong bundle
  `O ◁ F → O` with `O = H^{3,δ₀}_c(S², u*TQ)`, the section `ξ ↦ Dξ` of
  `GWMemoir.LinearModelFredholm` (which is `∂̄_J(q + ξ)` for `Q = E` and `J` constant,
  `isFormRep_dbar_const_add`) is an sc-Fredholm germ at `u`, and its linearization at every smooth
  point is sc-Fredholm of index `memoirIndex n 0 0 3 = 2n`;
* **`index_4_6_local_split`**: the same for the real Cauchy–Riemann operators on the split bundles
  `O(d₁) ⊕ ⋯ ⊕ O(dₙ)` (`GWMemoir.splitCR`), with index `memoirIndex n 0 (d₁ + ⋯ + dₙ) 3`;
* `okOp_two_memoirIndex`: the operator of `O(2) ≅ TS²` has index `6 = memoirIndex 1 0 2 3`, the
  number at `u = id : S² → S²`.

## What is not covered

`Index_4_6` is a statement about every smooth point of the polyfold `Z_{g,k,A}` and every strong
bundle chart there.  Two steps between it and the results here are not in the library:

* the identification, in the charts of the Gromov–Witten polyfold built from the good
  uniformizers, of the linearization at a stable map with the local models above (at a constant
  map from `sphere3` the local model is that of `GWMemoir.LinearModelFredholm`; no statement in
  the library places it in a chart of `Z_{0,3,0}`);
* at a nonconstant map such as `u = id : S² → S²` the linearization `D_u` as an sc-operator; the
  bundle `u*TS² = TS²` is `O(2)` as a holomorphic bundle, and `okOp 2` is a real Cauchy–Riemann
  operator on `O(2)`, but the isomorphism `TS² ≅ ker projK₂` carrying `D_u` to `okOp 2` (up to an
  operator of order zero) is not constructed.

In the local model the property `StrongBundle.IsIndexAt` itself also needs the section to be
sc-Fredholm at every smooth point of `O`, not only at `u` (`StrongBundle.IsScFredholmSection`,
used by `ChartPoint.isFredholm_isIndexAt_of_mem_linSet`); that is not proved here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-- **The number of Memoir Theorem 4.6** (p. 101): `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k`, with
`2n = dim Q`, `g` the arithmetic genus and `k` the number of marked points. -/
def memoirIndex (n g c₁ k : ℤ) : ℤ := 2 * n * (1 - g) + 2 * c₁ + 6 * g - 6 + 2 * k

/-- On the three-pointed sphere (`g = 0`, `k = 3`) the number is `2n + 2c₁`. -/
lemma memoirIndex_sphere3 (n c₁ : ℤ) : memoirIndex n 0 c₁ 3 = 2 * n + 2 * c₁ := by
  unfold memoirIndex; ring

section Local

variable {X Y : ScBanach}

/-- **An sc-Fredholm operator in its local model**: in the local strong bundle `X₀ ◁ Y → X₀`
(book 2021 §4.1) the section `x ↦ (x, T₀ x)` is an sc-Fredholm germ at `0`
(`isScFredholmGerm2021_scOperator`), and its linearization at every smooth point is `T`, so it is
sc-Fredholm of index `scIndex T` (Memoir Proposition 4.23 (1), p. 118, in this model). -/
theorem local_scOperator_index (T : ScOperator X Y) (hT : IsScFredholm T) :
    (LocalBundle.bundle Y (relOpen_of_isOpen (E := X) isOpen_univ) lmPt).IsScFredholmGerm2021
        (LocalBundle.sec (T 0)) lmPt ∧
      ∀ (x : X 1) (hx : x ∈ X.lvlSet univ 1) (hs : x ∈ X.smoothLvl 1),
        IsScFredholm (derivOpAt (T.isScSmooth (relOpen_of_isOpen (E := X) isOpen_univ).isScDomain)
          hx hs) ∧
        scIndex (derivOpAt (T.isScSmooth (relOpen_of_isOpen (E := X) isOpen_univ).isScDomain)
          hx hs) = scIndex T := by
  refine ⟨isScFredholmGerm2021_scOperator T hT, fun x hx hs => ?_⟩
  rw [derivOpAt_scOperator T isOpen_univ _ hx hs]
  exact ⟨hT, rfl⟩

end Local

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Theorem 4.6 in the local model at a constant map** (`g = 0`, `k = 3`, `c₁(u*TQ) = 0`,
`dim Q = 2n`), `0 < δ₀`: the section `ξ ↦ Dξ` of `O ◁ F → O`, `O = H^{3,δ₀}_c(S², u*TQ)`, is an
sc-Fredholm germ at `u ≡ q`, and its linearization at every smooth point is sc-Fredholm of index
`2n(1 − g) + 2c₁ + 6g − 6 + 2k = 2n`. -/
theorem index_4_6_local_const (hδ : 0 < δ 0) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    (LocalBundle.bundle (fibSc J A δ h0 hmono)
      (relOpen_of_isOpen (E := secSc A δ h0 hmono) isOpen_univ) lmPt).IsScFredholmGerm2021
        (LocalBundle.sec (crSc J G δ h0 hmono 0)) lmPt ∧
      ∀ (x : (secSc A δ h0 hmono) 1) (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1)
        (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1),
        IsScFredholm (derivOpAt ((crSc J G δ h0 hmono).isScSmooth
          (relOpen_of_isOpen (E := secSc A δ h0 hmono) isOpen_univ).isScDomain) hx hs) ∧
        scIndex (derivOpAt ((crSc J G δ h0 hmono).isScSmooth
          (relOpen_of_isOpen (E := secSc A δ h0 hmono) isOpen_univ).isScDomain) hx hs) =
          memoirIndex n 0 0 3 := by
  obtain ⟨h1, h2⟩ := local_scOperator_index _ (crSc_isScFredholm_uncond J G δ h0 hmono hδ)
  refine ⟨h1, fun x hx hs => ⟨(h2 x hx hs).1, ?_⟩⟩
  rw [(h2 x hx hs).2, scIndex_crSc J G δ h0 hmono hδ, hn, memoirIndex_sphere3]
  push_cast
  ring

end Const

section Split

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Theorem 4.6 for the split bundles in their local models** (`g = 0`, `k = 3`, rank
`n = l + 1`, `c₁ = d + d₁ + ⋯ + dₗ`), `0 < δ₀`: for the real Cauchy–Riemann operator `T` of
`O(d) ⊕ O(d₁) ⊕ ⋯ ⊕ O(dₗ)` (`splitCR`), the section `x ↦ (x, T₀ x)` of the local strong bundle
is an sc-Fredholm germ at `0`, and its linearization at every smooth point is sc-Fredholm of
index `2n(1 − g) + 2c₁ + 6g − 6 + 2k`. -/
theorem index_4_6_local_split (hδ : 0 < δ 0) (d : ℤ) (ds : List ℤ) :
    (LocalBundle.bundle (splitCR A G δ h0 hmono d ds).Y
      (relOpen_of_isOpen (E := (splitCR A G δ h0 hmono d ds).X) isOpen_univ)
        lmPt).IsScFredholmGerm2021 (LocalBundle.sec ((splitCR A G δ h0 hmono d ds).T 0)) lmPt ∧
      ∀ (x : (splitCR A G δ h0 hmono d ds).X 1)
        (hx : x ∈ (splitCR A G δ h0 hmono d ds).X.lvlSet univ 1)
        (hs : x ∈ (splitCR A G δ h0 hmono d ds).X.smoothLvl 1),
        IsScFredholm (derivOpAt ((splitCR A G δ h0 hmono d ds).T.isScSmooth
          (relOpen_of_isOpen (E := (splitCR A G δ h0 hmono d ds).X) isOpen_univ).isScDomain)
            hx hs) ∧
        scIndex (derivOpAt ((splitCR A G δ h0 hmono d ds).T.isScSmooth
          (relOpen_of_isOpen (E := (splitCR A G δ h0 hmono d ds).X) isOpen_univ).isScDomain)
            hx hs) = memoirIndex (ds.length + 1) 0 (d + ds.sum) 3 := by
  obtain ⟨hF, hI⟩ := splitCR_index A G δ h0 hmono hδ d ds
  obtain ⟨h1, h2⟩ := local_scOperator_index _ hF
  refine ⟨h1, fun x hx hs => ⟨(h2 x hx hs).1, ?_⟩⟩
  rw [(h2 x hx hs).2, hI, memoirIndex_sphere3]

/-- **The operator of `O(2) ≅ TS²` has index `6 = memoirIndex 1 0 2 3`** (`0 < δ₀`), the number of
Theorem 4.6 at `u = id : S² → S²` (`n = 1`, `c₁(TS²) = 2`). -/
theorem okOp_two_memoirIndex (hδ : 0 < δ 0) :
    scIndex (okOp 2 A G δ h0 hmono) = memoirIndex 1 0 2 3 := by
  rw [(okOp_index_two A G δ h0 hmono hδ).2, memoirIndex_sphere3]
  norm_num

end Split

/-- **The hypotheses are satisfiable**: for `Q = ℂ²` (`n = 2`) with its constant complex
structure, an atlas, gluing data and `δ_n = n + 1`, the constant-map statement holds with index
`memoirIndex 2 0 0 3 = 4`, and every split statement holds. -/
theorem index_4_6_local_witness :
    ∃ (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A),
      (∀ (x : (secSc A (fun n : ℕ => (n : ℝ) + 1) (by norm_num) (fun a b h => by simpa using h)) 1)
        (hx : x ∈ (secSc A (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h)).lvlSet univ 1)
        (hs : x ∈ (secSc A (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h)).smoothLvl 1),
        scIndex (derivOpAt ((crSc jC2 G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h)).isScSmooth
          (relOpen_of_isOpen (E := secSc A (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
            (fun a b h => by simpa using h)) isOpen_univ).isScDomain) hx hs) =
          memoirIndex 2 0 0 3) ∧
      ∀ (d : ℤ) (ds : List ℤ),
        scIndex (splitCR A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
          (fun a b h => by simpa using h) d ds).T =
            memoirIndex (ds.length + 1) 0 (d + ds.sum) 3 := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := C2) (0 : C2)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, fun x hx hs => ((index_4_6_local_const jC2 G _ _ _ (by norm_num)
    (finrank_C2.trans (by norm_num : 4 = 2 * 2))).2 x hx hs).2, fun d ds => ?_⟩
  rw [memoirIndex_sphere3]
  exact (splitCR_index A G (fun n : ℕ => (n : ℝ) + 1) (by norm_num)
    (fun a b h => by simpa using h) (by norm_num) d ds).2

end GWMemoir
