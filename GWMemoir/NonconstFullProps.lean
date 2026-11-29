import GWMemoir.NonconstFullSmooth

/-!
# Propositions 4.7, 4.23 and 4.25 for the section at a nonconstant complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121) and (4.29) (p. 124), in memoir form (`GWMemoir.FilledSection`, with
`A = 0`, `H` the whole section space), for the nonlinear section
`f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` on `sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0`, `ex = +`, through its
block representative `ncBlock_F`.

## The derivative is the represented linearization

* **`ncFull_DLn_eq`**: at the blocks `v_η` of a smooth `η`, the derivative `DF_0(v_η)` of the
  level map is `D₃f(η) = ncD3 η` on level `0`, as operators
  `H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}`.  Both represent `D₃f(η)ξ` on the smooth `ξ`
  (`ncFull_isFormRep_DFL`, `isFormRep_ncD3`), and the blocks of the smooth sections are dense
  (`ncFull_sectionSpace_sub_closure`).
* `ncFull_scDeriv_eq`: the sc-derivative `Df(x)`, `x ∈ E₁`, is `DF_0(x)`;
  `ncFull_scDeriv_smooth`: at a point `x` over `v_η` it is `ncD3 η 0`;
  `ncFull_levelDeriv_eq`: on level `m` it is `DF_m(x)`.
* **`ncFull_derivOpAt_smooth`**: at a smooth point over `v_η`, the linearization of `f` as an
  sc-operator (`derivOpAt`) is `ncD3 η`, sc-Fredholm of index `4` and regularizing.

## The propositions

* **`memoir_proposition_4_25_nonconst`**: `Prop_4_25 univ ncBlock_F ⊥ ⊤`, in memoir form.  The
  level-`m` derivative is continuous in the operator norm (`ncFull_continuous_DLn`).
* **`memoir_proposition_4_23_nonconst`**: bullet (1) at the smooth points over the blocks of
  smooth sections, with the index `4` at all of them, and bullet (2) as printed.
* **`memoir_proposition_4_7_nonconst`**: `f` is sc-smooth (`ncFull_isScSmooth`), and its
  linearization at the smooth points over the blocks of smooth sections is regularizing.
* The witness is `ncFull_witness` (`GWMemoir.NonconstFullWitness`): the data exist, and so do
  smooth points over `v_w`, `w = g e₂`, along which `J(w(y))` is not constant.
* `GWMemoir.NonconstFullCond` gives Propositions 4.23 and 4.8 in memoir form from the condition
  `NcFullSmoothPts` of the readings below.

## Readings

The memoir's Proposition 4.23 (1) and (3) speak of all smooth points; the statements here are at
the smooth points over the blocks of smooth sections.  The step from one to the other is that a
point of `H^{3,δ₀}_c` lying on every level `H^{3+m,δ_m}` is the tuple of blocks of a smooth
section (Sobolev embedding on `ℝ × S¹` in each disc chart); this is `ncFull_smoothPts` in
`GWMemoir.NcSmoothPts`, which gives the full forms (`memoir_proposition_4_23_nonconst_full`).  The
regularizing clause of Proposition 4.7 for `f` itself (if `f(η)` is of class `(3+m, δ_{m+1})`
then `η` is of class `(4+m, δ_{m+1})`) is elliptic regularity for the quasilinear `f`, with
coefficients of class `(3+m, δ_m)`; it is not formalized.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Deriv

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

/-- The blocks of a smooth section, as a point of `H^{3,δ₀}_c(S², u*TQ)`. -/
abbrev ncFull_pt : (secSc A δ h0 hmono) 0 :=
  ⟨smoothBlocks A δ h0 hmono hη, smoothBlocks_mem A δ h0 hmono hη⟩

include hη in
/-- **At the blocks of a smooth `η`, the derivative of the level map is `D₃f(η)`**:
`DF_0(v_η) = ncD3 η` on `H^{3,δ₀}_c(S², u*TQ)`. -/
theorem ncFull_DLn_eq :
    ncBlock_DLn G δ h0 hmono 0 (ncFull_pt δ h0 hmono hη) = ncD3 G δ h0 hmono hη 0 := by
  set s : Set ((secSc A δ h0 hmono) 0) := {x | x.1 ∈ ncFull_smoothSet A δ h0 hmono}
  have hd : Dense s := by
    refine Subtype.dense_iff.2 fun x hx => ?_
    refine closure_mono (fun v hv => ?_) (ncFull_sectionSpace_sub_closure A δ h0 hmono hx)
    obtain ⟨ξ, hξ, rfl⟩ := hv
    exact ⟨⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩, ⟨ξ, hξ, rfl⟩, rfl⟩
  refine ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span) fun x hx => ?_
  obtain ⟨ξ, hξ, hxξ⟩ := hx
  have e : x = ncFull_pt δ h0 hmono hξ := Subtype.ext hxξ
  subst e
  exact Subtype.ext ((ncFull_isFormRep_DFL G δ h0 hmono hη hξ).unique
    (isFormRep_ncD3 G δ h0 hmono hη hξ))

/-- **The sc-derivative of `f`** at `x ∈ E₁` is `DF_0(x)`. -/
theorem ncFull_scDeriv_eq (x : (secSc A δ h0 hmono) 1) :
    scDeriv univ (ncBlock_F G δ h0 hmono) x =
      ncBlock_DLn G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase 1 x) :=
  scDeriv_eq_of_hasFDerivAt (relOpen_of_isOpen isOpen_univ)
    (ncBlock_isSc1 G δ h0 hmono) (mem_univ _)
    (ncFull_hasFDerivAt_Fn G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase 1 x))

include hη in
/-- **At a point over the blocks of a smooth `η`, `Df = D₃f(η)`** (Memoir (4.29)). -/
theorem ncFull_scDeriv_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    scDeriv univ (ncBlock_F G δ h0 hmono) x = ncD3 G δ h0 hmono hη 0 := by
  rw [ncFull_scDeriv_eq, hx, ncFull_DLn_eq]

/-- On level `m` the derivative of `f` at `x ∈ E_{m+1}` is `DF_m(x)`. -/
theorem ncFull_levelDeriv_eq (m : ℕ) (x : (secSc A δ h0 hmono) (m + 1)) :
    levelDeriv (scDeriv univ (ncBlock_F G δ h0 hmono)) m x =
      ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m x) := by
  refine (ncBlock_isSc1 G δ h0 hmono).isSc1With_scDeriv.levelDeriv_eq
    (relOpen_of_isOpen isOpen_univ).isScDomain (mem_univ _) ?_
  rw [funext (ncBlock_levelMap_eq G δ h0 hmono m)]
  exact (ncFull_hasFDerivAt_Fn G δ h0 hmono m _).hasFDerivWithinAt

include hη in
/-- **The linearization at a smooth point over the blocks of a smooth `η`** is `D₃f(η)`, as an
sc-operator. -/
theorem ncFull_derivOpAt_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hxη : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs = ncD3 G δ h0 hmono hη :=
  ScOperator.ext_base (by rw [derivOpAt_zero, ncFull_scDeriv_smooth G δ h0 hmono hη hxη])

include hη in
/-- At such a point the linearization is sc-Fredholm of index `4`, every level map is Fredholm
of index `4`, and it is regularizing. -/
theorem ncFull_derivOpAt_isScFredholm (hδ : 0 < δ 0) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hxη : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    IsScFredholm (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs) ∧
      scIndex (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs) = 4 ∧
      (∀ m, (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs m) = 4) ∧
      (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs).IsRegularizing := by
  rw [ncFull_derivOpAt_smooth G δ h0 hmono hη hx hs hxη]
  exact ncD3_isScFredholm G δ h0 hmono hη hδ

end Deriv

/-! ## The propositions in memoir form -/

section Props

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Memoir Proposition 4.25, p. 121, for the nonlinear `f`** (`A = 0`, `H` the section space):
`|[D₃f(0) − D₃f(η)]h|_m ≤ λ|h|_m` for `η ∈ E_{m+1}` small on level `m`. -/
theorem memoir_proposition_4_25_nonconst :
    Prop_4_25 univ (ncBlock_F G δ h0 hmono) ⊥ ⊤ := by
  intro m lam hlam
  obtain ⟨r, hr, H⟩ := Metric.continuous_iff.1 (ncFull_continuous_DLn G δ h0 hmono m) 0 lam hlam
  refine ⟨r, hr, fun a ha _ _ η _ hη _ h _ => ?_⟩
  have ha0 : a = 0 := (secSc A δ h0 hmono).toBase_injective (m + 1)
    (by rw [map_zero]; exact (Submodule.mem_bot ℝ).1 ha)
  subst ha0
  rw [zero_add, ncFull_levelDeriv_eq, ncFull_levelDeriv_eq, map_zero]
  have hd := H ((secSc A δ h0 hmono).incl m η) (by rwa [dist_zero_right])
  rw [dist_comm, dist_eq_norm] at hd
  calc ‖ncBlock_DLn G δ h0 hmono m 0 h -
        ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m η) h‖
      = ‖(ncBlock_DLn G δ h0 hmono m 0 -
          ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m η)) h‖ := by
        rw [sub_apply]
    _ ≤ ‖ncBlock_DLn G δ h0 hmono m 0 -
          ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m η)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ lam * ‖h‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)

/-- Bullet (2) of Proposition 4.23 (`A = 0`, `H` the section space): `η ↦ f(η)` is `C¹` on every
level (indeed `C^∞`, `ncFull_contDiff_Fn`). -/
theorem ncFull_prop_4_23_2 : ∀ m : ℕ, ∃ r > 0, ∀ a : (secSc A δ h0 hmono) m,
    (secSc A δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((secSc A δ h0 hmono) 0)) →
    ‖(secSc A δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (secSc A δ h0 hmono).levelSub ⊤ m =>
      levelMap (ncBlock_F G δ h0 hmono) m (a + η))
      {η | a + (η : (secSc A δ h0 hmono) m) ∈ (secSc A δ h0 hmono).lvlSet univ m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  rw [funext (ncBlock_levelMap_eq G δ h0 hmono m)]
  exact (((ncFull_contDiff_Fn G δ h0 hmono m).comp (contDiff_const.add
    ((secSc A δ h0 hmono).levelSub ⊤ m).subtypeL.contDiff)).of_le (by simp)).contDiffOn

/-- **Memoir Proposition 4.23, p. 118, for the nonlinear `f`**, at the smooth points over the
blocks of smooth sections: (1) there the linearization `Df` is `D₃f(η)`, sc-Fredholm of
index `4`, so the index is the same at all of them; (2) `η ↦ f(η)` is `C¹` on every level. -/
theorem memoir_proposition_4_23_nonconst (hδ : 0 < δ 0) :
    ((∀ (η : Section Euc4 sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
        (x : (secSc A δ h0 hmono) 1) (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1)
        (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1),
        (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη →
        derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs = ncD3 G δ h0 hmono hη ∧
        IsScFredholm (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs) ∧
        scIndex (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs) = 4) ∧
      ∀ (η η' : Section Euc4 sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
        (hη' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η')
        (x : (secSc A δ h0 hmono) 1) (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1)
        (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
        (x' : (secSc A δ h0 hmono) 1) (hx' : x' ∈ (secSc A δ h0 hmono).lvlSet univ 1)
        (hs' : x' ∈ (secSc A δ h0 hmono).smoothLvl 1),
        (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη →
        (secSc A δ h0 hmono).toBase 1 x' = ncFull_pt δ h0 hmono hη' →
        scIndex (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs) =
          scIndex (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx' hs')) ∧
    (∀ m : ℕ, ∃ r > 0, ∀ a : (secSc A δ h0 hmono) m,
      (secSc A δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((secSc A δ h0 hmono) 0)) →
      ‖(secSc A δ h0 hmono).toBase m a‖ < r →
      ContDiffOn ℝ 1 (fun η : (secSc A δ h0 hmono).levelSub ⊤ m =>
        levelMap (ncBlock_F G δ h0 hmono) m (a + η))
        {η | a + (η : (secSc A δ h0 hmono) m) ∈ (secSc A δ h0 hmono).lvlSet univ m}) := by
  refine ⟨⟨fun η hη x hx hs hxη => ?_, fun η η' hη hη' x hx hs x' hx' hs' hxη hxη' => ?_⟩,
    ncFull_prop_4_23_2 G δ h0 hmono⟩
  · have h := ncFull_derivOpAt_isScFredholm G δ h0 hmono hη hδ hx hs hxη
    exact ⟨ncFull_derivOpAt_smooth G δ h0 hmono hη hx hs hxη, h.1, h.2.1⟩
  · rw [(ncFull_derivOpAt_isScFredholm G δ h0 hmono hη hδ hx hs hxη).2.1,
      (ncFull_derivOpAt_isScFredholm G δ h0 hmono hη' hδ hx' hs' hxη').2.1]

/-- **Memoir Proposition 4.7, p. 102, for the nonlinear `f`**: `f` is sc-smooth on
`H^{3,δ₀}_c(S², u*TQ)`; at the smooth points over the blocks of smooth sections its
linearization is `D₃f(η)`, which is regularizing. -/
theorem memoir_proposition_4_7_nonconst (hδ : 0 < δ 0) :
    IsScSmooth univ (ncBlock_F G δ h0 hmono) ∧
    ∀ (η : Section Euc4 sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
      (x : (secSc A δ h0 hmono) 1) (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1)
      (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1),
      (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη →
      (derivOpAt (ncFull_isScSmooth G δ h0 hmono) hx hs).IsRegularizing :=
  ⟨ncFull_isScSmooth G δ h0 hmono, fun _ hη _ hx hs hxη =>
    (ncFull_derivOpAt_isScFredholm G δ h0 hmono hη hδ hx hs hxη).2.2.2⟩

end Props

end GWMemoir
