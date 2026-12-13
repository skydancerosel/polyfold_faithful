import GWMemoir.NTKerEx
import GWMemoir.NTSigma
import GWMemoir.NTChartEx

/-!
# The dimension of the kernel of the linearized operator along the centre of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at the centre
`NTCentre.std T {v₀} hm` of a tree of round spheres with one main component `v₀` (the identity
on `v₀`, the constant `e₂` on the other components), the stabilization points on `v₀`.

By `nt_ker_iff` an element `x` of the kernel of `ntD C 0` is a holomorphic vector field `ξ` on
`v₀`, constant on every other component, with matching values at the nodal pairs and vanishing at
the stabilization points.  A holomorphic field which vanishes at `e₀, e₁, e₂` is `0`
(`p1nc_vf_eq_zero`), so `ξ` is the quadratic field `p1ncPoly a b c` with its values at
`e₀, e₁, e₂` (`nt_sl2_onto`); a locally constant matching section is constant
(`ntEq_of_isLocallyConstant`), so the constants on the other components are `ξ(e₂)`.  The
evaluation at `e₀, e₁, e₂` of `v₀` is therefore injective on the kernel, with image the values of
the quadratic fields vanishing at the points of `S²` of the stabilization points; conversely each
such field gives an element of the kernel (`nt_exists_ker_ext`).  Hence, with `s ≤ 3`
stabilization points, `dim ker = 6 − 2 s` (`nt_sl2_finrank`).

In terms of the tree linear algebra of `GWMemoir.NTTreeLin`: the component `v₀` contributes the
`6`-dimensional space of holomorphic fields, each other component the `2`-dimensional space of
constants, each node a matching condition in `E2` onto from the child side; the constraint at the
stabilization points cuts `6` down to `6 − 2 s`, and the matching conditions remove the constants.

## Main results

* `ntKEta_add`, `ntKEta_smul`: the section of a point of `E_c` is linear in the point;
* `ntKerEv3`: the evaluation of the section at `e₀, e₁, e₂` of `v₀` on the kernel,
  **`ntKerEv3_injective`**, **`ntKerEv3_range`**;
* **`nt_finrank_ker`**: `finrank ℝ (ker ntD C 0) = 6 − 2 s` for `s ≤ 3`;
* **`nt_finrank_ker_sphTree2`** (`= 4`, one stabilization point; the value of
  `p1nck_finrank_ker` on the ghost-bubble chart), **`nt_finrank_ker_chain3`** (`= 2`, the
  stabilization points `e₀, e₁` of the first sphere), with the witnesses
  `nt_exists_finrank_ker_sphTree2`, `nt_exists_finrank_ker_chain3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace GWMemoir

/-! ## 1. Linearity of the section -/

section Lin

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

theorem ntKEta_add (x x' : (ntEuSc C) 0) : ntKEta C (x + x') = ntKEta C x + ntKEta C x' := by
  have hs := ntKEta_spec C x
  have hs' := ntKEta_spec C x'
  exact ntKEta_eq C (x := x + x') (hs.1.add hs'.1) (hs.2.2.1.add hs'.2.2.1)

theorem ntKEta_smul (r : ℝ) (x : (ntEuSc C) 0) : ntKEta C (r • x) = r • ntKEta C x := by
  have hs := ntKEta_spec C x
  exact ntKEta_eq C (x := r • x) (hs.1.smul r) (hs.2.2.1.smul r)

/-- Blocks representing the same section along the centre are equal. -/
theorem ntRep_unique {η : Section E2 T.X} {v w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (h : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (h' : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η w) : v = w :=
  Prod.ext (funext fun ik => H_ext_ae ((h.1 ik.1 ik.2).trans (h'.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((h.2 jk.1 jk.2).1.trans (h'.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((h.2 jk.1 jk.2).2).trans ((h'.2 jk.1 jk.2).2).symm)))

/-- A point of `E_c` whose section is `0` is `0`. -/
theorem ntKEta_eq_zero {x : (ntEuSc C) 0} (h : ntKEta C x = 0) : x = 0 := by
  have hr := (ntKEta_spec C x).2.2.1
  rw [h] at hr
  exact Subtype.ext (ntRep_unique C hr (isRep_zero (A := C.ntAtlas)))

end Lin

/-! ## 2. One main component -/

section One

variable {m : ℕ} {T : SphTree m} {v₀ : Fin (T.k + 1)}
  {hmn : ∀ v ∈ ({v₀} : Finset (Fin (T.k + 1))), T.endPt (v, false) ∉ T.X.nodalPts}
  (C : NTChart T (NTCentre.std T {v₀} hmn))

/-- The kernel of `D'` on level `0`. -/
abbrev ntKerSp : Submodule ℝ ((ntEuSc C) 0) :=
  LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)

/-- The points of `S²` of the stabilization points. -/
def ntSigPt (l : Fin C.s) : S2 := (NTSph.proj T.k (C.σ l)).2

lemma nt_sig_eq (l : Fin C.s) : C.σ l = NTSph.comp T.k v₀ (ntSigPt C l) := by
  have h : (NTSph.proj T.k (C.σ l)).1 = v₀ := Finset.mem_singleton.1 (C.hσmain l)
  have e := NTSph.comp_proj T.k (C.σ l)
  rw [h] at e
  exact e.symm

lemma ntSigPt_injective : Injective (ntSigPt C) := fun l l' h =>
  C.hσinj (by rw [nt_sig_eq C l, nt_sig_eq C l', h])

/-- The points `e₀, e₁, e₂`. -/
def ntPt3 : Fin 3 → S2 := fun i => pt i

lemma ntPt3_injective : Injective ntPt3 := pt_injective

/-- **The evaluation at `e₀, e₁, e₂` of the component `v₀`** on the kernel. -/
def ntKerEv3 : ntKerSp C →ₗ[ℝ] (Fin 3 → E2) where
  toFun x i := ntKEta C x.1 (NTSph.comp T.k v₀ (pt i))
  map_add' x x' := by
    funext i
    change ntKEta C (x.1 + x'.1) _ = _
    rw [ntKEta_add]
    rfl
  map_smul' r x := by
    funext i
    change ntKEta C (r • x.1) _ = _
    rw [ntKEta_smul]
    rfl

/-- The section of a kernel element: on `v₀` a holomorphic field, constant elsewhere. -/
lemma nt_ker_hol (x : ntKerSp C) :
    Differentiable ℂ (p1kF 1 (by norm_num) (ntKEta C x.1 ∘ NTSph.comp T.k v₀)) ∧
      Differentiable ℂ (p1kF (-1) (by norm_num) (ntKEta C x.1 ∘ NTSph.comp T.k v₀)) ∧
      ∀ v, v ≠ v₀ → ∀ z, ntKEta C x.1 (NTSph.comp T.k v z) =
        ntKEta C x.1 (NTSph.comp T.k v (pt 2)) := by
  have h := (nt_ker_iff C x.1).1 x.2
  refine ⟨h.1 v₀ (Finset.mem_singleton_self _) 1 _, h.1 v₀ (Finset.mem_singleton_self _) (-1) _,
    fun v hv z => h.2 v (by rwa [Finset.mem_singleton]) z⟩

/-- **A kernel element is determined by its values at `e₀, e₁, e₂` of `v₀`.** -/
theorem ntKerEv3_injective : Injective (ntKerEv3 C) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  set η := ntKEta C x.1 with hη
  obtain ⟨h1, h2, hg⟩ := nt_ker_hol C x
  have hz : ∀ i : Fin 3, (η ∘ NTSph.comp T.k v₀) (pt i) = 0 := fun i => congrFun hx i
  have hξ : η ∘ NTSph.comp T.k v₀ = 0 := p1nc_vf_eq_zero h1 h2 hz
  have hl : IsLocallyConstant η := T.ntIsLocallyConstant_of_comp fun v z => by
    by_cases hv : v = v₀
    · subst hv
      exact (congrFun hξ z).trans (congrFun hξ (pt 2)).symm
    · exact hg v hv z
  have h0 : η = 0 := funext fun y => by
    rw [ntEq_of_isLocallyConstant T.X hl (ntKEta_spec C x.1).2.1 y (NTSph.comp T.k v₀ (pt 0))]
    exact congrFun hξ (pt 0)
  exact Subtype.ext (ntKEta_eq_zero C h0)

/-- **The image of the evaluation**: the values at `e₀, e₁, e₂` of the quadratic fields which
vanish at the points of `S²` of the stabilization points. -/
theorem ntKerEv3_range :
    LinearMap.range (ntKerEv3 C) =
      Submodule.map (ntEv ntPt3) (LinearMap.ker (ntEv (ntSigPt C))) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    set η := ntKEta C x.1 with hη
    obtain ⟨h1, h2, -⟩ := nt_ker_hol C x
    obtain ⟨a, b, c, hp⟩ := nt_sl2_onto (le_refl 3) ntPt3_injective
      (fun i => η (NTSph.comp T.k v₀ (pt i)))
    have hP := p1ncPoly_hol a b c
    set ξ : Section E2 sphere3 := η ∘ NTSph.comp T.k v₀ with hξ
    set P : Section E2 sphere3 := p1ncPoly a b c with hPdef
    have hd1 : Differentiable ℂ (p1kF 1 (by norm_num) (ξ + (-1 : ℝ) • P)) := by
      rw [p1kF_add, p1kF_smul]
      exact h1.add (hP.1.const_smul _)
    have hd2 : Differentiable ℂ (p1kF (-1) (by norm_num) (ξ + (-1 : ℝ) • P)) := by
      rw [p1kF_add, p1kF_smul]
      exact h2.add (hP.2.1.const_smul _)
    have h0 := p1nc_vf_eq_zero hd1 hd2 fun i => by
      change ξ (ntPt3 i) + (-1 : ℝ) • P (ntPt3 i) = 0
      rw [hp i, neg_one_smul]
      exact add_neg_cancel _
    have hξP : ∀ z, ξ z = P z := fun z => by
      have := congrFun h0 z
      change ξ z + (-1 : ℝ) • P z = 0 at this
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    refine ⟨(a, b, c), (mem_ker_ntEv _ a b c).2 fun l => ?_, funext fun i => ?_⟩
    · refine (hξP (ntSigPt C l)).symm.trans ?_
      change η (NTSph.comp T.k v₀ (ntSigPt C l)) = 0
      rw [← nt_sig_eq C l]
      exact (ntKEta_spec C x.1).2.2.2 l
    · exact (hξP (pt i)).symm
  · rintro ⟨⟨a, b, c⟩, hk, rfl⟩
    have hP := p1ncPoly_hol a b c
    obtain ⟨x, hx, hx0⟩ := nt_exists_ker_ext C (p1ncPoly_sm a b c) hP.1 hP.2.1
      ((mem_ker_ntEv _ a b c).1 hk)
    refine ⟨⟨x, hx0⟩, funext fun i => ?_⟩
    change ntKEta C x (NTSph.comp T.k v₀ (pt i)) = p1ncPoly a b c (pt i)
    rw [hx, ntKExt_main _ (Finset.mem_singleton_self v₀)]

/-- **The dimension of the kernel of `D'` on a tree chart with one main component**: for `s ≤ 3`
stabilization points on the main component, `dim ker (ntD C 0) = 6 − 2 s`. -/
theorem nt_finrank_ker (hs : C.s ≤ 3) : finrank ℝ (ntKerSp C) = 6 - 2 * C.s := by
  have hinj : Injective (ntEv ntPt3) := by
    have h := nt_sl2_finrank (le_refl 3) ntPt3_injective
    have hk : LinearMap.ker (ntEv ntPt3) = ⊥ := Submodule.finrank_eq_zero.1 (by rw [h])
    exact LinearMap.ker_eq_bot.1 hk
  rw [← nt_sl2_finrank hs (ntSigPt_injective C),
    (LinearEquiv.ofInjective _ (ntKerEv3_injective C)).finrank_eq, ntKerEv3_range C]
  exact ((Submodule.equivMapOfInjective _ hinj _).finrank_eq).symm

end One

/-! ## 3. Instances -/

/-- **`dim ker = 4` on `sphTree2`** at the centre `ntCentre2` with one stabilization point. -/
theorem nt_finrank_ker_sphTree2 (C : NTChart sphTree2 ntCentre2) (hs : C.s = 1) :
    finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 4 := by
  have h := nt_finrank_ker (T := sphTree2) (v₀ := 0) C (by omega)
  rw [hs] at h
  exact h

/-- **`dim ker = 2` on the chain of three spheres** at the centre `ntCentre3` with two
stabilization points. -/
theorem nt_finrank_ker_chain3 (C : NTChart chain3 ntCentre3) (hs : C.s = 2) :
    finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 2 := by
  have h := nt_finrank_ker (T := chain3) (v₀ := 0) C (by omega)
  rw [hs] at h
  exact h

/-- **Witness on `sphTree2`**: the chart of `nt_exists_chart_sphTree2` (stabilization point
`inl e₁`) has a kernel of dimension `4`. -/
theorem nt_exists_finrank_ker_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 4 := by
  obtain ⟨C, -, -, -, -, e, hσ⟩ := nt_exists_chart_sphTree2
  exact ⟨C, ⟨e, hσ⟩, nt_finrank_ker_sphTree2 C e⟩

/-- **Witness on the chain of three spheres**: the chart of `nt_exists_chart_chain3`
(stabilization points `e₀, e₁` of the first sphere) has a kernel of dimension `2`. -/
theorem nt_exists_finrank_ker_chain3 :
    ∃ C : NTChart chain3 ntCentre3, (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      finrank ℝ (LinearMap.ker (ntD C 0 : (ntEuSc C) 0 →ₗ[ℝ] (ntFib C) 0)) = 2 := by
  obtain ⟨C, -, -, -, -, e, hσ⟩ := nt_exists_chart_chain3
  exact ⟨C, ⟨e, hσ⟩, nt_finrank_ker_chain3 C e⟩

end GWMemoir
