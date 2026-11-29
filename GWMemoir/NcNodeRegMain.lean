import GWMemoir.NcNodeRegLocal
import GWMemoir.NcNodeDerWitness

/-!
# Proposition 4.7 near the nonconstant nodal map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102)
and Theorem 4.17 (p. 110), for the filled section `f̃(a, η) = T_a η + Ñ(η)` of
`GWMemoir.NcNodeFilled`, on two spheres joined at a node.

The argument, for `η` of class `(3+m, δ_m)` with `f̃(a, η)` of class `(3+m, δ_{m+1})`:

1. `Θ̂_a` is an sc-isomorphism and `K_a` is an sc⁺-operator, so `D η + Ñ(η)` is of class
   `(3+m, δ_{m+1})`.
2. On the blocks, `D η + Ñ(η) = L_{p_u, η}(η + p_u)` (`nreg_NL_eq`); the disc equation and
   `ncFR_core` give every disc block of `η + p_u`, hence of `η`, of class `H^{4+m,0}`
   (`nregDisc_up`).
3. With the bump `ρ` of `GWMemoir.NcNodeRegLocal`, `ρ η` is of class `(4+m, δ_{m+1})`
   (`nreg_mul_up`), and `Ñ(ρ η) = Ñ(η)` (`nreg_NL_loc`).  So `D((1 − ρ) η)` is of class
   `(3+m, δ_{m+1})`, and `D` is regularizing (`crScN_isRegularizing`): `(1 − ρ) η` is of class
   `(4+m, δ_{m+1})`.

The hypothesis is that `χ` vanishes near the closure of the polar regions and the nodal points.
It holds for the data of the witness.

* **`nreg_regular`**: the step above for `D + Ñ`;
* **`memoir_proposition_4_7_ncNode`**: `Prop_4_7 U f̃`, sc-smooth and regularizing, in memoir
  form;
* **`nreg_witness`**: on `E = ℝ²`, data with `u` nonconstant and `J` not constant along `u`
  for which Propositions 4.7, 4.23 and 4.8 hold for `f̃`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)

section Main

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG

/-- **Regularity of `D + Ñ`**: for `η` of class `(3+m, δ_m)`, if `D η + Ñ(η)` is of class
`(3+m, δ_{m+1})`, then `η` is of class `(4+m, δ_{m+1})`. -/
theorem nreg_regular (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0)
    (m : ℕ) (z : SE m)
    (hg : DD 0 ((SE).toBase m z) + N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) ∈
      range ((SF).toBase (m + 1))) :
    (SE).toBase m z ∈ range ((SE).toBase (m + 1)) := by
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := N.nreg_exists_bump hχc
  have hcc : NcFrCoreMat A (nregC (E := E) ρ) := nregC_core hρ hρ0
  set z0 := (SE).toBase m z with hz0
  have hz0v : z0.1 = (blocks A δ h0 hmono).toBase m z.1 :=
    N.secScN_coe_toBase hsm G δ h0 hmono hA hδ hδ0 hG m z
  -- the equation on the blocks
  obtain ⟨f', hf'⟩ := (mem_range_toBase_ofSubspace (fibreBlocks A δ h0 hmono)
    (formsDense_twoSpheres N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) (m + 1) _).1 hg
  have hD : (DD 0 z0).1 = linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0 z0.1 := by
    rw [crScN_lvl]
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (N.D.acs.J 0) z0.1 = _
    rw [linOpNL_zero]
    rfl
  have hsum : (DD 0 z0 + N.nS hsm G δ h0 hmono hA hδ hδ0 hG z0).1 =
      N.nregL G δ h0 hmono ((blocks A δ h0 hmono).toBase m (N.Pu δ h0 hmono hA hδ m))
        ((blocks A δ h0 hmono).toBase m z.1)
        ((blocks A δ h0 hmono).toBase m (z.1 + N.Pu δ h0 hmono hA hδ m)) := by
    change (DD 0 z0).1 + N.NL G δ h0 hmono hA hδ 0 z0.1 = _
    rw [hD, N.nreg_NL_eq G δ h0 hmono hA hδ, map_add ((blocks A δ h0 hmono).toBase m),
      N.toBase_Pu, ← hz0v]
  -- `w = χ w` on the disc blocks of `η + p_u`
  obtain ⟨η, -, hr⟩ := ncDer_exists_section z0.2
  have hrξ : IsRep (η + N.u)
      ((blocks A δ h0 hmono).toBase m (z.1 + N.Pu δ h0 hmono hA hδ m)) := by
    rw [map_add ((blocks A δ h0 hmono).toBase m), N.toBase_Pu, ← hz0v]
    exact hr.add (N.isRep_Pu δ h0 hmono hA hδ)
  -- every disc block of `η` is of class `H^{4+m,0}`
  have hup : ∀ il : Fin A.nd × Fin (Module.finrank ℝ E),
      ∃ u : H (2 + m + 2) (le_refl (0 : ℝ)), H.val u = H.val (z.1.1 il) := by
    rintro ⟨i, l⟩
    obtain ⟨u, hu⟩ := N.nregDisc_up G δ h0 hmono m (N.Pu δ h0 hmono hA hδ m) z.1
      (z.1 + N.Pu δ h0 hmono hA hδ m) (fun jk => nreg_chiP_of_rep δ h0 hmono hrξ jk) f'
      (hf'.trans hsum) i l
    have e1 := val_blocks_toBase m (N.Pu δ h0 hmono hA hδ m) (i, l)
    rw [N.toBase_Pu] at e1
    have e2 := val_blocks_toBase (m + 1) (N.Pu δ h0 hmono hA hδ (m + 1)) (i, l)
    rw [N.toBase_Pu] at e2
    have e3 : H.val ((z.1 + N.Pu δ h0 hmono hA hδ m).1 (i, l)) =
        H.val (z.1.1 (i, l)) + H.val ((N.Pu δ h0 hmono hA hδ m).1 (i, l)) :=
      map_add (valCLM (3 + m) (Neck.δ_nonneg δ h0 hmono m)) _ _
    refine ⟨u - inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1))
      (by omega : 2 + m + 2 ≤ 3 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1))
        ((N.Pu δ h0 hmono hA hδ (m + 1)).1 (i, l)), ?_⟩
    have e4 : H.val (u - inclH (le_refl 0) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (by omega : 2 + m + 2 ≤ 3 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1))
          ((N.Pu δ h0 hmono hA hδ (m + 1)).1 (i, l))) =
        H.val u - H.val ((N.Pu δ h0 hmono hA hδ (m + 1)).1 (i, l)) :=
      map_sub (valCLM (2 + m + 2) (le_refl 0)) _ _
    rw [e4, hu, e3, ← e1, e2]
    abel
  -- `ρ η` is on level `m + 1`
  set r0 : SE 0 := ⟨ncFrMulL A δ h0 hmono hcc.1 0 z0.1, ncFr_mul_mem A δ h0 hmono hcc z0.2⟩
    with hr0def
  have hr0 : r0 ∈ range ((SE).toBase (m + 1)) := by
    refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono)
      (sectionsDense_twoSpheres N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG) (m + 1) r0).2 ?_
    change ncFrMulL A δ h0 hmono hcc.1 0 z0.1 ∈ _
    rw [hz0v]
    exact nreg_mul_up δ h0 hmono hcc.1 m z.1 hup
  obtain ⟨y1, hy1⟩ := hr0
  -- `Ñ(ρ η) = Ñ(η)`
  have hN : N.nS hsm G δ h0 hmono hA hδ hδ0 hG r0 = N.nS hsm G δ h0 hmono hA hδ hδ0 hG z0 :=
    Subtype.ext (N.nreg_NL_loc hsm G δ h0 hmono hA hδ hcc hρ1 z0.2)
  -- `D(ρ η) + Ñ(ρ η)` is on level `m + 1`
  have h2 : DD 0 r0 + N.nS hsm G δ h0 hmono hA hδ hδ0 hG r0 ∈ range ((SF).toBase (m + 1)) := by
    refine ⟨DD (m + 1) y1 + N.nSn hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) y1, ?_⟩
    rw [map_add, (DD).toBase_comm, N.toBase_nSn, hy1]
  -- `D((1 − ρ) η)` is on level `m + 1`
  have h3 : DD 0 (z0 - r0) ∈ range ((SF).toBase (m + 1)) := by
    obtain ⟨a1, ha1⟩ := hg
    obtain ⟨a2, ha2⟩ := h2
    refine ⟨a1 - a2, ?_⟩
    rw [map_sub ((SF).toBase (m + 1)), ha1, ha2, map_sub (DD 0), hN]
    abel
  obtain ⟨y2, hy2⟩ := crScN_isRegularizing N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (m + 1)
    (z0 - r0) h3
  exact ⟨y2 + y1, by rw [map_add, hy2, hy1, sub_add_cancel]⟩

/-- **Memoir Proposition 4.7, p. 102, near the nonconstant nodal map**, for the filled section
`f̃(a, η) = T_a η + Ñ(η)` on `U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`: `f̃` is sc-smooth and
regularizing, when `χ` vanishes near the closure of the polar regions and the nodal points. -/
theorem memoir_proposition_4_7_ncNode
    (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0) :
    Prop_4_7 UU (N.fN hsm G δ h0 hmono hA hδ hδ0 hG) := by
  refine ⟨N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG, fun m x _ hx => ?_⟩
  obtain ⟨a, z⟩ := x
  rw [linFamDom_toBase] at hx ⊢
  change N.fN hsm G δ h0 hmono hA hδ hδ0 hG (a, (SE).toBase m z) ∈
    range ((SF).toBase (m + 1)) at hx
  have hreg : (SE).toBase m z ∈ range ((SE).toBase (m + 1)) := by
    refine N.nreg_regular hsm G δ h0 hmono hA hδ hδ0 hG hχc m z ?_
    by_cases hs : GlueSmall hG a
    · rw [N.fN_of_ne hsm G δ h0 hmono hA hδ hδ0 hG hs.1 hs.2] at hx
      set Θ := hatScale N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hs.1 hs.2 with hΘ
      set K := glueK N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hs.1 hs.2 with hK
      obtain ⟨y, hy⟩ := hx
      have h1 : (DD + K.toScOperator) 0 ((SE).toBase m z) +
          N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) ∈
            range ((SF).toBase (m + 1)) := by
        refine ⟨(Θ (m + 1)).symm y, ?_⟩
        rw [Θ.symm_toBase_comm, hy, ScIso.toScOperator_apply,
          ContinuousLinearEquiv.symm_apply_apply]
      have h2 : K.toScOperator 0 ((SE).toBase m z) ∈ range ((SF).toBase (m + 1)) :=
        ⟨K m z, by rw [← K.toScOperator.toBase_comm m z, ScPlus.toScOperator_apply]; rfl⟩
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      refine ⟨y1 - y2, ?_⟩
      rw [map_sub, hy1, hy2, ScOperator.add_apply]
      abel
    · have e : N.fN hsm G δ h0 hmono hA hδ hδ0 hG (a, (SE).toBase m z) =
          DD 0 ((SE).toBase m z) + N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) := by
        change glueFam N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG a 0 ((SE).toBase m z) +
          N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) = _
        rw [glueFam_of_not N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hs]
      rwa [e] at hx
  obtain ⟨w, hw⟩ := hreg
  exact ⟨(a, w), by rw [linFamDom_toBase]; exact Prod.ext rfl hw⟩

end Main

/-! ## The witness -/

section Witness

/-- **Data with a nonconstant map and a cut-off vanishing near the closure of the polar regions
and the nodal points**: for every `J` with `Γ` invertible and `e ∈ E` there are
`N : NcNodeData E A` with this `J`, `u(y₀) = e`, `u = 0` at the nodal points and `χ = 0` near
every point of the closure of `ncFrPol`. -/
theorem nreg_exists_ncNodeData (hA : IsStdNeck A) (D : NcAnyData E) (e : E) :
    ∃ N : NcNodeData E A, N.D = D ∧ N.u y0 = e ∧ (∀ j, N.u (A.node j) = 0) ∧
      ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := by
  obtain ⟨i0, hi0⟩ := exists_disc_y0 hA
  set W : Set twoSpheres.S :=
    discSet (A.center i0) (A.ε i0) ∩ ⋂ j : Fin A.nn, (polK (A := A) j)ᶜ with hWdef
  have hW : IsOpen W := (isOpen_discSet _ _).inter
    (isOpen_iInter_of_finite fun j => (isCompact_polK hA j).isClosed.isOpen_compl)
  have hy0 : y0 ∈ W := ⟨hi0, mem_iInter.2 fun j h => y0_not_mem_hol hA j (polK_sub hA j h)⟩
  obtain ⟨f, -, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 (hW.mem_nhds hy0)
  have h1 : {y | f y = 1} ∈ 𝓝 y0 := f.eventuallyEq_one
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y0).mem_iff.1 h1
  have hoff : ∀ y, y ∉ W → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hf h)
  have hcl : closure (ncFrPol A) ⊆ ⋃ j, polK (A := A) j :=
    closure_minimal (fun y hy => mem_iUnion.2 (ncFrPol_sub_polK hA hy))
      (isClosed_iUnion_of_finite fun j => (isCompact_polK hA j).isClosed)
  refine ⟨⟨D, fun y => b y • e, b.contMDiff.smul contMDiff_const, ⟨f, f.contMDiff⟩,
    fun y => f.nonneg, fun y => f.le_one, fun y hy => ?_, i0, hf.trans inter_subset_left,
    fun j p hp => hoff _ fun h => (mem_iInter.1 h.2 j) (polar_mem_polK j hp)⟩, rfl, ?_,
    fun j => ?_, fun y hy => ?_⟩
  · have : b y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb h)
    change b y • e = 0
    rw [this, zero_smul]
  · change b y0 • e = e
    rw [b.eq_one, one_smul]
  · have hn : f (A.node j) = 0 := hoff _ fun h => (mem_iInter.1 h.2 j) (node_mem_polK hA j)
    have : b (A.node j) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h' : f (A.node j) = 1 := hb h
      rw [hn] at h'
      exact zero_ne_one h'
    change b (A.node j) • e = 0
    rw [this, zero_smul]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcl hy)
    have hnot : y ∉ tsupport f := fun h => (mem_iInter.1 (hf h).2 j) hj
    exact (notMem_tsupport_iff_eventuallyEq.1 hnot).mono fun _ h => h

end Witness

end NcNodeData

open NcNodeData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure `J` of `ncNodeJ` and the weights
`nodeWeights`, there are an atlas with the standard neck charts, gluing data and data `N` with
`u` nonconstant, `J` not constant along `u` and `χ = 0` near the closure of the polar regions
and the nodal points, for which the filled section `f̃(a, η) = T_a η + Ñ(η)` satisfies
Proposition 4.7 (sc-smooth and regularizing), Proposition 4.23 (with `A = ℂ × 0`,
`H = 0 × H^{3,δ₀}_c`) and Proposition 4.8 in memoir form. -/
theorem nreg_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (N : NcNodeData NcJR2 A),
      N.D = ncNodeJ ∧
      (∃ y y', N.u y ≠ N.u y') ∧
      (∃ y y', N.D.acs.J (N.u y) ≠ N.D.acs.J (N.u y')) ∧
      (∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, N.chi y' = 0) ∧
      Prop_4_7 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      Prop_4_23 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (linFamA (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (linFamH (secScN N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG))
        (N.isScSmooth_fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) ∧
      Prop_4_8 (glueU N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (N.fN hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := NcJR2) (0 : NcJR2)
  obtain ⟨N, hND, hu0, hun, hχc⟩ := nreg_exists_ncNodeData hA ncNodeJ ncNodeE
  have hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0 := fun y hy => hχc y (subset_closure hy)
  obtain ⟨j, -⟩ := A.nodal_node s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (Sum.inl (pt 2))
    (Sym2.mem_mk_left _ _)
  refine ⟨A, hsm, G, hA, hG, N, hND, ⟨y0, A.node j, by rw [hu0, hun j]; exact ncNodeE_ne⟩,
    ⟨y0, A.node j, ?_⟩, hχc, N.memoir_proposition_4_7_ncNode _ _ _ _ _ _ _ _ _ hχc,
    N.memoir_proposition_4_23_ncNode _ _ _ _ _ _ _ _ _ hχ,
    N.memoir_proposition_4_8_ncNode _ _ _ _ _ _ _ _ _ hχ⟩
  rw [hu0, hun j, hND]
  exact ncNodeJ_ne

end GWMemoir
