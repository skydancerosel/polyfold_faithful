import GWMemoir.NTLinCap
import GWMemoir.NTForm
import GWMemoir.NTPartF
import GWMemoir.NTChartEx

/-!
# The part of the section of a nodal chart on a tree at the nodes is a linear sc-operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre
`c : NTCentre T` on a tree of round spheres with the data `C : NTChart T c`; the generalization of
`GWMemoir.P1NCSLin` §2 (`p1ncsLin`, `p1ncsLin_rep`) and `GWMemoir.P1NCYForm` §3
(`p1ncy_node_form`) from `twoSpheres` to trees.

The partition of the identity on the forms (`GWMemoir.nt_partitionF`) is
`Σ_v R_{F,v} P_v + Σⱼ U⁴ⱼ Q₂ⱼ`, the node part `Σⱼ U⁴ⱼ Q₂ⱼ` multiplying by `Σⱼ χ₄ⱼ²`.

* `ntPartUQ_mem`, `ntNodeUQB`, **`ntNodeUQF`**: `Σⱼ U⁴ⱼ Q₂ⱼ` as an sc-operator of the fibre
  `F_c = ntFib C`;
* **`ntNodeLin C = (Σⱼ U⁴ⱼ Q₂ⱼ) ∘ D' : E_c → F_c`**, an sc-operator;
* `NTNodeCap C η`: every point where some `χ₄ⱼ ≠ 0` lies in the affine region of the chart for
  `η` (`NTCapAt c C.L η y`);
* **`ntNodeLin_rep`**: under `NTNodeCap C η`, `ntNodeLin C x` is the tuple of representatives of
  `(Σⱼ χ₄ⱼ²) f_c(η_x)`, `f_c = ntSecF c C.L` the section of the chart;
* **`nt_node_part_eq`**: for a tuple `w` of representatives of `f_c(η_x)`,
  `Σⱼ U⁴ⱼ Q₂ⱼ w = ntNodeLin C x`: the node part of the section is linear in `x`;
* `ntNodeCap_of_affine`: `NTNodeCap C η` where `|φ ∘ c| < ρ` and `|Γ⁻¹ η| < ρ` on the supports
  of the `χ₄ⱼ` (`P1NAffine C.L ρ`); `ntNodeCap_p1NLoc`, `nt_std_phi_lt`: for `C.L = p1NLoc` and
  the centre `NTCentre.std` it holds for every `η`;
* **`nt_nodeLin_sphTree2`**, **`nt_nodeLin_chain3`**: witnesses, for every section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The node part of the partition on the fibre -/

section Fib

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`U⁴ⱼ Q₂ⱼ` maps the fibre into the fibre.** -/
theorem ntPartUQ_mem (j : Fin T.k) {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) :
    ntPartUQ C j 0 w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
  have hcl : IsClosed {y : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0 |
      ntPartUQ C j 0 y ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono} :=
    (isClosed_fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono).preimage (ntPartUQ C j 0).continuous
  have hsub : ∀ y ∈ formsSub jStd C.ntAtlas C.δ C.h0 C.hmono,
      ntPartUQ C j 0 y ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
    rintro y ⟨ξ, ha, hy⟩
    exact formsSub_le jStd C.ntAtlas C.δ C.h0 C.hmono
      ⟨fun y => ntNChi4 T j y ^ 2 • ξ y, fun y hy => Submodule.smul_mem _ _ (ha y hy),
        ntU4Q₂_rep C j hy⟩
  have hw' : w ∈ closure (formsSub jStd C.ntAtlas C.δ C.h0 C.hmono :
      Set ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  exact closure_minimal hsub hcl hw'

/-- **`Σⱼ U⁴ⱼ Q₂ⱼ` as an sc-operator** on the fibre blocks. -/
def ntNodeUQB :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  IsScOperator.toScOperator (T₀ := ∑ j, ntPartUQ C j 0) fun n =>
    ⟨∑ j, ntPartUQ C j n, fun w => by
      simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, ntPartUQ_toBase]⟩

lemma ntNodeUQB_zero : ntNodeUQB C 0 = ∑ j, ntPartUQ C j 0 :=
  IsScOperator.toScOperator_zero _

/-- **`Σⱼ U⁴ⱼ Q₂ⱼ` as an sc-operator of the fibre `F_c`.** -/
def ntNodeUQF : ScOperator (ntFib C) (ntFib C) :=
  (ntNodeUQB C).restrict (nt_formsDense C) (nt_formsDense C) fun w hw => by
    rw [ntNodeUQB_zero, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun j _ => ntPartUQ_mem C j hw

lemma ntNodeUQF_coe (w : (ntFib C) 0) :
    ((ntNodeUQF C 0 w).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) = ∑ j, ntPartUQ C j 0 w.1 := by
  have key : ∀ u : (fibreBlocks C.A C.δ C.h0 C.hmono) 0,
      ntNodeUQB C 0 u = ∑ j, ntPartUQ C j 0 u := fun u => by
    rw [ntNodeUQB_zero, FunLike.coe_sum, Finset.sum_apply]
  exact key w.1

/-- **The node part of the linearized operator**, `(Σⱼ U⁴ⱼ Q₂ⱼ) ∘ D' : E_c → F_c`. -/
def ntNodeLin : ScOperator (ntEuSc C) (ntFib C) := (ntNodeUQF C).comp (ntD C)

lemma ntNodeLin_coe (x : (ntEuSc C) 0) :
    ((ntNodeLin C 0 x).1 : (fibreBlocks C.A C.δ C.h0 C.hmono) 0) =
      ∑ j, ntPartUQ C j 0 (ntD C 0 x).1 :=
  ntNodeUQF_coe C _

end Fib

/-! ## 2. The node part of the section -/

section Sec

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The supports of the node cut-offs lie in the affine region of the chart for `η`.** -/
def NTNodeCap (η : Section E2 T.X) : Prop :=
  ∀ (j : Fin T.k) (y : T.X.S), ntNChi4 T j y ≠ 0 → NTCapAt c C.L η y

/-- **`χ₄ⱼ² f_c(η) = χ₄ⱼ² ntForm c η`** under `NTNodeCap C η` (generalizing
`p1ncy_node_form`). -/
theorem nt_chi4_secF {η : Section E2 T.X} (hη : NTNodeCap C η) (j : Fin T.k) (y : T.X.S) :
    ntNChi4 T j y ^ 2 • ntSecF c C.L η y = ntNChi4 T j y ^ 2 • ntForm c η y := by
  by_cases h : ntNChi4 T j y = 0
  · simp [h]
  · rw [nt_secF_eq_form (hη j y h)]

/-- **The node part of the section is the image of the linear operator `ntNodeLin C`**: for
`x ∈ E_c` with section `η` and `NTNodeCap C η`, `ntNodeLin C x` is the tuple of representatives
of `(Σⱼ χ₄ⱼ²) f_c(η)` (generalizing `p1ncsLin_rep`). -/
theorem ntNodeLin_rep (x : (ntEuSc C) 0) {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hη : NTNodeCap C η) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun y => (∑ j, ntNChi4 T j y ^ 2) • ntSecF c C.L η y) (ntNodeLin C 0 x).1 := by
  have hD := ntDN_rep C (ntLD C) x hc hr
  have h := ntIsFormRep_finsetSum (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    Finset.univ (f := fun j => fun y => ntNChi4 T j y ^ 2 • ntForm c η y)
    (g := fun j => ntPartUQ C j 0 (ntD C 0 x).1) fun j _ => ntU4Q₂_rep C j hD
  have e : (∑ j, fun y => ntNChi4 T j y ^ 2 • ntForm c η y) =
      fun y => (∑ j, ntNChi4 T j y ^ 2) • ntSecF c C.L η y := by
    funext y
    rw [Finset.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => (nt_chi4_secF C hη j y).symm
  rw [e] at h
  rw [ntNodeLin_coe]
  exact h

/-- **The node part of the section is linear**: if `w` is the tuple of representatives of
`f_c(η)` for the section `η` of `x ∈ E_c` and `NTNodeCap C η` holds, then the node part of the
partition of `w` is `ntNodeLin C x`: `Σⱼ U⁴ⱼ Q₂ⱼ w = ntNodeLin C x`. -/
theorem nt_node_part_eq (x : (ntEuSc C) 0) {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hη : NTNodeCap C η) {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hw : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (ntSecF c C.L η) w) :
    ∑ j, ntPartUQ C j 0 w = (ntNodeLin C 0 x).1 := by
  have h := ntIsFormRep_finsetSum (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    Finset.univ (f := fun j => fun y => ntNChi4 T j y ^ 2 • ntSecF c C.L η y)
    (g := fun j => ntPartUQ C j 0 w) fun j _ => ntU4Q₂_rep C j hw
  have e : (∑ j, fun y => ntNChi4 T j y ^ 2 • ntSecF c C.L η y) =
      fun y => (∑ j, ntNChi4 T j y ^ 2) • ntSecF c C.L η y := by
    funext y
    rw [Finset.sum_apply, Finset.sum_smul]
  rw [e] at h
  exact h.unique (ntNodeLin_rep C x hc hr hη)

end Sec

/-! ## 3. When the supports of the node cut-offs lie in the affine region -/

section Crit

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

lemma nt_isOpen_chi4 : IsOpen {y : T.X.S | ∃ j, ntNChi4 T j y ≠ 0} := by
  have e : {y : T.X.S | ∃ j, ntNChi4 T j y ≠ 0} = ⋃ j, {y | ntNChi4 T j y ≠ 0} := by
    ext y; simp
  rw [e]
  exact isOpen_iUnion fun j =>
    isOpen_ne_fun (contMDiff_ntNodeCut _ _ j).continuous continuous_const

include C in
lemma nt_fold_src_of_chi4 {j : Fin T.k} {y : T.X.S} (h : ntNChi4 T j y ≠ 0) :
    c.fold y ∈ (φp).source :=
  (ntNChi4_for C j).supp y (subset_tsupport _ h)

/-- **`NTNodeCap` from `P1NAffine C.L C.ρ`**: where some `χ₄ⱼ ≠ 0`, `|φ ∘ c| < ρ` and
`|Γ⁻¹ η| < ρ`. -/
theorem ntNodeCap_of_affine {η : Section E2 T.X}
    (h : ∀ y, (∃ j, ntNChi4 T j y ≠ 0) → ‖φp (c.fold y)‖ < C.ρ ∧ ‖ntDown c 1 η y‖ < C.ρ) :
    NTNodeCap C η := fun j _ hy =>
  ntCapAt_of_affine C.L C.hL nt_isOpen_chi4 ⟨j, hy⟩ fun y' ⟨j', hj'⟩ =>
    ⟨nt_fold_src_of_chi4 C hj', h y' ⟨j', hj'⟩⟩

/-- **`NTNodeCap` for `p1NLoc`**: if `C.L = p1NLoc` and `|φ ∘ c| < 1` where some `χ₄ⱼ ≠ 0`,
then `NTNodeCap C η` holds for every `η`. -/
theorem ntNodeCap_p1NLoc (hL : C.L = p1NLoc)
    (h : ∀ (j : Fin T.k) (y : T.X.S), ntNChi4 T j y ≠ 0 → ‖φp (c.fold y)‖ < 1)
    (η : Section E2 T.X) : NTNodeCap C η := fun j y hy => by
  rw [hL]
  refine ntCapAt_p1NLoc η ?_
  filter_upwards [nt_isOpen_chi4.mem_nhds (show y ∈ {y : T.X.S | ∃ j, ntNChi4 T j y ≠ 0}
    from ⟨j, hy⟩)] with y' ⟨j', hj'⟩
  exact ⟨nt_fold_src_of_chi4 C hj', h j' y' hj'⟩

/-- **For the centre `NTCentre.std`, `|φ ∘ c| < 1` where some `χ₄ⱼ ≠ 0`**: on a main component
the cap lies in the upper hemisphere above the height `21/25`, on the others `c = e₂`. -/
theorem nt_std_phi_lt (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) {j : Fin T.k} {y : T.X.S}
    (hy : ntNChi4 T j y ≠ 0) : ‖φp ((NTCentre.std T main h).fold y)‖ < 1 := by
  have hcap : ∃ vb, T.endPt vb ∈ T.X.nodalPts ∧ y ∈ ntCap T (21 / 25) vb := by
    rcases tsupport_ntNodeCut (by norm_num) j (subset_tsupport _ hy) with h1 | h1
    · exact ⟨_, nt_endPt_ends_nodal j false, h1⟩
    · exact ⟨_, nt_endPt_ends_nodal j true, h1⟩
  obtain ⟨⟨v, b⟩, hn, z, hz, rfl⟩ := hcap
  rw [NTCentre.fold_comp_apply]
  by_cases hv : v ∈ main
  · rw [NTCentre.std_u_main hv]
    cases b
    · exact absurd hn (h v hv)
    · have hz' : (21 / 25 : ℝ) ≤ (z : E3) 2 := hz
      exact (p1ncs_phi_lt (x := z) (show (3 / 4 : ℝ) < (z : E3) 2 by linarith)).2
  · rw [(NTCentre.std T main h).u_ghost hv, gwIso_extChartAt_self, norm_zero]
    exact one_pos

end Crit

/-! ## 4. Witnesses -/

/-- **Witness on `sphTree2`** at the centre `ntCentre2` (`= p1NFold`) with the stabilization
point `inl e₁` and the local addition `p1NLoc`: for every section `η` the section of the chart is
`ntForm` where some `χ₄ⱼ ≠ 0`, and for every `x ∈ E_c` with section `η`, `ntNodeLin C x`
represents `(Σⱼ χ₄ⱼ²) f_c(η)`. -/
theorem nt_nodeLin_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      (∀ (η : Section E2 sphTree2.X) (j : Fin sphTree2.k) (y : sphTree2.X.S),
        ntNChi4 sphTree2 j y ≠ 0 → ntSecF ntCentre2 C.L η y = ntForm ntCentre2 η y) ∧
      ∀ (x : (ntEuSc C) 0) (η : Section E2 sphTree2.X), IsContSection ntCentre2.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun y => (∑ j, ntNChi4 sphTree2 j y ^ 2) • ntSecF ntCentre2 C.L η y)
          (ntNodeLin C 0 x).1 := by
  obtain ⟨C, -, hL, -, hδ, hσ⟩ := nt_exists_chart_sphTree2
  have hcap : ∀ η, NTNodeCap C η :=
    ntNodeCap_p1NLoc C hL fun j y hy => nt_std_phi_lt (T := sphTree2) {0} _ hy
  exact ⟨C, hL, hδ, hσ, fun η j y hy => nt_secF_eq_form (hcap η j y hy),
    fun x η hc hr => ntNodeLin_rep C x hc hr (hcap η)⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` (the identity on the first sphere) with the
stabilization points `e₀, e₁` of the first sphere and the local addition `p1NLoc`. -/
theorem nt_nodeLin_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      (∀ (η : Section E2 chain3.X) (j : Fin chain3.k) (y : chain3.X.S),
        ntNChi4 chain3 j y ≠ 0 → ntSecF ntCentre3 C.L η y = ntForm ntCentre3 η y) ∧
      ∀ (x : (ntEuSc C) 0) (η : Section E2 chain3.X), IsContSection ntCentre3.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun y => (∑ j, ntNChi4 chain3 j y ^ 2) • ntSecF ntCentre3 C.L η y)
          (ntNodeLin C 0 x).1 := by
  obtain ⟨C, -, hL, -, hδ, hσ⟩ := nt_exists_chart_chain3
  have hcap : ∀ η, NTNodeCap C η :=
    ntNodeCap_p1NLoc C hL fun j y hy => nt_std_phi_lt (T := chain3) {0} _ hy
  exact ⟨C, hL, hδ, hσ, fun η j y hy => nt_secF_eq_form (hcap η j y hy),
    fun x η hc hr => ntNodeLin_rep C x hc hr (hcap η)⟩

end GWMemoir
