import GWMemoir.NTFillDisc
import GWMemoir.NTNodeTree
import GWMemoir.NTParDom

/-!
# The filled section of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116),
Proposition 4.23 (p. 118) and Proposition 4.25 (p. 121), for genus `0`, `Q = ℙ¹ = S²`,
`J = jStd`, at a normalized centre `c : NTCentre T` on a tree of round spheres with the data
`C : NTChart T c`; the generalization of `GWMemoir.P1NCGFill`, `GWMemoir.P1NCBBlk` and
`GWMemoir.P1NCPFill` from `twoSpheres` (one node) to trees (`T.k` nodes).

The gluing parameters are `a = (aⱼ)ⱼ ∈ ℂ^{T.k}`, one for each node.  At the node `j` the model
is the family `T⁽ʲ⁾_a` of `T.ntNodeModelAt` (`ntFiMod C j`) on the sections along the constant
map `e₂`, with `T⁽ʲ⁾_0 = D` and, for `0 < |a| < r`, `T⁽ʲ⁾_a = ntFilled` (the filled operator of
the glued node).  With `Θ⁻ⱼ = R₂ⱼ = χ₄ⱼ Γ⁻¹` (`ntFiDn`), `Θ⁺ⱼ = Uⱼ = χ₃ⱼ Γ` (`ntFiUp`) and
smooth points `eⱼ`, the filled section is

  `f̃(a, x) = ntN x + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`.

## Main results

* `ntFill C hcap e`, **`nt_fill_eq`**: `ntFill C hcap e = ppMap (ntS C) (ntDiscN C hcap) (ntc C e)`
  with the linear family `ntS C a = ntNodeLin C + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) Θ⁻ⱼ` and
  `ntc C e a = Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) eⱼ`;
* `ntA0 C > 0`, the least of the radii of the node models (and `1`);
* **`isScSmooth_ntFill`**: sc-smooth on `{‖a‖ < ntA0 C} × E_c`, for smooth points `eⱼ`;
  `isScSmooth_ntFill_dom` on `ntDom C hcap = {‖a‖ < ntA0 C} × {‖x‖ < ntRad C hcap}`;
* **`ntFill_zero`**: `f̃(0, x) = ntN x`; `ntGl_zero`: the part of the gluing parameters
  vanishes at `a = 0`; **`ntFill_rep`**: on the ball, `f̃(0, x)` represents `f_c(η_x)`;
* `ntFill_witness_sphTree2`, `ntFill_witness_chain3`: the hypotheses can be met.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "VV" => Fin T.k → ℂ

/-! ## 1. The operators at the nodes -/

section Ops

/-- **The node model at the node `j`** of the chart. -/
abbrev ntFiMod (j : Fin T.k) :
    NTNodeModel jStd T.chartsOnto (T.neckSmooth_of_isStdNeck C.hA) C.G C.δ C.h0 C.hmono
      (ntNodeX C.A j) (ntNodeY C.A j) :=
  T.ntNodeModelAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j

/-- **`Θ⁻ⱼ = R₂ⱼ = χ₄ⱼ Γ⁻¹`** from `E_c` to the sections along the constant map `e₂`. -/
def ntFiDn (j : Fin T.k) : ScOperator (ntEuSc C) SC :=
  ntR₂Sc C j (nt_isScSubspace_Eu C) (ntEu_le C)

/-- `Θ⁺ⱼ = χ₃ⱼ Γ` maps the fibre at the constant map into the fibre at `c.fold`. -/
theorem ntFiUp_mem (j : Fin T.k) {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono) :
    ntUB C j 0 w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
  have hw' : w ∈ formsSub jStd C.A C.δ C.h0 C.hmono :=
    (fibreSpace_eq_formsSub jStd C.A C.δ C.h0 C.hmono) ▸ hw
  rw [fibreSpace_eq_formsSub]
  obtain ⟨ξ, ha, hr⟩ := hw'
  rw [ntUB, ntUpFB_zero]
  exact ⟨ntUpF c _ ξ, ntUpF_anti (ntNChi3_for C j).supp ha,
    ntUpF_isFormRep C (ntNChi3_for C j) hr⟩

/-- **`Θ⁺ⱼ = Uⱼ = χ₃ⱼ Γ`** from the fibre at the constant map `e₂` to the fibre `F_c`. -/
def ntFiUp (j : Fin T.k) (hdF : FormsDense jStd C.A C.δ C.h0 C.hmono) :
    ScOperator (fibreSc jStd C.A C.δ C.h0 C.hmono hdF) (ntFib C) :=
  (ntUB C j).restrict hdF (nt_formsDense C) fun _ hw => ntFiUp_mem C j hw

lemma ntFiUp_coe (j : Fin T.k) (hdF : FormsDense jStd C.A C.δ C.h0 C.hmono) (n : ℕ)
    (w : (fibreSc jStd C.A C.δ C.h0 C.hmono hdF) n) :
    (ntFiUp C j hdF n w).1 = ntUB C j n w.1 :=
  rfl

end Ops

/-! ## 2. The filled section -/

section Fill

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T
set_option quotPrecheck false in
local notation "UU" j => ntFiUp C j (ntFiMod C j).hdF

/-- **The part of the gluing parameter at the node `j`**:
`(a, x) ↦ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`. -/
def ntGlJ (e : Fin T.k → SC 0) (j : Fin T.k) (p : (parDom VV (ntEuSc C)) 0) : (ntFib C) 0 :=
  (UU j) 0 ((TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) - (TT j) 0 0 (e j + ntFiDn C j 0 p.2))

/-- **The part of the gluing parameters**, `Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`. -/
def ntGl (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) : (ntFib C) 0 :=
  ∑ j, ntGlJ C e j p

/-- **The filled section** `f̃(a, x) = ntN x + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0)(eⱼ + Θ⁻ⱼ x)`. -/
def ntFill (hcap : NTNodeDiscs c) (e : Fin T.k → SC 0) (p : (parDom VV (ntEuSc C)) 0) :
    (ntFib C) 0 :=
  ntN C hcap p.2 + ntGl C e p

/-- **The linear family** `S_a = ntNodeLin C + Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) Θ⁻ⱼ`. -/
def ntS (a : VV) : ScOperator (ntEuSc C) (ntFib C) where
  lvl n := ntNodeLin C n +
    ∑ j, ((UU j) n).comp (((TT j) (a j) n - (TT j) 0 n).comp (ntFiDn C j n))
  incl_comm n x := by
    simp only [_root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, _root_.sub_apply, map_add, map_sum, map_sub,
      ScOperator.incl_comm]

lemma ntS_apply (a : VV) (n : ℕ) (x : (ntEuSc C) n) :
    ntS C a n x = ntNodeLin C n x +
      ∑ j, (UU j) n ((TT j) (a j) n (ntFiDn C j n x) - (TT j) 0 n (ntFiDn C j n x)) := by
  change (ntNodeLin C n + ∑ j, ((UU j) n).comp
    (((TT j) (a j) n - (TT j) 0 n).comp (ntFiDn C j n))) x = _
  simp only [_root_.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, _root_.sub_apply]

/-- **The part of the parameters** `c(a) = Σⱼ Θ⁺ⱼ (T⁽ʲ⁾_{aⱼ} − T⁽ʲ⁾_0) eⱼ`. -/
def ntc (e : Fin T.k → SC 0) (a : VV) : (ntFib C) 0 :=
  ∑ j, (UU j) 0 ((TT j) (a j) 0 (e j) - (TT j) 0 0 (e j))

/-- `c(a)` is a smooth point when the `eⱼ` are. -/
lemma ntc_smooth {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (a : VV) :
    ntc C e a ∈ (ntFib C).smooth :=
  Submodule.sum_mem _ fun j _ => ((UU j)).map_smooth
    (Submodule.sub_mem _ (((TT j) (a j)).map_smooth (he j)) (((TT j) 0).map_smooth (he j)))

/-- **The filled section is `S_a x + N(x) + c(a)`**, `N = ntDiscN C hcap`. -/
theorem nt_fill_eq (hcap : NTNodeDiscs c) (e : Fin T.k → SC 0) :
    ntFill C hcap e = ppMap (ntS C) (ntDiscN C hcap) (ntc C e) := by
  funext p
  have hj : ∀ j, ntGlJ C e j p =
      (UU j) 0 ((TT j) (p.1 j) 0 (ntFiDn C j 0 p.2) - (TT j) 0 0 (ntFiDn C j 0 p.2)) +
        (UU j) 0 ((TT j) (p.1 j) 0 (e j) - (TT j) 0 0 (e j)) := fun j => by
    unfold ntGlJ
    simp only [map_add, map_sub]
    abel
  rw [ppMap, ntS_apply, ntFill, ntN, ntGl, ntc, Finset.sum_congr rfl fun j _ => hj j,
    Finset.sum_add_distrib]
  abel

/-- **At `a = 0` the part of the gluing parameters vanishes.** -/
theorem ntGl_zero (e : Fin T.k → SC 0) (x : (ntEuSc C) 0) :
    ntGl C e ((0 : VV), x) = 0 := by
  unfold ntGl
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold ntGlJ
  change (UU j) 0 ((TT j) 0 0 _ - (TT j) 0 0 _) = 0
  rw [sub_self, map_zero]

/-- For `e = 0` the part of the gluing parameters vanishes on `V ⊕ 0`. -/
theorem ntGl_zero_right (a : VV) : ntGl C (fun _ => 0) (a, (0 : (ntEuSc C) 0)) = 0 := by
  unfold ntGl
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold ntGlJ
  simp only [map_zero, add_zero, sub_zero]

/-- **At `a = 0` the filled section is `ntN`.** -/
theorem ntFill_zero (hcap : NTNodeDiscs c) (e : Fin T.k → SC 0) (x : (ntEuSc C) 0) :
    ntFill C hcap e ((0 : VV), x) = ntN C hcap x := by
  rw [ntFill, ntGl_zero, add_zero]

/-- **On the ball, `f̃(0, x)` represents the section `f_c(η_x)` of the chart.** -/
theorem ntFill_rep (hcap : NTNodeDiscs c) (e : Fin T.k → SC 0) {x : (ntEuSc C) 0}
    (hx : ‖x‖ < ntRad C hcap) {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hη : NTNodeCap C η) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntSecF c C.L η)
      (ntFill C hcap e ((0 : VV), x)).1 := by
  rw [ntFill_zero]
  exact ntN_rep C hcap hx hc hr hη

/-- For `0 < |aⱼ| < r⁽ʲ⁾`, `T⁽ʲ⁾_{aⱼ}` is the filled operator of the node `j`. -/
theorem ntGlJ_of_ne (e : Fin T.k → SC 0) (j : Fin T.k) {p : (parDom VV (ntEuSc C)) 0}
    (ha : p.1 j ≠ 0) (ha0 : ‖p.1 j‖ < (ntFiMod C j).r) :
    (ntGlJ C e j p).1 = ntUB C j 0
      (ntFilled jStd T.chartsOnto C.G C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) (p.1 j)
          (e j + ntFiDn C j 0 p.2).1 -
        linOpNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (jStd.J (pt 2 : S2))
          (e j + ntFiDn C j 0 p.2).1) := by
  change ntUB C j 0 (((TT j) (p.1 j) 0 _).1 - ((TT j) 0 0 _).1) = _
  rw [(ntFiMod C j).glue _ ha ha0, (ntFiMod C j).zero]
  rfl

end Fill

/-! ## 3. The radius in the gluing parameters and sc-smoothness -/

section Smooth

/-- **The radius in the gluing parameters**: the least of `1` and the radii of the node
models. -/
def ntA0 : ℝ :=
  (insert 1 (Finset.univ.image fun j : Fin T.k => (ntFiMod C j).r)).min'
    (Finset.insert_nonempty _ _)

theorem ntA0_pos : 0 < ntA0 C := by
  refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
  rcases Finset.mem_insert.1 hy with h | h
  · rw [h]; exact one_pos
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (ntFiMod C j).hr

lemma ntA0_le (j : Fin T.k) : ntA0 C ≤ (ntFiMod C j).r :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- The coordinate `(a, x) ↦ (aⱼ, Θ⁻ⱼ x)` as an sc-operator. -/
def ntFiCoord (j : Fin T.k) : ScOperator (parDom VV (ntEuSc C)) (parDom ℂ SC) :=
  (ScOperator.ofConst (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.k => ℂ) j)).prodMap
    (ntFiDn C j)

/-- `(a, x) ↦ (aⱼ, eⱼ + Θ⁻ⱼ x)` is sc-smooth for a smooth point `eⱼ`. -/
theorem isScSmooth_ntFiAff (j : Fin T.k) {e : SC 0} (he : e ∈ (SC).smooth)
    {U : Set ((parDom VV (ntEuSc C)) 0)} (hU : IsScDomain (parDom VV (ntEuSc C)) U) :
    IsScSmooth (E := parDom VV (ntEuSc C)) (F := parDom ℂ SC) U
      fun p => (p.1 j, e + ntFiDn C j 0 p.2) := by
  have h1 := (ntFiCoord C j).isScSmooth hU
  have hk : (((0 : ℂ), e) : (parDom ℂ SC) 0) ∈ (parDom ℂ SC).smooth := by
    refine (parDom ℂ SC).mem_smooth_iff.2 fun n => ?_
    obtain ⟨y, hy⟩ := (SC).mem_smooth_iff.1 he n
    exact ⟨((0 : ℂ), y), by rw [parDom_toBase, hy]⟩
  have h2 := isScSmooth_const_of_mem_smooth (G := parDom VV (ntEuSc C)) (F := parDom ℂ SC) hU hk
  refine (h1.add hU h2).congr hU fun p _ => ?_
  refine Prod.ext ?_ ?_
  · exact add_zero (p.1 j)
  · exact add_comm _ _

/-- **The part of the gluing parameter at the node `j` is sc-smooth** on `{‖a‖ < ntA0 C}`. -/
theorem isScSmooth_ntGlJ {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) (j : Fin T.k) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) (ntGlJ C e j) := by
  have hU : IsScDomain (parDom VV (ntEuSc C)) (parU VV (ntEuSc C) (ntA0 C)) := isScDomain_parU
  have hα := isScSmooth_ntFiAff C j (he j) hU
  have e1 := IsScSmooth.comp hU isScDomain_parU (ntFiMod C j).M.hTs hα fun p hp =>
    show ‖p.1 j‖ < (ntFiMod C j).r from
      ((norm_le_pi_norm p.1 j).trans_lt hp).trans_le (ntA0_le C j)
  have e2 := hα.snd hU
  have e3 := IsScSmooth.comp hU (isScDomain_univ _)
    (((ntFiMod C j).M.T 0).isScSmooth (isScDomain_univ _)) e2 (mapsTo_univ _ _)
  have e4 := e1.sub hU e3
  have e5 := IsScSmooth.comp hU (isScDomain_univ _)
    ((ntFiUp C j (ntFiMod C j).hdF).isScSmooth (isScDomain_univ _)) e4 (mapsTo_univ _ _)
  exact e5.congr hU fun p _ => rfl

/-- **The part of the gluing parameters is sc-smooth** on `{‖a‖ < ntA0 C}`. -/
theorem isScSmooth_ntGl {e : Fin T.k → SC 0} (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) (ntGl C e) :=
  (IsScSmooth.finsetSum isScDomain_parU Finset.univ fun j _ =>
    isScSmooth_ntGlJ C he j).congr isScDomain_parU fun _ _ => rfl

/-- **The filled section is sc-smooth** on `{‖a‖ < ntA0 C} × E_c`, for smooth points `eⱼ`. -/
theorem isScSmooth_ntFill (hcap : NTNodeDiscs c) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) :
    IsScSmooth (parU VV (ntEuSc C) (ntA0 C)) (ntFill C hcap e) := by
  have hU : IsScDomain (parDom VV (ntEuSc C)) (parU VV (ntEuSc C) (ntA0 C)) := isScDomain_parU
  have h1 := IsScSmooth.comp hU (isScDomain_univ _) (isScSmooth_ntN C hcap)
    (((ScBanach.const VV).prodSndOp (ntEuSc C)).isScSmooth hU) (mapsTo_univ _ _)
  exact (h1.add hU (isScSmooth_ntGl C he)).congr hU fun p _ => rfl

/-- **The domain of the filled section**: `{‖a‖ < ntA0 C} × {‖x‖ < ntRad C hcap}`. -/
def ntDom (hcap : NTNodeDiscs c) : Set ((parDom VV (ntEuSc C)) 0) :=
  parU VV (ntEuSc C) (ntA0 C) ∩ {p | ‖p.2‖ < ntRad C hcap}

lemma isScDomain_ntDom (hcap : NTNodeDiscs c) :
    IsScDomain (parDom VV (ntEuSc C)) (ntDom C hcap) :=
  isScDomain_parU.inter_isOpen
    ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)

/-- **The filled section is sc-smooth on its domain** `ntDom C hcap`. -/
theorem isScSmooth_ntFill_dom (hcap : NTNodeDiscs c) {e : Fin T.k → SC 0}
    (he : ∀ j, e j ∈ (SC).smooth) : IsScSmooth (ntDom C hcap) (ntFill C hcap e) :=
  IsScSmooth.of_subset (isScDomain_ntDom C hcap) inter_subset_left (isScSmooth_ntFill C hcap he)

end Smooth

/-! ## 4. Witnesses -/

/-- **Witness on `sphTree2`** at the centre `ntCentre2` with the local addition `p1NLoc`:
`ntN` is sc-smooth and represents the section of the chart on a ball of positive radius, and the
filled section with `e = 0` is sc-smooth on `ntDom`, equal to `ntN` at `a = 0`. -/
theorem ntFill_witness_sphTree2 :
    ∃ (C : NTChart sphTree2 ntCentre2) (hcap : NTNodeDiscs ntCentre2), C.L = p1NLoc ∧
      0 < ntRad C hcap ∧ 0 < ntA0 C ∧ IsScSmooth univ (ntN C hcap) ∧
      (∀ x : (ntEuSc C) 0, ‖x‖ < ntRad C hcap → ∀ η : Section E2 sphTree2.X,
        IsContSection ntCentre2.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (ntSecF ntCentre2 C.L η) (ntN C hcap x).1) ∧
      IsScSmooth (ntDom C hcap) (ntFill C hcap fun _ => 0) ∧
      ∀ x, ntFill C hcap (fun _ => 0) ((0 : Fin sphTree2.k → ℂ), x) = ntN C hcap x := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_sphTree2
  have hcap : NTNodeDiscs ntCentre2 := ntNodeDiscs_std (T := sphTree2) {0} _
  have hb : NTCapBall C (ntRad C hcap) := ntCapBall_p1NLoc C hL _
  exact ⟨C, hcap, hL, ntRad_pos C hcap, ntA0_pos C, isScSmooth_ntN C hcap,
    fun x hx η hc hr => ntN_rep C hcap hx hc hr (hb x hx η hc hr),
    isScSmooth_ntFill_dom C hcap fun _ => Submodule.zero_mem _,
    ntFill_zero C hcap _⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` with the local addition `p1NLoc`. -/
theorem ntFill_witness_chain3 :
    ∃ (C : NTChart chain3 ntCentre3) (hcap : NTNodeDiscs ntCentre3), C.L = p1NLoc ∧
      0 < ntRad C hcap ∧ 0 < ntA0 C ∧ IsScSmooth univ (ntN C hcap) ∧
      (∀ x : (ntEuSc C) 0, ‖x‖ < ntRad C hcap → ∀ η : Section E2 chain3.X,
        IsContSection ntCentre3.fold η →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (ntSecF ntCentre3 C.L η) (ntN C hcap x).1) ∧
      IsScSmooth (ntDom C hcap) (ntFill C hcap fun _ => 0) ∧
      ∀ x, ntFill C hcap (fun _ => 0) ((0 : Fin chain3.k → ℂ), x) = ntN C hcap x := by
  obtain ⟨C, -, hL, -, -, -⟩ := nt_exists_chart_chain3
  have hcap : NTNodeDiscs ntCentre3 := ntNodeDiscs_std (T := chain3) {0} _
  have hb : NTCapBall C (ntRad C hcap) := ntCapBall_p1NLoc C hL _
  exact ⟨C, hcap, hL, ntRad_pos C hcap, ntA0_pos C, isScSmooth_ntN C hcap,
    fun x hx η hc hr => ntN_rep C hcap hx hc hr (hb x hx η hc hr),
    isScSmooth_ntFill_dom C hcap fun _ => Submodule.zero_mem _,
    ntFill_zero C hcap _⟩

end GWMemoir
