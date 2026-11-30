import GWMemoir.GwIsoScAtlas
import GWMemoir.ChartChangeDensity
import GWMemoir.GwIsoAct

/-!
# The `ℤ/2` action on `H^{3,δ₀}_c` at the self-node is sc-linear

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 (the space
`H^{3,δ₀}_c(S, u*TQ)` with its norm from disc charts and the polar coordinates at the nodal
points), and Definition 3.11 (the action of the automorphism group on the sections), for the
sphere with one nodal pair `{e₂, -e₂}` and its involution `R : z ↦ 1/z` (`GWMemoir.GwIsoAut`).

For an `R`-symmetric atlas `A` (`gwIso_Sym`, `gwIso_exists_atlas`), the pull-back
`η ↦ η ∘ R` reads on the local representatives as follows:

* on the disc blocks it is `v_i ↦ b · (v_{π i} ∘ ψ_{c_i})`, `ψ_c` the rotation of the strip about
  `(0, 1/2)` of `gwIso_R_discPt` and `b` a cut-off equal to `1` on the disc
  (`gwIso_discRep_pull`, through `ChartChange.op`);
* on the neck blocks it swaps the two nodal points, constants and remainders alike: `R` carries
  the half-cylinder at `-e₂` to the one at `e₂` (`gwIso_neckRep_pull`).

Main results:

* `gwIso_TSc`: this block operator as an sc-operator of the block space;
* `gwIso_isRep_pull`: it maps the representatives of `η` to those of `η ∘ R`;
* **`gwIso_T_mem_space`**: it preserves `H^{3,δ₀}_c` (the closure of the representatives);
* **`gwIso_act`**, `gwIso_act_incl`, `gwIso_act_act`: on every level of the scale
  `H^{3+m,δ_m}_c` (`sectionScale`) a bounded operator, commuting with the inclusions, an
  involution;
* `gwIso_witness_scale`: the constant sections are non-zero fixed vectors.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off and the rotation of the strip as a change of disc charts -/

/-- The compact disc `s² + (t - 1/2)² ≤ 3/16` in the open strip. -/
def gwIso_K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16}

/-- A cut-off, `1` on the support `s² + (t - 1/2)² ≤ 1/8` of the disc cut-off, supported in
`gwIso_K`. -/
def gwIso_b (p : ℝ × ℝ) : ℝ := Real.smoothTransition (3 - 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))

lemma gwIso_b_smooth : ContDiff ℝ ∞ gwIso_b :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma gwIso_isClosed_K : IsClosed gwIso_K :=
  isClosed_le (by fun_prop) continuous_const

lemma gwIso_isCompact_K : IsCompact gwIso_K := by
  refine (isCompact_closedBall (((0 : ℝ), (1 / 2 : ℝ))) 1).of_isClosed_subset gwIso_isClosed_K
    fun p hp => ?_
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le,
    abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

lemma gwIso_K_strip : gwIso_K ⊆ openStrip := fun p hp => by
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
  have h : (p.2 - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [sq_nonneg p.1]
  refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith

lemma gwIso_b_supp : tsupport gwIso_b ⊆ gwIso_K := by
  refine closure_minimal (fun p hp => ?_) gwIso_isClosed_K
  by_contra h
  have h' : 3 / 16 < p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := lt_of_not_ge h
  exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))

lemma gwIso_b_mul_discCut (c : S2) (p : ℝ × ℝ) :
    gwIso_b p * discCut (gwIso_ψ c p) = discCut (gwIso_ψ c p) := by
  rw [gwIso_discCut_ψ]
  by_cases hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8
  · rw [gwIso_b, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · rw [discCut, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- **The rotation `ψ_c` of the strip as a change of disc charts** on `gwIso_K`. -/
def gwIso_cc (c : S2) : ChartChange where
  K := gwIso_K
  ψ := gwIso_ψ c
  isCompact := gwIso_isCompact_K
  sub := gwIso_K_strip
  smooth := gwIso_ψ_contDiff c
  injOn := (gwIso_ψ_injective c).injOn
  det_ne x _ := gwIso_ψ_det c x
  mapsTo p hp := gwIso_K_strip (by
    change (gwIso_ψ c p).1 ^ 2 + ((gwIso_ψ c p).2 - 1 / 2) ^ 2 ≤ 3 / 16
    rw [gwIso_ψ_rad]; exact hp)

/-! ## 2. The pull-back on the local representatives -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} (A : SectionAtlas (E := E) sphereNode u) (S : gwIso_Sym A)

lemma gwIso_tcc (x y z v : E) : tangentCoordChange 𝓘(ℝ, E) x y z v = v := by
  simp [tangentCoordChange]

/-- **The action of `R` on the sections** (Definition 3.11): `η ↦ η ∘ R`. -/
def gwIso_pull (η : Section E sphereNode) : Section E sphereNode := fun y => η (gwIso_R y)

lemma gwIso_pull_pull (η : Section E sphereNode) : gwIso_pull (gwIso_pull η) = η :=
  funext fun y => congrArg η (gwIso_R_R y)

/-- On the disc blocks: `(η ∘ R)_i = b · (η_{π i} ∘ ψ_{c_i})`. -/
lemma gwIso_discRep_pull (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E sphereNode)
    (p : ℝ × ℝ) :
    discRep A i k (gwIso_pull η) p = discRep A (S.πd i) k η (gwIso_ψ (A.center i) p) := by
  have e : gwIso_R (sphereNode.discPt (A.center i) (A.ε i) p) =
      sphereNode.discPt (A.center (S.πd i)) (A.ε (S.πd i)) (gwIso_ψ (A.center i) p) :=
    (gwIso_R_discPt _ _ _).trans (congrArg₂ (fun (z : S2) (r : ℝ) =>
      sphereNode.discPt z r (gwIso_ψ (A.center i) p)) (S.center_π i).symm (S.ε_π i).symm)
  simp only [discRep, gwIso_tcc, gwIso_pull]
  rw [e]
  congr 1
  exact (gwIso_discCut_ψ _ _).symm

lemma gwIso_neckConst_pull (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : Section E sphereNode) : neckConst A j k (gwIso_pull η) = neckConst A (S.πn j) k η := by
  simp only [neckConst, gwIso_pull]
  rw [S.node_π]

/-- On the neck blocks: the two nodal points are swapped. -/
lemma gwIso_neckRep_pull (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : Section E sphereNode) : neckRep A j k (gwIso_pull η) = neckRep A (S.πn j) k η := by
  funext p
  by_cases hp : p.1 ≤ 0
  · simp only [neckRep, Real.smoothTransition.zero_of_nonpos hp, zero_mul]
  · have e : gwIso_R (sphereNode.polar (A.hol j) (p.1 + A.s0 j, p.2)) =
        sphereNode.polar (A.hol (S.πn j)) (p.1 + A.s0 (S.πn j), p.2) := by
      rw [S.s0_π]
      exact S.polar_π j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
    simp only [neckRep, gwIso_tcc]
    rw [gwIso_neckConst_pull A S]
    change _ * (_ - _) = _ * (crd k (η (sphereNode.polar (A.hol (S.πn j))
      (p.1 + A.s0 (S.πn j), p.2))) - _)
    simp only [gwIso_pull]
    rw [e]

variable {A}

lemma gwIso_isContSection_pull {η : Section E sphereNode} (h : IsContSection u η) :
    IsContSection u (gwIso_pull η) := fun x => by
  have hx : ContinuousAt η (gwIso_R x) := by
    have := h (gwIso_R x); simp only [gwIso_tcc] at this; exact this
  simp only [gwIso_tcc]
  exact hx.comp gwIso_R.continuous.continuousAt

lemma gwIso_isMatching_pull {η : Section E sphereNode} (h : IsMatchingSection sphereNode η) :
    IsMatchingSection sphereNode (gwIso_pull η) := fun x y hxy => by
  have hR : s(gwIso_R x, gwIso_R y) ∈ sphereNode.nodes := by
    rcases Sym2.eq_iff.1 (show s(x, y) = s(pt 2, -pt 2) from hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change s(gwIso_R (pt 2), gwIso_R (-pt 2)) = s(pt 2, -pt 2)
      rw [gwIso_R_pt2, gwIso_R_neg_pt2, Sym2.eq_swap]
    · change s(gwIso_R (-pt 2), gwIso_R (pt 2)) = s(pt 2, -pt 2)
      rw [gwIso_R_pt2, gwIso_R_neg_pt2]
  exact h _ _ hR

end Rep

/-! ## 3. The block operator -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} (A : SectionAtlas (E := E) sphereNode u) (S : gwIso_Sym A)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The pull-back by `R` on the blocks of level `n`**: `v_{i,k} ↦ b · (v_{π i, k} ∘ ψ_{c_i})`
on the discs, `v_{j,k} ↦ v_{π j, k}` on the necks. -/
def gwIso_Tlvl (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o : Fin A.nd × Fin (Module.finrank ℝ E) =>
      ((gwIso_cc (A.center o.1)).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) gwIso_b_smooth
        gwIso_b_supp (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj (S.πd o.1, o.2)).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.pi fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
      (ContinuousLinearMap.proj (S.πn o.1, o.2)).comp (ContinuousLinearMap.snd ℝ _ _))

variable {A δ h0 hmono}

lemma gwIso_neck_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((blocks A δ h0 hmono).toBase n w).2 jk = (Neck.scCylC δ h0 hmono).toBase n (w.2 jk) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylC δ h0 hmono).toScScale) n w.2
  change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
  rw [e1]
  exact congrFun e2 jk

variable (A δ h0 hmono)

lemma gwIso_toBase_Tlvl (n : ℕ) (w : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (gwIso_Tlvl A S δ h0 hmono n w) =
      gwIso_Tlvl A S δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_blocks_toBase n _ o).trans ?_
    change H.val ((gwIso_cc (A.center o.1)).op (3 + n) (Neck.δ_nonneg δ h0 hmono n)
        gwIso_b_smooth gwIso_b_supp (Neck.δ_nonneg δ h0 hmono n) (w.1 (S.πd o.1, o.2))) =
      H.val ((gwIso_cc (A.center o.1)).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        gwIso_b_smooth gwIso_b_supp (Neck.δ_nonneg δ h0 hmono 0)
        (((blocks A δ h0 hmono).toBase n w).1 (S.πd o.1, o.2)))
    exact (ChartChange.val_op gwIso_b_smooth gwIso_b_supp _ _).trans
      ((congrArg (fun f => (gwIso_cc (A.center o.1)).compMul gwIso_b f)
        (val_blocks_toBase n w _).symm).trans
        (ChartChange.val_op gwIso_b_smooth gwIso_b_supp _ _).symm)
  · rw [gwIso_neck_toBase]
    exact (gwIso_neck_toBase n w _).symm

/-- **The pull-back by `R` as an sc-operator of the block space.** -/
def gwIso_TSc : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := gwIso_Tlvl A S δ h0 hmono 0)
    fun n => ⟨gwIso_Tlvl A S δ h0 hmono n, gwIso_toBase_Tlvl A S δ h0 hmono n⟩

lemma gwIso_TSc_zero : gwIso_TSc A S δ h0 hmono 0 = gwIso_Tlvl A S δ h0 hmono 0 :=
  IsScOperator.toScOperator_zero _

variable {A S δ h0 hmono}

/-- **The block operator maps the representatives of `η` to those of `η ∘ R`.** -/
theorem gwIso_isRep_pull {η : Section E sphereNode} {v : (blocks A δ h0 hmono) 0}
    (h : IsRep (A := A) η v) : IsRep (A := A) (gwIso_pull η) (gwIso_Tlvl A S δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · change (H.val ((gwIso_cc (A.center i)).op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        gwIso_b_smooth gwIso_b_supp (Neck.δ_nonneg δ h0 hmono 0) (v.1 (S.πd i, k))) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] _
    filter_upwards [ChartChange.coeFn_op (D := gwIso_cc (A.center i)) gwIso_b_smooth gwIso_b_supp
        (Neck.δ_nonneg δ h0 hmono 0) (v.1 (S.πd i, k)),
      ChartChange.comp_congr (D := gwIso_cc (A.center i)) gwIso_b_supp (h.1 (S.πd i) k)]
      with p h1 h2
    refine h1.trans (h2.trans ?_)
    change gwIso_b p * discRep A (S.πd i) k η (gwIso_ψ (A.center i) p) = _
    rw [gwIso_discRep_pull A S]
    simp only [discRep]
    rw [← mul_assoc]
    exact congrArg (fun r => r * _) (gwIso_b_mul_discCut (A.center i) p)
  · exact (h.2 (S.πn j) k).1.trans (gwIso_neckConst_pull A S j k η).symm
  · rw [gwIso_neckRep_pull A S]
    exact (h.2 (S.πn j) k).2

/-- The block operator preserves the representatives of the sections. -/
theorem gwIso_T_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionsSub A δ h0 hmono) :
    gwIso_Tlvl A S δ h0 hmono 0 v ∈ sectionsSub A δ h0 hmono := by
  obtain ⟨η, hc, hm, hr⟩ := hv
  exact ⟨gwIso_pull η, gwIso_isContSection_pull hc, gwIso_isMatching_pull hm,
    gwIso_isRep_pull hr⟩

/-- **The block operator preserves `H^{3,δ₀}_c(S, u*TQ)`.** -/
theorem gwIso_T_mem_space {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    gwIso_Tlvl A S δ h0 hmono 0 v ∈ sectionSpace A δ h0 hmono := by
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have h := map_mem_closure (gwIso_Tlvl A S δ h0 hmono 0).continuous hv'
    fun w hw => gwIso_T_mem hw
  rw [← Submodule.topologicalClosure_coe] at h
  exact h

/-- The local representatives of a section are unique. -/
theorem gwIso_isRep_unique {η : Section E sphereNode} {v w : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := A) η v) (hw : IsRep (A := A) η w) : v = w := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => Prod.ext ?_ ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact Lp.ext ((hv.1 o.1 o.2).trans (hw.1 o.1 o.2).symm)
  · exact (hv.2 o.1 o.2).1.trans (hw.2 o.1 o.2).1.symm
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact Lp.ext ((hv.2 o.1 o.2).2.trans (hw.2 o.1 o.2).2.symm)

theorem gwIso_T_T {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionsSub A δ h0 hmono) :
    gwIso_Tlvl A S δ h0 hmono 0 (gwIso_Tlvl A S δ h0 hmono 0 v) = v := by
  obtain ⟨η, -, -, hr⟩ := hv
  have h2 := gwIso_isRep_pull (S := S) (gwIso_isRep_pull (S := S) hr)
  rw [gwIso_pull_pull] at h2
  exact gwIso_isRep_unique h2 hr

/-- **The block operator is an involution on `H^{3,δ₀}_c`.** -/
theorem gwIso_T_T_space {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    gwIso_Tlvl A S δ h0 hmono 0 (gwIso_Tlvl A S δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have hcl : IsClosed {w : (blocks A δ h0 hmono) 0 |
      gwIso_Tlvl A S δ h0 hmono 0 (gwIso_Tlvl A S δ h0 hmono 0 w) = w} :=
    isClosed_eq ((gwIso_Tlvl A S δ h0 hmono 0).continuous.comp
      (gwIso_Tlvl A S δ h0 hmono 0).continuous) continuous_id
  exact closure_minimal (fun w hw => gwIso_T_T hw) hcl hv'

end Op

/-! ## 4. The action on the scale `H^{3+m,δ_m}_c` -/

section Scale

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} (A : SectionAtlas (E := E) sphereNode u) (S : gwIso_Sym A)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma gwIso_TSc_mem (n : ℕ) (x : (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :
    gwIso_TSc A S δ h0 hmono n x ∈
      (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, ScOperator.toBase_comm, gwIso_TSc_zero]
  exact gwIso_T_mem_space x.2

/-- **The action of `R` on level `n` of `H^{3,δ₀}_c(S, u*TQ)`**, a bounded operator. -/
def gwIso_act (n : ℕ) : (sectionScale A δ h0 hmono) n →L[ℝ] (sectionScale A δ h0 hmono) n :=
  ((gwIso_TSc A S δ h0 hmono n).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL).codRestrict
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) (gwIso_TSc_mem A S δ h0 hmono n)

/-- **sc-linearity**: the action commutes with the inclusions of the levels. -/
theorem gwIso_act_incl (n : ℕ) (x : (sectionScale A δ h0 hmono) (n + 1)) :
    (sectionScale A δ h0 hmono).incl n (gwIso_act A S δ h0 hmono (n + 1) x) =
      gwIso_act A S δ h0 hmono n ((sectionScale A δ h0 hmono).incl n x) :=
  Subtype.ext ((gwIso_TSc A S δ h0 hmono).incl_comm n x.1)

/-- **The action is an involution on every level.** -/
theorem gwIso_act_act (n : ℕ) (x : (sectionScale A δ h0 hmono) n) :
    gwIso_act A S δ h0 hmono n (gwIso_act A S δ h0 hmono n x) = x := by
  have key : ∀ y : (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n,
      gwIso_TSc A S δ h0 hmono n (gwIso_TSc A S δ h0 hmono n y) = y := fun y => by
    apply (blocks A δ h0 hmono).toBase_injective n
    rw [ScOperator.toBase_comm, ScOperator.toBase_comm, gwIso_TSc_zero]
    exact gwIso_T_T_space y.2
  exact Subtype.ext (key x)

/-- **The action of `ℤ/2 = Aut(u)` on level `n`**: `0` by the identity, `1` by `η ↦ η ∘ R`. -/
def gwIso_actG (g : Multiplicative (ZMod 2)) (n : ℕ) :
    (sectionScale A δ h0 hmono) n →L[ℝ] (sectionScale A δ h0 hmono) n :=
  if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℝ _ else gwIso_act A S δ h0 hmono n

lemma gwIso_actG_cases (g : Multiplicative (ZMod 2)) (n : ℕ) :
    (Multiplicative.toAdd g = 0 ∧ gwIso_actG A S δ h0 hmono g n = ContinuousLinearMap.id ℝ _) ∨
      (Multiplicative.toAdd g = 1 ∧
        gwIso_actG A S δ h0 hmono g n = gwIso_act A S δ h0 hmono n) := by
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (h ▸ gwIso_one_ne_zero)⟩

lemma gwIso_actG_one (n : ℕ) (x : (sectionScale A δ h0 hmono) n) :
    gwIso_actG A S δ h0 hmono 1 n x = x := by
  rw [gwIso_actG, if_pos (show Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 from rfl)]
  rfl

/-- **The action is a group action** on every level. -/
theorem gwIso_actG_mul (g h : Multiplicative (ZMod 2)) (n : ℕ)
    (x : (sectionScale A δ h0 hmono) n) :
    gwIso_actG A S δ h0 hmono (g * h) n x =
      gwIso_actG A S δ h0 hmono g n (gwIso_actG A S δ h0 hmono h n x) := by
  have e : Multiplicative.toAdd (g * h) = Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
  rcases gwIso_actG_cases A S δ h0 hmono g n with ⟨hg, eg⟩ | ⟨hg, eg⟩ <;>
    rcases gwIso_actG_cases A S δ h0 hmono h n with ⟨hh, eh⟩ | ⟨hh, eh⟩ <;>
    rw [eg, eh, gwIso_actG] <;> simp only [e, hg, hh, add_zero, zero_add, gwIso_one_add_one,
      if_true, if_neg gwIso_one_ne_zero, ContinuousLinearMap.id_apply]
  exact (gwIso_act_act A S δ h0 hmono n x).symm

/-- Each element acts by a level-preserving operator commuting with the inclusions. -/
theorem gwIso_actG_incl (g : Multiplicative (ZMod 2)) (n : ℕ)
    (x : (sectionScale A δ h0 hmono) (n + 1)) :
    (sectionScale A δ h0 hmono).incl n (gwIso_actG A S δ h0 hmono g (n + 1) x) =
      gwIso_actG A S δ h0 hmono g n ((sectionScale A δ h0 hmono).incl n x) := by
  rcases gwIso_actG_cases A S δ h0 hmono g (n + 1) with ⟨hg, eg⟩ | ⟨hg, eg⟩
  · rw [eg, gwIso_actG, if_pos hg]; rfl
  · rw [eg, gwIso_actG, if_neg (hg ▸ gwIso_one_ne_zero)]
    exact gwIso_act_incl A S δ h0 hmono n x

end Scale

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gwIso_isRep_const (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (e : E) :
    IsRep (A := A) (fun _ => e) (constBlocks A δ h0 hmono e) := by
  refine ⟨fun i k => ?_, fun j k => ⟨rfl, ?_⟩⟩
  · have h1 : (H.val (discBlock (constBlocks A δ h0 hmono e) i k) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        bumpPer (crd k e) := MemLp.coeFn_toLp ((isTest_bumpPer _).memLp 2)
    filter_upwards [h1, bumpPer_ae_eq (crd k e)] with p hp1 hp2
    rw [hp1, hp2, discRep, gwIso_tcc]; rfl
  · rw [show (neckBlock (constBlocks A δ h0 hmono e) j k).2 = 0 from rfl]
    filter_upwards [val_zero_ae (k := 3) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [hp, neckRep, gwIso_tcc, neckConst, sub_self, mul_zero]; rfl

/-- **Witness**: along the constant map, `sphereNode` carries an `R`-symmetric atlas, and for
every weight sequence the constant section `e ≠ 0` gives a non-zero vector of
`H^{3,δ₀}_c(S, u*TQ)` fixed by the action of `R`. -/
theorem gwIso_witness_scale (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)), ∃ S : gwIso_Sym A,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        constBlocks A δ h0 hmono e ∈ sectionSpace A δ h0 hmono ∧
        constBlocks A δ h0 hmono e ≠ 0 ∧
        gwIso_Tlvl A S δ h0 hmono 0 (constBlocks A δ h0 hmono e) = constBlocks A δ h0 hmono e := by
  obtain ⟨A, hA, ⟨S⟩⟩ := gwIso_exists_atlas (E := E) (fun _ => (0 : E))
  refine ⟨A, S, fun δ h0 hmono => ⟨Submodule.le_topologicalClosure _
    (constBlocks_mem A δ h0 hmono e), fun h0' => he ?_, ?_⟩⟩
  · have j : Fin A.nn := hA ▸ (0 : Fin 2)
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have h := congrArg (fun v : (blocks A δ h0 hmono) 0 => (v.2 (j, k)).1) h0'
    simp only [map_zero]
    exact h
  · have h := gwIso_isRep_pull (S := S) (gwIso_isRep_const A δ h0 hmono e)
    exact gwIso_isRep_unique h (gwIso_isRep_const A δ h0 hmono e)

end Witness

end GWMemoir
