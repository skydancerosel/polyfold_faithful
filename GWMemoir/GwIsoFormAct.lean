import GWMemoir.GwIsoScOp
import GWMemoir.FormsDensity

/-!
# The `ℤ/2` action on the forms at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W`,
pp. 6–7, and its morphisms `ξ' ↦ ξ' ∘ Tφ`), §2.4 (the scales `H^{2+m,δ_m}`, p. 51) and
Definition 3.11, for the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`), a constant map
into `Q = E`, and the involution `R : z ↦ 1/z` (`GWMemoir.GwIsoAut`).

For an `R`-symmetric atlas `A` (`gwIso_Sym`), the pull-back `ξ ↦ ξ(R) ∘ TR` reads on the local
representatives of the forms (`GWMemoir.Fibres`) as follows:

* in the chart of `S²` at `c` and the chart at `R c`, `R` is the linear isometry `O_{-c}` of
  `ℝ²` (`gwIso_R_stereo_symm`); so `TR` carries the tangent coordinates at `c` to those at `R c`
  through `O_{-c}` (`gwIsoFA_mfderiv_R`);
* on the disc blocks it is `v_{i,d,k} ↦ b · ∑_{d'} O_{d'd} (v_{π i, d', k} ∘ ψ_{c_i})`, `ψ_c` the
  rotation of the strip of `gwIso_R_discPt`, `O_{d'd}` the entries of `O_{-c_i}` and `b` a cut-off
  equal to `1` on the disc (`gwIsoFA_discRep_pull`);
* on the neck blocks it exchanges the two nodal points, `v_{j,k} ↦ v_{π j, k}`: `R ∘ σ_j = σ_{π j}`
  carries `∂_s σ_j` to `∂_s σ_{π j}` (`gwIsoFA_neckRep_pull`).

Main results:

* `gwIsoFA_Tlvl`, `gwIsoFA_TSc`: this block operator on every level, an sc-operator of the block
  space; it is not an involution on the blocks;
* **`gwIsoFA_isFormRep_pull`**, `gwIsoFA_isAntiOff_pull`: it maps the representatives of `ξ` to
  those of the pull-back, which is anti-linear off the nodes when `ξ` is;
* **`gwIsoFA_T_mem_space`**, **`gwIsoFA_T_T_space`**: it preserves the fibre `fibreSpace` (the
  closure of the representatives) and is an involution there;
* **`gwIsoFA_actG`**: given `FormsDense`, the action of `ℤ/2` on the sc-Banach space `fibreSc`,
  a group action by sc-operators (`gwIsoFA_actG_one`, `gwIsoFA_actG_mul`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `R` in the tangent coordinates of `S²` -/

section Chart

lemma gwIsoFA_mem_target (c : S2) (w : E2) : w ∈ (extChartAt 𝓘(ℝ, E2) c).target := by
  rw [S2_target]; trivial

/-- `R y = φ_{R c}⁻¹(O_{-c}(φ_c y))` on the source of the chart at `c`. -/
lemma gwIsoFA_R_eq {c y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    gwIso_R y = (extChartAt 𝓘(ℝ, E2) (gwIso_R c)).symm
      (gwIso_O (-c) (extChartAt 𝓘(ℝ, E2) c y)) := by
  have h := gwIso_R_stereo_symm (-c) (extChartAt 𝓘(ℝ, E2) c y)
  rw [gwIso_R_neg] at h
  calc gwIso_R y = gwIso_R ((extChartAt 𝓘(ℝ, E2) c).symm (extChartAt 𝓘(ℝ, E2) c y)) := by
        rw [(extChartAt 𝓘(ℝ, E2) c).left_inv hy]
    _ = _ := h

lemma gwIsoFA_mem_source {c y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    gwIso_R y ∈ (extChartAt 𝓘(ℝ, E2) (gwIso_R c)).source := by
  rw [gwIsoFA_R_eq hy]
  exact (extChartAt 𝓘(ℝ, E2) (gwIso_R c)).map_target (gwIsoFA_mem_target _ _)

/-- **`R` in the charts at `c` and `R c` is `O_{-c}`.** -/
lemma gwIsoFA_chart_R {c y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    extChartAt 𝓘(ℝ, E2) (gwIso_R c) (gwIso_R y) = gwIso_O (-c) (extChartAt 𝓘(ℝ, E2) c y) := by
  rw [gwIsoFA_R_eq hy]
  exact (extChartAt 𝓘(ℝ, E2) (gwIso_R c)).right_inv (gwIsoFA_mem_target _ _)

/-- **`TR` in the tangent coordinates**: the tangent coordinates at `c` of `w` go to the tangent
coordinates at `R c` of `O_{-c} w`. -/
theorem gwIsoFA_mfderiv_R {c y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y (tangentCoordChange 𝓘(ℝ, E2) c y y w) =
      tangentCoordChange 𝓘(ℝ, E2) (gwIso_R c) (gwIso_R y) (gwIso_R y) (gwIso_O (-c) w) := by
  have hRy := gwIsoFA_mem_source hy
  have hyc : y ∈ (chartAt E2 c).source := by rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hRyc : gwIso_R y ∈ (chartAt E2 (gwIso_R c)).source := by
    rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have heq : (fun z => chartAt E2 (gwIso_R c) (gwIso_R z)) =ᶠ[𝓝 y]
      fun z => ((gwIso_O (-c) : E2 ≃ₗᵢ[ℝ] E2).toContinuousLinearEquiv : E2 →L[ℝ] E2)
        (chartAt E2 c z) := by
    filter_upwards [(chartAt E2 c).open_source.mem_nhds hyc] with z hz
    exact gwIsoFA_chart_R (by rwa [extChartAt_source])
  have hR : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y :=
    gwIso_R.contMDiffAt.mdifferentiableAt (by simp)
  have hcR : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 (gwIso_R c)) (gwIso_R y) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hRyc
  have hcc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 c) y :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hyc
  have e1 := mfderiv_comp y hcR hR
  have e2 := mfderiv_comp y
    (((gwIso_O (-c) : E2 ≃ₗᵢ[ℝ] E2).toContinuousLinearEquiv : E2 →L[ℝ] E2).mdifferentiableAt)
    hcc
  rw [ContinuousLinearMap.mfderiv_eq] at e2
  rw [mfderiv_chartAt_eq_tangentCoordChange hRyc] at e1
  rw [mfderiv_chartAt_eq_tangentCoordChange hyc] at e2
  have key : tangentCoordChange 𝓘(ℝ, E2) (gwIso_R y) (gwIso_R c) (gwIso_R y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y (tangentCoordChange 𝓘(ℝ, E2) c y y w)) =
      gwIso_O (-c) (tangentCoordChange 𝓘(ℝ, E2) y c y (tangentCoordChange 𝓘(ℝ, E2) c y y w)) :=
    congrArg (fun L => L (tangentCoordChange 𝓘(ℝ, E2) c y y w))
      (e1.symm.trans (heq.mfderiv_eq.trans e2))
  rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source _⟩, hy⟩,
    tangentCoordChange_self hy] at key
  have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) (gwIso_R c) (gwIso_R y) (gwIso_R y)) key
  have h3 := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := gwIso_R y) (x := gwIso_R c)
    (y := gwIso_R y) (z := gwIso_R y)
    (v := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y (tangentCoordChange 𝓘(ℝ, E2) c y y w))
    ⟨⟨mem_extChartAt_source _, hRy⟩, mem_extChartAt_source _⟩
  have h4 := tangentCoordChange_self (I := 𝓘(ℝ, E2)) (x := gwIso_R y) (z := gwIso_R y)
    (v := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y (tangentCoordChange 𝓘(ℝ, E2) c y y w))
    (mem_extChartAt_source _)
  exact h4.symm.trans (h3.symm.trans h2)

/-- The chain rule for `R ∘ f`, whether or not `f` is differentiable. -/
lemma gwIsoFA_mfderiv_comp (f : ℝ × ℝ → S2) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (gwIso_R ∘ f) p =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (f p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) f p) := by
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) f p
  · exact mfderiv_comp p (gwIso_R.contMDiffAt.mdifferentiableAt (by simp)) hd
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (gwIso_R ∘ f) p := fun h => hd (by
      have h2 := (gwIso_R.symm.contMDiffAt.mdifferentiableAt (by simp)).comp p h
      have e : (gwIso_R.symm ∘ (gwIso_R ∘ f)) = f := funext fun x => gwIso_R.symm_apply_apply _
      rwa [e] at h2)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd',
      ContinuousLinearMap.comp_zero]

end Chart

/-! ## 2. The pull-back of forms by `R` and its local representatives -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The action of `R` on the forms** (the morphisms `ξ' ↦ ξ' ∘ Tφ` of `W`, p. 7):
`ξ ↦ ξ(R) ∘ TR`. -/
def gwIsoFA_pull (ξ : Form E sphereNode) : Form E sphereNode :=
  fun y => (ξ (gwIso_R y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R y)

lemma gwIsoFA_pull_eq (ξ : Form E sphereNode) : gwIsoFA_pull ξ = gwIso_Rn.pullbackForm ξ := rfl

lemma gwIsoFA_pull_pull (ξ : Form E sphereNode) : gwIsoFA_pull (gwIsoFA_pull ξ) = ξ := by
  rw [gwIsoFA_pull_eq, gwIsoFA_pull_eq, ← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => gwIso_R_R y) ξ

/-- The pull-back preserves anti-linearity off the nodes. -/
lemma gwIsoFA_isAntiOff_pull (J : AlmostComplexStructure E E) {q : E} {ξ : Form E sphereNode}
    (h : IsAntiOff J sphereNode (fun _ => q) ξ) :
    IsAntiOff J sphereNode (fun _ => q) (gwIsoFA_pull ξ) := by
  intro x hx
  have hfx : ∀ p ∈ sphereNode.nodes, gwIso_Rn.φ x ∉ p := by
    intro p hp hxp
    rw [← gwIso_Rn.nodes] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨a, ha, hfa⟩ := Sym2.mem_map.1 hxp
    exact hx r hr (gwIso_Rn.φ.injective hfa ▸ ha)
  exact gwIso_Rn.pullbackForm_mem J (h _ hfx)

/-- The entries `O_{t d}` of `O_{-c}`. -/
def gwIsoFA_O (c : S2) (t d : Fin 2) : ℝ := gwIso_O (-c) (EuclideanSpace.single d 1) t

lemma gwIsoFA_O_single (c : S2) (d : Fin 2) :
    gwIso_O (-c) (EuclideanSpace.single d 1) =
      ∑ t : Fin 2, gwIsoFA_O c t d • EuclideanSpace.single t (1 : ℝ) := by
  conv_lhs => rw [← single_add_single_eq (gwIso_O (-c) (EuclideanSpace.single d 1))]
  rw [Fin.sum_univ_two, single_eq_smul 0, single_eq_smul 1]
  rfl

variable {q : E} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) (S : gwIso_Sym A)

lemma gwIsoFA_discPt_mem (c : S2) (ε : ℝ) (p : ℝ × ℝ) :
    sphereNode.discPt c ε p ∈ (extChartAt 𝓘(ℝ, E2) c).source :=
  (extChartAt 𝓘(ℝ, E2) c).map_target (gwIsoFA_mem_target _ _)

/-- **On the disc blocks**: `(ξ(R) ∘ TR)_{i,d} = ∑_t O_{t d} · ξ_{π i, t} ∘ ψ_{c_i}`. -/
lemma gwIsoFA_discRep_pull (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E sphereNode) (p : ℝ × ℝ) :
    formDiscRep A i d k (gwIsoFA_pull ξ) p = ∑ t : Fin 2, gwIsoFA_O (A.center i) t d *
      formDiscRep A (S.πd i) t k ξ (gwIso_ψ (A.center i) p) := by
  have e : gwIso_R (sphereNode.discPt (A.center i) (A.ε i) p) =
      sphereNode.discPt (A.center (S.πd i)) (A.ε (S.πd i)) (gwIso_ψ (A.center i) p) :=
    (gwIso_R_discPt _ _ _).trans (congrArg₂ (fun (z : S2) (r : ℝ) =>
      sphereNode.discPt z r (gwIso_ψ (A.center i) p)) (S.center_π i).symm (S.ε_π i).symm)
  have hT := gwIsoFA_mfderiv_R (gwIsoFA_discPt_mem (A.center i) (A.ε i) p)
    (EuclideanSpace.single d 1)
  erw [gwIsoFA_O_single (A.center i) d] at hT
  rw [e, ← S.center_π i] at hT
  simp only [formDiscRep, formAt, gwIso_tcc, ContinuousLinearMap.comp_apply, gwIsoFA_pull]
  erw [ContinuousLinearMap.comp_apply, hT]
  rw [e, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul, gwIso_discCut_ψ (A.center i) p]
  exact mul_left_comm _ _ _

/-- **On the neck blocks**: the two nodal points are exchanged. -/
lemma gwIsoFA_neckRep_pull (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E sphereNode) :
    formNeckRep A j k (gwIsoFA_pull ξ) = formNeckRep A (S.πn j) k ξ := by
  funext p
  by_cases hp : p.1 ≤ A.s0 j
  · simp only [formNeckRep, S.s0_π, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp),
      zero_mul]
  · have hev : (gwIso_R ∘ sphereNode.polar (A.hol j)) =ᶠ[𝓝 p]
        sphereNode.polar (A.hol (S.πn j)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (lt_of_not_ge hp)]
        with p' hp'
      exact S.polar_π j p' hp'.le
    have e1 := gwIsoFA_mfderiv_comp (sphereNode.polar (A.hol j)) p
    rw [hev.mfderiv_eq] at e1
    simp only [formNeckRep, NodalSurface.formInPolar, gwIso_tcc, gwIsoFA_pull, S.s0_π]
    erw [e1, S.polar_π j p (le_of_not_ge hp)]
    rfl

end Pull

/-! ## 3. The block operator -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) (S : gwIso_Sym A)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The charts changes of the disc blocks: the rotation `ψ_{c_i}`. -/
def gwIsoFA_D (o : Ix A) (_t : Fin 2) : ChartChange := gwIso_cc (A.center o.1)

/-- The coefficients of the disc blocks: `O_{t d} · b`. -/
def gwIsoFA_a (o : Ix A) (t : Fin 2) (p : ℝ × ℝ) : ℝ := gwIsoFA_O (A.center o.1) t o.2.1 * gwIso_b p

/-- The sources of the disc blocks: `(π i, t, k)`. -/
def gwIsoFA_src (o : Ix A) (t : Fin 2) : Ix A := (S.πd o.1, t, o.2.2)

lemma gwIsoFA_a_smooth (o : Ix A) (t : Fin 2) : ContDiff ℝ ∞ (gwIsoFA_a A o t) :=
  contDiff_const.mul gwIso_b_smooth

lemma gwIsoFA_a_supp (o : Ix A) (t : Fin 2) :
    tsupport (gwIsoFA_a A o t) ⊆ (gwIsoFA_D A o t).K :=
  (tsupport_mul_subset_right (f := fun _ => gwIsoFA_O (A.center o.1) t o.2.1)
    (g := gwIso_b)).trans gwIso_b_supp

/-- **The pull-back by `R` on the blocks of level `n`**:
`v_{i,d,k} ↦ b · ∑_{d'} O_{d'd} (v_{π i, d', k} ∘ ψ_{c_i})` on the discs, `v_{j,k} ↦ v_{π j, k}`
on the necks. -/
def gwIsoFA_Tlvl (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fBlock δ h0 hmono (gwIsoFA_D A) (gwIsoFA_a A)
      (gwIsoFA_a_smooth A) (gwIsoFA_a_supp A) (gwIsoFA_src A S) n o).prod
    (ContinuousLinearMap.pi fun o : Fin A.nn × Fin (Module.finrank ℝ E) =>
      (ContinuousLinearMap.proj (S.πn o.1, o.2)).comp (ContinuousLinearMap.snd ℝ _ _))

lemma gwIsoFA_Tlvl_fst (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (gwIsoFA_Tlvl A S δ h0 hmono n v).1 = (fOp δ h0 hmono (gwIsoFA_D A) (gwIsoFA_a A)
      (gwIsoFA_a_smooth A) (gwIsoFA_a_supp A) (gwIsoFA_src A S) n v).1 := rfl

/-- On the neck blocks: no sign, the two nodal points are exchanged. -/
lemma gwIsoFA_Tlvl_neck (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E)) : (gwIsoFA_Tlvl A S δ h0 hmono n v).2 (j, k) = v.2 (S.πn j, k) :=
  rfl

/-- The disc blocks of the image depend only on the disc blocks. -/
lemma gwIsoFA_Tlvl_disc_of_zero (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (h : v.1 = 0) :
    (gwIsoFA_Tlvl A S δ h0 hmono n v).1 = 0 := by
  funext o
  change fBlock δ h0 hmono (gwIsoFA_D A) (gwIsoFA_a A) (gwIsoFA_a_smooth A) (gwIsoFA_a_supp A)
    (gwIsoFA_src A S) n o v = 0
  rw [fBlock, _root_.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  change (gwIsoFA_D A o t).op _ _ (gwIsoFA_a_smooth A o t) (gwIsoFA_a_supp A o t) _
    (v.1 (gwIsoFA_src A S o t)) = 0
  rw [h]
  exact map_zero _

variable {A δ h0 hmono}

lemma gwIsoFA_neck_toBase (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((fibreBlocks A δ h0 hmono).toBase n w).2 jk =
      (Neck.scCylOff 2 δ h0 hmono).toBase n (w.2 jk) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Ix A => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylOff 2 δ h0 hmono).toScScale) n w.2
  change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
  rw [e1]
  exact congrFun e2 jk

variable (A δ h0 hmono)

lemma gwIsoFA_toBase_Tlvl (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (gwIsoFA_Tlvl A S δ h0 hmono n w) =
      gwIsoFA_Tlvl A S δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fOp (gwIsoFA_D A) (gwIsoFA_a A)
      (gwIsoFA_a_smooth A) (gwIsoFA_a_supp A) (gwIsoFA_src A S) 0 _ o).symm
    rw [gwIsoFA_Tlvl_fst, val_fOp]
    exact Finset.sum_congr rfl fun t _ => by rw [val_fibre_toBase]
  · rw [gwIsoFA_neck_toBase]
    exact (gwIsoFA_neck_toBase n w _).symm

/-- **The pull-back by `R` as an sc-operator of the block space.** -/
def gwIsoFA_TSc : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) where
  lvl := gwIsoFA_Tlvl A S δ h0 hmono
  incl_comm m x := by
    apply (fibreBlocks A δ h0 hmono).toBase_injective m
    rw [gwIsoFA_toBase_Tlvl A S δ h0 hmono m, ← ScScale.toBase_succ,
      gwIsoFA_toBase_Tlvl A S δ h0 hmono (m + 1)]
    rfl

lemma gwIsoFA_TSc_zero : gwIsoFA_TSc A S δ h0 hmono 0 = gwIsoFA_Tlvl A S δ h0 hmono 0 := rfl

lemma gwIsoFA_TSc_lvl (n : ℕ) : gwIsoFA_TSc A S δ h0 hmono n = gwIsoFA_Tlvl A S δ h0 hmono n :=
  rfl

end Op

/-! ## 4. The representatives and the fibre -/

section Fibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
variable {q : E} {A : SectionAtlas (E := E) sphereNode (fun _ => q)} {S : gwIso_Sym A}
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The block operator maps the representatives of `ξ` to those of `ξ(R) ∘ TR`.** -/
theorem gwIsoFA_isFormRep_pull {ξ : Form E sphereNode} {v : (fibreBlocks A δ h0 hmono) 0}
    (h : IsFormRep ξ v) :
    IsFormRep (gwIsoFA_pull ξ) (gwIsoFA_Tlvl A S δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · change (H.val ((gwIsoFA_Tlvl A S δ h0 hmono 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [gwIsoFA_Tlvl_fst]
    filter_upwards [coeFn_fOp (gwIsoFA_D A) (gwIsoFA_a A) (gwIsoFA_a_smooth A)
        (gwIsoFA_a_supp A) (gwIsoFA_src A S) v (i, d, k),
      ae_all_iff.2 fun t : Fin 2 => ChartChange.comp_congr (D := gwIso_cc (A.center i))
        (gwIsoFA_a_supp A (i, d, k) t) (h.1 (S.πd i) t k)] with p h1 h2
    refine h1.trans ?_
    rw [gwIsoFA_discRep_pull A S]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2t := h2 t
    change gwIsoFA_a A (i, d, k) t p * H.val (v.1 (S.πd i, t, k)) (gwIso_ψ (A.center i) p) =
      gwIsoFA_a A (i, d, k) t p * formDiscRep A (S.πd i) t k ξ (gwIso_ψ (A.center i) p) at h2t
    change gwIsoFA_a A (i, d, k) t p * H.val (v.1 (S.πd i, t, k)) (gwIso_ψ (A.center i) p) = _
    rw [h2t, gwIsoFA_a, mul_assoc]
    congr 1
    simp only [formDiscRep]
    rw [← mul_assoc]
    exact congrArg (fun r => r * _) (gwIso_b_mul_discCut (A.center i) p)
  · change (H.val ((gwIsoFA_Tlvl A S δ h0 hmono 0 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [gwIsoFA_Tlvl_neck, gwIsoFA_neckRep_pull A S]
    exact h.2 (S.πn j) k

/-- The block operator preserves the representatives of the anti-linear forms. -/
theorem gwIsoFA_T_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ formsSub J A δ h0 hmono) :
    gwIsoFA_Tlvl A S δ h0 hmono 0 v ∈ formsSub J A δ h0 hmono := by
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨gwIsoFA_pull ξ, gwIsoFA_isAntiOff_pull J ha, gwIsoFA_isFormRep_pull hr⟩

/-- **The block operator preserves the fibre** (the closure of the representatives). -/
theorem gwIsoFA_T_mem_space {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) :
    gwIsoFA_Tlvl A S δ h0 hmono 0 v ∈ fibreSpace J A δ h0 hmono := by
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have h := map_mem_closure (gwIsoFA_Tlvl A S δ h0 hmono 0).continuous hv'
    fun w hw => gwIsoFA_T_mem J hw
  rw [← Submodule.topologicalClosure_coe] at h
  exact h

theorem gwIsoFA_T_T {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ formsSub J A δ h0 hmono) :
    gwIsoFA_Tlvl A S δ h0 hmono 0 (gwIsoFA_Tlvl A S δ h0 hmono 0 v) = v := by
  obtain ⟨ξ, -, hr⟩ := hv
  have h2 := gwIsoFA_isFormRep_pull (S := S) (gwIsoFA_isFormRep_pull (S := S) hr)
  rw [gwIsoFA_pull_pull] at h2
  exact h2.unique hr

/-- **The block operator is an involution on the fibre.** -/
theorem gwIsoFA_T_T_space {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace J A δ h0 hmono) :
    gwIsoFA_Tlvl A S δ h0 hmono 0 (gwIsoFA_Tlvl A S δ h0 hmono 0 v) = v := by
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  have hcl : IsClosed {w : (fibreBlocks A δ h0 hmono) 0 |
      gwIsoFA_Tlvl A S δ h0 hmono 0 (gwIsoFA_Tlvl A S δ h0 hmono 0 w) = w} :=
    isClosed_eq ((gwIsoFA_Tlvl A S δ h0 hmono 0).continuous.comp
      (gwIsoFA_Tlvl A S δ h0 hmono 0).continuous) continuous_id
  exact closure_minimal (fun w hw => gwIsoFA_T_T J hw) hcl hv'

end Fibre

/-! ## 5. The action of `ℤ/2` on the fibre -/

section Scale

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
variable {q : E} (A : SectionAtlas (E := E) sphereNode (fun _ => q)) (S : gwIso_Sym A)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma gwIsoFA_Tlvl_mem (n : ℕ)
    (x : (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n) :
    gwIsoFA_Tlvl A S δ h0 hmono n x ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, gwIsoFA_toBase_Tlvl]
  exact gwIsoFA_T_mem_space J x.2

/-- **The action of `R` on level `n` of the fibre**, a bounded operator. -/
def gwIsoFA_act (n : ℕ) : (fibreScale J A δ h0 hmono) n →L[ℝ] (fibreScale J A δ h0 hmono) n :=
  ((gwIsoFA_Tlvl A S δ h0 hmono n).comp
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n).subtypeL).codRestrict
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n)
    (gwIsoFA_Tlvl_mem J A S δ h0 hmono n)

lemma gwIsoFA_act_val (n : ℕ) (x : (fibreScale J A δ h0 hmono) n) :
    Subtype.val (gwIsoFA_act J A S δ h0 hmono n x) =
      gwIsoFA_Tlvl A S δ h0 hmono n (Subtype.val x) := rfl

/-- **sc-linearity**: the action commutes with the inclusions of the levels. -/
theorem gwIsoFA_act_incl (n : ℕ) (x : (fibreScale J A δ h0 hmono) (n + 1)) :
    (fibreScale J A δ h0 hmono).incl n (gwIsoFA_act J A S δ h0 hmono (n + 1) x) =
      gwIsoFA_act J A S δ h0 hmono n ((fibreScale J A δ h0 hmono).incl n x) :=
  Subtype.ext ((gwIsoFA_TSc A S δ h0 hmono).incl_comm n x.1)

/-- **The action is an involution on every level.** -/
theorem gwIsoFA_act_act (n : ℕ) (x : (fibreScale J A δ h0 hmono) n) :
    gwIsoFA_act J A S δ h0 hmono n (gwIsoFA_act J A S δ h0 hmono n x) = x := by
  have key : ∀ y : (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n,
      gwIsoFA_Tlvl A S δ h0 hmono n (gwIsoFA_Tlvl A S δ h0 hmono n y) = y := fun y => by
    apply (fibreBlocks A δ h0 hmono).toBase_injective n
    rw [gwIsoFA_toBase_Tlvl, gwIsoFA_toBase_Tlvl]
    exact gwIsoFA_T_T_space J y.2
  exact Subtype.ext (key x)

/-- The action of `g ∈ ℤ/2` on level `n`: `0` by the identity, `1` by the pull-back by `R`. -/
def gwIsoFA_actL (g : Multiplicative (ZMod 2)) (n : ℕ) :
    (fibreScale J A δ h0 hmono) n →L[ℝ] (fibreScale J A δ h0 hmono) n :=
  if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℝ _ else gwIsoFA_act J A S δ h0 hmono n

lemma gwIsoFA_actL_cases (g : Multiplicative (ZMod 2)) (n : ℕ) :
    (Multiplicative.toAdd g = 0 ∧
        gwIsoFA_actL J A S δ h0 hmono g n = ContinuousLinearMap.id ℝ _) ∨
      (Multiplicative.toAdd g = 1 ∧
        gwIsoFA_actL J A S δ h0 hmono g n = gwIsoFA_act J A S δ h0 hmono n) := by
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (h ▸ gwIso_one_ne_zero)⟩

lemma gwIsoFA_actL_incl (g : Multiplicative (ZMod 2)) (n : ℕ)
    (x : (fibreScale J A δ h0 hmono) (n + 1)) :
    (fibreScale J A δ h0 hmono).incl n (gwIsoFA_actL J A S δ h0 hmono g (n + 1) x) =
      gwIsoFA_actL J A S δ h0 hmono g n ((fibreScale J A δ h0 hmono).incl n x) := by
  rcases gwIsoFA_actL_cases J A S δ h0 hmono g (n + 1) with ⟨hg, eg⟩ | ⟨hg, eg⟩
  · rw [eg, gwIsoFA_actL, if_pos hg]; rfl
  · rw [eg, gwIsoFA_actL, if_neg (hg ▸ gwIso_one_ne_zero)]
    exact gwIsoFA_act_incl J A S δ h0 hmono n x

/-- **The action of `ℤ/2 = Aut(u)` on the fibre**, by sc-operators of the sc-Banach space
`fibreSc`: `0` by the identity, `1` by `ξ ↦ ξ(R) ∘ TR`. -/
def gwIsoFA_actG (hFD : FormsDense J A δ h0 hmono) (g : Multiplicative (ZMod 2)) :
    ScOperator (fibreSc J A δ h0 hmono hFD) (fibreSc J A δ h0 hmono hFD) where
  lvl n := gwIsoFA_actL J A S δ h0 hmono g n
  incl_comm n x := gwIsoFA_actL_incl J A S δ h0 hmono g n x

variable (hFD : FormsDense J A δ h0 hmono)

lemma gwIsoFA_actG_cases (g : Multiplicative (ZMod 2)) (n : ℕ) :
    (Multiplicative.toAdd g = 0 ∧
        gwIsoFA_actG J A S δ h0 hmono hFD g n = ContinuousLinearMap.id ℝ _) ∨
      (Multiplicative.toAdd g = 1 ∧
        gwIsoFA_actG J A S δ h0 hmono hFD g n = gwIsoFA_act J A S δ h0 hmono n) :=
  gwIsoFA_actL_cases J A S δ h0 hmono g n

/-- The underlying tuple of `g · x` is `x` or `T x`. -/
lemma gwIsoFA_actG_val (g : Multiplicative (ZMod 2)) (n : ℕ)
    (x : (fibreSc J A δ h0 hmono hFD) n) :
    Subtype.val (gwIsoFA_actG J A S δ h0 hmono hFD g n x) =
      if Multiplicative.toAdd g = 0 then Subtype.val x
      else gwIsoFA_Tlvl A S δ h0 hmono n (Subtype.val x) := by
  by_cases hg : Multiplicative.toAdd g = 0
  · rw [if_pos hg]
    change Subtype.val (gwIsoFA_actL J A S δ h0 hmono g n x) = _
    rw [gwIsoFA_actL, if_pos hg]; rfl
  · rw [if_neg hg]
    change Subtype.val (gwIsoFA_actL J A S δ h0 hmono g n x) = _
    rw [gwIsoFA_actL, if_neg hg]; rfl

lemma gwIsoFA_actG_one (n : ℕ) (x : (fibreSc J A δ h0 hmono hFD) n) :
    gwIsoFA_actG J A S δ h0 hmono hFD 1 n x = x := by
  change gwIsoFA_actL J A S δ h0 hmono 1 n x = x
  rw [gwIsoFA_actL,
    if_pos (show Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 from rfl)]
  rfl

/-- **The action is a group action.** -/
theorem gwIsoFA_actG_mul (g h : Multiplicative (ZMod 2)) (n : ℕ)
    (x : (fibreSc J A δ h0 hmono hFD) n) :
    gwIsoFA_actG J A S δ h0 hmono hFD (g * h) n x =
      gwIsoFA_actG J A S δ h0 hmono hFD g n (gwIsoFA_actG J A S δ h0 hmono hFD h n x) := by
  change gwIsoFA_actL J A S δ h0 hmono (g * h) n x =
    gwIsoFA_actL J A S δ h0 hmono g n (gwIsoFA_actL J A S δ h0 hmono h n x)
  have e : Multiplicative.toAdd (g * h) = Multiplicative.toAdd g + Multiplicative.toAdd h := rfl
  rcases gwIsoFA_actL_cases J A S δ h0 hmono g n with ⟨hg, eg⟩ | ⟨hg, eg⟩ <;>
    rcases gwIsoFA_actL_cases J A S δ h0 hmono h n with ⟨hh, eh⟩ | ⟨hh, eh⟩ <;>
    rw [eg, eh, gwIsoFA_actL] <;> simp only [e, hg, hh, add_zero, zero_add, gwIso_one_add_one,
      if_true, if_neg gwIso_one_ne_zero, ContinuousLinearMap.id_apply]
  all_goals first | rfl | exact (gwIsoFA_act_act J A S δ h0 hmono n x).symm

end Scale

end GWMemoir
