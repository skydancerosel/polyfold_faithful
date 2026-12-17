import GWMemoir.P1NMarkSa
import GWMemoir.P1TripCoord

/-!
# The domains of the charts at the triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4), Definition 3.1 (stabilizations, p. 63), §2.1 (the glued surfaces `S_a`, p. 13) and
Proposition 3.12 (p. 69), for the charts of `M̄₀,₃(ℙ¹, 1)` at the stratum `D₁₂₃`: a main sphere
carrying the node only, and a ghost sphere carrying the three marked points and the node.

The main sphere is stabilized by `σ₁ = e₀`, `σ₂ = e₁`.  The ghost carries the marked points
`χ⁻¹(λ), -e₂, χ⁻¹(λκ)` (in its coordinate `w = χ`: `λ, ∞, λκ`) and the node `e₂` (`w = 0`); its
cross-ratio `κ` varies over `Λ_λ` (`P1TripLam λ κ`, `GWMemoir.P1TripCoord`).

## What is formalized

* **`p1TripMarked λ κ`** `= (inl e₀, inl e₁, inr χ⁻¹(λ), inr (-e₂), inr χ⁻¹(λκ))`;
  `p1TripMarked_adm`: admissible for `λ ≠ 0`, `κ ∉ {0, 1}`.  **`p1TripMarked_one`**: at `λ = 1`
  it is the five-point marking `p1nmFive (χ⁻¹ κ)` of `GWMemoir.P1NMarkObj`, in the same order
  (`χ⁻¹(1) = e₀`).
* **`p1TripDom0 λ κ`**: `twoSpheres` with this marking (`setMarked`); no component is unstable
  (`p1TripDom0_not_unstable`); `p1TripDom0_one`.
* `p1TripMarked_core`: for `κ ∈ Λ_λ` the marking lies in the core `S ∖ (D_x ∪ D_y)`, so
  **`p1TripDomSa a λ κ`**, the sphere model `nodeSaSurfM a` of `S_a` with the marking read
  through `Ψ_a`, exists for `0 < |a| < 1/2`; it is stable (`p1TripDomSa_not_unstable`).
* `p1TripDomSa_marked_*`: the marked points of `S_a` are `e₀, -e₂` and `χ⁻¹(M_c(c/λ))`,
  `χ⁻¹(M_c(0))`, `χ⁻¹(M_c(c/(λκ)))`, `c = c(a)`.
* **`p1TripLab : Fin 3 ↪ Fin 5`**, `i ↦ i + 2`: the three marked points which are not
  stabilization points; the forgetful domains `p1TripDom0F`, `p1TripDomSaF`; the main sphere of
  `p1TripDom0F` carries the nodal point only (`p1TripDom0F_special_inl`).
* Witnesses: `λ = 1, κ = -1` and `λ = 1/κ₀, κ = κ₀` for `0 < |κ₀| < 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (glLength)

/-! ## 1. The marking -/

/-- **The five marked points at `D₁₂₃`**: `σ₁ = e₀`, `σ₂ = e₁` on the main sphere, and
`χ⁻¹(λ), -e₂, χ⁻¹(λκ)` on the ghost sphere. -/
def p1TripMarked (l κ : ℂ) : Fin 5 → S22 :=
  ![Sum.inl (pt 0), Sum.inl (pt 1), Sum.inr (nodeU_chart.symm l), Sum.inr (-pt 2),
    Sum.inr (nodeU_chart.symm (l * κ))]

/-- **At `λ = 1` the marking is the five-point marking `p1nmFive (χ⁻¹ κ)`**, in the same
order. -/
theorem p1TripMarked_one (κ : ℂ) : p1TripMarked 1 κ = p1nmFive (nodeU_chart.symm κ) := by
  funext i
  fin_cases i <;> simp [p1TripMarked, p1nmFive, nodeSa_chi_symm_one]

lemma p1td_chi_symm_ne_pt2 {w : ℂ} (hw : w ≠ 0) : nodeU_chart.symm w ≠ pt 2 :=
  sdlJ_chi_symm_ne_pt2 hw

lemma p1td_chi_symm_ne_neg (w : ℂ) : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w

lemma p1td_ghost_ne {l κ : ℂ} (hl : l ≠ 0) (h1 : κ ≠ 1) :
    nodeU_chart.symm l ≠ nodeU_chart.symm (l * κ) := by
  intro h
  have := nodeU_chart_symm_injective h
  exact h1 (mul_left_cancel₀ hl (this.symm.trans (mul_one l).symm))

variable {l κ : ℂ}

theorem p1TripMarked_injective (hl : l ≠ 0) (h1 : κ ≠ 1) : Injective (p1TripMarked l κ) := by
  have a01 : (Sum.inl (pt 0) : S22) ≠ Sum.inl (pt 1) := inl_pt_ne (by decide)
  have b1 : (Sum.inr (nodeU_chart.symm l) : S22) ≠ Sum.inr (-pt 2) :=
    fun e => p1td_chi_symm_ne_neg l (Sum.inr_injective e)
  have b2 : (Sum.inr (-pt 2) : S22) ≠ Sum.inr (nodeU_chart.symm (l * κ)) :=
    fun e => p1td_chi_symm_ne_neg (l * κ) (Sum.inr_injective e).symm
  have b3 : (Sum.inr (nodeU_chart.symm l) : S22) ≠ Sum.inr (nodeU_chart.symm (l * κ)) :=
    fun e => p1td_ghost_ne hl h1 (Sum.inr_injective e)
  have c : ∀ {p q : S2}, (Sum.inl p : S22) ≠ Sum.inr q := fun e => Sum.inl_ne_inr e
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h a01 | exact absurd h.symm a01
    | exact absurd h b1 | exact absurd h.symm b1
    | exact absurd h b2 | exact absurd h.symm b2
    | exact absurd h b3 | exact absurd h.symm b3
    | exact absurd h c | exact absurd h.symm c

theorem p1TripMarked_not_nodal (hl : l ≠ 0) (h0 : κ ≠ 0) :
    ∀ i, ∀ p ∈ twoSpheres.nodes, p1TripMarked l κ i ∉ p := by
  intro i
  rw [p1nm_notMem_node_iff]
  have a02 : pt 0 ≠ pt 2 := pt0_ne_pt2
  have a12 : pt 1 ≠ pt 2 := fun e => absurd (pt_injective e) (by decide)
  have an2 := p1nm_neg_pt2_ne 2
  have b1 := p1td_chi_symm_ne_pt2 hl
  have b2 := p1td_chi_symm_ne_pt2 (mul_ne_zero hl h0)
  fin_cases i <;> simp_all [p1TripMarked]

/-- **The marking is admissible** for `λ ≠ 0`, `κ ∉ {0, 1}`: the ghost carries `χ⁻¹(λ)` and
`-e₂` besides the node. -/
theorem p1TripMarked_adm (hl : l ≠ 0) (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    P1NMarkAdm (p1TripMarked l κ) :=
  P1NMarkAdm.of_ghost_two (p1TripMarked_injective hl h1) (p1TripMarked_not_nodal hl h0)
    (i := 2) (j := 3) rfl rfl (p1td_chi_symm_ne_neg l) (p1td_chi_symm_ne_pt2 hl)
    (p1nm_neg_pt2_ne 2)

/-- The admissibility from `κ ∈ Λ_λ`. -/
theorem p1TripMarked_adm_lam (h : P1TripLam l κ) : P1NMarkAdm (p1TripMarked l κ) :=
  p1TripMarked_adm (p1tco_lam_ne_zero h) h.1 h.2.1

/-! ## 2. The nodal domain -/

variable (l κ) in
/-- **The nodal domain at `D₁₂₃`**: `twoSpheres` with the marking `p1TripMarked λ κ`. -/
def p1TripDom0 (h : P1TripLam l κ) : NodalSurface 5 :=
  p1NDomM (p1TripMarked l κ) (p1TripMarked_adm_lam h)

lemma p1TripDom0_eq_setMarked (h : P1TripLam l κ) :
    p1TripDom0 l κ h = twoSpheres.setMarked (p1TripMarked l κ) (p1TripMarked_adm_lam h).inj
      (p1TripMarked_adm_lam h).not_nodal := rfl

@[simp] lemma p1TripDom0_marked (h : P1TripLam l κ) (i : Fin 5) :
    (p1TripDom0 l κ h).marked i = p1TripMarked l κ i := rfl

lemma p1TripDom0_nodes (h : P1TripLam l κ) : (p1TripDom0 l κ h).nodes = twoSpheres.nodes := rfl

/-- **No component of the nodal domain is unstable**: the main sphere carries `e₀, e₁, e₂`, the
ghost sphere `χ⁻¹(λ), -e₂, e₂` (and `χ⁻¹(λκ)`). -/
theorem p1TripDom0_not_unstable (h : P1TripLam l κ) (x : S22) :
    ¬ (p1TripDom0 l κ h).IsUnstableComponent x := by
  rcases x with y | y
  · exact twoSpheres.setMarked_not_unstable_of_three _ _ _ (Sum.inl y) (Sum.inl (pt 0))
      (Sum.inl (pt 1)) (Sum.inl (pt 2)) (inl_pt_ne (by decide)) (inl_pt_ne (by decide))
      (inl_pt_ne (by decide)) ⟨Or.inl ⟨0, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inl ⟨1, rfl⟩, inl_mem_connectedComponent y _⟩
      ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩
  · exact (p1TripMarked_adm_lam h).ghost y

/-- **At `λ = 1` the nodal domain is the five-point domain of `p1nmFive (χ⁻¹ κ)`.** -/
theorem p1TripDom0_one (h : P1TripLam 1 κ) (hz : P1NMarkAdm (p1nmFive (nodeU_chart.symm κ))) :
    p1TripDom0 1 κ h = p1NDomM (p1nmFive (nodeU_chart.symm κ)) hz := by
  unfold p1TripDom0 p1NDomM
  congr 1
  exact p1TripMarked_one κ

/-! ## 3. The marking lies in the core -/

/-- A ghost point outside the node disc lies in the core. -/
theorem p1td_inr_core {p : S2} (hp : ¬ nodeSa_disc p) : P1nmInCore (Sum.inr p) :=
  ⟨nodeSa_inr_not_mem_Dx p, fun h => hp ((nodeSa_mem_Dy p).1 h)⟩

/-- **For `κ ∈ Λ_λ` the marking lies in the core** `S ∖ (D_x ∪ D_y)`. -/
theorem p1TripMarked_core (h : P1TripLam l κ) : ∀ i, P1nmInCore (p1TripMarked l κ i) := by
  obtain ⟨-, hl, hlk⟩ := (p1tco_lam_iff l κ).1 h
  intro i
  fin_cases i
  · exact p1nm_markedTwo_core 0
  · exact p1nm_markedTwo_core 1
  · exact p1td_inr_core hl
  · exact p1nm_inr_neg_pt2_core
  · exact p1td_inr_core hlk

/-- The core labels `0, 1` and the ghost point `χ⁻¹(λ)` at `λ = 1`: `P1nmCoreDom` at `0, 1, 2`. -/
theorem p1TripMarked_coreDom_one (κ : ℂ) : P1nmCoreDom (p1TripMarked 1 κ) 0 1 2 :=
  ⟨rfl, rfl, by simp [p1TripMarked, nodeSa_chi_symm_one]⟩

/-! ## 4. The glued domains -/

variable {a : ℂ}

/-- **The glued domain at `D₁₂₃`**: the sphere model of `S_a` with the marked points
`Ψ_a(p1TripMarked λ κ i)`, `0 < |a| < 1/2`, `κ ∈ Λ_λ`. -/
def p1TripDomSa (a l κ : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) : NodalSurface 5 :=
  nodeSaSurfM a ha0 ha (p1TripMarked l κ) (p1TripMarked_adm_lam h).inj (p1TripMarked_core h)

lemma p1TripDomSa_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (i : Fin 5) :
    (p1TripDomSa a l κ ha0 ha h).marked i =
      nodeSa_Psi a (Sum.inl ⟨p1TripMarked l κ i, p1TripMarked_core h i⟩) := rfl

lemma p1TripDomSa_nodes (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    (p1TripDomSa a l κ ha0 ha h).nodes = ∅ := rfl

/-- **The glued domain is stable**: one sphere with five marked points. -/
theorem p1TripDomSa_not_unstable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
    (x : S2) : ¬ (p1TripDomSa a l κ ha0 ha h).IsUnstableComponent x :=
  p1nmSph_not_unstable _ _ (by norm_num) x

/-- At `λ = 1` the glued domain has the core labels `0, 1, 2`. -/
theorem p1TripDomSa_one_core (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam 1 κ) :
    P1nmCore (p1TripDomSa a 1 κ ha0 ha h).marked 0 1 2 :=
  nodeSaMarkM_core ha0 ha (p1TripMarked_coreDom_one κ)

lemma p1td_nodeSaSurfM_congr {n : ℕ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {z z' : Fin n → S22}
    (e : z = z') (hz : Injective z) (hc : ∀ i, P1nmInCore (z i)) (hz' : Injective z')
    (hc' : ∀ i, P1nmInCore (z' i)) :
    nodeSaSurfM a ha0 ha z hz hc = nodeSaSurfM a ha0 ha z' hz' hc' := by
  subst e; rfl

/-- **At `λ = 1` the glued domain is the sphere model of `p1nmFive (χ⁻¹ κ)`.** -/
theorem p1TripDomSa_one (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam 1 κ)
    (hz : Injective (p1nmFive (nodeU_chart.symm κ)))
    (hc : ∀ i, P1nmInCore (p1nmFive (nodeU_chart.symm κ) i)) :
    p1TripDomSa a 1 κ ha0 ha h = nodeSaSurfM a ha0 ha (p1nmFive (nodeU_chart.symm κ)) hz hc := by
  unfold p1TripDomSa
  exact p1td_nodeSaSurfM_congr (p1TripMarked_one κ) _ _ _ _

/-! ## 5. The marked points of the glued domains -/

/-- `Φ_a` of a ghost point `χ⁻¹(w)` outside the node disc: `χ⁻¹(c(a)/w)`. -/
lemma p1td_Phi_ghost (a : ℂ) {w : ℂ} (hw : w ≠ 0)
    (hp : P1nmInCore (Sum.inr (nodeU_chart.symm w))) :
    nodeSa_Phi a (Sum.inl ⟨(Sum.inr (nodeU_chart.symm w) : twoSpheres.S), hp⟩) =
      nodeU_chart.symm (nodeSa_c a / w) := by
  change nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm w)) = _
  rw [sdlJ_sig_chi_symm hw, div_eq_mul_inv]

/-- `Φ_a` of the ghost point `-e₂`: the point `e₂` (`z = 0`). -/
lemma p1td_Phi_neg (a : ℂ) (hp : P1nmInCore (Sum.inr (-pt 2))) :
    nodeSa_Phi a (Sum.inl ⟨(Sum.inr (-pt 2) : twoSpheres.S), hp⟩) = pt 2 := by
  change nodeU_chart.symm (nodeSa_c a * sig (-pt 2)) = _
  rw [nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero]

lemma p1td_chi_symm_ne_pt1 {z : ℂ} (hz : z ≠ Complex.I) : nodeU_chart.symm z ≠ pt 1 := by
  intro h
  have := congrArg nodeU_chart h
  rw [nodeSa_chi_chi_symm, nodeU_chart_pt1] at this
  exact hz this

/-- `M_c` read on `χ⁻¹(z)`, `z ≠ i`. -/
lemma p1td_mob_chi {c z : ℂ} (hz : z ≠ Complex.I) :
    nodeSa_mob c (nodeU_chart.symm z) = nodeU_chart.symm (nodeSa_M c z) := by
  rw [nodeSa_mob_of (nodeSa_chi_symm_ne z) (p1td_chi_symm_ne_pt1 hz), nodeSa_chi_chi_symm]

/-- `M_c(e₂) = χ⁻¹(M_c(0))`. -/
lemma p1td_mob_pt2 (c : ℂ) : nodeSa_mob c (pt 2) = nodeU_chart.symm (nodeSa_M c 0) := by
  rw [← nodeSa_chi_symm_zero, p1td_mob_chi (Ne.symm Complex.I_ne_zero)]

/-- For `|c| < e^{-4π}` and `e^{-2π} < |w|`, `c/w ≠ i`. -/
lemma p1td_div_ne_I {c w : ℂ} (hc : ‖c‖ < Real.exp (-4 * Real.pi))
    (hw : Real.exp (-2 * Real.pi) < ‖w‖) : c / w ≠ Complex.I :=
  p1tco_ne_I (p1tco_norm_div_lt_one hc hw)

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ)
include ha0 ha h

lemma p1TripDomSa_marked_zero : (p1TripDomSa a l κ ha0 ha h).marked 0 = pt 0 :=
  nodeSaMarkM_of_eq (l := 0) ha0 ha rfl

lemma p1TripDomSa_marked_one : (p1TripDomSa a l κ ha0 ha h).marked 1 = -pt 2 :=
  nodeSaMarkM_of_eq (l := 1) ha0 ha rfl

/-- The marked point `Ψ_a(inr χ⁻¹(λ)) = χ⁻¹(M_c(c/λ))`. -/
lemma p1TripDomSa_marked_two :
    (p1TripDomSa a l κ ha0 ha h).marked 2 =
      nodeU_chart.symm (nodeSa_M (nodeSa_c a) (nodeSa_c a / l)) := by
  change nodeSa_mob _ (nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm l))) = _
  rw [sdlJ_sig_chi_symm (p1tco_lam_ne_zero h), ← div_eq_mul_inv,
    p1td_mob_chi (p1td_div_ne_I (p1tco_norm_c_lt ha0 ha) h.2.2.1)]

/-- The marked point `Ψ_a(inr (-e₂)) = χ⁻¹(M_c(0))`. -/
lemma p1TripDomSa_marked_three :
    (p1TripDomSa a l κ ha0 ha h).marked 3 = nodeU_chart.symm (nodeSa_M (nodeSa_c a) 0) := by
  change nodeSa_mob _ (nodeU_chart.symm (nodeSa_c a * sig (-pt 2))) = _
  rw [nodeSa_sig_neg_pt2, mul_zero, nodeSa_chi_symm_zero, p1td_mob_pt2]

/-- The marked point `Ψ_a(inr χ⁻¹(λκ)) = χ⁻¹(M_c(c/(λκ)))`. -/
lemma p1TripDomSa_marked_four :
    (p1TripDomSa a l κ ha0 ha h).marked 4 =
      nodeU_chart.symm (nodeSa_M (nodeSa_c a) (nodeSa_c a / (l * κ))) := by
  change nodeSa_mob _
    (nodeU_chart.symm (nodeSa_c a * sig (nodeU_chart.symm (l * κ)))) = _
  rw [sdlJ_sig_chi_symm (mul_ne_zero (p1tco_lam_ne_zero h) h.1), ← div_eq_mul_inv,
    p1td_mob_chi (p1td_div_ne_I (p1tco_norm_c_lt ha0 ha) h.2.2.2)]

omit ha0 ha h

/-! ## 6. Forgetting the stabilization points -/

/-- **The labels of the three marked points**, `i ↦ i + 2`: the points of the ghost sphere;
the labels `0, 1` are the stabilization points `σ₁, σ₂`. -/
def p1TripLab : Fin 3 ↪ Fin 5 := ⟨Fin.natAdd 2, fun _ _ h => (Fin.natAdd_inj 2).1 h⟩

@[simp] lemma p1TripLab_apply (i : Fin 3) : p1TripLab i = Fin.natAdd 2 i := rfl

lemma p1TripLab_ne_zero (i : Fin 3) : p1TripLab i ≠ 0 := by
  fin_cases i <;> decide

lemma p1TripLab_ne_one (i : Fin 3) : p1TripLab i ≠ 1 := by
  fin_cases i <;> decide

/-- The three marked points lie on the ghost sphere. -/
theorem p1TripMarked_lab (i : Fin 3) :
    p1TripMarked l κ (p1TripLab i) =
      Sum.inr (![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i) := by
  fin_cases i <;> rfl

variable (l κ) in
/-- **The nodal domain with the stabilization points forgotten.** -/
def p1TripDom0F (h : P1TripLam l κ) : NodalSurface 3 := (p1TripDom0 l κ h).forgetMarked p1TripLab

/-- **The glued domain with the stabilization points forgotten.** -/
def p1TripDomSaF (a l κ : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    NodalSurface 3 :=
  (p1TripDomSa a l κ ha0 ha h).forgetMarked p1TripLab

lemma p1TripDom0F_marked (h : P1TripLam l κ) (i : Fin 3) :
    (p1TripDom0F l κ h).marked i = p1TripMarked l κ (p1TripLab i) := rfl

lemma p1TripDomSaF_marked (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (i : Fin 3) :
    (p1TripDomSaF a l κ ha0 ha h).marked i = (p1TripDomSa a l κ ha0 ha h).marked (p1TripLab i) :=
  rfl

/-- **The main sphere of the forgetful nodal domain carries the nodal point only.** -/
theorem p1TripDom0F_special_inl (h : P1TripLam l κ) (y : S2) :
    (p1TripDom0F l κ h).special ∩ connectedComponent (Sum.inl y : S22) =
      {(Sum.inl (pt 2) : S22)} := by
  have hC : connectedComponent (Sum.inl y : S22) = range Sum.inl := connectedComponent_inl y
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    have hxc' : x ∈ range (Sum.inl : S2 → S22) := hC ▸ hxc
    obtain ⟨z, rfl⟩ := hxc'
    rcases hx with ⟨i, hi⟩ | ⟨p, hp, hxp⟩
    · have hi' : p1TripMarked l κ (p1TripLab i) = Sum.inl z := hi
      rw [p1TripMarked_lab] at hi'
      exact absurd hi' Sum.inr_ne_inl
    · obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
      rcases Sym2.mem_iff.1 hxp with e | e
      · exact e
      · exact absurd e Sum.inl_ne_inr
  · rintro rfl
    exact ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩

/-! ## 7. Witnesses -/

/-- The witness `λ = 1`, `κ = -1`. -/
def p1TripDom0_negOne : NodalSurface 5 := p1TripDom0 1 (-1) p1tco_lam_one_neg_one

/-- The witness `λ = 1/κ₀`, `κ = κ₀`, `0 < |κ₀| < 1`. -/
def p1TripDom0_inv {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) : NodalSurface 5 :=
  p1TripDom0 κ₀⁻¹ κ₀ (p1tco_lam_inv h0 h1)

lemma p1td_quarter_ne : (1 / 4 : ℂ) ≠ 0 := by norm_num

lemma p1td_quarter_lt : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

/-- The glued witness at `a = 1/4`, `λ = 1`, `κ = -1`. -/
def p1TripDomSa_negOne : NodalSurface 5 :=
  p1TripDomSa (1 / 4) 1 (-1) p1td_quarter_ne p1td_quarter_lt p1tco_lam_one_neg_one

/-- The glued witness at `a = 1/4`, `λ = 1/κ₀`, `κ = κ₀`. -/
def p1TripDomSa_inv {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) : NodalSurface 5 :=
  p1TripDomSa (1 / 4) κ₀⁻¹ κ₀ p1td_quarter_ne p1td_quarter_lt (p1tco_lam_inv h0 h1)

/-- **The domains exist on a neighbourhood of `κ₀`** in the chart `λ = 1/κ₀`. -/
theorem p1td_inv_nhds {κ₀ : ℂ} (h0 : κ₀ ≠ 0) (h1 : ‖κ₀‖ < 1) :
    ∀ᶠ κ in 𝓝 κ₀, P1TripLam κ₀⁻¹ κ ∧ ∀ i, P1nmInCore (p1TripMarked κ₀⁻¹ κ i) :=
  Filter.mem_of_superset (p1tco_lam_inv_nhds h0 h1) fun _ hκ => ⟨hκ, p1TripMarked_core hκ⟩

end GWMemoir
