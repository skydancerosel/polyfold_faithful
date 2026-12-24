import GWMemoir.General.TransitionSectionFamily
import GWMemoir.General.TransitionPoints

/-!
# The parameters determined by a family of maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13, Lemma 3.17.

Let `D` be good data at `α`, `q₀ = (a₀, v₀, η₀)` a parameter, and `x ↦ (a(x), v(x), V_x)` a family of parameters of
the family of surfaces and of maps `V_x` on the surfaces `S_{a(x)}`, which for `x = x₀` are `(a₀, v₀)` and the glued map
`⊕_{a₀} exp_u(η₀)`.  If `V` satisfies the conditions `NearSec.IsMapFamily` and `V_x(z)` lies in the slice `M_{u(z)}`
for `z ∈ Σ`, then there is a sc-smooth family of parameters `x ↦ (a(x), v(x), η(x)) ∈ params D` with
`⊕_{a(x)} exp_u(η(x)) = V_x`.

## Main results

* **`GoodData.exists_params_of_mapFamily`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure NearSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-- The gluing parameter `a` of `(a, v) ∈ O`, on the noded surface `S`. -/
def parGl (b : D.family.O) : GluingPar α.dom := ⟨b.1.1, (D.family.subset b.2).1⟩

lemma stab_not_disk {z : α.dom.S} (hz : z ∈ D.stabSet) (x : nodalPts α.dom) : z ∉ D.𝒟.cdisk x 1 := fun h => by
  have h1 : z ∈ chartDisc (D.κ z) D.r := by
    refine ⟨0, mem_closedBall_self (D.r'_pos.trans D.r'_lt).le, ?_⟩
    rw [← D.κ_zero z hz, (D.κ z).left_inv (D.κ_mem z hz)]
  exact Set.disjoint_left.1 (D.disc_off z hz) h1 (mem_union.2 ⟨x, h⟩)

lemma stab_far {z : α.dom.S} (hz : z ∈ D.stabSet) (x : nodalPts α.dom) : z ∉ D.𝒟.disk x (1 / 4) := fun h =>
  D.stab_not_disk hz x (cdisk_mono (by norm_num) (disk_subset_cdisk _ _ h))

lemma stab_not_nodal {z : α.dom.S} (hz : z ∈ D.stabSet) : z ∉ nodalPts α.dom := fun h =>
  D.stab_not_disk hz ⟨z, h⟩ (self_mem_cdisk _ zero_le_one)

lemma stab_atlas {z : α.dom.S} (hz : z ∈ D.stabSet) :
    D.T.chart (α.u z) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
  let h := D.T.smooth _ (mem_image_of_mem _ (Or.inr hz))
  (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨h.smooth, h.smooth_symm⟩

/-- In the chart at `u(z)`, `z ∈ Σ`, the exponential map at `u(z)` is the reading of the vector, and for the sections in
`U` it is of length `< 2`. -/
lemma stab_expMap {z : α.dom.S} (hz : z ∈ D.stabSet) {v : D.centre.sections 0} (hv : v ∈ D.U) :
    ‖rd (D.T.chart (α.u z)) (α.u z) (D.centre.sec v z)‖ < 2 := by
  have hw : α.u z ∈ sliceValues α D.stabSet := mem_image_of_mem _ (Or.inr hz)
  have h1 : z ∈ chartDisc (D.κ z) D.r := by
    refine ⟨0, mem_closedBall_self (D.r'_pos.trans D.r'_lt).le, ?_⟩
    rw [← D.κ_zero z hz, (D.κ z).left_inv (D.κ_mem z hz)]
  have h2 := (D.slice_U v hv z hz).2.1 h1
  have hs := D.T.mem_source _ hw
  have h3 := D.ex_eq _ hw (vecAt α.u (D.centre.sec v) z) hs (by
    change ‖D.T.chart (α.u z) (α.u z)‖ < 4; rw [D.T.center _ hw, norm_zero]; norm_num)
  have h4 : D.T.chart (α.u z) (expMap D.L α.u (D.centre.sec v) z) =
      D.T.chart (α.u z) (α.u z) + rd (D.T.chart (α.u z)) (α.u z) (D.centre.sec v z) := by
    rw [expMap, h3]
    exact (D.T.chart (α.u z)).right_inv (by rw [D.T.target_univ _ hw]; trivial)
  rw [D.T.center _ hw, zero_add] at h4
  rw [← h4]; exact mem_ball_zero_iff.1 h2.2

variable (o : NodeOrder α.dom) {β : ℝ → ℝ} (hβ : IsCutoff β) {X : ScBanach}

/-- **Lemma 3.17**: a sc-smooth family of maps on the surfaces with the parameters `(a(x), v(x))`, which starts at
`⊕_{a₀} exp_u(η₀)` and maps the points of `Σ` into the slices, is given by a sc-smooth family of parameters. -/
theorem exists_params_of_mapFamily (hin : D.IsWithinExpRadius) {q₀ : D.params o hβ} {N : Set (X 0)} {x₀ : X 0}
    {b : X 0 → D.family.O} (hb₀ : b x₀ = base q₀)
    (hb : IsScSmooth (F := ScBanach.const D.family.𝔡.E) N fun x => (b x).1.2)
    {V : X 0 → α.dom.S → Q} {γ : X 0 → nodalPts α.dom → E}
    (hF : IsMapFamily D.𝒟 D.A D.centre.pos.le D.centre.mono N x₀ (fun x => D.parGl (b x)) V γ)
    (hV : ∀ y ∈ D.𝒟.dom (gl q₀).toPlumbing, D.liftMap β q₀.1 y = V x₀ y)
    (hslice : ∀ x ∈ N, ∀ z ∈ D.stabSet, V x z ∈ D.T.slice (α.u z)) :
    ∃ (N₁ : Set (X 0)) (F : X 0 → D.ParSp 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ N ∧ IsScSmooth N₁ F ∧ F x₀ = q₀.1 ∧
      ∀ x ∈ N₁, F x ∈ D.params o hβ ∧ D.surfPar (F x) = (b x).1 ∧
        ∀ y ∈ D.𝒟.dom (D.parGl (b x)).toPlumbing, D.liftMap β (F x) y = V x y := by
  obtain ⟨ρ, hρ⟩ := hin
  have h := D.isGluingData
  have hu := D.centre.smooth.continuous
  have hun := D.centre.matching
  have hψ := D.ψ_eq
  have hL : ∀ x, D.L.IsAffineIn (D.A.neckQ x) := fun x => by
    rw [D.neckQ_eq]; exact D.affine _ (mem_image_of_mem _ (Or.inl x.2))
  have ha₀ : D.parGl (b x₀) = gl q₀ := by rw [hb₀]; rfl
  have hsm : D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf q₀.1) := by rw [← hψ]; exact small_secOf q₀
  have hn : ∀ z, metricNorm D.g (vecAt α.u (D.secOf q₀.1) z) < ρ.ε := hρ _ (sec_mem_U q₀)
  have hV' : ∀ y ∈ D.𝒟.dom (D.parGl (b x₀)).toPlumbing,
      D.𝒟.preGlue (D.parGl (b x₀)).toPlumbing β D.A.neckQ (expMap D.L α.u (D.secOf q₀.1)) y = V x₀ y := by
    rw [ha₀]
    intro y hy
    rw [← hV y hy, liftMap, glOn_eq, ← hψ]
  -- the sections
  obtain ⟨N₂, r, hN₂, hx₂, hs₂, hr, hr'⟩ := hF.exists_isScSmooth (ρ := ρ) (L := D.L) h hβ hL hsm hn hV' D.centre rfl
  -- the conditions at `Σ`
  have hst : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ D.stabSet, (α.u z, V x z) ∈ ρ.affineSet (D.T.chart (α.u z)) := by
    refine (D.stab.finite.eventually_all).2 fun z hz => ?_
    have hw : α.u z ∈ sliceValues α D.stabSet := mem_image_of_mem _ (Or.inr hz)
    have hd : z ∈ D.𝒟.dom (D.parGl (b x₀)).toPlumbing := IsMapFamily.mem_dom_far (D.stab_far hz)
    have h1 : ContinuousAt (fun x => V x z) x₀ :=
      ContinuousAt.comp (g := fun w : X 0 × α.dom.S => V w.1 w.2) (f := fun x => (x, z))
        (hF.loc z hd (D.stab_not_nodal hz)).1 (continuousAt_id.prodMk continuousAt_const)
    refine (continuousAt_const.prodMk h1).eventually ((ρ.isOpen_affineSet
      (D.stab_atlas hz)).mem_nhds ?_)
    change (α.u z, V x₀ z) ∈ _
    rw [← hV' z hd, preGlue_outer hβ (glueCharts_expMap hsm) (D.stab_far hz)]
    exact (ρ.mem_affineSet (D.stab_atlas hz) (D.affine _ hw)
      (D.T.mem_source _ hw) (by rw [D.T.center _ hw, norm_zero]; norm_num) (D.stab_expMap hz (sec_mem_U q₀)) (hn z)).1
  have hrad : ∀ᶠ x in 𝓝 x₀, ‖(D.parGl (b x)).1‖ < HolAtlas.neckRadius D.σ :=
    hF.continuousAt_a.norm.eventually_lt continuousAt_const (by
      change ‖(D.parGl (b x₀)).1‖ < _; rw [ha₀]; exact par_lt q₀)
  obtain ⟨N₃, hN₃s, hN₃, hx₃⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (hN₂.mem_nhds hx₂) (hst.and hrad))
  have hdm := isScDomain_open (X := X) hN₃
  have hs3 : N₃ ⊆ N₂ := fun x hx => (hN₃s hx).1
  obtain ⟨w, hw, hw'⟩ := D.exists_isScSmooth_projSec o hβ hN₃ (a := fun x => (D.parGl (b x)).1)
    (IsScSmooth.of_subset hdm (hs3.trans hs₂) hF.smooth_a) (fun x hx => (hN₃s hx).2.2)
    (IsScSmooth.of_subset hdm hs3 hr) (fun x hx z hz => by
      have hwz : α.u z ∈ sliceValues α D.stabSet := mem_image_of_mem _ (Or.inr hz)
      have hat := D.stab_atlas hz
      rw [(hr' x (hs3 hx)).2, nearSec_far (hr' x (hs3 hx)).1 hL (D.stab_far hz),
        (ρ.log_of_mem_affineSet hat (D.affine _ hwz) ((hN₃s hx).2.1 z hz)).2]
      change rd (D.T.chart (α.u z)) (α.u z) (rdInv (D.T.chart (α.u z)) (α.u z) _) ∈ D.T.subspace (α.u z)
      rw [rd_rdInv hat (D.T.mem_source _ hwz), D.T.center _ hwz, sub_zero]
      exact (hslice x (hs₂ (hs3 hx)) z hz).2)
  have hw2 : ∀ x ∈ N₃, D.sec (w x) = HolAtlas.projSec D.A β (D.parGl (b x)).1
      (nearSec D.𝒟 D.A ρ (D.parGl (b x)) (V x) (γ x)) := fun x hx => by
    rw [hw' x hx, (hr' x (hs3 hx)).2]
  let F : X 0 → D.ParSp 0 := fun x => ((b x).1.1, ((b x).1.2, w x))
  have hFs : IsScSmooth N₃ F := by
    have k1 : IsScSmooth (F := ScBanach.const (α.dom.nodes → ℂ)) N₃ fun x => (b x).1.1 :=
      IsScSmooth.of_subset hdm (hs3.trans hs₂) hF.smooth_a
    have k2 : IsScSmooth (F := ScBanach.const D.family.𝔡.E) N₃ fun x => (b x).1.2 :=
      IsScSmooth.of_subset hdm (hs3.trans hs₂) hb
    exact k1.scPair hdm (k2.scPair hdm hw)
  have hsmall : ∀ x ∈ N₃, HolAtlas.SmallFor D.σ (D.parGl (b x)).1 := fun x hx => smallFor_of_lt (hN₃s hx).2.2
  -- the start
  have hF₀ : F x₀ = q₀.1 := by
    refine D.ext_par (by change (b x₀).1 = _; rw [hb₀]; rfl) ?_
    change D.sec (w x₀) = _
    rw [hw2 x₀ hx₃]
    refine projSec_eq_of_preGlue hβ h (hr' x₀ hx₂).1 D.deep (hsmall x₀ hx₃) hu hun hL ?_ hsm hn hV'
    refine ⟨D.isContSection_sec _, D.isMatching_sec _, ?_⟩
    rw [ha₀]; exact projSec_secOf q₀
  have hUn : ∀ᶠ x in 𝓝 x₀, D.incE (w x) ∈ D.U := by
    have h1 : ContinuousAt w x₀ := (continuousOn_of_isScSmooth hw).continuousAt (hN₃.mem_nhds hx₃)
    have h2 : D.incE (w x₀) ∈ D.U := by
      have h3 : w x₀ = q₀.1.2.2 := congrArg (fun p : D.ParSp 0 => p.2.2) hF₀
      rw [h3]; exact sec_mem_U q₀
    exact (D.incE.continuous.continuousAt.comp h1).eventually (D.isOpen_U.mem_nhds h2)
  obtain ⟨N₄, hN₄s, hN₄, hx₄⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (hN₃.mem_nhds hx₃) hUn)
  have hs4 : N₄ ⊆ N₃ := fun x hx => (hN₄s hx).1
  refine ⟨N₄, F, hN₄, hx₄, hs4.trans (hs3.trans hs₂), IsScSmooth.of_subset (isScDomain_open hN₄) hs4 hFs, hF₀,
    fun x hx => ?_⟩
  have hx3 := hs4 hx
  have hread := (hr' x (hs3 hx3)).1
  have hc := isContSection_nearSec h hread hu hL
  have hm := isMatchingSection_nearSec h hread hun
  have hmem : F x ∈ D.params o hβ := by
    refine (D.mem_params_iff o hβ).2 ⟨(b x).2, (hN₃s hx3).2.2, (hN₄s hx).2, ?_⟩
    change HolAtlas.projSec D.A β (D.parGl (b x)).1 (D.sec (w x)) = D.sec (w x)
    rw [hw2 x hx3]
    exact projSec_projSec hβ h D.deep (hsmall x hx3) hu hc hm
  refine ⟨hmem, rfl, fun y hy => ?_⟩
  have e1 : D.glOn (F x) = D.parGl (b x) := glOn_eq (⟨F x, hmem⟩ : D.params o hβ)
  have e2 := preGlue_projSec hβ h hread D.deep (hsmall x hx3) hu hun hL (y := y) (by
    rw [← hw2 x hx3, ← hψ]; exact D.small _ (hN₄s hx).2) hy
  rw [← hw2 x hx3] at e2
  rw [liftMap, e1, hψ]
  exact e2

end GoodData

end GWMemoir.General
