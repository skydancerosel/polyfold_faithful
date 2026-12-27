import SFT.Perturbation.ProductPositionRestrCyl

/-!
# The derivative of the section on the trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* `ChartData.FormData.ev_model_R`: for `r = 0` the retraction of the model is `ξ ↦ Pr(w) ξ` at the points of the trivial cylinders.
* **`ChartData.CRData.exists_form_deriv`**: if the section is `0` on the trivial cylinders of the building at the centre, then its derivative along every variation has, on the trivial cylinders, the values of a vector of the fibre over the centre.

The second statement gives the form `e₁` for all variations, and there is no need to know the variation on the trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

/-! ## 1. Derivatives -/

section Deriv

variable {V F G : ScBanach} {U : Set (V 0)}

/-- The derivative of `T ∘ g` for an sc-operator `T`. -/
theorem scDeriv_op_comp (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (T : ScOperator F G) {g : V 0 → F 0} (hg : IsScSmooth U g) (v : V 0) : scDeriv (E := V) (F := G) U (fun u => T 0 (g u)) 0 v = T 0 (scDeriv U g 0 v) := by
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have h1 := scDeriv_comp_apply' (g := T 0) (relOpen_univ' hU) (relOpen_univ' isOpen_univ) hg.isSc1 (T.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h1U v
  rw [T.scDeriv_eq (isScDomain_univ _) (mem_univ _)] at h1
  exact h1.symm

/-- The derivative of `g + e`. -/
theorem scDeriv_add_const (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {e : F 0} (he : e ∈ F.smooth) {g : V 0 → F 0} (hg : IsScSmooth U g) (v : V 0) :
    IsScSmooth (E := V) (F := F) U (fun u => g u + e) ∧ scDeriv (E := V) (F := F) U (fun u => g u + e) 0 v = scDeriv U g 0 v := by
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have h2 := isScSmooth_add_const he (isScDomain_univ F)
  refine ⟨IsScSmooth.comp (relOpen_univ' hU).isScDomain (isScDomain_univ _) h2 hg (mapsTo_univ _ _), ?_⟩
  have h1 := scDeriv_comp_apply' (g := fun w : F 0 => w + e) (relOpen_univ' hU) (relOpen_univ' isOpen_univ) hg.isSc1 h2.isSc1 (mapsTo_univ _ _) h1U v
  rw [GWMemoir.scDeriv_add_const_eq (isScDomain_univ _) he (mem_univ _), ContinuousLinearMap.id_apply] at h1
  exact h1.symm

end Deriv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- **The retraction of the model at the points of the trivial cylinders**, for `r = 0`. -/
theorem FormData.exists_ev_model_R (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (ht : X.B.IsTrivialCyl y) :
    ∃ P : Cx (RN X.N) →L[ℝ] Cx (RN X.N), ∀ ξ : X.Fm 0, evF 0 y (K.model.R (p, ξ)).2 = P.comp (evF 0 y ξ) := by
  have h1 : X.retr p = p := X.retr.apply_eq_self_of_mem_retract hp
  have h2 : tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 := tgt_eq hp
  have hk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1)) := by
    refine (congrArg (fun x => y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar x)) h2).mpr fun i h0 b q hq hyq => ?_
    exact absurd (hyq ▸ SFT.polar_mem_disc _ hq) (cyl_notMem_disc hp hr ht h0 b)
  have hoff : y ∉ (X.𝓕.𝔅.necks X.hB).active (hatPar (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1)) := by
    refine (congrArg (fun x => y ∉ (X.𝓕.𝔅.necks X.hB).active (hatPar x)) h2).mpr fun h3 => ?_
    obtain ⟨i, h0, h4⟩ := mem_iUnion₂.1 h3
    exact h4.elim (cyl_notMem_disc hp hr ht h0 true) (cyl_notMem_disc hp hr ht h0 false)
  have h3 : ∀ ξ : X.Fm 0, (K.model.R (p, ξ)).2 = (bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) K.isCxProj.isProjFamily (p.1, ξ)).2 := fun ξ =>
    congrArg (fun q : X.Sp 0 => (bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) K.isCxProj.isProjFamily (q.1, ξ)).2) h1
  have h4 := fun ξ : X.Fm 0 => ev_bundleRet X.hβ (isBundleBase_tgt X.hβ X.R fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) K.isCxProj.isProjFamily (tgtDom_of_mem hp) ξ hy hk
  refine ⟨K.Pr (glueMap X.β X.𝓕.𝔅 X.L (fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1) (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB p.1)) (fun c => (SmallDiskStructure.agreesOn_j : (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j)) y)).2, fun ξ => ?_⟩
  rw [h3]
  exact (h4 ξ).trans (congrArg _ ((X.𝓕.𝔅.necks X.hB).hatOp_off _ le_rfl (crdCx X.N) X.hβ _ 0 ξ hoff))

/-- The values at a point, as an sc-operator. -/
def evOp (X : ChartData δ) (y : (NodedSurface.sigma X.Y).S) : ScOperator X.Fm (ScBanach.const (E2 →L[ℝ] Cx (RN X.N))) where
  lvl m := evF m y
  incl_comm m ξ := by
    change evF (m + 1) y ξ = evF m y (X.Fm.incl m ξ)
    exact (EndSystem.EndBundle.ev_base (B := (endSystem δ X.hB).cxBundle (RN X.N)) (hℓ := le_rfl) (m := m + 1) ξ y).symm.trans
      (EndSystem.EndBundle.ev_base (B := (endSystem δ X.hB).cxBundle (RN X.N)) (hℓ := le_rfl) (m := m) (X.Fm.incl m ξ) y)

/-- The section along the variations is sc-smooth. -/
theorem CRData.isScSmooth_var (K : X.CRData) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := X.Var) (F := X.Fm) X.varDom fun u => K.s (X.var u) := by
  have h0 := (relOpen_univ' X.isOpen_varDom).isScDomain
  refine (IsScSmooth.comp h0 X.retr.isScDomain K.smooth (X.isScSmooth_var h) fun u hu => X.retr.retract_subset (X.var_mem hu)).congr h0 fun u hu => ?_
  exact congrArg K.s (X.retr.apply_eq_self_of_mem_retract (X.var_mem hu))

/-- **The derivative of the section on the trivial cylinders.** -/
theorem CRData.exists_form_deriv (K : X.CRData) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (h0 : ∀ y ∉ (endSystem δ X.hB).pts, X.B.IsTrivialCyl y → evF 0 y (K.s X.center) = 0) (v : X.Var 0) :
    ∃ η : X.Fm 0, η ∈ X.Fm.levelSub (K.model.fib ⟨X.center, X.center_mem⟩) 0 ∧ ∀ y ∉ (endSystem δ X.hB).pts, X.B.IsTrivialCyl y → evF 0 y η = evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) := by
  classical
  have hUo := X.isOpen_varDom
  have hU0 := X.zero_mem_varDom
  have hvar0 := X.var_zero
  have hs := K.isScSmooth_var h
  have hcs : K.s X.center ∈ X.Fm.smooth := hvar0 ▸ hs.isSc1.isSc0.mem_smooth hU0 X.Var.smooth.zero_mem
  let n : X.Var 0 → X.Fm 0 →ₗ[ℝ] X.Fm 0 := fun u => if hu : u ∈ X.varDom then (K.model.isRetraction.fiber_linear (X.var u) (X.retr.retract_subset (X.var_mem hu))).mk' _ else 0
  have hn : ∀ u ∈ X.varDom, ∀ ξ, n u ξ = (K.model.R (X.var u, ξ)).2 := fun u hu ξ => by simp only [n, dif_pos hu]; rfl
  have hnsm : IsScSmooth (E := X.Var.prod X.Fm) (F := X.Fm) (X.varDom ×ˢ (univ : Set (X.Fm 0))) (fun p => n p.1 p.2) := by
    have hD : IsScDomain (X.Var.prod X.Fm) (X.varDom ×ˢ (univ : Set (X.Fm 0))) := ((relOpen_univ' hUo).prod_univ X.Fm).isScDomain
    have e1 : IsScSmooth (E := X.Var.prod X.Fm) (F := X.Sp) (X.varDom ×ˢ (univ : Set (X.Fm 0))) (fun p => X.var p.1) :=
      IsScSmooth.comp (F := X.Var) (g := X.var) hD (relOpen_univ' hUo).isScDomain (X.isScSmooth_var h) ((ScBanach.prodFstOp X.Var X.Fm).isScSmooth hD) fun p hp => hp.1
    have e2 : IsScSmooth (E := X.Var.prod X.Fm) (F := X.Sp.prod X.Fm) (X.varDom ×ˢ (univ : Set (X.Fm 0))) (fun p => (X.var p.1, p.2)) := IsScSmooth.scPair hD e1 ((ScBanach.prodSndOp X.Var X.Fm).isScSmooth hD)
    have e3 : IsScSmooth (E := X.Var.prod X.Fm) (F := X.Sp.prod X.Fm) (X.varDom ×ˢ (univ : Set (X.Fm 0))) (fun p => K.model.R (X.var p.1, p.2)) :=
      IsScSmooth.comp hD (K.model.relOpen.prod_univ X.Fm).isScDomain K.model.isRetraction.isScSmooth_zero e2 fun p hp => ⟨X.retr.retract_subset (X.var_mem hp.1), mem_univ _⟩
    exact (IsScSmooth.comp hD (isScDomain_univ _) ((ScBanach.prodSndOp X.Sp X.Fm).isScSmooth (isScDomain_univ _)) e3 (mapsTo_univ _ _)).congr hD fun p hp => (hn p.1 hp.1 p.2).symm
  obtain ⟨a1, a2⟩ := scDeriv_add_const hUo hU0 (X.Fm.smooth.neg_mem hcs) hs v
  obtain ⟨b1, b2⟩ := scDeriv_linear_comp hUo hU0 hnsm a1 (by rw [hvar0, add_neg_cancel])
  have key : ∀ y ∉ (endSystem δ X.hB).pts, X.B.IsTrivialCyl y → evF 0 y (n 0 (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v)) = evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) := fun y hy ht => by
    have c1 := scDeriv_op_comp hUo hU0 (X.evOp y) b1 v
    have c2 := scDeriv_op_comp hUo hU0 (X.evOp y) hs v
    rw [b2, a2] at c1
    refine c1.symm.trans (Eq.trans ?_ c2)
    refine congrArg (fun T : X.Var 0 →L[ℝ] (E2 →L[ℝ] Cx (RN X.N)) => T v) ?_
    refine (Polyfold.scDeriv_congr (relOpen_univ' hUo).isScDomain (IsScSmooth.comp (relOpen_univ' hUo).isScDomain (isScDomain_univ _) ((X.evOp y).isScSmooth (isScDomain_univ _)) b1 (mapsTo_univ _ _)).isSc1 (fun u hu => ?_) (by rw [ScBanach.mem_lvlSet, map_zero]; exact hU0)).symm
    change evF 0 y (n u (K.s (X.var u) + -K.s X.center)) = evF 0 y (K.s (X.var u))
    obtain ⟨P, hP⟩ := K.toFormData.exists_ev_model_R (X.var_mem hu) (X.var_r u) hy ht
    have d1 : n u (K.s (X.var u)) = K.s (X.var u) := (hn u hu _).trans (congrArg Prod.snd (K.model_sec _ (X.var_mem hu)))
    rw [map_add, map_neg, d1, map_add, map_neg, hn u hu, hP, h0 y hy ht, ContinuousLinearMap.comp_zero, neg_zero, add_zero]
  refine ⟨n 0 (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v), ?_, key⟩
  rw [ScBanach.levelSub_zero, K.model.mem_fib, hn 0 hU0, hvar0]
  set w := scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v
  have e1 := K.model.isRetraction.idem (X.center, w) ⟨X.retr.retract_subset X.center_mem, mem_univ _⟩
  have e2 : (K.model.R (X.center, w)).1 = X.center := (K.model_R _ _).trans (X.retr.apply_eq_self_of_mem_retract X.center_mem)
  exact (congrArg (fun q => (K.model.R (q, (K.model.R (X.center, w)).2)).2) e2.symm).trans (congrArg Prod.snd e1)

end ChartData

end SFT
