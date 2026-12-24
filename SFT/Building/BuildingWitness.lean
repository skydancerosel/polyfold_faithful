import SFT.Building.SphereSurface
import SFT.Building.BuildingIso
import SFT.EllipsoidOrbits

/-!
# A stable building of height one

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 and 3.2.

Let `P = ([γ], T, k)` be a periodic orbit of a stable Hamiltonian structure on `Q` and `q₀ ∈ Q`. The domain is `S² ⊔ S²`. On the
first sphere the map is the trivial cylinder `(s, t) ↦ (Ts, γ(kt))` over `P`, with the positive puncture `0` and the negative
puncture `∞`; on the second it is the constant `(0, q₀)`, with three marked points.

* `nodedSpheres`, **`isTrivialCyl_sphere`**: finitely many spheres with nodal pairs; a criterion for trivial cylinders.
* `cylData P γ q₀`, `isTrivialCyl_cyl`: the data; the first sphere is a trivial cylinder.
* **`isBuilding_cylData`**, **`cylBuilding`**: this is a stable building of class `(k, δ)` for all `k ≥ 3` and all `δ ≥ 0`.
* **`exists_building_ellipsoid`**: on the closed manifold `S³`, with a non-degenerate structure, for a trivial cylinder
  with covering number `2`.

**What the example shows.** The conditions of `IsBuilding` can be satisfied together, over a closed non-degenerate `(Q, λ, ω)`, with
punctures of covering number `2`: the conditions at the ends for both signs, the condition of finite order for a trivial
cylinder, stability, and the existence of a non-trivial component on the floor. It has height one, so it says nothing about
interface pairs and angles, see `BuildingTower.lean` for these, and `A(C) = 0` for both components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

theorem memH_cut_zero (k : ℕ) (δ s₀ : ℝ) {f : ℝ × ℝ → ℝ} (hf : ∀ p, f p = 0) :
    MemH k δ fun p => Real.smoothTransition (p.1 - s₀) * f p := by
  refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (memH_cutoff_mul_const k δ 0)
  simp [hf]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- `t ↦ γ(mt)` as a function on `ℝ`. -/
def coverCurve (γ : EmbeddedLoop E Q) (m : ℕ) (t : ℝ) : Q := γ.1 ((m * t : ℝ) : S¹)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem contMDiff_coverCurve (γ : EmbeddedLoop E Q) (m : ℕ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (coverCurve γ m) :=
  γ.2.smooth.comp (contDiff_const.mul contDiff_id).contMDiff

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem coverCurve_add_one (γ : EmbeddedLoop E Q) (m : ℕ) (t : ℝ) : coverCurve γ m (t + 1) = coverCurve γ m t := by
  rw [coverCurve, mul_add, mul_one, AddCircle.coe_add, show ((m : ℝ) : S¹) = 0 from ?_, add_zero]; rfl
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem coverCurve_eq (γ : EmbeddedLoop E Q) (m : ℕ) (t : ℝ) : coverCurve γ m t = γ.1 (m • (t : S¹)) := by
  rw [coverCurve, ← nsmul_eq_mul]; rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem continuous_embeddedLoop (γ : EmbeddedLoop E Q) : Continuous γ.1 :=
  continuous_coinduced_dom.2 γ.2.smooth.continuous

/-! ## 1. Spheres which are trivial cylinders -/

section Cylinder

variable {I : Type} [Finite I]

/-- `ℝ × S¹ ≃ S² ∖ {0, ∞}`. -/
def cylSphere (i : I) (p : S2) : ℝ × S¹ ≃ₜ ↥(connectedComponent (sp i p) \ {sp i zeroS, sp i inftyS} : Set (spheres I).S) :=
  cylHomeo.trans
  { toFun := fun w => ⟨sp i (zetaS.symm w.1), by
      rw [component_sp]
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (h | h)
      · have h1 := (sp_inj.1 h).2
        exact w.2 (by rw [← zetaS_symm_apply w.1, h1, zetaS_zeroS])
      · have h1 := (sp_inj.1 h).2
        exact mem_zetaS_source.1 (zetaS.map_target (mem_univ w.1)) h1⟩
    invFun := fun y => ⟨zetaS y.1.2, by
      obtain ⟨y, ⟨hy, hy'⟩⟩ := y
      rw [component_sp] at hy
      obtain ⟨q, rfl⟩ := hy
      exact zetaS_ne_zero (mem_zetaS_source.2 fun h => hy' (Or.inr (congrArg (sp i) h))) fun h => hy' (Or.inl (congrArg (sp i) h))⟩
    left_inv := fun w => Subtype.ext (zetaS_symm_apply w.1)
    right_inv := by
      rintro ⟨y, ⟨hy, hy'⟩⟩
      rw [component_sp] at hy
      obtain ⟨q, rfl⟩ := hy
      exact Subtype.ext (congrArg (sp i) (zetaS.left_inv (mem_zetaS_source.2 fun h => hy' (Or.inr (congrArg (sp i) h)))))
    continuous_toFun := by
      refine Continuous.subtype_mk ((isOpenEmbedding_sp i).continuous.comp ?_) _
      exact (zetaS.continuousOn_symm.comp_continuous continuous_subtype_val fun _ => mem_univ _)
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      have h2 : Continuous fun y : (spheres I).S => y.2 := continuous_sigma fun _ => continuous_id
      refine zetaS.continuousOn.comp_continuous (h2.comp continuous_subtype_val) ?_
      rintro ⟨y, ⟨hy, hy'⟩⟩
      rw [component_sp] at hy
      obtain ⟨q, rfl⟩ := hy
      exact mem_zetaS_source.2 fun h => hy' (Or.inr (congrArg (sp i) h)) }

theorem cylSphere_apply (i : I) (p : S2) (q : ℝ × S¹) :
    ((cylSphere i p q : ↥(connectedComponent (sp i p) \ {sp i zeroS, sp i inftyS})) : (spheres I).S) =
      sp i (zetaS.symm (cylMap q)) := rfl

theorem cylSphere_coe (i : I) (p : S2) (s t : ℝ) :
    ((cylSphere i p (s, (t : S¹)) : ↥(connectedComponent (sp i p) \ {sp i zeroS, sp i inftyS})) : (spheres I).S) =
      sp i (zetaS.symm (expPolar (s, t))) := by
  rw [← cylMap_coe, cylSphere_apply]

theorem norm_expPolar' (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-2 * Real.pi * p.1) := by
  rw [← norm_cylMap (p.1, (p.2 : S¹)), cylMap_coe]

theorem tendsto_cylMap_top {α : Type*} {l : Filter α} {f : α → ℝ × S¹} (h : Tendsto (fun x => (f x).1) l atTop) :
    Tendsto (fun x => cylMap (f x)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_cylMap]
  refine Real.tendsto_exp_atBot.comp ?_
  exact h.const_mul_atTop_of_neg (by have := Real.pi_pos; linarith)

theorem tendsto_cylMap_bot {α : Type*} {l : Filter α} {f : α → ℝ × S¹} (h : Tendsto (fun x => (f x).1) l atBot) :
    Tendsto (fun x => (cylMap (f x))⁻¹) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv, norm_cylMap, ← Real.exp_neg]
  refine Real.tendsto_exp_atBot.comp ?_
  have := h.const_mul_atBot (show (0 : ℝ) < 2 * Real.pi by positivity)
  exact this.congr fun x => by ring

theorem tendsto_zeta_symm : Tendsto (fun z : ℂ => zetaS.symm z) (𝓝 0) (𝓝 zeroS) := by
  have h : (0 : ℂ) ∈ zetaS.target := by rw [zetaS_target]; exact mem_univ _
  exact zetaS.continuousAt_symm h

theorem tendsto_eta_symm : Tendsto (fun z : ℂ => etaS.symm z) (𝓝 0) (𝓝 inftyS) := by
  have h : (0 : ℂ) ∈ etaS.target := by rw [etaS_target]; exact mem_univ _
  have h1 : etaS.symm 0 = inftyS := by rw [← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]
  have h2 : Tendsto (fun z : ℂ => etaS.symm z) (𝓝 0) (𝓝 (etaS.symm 0)) := etaS.continuousAt_symm h
  rwa [h1] at h2

/-- The disjoint union of the spheres `{i} × S²` with the nodal pairs `N`. -/
def nodedSpheres (I : Type) [Finite I] (N : Set (Sym2 (spheres I).S)) (h1 : N.Finite) (h2 : ∀ p ∈ N, ¬ p.IsDiag)
    (h3 : ∀ p ∈ N, ∀ q ∈ N, ∀ x, x ∈ p → x ∈ q → p = q) : NodedSurface :=
  { spheres I with nodes := N, finite_nodes := h1, not_diag := h2, disjoint := h3 }

/-- **A criterion for trivial cylinders**: the sphere `i` has the special points `0` and `∞`, a positive and a negative puncture with
the orbit `P`, and `u(s, t) = γ(kt)`. -/
theorem isTrivialCyl_sphere {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {N : Set (Sym2 (spheres I).S)} {h1 h2 h3}
    {W : BuildingData H (nodedSpheres I N h1 h2 h3)} {i : I} (hpos : sp i zeroS ∈ W.posAll) (hneg : sp i inftyS ∈ W.negAll)
    (hsp : ∀ p, W.special ∩ connectedComponent (sp i p) = {sp i zeroS, sp i inftyS}) (ho1 : W.orbit (sp i zeroS) = some P)
    (ho2 : W.orbit (sp i inftyS) = some P) (hu : ∀ p, W.u (sp i p) = coverCurve γ P.1.k (cyl (zetaS p)).2) (p : S2) :
    W.IsTrivialCyl (sp i p) := by
  obtain ⟨ι⟩ : Nonempty (Ioo (-1 : ℝ) 1 ≃o ℝ) := ⟨(orderIsoIooNegOneOne ℝ).symm⟩
  have hne : sp i zeroS ≠ sp i inftyS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2
  have htop : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => ι q.1) (comap (fun q => (q.1 : ℝ)) (𝓝[<] 1)) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h1 : Ioo ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (ι.symm M).2.2
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.symm_apply_le.1 (le_of_lt hq.1)
  have hbot : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => ι q.1) (comap (fun q => (q.1 : ℝ)) (𝓝[>] (-1))) atBot := by
    refine tendsto_atBot.2 fun M => ?_
    have h1 : Ioo (-1 : ℝ) ((ι.symm M : Ioo (-1 : ℝ) 1) : ℝ) ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (ι.symm M).2.1
    filter_upwards [preimage_mem_comap h1] with q hq
    exact ι.le_symm_apply.1 (le_of_lt hq.2)
  refine ⟨simplyConnected_component _ _, sp i zeroS, hpos, sp i inftyS,
    hneg, hne, hsp p, ho1.trans ho2.symm, P, ho1, γ, hγ,
    (ι.toHomeomorph.prodCongr (Homeomorph.refl S¹)).trans (cylSphere i p),
    fun q => γ.1 (P.1.k • q.2.2), 0, 0, ?_, ?_, ?_, ?_, fun _ => rfl, fun τ _ t => ⟨by simp, by simp⟩⟩
  · have h0 := tendsto_cylMap_top (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (ι q.1, q.2)) htop
    have h1 : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => zetaS.symm (cylMap (ι q.1, q.2)))
        (comap (fun q => (q.1 : ℝ)) (𝓝[<] 1)) (𝓝 zeroS) :=
      tendsto_zeta_symm.comp h0
    refine ((isOpenEmbedding_sp i).continuous.continuousAt.tendsto.comp h1).congr fun q => ?_
    exact (cylSphere_apply i p (ι q.1, q.2)).symm
  · have h0 := tendsto_cylMap_bot (f := fun q : Ioo (-1 : ℝ) 1 × S¹ => (ι q.1, q.2)) hbot
    have h1 : Tendsto (fun q : Ioo (-1 : ℝ) 1 × S¹ => etaS.symm (cylMap (ι q.1, q.2))⁻¹)
        (comap (fun q => (q.1 : ℝ)) (𝓝[>] (-1))) (𝓝 inftyS) :=
      tendsto_eta_symm.comp h0
    refine ((isOpenEmbedding_sp i).continuous.continuousAt.tendsto.comp h1).congr fun q => ?_
    refine Eq.trans ?_ (cylSphere_apply i p (ι q.1, q.2)).symm
    rw [comp_apply, eta_symm (inv_ne_zero (cylMap_ne_zero _)), inv_inv]
  · exact ((continuous_embeddedLoop γ).comp ((continuous_nsmul P.1.k).comp (continuous_snd.comp continuous_snd))).continuousOn
  · rintro ⟨r, t⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    change γ.1 (P.1.k • (t : S¹)) = W.u ((cylSphere i p (ι r, (t : S¹)) :
      ↥(connectedComponent (sp i p) \ {sp i zeroS, sp i inftyS})) : (spheres I).S)
    rw [cylSphere_coe, hu, zetaS_symm_apply,
      per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve_eq]

end Cylinder

/-! ## 2. The building -/

/-- The trivial cylinder over `P` on the sphere `false`, the constant `(0, q₀)` on the sphere `true`. -/
def cylData (P : orbits H) (γ : EmbeddedLoop E Q) (q₀ : Q) : BuildingData H (spheres Bool) where
  neg := {sp false inftyS}
  mark := sp true '' {zeroS, inftyS, zetaS.symm 1}
  pos := {sp false zeroS}
  top := 0
  floor _ := 0
  orbit x := open Classical in if x = sp false zeroS ∨ x = sp false inftyS then some P else none
  a x := if x.1 then 0 else P.1.T * (cyl (zetaS x.2)).1
  u x := if x.1 then q₀ else coverCurve γ P.1.k (cyl (zetaS x.2)).2
  angle _ _ := ∅

section Data

variable (P : orbits H) (γ : EmbeddedLoop E Q) (q₀ : Q)

local notation "B" => cylData P γ q₀

theorem cylData_a (p : S2) : (B).a (sp false p) = P.1.T * (cyl (zetaS p)).1 := rfl
theorem cylData_u (p : S2) : (B).u (sp false p) = coverCurve γ P.1.k (cyl (zetaS p)).2 := rfl

theorem cylData_iface (z z' : (spheres Bool).S) : ¬ (B).IsIface z z' := fun h => by
  have h1 := h.1; rw [nodes_spheres] at h1; exact h1

theorem cylData_posAll : (B).posAll = {sp false zeroS} := by
  have : {z | ∃ z', (B).IsIface z z'} = ∅ := eq_empty_of_forall_notMem fun z ⟨z', h⟩ => cylData_iface P γ q₀ z z' h
  rw [BuildingData.posAll, this, union_empty]; rfl

theorem cylData_negAll : (B).negAll = {sp false inftyS} := by
  have : {z' | ∃ z, (B).IsIface z z'} = ∅ := eq_empty_of_forall_notMem fun z ⟨z', h⟩ => cylData_iface P γ q₀ z' z h
  rw [BuildingData.negAll, this, union_empty]; rfl

theorem cylData_punct : (B).punct = {sp false zeroS, sp false inftyS} := by
  rw [BuildingData.punct, cylData_posAll, cylData_negAll]; rfl

theorem cylData_special : (B).special = {sp false inftyS} ∪ sp true '' {zeroS, inftyS, zetaS.symm 1} ∪ {sp false zeroS} := by
  rw [BuildingData.special, nodalPts_spheres, union_empty]; rfl

theorem cylData_special_false (p : S2) :
    (B).special ∩ connectedComponent (sp false p) = {sp false zeroS, sp false inftyS} := by
  rw [cylData_special, component_sp]
  ext x
  constructor
  · rintro ⟨(h | ⟨q, -, rfl⟩) | h, q', hq'⟩
    · exact Or.inr h
    · exact absurd (sp_inj.1 hq').1 (by simp)
    · exact Or.inl h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr rfl, _, rfl⟩
    · exact ⟨Or.inl (Or.inl rfl), _, rfl⟩

theorem cylData_special_true (p : S2) :
    (B).special ∩ connectedComponent (sp true p) = sp true '' {zeroS, inftyS, zetaS.symm 1} := by
  rw [cylData_special, component_sp]
  ext x
  constructor
  · rintro ⟨(h | h) | h, q', hq'⟩
    · exact absurd (sp_inj.1 (hq'.trans h)).1 (by simp)
    · exact h
    · exact absurd (sp_inj.1 (hq'.trans h)).1 (by simp)
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Or.inl (Or.inr ⟨q, hq, rfl⟩), q, rfl⟩

/-- Off the two punctures the map is smooth, and `u*ω = 0`. -/
theorem cylData_smooth {x : (spheres Bool).S} (hx : x ∉ (B).punct) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (B).a x ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (B).u x ∧ pullOm H.om (B).u x = 0 := by
  obtain ⟨i, p, rfl⟩ := sp_surj x
  cases i with
  | true =>
    have h1 : (fun q => (B).u (sp true q)) = fun _ => q₀ := rfl
    have hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (B).u (sp true p) := contMDiffAt_sp_iff.2 (by rw [h1]; exact contMDiffAt_const)
    refine ⟨contMDiffAt_sp_iff.2 (contMDiffAt_const (c := (0 : ℝ))), hu, pullOm_eq_zero ?_⟩
    refine (mfderiv_sp (g := fun _ => q₀) (fun _ => rfl) p).trans ?_
    exact mfderiv_const
  | false =>
    rw [cylData_punct] at hx
    have h0 : p ≠ zeroS := fun h => hx (Or.inl (by rw [h]))
    have h1 : p ≠ inftyS := fun h => hx (Or.inr (by rw [h]; rfl))
    have hz : p ∈ zetaS.source := mem_zetaS_source.2 h1
    have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (zetaS : S2 → ℂ) p := holChart_zetaS.smooth p hz
    have hn := zetaS_ne_zero hz h0
    refine ⟨contMDiffAt_sp_iff.2 ?_, contMDiffAt_sp_iff.2 ?_, ?_⟩
    · exact contMDiffAt_cyl hs hn (G := fun q => P.1.T * q.1) (contDiff_const.mul contDiff_fst).contMDiff fun _ _ => rfl
    · exact contMDiffAt_cyl hs hn (G := fun q => coverCurve γ P.1.k q.2)
        ((contMDiff_coverCurve γ _).comp contDiff_snd.contMDiff) fun _ _ => coverCurve_add_one _ _ _
    · have h2 := pullOm_cyl (om := H.om) hs hn (contMDiff_coverCurve γ P.1.k) (coverCurve_add_one γ _)
      have h3 := mfderiv_sp (E := E) (i := false) (f := (B).u) (g := fun q => coverCurve γ P.1.k (cyl (zetaS q)).2) (fun _ => rfl) p
      ext a b
      have h4 := congrArg (fun T : E2 →L[ℝ] E2 →L[ℝ] ℝ => T a b) h2
      rw [pullOm_apply] at h4 ⊢
      rw [h3]
      exact h4

theorem cylData_area (x : (spheres Bool).S) : (B).area x = 0 := by
  have hfin : (B).punct.Finite := by rw [cylData_punct]; exact Set.toFinite _
  have h1 : (B).area x = (spheres Bool).surfaceIntegral fun _ => 0 :=
    surfaceIntegral_congr hfin fun y hy => by
      by_cases hyC : y ∈ connectedComponent x
      · rw [indicator_of_mem hyC, (cylData_smooth P γ q₀ hy).2.2]
      · rw [indicator_of_notMem hyC]
  rw [h1]
  simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral]

theorem cylData_end_pos (hγ : γ ∈ P.1.reps) (k : ℕ) (δ : ℝ) :
    (spheres Bool).HasEnd k δ 1 P.1 (B).a (B).u (sp false zeroS) := by
  refine ⟨_, 0, isPolar_zeta false 0, 0, γ, hγ, memH_cut_zero k δ 0 fun p => ?_, fun f _ => memH_cut_zero k δ 0 fun p => ?_⟩
  · rw [polar_zeta, cylData_a, zetaS_symm_apply, cyl_expPolar_fst]; ring
  · rw [polar_zeta, cylData_u, zetaS_symm_apply,
      per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), one_mul, coverCurve, sub_self]

theorem cylData_end_neg (hγ : γ ∈ P.1.reps) (k : ℕ) (δ : ℝ) :
    (spheres Bool).HasEnd k δ (-1) P.1 (B).a (B).u (sp false inftyS) := by
  refine ⟨_, 0, isPolar_eta false 0, 0, γ, hγ, memH_cut_zero k δ 0 fun p => ?_, fun f _ => memH_cut_zero k δ 0 fun p => ?_⟩
  · rw [polar_eta, cylData_a, zetaS_symm_apply, cyl_expPolar_fst, Prod.fst_neg]; ring
  · rw [polar_eta, cylData_u, zetaS_symm_apply,
      per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve, Prod.snd_neg,
      show (P.1.k : ℝ) * -p.2 = -1 * P.1.k * p.2 by ring, sub_self]

/-- **The first sphere is a trivial cylinder.** -/
theorem isTrivialCyl_cyl (hγ : γ ∈ P.1.reps) (p : S2) : (B).IsTrivialCyl (sp false p) :=
  isTrivialCyl_sphere (N := (spheres Bool).nodes) (W := B) hγ (i := false) ((cylData_posAll P γ q₀).symm.subset rfl) ((cylData_negAll P γ q₀).symm.subset rfl)
    (cylData_special_false P γ q₀) (if_pos (Or.inl rfl)) (if_pos (Or.inr rfl)) (cylData_u P γ q₀) p

theorem not_isTrivialCyl_true (p : S2) : ¬ (B).IsTrivialCyl (sp true p) := by
  rintro ⟨-, z, hz, z', -, -, h, -⟩
  have h1 : z ∈ connectedComponent (sp true p) := (h.symm.subset (mem_insert z {z'})).2
  rw [cylData_posAll] at hz
  rw [component_sp, hz] at h1
  obtain ⟨q, hq⟩ := h1
  exact absurd (sp_inj.1 hq).1 (by simp)

theorem not_isUnstable_true (p : S2) : ¬ (B).IsUnstable (sp true p) := by
  have hne : zeroS ≠ zetaS.symm 1 := fun h => by
    have := congrArg zetaS h; rw [zetaS_zeroS, zetaS_symm_apply] at this; exact zero_ne_one this
  have hne' : inftyS ≠ zetaS.symm 1 := fun h => mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ))) h.symm
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> rw [cylData_special_true] at h
  · rw [ncard_image_of_injective _ (isOpenEmbedding_sp true).injective,
      ncard_eq_three.2 ⟨_, _, _, zeroS_ne_inftyS, hne, hne', rfl⟩] at h
    omega
  · exact (image_nonempty.2 ⟨zeroS, Or.inl rfl⟩).ne_empty h

/-- **The trivial cylinder over `P` together with a constant sphere with three marked points is a stable building** of height
one, for every periodic orbit `P` of every stable Hamiltonian structure. -/
theorem isBuilding_cylData (hγ : γ ∈ P.1.reps) {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : (B).IsBuilding k δ := by
  have hne : sp false zeroS ≠ sp false inftyS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2
  have ho1 : (B).orbit (sp false zeroS) = some P := if_pos (Or.inl rfl)
  have ho2 : (B).orbit (sp false inftyS) = some P := if_pos (Or.inr rfl)
  have hmark : ∀ z, z ∈ (B).mark → ∀ q, z ≠ sp false q := by
    rintro _ ⟨p, -, rfl⟩ q h; exact absurd (sp_inj.1 h).1 (by simp)
  constructor
  case finite_neg => exact finite_singleton _
  case finite_mark => exact (Set.toFinite _).image _
  case finite_pos => exact finite_singleton _
  case neg_mark => exact disjoint_left.2 fun z hz hz' => hmark z hz' _ hz
  case neg_pos => exact disjoint_left.2 fun z hz hz' => hne (Eq.trans (Eq.symm hz') hz)
  case mark_pos => exact disjoint_left.2 fun z hz hz' => hmark z hz _ hz'
  case free_nodal => rw [nodalPts_spheres]; exact disjoint_empty _
  case floor_const => exact IsLocallyConstant.const 0
  case floor_le => exact fun _ => le_rfl
  case floor_node => exact fun _ _ _ => Or.inl rfl
  case floor_neg => exact fun _ _ => rfl
  case floor_pos => exact fun _ _ => rfl
  case orbit_none =>
    intro x
    rw [cylData_punct]
    by_cases h : x = sp false zeroS ∨ x = sp false inftyS
    · have h1 : (B).orbit x = some P := if_pos h
      rw [h1]
      exact ⟨fun h2 => absurd h2 (by simp), fun h2 => absurd h h2⟩
    · have h1 : (B).orbit x = none := if_neg h
      exact ⟨fun _ => h, fun _ => h1⟩
  case orbit_iface => exact fun z z' h => absurd h (cylData_iface P γ q₀ z z')
  case continuousOn_a => exact fun x hx => (cylData_smooth P γ q₀ hx).1.continuousAt.continuousWithinAt
  case continuousOn_u => exact fun x hx => (cylData_smooth P γ q₀ hx).2.1.continuousAt.continuousWithinAt
  case regular =>
    intro x hx _
    have hfin : (B).punct.Finite := by rw [cylData_punct]; exact Set.toFinite _
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ (B).punct := hfin.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (cylData_smooth P γ q₀ hy).1),
      isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (cylData_smooth P γ q₀ hy).2.1)⟩
  case nodal =>
    intro x y h
    have h1 := h.1; rw [nodes_spheres] at h1; exact absurd h1 (notMem_empty _)
  case end_pos =>
    intro z hz P' hP'
    rw [cylData_posAll] at hz
    obtain rfl : z = sp false zeroS := hz
    obtain rfl : P = P' := Option.some.inj (ho1.symm.trans hP')
    exact cylData_end_pos P γ q₀ hγ k _
  case end_neg =>
    intro z hz P' hP'
    rw [cylData_negAll] at hz
    obtain rfl : z = sp false inftyS := hz
    obtain rfl : P = P' := Option.some.inj (ho2.symm.trans hP')
    exact cylData_end_neg P γ q₀ hγ k _
  case angle_iface => exact fun z z' h => absurd h (cylData_iface P γ q₀ z z')
  case angle_empty => exact fun _ _ _ => rfl
  case angle_match => exact fun _ _ v hv => absurd hv (notMem_empty v)
  case area_nonneg => exact fun x => (cylData_area P γ q₀ x).ge
  case stable =>
    intro x h1 h2
    obtain ⟨i, p, rfl⟩ := sp_surj x
    cases i with
    | true => exact absurd h2 (not_isUnstable_true P γ q₀ p)
    | false => exact absurd (isTrivialCyl_cyl P γ q₀ hγ p) h1
  case nontrivial =>
    exact fun i hi => ⟨sp true zeroS, (Nat.le_zero.1 hi).symm, not_isTrivialCyl_true P γ q₀ zeroS⟩

end Data

/-- The building of `isBuilding_cylData`. -/
def cylBuilding (P : orbits H) (γ : EmbeddedLoop E Q) (hγ : γ ∈ P.1.reps) (q₀ : Q) {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) :
    Building H k δ :=
  ⟨spheres Bool, cylData P γ q₀, isBuilding_cylData P γ q₀ hγ hk δ⟩

open Ellipsoid in
/-- **Witness over a closed manifold with a non-degenerate structure**: on `S³`, with the structure of an ellipsoid with irrational
`b`, there are weights as in the theory and a stable building of height one with a trivial cylinder over an orbit with
covering number `2` and a component which is not a trivial cylinder. -/
theorem exists_building_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    CompactSpace S3 ∧ (ellSH hb).IsNondegenerate ∧ ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ)
      (P : orbits (ellSH hb)) (x y : α.dom.S), P.1.k = 2 ∧ α.data.top = 0 ∧ α.data.IsTrivialCyl x ∧
        ¬ α.data.IsTrivialCyl y ∧ (∃ z ∈ α.data.posAll ∩ connectedComponent x, α.data.orbit z = some P) ∧
        ∃ z ∈ α.data.negAll ∩ connectedComponent x, α.data.orbit z = some P := by
  have hn := isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  refine ⟨inferInstance, hn, δ, cylBuilding P γ hγ (γ.1 0) le_rfl _, P, sp false zeroS, sp true zeroS, rfl, rfl,
    isTrivialCyl_cyl P γ _ hγ _, not_isTrivialCyl_true P γ _ _, ⟨sp false zeroS, ⟨?_, mem_connectedComponent⟩, ?_⟩,
    sp false inftyS, ⟨?_, ?_⟩, ?_⟩
  · exact (cylData_posAll P γ _).symm.subset rfl
  · exact if_pos (Or.inl rfl)
  · exact (cylData_negAll P γ _).symm.subset rfl
  · exact (component_sp (I := Bool) false zeroS).symm.subset ⟨_, rfl⟩
  · exact if_pos (Or.inr rfl)

end SFT
