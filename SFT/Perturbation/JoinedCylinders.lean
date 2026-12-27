import SFT.Perturbation.JoinedBuildings
import SFT.Perturbation.InductionCylOrbit
import SFT.Building.FiltrationUnion

/-!
# Holomorphic trivial cylinders are standard

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1 and Lecture 18.

* `NodedSurface.isEmb_of_charts`: an injective map which is the identity in holomorphic coordinates is a holomorphic open embedding.
* `NodedSurface.IsCylCoord.exists_emb`: cylinder coordinates on a component give an embedding of the sphere with the punctures `0`, `∞`.
* **`Building.CylHolomorphic.stdCyl`**: if `(a, u)` is `J̃`-holomorphic on all trivial cylinders, then these are standard. `Building.StdCyl.cylHolomorphic`: the converse. **`Building.stdCyl_iff`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open CylEnd

namespace NodedSurface

variable {X Y : NodedSurface}

/-- **An injective map which is the identity in holomorphic coordinates is a holomorphic open embedding.** -/
theorem isEmb_of_charts {κ : Y.S → X.S} (hi : Injective κ) (h : ∀ y, ∃ (φ : OpenPartialHomeomorph X.S ℂ) (x₀ : X.S) (ψ : OpenPartialHomeomorph Y.S ℂ) (y₀ : Y.S), X.IsHolChart φ x₀ ∧ Y.IsHolChart ψ y₀ ∧ y ∈ ψ.source ∧ ψ y ∈ φ.target ∧
    κ =ᶠ[𝓝 y] fun z => φ.symm (ψ z)) : IsEmb (X := X) (Y := Y) κ := by
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ := fun y => by
    obtain ⟨φ, x₀, ψ, y₀, hφ, hψ, hy, ht, he⟩ := h y
    exact (ContMDiffAt.comp y (g := φ.symm) (f := ψ) (hφ.smooth_symm _ ht) (hψ.smooth y hy)).congr_of_eventuallyEq he
  have hop : IsOpenMap κ := isOpenMap_iff_nhds_le.2 fun y => by
    obtain ⟨φ, x₀, ψ, y₀, hφ, hψ, hy, ht, he⟩ := h y
    rw [map_congr he, he.eq_of_nhds]
    refine le_of_eq ?_
    have h1 : map (fun z => φ.symm (ψ z)) (𝓝 y) = map φ.symm (map ψ (𝓝 y)) := map_map.symm
    rw [h1, ψ.map_nhds_eq hy, φ.symm.map_nhds_eq ht]
  refine ⟨.of_continuous_injective_isOpenMap hsm.continuous hi hop, hsm, fun y => ?_, fun y v => ?_⟩
  · have : Nonempty Y.S := ⟨y⟩
    refine ⟨invFun κ, leftInverse_invFun hi, ?_⟩
    obtain ⟨φ, x₀, ψ, y₀, hφ, hψ, hy, ht, he⟩ := h y
    have h0 : κ y = φ.symm (ψ y) := he.eq_of_nhds
    have h1 : κ y ∈ φ.source := h0 ▸ φ.map_target ht
    have h2 : φ (κ y) = ψ y := by rw [h0, φ.right_inv ht]
    refine (ContMDiffAt.comp (κ y) (g := ψ.symm) (f := φ) (hψ.smooth_symm _ (h2 ▸ ψ.map_source hy)) (hφ.smooth _ h1)).congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ z in 𝓝 y, invFun κ (κ z) = ψ.symm (φ (κ z)) := by
      filter_upwards [he, ψ.open_source.mem_nhds hy, (ψ.continuousAt hy).eventually (φ.open_target.mem_nhds ht)] with z h4 h5 h6
      rw [leftInverse_invFun hi z, h4, φ.right_inv h6, ψ.left_inv h5]
    exact (hop.nhds_le y) h3
  · obtain ⟨φ, x₀, ψ, y₀, hφ, hψ, hy, ht, he⟩ := h y
    have h0 : κ y = φ.symm (ψ y) := he.eq_of_nhds
    have h1 : κ y ∈ φ.source := h0 ▸ φ.map_target ht
    have h4 : (fun z => φ (κ z)) =ᶠ[𝓝 y] ψ := by
      filter_upwards [he, (ψ.continuousAt hy).eventually (φ.open_target.mem_nhds ht)] with z h5 h6
      rw [h5, φ.right_inv h6]
    have h5 : ∀ w, X.dφ φ (κ y) (tm Y X κ y w) = Y.dφ ψ y w := fun w => by
      have h6 := mfderiv_comp y ((hφ.smooth _ h1).mdifferentiableAt (by simp)) ((hsm y).mdifferentiableAt (by simp))
      exact (congrArg (fun L : E2 →L[ℝ] ℂ => L w) (h6.symm.trans h4.mfderiv_eq))
    have hH : HolChart X.j φ := ⟨hφ.smooth, fun z hz => hφ.smooth_symm z hz, fun y hy => (hφ.2.2 y hy).2⟩
    refine hH.dC_injective h1 ?_
    change X.dφ φ (κ y) _ = X.dφ φ (κ y) _
    rw [h5]
    exact ((hψ.2.2 y hy).2 v).trans ((congrArg (Complex.I * ·) (h5 v)).symm.trans ((hφ.2.2 _ h1).2 _).symm)

variable {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- **Cylinder coordinates give an embedding of the sphere.** -/
theorem IsCylCoord.exists_emb (h : X.IsCylCoord z z' φ φ') : ∃ κ : CylEnd.Sp.S → X.S, IsEmb (X := X) (Y := CylEnd.Sp) κ ∧ κ p0 = z ∧ κ pI = z' ∧ ∀ p, κ (pt p) = X.polar φ p := by
  classical
  have m1 : ∀ y : CylEnd.Sp.S, y ∈ zt.source ↔ y ≠ pI := fun y => mem_zt_source.trans (not_congr ⟨fun h => congrArg (sp ()) h, fun h => congrArg Sigma.snd h⟩)
  have m2 : ∀ y : CylEnd.Sp.S, y ∈ et.source ↔ y ≠ p0 := fun y => mem_et_source.trans (not_congr ⟨fun h => congrArg (sp ()) h, fun h => congrArg Sigma.snd h⟩)
  have ht : ∀ w, w ∈ φ.target := fun w => h.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ φ'.target := fun w => h.target' ▸ mem_univ w
  let κ : CylEnd.Sp.S → X.S := fun y => if y = pI then z' else φ.symm (zt y)
  have k1 : ∀ y, y ≠ pI → κ y = φ.symm (zt y) := fun y hy => if_neg hy
  have k2 : ∀ y, y ≠ p0 → κ y = φ'.symm (et y) := fun y hy => by
    by_cases hI : y = pI
    · subst hI
      rw [show κ pI = z' from if_pos rfl, he.2.1, h.symm_zero']
    · obtain ⟨p, rfl⟩ := exists_pt_eq hy hI
      have e1 : zt (pt p) = expPolar p := by rw [← polar_z]; exact zt.right_inv (tz _)
      have e2 : et (pt p) = expPolar (-p) := by rw [← neg_neg p, ← polar_e, neg_neg]; exact et.right_inv (te _)
      rw [k1 _ hI, e1, e2, h.inv _ (expPolar_ne_zero _), expPolar_neg, inv_inv]
  have hs : ∀ y, φ.symm y ≠ z' := fun y hy => by
    have h1 : φ.symm y ∈ φ.source := φ.map_target (h.target ▸ mem_univ y)
    rw [h.source, hy] at h1
    exact h1.2 rfl
  have hinj : Injective κ := fun y y' hyy => by
    by_cases h1 : y = pI <;> by_cases h2 : y' = pI
    · rw [h1, h2]
    · rw [show κ y = z' from if_pos h1, k1 _ h2] at hyy; exact (hs _ hyy.symm).elim
    · rw [show κ y' = z' from if_pos h2, k1 _ h1] at hyy; exact (hs _ hyy).elim
    · rw [k1 _ h1, k1 _ h2] at hyy
      exact zt.injOn ((m1 _).2 h1) ((m1 _).2 h2) (φ.symm.injOn (ht _) (ht _) hyy)
  refine ⟨κ, isEmb_of_charts hinj fun y => ?_, ?_, if_pos rfl, fun p => ?_⟩
  · by_cases hy : y = pI
    · have h0 : y ≠ p0 := fun h' => p0_ne_pI (h'.symm.trans hy)
      refine ⟨φ', z', et, pI, h.neg, he, (m2 _).2 h0, ht' _, ?_⟩
      filter_upwards [et.open_source.mem_nhds ((m2 _).2 h0)] with w hw using k2 w ((m2 _).1 hw)
    · refine ⟨φ, z, zt, p0, h.pos, hz, (m1 _).2 hy, ht _, ?_⟩
      filter_upwards [zt.open_source.mem_nhds ((m1 _).2 hy)] with w hw using k1 w ((m1 _).1 hw)
  · rw [k1 _ p0_ne_pI, hz.2.1, h.symm_zero]
  · rw [k1 _ (pt_ne_pI p), ← polar_z]
    exact congrArg φ.symm (zt.right_inv (tz _))

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **If `(a, u)` is `J̃`-holomorphic on all trivial cylinders, then these are standard.** -/
theorem CylHolomorphic.stdCyl [CompactSpace Q] (h : α.CylHolomorphic) : StdCyl α := fun x hx => by
  have hB := α.isBuilding
  obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := id hx
  have h1 : z ∈ connectedComponent x := (hsp ▸ (Or.inl rfl : z ∈ ({z, z'} : Set _)) : z ∈ α.data.special ∩ connectedComponent x).2
  have h2 : z' ∈ connectedComponent x := (hsp ▸ (Or.inr rfl : z' ∈ ({z, z'} : Set _)) : z' ∈ α.data.special ∩ connectedComponent x).2
  have hcc := connectedComponent_eq h2
  have hp : α.data.IsCylPair z' z := ⟨hz', hz, hcc ▸ h1, (BuildingData.isTrivialCyl_congr hcc).1 hx⟩
  obtain ⟨φ, φ', hc, P, hP, γ, hγ, c, hf⟩ := h.isOrbitCyl z' z hp
  obtain ⟨κ, k1, k2, k3, k4⟩ := hc.exists_emb
  have hs : IsStd α P γ c κ := ⟨k1, k2 ▸ hz, k3 ▸ hz', k2 ▸ hP, k3 ▸ (hp.orbit_eq hB).symm.trans hP, fun p => ?_, fun p => ?_⟩
  · refine ⟨P, γ, hγ, c, κ, hs, ?_⟩
    rw [hs.range_eq p0, k2, ← connectedComponent_eq h1]
    exact mem_connectedComponent
  · rw [k4, (hf p).1, cylA_pt]
  · rw [k4, (hf p).2, cylU_pt, coverCurve]

/-- **Standard trivial cylinders are holomorphic.** -/
theorem StdCyl.cylHolomorphic (h : StdCyl α) : α.CylHolomorphic := fun x hx => by
  by_cases hx0 : x ∈ α.data.punct ∨ x ∈ α.dom.nodalPts
  · rw [crSection, crForm_of_mem (mem_pts_ends.2 hx0)]
  obtain ⟨hx1, hx2⟩ := not_or.1 hx0
  obtain ⟨P, γ, hγ, c, κ, hs, y, rfl⟩ := h x hx
  have hyI : y ≠ pI := fun h => hx1 (h ▸ Or.inr hs.neg)
  have hy0 : y ≠ p0 := fun h => hx1 (h ▸ Or.inl hs.pos)
  obtain ⟨⟨⟩, p, rfl⟩ := sp_surj y
  have hz : p ∈ zetaS.source := mem_zetaS_source.2 fun h => hyI (congrArg (sp ()) h)
  have hz0 : zetaS p ≠ 0 := zetaS_ne_zero hz fun h => hy0 (congrArg (sp ()) h)
  have hB := α.isBuilding
  have ev : ∀ᶠ w in 𝓝 (sp () p : CylEnd.Sp.S), α.data.a (κ w) = cylA P.1 w + c ∧ α.data.u (κ w) = cylU P.1 γ w := by
    filter_upwards [isOpen_ne.mem_nhds hy0, isOpen_ne.mem_nhds hyI] with w h0 hI
    obtain ⟨q, rfl⟩ := exists_pt_eq h0 hI
    exact ⟨hs.a q, hs.u q⟩
  have da := hB.contMDiffAt_a le_rfl hx1 hx2
  have du := hB.contMDiffAt_u le_rfl hx1 hx2
  have hκ := (hs.emb.smooth (sp () p)).mdifferentiableAt (by simp)
  have e1 := mfderiv_comp (sp () p : CylEnd.Sp.S) (da.mdifferentiableAt (by simp)) hκ
  have e2 := mfderiv_comp (sp () p : CylEnd.Sp.S) (du.mdifferentiableAt (by simp)) hκ
  have a1 : cylA P.1 =ᶠ[𝓝 (sp () p : CylEnd.Sp.S)] (fun t : ℝ => t - c) ∘ (α.data.a ∘ κ) := ev.mono fun w h => (sub_eq_of_eq_add h.1).symm
  have a2 : cylU P.1 γ =ᶠ[𝓝 (sp () p : CylEnd.Sp.S)] α.data.u ∘ κ := ev.mono fun w h => h.2.symm
  have b1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (cylA P.1) (sp () p : CylEnd.Sp.S) : E2 →L[ℝ] ℝ) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (α.data.a ∘ κ) (sp () p : CylEnd.Sp.S) := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (α.data.a (κ (sp () p)))).sub_const c).hasMFDerivAt.comp (sp () p : CylEnd.Sp.S) ((da.mdifferentiableAt (by simp)).comp (sp () p : CylEnd.Sp.S) hκ).hasMFDerivAt
    exact ((h1.congr_of_eventuallyEq a1).mfderiv).trans (ContinuousLinearMap.id_comp _)
  have key : ∀ w : E2, CylEnd.Sp.tmap (E := E) (cylA P.1) (cylU P.1 γ) (sp () p) w = α.dom.tmap α.data.a α.data.u (κ (sp () p)) (tm CylEnd.Sp α.dom κ (sp () p) w) := fun w =>
    Prod.ext (congrArg (fun L : E2 →L[ℝ] ℝ => L w) (b1.trans e1)) (congrArg (fun L : E2 →L[ℝ] E => L w) (a2.mfderiv_eq.trans e2))
  have hol : ∀ w : E2, CylEnd.Sp.tmap (E := E) (cylA P.1) (cylU P.1 γ) (sp () p) (CylEnd.Sp.j.J (sp () p) w) = J.Jtilde (cylU P.1 γ (sp () p)) (CylEnd.Sp.tmap (E := E) (cylA P.1) (cylU P.1 γ) (sp () p) w) := fun w => by
    have h1 := mfderiv_sp (I := Unit) (E := ℝ) (i := ()) (f := cylA P.1) (g := fun q => P.1.T * (_root_.SFT.cyl (zetaS q)).1) (fun _ => rfl) p
    have h2 := mfderiv_sp (I := Unit) (E := E) (i := ()) (f := cylU P.1 γ) (g := fun q => coverCurve γ P.1.k (_root_.SFT.cyl (zetaS q)).2) (fun _ => rfl) p
    have h3 : CylEnd.Sp.tmap (E := E) (cylA P.1) (cylU P.1 γ) (sp () p) =
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun q => P.1.T * (_root_.SFT.cyl (zetaS q)).1) p : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun q => coverCurve γ P.1.k (_root_.SFT.cyl (zetaS q)).2) p : E2 →L[ℝ] E) := congrArg₂ ContinuousLinearMap.prod h1 h2
    rw [h3]
    exact isHolomorphic_cylinder J P.2 hγ hz hz0 w
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := hs.emb.tm_surjective (sp () p) v
  have hu : α.data.u (κ (sp () p)) = cylU P.1 γ (sp () p) := (mem_of_mem_nhds (show _ ∈ 𝓝 _ from ev)).2
  have h5 : ∀ v, J.Jtilde (α.data.u (κ (sp () p))) (J.Jtilde (α.data.u (κ (sp () p))) v) = -v := J.toCylJ.sq _
  rw [crSection_apply hx1 hx2, ← hs.emb.holo, ← key, ← key, hol, ← hu, h5, add_neg_cancel, smul_zero]
  rfl

/-- **All trivial cylinders are standard if and only if they are holomorphic.** -/
theorem stdCyl_iff [CompactSpace Q] : StdCyl α ↔ α.CylHolomorphic := ⟨StdCyl.cylHolomorphic, CylHolomorphic.stdCyl⟩

end Building

end SFT
