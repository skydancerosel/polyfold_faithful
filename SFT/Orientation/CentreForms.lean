import SFT.Orientation.CentreRelated
import SFT.Orientation.CentreMor
import SFT.Building.FilledFredholmCentre
import SFT.Perturbation.ProductPositionCylVarSection

/-!
# The map of the fibres in the coordinates of the operators

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 18.4.

* `ext_of_anti`: two linear maps with values in a fibre which are anti-linear at `y` and have the same value on `∂_s` are equal.
* **`value_centre`**: at the centre `p₀` the map `A(p₀)` of the fibres is the map of the forms `ω` along the building to the forms in the coordinates of the embedding: `(A(p₀) ξ)(y) v = T(id × Φ)(ω([y]) (Tπ v))`, `ω` the form of `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-- **Anti-linear maps at one point** are determined by the value on `∂_s`. -/
theorem ext_of_anti {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : W.EndBundle F) {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hd : W.IsDisk φ x) {z : ℝ × ℝ} (hz : 0 ≤ z.1)
    {g g' : E2 →L[ℝ] F} (h1 : ∀ v, g (X.j.J (X.polar φ z) v) = -B.K (X.polar φ z) (g v)) (h2 : ∀ v, g' (X.j.J (X.polar φ z) v) = -B.K (X.polar φ z) (g' v)) (h : g (X.ds φ (X.polar φ z)) = g' (X.ds φ (X.polar φ z))) : g = g' := by
  classical
  set y := X.polar φ z with hy
  have key : ∀ g : E2 →L[ℝ] F, (∀ v, g (X.j.J y v) = -B.K y (g v)) → B.IsForm fun w => if w = y then g else 0 := fun g hg => by
    refine ⟨fun w _ v => ?_, fun w hw => ?_⟩
    · by_cases e : w = y
      · subst e; simp only [if_true]; exact hg v
      · simp only [if_neg e, _root_.zero_apply, map_zero, neg_zero]
    · refine if_neg fun e => hd.polar_notMem hz ?_
      rw [← hy, ← e]; exact hw
  have h3 := form_ext_ds (key g h1) (key g' h2) hd hz (by rw [← hy]; simpa using h)
  rw [← hy] at h3
  simpa using h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Value

attribute [-instance] fintypePr

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

theorem mid_centre (X : ChartData δ) (y : X.Srf.S) (hy : y ∉ (endSystem δ X.hB).pts) : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar X.center.1) :=
  IsLow.mid (p := X.center) hy fun i _ _ _ h => absurd (BuildingFamily.glPar_zero X.v₀ i.1) h

/-- The map of the glued building at the centre. -/
theorem u_centre (X : ChartData δ) {y : X.Srf.S} (hy : y ∉ X.B.punct) : (glued X.center X.center_mem).data.u (ChartData.pr X.center y) = X.B.u y := by
  obtain ⟨Φ, hΦ⟩ := X.exists_isoCenter
  rw [← hΦ y]; exact Φ.comm_u y hy

/-- **The values of `A(p₀)`** at the centre: the form `ω` of an element of the fibre, in the coordinates of the embedding. -/
theorem value_centre (Fc : FibreChange C) (D : X.CRData) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    evM 𝒜 h y (Fc.A X.center k.1) v =
      (((D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)).1,
        tanMap E (emC X.L) (X.B.u y) ((D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)).2) := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hym := mid_centre X y hy
  have hyk := mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom X.center_mem) hym
  have hp : X.center ∈ X.O ∩ Fc.𝒱 := ⟨X.center_mem, mem_of_mem_nhds Fc.nhds⟩
  have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => X.𝓕.𝔅.isDisk X.hB hx
  -- the form `om`
  set om := D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k with hom
  let D₀ : E2 →L[ℝ] E2 := MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y
  have hu := u_centre X hyp
  have hw : wC X X.center y = emC X.L (X.B.u y) := by
    rw [← hu]; exact (congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO X.center) (wAt_mem X.center_mem y hy hyk))).symm
  let g : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) := ((ContinuousLinearMap.fst ℝ ℝ E).prod ((tanMap E (emC X.L) (X.B.u y)).comp (ContinuousLinearMap.snd ℝ ℝ E))).comp ((om.1 (ChartData.pr X.center y)).comp D₀)
  have hg : ∀ v, g v = Fredholm.Ambient.tv (emC X.L) (X.B.u y) (om.1 (ChartData.pr X.center y) (D₀ v)).1 (om.1 (ChartData.pr X.center y) (D₀ v)).2 := fun v => rfl
  have hPg : ∀ v, 𝒜.aP (emC X.L (X.B.u y)) (g v) = g v := fun v => 𝒜.aP_tv _ _
  have hBA : Fc.B X.center (Fc.A X.center k.1) = k.1 := Fc.B_A_fib D hp ((SetLike.ext_iff.1 (ScBanach.levelSub_zero (E := X.Fm) _) k.1).1 k.2)
  -- the values for which `B(p₀)` is given
  have key : ∀ v, (Fc.χ y = 0 ∨ ∃ x ∈ (endSystem δ X.hB).pts, ∃ z : ℝ × ℝ, 1 ≤ z.1 ∧ y = X.Srf.polar (X.𝓕.𝔅.chart x) z ∧ v = X.Srf.ds (X.𝓕.𝔅.chart x) y) → evM 𝒜 h y (Fc.A X.center k.1) v = g v := fun v hv => by
    have h1 : crdL X.N (evF 0 y (Fc.B X.center (Fc.A X.center k.1)) v) = upC 𝒜.aP 𝒜.aK (wC X X.center y) (fibG C (wC X X.center y) (emC X.L (X.B.u y)) (Fc.χ y) (evM 𝒜 h y (Fc.A X.center k.1) v)) := by
      rcases hv with h0 | ⟨x, hx', z, hz, e, hv⟩
      · rw [h0]; exact Fc.B_core X.center hp _ y hy hyk h0 _
      · rw [hv]; exact Fc.B_disc X.center hp _ x hx' z hz y e hyk
    have h2 : fibG C (emC X.L (X.B.u y)) (emC X.L (X.B.u y)) (Fc.χ y) = 1 := fibM_diag (fibLaw_ambient 𝒜 _) fun j hj => chM_diag C (Fc.mem_K y hy j hj)
    have h3 := D.fibreEquiv_apply ⟨X.center, X.center_mem⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k hym v
    have h4 : evF 0 y k.1 v = embC X.L.emb J.Jtilde (X.B.u y) (om.1 (ChartData.pr X.center y) (D₀ v)) := by
      rw [← hu]; refine Eq.trans ?_ h3.symm
      exact congrArg (evF 0 y k.1) (SFT.Perturbation.Change.chP_center y v).symm
    rw [hBA, h4, hw, h2, crdL_embC hφ 𝒜] at h1
    have h5 := (Prod.mk.inj h1).1
    exact (((mapBundle 𝒜 h).ev_mem_forms (Fc.A X.center k.1)).1.proj hy v).symm.trans (h5.symm.trans (hPg v))
  suffices h0 : evM 𝒜 h y (Fc.A X.center k.1) = g from congrArg (fun L : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => L v) h0
  rcases polar_or hd hy with h1 | ⟨x, hx, z, hz, rfl⟩
  · exact ContinuousLinearMap.ext fun v => key v (Or.inl (Fc.cut.core y hy h1))
  · refine ext_of_anti (mapBundle 𝒜 h) (hd x hx) (by linarith) (((mapBundle 𝒜 h).ev_mem_forms (Fc.A X.center k.1)).1.anti _ hy) (fun v => ?_) (key _ (Or.inr ⟨x, hx, z, hz, rfl, rfl⟩))
    have hyd := below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom X.center_mem) ▸ Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom X.center_mem)) hym
    obtain ⟨n1, n2⟩ := proj_notMem (β := X.β) X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO X.center) (mem_hatDom X.center_mem) (D.good X.center X.center_mem) (isBuilding X.center_mem) hy hym
    have e1 : D₀ (X.Srf.j.J (X.Srf.polar (X.𝓕.𝔅.chart x) z) v) = (glued X.center X.center_mem).dom.j.J (ChartData.pr X.center (X.Srf.polar (X.𝓕.𝔅.chart x) z)) (D₀ v) := by
      rw [← SFT.Perturbation.Change.jP_center]
      exact MultiDisks.D_J (X.𝓕.agrees_parO X.center) hyd v
    have e2 := om.2.1.anti (ChartData.pr X.center (X.Srf.polar (X.𝓕.𝔅.chart x) z)) (fun h1 => (Building.mem_pts_ends.1 h1).elim n1 n2) (D₀ v)
    rw [hu] at e2
    change g _ = -𝒜.aK (emC X.L (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart x) z))) (g v)
    rw [hg, hg, e1, e2, 𝒜.aK_of (𝒜.aP_tv _ _), 𝒜.A_tv]
    exact Prod.ext rfl (map_neg (tanMap E (emC X.L) (X.B.u (X.Srf.polar (X.𝓕.𝔅.chart x) z))) _)

/-- The derivative of the projection at the centre. -/
theorem D_centre (X : ChartData δ) {F : Building.Iso (bld X.hB) (glued X.center X.center_mem)} (hF : ∀ y, F.φ.φ y = ChartData.pr X.center y) (y : X.Srf.S) : F.φ.D y = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y := by
  have h1 : (F.φ.φ : X.Srf.S → _) = ChartData.pr X.center := funext hF
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F.φ.φ : X.Srf.S → _) y = _
  rw [h1]; rfl

variable {X' : ChartData δ}

theorem pr_isoAt (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) (y : X.Srf.S) : ChartData.pr X'.center ((isoAt Φ₀).φ.φ y) = Φ₀.φ.φ (ChartData.pr X.center y) :=
  ((isoAt_eq_iff Φ₀).1 rfl).symm

/-- The derivatives of the projections at the centres and of the isomorphism. -/
theorem D_isoAt (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) (y : X.Srf.S) (v : E2) :
    MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar X'.center.1) (X'.𝓕.agrees_parO X'.center) ((isoAt Φ₀).φ.φ y) ((isoAt Φ₀).φ.D y v) = Φ₀.φ.D (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v) := by
  have hF := X.exists_isoCenter.choose_spec
  have hF' := X'.exists_isoCenter.choose_spec
  set F := X.exists_isoCenter.choose with hFd
  set F' := X'.exists_isoCenter.choose with hFd'
  have h1 : (isoAt Φ₀).φ = F.φ.trans (Φ₀.φ.trans F'.φ.symm) := rfl
  have h2 : (isoAt Φ₀).φ.trans F'.φ = F.φ.trans Φ₀.φ := by
    rw [h1]; exact NodedSurface.Iso.ext fun z => F'.φ.φ_symm_apply _
  have h3 := NodedSurface.Iso.D_trans (isoAt Φ₀).φ F'.φ y
  rw [h2, NodedSurface.Iso.D_trans, hF y, D_centre X hF, D_centre X' hF'] at h3
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h3).symm

/-- **The map of the fibres of an isomorphism of the centres** in the coordinates of the two embeddings: if the form of `k'` is `Φ₀ · (the form of k)`, then `(A'(p₀') k')(e(y)) (Te v) = g_y ((A(p₀) k)(y) v)`. -/
theorem value_act [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)] {𝒜' : Ambient J (emC X'.L)} {h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u} {C' : SecCoord X' 𝒜' h'} (Fc : FibreChange C) (Fc' : FibreChange C') (D : X.CRData) (D' : X'.CRData)
    (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (k' : X'.Fm.levelSub (D'.model.fib ⟨X'.center, X'.center_mem⟩) 0)
    (hk : D'.fibreEquiv₀ ⟨X'.center, X'.center_mem⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k)) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (v : E2) :
    evM 𝒜' h' ((isoAt Φ₀).φ.φ y) (Fc'.A X'.center k'.1) ((isoAt Φ₀).φ.D y v) = tanG (isoAt Φ₀).φ 𝒜 𝒜' X'.B.u y (evM 𝒜 h y (Fc.A X.center k.1) v) := by
  have hy' : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hu : X.B.u y = X'.B.u ((isoAt Φ₀).φ.φ y) := ((isoAt Φ₀).comm_u y hy').symm
  have h1 := Building.Iso.act_apply_φ (d := δ) (m := 0) Φ₀ (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k) (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)
  have h2 := value_centre (𝒜 := 𝒜') (h := h') Fc' D' k' (fun h1 => hy (((compatOn_iso (isoAt Φ₀)).pts y).2 h1)) ((isoAt Φ₀).φ.D y v)
  rw [hk, D_isoAt, pr_isoAt] at h2
  refine h2.trans ((congrArg (fun w : ℝ × E => ((w.1, tanMap E (emC X'.L) (X'.B.u ((isoAt Φ₀).φ.φ y)) w.2) : ℝ × (Fin X'.N → ℝ))) h1).trans ?_)
  rw [value_centre Fc D k hy, hu, tanG_apply']

end Value

end SFT
