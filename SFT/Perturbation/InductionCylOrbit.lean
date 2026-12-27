import SFT.Perturbation.InductionForms
import SFT.Building.CylRegularRepBuilding
import SFT.Building.InteriorRegularity
import SFT.Building.DropCylinderChain

/-!
# Holomorphic trivial cylinders of a building are orbit cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1 (trivial cylinders) and Lecture 18; blueprint for the consistent perturbations, D1.10 and D2.3.

* `Building.contMDiffAt_of_holomorphicAt`: a building `(a, u)` which is `J̃`-holomorphic near a point off the special points is smooth there (interior regularity). No condition on the other points, and none on the level of the building.
* **`Building.CylHolomorphic.isOrbitCyl`**: a trivial cylinder on which `(a, u)` is `J̃`-holomorphic is `(T s + c, γ(k t))` in coordinates `e^{-2π(s+it)}` of the sphere with its two punctures. Only the trivial cylinders have to be holomorphic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **Interior regularity**: `(a, u)` is smooth at the points off the special points near which `½ (T ũ + J̃ T ũ j)` vanishes. -/
theorem contMDiffAt_of_holomorphicAt {y : α.dom.S} (hy : y ∉ (α.ends δ).pts) (h : ∀ᶠ z in 𝓝 y, α.crSection δ z = 0) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ α.data.a y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.data.u y := by
  have hB := α.isBuilding
  have hm : α.IsLevel δ 0 := α.isLevel_zero
  have hc : ∀ᶠ z in 𝓝 y, ContinuousAt α.data.a z ∧ ContinuousAt α.data.u z := (EndSystem.eventually_notMem hy).mono hm.isCylMap.cont
  have key : ∀ k : ℕ, ∀ᶠ z in 𝓝 y, α.dom.IsHlocNear (F := ℝ) (3 + k) α.data.a z ∧ α.dom.IsHlocNear (F := E) (3 + k) α.data.u z := fun k => by
    induction k with
    | zero => exact (EndSystem.eventually_notMem hy).mono hm.isCylMap.loc
    | succ k ih =>
      filter_upwards [ih.eventually_nhds, h.eventually_nhds, (EndSystem.eventually_notMem hy).eventually_nhds, hc.eventually_nhds] with z h1 h2 h3 h4
      obtain ⟨φ, x, hφ, hzs, h0⟩ := (α.ends δ).exists_isHolChart_ne h3.self_of_nhds
      refine SFT.isHlocNear_succ (k := 3 + k) (Nat.le_add_right 3 k) J.toCylJ.smooth J.toCylJ.sq hφ hzs h0 h3 h4 h1 ?_
      filter_upwards [h2.eventually_nhds] with w hw c f _
      refine NodedSurface.hloc_congr (hloc_const (0 : ℝ)) (hw.mono fun w' h5 => ?_)
      have h6 : crForm (α.ends δ).pts J.toCylJ.J α.data.a α.data.u w' = 0 := h5
      beta_reduce
      rw [h6, _root_.zero_apply, map_zero]
  exact ⟨contMDiffAt_of_hloc (hc.mono fun _ h => h.1) fun k => ⟨3 + k, by omega, (key k).self_of_nhds.1⟩, contMDiffAt_of_hloc (hc.mono fun _ h => h.2) fun k => ⟨3 + k, by omega, (key k).self_of_nhds.2⟩⟩

/-- `(a, u)` is `J̃`-holomorphic at a point off the special points where `½ (T ũ + J̃ T ũ j)` vanishes. -/
theorem holomorphicAt_of_crSection {y : α.dom.S} (h : α.crSection δ y = 0) (h1 : y ∉ α.data.punct ∪ α.dom.nodalPts) (v : E2) :
    α.dom.tmap α.data.a α.data.u y (α.dom.j.J y v) = J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v) := by
  have h3 := crSection_apply (d := δ) (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h)) v
  rw [h] at h3
  have h4 := (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 h3.symm
  have h5 : ∀ v, J.Jtilde (α.data.u y) (J.Jtilde (α.data.u y) v) = -v := J.toCylJ.sq _
  rw [eq_neg_of_add_eq_zero_left h4, map_neg, h5, neg_neg]

variable [CompactSpace Q]

/-- **A holomorphic trivial cylinder of a building is an orbit cylinder.** -/
theorem isOrbitCyl_of_cylPair {z z' : α.dom.S} (hp : α.data.IsCylPair z' z) (hol : ∀ y ∈ connectedComponent z, α.crSection δ y = 0) : α.data.IsOrbitCyl z z' := by
  have hB := α.isBuilding
  obtain ⟨hz', hz, hzz, ht⟩ := id hp
  have hne : z ≠ z' := hp.ne hB
  have hcc : connectedComponent z' = connectedComponent z := connectedComponent_eq hzz
  have ht' : α.data.IsTrivialCyl z := (BuildingData.isTrivialCyl_congr hcc).1 ht
  obtain ⟨N, 𝓔, h𝓔⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  have h𝓔' := h𝓔.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ)
  generalize (fun q => (EuclideanSpace.equiv (Fin N) ℝ) (𝓔 q)) = Φ at h𝓔'
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J h𝓔'
  -- the special points
  have hsp : ∀ w ∈ connectedComponent z, w ≠ z → w ≠ z' → w ∉ α.data.punct ∪ α.dom.nodalPts := by
    obtain ⟨-, z₁, hz₁, z₂, hz₂, h12, hs, -⟩ := id ht'
    have hw : ∀ w ∈ α.data.special, w ∈ connectedComponent z → w = z₁ ∨ w = z₂ := fun w h1 h2 => hs.subset ⟨h1, h2⟩
    have a1 := hw z (BuildingData.punct_subset_special (Or.inl hz)) mem_connectedComponent
    have a2 := hw z' (BuildingData.punct_subset_special (Or.inr hz')) (hcc ▸ mem_connectedComponent)
    intro w hwc h1 h2 h3
    have a3 := hw w (h3.elim (fun h => BuildingData.punct_subset_special h) Or.inr) hwc
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3
    all_goals first
      | exact h1 (a3.trans a1.symm)
      | exact h2 (a3.trans a2.symm)
      | exact hne (a1.trans a2.symm)
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) (Or.inl hz)
  have hP' : α.data.orbit z' = some P := (hp.orbit_eq hB).symm.trans hP
  -- the coordinates
  obtain ⟨φ, φ', hc⟩ := exists_cylCoord ht'.1 (hcc ▸ mem_connectedComponent) hne
  let w : ℝ × ℝ → α.dom.S := fun p => α.dom.polar φ p
  have hwt : ∀ p, expPolar p ∈ φ.target := fun p => hc.target ▸ mem_univ _
  have hw' : ∀ p, α.dom.polar φ' p = w (-p) := fun p => by
    change φ'.symm (expPolar p) = φ.symm (expPolar (-p))
    rw [hc.inv _ (expPolar_ne_zero p), expPolar_neg]
  have hws : ∀ p, w p ∈ connectedComponent z \ {z'} := fun p => hc.source ▸ φ.map_target (hwt p)
  have hwz : ∀ p, w p ≠ z := fun p h1 => expPolar_ne_zero p (by
    have h2 : φ (w p) = expPolar p := φ.right_inv (hwt p)
    rw [← h2, h1]; exact hc.pos.2.1)
  have hwp : ∀ p, w p ∉ α.data.punct ∪ α.dom.nodalPts := fun p => hsp _ (hws p).1 (hwz p) (hws p).2
  have hsm : ∀ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ α.data.a (w p) ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.data.u (w p) := fun p => by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    refine contMDiffAt_of_holomorphicAt (fun h1 => hwp p ((mem_pts_ends.1 h1).imp id id)) ?_
    filter_upwards [isOpen_connectedComponent.mem_nhds (hws p).1] with y hy using hol y hy
  have hhol : ∀ p v, α.dom.tmap α.data.a α.data.u (w p) (α.dom.j.J (w p) v) = J.Jtilde (α.data.u (w p)) (α.dom.tmap α.data.a α.data.u (w p) v) := fun p v =>
    holomorphicAt_of_crSection (hol _ (hws p).1) (hwp p) v
  -- `u^*ω = 0`
  have hnex : Nonempty α.dom.S := ⟨z⟩
  have hclo : IsClopen (connectedComponent z) := by
    have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
    exact isClopen_connectedComponent
  have harea := om_eq_zero_of_integral (X := α.dom.conn) (om := H.om) H.smooth_om (N := α.data.punct ∪ α.dom.nodalPts) (V := connectedComponent z)
    (hB.finite_punct.union α.dom.finite_nodalPts) hclo (hB.integrable le_rfl (δ.δ 0).pos hnex)
    (fun y _ hy => hB.contMDiffAt_u le_rfl (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))) (fun y hyx hy v => om_nonneg_of_hol (holomorphicAt_of_crSection (hol y hyx) hy v))
    (hB.area_eq_zero_of_isTrivialCyl le_rfl (δ.δ 0).pos ht')
  let ρ : (Fin N → ℝ) → Fin N → ℝ := fun x => (𝒜.A x (1, 0)).2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)
  have hρ' : ∀ q, ρ (Φ q) = tanMap E Φ q (H.reeb q) := fun q => congrArg Prod.snd (𝒜.A_one q)
  have hdu : ∀ p, ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) v = -(α.dom.d α.data.a (w p) (α.dom.j.J (w p) v)) • H.reeb (α.data.u (w p)) := fun p v => by
    have h3 := hhol p v
    rw [J.Jtilde_apply] at h3
    have h4 : α.dom.d α.data.a (w p) (α.dom.j.J (w p) v) = -H.lam (α.data.u (w p)) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) v] := congrArg Prod.fst h3
    have h5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) (α.dom.j.J (w p) v) =
        α.dom.d α.data.a (w p) v • H.reeb (α.data.u (w p)) + J.J (α.data.u (w p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) v) := congrArg Prod.snd h3
    have h6 : pullOm H.om α.data.u (w p) v (α.dom.j.J (w p) v) = 0 := harea _ (hws p).1 (hwp p) v
    have h7 : H.om (α.data.u (w p)) ![(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) (α.dom.j.J (w p) v)] = 0 :=
      (twoL_apply _ _ _).symm.trans ((pullOm_apply _ _).symm.trans h6)
    rw [h5] at h7
    rw [h4, neg_neg]
    exact eq_smul_reeb_of_om J _ h7
  have hJJ : ∀ (y : α.dom.S) (v : E2), α.dom.j.J y (α.dom.j.J y v) = -v := fun y v => EndSystem.EndBundle.J_J v
  have hdV : ∀ p, ∀ v, α.dom.d (fun y => Φ (α.data.u y)) (w p) v = -(α.dom.d α.data.a (w p) (α.dom.j.J (w p) v)) • ρ (Φ (α.data.u (w p))) := fun p v => by
    have h3 := (𝒜.hasMFDerivAt_emb (α.data.u (w p))).comp (w p) ((hsm p).2.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : α.dom.d (fun y => Φ (α.data.u y)) (w p) v = tanMap E Φ (α.data.u (w p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) α.data.u (w p) : E2 →L[ℝ] E) v) := congrArg (fun L : E2 →L[ℝ] Fin N → ℝ => L v) h3.mfderiv
    rw [h4, hdu p, map_smul, hρ']
  have dA := fun p => hc.pos.fderiv_st (hwt p) ((hsm p).1.mdifferentiableAt (by simp))
  have dV := fun p => hc.pos.fderiv_st (hwt p) ((smooth_emb 𝒜 (hsm p).2).mdifferentiableAt (by simp))
  have hcd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : α.dom.S → V}, (∀ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ g (w p)) → ContDiff ℝ ∞ fun p => g (w p) := fun {V _ _ g} hg =>
    contDiff_iff_contDiffAt.2 fun p => (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) (expPolar p) (hg p) (hc.pos.smooth_symm _ (hwt p)))).comp p GWMemoir.General.contDiff_expPolar.contDiffAt
  have sa : ContDiff ℝ ∞ fun p => α.data.a (w p) := hcd fun p => (hsm p).1
  have sv : ContDiff ℝ ∞ fun p => Φ (α.data.u (w p)) := hcd fun p => smooth_emb 𝒜 (hsm p).2
  -- the ends
  have hw0 : 0 < (δ.δ 0).δ (some P) ∧ (δ.δ 0).δ (some P) < 2 * Real.pi := ⟨(δ.δ 0).pos _, (δ.δ 0).lt _⟩
  have hca : ∀ x, ∀ᶠ y in 𝓝[≠] x, ContinuousAt α.data.a y ∧ ContinuousAt α.data.u y := fun x => (hB.eventually_punct x).mono fun y hy => hB.continuousAt hy.1
  obtain ⟨d₁, γ, hγ, t1⟩ := (hB.end_pos z hz P hP).read (Or.inl rfl) (by omega) hw0.1.le hw0.2 ((hca z).mono fun _ h => h.1) ((hca z).mono fun _ h => h.2) hc.pos
  obtain ⟨d₂, γ₂, -, t2⟩ := (hB.end_neg z' hz' P hP').read (Or.inr rfl) (by omega) hw0.1.le hw0.2 ((hca z').mono fun _ h => h.1) ((hca z').mono fun _ h => h.2) hc.neg
  have hbd : ∃ M, ∀ p, |α.data.a (w p) - P.1.T * p.1| ≤ M := by
    have b1 := tendsto_of_end (by omega) hw0.1 t1.a_cls
    have b2 := tendsto_of_end (by omega) hw0.1 t2.a_cls
    have hev : ∀ {f : ℝ × ℝ → ℝ}, Tendsto f (comap Prod.fst atTop) (𝓝 0) → ∃ s, ∀ p : ℝ × ℝ, s ≤ p.1 → |f p| ≤ 1 := fun {f} hf => by
      obtain ⟨t, ht, h4⟩ := mem_comap.1 (hf.eventually (closedBall_mem_nhds (0 : ℝ) one_pos))
      obtain ⟨s, hs⟩ := mem_atTop_sets.1 ht
      exact ⟨s, fun p hp => by simpa using h4 (hs p.1 hp)⟩
    obtain ⟨s₁, hs₁⟩ := hev b1
    obtain ⟨s₂, hs₂⟩ := hev b2
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -s₂) (b := s₁)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn (f := fun p => α.data.a (w p) - P.1.T * p.1)
      (sa.continuous.sub (continuous_const.mul continuous_fst)).continuousOn
    refine ⟨max M (max (1 + |d₁|) (1 + |d₂|)), fun p => ?_⟩
    rcases le_total s₁ p.1 with h4 | h4
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have h5 := hs₁ p h4
      have h6 : α.data.a (w p) - P.1.T * p.1 = (α.data.a (w p) - (1 * P.1.T * p.1 + d₁)) + d₁ := by ring
      rw [h6]; exact (abs_add_le _ _).trans (by linarith)
    rcases le_total s₂ (-p.1) with h5 | h5
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      have h6 := hs₂ (-p) h5
      rw [hw', neg_neg] at h6
      have h7 : α.data.a (w p) - P.1.T * p.1 = (α.data.a (w p) - (-1 * P.1.T * (-p).1 + d₂)) + d₂ := by rw [Prod.fst_neg]; ring
      rw [h7]; exact (abs_add_le _ _).trans (by linarith)
    · refine le_trans ?_ (le_max_left _ _)
      have h6 : w (p.1, Int.fract p.2) = w p := by
        have hpp : Function.Periodic (fun t => α.dom.polar φ (p.1, t)) 1 := fun t => α.dom.polar_add_one _ p.1 t
        have := hpp.sub_int_mul_eq (x := p.2) ⌊p.2⌋
        rwa [mul_one] at this
      have h7 := hM (p.1, Int.fract p.2) ⟨⟨by linarith, h4⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rwa [h6] at h7
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨⟨c₀, hc₀⟩, hv⟩ := flat_cylinder (ρ := ρ) (T := P.1.T) sa sv hρ (fun p => by rw [(dV p).1, (dA p).2, hdV p]) (fun p => by rw [(dV p).2, (dA p).1, hdV p, hJJ, map_neg, neg_neg])
    (fun p => by
      rw [hρ']
      intro h3
      have h4 := 𝒜.injective_tan _ (h3.trans (map_zero _).symm)
      have h5 := H.lam_reeb (α.data.u (w p))
      rw [h4] at h5
      have h6 := H.lam_smul (α.data.u (w p)) 0 0
      rw [zero_smul, zero_mul] at h6
      rw [h6] at h5; exact zero_ne_one h5) hM
  refine ⟨φ, φ', hc, P, hP, γ, hγ, c₀, fun ⟨s, t⟩ => ⟨hc₀ _, 𝒜.emb.injective ?_⟩⟩
  have h3 := (𝒜.emb.contMDiff.continuous.tendsto _).comp (t1.tendsto_u le_rfl t)
  have h4 : (Φ ∘ fun s => α.data.u (α.dom.polar φ (s, t))) = fun _ => Φ (α.data.u (w (s, t))) := funext fun s' => hv s' s t
  rw [h4] at h3
  refine (tendsto_nhds_unique tendsto_const_nhds h3).trans (congrArg Φ ?_)
  exact congrArg (fun r : ℝ => γ.1 (r : AddCircle (1 : ℝ))) (by rw [one_mul])

/-- **The trivial cylinders of a building are orbit cylinders, if they are holomorphic.** No condition on the other components, and none on the level of the building. -/
theorem CylHolomorphic.isOrbitCyl (h : α.CylHolomorphic) (z z' : α.dom.S) (hp : α.data.IsCylPair z z') : α.data.IsOrbitCyl z' z := by
  have hcc : connectedComponent z = connectedComponent z' := connectedComponent_eq hp.2.2.1
  exact isOrbitCyl_of_cylPair hp fun y hy => h y ((BuildingData.isTrivialCyl_congr (hcc.trans (connectedComponent_eq hy))).1 hp.2.2.2)

end Building

end SFT
