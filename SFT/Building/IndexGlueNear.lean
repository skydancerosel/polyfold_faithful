import SFT.Building.IndexGlueIndex
import SFT.Building.BuildingConvergeParams

/-!
# The index in the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, Lectures 8 and 10; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7.

* `Building.Iso.isLevel_near`: isomorphisms preserve the classes.
* `Building.Iso.c1_eq`, **`Building.Iso.index_sub_low_eq`**: isomorphic buildings have the same `c₁` and the same number `ind - 2 #interfaces`.
* **`Building.eventually_index`**: this number is locally constant on the space of buildings, at the buildings of all classes.
* **`Building.eventually_index_floors`**: a building without interfaces, in particular of height one (`low_eq_empty`), near `α` has the index `∑ ind(floors of α) - 2 #interfaces(α)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT

open BuildingDisks SmallDiskStructure Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

/-- **Isomorphisms preserve the classes.** -/
theorem Iso.isLevel_near (f : Iso α β) {m : ℕ} (hl : α.IsLevel δ m) : β.IsLevel δ m := by
  have h1 := BuildingData.IsBuilding.pull f.symm.φ hl (by omega) (δ.δ m).pos
  exact h1.congr (fun o => ((δ.δ m).pos o).le) f.symm.rel.symm (funext fun x => (f.symm.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x).symm) f.symm.top.symm

theorem Iso.iface_iff (f : Iso α β) (x y : α.dom.S) : β.data.IsIface (f.φ.φ x) (f.φ.φ y) ↔ α.data.IsIface x y := by
  have h1 := f.rel.isIface
  have h2 := BuildingData.isIface_pull (B := β.data) f.φ x y
  rw [h1] at h2; exact h2.symm

theorem Iso.posAll_iff (f : Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.data.posAll ↔ x ∈ α.data.posAll := by
  have h1 := f.rel.posAll
  rw [BuildingData.posAll_pull] at h1
  exact Set.ext_iff.1 h1 x

theorem Iso.negAll_iff (f : Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.data.negAll ↔ x ∈ α.data.negAll := by
  have h1 := f.rel.negAll
  rw [BuildingData.negAll_pull] at h1
  exact Set.ext_iff.1 h1 x

theorem Iso.nodal_iff (f : Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.dom.nodalPts ↔ x ∈ α.dom.nodalPts := Set.ext_iff.1 f.φ.preimage_nodalPts x

variable {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} {𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u} {𝒪' : OrbitData (β.ends δ) J β.data.a β.data.u}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-- **Isomorphic buildings have the same `c₁`**, for the same trivializations of the orbits. -/
theorem Iso.c1_eq [CompactSpace Q] [Nonempty α.dom.S] [Nonempty β.dom.S] (f : Iso α β) {γ : orbits H → EmbeddedLoop E Q} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1)
    (hl : ∀ m, α.IsLevel δ m) (hl' : ∀ m, β.IsLevel δ m) (h : HasTriv ψ 𝒪) (h' : HasTriv ψ 𝒪') : 𝒪.c1 𝒜 (isSmoothCylMap hl) = 𝒪'.c1 𝒜 (isSmoothCylMap hl') := by
  classical
  choose χ hχ using fun y : β.dom.S => β.dom.exists_isHolChart y
  obtain ⟨𝒪₁, ϑ, h1, h2⟩ := exists_orbitData_chart hl hψ (fun x => f.φ.chart (χ (f.φ.φ x.1))) (fun x => (hχ _).comp_iso f.φ)
  obtain ⟨𝒪₂, ϑ', k1, k2⟩ := exists_orbitData_chart hl' hψ (fun y => χ y.1) (fun y => hχ _)
  rw [h.c1_eq 𝒜 h2 hl, h'.c1_eq 𝒜 k2 hl']
  obtain ⟨ε, hε, key⟩ := exists_c1_glue 𝒜 𝒪₁ (isSmoothCylMap hl)
  have hpts : ∀ y, y ∈ (α.ends δ).pts ↔ y ∈ α.data.punct ∨ y ∈ α.dom.nodalPts := fun y => mem_pts_ends
  have hpts' : ∀ y, y ∈ (β.ends δ).pts ↔ y ∈ β.data.punct ∨ y ∈ β.dom.nodalPts := fun y => mem_pts_ends
  have hP : ∀ y, f.φ.φ y ∈ (β.ends δ).pts ↔ y ∈ (α.ends δ).pts := fun y => by rw [hpts, hpts', f.punct_iff, f.nodal_iff]
  obtain ⟨Z, hZ, hZ2, hZ3⟩ : ∃ Z : Set α.dom.S, Z.Finite ∧ (∀ z ∈ Z, z ∉ (α.ends δ).pts) ∧ ∀ z, ∃ w ∈ Z, z ∈ connectedComponent w := by
    have h3 : ∀ C : ConnectedComponents α.dom.S, ∃ w : α.dom.S, (w : ConnectedComponents α.dom.S) = C ∧ w ∉ (α.ends δ).pts := fun C => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart x
      have h4 : ∀ᶠ y in 𝓝[≠] x, y ∈ connectedComponent x := nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := α.ends δ) x).and h4)
      exact ⟨_, ConnectedComponents.coe_eq_coe'.2 (connectedComponent_eq (hs (s, 0) le_rfl).2.2 ▸ mem_connectedComponent), (hs (s, 0) le_rfl).2.1⟩
    choose w hw hw' using h3
    exact ⟨range w, finite_range w, by rintro _ ⟨C, rfl⟩; exact hw' C, fun z => ⟨_, ⟨(z : ConnectedComponents α.dom.S), rfl⟩, ConnectedComponents.coe_eq_coe'.1 (hw _).symm⟩⟩
  have hd : Disjoint Z (α.ends δ).pts := Set.disjoint_left.2 hZ2
  have hd' : Disjoint (f.φ.φ '' Z) (β.ends δ).pts := Set.disjoint_left.2 fun y hy hy' => by
    obtain ⟨z, hz, rfl⟩ := hy; exact hZ2 z hz ((hP z).1 hy')
  have hP' : ∀ y, f.φ.φ y ∈ ((β.ends δ).addP (hZ.image f.φ.φ) hd').pts ↔ y ∈ ((α.ends δ).addP hZ hd).pts := fun y => by
    rw [mem_addP, mem_addP, hP, f.φ.injective.mem_set_image]
  let ϑt : α.dom.S → ℝ := fun z => if h : z ∈ (α.ends δ).Γ then ϑ ⟨z, h⟩ else 0
  let 𝒩 : GlueGeom α.dom β.dom ((α.ends δ).addP hZ hd).pts ((β.ends δ).addP (hZ.image f.φ.φ) hd').pts :=
    { pr := f.φ.φ
      N := ∅
      sub := by simp
      φ := fun z => rotChart (ϑt z) (f.φ.chart (χ (f.φ.φ z)))
      hol := fun z _ => isHolChart_rotChart ((hχ _).comp_iso f.φ) _
      S₀ := 0
      m := 0
      hm := by simp
      target := by simp
      sep := by simp
      disj := by simp
      smooth_core := fun y hy _ => ⟨f.φ.φ.contMDiff.contMDiffAt, fun h => hy ((hP' y).1 h)⟩
      smooth_neck := by simp
      τ := id
      θ := 0
      τ_mem := by simp
      τ_τ := by simp
      τ_ne := by simp
      m_τ := by simp
      neck := by simp }
  have hN : ∀ z, z ∉ 𝒩.N := fun z => Finset.notMem_empty z
  have MG : MapGlue hZ hd (hZ.image f.φ.φ) hd' 𝒪₁ 𝒪₂ 𝒩 := by
    refine ⟨fun x => ?_, by simp [𝒩], fun z hz => absurd hz (hN z), fun z hz => absurd hz (hN z), fun x _ hx => absurd hx (hN _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1 x]; simp only [𝒩, ϑt]; rw [dif_pos x.2]
    · refine ⟨fun x hx => (f.punct_iff x).2 hx.1, f.φ.injective.injOn, fun y hy => ?_⟩
      obtain ⟨x, rfl⟩ := f.φ.surjective y
      exact ⟨x, ⟨(f.punct_iff x).1 hy, hN x⟩, rfl⟩
    · exact ⟨mapsTo_image _ _, f.φ.injective.injOn, surjOn_image _ _⟩
    · exact fun z hz h' _ => ⟨(hP z).2 hz, fun h => h' ((f.punct_iff z).1 h), f.φ.φ.continuous.continuousAt⟩
    · rintro x ⟨_, hx'⟩ - rfl
      obtain ⟨R, hR⟩ := α.isBuilding.exists_orbit x.2
      have hR' : β.data.orbit (f.φ.φ x.1) = some R := (f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1).trans hR
      have a1 := h2 x R hR
      have a2 := k2 ⟨f.φ.φ x.1, hx'⟩ R hR'
      refine ⟨⟨a2.1.trans a1.1.symm, a2.2.trans a1.2.symm, ?_⟩, ϑt x.1 - ϑ' ⟨f.φ.φ x.1, hx'⟩, 0, fun s _ => ?_⟩
      · rcases x.2 with h | h
        · rw [eps_pos 𝒪₁ x h, eps_pos 𝒪₂ _ ((f.posAll_iff x.1).2 h)]
        · rw [eps_neg 𝒪₁ x h, eps_neg 𝒪₂ _ ((f.negAll_iff x.1).2 h)]
      · have r1 : f.φ.φ (α.dom.polar (rotChart (ϑt x.1) (f.φ.chart (χ (f.φ.φ x.1)))) s) = β.dom.polar (χ (f.φ.φ x.1)) (s.1, s.2 + ϑt x.1) := by
          rw [polar_rotChart, NodedSurface.Iso.φ_polar]
        have r2 : β.dom.polar (𝒪₂.φ ⟨f.φ.φ x.1, hx'⟩) (s.1, s.2 + (ϑt x.1 - ϑ' ⟨f.φ.φ x.1, hx'⟩)) = β.dom.polar (χ (f.φ.φ x.1)) (s.1, s.2 + ϑt x.1) := by
          rw [k1, polar_rotChart]; congr 2; ring
        exact r1.trans r2.symm
    · intro z hz
      have hc : α.dom.IsHolChart (rotChart (ϑt z) (f.φ.chart (χ (f.φ.φ z)))) z := isHolChart_rotChart ((hχ _).comp_iso f.φ) _
      have hz0 : ϑt z = 0 := dif_neg fun h => hZ2 z hz (Or.inl h)
      have hc' : α.dom.IsHolChart (f.φ.chart (χ (f.φ.φ z))) z := (hχ _).comp_iso f.φ
      have e1 : ∀ p, α.dom.polar (rotChart (ϑt z) (f.φ.chart (χ (f.φ.φ z)))) p = α.dom.polar (f.φ.chart (χ (f.φ.φ z))) p := fun p => by rw [polar_rotChart, hz0, add_zero]
      have h0t : (0 : ℂ) ∈ (f.φ.chart (χ (f.φ.φ z))).target := by have := hc'.2.1; rw [← this]; exact (f.φ.chart (χ (f.φ.φ z))).map_source hc'.1
      have hA : HasFDerivAt (fun w => χ (f.φ.φ z) (f.φ.φ ((f.φ.chart (χ (f.φ.φ z))).symm w))) (ContinuousLinearMap.id ℝ ℂ) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).congr_of_eventuallyEq (by
          filter_upwards [(f.φ.chart (χ (f.φ.φ z))).open_target.mem_nhds h0t] with w hw using (f.φ.chart (χ (f.φ.φ z))).right_inv hw)
      obtain ⟨φ', b0, s₀, hh, b1, b2, b3, b4, b5, b6⟩ := exists_homotopy_charts ((β.ends δ).addP (hZ.image f.φ.φ) hd').finite_pts hc' (hχ (f.φ.φ z)) (.of_forall fun y => f.φ.φ.continuous.continuousAt) hA (by simp)
      exact ⟨φ', b0, s₀, hh, b1, b2, b3, fun p hp => (b4 p hp).trans (congrArg f.φ.φ (e1 p).symm), b5, b6⟩
    · intro z
      obtain ⟨w, hw, hw'⟩ := hZ3 z
      exact ⟨w, Or.inr hw, hw'⟩
    · intro y
      obtain ⟨x, rfl⟩ := f.φ.surjective y
      obtain ⟨w, hw, hw'⟩ := hZ3 x
      exact ⟨_, Or.inr ⟨w, hw, rfl⟩, f.φ.φ.continuous.image_connectedComponent_subset w ⟨x, hw', rfl⟩⟩
  refine key 𝒪₂ (isSmoothCylMap hl') hZ hd _ hd' 𝒩 MG fun y hy => ?_
  have e1 : 𝒩.prT y = f.φ.φ y := GlueGeom.prT_off (𝒩 := 𝒩) fun z hz => absurd hz (hN z)
  rw [e1, f.comm_u y fun h => hy ((mem_addP hZ hd).2 (Or.inl ((hpts y).2 (Or.inl h)))), sub_self, norm_zero]
  exact hε.le

theorem Iso.ncard_low (f : Iso α β) : (low α).ncard = (low β).ncard := by
  have h1 : low β = f.φ.φ '' low α := by
    ext y
    obtain ⟨x, rfl⟩ := f.φ.surjective y
    rw [f.φ.injective.mem_set_image]
    refine ⟨fun ⟨y', hy'⟩ => ?_, fun ⟨x', hx'⟩ => ⟨_, (f.iface_iff _ _).2 hx'⟩⟩
    obtain ⟨x', rfl⟩ := f.φ.surjective y'
    exact ⟨x', (f.iface_iff _ _).1 hy'⟩
  rw [h1, f.φ.injective.injOn.ncard_image]

/-- **Isomorphic buildings have the same number `ind - 2 #interfaces`.** -/
theorem Iso.index_sub_low_eq [CompactSpace Q] [Nonempty α.dom.S] [Nonempty β.dom.S] [Fintype (α.ends δ).Γ] [Fintype (β.ends δ).Γ] (f : Iso α β) (hl : ∀ m, α.IsLevel δ m) (hl' : ∀ m, β.IsLevel δ m)
    (D : PunctChoice (α.ends δ) J α.data.a α.data.u) (D' : PunctChoice (β.ends δ) J β.data.a β.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard =
      fredholmIndex ((D'.fields 𝒜 (isSmoothCylMap hl')).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low β).ncard := by
  obtain ⟨γ, ψ, hψ⟩ := exists_trivs J
  choose χ hχ using fun y : β.dom.S => β.dom.exists_isHolChart y
  choose χ' hχ' using fun y : α.dom.S => α.dom.exists_isHolChart y
  obtain ⟨𝒪, -, -, h⟩ := exists_orbitData_chart hl hψ (fun x => χ' x.1) (fun x => hχ' _)
  obtain ⟨𝒪', -, -, h'⟩ := exists_orbitData_chart hl' hψ (fun x => χ x.1) (fun x => hχ _)
  exact Building.index_sub_low_eq 𝒜 hl hl' h h' f.φ.φ (f.pos ▸ f.φ.injective.injOn.bijOn_image) (f.neg ▸ f.φ.injective.injOn.bijOn_image) (fun x _ => f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x)
    (NodedSurface.nodalEuler_iso f.φ isClopen_univ) (f.c1_eq 𝒜 hψ hl hl' h h') D D' hℓ m

/-- **The number `ind - 2 #interfaces` is locally constant on the space of buildings**: let `α` be a building of all classes. For all buildings `β` of all classes in a neighbourhood of `α`, of any height,
`ind β - 2 #interfaces(β) = ind α - 2 #interfaces(α)`. -/
theorem eventually_index [CompactSpace Q] [Nonempty α.dom.S] [Fintype (α.ends δ).Γ] (hl : ∀ m, α.IsLevel δ m) (D : PunctChoice (α.ends δ) J α.data.a α.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∀ᶠ c in @nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ α), ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = c →
      ∀ (hl' : ∀ m, β.IsLevel δ m) (_ : Nonempty β.dom.S) (_ : Fintype (β.ends δ).Γ) (D' : PunctChoice (β.ends δ) J β.data.a β.data.u),
      fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard =
        fredholmIndex ((D'.fields 𝒜 (isSmoothCylMap hl')).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low β).ncard := by
  let _inst := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨X₀, -, ⟨e₀⟩, -⟩ := α.exists_chartData δ Neck.isCutoff_stdCutoff
  obtain ⟨U, a1, a2, a3, a4, -, -, hX⟩ := X₀.exists_isFull univ_mem
  let X := X₀.withU U a1 a2 a3 a4
  have e : Iso (bld X.hB) α := e₀
  have hlX : ∀ m, (bld X.hB).IsLevel δ m := fun m => e.symm.isLevel_near (hl m)
  have hne : Nonempty (NodedSurface.sigma X.Y).S := (‹Nonempty α.dom.S›).map e.symm.φ.φ
  have hne' : Nonempty (bld X.hB).dom.S := hne
  let _ : Fintype ((bld X.hB).ends δ).Γ := ((bld X.hB).ends δ).finite.fintype
  obtain ⟨D₀⟩ := nonempty_punctChoice (isSmoothCylMap hlX)
  obtain ⟨V, hV, hVo, hVc⟩ := _root_.mem_nhds_iff.1 (X.eventually_index 𝒜 hlX D₀ hℓ m)
  obtain ⟨Φc, -⟩ := X.exists_isoCenter
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have h2 : IsOpen {q : X.Space | q.down.1 ∈ V} := hVo.preimage (continuous_subtype_val.comp Homeomorph.ulift.continuous)
  have h3 := isOpen_image_orbitTop (buildingsData δ).compatible (buildingsData δ).cover Ψ h2
  have h4 : buildingClass δ α ∈ (fun q => (buildings δ).π (Ψ.1.obj q)) '' {q : X.Space | q.down.1 ∈ V} := ⟨X.centerPt, hVc, ((buildingClass_eq_iff _).2 ⟨e.symm.trans Φc⟩).symm⟩
  filter_upwards [h3.mem_nhds h4]
  rintro _ ⟨q, hq, rfl⟩ β hβ hl' hne₂ hfi D'
  obtain ⟨Θ⟩ := (buildingClass_eq_iff _).1 hβ
  have hlq : ∀ m, (ChartData.glued q.down.1 q.down.2).IsLevel δ m := fun m => Θ.isLevel_near (hl' m)
  have hneq : Nonempty (ChartData.glued q.down.1 q.down.2).dom.S := hne₂.map Θ.φ.φ
  let hfq : Fintype ((ChartData.glued q.down.1 q.down.2).ends δ).Γ := ((ChartData.glued q.down.1 q.down.2).ends δ).finite.fintype
  obtain ⟨Dq⟩ := nonempty_punctChoice (isSmoothCylMap hlq)
  exact (e.symm.index_sub_low_eq 𝒜 hl hlX D D₀ hℓ m).trans ((hV hq q.down.2 hlq hneq hfq Dq).trans (Θ.index_sub_low_eq 𝒜 hl' hlq D' Dq hℓ m).symm)

/-- A building of height one has no interface pairs. -/
theorem low_eq_empty (h : β.data.top = 0) : low β = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨z', hz⟩ => ?_
  have h1 := β.isBuilding.floor_le z'
  have h2 := hz.2
  omega

/-- **The index of a building without interfaces near `α`** is the sum of the indices of the floors of `α`, minus `2` for every interface pair of `α`. All operators are taken with all their asymptotic
constants. -/
theorem eventually_index_floors [CompactSpace Q] [Nonempty α.dom.S] [Fintype (α.ends δ).Γ] [∀ i, Fintype ((floors α).sys i).Γ] (hl : ∀ m, α.IsLevel δ m)
    (D : ∀ i, PunctChoice ((floors α).sys i) J (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y))) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∀ᶠ c in @nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ α), ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = c → low β = ∅ →
      ∀ (hl' : ∀ m, β.IsLevel δ m) (_ : Nonempty β.dom.S) (_ : Fintype (β.ends δ).Γ) (D' : PunctChoice (β.ends δ) J β.data.a β.data.u),
      fredholmIndex ((D'.fields 𝒜 (isSmoothCylMap hl')).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) =
        ∑ i, fredholmIndex (((D i).fields 𝒜 (isSmoothCylMap_floor hl i)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) - 2 * (low α).ncard := by
  obtain ⟨D₀⟩ := nonempty_punctChoice (isSmoothCylMap hl)
  filter_upwards [eventually_index 𝒜 hl D₀ hℓ m] with c hc β hβ h0 hl' hne hfi D'
  have h1 := hc β hβ hl' hne hfi D'
  rw [index_floors 𝒜 hl D₀ D hℓ m, h0, ncard_empty] at h1
  rw [h1]; simp

end Building

end SFT
