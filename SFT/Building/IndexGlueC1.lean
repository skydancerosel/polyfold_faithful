import SFT.Building.IndexGlueBuilding
import SFT.Building.IndexAddFloor

/-!
# The first Chern number does not change under gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, Lectures 8 and 10; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7.

Let `X` be the data of a chart at a building `α` of all classes over a closed manifold, and `Ψ(p)` the glued building for the parameter `p`. We choose a trivialization `ψ_P` for every periodic orbit `P`.

* `HasTriv ψ 𝒪`: the orbit data `𝒪` use the trivializations `ψ_P`.
* **`ChartData.eventually_c1_eq`**: for `p` near the centre `c₁(Ψ(p)) = c₁(α)`, if `Ψ(p)` is of all classes.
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

/-- **The orbit data use the trivializations `ψ_P`** of the periodic orbits. -/
def Building.HasTriv {α : Building H 3 (δ.δ 0).δ} (ψ : orbits H → SpecialCoord J (stdCS (n - 1))) (𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u) : Prop :=
  ∀ x P, α.data.orbit x.1 = some P → 𝒪.P x = P.1 ∧ 𝒪.ψ x = ψ P

namespace ChartData

variable (X : ChartData δ) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

section Pieces

variable {X} {p : X.Sp 0} (hp : p ∈ X.O)
include hp

/-- The structure of the glued data. -/
theorem shapes : (withAngles δ X.B X.𝓕.𝔅 X.hB p.1.2.2).IsShape ∧ (withAngles δ X.B X.𝓕.𝔅 X.hB p.1.2.2).Admissible (gluePar p.1) p.1.1 :=
  ⟨isShape_withAngles X.𝓕.𝔅 p.1.2.2, admissible_withAngles (mem_glueDom hp)⟩

theorem pr_mem_punct {q : (NodedSurface.sigma X.Y).S} (hq : q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) : pr p q ∈ (glued p hp).data.punct ↔ q ∈ X.B.punct :=
  (shapes hp).1.proj_mem_glue_punct _ (shapes hp).2 (X.𝓕.𝔅.free_subset_core _) hq

theorem punct_glued : (glued p hp).data.punct = pr p '' (X.B.punct ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) := glueBuilding_punct _ (mem_glueDom hp)

theorem orbit_glued {q : (NodedSurface.sigma X.Y).S} (hq : q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) : (glued p hp).data.orbit (pr p q) = X.B.orbit q :=
  (shapes hp).1.glue_orbit _ (X.𝓕.𝔅.free_subset_core _) hq

theorem posAll_glued : (glued p hp).data.posAll = pr p '' (X.B.posAll ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) :=
  (shapes hp).1.glue_posAll _ (shapes hp).2 (X.𝓕.𝔅.free_subset_core _)

theorem negAll_glued : (glued p hp).data.negAll = pr p '' (X.B.negAll ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) :=
  (shapes hp).1.glue_negAll _ (shapes hp).2 (X.𝓕.𝔅.free_subset_core _)

omit hp in
theorem nodal_glued {ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S} : ζ ∈ (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).nodalPts ↔
    ∃ z ∈ (NodedSurface.sigma X.Y).nodalPts, (gluePar p.1).at' z = 0 ∧ pr p z = ζ := MultiDisks.mem_nodalPts_glued _

omit hp in
/-- The points with weights which are not glued lie in the core. -/
theorem mem_core_of_notMem {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hN : z ∉ gluedPts (gluePar p.1)) :
    z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := by
  by_cases h : z ∈ (NodedSurface.sigma X.Y).nodalPts
  · exact MultiDisks.mem_core_of_at h (by by_contra h0; exact hN (mem_gluedPts.2 ⟨h, h0⟩))
  · refine X.𝓕.𝔅.free_subset_core _ ?_
    rcases free_or_nodal hz with h1 | h1
    · exact h1.elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact absurd (nodal_piece.2 h1) h

omit hp in
/-- The glued points do not lie in `S°`. -/
theorem notMem_dom {z : (NodedSurface.sigma X.Y).S} (hN : z ∈ gluedPts (gluePar p.1)) : z ∉ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := fun h =>
  (mem_gluedPts.1 hN).2 ((MultiDisks.nodal_mem_dom_iff (mem_gluedPts.1 hN).1).1 h)

end Pieces

/-- A glued nodal point is a puncture if and only if its partner is, and then the pair is an interface pair. -/
theorem iface_partner {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ (NodedSurface.sigma X.Y).nodalPts) (hp : z ∈ X.B.punct) : X.B.IsIface z (partnerS z) ∨ X.B.IsIface (partnerS z) z := by
  obtain ⟨c, w⟩ := z
  let x : nodalPts (X.Y c) := ⟨w, nodal_piece.1 hz⟩
  have h1 : partnerS (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) = ⟨c, (partner x).1⟩ := partnerS_mk x
  have h2 := partnerS_nodes x
  have hfree : (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.neg ∪ X.B.pos := fun h =>
    Set.disjoint_left.1 X.hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) hz
  rcases hp with (h | ⟨z', h⟩) | (h | ⟨z', h⟩)
  · exact absurd (Or.inr h) hfree
  · left; rw [h1, ← nodes_unique h.1 h2]; exact h
  · exact absurd (Or.inl h) hfree
  · right; rw [h1, ← nodes_unique (Sym2.eq_swap ▸ h.1) h2]; exact h

theorem exists_c1_eq [CompactSpace Q] (hl : ∀ m, (bld X.hB).IsLevel δ m) [Nonempty (NodedSurface.sigma X.Y).S] {γ : orbits H → EmbeddedLoop E Q} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))}
    (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) :
    ∃ 𝒪 : OrbitData ((bld X.hB).ends δ) J X.B.a X.B.u, Building.HasTriv (α := bld X.hB) ψ 𝒪 ∧ ∀ᶠ p in 𝓝 X.center, ∀ (hp : p ∈ X.O) (hl' : ∀ m, (glued p hp).IsLevel δ m) (_ : Nonempty (glued p hp).dom.S),
      ∃ 𝒪' : OrbitData ((glued p hp).ends δ) J (glued p hp).data.a (glued p hp).data.u, Building.HasTriv ψ 𝒪' ∧ 𝒪.c1 𝒜 (Building.isSmoothCylMap hl) = 𝒪'.c1 𝒜 (Building.isSmoothCylMap hl') := by
  classical
  let W := (bld X.hB).ends δ
  obtain ⟨𝒪, ϑ, h1, h2⟩ := exists_orbitData_chart hl hψ (fun x => X.𝓕.𝔅.chart x.1) (fun x => chart_hol _)
  refine ⟨𝒪, h2, ?_⟩
  obtain ⟨ε, hε, key⟩ := exists_c1_glue 𝒜 𝒪 (Building.isSmoothCylMap hl)
  have hfin : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  have hpts : ∀ y, y ∈ W.pts ↔ y ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun y => Building.mem_pts_ends (α := bld X.hB)
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := Glue.exists_regular_points hfin X.𝓕.𝔅.chart (fun x hx => X.𝓕.𝔅.isHolChart hx) (fun x hx y hy hne => X.𝓕.𝔅.disjoint_disc hx hy hne)
  have hZ0 : ∀ z ∈ Z, z ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun z hz h => hZ1 z hz z h (X.𝓕.𝔅.mem_disc h)
  have hd : Disjoint Z W.pts := Set.disjoint_left.2 fun z hz h => hZ0 z hz ((hpts z).1 h)
  let ϑt : (NodedSurface.sigma X.Y).S → ℝ := fun z => if h : z ∈ W.Γ then ϑ ⟨z, h⟩ else 0
  let φ : (NodedSurface.sigma X.Y).S → OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ := fun z => rotChart (ϑt z) (X.𝓕.𝔅.chart z)
  have hφ : ∀ z, (NodedSurface.sigma X.Y).IsHolChart (φ z) z := fun z => isHolChart_rotChart (chart_hol z) _
  have hφ1 : ∀ x : W.Γ, φ x.1 = 𝒪.φ x := fun x => by
    rw [h1 x]; simp only [φ, ϑt]; rw [dif_pos x.2]
  obtain ⟨S, hS⟩ := exists_deep 𝒜 (Building.isSmoothCylMap hl) 𝒪 (φ := φ) (fun z _ => hφ z) hφ1 (hfin.subset fun y hy => (hpts y).1 hy) (half_pos hε)
  choose v hv using fun z => exists_dφ_one (hφ z)
  have E1 := X.eventually_neckPar (max 4 (2 * (S + 1)))
  have E2 := X.exists_close 𝒜.emb.contMDiff.continuous (half_pos hε)
  have E3 := (hZ.eventually_all).2 fun z _ => X.eventually_orientation (hφ z) (hv z)
  filter_upwards [E1, E2, E3] with p e1 e2 e3 hp hl' hne'
  have e1 := e1 hp
  have hN4 : ∀ z ∈ gluedPts (gluePar p.1), 4 ≤ (neckPar ((gluePar p.1).at' z)).1 := fun z hz => (le_max_left _ _).trans (e1 z hz)
  have hNS : ∀ z ∈ gluedPts (gluePar p.1), 2 * (S + 1) ≤ (neckPar ((gluePar p.1).at' z)).1 := fun z hz => (le_max_right _ _).trans (e1 z hz)
  let W' := (glued p hp).ends δ
  have hpts' : ∀ y, y ∈ W'.pts ↔ y ∈ (glued p hp).data.punct ∨ y ∈ (glued p hp).dom.nodalPts := fun y => Building.mem_pts_ends (α := glued p hp)
  have hk := X.𝓕.agrees_parO p
  -- the punctures of the glued building
  have pre : ∀ x' : W'.Γ, ∃ q, q ∈ X.B.punct ∧ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ pr p q = x'.1 := fun x' => by
    obtain ⟨q, ⟨a1, a2⟩, a3⟩ := (punct_glued hp).subset x'.2
    exact ⟨q, a1, a2, a3⟩
  choose q q1 q2 q3 using pre
  have hcore : ∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) → z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun z hz hz' =>
    mem_core_of_notMem hz fun h => notMem_dom h hz'
  choose χ c1 c2 _ using fun x' : W'.Γ => exists_coreChart hk (hcore _ (Or.inl (q1 x')) (q2 x')) (X.eventually_agrees p (Or.inl (q1 x'))) (chart_hol (𝔅 := X.𝓕.𝔅) (q x'))
  obtain ⟨𝒪', ϑ', k1, k2⟩ := exists_orbitData_chart hl' hψ χ (fun x' => by have := c1 x'; rw [show MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1) hk (q x') = x'.1 from q3 x'] at this; exact this)
  refine ⟨𝒪', k2, ?_⟩
  -- the additional points
  have hZcore : ∀ z ∈ Z, z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun z hz => mem_core_of_polar (fun w hw h => hZ0 z hz (h ▸ Or.inr (mem_gluedPts.1 hw).1)) fun w hw s hs h =>
    hZ1 z hz w (Or.inr (mem_gluedPts.1 hw).1) (h ▸ (Glue.polar_mem_disc (𝔅 := X.𝓕.𝔅) (Or.inr (mem_gluedPts.1 hw).1 : w ∈ X.B.punct ∪ _) hs).1)
  have hZ' : (pr p '' Z).Finite := hZ.image _
  have hZ'0 : ∀ z ∈ Z, pr p z ∉ W'.pts := fun z hz h => by
    rcases (hpts' _).1 h with h | h
    · exact hZ0 z hz (Or.inl ((pr_mem_punct hp (MultiDisks.core_subset_dom (hZcore z hz))).1 h))
    · obtain ⟨w, b1, b2, b3⟩ := nodal_glued.1 h
      have := MultiDisks.eq_of_proj_eq hk (hZcore z hz) ((MultiDisks.nodal_mem_dom_iff b1).2 b2) b3.symm
      exact hZ0 z hz (Or.inr (this ▸ b1))
  have hd' : Disjoint (pr p '' Z) W'.pts := Set.disjoint_left.2 fun ζ hζ h => by
    obtain ⟨z, hz, rfl⟩ := hζ; exact hZ'0 z hz h
  -- the glued surface
  let 𝒩₀ : GlueGeom (NodedSurface.sigma X.Y) (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) hk) (W.addP hZ hd).pts (W'.addP hZ' hd').pts := gluedGeom hk (fun z hz => (mem_addP hZ hd).2 (Or.inl ((hpts z).2 (Or.inr hz))))
    (fun z hz w hw hw' => by
      rcases (mem_addP hZ hd).1 hw with h | h
      · by_contra hne
        exact Set.disjoint_left.1 (X.𝓕.𝔅.disjoint_disc ((hpts w).1 h) (Or.inr hz) hne) (X.𝓕.𝔅.mem_disc ((hpts w).1 h)) hw'
      · exact absurd hw' (hZ1 w h z (Or.inr hz))) hN4
    (fun ζ hζ => by
      rcases (mem_addP hZ' hd').1 hζ with h | h
      · rcases (hpts' _).1 h with h | h
        · exact ⟨q ⟨ζ, h⟩, (mem_addP hZ hd).2 (Or.inl (Or.inl (q1 ⟨ζ, h⟩))), hcore _ (Or.inl (q1 _)) (q2 _), q3 ⟨ζ, h⟩⟩
        · obtain ⟨w, b1, b2, b3⟩ := nodal_glued.1 h
          exact ⟨w, (mem_addP hZ hd).2 (Or.inl ((hpts w).2 (Or.inr b1))), MultiDisks.mem_core_of_at b1 b2, b3⟩
      · obtain ⟨z, hz, rfl⟩ := h
        exact ⟨z, (mem_addP hZ hd).2 (Or.inr hz), hZcore z hz, rfl⟩)
  let 𝒩 := 𝒩₀.rotate ϑt
  have eφ : 𝒩.φ = φ := rfl
  have ePr : 𝒩.pr = pr p := rfl
  have eN : 𝒩.N = gluedPts (gluePar p.1) := rfl
  have eτ : 𝒩.τ = partnerS := rfl
  have hNcore : ∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, z ∉ gluedPts (gluePar p.1) → z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := fun z hz h => mem_core_of_notMem hz h
  have epsN : ∀ x x' : W.Γ, X.B.IsIface x.1 x'.1 → 𝒪.P x' = 𝒪.P x ∧ 𝒪.ψ x' = 𝒪.ψ x ∧ 𝒪.ε x = 1 ∧ 𝒪.ε x' = -1 := fun x x' h => by
    obtain ⟨R, hR⟩ := X.hB.exists_orbit x.2
    have hR' : X.B.orbit x'.1 = some R := (X.hB.orbit_iface _ _ h).symm.trans hR
    have a1 := h2 x R hR
    have a2 := h2 x' R hR'
    exact ⟨a2.1.trans a1.1.symm, a2.2.trans a1.2.symm, Building.eps_pos (α := bld X.hB) 𝒪 x (Or.inr ⟨_, h⟩), Building.eps_neg (α := bld X.hB) 𝒪 x' (Or.inr ⟨_, h⟩)⟩
  have hττ : ∀ z ∈ (NodedSurface.sigma X.Y).nodalPts, partnerS (partnerS z) = z ∧ partnerS z ∈ (NodedSurface.sigma X.Y).nodalPts ∧ s(z, partnerS z) ∈ (NodedSurface.sigma X.Y).nodes := fun z hz => by
    obtain ⟨c, w⟩ := z
    have h3 := partnerS_mk (Y := X.Y) (⟨w, nodal_piece.1 hz⟩ : nodalPts (X.Y c))
    have h4 := partnerS_nodes (Y := X.Y) (⟨w, nodal_piece.1 hz⟩ : nodalPts (X.Y c))
    have h5 := partnerS_mk (Y := X.Y) (partner (⟨w, nodal_piece.1 hz⟩ : nodalPts (X.Y c)))
    rw [partner_partner] at h5
    change partnerS (⟨c, w⟩ : (NodedSurface.sigma X.Y).S) = _ at h3
    rw [h3]
    exact ⟨h5, ⟨_, h4, Sym2.mem_mk_right _ _⟩, h4⟩
  have hτΓ : ∀ z ∈ (NodedSurface.sigma X.Y).nodalPts, z ∈ X.B.punct → partnerS z ∈ X.B.punct := fun z hz h =>
    (X.iface_partner hz h).elim (fun h => Or.inr (Or.inr ⟨_, h⟩)) fun h => Or.inl (Or.inr ⟨_, h⟩)
  have MG : MapGlue hZ hd hZ' hd' 𝒪 𝒪' 𝒩 := by
    refine ⟨hφ1, fun z hz => (hpts z).2 (Or.inr (mem_gluedPts.1 hz).1), fun z hz h => hτΓ z (mem_gluedPts.1 hz).1 h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz h
      obtain ⟨b1, b2, b3⟩ := hττ z (mem_gluedPts.1 hz).1
      refine ⟨b3, fun w hw => ?_⟩
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact h
      · exact fun h' => h (b1 ▸ hτΓ _ b2 h')
    · intro x x' hx hxx
      have hxx : partnerS x.1 = x'.1 := hxx
      rcases X.iface_partner (mem_gluedPts.1 hx).1 x.2 with h | h
      · obtain ⟨b1, b2, b3, b4⟩ := epsN x x' (hxx ▸ h)
        exact ⟨b1, b2, by rw [b3, b4]⟩
      · obtain ⟨b1, b2, b3, b4⟩ := epsN x' x (hxx ▸ h)
        exact ⟨b1.symm, b2.symm, by rw [b3, b4, neg_neg]⟩
    · refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun ζ hζ => ?_⟩
      · exact (pr_mem_punct hp (MultiDisks.core_subset_dom (hNcore x (Or.inl hx.1) hx.2))).2 hx.1
      · exact MultiDisks.injOn_core hk (hNcore x (Or.inl hx.1) hx.2) (hNcore y (Or.inl hy.1) hy.2) h
      · exact ⟨q ⟨ζ, hζ⟩, ⟨q1 _, fun h => notMem_dom h (q2 _)⟩, q3 ⟨ζ, hζ⟩⟩
    · exact ⟨mapsTo_image _ _, fun x hx y hy h => MultiDisks.injOn_core hk (hZcore x hx) (hZcore y hy) h, surjOn_image _ _⟩
    · intro z hz h hN
      have b1 := (hpts z).1 hz
      have b2 := hNcore z b1 hN
      have b3 : z ∈ (NodedSurface.sigma X.Y).nodalPts := b1.resolve_left h
      refine ⟨(hpts' _).2 (Or.inr (nodal_glued.2 ⟨z, b3, ?_, rfl⟩)), fun h' => h ((pr_mem_punct hp (MultiDisks.core_subset_dom b2)).1 h'), MultiDisks.continuousAt_proj hk (MultiDisks.core_subset_dom b2)⟩
      by_contra h0; exact hN (mem_gluedPts.2 ⟨b3, h0⟩)
    · intro x x' hx hxx
      have hxx : pr p x.1 = x'.1 := hxx
      have b2 := hNcore x.1 (Or.inl x.2) hx
      have b3 := MultiDisks.core_subset_dom b2
      obtain ⟨R, hR⟩ := X.hB.exists_orbit x.2
      have hR' : (glued p hp).data.orbit x'.1 = some R := by rw [← hxx, orbit_glued hp b3]; exact hR
      have a1 := h2 x R hR
      have a2 := k2 x' R hR'
      have hqx : q x' = x.1 := (MultiDisks.eq_of_proj_eq hk b2 (q2 x') (hxx.trans (q3 x').symm)).symm
      refine ⟨⟨a2.1.trans a1.1.symm, a2.2.trans a1.2.symm, ?_⟩, ϑt x.1 - ϑ' x', 0, fun s _ => ?_⟩
      · rcases x.2 with h | h
        · rw [Building.eps_pos (α := bld X.hB) 𝒪 x h, Building.eps_pos 𝒪' x' ((posAll_glued hp).symm.subset ⟨x.1, ⟨h, b3⟩, hxx⟩)]
        · rw [Building.eps_neg (α := bld X.hB) 𝒪 x h, Building.eps_neg 𝒪' x' ((negAll_glued hp).symm.subset ⟨x.1, ⟨h, b3⟩, hxx⟩)]
      · have r1 : (NodedSurface.sigma X.Y).polar (φ x.1) s = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x.1) (s.1, s.2 + ϑt x.1) := polar_rotChart _ _ s
        have r2 : (glued p hp).dom.polar (𝒪'.φ x') (s.1, s.2 + (ϑt x.1 - ϑ' x')) = (glued p hp).dom.polar (χ x') (s.1, s.2 + (ϑt x.1 - ϑ' x') + ϑ' x') := by
          rw [k1 x']; exact polar_rotChart _ _ _
        have r3 := c2 x' (s.1, s.2 + (ϑt x.1 - ϑ' x') + ϑ' x')
        rw [hqx, show s.2 + (ϑt x.1 - ϑ' x') + ϑ' x' = s.2 + ϑt x.1 by ring] at r3
        rw [show s.2 + (ϑt x.1 - ϑ' x') + ϑ' x' = s.2 + ϑt x.1 by ring] at r2
        exact (congrArg (pr p) r1).trans (r3.symm.trans r2.symm)
    · intro z hz
      have b2 := MultiDisks.core_subset_dom (hZcore z hz)
      obtain ⟨χz, hχz⟩ := (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) hk).exists_isHolChart (pr p z)
      obtain ⟨A, a1, a2⟩ := exists_derivative hk b2 (hφ z) hχz (hv z) (e3 z hz hp)
      exact exists_homotopy_charts (W'.addP hZ' hd').finite_pts (hφ z) hχz
        (by filter_upwards [MultiDisks.isOpen_dom.mem_nhds b2] with y hy using MultiDisks.continuousAt_proj hk hy) a1 a2
    · intro z
      obtain ⟨w, hw, hw'⟩ := hZ2 z
      exact ⟨w, Or.inr hw, hw'⟩
    · intro ζ
      obtain ⟨C, hC, hC'⟩ := MultiDisks.exists_lift hk (C' := connectedComponent ζ) ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      obtain ⟨w, hw, hw'⟩ := hZ2 y
      have b1 : y ∈ C := (hC' y hy).1 mem_connectedComponent
      have b2 : w ∈ C := hC.connectedComponent_subset b1 (by rw [← connectedComponent_eq hw']; exact mem_connectedComponent)
      have b3 := (hC' w (MultiDisks.core_subset_dom (hZcore w hw))).2 b2
      exact ⟨pr p w, Or.inr ⟨w, hw, rfl⟩, by
        have b4 : connectedComponent (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1) hk y) = connectedComponent (pr p w) := connectedComponent_eq b3
        exact b4.subset mem_connectedComponent⟩
  refine key 𝒪' (Building.isSmoothCylMap hl') hZ hd hZ' hd' 𝒩 MG fun y hy => ?_
  have hy0 : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun h => hy ((mem_addP hZ hd).2 (Or.inl ((hpts y).2 h)))
  by_cases h : ∃ z ∈ 𝒩.N, y ∈ 𝒩.disc z
  · obtain ⟨z, hz, s, hs, rfl⟩ := h
    have hs : 0 ≤ s.1 := hs
    have hm := hN4 z hz
    have hm' := hNS z hz
    have eT : 𝒩.prT ((NodedSurface.sigma X.Y).polar (φ z) s) = pr p ((NodedSurface.sigma X.Y).polar (φ z) (plat (𝒩.m z) s.1, s.2)) := GlueGeom.prT_polar (𝒩 := 𝒩) hz hs
    have em : 𝒩.m z = (neckPar ((gluePar p.1).at' z)).1 / 2 := rfl
    set m := 𝒩.m z with hmdef
    have r1 : 0 ≤ plat m s.1 := le_plat hs (by linarith)
    have r2 : plat m s.1 ≤ m := plat_le _ _
    set y₁ := (NodedSurface.sigma X.Y).polar (φ z) (plat m s.1, s.2) with hy₁
    have b1 : ‖Φ (X.B.u ((NodedSurface.sigma X.Y).polar (φ z) s)) - Φ (X.B.u y₁)‖ ≤ ε / 2 := by
      rcases le_total s.1 (m - 1) with h | h
      · rw [hy₁, plat_of_le h, sub_self, norm_zero]; exact (half_pos hε).le
      · exact hS z ((hpts z).2 (Or.inr (mem_gluedPts.1 hz).1)) s.1 (plat m s.1) s.2 (by linarith) (by linarith [sub_one_le_plat h])
    obtain ⟨c, x, hzx, h0⟩ := exists_of_gluedPts hz
    have ey : y₁ = ⟨c, (X.𝓕.𝔅.𝒟 c).pt x (expPolar (plat m s.1, s.2 + ϑt z))⟩ := by
      rw [hy₁]
      change (NodedSurface.sigma X.Y).polar (rotChart (ϑt z) (X.𝓕.𝔅.chart z)) _ = _
      rw [polar_rotChart, hzx, polar_nodal]
    have eR : (gluePar p.1).at' z = (gluePar p.1 c).at' x := by rw [hzx, MultiPar.at_mk]
    rw [eR] at em hm
    have b2 : y₁ ∈ X.Half p := ey ▸ polar_mem_half h0 r1 (by change plat m s.1 < _; linarith) (by change 2 * plat m s.1 ≤ _; linarith)
    have b3 : y₁ ∉ X.B.punct := fun h => by
      have h3 := Glue.polar_mem_dom (𝔅 := X.𝓕.𝔅) h0 (p := (plat m s.1, s.2 + ϑt z)) r1 (by change plat m s.1 < _; linarith)
      rw [← ey] at h3
      exact h3.2 (hcore _ (Or.inl h) h3.1)
    have b4 := e2 hp y₁ b2 b3
    have b5 := norm_sub_le_norm_sub_add_norm_sub (Φ (X.B.u ((NodedSurface.sigma X.Y).polar (φ z) s))) (Φ (X.B.u y₁)) (Φ ((glued p hp).data.u (pr p y₁)))
    refine le_trans (le_of_eq (congrArg (fun w => ‖Φ (X.B.u ((NodedSurface.sigma X.Y).polar (φ z) s)) - Φ ((glued p hp).data.u w)‖) eT)) (b5.trans (by linarith))
  · push Not at h
    have eT : 𝒩.prT y = pr p y := GlueGeom.prT_off (𝒩 := 𝒩) h
    have b1 : y ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := mem_core_of_polar (fun z hz h' => hy0 (h' ▸ Or.inr (mem_gluedPts.1 hz).1)) fun z hz s hs h' => h z hz ⟨(s.1, s.2 - ϑt z), hs, by
      change (NodedSurface.sigma X.Y).polar (rotChart (ϑt z) (X.𝓕.𝔅.chart z)) _ = _
      rw [polar_rotChart]; simpa using h'⟩
    refine le_trans (le_of_eq (congrArg (fun w => ‖Φ (X.B.u y) - Φ ((glued p hp).data.u w)‖) eT)) ?_
    exact (e2 hp y (mem_half_of_core b1) fun h => hy0 (Or.inl h)).trans (by linarith)

end ChartData

end SFT
