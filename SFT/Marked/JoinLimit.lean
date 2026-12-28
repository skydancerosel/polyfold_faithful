import SFT.Invariance.BlockLimit
import SFT.Invariance.BlockJoin
import SFT.Invariance.JoinFloors
import SFT.Hamiltonian.BoundaryAt
import SFT.Building.InterleaveAssembly
import SFT.Marked.FloorInjective

/-!
# Joined buildings near a pair of curves

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

Let `v`, `u` be connected curves with one floor. There are finitely many buildings `z` which are joined from `v` and `u`, up to isomorphism.

* **`exists_limit_isJoin`**: if `v_i → v`, `u_i → u` and `α_i` is joined from `v_i` and `u_i`, all `α_i` in one connected class, then the `α_i` converge along ultrafilters to a building which is joined from `v` and `u`. In particular the limit has two floors only.
* **`exists_nhds_isJoin`**: so all buildings which are joined from curves near `v` and near `u` lie in a given open set which contains the buildings joined from `v` and `u`.
* `finite_isJoin`: the finiteness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {v u : Building H 3 (δ.δ 0).δ}

/-- A building joined from the curves `v` and `u` has them as its floors. -/
theorem Building.IsJoin.floors {α : Building H 3 (δ.δ 0).δ} (h : IsJoin le_rfl (δ.δ 0).pos v u α) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (hc : α.cls.IsConn) :
    (∀ h0 : 0 ≤ α.data.top, Nonempty (Iso (α.floorBlock h0) v)) ∧ ∀ h1 : 1 ≤ α.data.top, Nonempty (Iso (α.floorBlock h1) u) := by
  obtain ⟨M, ⟨f⟩⟩ := exists_join_iso (δ.δ 0).lt hv hu h hc
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := not_isTrivialCyl_of_conn hu cu
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f (Nat.zero_le _) h0
    exact ⟨g.symm.trans (floorBlock_join_low hv hu M nv).some⟩
  · obtain ⟨g⟩ := nonempty_iso_floorBlock_of_iso f le_rfl h1
    exact ⟨g.symm.trans (floorBlock_join_upp hv hu M nu).some⟩

/-- A building with one floor and without trivial cylinders is its floor. -/
theorem nonempty_iso_floorBlock_self (hv : v.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) : Nonempty (Iso (v.floorBlock (Nat.zero_le _)) v) :=
  nonempty_iso_floorBlock (BuildingData.Agree.refl v.data) _ (by
    ext x
    exact ⟨fun _ => ⟨Nat.le_zero.1 ((v.isBuilding.floor_le x).trans hv.le), nv x⟩, fun _ => ⟨x, rfl⟩⟩)

/-- **Limits of joined buildings are joined from the limits.** -/
theorem exists_limit_isJoin {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) {b : BClass H} (hb : b.IsConn)
    {vs us αs : ℕ → Building H 3 (δ.δ 0).δ} (tv : ∀ i, (vs i).data.top = 0) (tu : ∀ i, (us i).data.top = 0) (lv : Tendsto (fun i => bldClass (vs i)) 𝒰 (𝓝 (bldClass v))) (lu : Tendsto (fun i => bldClass (us i)) 𝒰 (𝓝 (bldClass u)))
    (hj : ∀ i, IsJoin le_rfl (δ.δ 0).pos (vs i) (us i) (αs i)) (hcl : ∀ i, (αs i).cls = b) :
    ∃ p : Building H 3 (δ.δ 0).δ, Tendsto (fun i => bldClass (αs i)) 𝒰 (𝓝 (bldClass p)) ∧ IsJoin le_rfl (δ.δ 0).pos v u p ∧ p.cls = b := by
  classical
  have ev := eventually_cls lv
  have eu := eventually_cls lu
  have hα : ∀ i, (αs i).CylHolomorphic := fun i => stdCyl_iff.1 (hj i).2.1
  choose L U M F cL cU tL tU bL bU φ φb φL φU using fun i => Building.exists_cut (t := 0) (hα i) (hj i).1
  have fl : ∀ᶠ i in (𝒰 : Filter ℕ), Nonempty (Iso ((L i).floorBlock (Nat.zero_le _)) (vs i)) ∧ Nonempty (Iso ((U i).floorBlock (Nat.zero_le _)) (us i)) := by
    filter_upwards [ev, eu] with i h1 h2
    have h3 := (hj i).floors (tv i) (tu i) (h1 ▸ cv) (h2 ▸ cu) (hcl i ▸ hb)
    exact ⟨⟨(bL i (Nat.zero_le _) (Nat.zero_le _)).some.symm.trans (h3.1 _).some⟩, ⟨(bU i 0 (hj i).1.ge (Nat.zero_le _)).some.symm.trans (h3.2 _).some⟩⟩
  -- the classes of the two parts are constant
  obtain ⟨aL, aU, hc⟩ : ∃ aL aU : BClass H, ∀ᶠ i in (𝒰 : Filter ℕ), (L i).cls = aL ∧ (U i).cls = aU := by
    have card : ∀ {β w : Building H 3 (δ.δ 0).δ} {y : Building H 3 (δ.δ 0).δ}, β.data.top = 0 → Nonempty (Iso (β.floorBlock (Nat.zero_le _)) w) → w.cls = y.cls → Fintype.card β.floorPieces ≤ Multiset.card y.cls.1.1 := fun {β w y} h0 h1 h2 => by
      have k1 := Building.card_floorPieces_eq (α := β) (Nat.zero_le _)
      have k2 : IsEmpty {q : β.floorPieces // Building.pieceFloor q ≠ 0} := ⟨fun q => q.2 (Nat.le_zero.1 ((β.isBuilding.floor_le _).trans h0.le))⟩
      rw [Nat.card_of_isEmpty, add_zero] at k1
      rw [k1, ← h2, cls_iso h1.some le_rfl (δ.δ 0).pos (δ.δ 0).lt]
      exact Building.card_floorPieces_le_genera (Building.top_floorBlock _)
    have inv' : ∀ {β w : Building H 3 (δ.δ 0).δ} {y : Building H 3 (δ.δ 0).δ}, β.data.top = 0 → Nonempty (Iso (β.floorBlock (Nat.zero_le _)) w) → w.cls = y.cls → ∃ s, β.inv = y.inv + Invariants.cyl s := fun {β w y} h0 h1 h2 => by
      obtain ⟨s, hs⟩ := Building.inv_eq_floorBlock_add h0
      exact ⟨s, hs.trans (congrArg (· + Invariants.cyl s) ((Building.inv_iso h1.some le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans (Building.inv_eq_of_cls h2)))⟩
    exact exists_const_cls F hcl (t₁ := v.inv) (t₂ := u.inv.1) ((ev.and fl).mono fun i hi => inv' (tL i) hi.2.1 hi.1)
      ((eu.and fl).mono fun i hi => by
        obtain ⟨s, hs⟩ := inv' (tU i) hi.2.2 hi.1
        rw [hs]; exact add_zero _)
      ((ev.and fl).mono fun i hi => card (tL i) hi.2.1 hi.1) ((eu.and fl).mono fun i hi => card (tU i) hi.2.2 hi.1)
  obtain ⟨p₁, p1, p2, p3, p4, p5⟩ := floorInterleaveOne' h𝒰 (α := L) (w₀ := fun i => bldClass (vs i)) ((hc.and fl).mono fun i hi => ⟨cL i, hi.1.1, tL i, (buildingClass_eq_iff _).2 hi.2.1⟩) (fun x hx => absurd hx (not_isTrivialCyl_of_conn hv cv x)) lv
  obtain ⟨p₂, q1, q2, q3, q4, q5⟩ := floorInterleaveOne' h𝒰 (α := U) (w₀ := fun i => bldClass (us i)) ((hc.and fl).mono fun i hi => ⟨cU i, hi.1.2, tU i, (buildingClass_eq_iff _).2 hi.2.2⟩) (fun x hx => absurd hx (not_isTrivialCyl_of_conn hu cu x)) lu
  obtain ⟨M₀, hM₀⟩ := Building.exists_tendsto_stack h𝒰 p1 q1 M
  set p := Building.stack le_rfl (δ.δ 0).pos M₀ with hp
  have hlim : Tendsto (fun i => bldClass (αs i)) 𝒰 (𝓝 (bldClass p)) := hM₀.congr fun i => (buildingClass_eq_iff _).2 (F i)
  have htop : p.data.top = p₁.data.top + p₂.data.top + 1 := Building.top_stack le_rfl (δ.δ 0).pos M₀
  have ht : p.data.top = 1 := by omega
  obtain ⟨i, hi⟩ := (eventually_cls hlim).exists
  have hpb : p.cls = b := hi.symm.trans (hcl i)
  have hs : StdCyl p := (Building.stdCyl_iff.2 p2).stack (Building.stdCyl_iff.2 q2) M₀
  obtain ⟨f⟩ := Building.nonempty_iso_floorBlock_low M₀ (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨g⟩ := Building.nonempty_iso_floorBlock_upp M₀ (j := 0) (j' := 1) (by omega) ht.ge (Nat.zero_le _)
  have block : ∀ {β y : Building H 3 (δ.δ 0).δ} (hy : y.data.top = 0) (ny : ∀ x, ¬ y.data.IsTrivialCyl x), Nonempty (Iso (β.floorBlock (Nat.zero_le _)) (y.floorBlock (Nat.zero_le _))) → Nonempty (Iso (β.floorBlock (Nat.zero_le _)) y) := fun {β y} hy ny h1 =>
    ⟨h1.some.trans (nonempty_iso_floorBlock_self hy ny).some⟩
  obtain ⟨f'⟩ := block hv (not_isTrivialCyl_of_conn hv cv) (p5 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨g'⟩ := block hu (not_isTrivialCyl_of_conn hu cu) (q5 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨M', ⟨Φ⟩⟩ := exists_join_iso_floorBlock hv hu ht hs (noCylPart_of_isConn (hpb ▸ hb)).connInv_ne (f.trans f') (g.trans g')
  exact ⟨p, hlim, (isJoin_join (δ.δ 0).lt hv hu cv cu M').iso Φ, hpb⟩

/-- **Buildings which are joined from curves near `v` and `u` are near the buildings joined from `v` and `u`.** -/
theorem exists_nhds_isJoin (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) {b : BClass H} (hb : b.IsConn) {O : Set (BldSpace δ)} (hO : IsOpen O)
    (h : ∀ α : Building H 3 (δ.δ 0).δ, IsJoin le_rfl (δ.δ 0).pos v u α → α.cls = b → buildingClass δ α ∈ O) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ v' u' α : Building H 3 (δ.δ 0).δ, v'.data.top = 0 → u'.data.top = 0 → buildingClass δ v' ∈ E → buildingClass δ u' ∈ F →
      IsJoin le_rfl (δ.δ 0).pos v' u' α → α.cls = b → buildingClass δ α ∈ O := by
  have : TopologicalSpace.MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  have fc : FirstCountableTopology (BldSpace δ) := by
    let _ := TopologicalSpace.metrizableSpaceMetric (BldSpace δ)
    infer_instance
  have cv' : (@nhds (BldSpace δ) _ (buildingClass δ v)).IsCountablyGenerated := fc.nhds_generated_countable _
  have cu' : (@nhds (BldSpace δ) _ (buildingClass δ u)).IsCountablyGenerated := fc.nhds_generated_countable _
  by_contra hno
  push Not at hno
  obtain ⟨E, hE⟩ := (@nhds (BldSpace δ) _ (buildingClass δ v)).exists_antitone_basis
  obtain ⟨F, hF⟩ := (@nhds (BldSpace δ) _ (buildingClass δ u)).exists_antitone_basis
  choose vs us αs tv tu mv mu hj hcl hα using fun i => hno (E i) (hE.1.mem_of_mem trivial) (F i) (hF.1.mem_of_mem trivial)
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨p, p1, p2, p3⟩ := exists_limit_isJoin h𝒰 hv hu cv cu hb tv tu ((hE.tendsto mv).mono_left h𝒰) ((hF.tendsto mu).mono_left h𝒰) hj hcl
  obtain ⟨i, hi⟩ := (p1.eventually (hO.mem_nhds (h p p2 p3))).exists
  exact hα i hi

/-- **There are finitely many buildings joined from two curves**, up to isomorphism, in each connected class. -/
theorem finite_isJoin (hv : v.data.top = 0) (hu : u.data.top = 0) {b : BClass H} (hb : b.IsConn) : {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, z = buildingClass δ α ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls = b}.Finite := by
  have := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt v u
  refine (finite_range fun M : PMatching v u => (buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : BldSpace δ)).subset ?_
  rintro _ ⟨α, rfl, h1, h2⟩
  obtain ⟨M, ⟨f⟩⟩ := exists_join_iso (δ.δ 0).lt hv hu h1 (h2 ▸ hb)
  exact ⟨M, buildingClass_eq.2 ⟨f⟩⟩

end SFT

