import SFT.Marked.JoinLimit
import SFT.MarkedInvariance.HasSphere

/-!
# Joined buildings near two floors, one of them with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 12.3.

Let `v`, `u` be buildings with one floor and without trivial cylinders. They need not be connected, and the matchings may be empty. In place of the connectedness, the joined buildings have the property `HasSphere`: then no connected part of a limit consists of trivial cylinders, since this property is open and closed.

* **`exists_limit_join`**: if `v_i → v`, `u_i → u` and all `join v_i u_i M_i` have one class and a sphere, they converge along ultrafilters to a building `join v u M`.
* **`exists_nhds_join`**: the buildings which are joined from buildings near `v` and `u`, with a sphere and a class in a finite set, lie in a given open set which contains the buildings joined from `v` and `u` with these classes.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J} {v u : Building H 3 (δ.δ 0).δ}

/-- **Limits of joined buildings with a sphere are joined from the limits.** The floors need not be connected, and the matchings may be empty. -/
theorem exists_limit_join {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) {b : BClass H}
    {vs us : ℕ → Building H 3 (δ.δ 0).δ} (tv : ∀ i, (vs i).data.top = 0) (tu : ∀ i, (us i).data.top = 0) (mv : ∀ i x, ¬ (vs i).data.IsTrivialCyl x) (mu : ∀ i x, ¬ (us i).data.IsTrivialCyl x) (Ms : ∀ i, PMatching (vs i) (us i))
    (lv : Tendsto (fun i => bldClass (vs i)) 𝒰 (𝓝 (bldClass v))) (lu : Tendsto (fun i => bldClass (us i)) 𝒰 (𝓝 (bldClass u)))
    (hs : ∀ i, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (tv i) (tu i) (Ms i)).HasSphere) (hcl : ∀ i, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (tv i) (tu i) (Ms i)).cls = b) :
    ∃ M : PMatching v u, Tendsto (fun i => bldClass (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (tv i) (tu i) (Ms i))) 𝒰 (𝓝 (bldClass (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b := by
  classical
  have ev := eventually_cls lv
  have eu := eventually_cls lu
  let αs : ℕ → Building H 3 (δ.δ 0).δ := fun i => join le_rfl (δ.δ 0).pos (δ.δ 0).lt (tv i) (tu i) (Ms i)
  have hα : ∀ i, (αs i).CylHolomorphic := fun i => (stdCyl_join (tv i) (tu i) (mv i) (mu i) (Ms i)).cylHolomorphic
  have ha : ∀ i, (αs i).data.top = 1 := fun i => rfl
  choose L U M F cL cU tL tU bL bU φ φb φL φU using fun i => Building.exists_cut (t := 0) (hα i) (ha i)
  have fl : ∀ i, Nonempty (Iso ((L i).floorBlock (Nat.zero_le _)) (vs i)) ∧ Nonempty (Iso ((U i).floorBlock (Nat.zero_le _)) (us i)) := fun i =>
    ⟨⟨(bL i (Nat.zero_le _) (Nat.zero_le _)).some.symm.trans (floorBlock_join_low (tv i) (tu i) (Ms i) (mv i)).some⟩, ⟨(bU i 0 (ha i).ge (Nat.zero_le _)).some.symm.trans (floorBlock_join_upp (tv i) (tu i) (Ms i) (mu i)).some⟩⟩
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
    exact exists_const_cls F hcl (t₁ := v.inv) (t₂ := u.inv.1) (ev.mono fun i hi => inv' (tL i) (fl i).1 hi)
      (eu.mono fun i hi => by
        obtain ⟨s, hs⟩ := inv' (tU i) (fl i).2 hi
        rw [hs]; exact add_zero _)
      (ev.mono fun i hi => card (tL i) (fl i).1 hi) (eu.mono fun i hi => card (tU i) (fl i).2 hi)
  obtain ⟨p₁, p1, p2, p3, p4, p5⟩ := floorInterleaveOne' h𝒰 (α := L) (w₀ := fun i => bldClass (vs i)) (hc.mono fun i hi => ⟨cL i, hi.1, tL i, (buildingClass_eq_iff _).2 (fl i).1⟩) (fun x hx => absurd hx (nv x)) lv
  obtain ⟨p₂, q1, q2, q3, q4, q5⟩ := floorInterleaveOne' h𝒰 (α := U) (w₀ := fun i => bldClass (us i)) (hc.mono fun i hi => ⟨cU i, hi.2, tU i, (buildingClass_eq_iff _).2 (fl i).2⟩) (fun x hx => absurd hx (nu x)) lu
  obtain ⟨M₀, hM₀⟩ := Building.exists_tendsto_stack h𝒰 p1 q1 M
  set p := Building.stack le_rfl (δ.δ 0).pos M₀ with hp
  have hlim : Tendsto (fun i => bldClass (αs i)) 𝒰 (𝓝 (bldClass p)) := hM₀.congr fun i => (buildingClass_eq_iff _).2 (F i)
  have htop : p.data.top = p₁.data.top + p₂.data.top + 1 := Building.top_stack le_rfl (δ.δ 0).pos M₀
  have ht : p.data.top = 1 := by omega
  obtain ⟨i, hi⟩ := (eventually_cls hlim).exists
  have hpb : p.cls = b := hi.symm.trans (hcl i)
  -- the limit has a sphere
  have hps : p.HasSphere := mem_hasSphereSet.1 (isClopen_hasSphereSet.1.mem_of_tendsto hlim (Eventually.of_forall fun i => mem_hasSphereSet.2 (hs i)))
  have hstd : StdCyl p := (Building.stdCyl_iff.2 p2).stack (Building.stdCyl_iff.2 q2) M₀
  obtain ⟨f⟩ := Building.nonempty_iso_floorBlock_low M₀ (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨g⟩ := Building.nonempty_iso_floorBlock_upp M₀ (j := 0) (j' := 1) (by omega) ht.ge (Nat.zero_le _)
  have block : ∀ {β y : Building H 3 (δ.δ 0).δ} (hy : y.data.top = 0) (ny : ∀ x, ¬ y.data.IsTrivialCyl x), Nonempty (Iso (β.floorBlock (Nat.zero_le _)) (y.floorBlock (Nat.zero_le _))) → Nonempty (Iso (β.floorBlock (Nat.zero_le _)) y) := fun {β y} hy ny h1 =>
    ⟨h1.some.trans (nonempty_iso_floorBlock_self hy ny).some⟩
  obtain ⟨f'⟩ := block hv nv (p5 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨g'⟩ := block hu nu (q5 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨M', ⟨Φ⟩⟩ := exists_join_iso_floorBlock hv hu ht hstd hps.no_cyl (f.trans f') (g.trans g')
  refine ⟨M', ?_, (cls_iso Φ le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans hpb⟩
  rw [show bldClass (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M') = bldClass p from buildingClass_eq.2 ⟨Φ⟩]
  exact hlim

/-- **Buildings with a sphere which are joined from buildings near `v` and `u` are near the buildings joined from `v` and `u`**, for finitely many classes. -/
theorem exists_nhds_join (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) {B : Set (BClass H)} (hB : B.Finite) {O : Set (BldSpace δ)} (hO : IsOpen O)
    (h : ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls ∈ B → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ O) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ (v' u' : Building H 3 (δ.δ 0).δ) (hv' : v'.data.top = 0) (hu' : u'.data.top = 0) (M : PMatching v' u'), (∀ x, ¬ v'.data.IsTrivialCyl x) → (∀ x, ¬ u'.data.IsTrivialCyl x) →
      buildingClass δ v' ∈ E → buildingClass δ u' ∈ F → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M).HasSphere → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M).cls ∈ B → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M) ∈ O := by
  have : TopologicalSpace.MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  have fc : FirstCountableTopology (BldSpace δ) := by
    let _ := TopologicalSpace.metrizableSpaceMetric (BldSpace δ)
    infer_instance
  have cv' : (@nhds (BldSpace δ) _ (buildingClass δ v)).IsCountablyGenerated := fc.nhds_generated_countable _
  have cu' : (@nhds (BldSpace δ) _ (buildingClass δ u)).IsCountablyGenerated := fc.nhds_generated_countable _
  -- one class
  have key : ∀ b : BClass H, b ∈ B → ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ (v' u' : Building H 3 (δ.δ 0).δ) (hv' : v'.data.top = 0) (hu' : u'.data.top = 0) (M : PMatching v' u'), (∀ x, ¬ v'.data.IsTrivialCyl x) → (∀ x, ¬ u'.data.IsTrivialCyl x) →
      buildingClass δ v' ∈ E → buildingClass δ u' ∈ F → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M).HasSphere → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M).cls = b → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M) ∈ O := fun b hb => by
    by_contra hno
    push Not at hno
    obtain ⟨E, hE⟩ := (@nhds (BldSpace δ) _ (buildingClass δ v)).exists_antitone_basis
    obtain ⟨F, hF⟩ := (@nhds (BldSpace δ) _ (buildingClass δ u)).exists_antitone_basis
    choose vs us tv tu Ms mv mu ev eu hs hcl hα using fun i => hno (E i) (hE.1.mem_of_mem trivial) (F i) (hF.1.mem_of_mem trivial)
    let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
    have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    obtain ⟨M, p1, p2⟩ := exists_limit_join h𝒰 hv hu nv nu tv tu mv mu Ms ((hE.tendsto ev).mono_left h𝒰) ((hF.tendsto eu).mono_left h𝒰) hs hcl
    obtain ⟨i, hi⟩ := (p1.eventually (hO.mem_nhds (h M (p2 ▸ hb)))).exists
    exact hα i hi
  choose! E hE F hF hEF using key
  exact ⟨⋂ b ∈ B, E b, (biInter_mem hB).2 hE, ⋂ b ∈ B, F b, (biInter_mem hB).2 hF, fun v' u' hv' hu' M mv mu h1 h2 h3 h4 => hEF _ h4 v' u' hv' hu' M mv mu (mem_iInter₂.1 h1 _ h4) (mem_iInter₂.1 h2 _ h4) h3 rfl⟩

end SFT
