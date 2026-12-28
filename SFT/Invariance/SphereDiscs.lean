import SFT.Invariance.SphereGlued
import SFT.Invariance.ChartOffValues
import SFT.Invariance.SphereStepStatement

/-!
# The discs of the building with a constant map on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 14 and 18.

Let `r_q` replace the map on the marked sphere by the constant map `q`. A family of discs `d` defines the family `d ∘ r_q`, which does not depend on the map on the marked sphere.

* `Building.exists_sphereChart`: every building with a marked sphere is the centre of a chart which is adapted to the sphere, and the additional points of the first kind have values off a given finite set.
* `hasDiscForm_via`: if `d` has the local form near `r_q(α)`, then `d ∘ r_q` has the local form near `α`.
* **`IsDiscField.via`**: if `d` is a field of discs on `V`, then `d ∘ r_q` is a field of discs on the set of all `α` with `r_q(α) ∈ V`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open GWMemoir.Neck (expProfile IsCutoff fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Building ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q]

/-! ## 1. Charts -/

/-- **Charts adapted to the marked sphere**, whose additional points of the first kind have values off a finite set. -/
theorem Building.exists_sphereChart (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) {Z : Set Q} (hZ : Z.Finite) :
    ∃ (X : ChartData δ) (i : Fin (X.B.top + 1)), Nonempty (Building.Iso α (X.glued X.center X.center_mem)) ∧ X.IsSphereChart i ∧ X.AreaNear ∧ ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ∉ Z := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨X, -, ⟨e⟩, ht, ⟨ρ, hN⟩, hA, -, hΦ, hU, hZv⟩ := Building.exists_nat_chartData_area_anchors_off (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) δ α hZ {α.data.floor x} (fun _ => α.sphereCentres h) (fun _ _ _ => sphereCentres_nonempty h)
    (fun i hi z hz => by rw [mem_singleton_iff.1 hi]; exact h.centres_spec hx' z hz) (fun _ _ f => sphereCentres_iso h h f) Neck.isCutoff_stdCutoff
  have hlt : α.data.floor x < X.B.top + 1 := by rw [ht]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  have hm : (bld X.hB).IsMarked := h.iso e.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt
  refine ⟨X, ⟨_, hlt⟩, ⟨e.symm.trans Φ⟩, ⟨hm, ?_, fun z hz hzs => ?_, hN.split⟩, hA, hZv⟩
  · exact e.φ.injective.image_injective ((hΦ e ⟨_, hlt⟩ rfl).trans (sphereCentres_iso hm h e).symm)
  · exact h.notMem_sphereSet (hU e z hz) ((mem_sphereSet_iso e).2 hzs)

/-! ## 2. The local form -/

section Form

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

open Classical in
/-- The replacement of the values of a map on the sphere by the mean level of the anchors and the value `q`. -/
def repU (i : Fin (X.B.top + 1)) (q : Q) (u : CoreMap X) : CoreMap X := fun y => if y ∈ X.sph then (((X.A.Υ i).card : ℝ)⁻¹ * ∑ x ∈ X.A.Υ i, (u x).1, X.L.emb q) else u y

omit [CompactSpace Q] in
include hX in
theorem uOf_rep (q : Q) (p : X.Sp 0) : uOf (hX.rep q p) = repU i q (uOf p) := funext fun y => by
  unfold repU
  split_ifs with hy
  · exact mapOf_replL_mem hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2 hy
  · exact mapOf_replL_notMem hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2 hy

/-- The part of the core which determines the replaced map on `K`. -/
def repK (i : Fin (X.B.top + 1)) (K : Set (NodedSurface.sigma X.Y).S) : Set (NodedSurface.sigma X.Y).S := (K ∩ X.sphᶜ) ∪ X.A.Υ i

omit [CompactSpace Q] in
include hX in
theorem core_repK {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : Core X (repK i K) := by
  refine ⟨(hK.1.inter_right hX.marked.isClopen_sphereSet.compl.isClosed).union (X.A.Υ i).finite_toSet.isCompact, ?_⟩
  rintro x (hx | hx)
  · exact hK.2 x hx.1
  · have h1 := hX.levelPart.anchor x hx
    rintro (h2 | h2)
    · exact hX.marked.notMem_punct h1 h2
    · exact hX.marked.notMem_nodalPts h1 h2

omit [CompactSpace Q] in
theorem repU_eqOn {K : Set (NodedSurface.sigma X.Y).S} (q : Q) {u u' : CoreMap X} (h : EqOn u u' (repK i K)) : EqOn (repU i q u) (repU i q u') K := fun y hy => by
  unfold repU
  split_ifs with h1
  · exact Prod.ext (congrArg (((X.A.Υ i).card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x hx => congrArg Prod.fst (h (Or.inr hx)))) rfl
  · exact h (Or.inl ⟨hy, h1⟩)

omit [CompactSpace Q] in
include hX in
theorem isFam_repU {K : Set (NodedSurface.sigma X.Y).S} (q : Q) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {r : ℕ} {b : P → ParOf X} {u : P → CoreMap X} {p₀ : P} (h : IsFam (repK i K) r b u p₀) :
    IsFam K r b (fun p => repU i q (u p)) p₀ := by
  have hC := hX.marked.isClopen_sphereSet
  refine ⟨h.par, fun x hx => ?_⟩
  by_cases h1 : x ∈ X.sph
  · have h2 : ContDiffAt ℝ r (fun p => ((((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (u p y).1, X.L.emb q) : ℝ × RN X.N)) p₀ := by
      refine (contDiffAt_const.mul (ContDiffAt.sum fun y hy => ?_)).prodMk contDiffAt_const
      exact (h.eval (x := fun _ => y) contMDiffAt_const (Or.inr hy)).fst
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) r (fun z : P × (NodedSurface.sigma X.Y).S => ((((X.A.Υ i).card : ℝ)⁻¹ * ∑ y ∈ X.A.Υ i, (u z.1 y).1, X.L.emb q) : ℝ × RN X.N)) (p₀, x) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P)) (p₀, x) h2.contMDiffAt contMDiffAt_fst
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hC.isOpen.mem_nhds h1)] with z hz
    exact if_pos hz
  · refine (h.map x (Or.inl ⟨hx, h1⟩)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hC.compl.isOpen.mem_nhds h1)] with z hz
    exact if_neg hz

omit [CompactSpace Q] in
include hX in
/-- **The replacement preserves the smoothness on every level.** -/
theorem levelSmoothOn_repU {K : Set (NodedSurface.sigma X.Y).S} (q : Q) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {𝒰 : Set (ParOf X × CoreMap X)} {F : ParOf X → CoreMap X → W} (h : LevelSmoothOn K 𝒰 F) :
    LevelSmoothOn (repK i K) {x | (x.1, repU i q x.2) ∈ 𝒰} fun b u => F b (repU i q u) where
  dom := ⟨fun hf h0 => h.dom.isOpen (isFam_repU hX q hf) h0, fun h0 he => h.dom.congr h0 (repU_eqOn q he)⟩
  contDiffAt hr _ _ _ hf h0 := h.contDiffAt hr (isFam_repU hX q hf) h0
  eq_of_eqOn h0 he := h.eq_of_eqOn h0 (repU_eqOn q he)

/-- The identity is a coordinate. -/
theorem isCoord_id' : IsCoord fun w : ℂ => w := ⟨analyticAt_id, rfl, by simp⟩

variable {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)

omit [CompactSpace Q] in
/-- The reading depends on the disc at the point only. -/
theorem Reads.congr_disc {p : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} {hz : z ∈ X.B.neg ∪ X.B.pos} {D D' : ∀ ζ : (surf X p).S, SFT.Perturbation.DiscAt (surf X p) ζ} {k : ℂ → ℂ} (h : Reads X p hz D k) (he : D' (X.pr p z) = D (X.pr p z)) : Reads X p hz D' k := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, he.trans h2, h3⟩

set_option maxHeartbeats 2000000 in
/-- **The building of `X_q` at `ρ_q(p)`** is the building of `X` at `p` with the constant map `q` on the marked sphere. -/
theorem exists_iso_rep {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chart q hq).O) (hs : (X.glued p hp).sphereSet = X.pr p '' X.sph) (h : (X.glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q) (glued (X := hX.chart q hq) (hX.rep q p) hp'), ∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ := by
  have h1 := isBuilding hp
  have h2 := isBuilding (X := hX.chart q hq) hp'
  have h3 := exists_iso_replL (a₁ := X.B.a) (u₁ := X.B.u) (q := q) (x := p.1) hX.levelPart X.hβ (X.𝓕.agrees_parO p) X.hB (hX.hBS q) hX.exists_piece.choose_spec (fun y hy => hX.uS_notMem hy) h1 h2 h hs (hX.sphereLevel_glued hp hs h)
  exact h3

/-- A property of the points of `X_q` near the centre holds at the points `ρ_q(p)` for `p` near the centre. -/
theorem eventually_rep {P : X.Sp 0 → Prop} (h : ∀ᶠ p : X.Sp 0 in 𝓝 (hX.chart q hq).center, P p) : ∀ᶠ p in 𝓝 X.center, P (hX.rep q p) :=
  ((hX.continuous_rep q).continuousAt (x := X.center)).eventually h

set_option maxHeartbeats 2000000 in
/-- **The reading of `d ∘ r_q` in `X`** is the reading of `d` in `X_q`. -/
theorem reads_via {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural V d) (hV : IsoInvariant V) {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q p ∈ (hX.chart q hq).O) (hs : (X.glued p hp).sphereSet = X.pr p '' X.sph) (h : (X.glued p hp).IsMarked)
    (hV' : (hX.chart q hq).glued (hX.rep q p) hp' ∈ V) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {k : ℂ → ℂ}
    (hr : Reads (hX.chart q hq) (hX.rep q p) (z := z) hz (d ((hX.chart q hq).glued (hX.rep q p) hp')) k) : Reads X p hz (discVia q d (X.glued p hp)) k := by
  obtain ⟨f, hf⟩ := exists_iso_rep hX hq hp hp' hs h
  have h1 := Reads.pull (X := X) (X' := hX.chart q hq) (p := p) (p' := hX.rep q p) (z := z) (hz := hz) (z' := z) (hz' := hz) f.φ isCoord_id' (Eventually.of_forall fun w => hf _) hr
  refine Reads.congr_disc h1 ?_
  rw [discVia_apply q d h]
  refine (hd _ _ f (hV _ _ ⟨f.symm⟩ hV') (X.pr p z) ?_).symm
  have h2 : X.pr p z ∈ (X.glued p hp).data.neg ∪ (X.glued p hp).data.pos := by rw [free_glued]; exact mem_image_of_mem _ hz
  exact h2

variable [HasProperEmbedding E Q]

include hX hq in
set_option maxHeartbeats 2000000 in
/-- **The local form of `d ∘ r_q`** near the centre of a chart which is adapted to the marked sphere. -/
theorem hasDiscForm_via (R : CRRep δ) (hA : X.AreaNear) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (h : (X.glued X.center X.center_mem).IsMarked) (hV : (X.glued X.center X.center_mem).setSphere h q ∈ V)
    {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : HasDiscForm X X.center hz (discVia q d) := by
  have h0 : (hX.chart q hq).glued (hX.chart q hq).center (hX.chart q hq).center_mem ∈ V := by
    obtain ⟨f, -⟩ := exists_iso_rep hX hq X.center_mem (hX.chart q hq).center_mem (ChartData.IsSphereChart.sphereSet_center X.center_mem rfl) h
    exact hd.invariant _ _ ⟨f⟩ hV
  obtain ⟨m, K, 𝒰, l, G, k1, -, k3, k4, k5, k6⟩ := hd.form (hX.chart q hq) h0 z hz
  have k1' : Core X K := k1
  have hU : ∀ᶠ p in 𝓝 X.center, hX.rep q p ∈ (hX.chart q hq).U := (hX.continuous_rep q).continuousAt.eventually ((hX.chart q hq).isOpen_U.mem_nhds (hX.chart q hq).center_mem_U)
  have hm := (isLevelOpen_buildingClass R (isClopen_markedSet (δ := δ)).isOpen).near X (mem_markedSet.2 h)
  have hn := eventually_rep hX hq (hd.near (hX.chart q hq) h0)
  have hk := eventually_rep hX hq k6
  have hb : ∀ p : X.Sp 0, ((hX.chart q hq).𝓕.famPar (hX.rep q p), uOf (X := hX.chart q hq) (hX.rep q p)) = (X.𝓕.famPar p, repU i q (uOf p)) := fun p =>
    Prod.ext ((hX.famPar_S q (hX.rep q p)).trans rfl) (uOf_rep hX q p)
  have hb0 := hb X.center
  refine ⟨m, repK i K, {x | (x.1, repU (X := X) i q x.2) ∈ 𝒰}, fun b u => l b (repU (X := X) i q u), G, core_repK hX k1', visible_center (core_repK hX k1'), levelSmoothOn_repU hX q k3, ?_, ?_, ?_⟩
  · exact (congrArg (fun x : ParOf X × CoreMap X => x ∈ 𝒰) hb0).mp k4
  · exact (congrArg (fun x : ParOf X × CoreMap X => IsHolFam G (l x.1 x.2)) hb0).mp k5
  · filter_upwards [hU, hm, hn, hk, hA] with p a1 a2 a3 a4 a5 hp
    have hp' := hX.rep_mem_of_mem hq hp a1
    have h7 := reads_via hX hq hd.natural hd.invariant hp hp' (hX.sphereSet_glued hp (a5 hp)) (mem_markedSet.1 (a2 hp)) (a3 hp') hz (a4 hp')
    exact (congrArg (fun x : ParOf X × CoreMap X => Reads X p hz (discVia q d (X.glued p hp)) fun ζ => ζ * Complex.exp (G (l x.1 x.2, ζ))) (hb p)).mp h7

end Form

/-! ## 3. The field of discs -/

variable [HasProperEmbedding E Q]

set_option maxHeartbeats 1000000 in
/-- **If `d` is a field of discs on `V`, then `d ∘ r_q` is a field of discs on `{α | r_q(α) ∈ V}`.** -/
theorem _root_.SFT.Perturbation.IsDiscField.via (R : CRRep δ) {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : IsDiscField V d) (q : Q) : IsDiscField {α : Building H 3 (δ.δ 0).δ | ∃ h : α.IsMarked, α.setSphere h q ∈ V} (discVia q d) := by
  have hI : IsoInvariant {α : Building H 3 (δ.δ 0).δ | ∃ h : α.IsMarked, α.setSphere h q ∈ V} := by
    rintro α β ⟨f⟩ ⟨h, hα⟩
    have h' : β.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
    exact ⟨h', hd.invariant _ _ ⟨f.setSphere h h' q⟩ hα⟩
  refine .of_exists hI ?_ ?_
  · rintro α β f ⟨h, hα⟩ ζ hζ
    have h' : β.IsMarked := h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
    rw [discVia_apply q d h, discVia_apply q d h']
    exact hd.natural _ _ (f.setSphere h h' q) hα ζ hζ
  · rintro α ⟨h, hα⟩
    obtain ⟨X, i, ⟨e⟩, hX, hA, hZ⟩ := α.exists_sphereChart h (finite_singleton q)
    have hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q := fun z hz hl he => hZ z hz hl he
    obtain ⟨h1, h2⟩ := hI _ _ ⟨e⟩ ⟨h, hα⟩
    refine ⟨X, X.center, X.center_mem, ⟨e⟩, ?_, fun z hz => hasDiscForm_via hX (q := q) hq R hA hd h1 h2 hz⟩
    have h0 : (hX.chart q hq).glued (hX.chart q hq).center (hX.chart q hq).center_mem ∈ V := by
      obtain ⟨f, -⟩ := exists_iso_rep hX hq X.center_mem (hX.chart q hq).center_mem (ChartData.IsSphereChart.sphereSet_center X.center_mem rfl) h1
      exact hd.invariant _ _ ⟨f⟩ h2
    filter_upwards [(hX.continuous_rep q).continuousAt.eventually ((hX.chart q hq).isOpen_U.mem_nhds (hX.chart q hq).center_mem_U),
      (isLevelOpen_buildingClass R (isClopen_markedSet (δ := δ)).isOpen).near X (mem_markedSet.2 h1), eventually_rep hX hq (hd.near (hX.chart q hq) h0), hA] with p a1 a2 a3 a4 hp
    have hp' := hX.rep_mem_of_mem hq hp a1
    have hm := mem_markedSet.1 (a2 hp)
    obtain ⟨f, -⟩ := exists_iso_rep hX hq hp hp' (hX.sphereSet_glued hp (a4 hp)) hm
    exact ⟨hm, hd.invariant _ _ ⟨f.symm⟩ (a3 hp')⟩

end SFT
