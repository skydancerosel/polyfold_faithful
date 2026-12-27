import SFT.Perturbation.SameShapeReach
import SFT.Perturbation.DecompositionForms

/-!
# The pairs and the punctures of a decomposition near the identity

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `IsNearDec`: an exact decomposition of a building near the centre which carries the circles around the ends into the thin sets.
* **`IsNearDec.isAdapted`**: the ends are paired as in `p`, and the discs contain no punctures but their centres.
* `IsNearDec.glued_iff`, `IsNearDec.zero`, **`IsNearDec.center`**: two such decompositions have the same glued pairs, and the ends at which nothing is glued go to the same punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric Relation
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-! ## 1. The chains which are glued -/

/-- The points which are joined to `z` by pairs of trivial cylinders and by interface pairs which are glued in `x`. -/
def fineJoined (x : X.Sp 0) (z z' : (NodedSurface.sigma X.Y).S) : Prop :=
  ReflTransGen (fun a b => ((X.B.IsIface a b ∨ X.B.IsIface b a) ∧ (gluePar x.1).at' a ≠ 0) ∨ X.B.IsCylPair a b ∨ X.B.IsCylPair b a) z z'

section Fine

variable {x : X.Sp 0} {z z' w : (NodedSurface.sigma X.Y).S}

theorem iface_nodes (h : X.B.IsIface z z' ∨ X.B.IsIface z' z) : s(z, z') ∈ (NodedSurface.sigma X.Y).nodes := h.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1

theorem fineJoined.toJoined (h : fineJoined x z z') : CylJoined X.B z z' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.imp (fun h => h.1) id)

theorem isPunctClass_fine (x : X.Sp 0) (z : (NodedSurface.sigma X.Y).S) : IsPunctClass x (fineJoined x z) where
  iface _ _ h h0 h1 := h1.tail (Or.inl ⟨h, h0⟩)
  cyl _ _ h h1 := h1.tail (Or.inr h)

theorem isPunctClass_joined (x : X.Sp 0) (z : (NodedSurface.sigma X.Y).S) : IsPunctClass x (CylJoined X.B z) where
  iface _ _ h _ h1 := h1.tail (Or.inl h)
  cyl _ _ h h1 := h1.tail (Or.inr h)

/-- Punctures which are not glued. -/
theorem fine_eq (hz : ¬ X.B.IsTrivialCyl z) (h1 : ∀ v, X.B.IsIface z' v ∨ X.B.IsIface v z' → (gluePar x.1).at' z' = 0) (h2 : ∀ v, X.B.IsIface w v ∨ X.B.IsIface v w → (gluePar x.1).at' w = 0)
    (h : fineJoined x z z') (h' : fineJoined x z w) : z' = w :=
  eq_of_joined_ends (r := fun a b => (X.B.IsIface a b ∨ X.B.IsIface b a) ∧ (gluePar x.1).at' a ≠ 0) (s := fun a b => X.B.IsCylPair a b ∨ X.B.IsCylPair b a) (fun _ _ _ h h' => X.hB.iface_unique h.1 h'.1) (fun _ _ _ => X.hB.cylPair_unique)
    (fun _ _ h => ⟨h.1.symm, by rw [← (gluePar x.1).at_eq_of_mem_nodes (iface_nodes h.1)]; exact h.2⟩) (fun _ _ => Or.symm) (not_cylPair_of hz) (fun v h => h.2 (h1 v h.1)) (fun v h => h.2 (h2 v h.1)) h h'

/-- Between two points off the trivial cylinders there is no puncture which is not glued. -/
theorem fine_not (hz : ¬ X.B.IsTrivialCyl z) (h1 : ∀ v, X.B.IsIface z' v ∨ X.B.IsIface v z' → (gluePar x.1).at' z' = 0) (hw : ¬ X.B.IsTrivialCyl w) (h : fineJoined x z z') (h' : fineJoined x z w) : w = z :=
  not_joined_ends (r := fun a b => (X.B.IsIface a b ∨ X.B.IsIface b a) ∧ (gluePar x.1).at' a ≠ 0) (s := fun a b => X.B.IsCylPair a b ∨ X.B.IsCylPair b a) (fun _ _ _ h h' => X.hB.iface_unique h.1 h'.1) (fun _ _ _ => X.hB.cylPair_unique)
    (fun _ _ h => ⟨h.1.symm, by rw [← (gluePar x.1).at_eq_of_mem_nodes (iface_nodes h.1)]; exact h.2⟩) (fun _ _ => Or.symm) (not_cylPair_of hz) (fun v h => h.2 (h1 v h.1)) (not_cylPair_of hw) h h'

/-- A chain which ends at a free puncture does not contain two points off the trivial cylinders. -/
theorem joined_free (hz : ¬ X.B.IsTrivialCyl z) (h1 : z' ∈ X.B.neg ∪ X.B.pos) (hw : ¬ X.B.IsTrivialCyl w) (h : CylJoined X.B z z') (h' : CylJoined X.B z w) : w = z :=
  not_joined_ends (r := fun a b => X.B.IsIface a b ∨ X.B.IsIface b a) (s := fun a b => X.B.IsCylPair a b ∨ X.B.IsCylPair b a) (fun _ _ _ => X.hB.iface_unique) (fun _ _ _ => X.hB.cylPair_unique) (fun _ _ => Or.symm) (fun _ _ => Or.symm)
    (not_cylPair_of hz) (fun _ h => disjoint_left.1 X.hB.free_nodal (h1.elim (fun h => Or.inl (Or.inl h)) Or.inr) ⟨_, iface_nodes h, Sym2.mem_mk_left _ _⟩) (not_cylPair_of hw) h h'

/-- Being joined in `p`, in terms of the chart. -/
theorem joined_iff (e e' : chartEnds Xb) : Joined Φb e.1 e'.1 ↔ e ≠ e' ∧ CylJoined X.B (placeOf Φ Φb e.1) (placeOf Φ Φb e'.1) := by
  have h1 : CylJoined X.B (placeOf Φ Φb e.1) (placeOf Φ Φb e'.1) ↔ CylJoined p.data (ptAt Φb e.1.1 e.1.2) (ptAt Φb e'.1.1 e'.1.2) := by
    rw [← readIso_placeOf Φ Φb e.1, ← readIso_placeOf Φ Φb e'.1]
    exact ((readIso Φ).cylJoined_iff).symm
  rw [h1]
  exact and_congr_left fun _ => not_congr Subtype.ext_iff.symm

end Fine

/-! ## 2. Decompositions near the identity -/

variable {ρ : EndStraightening H} {L σ ε₀ : ℝ} {db : p.floorPieces → DiscFam δ} {β : p.floorPieces → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ} {x : X.Sp 0} {hx : x ∈ X.O} {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O}

/-- **An exact decomposition near the identity** of a building near the centre. -/
structure IsNearDec (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (σ ε₀ : ℝ) (D : Decomposition ρ L db β α) (Ψ₀ : Building.Iso α (X.glued x hx))
    (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))) (N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)) : Prop where
  centre : IsNearCentre Φ Φb σ ε₀ x hx
  σ_nonneg : 0 ≤ σ
  L_pos : 0 < L
  L_large : Real.exp (-2 * Real.pi * (L + 4)) < 1 / 25000
  L_large' : Real.exp (-2 * Real.pi * (L + 1)) < 1 / 2000
  ratio : D.HasRatio Ψ σ
  exact : D.IsExact N
  thin : IsThin (T := (X.glued x hx).dom.S) (fun i e => X.pr x '' thinSet Φ Φb σ i e) (fun y => Ψ₀.φ.φ (D.Θ y)) (endPt Ψ) (baseRad σ)

namespace IsNearDec

variable {D : Decomposition ρ L db β α} {Ψ₀ : Building.Iso α (X.glued x hx)} {Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))} {N : ∀ b, ∀ y : (β b).dom.S, Set (CoordAt (β b).dom y)} (h : IsNearDec Φ Φb σ ε₀ D Ψ₀ Ψ N)
include h

theorem neckData : NeckData (endDiscs D.φ) D.𝔓 (D.r * Real.exp (-2 * Real.pi * (L + 4))) (fun y => Ψ₀.φ.φ (D.Θ y)) (Ψ₀.φ.φ '' D.R) (endAt Ψ) (endPt Ψ) (fun e w => ⟨e.1.1, (D.φ (endAt Ψ e)).symm w⟩) (Real.exp σ) (baseRad σ) :=
  h.ratio.neckData h.σ_nonneg h.L_large h.exact Ψ₀

/-- The connected set at the end `e`. -/
def necks : Necks (fun e => X.pr x '' thinSet Φ Φb σ 1 e) (fun e => X.pr x '' thinSet Φ Φb σ 3 e) := h.neckData.necks h.thin

/-- An end at which nothing is glued lies in the connected set. -/
theorem end_mem {e : chartEnds Xb} (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) : Ψ₀.φ.φ (D.Θ (endAt Ψ e)) ∈ h.necks.M e := by
  have h1 := h.neckData.zero_mem h.thin hg
  rwa [endPt_zero] at h1

/-- Punctures in the connected set at `e`. -/
theorem reaches {e : chartEnds Xb} {t : (X.glued x hx).dom.S} (ht : t ∈ h.necks.M e) (hp : t ∈ (X.glued x hx).data.punct) : Reaches x hx (fineJoined x (placeOf Φ Φb e.1)) t :=
  h.centre.reaches (isPunctClass_fine x _) (h.necks.conn_M e) (h.necks.off_M e) (e := e) .refl (h.necks.meets e) ht hp

theorem fine_partner (e : chartEnds Xb) : fineJoined x (placeOf Φ Φb e.1) (placeOf Φ Φb (h.neckData.partner e).1) :=
  h.centre.mem_end h.σ_nonneg (isPunctClass_fine x _) (h.necks.conn_M e) (h.necks.off_M e) (e := e) .refl (h.necks.meets e) (h.necks.meets_s e)

theorem end_dom {e : chartEnds Xb} (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) : endAt Ψ e ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ := by
  have h1 := h.neckData.mem_dom (e := e) (ζ := 0) (by rw [norm_zero]; exact (h.neckData.rad_pos 4).le) fun h' => absurd h' hg
  rwa [endPt_zero] at h1

/-- An end at which nothing is glued is identified with no other point. -/
theorem eq_end {e : chartEnds Xb} (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) {y : Σ b, (β b).dom.S} (hy : y ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ) (h1 : D.Θ y = D.Θ (endAt Ψ e)) : y = endAt Ψ e := by
  rcases (h.neckData.glue.eq_iff _ (h.end_dom hg) y hy).1 (congrArg Ψ₀.φ.φ h1.symm) with h2 | ⟨e', he, h0, h2, -⟩
  · exact h2.symm
  · obtain ⟨e', rfl⟩ := h.neckData.ε_onto e' he
    have h3 : endAt Ψ e ∈ (endDiscs D.φ).D (endAt Ψ e) := by
      have h4 := h.neckData.k_mem e 0 (by rw [norm_zero]; exact one_pos)
      have h5 := h.neckData.zero e
      rw [endPt_zero] at h5
      have h6 := h4.1
      rw [show (⟨e.1.1, (D.φ (endAt Ψ e)).symm 0⟩ : Σ b, (β b).dom.S) = endAt Ψ e from h5] at h6
      exact h6
    obtain rfl := h.neckData.disj _ _ _ h3 h2.1
    exact absurd ⟨he, h0⟩ hg

theorem end_punct {e : chartEnds Xb} (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) : D.Θ (endAt Ψ e) ∈ α.data.punct := by
  by_cases hA : endAt Ψ e ∈ D.𝔓.A
  · have h0 : D.𝔓.c (endAt Ψ e) = 0 := by by_contra h0; exact hg ⟨hA, h0⟩
    have h1 := h.exact.joined _ hA h0
    have h2 := D.gluing.pairs.mem _ hA
    obtain ⟨e', he'⟩ := h.neckData.ε_onto _ h2
    have hg' : ¬ (endAt Ψ e' ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e') ≠ 0) := fun h3 => h3.2 (by rw [he', D.gluing.pairs.c_σ _ hA, h0])
    exact h1.symm.mem_punct_of α.isBuilding fun h3 => D.gluing.pairs.ne _ hA (he' ▸ h.eq_end hg (h.end_dom hg') (he' ▸ h3.symm))
  · exact D.free _ _ (endAt_mem Ψ e) hA

theorem reaches_end {e : chartEnds Xb} (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) : Reaches x hx (fineJoined x (placeOf Φ Φb e.1)) (Ψ₀.φ.φ (D.Θ (endAt Ψ e))) :=
  h.reaches (h.end_mem hg) ((Ψ₀.mem_punct _).2 (h.end_punct hg))

variable [CompactSpace Q]

/-- **An end which is paired** is paired with an end to which it is joined in `p`. -/
theorem exists_joined {e : chartEnds Xb} (hA : endAt Ψ e ∈ D.𝔓.A) : ∃ e' : chartEnds Xb, endAt Ψ e' = D.𝔓.σ (endAt Ψ e) ∧ Joined Φb e.1 e'.1 := by
  have hne : ∀ e' : chartEnds Xb, endAt Ψ e' = D.𝔓.σ (endAt Ψ e) → e ≠ e' := fun e' h1 h2 => D.gluing.pairs.ne _ hA (by rw [← h1, h2])
  by_cases h0 : D.𝔓.c (endAt Ψ e) = 0
  · have hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0) := fun h1 => h1.2 h0
    obtain ⟨e', he'⟩ := h.neckData.ε_onto _ (D.gluing.pairs.mem _ hA)
    have hg' : ¬ (endAt Ψ e' ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e') ≠ 0) := fun h3 => h3.2 (by rw [he', D.gluing.pairs.c_σ _ hA, h0])
    refine ⟨e', he', (joined_iff (Φ := Φ) e e').2 ⟨hne e' he', ?_⟩⟩
    obtain ⟨z, a1, a2, a3, a4⟩ := h.reaches_end hg
    obtain ⟨z', b1, b2, b3, b4⟩ := h.reaches_end hg'
    have h1 : CylJoined (X.glued x hx).data (Ψ₀.φ.φ (D.Θ (endAt Ψ e))) (Ψ₀.φ.φ (D.Θ (endAt Ψ e'))) := by
      rw [he']; exact Ψ₀.cylJoined (h.exact.joined _ hA h0)
    obtain ⟨w, c1, c2, c3, c4⟩ := h.centre.reaches_joined (isPunctClass_joined x (placeOf Φ Φb e.1)) (fun _ _ h h' => h'.tail (Or.inl h)) ⟨z, a1, a2, a3, a4.toJoined⟩ h1
    obtain rfl := eq_of_pr_eq_punct (Or.inl c1) c2 b2 (c3.trans b3.symm)
    exact c4.trans b4.toJoined.symm
  · have he' := h.neckData.ε_partner ⟨hA, h0⟩
    exact ⟨_, he', (joined_iff (Φ := Φ) e _).2 ⟨hne _ he', (h.fine_partner e).toJoined⟩⟩

/-- An end which is not paired is joined to no other end. -/
theorem not_joined {e : chartEnds Xb} (hA : endAt Ψ e ∉ D.𝔓.A) (e' : chartEnds Xb) : ¬ Joined Φb e.1 e'.1 := fun hj => by
  obtain ⟨h1, h2⟩ := (joined_iff (Φ := Φ) e e').1 hj
  obtain ⟨y, hy, h3⟩ := h.exact.free _ _ (endAt_mem Ψ e) hA
  obtain ⟨z, a1, a2, a3, a4⟩ := h.reaches_end fun h' => hA h'.1
  obtain ⟨w, c1, c2, c3, c4⟩ := h.centre.reaches_joined (isPunctClass_joined x (placeOf Φ Φb e.1)) (fun _ _ h h' => h'.tail (Or.inl h)) ⟨z, a1, a2, a3, a4.toJoined⟩ (Ψ₀.cylJoined h3)
  have h4 : Ψ₀.φ.φ y ∈ X.pr x '' (X.B.neg ∪ X.B.pos) := by rw [← free_glued hx]; exact image_free Ψ₀ hy
  obtain ⟨w', d1, d2⟩ := h4
  obtain rfl := eq_of_pr_eq_punct (Or.inl c1) c2 (MultiDisks.core_subset_dom (free_mem_core d1 _)) (c3.trans d2.symm)
  exact h1 (Subtype.ext (placeOf_injective Φ Φb (joined_free (placeOf_not_trivial Φ Φb _) d1 (placeOf_not_trivial Φ Φb _) c4 h2)).symm)

/-- **The discs contain no punctures but the images of their centres.** -/
theorem punct (hρ : IsStraightening ρ) {b : p.floorPieces} {y : (β b).dom.S} (hy : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4)) (hp : y ∉ (β b).data.punct) : D.Θ ⟨b, y⟩ ∉ α.data.punct := by
  by_cases h1 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 1)
  · exact h.exact.notMem_punct h.L_pos hρ h1 hp
  have h2 : ∃ e ∈ freeEnds β, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ (endDiscs D.φ).D e ∧ ‖(endDiscs D.φ).h e ⟨b, y⟩‖ ≤ Real.exp (-2 * Real.pi * (L + 1)) := by
    by_contra h2
    push Not at h2
    exact h1 fun e he hye => h2 e he hye
  obtain ⟨e, he, hye, h2⟩ := h2
  obtain ⟨e, rfl⟩ := exists_endAt Ψ he
  have h3 := hy _ he hye
  obtain ⟨w, hw, hwy⟩ := h.neckData.k_onto e _ hye
  have h4 := (h.neckData.k_mem e w hw).2
  rw [hwy] at h4
  rw [h4] at h2 h3
  have h5 : w ∈ h.neckData.ann e := by
    refine ⟨h2.trans_lt (h.L_large'.trans ?_), fun h6 => ?_⟩
    · have h6 : 2.2 * Real.exp σ * (baseRad σ * 5 ^ 1) = 2.2 * 5 / (4 * 5 ^ 5) := by
        unfold baseRad
        have := (Real.exp_pos σ).ne'
        field_simp
      rw [h6]; norm_num
    · exact ((h.neckData.c_lt h6.1).trans_le (mul_le_of_le_one_left (Real.exp_pos _).le D.r_lt.le)).le.trans h3.le
  have h6 : Ψ₀.φ.φ (D.Θ ⟨b, y⟩) ∈ h.necks.M e := Or.inl ⟨_, ⟨w, h5, hwy⟩, rfl⟩
  have h7 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.𝔓.dom (endDiscs D.φ) (D.r * Real.exp (-2 * Real.pi * (L + 4))) univ := hwy ▸ h.neckData.ann_dom h5
  intro h8
  obtain ⟨z, a1, a2, a3, a4⟩ := h.reaches h6 ((Ψ₀.mem_punct _).2 h8)
  have a5 : ∀ v, X.B.IsIface z v ∨ X.B.IsIface v z → (gluePar x.1).at' z = 0 := fun v hv => punct_at_eq_zero a2 ⟨_, iface_nodes hv, Sym2.mem_mk_left _ _⟩
  by_cases hg : endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0
  · have h9 := fine_not (placeOf_not_trivial Φ Φb _) a5 (placeOf_not_trivial Φ Φb _) a4 (h.fine_partner e)
    have h10 : h.neckData.partner e = e := Subtype.ext (placeOf_injective Φ Φb h9)
    exact (h.neckData.partner_eq_iff.1 h10) hg
  · obtain ⟨z', b1, b2, b3, b4⟩ := h.reaches_end hg
    have b5 : ∀ v, X.B.IsIface z' v ∨ X.B.IsIface v z' → (gluePar x.1).at' z' = 0 := fun v hv => punct_at_eq_zero b2 ⟨_, iface_nodes hv, Sym2.mem_mk_left _ _⟩
    obtain rfl := fine_eq (placeOf_not_trivial Φ Φb _) a5 b5 a4 b4
    have h9 := h.eq_end hg h7 (Ψ₀.φ.φ.injective (a3.symm.trans b3))
    have h10 : (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ freeEnds β := h9 ▸ endAt_mem Ψ e
    exact hp (h10.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))

/-- **The decomposition is adapted to `p`.** -/
theorem isAdapted (hρ : IsStraightening ρ) : D.IsAdapted Φb Ψ where
  mem e he := by
    refine ⟨fun hA => ?_, fun ⟨e', he', hj⟩ => ?_⟩
    · obtain ⟨e', -, h2⟩ := h.exists_joined (e := ⟨e, he⟩) hA
      exact ⟨e'.1, e'.2, h2⟩
    · by_contra hA
      exact h.not_joined (e := ⟨e, he⟩) hA ⟨e', he'⟩ hj
  partner e he e' he' hj := by
    have hA : endAt Ψ ⟨e, he⟩ ∈ D.𝔓.A := by
      by_contra hA
      exact h.not_joined (e := ⟨e, he⟩) hA ⟨e', he'⟩ hj
    obtain ⟨e'', h1, h2⟩ := h.exists_joined hA
    have h3 : e' = e''.1 := (isEndPairing_joined Φb).unique e e' e''.1 hj h2
    subst h3
    exact h1.symm
  punct b y hy hp := h.punct hρ hy hp

/-! ## 3. Two decompositions -/

section Two

variable {L' : ℝ} {db' : p.floorPieces → DiscFam δ} {β' : p.floorPieces → Building H 3 (δ.δ 0).δ} {α' : Building H 3 (δ.δ 0).δ} {q' : ∀ b, (Xb b).Sp 0} {hq' : ∀ b, q' b ∈ (Xb b).O}
  {D' : Decomposition ρ L' db' β' α'} {Ψ₀' : Building.Iso α' (X.glued x hx)} {Ψ' : ∀ b, Building.Iso (β' b) ((Xb b).glued (q' b) (hq' b))} {N' : ∀ b, ∀ y : (β' b).dom.S, Set (CoordAt (β' b).dom y)} (h' : IsNearDec Φ Φb σ ε₀ D' Ψ₀' Ψ' N')
include h'

omit [CompactSpace Q] in
theorem glued_iff (e : chartEnds Xb) : (endAt Ψ' e ∈ D'.𝔓.A ∧ D'.𝔓.c (endAt Ψ' e) ≠ 0) ↔ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0) := h.neckData.glued_iff h'.neckData h.thin h'.thin e

/-- **The same necks are glued.** -/
theorem zero (hρ : IsStraightening ρ) (e : chartEnds Xb) (hA : endAt Ψ e ∈ D.𝔓.A) : D'.𝔓.c (endAt Ψ' e) = 0 ↔ D.𝔓.c (endAt Ψ e) = 0 := by
  have hA' : endAt Ψ' e ∈ D'.𝔓.A := ((h'.isAdapted hρ).mem e.1 e.2).2 (((h.isAdapted hρ).mem e.1 e.2).1 hA)
  have h1 := h.glued_iff h' e
  rw [and_iff_right hA, and_iff_right hA'] at h1
  exact not_iff_not.1 h1

omit [CompactSpace Q] in
/-- **The ends at which nothing is glued** go to the same punctures. -/
theorem center (e : chartEnds Xb) (hg : ¬ (endAt Ψ e ∈ D.𝔓.A ∧ D.𝔓.c (endAt Ψ e) ≠ 0)) : Ψ₀'.φ.φ (D'.Θ (endAt Ψ' e)) = Ψ₀.φ.φ (D.Θ (endAt Ψ e)) := by
  obtain ⟨z, a1, a2, a3, a4⟩ := h.reaches_end hg
  obtain ⟨z', b1, b2, b3, b4⟩ := h'.reaches_end fun h1 => hg ((h.glued_iff h' e).1 h1)
  rw [← a3, ← b3]
  exact congrArg (X.pr x) (fine_eq (placeOf_not_trivial Φ Φb _) (fun v hv => punct_at_eq_zero b2 ⟨_, iface_nodes hv, Sym2.mem_mk_left _ _⟩) (fun v hv => punct_at_eq_zero a2 ⟨_, iface_nodes hv, Sym2.mem_mk_left _ _⟩) b4 a4)

end Two

end IsNearDec

end SFT
