import SFT.Building.PiecesNearThrough
import SFT.Building.DropCylinderAngle

/-!
# Orbit cylinders with coordinate discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 8 (trivial cylinders, small disc structures).  The argument is ours.

* **`CylDiscs.of_cylCoord`**: on a sphere with exactly two punctures, with a coordinate `w` which takes all values in `ℂ \ {0}` between them, discs of the form `{|w| ≤ r₁}`, `{|w| ≥ r₂}` satisfy `CylDiscs`.
* **`exists_mapOf_cyl`**: the map of an orbit cylinder in this coordinate is a trivial cylinder over the orbit at the interface.
* **`FamConv.exists_end_orbitCyl_up`**, **`FamConv.exists_end_orbitCyl_down`**: the convergence of the pieces at one interface for orbit cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- The inverse of a holomorphic coordinate is smooth. -/
lemma contMDiff_symm_of_univ {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : X.IsHolChart φ x) (ht : φ.target = univ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm := fun z =>
  h.smooth_symm z (by rw [ht]; exact mem_univ _)

/-- The discs at `x` and `z₁` are coordinate discs: in the polar coordinates of `φ` at `x` and `φ'` at `z₁` they begin at `d₁` and `d₂`. -/
structure IsCoordDiscs (𝔅 : BuildingDisks B) (x z₁ : (NodedSurface.sigma Y).S) (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℝ × ℝ) : Prop where
  low : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart x) p = (NodedSurface.sigma Y).polar φ (p + d₁)
  up : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart z₁) p = (NodedSurface.sigma Y).polar φ' (p + d₂)

/-- The lengths in polar coordinates agree at equal points. -/
lemma polar_fst_eq {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} (ht : φ.target = univ) {p q : ℝ × ℝ} (h : X.polar φ p = X.polar φ q) : p.1 = q.1 :=
  (expPolar_injOn (φ.symm.injOn (by rw [φ.symm_source, ht]; exact mem_univ _) (by rw [φ.symm_source, ht]; exact mem_univ _) h)).1

/-- The points of the cylinder lie in the component and are different from the two punctures. -/
lemma cylCoord_mem {X : NodedSurface} {x z₁ : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord x z₁ φ φ' ∨ X.IsCylCoord z₁ x φ' φ) :
    ∀ p, X.polar φ' p ∈ connectedComponent x ∧ X.polar φ' p ≠ x ∧ X.polar φ' p ≠ z₁ := by
  have hneg : ∀ p, X.polar φ p = X.polar φ' (-p) := fun p => by
    rcases hc with h | h
    · rw [h.polar_neg, neg_neg]
    · exact h.polar_neg p
  have key : ∀ {a b : X.S} {ψ ψ' : OpenPartialHomeomorph X.S ℂ}, X.IsCylCoord a b ψ ψ' → ∀ p, X.polar ψ p ∈ connectedComponent a ∧
      X.polar ψ p ≠ a ∧ X.polar ψ p ≠ b := fun {a b ψ ψ'} h p => by
    have h1 : X.polar ψ p ∈ ψ.source := ψ.map_target (by rw [h.target]; exact mem_univ _)
    have h2 := h1
    rw [h.source] at h2
    refine ⟨h2.1, fun h3 => expPolar_ne_zero p ?_, h2.2⟩
    have h4 : ψ (X.polar ψ p) = expPolar p := ψ.right_inv (by rw [h.target]; exact mem_univ _)
    rw [← h4, h3, h.pos.2.1]
  intro p
  rcases hc with h | h
  · rw [h.polar_neg]; exact key h _
  · obtain ⟨h1, h2, h3⟩ := key h p
    have h4 : x ∈ connectedComponent z₁ := by
      have h5 : IsPreconnected (range φ.symm) := isPreconnected_range (contMDiff_symm_of_univ h.neg h.target').continuous
      have h6 : x ∈ range φ.symm := ⟨0, by rw [← h.neg.2.1]; exact φ.left_inv h.neg.1⟩
      rw [connectedComponent_eq h1]
      exact h5.subset_connectedComponent ⟨expPolar (-p), by change X.polar φ (-p) = _; rw [hneg, neg_neg]⟩ h6
    exact ⟨by rwa [connectedComponent_eq h4] at h1, h3, h2⟩

/-- **Coordinate discs on a cylinder.**  Here `x`, `z₁` are the only punctures and nodal points on their component. -/
theorem CylDiscs.of_cylCoord {𝔅 : BuildingDisks B} {x z₁ : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) (hz : z₁ ∈ (endSystem δ hB).pts)
    (honly : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent x → y = x ∨ y = z₁) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}
    (hc : (NodedSurface.sigma Y).IsCylCoord x z₁ φ φ' ∨ (NodedSurface.sigma Y).IsCylCoord z₁ x φ' φ) {d₁ d₂ : ℝ × ℝ} (hd : IsCoordDiscs 𝔅 x z₁ φ φ' d₁ d₂) :
    CylDiscs hB 𝔅 x z₁ (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) (d₁ + d₂) := by
  have hne : x ≠ z₁ := by
    have key : ∀ {a b : (NodedSurface.sigma Y).S} {ψ ψ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}, (NodedSurface.sigma Y).IsCylCoord a b ψ ψ' → a ≠ b := fun h => (h.source ▸ h.pos.1).2
    rcases hc with h | h
    exacts [key h, (key h).symm]
  have hx' := (mem_pts_iff hB).1 hx
  have hz' := (mem_pts_iff hB).1 hz
  have hneg : ∀ p, (NodedSurface.sigma Y).polar φ p = (NodedSurface.sigma Y).polar φ' (-p) := fun p => by
    rcases hc with h | h
    · rw [h.polar_neg, neg_neg]
    · exact h.polar_neg p
  have ht' : φ'.target = univ := by rcases hc with h | h; exacts [h.target', h.target]
  have hh' : (NodedSurface.sigma Y).IsHolChart φ' z₁ := by rcases hc with h | h; exacts [h.neg, h.pos]
  have hcomp := cylCoord_mem hc
  have low : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart x) p = (NodedSurface.sigma Y).polar φ' (-p - d₁) := fun p hp => by rw [hd.low p hp, hneg]; congr 1; abel
  have up : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart z₁) p = (NodedSurface.sigma Y).polar φ' (p + (d₁ + d₂) - d₁) := fun p hp => by rw [hd.up p hp]; congr 1; abel
  have fdisc : ∀ {y : (NodedSurface.sigma Y).S} {p : ℝ × ℝ}, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart y) p ∈ (𝔅.chart y).symm '' closedBall 0 1 := fun {y p} hp =>
    ⟨expPolar p, mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), rfl⟩
  have hnn : 0 ≤ d₁.1 + d₂.1 := by
    by_contra h
    refine disjoint_left.1 (𝔅.disjoint_disc hx' hz' hne) (fdisc (p := -(d₁ + d₂)) (by change 0 ≤ -(d₁.1 + d₂.1); linarith)) ?_
    rw [low _ (by change 0 ≤ -(d₁.1 + d₂.1); linarith), show -(-(d₁ + d₂)) - d₁ = (0 : ℝ × ℝ) + (d₁ + d₂) - d₁ by abel, ← up 0 le_rfl]
    exact fdisc le_rfl
  refine ⟨?_, fun s t => ?_, hnn, low, up, fun p hp hp' hmem => ?_, fun p => ?_⟩
  · exact (contMDiff_symm_of_univ hh' ht').comp ((p1wi_contDiff_expPolar.comp (contDiff_id.sub contDiff_const)).contMDiff)
  · have h := expPolar_add_int (s - d₁.1) (t - d₁.2) 1
    refine congrArg φ'.symm ?_
    refine Eq.trans (congrArg expPolar ?_) h
    exact Prod.ext rfl (by change t + 1 - d₁.2 = t - d₁.2 + ((1 : ℤ) : ℝ); push_cast; ring)
  · obtain ⟨y, hy, w, hw, e⟩ := mem_iUnion₂.1 hmem
    have hy := (endSystem δ hB).finite_pts.mem_toFinset.1 hy
    have hch := 𝔅.isHolChart ((mem_pts_iff hB).1 hy)
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (Necks.exp_le_one zero_le_two) hw
    have hyc : y ∈ connectedComponent x := by
      have h1 : IsPreconnected ((𝔅.chart y).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart y).continuousOn_symm.mono hch.2)
      have h2 : y ∈ (𝔅.chart y).symm '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, by rw [← hch.1.2.1]; exact (𝔅.chart y).left_inv hch.1.1⟩
      rw [connectedComponent_eq (hcomp (p - d₁)).1]
      exact h1.subset_connectedComponent (x := (NodedSurface.sigma Y).polar φ' (p - d₁)) ⟨w, hw1, e⟩ h2
    have hyx := honly y hy hyc
    by_cases h0 : w = 0
    · have h1 : (NodedSurface.sigma Y).polar φ' (p - d₁) = y := by
        rw [← e, h0, ← hch.1.2.1]; exact (𝔅.chart y).left_inv hch.1.1
      rcases hyx with rfl | rfl
      · exact (hcomp _).2.1 h1
      · exact (hcomp _).2.2 h1
    · obtain ⟨q, rfl, -⟩ := GWMemoir.exists_expPolar_eq h0
      have hq : 2 ≤ q.1 := by
        have h1 := mem_closedBall_zero_iff.1 hw
        rw [GWMemoir.norm_expPolar, Real.exp_le_exp] at h1
        nlinarith [Real.pi_pos]
      rcases hyx with rfl | rfl
      · have h1 := polar_fst_eq ht' ((low q (by linarith)).symm.trans e)
        change -q.1 - d₁.1 = p.1 - d₁.1 at h1
        linarith
      · have h1 := polar_fst_eq ht' ((up q (by linarith)).symm.trans e)
        change q.1 + (d₁.1 + d₂.1) - d₁.1 = p.1 - d₁.1 at h1
        change p.1 < d₁.1 + d₂.1 + 2 at hp'
        linarith
  · exact Fin.ext (hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent (hcomp (p - d₁)).1 mem_connectedComponent)

/-- **The map of an orbit cylinder**, in the coordinate `φ'` at `z₁` (`b = true`) or in the coordinate `φ` at `x` (`b = false`) where it has the form `(T s + c, γ(k t))`. -/
theorem exists_mapOf_cyl {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) {z : IfacePair B} {P : orbits H} (hP : B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.1.reps) {c : ℝ} {ε : ℤ} {f : ℝ × ℝ → (NodedSurface.sigma Y).S} (hf : ∀ p, f p ∉ B.punct) {d : ℝ × ℝ}
    (h : ∀ p, B.a (f p) = P.1.T * (ε * (p.1 - d.1)) + c ∧ B.u (f p) = γ.1 ((P.1.k * (ε * (p.2 - d.2)) : ℝ) : S1)) :
    ∃ c' m', ∀ p, mapOf δ 𝔅 L hB v₀ (f p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (ε * perOf B z.1.1) (ε * (covOf B z.1.1 : ℤ)) c' m' p := by
  obtain ⟨γ', hγ', e⟩ := L.mem _ _ hP
  obtain ⟨θ, hθ⟩ := (P.1.mem_reps_iff hγ').1 hγ
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨c - ε * P.1.T * d.1, m - ε * P.1.k * d.2, fun p => ?_⟩
  rw [hv.1 _ (hf p), (h p).1, (h p).2, perOf_of hP, covOf_of hP]
  refine Prod.ext (by simp only [stdEnd]; ring) ?_
  change L.emb _ = L.emb (L.γ z.1.1 _)
  rw [hθ, e]
  refine congrArg (fun t => L.emb (γ'.1 t)) ?_
  change ((_ : ℝ) : S1) + ((m : ℝ) : S1) = ((_ : ℝ) : S1)
  rw [← AddCircle.coe_add]
  refine congrArg _ ?_
  push_cast; ring

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The points of the cylinder are not punctures. -/
lemma cylCoord_notMem {x z₁ : (NodedSurface.sigma Y).S} (honly : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent x → y = x ∨ y = z₁) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}
    (hc : (NodedSurface.sigma Y).IsCylCoord x z₁ φ φ' ∨ (NodedSurface.sigma Y).IsCylCoord z₁ x φ' φ) (p : ℝ × ℝ) : (NodedSurface.sigma Y).polar φ' p ∉ B.punct := fun h => by
  obtain ⟨h1, h2, h3⟩ := cylCoord_mem hc p
  rcases honly _ ((mem_pts_iff hB).2 (.inl h)) h1 with h4 | h4
  exacts [h2 h4, h3 h4]

/-- **The pieces are near at one interface, for an orbit cylinder above.**  Let `z = (x, y)` be an interface pair of the building `B`, whose upper component is a sphere with exactly the two punctures `y`, `z₁`, on which the map
of `B` is an orbit cylinder in the coordinate `φ'` at `z₁`; let the discs of the family at `y`, `z₁` be coordinate discs for `φ`, `φ'`.  If `q_i` converges to `B` and is holomorphic for `s > ℓ₀` on the end at `x`, continued
through the cylinder, then its constants and remainders on this end converge to those of `B` at `x`, in the full weighted norm. -/
theorem exists_end_orbitCyl_up [HasProperEmbedding E Q] (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) (hv : IsCenter 𝓕.𝔅 L v₀) {z : IfacePair B} {z₁ : FreePunct B} (hpos : z₁.1 ∈ B.pos)
    (horb : B.orbit z₁.1 = B.orbit z.1.1) (honly : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent z.1.2 → y = z.1.2 ∨ y = z₁.1) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}
    (hc : (NodedSurface.sigma Y).IsCylCoord z₁.1 z.1.2 φ' φ) {d₁ d₂ : ℝ × ℝ} (hd : IsCoordDiscs 𝓕.𝔅 z.1.2 z₁.1 φ φ' d₁ d₂) {P : orbits H} (hP : B.orbit z₁.1 = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {c₁ : ℝ}
    (hcyl : ∀ p : ℝ × ℝ, B.a ((NodedSurface.sigma Y).polar φ' p) = P.1.T * p.1 + c₁ ∧ B.u ((NodedSurface.sigma Y).polar φ' p) = γ.1 ((P.1.k * p.2 : ℝ) : S1)) {ℓ₀ : ℝ}
    (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.thruA z z.1.1 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i) (C.thruU z z.1.1 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i)) :
    ∃ (c m : ι → ℝ) (h : ι → (posSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).1) ∧ Tendsto m l (𝓝 ((ZSp.par v₀).1 z).2.2.1) ∧
      Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.thruA z z.1.1 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i p, L.emb (C.thruU z z.1.1 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i p)) : Tgt N) =
          stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) (c i) (m i) p + halfP (h i) (upP p) := by
  have hK := CylDiscs.of_cylCoord (iface_mem_pts z).2 ((mem_pts_iff hB).2 (.inl (PEnd.pt_mem (.inr (.inr z₁))))) honly (.inr hc) hd
  obtain ⟨c, m, hm⟩ := exists_mapOf_cyl hv (z := z) (horb ▸ hP) hγ (c := c₁) (ε := 1) (f := fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) (d := d₁) (fun p => cylCoord_notMem honly (.inr hc) _) fun p => by
    have h := hcyl (p - d₁)
    simp only [Int.cast_one, one_mul]; exact h
  exact C.exists_end_through_up hn hβ hpos horb hK (c := c) (m := m) (fun p => by rw [hm, Int.cast_one, one_mul, one_mul]) hol

/-- **The pieces are near at one interface, for an orbit cylinder below.** -/
theorem exists_end_orbitCyl_down [HasProperEmbedding E Q] (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) (hv : IsCenter 𝓕.𝔅 L v₀) {z : IfacePair B} {z₁ : FreePunct B} (hneg : z₁.1 ∉ B.pos)
    (horb : B.orbit z₁.1 = B.orbit z.1.1) (honly : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent z.1.1 → y = z.1.1 ∨ y = z₁.1) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}
    (hc : (NodedSurface.sigma Y).IsCylCoord z.1.1 z₁.1 φ φ') {d₁ d₂ : ℝ × ℝ} (hd : IsCoordDiscs 𝓕.𝔅 z.1.1 z₁.1 φ φ' d₁ d₂) {P : orbits H} (hP : B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {c₁ : ℝ}
    (hcyl : ∀ p : ℝ × ℝ, B.a ((NodedSurface.sigma Y).polar φ p) = P.1.T * p.1 + c₁ ∧ B.u ((NodedSurface.sigma Y).polar φ p) = γ.1 ((P.1.k * p.2 : ℝ) : S1)) {ℓ₀ : ℝ}
    (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.thruA z z.1.2 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i) (C.thruU z z.1.2 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i)) :
    ∃ (c m : ι → ℝ) (h : ι → (negSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).2.1) ∧
      Tendsto m l (𝓝 (((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2)) ∧ Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.thruA z z.1.2 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i p, L.emb (C.thruU z z.1.2 (fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) i p)) : Tgt N) =
          stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) (c i) (m i) p + halfN (h i) (dnP p) := by
  have hK := CylDiscs.of_cylCoord (iface_mem_pts z).1 ((mem_pts_iff hB).2 (.inl (PEnd.pt_mem (.inr (.inr z₁))))) honly (.inl hc) hd
  obtain ⟨c, m, hm⟩ := exists_mapOf_cyl hv (z := z) hP hγ (c := c₁) (ε := -1) (f := fun p => (NodedSurface.sigma Y).polar φ' (p - d₁)) (d := d₁) (fun p => cylCoord_notMem honly (.inl hc) _) fun p => by
    have h := hcyl (-(p - d₁))
    rw [← hc.polar_neg] at h
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; exact h
  exact C.exists_end_through_down hn hβ hneg horb hK (c := c) (m := m) (fun p => by rw [hm, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul]) hol

end FamConv

end SFT
