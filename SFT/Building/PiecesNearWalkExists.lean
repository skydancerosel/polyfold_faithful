import SFT.Building.PiecesNearWalkNecks
import SFT.Building.DropCylinderChain

/-!
# Chains of trivial cylinders in a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 8 (trivial cylinders, small disc structures).  The argument is ours.

* `IsOrbitCylDiscs`: a trivial cylinder on which the map is an orbit cylinder, with coordinate discs at its two punctures.
* **`exists_cylStep`**: such a cylinder behind an interface pair is a step of a chain `IsWalk`; the orbits agree, since they agree at the two punctures of a trivial cylinder and at an interface pair.
* **`exists_walk_of_chain`**: a chain of dropped floors (`BuildingData.Chain`) is a chain `IsWalk`.
* **`exists_walk`**: behind every interface pair there is a chain which ends at a free puncture or before a component which is not a trivial cylinder.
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
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-- **An orbit cylinder with coordinate discs**: `p` is the positive and `q` the negative puncture; in a global coordinate `φ` at `p`, `φ' = 1/φ` at `q`, the map is `(T s + c, γ(k t))`, and the discs of `𝔅` at `p` and `q` are discs
around `0` in `φ` and `φ'`. This is `BuildingData.IsOrbitCyl` with a condition on the discs. -/
def IsOrbitCylDiscs (𝔅 : BuildingDisks B) (p q : (NodedSurface.sigma Y).S) : Prop :=
  ∃ φ φ', (NodedSurface.sigma Y).IsCylCoord p q φ φ' ∧ (∃ P : orbits H, B.orbit p = some P ∧ ∃ γ ∈ P.1.reps, ∃ c : ℝ, ∀ r : ℝ × ℝ,
    B.a ((NodedSurface.sigma Y).polar φ r) = P.1.T * r.1 + c ∧ B.u ((NodedSurface.sigma Y).polar φ r) = γ.1 ((P.1.k * r.2 : ℝ) : S1)) ∧ ∃ d₁ d₂, IsCoordDiscs 𝔅 p q φ φ' d₁ d₂

lemma IsOrbitCylDiscs.isOrbitCyl {𝔅 : BuildingDisks B} {p q : (NodedSurface.sigma Y).S} (h : IsOrbitCylDiscs 𝔅 p q) : B.IsOrbitCyl p q := by
  obtain ⟨φ, φ', h1, h2, -⟩ := h
  exact ⟨φ, φ', h1, h2⟩

/-- The two punctures of a trivial cylinder, in the direction `d`: `x` is where the cylinder is entered. -/
def CylDir (B : BuildingData H (NodedSurface.sigma Y)) (d : Bool) (x p : (NodedSurface.sigma Y).S) : Prop := cond d (B.IsCylPair x p) (B.IsCylPair p x)

/-- The condition on the discs, in the direction `d`. -/
def DiscsDir (𝔅 : BuildingDisks B) (d : Bool) (x p : (NodedSurface.sigma Y).S) : Prop := cond d (IsOrbitCylDiscs 𝔅 p x) (IsOrbitCylDiscs 𝔅 x p)

/-- The punctures and nodal points on a trivial cylinder. -/
lemma pts_of_cylPair (hB : B.IsBuilding 3 (δ.δ 0).δ) {q p : (NodedSurface.sigma Y).S} (h : B.IsCylPair q p) {y : (NodedSurface.sigma Y).S} (hy : y ∈ (endSystem δ hB).pts) (hc : y ∈ connectedComponent q) : y = q ∨ y = p := by
  obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := id h.2.2.2
  have hsp : ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, x ∈ connectedComponent q → x = z ∨ x = z' := fun x hx hx' => by
    have h1 : x ∈ B.special ∩ connectedComponent q := ⟨hx.elim (fun h => BuildingData.punct_subset_special h) .inr, hx'⟩
    rw [hs] at h1; exact h1
  have e1 : p = z := (hsp p (.inl (.inl h.2.1)) h.2.2.1).resolve_right fun e => disjoint_left.1 hB.disjoint_punct h.2.1 (e ▸ hz')
  have e2 : q = z' := (hsp q (.inl (.inr h.1)) mem_connectedComponent).resolve_left fun e => disjoint_left.1 hB.disjoint_punct (e ▸ hz) h.1
  rcases hsp y ((mem_pts_iff hB).1 hy) hc with h1 | h1
  exacts [.inr (h1.trans e1.symm), .inl (h1.trans e2.symm)]

/-- **An orbit cylinder behind an interface pair is a step of a chain.** -/
theorem exists_cylStep {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {z : IfacePair B} (hP : B.orbit z.1.1 = some P)
    {p : (NodedSurface.sigma Y).S} (hp : CylDir B d (dst d z) p) (hd : DiscsDir 𝔅 d (dst d z) p) : ∃ σ : Step B, σ.z = z ∧ σ.p = p ∧ IsCylStep 𝔅 L v₀ d P γ σ := by
  obtain ⟨θ, hθ⟩ := exists_rot L hP hγ
  have key : ∀ {ε : ℤ} {f : ℝ × ℝ → (NodedSurface.sigma Y).S}, (∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ (f p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (ε * perOf B z.1.1) (ε * (covOf B z.1.1 : ℤ)) c m p) →
      ((ε : ℝ) = sgn d) → (ε * (P.1.k : ℤ) = sgnK d P.1.k) → ∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ (f p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p := fun {ε f} ⟨c, m, h⟩ e1 e2 =>
    ⟨c, m + θ, fun p => by rw [h p, stdEnd_rot hθ, e1, perOf_of hP, covOf_of hP, e2]⟩
  cases d
  · -- downwards: the cylinder is entered at its positive puncture
    have hp : B.IsCylPair p z.1.1 := hp
    obtain ⟨φ, φ', hc, ⟨P', hP', γ', hγ', c, hf⟩, d₁, d₂, hdd⟩ : IsOrbitCylDiscs 𝔅 z.1.1 p := hd
    obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
    have hpp : p ∈ (endSystem δ hB).pts := (mem_pts_iff hB).2 (.inl (.inr hp.1))
    have hon : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent z.1.1 → y = z.1.1 ∨ y = p := fun y hy hy' =>
      (pts_of_cylPair hB hp hy (by rw [connectedComponent_eq hp.2.2.1]; exact hy')).symm
    refine ⟨⟨z, fun r => (NodedSurface.sigma Y).polar φ' (r - d₁), d₁ + d₂, p⟩, rfl, rfl, hP, by rw [← hp.orbit_eq hB]; exact hP, hpp, CylDiscs.of_cylCoord (iface_mem_pts z).1 hpp hon (.inl hc) hdd, key (ε := -1) ?_ (by simp [sgn]) (by simp [sgnK])⟩
    refine exists_mapOf_cyl hv hP hγ' (c := c) (d := d₁) (fun r => FamConv.cylCoord_notMem hon (.inl hc) _) fun r => ?_
    have h := hf (-(r - d₁))
    rw [← hc.polar_neg] at h
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; exact h
  · -- upwards
    have hp : B.IsCylPair z.1.2 p := hp
    obtain ⟨φ, φ', hc, ⟨P', hP', γ', hγ', c, hf⟩, d₁, d₂, hdd⟩ : IsOrbitCylDiscs 𝔅 p z.1.2 := hd
    have hPp : B.orbit p = some P := by rw [hp.orbit_eq hB, ← hB.orbit_iface _ _ z.2]; exact hP
    obtain rfl : P = P' := Option.some_injective _ (hPp.symm.trans hP')
    have hpp : p ∈ (endSystem δ hB).pts := (mem_pts_iff hB).2 (.inl (.inl hp.2.1))
    have hon : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent z.1.2 → y = z.1.2 ∨ y = p := fun y hy hy' => pts_of_cylPair hB hp hy hy'
    refine ⟨⟨z, fun r => (NodedSurface.sigma Y).polar φ (r - d₂), d₂ + d₁, p⟩, rfl, rfl, hP, hPp, hpp, CylDiscs.of_cylCoord (iface_mem_pts z).2 hpp hon (.inr hc) ⟨hdd.up, hdd.low⟩, key (ε := 1) ?_ (by simp [sgn]) (by simp [sgnK])⟩
    refine exists_mapOf_cyl hv hP hγ' (c := c) (d := d₂) (fun r => FamConv.cylCoord_notMem hon (.inr hc) _) fun r => ?_
    have h := hf (r - d₂)
    simp only [Int.cast_one, one_mul]; exact h

lemma IsWalk.append {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} {σ : Step B} (hσ : IsCylStep 𝔅 L v₀ d P γ σ) :
    ∀ {w : List (Step B)} {x : (NodedSurface.sigma Y).S}, IsWalk 𝔅 L v₀ d P γ x w (src d σ.z) → IsWalk 𝔅 L v₀ d P γ x (w ++ [σ]) σ.p
  | [], _, h => ⟨h, hσ, rfl⟩
  | _ :: _, _, h => ⟨h.1, h.2.1, h.2.2.append hσ⟩

/-- **The chains of dropped floors.**  Let the trivial cylinders on the dropped floors be orbit cylinders with coordinate discs.  Then a chain from `x` to `q` in the sense of `BuildingData.Chain` is a chain of necks and orbit cylinders
from `x` to an interface pair with the upper point `q`. -/
theorem exists_walk_of_chain {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) {W : Set (NodedSurface.sigma Y).S}
    (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝔅 p q) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {x q : (NodedSurface.sigma Y).S} (hP : B.orbit x = some P) {R : Set (E2 × E2)}
    (h : BuildingData.Chain B W x q R) : ∃ (z : IfacePair B) (w : List (Step B)), z.1.2 = q ∧ IsWalk 𝔅 L v₀ true P γ x w z.1.1 := by
  induction h with
  | base hz hk h hq => exact ⟨⟨(_, _), h⟩, [], rfl, rfl⟩
  | @step q p q' R hc hk hp h hq ih =>
    obtain ⟨z, w, rfl, hw⟩ := ih
    have hPz : B.orbit z.1.1 = some P := by rw [hB.orbit_iface _ _ z.2, ← hc.orbit hB]; exact hP
    obtain ⟨σ, e1, e2, hσ⟩ := exists_cylStep hv hγ (d := true) hPz (p := p) hp (hO _ _ hc.mem_right.1 hk hp)
    refine ⟨⟨(p, q'), h⟩, w ++ [σ], rfl, ?_⟩
    have h1 := IsWalk.append hσ (w := w) (x := x) (by rw [e1]; exact hw)
    rwa [e2] at h1

/-- **The chain behind an interface pair.**  If all trivial cylinders are orbit cylinders with coordinate discs, then from every interface pair a chain leads, in both directions, to a free puncture or to an interface pair behind which there is a
component which is not a trivial cylinder. -/
theorem exists_walk {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) (hO : ∀ q p, B.IsCylPair q p → IsOrbitCylDiscs 𝔅 p q) (d : Bool) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) :
    ∀ (m : ℕ) (z : IfacePair B), cond d (B.top - B.floor z.1.1) (B.floor z.1.2) ≤ m → B.orbit z.1.1 = some P → ∃ (w : List (Step B)) (y : (NodedSurface.sigma Y).S), IsWalk 𝔅 L v₀ d P γ (src d z) w y ∧
      ((y ∈ B.neg ∪ B.pos ∧ (y ∈ B.pos ↔ d = true)) ∨ ∃ z' : IfacePair B, y = src d z' ∧ ¬ B.IsTrivialCyl (dst d z')) := by
  intro m
  induction m with
  | zero =>
    intro z hm _
    have h1 := z.2.2
    have h2 := hB.floor_le z.1.2
    cases d
    · change B.floor z.1.2 ≤ 0 at hm; omega
    · change B.top - B.floor z.1.1 ≤ 0 at hm; omega
  | succ m ih =>
    intro z hm hP
    by_cases ht : B.IsTrivialCyl (dst d z)
    swap
    · exact ⟨[], src d z, rfl, .inr ⟨z, rfl, ht⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, CylDir B d (dst d z) p := by
      cases d
      · exact BuildingData.exists_cylPair_left hB (.inr ⟨_, z.2⟩) ht
      · exact BuildingData.exists_cylPair_right hB (.inr ⟨_, z.2⟩) ht
    have hd : DiscsDir 𝔅 d (dst d z) p := by cases d; exacts [hO _ _ hp, hO _ _ hp]
    obtain ⟨σ, rfl, rfl, hσ⟩ := exists_cylStep hv hγ hP hp hd
    -- the other end of the cylinder is free or lies at an interface pair
    have hend : (σ.p ∈ B.neg ∪ B.pos ∧ (σ.p ∈ B.pos ↔ d = true)) ∨ ∃ z' : IfacePair B, σ.p = src d z' := by
      cases d
      · have hp : B.IsCylPair σ.p σ.z.1.1 := hp
        rcases hp.1 with h | ⟨y, h⟩
        · exact .inl ⟨.inl h, iff_of_false (fun h' => disjoint_left.1 hB.neg_pos h h') (by simp)⟩
        · exact .inr ⟨⟨(y, σ.p), h⟩, rfl⟩
      · have hp : B.IsCylPair σ.z.1.2 σ.p := hp
        rcases hp.2.1 with h | ⟨y, h⟩
        · exact .inl ⟨.inr h, iff_of_true h rfl⟩
        · exact .inr ⟨⟨(σ.p, y), h⟩, rfl⟩
    rcases hend with h | ⟨z', hz'⟩
    · exact ⟨[σ], σ.p, ⟨rfl, hσ, rfl⟩, .inl h⟩
    · have ho : B.orbit z'.1.1 = some P := by rw [← orbit_src hB d z', ← hz']; exact hσ.orbit_p
      obtain ⟨w, y, h1, h2⟩ := ih z' (by
        have h1 := σ.z.2.2
        have h2 := z'.2.2
        have h3 := hB.floor_le z'.1.2
        cases d
        · have h4 := BuildingData.IsCylPair.floor_eq hB (show B.IsCylPair σ.p σ.z.1.1 from hp)
          have hz' : σ.p = z'.1.2 := hz'
          change B.floor σ.z.1.2 ≤ m + 1 at hm
          change B.floor z'.1.2 ≤ m
          rw [hz'] at h4; omega
        · have h4 := BuildingData.IsCylPair.floor_eq hB (show B.IsCylPair σ.z.1.2 σ.p from hp)
          have hz' : σ.p = z'.1.1 := hz'
          change B.top - B.floor σ.z.1.1 ≤ m + 1 at hm
          change B.top - B.floor z'.1.1 ≤ m
          rw [hz'] at h4; omega) ho
      exact ⟨σ :: w, y, ⟨rfl, hσ, by rw [hz']; exact h1⟩, h2⟩

end SFT
