import SFT.Building.PiecesNearWalkHol
import SFT.Building.PiecesNearWalkNatural
import SFT.Building.IndexOrbitFormula
import SFT.Building.RestrictPieces

/-!
# Trivial cylinders with one additional point

The families of domains of Hofer, Wysocki and Zehnder ("Applications of Polyfold Theory I", Section 2.1; Fish and Hofer, arXiv 1808.07147, for buildings) vary the complex structure in a space which represents `H¹(S, j, Z)`, where `Z`
consists of the special points and the additional points.  On a trivial cylinder with exactly one additional point this is a sphere with three points, `H¹ = 0`, and the structure does not vary:

* `subsingleton_H1_of_sphere`: `H¹(S, j, Z) = 0` for a sphere with three points;
* `BuildingFamily.IsNat.j_eq`: in a natural family `j(v) = j` on every component with `H¹ = 0`;
* `BuildingFamily.IsNat.strFix`: in a natural family with exactly one additional point on every trivial cylinder the structures of the domains agree with the one of `B` on the trivial cylinders;
* `IsWalk.cylOn`: the cylinders of a chain lie there, and their coordinates are holomorphic;
* `exists_walk_cyl`, `exists_walk_of_chain_cyl`: the chains of `PiecesNearWalkExists`, with the information that the cylinders of the steps are trivial cylinders;
* **`BuildingFamily.IsNat.isJCyl_end`, `BuildingFamily.IsNat.isJCyl_neck`**: solutions are holomorphic on the ends and the long necks, in the coordinates of the chains;
* `exists_oneOnCyl`: additional points with exactly one point on every trivial cylinder exist for every building; `exists_nat_example`: the hypotheses hold for the constant sequence of a holomorphic building.

With two or more additional points on a trivial cylinder `H¹ ≠ 0`, and the structure on it varies in the family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-! ## 1. Spheres with three points -/

/-- **A sphere with three points has no variations.** -/
theorem subsingleton_H1_of_sphere {X : NodedSurface} [ConnectedSpace X.S] (hs : SimplyConnectedSpace X.S) {Z : Set X.S} (hZ : Z.ncard = 3) : Subsingleton (General.H1 X.j Z) := by
  have hf : Z.Finite := finite_of_ncard_pos (by omega)
  have hg : X.genus = 0 := p1so_genus_sc _
  obtain ⟨h1, -, h2⟩ := finrank_H1_sub_holFields (X := X.conn) hf
  have h3 : finrank ℝ (holFields X.j Z) = 0 := by rw [X.holFields_eq_bot hf (by omega), finrank_bot]
  have h4 := X.chi_conn
  rw [hg] at h4
  change (finrank ℝ (General.H1 X.j Z) : ℤ) - finrank ℝ (holFields X.j Z) = _ at h2
  rw [h3, h4] at h2
  replace h2 : (finrank ℝ (General.H1 X.j Z) : ℤ) - (0 : ℕ) = 2 * Z.ncard - 6 * (1 - (0 : ℕ)) := h2
  rw [hZ] at h2
  have : FiniteDimensional ℝ (General.H1 X.j Z) := h1
  exact finrank_zero_iff (R := ℝ).1 (by push_cast at h2; omega)

/-- The natural section vanishes on a component with `H¹ = 0`. -/
theorem natS_val_eq_zero {L : Type} {β : MarkedSurface L} (e : β.H1) (y : β.X.S) (h : Subsingleton (piece β (ConnectedComponents.mk y)).H1) : (natS β e).val y = 0 := by
  obtain ⟨y', hy'⟩ := mem_range_compι.2 (rfl : ConnectedComponents.mk y = ConnectedComponents.mk y)
  ext1 u
  have h2 := (compι β.X (ConnectedComponents.mk y)).tf_pullΩ (natS β e) y' (tf (compι β.X (ConnectedComponents.mk y)).g ((compι β.X (ConnectedComponents.mk y)).f y') u)
  rw [HolEmb.tf_tg, compι_natS, Subsingleton.elim ((compι β.X (ConnectedComponents.mk y)).pullH _ e) 0, map_zero, hy'] at h2
  rw [← h2]; exact map_zero _

/-- **A natural deformation does not vary the structure on a component with `H¹ = 0`.** -/
theorem IsNatural.j_eq {L : Type} {β : MarkedSurface L} {𝔡 : GoodDeformation β} (hn : IsNatural 𝔡) {v : 𝔡.E} (hv : v ∈ 𝔡.V) (y : β.X.S) (h : Subsingleton (piece β (ConnectedComponents.mk y)).H1) : (𝔡.j v).J y = β.X.j.J y := by
  obtain ⟨e, he⟩ := hn
  obtain ⟨hg, hj⟩ := he v hv
  have h0 : (natT e v).val y = 0 := by rw [natT_apply, ← map_smul]; exact natS_val_eq_zero _ y h
  rw [hj, famJ, dif_pos hg]
  change cay (β.X.j.J y) ((natT e v).val y) = _
  rw [h0, cay_zero]

/-! ## 2. Trivial cylinders with one additional point -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-- **The components which are trivial cylinders.** -/
def cylSet (B : BuildingData H (NodedSurface.sigma Y)) : Set (NodedSurface.sigma Y).S := {y | B.IsTrivialCyl y}

/-- Every trivial cylinder carries exactly one additional point. -/
def OneOnCyl (B : BuildingData H (NodedSurface.sigma Y)) (P : Set (NodedSurface.sigma Y).S) : Prop := ∀ y, B.IsTrivialCyl y → ((B.special ∪ P) ∩ connectedComponent y).ncard = 3

lemma isOpen_cylSet : IsOpen (cylSet B) := by
  have : LocallyConnectedSpace (NodedSurface.sigma Y).S := ChartedSpace.locallyConnectedSpace E2 _
  refine isOpen_iff_mem_nhds.2 fun y hy => mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun z hz => ?_
  exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq hz)).1 hy

/-- `H¹ = 0` on the trivial cylinders. -/
theorem OneOnCyl.subsingleton (h1 : OneOnCyl B P₀) {c : I} {y : (Y c).S} (hy : B.IsTrivialCyl ⟨c, y⟩) : Subsingleton (piece (markedPieces B P₀ c) (ConnectedComponents.mk y)).H1 := by
  have e0 : connectedComponent (Quotient.out (ConnectedComponents.mk y) : (Y c).S) = connectedComponent y := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hsc : SimplyConnectedSpace (connectedComponent (Quotient.out (ConnectedComponents.mk y) : (Y c).S)) := e0 ▸ simplyConnected_piece.2 hy.1
  have : ConnectedSpace (NodedSurface.ofNodal (compX (Y c) (ConnectedComponents.mk y))).S := inferInstanceAs (ConnectedSpace (compX (Y c) (ConnectedComponents.mk y)).S)
  refine subsingleton_H1_of_sphere (X := NodedSurface.ofNodal (compX (Y c) (ConnectedComponents.mk y))) hsc ?_
  have hZ := piece_Z (markedPieces B P₀ c) (ConnectedComponents.mk (α := (markedPieces B P₀ c).X.S) y)
  refine (congrArg ncard hZ).trans ?_
  change ((compι (Y c) (ConnectedComponents.mk y)).f ⁻¹' (markedPieces B P₀ c).Z).ncard = 3
  rw [← ncard_image_of_injective _ (compι (Y c) (ConnectedComponents.mk y)).inj, ← ncard_image_of_injective _ (inc_injective Y c), ← h1 _ hy]
  have hcc : connectedComponent (⟨c, y⟩ : (NodedSurface.sigma Y).S) = inc Y c '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
  refine congrArg ncard (Eq.trans ?_ (congrArg ((B.special ∪ P₀) ∩ ·) hcc).symm)
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨mem_Z_markedPieces.1 hw, _, e0 ▸ w.2, rfl⟩
  · rintro ⟨h2, x, hx, rfl⟩
    exact ⟨x, ⟨⟨x, show x ∈ connectedComponent _ from e0.symm ▸ hx⟩, mem_Z_markedPieces.2 h2, rfl⟩, rfl⟩

/-- **In a natural family with one additional point on every trivial cylinder** the structures of the domains agree with the one of `B` on the trivial cylinders. -/
theorem BuildingFamily.IsNat.strFix {𝓕 : BuildingFamily B P₀ F₀} {ρ : ℝ} (h : 𝓕.IsNat ρ) (h1 : OneOnCyl B P₀) {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
    (C : FamConv 𝓕 L β v₀ l αs) : C.StrFix (cylSet B) :=
  .of_forall fun i c y hy => (h.natural c).j_eq ((𝓕.T.F c).subset (𝓕.parO (C.pp i) c).2).2 y (h1.subsingleton hy)

/-- `B` is holomorphic on the trivial cylinders. -/
def HolCyl (B : BuildingData H (NodedSurface.sigma Y)) (J : H.CompatibleJ) : Prop := ∀ x ∈ cylSet B, x ∉ B.punct → x ∉ (NodedSurface.sigma Y).nodalPts →
  ∀ v, (NodedSurface.sigma Y).tmap B.a B.u x ((NodedSurface.sigma Y).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma Y).tmap B.a B.u x v)

/-- **The cylinder of a step lies on a trivial cylinder, and its coordinate is holomorphic.** -/
theorem IsCylStep.cylOn {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) (hh : HolCyl B J) {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {σ : Step B}
    (h : IsCylStep 𝔅 L v₀ d P γ σ) (ht : B.IsTrivialCyl σ.p) : FamConv.CylOn B (cylSet B) σ := fun q => by
  have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 h.mem)
  have h1 : σ.K σ.e ∈ connectedComponent σ.p := by
    have h2 := h.discs.up 0 le_rfl
    rw [zero_add] at h2
    rw [← h2]
    refine (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart σ.p).continuousOn_symm.mono hc.2)).subset_connectedComponent ⟨0, mem_closedBall_self zero_le_one, ?_⟩) ⟨_, expPolar_mem_ball le_rfl, rfl⟩
    rw [← hc.1.2.1]; exact (𝔅.chart σ.p).left_inv hc.1.1
  have h3 : σ.K q ∈ connectedComponent σ.p := by
    rw [connectedComponent_eq h1]
    exact (isPreconnected_range h.discs.smooth.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨q, rfl⟩
  have h4 : σ.K q ∈ cylSet B := (BuildingData.isTrivialCyl_congr (connectedComponent_eq h3)).1 ht
  have h5 := h.notMem_punct q
  refine ⟨h4, h.holStrip hv hγ (hB.cylHol_on J isOpen_cylSet hh h4 h5 fun h6 => ?_)⟩
  obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := id h4
  rcases (hs ▸ ⟨.inr h6, mem_connectedComponent⟩ : σ.K q ∈ ({z, z'} : Set _)) with h7 | h7
  exacts [h5 (h7 ▸ .inl hz), h5 (h7 ▸ .inr hz')]

/-! ## 3. The chains of trivial cylinders -/

/-- **The chain behind an interface pair**, `exists_walk` with the information that its cylinders are trivial cylinders. -/
theorem exists_walk_cyl {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) (hO : ∀ q p, B.IsCylPair q p → IsOrbitCylDiscs 𝔅 p q) (d : Bool) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) :
    ∀ (m : ℕ) (z : IfacePair B), cond d (B.top - B.floor z.1.1) (B.floor z.1.2) ≤ m → B.orbit z.1.1 = some P → ∃ (w : List (Step B)) (y : (NodedSurface.sigma Y).S), IsWalk 𝔅 L v₀ d P γ (src d z) w y ∧ (∀ σ ∈ w, B.IsTrivialCyl σ.p) ∧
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
    · exact ⟨[], src d z, rfl, fun _ h => absurd h List.not_mem_nil, .inr ⟨z, rfl, ht⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, CylDir B d (dst d z) p := by
      cases d
      · exact BuildingData.exists_cylPair_left hB (.inr ⟨_, z.2⟩) ht
      · exact BuildingData.exists_cylPair_right hB (.inr ⟨_, z.2⟩) ht
    have hd : DiscsDir 𝔅 d (dst d z) p := by cases d; exacts [hO _ _ hp, hO _ _ hp]
    obtain ⟨σ, rfl, rfl, hσ⟩ := exists_cylStep hv hγ hP hp hd
    have hσt : B.IsTrivialCyl σ.p := (BuildingData.isTrivialCyl_congr (by
      cases d
      · exact (connectedComponent_eq hp.2.2.1).symm
      · exact connectedComponent_eq hp.2.2.1)).1 ht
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
    · exact ⟨[σ], σ.p, ⟨rfl, hσ, rfl⟩, List.forall_mem_singleton.2 hσt, .inl h⟩
    · have ho : B.orbit z'.1.1 = some P := by rw [← orbit_src hB d z', ← hz']; exact hσ.orbit_p
      obtain ⟨w, y, h1, h3, h2⟩ := ih z' (by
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
      exact ⟨σ :: w, y, ⟨rfl, hσ, by rw [hz']; exact h1⟩, List.forall_mem_cons.2 ⟨hσt, h3⟩, h2⟩

/-- **The chains of dropped floors**, `exists_walk_of_chain` with the information that the cylinders are trivial cylinders. -/
theorem exists_walk_of_chain_cyl {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (hv : IsCenter 𝔅 L v₀) {W : Set (NodedSurface.sigma Y).S}
    (hO : ∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → IsOrbitCylDiscs 𝔅 p q) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {x q : (NodedSurface.sigma Y).S} (hP : B.orbit x = some P) {R : Set (E2 × E2)}
    (h : BuildingData.Chain B W x q R) : ∃ (z : IfacePair B) (w : List (Step B)), z.1.2 = q ∧ IsWalk 𝔅 L v₀ true P γ x w z.1.1 ∧ ∀ σ ∈ w, B.IsTrivialCyl σ.p := by
  induction h with
  | base hz hk h hq => exact ⟨⟨(_, _), h⟩, [], rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | @step q p q' R hc hk hp h hq ih =>
    obtain ⟨z, w, rfl, hw, hwt⟩ := ih
    have hPz : B.orbit z.1.1 = some P := by rw [hB.orbit_iface _ _ z.2, ← hc.orbit hB]; exact hP
    obtain ⟨σ, e1, e2, hσ⟩ := exists_cylStep hv hγ (d := true) hPz (p := p) hp (hO _ _ hc.mem_right.1 hk hp)
    refine ⟨⟨(p, q'), h⟩, w ++ [σ], rfl, ?_, List.forall_mem_append.2 ⟨hwt, List.forall_mem_singleton.2 ?_⟩⟩
    swap
    · rw [e2]; exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq hp.2.2.1)).1 hp.2.2.2
    have h1 := IsWalk.append hσ (w := w) (x := x) (by rw [e1]; exact hw)
    rwa [e2] at h1

/-- The steps of a chain. -/
lemma IsWalk.isCylStep {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} : ∀ {w : List (Step B)} {x y : (NodedSurface.sigma Y).S} (_ : IsWalk 𝔅 L v₀ d P γ x w y) {σ : Step B}, σ ∈ w → IsCylStep 𝔅 L v₀ d P γ σ
  | _ :: _, _, _, h, _, hσ => (List.mem_cons.1 hσ).elim (fun e => e ▸ h.2.1) fun h' => h.2.2.isCylStep h'

/-! ## 4. The hypotheses of the theorems on ends and necks, in a natural family -/

section Nat

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {P : orbits H} {γ : EmbeddedLoop E Q} {ρ₀ ℓ₀ : ℝ}

/-- **The ends of solutions.**  In a natural family with one additional point on every trivial cylinder let `q_i → B`, where `q_i` is holomorphic off the cores of the components which are not trivial cylinders, and `B` is holomorphic on the
trivial cylinders.  Then `q_i` is holomorphic for `s > ℓ₀` on every end which is continued through a chain of trivial cylinders.  This is the hypothesis of `exists_end_walk_up` and `exists_end_walk_down`. -/
theorem BuildingFamily.IsNat.isJCyl_end (h : 𝓕.IsNat ρ₀) (h1 : OneOnCyl B P₀) (hv : IsCenter 𝓕.𝔅 L v₀) (hh : HolCyl B J) (C : FamConv 𝓕 L β v₀ l αs) (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff (cylSet B) ℓ₀) (hγ : γ ∈ P.1.reps) {d : Bool}
    {w : List (Step B)} {z₀ : IfacePair B} {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (ht : ∀ σ ∈ w, B.IsTrivialCyl σ.p) (hst : C.IsStop d w y) :
    ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w (src d z₀) i) (C.walkU w (src d z₀) i) :=
  FamConv.isJCyl_walk_end C isOpen_cylSet hℓ hol (h.strFix h1 C) hw (fun σ hσ => (hw.isCylStep hσ).cylOn hv hh hγ (ht σ hσ)) hst

/-- **The necks of solutions.**  In the situation of `isJCyl_end` all three hypotheses of `exists_neck_walk` on the maps hold: on the long neck, on the end at the upper point, and on the components between interfaces which are not
glued. -/
theorem BuildingFamily.IsNat.isJCyl_neck (h : 𝓕.IsNat ρ₀) (h1 : OneOnCyl B P₀) (hv : IsCenter 𝓕.𝔅 L v₀) (hh : HolCyl B J) (C : FamConv 𝓕 L β v₀ l αs) (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff (cylSet B) ℓ₀) (hγ : γ ∈ P.1.reps)
    {w : List (Step B)} {z₀ z : IfacePair B} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) (ht : ∀ σ ∈ w, B.IsTrivialCyl σ.p) {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) :
    (∀ᶠ i in l, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < ρ i) ℓ₀ (C.tot' i z w).1)) (C.walkA w z₀.1.1 i) (C.walkU w z₀.1.1 i)) ∧
      (∀ᶠ i in l, ρ i = 0 → IsJCyl J (Ioi ℓ₀) (C.backA z w i) (C.backU z w i)) ∧ FamConv.MidHol (J := J) C z w := by
  have h2 : ∀ σ ∈ w, FamConv.CylOn B (cylSet B) σ := fun σ hσ => (hw.isCylStep hσ).cylOn hv hh hγ (ht σ hσ)
  have h3 := h.strFix h1 C
  exact ⟨FamConv.isJCyl_walk_neck C isOpen_cylSet hℓ hol h3 hw h2 hρ, FamConv.isJCyl_back C isOpen_cylSet hℓ hol h3 hw h2 hρ, FamConv.midHol C isOpen_cylSet hℓ hol h3 z hw h2⟩

/-- **Holomorphic buildings** satisfy the hypothesis `HolOff`, for every `T` and `ℓ₀`. -/
theorem FamConv.holOff_of_isHolomorphic [HasProperEmbedding E Q] (C : FamConv 𝓕 L β v₀ l αs) (h : ∀ᶠ i in l, (αs i).IsHolomorphic) (T : Set (NodedSurface.sigma Y).S) (ℓ₀ : ℝ) : C.HolOff T ℓ₀ := by
  filter_upwards [C.iso, h] with i ⟨hb, ⟨e⟩⟩ h1 ζ h2 h3 _ v
  exact e.isHolomorphic_iff.2 h1 ζ h2 h3 v

end Nat

/-- **Additional points with exactly one point on every trivial cylinder** which stabilize the domain: they exist for every building, also if the trivial cylinders are multiply covered. -/
theorem exists_oneOnCyl (hB : B.IsBuilding 3 (δ.δ 0).δ) {F : Set (NodedSurface.sigma Y).S} (hF : F.Finite) : ∃ P : Finset (NodedSurface.sigma Y).S, Disjoint (P : Set (NodedSurface.sigma Y).S) (B.special ∪ F) ∧
    (∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ P) x) ∧ (∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) ∧ OneOnCyl B P ∧ ∀ z ∈ P, B.IsVisible z ∨ B.IsCylPoint z := by
  classical
  have hδ : ∀ o, 0 < (δ.δ 0).δ o := (δ.δ 0).pos
  have hsF : (B.special ∪ F).Finite := hB.finite_special.union hF
  obtain ⟨P, hP, hs⟩ := hB.exists_stabilizing le_rfl hδ hsF
  -- one point on every trivial cylinder
  have h1 : ∀ x : (NodedSurface.sigma Y).S, ∃ z ∈ connectedComponent x, B.IsTrivialCyl x → z ∉ B.special ∪ F ∧ B.IsCylPoint z := fun x => by
    by_cases hx : B.IsTrivialCyl x
    · obtain ⟨z, a1, a2, a3⟩ := hB.exists_cylPoint le_rfl hδ hsF hx
      exact ⟨z, a1, fun _ => ⟨a2, a3⟩⟩
    · exact ⟨x, mem_connectedComponent, fun h => absurd h hx⟩
  choose s hs1 hs2 using h1
  let r : ConnectedComponents (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S := fun C => s (Quotient.out C)
  have hcc : ∀ x : (NodedSurface.sigma Y).S, connectedComponent (Quotient.out (ConnectedComponents.mk x) : (NodedSurface.sigma Y).S) = connectedComponent x := fun x => ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hr1 : ∀ x : (NodedSurface.sigma Y).S, r (ConnectedComponents.mk x) ∈ connectedComponent x := fun x => hcc x ▸ hs1 (Quotient.out (ConnectedComponents.mk x))
  have hr2 : ∀ x : (NodedSurface.sigma Y).S, B.IsTrivialCyl x → r (ConnectedComponents.mk x) ∉ B.special ∪ F := fun x hx => (hs2 _ ((BuildingData.isTrivialCyl_congr (hcc x)).2 hx)).1
  have hr3 : ∀ x : (NodedSurface.sigma Y).S, B.IsTrivialCyl x → B.IsCylPoint (r (ConnectedComponents.mk x)) := fun x hx => (hs2 _ ((BuildingData.isTrivialCyl_congr (hcc x)).2 hx)).2
  have hfin : Finite (ConnectedComponents (NodedSurface.sigma Y).S) := inferInstance
  let S : Set (NodedSurface.sigma Y).S := {z | z ∈ P ∧ ¬ B.IsTrivialCyl z} ∪ {z | B.IsTrivialCyl z ∧ r (ConnectedComponents.mk z) = z}
  have hS : S.Finite := (P.finite_toSet.subset fun z hz => hz.1).union ((finite_range r).subset fun z hz => ⟨_, hz.2⟩)
  have hd : Disjoint S (B.special ∪ F) := disjoint_left.2 fun z hz hz' => by
    rcases hz with h | h
    · exact (hP z h.1).1 hz'
    · exact hr2 z h.1 (h.2.symm ▸ hz')
  -- on the trivial cylinders
  have h3 : ∀ y, B.IsTrivialCyl y → ((B.special ∪ S) ∩ connectedComponent y).ncard = 3 := fun y hy => by
    have e : (B.special ∪ S) ∩ connectedComponent y = insert (r (ConnectedComponents.mk y)) (B.special ∩ connectedComponent y) := by
      ext z
      constructor
      · rintro ⟨h | h | h, hz⟩
        · exact .inr ⟨h, hz⟩
        · exact absurd ((BuildingData.isTrivialCyl_congr (connectedComponent_eq hz)).1 hy) h.2
        · refine .inl ?_
          rw [show ConnectedComponents.mk y = ConnectedComponents.mk z from ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hz)]; exact h.2.symm
      · rintro (rfl | h)
        · have h4 := connectedComponent_eq (hr1 y)
          refine ⟨.inr (.inr ⟨(BuildingData.isTrivialCyl_congr h4).1 hy, ?_⟩), hr1 y⟩
          rw [show ConnectedComponents.mk (r (ConnectedComponents.mk y)) = ConnectedComponents.mk y from ConnectedComponents.coe_eq_coe.2 h4.symm]
        · exact ⟨.inl h.1, h.2⟩
    obtain ⟨-, z, -, z', -, hne, hsp, -⟩ := id hy
    rw [e, ncard_insert_of_notMem (fun h => hr2 y hy (.inl h.1)) (hsp ▸ toFinite _), hsp, ncard_pair hne]
  have h4 : ∀ x, ¬ (NodedSurface.sigma Y).IsUnstableFor (B.special ∪ S) x := fun x => by
    by_cases hx : B.IsTrivialCyl x
    · have := h3 x hx
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · omega
      · rw [h, ncard_empty] at this; omega
    · have e : (B.special ∪ S) ∩ connectedComponent x = (B.special ∪ P) ∩ connectedComponent x := by
        ext z
        refine and_congr_left fun hz => or_congr_right ?_
        have hz' : ¬ B.IsTrivialCyl z := fun h => hx ((BuildingData.isTrivialCyl_congr (connectedComponent_eq hz)).2 h)
        exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.1 hz', fun h => .inl ⟨h, hz'⟩⟩
      have := hs x
      unfold NodedSurface.IsUnstableFor at this ⊢
      rwa [e]
  refine ⟨hS.toFinset, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [hS.coe_toFinset]; exact hd
  · rw [hS.coe_toFinset]; exact h4
  · rw [hS.coe_toFinset]; exact hasStableComponents_sigma (fun z hz => .inl (.inr hz)) h4
  · rw [hS.coe_toFinset]; exact h3
  · rcases hS.mem_toFinset.1 hz with h | h
    · exact (hP z h.1).2
    · exact .inr (h.2 ▸ hr3 z h.1)

/-- **An example for `isJCyl_end` and `isJCyl_neck`**: for every holomorphic building there is a natural family with one additional point on every trivial cylinder; the constant sequence converges, and it satisfies all hypotheses. -/
theorem exists_nat_example [HasProperEmbedding E Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (hol : (bld hB).IsHolomorphic) {β : ℝ → ℝ} (hβ : GWMemoir.Neck.IsCutoff β) {ι : Type*} (l : Filter ι) : ∃ (P F : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily B P F) (ρ : ℝ),
    𝓕.IsNat ρ ∧ OneOnCyl B P ∧ HolCyl B J ∧ ∀ (N : ℕ) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0), IsCenter 𝓕.𝔅 L v₀ → ∃ C : FamConv 𝓕 L β v₀ l (fun _ => bld hB), ∀ ℓ₀, C.HolOff (cylSet B) ℓ₀ := by
  obtain ⟨P, h1, -, h3, h4, -⟩ := exists_oneOnCyl hB (F := ∅) finite_empty
  obtain ⟨𝓕, ρ, h5, -⟩ := exists_nat_buildingFamily hB (P := P) (F := ∅) P.finite_toSet (h1.mono_right subset_union_left) h3 finite_empty (V := fun _ => univ) fun _ => univ_mem
  refine ⟨P, ∅, 𝓕, ρ, h5, h4, fun x _ h6 h7 v => hol x h6 h7 v, fun N L v₀ hv => ?_⟩
  obtain ⟨C, -⟩ := exists_famConv_const (𝓕 := 𝓕) (L := L) hβ hv l
  exact ⟨C, fun ℓ₀ => C.holOff_of_isHolomorphic (.of_forall fun _ => hol) _ _⟩

end SFT
