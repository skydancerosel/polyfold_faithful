import SFT.Building.PiecesTransfer

/-!
# Convergence of the pieces of convergent solutions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13; Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 5, 7 and 8.

`q_i` converges to the building `B`, and `B'` is the building of the kept floors of a range of floors of `B`, with the inclusion `ε`. The surfaces of the pieces are glued surfaces `S'_{r'}` of `B'`, contained in those of `q_i` by maps `Φ_i`. The pieces are the maps `q_i ∘ Φ_i`, moved by a constant.

* `center_restr`: the map of `B'` is the one of `B`; `iface_match`: at an interface pair of `B'`, which is a chain of `B`, the coordinates of the two limits agree.
* **`FamConv.pieces_converge`**: if the `q_i` are holomorphic off the cores and on the trivial cylinders, the pieces converge to `B'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.Neck
open Polyfold Polyfold.CylinderSobolev SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {𝔅 : BuildingDisks B} {𝔅' : BuildingDisks B'} {L : BaseLoops B N} {L' : BaseLoops B' N} {v₀ : (ZSp δ hB N) 0} {v₀' : (ZSp δ hB' N) 0} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-! ## 1. The two limits -/

/-- The map of `B'` is the map of `B`. -/
theorem center_restr (hR : B'.IsRestr B ε) (hL : LoopRestr L' L ε) (hv : IsCenter 𝔅 L v₀) (hv' : IsCenter 𝔅' L' v₀') {y : (NodedSurface.sigma Y').S} (hy : y ∉ B'.punct) :
    mapOf δ 𝔅' L' hB' v₀' y = mapOf δ 𝔅 L hB v₀ (ε y) := by
  rw [hv'.1 y hy, hv.1 (ε y) fun h => hy ((hR.punct y).1 h), hR.a, hR.u, hL.emb]

theorem DiscRestr.polar (hD : DiscRestr 𝔅' 𝔅 ε) {x : (NodedSurface.sigma Y').S} (hx : x ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ε ((NodedSurface.sigma Y').polar (𝔅'.chart x) p) = (NodedSurface.sigma Y).polar (𝔅.chart (ε x)) p := hD x hx _ (expPolar_mem_closedBall hp)

/-- The two maps on an end of `B'`. -/
theorem center_polar (hR : B'.IsRestr B ε) (hD : DiscRestr 𝔅' 𝔅 ε) (hL : LoopRestr L' L ε) (hv : IsCenter 𝔅 L v₀) (hv' : IsCenter 𝔅' L' v₀') (e : PEnd B') {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅' L' hB' v₀' ((NodedSurface.sigma Y').polar (𝔅'.chart e.pt) p) = mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (ε e.pt)) p) := by
  rw [center_restr hR hL hv hv' (polar_notMem_punct 𝔅' e hp), hD.polar (.inl e.pt_mem) hp]

/-- The orbit data at the interface pair `z'` of `B'` are those at the lower end of the chain. -/
theorem ifaceOrb_restr (hR : B'.IsRestr B ε) (hL : LoopRestr L' L ε) {z' : IfacePair B'} {z : IfacePair B} (hx : ε z'.1.1 = z.1.1) :
    ifaceOrb δ L hB z = ifaceOrb δ L' hB' z' ∧ L.emb ∘ L.γ z.1.1 = L'.emb ∘ L'.γ z'.1.1 := by
  have e1 : L.emb ∘ L.γ z.1.1 = L'.emb ∘ L'.γ z'.1.1 := by rw [hL.emb, hL.γ, hx]
  have e2 : B.orbit z.1.1 = B'.orbit z'.1.1 := by rw [hR.orbit, hx]
  have e3 := perOf_congr e2
  refine ⟨?_, e1⟩
  have key : ∀ {g g' : S1 → RN N} (hg : IsLoopEmbedding 𝓘(ℝ, RN N) g) (hg' : IsLoopEmbedding 𝓘(ℝ, RN N) g') {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {o o' : Option (orbits H)},
      g = g' → T = T' → k = k' → o = o' → ({ toEmbeddedOrbit := EmbeddedOrbit.mk' hg hT hk, δ := δ.wt o, δ_pos := δ.wt_pos _, δ_mono := δ.wt_mono _ } : WOrbitRN N) =
        { toEmbeddedOrbit := EmbeddedOrbit.mk' hg' hT' hk', δ := δ.wt o', δ_pos := δ.wt_pos _, δ_mono := δ.wt_mono _ } := by
    rintro g g' hg hg' T T' hT hT' k k' hk hk' o o' rfl rfl rfl rfl; rfl
  exact key _ _ _ _ _ _ e1 e3.1 e3.2 e2

/-- **The coordinates of the two limits at an interface pair of `B'`.** The interface pair `z'` lies over the chain `w` from `z₀` to `z`. The coordinates of the limit which come from the two ends of the chain describe the same map as those of `B'`. -/
theorem iface_match (hR : B'.IsRestr B ε) (hD : DiscRestr 𝔅' 𝔅 ε) (hL : LoopRestr L' L ε) (hγL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (hv : IsCenter 𝔅 L v₀) (hv' : IsCenter 𝔅' L' v₀')
    {z' : IfacePair B'} {z₀ z : IfacePair B} (hx : ε z'.1.1 = z₀.1.1) (hy : ε z'.1.2 = z.1.2) {P : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) (hP : B.orbit z₀.1.1 = some P) (hPz : B.orbit z.1.1 = some P) (hLγ : L.γ z₀.1.1 = γ.1)
    {w : List (Step B)} (hw : IsWalk 𝔅 L v₀ true P γ z₀.1.1 w z.1.1) {h₀ : (WeightedOrbit.sc (ifaceOrb δ L hB z₀)) 0} (h1 : ∀ p, valP h₀ (upP p) = valP (ifaceH 𝔅 L hB z₀ v₀) (upP p))
    (h2 : ∀ p, valN h₀ (dnP p) = valN (ifaceH 𝔅 L hB z v₀) (dnP p)) :
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX (ifaceOrb δ L hB z₀) (L.emb ∘ L.γ z₀.1.1) (((ZSp.par v₀).1 z₀).1, ((ZSp.par v₀).1 z).2.1, ((ZSp.par v₀).1 z₀).2.2.1, FamConv.tw₀ v₀ z w) h₀ p =
        ifX (ifaceOrb δ L' hB' z') (L'.emb ∘ L'.γ z'.1.1) ((ZSp.par v₀').1 z') (ifaceH 𝔅' L' hB' z' v₀') p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY (ifaceOrb δ L hB z₀) (L.emb ∘ L.γ z₀.1.1) (((ZSp.par v₀).1 z₀).1, ((ZSp.par v₀).1 z).2.1, ((ZSp.par v₀).1 z₀).2.2.1, FamConv.tw₀ v₀ z w) h₀ p =
        ifY (ifaceOrb δ L' hB' z') (L'.emb ∘ L'.γ z'.1.1) ((ZSp.par v₀').1 z') (ifaceH 𝔅' L' hB' z' v₀') p := by
  have hγz : L.γ z.1.1 = L.γ z₀.1.1 := hγL _ _ (hPz.trans hP.symm) (by rw [hPz]; rfl)
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have e1 := center_polar hR hD hL hv hv' (.inl z') hp
    change mapOf δ 𝔅' L' hB' v₀' ((NodedSurface.sigma Y').polar (𝔅'.chart z'.1.1) p) = mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (ε z'.1.1)) p) at e1
    rw [hx, mapOf_lower 𝔅 L z₀ v₀ hp, mapOf_lower 𝔅' L' z' v₀' hp, ← h1] at e1
    exact e1.symm
  · have e1 := center_polar hR hD hL hv hv' (.inr (.inl z')) hp
    change mapOf δ 𝔅' L' hB' v₀' ((NodedSurface.sigma Y').polar (𝔅'.chart z'.1.2) p) = mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart (ε z'.1.2)) p) at e1
    rw [hy, mapOf_upper 𝔅 L z v₀ hp, mapOf_upper 𝔅' L' z' v₀' hp, ← h2] at e1
    refine Eq.trans ?_ e1.symm
    -- the phases
    have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
    obtain ⟨a, b, ha, hb, m, e⟩ := FamConv.phase_limit 𝔅 hγ z hPz w hw hP
    obtain ⟨m₁, e₁⟩ := ha.unique hinj (b := (cst v₀ true z₀).2 + 0) (ph_of_rem (g' := loopR (L.emb ∘ L.γ z₀.1.1)) (fun t => by rw [hLγ, add_zero]) (fun p hp => mapOf_src 𝔅 L v₀ true z₀ hP hp) fun ε hε => tail_rem 𝔅 L v₀ _ _ hε)
    obtain ⟨m₂, e₂⟩ := hb.unique hinj (b := (cst v₀ false z).2 + 0) (ph_of_rem (g' := loopR (L.emb ∘ L.γ z.1.1)) (fun t => by rw [hγz, hLγ, add_zero]) (fun p hp => mapOf_src 𝔅 L v₀ false z hPz hp) fun ε hε => tail_rem 𝔅 L v₀ _ _ hε)
    have e₃ : (cst v₀ true z₀).2 = ((ZSp.par v₀).1 z₀).2.2.1 := rfl
    have e₄ : (cst v₀ false z).2 = ((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2 := rfl
    have ez := perOf_congr (hPz.trans hP.symm)
    have e₅ : ((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2 = ((ZSp.par v₀).1 z₀).2.2.1 + covOf B z₀.1.1 * FamConv.tw₀ v₀ z w + ((m + m₁ - m₂ : ℤ) : ℝ) := by
      rw [← e₄, covOf_of hP]; rw [e₃] at e₁; push_cast; linarith
    rw [e₅, stdEnd_add_int, hγz, ez.1, ez.2]
    rfl

/-- Weights of equal orbits. -/
theorem exists_cast_pos (δ : WeightSequence J) {o o' : OrbitsStar H} (h : o = o') : ∃ e : (posSc N (δ.wt o) (δ.wt_pos _).le (δ.wt_mono _)) 0 → (posSc N (δ.wt o') (δ.wt_pos _).le (δ.wt_mono _)) 0, Continuous e ∧ ∀ u p, halfP (e u) p = halfP u p := by
  subst h; exact ⟨id, continuous_id, fun _ _ => rfl⟩

/-- A free puncture of `B'` which lies at an end of an interface pair of `B` has the sign of this end. -/
theorem mem_pos_restr (hB : B.IsBuilding 3 (δ.δ 0).δ) (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (hR : B'.IsRestr B ε) (y : FreePunct B') {d : Bool} {z : IfacePair B} (hy : ε y.1 = src d z) : y.1 ∈ B'.pos ↔ d = true := by
  have h1 := PEnd.sgn_cases hB' (.inr (.inr y))
  have h2 : ε y.1 ∈ B.posAll ↔ d = true := by
    cases d
    · have h3 := PEnd.sgn_cases hB (.inr (.inl z))
      rw [hy]
      refine ⟨fun h => ?_, fun h => by simp at h⟩
      rcases h3 with h3 | h3
      · exact absurd h3.2 (by change (-1 : ℝ) ≠ 1; norm_num)
      · exact absurd h h3.1
    · have h3 := PEnd.sgn_cases hB (.inl z)
      rw [hy]
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      rcases h3 with h3 | h3
      · exact h3.1
      · exact absurd h3.2 (by change (1 : ℝ) ≠ -1; norm_num)
  rw [← h2, hR.posAll]
  by_cases hp : y.1 ∈ B'.pos
  · refine iff_of_true hp ?_
    rcases h1 with h1 | h1
    · exact h1.1
    · exact absurd h1.2 (by rw [show PEnd.sgn (.inr (.inr y)) = 1 from if_pos hp]; norm_num)
  · refine iff_of_false hp fun h => ?_
    rcases h1 with h1 | h1
    · exact absurd h1.2 (by rw [show PEnd.sgn (.inr (.inr y)) = -1 from if_neg hp]; norm_num)
    · exact h1.1 h

/-! ## 2. The pieces -/

namespace FamConv

variable {P₀ F₀ : Set (NodedSurface.sigma Y).S} {P₀' F₀' : Set (NodedSurface.sigma Y').S} {𝓕 : BuildingFamily B P₀ F₀} {𝓕' : BuildingFamily B' P₀' F₀'} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs ys : ι → Building H 3 (δ.δ 0).δ}

/-- **The chain of necks and trivial cylinders of `B` over the interface pair `z'` of `B'`**; the parameter of `S'_{r'}` at `z'` is that of the chain. -/
def HasChain (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β v₀' l ys) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (z' : IfacePair B') : Prop :=
  ∃ (P : orbits H) (γ : EmbeddedLoop E Q) (z₀ z : IfacePair B) (w : List (Step B)), γ ∈ P.1.reps ∧ L.γ z₀.1.1 = γ.1 ∧ B.orbit z₀.1.1 = some P ∧ B.orbit z.1.1 = some P ∧ ε z'.1.1 = z₀.1.1 ∧ ε z'.1.2 = z.1.2 ∧
    IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1 ∧ (∀ σ ∈ w, B.IsTrivialCyl σ.p) ∧ ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (C'.rr z' i)

/-- **The free puncture `y'` of `B'`** is a free puncture of `B`, or the beginning of a chain which ends at a free puncture or at an interface which is not glued. -/
def HasEnd (C : FamConv 𝓕 L β v₀ l αs) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (y' : (NodedSurface.sigma Y').S) : Prop :=
  ε y' ∈ B.neg ∪ B.pos ∨ ∃ (P : orbits H) (γ : EmbeddedLoop E Q) (d : Bool) (z₀ : IfacePair B) (w : List (Step B)) (y : (NodedSurface.sigma Y).S), γ ∈ P.1.reps ∧ L.γ z₀.1.1 = γ.1 ∧ B.orbit z₀.1.1 = some P ∧ ε y' = src d z₀ ∧
    IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y ∧ (∀ σ ∈ w, B.IsTrivialCyl σ.p) ∧ C.IsStop d w y

variable {C : FamConv 𝓕 L β v₀ l αs} {C' : FamConv 𝓕' L' β v₀' l ys} {Φ : ∀ i, (C'.srf i).S → (C.srf i).S} {D : ι → ℝ}

/-- **The reading of the piece** `(a ∘ Φ - D, u ∘ Φ)` is the reading of `q_i`. -/
theorem read_link (hL : LoopRestr L' L ε) {i : ι} (hd : ∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + D i) {y : (NodedSurface.sigma Y').S} {x x₀ : (NodedSurface.sigma Y).S} (h : Φ i (𝓕'.prP (C'.pp i) y) = 𝓕.prP (C.pp i) x)
    (hx : flo hB (ε y) = flo hB x₀) :
    𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) y = C.rdAt i x₀ x := by
  have h1 := hd y
  rw [hx] at h1
  refine Prod.ext ?_ ?_
  · change C.a' i (Φ i (𝓕'.prP (C'.pp i) y)) - D i - gluedShift (C'.r i) (flo hB' y) = C.a' i (𝓕.prP (C.pp i) x) - gluedShift (C.r i) (flo hB x₀)
    rw [h, h1]; ring
  · change L'.emb (C.u' i (Φ i (𝓕'.prP (C'.pp i) y))) = L.emb (C.u' i (𝓕.prP (C.pp i) x))
    rw [h, hL.emb]

variable [HasProperEmbedding E Q] {ρ₀ ℓ₀ : ℝ}

/-- **An interface pair of `B'`**: the pieces have coordinates which converge to those of `B'`. -/
theorem piece_iface (hn : 2 ≤ n) (hβ : IsCutoff β) (h𝓕 : 𝓕.IsNat ρ₀) (h1 : OneOnCyl B P₀) (hv : IsCenter 𝓕.𝔅 L v₀) (hv' : IsCenter 𝓕'.𝔅 L' v₀') (hh : HolCyl B J) (hγL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')
    (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff (cylSet B) ℓ₀) (hR : B'.IsRestr B ε) (hDi : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hL : LoopRestr L' L ε) (hΦ : ∀ᶠ i in l, IsLink C C' ε i (Φ i)) {z' : IfacePair B'} (hpos : ∀ᶠ i in l, 0 < C'.rr z' i)
    (hd : ∀ᶠ i in l, ∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + D i) (hc : HasChain C C' ε z') :
    ∃ (P₂ : ι → W4) (h₂ : ι → (WeightedOrbit.sc (ifaceOrb δ L' hB' z')) 0), Tendsto P₂ l (𝓝 ((ZSp.par v₀').1 z')) ∧ Tendsto h₂ l (𝓝 (ifaceH 𝓕'.𝔅 L' hB' z' v₀')) ∧
      ∀ᶠ i in l, IsIfaceVal β (ifaceOrb δ L' hB' z') (L'.emb ∘ L'.γ z'.1.1) (C'.rr z' i) (P₂ i) (h₂ i)
          (fun ζ => 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((𝓕'.𝔅.chart z'.1.1).symm ζ))
          (fun ζ => 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((𝓕'.𝔅.chart z'.1.2).symm ζ)) ∧
        (∃ n : ℤ, (P₂ i).2.2.2 = ((C'.P i).1 z').2.2.2 + n) ∧ parGl (perOf B' z'.1.1) (C'.rr z' i, P₂ i) = parGl (perOf B' z'.1.1) (C'.rr z' i, (C'.P i).1 z') := by
  obtain ⟨P, γ, z₀, z, w, hγ, hLγ, hP, hPz, hx, hy, hw, ht, hρ⟩ := hc
  have hT : ∀ σ ∈ w, CylOn B (cylSet B) σ := fun σ hσ => (hw.isCylStep hσ).cylOn hv hh hγ (ht σ hσ)
  have hs := h𝓕.strFix h1 C
  have m1 : z'.1.1 ∈ (endSystem δ hB').pts := (iface_mem_pts z').1
  have m2 : z'.1.2 ∈ (endSystem δ hB').pts := (iface_mem_pts z').2
  obtain ⟨j1, j2, j3⟩ := h𝓕.isJCyl_neck h1 hv hh C hℓ hol hγ hw ht hρ
  have hln := link_neck hs hDi hx hy hw hT hρ
  let vx : ι → ℂ → Tgt N := fun i ζ => 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((𝓕'.𝔅.chart z'.1.1).symm ζ)
  let vy : ι → ℂ → Tgt N := fun i ζ => 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((𝓕'.𝔅.chart z'.1.2).symm ζ)
  have fl : ∀ {x : (NodedSurface.sigma Y').S}, x ∈ (endSystem δ hB').pts → ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → flo hB (ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart x) p)) = flo hB (ε x) := fun {x} hx p hp => by
    rw [hDi.polar ((mem_pts_iff hB').1 hx) hp]
    exact flo_polar 𝓕.𝔅 hB ((mem_pts_iff hB).2 (hR.mem_ends hB' ((mem_pts_iff hB').1 hx))) hp
  have hvx : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < C'.rr z' i → p.1 < (C.tot' i z w).1) → vx i (expPolar p) = C.rdAt i z₀.1.1 (C.walkPt i w z₀.1.1 p) := by
    filter_upwards [hln, hΦ, hd] with i a1 a2 a3 p hp hp'
    exact read_link hL a3 ((a1 _ a2).2.1 p hp hp') ((fl m1 hp).trans (by rw [hx]))
  have hvy : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < C'.rr z' i → p.1 < (C.tot' i z w).1) → vy i (expPolar p) = C.rdAt i z.1.2 (C.backPt i z w p) := by
    filter_upwards [hln, hΦ, hd] with i a1 a2 a3 p hp hp'
    exact read_link hL a3 ((a1 _ a2).2.2 p hp hp') ((fl m2 hp).trans (by rw [hy]))
  obtain ⟨h₀, P', h, b1, b2, b3, b4, b5⟩ := exists_neck_walk hn hβ C hP hγ hLγ hw hρ j1 j2 j3 hvx hvy
  obtain ⟨ho, hγ'⟩ := ifaceOrb_restr (δ := δ) (hB := hB) (hB' := hB') hR hL hx
  obtain ⟨ex, ey⟩ := iface_match hR hDi hL hγL hv hv' hx hy hγ hP hPz hLγ hw b1 b2
  have hinj : Injective (L.emb ∘ L.γ z₀.1.1) := by rw [hLγ]; exact L.embedding.injective.comp γ.2.inj
  refine iface_transfer ho hγ' hinj ex ey b3 b4 (C'.rr_lim z') (b5.mono fun i h => h.1) (C'.parI_lim z') ?_
  filter_upwards [b5, hpos, hln, hΦ, C.tot'_int z w, C'.twi_int z', hρ, C.rr_nonneg] with i a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨e1, k, e2⟩ := (a3 _ a4).1 a2
  obtain ⟨m, hm⟩ := a5 ((C.pos_iff a8 a7).1 a2)
  obtain ⟨m', hm'⟩ := a6 a2
  refine ⟨a2, ⟨m' - k - m, ?_⟩, (a1.2.2 a2).trans e1.symm⟩
  rw [a1.2.1]
  change C.tw i z w = C'.th z' i + _
  push_cast; linarith

/-- **A free puncture of `B'`**: the pieces have constants, phases and remainders which converge to those of `B'`. -/
theorem piece_free (hn : 2 ≤ n) (hβ : IsCutoff β) (h𝓕 : 𝓕.IsNat ρ₀) (h1 : OneOnCyl B P₀) (hv : IsCenter 𝓕.𝔅 L v₀) (hv' : IsCenter 𝓕'.𝔅 L' v₀') (hh : HolCyl B J)
    (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff (cylSet B) ℓ₀) (hR : B'.IsRestr B ε) (hDi : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hL : LoopRestr L' L ε) (hΦ : ∀ᶠ i in l, IsLink C C' ε i (Φ i))
    (hd : ∀ᶠ i in l, ∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + D i) (y' : FreePunct B') (hc : HasEnd C ε y'.1) :
    ∃ (P₂ : ι → ℝ × ℝ) (h₂ : ι → (frSc N δ B' y'.1) 0), Tendsto P₂ l (𝓝 ((ZSp.par v₀').2 y')) ∧ Tendsto h₂ l (𝓝 (freeH 𝓕'.𝔅 L' hB' y' v₀')) ∧
      ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) = frStd L' y'.1 (P₂ i) p + halfP (h₂ i) (upP p) := by
  have m0 : y'.1 ∈ B'.punct := PEnd.pt_mem (.inr (.inr y'))
  have m1 : y'.1 ∈ (endSystem δ hB').pts := (mem_pts_iff hB').2 (.inl m0)
  have hs := h𝓕.strFix h1 C
  have fl : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → flo hB (ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p)) = flo hB (ε y'.1) := fun {p} hp => by
    rw [hDi.polar (.inl m0) hp]
    exact flo_polar 𝓕.𝔅 hB ((mem_pts_iff hB).2 (hR.mem_ends hB' (.inl m0))) hp
  have hg : loopR (L'.emb ∘ L'.γ y'.1) = loopR (L.emb ∘ L.γ (ε y'.1)) := by rw [hL.emb, hL.γ]
  have hinj : Injective (L'.emb ∘ L'.γ y'.1) := (L'.isLoopEmbedding δ hB' m0).inj
  have hcen : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (ε y'.1)) p) = frStd L' y'.1 ((ZSp.par v₀').2 y') p + halfP (freeH 𝓕'.𝔅 L' hB' y' v₀') (upP p) := fun p hp =>
    (center_polar hR hDi hL hv hv' (.inr (.inr y')) hp).symm.trans (mapOf_free 𝓕'.𝔅 L' hB' y' v₀' hp)
  -- it suffices to find converging data in terms of the limit of `B`
  suffices key : ∃ (c m : ι → ℝ) (c₀ m₀ : ℝ) (h : ι → (frSc N δ B' y'.1) 0) (h₀ : (frSc N δ B' y'.1) 0), Tendsto c l (𝓝 c₀) ∧ Tendsto m l (𝓝 m₀) ∧ Tendsto h l (𝓝 h₀) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (ε y'.1)) p) = frStd L' y'.1 (c₀, m₀) p + halfP h₀ (upP p)) ∧
      ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) = frStd L' y'.1 (c i, m i) p + halfP (h i) (upP p) by
    obtain ⟨c, m, c₀, m₀, h, h₀, k1, k2, k3, k4, k5⟩ := key
    obtain ⟨P₂, q1, q2, q3⟩ := free_transfer hinj (n₀ := (ZSp.par v₀').2 y') (h₀' := freeH 𝓕'.𝔅 L' hB' y' v₀') (fun p hp => (k4 p hp).symm.trans (hcen p hp)) k1 k2 k3
    exact ⟨P₂, h, q1, q2, k5.mono fun i hi p hp => (hi p hp).trans (congrArg (· + _) (q3 i p).symm)⟩
  have ho : B.orbit (ε y'.1) = B'.orbit y'.1 := (hR.orbit _).symm
  have hpk := perOf_congr ho.symm
  rcases hc with hf | ⟨P, γ, d, z₀, w, y, hγ, hLγ, hP, hx, hw, ht, hst⟩
  · -- a free puncture of `B`
    let yB : FreePunct B := ⟨ε y'.1, hf⟩
    obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ ho
    have hsg : ε y'.1 ∈ B.pos ↔ y'.1 ∈ B'.pos := by
      have h1 := PEnd.sgn_cases hB' (.inr (.inr y'))
      have h2 := PEnd.sgn_cases hB (.inr (.inr yB))
      have h3 := hR.posAll y'.1
      by_cases a : y'.1 ∈ B'.pos <;> by_cases b : ε y'.1 ∈ B.pos
      · exact iff_of_true b a
      · exfalso
        rw [show PEnd.sgn (.inr (.inr y')) = 1 from if_pos a] at h1
        rw [show PEnd.sgn (.inr (.inr yB)) = -1 from if_neg b] at h2
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · norm_num at h2
          · exact h2.1 (h3.2 h1.1)
        · norm_num at h1
      · exfalso
        rw [show PEnd.sgn (.inr (.inr y')) = -1 from if_neg a] at h1
        rw [show PEnd.sgn (.inr (.inr yB)) = 1 from if_pos b] at h2
        rcases h1 with h1 | h1
        · norm_num at h1
        · rcases h2 with h2 | h2
          · exact h1.1 (h3.1 h2.1)
          · norm_num at h2
      · exact iff_of_false b a
    have hst : ∀ n p, frStd L (ε y'.1) n p = frStd L' y'.1 n p := fun n p => by
      unfold frStd frPer frCov
      rw [hg]
      by_cases a : y'.1 ∈ B'.pos
      · rw [if_pos a, if_pos a, if_pos (hsg.2 a), if_pos (hsg.2 a), hpk.1, hpk.2]
      · rw [if_neg a, if_neg a, if_neg fun h => a (hsg.1 h), if_neg fun h => a (hsg.1 h), hpk.1, hpk.2]
    have hP : Tendsto (fun i => (C.P i).2 yB) l (𝓝 ((ZSp.par v₀).2 yB)) := (((continuous_apply yB).comp continuous_snd).tendsto _).comp C.P_lim
    refine ⟨_, _, _, _, fun i => e (C.hf i yB), e (freeH 𝓕.𝔅 L hB yB v₀), (continuous_fst.tendsto _).comp hP, (continuous_snd.tendsto _).comp hP, (he.tendsto _).comp (C.hf_lim yB), fun p hp => ?_, ?_⟩
    · rw [he']; exact (mapOf_free 𝓕.𝔅 L hB yB v₀ hp).trans (congrArg (· + _) (hst _ _))
    · filter_upwards [C.free, hΦ, hd, C.eventually_goodDom hs, C'.eventually_goodDom C'.strFix_empty] with i a1 a2 a3 G G' p hp
      have e1 : ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (ε y'.1)) p := hDi.polar (.inl m0) hp
      have e2 := a2.proj _ (G'.free_mem y'.2 hp) (by rw [e1]; exact G.free_mem hf hp)
      rw [read_link (x₀ := ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p)) hL a3 e2 rfl, C.rdAt_eq i rfl, e1, he']
      exact (a1 yB p hp).trans (congrArg (· + _) (hst _ _))
  · -- the beginning of a chain
    have hT : ∀ σ ∈ w, CylOn B (cylSet B) σ := fun σ hσ => (hw.isCylStep hσ).cylOn hv hh hγ (ht σ hσ)
    have hj := h𝓕.isJCyl_end h1 hv hh C hℓ hol hγ hw ht hst
    have hsg := mem_pos_restr hB hB' hR y' hx
    have hrd : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → 𝓕'.readMap (δ := δ) (hB := hB') L' (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ)) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) =
        (C.walkA w (src d z₀) i p, L.emb (C.walkU w (src d z₀) i p)) := by
      filter_upwards [link_end hs hDi y'.2 hx hw hT hst, hΦ, hd] with i a1 a2 a3 p hp
      exact read_link hL a3 (a1 _ a2 p hp) ((fl hp).trans (by rw [hx]))
    cases d
    · -- downwards
      have hya : y'.1 ∉ B'.pos := fun h => by simpa using hsg.1 h
      have oz : B.orbit z₀.1.1 = B'.orbit y'.1 := by rw [← ho, hx]; exact hB.orbit_iface _ _ z₀.2
      have gz : L.γ z₀.1.1 = L.γ (ε y'.1) := by rw [hx]; exact L.iface _ _ z₀.2
      have pz := perOf_congr oz.symm
      obtain ⟨c, m, h, q1, q2, q3, q4⟩ := exists_end_walk_down hn hβ C hP hγ hLγ hw hst hj
      obtain ⟨W, hW, hW'⟩ := exists_revEnd (N := N) (δ := δ.wt (B.orbit z₀.1.1)) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)
      obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ oz
      have hst' : ∀ c m p, stdEnd (loopR (L.emb ∘ L.γ z₀.1.1)) (-perOf B z₀.1.1) (-(covOf B z₀.1.1 : ℤ)) c m p = frStd L' y'.1 (c, m) p := fun c m p => by
        unfold frStd frPer frCov
        rw [if_neg hya, if_neg hya, hg, gz, pz.1, pz.2]
      refine ⟨c, m, _, _, fun i => e (W (h i)), e (W _), q1, q2, (he.tendsto _).comp ((hW.tendsto _).comp q3), fun p hp => ?_, ?_⟩
      · have e1 := mapOf_upper 𝓕.𝔅 L z₀ v₀ hp
        rw [hst'] at e1
        rw [hx]
        exact e1.trans (congrArg (frStd L' y'.1 _ p + ·) ((he' _ _).trans (hW' _ p hp)).symm)
      · filter_upwards [hrd, q4] with i a1 a2 p hp
        rw [a1 p hp, he', hW' _ p hp, ← hst']; exact a2 p hp
    · -- upwards
      have hya : y'.1 ∈ B'.pos := hsg.2 rfl
      have oz : B.orbit z₀.1.1 = B'.orbit y'.1 := by rw [← ho, hx]; rfl
      have gz : L.γ z₀.1.1 = L.γ (ε y'.1) := by rw [hx]; rfl
      have pz := perOf_congr oz.symm
      obtain ⟨c, m, h, q1, q2, q3, q4⟩ := exists_end_walk_up hn hβ C hP hγ hLγ hw hst hj
      obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ oz
      have hst' : ∀ c m p, stdEnd (loopR (L.emb ∘ L.γ z₀.1.1)) (perOf B z₀.1.1) (covOf B z₀.1.1) c m p = frStd L' y'.1 (c, m) p := fun c m p => by
        unfold frStd frPer frCov
        rw [if_pos hya, if_pos hya, hg, gz, pz.1, pz.2]
      refine ⟨c, m, _, _, fun i => e (h i), e _, q1, q2, (he.tendsto _).comp q3, fun p hp => ?_, ?_⟩
      · have e1 := mapOf_lower 𝓕.𝔅 L z₀ v₀ hp
        rw [hst'] at e1
        rw [hx]
        exact e1.trans (congrArg (frStd L' y'.1 _ p + ·) (he' _ _).symm)
      · filter_upwards [hrd, q4] with i a1 a2 p hp
        rw [a1 p hp, he', ← hst']; exact a2 p hp

/-- **The pieces of convergent solutions converge.** Let `q_i` converge to `B`, in a natural family with one additional point on every trivial cylinder, and let `∂̄ q_i = 0` at the depth `> ℓ₀` and on the trivial cylinders. Let the surfaces `S'_{r'}` of `B'` lie in those of `q_i`, with necks which are chains of necks and trivial
cylinders of `B`. If the maps `q_i ∘ Φ_i`, moved by the constants `D_i`, are the maps of a family which converges to `B'` up to the depth `2`, then they converge to `B'`, also at the ends. -/
theorem pieces_converge (hn : 2 ≤ n) (hβ : IsCutoff β) (h𝓕 : 𝓕.IsNat ρ₀) (h1 : OneOnCyl B P₀) (hv : IsCenter 𝓕.𝔅 L v₀) (hv' : IsCenter 𝓕'.𝔅 L' v₀') (hh : HolCyl B J) (hγL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')
    (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff (cylSet B) ℓ₀) (hR : B'.IsRestr B ε) (hDi : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hL : LoopRestr L' L ε) (hΦ : ∀ᶠ i in l, IsLink C C' ε i (Φ i)) (hpos : ∀ᶠ i in l, ∀ z', 0 < C'.rr z' i)
    (hd : ∀ᶠ i in l, ∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + D i) (hc : ∀ z', HasChain C C' ε z') (he : ∀ y' : FreePunct B', HasEnd C ε y'.1)
    (hsame : ∀ᶠ i in l, ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1), (∀ z ∈ B'.punct, y ∉ (𝓕'.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2))) →
      C.a' i (Φ i (𝓕'.prP (C'.pp i) y)) - D i = C'.a' i (𝓕'.prP (C'.pp i) y) ∧ C.u' i (Φ i (𝓕'.prP (C'.pp i) y)) = C'.u' i (𝓕'.prP (C'.pp i) y))
    (hbd : ∀ᶠ i in l, (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ))).IsBuilding 3 (δ.δ 0).δ) :
    ∃ p : ι → (𝓕'.PSp N hB') 0, Tendsto p l (𝓝 (𝓕'.pZero N hB' v₀')) ∧ ∀ᶠ i in l, (∀ m, 0 ≤ (p i).1.1 m) ∧ ∃ hb : (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO (p i)) (p i).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' (𝓕'.agrees_parO (p i)) (p i).1).punct, (glueMap β 𝓕'.𝔅 L' (𝓕'.agrees_parO (p i)) (p i).1 ζ).2 ∈ range L'.emb) ∧
      gluePar (p i).1 = gluePar (C'.pp i).1 ∧ ∀ hb₀ : (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ))).IsBuilding 3 (δ.δ 0).δ, ∃ Θ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb₀⟩, ∀ y, Θ.φ.φ (𝓕'.prP (p i) y) = 𝓕'.prP (C'.pp i) y := by
  classical
  let cs : ι → Building H 3 (δ.δ 0).δ := fun i => if h : (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ))).IsBuilding 3 (δ.δ 0).δ then ⟨_, _, h⟩ else αs i
  have hiso : ∀ᶠ i in l, ∃ hb : (𝓕'.gluedData (C'.pp i) (fun ζ => C.a' i (Φ i ζ) - D i) (fun ζ => C.u' i (Φ i ζ))).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (cs i)) := hbd.mono fun i h => ⟨h, by
    rw [show cs i = ⟨_, _, h⟩ from dif_pos h]; exact ⟨Building.Iso.refl _⟩⟩
  let _ := hB'.fintypeFree
  choose P₂ h₂ a1 a2 a3 using fun z' : IfacePair B' => piece_iface hn hβ h𝓕 h1 hv hv' hh hγL hℓ hol hR hDi hL hΦ (hpos.mono fun i h => h z') hd (hc z')
  choose P₃ h₃ b1 b2 b3 using fun y' : FreePunct B' => piece_free hn hβ h𝓕 h1 hv hv' hh hℓ hol hR hDi hL hΦ hd y' (he y')
  have a3 := eventually_all.2 a3
  refine Exists.elim (C'.replace (P₂ := fun i => (fun z' => P₂ z' i, fun y' => P₃ y' i)) (hi := fun i z' => h₂ z' i) (hf := fun i y' => h₃ y' i) _ _ hiso ?_ ?_ ?_ ?_ a2 ?_ b2 (eventually_all.2 b3)) ?_
  rotate_right
  · intro C₂ hC₂
    obtain ⟨p, hp, h⟩ := C₂.exists_params_proj hβ
    refine ⟨p, hp, ?_⟩
    filter_upwards [h, hC₂, hbd] with i ⟨c1, hb, c2, c6, c3⟩ ⟨c7, c4⟩ c5
    refine ⟨c1, hb, c2, c6.trans c7, fun hb₀ => ?_⟩
    obtain ⟨hb₁, Θ, hΘ⟩ := c4 hb₀
    obtain ⟨Θ', hΘ'⟩ := c3 hb₁
    exact ⟨Θ'.trans Θ, fun y => (congrArg Θ.φ.φ (hΘ' y)).trans (hΘ y)⟩
  · filter_upwards [hsame] with i h y hy hy'
    obtain ⟨e1, e2⟩ := h y hy hy'
    unfold BuildingFamily.readMap
    exact Prod.ext (congrArg (· - _) e1) (congrArg L'.emb e2)
  · exact (tendsto_pi_nhds.2 a1).prodMk_nhds (tendsto_pi_nhds.2 b1)
  · exact a3.mono fun i h z' => (h z').2.1
  · exact a3.mono fun i h z' => (h z').2.2
  · exact a3.mono fun i h z' => (h z').1

end FamConv

end SFT
