import SFT.Building.PiecesNearWalk

/-!
# Convergence of the ends of the pieces, for any number of floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (buildings with trivial cylinders, gluing at the interfaces); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), §5 (long cylinders of small area).  The argument is ours.

Let `q_i` converge to a building `B`, and let `x` be a puncture of `B` at an interface.  Behind this interface there may be a chain of orbit cylinders.  If the chain ends at a free puncture of `B`, or if for each `i` one of its
interfaces is not glued, the end of `q_i` at `x` is an infinite half-cylinder.

* `FamConv.walkA`, `walkU`: the two components of `q_i` on the end at `x`, continued through the chain.
* `FamConv.IsStop`: the chain ends at a free puncture, or an interface in it or at its end is not glued.
* **`FamConv.exists_end_walk_up`**, **`FamConv.exists_end_walk_down`**: if `q_i` is holomorphic there for `s > ℓ₀`, then its constants and remainders on this end converge to those of `B` at `x`, in the full weighted norm.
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

/-- The last cylinder of a chain. -/
lemma IsWalk.exists_last {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} : ∀ {w : List (Step B)} {σ : Step B} {x y : (NodedSurface.sigma Y).S},
    IsWalk 𝔅 L v₀ d P γ x (σ :: w) y → ∃ τ, IsCylStep 𝔅 L v₀ d P γ τ ∧ τ.p = y
  | [], σ, x, y, h => ⟨σ, h.2.1, h.2.2⟩
  | τ :: w, σ, x, y, h => IsWalk.exists_last h.2.2

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The first component of `q_i` on the end at `x`, continued through the chain, measured from the floor of `x`. -/
def walkA (C : FamConv 𝓕 L β v₀ l αs) (w : List (Step B)) (x : (NodedSurface.sigma Y).S) (i : ι) (p : ℝ × ℝ) : ℝ :=
  C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.walkPt i w x p)) - gluedShift (C.r i) (flo hB x)

/-- The component in `Q` of `q_i` on this end. -/
def walkU (C : FamConv 𝓕 L β v₀ l αs) (w : List (Step B)) (x : (NodedSurface.sigma Y).S) (i : ι) (p : ℝ × ℝ) : Q :=
  C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.walkPt i w x p))

/-- **The end is a half-cylinder**: the chain `w` ends at a free puncture `y` of `B`, or at the interface pair `z`, and for all large `i` one of the interfaces of `w` or `z` is not glued. -/
inductive IsStop (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (w : List (Step B)) (y : (NodedSurface.sigma Y).S) : Prop
  | free (h : y ∈ B.neg ∪ B.pos) (hd : y ∈ B.pos ↔ d = true)
  | broken (z : IfacePair B) (h : y = src d z) (hz : ∀ᶠ i in l, C.Unbroken i w → C.rr z i = 0)

/-- The loops at the end of a chain with at least one cylinder. -/
theorem nearDisc_of_walk (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {w : List (Step B)} {σ : Step B} {x : (NodedSurface.sigma Y).S} {z : IfacePair B}
    (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x (σ :: w) (src d z)) : C.NearDisc d P γ (src d z) (fun i => 0 < C.rr z i) (C.len z) := by
  obtain ⟨τ, hτ, e⟩ := hw.exists_last
  exact C.nearDisc_iface hβ hγ (by rw [← orbit_src hB d z, ← e]; exact hτ.orbit_p) fun p hp => hτ.rem_src e hp

/-- **The loops on an end which is continued through a chain.** -/
theorem exists_nearAt_end (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {z₀ : IfacePair B} (hP : B.orbit z₀.1.1 = some P) {w : List (Step B)} {y : (NodedSurface.sigma Y).S}
    (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (hs : C.IsStop d w y) : ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, S < s →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (src d z₀) (C.walkPt i w (src d z₀) p)) s := by
  cases w with
  | nil =>
    obtain rfl : src d z₀ = y := hw
    cases hs with
    | free h hd =>
      refine absurd ?_ (disjoint_left.1 hB.free_nodal (show src d z₀ ∈ B.neg ∪ B.mark ∪ B.pos from h.elim (fun h => .inl (.inl h)) .inr))
      cases d
      exacts [⟨_, z₀.2.1, Sym2.mem_mk_right _ _⟩, ⟨_, z₀.2.1, Sym2.mem_mk_left _ _⟩]
    | broken z h hz =>
      have hPz : B.orbit z.1.1 = some P := by rw [← orbit_src hB d z, ← h, orbit_src hB d z₀, hP]
      obtain ⟨b, hb, k⟩ := C.nearAt_iface hβ d z hPz hγ
      refine ⟨b, hb, fun ρ hρ => ?_⟩
      obtain ⟨S₁, hS₁, h1⟩ := tail_rem 𝓕.𝔅 L v₀ d z (half_pos (half_pos hρ))
      obtain ⟨S₂, hS₂, h2⟩ := tail_rem 𝓕.𝔅 L v₀ (!d) z (half_pos (half_pos hρ))
      refine ⟨S₁, hS₁, ?_⟩
      filter_upwards [k ρ S₁ S₂ hρ hS₁ hS₂ h1 h2, hz] with i a1 a2 s hs
      have a3 := a1 s hs fun h3 => absurd (a2 fun _ h => absurd h List.not_mem_nil) h3.ne'
      simp only [walkPt]
      rwa [← h] at a3
  | cons σ w =>
    obtain ⟨e, hσ, hw'⟩ := id hw
    have fin : ∀ {T : ι → Prop} {R : ι → ℝ}, C.NearDisc d P γ y T R → (∀ᶠ i in l, C.Unbroken i (σ :: w) → ¬ T i) → ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, S < s →
        NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (src d z₀) (C.walkPt i (σ :: w) (src d z₀) p)) s := fun {T R} hT hn => by
      obtain ⟨b, hb, k⟩ := C.exists_nearAt_step hβ hγ hσ (C.exists_nearAt_walk hβ hγ w hw' (fun z hz p hp => hσ.rem_src hz hp) hT)
      refine ⟨b, hb, fun ρ hρ => ?_⟩
      obtain ⟨S, hS, k1⟩ := k ρ hρ
      obtain ⟨S₁, hS₁, h1⟩ := tail_rem 𝓕.𝔅 L v₀ d σ.z (half_pos (half_pos hρ))
      refine ⟨S₁, hS₁, ?_⟩
      filter_upwards [k1 S₁ hS₁ h1, hn] with i a1 a2 s hs
      rw [e]
      exact a1 s hs fun h3 h4 => absurd h4 (a2 h3)
    cases hs with
    | free h hd =>
      obtain ⟨τ, hτ, rfl⟩ := hw.exists_last
      exact fin (C.nearDisc_free hγ hτ h hd fun _ => 0) (.of_forall fun _ _ => not_false)
    | broken z h hz =>
      subst h
      exact fin (C.nearDisc_of_walk hβ hγ hw) (hz.mono fun i h h' => by rw [h h']; exact lt_irrefl _)

/-- The maps converge on bounded parts of the two discs at an interface. -/
theorem locTendsto_src (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (z : IfacePair B) :
    LocTendsto (evP (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono)) l
      (fun i p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p) - stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) (cst v₀ true z).1 (cst v₀ true z).2 p) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) ∧
    LocTendsto (evN (N := N) (δ := (ifaceOrb δ L hB z).δ) (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono)) l
      (fun i p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p) - stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) (cst v₀ false z).1 (cst v₀ false z).2 p)
      (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) :=
  locTendsto_iface hβ (o := ifaceOrb δ L hB z) (γ₀ := L.emb ∘ L.γ z.1.1) (L.contDiff hB (.inl (.inr ⟨_, z.2⟩))) (C.rr_nonneg.mono fun _ h => h z) (C.rr_lim z) (C.parI_lim z) (C.hi_lim z) (C.iface.mono fun _ h => h z)
    (C.tendsto_circle.mono fun _ h _ t => h _ (iface_mem_pts z).2 t)

variable [HasProperEmbedding E Q]

/-- The common part of the two directions. -/
private theorem exists_end_walk (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} (hP : B.orbit z.1.1 = some P) (hγ : γ ∈ P.1.reps) (hLγ : L.γ z.1.1 = γ.1) {w : List (Step B)}
    {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z) w y) (hs : C.IsStop d w y) {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N} (hX : HalfEv (δ.wt (B.orbit z.1.1) 0) ev l) {h₀ : X}
    (loc : LocTendsto ev l (fun i p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p) - stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) (cst v₀ d z).1 (cst v₀ d z).2 p) h₀)
    {ℓ₀ : ℝ} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w (src d z) i) (C.walkU w (src d z) i)) :
    ∃ (c m : ι → ℝ) (h : ι → X), Tendsto c l (𝓝 (cst v₀ d z).1) ∧ Tendsto m l (𝓝 (cst v₀ d z).2) ∧ Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ((C.walkA w (src d z) i p, L.emb (C.walkU w (src d z) i p)) : Tgt N) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) (c i) (m i) p + ev (h i) p := by
  obtain ⟨b, hb, k⟩ := C.exists_nearAt_end hβ hγ hP hw hs
  rw [hLγ] at loc ⊢
  obtain ⟨ρ, hρ, key⟩ := exists_end_of_holomorphic (J := J) hn P.2 hγ L.smooth L.embedding L.immersion (d := δ.wt (B.orbit z.1.1) 0) (by rw [hP]; exact (δ.δ 0).admissible P) ((δ.δ 0).lt _) d b
  obtain ⟨S, hS, k1⟩ := k ρ hρ
  refine key hX (S₀ := max S ℓ₀) (a := C.walkA w (src d z)) (u := C.walkU w (src d z)) (w := fun i p => (C.walkA w (src d z) i p, L.emb (C.walkU w (src d z) i p))) ?_ (loc.congr fun ℓ => ?_)
  · filter_upwards [k1, hol] with i h1 h2
    exact ⟨NearCyl.of_nearAt (h2.mono fun s hs => (le_max_right _ _).trans_lt (WithBot.coe_lt_coe.1 hs.1)) fun s hs => h1 s ((le_max_left _ _).trans_lt (WithBot.coe_lt_coe.1 hs.1)), fun p _ => rfl⟩
  · filter_upwards [C.walkPt_start w (src d z) ℓ] with i h1 p hp hp'
    refine congrArg (· - _) ?_
    rw [← C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (src_mem_pts d z) hp), ← h1 p hp']; rfl

/-- **The ends of the pieces converge, chains above.**  Let `z = (x, y)` be an interface pair of `B`, and `w` a chain of necks and orbit cylinders which begins at `x` and goes up; let the chain end at a free puncture, or let
one of its interfaces, or the one behind it, be not glued for each `i`.  If `q_i → B` in `H³` and `q_i` is holomorphic for `s > ℓ₀` on the end at `x`, continued through the chain, then the asymptotic constants and the remainders
of `q_i` on this end converge to those of `B` at `x`, in the norm of `H^{3,δ₀}([0, ∞) × S¹)`. -/
theorem exists_end_walk_up (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} (hP : B.orbit z.1.1 = some P) (hγ : γ ∈ P.1.reps) (hLγ : L.γ z.1.1 = γ.1) {w : List (Step B)}
    {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z.1.1 w y) (hs : C.IsStop true w y) {ℓ₀ : ℝ} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w z.1.1 i) (C.walkU w z.1.1 i)) :
    ∃ (c m : ι → ℝ) (h : ι → (posSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).1) ∧ Tendsto m l (𝓝 ((ZSp.par v₀).1 z).2.2.1) ∧
      Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.walkA w z.1.1 i p, L.emb (C.walkU w z.1.1 i p)) : Tgt N) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) (c i) (m i) p + halfP (h i) (upP p) := by
  have hT : perOf B z.1.1 = sgn true * P.1.T := by rw [perOf_of hP, sgn_true, one_mul]
  have hk : (covOf B z.1.1 : ℤ) = sgnK true P.1.k := by rw [covOf_of hP]; rfl
  have loc := (C.locTendsto_src hβ z).1
  rw [hT, hk] at loc ⊢
  exact exists_end_walk hn hβ C (d := true) hP hγ hLγ hw hs (halfEv_pos N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) l) loc hol

/-- **The ends of the pieces converge, chains below**: the same for a chain which begins at the upper point `y` of the interface pair and goes down, in the coordinates `(-s, -t)` of a negative end. -/
theorem exists_end_walk_down (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} (hP : B.orbit z.1.1 = some P) (hγ : γ ∈ P.1.reps) (hLγ : L.γ z.1.1 = γ.1) {w : List (Step B)}
    {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ false P γ z.1.2 w y) (hs : C.IsStop false w y) {ℓ₀ : ℝ} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.walkA w z.1.2 i) (C.walkU w z.1.2 i)) :
    ∃ (c m : ι → ℝ) (h : ι → (negSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).2.1) ∧
      Tendsto m l (𝓝 (((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2)) ∧ Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.walkA w z.1.2 i p, L.emb (C.walkU w z.1.2 i p)) : Tgt N) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) (c i) (m i) p + halfN (h i) (dnP p) := by
  have hT : -perOf B z.1.1 = sgn false * P.1.T := by rw [perOf_of hP, sgn_false, neg_one_mul]
  have hk : -(covOf B z.1.1 : ℤ) = sgnK false P.1.k := by rw [covOf_of hP]; rfl
  have loc := (C.locTendsto_src hβ z).2
  rw [hT, hk] at loc ⊢
  exact exists_end_walk hn hβ C (d := false) hP hγ hLγ hw hs (halfEv_neg N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) l) loc hol

end FamConv

end SFT
