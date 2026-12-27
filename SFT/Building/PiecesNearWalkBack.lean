import SFT.Building.PiecesNearWalkEnds

/-!
# Chains of necks and orbit cylinders, read from the other end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (buildings with trivial cylinders, gluing at the interfaces); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), §5 (long cylinders of small area).  The argument is ours.

Let a chain `w` go up from a puncture `x` to the lower point of an interface pair `z`; both `x` and the upper point `y` of `z` may lie on components which are not trivial cylinders.

* `FamConv.backPt`: the end at `y`, continued downwards through the chain.  **`FamConv.walk_same`**: if all interfaces are glued, this is the end at `x`, read from the other end of the neck of the total length `tot'`.
* **`FamConv.exists_nearAt_back`**: the loops on this end are near those of trivial cylinders.
* **`eq_stdEnd_of_entire`**: a holomorphic cylinder `ℝ × S¹` all of whose loops are near those of trivial cylinders is a trivial cylinder.
* **`FamConv.phase_match`**: if an interface is not glued, the phases at `x` and `y` differ by `k` times the total twist of the chain.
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

section Entire

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {N : ℕ}

/-- **A holomorphic cylinder `ℝ × S¹` near trivial cylinders is a trivial cylinder.** -/
theorem eq_stdEnd_of_entire (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ)
    (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q), NearCyl J P Φ γ.1 b B ρ (cylI ⊥ ⊤) a u → ∃ c m, ∀ p, ((a p, Φ (u p)) : Tgt N) = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p := by
  obtain ⟨μ, -, ρ, hρ, C, -, key⟩ := exists_cylinder_decay_emb (J := J) hn hP hγ hΦ hemb himm hd h2 b B
  refine ⟨ρ, hρ, fun a u h => ?_⟩
  obtain ⟨⟨c, m⟩, hc⟩ := key a u ⊥ ⊤ ρ hρ le_rfl h.hol h.grad h.near
  refine ⟨c, sgn b * P.k * m, fun p => ?_⟩
  have h1 := hc 0 p ⟨bot_le, le_top⟩
  rw [norm_iteratedFDeriv_zero, show wL μ ⊥ p.1 = 0 from rfl, show wR μ ⊤ p.1 = 0 from rfl, add_zero, mul_zero] at h1
  rw [← stdCyl_eq]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end Entire

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The length and the twist of the chain with the last neck, at the interface pair `z`. -/
def tot' (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) : ℝ × ℝ := C.tot i w + (C.len z i, C.twi z i)

/-- All necks are glued, also the one at `z`. -/
def Unbroken' (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) : Prop := C.Unbroken i w ∧ 0 < C.rr z i

lemma unbroken'_cons (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {z : IfacePair B} {σ : Step B} {w : List (Step B)} : C.Unbroken' i z (σ :: w) ↔ 0 < C.rr σ.z i ∧ C.Unbroken' i z w := by
  simp only [Unbroken', Unbroken, List.forall_mem_cons, and_assoc]

lemma tot'_cons (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (σ : Step B) (w : List (Step B)) : C.tot' i z (σ :: w) = (C.len σ.z i, C.twi σ.z i) + σ.e + C.tot' i z w := by
  simp only [tot', tot, add_assoc]

/-- **The end at the upper point of `z`, continued downwards through the chain `w`**, as far as the necks are glued. -/
def backPt (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) : List (Step B) → ℝ × ℝ → (NodedSurface.sigma Y).S
  | [], p => (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p
  | σ :: w, p => by classical exact if C.Unbroken' i z w ∧ (C.tot' i z w).1 ≤ p.1 then σ.K (σ.e + C.tot' i z w - p) else backPt C i z w p

lemma backPt_of_lt (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {z : IfacePair B} {σ : Step B} {w : List (Step B)} {p : ℝ × ℝ} (h : C.Unbroken' i z w → p.1 < (C.tot' i z w).1) : C.backPt i z (σ :: w) p = C.backPt i z w p := by
  rw [backPt]; exact if_neg fun h' => absurd (h h'.1) (not_lt.2 h'.2)

lemma backPt_of_ge (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {z : IfacePair B} {σ : Step B} {w : List (Step B)} {p : ℝ × ℝ} (h : C.Unbroken' i z w) (h' : (C.tot' i z w).1 ≤ p.1) :
    C.backPt i z (σ :: w) p = σ.K (σ.e + C.tot' i z w - p) := by rw [backPt]; exact if_pos ⟨h, h'⟩

/-- Readings of the same point from different floors. -/
lemma rdAt_base (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {x y y' : (NodedSurface.sigma Y).S} (h : C.rdAt i x y = C.rdAt i x y') (x' : (NodedSurface.sigma Y).S) : C.rdAt i x' y = C.rdAt i x' y' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [rdAt, sub_left_inj] at h1 h2
  simp only [rdAt, h1, h2]

/-- `tot'` is large. -/
lemma eventually_tot' (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) {d : Bool} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → ∀ ℓ : ℝ, 0 ≤ ℓ →
    ∀ᶠ i in l, C.Unbroken' i z w → ℓ < (C.tot' i z w).1
  | [], x, y, _, ℓ, _ => by
    filter_upwards [C.eventually_len z ℓ] with i h h'
    have e : (C.tot' i z []).1 = C.len z i := by simp [tot', tot]
    rw [e]; exact h h'.2
  | σ :: w, x, y, hw, ℓ, hℓ => by
    filter_upwards [C.eventually_len σ.z 0, eventually_tot' C z w hw.2.2 ℓ hℓ] with i h1 h2 h3
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h3
    rw [C.tot'_cons]
    change ℓ < C.len σ.z i + σ.e.1 + (C.tot' i z w).1
    linarith [h1 h4, h2 h5, hw.2.1.discs.nonneg]

/-- On bounded parts the continued end is the disc at the upper point of `z`. -/
lemma backPt_start (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) {d : Bool} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → ∀ ℓ : ℝ, 0 ≤ ℓ →
    ∀ᶠ i in l, ∀ p : ℝ × ℝ, p.1 ≤ ℓ → C.backPt i z w p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p
  | [], x, y, _, ℓ, _ => .of_forall fun i p _ => by rw [backPt]
  | σ :: w, x, y, hw, ℓ, hℓ => by
    filter_upwards [backPt_start C z w hw.2.2 ℓ hℓ, C.eventually_tot' z w hw.2.2 ℓ hℓ] with i h1 h2 p hp
    rw [C.backPt_of_lt fun h => hp.trans_lt (h2 h), h1 p hp]

/-- The two readings of one neck give the same points of the glued surface. -/
lemma rd_same (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : ∀ᶠ i in l, 0 < C.rr z i → ∀ x (p : ℝ × ℝ), 0 < p.1 → p.1 < C.len z i →
    C.rdAt i x ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p) = C.rdAt i x ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) (C.len z i - p.1, C.twi z i - p.2)) := by
  filter_upwards [C.rd_rev true z] with i h h0 x p hp hp'
  exact C.rdAt_base ((h h0 p hp hp').trans (C.rdAt_shift true z h0 _).symm) x

/-- **The two readings of a chain**: if all necks are glued, the end at `x` and the end at the upper point of `z` are the same neck of length `tot'`. -/
theorem walk_same (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 →
    ∀ᶠ i in l, C.Unbroken' i z w → ∀ a (p : ℝ × ℝ), 0 < p.1 → p.1 < (C.tot' i z w).1 → C.rdAt i a (C.walkPt i w x p) = C.rdAt i a (C.backPt i z w (C.tot' i z w - p))
  | [], x, hw => by
    obtain rfl : x = z.1.1 := hw
    filter_upwards [C.rd_same z] with i h h0 a p hp hp'
    have e : C.tot' i z [] = (C.len z i, C.twi z i) := by simp [tot', tot]
    rw [e] at hp' ⊢
    rw [walkPt, backPt]
    exact h h0.2 a p hp hp'
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    filter_upwards [walk_same C z w hw, C.walk_shift hσ w, C.behind_start hσ w 0] with i h1 h2 h3 h0 a p hp hp'
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h0
    set q : ℝ × ℝ := (p.1 - C.len σ.z i, p.2 - C.twi σ.z i) with hq
    have h6 : C.rdAt i a (C.walkPt i (σ :: w) (src true σ.z) p) = C.rdAt i a (FamConv.behind σ (C.walkPt i w σ.p) q) := C.rdAt_base ((h2 h4 p hp).trans (C.rdAt_shift true σ.z h4 _).symm) a
    rw [h6]
    rw [C.tot'_cons] at hp' ⊢
    change p.1 < C.len σ.z i + σ.e.1 + (C.tot' i z w).1 at hp'
    rcases le_or_gt q.1 σ.e.1 with h7 | h7
    · rw [h3 q (by linarith), C.backPt_of_ge h5]
      · congr 2
        exact Prod.ext (by simp only [hq, Prod.fst_sub, Prod.fst_add]; ring) (by simp only [hq, Prod.snd_sub, Prod.snd_add]; ring)
      · change (C.tot' i z w).1 ≤ C.len σ.z i + σ.e.1 + (C.tot' i z w).1 - p.1
        change p.1 - C.len σ.z i ≤ σ.e.1 at h7
        linarith
    · change σ.e.1 < p.1 - C.len σ.z i at h7
      rw [behind_of_ge h7.le, h1 h5 a (q - σ.e) (by change 0 < p.1 - C.len σ.z i - σ.e.1; linarith) (by change p.1 - C.len σ.z i - σ.e.1 < _; linarith), C.backPt_of_lt fun _ => ?_]
      · congr 2
        exact Prod.ext (by simp only [hq, Prod.fst_sub, Prod.fst_add]; ring) (by simp only [hq, Prod.snd_sub, Prod.snd_add]; ring)
      · change C.len σ.z i + σ.e.1 + (C.tot' i z w).1 - p.1 < _
        linarith

/-- The change of the height along a chain which is glued. -/
def shiftSum (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) : ℝ := (w.map fun σ => expProfile (C.rr σ.z i)).sum + expProfile (C.rr z i)

lemma rdAt_shiftSum (C : FamConv 𝓕 L β v₀ l αs) {i : ι} (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → C.Unbroken' i z w → ∀ y,
    C.rdAt i x y = tShift (C.shiftSum i z w) (C.rdAt i z.1.2 y)
  | [], x, hw, h0, y => by
    obtain rfl : x = z.1.1 := hw
    have h1 := C.rdAt_shift true z h0.2 y
    rw [sgn_true, one_mul] at h1
    have h2 : C.shiftSum i z [] = expProfile (C.rr z i) := by simp [shiftSum]
    rw [h2]; exact h1
  | σ :: w, x, hw, h0, y => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h0
    have h1 := C.rdAt_shift true σ.z h4 y
    have h2 := rdAt_shiftSum C z w hw h5 y
    have h3 : C.rdAt i (dst true σ.z) y = C.rdAt i σ.p y := by unfold rdAt; rw [flo_end hσ.mem hσ.discs]
    rw [h1, h3, h2, sgn_true, one_mul]
    refine Prod.ext ?_ rfl
    simp only [tShift, shiftSum, List.map_cons, List.sum_cons]; ring

/-! ## 2. The loops on the end at the upper point -/

lemma neg_sgn (d : Bool) (T : ℝ) : -(sgn d * T) = sgn (!d) * T := by cases d <;> simp [sgn]

lemma neg_sgnK (d : Bool) (k : ℕ) : -(sgnK d k) = sgnK (!d) k := by cases d <;> simp [sgnK]

/-- **The loops on a cylinder and on the neck before it**, up to the depth `S₁` at the other end of the neck. -/
theorem nearAt_cylLeft (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ true P γ σ) : ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∀ S₁, 0 ≤ S₁ →
    (∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ true σ.z p‖ ≤ ρ / 2 / 2) → ∀ᶠ i in l, ∀ s ≤ σ.e.1, (0 < C.rr σ.z i → -s < C.len σ.z i - S₁) →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) b ρ (fun p => C.rdAt i (dst true σ.z) (σ.K p)) s := by
  obtain ⟨b₁, hb₁, k1⟩ := C.nearAt_cyl h
  obtain ⟨b₂, hb₂, k2⟩ := C.nearAt_iface hβ false σ.z h.orbit hγ
  refine ⟨b₁ + b₂, by positivity, fun ρ hρ S₁ hS₁ hx => ?_⟩
  filter_upwards [k1 ρ hρ, k2 ρ 0 S₁ hρ le_rfl hS₁ (fun p hp => by have := h.rem_dst hp; rw [Bool.not_true] at this; rw [this, norm_zero]; positivity) hx] with i a1 a2 s hs hs'
  rcases le_or_gt 0 s with h1 | h1
  · exact (a1 s ⟨h1, hs⟩).mono (by linarith) le_rfl
  · have h2 := NearAt.reflect (R := 0) (s := s) (ϑ := 0) (a := 0) (by rw [zero_sub]; exact a2 (-s) (by linarith) hs')
    rw [neg_sgn, neg_sgnK] at h2
    refine (NearAt.congr h2 fun t => ?_).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h1)] with q hq
    have h3 : (0 - q.1, 0 - q.2) = -q := Prod.ext (zero_sub _) (zero_sub _)
    have h4 := h.discs.low (-q) (by change 0 ≤ -q.1; exact (neg_pos.2 hq).le)
    rw [neg_neg] at h4
    rw [h3, ← h4]
    exact Prod.ext (add_zero _).symm rfl

/-- **The loops on the end at the upper point of `z`**, continued downwards through the chain. -/
theorem exists_nearAt_back (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S},
    IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S₀, 0 ≤ S₀ ∧ ∀ S₁, 0 ≤ S₁ → (∀ z', x = src true z' → ∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ true z' p‖ ≤ ρ / 2 / 2) →
      ∀ᶠ i in l, ∀ s, S₀ < s → (C.Unbroken' i z w → s < (C.tot' i z w).1 - S₁) →
        NearAt (loopR (L.emb ∘ γ.1)) (sgn false * P.1.T) (sgnK false P.1.k) b ρ (fun p => C.rdAt i z.1.2 (C.backPt i z w p)) s
  | [], x, hw => by
    obtain rfl : x = z.1.1 := hw
    obtain ⟨b, hb, k⟩ := C.nearAt_iface hβ false z hP hγ
    refine ⟨b, hb, fun ρ hρ => ?_⟩
    obtain ⟨S₀, hS₀, h1⟩ := tail_rem 𝓕.𝔅 L v₀ false z (half_pos (half_pos hρ))
    refine ⟨S₀, hS₀, fun S₁ hS₁ hx => ?_⟩
    filter_upwards [k ρ S₀ S₁ hρ hS₀ hS₁ h1 (hx z rfl)] with i a1 s hs hs'
    simp only [backPt]
    have e : (C.tot' i z []).1 = C.len z i := by simp [tot', tot]
    rw [e] at hs'
    exact a1 s hs fun h => hs' ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    obtain ⟨b₁, hb₁, k1⟩ := exists_nearAt_back C hβ hγ z hP w hw
    obtain ⟨b₂, hb₂, k2⟩ := C.nearAt_cylLeft hβ hγ hσ
    refine ⟨b₁ + b₂, by positivity, fun ρ hρ => ?_⟩
    obtain ⟨S₀, hS₀, k3⟩ := k1 ρ hρ
    refine ⟨S₀, hS₀, fun S₁ hS₁ hx => ?_⟩
    filter_upwards [k3 0 le_rfl (fun z' hz p hp => by rw [hσ.rem_src hz hp, norm_zero]; positivity), k2 ρ hρ S₁ hS₁ (hx σ.z rfl), C.walk_same z w hw, C.walkPt_start w σ.p 1, C.eventually_tot' z w hw 0 le_rfl]
      with i a1 a2 a3 a4 a5 s hs hs'
    by_cases h1 : C.Unbroken' i z w → s < (C.tot' i z w).1
    · refine (NearAt.congr (a1 s hs fun h => by rw [sub_zero]; exact h1 h) fun t => ?_).mono (by linarith) le_rfl
      by_cases h2 : C.Unbroken' i z w
      · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (h1 h2))] with q hq
        rw [C.backPt_of_lt fun _ => hq]
      · exact .of_forall fun q => by simp only []; rw [C.backPt_of_lt fun h => absurd h h2]
    · obtain ⟨h2, h3⟩ := Classical.not_imp.1 h1
      have h3 := not_lt.1 h3
      set R : ℝ × ℝ := σ.e + C.tot' i z w with hR
      have hR1 : R.1 = σ.e.1 + (C.tot' i z w).1 := rfl
      have h4 := (a2 (R.1 - s) (by linarith) fun h => by
        have h5 := hs' (C.unbroken'_cons.2 ⟨h, h2⟩)
        rw [C.tot'_cons] at h5
        change s < C.len σ.z i + σ.e.1 + (C.tot' i z w).1 - S₁ at h5
        linarith).reflect (ϑ := R.2) (a := -C.shiftSum i z w)
      rw [neg_sgn, neg_sgnK] at h4
      refine (NearAt.congr h4 fun t => ?_).mono (by linarith) le_rfl
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show (C.tot' i z w).1 - min 1 (C.tot' i z w).1 < s by have := lt_min one_pos (a5 h2); linarith))] with q hq
      have h6 : C.rdAt i (dst true σ.z) (C.backPt i z (σ :: w) q) = C.rdAt i (dst true σ.z) (σ.K (R - q)) := by
        rcases lt_or_ge q.1 (C.tot' i z w).1 with h7 | h7
        · have h8 : (C.tot' i z w - q).1 = (C.tot' i z w).1 - q.1 := rfl
          have hq1 := min_le_left (1 : ℝ) (C.tot' i z w).1
          have hq2 := min_le_right (1 : ℝ) (C.tot' i z w).1
          have h9 := a3 h2 (dst true σ.z) (C.tot' i z w - q) (by rw [h8]; linarith) (by rw [h8]; linarith)
          rw [sub_sub_cancel, a4 _ (by rw [h8]; linarith), hσ.discs.up _ (by rw [h8]; linarith)] at h9
          rw [C.backPt_of_lt fun _ => h7, ← h9, hR, add_sub_assoc, add_comm]
        · rw [C.backPt_of_ge h2 h7]
      have h7 := C.rdAt_shiftSum z w hw h2 (σ.K (R - q))
      have h8 : C.rdAt i (dst true σ.z) (σ.K (R - q)) = C.rdAt i σ.p (σ.K (R - q)) := by unfold rdAt; rw [flo_end hσ.mem hσ.discs]
      have h9 := C.rdAt_base h6 z.1.2
      rw [h9]
      change _ = tShift _ (C.rdAt i (dst true σ.z) (σ.K (R - q)))
      rw [h8, h7]
      exact Prod.ext (add_neg_cancel_right _ _).symm rfl

end FamConv

end SFT
