import SFT.Building.PiecesNearWalkPhase
import SFT.Building.DropCylinderInterface

/-!
# Convergence of the necks between two pieces, for any number of floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (the maps `(r, c^x, c^y, m, ϑ, h)` at an interface, buildings with trivial cylinders); Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (gluing with `β`).  The argument is ours.

Let a chain `w` of necks and orbit cylinders lead from the lower point `x` of an interface pair `z₀` to an interface pair `z = (x', y)`.  Without the orbit cylinders, `(x, y)` is one interface pair.

* `FamConv.chainPar`: the parameters `r` at the interfaces of the chain; the parameter of the new pair is `ρ` with `φ(ρ) = ∑ φ(r)` (`IsChainPar`).
* `FamConv.backA`, `backU`: the two components of `q_i` on the end at `y`.
* **`FamConv.exists_neck_walk`**: if `q_i → B` is holomorphic on the long neck, the readings at `x` and `y` have at the new interface pair coordinates `(ρ_i, P_i, h_i)` which converge, `h_i` in the weighted norm with the
  weight measured from the two ends of the long neck.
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

/-- The spaces at two punctures over the same orbit are the same. -/
lemma exists_cast_neg (δ : WeightSequence J) {o o' : OrbitsStar H} (h : o = o') (u : (negSc N (δ.wt o) (δ.wt_pos _).le (δ.wt_mono _)) 0) : ∃ u' : (negSc N (δ.wt o') (δ.wt_pos _).le (δ.wt_mono _)) 0, (∀ p, evN u' p = evN u p) ∧
    ∀ {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → Tgt N}, LocTendsto (evN (N := N) (δ := δ.wt o) (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) l f u →
      LocTendsto (evN (N := N) (δ := δ.wt o') (h0 := (δ.wt_pos _).le) (hmono := δ.wt_mono _)) l f u' := by
  subst h; exact ⟨u, fun _ => rfl, fun h => h⟩

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}

/-! ## 1. The parameter of a chain -/

/-- The parameters at the interfaces of a chain, with the interface pair `z` at its end. -/
def chainPar (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) : Fin (w.map (fun σ => C.rr σ.z i) ++ [C.rr z i]).length → ℝ := (w.map (fun σ => C.rr σ.z i) ++ [C.rr z i]).get

lemma exists_chainPar_iff (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) {p : ℝ → Prop} : (∃ j, p (C.chainPar i z w j)) ↔ (∃ σ ∈ w, p (C.rr σ.z i)) ∨ p (C.rr z i) := by
  have h : (∃ j, p (C.chainPar i z w j)) ↔ ∃ a ∈ w.map (fun σ => C.rr σ.z i) ++ [C.rr z i], p a :=
    ⟨fun ⟨j, hj⟩ => ⟨_, List.get_mem _ j, hj⟩, fun ⟨a, ha, h⟩ => by obtain ⟨j, rfl⟩ := List.get_of_mem ha; exact ⟨j, h⟩⟩
  rw [h]; simp

lemma sum_chainPar (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) (w : List (Step B)) : ∑ j, expProfile (C.chainPar i z w j) = C.shiftSum i z w := by
  refine (Fin.sum_univ_fun_getElem (w.map (fun σ => C.rr σ.z i) ++ [C.rr z i]) expProfile).trans ?_
  simp [shiftSum, Function.comp_def]

/-- `ρ > 0` if and only if all interfaces are glued. -/
lemma pos_iff (C : FamConv 𝓕 L β v₀ l αs) {i : ι} (h0 : ∀ z, 0 ≤ C.rr z i) {z : IfacePair B} {w : List (Step B)} {ρ : ℝ} (h : IsChainPar (C.chainPar i z w) ρ) : 0 < ρ ↔ C.Unbroken' i z w := by
  have h1 := h.eq_zero_iff
  rw [C.exists_chainPar_iff i z w (p := fun a => a = 0)] at h1
  have h2 : 0 < ρ ↔ ¬ ρ = 0 := ⟨fun h => h.ne', fun h' => h.nonneg.lt_of_ne (Ne.symm h')⟩
  rw [h2, h1, not_or]
  constructor
  · rintro ⟨h3, h4⟩
    exact ⟨fun σ hσ => (h0 _).lt_of_ne fun e => h3 ⟨σ, hσ, e.symm⟩, (h0 _).lt_of_ne (Ne.symm h4)⟩
  · rintro ⟨h3, h4⟩
    exact ⟨fun ⟨σ, hσ, e⟩ => (h3 σ hσ).ne' e, h4.ne'⟩

/-- `ρ` is at most the parameter of the last interface, and so tends to `0`. -/
lemma chainPar_lim (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} {w : List (Step B)} {ρ : ι → ℝ} (h : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) : Tendsto ρ l (𝓝 0) := by
  have h1 : ∀ᶠ i in l, ∀ z', C.rr z' i < 1 := by
    haveI := Fintype.ofFinite (IfacePair B)
    exact eventually_all.2 fun z' => (C.rr_lim z').eventually (gt_mem_nhds one_pos)
  refine squeeze_zero' (h.mono fun i h => h.nonneg) ?_ (C.rr_lim z)
  filter_upwards [h, h1, C.rr_nonneg] with i h h1 h2
  obtain ⟨j, hj⟩ := (C.exists_chainPar_iff i z w (p := fun a => a = C.rr z i)).2 (.inr rfl)
  rw [← hj]
  refine h.le (fun j => ?_) (fun j => ?_) j
  · by_contra h3
    rcases (C.exists_chainPar_iff i z w (p := fun a => ¬ 0 ≤ a)).1 ⟨j, h3⟩ with ⟨σ, -, h4⟩ | h4
    exacts [h4 (h2 _), h4 (h2 _)]
  · by_contra h3
    rcases (C.exists_chainPar_iff i z w (p := fun a => ¬ a < 1)).1 ⟨j, h3⟩ with ⟨σ, -, h4⟩ | h4
    exacts [h4 (h1 _), h4 (h1 _)]

/-- **The parameter of a chain exists.** -/
theorem exists_chainPar (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (w : List (Step B)) : ∃ ρ : ι → ℝ, ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i) := by
  classical
  have h1 : ∀ᶠ i in l, ∀ z', C.rr z' i < 1 := by
    haveI := Fintype.ofFinite (IfacePair B)
    exact eventually_all.2 fun z' => (C.rr_lim z').eventually (gt_mem_nhds one_pos)
  have h : ∀ᶠ i in l, ∃ ρ, IsChainPar (C.chainPar i z w) ρ := by
    filter_upwards [h1, C.rr_nonneg] with i h1 h2
    refine exists_isChainPar (fun j => ?_) fun j => ?_
    · by_contra h3
      rcases (C.exists_chainPar_iff i z w (p := fun a => ¬ 0 ≤ a)).1 ⟨j, h3⟩ with ⟨σ, -, h4⟩ | h4
      exacts [h4 (h2 _), h4 (h2 _)]
    · by_contra h3
      rcases (C.exists_chainPar_iff i z w (p := fun a => ¬ a < 1)).1 ⟨j, h3⟩ with ⟨σ, -, h4⟩ | h4
      exacts [h4 (h1 _), h4 (h1 _)]
  exact ⟨fun i => if h : ∃ ρ, IsChainPar (C.chainPar i z w) ρ then h.choose else 0, h.mono fun i h => by simp only [dif_pos h]; exact h.choose_spec⟩

/-! ## 2. The long neck -/

/-- The first component of `q_i` on the end at the upper point of `z`, measured from its floor. -/
def backA (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (w : List (Step B)) (i : ι) (p : ℝ × ℝ) : ℝ :=
  C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.backPt i z w p)) - gluedShift (C.r i) (flo hB z.1.2)

/-- The component in `Q`. -/
def backU (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (w : List (Step B)) (i : ι) (p : ℝ × ℝ) : Q :=
  C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.backPt i z w p))

/-- The loops on the long neck, read from `x`. -/
theorem exists_nearAt_neck (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {z₀ z : IfacePair B} (hP : B.orbit z₀.1.1 = some P) {w : List (Step B)} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) :
    ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, S < s → (C.Unbroken' i z w → s < (C.tot' i z w).1 - S) →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) b ρ (fun p => C.rdAt i z₀.1.1 (C.walkPt i w z₀.1.1 p)) s := by
  cases w with
  | nil =>
    have e : z₀.1.1 = z.1.1 := hw
    obtain ⟨b, hb, k⟩ := C.nearAt_iface hβ true z (by rw [← e]; exact hP) hγ
    refine ⟨b, hb, fun ρ hρ => ?_⟩
    obtain ⟨S₁, hS₁, h1⟩ := tail_rem 𝓕.𝔅 L v₀ true z (half_pos (half_pos hρ))
    obtain ⟨S₂, hS₂, h2⟩ := tail_rem 𝓕.𝔅 L v₀ (!true) z (half_pos (half_pos hρ))
    refine ⟨max S₁ S₂, hS₁.trans (le_max_left _ _), (k ρ S₁ S₂ hρ hS₁ hS₂ h1 h2).mono fun i a1 s hs hs' => ?_⟩
    simp only [walkPt]
    rw [e]
    refine a1 s ((le_max_left _ _).trans_lt hs) fun h => ?_
    have h3 := hs' ⟨fun _ h => absurd h List.not_mem_nil, h⟩
    have e : (C.tot' i z []).1 = C.len z i := by simp [tot', tot]
    rw [e] at h3
    linarith [le_max_right S₁ S₂]
  | cons σ w =>
    obtain ⟨e, hσ, hw'⟩ := id hw
    obtain ⟨b, hb, k⟩ := C.exists_nearAt_step hβ hγ hσ (C.exists_nearAt_walk hβ hγ w hw' (fun z hz p hp => hσ.rem_src hz hp) (C.nearDisc_of_walk (z := z) hβ hγ hw))
    refine ⟨b, hb, fun ρ hρ => ?_⟩
    obtain ⟨S, hS, k1⟩ := k ρ hρ
    obtain ⟨S₁, hS₁, h1⟩ := tail_rem 𝓕.𝔅 L v₀ true σ.z (half_pos (half_pos hρ))
    refine ⟨max S₁ S, hS₁.trans (le_max_left _ _), (k1 S₁ hS₁ h1).mono fun i a1 s hs hs' => ?_⟩
    rw [e]
    refine a1 s ((le_max_left _ _).trans_lt hs) fun h h' => ?_
    have h3 := hs' ⟨h, h'⟩
    change s < (C.tot i (σ :: w)).1 + C.len z i - _ at h3
    linarith [le_max_right S₁ S]

variable [HasProperEmbedding E Q]

/-- **The necks between two pieces converge.**  Let `z₀ = (x, _)` and `z = (_, y)` be interface pairs of `B`, joined by a chain `w` of necks and orbit cylinders over the orbit `P` (or `z₀ = z`, `w` empty).  Let `q_i → B` in `H³`, and
let `ρ_i` be the parameter of the chain.  Let `q_i` be holomorphic on the long neck at depth `> ℓ₀` from both ends; if an interface is not glued, holomorphic for `s > ℓ₀` on the ends at `x` and at `y`, and on the components between two
interfaces which are not glued.  Let `vx`, `vy` be the readings of `q_i` at `x` and `y`.  Then there are parameters `P'_i` and remainders `h_i`, which converge to the data of `B` at `x` and at `y`, such that `(vx_i, vy_i)`
has the coordinates `(ρ_i, P'_i, h_i)` at the interface pair `(x, y)`; the length of the neck is the total length of the chain, and the twist is the total twist. -/
theorem exists_neck_walk (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z₀ z : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hγ : γ ∈ P.1.reps) (hLγ : L.γ z₀.1.1 = γ.1) {w : List (Step B)}
    (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) {ρ : ι → ℝ} (hρ : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) {ℓ₀ : ℝ}
    (hx : ∀ᶠ i in l, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < ρ i) ℓ₀ (C.tot' i z w).1)) (C.walkA w z₀.1.1 i) (C.walkU w z₀.1.1 i))
    (hy : ∀ᶠ i in l, ρ i = 0 → IsJCyl J (Ioi ℓ₀) (C.backA z w i) (C.backU z w i)) (hmid : MidHol C z w) {vx vy : ι → ℂ → Tgt N}
    (hvx : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < ρ i → p.1 < (C.tot' i z w).1) → vx i (expPolar p) = C.rdAt i z₀.1.1 (C.walkPt i w z₀.1.1 p))
    (hvy : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < ρ i → p.1 < (C.tot' i z w).1) → vy i (expPolar p) = C.rdAt i z.1.2 (C.backPt i z w p)) :
    ∃ (h₀ : (WeightedOrbit.sc (ifaceOrb δ L hB z₀)) 0) (P' : ι → W4) (h : ι → (WeightedOrbit.sc (ifaceOrb δ L hB z₀)) 0), (∀ p, valP h₀ (upP p) = valP (ifaceH 𝓕.𝔅 L hB z₀ v₀) (upP p)) ∧
      (∀ p, valN h₀ (dnP p) = valN (ifaceH 𝓕.𝔅 L hB z v₀) (dnP p)) ∧
      Tendsto P' l (𝓝 (((ZSp.par v₀).1 z₀).1, ((ZSp.par v₀).1 z).2.1, ((ZSp.par v₀).1 z₀).2.2.1, tw₀ v₀ z w)) ∧ Tendsto h l (𝓝 h₀) ∧
      ∀ᶠ i in l, IsIfaceVal β (ifaceOrb δ L hB z₀) (L.emb ∘ L.γ z₀.1.1) (ρ i) (P' i) (h i) (vx i) (vy i) ∧ (P' i).2.2.2 = C.tw i z w ∧
        (0 < ρ i → glLength (parGl (ifaceOrb δ L hB z₀).T (ρ i, P' i)) = (C.tot' i z w).1) := by
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have hPz : B.orbit z.1.1 = some P := by
    cases w with
    | nil => rw [← show z₀.1.1 = z.1.1 from hw]; exact hP
    | cons σ w =>
      obtain ⟨τ, hτ, e⟩ := hw.exists_last
      rw [← e]; exact hτ.orbit_p
  have hoT : (ifaceOrb δ L hB z₀).T = P.1.T := perOf_of hP
  have hok : (ifaceOrb δ L hB z₀).k = P.1.k := covOf_of hP
  have hoδ : (ifaceOrb δ L hB z₀).δ = δ.wt (some P) := by change δ.wt (B.orbit z₀.1.1) = _; rw [hP]
  have hpos : ∀ᶠ i in l, 0 < ρ i ↔ C.Unbroken' i z w := by filter_upwards [hρ, C.rr_nonneg] with i h1 h2 using C.pos_iff h2 h1
  have k1 : ((sgnK true P.1.k : ℤ) : ℝ) = P.1.k := by simp [sgnK]
  have k2 : ((sgnK false P.1.k : ℤ) : ℝ) = -P.1.k := by simp [sgnK]
  have t1 : sgn true * P.1.T = (ifaceOrb δ L hB z₀).T := by rw [sgn_true, one_mul, hoT]
  have t2 : sgn false * P.1.T = -(ifaceOrb δ L hB z₀).T := by rw [sgn_false, neg_one_mul, hoT]
  have t3 : sgnK true P.1.k = ((ifaceOrb δ L hB z₀).k : ℤ) := by rw [hok]; rfl
  have t4 : sgnK false P.1.k = -((ifaceOrb δ L hB z₀).k : ℤ) := by rw [hok]; rfl
  -- the constants of the limit
  obtain ⟨θ, hθ⟩ := exists_rot L hPz hγ
  obtain ⟨mz, hmz⟩ : ∃ mz : ℤ, (cst v₀ false z).2 + θ = ((ZSp.par v₀).1 z₀).2.2.1 + P.1.k * tw₀ v₀ z w + mz := by
    obtain ⟨a, b, ha, hb, m, e⟩ := phase_limit 𝓕.𝔅 hγ z hPz w hw hP
    obtain ⟨m₁, e₁⟩ := ha.unique hinj (b := (cst v₀ true z₀).2 + 0) (ph_of_rem (g' := loopR (L.emb ∘ L.γ z₀.1.1)) (fun t => by rw [hLγ, add_zero]) (fun p hp => mapOf_src 𝓕.𝔅 L v₀ true z₀ hP hp) fun ε hε => tail_rem 𝓕.𝔅 L v₀ _ _ hε)
    obtain ⟨m₂, e₂⟩ := hb.unique hinj (ph_of_rem hθ (fun p hp => mapOf_src 𝓕.𝔅 L v₀ false z hPz hp) fun ε hε => tail_rem 𝓕.𝔅 L v₀ _ _ hε)
    refine ⟨m + m₁ - m₂, ?_⟩
    have e₃ : (cst v₀ true z₀).2 = ((ZSp.par v₀).1 z₀).2.2.1 := rfl
    rw [e₃] at e₁
    push_cast; linarith
  obtain ⟨uN, huN, locN⟩ := exists_cast_neg (N := N) δ (hPz.trans hP.symm) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2)
  obtain ⟨b₁, hb₁, n1⟩ := C.exists_nearAt_neck hβ hγ hP hw
  obtain ⟨b₂, hb₂, n2⟩ := C.exists_nearAt_back hβ hγ z hPz w hw
  obtain ⟨r₀, hr₀, key⟩ := exists_neck_of_holomorphic (J := J) hn P.2 hγ L.smooth L.embedding L.immersion hβ hoT hok (by rw [hoδ]; exact (δ.δ 0).admissible P) (by rw [hoδ]; exact (δ.δ 0).lt _) (b₁ + b₂)
  obtain ⟨S, hS, n1⟩ := n1 r₀ hr₀
  obtain ⟨S', hS', n2⟩ := n2 r₀ hr₀
  have n2' : ∃ S₁, 0 ≤ S₁ ∧ ∀ z', z₀.1.1 = src true z' → ∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ true z' p‖ ≤ r₀ / 2 / 2 := by
    obtain ⟨S₁, hS₁, h1⟩ := tail_rem 𝓕.𝔅 L v₀ true z₀ (half_pos (half_pos hr₀))
    refine ⟨S₁, hS₁, fun z' hz' => ?_⟩
    have e : z₀ = z' := Subtype.ext (Prod.ext hz' (Sym2.congr_right.1 ((NodedSurface.sigma Y).disjoint _ z₀.2.1 _ (hz' ▸ z'.2.1) z₀.1.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))))
    rw [← e]; exact h1
  obtain ⟨S₁, hS₁, hS₁'⟩ := n2'
  have n2 := n2 S₁ hS₁ hS₁'
  set D := max (max S S') ℓ₀ with hD
  have d1 : S ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have d2 : S' ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have d3 : ℓ₀ ≤ D := le_max_right _ _
  have D0 : 0 ≤ D := hS.trans d1
  have res := key (S₀ := D) (a := C.walkA w z₀.1.1) (a' := C.backA z w) (u := C.walkU w z₀.1.1) (u' := C.backU z w) (r := ρ) (R := fun i => (C.tot' i z w).1) (ϑ := fun i => C.tw i z w) (vx := vx) (vy := vy)
    (P₀ := (((ZSp.par v₀).1 z₀).1, ((ZSp.par v₀).1 z).2.1, ((ZSp.par v₀).1 z₀).2.2.1, tw₀ v₀ z w)) (h₀ := fun j => ((ifaceH 𝓕.𝔅 L hB z₀ v₀ j).1, uN j)) (hρ.mono fun i h => h.nonneg) (C.chainPar_lim hρ) (C.tw_lim z w)
    (fun ℓ => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨P', h, q1, q2, q3⟩ := res
    refine ⟨fun j => ((ifaceH 𝓕.𝔅 L hB z₀ v₀ j).1, uN j), P', h, fun p => rfl, fun p => huN p, q1, q2, q3.mono fun i h => ?_⟩
    rw [hLγ]
    exact ⟨h.1, h.2.1, fun h0 => (h.2.2 h0).2.1⟩
  · filter_upwards [hpos, C.eventually_tot' z w hw |ℓ| (abs_nonneg _)] with i h1 h2 h3 using (le_abs_self ℓ).trans_lt (h2 (h1.1 h3))
  · -- the loops, read from `x`
    filter_upwards [n1, hx, hpos, hvx] with i a1 a2 a3 a4
    refine ⟨NearCyl.of_nearAt (a2.mono fun s hs => ?_) fun s hs => ?_, fun p hp hp' => a4 p (D0.trans hp.le) fun h => (hp' h).trans_le (by linarith)⟩
    · rw [mem_cylI_top] at hs ⊢
      exact ⟨d3.trans_lt hs.1, fun h => (hs.2 h).trans_le (by linarith)⟩
    · rw [mem_cylI_top] at hs
      exact (a1 s (d1.trans_lt hs.1) fun h => (hs.2 (a3.2 h)).trans_le (by linarith)).mono (by linarith) le_rfl
  · -- the loops, read from `y`
    filter_upwards [n2, hy, hpos, hvy] with i a1 a2 a3 a4 h0
    have h1 : ¬ C.Unbroken' i z w := fun h => (a3.2 h).ne' h0
    refine ⟨NearCyl.of_nearAt ((a2 h0).mono fun s hs => d3.trans_lt (WithBot.coe_lt_coe.1 hs.1)) fun s hs => ?_, fun p hp => a4 p (D0.trans hp.le) fun h => absurd h0 h.ne'⟩
    exact (a1 s (d2.trans_lt (WithBot.coe_lt_coe.1 hs.1)) fun h => absurd h h1).mono (by linarith) le_rfl
  · -- the two readings of the neck
    filter_upwards [hpos, hvx, hvy, hρ, C.walk_same z w hw, C.tot'_int z w] with i a1 a2 a3 a4 a5 a6 h0 p hp hp'
    have h1 := a1.1 h0
    obtain ⟨m, hm⟩ := a6 h1
    have e : expPolar ((C.tot' i z w).1 - p.1, C.tw i z w - p.2) = expPolar (C.tot' i z w - p) := by
      rw [← expPolar_add_int _ (C.tw i z w - p.2) m]
      congr 1
      exact Prod.ext rfl (by simp only [Prod.snd_sub, hm]; ring)
    rw [a2 p hp.le fun _ => hp', e, a3 _ (by change 0 ≤ (C.tot' i z w).1 - p.1; linarith) fun _ => by change (C.tot' i z w).1 - p.1 < _; linarith, a5 h1 _ p hp hp', C.rdAt_shiftSum z w hw h1, a4.profile h0, C.sum_chainPar]
  · -- the phases
    filter_upwards [phase_match hn hβ C hγ z hPz w hw hmid, hpos, hvx, hvy] with i a1 a2 a3 a4 h0 cx cy m M lx ly
    obtain ⟨a, b, ha, hb, k, e⟩ := a1 fun h => (a2.2 h).ne' h0
    have h1 : Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) m (fun p => C.rdAt i z₀.1.1 (C.walkPt i w z₀.1.1 p)) := fun t => by
      have h2 := ((continuous_snd.tendsto _).comp (lx t)).add_const (loopR (L.emb ∘ γ.1) ((sgnK true P.1.k : ℤ) * t + m))
      rw [Prod.snd_zero, zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [← a3 (s, t) hs fun h => absurd h0 h.ne', t3]
      exact sub_add_cancel _ _
    have h2 : Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) M (fun p => C.rdAt i z.1.2 (C.backPt i z w p)) := fun t => by
      have h2 := ((continuous_snd.tendsto _).comp (ly t)).add_const (loopR (L.emb ∘ γ.1) ((sgnK false P.1.k : ℤ) * t + M))
      rw [Prod.snd_zero, zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [← a4 (s, t) hs fun h => absurd h0 h.ne', t4]
      exact sub_add_cancel _ _
    obtain ⟨m₁, e₁⟩ := h1.unique hinj ha
    obtain ⟨m₂, e₂⟩ := h2.unique hinj hb
    refine ⟨k + m₂ - m₁, ?_⟩
    rw [e₂, e, e₁, hok]; push_cast; ring
  · -- bounded parts at `x`
    refine LocTendsto.congr (C.locTendsto_src hβ z₀).1 fun ℓ => ?_
    filter_upwards [hvx, hpos, C.walkPt_start w z₀.1.1 ℓ, C.eventually_tot' z w hw |ℓ| (abs_nonneg _)] with i a1 a2 a3 a4 p hp hp'
    rw [a1 p hp fun h => (hp'.trans (le_abs_self ℓ)).trans_lt (a4 (a2.1 h)), a3 p hp', C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (iface_mem_pts z₀).1 hp), hLγ]; rfl
  · -- bounded parts at `y`
    refine LocTendsto.congr (locN (C.locTendsto_src hβ z).2) fun ℓ => ?_
    filter_upwards [hvy, hpos, C.backPt_start z w hw |ℓ| (abs_nonneg _), C.eventually_tot' z w hw |ℓ| (abs_nonneg _)] with i a1 a2 a3 a4 p hp hp'
    rw [a1 p hp fun h => (hp'.trans (le_abs_self ℓ)).trans_lt (a4 (a2.1 h)), a3 p (hp'.trans (le_abs_self ℓ)), C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).2 hp), stdEnd_rot hθ, hmz, stdEnd_add_int]
    rw [show perOf B z.1.1 = (ifaceOrb δ L hB z₀).T by rw [hoT, perOf_of hPz], show covOf B z.1.1 = (ifaceOrb δ L hB z₀).k by rw [hok, covOf_of hPz], ← hok]
    rfl

end FamConv

end SFT
