import SFT.Building.PiecesNearCoord

/-!
# Chains of necks and orbit cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (buildings with trivial cylinders, gluing at the interfaces); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), §5 (long cylinders of small area).  The argument is ours.

A chain in a building `B` begins at a puncture `x`, crosses an interface, passes an orbit cylinder, crosses the next interface, and so on.  It may go up (`d = true`) or down (`d = false`).

* `src d z`, `dst d z`: the two points of an interface pair in the direction `d`; `rem d z`: the remainder of the limit at the point `src d z`.
* `Step`, `IsCylStep`, `IsWalk`: an interface pair with the orbit cylinder behind it, and a chain of these.
* `FamConv.nearAt_iface`: the loops on a neck and on its two half-cylinders are near those of trivial cylinders; `IsCylStep.rem_dst`, `IsCylStep.rem_src`: the remainders vanish on orbit cylinders.
* `FamConv.walkPt`, `FamConv.rdAt`: the end at `x`, continued through the chain, and the map on it.
* **`FamConv.exists_nearAt_walk`**: on the chain behind the first interface all loops are near those of trivial cylinders, uniformly.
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

/-! ## 1. One interface, in both directions -/

/-- The point of the interface pair at which the direction `d` begins. -/
def src (d : Bool) (z : IfacePair B) : (NodedSurface.sigma Y).S := cond d z.1.1 z.1.2

/-- The point of the interface pair at which the direction `d` ends. -/
def dst (d : Bool) (z : IfacePair B) : (NodedSurface.sigma Y).S := cond d z.1.2 z.1.1

lemma src_not (d : Bool) (z : IfacePair B) : src (!d) z = dst d z := by cases d <;> rfl

lemma src_mem_pts (d : Bool) (z : IfacePair B) : src d z ∈ (endSystem δ hB).pts := by cases d; exacts [(iface_mem_pts z).2, (iface_mem_pts z).1]

lemma orbit_src (hB : B.IsBuilding 3 (δ.δ 0).δ) (d : Bool) (z : IfacePair B) : B.orbit (src d z) = B.orbit z.1.1 := by cases d; exacts [(hB.orbit_iface _ _ z.2).symm, rfl]

lemma orbit_dst (hB : B.IsBuilding 3 (δ.δ 0).δ) (d : Bool) (z : IfacePair B) : B.orbit (dst d z) = B.orbit z.1.1 := by rw [← src_not]; exact orbit_src hB _ z

/-- The remainder of the map `v` at the point `src d z`, in the coordinates of its disc. -/
def rem (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) (d : Bool) (z : IfacePair B) : ℝ × ℝ → Tgt N :=
  cond d (evP (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun j => (ifaceH 𝔅 L hB z v j).1)
    (evN (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun j => (ifaceH 𝔅 L hB z v j).2)

lemma tail_rem (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) (d : Bool) (z : IfacePair B) {ε : ℝ} (hε : 0 < ε) : ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖rem 𝔅 L v d z p‖ ≤ ε := by
  cases d
  · obtain ⟨S, h0, h1⟩ := tail_evN (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝔅 L hB z v j).2) hε
    exact ⟨S, h0, h1⟩
  · obtain ⟨S, h0, h1⟩ := tail_evP (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝔅 L hB z v j).1) hε
    exact ⟨S, h0, h1⟩

/-- The constant and the phase of the map `v` at the point `src d z`. -/
def cst (v : (ZSp δ hB N) 0) (d : Bool) (z : IfacePair B) : ℝ × ℝ :=
  cond d (((ZSp.par v).1 z).1, ((ZSp.par v).1 z).2.2.1) (((ZSp.par v).1 z).2.1, ((ZSp.par v).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v).1 z).2.2.2)

lemma sgnK_eq (d : Bool) (k : ℕ) : sgnK d k = cond d (k : ℤ) (-(k : ℤ)) := by cases d <;> rfl

/-- The map at the point `src d z`. -/
lemma mapOf_src (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) (d : Bool) (z : IfacePair B) {P : orbits H} (hP : B.orbit z.1.1 = some P) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart (src d z)) p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) (cst v d z).1 (cst v d z).2 p + rem 𝔅 L v d z p := by
  rw [← perOf_of hP, ← covOf_of hP]
  cases d
  · rw [sgn_false, neg_one_mul]; exact mapOf_upper 𝔅 L z v hp
  · rw [sgn_true, one_mul]; exact mapOf_lower 𝔅 L z v hp

/-- The base loop at a puncture over `P` is a rotation of a given parametrization. -/
lemma exists_rot (L : BaseLoops B N) {x : (NodedSurface.sigma Y).S} {P : orbits H} (hP : B.orbit x = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) :
    ∃ θ : ℝ, ∀ t, loopR (L.emb ∘ L.γ x) t = loopR (L.emb ∘ γ.1) (t + θ) := by
  obtain ⟨γ', hγ', e⟩ := L.mem _ _ hP
  obtain ⟨θ, hθ⟩ := (P.1.mem_reps_iff hγ).1 hγ'
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨m, fun t => ?_⟩
  change L.emb (L.γ x (t : S1)) = L.emb (γ.1 ((t + m : ℝ) : S1))
  rw [e, hθ, AddCircle.coe_add]

lemma stdEnd_rot {g g' : ℝ → RN N} {θ : ℝ} (h : ∀ t, g' t = g (t + θ)) (τ : ℝ) (κ : ℤ) (c m : ℝ) (p : ℝ × ℝ) : stdEnd g' τ κ c m p = stdEnd g τ κ c (m + θ) p :=
  Prod.ext rfl (by simp only [stdEnd]; rw [h, add_assoc])

lemma NearAt.rot {g g' : ℝ → RN N} {θ : ℝ} (h : ∀ t, g' t = g (t + θ)) {τ : ℝ} {κ : ℤ} {b ρ : ℝ} {f : ℝ × ℝ → Tgt N} {s : ℝ} (hf : NearAt g' τ κ b ρ f s) : NearAt g τ κ b ρ f s := by
  obtain ⟨⟨c, m, h1⟩, h2⟩ := hf
  exact ⟨⟨c, m + θ, fun t => by rw [← stdEnd_rot h]; exact h1 t⟩, h2⟩

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The map of `q_i` at the point of the glued surface which belongs to `y`, measured from the floor of `x`. -/
def rdAt (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (x y : (NodedSurface.sigma Y).S) : Tgt N :=
  (C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) y) - gluedShift (C.r i) (flo hB x), L.emb (C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) y)))

lemma rdAt_eq (C : FamConv 𝓕 L β v₀ l αs) (i : ι) {x y : (NodedSurface.sigma Y).S} (h : flo hB y = flo hB x) : C.rdAt i x y = C.rd i y := by
  unfold rdAt; rw [← h]; rfl

/-- The parameter of the interface of `z`. -/
def rr (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (i : ι) : ℝ := C.r i (ifaceIdx hB z)

/-- The change of the height at an interface which is glued. -/
lemma rdAt_shift (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (z : IfacePair B) {i : ι} (h : 0 < C.rr z i) (y : (NodedSurface.sigma Y).S) :
    C.rdAt i (src d z) y = tShift (sgn d * expProfile (C.rr z i)) (C.rdAt i (dst d z) y) := by
  have h1 := (gluedShift_succ (r := C.r i) (ifaceIdx hB z)).2 h.ne'
  rw [show (ifaceIdx hB z).succ = flo hB z.1.2 from Fin.ext z.2.2.symm, show (ifaceIdx hB z).castSucc = flo hB z.1.1 from Fin.ext rfl] at h1
  cases d
  · refine Prod.ext ?_ rfl
    change C.a' i _ - gluedShift (C.r i) (flo hB z.1.2) = C.a' i _ - gluedShift (C.r i) (flo hB z.1.1) + sgn false * expProfile (C.r i (ifaceIdx hB z))
    rw [h1, sgn_false]; ring
  · refine Prod.ext ?_ rfl
    change C.a' i _ - gluedShift (C.r i) (flo hB z.1.1) = C.a' i _ - gluedShift (C.r i) (flo hB z.1.2) + sgn true * expProfile (C.r i (ifaceIdx hB z))
    rw [h1, sgn_true]; ring

lemma rr_lim (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : Tendsto (C.rr z) l (𝓝 0) := tendsto_pi_nhds.1 C.r_lim (ifaceIdx hB z)

lemma rr_nonneg (C : FamConv 𝓕 L β v₀ l αs) : ∀ᶠ i in l, ∀ z, 0 ≤ C.rr z i := C.r_nonneg.mono fun _ h _ => h _

lemma parI_lim (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : Tendsto (fun i => (C.P i).1 z) l (𝓝 ((ZSp.par v₀).1 z)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp C.P_lim) z

/-- The two readings of a neck, in the direction `d`. -/
lemma rd_rev (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (z : IfacePair B) : ∀ᶠ i in l, 0 < C.rr z i → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < C.len z i →
    C.rdAt i (src d z) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p) =
      tShift (sgn d * expProfile (C.rr z i)) (C.rdAt i (dst d z) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (dst d z)) (C.len z i - p.1, C.twi z i - p.2))) := by
  filter_upwards [C.iface] with i h h0 p hp hp'
  rw [C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (src_mem_pts d z) hp.le), C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (by rw [← src_not]; exact src_mem_pts _ z) (by change 0 ≤ C.len z i - p.1; linarith))]
  cases d
  · have h6 := (h z).rev h0 (C.len z i - p.1, C.twi z i - p.2) (by change 0 < C.len z i - p.1; linarith) (by change C.len z i - p.1 < C.len z i; linarith)
    have h7 : C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) (C.len z i - p.1, C.twi z i - p.2)) =
        tShift (expProfile (C.rr z i)) (C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) (C.len z i - (C.len z i - p.1), C.twi z i - (C.twi z i - p.2)))) := h6
    rw [sub_sub_cancel, sub_sub_cancel] at h7
    change C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p) = tShift _ (C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) (C.len z i - p.1, C.twi z i - p.2)))
    rw [h7, sgn_false, neg_one_mul]
    exact Prod.ext (add_neg_cancel_right _ _).symm rfl
  · rw [sgn_true, one_mul]
    exact (h z).rev h0 p hp hp'

/-- **The loops at one interface**, in the direction `d`: they are near those of trivial cylinders from the depth `S₁` on, up to the depth `S₂` at the other end of a neck; from these depths on the remainders of the
limit are small. -/
theorem nearAt_iface (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (d : Bool) (z : IfacePair B) {P : orbits H} (hP : B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) :
    ∃ b, 0 ≤ b ∧ ∀ ρ S₁ S₂, 0 < ρ → 0 ≤ S₁ → 0 ≤ S₂ → (∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ d z p‖ ≤ ρ / 2 / 2) → (∀ p : ℝ × ℝ, S₂ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ (!d) z p‖ ≤ ρ / 2 / 2) →
      ∀ᶠ i in l, ∀ s, S₁ < s → (0 < C.rr z i → s < C.len z i - S₂) →
        NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (src d z) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p)) s := by
  have hloop : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z.1.1)) := L.contDiff hB (.inl (.inr ⟨_, z.2⟩))
  obtain ⟨θ, hθ⟩ := exists_rot L hP hγ
  obtain ⟨b, hb, h1⟩ := exists_nearAt_iface' hβ (o := ifaceOrb δ L hB z) hloop (C.rr_lim z) (C.parI_lim z) (C.hi_lim z)
  refine ⟨b, hb, fun ρ S₁ S₂ hρ hS₁ hS₂ t1 t2 => ?_⟩
  have ht : perOf B z.1.1 = P.1.T := perOf_of hP
  have hk : covOf B z.1.1 = P.1.k := covOf_of hP
  have fin : ∀ i s, 0 ≤ s → S₁ < s → NearAt (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p)) s →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (src d z) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p)) s := fun i s _ hs h => by
    refine NearAt.congr (h.rot hθ) fun t => ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (hS₁.trans_lt hs))] with q hq using C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (src_mem_pts d z) (le_of_lt hq))
  cases d
  · filter_upwards [h1 ρ S₂ S₁ hρ hS₂ hS₁ t2 t1, C.iface, C.rr_nonneg] with i h2 h3 h4 s hs hs'
    refine fin i s (hS₁.trans hs.le) hs ?_
    rw [sgn_false, neg_one_mul, ← ht, ← hk]
    rcases (h4 z).eq_or_lt with h5 | h5
    · exact ((h2 _ _ (h3 z)).2 h5.symm).2 s hs
    · exact ((h2 _ _ (h3 z)).1 h5).2 s hs (hs' h5)
  · filter_upwards [h1 ρ S₁ S₂ hρ hS₁ hS₂ t1 t2, C.iface, C.rr_nonneg] with i h2 h3 h4 s hs hs'
    refine fin i s (hS₁.trans hs.le) hs ?_
    rw [sgn_true, one_mul, ← ht, ← hk]
    rcases (h4 z).eq_or_lt with h5 | h5
    · exact ((h2 _ _ (h3 z)).2 h5.symm).1 s hs
    · exact ((h2 _ _ (h3 z)).1 h5).1 s hs (hs' h5)

end FamConv

/-! ## 2. Chains -/

variable (B) in
/-- An interface pair and the cylinder behind it, with a global coordinate `K`; the cylinder ends at the puncture `p`. -/
structure Step where
  z : IfacePair B
  K : ℝ × ℝ → (NodedSurface.sigma Y).S
  e : ℝ × ℝ
  p : (NodedSurface.sigma Y).S

/-- The cylinder of the step is an orbit cylinder over `P`, with coordinate discs. -/
structure IsCylStep (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0) (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) (σ : Step B) : Prop where
  orbit : B.orbit σ.z.1.1 = some P
  orbit_p : B.orbit σ.p = some P
  mem : σ.p ∈ (endSystem δ hB).pts
  discs : CylDiscs hB 𝔅 (dst d σ.z) σ.p σ.K σ.e
  map : ∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ (σ.K p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p

/-- **A chain** from the puncture `x` to the puncture `y`: necks and orbit cylinders in turn. -/
def IsWalk (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ : (ZSp δ hB N) 0) (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) : (NodedSurface.sigma Y).S → List (Step B) → (NodedSurface.sigma Y).S → Prop
  | x, [], y => x = y
  | x, σ :: w, y => x = src d σ.z ∧ IsCylStep 𝔅 L v₀ d P γ σ ∧ IsWalk 𝔅 L v₀ d P γ σ.p w y

namespace IsCylStep

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} {σ : Step B}

lemma sgn_not (d : Bool) : sgn (!d) = -sgn d := by cases d <;> simp [sgn]

/-- The remainder vanishes where the chain enters an orbit cylinder. -/
theorem rem_dst (h : IsCylStep 𝔅 L v₀ d P γ σ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : rem 𝔅 L v₀ (!d) σ.z p = 0 := by
  obtain ⟨c, m, hm⟩ := h.map
  refine eq_zero_of_tail (v := fun p => stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m (-p) -
    stdEnd (loopR (L.emb ∘ L.γ σ.z.1.1)) (sgn (!d) * P.1.T) (sgnK (!d) P.1.k) (cst v₀ (!d) σ.z).1 (cst v₀ (!d) σ.z).2 p) (fun s s' t => ?_) (fun p hp => ?_) (fun ε hε => tail_rem 𝔅 L v₀ _ _ hε) hp
  · exact Prod.ext (by simp only [stdEnd, Prod.fst_sub, Prod.fst_neg, sgn_not]; ring) rfl
  · rw [← hm, ← h.discs.low p hp, ← src_not, mapOf_src 𝔅 L v₀ (!d) σ.z h.orbit hp, add_sub_cancel_left]

/-- The remainder vanishes where the chain leaves an orbit cylinder. -/
theorem rem_src (h : IsCylStep 𝔅 L v₀ d P γ σ) {z : IfacePair B} (hz : σ.p = src d z) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : rem 𝔅 L v₀ d z p = 0 := by
  obtain ⟨c, m, hm⟩ := h.map
  have ho : B.orbit z.1.1 = some P := by rw [← orbit_src hB d z, ← hz]; exact h.orbit_p
  refine eq_zero_of_tail (v := fun p => stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m (p + σ.e) -
    stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) (cst v₀ d z).1 (cst v₀ d z).2 p) (fun s s' t => ?_) (fun p hp => ?_) (fun ε hε => tail_rem 𝔅 L v₀ _ _ hε) hp
  · exact Prod.ext (by simp only [stdEnd, Prod.fst_sub, Prod.fst_add]; ring) rfl
  · rw [← hm, ← h.discs.up p hp, hz, mapOf_src 𝔅 L v₀ d z ho hp, add_sub_cancel_left]

end IsCylStep

/-! ## 3. The map on a chain -/

lemma flo_end {𝔅 : BuildingDisks B} {x z₁ : (NodedSurface.sigma Y).S} {K : ℝ × ℝ → (NodedSurface.sigma Y).S} {e : ℝ × ℝ} (hz : z₁ ∈ (endSystem δ hB).pts) (h : CylDiscs hB 𝔅 x z₁ K e) : flo hB z₁ = flo hB x := by
  rw [← flo_polar 𝔅 hB hz (p := 0) le_rfl, h.up 0 le_rfl, h.floor]

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The points on the cylinder of the step `σ` and behind it: the continuation `f` begins at the disc at the end of the cylinder. -/
def behind (σ : Step B) (f : ℝ × ℝ → (NodedSurface.sigma Y).S) (q : ℝ × ℝ) : (NodedSurface.sigma Y).S := by
  classical exact if q.1 < σ.e.1 then σ.K q else f (q - σ.e)

/-- **The end at `x`, continued through the chain `w`**, as far as the necks are glued: the disc at `x` for `s < R`, the length of the first neck, then the cylinder and the rest of the chain.  If the first interface is not
glued, it is the disc at `x`. -/
def walkPt (C : FamConv 𝓕 L β v₀ l αs) (i : ι) : List (Step B) → (NodedSurface.sigma Y).S → ℝ × ℝ → (NodedSurface.sigma Y).S
  | [], x, p => (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p
  | σ :: w, x, p => by
    classical exact if 0 < C.rr σ.z i ∧ C.len σ.z i ≤ p.1 then behind σ (walkPt C i w σ.p) (p - (C.len σ.z i, C.twi σ.z i)) else (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p

/-- All necks of the chain are glued. -/
def Unbroken (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (w : List (Step B)) : Prop := ∀ σ ∈ w, 0 < C.rr σ.z i

/-- The length and the twist of the chain. -/
def tot (C : FamConv 𝓕 L β v₀ l αs) (i : ι) : List (Step B) → ℝ × ℝ
  | [] => 0
  | σ :: w => (C.len σ.z i, C.twi σ.z i) + σ.e + tot C i w

lemma behind_of_lt {σ : Step B} {f : ℝ × ℝ → (NodedSurface.sigma Y).S} {q : ℝ × ℝ} (h : q.1 < σ.e.1) : behind σ f q = σ.K q := by unfold behind; exact if_pos h

lemma behind_of_ge {σ : Step B} {f : ℝ × ℝ → (NodedSurface.sigma Y).S} {q : ℝ × ℝ} (h : σ.e.1 ≤ q.1) : behind σ f q = f (q - σ.e) := by unfold behind; exact if_neg (not_lt.2 h)

lemma walkPt_disc (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {σ : Step B} {w : List (Step B)} {x : (NodedSurface.sigma Y).S} {p : ℝ × ℝ} (h : 0 < C.rr σ.z i → p.1 < C.len σ.z i) :
    C.walkPt i (σ :: w) x p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p := by unfold walkPt; exact if_neg fun h' => absurd (h h'.1) (not_lt.2 h'.2)

lemma walkPt_behind (C : FamConv 𝓕 L β v₀ l αs) {i : ι} {σ : Step B} {w : List (Step B)} {x : (NodedSurface.sigma Y).S} {p : ℝ × ℝ} (h : 0 < C.rr σ.z i) (h' : C.len σ.z i ≤ p.1) :
    C.walkPt i (σ :: w) x p = behind σ (C.walkPt i w σ.p) (p - (C.len σ.z i, C.twi σ.z i)) := by rw [walkPt]; exact if_pos ⟨h, h'⟩

/-- On bounded parts the chain is the disc at `x`. -/
lemma walkPt_start (C : FamConv 𝓕 L β v₀ l αs) (w : List (Step B)) (x : (NodedSurface.sigma Y).S) (ℓ : ℝ) : ∀ᶠ i in l, ∀ p : ℝ × ℝ, p.1 ≤ ℓ → C.walkPt i w x p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p := by
  cases w with
  | nil => exact .of_forall fun i p _ => by rw [walkPt]
  | cons σ w => filter_upwards [C.eventually_len σ.z ℓ] with i h p hp using C.walkPt_disc fun h0 => hp.trans_lt (h h0)

variable {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The chain continues the cylinder. -/
lemma behind_start (C : FamConv 𝓕 L β v₀ l αs) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (w : List (Step B)) (ℓ : ℝ) : ∀ᶠ i in l, ∀ q : ℝ × ℝ, q.1 ≤ σ.e.1 + ℓ → behind σ (C.walkPt i w σ.p) q = σ.K q := by
  filter_upwards [C.walkPt_start w σ.p ℓ] with i hi q hq
  rcases lt_or_ge q.1 σ.e.1 with h1 | h1
  · exact behind_of_lt h1
  · rw [behind_of_ge h1, hi _ (by change q.1 - σ.e.1 ≤ ℓ; linarith), h.discs.up _ (by change 0 ≤ q.1 - σ.e.1; linarith), sub_add_cancel]

/-- **The chain behind a glued neck** is the map on the cylinder, translated and shifted. -/
lemma walk_shift (C : FamConv 𝓕 L β v₀ l αs) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (w : List (Step B)) : ∀ᶠ i in l, 0 < C.rr σ.z i → ∀ p : ℝ × ℝ, 0 < p.1 →
    C.rdAt i (src d σ.z) (C.walkPt i (σ :: w) (src d σ.z) p) = tShift (sgn d * expProfile (C.rr σ.z i)) (C.rdAt i (dst d σ.z) (behind σ (C.walkPt i w σ.p) (p.1 - C.len σ.z i, p.2 - C.twi σ.z i))) := by
  filter_upwards [C.rd_rev d σ.z] with i h1 h0 p hp
  rcases lt_or_ge p.1 (C.len σ.z i) with h2 | h2
  · rw [C.walkPt_disc fun _ => h2, h1 h0 p hp h2, h.discs.low _ (by change 0 ≤ C.len σ.z i - p.1; linarith), behind_of_lt (by change p.1 - C.len σ.z i < σ.e.1; linarith [h.discs.nonneg])]
    have e : -(C.len σ.z i - p.1, C.twi σ.z i - p.2) = (p.1 - C.len σ.z i, p.2 - C.twi σ.z i) := Prod.ext (neg_sub _ _) (neg_sub _ _)
    rw [e]
  · rw [C.walkPt_behind h0 h2, C.rdAt_shift d σ.z h0]; rfl

/-- The loops on the cylinder of a step. -/
theorem nearAt_cyl (C : FamConv 𝓕 L β v₀ l αs) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) : ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∀ᶠ i in l, ∀ s ∈ Icc 0 σ.e.1,
    NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (dst d σ.z) (σ.K p)) s := by
  obtain ⟨c, m, hm⟩ := h.map
  have hγ : ContDiff ℝ ∞ (loopR (L.emb ∘ γ.1)) := (L.smooth.comp γ.2.smooth).contDiff
  obtain ⟨b, hb, k1⟩ := exists_nearAt_core (endSystem δ hB) (N := N) (by norm_num) hγ (loopR_per _) (sgn d * P.1.T) (sgnK d P.1.k)
  refine ⟨b, hb, fun ρ hρ => ?_⟩
  have h1 := C.core_lim.eventually (k1 (η := 1) one_pos h.discs.smooth h.discs.per (s₁ := 0) (s₂ := σ.e.1) (fun p hp hx => h.discs.core p (by linarith [hp.1]) (by linarith [hp.2]) (pts_subset_deep 𝓕.𝔅 hx)) (u₀ := C.core₀)
    (c := c) (m := m) (fun p hp => by rw [C.core₀_eq _ (h.discs.core p (by linarith [hp.1]) (by linarith [hp.2])), hm]) ρ hρ)
  filter_upwards [h1, C.core_eq] with i a1 a2 s hs
  refine NearAt.congr (a1 s hs) fun t => ?_
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (show s ∈ Ioo (-2 : ℝ) (σ.e.1 + 2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩))] with q hq
  rw [C.rdAt_eq i (h.discs.floor q)]
  exact (a2 _ (h.discs.core q hq.1 hq.2)).symm

/-- The loops on the disc at `y` are near those of trivial cylinders for `0 < s`, and, for the indices in `T`, for `s < R_i - S`. -/
def NearDisc (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) (y : (NodedSurface.sigma Y).S) (T : ι → Prop) (R : ι → ℝ) : Prop :=
  ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, 0 < s → (T i → s < R i - S) →
    NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i y ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p)) s

/-- The same for the chain `w` which begins at `x`. -/
def NearWalk (C : FamConv 𝓕 L β v₀ l αs) (d : Bool) (P : orbits H) (γ : EmbeddedLoop E Q) (w : List (Step B)) (x : (NodedSurface.sigma Y).S) (T : ι → Prop) (R : ι → ℝ) : Prop :=
  ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, 0 < s → (C.Unbroken i w → T i → s < (C.tot i w).1 + R i - S) →
    NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i x (C.walkPt i w x p)) s

/-- **The loops on a cylinder and on the chain behind it.** -/
theorem NearWalk.behind (C : FamConv 𝓕 L β v₀ l αs) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) {w : List (Step B)} {T : ι → Prop} {R : ι → ℝ} (hw : C.NearWalk d P γ w σ.p T R) :
    ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ᶠ i in l, ∀ s, 0 ≤ s → (C.Unbroken i w → T i → s < σ.e.1 + (C.tot i w).1 + R i - S) →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun q => C.rdAt i (dst d σ.z) (FamConv.behind σ (C.walkPt i w σ.p) q)) s := by
  obtain ⟨b₁, hb₁, k1⟩ := C.nearAt_cyl h
  obtain ⟨b₂, hb₂, k2⟩ := hw
  refine ⟨b₁ + b₂, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨S, hS, k3⟩ := k2 ρ hρ
  refine ⟨S, hS, ?_⟩
  filter_upwards [k1 ρ hρ, k3, C.behind_start h w 1] with i a1 a2 a3 s hs hs'
  rcases le_or_gt s σ.e.1 with h1 | h1
  · refine (NearAt.congr (a1 s ⟨hs, h1⟩) fun t => ?_).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (show s < σ.e.1 + 1 by linarith))] with q hq
    rw [a3 q (le_of_lt hq)]
  · have h2 := (a2 (s - σ.e.1) (by linarith) fun h3 h4 => by linarith [hs' h3 h4]).translate (ϑ := σ.e.2) (a := 0)
    refine (NearAt.congr h2 fun t => ?_).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    rw [behind_of_ge (le_of_lt hq)]
    unfold rdAt
    rw [flo_end h.mem h.discs]
    exact Prod.ext (add_zero _).symm rfl

/-- **The loops on a neck, on the cylinder behind it and on the rest of the chain**, from the depth from which on the remainder of the limit is small. -/
theorem exists_nearAt_step (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {T : ι → Prop} {R : ι → ℝ} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) {w : List (Step B)} (hw : C.NearWalk d P γ w σ.p T R) :
    ∃ b, 0 ≤ b ∧ ∀ ρ, 0 < ρ → ∃ S, 0 ≤ S ∧ ∀ S₁, 0 ≤ S₁ → (∀ p : ℝ × ℝ, S₁ ≤ p.1 → ‖rem 𝓕.𝔅 L v₀ d σ.z p‖ ≤ ρ / 2 / 2) → ∀ᶠ i in l, ∀ s, S₁ < s → (C.Unbroken i (σ :: w) → T i → s < (C.tot i (σ :: w)).1 + R i - S) →
      NearAt (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) b ρ (fun p => C.rdAt i (src d σ.z) (C.walkPt i (σ :: w) (src d σ.z) p)) s := by
  obtain ⟨b₂, hb₂, k2⟩ := NearWalk.behind C h hw
  obtain ⟨b₁, hb₁, k1⟩ := C.nearAt_iface hβ d σ.z h.orbit hγ
  refine ⟨b₁ + b₂, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨S, hS, k3⟩ := k2 ρ hρ
  refine ⟨S, hS, fun S₁ hS₁ hx => ?_⟩
  filter_upwards [k3, k1 ρ S₁ 0 hρ hS₁ le_rfl hx (fun p hp => by rw [h.rem_dst hp, norm_zero]; positivity), C.walk_shift h w] with i a1 a2 a3 s hs₁ hs'
  have hs : 0 < s := hS₁.trans_lt hs₁
  by_cases h1 : 0 < C.rr σ.z i → s < C.len σ.z i
  · refine (NearAt.congr (a2 s hs₁ fun h2 => by linarith [h1 h2]) fun t => ?_).mono (by linarith) le_rfl
    by_cases h2 : 0 < C.rr σ.z i
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (h1 h2))] with q hq
      rw [C.walkPt_disc fun _ => hq]
    · exact .of_forall fun q => by simp only []; rw [C.walkPt_disc fun h3 => absurd h3 h2]
  · obtain ⟨h2, h3⟩ := Classical.not_imp.1 h1
    have h4 := (a1 (s - C.len σ.z i) (by linarith [not_lt.1 h3]) fun h5 h6 => by
      have h7 := hs' (fun τ hτ => by
        rcases List.mem_cons.1 hτ with rfl | h8
        exacts [h2, h5 τ h8]) h6
      change s < C.len σ.z i + σ.e.1 + (C.tot i w).1 + R i - S at h7
      linarith).translate (ϑ := C.twi σ.z i) (a := sgn d * expProfile (C.rr σ.z i))
    refine (NearAt.congr h4 fun t => ?_).mono (by linarith) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with q hq using a3 h2 q hq

/-- **All loops on a chain are near those of trivial cylinders**, if the chain begins where the remainder of the limit vanishes (as on an orbit cylinder), and if this is so for the disc at its end. -/
theorem exists_nearAt_walk (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {T : ι → Prop} {R : ι → ℝ} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y →
    (∀ z, x = src d z → ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d z p = 0) → C.NearDisc d P γ y T R → C.NearWalk d P γ w x T R
  | [], x, y, hw, _, hy => by
    obtain rfl : x = y := hw
    obtain ⟨b, hb, k⟩ := hy
    refine ⟨b, hb, fun ρ hρ => ?_⟩
    obtain ⟨S, hS, k1⟩ := k ρ hρ
    refine ⟨S, hS, k1.mono fun i h s hs hs' => ?_⟩
    simp only [walkPt]
    exact h s hs fun hT => by simpa [tot] using hs' (fun _ h => absurd h List.not_mem_nil) hT
  | σ :: w, x, y, hw, hx, hy => by
    obtain ⟨rfl, h, hw⟩ := hw
    obtain ⟨b, hb, k⟩ := C.exists_nearAt_step hβ hγ h (exists_nearAt_walk C hβ hγ w hw (fun z hz p hp => h.rem_src hz hp) hy)
    refine ⟨b, hb, fun ρ hρ => ?_⟩
    obtain ⟨S, hS, k1⟩ := k ρ hρ
    exact ⟨S, hS, k1 0 le_rfl fun p hp => by rw [hx _ rfl p hp, norm_zero]; positivity⟩

/-- The discs at the end of an orbit cylinder, if this end is a free puncture. -/
theorem nearDisc_free (C : FamConv 𝓕 L β v₀ l αs) (hγ : γ ∈ P.1.reps) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hf : σ.p ∈ B.neg ∪ B.pos) (hd : σ.p ∈ B.pos ↔ d = true) (R : ι → ℝ) :
    C.NearDisc d P γ σ.p (fun _ => False) R := by
  obtain ⟨c, m, hm⟩ := h.map
  have hg : ContDiff ℝ ∞ (loopR (L.emb ∘ γ.1)) := (L.smooth.comp γ.2.smooth).contDiff
  have eT : frPer B σ.p = sgn d * P.1.T := by
    unfold frPer; rw [perOf_of h.orbit_p]
    cases d
    · rw [if_neg (by simp [hd]), sgn_false, neg_one_mul]
    · rw [if_pos (hd.2 rfl), sgn_true, one_mul]
  have ek : frCov B σ.p = sgnK d P.1.k := by
    unfold frCov; rw [covOf_of h.orbit_p]
    cases d
    · rw [if_neg (by simp [hd])]; rfl
    · rw [if_pos (hd.2 rfl)]; rfl
  obtain ⟨b, hb, k⟩ := C.exists_nearAt_cyl (z₁ := ⟨σ.p, hf⟩) h.discs hg (c := c) (m := m) (by simp only [eT, ek]; exact hm)
  simp only [eT, ek] at k
  refine ⟨b, hb, fun ρ hρ => ⟨0, le_rfl, (k ρ hρ).mono fun i h1 s hs _ => ?_⟩⟩
  have h2 := (h1 (s + σ.e.1) (by linarith [h.discs.nonneg]))
  have h3 := NearAt.translate (s := s) (R := -σ.e.1) (ϑ := -σ.e.2) (a := 0) (by rwa [sub_neg_eq_add])
  refine NearAt.congr h3 fun t => ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with q hq
  rw [C.rdAt_eq i (flo_polar 𝓕.𝔅 hB h.mem (le_of_lt hq)), h.discs.up q (le_of_lt hq), sub_neg_eq_add, sub_neg_eq_add]
  exact Prod.ext (add_zero _).symm rfl

/-- The discs at the end of an orbit cylinder, if this end lies at an interface pair. -/
theorem nearDisc_iface (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hγ : γ ∈ P.1.reps) {z : IfacePair B} (hP : B.orbit z.1.1 = some P) (hz : ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d z p = 0) :
    C.NearDisc d P γ (src d z) (fun i => 0 < C.rr z i) (C.len z) := by
  obtain ⟨b, hb, k⟩ := C.nearAt_iface hβ d z hP hγ
  refine ⟨b, hb, fun ρ hρ => ?_⟩
  obtain ⟨S, hS, h1⟩ := tail_rem 𝓕.𝔅 L v₀ (!d) z (half_pos (half_pos hρ))
  exact ⟨S, hS, (k ρ 0 S hρ le_rfl hS (fun p hp => by rw [hz p hp, norm_zero]; positivity) h1).mono fun i h s hs hs' => h s hs hs'⟩

end FamConv

end SFT
