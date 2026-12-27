import SFT.Building.PiecesNearChain
import SFT.Building.PiecesNearLocal

/-!
# Convergence of the pieces at one interface, with a trivial cylinder on one side

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (buildings with trivial cylinders, gluing at the interfaces); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), §5 (long cylinders of small area).  The argument is ours.

Let `q_i` converge to a building `B` with an interface pair `(x, y)`, and let the component `Z` of `y` be an orbit cylinder with a free puncture `z₁` as its other end.  If `Z` is removed, the puncture `x` of `B` becomes a
free puncture, and the end of `q_i` at `x` is the neck of length `R_i` followed by `Z` (or, if `r_i = 0`, the lower half-cylinder only).

* `FamConv.thruPt`, `thruA`, `thruU`: the map `q_i` on this end, in the coordinates of the disc at `x`.
* **`FamConv.exists_end_through_up`**: if `q_i` is holomorphic there for `s > ℓ₀`, these maps converge to the end of `B` at `x` with the full weighted norm.
* **`FamConv.exists_end_through_down`**: the same if `Z` is the lower component.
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

lemma LocTendsto.congr {N : ℕ} {ι : Type*} {l : Filter ι} {X : Type} [TopologicalSpace X] {ev : X → ℝ × ℝ → Tgt N} {f f' : ι → ℝ × ℝ → Tgt N} {h₀ : X} (h : LocTendsto ev l f h₀)
    (he : ∀ ℓ : ℝ, ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → f i p = f' i p) : LocTendsto ev l f' h₀ := fun ℓ => by
  obtain ⟨g, g₀, h1, h2, h3⟩ := h ℓ
  exact ⟨g, g₀, h1, by filter_upwards [h2, he ℓ] with i a b p hp hp' using (a p hp hp').trans (b p hp hp'), h3⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

lemma perOf_of {z : (NodedSurface.sigma Y).S} {P : orbits H} (h : B.orbit z = some P) : perOf B z = P.1.T := by unfold perOf; rw [h]; rfl

lemma covOf_of {z : (NodedSurface.sigma Y).S} {P : orbits H} (h : B.orbit z = some P) : covOf B z = P.1.k := by unfold covOf; rw [h]; rfl

lemma iface_mem_pts (z : IfacePair B) : z.1.1 ∈ (endSystem δ hB).pts ∧ z.1.2 ∈ (endSystem δ hB).pts :=
  ⟨(mem_pts_iff hB).2 (.inr ⟨_, z.2.1, Sym2.mem_mk_left _ _⟩), (mem_pts_iff hB).2 (.inr ⟨_, z.2.1, Sym2.mem_mk_right _ _⟩)⟩

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The length of the neck at the interface pair `z`. -/
def len (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (i : ι) : ℝ := glLength (parGl (ifaceOrb δ L hB z).T (C.r i (ifaceIdx hB z), (C.P i).1 z))

/-- The twist of the neck at the interface pair `z`. -/
def twi (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (i : ι) : ℝ := glTwist (parGl (ifaceOrb δ L hB z).T (C.r i (ifaceIdx hB z), (C.P i).1 z))

open Classical in
/-- **The end which passes through the cylinder `K`**: the disc at `x` for `s < R_i` (for all `s` if `r_i = 0`), and from there on the cylinder. -/
def thruPt (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (x : (NodedSurface.sigma Y).S) (K : ℝ × ℝ → (NodedSurface.sigma Y).S) (i : ι) (p : ℝ × ℝ) : (NodedSurface.sigma Y).S :=
  if 0 < C.r i (ifaceIdx hB z) ∧ C.len z i ≤ p.1 then K (p.1 - C.len z i, p.2 - C.twi z i) else (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p

/-- The first component of `q_i` on this end, measured from the floor of `x`. -/
def thruA (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (x : (NodedSurface.sigma Y).S) (K : ℝ × ℝ → (NodedSurface.sigma Y).S) (i : ι) (p : ℝ × ℝ) : ℝ :=
  C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.thruPt z x K i p)) - gluedShift (C.r i) (flo hB x)

/-- The component in `Q` of `q_i` on this end. -/
def thruU (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (x : (NodedSurface.sigma Y).S) (K : ℝ × ℝ → (NodedSurface.sigma Y).S) (i : ι) (p : ℝ × ℝ) : Q :=
  C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.thruPt z x K i p))

/-- The maps are continuous at the circles `s = 0` of the discs. -/
lemma tendsto_circle (C : FamConv 𝓕 L β v₀ l αs) : ∀ᶠ i in l, ∀ x ∈ (endSystem δ hB).pts, ∀ t : ℝ, Tendsto (fun s : ℝ => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) (s, t))) (𝓝[>] 0)
    (𝓝 (C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) (0, t)))) := by
  filter_upwards [C.core_eq] with i hi x hx t
  have hx' := (mem_pts_iff hB).1 hx
  have h1 : ∀ s : ℝ, 0 ≤ s → s < 2 → C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) (s, t)) = (endSystem δ hB).ev (Tgt N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) (s, t)) (C.core i) := fun s hs hs' =>
    (hi _ (polar_notMem_deep 𝓕.𝔅 hB hx' zero_le_two hs hs')).symm
  have h2 : ContinuousWithinAt (fun s : ℝ => (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) (s, t)) (Ici 0) 0 := by
    have h3 := 𝓕.𝔅.isHolChart hx'
    have h4 : expPolar (0, t) ∈ (𝓕.𝔅.chart x).target := h3.2 (by
      rw [mem_closedBall_zero_iff]; exact (norm_expPolar_zero t).le)
    exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => expPolar (s, t)) (x := 0) ((𝓕.𝔅.chart x).continuousAt_symm h4) (p1wi_contDiff_expPolar.continuous.comp (by fun_prop)).continuousWithinAt
  have h3 := ((mem_maps.1 ((endSystem δ hB).ev_mem (C.core i))).1.continuousAt.comp_continuousWithinAt h2).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [h1 0 le_rfl two_pos]
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with s hs using (h1 s hs.1.le hs.2).symm

lemma eventually_len (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (ℓ : ℝ) : ∀ᶠ i in l, 0 < C.r i (ifaceIdx hB z) → ℓ < C.len z i :=
  (eventually_neck (ifaceOrb δ L hB z) (tendsto_pi_nhds.1 C.r_lim (ifaceIdx hB z)) (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp C.P_lim) z) ℓ).mono fun _ h => h.2

/-- **The pieces are near at one interface, the orbit cylinder above.**  Let `(x, y) = z` be an interface pair of `B`, let the component of `y` be an orbit cylinder over the orbit at `x` with the free positive puncture `z₁`, and let
the discs of the family at `y` and `z₁` be coordinate discs of a global coordinate `K` of this cylinder.  Let the buildings `q_i` converge to `B` in `H³`, and let `q_i` be holomorphic on the end at `x`, continued
through the cylinder, for `s > ℓ₀`.  Then the asymptotic constants and the remainders of `q_i` on this end converge to those of `B` at `x`, in the norm of `H^{3,δ₀}([0, ∞) × S¹)`. -/
theorem exists_end_through_up [HasProperEmbedding E Q] (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} {z₁ : FreePunct B} (hpos : z₁.1 ∈ B.pos) (horb : B.orbit z₁.1 = B.orbit z.1.1)
    {K : ℝ × ℝ → (NodedSurface.sigma Y).S} {e : ℝ × ℝ} (hK : CylDiscs hB 𝓕.𝔅 z.1.2 z₁.1 K e) {c m : ℝ}
    (hmap : ∀ p, mapOf δ 𝓕.𝔅 L hB v₀ (K p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) c m p) {ℓ₀ : ℝ} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.thruA z z.1.1 K i) (C.thruU z z.1.1 K i)) :
    ∃ (c m : ι → ℝ) (h : ι → (posSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).1) ∧ Tendsto m l (𝓝 ((ZSp.par v₀).1 z).2.2.1) ∧
      Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.thruA z z.1.1 K i p, L.emb (C.thruU z z.1.1 K i p)) : Tgt N) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) (c i) (m i) p + halfP (h i) (upP p) := by
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z.1.1) (.inl (.inr ⟨_, z.2⟩))
  obtain ⟨γ, hγ, hγ'⟩ := L.mem _ _ hP
  have hT : perOf B z.1.1 = sgn true * P.1.T := by rw [perOf_of hP, sgn_true, one_mul]
  have hk : (covOf B z.1.1 : ℤ) = sgnK true P.1.k := by rw [covOf_of hP]; rfl
  have fT : frPer B z₁.1 = perOf B z.1.1 := by unfold frPer perOf; rw [if_pos hpos, horb]
  have fk : frCov B z₁.1 = (covOf B z.1.1 : ℤ) := by unfold frCov covOf; rw [if_pos hpos, horb]
  have hloop : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z.1.1)) := L.contDiff hB (.inl (.inr ⟨_, z.2⟩))
  have hr := tendsto_pi_nhds.1 C.r_lim (ifaceIdx hB z)
  have hPl : Tendsto (fun i => (C.P i).1 z) l (𝓝 ((ZSp.par v₀).1 z)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp C.P_lim) z
  have hr0 : ∀ᶠ i in l, 0 ≤ C.r i (ifaceIdx hB z) := C.r_nonneg.mono fun i h => h _
  have hif := C.iface.mono fun i h => h z
  -- the remainder of the limit at the upper end vanishes
  have hz : ∀ p : ℝ × ℝ, 0 ≤ p.1 → evN (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) p = 0 := fun p hp => by
    refine eq_zero_of_tail (v := fun p => stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) c m (-p) - stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) ((ZSp.par v₀).1 z).2.1
      (((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2) p) (fun s s' t => ?_) (fun p hp => ?_) (fun ε hε => tail_evN _ hε) hp
    · exact Prod.ext (by simp only [stdEnd, Prod.fst_sub, Prod.fst_neg]; ring) rfl
    · rw [← hmap, ← hK.low p hp, mapOf_upper 𝓕.𝔅 L z v₀ hp, add_sub_cancel_left]; rfl
  obtain ⟨B₁, hB₁, k1⟩ := exists_nearAt_iface' hβ (o := ifaceOrb δ L hB z) hloop hr hPl (C.hi_lim z)
  obtain ⟨B₂, hB₂, k2⟩ := C.exists_nearAt_cyl hK hloop (c := c) (m := m) (by rw [fT, fk]; exact hmap)
  rw [fT, fk] at k2
  -- the map in the disc and on the cylinder
  have low : ∀ i p, ¬ (0 < C.r i (ifaceIdx hB z) ∧ C.len z i ≤ p.1) → 0 ≤ p.1 → ((C.thruA z z.1.1 K i p, L.emb (C.thruU z z.1.1 K i p)) : Tgt N) = C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p) := fun i p h hp => by
    unfold thruA thruU thruPt
    rw [if_neg h]
    change _ = (_ - gluedShift (C.r i) (flo hB _), _)
    rw [flo_polar 𝓕.𝔅 hB (iface_mem_pts z).1 hp]
  have shift : ∀ i, 0 < C.r i (ifaceIdx hB z) → gluedShift (C.r i) (flo hB z.1.2) = gluedShift (C.r i) (flo hB z.1.1) + expProfile (C.r i (ifaceIdx hB z)) := fun i h => by
    have h1 := (gluedShift_succ (r := C.r i) (ifaceIdx hB z)).2 h.ne'
    rwa [show (ifaceIdx hB z).succ = flo hB z.1.2 from Fin.ext z.2.2.symm, show (ifaceIdx hB z).castSucc = flo hB z.1.1 from Fin.ext rfl] at h1
  have hw : ∀ᶠ i in l, 0 < C.r i (ifaceIdx hB z) → 0 < C.len z i ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
      ((C.thruA z z.1.1 K i p, L.emb (C.thruU z z.1.1 K i p)) : Tgt N) = tShift (expProfile (C.r i (ifaceIdx hB z))) (C.rd i (K (p.1 - C.len z i, p.2 - C.twi z i))) := by
    filter_upwards [hif, C.eventually_len z 0] with i h1 h2 h3
    refine ⟨h2 h3, fun p hp => ?_⟩
    rcases lt_or_ge p.1 (C.len z i) with h4 | h4
    · rw [low i p (fun h => absurd h4 (not_lt.2 h.2)) hp.le]
      refine (h1.rev h3 p hp h4).trans ?_
      have h5 : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) (C.len z i - p.1, C.twi z i - p.2) = K (p.1 - C.len z i, p.2 - C.twi z i) := by
        rw [hK.low _ (by change 0 ≤ C.len z i - p.1; linarith)]
        exact congrArg K (Prod.ext (neg_sub _ _) (neg_sub _ _))
      rw [← h5]; rfl
    · have h5 := hK.floor (p.1 - C.len z i, p.2 - C.twi z i)
      unfold thruA thruU thruPt
      rw [if_pos ⟨h3, h4⟩]
      refine Prod.ext ?_ rfl
      change _ = _ - gluedShift (C.r i) (flo hB _) + _
      rw [h5, shift i h3]
      change C.a' i _ - _ = C.a' i _ - _ + _
      ring
  have loc := (locTendsto_iface hβ (o := ifaceOrb δ L hB z) hloop hr0 hr hPl (C.hi_lim z) hif (C.tendsto_circle.mono fun i h _ t => h _ (iface_mem_pts z).2 t)).1
  have res := exists_end_chain (J := J) (Φ := L.emb) (γ := γ) hn P.2 hγ L.smooth L.embedding L.immersion (d := δ.wt (B.orbit z.1.1) 0) (by rw [hP]; exact (δ.δ 0).admissible P) ((δ.δ 0).lt _) true
    (halfEv_pos N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) l) (a := C.thruA z z.1.1 K) (u := C.thruU z z.1.1 K) (r := fun i => C.r i (ifaceIdx hB z)) (R := C.len z) (ϑ := C.twi z)
    (A := fun i => expProfile (C.r i (ifaceIdx hB z))) (w := fun i p => C.rd i (K p)) (c₀ := ((ZSp.par v₀).1 z).1) (m₀ := ((ZSp.par v₀).1 z).2.2.1) (h₀ := fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) (ℓ₀ := ℓ₀) hr0 hol
  rw [← hT, ← hk, ← hγ'] at res
  refine res ⟨B₁, hB₁, fun ρ hρ => ?_⟩ ⟨B₂, hB₂, fun ρ hρ => (k2 ρ hρ).mono fun i h _ => h⟩ hw (loc.congr fun ℓ => ?_)
  · obtain ⟨S₁, hS₁, t1⟩ := tail_evP (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) (half_pos (half_pos hρ))
    refine ⟨S₁, hS₁, ?_⟩
    filter_upwards [k1 ρ S₁ 0 hρ hS₁ le_rfl t1 fun p hp => by rw [hz p hp, norm_zero]; positivity, hif, hr0] with i h1 h2 h3 s hs hs'
    have h4 : NearAt (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) B₁ ρ (fun p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p)) s := by
      rcases h3.eq_or_lt with h5 | h5
      · exact ((h1 _ _ h2).2 h5.symm).1 s hs
      · exact ((h1 _ _ h2).1 h5).1 s hs (by rw [sub_zero]; exact hs' h5)
    refine NearAt.congr h4 fun t => ?_
    have hs0 : 0 < s := hS₁.trans_lt hs
    by_cases h5 : 0 < C.r i (ifaceIdx hB z)
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs0), continuous_fst.continuousAt.eventually (gt_mem_nhds (hs' h5))] with q hq hq' using low i q (fun h => absurd hq' (not_lt.2 h.2)) hq.le
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs0)] with q hq using low i q (fun h => h5 h.1) hq.le
  · filter_upwards [C.eventually_len z ℓ] with i h1 p hp hp'
    refine congrArg (· - _) (low i p (fun h => ?_) hp).symm
    exact absurd (h1 h.1) (not_lt.2 (h.2.trans hp'))

/-- **The pieces are near at one interface, the orbit cylinder below.**  The same for an interface pair `(x, y) = z` such that the component of `x` is an orbit cylinder with the free negative puncture `z₁`: the asymptotic
constants and the remainders of `q_i` on the end at `y`, continued through the cylinder, converge to those of `B` at `y`, in the coordinates `(-s, -t)` of a negative end. -/
theorem exists_end_through_down [HasProperEmbedding E Q] (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) {z : IfacePair B} {z₁ : FreePunct B} (hneg : z₁.1 ∉ B.pos) (horb : B.orbit z₁.1 = B.orbit z.1.1)
    {K : ℝ × ℝ → (NodedSurface.sigma Y).S} {e : ℝ × ℝ} (hK : CylDiscs hB 𝓕.𝔅 z.1.1 z₁.1 K e) {c m : ℝ}
    (hmap : ∀ p, mapOf δ 𝓕.𝔅 L hB v₀ (K p) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) c m p) {ℓ₀ : ℝ} (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (C.thruA z z.1.2 K i) (C.thruU z z.1.2 K i)) :
    ∃ (c m : ι → ℝ) (h : ι → (negSc N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 ((ZSp.par v₀).1 z).2.1) ∧ Tendsto m l (𝓝 (((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2)) ∧
      Tendsto h l (𝓝 fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ((C.thruA z z.1.2 K i p, L.emb (C.thruU z z.1.2 K i p)) : Tgt N) = stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) (c i) (m i) p + halfN (h i) (dnP p) := by
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z.1.1) (.inl (.inr ⟨_, z.2⟩))
  obtain ⟨γ, hγ, hγ'⟩ := L.mem _ _ hP
  have hT : -perOf B z.1.1 = sgn false * P.1.T := by rw [perOf_of hP, sgn_false, neg_one_mul]
  have hk : -(covOf B z.1.1 : ℤ) = sgnK false P.1.k := by rw [covOf_of hP]; rfl
  have fT : frPer B z₁.1 = -perOf B z.1.1 := by unfold frPer perOf; rw [if_neg hneg, horb]
  have fk : frCov B z₁.1 = -(covOf B z.1.1 : ℤ) := by unfold frCov covOf; rw [if_neg hneg, horb]
  have hloop : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z.1.1)) := L.contDiff hB (.inl (.inr ⟨_, z.2⟩))
  have hr := tendsto_pi_nhds.1 C.r_lim (ifaceIdx hB z)
  have hPl : Tendsto (fun i => (C.P i).1 z) l (𝓝 ((ZSp.par v₀).1 z)) := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp C.P_lim) z
  have hr0 : ∀ᶠ i in l, 0 ≤ C.r i (ifaceIdx hB z) := C.r_nonneg.mono fun i h => h _
  have hif := C.iface.mono fun i h => h z
  -- the remainder of the limit at the lower end vanishes
  have hz : ∀ p : ℝ × ℝ, 0 ≤ p.1 → evP (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).1) p = 0 := fun p hp => by
    refine eq_zero_of_tail (v := fun p => stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) c m (-p) - stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) ((ZSp.par v₀).1 z).1
      ((ZSp.par v₀).1 z).2.2.1 p) (fun s s' t => ?_) (fun p hp => ?_) (fun ε hε => tail_evP _ hε) hp
    · exact Prod.ext (by simp only [stdEnd, Prod.fst_sub, Prod.fst_neg]; ring) rfl
    · rw [← hmap, ← hK.low p hp, mapOf_lower 𝓕.𝔅 L z v₀ hp, add_sub_cancel_left]; rfl
  obtain ⟨B₁, hB₁, k1⟩ := exists_nearAt_iface' hβ (o := ifaceOrb δ L hB z) hloop hr hPl (C.hi_lim z)
  obtain ⟨B₂, hB₂, k2⟩ := C.exists_nearAt_cyl hK hloop (c := c) (m := m) (by rw [fT, fk]; exact hmap)
  rw [fT, fk] at k2
  -- the map in the disc and on the cylinder
  have low : ∀ i p, ¬ (0 < C.r i (ifaceIdx hB z) ∧ C.len z i ≤ p.1) → 0 ≤ p.1 → ((C.thruA z z.1.2 K i p, L.emb (C.thruU z z.1.2 K i p)) : Tgt N) = C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p) := fun i p h hp => by
    unfold thruA thruU thruPt
    rw [if_neg h]
    change _ = (_ - gluedShift (C.r i) (flo hB _), _)
    rw [flo_polar 𝓕.𝔅 hB (iface_mem_pts z).2 hp]
  have shift : ∀ i, 0 < C.r i (ifaceIdx hB z) → gluedShift (C.r i) (flo hB z.1.2) = gluedShift (C.r i) (flo hB z.1.1) + expProfile (C.r i (ifaceIdx hB z)) := fun i h => by
    have h1 := (gluedShift_succ (r := C.r i) (ifaceIdx hB z)).2 h.ne'
    rwa [show (ifaceIdx hB z).succ = flo hB z.1.2 from Fin.ext z.2.2.symm, show (ifaceIdx hB z).castSucc = flo hB z.1.1 from Fin.ext rfl] at h1
  have hw : ∀ᶠ i in l, 0 < C.r i (ifaceIdx hB z) → 0 < C.len z i ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
      ((C.thruA z z.1.2 K i p, L.emb (C.thruU z z.1.2 K i p)) : Tgt N) = tShift (-expProfile (C.r i (ifaceIdx hB z))) (C.rd i (K (p.1 - C.len z i, p.2 - C.twi z i))) := by
    filter_upwards [hif, C.eventually_len z 0] with i h1 h2 h3
    refine ⟨h2 h3, fun p hp => ?_⟩
    rcases lt_or_ge p.1 (C.len z i) with h4 | h4
    · rw [low i p (fun h => absurd h4 (not_lt.2 h.2)) hp.le]
      have h6 := h1.rev h3 (C.len z i - p.1, C.twi z i - p.2) (by change 0 < C.len z i - p.1; linarith) (by change C.len z i - p.1 < C.len z i; linarith)
      have h5 : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) (C.len z i - p.1, C.twi z i - p.2) = K (p.1 - C.len z i, p.2 - C.twi z i) := by
        rw [hK.low _ (by change 0 ≤ C.len z i - p.1; linarith)]
        exact congrArg K (Prod.ext (neg_sub _ _) (neg_sub _ _))
      have h7 : C.rd i (K (p.1 - C.len z i, p.2 - C.twi z i)) = tShift (expProfile (C.r i (ifaceIdx hB z))) (C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) (C.len z i - (C.len z i - p.1), C.twi z i - (C.twi z i - p.2)))) := by
        rw [← h5]; exact h6
      rw [h7, sub_sub_cancel, sub_sub_cancel]
      exact Prod.ext (add_neg_cancel_right _ _).symm rfl
    · have h5 := hK.floor (p.1 - C.len z i, p.2 - C.twi z i)
      unfold thruA thruU thruPt
      rw [if_pos ⟨h3, h4⟩]
      refine Prod.ext ?_ rfl
      change _ = _ - gluedShift (C.r i) (flo hB _) + _
      rw [h5]
      change C.a' i _ - gluedShift (C.r i) (flo hB z.1.2) = C.a' i _ - _ + _
      rw [shift i h3]
      ring
  have loc := (locTendsto_iface hβ (o := ifaceOrb δ L hB z) hloop hr0 hr hPl (C.hi_lim z) hif (C.tendsto_circle.mono fun i h _ t => h _ (iface_mem_pts z).2 t)).2
  have res := exists_end_chain (J := J) (Φ := L.emb) (γ := γ) hn P.2 hγ L.smooth L.embedding L.immersion (d := δ.wt (B.orbit z.1.1) 0) (by rw [hP]; exact (δ.δ 0).admissible P) ((δ.δ 0).lt _) false
    (halfEv_neg N (δ.wt (B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) l) (a := C.thruA z z.1.2 K) (u := C.thruU z z.1.2 K) (r := fun i => C.r i (ifaceIdx hB z)) (R := C.len z) (ϑ := C.twi z)
    (A := fun i => -expProfile (C.r i (ifaceIdx hB z))) (w := fun i p => C.rd i (K p)) (c₀ := ((ZSp.par v₀).1 z).2.1) (m₀ := ((ZSp.par v₀).1 z).2.2.1 + covOf B z.1.1 * ((ZSp.par v₀).1 z).2.2.2) (h₀ := fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) (ℓ₀ := ℓ₀) hr0 hol
  rw [← hT, ← hk, ← hγ'] at res
  refine res ⟨B₁, hB₁, fun ρ hρ => ?_⟩ ⟨B₂, hB₂, fun ρ hρ => (k2 ρ hρ).mono fun i h _ => h⟩ hw (loc.congr fun ℓ => ?_)
  · obtain ⟨S₁, hS₁, t1⟩ := tail_evN (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) (fun j => (ifaceH 𝓕.𝔅 L hB z v₀ j).2) (half_pos (half_pos hρ))
    refine ⟨S₁, hS₁, ?_⟩
    filter_upwards [k1 ρ 0 S₁ hρ le_rfl hS₁ (fun p hp => by rw [hz p hp, norm_zero]; positivity) t1, hif, hr0] with i h1 h2 h3 s hs hs'
    have h4 : NearAt (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) B₁ ρ (fun p => C.rd i ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p)) s := by
      rcases h3.eq_or_lt with h5 | h5
      · exact ((h1 _ _ h2).2 h5.symm).2 s hs
      · exact ((h1 _ _ h2).1 h5).2 s hs (by rw [sub_zero]; exact hs' h5)
    refine NearAt.congr h4 fun t => ?_
    have hs0 : 0 < s := hS₁.trans_lt hs
    by_cases h5 : 0 < C.r i (ifaceIdx hB z)
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs0), continuous_fst.continuousAt.eventually (gt_mem_nhds (hs' h5))] with q hq hq' using low i q (fun h => absurd hq' (not_lt.2 h.2)) hq.le
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs0)] with q hq using low i q (fun h => h5 h.1) hq.le
  · filter_upwards [C.eventually_len z ℓ] with i h1 p hp hp'
    refine congrArg (· - _) (low i p (fun h => ?_) hp).symm
    exact absurd (h1 h.1) (not_lt.2 (h.2.trans hp'))

end FamConv

end SFT
