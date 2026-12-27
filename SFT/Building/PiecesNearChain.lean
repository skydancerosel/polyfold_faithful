import SFT.Building.PiecesNearCore
import SFT.Building.FamilyConverge

/-!
# Ends which pass through a trivial cylinder: the maps on the cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (buildings with trivial cylinders, gluing at the interfaces); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder,
*Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), §5 (long cylinders of small area).  The argument is ours.

* **`exists_end_chain`**: holomorphic half-cylinders which are covered by a neck of length `R_i → ∞` and by a second half-cylinder on which all loops are near those of trivial cylinders converge in the full weighted
  norm, measured from the beginning of the neck.
* `CylDiscs`: a trivial cylinder of a building with a global coordinate `K`, such that the discs at its two punctures are the coordinate discs.
* **`FamConv.exists_nearAt_cyl`**: if the trivial cylinder is an orbit cylinder and `q_i` converges to the building, then the loops of `q_i` on this component are near those of trivial cylinders, uniformly.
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

/-! ## 1. A neck followed by a half-cylinder -/

/-- Translation of the cylinder and a shift of the floor. -/
lemma NearAt.translate {N : ℕ} {γ : ℝ → RN N} {τ : ℝ} {κ : ℤ} {B ρ : ℝ} {f : ℝ × ℝ → Tgt N} {s R ϑ a : ℝ} (h : NearAt γ τ κ B ρ f (s - R)) :
    NearAt γ τ κ B ρ (fun p => tShift a (f (p.1 - R, p.2 - ϑ))) s := by
  have h1 : NearAt γ (-τ) (-κ) B ρ (fun p => tShift 0 (f (0 - p.1, 0 - p.2))) (R - s) := NearAt.reflect (by rwa [show (0 : ℝ) - (R - s) = s - R by ring])
  have h2 := h1.reflect (ϑ := ϑ) (a := a)
  rw [neg_neg, neg_neg] at h2
  have e : (fun p : ℝ × ℝ => tShift a (tShift 0 (f (0 - (R - p.1), 0 - (ϑ - p.2))))) = fun p => tShift a (f (p.1 - R, p.2 - ϑ)) := funext fun p => by
    rw [show (0 : ℝ) - (R - p.1) = p.1 - R by ring, show (0 : ℝ) - (ϑ - p.2) = p.2 - ϑ by ring]
    exact Prod.ext (by simp only [tShift, add_zero]) rfl
  rwa [e] at h2

section Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {N : ℕ}

/-- **A neck followed by a half-cylinder.**  The maps `F_i = (a_i, Φ ∘ u_i)` are holomorphic for `s > ℓ₀`.  For `r_i > 0` the loops of `F_i` are near those of trivial cylinders between a depth `S₁` and the end `R_i` of
the neck, and from there on `F_i` is, up to a translation and a shift, a map `w_i` all of whose loops for `s ≥ 0` are near those of trivial cylinders.  For `r_i = 0` the first property holds on the whole
half-cylinder.  If the `F_i` converge on bounded parts, with the constants `c₀`, `m₀` and the remainder `h₀`, they converge in the full weighted norm. -/
theorem exists_end_chain [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ) (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool)
    {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N} (hX : HalfEv d ev l) {ℓ₀ : ℝ} {a : ι → ℝ × ℝ → ℝ} {u : ι → ℝ × ℝ → Q} {r R ϑ A : ι → ℝ} {w : ι → ℝ × ℝ → Tgt N}
    {c₀ m₀ : ℝ} {h₀ : X} (hr : ∀ᶠ i in l, 0 ≤ r i) (hol : ∀ᶠ i in l, IsJCyl J (Ioi ℓ₀) (a i) (u i))
    (n1 : ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∃ S₁, 0 ≤ S₁ ∧ ∀ᶠ i in l, ∀ s, S₁ < s → (0 < r i → s < R i) →
      NearAt (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) B ρ (fun p => (a i p, Φ (u i p))) s)
    (n2 : ∃ B, 0 ≤ B ∧ ∀ ρ, 0 < ρ → ∀ᶠ i in l, 0 < r i → ∀ s, 0 ≤ s → NearAt (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) B ρ (w i) s)
    (hw : ∀ᶠ i in l, 0 < r i → 0 < R i ∧ ∀ p : ℝ × ℝ, 0 < p.1 → ((a i p, Φ (u i p)) : Tgt N) = tShift (A i) (w i (p.1 - R i, p.2 - ϑ i)))
    (loc : LocTendsto ev l (fun i p => ((a i p, Φ (u i p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c₀ m₀ p) h₀) :
    ∃ (c m : ι → ℝ) (h : ι → X), Tendsto c l (𝓝 c₀) ∧ Tendsto m l (𝓝 m₀) ∧ Tendsto h l (𝓝 h₀) ∧
      ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((a i p, Φ (u i p)) : Tgt N) = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c i) (m i) p + ev (h i) p := by
  obtain ⟨B₁, hB₁, k1⟩ := n1
  obtain ⟨B₂, hB₂, k2⟩ := n2
  obtain ⟨ρ, hρ, key⟩ := exists_end_of_holomorphic (J := J) hn hP hγ hΦ hemb himm hd h2 b (B₁ + B₂)
  obtain ⟨S₁, hS₁, k3⟩ := k1 ρ hρ
  refine key hX (S₀ := max S₁ ℓ₀) (a := a) (u := u) (w := fun i p => (a i p, Φ (u i p))) ?_ loc
  filter_upwards [hr, hol, k3, k2 ρ hρ, hw] with i h0 h1 h3 h4 h5
  refine ⟨NearCyl.of_nearAt (h1.mono fun s hs => ?_) fun s hs => ?_, fun p _ => rfl⟩
  · exact (le_max_right _ _).trans_lt (WithBot.coe_lt_coe.1 hs.1)
  · have hs1 : S₁ < s := (le_max_left _ _).trans_lt (WithBot.coe_lt_coe.1 hs.1)
    have hs0 : 0 < s := hS₁.trans_lt hs1
    by_cases h6 : 0 < r i → s < R i
    · exact (h3 s hs1 h6).mono (by linarith) le_rfl
    · obtain ⟨h7, h8⟩ := Classical.not_imp.1 h6
      have h9 := (h4 h7 (s - R i) (by linarith [not_lt.1 h8])).translate (ϑ := ϑ i) (a := A i)
      refine NearAt.congr (h9.mono (by linarith) le_rfl) fun t => ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs0)] with q hq using (h5 h7).2 q hq

end Chain

/-! ## 2. The trivial cylinder -/

section Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

variable (hB) in
/-- **A cylinder between two punctures with a global coordinate**: `K : ℝ × S¹ → S`, such that the discs of `𝔅` at the punctures `x` and `z₁` are `{s ≤ 0}` and `{s ≥ e₁}` in this coordinate, and no other disc meets the
cylinder. -/
structure CylDiscs (𝔅 : BuildingDisks B) (x z₁ : (NodedSurface.sigma Y).S) (K : ℝ × ℝ → (NodedSurface.sigma Y).S) (e : ℝ × ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ K
  per : ∀ s t, K (s, t + 1) = K (s, t)
  nonneg : 0 ≤ e.1
  low : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart x) p = K (-p)
  up : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart z₁) p = K (p + e)
  core : ∀ p : ℝ × ℝ, -2 < p.1 → p.1 < e.1 + 2 → K p ∉ deep 𝔅 hB 2
  floor : ∀ p, flo hB (K p) = flo hB x

lemma pts_subset_deep (𝔅 : BuildingDisks B) {s₀ : ℝ} {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) : x ∈ deep 𝔅 hB s₀ := by
  refine mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, 0, mem_closedBall_self (Real.exp_pos _).le, ?_⟩
  have h := 𝔅.isHolChart ((mem_pts_iff hB).1 hx)
  rw [← h.1.2.1]
  exact (𝔅.chart x).left_inv h.1.1

lemma frCov_ne_zero (z : (NodedSurface.sigma Y).S) : frCov B z ≠ 0 := by
  have := one_le_covOf (B := B) z
  unfold frCov
  split_ifs <;> omega

/-- A remainder which is independent of `s` vanishes. -/
lemma eq_zero_of_tail {w v : ℝ × ℝ → Tgt N} (hv : ∀ s s' t, v (s, t) = v (s', t)) (hw : ∀ p : ℝ × ℝ, 0 ≤ p.1 → w p = v p) (ht : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖w p‖ ≤ ε) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    w p = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hS, h1⟩ := ht ε hε
  have h2 : w p = w (S, p.2) := by rw [hw p hp, hw (S, p.2) hS]; exact hv p.1 S p.2
  rw [h2, zero_add]; exact h1 _ le_rfl

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- The map of the building number `i`, read on the surface before gluing, without the shifts of the floors. -/
def rd (C : FamConv 𝓕 L β v₀ l αs) (i : ι) : (NodedSurface.sigma Y).S → Tgt N :=
  𝓕.readMap (δ := δ) (hB := hB) L (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (C.a' i) (C.u' i)

/-- **The loops on a trivial cylinder with a free puncture**: if the component is an orbit cylinder of the limit, then all loops of `q_i` on the part from the first disc on are near those of trivial cylinders. -/
theorem exists_nearAt_cyl (C : FamConv 𝓕 L β v₀ l αs) {x : (NodedSurface.sigma Y).S} {z₁ : FreePunct B} {K : ℝ × ℝ → (NodedSurface.sigma Y).S} {e : ℝ × ℝ} (hK : CylDiscs hB 𝓕.𝔅 x z₁.1 K e)
    {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) {c m : ℝ} (hmap : ∀ p, mapOf δ 𝓕.𝔅 L hB v₀ (K p) = stdEnd (loopR γ₀) (frPer B z₁.1) (frCov B z₁.1) c m p) :
    ∃ B', 0 ≤ B' ∧ ∀ ρ, 0 < ρ → ∀ᶠ i in l, ∀ s, 0 ≤ s → NearAt (loopR γ₀) (frPer B z₁.1) (frCov B z₁.1) B' ρ (fun p => C.rd i (K p)) s := by
  have hper := loopR_per γ₀
  obtain ⟨B₁, hB₁, k1⟩ := exists_nearAt_core (endSystem δ hB) (N := N) (by norm_num) hγ hper (frPer B z₁.1) (frCov B z₁.1)
  obtain ⟨C₁, hC₁, k2⟩ := exists_fderiv_stdEnd hγ hper (frPer B z₁.1) (frCov B z₁.1)
  obtain ⟨D, hD, k3, k4⟩ := uniform_evP (C.hf_lim z₁)
  have hγ₁ : ContDiff ℝ ∞ (loopR (L.emb ∘ L.γ z₁.1)) := L.contDiff hB (PEnd.pt_mem (.inr (.inr z₁)))
  have hper₁ := loopR_per (L.emb ∘ L.γ z₁.1)
  -- the remainder of the limit at the free puncture is zero
  have hz : ∀ p : ℝ × ℝ, 0 ≤ p.1 → evP (freeH 𝓕.𝔅 L hB z₁ v₀) p = 0 ∧ stdEnd (loopR γ₀) (frPer B z₁.1) (frCov B z₁.1) c m (p + e) = frStd L z₁.1 ((ZSp.par v₀).2 z₁) p := by
    have h1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → evP (freeH 𝓕.𝔅 L hB z₁ v₀) p = stdEnd (loopR γ₀) (frPer B z₁.1) (frCov B z₁.1) c m (p + e) - frStd L z₁.1 ((ZSp.par v₀).2 z₁) p := fun p hp => by
      rw [← hmap, ← hK.up p hp, mapOf_free 𝓕.𝔅 L hB z₁ v₀ hp, add_sub_cancel_left]; rfl
    intro p hp
    have h2 : evP (freeH 𝓕.𝔅 L hB z₁ v₀) p = 0 := eq_zero_of_tail (v := fun p => stdEnd (loopR γ₀) (frPer B z₁.1) (frCov B z₁.1) c m (p + e) - frStd L z₁.1 ((ZSp.par v₀).2 z₁) p)
      (fun s s' t => Prod.ext (by simp only [stdEnd, frStd, Prod.fst_sub, Prod.fst_add]; ring) rfl) h1 (fun ε hε => tail_evP _ hε) hp
    exact ⟨h2, sub_eq_zero.1 ((h1 p hp).symm.trans h2)⟩
  refine ⟨B₁ + (C₁ + (1 + D)), by positivity, fun ρ hρ => ?_⟩
  have hcore := C.core_lim.eventually (k1 (η := 1) one_pos hK.smooth hK.per (s₁ := 0) (s₂ := e.1) (fun p hp hx => hK.core p (by linarith [hp.1]) (by linarith [hp.2]) (pts_subset_deep 𝓕.𝔅 hx)) (u₀ := C.core₀) (c := c) (m := m)
    (fun p hp => by rw [C.core₀_eq _ (hK.core p (by linarith [hp.1]) (by linarith [hp.2])), hmap]) ρ hρ)
  have hP2 : Tendsto (fun i => (C.P i).2 z₁) l (𝓝 ((ZSp.par v₀).2 z₁)) := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp C.P_lim) z₁
  have hstd := eventually_stdEnd hγ₁ hper₁ (frPer B z₁.1) (frCov_ne_zero (B := B) z₁.1) ((continuous_fst.tendsto _).comp hP2) ((continuous_snd.tendsto _).comp hP2) 1 (lt_min (half_pos hρ) one_pos)
  have hev := k4 (ρ / 2) 0 (half_pos hρ) fun p hp => by rw [(hz p hp).1, norm_zero]; positivity
  filter_upwards [hcore, C.core_eq, hstd, k3, hev, C.free] with i a1 a2 a3 a4 a5 a6 s hs
  rcases le_or_gt s e.1 with h1 | h1
  · -- the core of the cylinder
    refine (NearAt.congr (a1 s ⟨hs, h1⟩) fun t => ?_).mono (le_add_of_nonneg_right (by positivity)) le_rfl
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (show s ∈ Ioo (-2 : ℝ) (e.1 + 2) from ⟨by linarith, by linarith⟩))] with q hq
    exact (a2 _ (hK.core q hq.1 hq.2)).symm
  · -- the disc at the free puncture
    let f₀ := stdEnd (loopR (L.emb ∘ L.γ z₁.1)) (frPer B z₁.1) (frCov B z₁.1) ((ZSp.par v₀).2 z₁).1 ((ZSp.par v₀).2 z₁).2
    let f₁ := stdEnd (loopR (L.emb ∘ L.γ z₁.1)) (frPer B z₁.1) (frCov B z₁.1) ((C.P i).2 z₁).1 ((C.P i).2 z₁).2
    let W : ℝ × ℝ → Tgt N := fun q => -(f₀ q - f₁ q) + evP (C.hf i z₁) q
    have hW : ∀ q : ℝ × ℝ, 0 < q.1 → ‖W q‖ ≤ ρ ∧ DifferentiableAt ℝ W q ∧ ‖fderiv ℝ W q‖ ≤ 1 + D := fun q hq => by
      have b0 := a3 0 (by norm_num) q
      have b1 := a3 1 le_rfl q
      rw [norm_iteratedFDeriv_zero] at b0
      rw [norm_iteratedFDeriv_one] at b1
      obtain ⟨b2, b3, -⟩ := a4 q hq
      have b4 : DifferentiableAt ℝ (fun q => f₀ q - f₁ q) q := ((contDiff_stdEnd hγ₁ _ _ _ _).sub (contDiff_stdEnd hγ₁ _ _ _ _)).differentiable (by simp) q
      refine ⟨(norm_add_le _ _).trans ?_, b4.neg.add b2, ?_⟩
      · rw [norm_neg]
        exact (add_le_add (b0.trans (min_le_left _ _)) (a5 q hq.le)).trans_eq (add_halves ρ)
      · have b5 : fderiv ℝ W q = _ := (b4.hasFDerivAt.neg.add b2.hasFDerivAt).fderiv
        rw [b5]
        refine (norm_add_le _ _).trans (add_le_add ?_ b3)
        rw [norm_neg]; exact b1.trans (min_le_right _ _)
    have h3 : ∀ t, 0 < (((s, t) : ℝ × ℝ) - e).1 := fun t => by change 0 < s - e.1; linarith
    refine (nearAt_of_remainder (c := c) (m := m) (w := fun p => W (p - e)) hγ k2 (fun t => ?_) (fun t => (hW _ (h3 t)).1) fun t => ?_).mono (le_add_of_nonneg_left hB₁) le_rfl
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h1)] with q hq
      have h4 : 0 ≤ (q - e).1 := by change 0 ≤ q.1 - e.1; linarith
      have h5 : K q = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₁.1) (q - e) := by rw [hK.up _ h4, sub_add_cancel]
      rw [h5]
      refine (a6 z₁ (q - e) h4).trans ?_
      have h6 := (hz (q - e) h4).2
      rw [sub_add_cancel] at h6
      rw [h6]
      change f₁ (q - e) + evP (C.hf i z₁) (q - e) = f₀ (q - e) + (-(f₀ (q - e) - f₁ (q - e)) + evP (C.hf i z₁) (q - e))
      abel
    · obtain ⟨-, b1, b2⟩ := hW _ (h3 t)
      constructor
      · exact DifferentiableAt.comp (g := W) (s, t) b1 (differentiableAt_id.sub_const _)
      · have b3 : (fun p : ℝ × ℝ => W (p - e)) = fun p => W (p + -e) := funext fun p => by rw [sub_eq_add_neg]
        rw [b3, fderiv_comp_add_right, ← sub_eq_add_neg]; exact b2

end FamConv

end Cyl

end SFT
