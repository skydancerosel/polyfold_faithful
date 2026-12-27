import SFT.Building.InterleaveCylCore
import SFT.Building.InterleaveStrandPart
import SFT.Perturbation.PieceLimitsSurface

/-!
# Interleaving: the maps on the trivial cylinders of a chain

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3.

* `IsCylStep.exists_coord`: the coordinate `K` of a step of a chain is a global holomorphic coordinate of the cylinder, up to a translation.
* `SmallTails`: remainders on half-cylinders or long necks which tend to `0` far from the ends; `smallTails_neck`, `smallTails_end`: the glued remainder of a neck, and a convergent family at a free puncture.
* **`FamConv.cylReads_of_strand`**: if maps have the form `(± T s + c_i, γ(± k t + m_i)) + G_i` along a chain, with small tails, then on every cylinder of the chain they converge to the map of the limit in the sense of `CylReads`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-! ## 1. Small tails -/

section Half

variable {N : ℕ} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (N δ h0 hmono l) in
/-- The functions `G_i`, for `s < R_i`, tend to `0` on every part `[L_i, L_i + M]` with `L_i → ∞` and `R_i - L_i → ∞`, in the weighted space of the half-cylinder which begins at `L_i`. -/
def SmallTails (R : ι → WithTop ℝ) (G : ι → ℝ × ℝ → Tgt N) : Prop :=
  ∀ L : ι → ℝ × ℝ, Tendsto (fun i => (L i).1) l atTop → (∀ M : ℝ, ∀ᶠ i in l, (((L i).1 + M : ℝ) : WithTop ℝ) < R i) →
    ∀ M : ℝ, ∃ h : ι → (posSc N δ h0 hmono) 0, Tendsto h l (𝓝 0) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ M → halfP (h i) (upP p) = G i (L i + p)

/-- The glued remainder of a long neck. -/
theorem smallTails_neck (hβ : IsCutoff β) {hx hy : ι → (posSc N δ h0 hmono) 0} {hx₀ hy₀ : (posSc N δ h0 hmono) 0} (tx : Tendsto hx l (𝓝 hx₀)) (ty : Tendsto hy l (𝓝 hy₀)) (R ϑ : ι → ℝ) :
    SmallTails N l δ h0 hmono (fun i => (R i : WithTop ℝ)) fun i => glRem β (R i) (ϑ i) (hx i) (hy i) := fun L hL hR M => by
  have h1 : Tendsto (fun i => R i - (L i).1) l atTop := tendsto_atTop.2 fun b => (hR b).mono fun i h => by
    have := WithTop.coe_lt_coe.1 h; linarith
  obtain ⟨g, h2, h3⟩ := exists_subneck_tail hβ tx ty (R := R) (L := fun i => (L i).1) (ℓ := fun i => R i - (L i).1) ϑ (fun i => (L i).2) (hL.eventually_ge_atTop 0) (.of_forall fun i => by linarith) h1 hL
  refine ⟨g, h2, ?_⟩
  filter_upwards [h3, h1.eventually_ge_atTop (2 * (M + 1))] with i h4 h5 p hp hp'
  rw [h4 p hp, splitCut_one hβ (by linarith), one_smul]; rfl

/-- A convergent family at a free puncture. -/
theorem smallTails_end (hβ : IsCutoff β) {h : ι → (posSc N δ h0 hmono) 0} {h₀ : (posSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    SmallTails N l δ h0 hmono (fun _ => ⊤) fun i p => halfP (h i) (upP p) := fun L hL _ M => by
  obtain ⟨g, h2, h3⟩ := smallTails_neck (hx := h) (hy := fun _ => 0) (ϑ := fun _ => 0) (R := fun i => 4 * (L i).1) hβ hh tendsto_const_nhds L hL (fun M => by
    filter_upwards [hL.eventually_ge_atTop (|M| + 1)] with i hi
    exact WithTop.coe_lt_coe.2 (by linarith [le_abs_self M, abs_nonneg M])) M
  refine ⟨g, h2, ?_⟩
  filter_upwards [h3, hL.eventually_ge_atTop (|M| + 1)] with i h4 h5 p hp hp'
  rw [h4 p hp hp', glRem_zero hβ]
  change (L i).1 + p.1 ≤ 4 * (L i).1 / 2 - 1
  linarith [le_abs_self M]

end Half

/-! ## 2. The coordinate of a step -/

/-- **Two coordinates of a cylinder** in which a map has the form `(τ s + c, γ(κ t + m))` and which agree up to a translation near one end agree up to this translation. -/
theorem eq_polar_of_std {N : ℕ} {X : NodedSurface} {x x' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord x x' φ φ') {K : ℝ × ℝ → X.S} (hK : Continuous K) (hKm : ∀ q, K q ∈ connectedComponent x ∧ K q ≠ x ∧ K q ≠ x')
    {f : X.S → Tgt N} {γ₀ : S1 → RN N} (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} (hτ : τ ≠ 0) (hκ : κ ≠ 0) (h1 : ∃ c m, ∀ q, f (K q) = stdEnd (loopR γ₀) τ κ c m q) (h2 : ∃ c m, ∀ r, f (X.polar φ r) = stdEnd (loopR γ₀) τ κ c m r)
    {e d : ℝ × ℝ} (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → K (p + e) = X.polar φ (p + d)) (q : ℝ × ℝ) : K q = X.polar φ (q + (d - e)) := by
  obtain ⟨c, m, h1⟩ := h1
  obtain ⟨c', m', h2⟩ := h2
  have hs : ∀ q, K q ∈ φ.source := fun q => hc.source ▸ ⟨(hKm q).1, (hKm q).2.2⟩
  have hn : ∀ q, φ (K q) ≠ 0 := fun q h0 => (hKm q).2.1 (φ.injOn (hs q) hc.pos.1 (h0.trans hc.pos.2.1.symm))
  have hint : ∀ a b : ℝ, loopR γ₀ a = loopR γ₀ b → ∃ j : ℤ, a - b = j := fun a b h => by
    have h3 : ((a - b : ℝ) : S1) = 0 := by rw [AddCircle.coe_sub, hinj h, sub_self]
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h3
    exact ⟨j, by rw [← hj]; simp⟩
  -- the constants
  have h3 := (h1 (0 + e)).symm.trans ((congrArg f (h 0 le_rfl)).trans (h2 (0 + d)))
  rw [zero_add, zero_add] at h3
  have hc1 : τ * e.1 + c = τ * d.1 + c' := congrArg Prod.fst h3
  obtain ⟨j₀, hj₀⟩ := hint _ _ (congrArg Prod.snd h3)
  let g : ℝ × ℝ → ℂ := fun q => φ (K q) * expPolar (-(q + (d - e)))
  have hg : Continuous g := (continuous_iff_continuousAt.2 fun q => (φ.continuousAt (hs q)).comp hK.continuousAt).mul (p1wi_contDiff_expPolar.continuous.comp (continuous_id.add continuous_const).neg)
  have key : ∀ q, g q ^ κ = 1 := fun q => by
    obtain ⟨r, hr, -⟩ := GWMemoir.exists_expPolar_eq (hn q)
    have h4 : K q = X.polar φ r := by rw [polar, hr]; exact (φ.left_inv (hs q)).symm
    have h5 := (h1 q).symm.trans ((congrArg f h4).trans (h2 r))
    have h6 : τ * q.1 + c = τ * r.1 + c' := congrArg Prod.fst h5
    obtain ⟨j, hj⟩ := hint _ _ (congrArg Prod.snd h5)
    have h7 : r.1 = q.1 + (d.1 - e.1) := mul_left_cancel₀ hτ (by linarith)
    have h8 : κ * (r.2 - (q.2 + (d.2 - e.2))) = ((j₀ - j : ℤ) : ℝ) := by push_cast; linarith
    have h9 : g q = expPolar (0, r.2 - (q.2 + (d.2 - e.2))) := by
      change φ (K q) * _ = _
      rw [← hr, ← expPolar_add_eq]
      exact congrArg expPolar (Prod.ext (by change r.1 + -(q.1 + (d.1 - e.1)) = 0; linarith) (by change r.2 + -(q.2 + (d.2 - e.2)) = _; ring))
    rw [h9, expPolar, ← Complex.exp_int_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨-(j₀ - j), ?_⟩
    have h10 : (κ : ℂ) * ((r.2 - (q.2 + (d.2 - e.2)) : ℝ) : ℂ) = ((j₀ - j : ℤ) : ℂ) := by exact_mod_cast h8
    push_cast at h10 ⊢
    linear_combination (-2 * Real.pi * Complex.I) * h10
  have hone : ∀ q, g q = 1 := fun q => by
    have hfin : {w : ℂ | w ^ κ.natAbs = 1}.Finite := by
      have h4 : 0 < κ.natAbs := Int.natAbs_pos.2 hκ
      refine (Polynomial.nthRootsFinset κ.natAbs (1 : ℂ)).finite_toSet.subset fun w hw => ?_
      exact (Polynomial.mem_nthRootsFinset h4 _).2 hw
    have h4 : ∀ q, g q ∈ {w : ℂ | w ^ κ.natAbs = 1} := fun q => by
      have h5 := key q
      rcases Int.natAbs_eq κ with h6 | h6
      · rw [h6, zpow_natCast] at h5; exact h5
      · rw [h6, zpow_neg, zpow_natCast, inv_eq_one] at h5; exact h5
    have h5 : g q = g (0 + e) := by
      refine (hfin.countable.isTotallyDisconnected (range g) (range_subset_iff.2 h4) (isPreconnected_range hg)) ⟨q, rfl⟩ ⟨_, rfl⟩
    rw [h5]
    change φ (K (0 + e)) * _ = 1
    rw [h 0 le_rfl, polar, φ.right_inv (by rw [hc.target]; exact mem_univ _), ← expPolar_add_eq]
    rw [show (0 : ℝ × ℝ) + d + -(0 + e + (d - e)) = 0 by abel, expPolar_zero]
  have h4 := hone q
  have h5 : φ (K q) = expPolar (q + (d - e)) := by
    have h6 : expPolar (q + (d - e)) * expPolar (-(q + (d - e))) = 1 := by rw [← expPolar_add_eq, add_neg_cancel, expPolar_zero]
    exact mul_right_cancel₀ (expPolar_ne_zero _) (h4.trans h6.symm)
  rw [polar, ← h5]; exact (φ.left_inv (hs q)).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

section Step

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q} {σ : Step B}

/-- The two ends of the cylinder of a step lie on one component, which contains the cylinder. -/
theorem IsCylStep.mem_component (h : IsCylStep 𝔅 L v₀ d P γ σ) : σ.p ∈ connectedComponent (dst d σ.z) ∧ ∀ q, σ.K q ∈ connectedComponent (dst d σ.z) := by
  have key : ∀ {y : (NodedSurface.sigma Y).S}, y ∈ (endSystem δ hB).pts → (NodedSurface.sigma Y).polar (𝔅.chart y) 0 ∈ connectedComponent y := fun {y} hy => by
    have hc := 𝔅.isHolChart ((mem_pts_iff hB).1 hy)
    refine (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart y).continuousOn_symm.mono hc.2)).subset_connectedComponent ⟨0, mem_closedBall_self zero_le_one, ?_⟩) ⟨_, expPolar_mem_ball le_rfl, rfl⟩
    rw [← hc.1.2.1]; exact (𝔅.chart y).left_inv hc.1.1
  have hx : dst d σ.z ∈ (endSystem δ hB).pts := src_not d σ.z ▸ src_mem_pts (!d) σ.z
  have h1 := key hx
  rw [h.discs.low 0 le_rfl] at h1
  have h2 : ∀ q, σ.K q ∈ connectedComponent (dst d σ.z) := fun q => by
    rw [connectedComponent_eq h1]
    exact (isPreconnected_range h.discs.smooth.continuous).subset_connectedComponent ⟨_, rfl⟩ ⟨q, rfl⟩
  refine ⟨?_, h2⟩
  have h3 := key h.mem
  rw [h.discs.up 0 le_rfl] at h3
  rw [connectedComponent_eq (h2 _), ← connectedComponent_eq h3]; exact mem_connectedComponent

/-- The cylinder of a step is a trivial cylinder with the two ends of the step. -/
theorem IsCylStep.cylDir (h : IsCylStep 𝔅 L v₀ d P γ σ) (ht : B.IsTrivialCyl (dst d σ.z)) : CylDir B d (dst d σ.z) σ.p := by
  have hne : σ.p ≠ dst d σ.z := fun he => by
    obtain ⟨c, m, hm⟩ := h.map
    have h1 := h.discs.low (1, 0) zero_le_one
    rw [← he, h.discs.up (1, 0) zero_le_one] at h1
    have h2 := congrArg Prod.fst ((hm _).symm.trans ((congrArg _ h1).trans (hm _)))
    have h3 : sgn d * P.1.T ≠ 0 := mul_ne_zero (by cases d <;> simp [sgn]) P.1.T_pos.ne'
    have h4 : (1 : ℝ) + σ.e.1 = -1 := mul_left_cancel₀ h3 (add_right_cancel h2)
    linarith [h.discs.nonneg]
  have hm := h.mem_component.1
  cases d
  · obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_left hB (.inr ⟨_, σ.z.2⟩) ht
    have h1 := pts_of_cylPair hB hp h.mem (by rw [connectedComponent_eq hp.2.2.1]; exact hm)
    rw [h1.resolve_right hne]; exact hp
  · obtain ⟨p, hp⟩ := BuildingData.exists_cylPair_right hB (.inr ⟨_, σ.z.2⟩) ht
    have h1 := pts_of_cylPair hB hp h.mem hm
    rw [h1.resolve_left hne]; exact hp

/-- **The coordinate of a step** is a global coordinate of the cylinder, up to a translation. -/
theorem IsCylStep.exists_coord (hv : IsCenter 𝔅 L v₀) (hγ : γ ∈ P.1.reps) (h : IsCylStep 𝔅 L v₀ d P γ σ) (hp : CylDir B d (dst d σ.z) σ.p) (hd : DiscsDir 𝔅 d (dst d σ.z) σ.p) :
    ∃ φ φ' d₀, (NodedSurface.sigma Y).IsCylCoord σ.p (dst d σ.z) φ φ' ∧ ∀ q, σ.K q = (NodedSurface.sigma Y).polar φ (q + d₀) := by
  have hP := h.orbit
  obtain ⟨θ, hθ⟩ := exists_rot L hP hγ
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have hτ : sgn d * P.1.T ≠ 0 := mul_ne_zero (by cases d <;> simp [sgn]) P.1.T_pos.ne'
  have hκ : sgnK d P.1.k ≠ 0 := by
    have h1 : ((P.1.k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.1.k_pos.ne'
    cases d
    · exact neg_ne_zero.2 h1
    · exact h1
  have key : ∀ {ε : ℤ} {f : ℝ × ℝ → (NodedSurface.sigma Y).S}, (∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ (f p) = stdEnd (loopR (L.emb ∘ L.γ σ.z.1.1)) (ε * perOf B σ.z.1.1) (ε * (covOf B σ.z.1.1 : ℤ)) c m p) →
      ((ε : ℝ) = sgn d) → (ε * (P.1.k : ℤ) = sgnK d P.1.k) → ∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ (f p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p := fun {ε f} ⟨c, m, h⟩ e1 e2 =>
    ⟨c, m + θ, fun p => by rw [h p, stdEnd_rot hθ, e1, perOf_of hP, covOf_of hP, e2]⟩
  -- the conclusion from a coordinate in which the map has the standard form
  have fin : ∀ {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {d₁ : ℝ × ℝ}, (NodedSurface.sigma Y).IsCylCoord σ.p (dst d σ.z) φ φ' → σ.p ∈ B.punct → dst d σ.z ∈ B.punct →
      (∃ c m, ∀ p, mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar φ p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p) →
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart σ.p) p = (NodedSurface.sigma Y).polar φ (p + d₁)) →
      ∃ φ φ' d₀, (NodedSurface.sigma Y).IsCylCoord σ.p (dst d σ.z) φ φ' ∧ ∀ q, σ.K q = (NodedSurface.sigma Y).polar φ (q + d₀) := fun {φ φ' d₁} hc h1 h2 h3 h4 =>
    ⟨φ, φ', d₁ - σ.e, hc, eq_polar_of_std hc h.discs.smooth.continuous (fun q => ⟨connectedComponent_eq h.mem_component.1 ▸ h.mem_component.2 q, fun h5 => h.notMem_punct q (h5 ▸ h1), fun h5 => h.notMem_punct q (h5 ▸ h2)⟩)
      hinj hτ hκ h.map h3 fun p hp => (h.discs.up p hp).symm.trans (h4 p hp)⟩
  cases d
  · have hp : B.IsCylPair σ.p σ.z.1.1 := hp
    obtain ⟨φ, φ', hc, ⟨P', hP', γ', hγ', c, hf⟩, d₁, d₂, hdd⟩ : IsOrbitCylDiscs 𝔅 σ.z.1.1 σ.p := hd
    obtain rfl : P = P' := Option.some_injective _ (hP.symm.trans hP')
    have hon : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent σ.z.1.1 → y = σ.z.1.1 ∨ y = σ.p := fun y hy hy' =>
      (pts_of_cylPair hB hp hy (by rw [connectedComponent_eq hp.2.2.1]; exact hy')).symm
    refine fin hc.symm (.inr hp.1) (.inl hp.2.1) (key (ε := -1) ?_ (by simp [sgn]) (by simp [sgnK])) hdd.up
    refine exists_mapOf_cyl hv hP hγ' (c := c) (d := 0) (fun r => FamConv.cylCoord_notMem hon (.inl hc) _) fun r => ?_
    have h := hf (-r)
    rw [← hc.polar_neg] at h
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Prod.fst_zero, Prod.snd_zero, sub_zero]; exact h
  · have hp : B.IsCylPair σ.z.1.2 σ.p := hp
    obtain ⟨φ, φ', hc, ⟨P', hP', γ', hγ', c, hf⟩, d₁, d₂, hdd⟩ : IsOrbitCylDiscs 𝔅 σ.p σ.z.1.2 := hd
    obtain rfl : P = P' := Option.some_injective _ (h.orbit_p.symm.trans hP')
    have hon : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent σ.z.1.2 → y = σ.z.1.2 ∨ y = σ.p := fun y hy hy' => pts_of_cylPair hB hp hy hy'
    refine fin hc (.inl hp.2.1) (.inr hp.1) (key (ε := 1) ?_ (by simp [sgn]) (by simp [sgnK])) hdd.low
    refine exists_mapOf_cyl hv hP hγ' (c := c) (d := 0) (fun r => FamConv.cylCoord_notMem hon (.inr hc) _) fun r => ?_
    simp only [Int.cast_one, one_mul, Prod.fst_zero, Prod.snd_zero, sub_zero]; exact hf r

end Step

/-! ## 3. The reading on the cylinders of a chain -/

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- **The maps on the cylinders of a chain.** The maps have the form `(± T s + c_i, γ(± k t + m_i)) + G_i` along the chain, with small tails, and the necks of the chain up to the cylinder of `σ` are glued. Then on this cylinder they converge to the map of `v₀`. -/
theorem cylReads_of_strand (C : FamConv 𝓕 L β v₀ l αs) (hv : IsCenter 𝓕.𝔅 L v₀) (hO : ∀ q p, B.IsCylPair q p → IsOrbitCylDiscs 𝓕.𝔅 p q) (hγ : γ ∈ P.1.reps) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i)
    {w₁ : List (Step B)} {σ : Step B} {w₂ : List (Step B)} {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x (w₁ ++ σ :: w₂) y) (ht : B.IsTrivialCyl (dst d σ.z))
    {c : ℝ × ℝ} (hc : AtEnd 𝓕.𝔅 L v₀ d P γ x c) {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 c)) {R : ι → WithTop ℝ} {G : ι → ℝ × ℝ → Tgt N} (hG : SmallTails N l (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _) R G)
    (hR : ∀ M : ℝ, ∀ᶠ i in l, (((C.tot i w₁).1 + C.len σ.z i + M : ℝ) : WithTop ℝ) < R i)
    {a : ∀ i, (C.srf i).S → ℝ} {u : ∀ i, (C.srf i).S → Q} (hf : ∀ᶠ i in l, C.StrandForm d P γ (w₁ ++ σ :: w₂) x i (a i) (u i) (R i) (ci i) (G i)) :
    CylReads δ N B l (fun i => C.rdH i (C.r i) (a i) (u i)) (mapOf δ 𝓕.𝔅 L hB v₀) σ.p (dst d σ.z) := by
  classical
  obtain ⟨m₁, hw₁, hw₂⟩ := hw.split
  obtain ⟨-, hσ, -⟩ := hw₂
  have hp := hσ.cylDir ht
  obtain ⟨φ, φ', d₀, hφ, hK⟩ := hσ.exists_coord hv hγ hp (by cases d; exacts [hO _ _ hp, hO _ _ hp])
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  set τ : ℝ := sgn d * P.1.T with hτ
  set κ : ℤ := sgnK d P.1.k with hκ
  -- the map of the limit on the cylinder
  have hmap : ∀ q, mapOf δ 𝓕.𝔅 L hB v₀ (σ.K q) = stdEnd (loopR (L.emb ∘ γ.1)) τ κ (cst v₀ (!d) σ.z).1 (cst v₀ (!d) σ.z).2 q := by
    obtain ⟨c, m, hm⟩ := hσ.map
    have h1 : AtEnd 𝓕.𝔅 L v₀ (!d) P γ (src (!d) σ.z) (c, m) := isAsym_std _ _ fun p hp => by
      have h2 : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src (!d) σ.z)) p = σ.K (-p) := by rw [src_not]; exact hσ.discs.low p hp
      change mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src (!d) σ.z)) p) = _
      rw [h2, hm, IsCylStep.sgn_not, sgnK_not, neg_mul]
      have h3 := stdEnd_sub (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c m p 0
      rw [zero_sub] at h3
      rw [h3]; simp
    obtain ⟨e1, j, e2⟩ := IsAsym.unique hinj h1 (atEnd_src (𝔅 := 𝓕.𝔅) (v₀ := v₀) (!d) σ.z hσ.orbit (hL _ hσ.orbit))
    simp only at e1 e2
    intro q
    rw [hm, e1, e2, stdEnd_int]
  have hstd : ∀ c m r, stdEnd (loopR (L.emb ∘ γ.1)) τ κ c m (r - d₀) = stdEnd (loopR (L.emb ∘ γ.1)) τ κ (c - τ * d₀.1) (m - κ * d₀.2) r := fun c m r =>
    Prod.ext (by simp only [stdEnd, Prod.fst_sub]; ring) (by simp only [stdEnd, Prod.snd_sub]; congr 1; ring)
  have hKr : ∀ r, (NodedSurface.sigma Y).polar φ r = σ.K (r - d₀) := fun r => by rw [hK, sub_add_cancel]
  refine ⟨φ, φ', hφ, some P, L.emb ∘ γ.1, τ, κ, ((cst v₀ (!d) σ.z).1 - τ * d₀.1, (cst v₀ (!d) σ.z).2 - κ * d₀.2), hσ.orbit_p, ?_, fun r => by rw [hKr, hmap, hstd], fun S₀ hS => ?_⟩
  · exact (L.smooth.comp γ.2.smooth).contDiff
  obtain ⟨ci', h1, h2⟩ := C.exists_strand_step hL hw hc hci (S₀ + |d₀.1|)
  have t := fun d => ((continuous_cstW d P.1.k).tendsto _).comp (C.parI_lim σ.z)
  have h3 := h1.add ((t (!d)).sub (t d))
  rw [← cst_eq v₀ _ σ.z hσ.orbit, ← cst_eq v₀ _ σ.z hσ.orbit, add_sub_cancel] at h3
  have hlen : ∀ b : ℝ, ∀ᶠ i in l, b < C.len σ.z i := fun b => (hpos.and (C.eventually_len σ.z b)).mono fun i hi => hi.2 (hi.1 _)
  have hunb : ∀ᶠ i in l, C.Unbroken i (w₁ ++ [σ]) := hpos.mono fun i hi τ _ => hi _
  have htot : ∀ᶠ i in l, 0 ≤ (C.tot i w₁).1 := (h2.and hunb).mono fun i hi => (hi.1 hi.2).1
  obtain ⟨g, g1, g2⟩ := hG (fun i => C.tot i w₁ + (C.len σ.z i, C.twi σ.z i) - d₀ - (S₀ + 1, 0)) (tendsto_atTop.2 fun b => by
      filter_upwards [htot, hlen (b + d₀.1 + S₀ + 1)] with i h4 h5
      change b ≤ (C.tot i w₁).1 + C.len σ.z i - d₀.1 - (S₀ + 1); linarith) (fun M => by
      filter_upwards [hR (M - d₀.1 - (S₀ + 1))] with i h4
      refine lt_of_eq_of_lt (congrArg _ ?_) h4
      change (C.tot i w₁).1 + C.len σ.z i - d₀.1 - (S₀ + 1) + M = _; ring) (2 * S₀ + 1)
  refine ⟨fun i => ((ci' i).1 + ((cstW (!d) P.1.k ((C.P i).1 σ.z)).1 - (cstW d P.1.k ((C.P i).1 σ.z)).1) - τ * d₀.1, (ci' i).2 + ((cstW (!d) P.1.k ((C.P i).1 σ.z)).2 - (cstW d P.1.k ((C.P i).1 σ.z)).2) - κ * d₀.2), g,
    ((((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)).tendsto _).comp h3 :), g1, ?_⟩
  filter_upwards [h2, hunb, hf, g2, hlen (S₀ + |d₀.1|), hR (S₀ + |d₀.1|)] with i k1 k2 k3 k4 k5 k6 r hr
  have h5 := abs_le.1 hr
  have h6 := neg_abs_le d₀.1
  have h7 := le_abs_self d₀.1
  have h8 := ((k1 k2).2 (a i) (u i) (R i) (G i) k3).2 (r - d₀) (by change -C.len σ.z i < r.1 - d₀.1; linarith) (by change r.1 - d₀.1 ≤ _; linarith [hσ.discs.nonneg])
    (lt_of_le_of_lt (WithTop.coe_le_coe.2 (by change (C.tot i w₁).1 + (C.len σ.z i + (r.1 - d₀.1)) ≤ _; linarith)) k6)
  rw [C.rdB_eq (hσ.discs.floor _), hstd] at h8
  rw [hKr, h8, k4 (r + (S₀ + 1, 0)) (by change 0 ≤ r.1 + (S₀ + 1); linarith) (by change r.1 + (S₀ + 1) ≤ _; linarith)]
  congr 2
  abel

end FamConv

end SFT
