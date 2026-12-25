import SFT.Building.MapEndTriv
import SFT.Building.NeckLinFill
import SFT.Filler.OrbitNeckFrame
import SFT.Filler.NodeNeckFrame

/-!
# The necks of a map: trivializations and filled operators at orbits and nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.21, Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*,
§4.4 and §4.5.

* `exists_smoothPair`: functions which are of all classes at the two ends represent, for large `s`, a smooth element of the space of the neck.
* **`exists_neckTriv`**: for a map `(a, u)` which is asymptotic at the two ends of a neck to the cylinders over `q^x`, `q^y` in a chart `κ` of `Q`, there are a smooth `h₀`, the map in the chart up to
  the cylinder, and a trivialization `NeckTriv` of the bundle with `V = q + h₀`.
* **`exists_orbitNeck`**: at an orbit, between a positive and a negative end, for all admissible weights below `2π`, the filled operators `linFill` at `h₀` have the properties `NeckOpFamily`.
* **`exists_nodeNeck`**: the same at a node, for all weights below `2π`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler
open SFT.Orbit (CRData)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Smooth elements of the space of a neck -/

section Smooth

variable {ι : Type} [Fintype ι] {δ : ℕ → ℝ}

/-- **Functions of all classes at the two ends represent a smooth element**, for large `s`. -/
theorem exists_smoothPair {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {G : Bool → ℝ × ℝ → Orbit.Tgt ι} {s₁ : ℝ} (hs : ∀ b (p : ℝ × ℝ), s₁ ≤ p.1 → ContDiffAt ℝ ∞ (G b) p)
    (hp : ∀ b s t, s₁ ≤ s → G b (s, t + 1) = G b (s, t)) (hc : ∀ b k m, P1WiEnd k (δ m) (G b)) :
    ∃ h₀ : (pairSc ℓ δ h0 hmono (Option ι)) 0, (∀ m, h₀ ∈ range ((pairSc ℓ δ h0 hmono (Option ι)).toBase m)) ∧
      ∃ f₀, IsRep (show 2 ≤ ℓ + 0 from hℓ) h₀ f₀ ∧ ∀ b (y : ℝ × ℝ), s₁ + 2 ≤ y.1 → f₀ b y = G b y := by
  set f : Bool → ℝ × ℝ → Orbit.Tgt ι := fun b p => Real.smoothTransition (p.1 - (s₁ + 1)) • G b p with hf
  have z0 : ∀ b (p : ℝ × ℝ), p.1 ≤ s₁ + 1 → f b p = 0 := fun b p hp => by
    rw [hf]; beta_reduce; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have z1 : ∀ b (p : ℝ × ℝ), s₁ + 2 ≤ p.1 → f b p = G b p := fun b p hp => by
    rw [hf]; beta_reduce; rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hper : ∀ b s t, f b (s, t + 1) = f b (s, t) := fun b s t => by
    rcases le_total s₁ s with h | h
    · simp only [hf, hp b s t h]
    · rw [z0 b _ (by change s ≤ _; linarith), z0 b _ (by change s ≤ _; linarith)]
  have hsm : ∀ b, ContDiff ℝ ∞ (f b) := fun b => contDiff_iff_contDiffAt.2 fun p => by
    rcases le_or_gt s₁ p.1 with h | h
    · exact ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt).smul (hs b p h)
    · refine (contDiffAt_const (c := (0 : Orbit.Tgt ι))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact z0 b q (by linarith [show q.1 < s₁ from hq])
  have hC : ∀ b k m, CylClass k (δ m) (f b) := fun b k m => CylClass.of_end (hper b) (z0 b) (sobInvAt_of_smooth k (hsm b)) ((hc b k m).congr fun p hp => (z1 b p hp).symm)
  have hx : ∀ m, ∃ x : (pairSc ℓ δ h0 hmono (Option ι)) m, IsRep (show 2 ≤ ℓ + m by omega) x f := fun m => by
    have h1 : UniCyl (ℓ + m) (δ m) fun i : Unit × Bool => f i.2 := uniCyl_bool (F := fun _ : Unit => f) (hC false _ m).uni (hC true _ m).uni
    obtain ⟨C, h2⟩ := exists_isRep (h0 := h0) (hmono := hmono) (show 2 ≤ ℓ + m by omega) h1
    exact ⟨_, (h2 ()).choose_spec.1⟩
  choose x hx using hx
  refine ⟨x 0, fun m => ⟨x m, ?_⟩, f, hx 0, z1⟩
  exact (isRep_toBase hℓ (hx m)).unique (hx 0) fun _ _ _ => rfl

end Smooth

/-! ## 2. The trivialization of a neck -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {W : EndSystem X}
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

section Triv

variable {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Dx Dy : CRData P ι} {A c : Bool → ℝ} {q : Bool → ℝ → Q}

/-- **The trivialization of the bundle at the two ends of a neck**, from a chart `κ` of `Q` which contains both loops. The data `J` of the neck are `J̃` in the chart, and the loops of the neck are
the limit loops, at the second end in the opposite direction. -/
theorem exists_neckTriv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (h1 : ∀ b, CylEndAt W J.Jtilde a u (𝓔.x b) (𝓔.φ b) (A b) (c b) (q b))
    {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) (hq : ∀ b t, q b t ∈ κ.source)
    (hx : ∀ t, ∀ᶠ q' in 𝓝 (q true t), IsChartJ J κ (fun z => Dx.J (0, z)) q') (hy : ∀ t, ∀ᶠ q' in 𝓝 (q false t), IsChartJ J κ (fun z => Dy.J (0, z)) q')
    (lx : ∀ t, κ (q true t) = Dx.q (0, t)) (ly : ∀ t, κ (q false t) = Dy.q (0, -t)) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι),
      𝒯.J₀ true = (fun z => Dx.J (0, z)) ∧ 𝒯.J₀ false = (fun z => Dy.J (0, z)) ∧ (∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) ∧
        IsRep (show 2 ≤ ℓ + 1 + 0 by omega) h₀ f₀ ∧ (∀ b y, 𝒯.V b y = neckEndVal Dx Dy f₀ b y) ∧
          ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 → u (X.polar (𝓔.φ b) y) ∈ κ.source ∧ 𝒯.V b y = (a (X.polar (𝓔.φ b) y) - (A b * y.1 + c b), κ (u (X.polar (𝓔.φ b) y))) := by
  let J₀ : Bool → (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι := fun b => if b then fun z => Dx.J (0, z) else fun z => Dy.J (0, z)
  have hJ₀ : ∀ b, ContDiff ℝ ∞ (J₀ b) := fun b => by
    cases b
    · exact Dy.smooth_J.comp (contDiff_const.prodMk contDiff_id)
    · exact Dx.smooth_J.comp (contDiff_const.prodMk contDiff_id)
  have hJ : ∀ b t, ∀ᶠ q' in 𝓝 (q b t), IsChartJ J κ (J₀ b) q' := fun b t => by cases b; exacts [hy t, hx t]
  have H := fun b => (h1 b).exists_endTriv 𝒜 h (𝓔.disk b) hκ (hJ₀ b) (hq b) (hJ b)
  choose s₁ hs₁ hU T using H
  set s := max (s₁ true) (s₁ false) with hs
  have hsb : ∀ b, s₁ b ≤ s := fun b => by cases b; exacts [le_max_right _ _, le_max_left _ _]
  have hs0 : 0 ≤ s := (hs₁ true).trans (hsb true)
  have hu : ∀ b, ∀ᶠ y in 𝓝[≠] 𝓔.x b, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y := fun b => (h.eventually _).2
  -- the map in the chart, up to the cylinder
  let G : Bool → ℝ × ℝ → Orbit.Tgt ι := fun b y => (a (X.polar (𝓔.φ b) y) - (A b * y.1 + c b), κ (u (X.polar (𝓔.φ b) y)) - κ (q b y.2))
  have hG1 : ∀ b (p : ℝ × ℝ), s + 1 ≤ p.1 → ContDiffAt ℝ ∞ (G b) p := fun b p hp => by
    have hp0 : 0 < p.1 := by linarith
    have e1 : ContDiffAt ℝ ∞ (fun p => a (X.polar (𝓔.φ b) p)) p := (𝓔.disk b).smooth_polar_of (fun y hy => (h.smooth y hy).1) hp0
    have e2 : ContDiffAt ℝ ∞ (fun p => κ (u (X.polar (𝓔.φ b) p))) p := by
      have hn := (𝓔.disk b).polar_notMem hp0.le
      have ht : expPolar p ∈ (𝓔.φ b).target := (𝓔.disk b).target (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
      have hm := hU b p ((hsb b).trans_lt (by linarith))
      have g1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) ∞ (fun y => κ (u y)) (X.polar (𝓔.φ b) p) :=
        (hκ.smooth.contMDiffAt (κ.open_source.mem_nhds hm)).comp _ (h.smooth _ hn).2
      exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun y => κ (u y)) (expPolar p) g1 ((𝓔.disk b).hol.smooth_symm _ ht))).comp p contDiff_expPolar.contDiffAt
    have e3 : ContDiff ℝ ∞ fun t => κ (q b t) := contMDiff_iff_contDiff.1 (hκ.smooth.comp_contMDiff (h1 b).smooth (hq b))
    exact (e1.sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt).prodMk (e2.sub (e3.comp contDiff_snd).contDiffAt)
  have hG2 : ∀ b s' t, s + 1 ≤ s' → G b (s', t + 1) = G b (s', t) := fun b s' t _ => by simp only [G, NodedSurface.polar_add_one, (h1 b).per]
  have hG3 : ∀ b k m, P1WiEnd k (δ m) (G b) := fun b k m => by
    obtain ⟨C⟩ := exists_chartFrame 𝒜 hκ (isCompact_loop (h1 b)) (range_subset_iff.2 (hq b)) (by rintro _ ⟨t, rfl⟩; exact hJ b t)
    obtain ⟨s₂, hs₂⟩ := (h1 b).eventually_mem 𝒜 (hu b) C.isOpen C.subset
    have aG := ((h1 b).asy_emb 𝒜 (hu b)).comp_loop (w := fun t => Φ (q b t)) ((h1 b).smooth_loop 𝒜) (h1 b).per_loop C.smooth_G
    have g1 := (((h1 b).a_cls k m).clm (ContinuousLinearMap.inl ℝ ℝ (ι → ℝ))).add ((aG.cls k m).clm (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)))
    rw [𝓔.wt] at g1
    refine g1.congr (s₁ := s₂) fun p hp => ?_
    rw [C.G_eq _ (hs₂ p hp), C.G_eq _ (C.subset (mem_range_self _))]
    simp [G]
  obtain ⟨h₀, hh, f₀, hf₀, hf⟩ := exists_smoothPair (ℓ := ℓ + 1) (by omega) h0.le hmono hG1 hG2 hG3
  have hV : ∀ b (y : ℝ × ℝ), s + 3 ≤ y.1 → neckEndVal Dx Dy f₀ b y = (a (X.polar (𝓔.φ b) y) - (A b * y.1 + c b), κ (u (X.polar (𝓔.φ b) y))) := fun b y hy => by
    have e := hf b y (by linarith)
    cases b
    · rw [neckEndVal, if_neg (by decide), e]
      refine Prod.ext ?_ ?_
      · change 0 * (-y).1 + 0 + _ = _
        rw [zero_mul, zero_add, zero_add]
      · change Dy.q (0, -y.2) + (_ - κ (q false y.2)) = _
        rw [ly, add_sub_cancel]
    · rw [neckEndVal, if_pos rfl, e]
      refine Prod.ext ?_ ?_
      · change 0 * y.1 + 0 + _ = _
        rw [zero_mul, zero_add, zero_add]
      · change Dx.q (0, y.2) + (_ - κ (q true y.2)) = _
        rw [lx, add_sub_cancel]
  choose T' hT' using fun b => T b (s + 3) ((hsb b).trans (by linarith)) (neckEndVal Dx Dy f₀ b) fun p hp => hV b p hp.le
  let 𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι := ⟨J₀, neckEndVal Dx Dy f₀, T'⟩
  refine ⟨𝒯, h₀, f₀, rfl, rfl, hh, hf₀, fun _ _ => rfl, fun b y hy => ?_⟩
  have h2 : s + 3 < y.1 := by have := (𝒯.le_s₀ b).trans_lt hy; rwa [show (𝒯.T b).s₀ = s + 3 from hT' b] at this
  exact ⟨hU b y ((hsb b).trans_lt (by linarith)), hV b y h2.le⟩

end Triv

/-! ## 3. Necks at periodic orbits -/

section Orbit

variable [T2Space Q] [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {P : PeriodicOrbit E Q} {γ γ₁ γ₂ : EmbeddedLoop E Q}

/-- **The phases of the two ends**: for two representatives `γ₁`, `γ₂` of the orbit, `γ₁(k t) = γ(k t + m)` and `γ₂(-k t) = γ(-k t + m + k ϑ)`. -/
theorem exists_phase (hγ : γ ∈ P.reps) (h1 : γ₁ ∈ P.reps) (h2 : γ₂ ∈ P.reps) : ∃ m ϑ : ℝ, (∀ t : ℝ, γ₁.1 ((1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * t + m : ℝ) : S¹)) ∧
    ∀ t : ℝ, γ₂.1 ((-1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * (-t) + (m + (P.k : ℤ) * ϑ) : ℝ) : S¹) := by
  obtain ⟨c₁, e1⟩ := (P.mem_reps_iff hγ).1 h1
  obtain ⟨c₂, e2⟩ := (P.mem_reps_iff hγ).1 h2
  obtain ⟨m, rfl⟩ := surjective_coeCircle c₁
  obtain ⟨r, rfl⟩ := surjective_coeCircle c₂
  refine ⟨m, (r - m) / P.k, fun t => ?_, fun t => ?_⟩
  · rw [e1, ← AddCircle.coe_add, one_mul]
  · have hk := P.k_pos.ne'
    have e : (-1 * P.k * t + r : ℝ) = P.k * (-t) + (m + ((P.k : ℤ) : ℝ) * ((r - m) / P.k)) := by
      rw [Int.cast_natCast, mul_div_cancel₀ _ hk]; ring
    rw [e2, ← AddCircle.coe_add, e]

include 𝒜 in
/-- **The filled operators at an orbit have the properties `NeckOpFamily`** for the operator of the map. The map converges at the first end to the orbit for `s → ∞`, and at the second end for `s → -∞`;
`c₀`, `A` are the tube of the orbit and the extension of `J̃` (`exists_orbitTube`), and `p₀ = (c, c', m, ϑ)` contains the phases of the ends. The weights are admissible and below `2π`. -/
theorem exists_orbitNeck (hι : Fintype.card ι = finrank ℝ E) {cx cy : ℝ} (h1 : OrbitEndAt W J a u (𝓔.x true) (𝓔.φ true) 1 cx P γ₁) (h2 : OrbitEndAt W J a u (𝓔.x false) (𝓔.φ false) (-1) cy P γ₂)
    (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι) {e : OpenPartialHomeomorph Q (ι → ℝ)} (e1 : e.source = c₀.U) (e2 : ⇑e = c₀.Φ) (e3 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target)
    {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
    (l1 : ∀ t : ℝ, γ₁.1 ((1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * t + phX p₀ 0 : ℝ) : S¹)) (l2 : ∀ t : ℝ, γ₂.1 ((-1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * (-t) + phY P.k p₀ 0 : ℝ) : S¹))
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      NeckOpFamily 𝒯 (⟨0, zero_mem_neck c₀ γ.2 hA (k_ne_zero P) P.T_pos p₀⟩ : ↥((c₀.neck γ.2 hA (k_ne_zero P) P.T p₀).D ∩ (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀).C))
        fun v => linFill (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh v := by
  have hκ : IsDiffeoChart E e := ⟨by rw [e1, e2]; exact c₀.smooth, e3⟩
  have hc : ∀ q ∈ c₀.U, IsChartJ J e 𝒥 q := fun q hq a' ξ => by
    have := hE q hq a' ξ
    rw [← e2] at this
    exact this
  let q : Bool → ℝ → Q := fun b t => if b then γ₁.1 ((1 * P.k * t : ℝ) : S¹) else γ₂.1 ((-1 * P.k * t : ℝ) : S¹)
  have hqU : ∀ b t, q b t ∈ c₀.U := fun b t => by
    cases b
    · change γ₂.1 _ ∈ _; rw [l2]; exact c₀.mem _
    · change γ₁.1 _ ∈ _; rw [l1]; exact c₀.mem _
  have hJ : ∀ b t, ∀ᶠ q' in 𝓝 (q b t), IsChartJ J e 𝒥 q' := fun b t => eventually_of_mem (c₀.isOpen.mem_nhds (hqU b t)) hc
  have hw : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi := fun m => ⟨by rw [← 𝓔.wt true m]; exact h1.adm m, hδ m⟩
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, -⟩ := exists_neckTriv 𝒜 h 𝓔 (Dx := c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (Dy := c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀))
    (A := fun b => if b then 1 * P.T else -1 * P.T) (c := fun b => if b then cx else cy) (q := q) hℓ h0 hmono
    (fun b => by cases b; exacts [h2.end_, h1.end_]) hκ (fun b t => by rw [e1]; exact hqU b t) (hJ true) (hJ false)
    (fun t => by rw [e2]; exact congrArg c₀.Φ (l1 t)) (fun t => by rw [e2]; exact congrArg c₀.Φ (l2 t))
  refine ⟨𝒯, h₀, hh, neckFamily_linFill 𝒯 (isCRNeck_orbit h1.reeb hγ c₀ hA hE p₀) hℓ h0 hmono hβ hh _ (coreGl_zero P.T (p₀ + 0)) a3 a1 a2 (fun b y _ => a4 b y) fun m => ?_⟩
  exact exists_localPar_orbit (J := J) c₀ hι hA h1.reeb γ.2 hγ hE p₀ h0 hmono hw hℓ hβ hh m

end Orbit

/-! ## 4. Necks at nodes -/

section Node

variable [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ)

/-- **A chart at a point with the complex structure in it**, as a smooth function on `ℝ^ι`. -/
theorem exists_pointChart (hι : Fintype.card ι = finrank ℝ E) (J : H.CompatibleJ) (q₀ : Q) : ∃ (κ : OpenPartialHomeomorph Q (ι → ℝ)) (J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι),
    IsDiffeoChart E κ ∧ q₀ ∈ κ.source ∧ ContDiff ℝ ∞ J₀ ∧ (∀ᶠ q in 𝓝 q₀, IsChartJ J κ J₀ q) ∧ ∀ᶠ z in 𝓝 (κ q₀), ∀ v, J₀ z (J₀ z v) = -v := by
  let T : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fintype_fun_eq_card, hι])
  let e : OpenPartialHomeomorph Q (ι → ℝ) := (chartAt E q₀).trans T.toHomeomorph.toOpenPartialHomeomorph
  have hs : e.source = (chartAt E q₀).source := by simp [e]
  have ht : e.target = T.symm ⁻¹' (chartAt E q₀).target := by simp [e]
  have s1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ e e.source := by
    rw [hs]; exact T.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, E)))
  have s2 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target := by
    rw [ht]; exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp T.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz
  have hq : q₀ ∈ e.source := by rw [hs]; exact mem_chart_source E q₀
  obtain ⟨c, e', A, a1, a2, a3, a4, a5⟩ := exists_extends J (γ := fun _ => q₀) continuous_const e (fun _ => hq) s1 s2
  have hκ : IsDiffeoChart E e' := ⟨by rw [a1, a2]; exact c.smooth, a3⟩
  have hc : ∀ q ∈ c.U, IsChartJ J e' A q := fun q hq a' ξ => by
    have := a5 q hq a' ξ
    rw [← a2] at this
    exact this
  have hq' : q₀ ∈ e'.source := by rw [a1]; exact c.mem 0
  refine ⟨e', A, hκ, hq', a4, eventually_of_mem (c.isOpen.mem_nhds (c.mem 0)) hc, ?_⟩
  have h1 : Tendsto e'.symm (𝓝 (e' q₀)) (𝓝 q₀) := by
    have := e'.continuousAt_symm (e'.map_source hq')
    rwa [ContinuousAt, e'.left_inv hq'] at this
  filter_upwards [h1.eventually (c.isOpen.mem_nhds (c.mem 0)), e'.open_target.mem_nhds (e'.map_source hq')] with z hz hzt v
  have hz' : e'.symm z ∈ e'.source := by rw [a1]; exact hz
  have h2 := hc _ hz
  have h3 := (hκ.chartD_symm hz').1 v.2
  set ξ : E := (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e'.symm (e' (e'.symm z)) : (ι → ℝ) →L[ℝ] E) v.2
  have hv : v = (v.1, chartD (F := ι → ℝ) E e' (e'.symm z) ξ) := Prod.ext rfl h3.symm
  unfold IsChartJ at h2
  rw [e'.right_inv hzt] at h2
  conv_lhs => rw [hv, h2, h2, Prod.mk.eta, J.Jtilde_Jtilde]
  conv_rhs => rw [hv]
  exact Prod.ext rfl (map_neg _ _)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {𝒥 : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {O : Set P} (hO : IsOpen O) {g : P → ℂ} (hg : ContDiffOn ℝ ∞ g O) (hg4 : ∀ p ∈ O, ‖g p‖ < 1 / 4)

include 𝒜 in
/-- **The filled operators at a node have the properties `NeckOpFamily`** for the operator of the map, for all weights below `2π`; `g` is any smooth gluing parameter with `g(0) = 0`. -/
theorem exists_nodeNeck {cx cy : ℝ} {q₀ : Q} (h1 : CylEndAt W J.Jtilde a u (𝓔.x true) (𝓔.φ true) 0 cx fun _ => q₀) (h2 : CylEndAt W J.Jtilde a u (𝓔.x false) (𝓔.φ false) 0 cy fun _ => q₀)
    {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) (hq : q₀ ∈ κ.source) (hb0 : b 0 = κ q₀) (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q)
    (hJ2 : ∀ᶠ x in 𝓝 ((0 : P), b 0), ∀ v, 𝒥 x (𝒥 x v) = -v) (hO0 : (0 : P) ∈ O) (hg0 : g 0 = 0)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      NeckOpFamily 𝒯 (⟨0, hO0, mem_univ _⟩ : ↥((Node.neck hJ hb hO hg hg4).D ∩ (Node.neck hJ hb hO hg hg4).C))
        fun v => linFill (Node.neck hJ hb hO hg hg4) (Node.crData hJ hb) (Node.crData hJ hb) hℓ δ h0 hmono hβ hh v := by
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, -⟩ := exists_neckTriv 𝒜 h 𝓔 (Dx := Node.crData hJ hb) (Dy := Node.crData hJ hb) (A := fun _ => 0) (c := fun b => if b then cx else cy)
    (q := fun _ _ => q₀) hℓ h0 hmono (fun b => by cases b; exacts [h2, h1]) hκ (fun _ _ => hq) (fun _ => hc) (fun _ => hc) (fun _ => hb0.symm) fun _ => hb0.symm
  exact ⟨𝒯, h₀, hh, neckFamily_linFill 𝒯 (isCRNeck_node hJ hb hO hg hg4) hℓ h0 hmono hβ hh _ hg0 a3 a1 a2 (fun b y _ => a4 b y) fun m =>
    exists_localPar_node hJ hb hO hg hg4 hℓ h0 hmono hβ hJ2 hδ hh hO0 hg0 m⟩

end Node

end SFT
