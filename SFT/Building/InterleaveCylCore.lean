import SFT.Building.InterleaveNodes
import SFT.Building.TransitionPunctures
import SFT.Building.PiecesNearCoord
import SFT.Building.InterleaveTails
import SFT.Building.InterleaveStrandIface

/-!
# Interleaving: the maps on the trivial cylinders, off the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3.

* `exists_stdFamily`: the maps `χ(s) (τ s + c, γ(κ t + m))` depend continuously on `(c, m)`, as elements of the weighted space.
* `exists_cylDisk`: on a sphere with two punctures there are arbitrarily large discs around one of them.
* **`exists_cylCore`**: maps which on a trivial cylinder are `(τ s + c_i, γ(κ t + m_i)) + h_i`, with `(c_i, m_i) → (c, m)` and `h_i → 0`, agree off the discs at the punctures with elements of the space of maps which converge.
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

section Half

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The standard maps, cut off at `s = S₀ + 1`,** depend continuously on their constants. -/
theorem exists_stdFamily {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) (τ : ℝ) (κ : ℤ) (S₀ : ℝ) :
    ∃ F : ℝ × ℝ → (posSc N δ h0 hmono) 0, Continuous F ∧ ∀ (c p : ℝ × ℝ), 0 ≤ p.1 → halfP (F c) (upP p) = Real.smoothTransition (S₀ + 1 - p.1) • stdEnd (loopR γ₀) τ κ c.1 c.2 p := by
  let f : (ℝ × ℝ) × ℝ × ℝ → Tgt N := fun q => Real.smoothTransition (S₀ + 1 - q.2.1) • stdEnd (loopR γ₀) τ κ q.1.1 q.1.2 q.2
  have hf : ContDiff ℝ ∞ f := by
    refine (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).smul ?_
    exact ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.comp contDiff_fst)).prodMk
      (hγ.comp ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add (contDiff_snd.comp contDiff_fst)))
  obtain ⟨F, hF, h⟩ := exists_smoothFamily (δ := δ) (h0 := h0) (hmono := hmono) (ℓ := 3) (κ := Option (Fin N)) (S := |S₀| + 1) halfPos measurableSet_Ioi (by norm_num) (isOpen_univ (X := ℝ × ℝ))
    (f := fun i x => crd i (f x)) (fun i => ((contDiff_crd_fam i).comp hf).contDiffOn)
    (fun i p _ s t => congrArg (crd i) (by
      refine congrArg (Real.smoothTransition (S₀ + 1 - s) • ·) (Prod.ext rfl ?_)
      change γ₀ ((κ * (t + 1) + p.2 : ℝ) : S1) = γ₀ ((κ * t + p.2 : ℝ) : S1)
      refine congrArg γ₀ ?_
      rw [show (κ * (t + 1) + p.2 : ℝ) = κ * t + p.2 + (κ : ℝ) by ring, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (κ : ℝ))).2 ⟨κ, by simp⟩, add_zero]))
    (fun i p _ s hs h t => by
      rw [abs_of_nonneg (le_of_lt (mem_Ioi.1 hs))] at h
      have h1 : Real.smoothTransition (S₀ + 1 - s) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self S₀])
      simp only [f, h1, zero_smul, crd_zero])
  refine ⟨F, ?_, fun c p hp => crd_ext fun i => ?_⟩
  · exact continuousOn_univ.1 (continuousOn_of_isScSmooth hF)
  · refine (crd_ofCrd _ i).trans ?_
    rw [show upP p = (⟨p.1, hp⟩, ((p.2 : ℝ) : S1)) from Prod.ext (clampP_of_nonneg hp) rfl]
    exact h c (mem_univ _) i ⟨p.1, hp⟩ p.2

end Half

section Disk

variable {X : NodedSurface} {W : EndSystem X} {p q : X.S} {φ φ' ψ : OpenPartialHomeomorph X.S ℂ}

/-- **Large discs on a sphere with two punctures.** -/
theorem exists_cylDisk (hc : X.IsCylCoord p q φ φ') (hW : ∀ y ∈ W.pts, y ∈ connectedComponent p → y = p ∨ y = q) (s₀ : ℝ × ℝ) :
    ∃ ψ, W.IsDisk ψ p ∧ (∀ r, X.polar ψ r = X.polar φ (r - s₀)) ∧ ψ.symm '' closedBall 0 1 ⊆ connectedComponent p := by
  let μ : ℂˣ := Units.mk0 (expPolar s₀) (expPolar_ne_zero s₀)
  have hsymm : ∀ w, (NodedSurface.mulChart μ φ).symm w = φ.symm ((expPolar s₀)⁻¹ * w) := fun w => rfl
  have ht : (NodedSurface.mulChart μ φ).target = univ := by
    change _ ⁻¹' φ.target = univ
    rw [hc.target, preimage_univ]
  have hsub : (NodedSurface.mulChart μ φ).source ⊆ connectedComponent p \ {q} := hc.source.subset
  refine ⟨NodedSurface.mulChart μ φ, ⟨(hc.pos.mulChart μ).1, by rw [ht]; exact subset_univ _, fun y hy h1 _ => ?_⟩, fun r => ?_, ?_⟩
  · exact (hW y hy (hsub h1).1).resolve_right (hsub h1).2
  · rw [NodedSurface.polar, hsymm, NodedSurface.polar]
    refine congrArg φ.symm ?_
    rw [inv_mul_eq_iff_eq_mul₀ (expPolar_ne_zero s₀), ← expPolar_add_eq, add_sub_cancel]
  · rintro _ ⟨w, -, rfl⟩
    exact (hsub ((NodedSurface.mulChart μ φ).map_target (by rw [ht]; exact mem_univ _))).1

/-- **Convergence on a cylinder off its ends.** The maps `f_i` are `(τ s + c_i, γ(κ t + m_i)) + h_i` for `1 ≤ s ≤ S₀`, in the coordinates of a disc at `p`, and `(c_i, m_i) → (c, m)`, `h_i → 0`. Then on this part they agree with elements of the space of maps which converge, and which vanish off the disc. -/
theorem exists_diskCore {N : ℕ} (hψ : W.IsDisk ψ p) (hp : p ∈ W.pts) {w : ℕ → ℝ} (h0 : 0 ≤ w 0) (hw : StrictMono w) (hwx : ∀ m, w m = W.w m p) {γ₀ : S1 → RN N} (hγ : ContDiff ℝ ∞ (loopR γ₀)) (τ : ℝ) (κ : ℤ) (S₀ : ℝ)
    {ι : Type*} {l : Filter ι} {c : ι → ℝ × ℝ} {c₀ : ℝ × ℝ} (hc : Tendsto c l (𝓝 c₀)) {h : ι → (posSc N w h0 hw) 0} (hh : Tendsto h l (𝓝 0)) :
    ∃ (y : ι → (W.sp (Tgt N) 3 (by norm_num)) 0) (y₀ : (W.sp (Tgt N) 3 (by norm_num)) 0), Tendsto y l (𝓝 y₀) ∧
      (∀ i, ∀ r : ℝ × ℝ, 1 ≤ r.1 → r.1 ≤ S₀ → W.ev (Tgt N) (by norm_num) 0 (X.polar ψ r) (y i) = stdEnd (loopR γ₀) τ κ (c i).1 (c i).2 r + halfP (h i) (upP r)) ∧
      (∀ r : ℝ × ℝ, 1 ≤ r.1 → r.1 ≤ S₀ → W.ev (Tgt N) (by norm_num) 0 (X.polar ψ r) y₀ = stdEnd (loopR γ₀) τ κ c₀.1 c₀.2 r) ∧
      ∀ x ∉ ψ.symm '' closedBall 0 1, (∀ i, W.ev (Tgt N) (by norm_num) 0 x (y i) = 0) ∧ W.ev (Tgt N) (by norm_num) 0 x y₀ = 0 := by
  obtain ⟨F, hF, hF'⟩ := exists_stdFamily (δ := w) (h0 := h0) (hmono := hw) hγ τ κ S₀
  obtain ⟨T, hT⟩ := exists_freeExt (N := N) hψ hp h0 hw hwx (by norm_num)
  have key : ∀ (c : ℝ × ℝ) (h : (posSc N w h0 hw) 0) (r : ℝ × ℝ), 1 ≤ r.1 → r.1 ≤ S₀ → W.ev (Tgt N) (by norm_num) 0 (X.polar ψ r) (T 0 (F c + h)) = stdEnd (loopR γ₀) τ κ c.1 c.2 r + halfP h (upP r) := fun c h r h1 h2 => by
    have hr : 0 ≤ r.1 := zero_le_one.trans h1
    rw [(hT _).1 r hr, Real.smoothTransition.one_of_one_le h1, one_smul, halfP_add, hF' c r hr, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  refine ⟨fun i => T 0 (F (c i) + h i), T 0 (F c₀ + 0), ((T 0).continuous.tendsto _).comp (((hF.tendsto _).comp hc).add hh), fun i r h1 h2 => key _ _ r h1 h2, fun r h1 h2 => ?_, fun x hx => ⟨fun i => (hT _).2 x (.inl hx), (hT _).2 x (.inl hx)⟩⟩
  rw [key _ _ r h1 h2, halfP_zero_val, add_zero]

end Disk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-- **The maps `f_i` converge to `f` on the cylinder between `x` and `x'`**: in a global coordinate `φ` at `x` the limit is `(τ s + c, γ(κ t + m))`, and for every `S₀` the maps `f_i` are, for `|s| ≤ S₀`, of the form `(τ s + c_i, γ(κ t + m_i)) + h_i(s + S₀ + 1, t)`
with `(c_i, m_i) → (c, m)` and `h_i → 0` in the weighted space. -/
def CylReads (δ : WeightSequence J) (N : ℕ) (B : BuildingData H (NodedSurface.sigma Y)) {ι : Type*} (l : Filter ι) (f : ι → (NodedSurface.sigma Y).S → Tgt N) (f₀ : (NodedSurface.sigma Y).S → Tgt N) (x x' : (NodedSurface.sigma Y).S) : Prop :=
  ∃ φ φ', (NodedSurface.sigma Y).IsCylCoord x x' φ φ' ∧ ∃ (o : OrbitsStar H) (γ₀ : S1 → RN N) (τ : ℝ) (κ : ℤ) (c₀ : ℝ × ℝ), B.orbit x = o ∧ ContDiff ℝ ∞ (loopR γ₀) ∧ (∀ r, f₀ ((NodedSurface.sigma Y).polar φ r) = stdEnd (loopR γ₀) τ κ c₀.1 c₀.2 r) ∧
    ∀ S₀ : ℝ, 0 ≤ S₀ → ∃ (c : ι → ℝ × ℝ) (h : ι → (posSc N (δ.wt o) (δ.wt_pos _).le (δ.wt_mono _)) 0), Tendsto c l (𝓝 c₀) ∧ Tendsto h l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ r : ℝ × ℝ, |r.1| ≤ S₀ → f i ((NodedSurface.sigma Y).polar φ r) = stdEnd (loopR γ₀) τ κ (c i).1 (c i).2 r + halfP (h i) (upP (r + (S₀ + 1, 0)))

/-- The points of a sphere with two punctures, off the discs at the punctures, lie in a bounded part of the cylinder. -/
theorem exists_cyl_bound (𝔅 : BuildingDisks B) {x x' : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) (hx' : x' ∈ (endSystem δ hB).pts) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}
    (hc : (NodedSurface.sigma Y).IsCylCoord x x' φ φ') : ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ y ∈ connectedComponent x, y ∉ deep 𝔅 hB 2 → ∃ r : ℝ × ℝ, |r.1| ≤ S₀ ∧ (NodedSurface.sigma Y).polar φ r = y := by
  have key : ∀ {ψ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {z : (NodedSurface.sigma Y).S}, (NodedSurface.sigma Y).IsHolChart ψ z → z ∈ (endSystem δ hB).pts → ψ.target = univ → ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ r : ℝ × ℝ, S₀ < r.1 → (NodedSurface.sigma Y).polar ψ r ∈ deep 𝔅 hB 2 :=
    fun {ψ z} hψ hz ht => by
    have h1 : ψ.symm ⁻¹' deep 𝔅 hB 2 ∈ 𝓝 (0 : ℂ) := by
      have h2 : ψ.symm 0 = z := by rw [← hψ.2.1]; exact ψ.left_inv hψ.1
      exact (ψ.symm.continuousAt (by rw [ψ.symm_source, ht]; exact mem_univ _)).preimage_mem_nhds (by rw [h2]; exact deep_mem_nhds 𝔅 hB hz)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h1
    have h4 : Tendsto (fun s : ℝ => Real.exp (-2 * Real.pi * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
    obtain ⟨S₀, h5⟩ := eventually_atTop.1 (h4.eventually (gt_mem_nhds hε))
    refine ⟨max S₀ 0, le_max_right _ _, fun r hr => h3 (mem_ball_zero_iff.2 ?_)⟩
    rw [GWMemoir.norm_expPolar]
    exact h5 _ ((le_max_left _ _).trans hr.le)
  obtain ⟨S₁, h1, h2⟩ := key hc.pos hx hc.target
  obtain ⟨S₂, h3, h4⟩ := key hc.neg hx' hc.target'
  refine ⟨max S₁ S₂, h1.trans (le_max_left _ _), fun y hy hd => ?_⟩
  have hyx : y ≠ x' := fun h => hd (h ▸ mem_of_mem_nhds (deep_mem_nhds 𝔅 hB hx'))
  have hys : y ∈ φ.source := hc.source ▸ ⟨hy, hyx⟩
  have h0 : φ y ≠ 0 := fun h => hd (by
    have h5 : y = x := φ.injOn hys hc.pos.1 (h.trans hc.pos.2.1.symm)
    exact h5 ▸ mem_of_mem_nhds (deep_mem_nhds 𝔅 hB hx))
  obtain ⟨r, hr, -⟩ := GWMemoir.exists_expPolar_eq h0
  have h6 : (NodedSurface.sigma Y).polar φ r = y := by rw [NodedSurface.polar, hr]; exact φ.left_inv hys
  refine ⟨r, abs_le.2 ⟨?_, ?_⟩, h6⟩
  · by_contra h7
    push Not at h7
    refine hd ?_
    rw [← h6, show (NodedSurface.sigma Y).polar φ r = (NodedSurface.sigma Y).polar φ' (-r) by rw [hc.polar_neg, neg_neg]]
    exact h4 _ (by change S₂ < -r.1; linarith [le_max_right S₁ S₂])
  · by_contra h7
    push Not at h7
    exact hd (h6 ▸ h2 r ((le_max_left _ _).trans_lt h7))

/-- **Convergence on a trivial cylinder off the discs at its ends**, by elements of the space of maps. -/
theorem CylReads.exists_core (𝔅 : BuildingDisks B) {ι : Type*} {l : Filter ι} {f : ι → (NodedSurface.sigma Y).S → Tgt N} {f₀ : (NodedSurface.sigma Y).S → Tgt N} {x x' : (NodedSurface.sigma Y).S} (h : CylReads δ N B l f f₀ x x')
    (hx : x ∈ (endSystem δ hB).pts) (hx' : x' ∈ (endSystem δ hB).pts) (hW : ∀ y ∈ (endSystem δ hB).pts, y ∈ connectedComponent x → y = x ∨ y = x') :
    ∃ (y : ι → ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0) (y₀ : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0), Tendsto y l (𝓝 y₀) ∧
      (∀ᶠ i in l, ∀ z ∈ connectedComponent x, z ∉ deep 𝔅 hB 2 → (endSystem δ hB).ev (Tgt N) (by norm_num) 0 z (y i) = f i z) ∧
      (∀ z ∈ connectedComponent x, z ∉ deep 𝔅 hB 2 → (endSystem δ hB).ev (Tgt N) (by norm_num) 0 z y₀ = f₀ z) ∧
      ∀ z ∉ connectedComponent x, (∀ i, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 z (y i) = 0) ∧ (endSystem δ hB).ev (Tgt N) (by norm_num) 0 z y₀ = 0 := by
  obtain ⟨φ, φ', hc, _, γ₀, τ, κ, c₀, rfl, hγ, h1, h2⟩ := h
  obtain ⟨S₀, hS, h3⟩ := exists_cyl_bound 𝔅 hx hx' hc
  obtain ⟨c, g, h4, h5, h6⟩ := h2 S₀ hS
  obtain ⟨ψ, k1, k2, k3⟩ := exists_cylDisk (W := endSystem δ hB) hc hW (S₀ + 1, 0)
  have hstd : ∀ c r : ℝ × ℝ, stdEnd (loopR γ₀) τ κ (c.1 - τ * (S₀ + 1)) c.2 (r + (S₀ + 1, 0)) = stdEnd (loopR γ₀) τ κ c.1 c.2 r := fun c r =>
    Prod.ext (by simp only [stdEnd, Prod.fst_add]; ring) (by simp only [stdEnd, Prod.snd_add, add_zero])
  obtain ⟨y, y₀, m1, m2, m3, m4⟩ := exists_diskCore (N := N) k1 hx (w := δ.wt (B.orbit x)) (δ.wt_pos _).le (δ.wt_mono _) (fun m => rfl) hγ τ κ (2 * S₀ + 1) (c := fun i => ((c i).1 - τ * (S₀ + 1), (c i).2))
    ((((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto c₀).comp h4) h5
  have hpol : ∀ r, (NodedSurface.sigma Y).polar φ r = (NodedSurface.sigma Y).polar ψ (r + (S₀ + 1, 0)) := fun r => by rw [k2, add_sub_cancel_right]
  have hb : ∀ r : ℝ × ℝ, |r.1| ≤ S₀ → 1 ≤ (r + (S₀ + 1, (0 : ℝ))).1 ∧ (r + (S₀ + 1, (0 : ℝ))).1 ≤ 2 * S₀ + 1 := fun r hr => by
    have := abs_le.1 hr
    constructor <;> simp only [Prod.fst_add] <;> linarith
  refine ⟨y, y₀, m1, ?_, fun z hz hz' => ?_, fun z hz => m4 z fun h => hz (k3 h)⟩
  · filter_upwards [h6] with i h7 z hz hz'
    obtain ⟨r, hr, rfl⟩ := h3 z hz hz'
    rw [h7 r hr, hpol, m2 i _ (hb r hr).1 (hb r hr).2]
    exact congrArg (· + _) (hstd (c i) r)
  · obtain ⟨r, hr, rfl⟩ := h3 z hz hz'
    rw [h1, hpol, m3 _ (hb r hr).1 (hb r hr).2]
    exact hstd c₀ r

end SFT
