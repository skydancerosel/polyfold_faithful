import SFT.Building.PiecesNearWalkBack

/-!
# Phases along chains of necks and orbit cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8 (angles at the interfaces, buildings with trivial cylinders).  The argument is ours.

* `Ph g κ a f`: the loops of `f` converge to `t ↦ g(κ t + a)`; `Ph.unique`: the phase `a` is unique up to an integer.
* `FamConv.MidHol`: the components of `q_i` which lie between two interfaces that are not glued, and come from orbit cylinders of the limit, are holomorphic.
* **`FamConv.phase_match`**: if an interface of the chain is not glued, the phases of `q_i` at the two ends of the chain differ by `k` times the total twist.
* **`FamConv.phase_limit`**: the same for the limit.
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

/-! ## 1. Phases -/

section Ph

variable {N : ℕ} {g : ℝ → RN N} {κ : ℤ} {a b : ℝ} {f f' : ℝ × ℝ → Tgt N}

/-- The loops of `f` converge to `t ↦ g(κ t + a)`. -/
def Ph (g : ℝ → RN N) (κ : ℤ) (a : ℝ) (f : ℝ × ℝ → Tgt N) : Prop := ∀ t, Tendsto (fun s : ℝ => (f (s, t)).2) atTop (𝓝 (g (κ * t + a)))

lemma Ph.congr (h : Ph g κ a f) {S : ℝ} (he : ∀ p : ℝ × ℝ, S ≤ p.1 → (f' p).2 = (f p).2) : Ph g κ a f' := fun t =>
  (h t).congr' (by filter_upwards [eventually_ge_atTop S] with s hs using (he (s, t) hs).symm)

lemma Ph.translate (h : Ph g κ a f) (R ϑ : ℝ) : Ph g κ (a - κ * ϑ) (fun p => f (p.1 - R, p.2 - ϑ)) := fun t => by
  have h1 := (h (t - ϑ)).comp (tendsto_atTop_add_const_right atTop (-R) tendsto_id)
  rw [show (κ : ℝ) * (t - ϑ) + a = κ * t + (a - κ * ϑ) by ring] at h1
  exact h1

lemma ph_stdEnd (τ : ℝ) (c : ℝ) : Ph g κ a (stdEnd g τ κ c a) := fun _ => tendsto_const_nhds

lemma int_of_loop_eq {γ₀ : S1 → RN N} (hinj : Injective γ₀) (h : loopR γ₀ a = loopR γ₀ b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (show ((a - b : ℝ) : S1) = 0 by rw [AddCircle.coe_sub, hinj h, sub_self])
  exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩

lemma Ph.unique {γ₀ : S1 → RN N} (hinj : Injective γ₀) (h : Ph (loopR γ₀) κ a f) (h' : Ph (loopR γ₀) κ b f) : ∃ n : ℤ, a = b + n := by
  have h1 := tendsto_nhds_unique (h 0) (h' 0)
  rw [mul_zero, zero_add, zero_add] at h1
  exact int_of_loop_eq hinj h1

end Ph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

lemma ph_of_rem {g g' : ℝ → RN N} {θ : ℝ} (hg : ∀ t, g' t = g (t + θ)) {τ : ℝ} {κ : ℤ} {c m : ℝ} {f w : ℝ × ℝ → Tgt N} (hf : ∀ p : ℝ × ℝ, 0 ≤ p.1 → f p = stdEnd g' τ κ c m p + w p)
    (hw : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖w p‖ ≤ ε) : Ph g κ (m + θ) f := fun t => by
  have h1 : Tendsto (fun s : ℝ => w (s, t)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨S, -, hS⟩ := hw (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop S] with s hs
    rw [dist_zero_right]; exact (hS (s, t) hs).trans_lt (half_lt_self hε)
  have h2 := ((continuous_snd.tendsto _).comp h1).const_add (g (κ * t + (m + θ)))
  rw [Prod.snd_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [hf (s, t) hs, stdEnd_rot hg]; rfl

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The twist of `q_i` at the interface pair `z`, as a real number. -/
def th (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (i : ι) : ℝ := ((C.P i).1 z).2.2.2

/-- The total twist of the chain, with the interface pair `z` at its end. -/
def tw (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (z : IfacePair B) : List (Step B) → ℝ
  | [] => C.th z i
  | σ :: w => C.th σ.z i + σ.e.2 + tw C i z w

/-- The total twist of the chain in the limit. -/
def tw₀ (v₀ : (ZSp δ hB N) 0) (z : IfacePair B) : List (Step B) → ℝ
  | [] => ((ZSp.par v₀).1 z).2.2.2
  | σ :: w => ((ZSp.par v₀).1 σ.z).2.2.2 + σ.e.2 + tw₀ v₀ z w

lemma th_lim (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : Tendsto (C.th z) l (𝓝 ((ZSp.par v₀).1 z).2.2.2) :=
  ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (C.parI_lim z)

lemma tw_lim (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : ∀ w : List (Step B), Tendsto (fun i => C.tw i z w) l (𝓝 (tw₀ v₀ z w))
  | [] => C.th_lim z
  | σ :: w => ((C.th_lim σ.z).add_const _).add (tw_lim C z w)

/-- For glued interfaces the twist of the neck is `ϑ` up to an integer. -/
lemma twi_int (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : ∀ᶠ i in l, 0 < C.rr z i → ∃ m : ℤ, C.twi z i = C.th z i + m := by
  filter_upwards [eventually_neck (ifaceOrb δ L hB z) (C.rr_lim z) (C.parI_lim z) 0] with i h h0
  exact glTwist_orbitGluing h0 h.1 _

lemma tot'_int (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) : ∀ w : List (Step B), ∀ᶠ i in l, C.Unbroken' i z w → ∃ m : ℤ, (C.tot' i z w).2 = C.tw i z w + m
  | [] => by
    filter_upwards [C.twi_int z] with i h h0
    have e : (C.tot' i z []).2 = C.twi z i := by simp [tot', tot]
    rw [e]; exact h h0.2
  | σ :: w => by
    filter_upwards [C.twi_int σ.z, tot'_int C z w] with i h1 h2 h0
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h0
    obtain ⟨m₁, h1⟩ := h1 h4
    obtain ⟨m₂, h2⟩ := h2 h5
    refine ⟨m₁ + m₂, ?_⟩
    rw [C.tot'_cons]
    change C.twi σ.z i + σ.e.2 + (C.tot' i z w).2 = C.th σ.z i + σ.e.2 + C.tw i z w + _
    rw [h1, h2]; push_cast; ring

/-- **The phases at an interface which is not glued.** -/
lemma ph_iface (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) (hγ : γ ∈ P.1.reps) : ∀ᶠ i in l, C.rr z i = 0 → ∃ a,
    Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a (fun p => C.rdAt i z.1.1 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.1) p)) ∧
    Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) (a + P.1.k * C.th z i) (fun p => C.rdAt i z.1.2 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p)) := by
  obtain ⟨θ, hθ⟩ := exists_rot L hP hγ
  filter_upwards [C.iface] with i h h0
  have hk : (ifaceOrb δ L hB z).k = P.1.k := covOf_of hP
  refine ⟨((C.P i).1 z).2.2.1 + θ, ?_, ?_⟩
  · refine ph_of_rem hθ (τ := (ifaceOrb δ L hB z).T) (c := ((C.P i).1 z).1) (w := evP (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun j => (C.hi i z j).1) (fun p hp => ?_) fun ε hε => tail_evP _ hε
    rw [C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).1 hp), show sgnK true P.1.k = ((ifaceOrb δ L hB z).k : ℤ) by rw [hk]; rfl]
    exact ((h z).zero h0 p hp).1
  · rw [show ((C.P i).1 z).2.2.1 + θ + P.1.k * C.th z i = (((C.P i).1 z).2.2.1 + (ifaceOrb δ L hB z).k * ((C.P i).1 z).2.2.2) + θ by rw [hk]; unfold th; ring]
    refine ph_of_rem hθ (τ := -(ifaceOrb δ L hB z).T) (c := ((C.P i).1 z).2.1) (w := evN (h0 := (ifaceOrb δ L hB z).δ_pos.le) (hmono := (ifaceOrb δ L hB z).δ_mono) fun j => (C.hi i z j).2) (fun p hp => ?_) fun ε hε => tail_evN _ hε
    rw [C.rdAt_eq i (flo_polar 𝓕.𝔅 hB (iface_mem_pts z).2 hp), show sgnK false P.1.k = -((ifaceOrb δ L hB z).k : ℤ) by rw [hk]; rfl]
    exact ((h z).zero h0 p hp).2

/-- The first component on the cylinder of the step `σ` and on the chain behind it. -/
def midA (C : FamConv 𝓕 L β v₀ l αs) (σ : Step B) (w : List (Step B)) (i : ι) (q : ℝ × ℝ) : ℝ :=
  C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (behind σ (C.walkPt i w σ.p) q)) - gluedShift (C.r i) (flo hB (dst true σ.z))

/-- The component in `Q`. -/
def midU (C : FamConv 𝓕 L β v₀ l αs) (σ : Step B) (w : List (Step B)) (i : ι) (q : ℝ × ℝ) : Q :=
  C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) (behind σ (C.walkPt i w σ.p) q))

/-- **The components between two interfaces which are not glued are holomorphic**: if in `w = w₁, σ, w₂` the interface before `σ` is not glued, and also one of those behind it, then the cylinder of `σ` with the rest of the
chain is an entire component `ℝ × S¹` of `q_i`, and the map on it is holomorphic. -/
def MidHol (C : FamConv 𝓕 L β v₀ l αs) (z : IfacePair B) (w : List (Step B)) : Prop :=
  ∀ᶠ i in l, ∀ w₁ σ w₂, w = w₁ ++ σ :: w₂ → C.rr σ.z i = 0 → ¬ C.Unbroken' i z w₂ → IsJCyl J univ (C.midA σ w₂ i) (C.midU σ w₂ i)

lemma MidHol.tail {C : FamConv 𝓕 L β v₀ l αs} {z : IfacePair B} {σ : Step B} {w : List (Step B)} (h : MidHol C z (σ :: w)) : MidHol C z w :=
  h.mono fun _ h w₁ τ w₂ e => h (σ :: w₁) τ w₂ (by rw [e]; rfl)

lemma cylI_univ : cylI ⊥ ⊤ = univ := eq_univ_of_forall fun x => ⟨WithBot.bot_lt_coe x, WithTop.coe_lt_top x⟩

variable [HasProperEmbedding E Q]

/-- **The phases at the two ends of a chain**, if an interface is not glued. -/
theorem phase_match (hn : 2 ≤ n) (hβ : IsCutoff β) (C : FamConv 𝓕 L β v₀ l αs) (hγ : γ ∈ P.1.reps) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S},
    IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → MidHol C z w → ∀ᶠ i in l, ¬ C.Unbroken' i z w → ∃ a b, Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a (fun p => C.rdAt i x (C.walkPt i w x p)) ∧
      Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) b (fun p => C.rdAt i z.1.2 (C.backPt i z w p)) ∧ ∃ m : ℤ, b = a + P.1.k * C.tw i z w + m
  | [], x, hw, _ => by
    obtain rfl : x = z.1.1 := hw
    filter_upwards [C.ph_iface z hP hγ, C.rr_nonneg] with i h1 h2 h3
    have h4 : C.rr z i = 0 := le_antisymm (not_lt.1 fun h => h3 ⟨fun _ h => absurd h List.not_mem_nil, h⟩) (h2 z)
    obtain ⟨a, ha, hb⟩ := h1 h4
    simp only [walkPt, backPt]
    exact ⟨a, _, ha, hb, 0, by simp [tw]⟩
  | σ :: w, x, hw, hh => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
    have k1 : ((sgnK true P.1.k : ℤ) : ℝ) = P.1.k := by simp [sgnK]
    have k2 : ((sgnK false P.1.k : ℤ) : ℝ) = -P.1.k := by simp [sgnK]
    -- the loops on the entire component
    obtain ⟨b₁, hb₁, n1⟩ := C.nearAt_cylLeft hβ hγ hσ
    have hnd : C.NearDisc true P γ z.1.1 (fun i => 0 < C.rr z i) (C.len z) := by
      cases w with
      | nil => exact C.nearDisc_iface hβ hγ hP fun p hp => hσ.rem_src hw hp
      | cons τ w => exact C.nearDisc_of_walk hβ hγ hw
    obtain ⟨b₂, hb₂, n2⟩ := NearWalk.behind C hσ (C.exists_nearAt_walk hβ hγ w hw (fun z hz p hp => hσ.rem_src hz hp) hnd)
    obtain ⟨ρ, hρ, ent⟩ := eq_stdEnd_of_entire (J := J) hn P.2 hγ L.smooth L.embedding L.immersion ((δ.δ 0).admissible P) ((δ.δ 0).lt _) true (b₁ + b₂)
    obtain ⟨S, -, n2⟩ := n2 ρ hρ
    obtain ⟨S₁, hS₁, tl⟩ := tail_rem 𝓕.𝔅 L v₀ true σ.z (half_pos (half_pos hρ))
    filter_upwards [phase_match hn hβ C hγ z hP w hw hh.tail, C.ph_iface σ.z hσ.orbit hγ, C.rr_nonneg, n1 ρ hρ S₁ hS₁ tl, n2, hh, C.behind_start hσ w 0, C.twi_int σ.z, C.tot'_int z w] with i ih f1 f2 f3 f4 f5 f6 f7 f8 h0
    by_cases h1 : 0 < C.rr σ.z i
    · -- the first interface is glued
      have h2 : ¬ C.Unbroken' i z w := fun h => h0 (C.unbroken'_cons.2 ⟨h1, h⟩)
      obtain ⟨a, b, ha, hb, m, e⟩ := ih h2
      obtain ⟨m', hm'⟩ := f7 h1
      refine ⟨_, b, ((ha.translate σ.e.1 σ.e.2).translate (C.len σ.z i) (C.twi σ.z i)).congr (S := C.len σ.z i + σ.e.1) fun p hp => ?_, ?_, m + P.1.k * m', ?_⟩
      · rw [C.walkPt_behind h1 (by linarith [hσ.discs.nonneg]), behind_of_ge (by change σ.e.1 ≤ p.1 - C.len σ.z i; linarith)]; rfl
      · refine hb.congr (S := 0) fun p _ => ?_
        rw [C.backPt_of_lt fun h => absurd h h2]
      · rw [e, k1, hm']
        change _ = _ + P.1.k * (C.th σ.z i + σ.e.2 + C.tw i z w) + _
        push_cast; ring
    · -- the first interface is not glued
      have h1' : C.rr σ.z i = 0 := le_antisymm (not_lt.1 h1) (f2 _)
      obtain ⟨a, ha, hM⟩ := f1 h1'
      have ha' : Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a (fun p => C.rdAt i (src true σ.z) (C.walkPt i (σ :: w) (src true σ.z) p)) := ha.congr (S := 0) fun p _ => by
        rw [C.walkPt_disc fun h => absurd h h1]; rfl
      by_cases h2 : C.Unbroken' i z w
      · -- all others are
        obtain ⟨m, hm⟩ := f8 h2
        have h3 := hM.translate (σ.e.1 + (C.tot' i z w).1) (σ.e.2 + (C.tot' i z w).2)
        refine ⟨a, _, ha', h3.congr (S := σ.e.1 + (C.tot' i z w).1) fun p hp => ?_, P.1.k * m, ?_⟩
        · rw [C.backPt_of_ge h2 (by linarith [hσ.discs.nonneg])]
          have h5 := hσ.discs.low (p.1 - (σ.e.1 + (C.tot' i z w).1), p.2 - (σ.e.2 + (C.tot' i z w).2)) (by change 0 ≤ p.1 - _; linarith)
          have h6 : -(p.1 - (σ.e.1 + (C.tot' i z w).1), p.2 - (σ.e.2 + (C.tot' i z w).2)) = σ.e + C.tot' i z w - p :=
            Prod.ext (by simp only [Prod.fst_neg, Prod.fst_sub, Prod.fst_add]; ring) (by simp only [Prod.snd_neg, Prod.snd_sub, Prod.snd_add]; ring)
          rw [h6] at h5
          rw [← h5]; rfl
        · rw [k2, hm]
          change _ = a + P.1.k * (C.th σ.z i + σ.e.2 + C.tw i z w) + _
          push_cast; ring
      · -- an entire component between two interfaces
        obtain ⟨a', b, ha₁, hb, m, e⟩ := ih h2
        have hcyl : NearCyl J P.1 L.emb γ.1 true (b₁ + b₂) ρ (cylI ⊥ ⊤) (C.midA σ w i) (C.midU σ w i) := by
          rw [cylI_univ]
          refine NearCyl.of_nearAt (f5 [] σ w rfl h1' h2) fun s _ => ?_
          rcases lt_or_ge s 0 with h3 | h3
          · refine (NearAt.congr (f3 s (h3.le.trans hσ.discs.nonneg) fun h => absurd h h1) fun t => ?_).mono (by linarith) le_rfl
            filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h3)] with q hq
            change C.rdAt i (dst true σ.z) (FamConv.behind σ (C.walkPt i w σ.p) q) = _
            rw [f6 q (by linarith [hσ.discs.nonneg, show q.1 < 0 from hq])]
          · exact (f4 s h3 fun h h' => absurd ⟨h, h'⟩ h2).mono (by linarith) le_rfl
        obtain ⟨c, m₀, hc⟩ := ent _ _ hcyl
        have g1 : ∀ q, C.rdAt i (dst true σ.z) (FamConv.behind σ (C.walkPt i w σ.p) q) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) c m₀ q := hc
        -- the phase at `+∞`
        have h3 : Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) (a' - (sgnK true P.1.k : ℤ) * σ.e.2) (stdEnd (loopR (L.emb ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) c m₀) :=
          (ha₁.translate σ.e.1 σ.e.2).congr (S := σ.e.1) fun p hp => by rw [← g1, behind_of_ge hp]; rfl
        obtain ⟨m₁, e₁⟩ := h3.unique hinj (ph_stdEnd _ _)
        -- the phase at `-∞`
        have h4 : Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) (a + P.1.k * C.th σ.z i) (stdEnd (loopR (L.emb ∘ γ.1)) (sgn false * P.1.T) (sgnK false P.1.k) c m₀) := hM.congr (S := 0) fun p hp => by
          have h5 := g1 (-p)
          rw [f6 (-p) (by change -p.1 ≤ σ.e.1 + 0; linarith [hσ.discs.nonneg]), ← hσ.discs.low p hp] at h5
          refine Eq.trans ?_ (congrArg Prod.snd h5).symm
          simp only [stdEnd]
          rw [k1, k2, Prod.snd_neg]; ring_nf
        obtain ⟨m₂, e₂⟩ := h4.unique hinj (ph_stdEnd _ _)
        refine ⟨a, b, ha', hb.congr (S := 0) fun p _ => by rw [C.backPt_of_lt fun h => absurd h h2], m + m₁ - m₂, ?_⟩
        rw [k1] at e₁
        have e₃ : a' = m₀ + m₁ + P.1.k * σ.e.2 := by linarith
        rw [e, e₃]
        change _ = a + P.1.k * (C.th σ.z i + σ.e.2 + C.tw i z w) + _
        push_cast; linarith [e₂]

omit [HasProperEmbedding E Q] in
/-- **The phases of the limit at the two ends of a chain.** -/
theorem phase_limit (𝔅 : BuildingDisks B) (hγ : γ ∈ P.1.reps) (z : IfacePair B) (hP : B.orbit z.1.1 = some P) : ∀ (w : List (Step B)) {z₀ : IfacePair B}, IsWalk 𝔅 L v₀ true P γ z₀.1.1 w z.1.1 → B.orbit z₀.1.1 = some P →
    ∃ a b, Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a (fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart z₀.1.1) p)) ∧
      Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) b (fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p)) ∧ ∃ m : ℤ, b = a + P.1.k * tw₀ v₀ z w + m := by
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have k1 : ((sgnK true P.1.k : ℤ) : ℝ) = P.1.k := by simp [sgnK]
  have k2 : ((sgnK false P.1.k : ℤ) : ℝ) = -P.1.k := by simp [sgnK]
  have one : ∀ z' : IfacePair B, B.orbit z'.1.1 = some P → ∃ a, Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a (fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart z'.1.1) p)) ∧
      Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) (a + P.1.k * ((ZSp.par v₀).1 z').2.2.2) (fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart z'.1.2) p)) := fun z' h => by
    obtain ⟨θ, hθ⟩ := exists_rot L h hγ
    refine ⟨(cst v₀ true z').2 + θ, ph_of_rem hθ (fun p hp => mapOf_src 𝔅 L v₀ true z' h hp) fun ε hε => tail_rem 𝔅 L v₀ _ _ hε, ?_⟩
    have h1 : (cst v₀ true z').2 + θ + P.1.k * ((ZSp.par v₀).1 z').2.2.2 = (cst v₀ false z').2 + θ := by
      simp only [cst, cond_true, cond_false, covOf_of h]; ring
    rw [h1]
    exact ph_of_rem hθ (fun p hp => mapOf_src 𝔅 L v₀ false z' h hp) fun ε hε => tail_rem 𝔅 L v₀ _ _ hε
  intro w
  induction w with
  | nil =>
    intro z₀ hw _
    have e : z₀.1.1 = z.1.1 := hw
    obtain ⟨a, ha, hb⟩ := one z hP
    exact ⟨a, _, by rw [e]; exact ha, hb, 0, by simp [tw₀]⟩
  | cons σ w ih =>
    intro z₀ hw h₀
    obtain ⟨e, hσ, hw⟩ := hw
    obtain ⟨a, ha, hM⟩ := one σ.z hσ.orbit
    obtain ⟨c, m₀, hm⟩ := hσ.map
    -- the next interface pair
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : IfacePair B, σ.p = z₁.1.1 := by
      cases w with
      | nil => exact ⟨z, hw⟩
      | cons τ w => exact ⟨τ.z, hw.1⟩
    rw [hz₁] at hw
    obtain ⟨a', b, ha₁, hb, m, e'⟩ := ih hw (by rw [← hz₁]; exact hσ.orbit_p)
    have h4 : Ph (loopR (L.emb ∘ γ.1)) (sgnK false P.1.k) (a + P.1.k * ((ZSp.par v₀).1 σ.z).2.2.2) (stdEnd (loopR (L.emb ∘ γ.1)) (sgn false * P.1.T) (sgnK false P.1.k) c m₀) := hM.congr (S := 0) fun p hp => by
      have h5 := hm (-p)
      rw [← hσ.discs.low p hp] at h5
      refine Eq.trans ?_ (congrArg Prod.snd h5).symm
      simp only [stdEnd]
      rw [k1, k2, Prod.snd_neg]; ring_nf
    obtain ⟨m₂, e₂⟩ := h4.unique hinj (ph_stdEnd _ _)
    have h3 : Ph (loopR (L.emb ∘ γ.1)) (sgnK true P.1.k) a' (stdEnd (loopR (L.emb ∘ γ.1)) (sgn true * P.1.T) (sgnK true P.1.k) c (m₀ + P.1.k * σ.e.2)) := ha₁.congr (S := 0) fun p hp => by
      have h5 := hm (p + σ.e)
      rw [← hσ.discs.up p hp, hz₁] at h5
      refine Eq.trans ?_ (congrArg Prod.snd h5).symm
      simp only [stdEnd]
      rw [k1, Prod.snd_add]; ring_nf
    obtain ⟨m₁, e₁⟩ := h3.unique hinj (ph_stdEnd _ _)
    refine ⟨a, b, by rw [e]; exact ha, hb, m + m₁ - m₂, ?_⟩
    rw [e', e₁]
    change _ = a + P.1.k * (((ZSp.par v₀).1 σ.z).2.2.2 + σ.e.2 + tw₀ v₀ z w) + _
    push_cast; linarith [e₂]

end FamConv

end SFT
