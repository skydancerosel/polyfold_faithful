import SFT.Building.PiecesNearCyl

/-!
# Holomorphic ends and necks near trivial cylinders in the coordinates of the charts

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv
1808.07147, Lecture 8 and §18.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Section 5.  The argument is ours.

* `exists_decaysOn_of_cyl`: the decay theorem for holomorphic cylinders, in the form which is needed for the charts, seen from both ends of a finite cylinder.
* **`exists_end_of_holomorphic`**: holomorphic half-cylinders near trivial cylinders, which converge in `H³` on every bounded part, have asymptotic constants and remainders which converge, the
  remainders in the full weighted norm `H^{3,δ₀}` of our charts.
* **`exists_neck_of_holomorphic`**: the same at an interface pair, for necks of finite or infinite length: the coordinates `(r_i, P_i, h_i)` exist and converge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {N : ℕ}

/-! ## 1. Decay on half of a cylinder -/

lemma DecaysOn.congr {S M μ : ℝ} {b : Prop} {R : ℝ} {f f' : ℝ × ℝ → Tgt N} (h : DecaysOn S M μ b R f) (he : ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → f' p = f p) : DecaysOn S M μ b R f' := by
  refine ⟨h.smooth.congr fun p hp => he p hp.1 hp.2, fun s t h1 h2 => by rw [he _ h1 h2, he _ h1 h2, h.periodic s t h1 h2], fun j hj p h1 h2 => ?_⟩
  have e : f' =ᶠ[𝓝 p] f := by filter_upwards [(isOpen_decay S b R).mem_nhds ⟨h1, h2⟩] with x hx using he x hx.1 hx.2
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.bound j hj p h1 h2

/-- The derivatives of `q ↦ f(z - q)`. -/
lemma norm_iteratedFDeriv_reflect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × ℝ → V) (z : ℝ × ℝ) (j : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (fun q => f (z - q)) q‖ = ‖iteratedFDeriv ℝ j f (z - q)‖ := by
  have e : (fun q => f (z - q)) = fun q => (fun y => f (-y)) (q + -z) := funext fun q => by simp only [neg_add_rev, neg_neg, sub_eq_add_neg]
  have e1 : iteratedFDeriv ℝ j (fun q => (fun y => f (-y)) (q + -z)) q = iteratedFDeriv ℝ j (fun y => f (-y)) (q + -z) := iteratedFDeriv_comp_add_right (f := fun y => f (-y)) j (-z) q
  have e2 : ‖iteratedFDeriv ℝ j (fun y => f (-y)) (q + -z)‖ = ‖iteratedFDeriv ℝ j f (-(q + -z))‖ := (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)).norm_iteratedFDeriv_comp_right f (q + -z) j
  rw [e, e1, e2, neg_add_rev, neg_neg, sub_eq_add_neg]

open Classical in
/-- The upper end of the cylinder `(S₀, R - S₀)`, resp. `(S₀, ∞)`. -/
def cylTop (b : Prop) (S₀ R : ℝ) : WithTop ℝ := if b then ((R - S₀ : ℝ) : WithTop ℝ) else ⊤

lemma mem_cylI_top {b : Prop} {S₀ R s : ℝ} : s ∈ cylI (S₀ : WithBot ℝ) (cylTop b S₀ R) ↔ S₀ < s ∧ (b → s < R - S₀) := by
  unfold cylTop cylI
  split_ifs with h
  · exact ⟨fun hs => ⟨WithBot.coe_lt_coe.1 hs.1, fun _ => WithTop.coe_lt_coe.1 hs.2⟩, fun hs => ⟨WithBot.coe_lt_coe.2 hs.1, WithTop.coe_lt_coe.2 (hs.2 h)⟩⟩
  · exact ⟨fun hs => ⟨WithBot.coe_lt_coe.1 hs.1, fun h' => absurd h' h⟩, fun hs => ⟨WithBot.coe_lt_coe.2 hs.1, WithTop.coe_lt_top _⟩⟩

lemma mem_inn_top {b : Prop} {S₀ R s a : ℝ} (h1 : S₀ ≤ s - a) (h2 : b → s + a ≤ R - S₀) : s ∈ inn a (S₀ : WithBot ℝ) (cylTop b S₀ R) := by
  refine ⟨WithBot.coe_le_coe.2 h1, ?_⟩
  unfold cylTop
  split_ifs with h
  · exact WithTop.coe_le_coe.2 (h2 h)
  · exact le_top

section Hol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **The hypothesis on a holomorphic cylinder** `(a, u)` over `(S₀, R - S₀)` or `(S₀, ∞)`: it is `J̃`-holomorphic, its gradient, read by `Φ`, is at most `B`, and its loops are `ρ`-near those of trivial
cylinders over `P`. -/
structure NearCyl (J : H.CompatibleJ) (P : PeriodicOrbit E Q) (Φ : Q → RN N) (γ : S1 → Q) (b : Bool) (B ρ : ℝ) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) : Prop where
  hol : IsJCyl J I a u
  grad : ∀ p ∈ I ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Φ (u x)) : Tgt N)) p‖ ≤ B
  near : EmbNear b P Φ γ I a u ρ

/-- **Decay of holomorphic cylinders, in the form for the charts.** -/
theorem exists_decaysOn_of_cyl [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ) (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ μ, d < μ ∧ ∃ ρ, 0 < ρ ∧ ∀ S₀ : ℝ, ∃ M, 0 ≤ M ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (fin : Prop) (R : ℝ), (fin → 2 * S₀ + 12 ≤ R) →
      NearCyl J P Φ γ.1 b B ρ (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R)) a u → ∃ c m : ℝ,
        DecaysOn (S₀ + 4) M μ fin R (fun p => ((a p, Φ (u p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p) ∧
        (fin → ∀ ϑ : ℝ, DecaysOn (S₀ + 4) M μ fin R fun q => ((a (R - q.1, ϑ - q.2), Φ (u (R - q.1, ϑ - q.2))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m (R - q.1, ϑ - q.2)) := by
  obtain ⟨μ, hμ, ρ, hρ, C, hC, key⟩ := exists_cylinder_decay_emb (J := J) hn hP hγ hΦ hemb himm hd h2 b B
  have hμ0 : 0 < μ := hd.1.trans hμ
  refine ⟨μ, hμ, ρ, hρ, fun S₀ => ⟨(∑ j ∈ Finset.range 4, C j) * √ρ * (2 * Real.exp (μ * (S₀ + 4))), ?_, fun a u fin R hR h => ?_⟩⟩
  · exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hC j) (Real.sqrt_nonneg _)) (by positivity)
  obtain ⟨⟨c, m'⟩, hc⟩ := key a u S₀ (cylTop fin S₀ R) ρ hρ le_rfl h.hol h.grad h.near
  set m := sgn b * P.k * m' with hm
  set f : ℝ × ℝ → Tgt N := fun p => ((a p, Φ (u p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p with hf
  have ef : f = fun p => ((a p, Φ (u p)) : ℝ × RN N) - stdCyl b P Φ γ.1 (c, m') p := funext fun p => by rw [stdCyl_eq]
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  have hop : IsOpen (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ (univ : Set ℝ)) := (isOpen_cylI _ _).prod isOpen_univ
  have hfs : ContDiffOn ℝ ∞ f (cylI (S₀ : WithBot ℝ) (cylTop fin S₀ R) ×ˢ univ) := (h.hol.smooth_a.prodMk (hΦ.comp_contMDiffOn h.hol.smooth_u).contDiffOn).sub (contDiff_stdEnd hloop _ _ _ _).contDiffOn
  have hfp : ∀ s t, f (s, t + 1) = f (s, t) := fun s t => by
    simp only [hf]; rw [h.hol.per_a, h.hol.per_u, stdEnd_per_one (loopR_per _)]
  have hCj : ∀ j ≤ 3, C j ≤ ∑ j ∈ Finset.range 4, C j := fun j hj => Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (by omega))
  -- the bound at a point, from the two weights
  have hb : ∀ j ≤ 3, ∀ (p : ℝ × ℝ) (s : ℝ), p.1 ∈ inn 4 (S₀ : WithBot ℝ) (cylTop fin S₀ R) → wL μ (S₀ : WithBot ℝ) p.1 + wR μ (cylTop fin S₀ R) p.1 ≤ 2 * Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * s)) →
      ‖iteratedFDeriv ℝ j f p‖ ≤ (∑ j ∈ Finset.range 4, C j) * √ρ * (2 * Real.exp (μ * (S₀ + 4))) * Real.exp (-(μ * s)) := fun j hj p s hp hw => by
    have h3 := hc j p hp
    rw [ef]
    refine h3.trans ?_
    rw [mul_assoc _ (2 * Real.exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hCj j hj) (Real.sqrt_nonneg _)) hw (add_nonneg (wL_nonneg _ _ _) (wR_nonneg _ _ _)) (mul_nonneg (Finset.sum_nonneg fun j _ => hC j) (Real.sqrt_nonneg _))
  have hexp : ∀ x s : ℝ, s - S₀ - 4 ≤ x → Real.exp (-(μ * x)) ≤ Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * s)) := fun x s hx => by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  refine ⟨c, m, ⟨hfs.mono fun p hp => ⟨mem_cylI_top.2 ⟨by linarith [hp.1], fun hfin => by have := hp.2 hfin; have := hR hfin; linarith⟩, mem_univ _⟩, fun s t _ _ => hfp s t, fun j hj p h3 h4 => ?_⟩, fun hfin ϑ => ?_⟩
  · have hin : p.1 ∈ inn 4 (S₀ : WithBot ℝ) (cylTop fin S₀ R) := mem_inn_top (by linarith) fun hfin => by have := h4 hfin; have := hR hfin; linarith
    refine hb j hj p p.1 hin ?_
    have w1 : wL μ (S₀ : WithBot ℝ) p.1 ≤ Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * p.1)) := by rw [wL_coe]; exact hexp _ _ (by linarith)
    have w2 : wR μ (cylTop fin S₀ R) p.1 ≤ Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * p.1)) := by
      unfold cylTop
      split_ifs with hfin
      · rw [wR_coe]; exact hexp _ _ (by have := h4 hfin; linarith)
      · rw [wR_top]; positivity
    linarith
  · have hR' := hR hfin
    set z : ℝ × ℝ := (R, ϑ) with hz
    have ez : ∀ q : ℝ × ℝ, (R - q.1, ϑ - q.2) = z - q := fun q => rfl
    have hmem : ∀ q : ℝ × ℝ, S₀ + 4 < q.1 → (fin → q.1 < R / 2 + 2) → (z - q).1 ∈ inn 4 (S₀ : WithBot ℝ) (cylTop fin S₀ R) := fun q h3 h4 =>
      mem_inn_top (by change S₀ ≤ R - q.1 - 4; have := h4 hfin; linarith) fun _ => by change R - q.1 + 4 ≤ R - S₀; linarith
    change DecaysOn (S₀ + 4) _ μ fin R fun q => f (z - q)
    refine ⟨?_, fun s t _ _ => ?_, fun j hj q h3 h4 => ?_⟩
    · refine hfs.comp (contDiff_const.sub contDiff_id).contDiffOn fun q hq => ⟨mem_cylI_top.2 ⟨?_, fun _ => ?_⟩, mem_univ _⟩
      · change S₀ < R - q.1; have := hq.2 hfin; linarith
      · change R - q.1 < R - S₀; linarith [hq.1]
    · have h5 := hfp (R - s) (ϑ - (t + 1))
      have e1 : z - (s, t + 1) = (R - s, ϑ - (t + 1)) := rfl
      have e2 : z - (s, t) = (R - s, ϑ - (t + 1) + 1) := Prod.ext rfl (by change ϑ - t = ϑ - (t + 1) + 1; ring)
      rw [e1, e2, h5]
    · rw [norm_iteratedFDeriv_reflect]
      refine hb j hj (z - q) q.1 (hmem q h3 h4) ?_
      have w1 : wL μ (S₀ : WithBot ℝ) (z - q).1 ≤ Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * q.1)) := by
        rw [wL_coe]; exact hexp _ _ (by change q.1 - S₀ - 4 ≤ R - q.1 - S₀; have := h4 hfin; linarith)
      have w2 : wR μ (cylTop fin S₀ R) (z - q).1 ≤ Real.exp (μ * (S₀ + 4)) * Real.exp (-(μ * q.1)) := by
        unfold cylTop
        rw [if_pos hfin, wR_coe]; exact hexp _ _ (by change q.1 - S₀ - 4 ≤ R - S₀ - (R - q.1); linarith)
      linarith

/-! ## 2. The ends -/

variable {ι : Type*} {l : Filter ι}

lemma sgnK_ne (b : Bool) (P : PeriodicOrbit E Q) : sgnK b P.k ≠ 0 := by
  have := P.one_le
  unfold sgnK; split_ifs <;> omega

/-- **Convergence of the constants and of the remainders**: from the decay on half of the neck and from convergence on bounded parts. -/
theorem exists_constants {γ₀ : S1 → RN N} (hγ : Continuous γ₀) (hinj : Injective γ₀) {τ : ℝ} {κ : ℤ} {δ₀ : ℝ} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}
    (hX : HalfEv δ₀ ev l) {w : ι → ℝ × ℝ → Tgt N} {c₀ m₀ : ℝ} {h₀ : X} (hw : LocTendsto ev l (fun i p => w i p - stdEnd (loopR γ₀) τ κ c₀ m₀ p) h₀) {S M μ : ℝ} (hμ : 0 < μ) {b : ι → Prop} {R : ι → ℝ}
    (hR : ∀ ℓ, ∀ᶠ i in l, b i → ℓ < R i) {c m : ι → ℝ} (tail : ∀ᶠ i in l, DecaysOn S M μ (b i) (R i) fun p => w i p - stdEnd (loopR γ₀) τ κ (c i) (m i) p) :
    Tendsto c l (𝓝 c₀) ∧ ∃ n : ι → ℤ, Tendsto (fun i => m i + n i) l (𝓝 m₀) := by
  refine tendsto_params (τ := τ) (κ := κ) hγ hinj (g₀ := ev h₀) (w := w) (hX.small h₀) (fun s hs ε hε => ?_) hμ hR (S := S) (M := M) ?_
  · filter_upwards [hX.circles hw s hε] with i hi
    have := hi (s, 0) hs le_rfl
    rwa [sub_sub] at this
  · filter_upwards [tail] with i hi s h1 h2
    have := hi.bound 0 (Nat.zero_le _) (s, 0) h1 h2
    rwa [norm_iteratedFDeriv_zero] at this

/-- Convergence on bounded parts does not depend on the choice of converging constants. -/
theorem HalfEv.change_constants {γ₀ : S1 → RN N} (hγs : ContDiff ℝ ∞ (loopR γ₀)) {τ : ℝ} {κ : ℤ} (hκ : κ ≠ 0) {δ₀ : ℝ} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}
    (hX : HalfEv δ₀ ev l) {w : ι → ℝ × ℝ → Tgt N} {c₀ m₀ : ℝ} {h₀ : X} (hw : LocTendsto ev l (fun i p => w i p - stdEnd (loopR γ₀) τ κ c₀ m₀ p) h₀) {c m : ι → ℝ} (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) :
    LocTendsto ev l (fun i p => w i p - stdEnd (loopR γ₀) τ κ (c i) (m i) p) h₀ := by
  have h1 := hX.add_small hw (f' := fun i p => stdEnd (loopR γ₀) τ κ c₀ m₀ p - stdEnd (loopR γ₀) τ κ (c i) (m i) p) (fun i => (contDiff_stdEnd hγs _ _ _ _).sub (contDiff_stdEnd hγs _ _ _ _))
    (fun i s t => by rw [stdEnd_per_one (loopR_per _), stdEnd_per_one (loopR_per _)]) fun ε hε => eventually_stdEnd hγs (loopR_per _) τ hκ hc hm 3 hε
  simpa only [sub_add_sub_cancel] using h1

/-- **Holomorphic ends.**  `(a_i, u_i)` are holomorphic half-cylinders over `(S₀, ∞)`, with a bound for the gradient, whose loops are near those of trivial cylinders over the non-degenerate orbit `P`. If
`w_i = (a_i, Φ ∘ u_i)` converges in `H³` on every bounded part of `[0, ∞) × S¹` to a map with the constants `c₀`, `m₀` and the remainder `h₀ ∈ H^{3,δ₀}`, then `w_i` has constants `c_i → c₀`, `m_i → m₀`
and a remainder `h_i → h₀` in the full weighted norm. -/
theorem exists_end_of_holomorphic [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ) (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∀ {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] {ev : X → ℝ × ℝ → Tgt N}, HalfEv d ev l → ∀ {S₀ : ℝ} {a : ι → ℝ × ℝ → ℝ} {u : ι → ℝ × ℝ → Q} {w : ι → ℝ × ℝ → Tgt N}
      {c₀ m₀ : ℝ} {h₀ : X}, (∀ᶠ i in l, NearCyl J P Φ γ.1 b B ρ (cylI (S₀ : WithBot ℝ) ⊤) (a i) (u i) ∧ ∀ p : ℝ × ℝ, S₀ < p.1 → w i p = (a i p, Φ (u i p))) →
      LocTendsto ev l (fun i p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c₀ m₀ p) h₀ →
      ∃ (c m : ι → ℝ) (h : ι → X), Tendsto c l (𝓝 c₀) ∧ Tendsto m l (𝓝 m₀) ∧ Tendsto h l (𝓝 h₀) ∧
        ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → w i p = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (c i) (m i) p + ev (h i) p := by
  obtain ⟨μ, hμ, ρ, hρ, key⟩ := exists_decaysOn_of_cyl (J := J) hn hP hγ hΦ hemb himm hd h2 b B
  refine ⟨ρ, hρ, fun {ι l X _ ev} hX {S₀ a u w c₀ m₀ h₀} h hw => ?_⟩
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  obtain ⟨M, -, hM⟩ := key S₀
  classical
  have h1 : ∀ᶠ i in l, ∃ cm : ℝ × ℝ, DecaysOn (S₀ + 4) M μ False 0 fun p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) cm.1 cm.2 p := by
    filter_upwards [h] with i hi
    have e : cylTop False S₀ 0 = ⊤ := if_neg not_false
    obtain ⟨c, m, h3, -⟩ := hM (a i) (u i) False 0 False.elim (by rw [e]; exact hi.1)
    exact ⟨(c, m), h3.congr fun p hp _ => by rw [hi.2 p (by linarith)]⟩
  let cm : ι → ℝ × ℝ := fun i => if h : ∃ cm : ℝ × ℝ, DecaysOn (S₀ + 4) M μ False 0 fun p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) cm.1 cm.2 p then h.choose else 0
  have hcm : ∀ᶠ i in l, DecaysOn (S₀ + 4) M μ False 0 fun p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (cm i).1 (cm i).2 p := by
    filter_upwards [h1] with i hi
    have e : cm i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  obtain ⟨hc, n', hm⟩ := exists_constants (hemb.continuous.comp γ.2.continuous) (hemb.injective.comp γ.2.inj) hX hw (hd.1.trans hμ) (b := fun _ => False) (R := fun _ => 0) (fun ℓ => Eventually.of_forall fun _ h => h.elim) hcm
  obtain ⟨h', hh, hh'⟩ := hX.conv hμ (f := fun i p => w i p - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) (cm i).1 ((cm i).2 + n' i) p) (by simpa only [stdEnd_add_int] using hcm)
    (hX.change_constants hloop (sgnK_ne b P) hw hc hm)
  exact ⟨_, _, h', hc, hm, hh, by filter_upwards [hh'] with i hi p hp; rw [hi p hp, add_sub_cancel]⟩

/-! ## 3. The necks -/

lemma expPolar_add_int (s t : ℝ) (n : ℤ) : expPolar (s, t + n) = expPolar (s, t) := by
  have e : ((s, t + n) : ℝ × ℝ) = (s, t) + (0, (n : ℝ)) := Prod.ext (add_zero _).symm rfl
  rw [e, expPolar_add_eq]
  have h1 : expPolar ((0 : ℝ), (n : ℝ)) = 1 := by
    rw [expPolar]
    refine Complex.exp_eq_one_iff.2 ⟨-n, ?_⟩
    change -2 * (Real.pi : ℂ) * (((0 : ℝ) : ℂ) + ((n : ℝ) : ℂ) * Complex.I) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    rw [Complex.ofReal_zero, Complex.ofReal_intCast, Int.cast_neg]; ring
  rw [h1, mul_one]

/-- **Holomorphic necks.**  Let `r_i ≥ 0`, `r_i → 0`.  For `r_i > 0` the maps `v^x_i`, `v^y_i` are one map on a neck of length `R_i` and with the twist `ϑ_i`, read from the two ends, where the upper end is
shifted by `φ(r_i)`; it is a holomorphic cylinder `(a_i, u_i)` over `(S₀, R_i - S₀)`. For `r_i = 0` they are holomorphic half-cylinders `(a_i, u_i)`, `(a'_i, u'_i)` over `(S₀, ∞)`, whose phases match with `ϑ_i`.
The gradients are bounded and the loops are near those of trivial cylinders over the non-degenerate orbit `P`.  If the maps converge in `H³` on every bounded part of the two half-cylinders to a map with the
constants `P₀ = (c^x, c^y, m, ϑ)` and the remainder `h₀`, then they have the coordinates `(r_i, P_i, h_i)` of our charts, with the neck of length `R_i` and twist `ϑ_i`, and `P_i → P₀`, and `h_i → h₀` in the
full weighted norm. -/
theorem exists_neck_of_holomorphic [T2Space Q] [HasProperEmbedding E Q] (hn : 2 ≤ n) (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (hemb : IsEmbedding Φ) (himm : ∀ q, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q)) {β : ℝ → ℝ} (hβ : IsCutoff β) {o : WOrbitRN N} (hoT : o.T = P.T) (hok : o.k = P.k)
    (hd : IsAdmissibleWeight J P (o.δ 0)) (h2 : o.δ 0 < 2 * Real.pi) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∀ {ι : Type*} {l : Filter ι} {S₀ : ℝ} {a a' : ι → ℝ × ℝ → ℝ} {u u' : ι → ℝ × ℝ → Q} {r R ϑ : ι → ℝ} {vx vy : ι → ℂ → Tgt N} {P₀ : W4} {h₀ : (WeightedOrbit.sc o) 0},
      (∀ᶠ i in l, 0 ≤ r i) → Tendsto r l (𝓝 0) → Tendsto ϑ l (𝓝 P₀.2.2.2) → (∀ ℓ, ∀ᶠ i in l, 0 < r i → ℓ < R i) →
      (∀ᶠ i in l, NearCyl J P Φ γ.1 true B ρ (cylI (S₀ : WithBot ℝ) (cylTop (0 < r i) S₀ (R i))) (a i) (u i) ∧
        ∀ p : ℝ × ℝ, S₀ < p.1 → (0 < r i → p.1 < R i - S₀) → vx i (expPolar p) = (a i p, Φ (u i p))) →
      (∀ᶠ i in l, r i = 0 → NearCyl J P Φ γ.1 false B ρ (cylI (S₀ : WithBot ℝ) ⊤) (a' i) (u' i) ∧ ∀ p : ℝ × ℝ, S₀ < p.1 → vy i (expPolar p) = (a' i p, Φ (u' i p))) →
      (∀ᶠ i in l, 0 < r i → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < R i → vx i (expPolar p) = tShift (expProfile (r i)) (vy i (expPolar (R i - p.1, ϑ i - p.2)))) →
      (∀ᶠ i in l, r i = 0 → ∀ cx cy m M : ℝ, (∀ t, Tendsto (fun s => vx i (expPolar (s, t)) - stdEnd (loopR (Φ ∘ γ.1)) o.T o.k cx m (s, t)) atTop (𝓝 0)) →
        (∀ t, Tendsto (fun s => vy i (expPolar (s, t)) - stdEnd (loopR (Φ ∘ γ.1)) (-o.T) (-(o.k : ℤ)) cy M (s, t)) atTop (𝓝 0)) → ∃ n : ℤ, M = m + o.k * ϑ i + n) →
      LocTendsto (evP (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l (fun i p => vx i (expPolar p) - stdEnd (loopR (Φ ∘ γ.1)) o.T o.k P₀.1 P₀.2.2.1 p) (fun c => (h₀ c).1) →
      LocTendsto (evN (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) l
        (fun i p => vy i (expPolar p) - stdEnd (loopR (Φ ∘ γ.1)) (-o.T) (-(o.k : ℤ)) P₀.2.1 (P₀.2.2.1 + o.k * P₀.2.2.2) p) (fun c => (h₀ c).2) →
      ∃ (P' : ι → W4) (h : ι → (WeightedOrbit.sc o) 0), Tendsto P' l (𝓝 P₀) ∧ Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, IsIfaceVal β o (Φ ∘ γ.1) (r i) (P' i) (h i) (vx i) (vy i) ∧ (P' i).2.2.2 = ϑ i ∧
        (0 < r i → (r i, (P' i).2.1 - (P' i).1) ∈ rhoDomain o.T ∧ glLength (parGl o.T (r i, P' i)) = R i ∧ ∃ n : ℤ, glTwist (parGl o.T (r i, P' i)) = ϑ i + n) := by
  obtain ⟨μ₁, hμ₁, ρ₁, hρ₁, key₁⟩ := exists_decaysOn_of_cyl (J := J) hn hP hγ hΦ hemb himm hd h2 true B
  obtain ⟨μ₂, hμ₂, ρ₂, hρ₂, key₂⟩ := exists_decaysOn_of_cyl (J := J) hn hP hγ hΦ hemb himm hd h2 false B
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {ι l S₀ a a' u u' r R ϑ vx vy P₀ h₀} hr0 hr hϑ hR hx hy hrev hmatch lx ly => ?_⟩
  set γ₀ : S1 → RN N := Φ ∘ γ.1 with hγ₀
  have hloop : ContDiff ℝ ∞ (loopR γ₀) := (hΦ.comp γ.2.smooth).contDiff
  have hcont : Continuous γ₀ := hemb.continuous.comp γ.2.continuous
  have hinj : Injective γ₀ := hemb.injective.comp γ.2.inj
  obtain ⟨M₁, hM₁0, hM₁⟩ := key₁ S₀
  obtain ⟨M₂, hM₂0, hM₂⟩ := key₂ S₀
  set μ := min μ₁ μ₂ with hμ
  have hμd : o.δ 0 < μ := lt_min hμ₁ hμ₂
  have hμ0 : 0 < μ := hd.1.trans hμd
  -- one rate and one constant, on `s > S`
  set S := max (S₀ + 4) 0 with hS
  have hSS : S₀ + 4 ≤ S := le_max_left _ _
  have hS0 : 0 ≤ S := le_max_right _ _
  set M := M₁ + M₂ with hM
  have weak : ∀ {M' μ' : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N}, 0 ≤ M' → M' ≤ M → μ ≤ μ' → DecaysOn (S₀ + 4) M' μ' b R f → DecaysOn S M μ b R f := fun {M' μ' b R f} h0 h1 h2 h => by
    refine ⟨h.smooth.mono fun p hp => ⟨hSS.trans_lt hp.1, hp.2⟩, fun s t h3 h4 => h.periodic s t (hSS.trans_lt h3) h4, fun j hj p h3 h4 => (h.bound j hj p (hSS.trans_lt h3) h4).trans ?_⟩
    exact mul_le_mul h1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (h0.trans h1)
  have near_mono : ∀ {b : Bool} {ρ' : ℝ} {I : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q}, min ρ₁ ρ₂ ≤ ρ' → NearCyl J P Φ γ.1 b B (min ρ₁ ρ₂) I a u → NearCyl J P Φ γ.1 b B ρ' I a u := fun h1 h =>
    ⟨h.hol, h.grad, fun s hs => by obtain ⟨c, hc⟩ := h.near s hs; exact ⟨c, fun t => (hc t).trans h1⟩⟩
  have et : sgn true * P.T = o.T := by rw [sgn_true, one_mul, hoT]
  have ek : sgnK true P.k = (o.k : ℤ) := by rw [hok]; rfl
  have et' : sgn false * P.T = -o.T := by rw [sgn_false, neg_one_mul, hoT]
  have ek' : sgnK false P.k = -(o.k : ℤ) := by rw [hok]; rfl
  have hk1 : (o.k : ℤ) ≠ 0 := by have := o.one_le_k; omega
  have limz : ∀ {f : ℝ × ℝ → Tgt N}, DecaysOn S M μ False 0 f → ∀ t, Tendsto (fun s => f (s, t)) atTop (𝓝 0) := fun {f} h t => by
    have h1 : Tendsto (fun s : ℝ => M * Real.exp (-(μ * s))) atTop (𝓝 (M * 0)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ0)).const_mul M
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop S] with s hs
    have := h.bound 0 (Nat.zero_le _) (s, t) hs False.elim
    rwa [norm_iteratedFDeriv_zero] at this
  have toFalse : ∀ {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N}, ¬b → DecaysOn S M μ b R f → DecaysOn S M μ False 0 f := fun hb h =>
    ⟨h.smooth.mono fun p hp => ⟨hp.1, fun h => absurd h hb⟩, fun s t h1 _ => h.periodic s t h1 fun h => absurd h hb, fun j hj p h1 _ => h.bound j hj p h1 fun h => absurd h hb⟩
  -- the constants
  have h1 : ∀ᶠ i in l, ∃ cm : ℝ × ℝ × ℝ, DecaysOn S M μ (0 < r i) (R i) (fun p => vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k cm.1 cm.2.2 p) ∧
      DecaysOn S M μ (0 < r i) (R i) (fun p => vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) cm.2.1 (cm.2.2 + o.k * ϑ i) p) ∧ (0 < r i → o.T * R i = expProfile (r i) + (cm.2.1 - cm.1)) := by
    filter_upwards [hx, hy, hr0, hrev, hmatch, hR (2 * |S₀| + 12)] with i h3 h4 h5 h6 h7 h8
    have h8' : 0 < r i → 2 * S₀ + 12 ≤ R i := fun h => by have := h8 h; linarith [le_abs_self S₀]
    obtain ⟨c, m, h9, h10⟩ := hM₁ (a i) (u i) (0 < r i) (R i) h8' (near_mono (min_le_left _ _) h3.1)
    rw [et, ek] at h9 h10
    have dx : DecaysOn S M μ (0 < r i) (R i) fun p => vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k c m p := by
      refine weak hM₁0 (le_add_of_nonneg_right hM₂0) (min_le_left _ _) (h9.congr fun p hp hp' => ?_)
      rw [h3.2 p (by linarith) fun h => by have := hp' h; have := h8 h; linarith [le_abs_self S₀, neg_abs_le S₀]]
    rcases h5.eq_or_lt with h0 | h0
    · -- an infinite neck
      have hn0 : ¬0 < r i := by rw [← h0]; exact lt_irrefl _
      obtain ⟨h11, h12⟩ := h4 h0.symm
      have ee : cylTop False S₀ 0 = ⊤ := if_neg not_false
      obtain ⟨cy, m', h13, -⟩ := hM₂ (a' i) (u' i) False 0 False.elim (by rw [ee]; exact near_mono (min_le_right _ _) h11)
      rw [et', ek'] at h13
      have dy : DecaysOn S M μ False 0 fun p => vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) cy m' p :=
        weak hM₂0 (le_add_of_nonneg_left hM₁0) (min_le_right _ _) (h13.congr fun p hp _ => by rw [h12 p (by linarith)])
      obtain ⟨n', hn'⟩ := h7 h0.symm c cy m m' (limz (toFalse hn0 dx)) (limz dy)
      rw [hn', stdEnd_add_int] at dy
      refine ⟨(c, cy, m), dx, ⟨dy.smooth.mono fun p hp => ⟨hp.1, False.elim⟩, fun s t h1 _ => dy.periodic s t h1 False.elim, fun j hj p h1 _ => dy.bound j hj p h1 False.elim⟩, fun h => absurd h hn0⟩
    · -- a finite neck: the upper end is the lower one, reflected
      refine ⟨(c, c + o.T * R i - expProfile (r i), m), dx, ?_, fun _ => by ring⟩
      refine (weak hM₁0 (le_add_of_nonneg_right hM₂0) (min_le_left _ _) (h10 h0 (ϑ i))).congr fun q hq hq' => ?_
      have g1 := hq' h0
      have g2 := h8 h0
      have g3 := abs_nonneg S₀
      have g4 := le_abs_self S₀
      have g5 := neg_abs_le S₀
      have e1 := h6 h0 (R i - q.1, ϑ i - q.2) (by change 0 < R i - q.1; linarith) (by change R i - q.1 < R i; linarith)
      have e2 : ((R i - (R i - q.1), ϑ i - (ϑ i - q.2)) : ℝ × ℝ) = q := Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)
      simp only at e1
      rw [e2, h3.2 _ (by change S₀ < R i - q.1; linarith) fun _ => by change R i - q.1 < R i - S₀; linarith] at e1
      rw [e1]
      refine Prod.ext ?_ ?_
      · change _ - (-o.T * q.1 + (c + o.T * R i - expProfile (r i))) = (_ + expProfile (r i)) - (o.T * (R i - q.1) + c); ring
      · change _ - loopR γ₀ (((-(o.k : ℤ) : ℤ) : ℝ) * q.2 + (m + o.k * ϑ i)) = _ - loopR γ₀ (((o.k : ℤ) : ℝ) * (ϑ i - q.2) + m)
        have e3 : ((-(o.k : ℤ) : ℤ) : ℝ) * q.2 + (m + o.k * ϑ i) = ((o.k : ℤ) : ℝ) * (ϑ i - q.2) + m := by rw [Int.cast_neg, Int.cast_natCast]; ring
        rw [e3]; rfl
  classical
  let cm : ι → ℝ × ℝ × ℝ := fun i => if h : ∃ cm : ℝ × ℝ × ℝ, DecaysOn S M μ (0 < r i) (R i) (fun p => vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k cm.1 cm.2.2 p) ∧
      DecaysOn S M μ (0 < r i) (R i) (fun p => vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) cm.2.1 (cm.2.2 + o.k * ϑ i) p) ∧ (0 < r i → o.T * R i = expProfile (r i) + (cm.2.1 - cm.1)) then h.choose else 0
  have hcm : ∀ᶠ i in l, DecaysOn S M μ (0 < r i) (R i) (fun p => vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k (cm i).1 (cm i).2.2 p) ∧
      DecaysOn S M μ (0 < r i) (R i) (fun p => vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (cm i).2.1 ((cm i).2.2 + o.k * ϑ i) p) ∧ (0 < r i → o.T * R i = expProfile (r i) + ((cm i).2.1 - (cm i).1)) := by
    filter_upwards [h1] with i hi
    have e : cm i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  have Xp := halfEv_pos N o.δ o.δ_pos.le o.δ_mono l
  have Xn := halfEv_neg N o.δ o.δ_pos.le o.δ_mono l
  have hk2 : (-(o.k : ℤ)) ≠ 0 := neg_ne_zero.2 hk1
  obtain ⟨hcx, n', hm⟩ := exists_constants hcont hinj Xp (w := fun i p => vx i (expPolar p)) lx hμ0 hR (hcm.mono fun i hi => hi.1)
  obtain ⟨hcy, -⟩ := exists_constants hcont hinj Xn (w := fun i p => vy i (expPolar p)) ly hμ0 hR (hcm.mono fun i hi => hi.2.1)
  let P' : ι → W4 := fun i => ((cm i).1, (cm i).2.1, (cm i).2.2 + n' i, ϑ i)
  have hP' : Tendsto P' l (𝓝 P₀) := hcx.prodMk_nhds (hcy.prodMk_nhds (hm.prodMk_nhds hϑ))
  have hM' : Tendsto (fun i => (P' i).2.2.1 + o.k * (P' i).2.2.2) l (𝓝 (P₀.2.2.1 + o.k * P₀.2.2.2)) := hm.add (hϑ.const_mul _)
  have hneck : ∀ᶠ i in l, 0 < r i → (r i, (P' i).2.1 - (P' i).1) ∈ rhoDomain o.T ∧ glLength (parGl o.T (r i, P' i)) = R i ∧ ∃ n : ℤ, glTwist (parGl o.T (r i, P' i)) = ϑ i + n := by
    filter_upwards [eventually_neck (l := l) o hr hP' 0, hcm] with i h3 h4 h5
    refine ⟨h3.1, ?_, glTwist_orbitGluing h5 h3.1 (ϑ i)⟩
    have h6 : o.T * glLength (parGl o.T (r i, P' i)) = expProfile (r i) + ((P' i).2.1 - (P' i).1) := mul_glLength_orbitGluing o.T_pos h5 h3.1 (ϑ i)
    exact mul_left_cancel₀ o.T_pos.ne' (h6.trans (h4.2.2 h5).symm)
  have changeR : ∀ {b : Prop} {R R' : ℝ} {f : ℝ × ℝ → Tgt N}, (b → R' = R) → DecaysOn S M μ b R f → DecaysOn S M μ b R' f := fun hb h =>
    ⟨h.smooth.mono fun p hp => ⟨hp.1, fun h' => by rw [← hb h']; exact hp.2 h'⟩, fun s t h1 h2 => h.periodic s t h1 fun h' => by rw [← hb h']; exact h2 h', fun j hj p h1 h2 => h.bound j hj p h1 fun h' => by rw [← hb h']; exact h2 h'⟩
  obtain ⟨h, hh, hh'⟩ := exists_ifaceVal_tendsto (γ₀ := γ₀) hβ hμd (P := P') (h₀ := h₀) (S := S) (M := M) hr0 hr hP' (vx := vx) (vy := vy) (by
      filter_upwards [hneck, hrev] with i h3 h4 h5 p h6 h7
      obtain ⟨-, h8, n, h9⟩ := h3 h5
      rw [h8] at h7 ⊢
      rw [h9, h4 h5 p h6 h7, show ϑ i + n - p.2 = ϑ i - p.2 + n by ring, expPolar_add_int]) (by
      filter_upwards [hneck, hcm] with i h3 h4
      refine changeR (fun h => (h3 h).2.1) (h4.1.congr fun p _ _ => ?_)
      change vx i (expPolar p) - stdEnd (loopR γ₀) o.T o.k (cm i).1 ((cm i).2.2 + n' i) p = _
      rw [stdEnd_add_int]) (by
      filter_upwards [hneck, hcm] with i h3 h4
      refine changeR (fun h => (h3 h).2.1) (h4.2.1.congr fun p _ _ => ?_)
      change vy i (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (cm i).2.1 ((cm i).2.2 + n' i + o.k * ϑ i) p = _
      rw [add_right_comm, stdEnd_add_int])
    (Xp.change_constants hloop hk1 (w := fun i p => vx i (expPolar p)) lx hcx hm) (Xn.change_constants hloop hk2 (w := fun i p => vy i (expPolar p)) ly hcy hM')
  exact ⟨P', h, hP', hh, by filter_upwards [hh', hneck] with i h3 h4 using ⟨h3, rfl, h4⟩⟩

/-! ## 4. The hypotheses can be satisfied -/

/-- **Trivial cylinders satisfy `NearCyl`**, with one bound for the gradient, on every interval and for every `ρ ≥ 0`. -/
theorem exists_nearCyl_trivial (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) {Φ : Q → RN N} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Φ) (b : Bool) :
    ∃ B, ∀ (ρ : ℝ) (_ : 0 ≤ ρ) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (a₀ : ℝ), NearCyl J P Φ γ.1 b B ρ (cylI s₁ s₂) (fun p => sgn b * P.T * p.1 + a₀) fun p => γ.1 ((sgn b * P.k * p.2 : ℝ) : S1) := by
  have hloop : ContDiff ℝ ∞ (loopR (Φ ∘ γ.1)) := (hΦ.comp γ.2.smooth).contDiff
  have e : ∀ a₀ : ℝ, (fun p : ℝ × ℝ => ((sgn b * P.T * p.1 + a₀, Φ (γ.1 ((sgn b * P.k * p.2 : ℝ) : S1))) : Tgt N)) = stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) a₀ 0 := fun a₀ => funext fun p => by
    refine Prod.ext rfl ?_
    change Φ (γ.1 _) = Φ (γ.1 _)
    rw [cast_sgnK, add_zero]
  have hcyl : ∀ (a₀ s t : ℝ), stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) a₀ 0 (s, t) = stdCyl b P Φ γ.1 (a₀, 0) (s, t) := fun a₀ s t => by rw [stdCyl_eq, mul_zero]
  set Z := stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) 0 0 with hZ
  have hZs : ContDiff ℝ ∞ Z := contDiff_stdEnd hloop _ _ _ _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (0, 1))).exists_bound_of_continuousOn (hZs.continuous_fderiv (by simp)).continuousOn
  refine ⟨B, fun ρ hρ s₁ s₂ a₀ => ⟨(isJCyl_trivial hP hγ b a₀).mono fun x _ => ⟨WithBot.bot_lt_coe x, WithTop.coe_lt_top x⟩, fun p _ => ?_, fun s _ => ⟨(a₀, 0), fun t => ?_⟩⟩⟩
  · -- the derivative is that of `Z` at a point of `{0} × [0, 1]`
    have e1 : stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) a₀ 0 = fun x => Z (x + (-p.1, -(⌊p.2⌋ : ℝ))) + ((sgn b * P.T * p.1 + a₀, 0) : Tgt N) := funext fun x => by
      refine Prod.ext ?_ ?_
      · change sgn b * P.T * x.1 + a₀ = sgn b * P.T * (x.1 + -p.1) + 0 + (sgn b * P.T * p.1 + a₀); ring
      · change loopR (Φ ∘ γ.1) (sgnK b P.k * x.2 + 0) = loopR (Φ ∘ γ.1) (sgnK b P.k * (x.2 + -(⌊p.2⌋ : ℝ)) + 0) + 0
        have h := (show Function.Periodic (loopR (Φ ∘ γ.1)) 1 from loopR_per _).int_mul (sgnK b P.k * ⌊p.2⌋) (sgnK b P.k * (x.2 + -(⌊p.2⌋ : ℝ)))
        rw [add_zero, add_zero, add_zero, ← h]
        congr 1; push_cast; ring
    rw [e a₀, e1, fderiv_add_const, fderiv_comp_add_right]
    refine hB _ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 0 ≤ p.1 + -p.1; linarith
    · change 0 ≤ p.2 + -(⌊p.2⌋ : ℝ); linarith [Int.floor_le p.2]
    · change p.1 + -p.1 ≤ 0; linarith
    · change p.2 + -(⌊p.2⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one p.2]
  · have h1 := congrFun (e a₀) (s, t)
    simp only at h1
    rw [h1, hcyl, sub_self, norm_zero]; exact hρ

end Hol

end SFT
