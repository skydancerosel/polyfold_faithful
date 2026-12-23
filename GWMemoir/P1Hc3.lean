import GWMemoir.P1Hc2
import GWMemoir.P1UnA8

/-!
# The component of degree one and the automorphisms of the stable maps of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5,
for all stable maps `S → S²` of the class `(k, δ)`, `k ≥ 3`, `0 < δ ≤ 2π`, of arithmetic genus
zero with three marked points and of the class `[ℙ¹]`, not necessarily holomorphic.

* `p1hc_comb`: an integral weight invariant under a map of prime order without fixed points has a
  total weight divisible by the order.
* `p1hc_par_unique`: two parametrizations of a component by `S²` differ by an automorphism.
* **`p1hc_fix_three`**, **`p1hc_fix_one`**: an automorphism of a map is the identity on a component
  with three fixed points, and on a component of degree one with one fixed point.
* **`P1hcMain α x₀`**, **`p1hc_main`**: exactly one component, that of `x₀`, has the area of `S²`,
  all others have area zero, and all components are standard spheres.
* `P1hcMain.ghost_special`, **`P1hcMain.shape`**: the shapes of the domain.
* **`p1hc_aut`**, **`p1hc_iso_unique`**: every automorphism is the identity, and there is at most
  one isomorphism between two such maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. Sums over a finite set with a free action of prime order -/

/-- An integral weight which is invariant under a map of prime order `p` without fixed points has
a total weight divisible by `p`. -/
lemma p1hc_comb {W : Type*} (F : Finset W) (s : W → ℤ) (T : W → W) {p : ℕ} (hp : p.Prime)
    (hT : ∀ a ∈ F, T a ∈ F) (hTp : ∀ a ∈ F, T^[p] a = a) (hfix : ∀ a ∈ F, T a ≠ a)
    (hs : ∀ a ∈ F, s (T a) = s a) : (p : ℤ) ∣ ∑ a ∈ F, s a := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h := Finset.sum_comp (s := F) (fun c : ℤ => c) s
  rw [h]
  refine Finset.dvd_sum fun c _ => ?_
  rw [nsmul_eq_mul]
  refine Dvd.dvd.mul_right ?_ c
  set G := F.filter fun a => s a = c with hG
  have hTG : ∀ a ∈ G, T a ∈ G := fun a ha => by
    rw [hG, Finset.mem_filter] at ha ⊢
    exact ⟨hT a ha.1, (hs a ha.1).trans ha.2⟩
  let t : Function.End G := fun a => ⟨T a.1, hTG a.1 a.2⟩
  have hit : ∀ n : ℕ, ∀ a : G, ((t ^ n) a : W) = T^[n] a.1 := fun n => by
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ]
      exact ih (t a)
  have ht : t ^ p ^ 1 = 1 := by
    funext a
    apply Subtype.ext
    rw [pow_one, hit]
    exact hTp a.1 (Finset.mem_filter.1 a.2).1
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) ht
  have h2 : IsEmpty (fixedPoints t) :=
    ⟨fun a => hfix a.1.1 (Finset.mem_filter.1 a.1.2).1 (congrArg Subtype.val a.2)⟩
  rw [Fintype.card_eq_zero (α := fixedPoints t), Fintype.card_coe] at h1
  exact_mod_cast (Nat.modEq_zero_iff_dvd.1 h1)

/-! ## 2. Automorphisms of `S²` and parametrizations -/

/-- The identity of `S²`. -/
def p1hcId : HolAutS2 where
  φ := id
  ψ := id
  smooth_φ := contMDiff_id
  smooth_ψ := contMDiff_id
  left _ := rfl
  right _ := rfl
  holo y v := by rw [mfderiv_id]; rfl

lemma p1hc_aut_inj (Φ : HolAutS2) : Injective Φ.φ := LeftInverse.injective Φ.left

/-- An automorphism with three fixed points is the identity. -/
lemma p1hc_three (Φ : HolAutS2) {q : Fin 3 → S2} (hq : Injective q) (h : ∀ i, Φ.φ (q i) = q i) :
    ∀ y, Φ.φ y = y := by
  obtain ⟨p, hp⟩ := p1so_conf hq
  exact congrFun (p1iny_holAut_eq Φ p1hcId p fun i => by rw [hp, h]; rfl)

/-- The iterates of an automorphism are automorphisms. -/
lemma p1hc_iter (Φ : HolAutS2) (n : ℕ) : ∃ Ψ : HolAutS2, Ψ.φ = Φ.φ^[n] := by
  induction n with
  | zero => exact ⟨p1hcId, rfl⟩
  | succ n ih =>
    obtain ⟨Ψ, h⟩ := ih
    exact ⟨p1MAutComp Φ Ψ, by rw [iterate_succ, ← h]; rfl⟩

section Par

variable {m : ℕ} {X Y : NodalSurface m} {x x' : X.S} {g g' : S2 → X.S}

/-- **Two parametrizations of a component differ by an automorphism of `S²`.** -/
theorem p1hc_par_unique (h : P1soPar X x g) (h' : P1soPar X x' g')
    (hx : p1soK X x = p1soK X x') : ∃ Φ : HolAutS2, ∀ z, g z = g' (Φ.φ z) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hrr : range g = range g' := by rw [h.range_eq, h'.range_eq, p1soK_eq'.1 hx]
  -- inverses of parametrizations are smooth
  have key : ∀ {x : X.S} {g : S2 → X.S}, P1soPar X x g → ∃ k : X.S → S2, (∀ z, k (g z) = z) ∧
      (∀ y ∈ range g, g (k y) = y) ∧ ∀ y ∈ range g, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ k y := by
    intro x g h
    have hl : ∀ z, invFun g (g z) = z := leftInverse_invFun h.inj
    have hr : ∀ y ∈ range g, g (invFun g y) = y := by
      rintro _ ⟨z, rfl⟩; rw [hl]
    have hro : IsOpen (range g) := by rw [h.range_eq]; exact isOpen_connectedComponent
    have hemb : Topology.IsOpenEmbedding g :=
      ⟨(h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding, hro⟩
    refine ⟨invFun g, hl, hr, ?_⟩
    rintro _ ⟨z, rfl⟩
    refine p1so_inv_smooth (h.smooth z) (h.dinj z) ?_ (hl z) ?_
    · rw [ContinuousAt, hl, ← hemb.map_nhds_eq, tendsto_map'_iff]
      refine tendsto_id.congr fun z => (hl z).symm
    · filter_upwards [hro.mem_nhds (mem_range_self z)] with y hy using hr y hy
  obtain ⟨k, hk1, hk2, hk3⟩ := key h
  obtain ⟨k', hk1', hk2', hk3'⟩ := key h'
  have hg : ∀ z, g' (k' (g z)) = g z := fun z => hk2' _ (by rw [← hrr]; exact mem_range_self z)
  have hg' : ∀ z, g (k (g' z)) = g' z := fun z => hk2 _ (by rw [hrr]; exact mem_range_self z)
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z => k' (g z) := fun z =>
    ContMDiffAt.comp z (hk3' _ (by rw [← hrr]; exact mem_range_self z)) (h.smooth z)
  have hs' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z => k (g' z) := fun z =>
    ContMDiffAt.comp z (hk3 _ (by rw [hrr]; exact mem_range_self z)) (h'.smooth z)
  have hch : ∀ z v, p1soDg X g z v = p1soDg X g' (k' (g z)) (p1soDs (fun z => k' (g z)) z v) :=
    fun z v => by
      have h1 := mfderiv_comp z ((h'.smooth (k' (g z))).mdifferentiableAt (by simp))
        ((hs z).mdifferentiableAt (by simp))
      have h2 : g' ∘ (fun z => k' (g z)) = g := funext hg
      rw [h2] at h1
      exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h1
  refine ⟨⟨fun z => k' (g z), fun z => k (g' z), hs, hs', fun z => by rw [hg, hk1],
    fun z => by rw [hg', hk1'], fun z v => ?_⟩, fun z => (hg z).symm⟩
  apply h'.dinj (k' (g z))
  have e1 : p1soDg X g' (k' (g z)) (jStdMap (k' (g z)) (p1soDs (fun z => k' (g z)) z v)) =
      X.j.J (g' (k' (g z))) (p1soDg X g' (k' (g z)) (p1soDs (fun z => k' (g z)) z v)) :=
    h'.holo _ _
  have e2 : (X.j.J (g' (k' (g z))) : E2 →L[ℝ] E2) = X.j.J (g z) :=
    congrArg (fun y => (X.j.J y : E2 →L[ℝ] E2)) (hg z)
  have e3 : (X.j.J (g z) : E2 →L[ℝ] E2) (p1soDg X g' (k' (g z)) (p1soDs (fun z => k' (g z)) z v)) =
      X.j.J (g z) (p1soDg X g z v) := congrArg (X.j.J (g z) : E2 →L[ℝ] E2) (hch z v).symm
  exact ((e1.trans (congrArg (fun T : E2 →L[ℝ] E2 => T _) e2)).trans e3).trans
    ((h.holo z v).symm.trans (hch z (jStdMap z v)))

/-- Parametrizations are carried along by isomorphisms. -/
theorem p1hc_par_iso (f : X.Iso Y) (h : P1soPar X x g) : P1soPar Y (f.φ x) fun z => f.φ (g z) := by
  have hch : ∀ z v, p1soDg Y (fun z => f.φ (g z)) z v = p1hcDf f (g z) (p1soDg X g z v) :=
    fun z v => congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (mfderiv_comp z (f.φ.mdifferentiable (by simp) (g z))
        ((h.smooth z).mdifferentiableAt (by simp)))
  refine ⟨f.φ.contMDiff.comp h.smooth, f.φ.injective.comp h.inj, ?_, fun z v w hvw => ?_,
    fun z v => ?_⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, rfl⟩
      have := h.mem z
      rwa [← p1hc_comp_preimage f x] at this
    · obtain ⟨y', rfl⟩ := f.φ.surjective y
      have h1 : y' ∈ connectedComponent x := by rw [← p1hc_comp_preimage f x]; exact hy
      rw [← h.range_eq] at h1
      obtain ⟨z, rfl⟩ := h1
      exact ⟨z, rfl⟩
  · rw [hch, hch] at hvw
    exact h.dinj z (p1hc_Df_inj f _ hvw)
  · rw [hch, hch, h.holo, p1hc_Df_J]

/-- **Three fixed points on a component**: an automorphism of the surface with three fixed points
on a component parametrized by `S²` is the identity there. -/
theorem p1hc_fix_three (f : X.Iso X) (h : P1soPar X x g) {p : Fin 3 → X.S} (hp : Injective p)
    (hpx : ∀ i, p1soK X (p i) = p1soK X x) (hf : ∀ i, f.φ (p i) = p i) :
    ∀ y, p1soK X y = p1soK X x → f.φ y = y := by
  have hcov : ∀ y, p1soK X y = p1soK X x → ∃ z, g z = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← h.range_eq] at this
  have hfx : p1soK X (f.φ x) = p1soK X x := by
    have := (p1hc_K_iff f (p 0) x).2 (hpx 0)
    rw [hf 0] at this
    exact this.symm.trans (hpx 0)
  obtain ⟨Φ, hΦ⟩ := p1hc_par_unique (p1hc_par_iso f h) h hfx
  choose r hr using fun i => hcov _ (hpx i)
  have h1 := p1hc_three Φ (q := r) (fun i j e => hp (by rw [← hr, ← hr, e])) fun i =>
    h.inj (by rw [← hΦ, hr, hf])
  intro y hy
  obtain ⟨z, rfl⟩ := hcov y hy
  rw [hΦ, h1]

/-- **A component of degree one**: an automorphism `f` of the surface with `v ∘ f = v` and one fixed
point on a component where the area of `v` is that of `S²`, is the identity there.  A map `f ≠ 1`
would act on the preimage of a regular value with all orbits of the same length `j ≥ 2`, and `j`
would divide the degree. -/
theorem p1hc_fix_one (f : X.Iso X) (h : P1soPar X x g) {v : X.S → S2} {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hv : P1jcReg X k δ v)
    (hfv : ∀ y, v (f.φ y) = v y) (hA : X.area omS2 v x = p1soA) {a : X.S}
    (hax : p1soK X a = p1soK X x) (hfa : f.φ a = a) :
    ∀ y, p1soK X y = p1soK X x → f.φ y = y := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hcov : ∀ y, p1soK X y = p1soK X x → ∃ z, g z = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← h.range_eq] at this
  have hfx : p1soK X (f.φ x) = p1soK X x := by
    have := (p1hc_K_iff f a x).2 hax
    rw [hfa] at this
    exact this.symm.trans hax
  have hfK : ∀ y, p1soK X y = p1soK X x → p1soK X (f.φ y) = p1soK X x := fun y hy =>
    ((p1hc_K_iff f y x).2 hy).trans hfx
  obtain ⟨Φ, hΦ⟩ := p1hc_par_unique (p1hc_par_iso f h) h hfx
  obtain ⟨a', rfl⟩ := hcov a hax
  have ha' : Φ.φ a' = a' := h.inj (by rw [← hΦ, hfa])
  by_cases hid : ∀ z, Φ.φ z = z
  · intro y hy
    obtain ⟨z, rfl⟩ := hcov y hy
    rw [hΦ, hid]
  exfalso
  -- an iterate with a fixed point off `Fix Φ` is the identity
  have hthree : ∀ n z, Φ.φ z ≠ z → Φ.φ^[n] z = z → ∀ y, Φ.φ^[n] y = y := by
    intro n z hz hnz
    obtain ⟨Ψ, hΨ⟩ := p1hc_iter Φ n
    rw [← hΨ] at hnz ⊢
    refine p1hc_three Ψ (q := ![z, Φ.φ z, a']) (p1so_inj3 (Ne.symm hz) (fun e => ?_) fun e => ?_) ?_
    · exact hz (by rw [e, ha'])
    · exact hz (by rw [p1hc_aut_inj Φ (e.trans ha'.symm), ha'])
    · intro i
      fin_cases i
      · exact hnz
      · change Ψ.φ (Φ.φ z) = Φ.φ z
        rw [hΨ, ← iterate_succ_apply, iterate_succ_apply', ← hΨ, hnz]
      · change Ψ.φ a' = a'
        rw [hΨ]; exact iterate_fixed ha' n
  have hFix : {z | Φ.φ z = z}.Finite := by
    by_contra hinf
    have : Infinite {z | Φ.φ z = z} := Set.infinite_coe_iff.2 hinf
    let q : ℕ ↪ {z | Φ.φ z = z} := Infinite.natEmbedding _
    exact hid (p1hc_three Φ (q := fun i => (q i.val : S2))
      (fun i j e => Fin.ext (q.injective (Subtype.ext e))) fun i => (q i.val).2)
  -- a regular value which is not the value of a fixed point
  obtain ⟨q, hq, hqZ, -, hr⟩ := p1hc_exists_regular X.finite_nodalPts (p1hc_reg_C1 hk hv)
    (hFix.image fun z => v (g z))
  set C := connectedComponent x with hC
  have hf := p1hc_fib_finite hv.continuous (isClosed_connectedComponent (x := x)) hq (hr C)
  have hF : ∀ y, y ∈ hf.toFinset ↔ y ∈ C ∧ v y = q := fun y => hf.mem_toFinset
  set F := hf.toFinset with hFdef
  have hdeg := p1hc_degree (hv.adm hk hδ hδ') hv.continuous isOpen_connectedComponent
    isClosed_connectedComponent hq (hr C) hF
  rw [p1jc_T_one, hA] at hdeg
  have hone : ∑ y ∈ F, (p1hcSgn X v y : ℤ) = 1 := by
    have h1 := mul_right_cancel₀ p1soA_pos.ne' ((one_mul p1soA).trans hdeg)
    exact_mod_cast h1.symm
  have hTF : ∀ y ∈ F, f.φ y ∈ F := fun y hy => by
    obtain ⟨h1, h2⟩ := (hF y).1 hy
    exact (hF _).2 ⟨p1soK_eq.1 (hfK y (p1soK_eq.2 h1)), by rw [hfv, h2]⟩
  have hsT : ∀ y ∈ F, (p1hcSgn X v (f.φ y) : ℤ) = p1hcSgn X v y := fun y hy => by
    obtain ⟨h1, h2⟩ := (hF _).1 (hTF y hy)
    have h3 := (hr C _ h1 h2).1.self_of_nhds.mdifferentiableAt one_ne_zero
    rw [← p1hc_sgn_comp f h3]
    congr 2
    exact funext hfv
  have hitg : ∀ n z, f.φ^[n] (g z) = g (Φ.φ^[n] z) := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [iterate_succ_apply, hΦ, ih, ← iterate_succ_apply]
  have hrep : ∀ y ∈ F, ∃ z, g z = y ∧ Φ.φ z ≠ z := fun y hy => by
    obtain ⟨h1, h2⟩ := (hF y).1 hy
    obtain ⟨z, rfl⟩ := hcov y (p1soK_eq.2 h1)
    exact ⟨z, rfl, fun e => hqZ ⟨z, e, h2⟩⟩
  obtain ⟨y₀, hy₀⟩ : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hone
    exact zero_ne_one hone
  obtain ⟨z₀, rfl, hz₀⟩ := hrep y₀ hy₀
  -- the period
  have hitF : ∀ n, f.φ^[n] (g z₀) ∈ F := fun n => by
    induction n with
    | zero => exact hy₀
    | succ n ih => rw [iterate_succ_apply']; exact hTF _ ih
  have hper : g z₀ ∈ periodicPts f.φ := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite
      fun n : ℕ => (⟨f.φ^[n] (g z₀), hitF n⟩ : F)
    have e' : f.φ^[i] (g z₀) = f.φ^[j] (g z₀) := congrArg Subtype.val e
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact mem_periodicPts.2 ⟨j - i, by omega, (iterate_cancel f.φ.injective e'.symm)⟩
    · exact mem_periodicPts.2 ⟨i - j, by omega, (iterate_cancel f.φ.injective e')⟩
  set j := minimalPeriod f.φ (g z₀) with hj
  have hj0 : 0 < j := minimalPeriod_pos_of_mem_periodicPts hper
  have hj1 : j ≠ 1 := fun e => by
    have h1 : f.φ (g z₀) = g z₀ := by
      have := isPeriodicPt_minimalPeriod f.φ (g z₀)
      rw [← hj, e] at this
      exact this
    rw [hΦ] at h1
    exact hz₀ (h.inj h1)
  have hjz : Φ.φ^[j] z₀ = z₀ := h.inj (by
    rw [← hitg]; exact isPeriodicPt_minimalPeriod f.φ (g z₀))
  have hjid := hthree j z₀ hz₀ hjz
  obtain ⟨p, hp, l, hl⟩ := Nat.exists_prime_and_dvd hj1
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun e => by
    rw [hl, e, mul_zero] at hj0; exact lt_irrefl _ hj0
  have hllt : l < j := by rw [hl]; exact lt_mul_left hl0 hp.one_lt
  have hTl : ∀ y ∈ F, f.φ^[l] y ∈ F := fun y hy => by
    clear hl hl0 hllt
    induction l with
    | zero => exact hy
    | succ n ih => rw [iterate_succ_apply']; exact hTF _ ih
  have hdvd := p1hc_comb F (fun y => (p1hcSgn X v y : ℤ)) (f.φ^[l]) hp hTl (fun y hy => ?_)
    (fun y hy e => ?_) (fun y hy => ?_)
  · rw [hone] at hdvd
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hdvd)
  · obtain ⟨z, rfl, -⟩ := hrep y hy
    rw [← iterate_mul, mul_comm, ← hl, hitg, hjid]
  · obtain ⟨z, rfl, hz⟩ := hrep y hy
    rw [hitg] at e
    have h1 := hthree l z hz (h.inj e) z₀
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl0.ne' hllt (by
      change f.φ^[l] (g z₀) = g z₀
      rw [hitg, h1])
  · clear hl hl0 hllt hTl
    induction l with
    | zero => rfl
    | succ n ih =>
      have h1 : ∀ n, f.φ^[n] y ∈ F := fun n => by
        induction n with
        | zero => exact hy
        | succ n ih => rw [iterate_succ_apply']; exact hTF _ ih
      rw [iterate_succ_apply', hsT _ (h1 n)]
      exact ih

end Par

/-! ## 3. The component of degree one -/

section Main

variable {k : ℕ} {δ : ℝ} {α β : StableMap omS2 3 k δ}

/-- **The main component** of a stable map: the component of `x₀` has the area of `S²`, all other
components have area zero, and every component is parametrized by the standard sphere. -/
structure P1hcMain (α : StableMap omS2 3 k δ) (x₀ : α.dom.S) : Prop where
  main : α.dom.area omS2 α.u x₀ = p1soA
  ghost : ∀ x, p1soK α.dom x ≠ p1soK α.dom x₀ → α.dom.area omS2 α.u x = 0
  par : ∀ x, ∃ g, P1soPar α.dom x g

/-- **Exactly one component has degree one, all others have degree zero.** -/
theorem p1hc_main (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hg : α.dom.arithGenus = 0)
    (hcl : P1soClass α.dom α.u) : ∃ x₀, P1hcMain α x₀ := by
  classical
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  have hsum : ∑ C : ConnectedComponents α.dom.S, α.dom.area omS2 α.u C.out = p1soA := by
    rw [← finsum_eq_sum_of_fintype]; exact hcl
  have hge : ∀ x, α.dom.area omS2 α.u x ≠ 0 → p1soA ≤ α.dom.area omS2 α.u x := fun x hx => by
    obtain ⟨n, hn⟩ := p1hc_area_int hk hδ hδ' (p1jc_reg α) x
    have h0 := α.area_nonneg x
    rw [hn] at hx h0 ⊢
    have h1 : (0 : ℝ) < n := by
      by_contra h
      push Not at h
      exact hx (le_antisymm (mul_nonpos_of_nonpos_of_nonneg h p1soA_pos.le) h0)
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast Int.cast_pos.1 h1
    exact le_mul_of_one_le_left p1soA_pos.le h2
  obtain ⟨C₀, -, hC₀⟩ : ∃ C ∈ (Finset.univ : Finset (ConnectedComponents α.dom.S)),
      α.dom.area omS2 α.u C.out ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact p1soA_pos.ne')
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun C : ConnectedComponents α.dom.S => α.dom.area omS2 α.u C.out) (Finset.mem_univ C₀)
  rw [hsum] at hsplit
  have hnn : ∀ C ∈ Finset.univ.erase C₀, 0 ≤ α.dom.area omS2 α.u (Quotient.out C) :=
    fun C _ => α.area_nonneg _
  have hrest := Finset.sum_nonneg hnn
  have hz : ∑ C ∈ Finset.univ.erase C₀, α.dom.area omS2 α.u C.out = 0 :=
    le_antisymm (by have := hge _ hC₀; linarith) hrest
  refine ⟨C₀.out, by rw [hz, add_zero] at hsplit; exact hsplit,
    fun x hx => ?_, fun x => ?_⟩
  · rw [p1soK_out] at hx
    rw [← p1so_area_congr_comp (u := α.u) (p1so_out_comp x)]
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz _ (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩)
  · obtain ⟨g, h⟩ := p1ua_unif 3 α.dom _ ((p1so_tree α.dom hg).2 (p1soK α.dom x))
    exact ⟨g, h.smooth, h.inj, h.range_eq.trans (p1so_out_comp x), h.dinj, h.holo⟩

namespace P1hcMain

variable {x₀ : α.dom.S} (H : P1hcMain α x₀)

include H

/-- The main component is unique. -/
lemma unique {x₁ : α.dom.S} (h : α.dom.area omS2 α.u x₁ ≠ 0) :
    p1soK α.dom x₁ = p1soK α.dom x₀ := by
  by_contra hne
  exact h (H.ghost _ hne)

/-- **A component of degree zero has at least three special points.** -/
theorem ghost_special (x : α.dom.S) (hx : p1soK α.dom x ≠ p1soK α.dom x₀) :
    3 ≤ p1soSp α.dom (p1soK α.dom x) := by
  obtain ⟨g, h⟩ := H.par x
  by_contra hlt
  have h1 : α.dom.IsUnstableComponent x := Or.inl ⟨h.simplyConnected, by
    have e : α.dom.special ∩ connectedComponent x =
        α.dom.special ∩ {y | p1soK α.dom y = p1soK α.dom x} := by
      ext y
      simp only [mem_inter_iff, and_congr_right_iff]
      exact fun _ => p1soK_eq.symm
    rw [e]
    change p1soSp α.dom (p1soK α.dom x) ≤ 2
    omega⟩
  have h2 := α.stable x h1
  rw [H.ghost x hx] at h2
  exact lt_irrefl _ h2

/-- **The shapes of the domain**: smooth, one node with one marked point on the main component, one
node with none, or a chain of three components. -/
theorem shape (hg : α.dom.arithGenus = 0) :
    P1soShS α.dom x₀ ∨ (∃ i a b, P1soShN α.dom x₀ i a b) ∨ (∃ a b, P1soShT α.dom x₀ a b) ∨
      ∃ i a b c d, P1soShC α.dom x₀ i a b c d :=
  p1so_shape α.dom x₀ hg fun C hC => by
    rw [← p1soK_out C] at hC ⊢
    exact H.ghost_special _ hC

/-- Isomorphisms carry the main component to the main component. -/
theorem of_iso (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (f : α.Iso β) :
    P1hcMain β (f.φ.φ x₀) := by
  have ha : ∀ x, α.dom.area omS2 α.u x = β.dom.area omS2 β.u (f.φ.φ x) := fun x => by
    rw [← p1hc_area_comp f.φ hk hδ hδ' (p1jc_reg β) x]
    congr 1
    exact funext fun y => (f.comm y).symm
  refine ⟨by rw [← ha, H.main], fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    exact (ha x).symm.trans (H.ghost x fun h => hy ((p1hc_K_iff f.φ x x₀).2 h))
  · obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    obtain ⟨g, hg⟩ := H.par x
    exact ⟨_, p1hc_par_iso f.φ hg⟩

end P1hcMain

/-! ## 4. Automorphisms -/

/-- **Trivial isotropy.**  Every automorphism of a stable map of the class `[ℙ¹]` with three marked
points and arithmetic genus zero is the identity. -/
theorem p1hc_aut (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hg : α.dom.arithGenus = 0)
    (hcl : P1soClass α.dom α.u) (f : α.Iso α) : f = StableMap.Iso.refl α := by
  obtain ⟨x₀, H⟩ := p1hc_main hk hδ hδ' hg hcl
  suffices h : ∀ y, f.φ.φ y = y from StableMap.Iso.ext h
  have hK : ∀ y, p1soK α.dom y = p1soK α.dom x₀ → p1soK α.dom (f.φ.φ y) = p1soK α.dom x₀ :=
    fun y hy => ((p1hc_K_iff f.φ y x₀).2 hy).trans
      (H.unique (by rw [(H.of_iso hk hδ hδ' f).main]; exact p1soA_pos.ne'))
  have hK' : ∀ y, p1soK α.dom (f.φ.φ y) = p1soK α.dom x₀ → p1soK α.dom y = p1soK α.dom x₀ :=
    fun y hy => (p1hc_K_iff f.φ y x₀).1 (hy.trans (hK x₀ rfl).symm)
  have hN : ∀ a b, s(a, b) ∈ α.dom.nodes → s(f.φ.φ a, f.φ.φ b) ∈ α.dom.nodes := fun a b hab => by
    have := mem_image_of_mem (Sym2.map f.φ.φ) hab
    rwa [f.φ.nodes, Sym2.map_mk] at this
  obtain ⟨g₀, hg₀⟩ := H.par x₀
  have hmain : ∀ a, p1soK α.dom a = p1soK α.dom x₀ → f.φ.φ a = a →
      ∀ y, p1soK α.dom y = p1soK α.dom x₀ → f.φ.φ y = y := fun a ha hfa =>
    p1hc_fix_one f.φ hg₀ hk hδ hδ' (p1jc_reg α) f.comm H.main ha hfa
  have hthree : ∀ (x p q r : α.dom.S), p ≠ q → p ≠ r → q ≠ r → p1soK α.dom p = p1soK α.dom x →
      p1soK α.dom q = p1soK α.dom x → p1soK α.dom r = p1soK α.dom x → f.φ.φ p = p →
      f.φ.φ q = q → f.φ.φ r = r → ∀ y, p1soK α.dom y = p1soK α.dom x → f.φ.φ y = y := by
    intro x p q r h1 h2 h3 hp hq hr fp fq fr
    obtain ⟨g, hg⟩ := H.par x
    exact p1hc_fix_three f.φ hg (p := ![p, q, r]) (p1so_inj3 h1 h2 h3)
      (fun i => by fin_cases i <;> assumption) fun i => by fin_cases i <;> assumption
  have hmm : ∀ i j : Fin 3, i ≠ j → α.dom.marked i ≠ α.dom.marked j := fun i j hij e =>
    hij (α.dom.marked.injective e)
  have hmn : ∀ i {p : Sym2 α.dom.S} {x : α.dom.S}, p ∈ α.dom.nodes → x ∈ p → α.dom.marked i ≠ x :=
    fun i p x hp hx e => α.dom.marked_not_nodal i p hp (by rw [e]; exact hx)
  have hfm := f.φ.marked
  have hoth : ∀ i : Fin 3, ∃ j l, j ≠ i ∧ l ≠ i ∧ j ≠ l := by decide
  -- one node
  have hone : ∀ a b, α.dom.nodes = {s(a, b)} → p1soK α.dom a = p1soK α.dom x₀ →
      p1soK α.dom b ≠ p1soK α.dom x₀ → f.φ.φ a = a ∧ f.φ.φ b = b := by
    intro a b hn ha hb
    have h1 := hN a b (by rw [hn]; rfl)
    rw [hn, mem_singleton_iff, Sym2.eq_iff] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (by rw [← h1.1]; exact hK a ha) hb
  rcases H.shape hg with ⟨-, hc⟩ | ⟨i, a, b, hn, ha, hb, hc, -, hj⟩ | ⟨a, b, hn, ha, hb, hc, hj⟩ |
    ⟨i, a, b, c, d, hn, ha, hb, hd, hdb, hcb, hbc, hc, hi, hj⟩
  · exact fun y => hmain _ (hc (α.dom.marked 0)) (hfm 0) y (hc y)
  · obtain ⟨fa, fb⟩ := hone a b hn ha hb
    have hab : s(a, b) ∈ α.dom.nodes := by rw [hn]; rfl
    obtain ⟨j, l, hji, hli, hjl⟩ := hoth i
    intro y
    rcases hc y with h | h
    · exact hmain a ha fa y h
    · exact hthree b _ _ b (hmm j l hjl) (hmn j hab (Sym2.mem_mk_right _ _))
        (hmn l hab (Sym2.mem_mk_right _ _)) (hj j hji) (hj l hli) rfl (hfm j) (hfm l) fb y h
  · obtain ⟨fa, fb⟩ := hone a b hn ha hb
    intro y
    rcases hc y with h | h
    · exact hmain a ha fa y h
    · exact hthree b _ _ _ (hmm 0 1 (by decide)) (hmm 0 2 (by decide)) (hmm 1 2 (by decide))
        (hj 0) (hj 1) (hj 2) (hfm 0) (hfm 1) (hfm 2) y h
  · have hab : s(a, b) ∈ α.dom.nodes := by rw [hn]; exact Or.inl rfl
    have hcd : s(c, d) ∈ α.dom.nodes := by rw [hn]; exact Or.inr rfl
    have h1 := hN a b hab
    have h2 := hN c d hcd
    rw [hn, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff, Sym2.eq_iff] at h1 h2
    have hfa := hK a ha
    have fab : f.φ.φ a = a ∧ f.φ.φ b = b := by
      rcases h1 with (h1 | h1) | (h1 | h1)
      · exact h1
      · exact absurd (by rw [← h1.1]; exact hfa) hb
      · exact absurd (by rw [← hcb, ← h1.1]; exact hfa) hb
      · exact absurd (by rw [← h1.1]; exact hfa) hd
    have hfc : p1soK α.dom (f.φ.φ c) = p1soK α.dom b := by
      have := (p1hc_K_iff f.φ c b).2 hcb
      rwa [fab.2] at this
    have fcd : f.φ.φ c = c ∧ f.φ.φ d = d := by
      rcases h2 with (h2 | h2) | (h2 | h2)
      · exact absurd (by rw [← hfc, h2.1, ha]) hb
      · exact absurd (f.φ.φ.injective (h2.1.trans fab.2.symm)) (Ne.symm hbc)
      · exact h2
      · exact absurd (by rw [← hfc, h2.1]) hdb
    obtain ⟨j, l, hji, hli, hjl⟩ := hoth i
    intro y
    rcases hc y with h | h | h
    · exact hmain a ha fab.1 y h
    · exact hthree b _ b c (hmn i hab (Sym2.mem_mk_right _ _)) (hmn i hcd (Sym2.mem_mk_left _ _))
        hbc hi rfl hcb (hfm i) fab.2 fcd.1 y h
    · exact hthree d _ _ d (hmm j l hjl) (hmn j hcd (Sym2.mem_mk_right _ _))
        (hmn l hcd (Sym2.mem_mk_right _ _)) (hj j hji) (hj l hli) rfl (hfm j) (hfm l) fcd.2 y h

/-- **There is at most one isomorphism** from a stable map of the class `[ℙ¹]` with three marked
points and arithmetic genus zero to another stable map. -/
theorem p1hc_iso_unique (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hg : α.dom.arithGenus = 0) (hcl : P1soClass α.dom α.u) (f g : α.Iso β) : f = g := by
  have h := p1hc_aut hk hδ hδ' hg hcl (f.trans g.symm)
  refine StableMap.Iso.ext fun x => ?_
  have h1 : g.φ.φ.symm (f.φ.φ x) = x := congrArg (fun e : α.Iso α => e.φ.φ x) h
  rw [← h1]
  exact ((g.φ.φ.apply_symm_apply _).trans (by rw [h1])).symm

/-- The weight of the space `P1zfMap` lies in `(0, 2π]`. -/
lemma p1hc_zfd : 0 < p1zfd ∧ p1zfd ≤ 2 * Real.pi := ⟨p1mob8CT.hδ0, (p1mob8CT.hδ 0).le⟩

/-- **The isotropy groups of the space of all stable maps are trivial.** -/
theorem p1hc_zf_aut (α : P1zfMap) (f : α.1.Iso α.1) : f = StableMap.Iso.refl α.1 :=
  p1hc_aut le_rfl p1hc_zfd.1 p1hc_zfd.2 α.2.1 α.2.2 f

/-- **Isomorphisms between the objects of the space of all stable maps are unique.** -/
instance p1hc_zf_iso (α β : P1zfMap) : Subsingleton (α.1.Iso β.1) :=
  ⟨p1hc_iso_unique le_rfl p1hc_zfd.1 p1hc_zfd.2 α.2.1 α.2.2⟩

end Main

end GWMemoir
