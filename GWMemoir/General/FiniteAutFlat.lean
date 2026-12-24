import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval

/-!
# The fundamental group of a closed flat surface is abelian

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 1.3 (p. 3): a component of genus one without special points is not stable.

Let `C` be a compact connected Hausdorff space with charts to `ℂ` whose transitions are locally
translations (for a Riemann surface: the primitives of a holomorphic form without zeros).  The
translations `T_t`, `t ∈ ℂ`, small in the charts, extend to an action of `(ℂ, +)` on `C` with open
orbits, which is therefore transitive.  Then `m(T_t p, y) = T_t y` is a continuous multiplication on
`C` with the unit `p`, and loops at `p` commute.

* `FlatAtlas C`: charts with transitions which are locally translations.
* `FlatAt`: a map `ℂ → C` which is a translation in the charts; `FlatAt.eqOn`: uniqueness.
* **`FlatAtlas.exists_action`**: the action of `(ℂ, +)`.
* **`comm_of_hSpace`**: the fundamental group of a space with a continuous multiplication with unit
  is abelian.
* **`FlatAtlas.fundamentalGroup_comm`**: the fundamental group of `C` is abelian.
-/

open scoped Topology unitInterval
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Multiplications with a unit -/

section HSpace

variable {C : Type*} [TopologicalSpace C]

lemma homotopic_cast {a b a' b' : C} (ha : a' = a) (hb : b' = b) {γ γ' : Path a b}
    (h : γ.Homotopic γ') : (γ.cast ha hb).Homotopic (γ'.cast ha hb) := by
  subst ha hb; exact h

/-- The identity of `[0, 1]` as a path. -/
def idPath : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩

/-- **Loops commute** at the unit of a continuous multiplication. -/
theorem comm_of_hSpace {p : C} (μ : C × C → C) (hμ : Continuous μ) (hl : ∀ y, μ (p, y) = y)
    (hr : ∀ x, μ (x, p) = x) (a b : FundamentalGroup C p) : a * b = b * a := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path p p, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a :=
    Quotient.exists_rep (FundamentalGroup.toPath a)
  obtain ⟨γ', rfl⟩ : ∃ γ : Path p p, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = b :=
    Quotient.exists_rep (FundamentalGroup.toPath b)
  have key : (γ'.trans γ).Homotopic (γ.trans γ') := by
    let H : C(I × I, C) := ⟨fun q => μ (γ q.1, γ' q.2), by fun_prop⟩
    have h00 : p = H (0, 0) := by simp [H, hl]
    have h11 : p = H (1, 1) := by simp [H, hl]
    let P : Path ((0, 0) : I × I) (1, 1) :=
      (idPath.prod (Path.refl 0)).trans ((Path.refl 1).prod idPath)
    let P' : Path ((0, 0) : I × I) (1, 1) :=
      ((Path.refl 0).prod idPath).trans (idPath.prod (Path.refl 1))
    have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have h1 : P.Homotopic P' := SimplyConnectedSpace.paths_homotopic P P'
    have h2 := homotopic_cast h00 h11 (h1.map H)
    have e : (P.map H.continuous).cast h00 h11 = γ.trans γ' := by
      ext t
      rw [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.trans_apply]
      split_ifs with h
      · change μ (γ _, γ' 0) = _
        rw [γ'.source, hr]; rfl
      · change μ (γ 1, γ' _) = _
        rw [γ.target, hl]; rfl
    have e' : (P'.map H.continuous).cast h00 h11 = γ'.trans γ := by
      ext t
      rw [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.trans_apply]
      split_ifs with h
      · change μ (γ 0, γ' _) = _
        rw [γ.source, hl]; rfl
      · change μ (γ _, γ' 1) = _
        rw [γ'.target, hr]; rfl
    have h3 := h2.symm
    exact e ▸ e' ▸ h3
  exact congrArg FundamentalGroup.fromPath (Quotient.sound key)

end HSpace

/-! ## 2. Flat charts and flat maps -/

/-- **Charts whose transitions are locally translations.** -/
structure FlatAtlas (C : Type*) [TopologicalSpace C] where
  /-- The chart around a point. -/
  e : C → OpenPartialHomeomorph C ℂ
  mem : ∀ q, q ∈ (e q).source
  trans : ∀ q q' z, z ∈ (e q).source → z ∈ (e q').source → ∃ c, ∀ᶠ w in 𝓝 z, e q w = e q' w + c

section Flat

variable {C : Type*} [TopologicalSpace C] (A : FlatAtlas C)

/-- `γ : ℂ → C` is a translation in the charts near `w`. -/
def FlatAt (γ : ℂ → C) (w : ℂ) : Prop :=
  ContinuousAt γ w ∧ ∀ q, γ w ∈ (A.e q).source →
    ∀ᶠ v in 𝓝 w, A.e q (γ v) = A.e q (γ w) + (v - w)

variable {A}

/-- It is enough to test one chart. -/
theorem flatAt_of_chart {γ : ℂ → C} {w : ℂ} (hc : ContinuousAt γ w) {q : C}
    (hq : γ w ∈ (A.e q).source) (h : ∀ᶠ v in 𝓝 w, A.e q (γ v) = A.e q (γ w) + (v - w)) :
    FlatAt A γ w := by
  refine ⟨hc, fun q' hq' => ?_⟩
  obtain ⟨c, hcc⟩ := A.trans q' q _ hq' hq
  have h1 := hcc.self_of_nhds
  filter_upwards [h, hc.eventually hcc] with v a b
  rw [b, a, h1]; ring

theorem FlatAt.congr {γ γ' : ℂ → C} {w : ℂ} (h : FlatAt A γ w) (hg : γ' =ᶠ[𝓝 w] γ) :
    FlatAt A γ' w := by
  have h0 := hg.self_of_nhds
  refine ⟨h.1.congr hg.symm, fun q hq => ?_⟩
  rw [h0] at hq ⊢
  filter_upwards [h.2 q hq, hg] with v a b
  rw [b, a]

theorem FlatAt.comp_add {γ : ℂ → C} {w s : ℂ} (h : FlatAt A γ (w + s)) :
    FlatAt A (fun v => γ (v + s)) w := by
  have hs : Tendsto (fun v : ℂ => v + s) (𝓝 w) (𝓝 (w + s)) :=
    (continuous_id.add continuous_const).continuousAt
  refine ⟨ContinuousAt.comp (g := γ) (f := fun v : ℂ => v + s) h.1 hs, fun q hq => ?_⟩
  filter_upwards [hs.eventually (h.2 q hq)] with v hv
  rw [hv]; ring

/-- The translations in a chart are flat. -/
theorem flatAt_symm {q : C} {c w : ℂ} (h : c + w ∈ (A.e q).target) :
    FlatAt A (fun v => (A.e q).symm (c + v)) w := by
  have hc : ContinuousAt (fun v : ℂ => c + v) w := (continuous_const.add continuous_id).continuousAt
  have h1 : ContinuousAt (fun v => (A.e q).symm (c + v)) w :=
    ContinuousAt.comp (g := (A.e q).symm) ((A.e q).continuousAt_symm h) hc
  refine flatAt_of_chart h1 ((A.e q).map_target h) ?_
  filter_upwards [hc.eventually ((A.e q).open_target.mem_nhds h)] with v hv
  rw [(A.e q).right_inv hv, (A.e q).right_inv h]; ring

/-- **Uniqueness of flat maps.** -/
theorem FlatAt.eqOn [T2Space C] {γ γ' : ℂ → C} {K : Set ℂ} (hK : IsPreconnected K)
    (h : ∀ w ∈ K, FlatAt A γ w) (h' : ∀ w ∈ K, FlatAt A γ' w) {w₀ : ℂ} (hw₀ : w₀ ∈ K)
    (h0 : γ w₀ = γ' w₀) : EqOn γ γ' K := by
  have hopen : ∀ w ∈ K, γ w = γ' w → ∀ᶠ v in 𝓝 w, γ v = γ' v := by
    intro w hw he
    have hq := A.mem (γ w)
    have hq' : γ' w ∈ (A.e (γ w)).source := he ▸ hq
    filter_upwards [(h w hw).2 _ hq, (h' w hw).2 _ hq',
      (h w hw).1.eventually ((A.e (γ w)).open_source.mem_nhds hq),
      (h' w hw).1.eventually ((A.e (γ w)).open_source.mem_nhds hq')] with v a b c d
    exact (A.e (γ w)).injOn c d (by rw [a, b, he])
  have h1 : K ⊆ interior {w | γ w = γ' w} := by
    refine hK.subset_of_closure_inter_subset isOpen_interior
      ⟨w₀, hw₀, mem_interior_iff_mem_nhds.2 (hopen w₀ hw₀ h0)⟩ fun w hw => ?_
    refine mem_interior_iff_mem_nhds.2 (hopen w hw.2 ?_)
    have h2 : ∃ᶠ v in 𝓝 w, γ v = γ' v :=
      (mem_closure_iff_frequently.1 hw.1).mono fun v hv =>
        interior_subset (s := {w | γ w = γ' w}) hv
    have hd : IsClosed {q : C × C | q.1 = q.2} := isClosed_diagonal
    exact hd.mem_of_frequently_of_tendsto h2 ((h w hw.2).1.prodMk (h' w hw.2).1)
  exact fun w hw => interior_subset (s := {w | γ w = γ' w}) (h1 hw)

/-! ## 3. The action -/

variable (A)

/-- **The small translations.** -/
theorem FlatAtlas.exists_small [CompactSpace C] [T2Space C] : ∃ ε > 0, ∃ S : ℂ → C → C,
    (∀ y, S 0 y = y) ∧ (∀ y, ∀ t ∈ ball (0 : ℂ) ε, FlatAt A (fun t => S t y) t) ∧
      ∀ y, ∀ t ∈ ball (0 : ℂ) ε, ContinuousAt (fun a : ℂ × C => S a.1 a.2) (t, y) := by
  have h1 : ∀ q, ∃ r > 0, ball (A.e q q) (2 * r) ⊆ (A.e q).target := fun q => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (A.e q).open_target _ ((A.e q).map_source (A.mem q))
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose r hr hrt using h1
  set N : C → Set C := fun q => (A.e q).source ∩ A.e q ⁻¹' ball (A.e q q) (r q) with hN
  have hNo : ∀ q, IsOpen (N q) := fun q => (A.e q).isOpen_inter_preimage isOpen_ball
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover N hNo fun y _ =>
    mem_iUnion.2 ⟨y, A.mem y, mem_ball_self (hr y)⟩
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ q ∈ T, ε ≤ r q := by
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ q ∈ T, ε ≤ r q) ∧ 0 < ε := by
      refine Eventually.and ((Finset.eventually_all T).2 fun q _ => ?_) self_mem_nhdsWithin
      exact (eventually_le_nhds (hr q)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h3, h4⟩ := h2.exists
    exact ⟨ε, h4, h3⟩
  have hex : ∀ y, ∃ q ∈ T, y ∈ N q := fun y => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hT (mem_univ y))
    obtain ⟨hqT, hq⟩ := mem_iUnion.1 hq
    exact ⟨q, hqT, hq⟩
  choose c hcT hcN using hex
  have htgt : ∀ q ∈ T, ∀ y ∈ N q, ∀ t ∈ ball (0 : ℂ) ε, A.e q y + t ∈ (A.e q).target := by
    intro q hq y hy t ht
    refine hrt q ?_
    have h2 := mem_ball.1 hy.2
    have h3 := mem_ball_zero_iff.1 ht
    have h4 := hεr q hq
    rw [mem_ball, dist_eq_norm] at *
    calc ‖A.e q y + t - A.e q q‖ = ‖(A.e q y - A.e q q) + t‖ := by congr 1; ring
      _ ≤ ‖A.e q y - A.e q q‖ + ‖t‖ := norm_add_le _ _
      _ < 2 * r q := by linarith
  set S : ℂ → C → C := fun t y => (A.e (c y)).symm (A.e (c y) y + t) with hS
  have hS0 : ∀ y, S 0 y = y := fun y => by
    simp only [hS, add_zero]; exact (A.e (c y)).left_inv (hcN y).1
  have hSf : ∀ y, ∀ t ∈ ball (0 : ℂ) ε, FlatAt A (fun t => S t y) t := fun y t ht =>
    flatAt_symm (htgt _ (hcT y) y (hcN y) t ht)
  have hSeq : ∀ q ∈ T, ∀ y ∈ N q, ∀ t ∈ ball (0 : ℂ) ε, S t y = (A.e q).symm (A.e q y + t) := by
    intro q hq y hy t ht
    exact FlatAt.eqOn (convex_ball (0 : ℂ) ε).isPreconnected (hSf y)
      (fun w hw => flatAt_symm (htgt q hq y hy w hw)) (mem_ball_self hε)
      (by rw [hS0, add_zero, (A.e q).left_inv hy.1]) ht
  refine ⟨ε, hε, S, hS0, hSf, fun y t ht => ?_⟩
  have hy := hcN y
  have h2 : ContinuousAt (fun a : ℂ × C => (A.e (c y)).symm (A.e (c y) a.2 + a.1)) (t, y) := by
    refine ContinuousAt.comp (g := (A.e (c y)).symm)
      ((A.e (c y)).continuousAt_symm (htgt _ (hcT y) y hy t ht)) ?_
    exact (((A.e (c y)).continuousAt hy.1).comp (x := (t, y)) continuousAt_snd).add continuousAt_fst
  refine h2.congr ?_
  filter_upwards [(isOpen_ball.prod (hNo (c y))).mem_nhds (⟨ht, hy⟩ : (t, y) ∈ _ ×ˢ _)] with a ha
  exact (hSeq _ (hcT y) _ ha.2 _ ha.1).symm

/-- **The translations form an action of `(ℂ, +)`** by flat maps. -/
theorem FlatAtlas.exists_action [CompactSpace C] [T2Space C] : ∃ T : ℂ → C → C,
    (∀ y, T 0 y = y) ∧ (∀ s t y, T s (T t y) = T (s + t) y) ∧
      (∀ y t, FlatAt A (fun t => T t y) t) ∧ Continuous fun a : ℂ × C => T a.1 a.2 := by
  obtain ⟨ε, hε, S, hS0, hSf, hSc⟩ := A.exists_small
  -- sums of small translations
  have hadd : ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ ball (0 : ℂ) ε, s + t ∈ ball (0 : ℂ) ε → ∀ y,
      S t (S s y) = S (s + t) y := by
    intro s hs t ht hst y
    have hK : IsPreconnected (ball (0 : ℂ) ε ∩ ball (-s) ε) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hmem : ∀ v : ℂ, v ∈ ball (-s) ε ↔ v + s ∈ ball (0 : ℂ) ε := fun v => by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_zero]
    have h1 := FlatAt.eqOn (A := A) (γ := fun v => S v (S s y)) (γ' := fun v => S (v + s) y) hK
      (fun w hw => hSf _ w hw.1) (fun w hw => (hSf y (w + s) ((hmem w).1 hw.2)).comp_add)
      (w₀ := 0) ⟨mem_ball_self hε, (hmem 0).2 (by rwa [zero_add])⟩
      (by rw [hS0, zero_add]) ⟨ht, (hmem t).2 (by rwa [add_comm])⟩
    dsimp only at h1
    rw [h1, add_comm]
  -- iterates of small translations
  have hnat : ∀ (n : ℕ) (u : ℂ), ‖(n : ℂ) * u‖ < ε → ‖u‖ < ε → ∀ y, (S u)^[n] y = S (n * u) y := by
    intro n
    induction n with
    | zero => intro u _ _ y; simp [hS0]
    | succ n ih =>
      intro u hnu hu y
      have h1 : ‖(n : ℂ) * u‖ ≤ ‖((n + 1 : ℕ) : ℂ) * u‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        omega
      rw [iterate_succ_apply', ih u (h1.trans_lt hnu) hu, hadd _ (by simpa using h1.trans_lt hnu) _
        (by simpa using hu)]
      · congr 1; push_cast; ring
      · have : (n : ℂ) * u + u = ((n + 1 : ℕ) : ℂ) * u := by push_cast; ring
        rw [this]; simpa using hnu
  -- the maps on large balls
  let B : ℕ → ℂ → C → C := fun n t => (S (t / n))^[n]
  have hB0 : ∀ n y, B n 0 y = y := fun n y => by
    have h1 : S (0 / (n : ℂ)) = id := funext fun y => by rw [zero_div, hS0]; rfl
    simp only [B, h1, iterate_id, id]
  have hball : ∀ (n : ℕ), 0 < n → ∀ t : ℂ, ‖t‖ < n * ε → ‖t / n‖ < ε := fun n hn t ht => by
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (by exact_mod_cast hn)]; linarith
  have hBf : ∀ (n : ℕ), 0 < n → ∀ y, ∀ t ∈ ball (0 : ℂ) (n * ε), FlatAt A (fun t => B n t y) t := by
    intro n hn y t ht
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h0 : FlatAt A (fun v => S (v + -t) (B n t y)) t :=
      (show FlatAt A (fun v => S v (B n t y)) (t + -t) by
        rw [add_neg_cancel]; exact hSf _ 0 (mem_ball_self hε)).comp_add
    refine h0.congr ?_
    have hd : ∀ᶠ v in 𝓝 t, ‖v + -t‖ < ε := by
      have h1 : ContinuousAt (fun v : ℂ => ‖v + -t‖) t := by fun_prop
      exact h1.eventually_lt continuousAt_const (by rw [add_neg_cancel, norm_zero]; exact hε)
    filter_upwards [isOpen_ball.mem_nhds ht, hd] with v hv hvt
    have ht' := hball n hn t (by simpa using ht)
    have hv' := hball n hn v (by simpa using hv)
    have hu : ‖(v + -t) / n‖ < ε := by
      refine hball n hn _ (hvt.trans_le ?_)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have e1 : t / n + (v + -t) / n = v / n := by field_simp; ring
    have e2 : (v + -t) / n + t / n = v / n := by field_simp; ring
    have h1 : S (v / n) = S ((v + -t) / n) ∘ S (t / n) := funext fun y => by
      rw [comp_apply, hadd _ (by simpa using ht') _ (by simpa using hu)
        (by rw [e1]; simpa using hv'), e1]
    have h2 : Function.Commute (S ((v + -t) / n)) (S (t / n)) := fun y => by
      rw [hadd _ (by simpa using ht') _ (by simpa using hu) (by rw [e1]; simpa using hv'),
        hadd _ (by simpa using hu) _ (by simpa using ht') (by rw [e2]; simpa using hv'), e1, e2]
    change (S (v / n))^[n] y = S (v + -t) ((S (t / n))^[n] y)
    rw [h1, h2.comp_iterate, comp_apply, hnat n _ (by rwa [mul_div_cancel₀ _ hn']) hu,
      mul_div_cancel₀ _ hn']
  -- the choice of `n`
  have hex : ∀ t : ℂ, ∃ n : ℕ, 0 < n ∧ ‖t‖ < n * ε := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (‖t‖ / ε)
    have h1 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    exact ⟨n, by exact_mod_cast h1, (div_lt_iff₀ hε).1 hn⟩
  choose n hn0 hn using hex
  have hBB : ∀ k l : ℕ, 0 < k → 0 < l → ∀ t : ℂ, ‖t‖ < k * ε → ‖t‖ < l * ε → ∀ y,
      B k t y = B l t y := by
    intro k l hk hl t h1 h2 y
    have hK : IsPreconnected (ball (0 : ℂ) (k * ε) ∩ ball 0 (l * ε)) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    exact FlatAt.eqOn (A := A) (γ := fun v => B k v y) (γ' := fun v => B l v y) hK
      (fun w hw => hBf k hk y w hw.1) (fun w hw => hBf l hl y w hw.2) (w₀ := 0)
      ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩
      (by rw [hB0, hB0]) ⟨by simpa using h1, by simpa using h2⟩
  let T : ℂ → C → C := fun t => B (n t) t
  have hTB : ∀ t₀ : ℂ, ∀ t ∈ ball (0 : ℂ) (n t₀ * ε), ∀ y, T t y = B (n t₀) t y := fun t₀ t ht y =>
    hBB _ _ (hn0 t) (hn0 t₀) t (hn t) (by simpa using ht) y
  have hmem : ∀ t, t ∈ ball (0 : ℂ) (n t * ε) := fun t => by simpa using hn t
  have hT0 : ∀ y, T 0 y = y := fun y => hB0 _ y
  have hTf : ∀ y t, FlatAt A (fun t => T t y) t := fun y t =>
    (hBf (n t) (hn0 t) y t (hmem t)).congr (by
      filter_upwards [isOpen_ball.mem_nhds (hmem t)] with v hv using hTB t v hv y)
  refine ⟨T, hT0, fun s t y => ?_, hTf, continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_⟩
  · exact FlatAt.eqOn (A := A) (γ := fun v => T v (T t y)) (γ' := fun v => T (v + t) y)
      isPreconnected_univ (fun w _ => hTf _ w) (fun w _ => (hTf y (w + t)).comp_add)
      (mem_univ (0 : ℂ)) (by rw [hT0, zero_add]) (mem_univ s)
  · have hit : ∀ k : ℕ, ContinuousAt (fun a : ℂ × C => (S (a.1 / n t))^[k] a.2) (t, y) := by
      intro k
      induction k with
      | zero => exact continuousAt_snd
      | succ k ih =>
        simp only [iterate_succ_apply']
        have h1 : ContinuousAt (fun a : ℂ × C => (a.1 / (n t : ℂ), (S (a.1 / n t))^[k] a.2))
            (t, y) := (continuousAt_fst.div_const _).prodMk ih
        exact ContinuousAt.comp (g := fun a : ℂ × C => S a.1 a.2)
          (f := fun a : ℂ × C => (a.1 / (n t : ℂ), (S (a.1 / n t))^[k] a.2))
          (hSc _ _ (by simpa using hball _ (hn0 t) t (hn t))) h1
    refine (hit (n t)).congr ?_
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds
      (show (t, y) ∈ Prod.fst ⁻¹' ball (0 : ℂ) (n t * ε) from hmem t)] with a ha
    exact (hTB t a.1 ha a.2).symm

/-- A flat map defined on `ℂ` is open. -/
theorem isOpenMap_of_flat {γ : ℂ → C} (h : ∀ t, FlatAt A γ t) : IsOpenMap γ := by
  refine IsOpenMap.of_nhds_le fun t U hU => ?_
  obtain ⟨hc, hf⟩ := h t
  set e := A.e (γ t) with he
  have hs := A.mem (γ t)
  have h1 : ∀ᶠ v in 𝓝 t, γ v ∈ U ∧ γ v ∈ e.source ∧ e (γ v) = e (γ t) + (v - t) :=
    (show ∀ᶠ v in 𝓝 t, γ v ∈ U from hU).and
      ((hc.eventually (e.open_source.mem_nhds hs)).and (hf _ hs))
  have h2 : ContinuousAt (fun x => t + (e x - e (γ t))) (γ t) :=
    continuousAt_const.add ((e.continuousAt hs).sub continuousAt_const)
  rw [ContinuousAt, sub_self, add_zero] at h2
  filter_upwards [h2.eventually h1, e.open_source.mem_nhds hs] with x ⟨a, b, c⟩ hx
  have h3 : γ (t + (e x - e (γ t))) = x := e.injOn b hx (by rw [c]; ring)
  rwa [h3] at a

include A in
/-- **The fundamental group of a closed connected flat surface is abelian.** -/
theorem FlatAtlas.fundamentalGroup_comm [CompactSpace C] [T2Space C] [ConnectedSpace C] (p : C)
    (a b : FundamentalGroup C p) : a * b = b * a := by
  obtain ⟨T, hT0, hTT, hTf, hTc⟩ := A.exists_action
  have hopen : ∀ y, IsOpenMap fun t => T t y := fun y => isOpenMap_of_flat A (hTf y)
  -- the action is transitive
  have htr : ∀ y, ∃ t, T t p = y := by
    have h1 : IsClopen (range fun t => T t p) := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_), (hopen p).isOpen_range⟩
      refine mem_of_superset ((hopen y).isOpen_range.mem_nhds ⟨0, hT0 y⟩) ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      refine hy ⟨-s + t, ?_⟩
      dsimp only at ht ⊢
      rw [← hTT, ht, hTT, neg_add_cancel, hT0]
    intro y
    have h2 := h1.eq_univ ⟨p, 0, hT0 p⟩
    have h3 : y ∈ range fun t => T t p := h2 ▸ mem_univ y
    exact h3
  choose τ hτ using htr
  have hwd : ∀ s t, T s p = T t p → ∀ y, T s y = T t y := fun s t h y => by
    rw [← hτ y, hTT, hTT, add_comm s, add_comm t, ← hTT, ← hTT, h]
  refine comm_of_hSpace (fun q : C × C => T (τ q.1) q.2) ?_ (fun y => ?_) (fun x => hτ x) a b
  · have hq : IsOpenQuotientMap (Prod.map (fun t => T t p) (id : C → C)) :=
      ⟨fun ⟨x, y⟩ => ⟨(τ x, y), Prod.ext (hτ x) rfl⟩,
        (hTc.comp (continuous_id.prodMk continuous_const)).prodMap continuous_id,
        (hopen p).prodMap IsOpenMap.id⟩
    refine hq.isQuotientMap.continuous_iff.2 (hTc.congr fun ⟨t, y⟩ => ?_)
    exact hwd _ _ (hτ (T t p)).symm y
  · exact (hwd (τ p) 0 (by rw [hτ, hT0]) y).trans (hT0 y)

end Flat

end GWMemoir.General
