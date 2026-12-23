import GWMemoir.P1Kv6
import GWMemoir.P1Kj5

/-!
# The coordinate change between a chart and the chart at a nearby smooth centre

Let `E` be an sc-Banach space, `π_a` a family of projections with `π_0 = id`, and

  `X(y, η) = y + η + N(y, η)`,   `Y(y, x) = x - y + M(y, x - y)`

with sc-smooth `N`, `M : E × E → E` vanishing at `(y₀, 0)`, such that `X(y, Y(y, x)) = x` for `x`
near `y` near `y₀`.  The maps

  `F(a, η) = (a, π_a X(y', η))`,   `G(a, x) = (a, π_a Y(y', x))`

are then inverse to each other between `{π_a η = η, |a| < s, ‖η‖ < r}` and an open subset of
`{π_a x = x, |a| < S, ‖x‖ < R}`.  The radius `r` depends on `y₀` only, not on the smooth point `y'`
near `y₀`; the point `(0, y₀)` lies in the image as soon as `y'` is near `y₀`.

* **`p1kv_uniform`**: this statement.
-/

set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section Abs

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : ScBanach} (π : P → E 0 →L[ℝ] E 0) (N M : (E.prod E) 0 → E 0)

local notation "SS" => ScBanach.prod (ScBanach.const P) E

/-- `X(y, η) = y + η + N(y, η)`. -/
def p1kvX (y η : E 0) : E 0 := y + η + N (y, η)

/-- `Y(y, x) = x - y + M(y, x - y)`. -/
def p1kvY (y x : E 0) : E 0 := x - y + M (y, x - y)

/-- `F(a, η) = (a, π_a X(y, η))`. -/
def p1kvFm (y : E 0) (s : (SS) 0) : (SS) 0 := (s.1, π s.1 (p1kvX N y s.2))

/-- `G(a, x) = (a, π_a Y(y, x))`. -/
def p1kvGm (y : E 0) (s : (SS) 0) : (SS) 0 := (s.1, π s.1 (p1kvY M y s.2))

/-- The points `(a, x)` with `π_a x = x`, `‖x‖ < R`, `|a| < S`. -/
def p1kvO (c R S : ℝ) : Set ((SS) 0) :=
  {x | ‖x.1‖ < c ∧ π x.1 x.2 = x.2 ∧ ‖x.2‖ < R ∧ ‖x.1‖ < S}

/-- The projections of an sc-smooth map are sc-smooth. -/
def P1kvPiS (c : ℝ) : Prop := ∀ V : Set ((SS) 0), IsOpen V → ∀ X : (SS) 0 → E 0,
  IsScSmooth (E := SS) (F := E) V X → (∀ s ∈ V, ‖s.1‖ < c) →
    IsScSmooth (E := SS) (F := E) V fun s : (SS) 0 => π s.1 (X s)

variable {π N M} {c : ℝ} (hc : 0 < c)
  (hπ0 : ∀ x, π 0 x = x) (hπi : ∀ a, ‖a‖ < c → ∀ x, π a (π a x) = π a x)
  (hπs : P1kvPiS π c)
  (hN : IsScSmooth univ N) (hM : IsScSmooth univ M)

include hN in
lemma p1kvX_cont : Continuous fun p : E 0 × E 0 => p1kvX N p.1 p.2 :=
  (continuous_fst.add continuous_snd).add
    ((continuousOn_univ.1 hN.isSc1.isSc0.continuousOn_base).comp
      (continuous_fst.prodMk continuous_snd))

include hM in
lemma p1kvY_cont : Continuous fun p : E 0 × E 0 => p1kvY M p.1 p.2 :=
  (continuous_snd.sub continuous_fst).add
    ((continuousOn_univ.1 hM.isSc1.isSc0.continuousOn_base).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst)))

variable (P) in
lemma isOpen_p1kvC (c : ℝ) : IsOpen {s : (SS) 0 | ‖s.1‖ < c} :=
  isOpen_lt continuous_fst.norm continuous_const

/-- `(a, x) ↦ N(y, f(a, x))` is sc-smooth for a smooth point `y`. -/
lemma p1kv_sm_pair {N : (E.prod E) 0 → E 0} (hN : IsScSmooth univ N) {y : E 0} (hy : y ∈ E.smooth)
    {V : Set ((SS) 0)} (hV : IsOpen V) {f : (SS) 0 → E 0} (hf : IsScSmooth V f) :
    IsScSmooth V fun s : (SS) 0 => N (y, f s) :=
  IsScSmooth.comp (F := E.prod E) (p1nsi_isScDomain hV) (isScDomain_univ _) hN
    ((p1kj_const hV hy).scPair (p1nsi_isScDomain hV) hf) (mapsTo_univ _ _)

include hπs hN in
lemma p1kvFm_smooth {y : E 0} (hy : y ∈ E.smooth) :
    IsScSmooth {s : (SS) 0 | ‖s.1‖ < c} (p1kvFm π N y) := by
  have hV := isOpen_p1kvC (E := E) P c
  have hVd := p1nsi_isScDomain hV
  have h2 : IsScSmooth (F := E) {s : (SS) 0 | ‖s.1‖ < c} fun s : (SS) 0 => s.2 :=
    (ScBanach.prodSndOp (ScBanach.const P) E).isScSmooth hVd
  have h1 : IsScSmooth (F := ScBanach.const P) {s : (SS) 0 | ‖s.1‖ < c} fun s : (SS) 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const P) E).isScSmooth hVd
  exact h1.scPair hVd (hπs _ hV _ ((((p1kj_const hV hy).add hVd h2)).add hVd
    (p1kv_sm_pair hN hy hV h2)) fun _ h => h)

include hπs hM in
lemma p1kvGm_smooth {y : E 0} (hy : y ∈ E.smooth) :
    IsScSmooth {s : (SS) 0 | ‖s.1‖ < c} (p1kvGm π M y) := by
  have hV := isOpen_p1kvC (E := E) P c
  have hVd := p1nsi_isScDomain hV
  have h2 : IsScSmooth (F := E) {s : (SS) 0 | ‖s.1‖ < c} fun s : (SS) 0 => s.2 :=
    (ScBanach.prodSndOp (ScBanach.const P) E).isScSmooth hVd
  have h1 : IsScSmooth (F := ScBanach.const P) {s : (SS) 0 | ‖s.1‖ < c} fun s : (SS) 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const P) E).isScSmooth hVd
  have h3 := h2.sub hVd (p1kj_const hV hy)
  exact h1.scPair hVd (hπs _ hV _ (h3.add hVd (p1kv_sm_pair hM hy hV h3)) fun _ h => h)

include hc hπ0 hπs in
/-- `(a, x) ↦ π_a x` is continuous at `(0, y₀)`. -/
lemma p1kv_pi_near (y₀ : E 0) {ε : ℝ} (hε : 0 < ε) : ∃ l > 0, ∃ s > 0, ∀ a x, ‖a‖ < s →
    ‖x - y₀‖ < l → ‖π a x - y₀‖ < ε := by
  have hV := isOpen_p1kvC (E := E) P c
  have h2 : IsScSmooth (F := E) {s : (SS) 0 | ‖s.1‖ < c} fun s : (SS) 0 => s.2 :=
    (ScBanach.prodSndOp (ScBanach.const P) E).isScSmooth (p1nsi_isScDomain hV)
  have h3 := (hπs _ hV _ h2 fun _ h => h).isSc1.isSc0.continuousOn_base
  have h4 : ContinuousAt (fun s : P × E 0 => π s.1 s.2) ((0 : P), y₀) :=
    h3.continuousAt (hV.mem_nhds (by
      change ‖(0 : P)‖ < c; rw [norm_zero]; exact hc))
  have h5 := h4.eventually (ball_mem_nhds _ hε)
  rw [nhds_prod_eq] at h5
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 h5
  obtain ⟨s, hs, ha⟩ := Metric.eventually_nhds_iff.1 ha
  obtain ⟨l, hl, hb⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨l, hl, s, hs, fun a x h1 h2 => ?_⟩
  have k := h (ha (by rwa [dist_zero_right])) (hb (by rwa [dist_eq_norm]))
  have k2 : dist (π a x) (π 0 y₀) < ε := k
  rw [hπ0, dist_eq_norm] at k2
  exact k2

/-- A map continuous at `(y₀, z₀)`, in terms of norms. -/
lemma p1kv_near2 {f : E 0 × E 0 → E 0} {y₀ z₀ w : E 0} (hf : Continuous f) (h0 : f (y₀, z₀) = w)
    {ε : ℝ} (hε : 0 < ε) : ∃ l > 0, ∀ y z, ‖y - y₀‖ < l → ‖z - z₀‖ < l → ‖f (y, z) - w‖ < ε := by
  have h5 := (hf.continuousAt (x := (y₀, z₀))).eventually (ball_mem_nhds _ hε)
  rw [nhds_prod_eq] at h5
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 h5
  obtain ⟨s, hs, ha⟩ := Metric.eventually_nhds_iff.1 ha
  obtain ⟨l, hl, hb⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨min s l, lt_min hs hl, fun y z h1 h2 => ?_⟩
  have k := h (ha (by rw [dist_eq_norm]; exact h1.trans_le (min_le_left _ _)))
    (hb (by rw [dist_eq_norm]; exact h2.trans_le (min_le_right _ _)))
  rw [h0, dist_eq_norm] at k
  exact k

variable {Sm : P → E 0 → E 0 → Prop} (hsym : ∀ {a x x'}, Sm a x x' → Sm a x' x)
  (htr : ∀ {a x x' x''}, Sm a x x' → Sm a x' x'' → Sm a x x'') {r₀ : ℝ}
  (S1 : ∀ {a x x'}, ‖a‖ < c → ‖x‖ < r₀ → ‖x'‖ < r₀ → ‖π a x‖ < r₀ → ‖π a x'‖ < r₀ → Sm a x x' →
    π a x = π a x')
  (S2 : ∀ {a x}, ‖a‖ < c → ‖x‖ < r₀ → ‖π a x‖ < r₀ → Sm a (π a x) x)

set_option maxHeartbeats 1000000 in
-- all radii are chosen at once
include hc hπ0 hπi hπs hN hM hsym htr S1 S2 in
/-- **The coordinate change with a radius which does not depend on the centre.** -/
theorem p1kv_uniform {R S : ℝ} (hR : R ≤ r₀) (hS : 0 < S) {y₀ : E 0} (hy₀ : ‖y₀‖ < R)
    (hN0 : N (y₀, 0) = 0)
    (hM0 : M (y₀, 0) = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hXY : ∀ y x, ‖y - y₀‖ < ρ → ‖x - y‖ < ρ → p1kvX N y (p1kvY M y x) = x) :
    ∃ e > 0, ∃ r > 0, r ≤ ρ ∧ ∀ y ∈ E.smooth, ‖y - y₀‖ < e →
      (∃ s₀ > 0, ∀ a η η', ‖a‖ < s₀ → ‖η‖ < ρ → ‖η'‖ < ρ →
        (Sm a (η + y) (η' + y) ↔ Sm a (p1kvX N y η) (p1kvX N y η'))) →
      ‖p1kvY M y y₀‖ < r ∧ p1kvX N y (p1kvY M y y₀) = y₀ ∧
      ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ →
        ∃ V' : Set ((SS) 0), IsOpen V' ∧ V' ⊆ {x | ‖x.1‖ < c} ∧
          (∀ x ∈ p1kvO π c r s, p1kvFm π N y x ∈ p1kvO π c R S ∧ p1kvFm π N y x ∈ V' ∧
            ‖p1kvX N y x.2‖ < r₀ ∧ ‖π x.1 (p1kvX N y x.2)‖ < r₀) ∧
          (∀ x ∈ V', x ∈ p1kvO π c R S → p1kvGm π M y x ∈ p1kvO π c r s) ∧
          (∀ x ∈ p1kvO π c r s, p1kvGm π M y (p1kvFm π N y x) = x) ∧
          ∀ x ∈ V', x ∈ p1kvO π c R S → p1kvFm π N y (p1kvGm π M y x) = x := by
  have cX := p1kvX_cont hN
  have cY := p1kvY_cont hM
  have hκ : 0 < R - ‖y₀‖ := sub_pos.2 hy₀
  have hκR : ∀ {z : E 0}, ‖z - y₀‖ < R - ‖y₀‖ → ‖z‖ < R := fun {z} h => by
    have := norm_add_le (z - y₀) y₀
    rw [sub_add_cancel] at this; linarith
  have hX0 : p1kvX N y₀ 0 = y₀ := by rw [p1kvX, hN0, add_zero, add_zero]
  have hY0 : p1kvY M y₀ y₀ = 0 := by rw [p1kvY, sub_self, hM0, add_zero]
  obtain ⟨l₀, hl₀, s₁, hs₁, H0⟩ := p1kv_pi_near hc hπ0 hπs y₀ hκ
  set m₀ := min l₀ (R - ‖y₀‖) with hm₀
  have hm₀' : 0 < m₀ := lt_min hl₀ hκ
  obtain ⟨l₁, hl₁, H1⟩ := p1kv_near2 cY hY0 (ε := min ρ (m₀ / 2)) (by positivity)
  set m₁ := min l₁ (min m₀ (ρ / 2)) with hm₁
  have hm₁' : 0 < m₁ := by positivity
  obtain ⟨l₂, hl₂, s₂, hs₂, H2⟩ := p1kv_pi_near hc hπ0 hπs y₀ hm₁'
  set m₂ := min l₂ m₀ with hm₂
  have hm₂' : 0 < m₂ := lt_min hl₂ hm₀'
  obtain ⟨l₃, hl₃, H3⟩ := p1kv_near2 cX hX0 hm₂'
  set r := min l₃ (min ρ (m₀ / 2)) with hr
  have hr' : 0 < r := by positivity
  obtain ⟨l₄, hl₄, H4⟩ := p1kv_near2 cY hY0 hr'
  refine ⟨min (min l₁ l₃) (min l₄ (min (ρ / 2) (m₀ / 2))), by positivity, r, hr',
    (min_le_right _ _).trans (min_le_left _ _), fun y hys hy hC => ?_⟩
  obtain ⟨s₀, hs₀, hC⟩ := hC
  have y1 : ‖y - y₀‖ < l₁ := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have y3 : ‖y - y₀‖ < l₃ := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have y4 : ‖y - y₀‖ < l₄ := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have y5 : ‖y - y₀‖ < ρ / 2 := hy.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have y6 : ‖y - y₀‖ < m₀ / 2 := hy.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have y7 : ‖y - y₀‖ < ρ := y5.trans (by linarith)
  have hYr : ‖p1kvY M y y₀‖ < r := by
    have := H4 y y₀ y4 (by rw [sub_self, norm_zero]; exact hl₄)
    rwa [sub_zero] at this
  refine ⟨hYr, hXY y y₀ y7 (by rw [norm_sub_rev]; exact y7), min (min s₁ s₂) (min s₀ (min S c)),
    by positivity, fun s hs hse => ?_⟩
  -- the facts on `X`, for small `η`
  have fX : ∀ η : E 0, ‖η‖ < r → ‖η‖ < ρ ∧ ‖p1kvX N y η - y₀‖ < m₂ ∧ ‖η + y - y₀‖ < m₀ :=
    fun η hη => by
      refine ⟨hη.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        H3 y η y3 (by rw [sub_zero]; exact hη.trans_le (min_le_left _ _)), ?_⟩
      have h1 : ‖η‖ < m₀ / 2 := hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := norm_add_le η (y - y₀)
      rw [← add_sub_assoc] at h2
      linarith
  -- the facts on `Y`, for `x` near `y₀`
  have fY : ∀ x : E 0, ‖x - y₀‖ < m₁ → ‖p1kvY M y x‖ < ρ ∧ ‖p1kvY M y x + y - y₀‖ < m₀ ∧
      p1kvX N y (p1kvY M y x) = x := fun x hx => by
    have h1 := H1 y x y1 (hx.trans_le (min_le_left _ _))
    rw [sub_zero] at h1
    refine ⟨h1.trans_le (min_le_left _ _), ?_, hXY y x y7 ?_⟩
    · have h2 := norm_add_le (p1kvY M y x) (y - y₀)
      rw [← add_sub_assoc] at h2
      have h3 := h1.trans_le (min_le_right _ _)
      linarith
    · have h2 := norm_sub_le_norm_sub_add_norm_sub x y₀ y
      have h3 := hx.trans_le ((min_le_right l₁ _).trans (min_le_right _ _))
      rw [norm_sub_rev y₀ y] at h2
      linarith
  -- the facts on `a`
  have fa : ∀ a : P, ‖a‖ < s → ‖a‖ < s₁ ∧ ‖a‖ < s₂ ∧ ‖a‖ < s₀ ∧ ‖a‖ < S ∧ ‖a‖ < c := fun a ha => by
    have h := ha.trans_le hse
    simp only [lt_min_iff] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
  have fm : ∀ {z : E 0}, ‖z - y₀‖ < m₀ → ‖z‖ < r₀ := fun h =>
    (hκR (h.trans_le (min_le_right _ _))).trans_le hR
  have fπ : ∀ {a : P} {z : E 0}, ‖a‖ < s₁ → ‖z - y₀‖ < m₀ → ‖π a z‖ < R := fun ha h =>
    hκR (H0 _ _ ha (h.trans_le (min_le_left _ _)))
  have hGs := (p1kvGm_smooth hπs hM hys).isSc1.isSc0.continuousOn_base
  have hV0 := isOpen_p1kvC (E := E) P c
  set V' : Set ((SS) 0) := ({x | ‖x.1‖ < c} ∩ p1kvGm π M y ⁻¹' {x | ‖x.2‖ < r}) ∩
    {x | ‖x.2 - y₀‖ < m₁ ∧ ‖x.1‖ < s} with hV'
  have hV'o : IsOpen V' := (hGs.isOpen_inter_preimage hV0
    (isOpen_lt continuous_snd.norm continuous_const)).inter
    ((isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))
  -- the first composition
  have hGF : ∀ x ∈ p1kvO π c r s, p1kvGm π M y (p1kvFm π N y x) = x := by
    rintro ⟨a, η⟩ ⟨ha, hp, hη, has⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := fa a has
    obtain ⟨b1, b2, b3⟩ := fX η hη
    have b4 := b2.trans_le (min_le_right l₂ m₀)
    have b5 : ‖π a (p1kvX N y η) - y₀‖ < m₁ := H2 _ _ a2 (b2.trans_le (min_le_left _ _))
    obtain ⟨c1, c2, c3⟩ := fY _ b5
    have q1 : Sm a (π a (p1kvX N y η)) (p1kvX N y η) := S2 a5 (fm b4) ((fπ a1 b4).trans_le hR)
    have q2 : Sm a (p1kvX N y (p1kvY M y (π a (p1kvX N y η)))) (p1kvX N y η) := by rw [c3]; exact q1
    have q3 := S1 a5 (fm c2) (fm b3) ((fπ a1 c2).trans_le hR) ((fπ a1 b3).trans_le hR)
      ((hC a _ _ a3 c1 b1).2 q2)
    rw [map_add, map_add] at q3
    exact Prod.ext rfl ((add_right_cancel q3).trans hp)
  refine ⟨V', hV'o, fun x hx => hx.1.1, fun x hx => ?_, fun x hx hxO => ?_, hGF, fun x hx hxO => ?_⟩
  · have hx' := hGF x hx
    obtain ⟨ha, hp, hη, has⟩ := hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := fa _ has
    obtain ⟨b1, b2, b3⟩ := fX _ hη
    have b4 := b2.trans_le (min_le_right l₂ m₀)
    refine ⟨⟨a5, hπi _ a5 _, fπ a1 b4, a4⟩, ⟨⟨a5, ?_⟩, H2 _ _ a2 (b2.trans_le (min_le_left _ _)),
      has⟩, fm b4, (fπ a1 b4).trans_le hR⟩
    rw [mem_preimage, hx']
    exact hη
  · exact ⟨hx.1.1, hπi _ hx.1.1 _, hx.1.2, hx.2.2⟩
  · obtain ⟨a, x⟩ := x
    obtain ⟨-, hp, -, -⟩ := hxO
    obtain ⟨⟨-, hη⟩, hm, has⟩ := hx
    replace hη : ‖π a (p1kvY M y x)‖ < r := hη
    replace hm : ‖x - y₀‖ < m₁ := hm
    replace hp : π a x = x := hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := fa a has
    obtain ⟨c1, c2, c3⟩ := fY _ hm
    obtain ⟨b1, b2, b3⟩ := fX _ hη
    have b4 := b2.trans_le (min_le_right l₂ m₀)
    have hx0 : ‖x - y₀‖ < m₀ := hm.trans_le ((min_le_right l₁ _).trans (min_le_left _ _))
    have e : π a (π a (p1kvY M y x) + y) = π a (p1kvY M y x + y) := by
      rw [map_add, map_add, hπi a a5]
    have q1 : Sm a (π a (p1kvY M y x) + y) (p1kvY M y x + y) := by
      have k1 := S2 a5 (fm b3) ((fπ a1 b3).trans_le hR)
      have k2 := S2 a5 (fm c2) ((fπ a1 c2).trans_le hR)
      rw [e] at k1
      exact htr (hsym k1) k2
    have q2 := (hC a _ _ a3 b1 c1).1 q1
    rw [c3] at q2
    have q3 := S1 a5 (fm b4) (fm hx0) ((fπ a1 b4).trans_le hR) ((fπ a1 hx0).trans_le hR) q2
    exact Prod.ext rfl (q3.trans hp)

end Abs

end GWMemoir
