import GWMemoir.P1Hi9

/-!
# Every stable map on the chain of three spheres lies in a chart at a twisted centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for the maps to `ℙ¹` of degree one with two nodes: the main sphere, a middle sphere with one
marked point and an end sphere with two.

* **`p1hi_sepC`**: the separation condition of `P1hhRad` with one constant for all centres near a
  given map of the main sphere; the sequences which move to the middle or to the end sphere are
  excluded by the area;
* **`p1hi_sigC`**: the slice condition for all twists with values in a compact set;
* **`p1hi_ok_unifC`**: the radius of the charts is bounded below along the centres of a stable map;
* **`p1hi_mem_chart_chain`**: every stable map on the chain is, up to an automorphism of the domain,
  a point of a chart at a twisted centre over `a₁ = a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))
local notation "𝕊" => p1jcSph jStd

/-! ## 1. Separation -/

section Sep

variable {f : S2 → S2} (h : P1hiRig f)

include h in
/-- **Separation with the constant of `f`**: for all twists `A` with the areas `∫ ω`, `0`, `0` whose
centre is near `f` on the main sphere the condition `sep` of `P1hhRad` holds with one constant `κ`;
only the bound of the gluing parameters depends on `A`. -/
theorem p1hi_sepC {ε : ℝ} (hε : 0 < ε) : ∃ κ > 0, ∀ A : P1hdTw chain3.X, P1hhCls A →
    (∀ z, dist (p1hhV A (NTSph.comp chain3.k 0 z)) (f z) ≤ κ) →
    ∃ t > 0, ∀ a₁ a₂ a₁' a₂' : ℂ, ‖a₁‖ < t → ‖a₂‖ < t → ‖a₁'‖ < t → ‖a₂'‖ < t →
      (a₁ = 0 ↔ a₁' = 0) → (a₂ = 0 ↔ a₂' = 0) → ∀ m : HolAutS2, m.φ (p1hhNd a₁) = p1hhNd a₁' →
        (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
          ∃ z, 2 * κ ≤ dist (p1hhX A a₁' a₂' (m.φ z)) (p1hhX A a₁ a₂ z) := by
  classical
  obtain ⟨τ, hτ, hsep⟩ := h.sep0 hε
  obtain ⟨τ', hτ', hosc⟩ := h.osc
  set κ := min (min (τ / 3) (τ' / 4)) (1 / 4) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have k1 : κ ≤ τ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ τ' / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ 1 / 4 := min_le_right _ _
  refine ⟨κ, hκ0, fun A hc hV => ?_⟩
  obtain ⟨ρ, hA⟩ := p1hh_exists_flat A
  -- `V` is not near a constant
  have hnc : ∀ (c : S2) (F : Finset S2),
      ¬ ∀ z, z ∉ F → dist (p1hhV A (NTSph.comp chain3.k 0 z)) c ≤ 2 * κ := fun c F h' => by
    obtain ⟨z, hz, h1⟩ := hosc c F
    have h2 := dist_triangle_left (f z) c (p1hhV A (NTSph.comp chain3.k 0 z))
    linarith [h' z hz, hV z]
  -- no sequences
  have nos : ∀ {l : Ultrafilter ℕ} {a₁ a₂ a₁' a₂' : ℕ → ℂ}, P1hhSeq l a₁ a₂ → P1hhSeq l a₁' a₂' →
      ∀ m : ℕ → HolAutS2, (∀ n, (m n).φ (p1hhNd (a₁ n)) = p1hhNd (a₁' n)) →
      (∀ n, ε < dist ((m n).φ (pt 0)) (pt 0) ∨ ε < dist ((m n).φ (pt 1)) (pt 1)) →
      (∀ n z, dist (p1hhX A (a₁' n) (a₂' n) ((m n).φ z)) (p1hhX A (a₁ n) (a₂ n) z) < 2 * κ) →
      False := by
    intro l a₁ a₂ a₁' a₂' hs hs' m hN hm hX
    have key : ∀ z ≠ pt 2, ∀ w,
        Tendsto (fun n => p1hhX A (a₁' n) (a₂' n) ((m n).φ z)) l (𝓝 w) →
        dist (p1hhV A (NTSph.comp chain3.k 0 z)) w ≤ 2 * κ := fun z hz w hw => by
      have h1 := hw.dist (p1hhX_limA hA hs (y := fun _ => z) tendsto_const_nhds hz)
      rw [dist_comm]
      exact le_of_tendsto h1 (Eventually.of_forall fun n => (hX n z).le)
    rcases p1hh_lim hA hs' m with ⟨φ, hφ⟩ | ⟨F, c, hF⟩ | ⟨F, v, ψ, hv0, hF⟩
    · have f2 : φ.φ (pt 2) = pt 2 :=
        tendsto_nhds_unique (hφ _ _ (p1hh_Nd_tendsto hs))
          ((p1hh_Nd_tendsto hs').congr fun n => (hN n).symm)
      have hVV : ∀ y, dist (p1hhV A (NTSph.comp chain3.k 0 y))
          (p1hhV A (NTSph.comp chain3.k 0 (φ.φ y))) ≤ 2 * κ := fun y => by
        by_cases hy : y = pt 2
        · rw [hy, f2, dist_self]; positivity
        · exact key y hy _ (p1hhX_limA hA hs' (hφ _ _ tendsto_const_nhds) fun e =>
            hy (p1prop_aut_injective φ (e.trans f2.symm)))
      have hmv : ε ≤ dist (φ.φ (pt 0)) (pt 0) ∨ ε ≤ dist (φ.φ (pt 1)) (pt 1) := by
        by_contra hc
        rw [not_or, not_le, not_le] at hc
        have e1 : ∀ p : S2, dist (φ.φ p) p < ε →
            ∀ᶠ n in (l : Filter ℕ), dist ((m n).φ p) p < ε := fun p hp =>
          ((hφ (fun _ => p) _ tendsto_const_nhds).dist tendsto_const_nhds).eventually
            (gt_mem_nhds hp)
        obtain ⟨n, h3, h4⟩ := ((e1 _ hc.1).and (e1 _ hc.2)).exists
        rcases hm n with h | h
        · exact absurd h3 (not_lt.2 h.le)
        · exact absurd h4 (not_lt.2 h.le)
      obtain ⟨z, hz⟩ := hsep φ f2 hmv
      have h1 := dist_triangle4 (f (φ.φ z)) (p1hhV A (NTSph.comp chain3.k 0 (φ.φ z)))
        (p1hhV A (NTSph.comp chain3.k 0 z)) (f z)
      have h3 := hV (φ.φ z)
      have h4 := hVV z
      rw [dist_comm] at h3 h4
      linarith [hV z]
    · refine hnc c (insert (pt 2) F) fun z hz => ?_
      rw [Finset.mem_insert, not_or] at hz
      exact key z hz.1 _ (hF z hz.2)
    · -- the area on the other spheres is `0`
      have hv := p1hhVv_smooth (A := A) 0
      have hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z =>
          p1hhV A (NTSph.comp chain3.k v (ψ.φ z)) := (p1hhVv_smooth v).comp ψ.smooth_φ
      have hall : ∀ z, dist (p1hhV A (NTSph.comp chain3.k 0 z))
          (p1hhV A (NTSph.comp chain3.k v (ψ.φ z))) ≤ 2 * κ := fun z => by
        have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
        have hD : Dense (((insert (pt 2) F : Finset S2) : Set S2)ᶜ) := by
          have := (dense_univ (X := S2)).sdiff_finset (insert (pt 2) F)
          rwa [← compl_eq_univ_sdiff] at this
        have hcl : IsClosed {z | dist (p1hhV A (NTSph.comp chain3.k 0 z))
            (p1hhV A (NTSph.comp chain3.k v (ψ.φ z))) ≤ 2 * κ} :=
          isClosed_le (hv.continuous.dist hw.continuous) continuous_const
        refine closure_minimal (s := (((insert (pt 2) F : Finset S2) : Set S2)ᶜ)) (fun z hz => ?_)
          hcl (hD z)
        have hz' : z ∉ insert (pt 2) F := fun h => hz h
        rw [Finset.mem_insert, not_or] at hz'
        exact key z hz'.1 _ (hF z hz'.2)
      have hA0 := (hc.val (pt 0)).1
      have h0 : (𝕊).area omS2 (fun w => p1hhV A (NTSph.comp chain3.k v w)) (pt 0) = 0 := by
        change Fin 3 at v
        fin_cases v
        · exact absurd rfl hv0
        · exact (hc.val (pt 0)).2.1
        · exact (hc.val (pt 0)).2.2
      have h1 := p1hh_area_near (X := 𝕊) (p1hf_sm_reg hv hA0) one_pos
        (by nlinarith [Real.pi_gt_three]) (pt 0) (fun y => (hw y).of_le (by simp))
        fun y _ => (hall y).trans_lt (by linarith)
      rw [hA0, p1hh_area_aut ψ (f := fun w => p1hhV A (NTSph.comp chain3.k v w))
        (fun z => (p1hhVv_smooth v z).of_le (by simp)) (pt 0) (pt 0), h0] at h1
      exact p1soA_pos.ne' h1
  -- the three types
  have key : ∀ T : ℂ → ℂ → Prop, ((∀ a b, T a b → a = 0) ∨ (∀ a b, T a b → a ≠ 0 ∧ b = 0) ∨
      ∀ a b, T a b → a ≠ 0 ∧ b ≠ 0) → ∃ t > 0, ∀ a₁ a₂ a₁' a₂' : ℂ, ‖a₁‖ < t → ‖a₂‖ < t →
        ‖a₁'‖ < t → ‖a₂'‖ < t → T a₁ a₂ → T a₁' a₂' →
          ∀ m : HolAutS2, m.φ (p1hhNd a₁) = p1hhNd a₁' →
          (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
            ∃ z, 2 * κ ≤ dist (p1hhX A a₁' a₂' (m.φ z)) (p1hhX A a₁ a₂ z) := by
    intro T hT
    by_contra hcon
    push Not at hcon
    choose a₁ a₂ a₁' a₂' h1 h2 h1' h2' hT1 hT2 m hN hd hX using fun n : ℕ =>
      hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    let l : Ultrafilter ℕ := Ultrafilter.of atTop
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
    have hs : ∀ {a b : ℕ → ℂ}, (∀ n, ‖a n‖ < 1 / ((n : ℝ) + 1)) →
        (∀ n, ‖b n‖ < 1 / ((n : ℝ) + 1)) → (∀ n, T (a n) (b n)) → P1hhSeq l a b :=
      fun {a b} ha hb hab =>
        { type := by
            rcases hT with h | h | h
            · exact Or.inl fun n => h _ _ (hab n)
            · exact Or.inr (Or.inl ⟨fun n => (h _ _ (hab n)).1, fun n => (h _ _ (hab n)).2⟩)
            · exact Or.inr (Or.inr ⟨fun n => (h _ _ (hab n)).1, fun n => (h _ _ (hab n)).2⟩)
          t₁ := squeeze_zero_norm (fun n => (ha n).le) ht
          t₂ := squeeze_zero_norm (fun n => (hb n).le) ht }
    exact nos (hs h1 h2 hT1) (hs h1' h2' hT2) m hN hd hX
  obtain ⟨t₁, ht₁, H1⟩ := key (fun a _ => a = 0) (Or.inl fun _ _ h => h)
  obtain ⟨t₂, ht₂, H2⟩ := key (fun a b => a ≠ 0 ∧ b = 0) (Or.inr (Or.inl fun _ _ h => h))
  obtain ⟨t₃, ht₃, H3⟩ := key (fun a b => a ≠ 0 ∧ b ≠ 0) (Or.inr (Or.inr fun _ _ h => h))
  refine ⟨min t₁ (min t₂ t₃), lt_min ht₁ (lt_min ht₂ ht₃), ?_⟩
  intro a₁ a₂ a₁' a₂' h1 h2 h1' h2' e1 e2 m hN hd
  have l1 : min t₁ (min t₂ t₃) ≤ t₁ := min_le_left _ _
  have l2 : min t₁ (min t₂ t₃) ≤ t₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min t₁ (min t₂ t₃) ≤ t₃ := (min_le_right _ _).trans (min_le_right _ _)
  by_cases k1 : a₁ = 0
  · exact H1 a₁ a₂ a₁' a₂' (h1.trans_le l1) (h2.trans_le l1) (h1'.trans_le l1)
      (h2'.trans_le l1) k1 (e1.1 k1) m hN hd
  · have k1' : a₁' ≠ 0 := fun h => k1 (e1.2 h)
    by_cases k2 : a₂ = 0
    · exact H2 a₁ a₂ a₁' a₂' (h1.trans_le l2) (h2.trans_le l2) (h1'.trans_le l2)
        (h2'.trans_le l2) ⟨k1, k2⟩ ⟨k1', e2.1 k2⟩ m hN hd
    · exact H3 a₁ a₂ a₁' a₂' (h1.trans_le l3) (h2.trans_le l3) (h1'.trans_le l3)
        (h2'.trans_le l3) ⟨k1, k2⟩ ⟨k1', fun h => k2 (e2.2 h)⟩ m hN hd

end Sep

/-! ## 2. Charts of a uniform size -/

section Size

variable (C : NTChart chain3 ntCentre3)

/-- **The slice condition of the charts at the twists of a compact set**, at a slice point `q` of the
main sphere. -/
theorem p1hi_sigC {q : S2} (hq : q ≠ pt 2) (hn : ‖ψm q‖ ≤ 2) {K : Set p1Conf3} (hK : IsCompact K)
    {u : chain3.X.S → S2} (hlow : P1hiLow (fun z => u (NTSph.comp chain3.k 0 z)) q) :
    ∃ ε > 0, ∃ r > 0, ∀ A : P1hdTw chain3.X, (∀ z, A.c z ∈ K) →
      ∀ x₀ : (ntEuSc C) 0, ‖x₀‖ < r → p1hhU C x₀ (NTSph.comp chain3.k 0 q) = q →
      A.act (p1hhU C x₀) = u →
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) q) ∧
      ∀ x : (ntEuSc C) 0, ‖x‖ < r → p1hhU C x (NTSph.comp chain3.k 0 q) = q →
        ∀ z : S2, dist z q ≤ ε →
        A.act (p1hhU C x) (NTSph.comp chain3.k 0 z) = p1hhV A (NTSph.comp chain3.k 0 q) → z = q := by
  obtain ⟨c, hc, t, ht, hlow⟩ := hlow
  obtain ⟨ε, hε, ε₁, hε₁, H⟩ := p1hi_sig_abs hq hK hc ht
  obtain ⟨r, hr, hfar⟩ := p1csg_exists_far4 C C.L ntocStd_ntCentre3 p1co_zero_mem_main hε₁
  have hN : ∀ x : (ntEuSc C) 0, ‖x‖ < r → p1hhU C x (NTSph.comp chain3.k 0 q) = q →
      P1hiNearId q ε₁ fun y : S2 => p1hhU C x (NTSph.comp chain3.k 0 y) := fun x hx hz => by
    obtain ⟨hcs, -, hrep, -⟩ := ntocEta_spec C x
    exact p1hi_near_of hn hz hq (hfar _ x.1 hcs hrep hx)
  refine ⟨ε, hε, r, hr, fun A hA x₀ hx₀ hz₀ hu => ?_⟩
  have hW := hN x₀ hx₀ hz₀
  have hu' : ∀ z : S2, p1Mob (A.c (NTSph.comp chain3.k 0 z))
      (p1hhU C x₀ (NTSph.comp chain3.k 0 z)) = u (NTSph.comp chain3.k 0 z) := fun z =>
    congrFun hu (NTSph.comp chain3.k 0 z)
  have huq : p1Mob (A.c (NTSph.comp chain3.k 0 q)) q = u (NTSph.comp chain3.k 0 q) :=
    (congrArg (p1Mob (A.c (NTSph.comp chain3.k 0 q))) hz₀.symm).trans (hu' q)
  obtain ⟨h1, h2⟩ := H (fun z => A.c (NTSph.comp chain3.k 0 z)) (p1hhCmp_smooth A 0)
    (fun z => hA _) _ hW (fun p hp => by
      have h3 := hlow p hp
      rw [huq, hu']; exact h3)
  have hV : ∀ z, p1hhV A (NTSph.comp chain3.k 0 z) = p1Mob (A.c (NTSph.comp chain3.k 0 z)) z :=
    p1hhV_main A
  refine ⟨?_, fun x hx hz z hzq hval => h2 _ (hN x hx hz) z hzq (hval.trans (hV q))⟩
  rw [funext hV]; exact h1

/-- **The radius of the charts on the chain is bounded below along the centres of a stable map.**
Let `u` be a map of class `(3, δ₀)` on the chain, of areas `∫ ω`, `0`, `0`, with the lower bound at
`e₀` and `e₁` and with different values at `e₀`, `e₁`, `e₂` of the main sphere; let `K` be a compact
set of triples.  There is `r₀ > 0` such that for every twist `A` with values in `K` with
`u = A · ex_{u₀}(η_{x₀})`, `‖x₀‖ < r₀`, the conditions `P1hhOK` of a chart at the centre `A · u₀` hold for
all radii `r ≤ r₀` of the sections and all small bounds `s` of the gluing parameters. -/
theorem p1hi_ok_unifC (hL : C.L = p1NLoc) (hst : P1csgStab C) {u : chain3.X.S → S2}
    (hreg : P1jcReg chain3.X 3 (C.δ 0) u)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : chain3.X.area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : chain3.X.area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0)
    (hl0 : P1hiLow (fun z => u (NTSph.comp chain3.k 0 z)) (pt 0))
    (hl1 : P1hiLow (fun z => u (NTSph.comp chain3.k 0 z)) (pt 1))
    (hval : Injective fun i : Fin 3 => u (NTSph.comp chain3.k 0 (pt i)))
    {K : Set p1Conf3} (hK : IsCompact K) :
    ∃ r₀ > 0, ∀ A : P1hdTw chain3.X, (∀ z, A.c z ∈ K) → ∀ x₀ : (ntEuSc C) 0, ‖x₀‖ < r₀ →
      A.act (p1hhU C x₀) = u → ∀ lab : Equiv.Perm (Fin 3),
      ∃ (s₁ s₀ : ℝ) (_ : 0 < s₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ s₀ →
        P1hhOK C { A := A, lab := lab, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  have hd := C.hδ0
  have hd' : C.δ 0 ≤ 2 * Real.pi := (C.hδ 0).le
  obtain ⟨r₁, h₁⟩ := p1co_exists_rad C hL p1Std
  have hsl : ∀ (x : (ntEuSc C) 0) (i : Fin 3), i ≠ 2 →
      p1hhU C x (NTSph.comp chain3.k 0 (pt i)) = pt i := fun x i hi => by
    fin_cases i
    · exact p1csg_cmp_of_zero C.L (hst.eta0 x)
    · exact p1csg_cmp_of_zero C.L (hst.eta1 x)
    · exact absurd rfl hi
  obtain ⟨ε₀, hε₀, r₂, hr₂, hsig0⟩ := p1hi_sigC C pt0_ne_pt2 p1hg_norm_psi_pt0 hK hl0
  obtain ⟨ε₁, hε₁, r₃, hr₃, hsig1⟩ := p1hi_sigC C p1np_pt1_ne_pt2 p1np_norm_psi_pt1.le hK hl1
  obtain ⟨c₀, hc₀, hfar0⟩ := p1hf_far_nhds pt0_ne_pt2
  obtain ⟨c₁, hc₁, hfar1⟩ := p1hf_far_nhds p1np_pt1_ne_pt2
  obtain ⟨ε₂, hε₂, hfar0'⟩ := Metric.eventually_nhds_iff.1 hfar0
  obtain ⟨ε₃, hε₃, hfar1'⟩ := Metric.eventually_nhds_iff.1 hfar1
  obtain ⟨ε, hε, le0, le1, le2, le3⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by
    have hm : 0 < min (min ε₀ ε₁) (min ε₂ ε₃) := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃)
    have a1 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
    have a4 : min (min ε₀ ε₁) (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨min (min ε₀ ε₁) (min ε₂ ε₃) / 2, half_pos hm, by linarith, by linarith, by linarith,
      by linarith⟩
  obtain ⟨κ', hκ', hsep⟩ := p1hi_sepC (p1hi_rig_chain hreg hd hd' hA0) hε
  set U : Fin 3 → S2 := fun i => u (NTSph.comp chain3.k 0 (pt i)) with hU
  have d02 : 0 < dist (U 0) (U 2) := dist_pos.2 fun e => absurd (hval e) (by decide)
  have d12 : 0 < dist (U 1) (U 2) := dist_pos.2 fun e => absurd (hval e) (by decide)
  obtain ⟨κ, hκ, k0, k1, k2, k3⟩ : ∃ κ > 0, κ ≤ κ' ∧ κ ≤ 1 ∧ κ ≤ dist (U 0) (U 2) ∧
      κ ≤ dist (U 1) (U 2) :=
    ⟨min (min κ' 1) (min (dist (U 0) (U 2)) (dist (U 1) (U 2))),
      lt_min (lt_min hκ' one_pos) (lt_min d02 d12), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨e, he, hmod⟩ := p1hi_mod hK hκ
  obtain ⟨r₄, hr₄, hc0, hc10, hc01, hc11⟩ := p1hh_exists_clo C (half_pos he)
  obtain ⟨r₀, hr₀, b1, b2, b3, b4⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ := by
    have := h₁.pos
    refine ⟨min (min r₁ r₂) (min r₃ r₄), by positivity, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨r₀, hr₀, fun A hAK x₀ hx₀ hu lab => ?_⟩
  have hnear : ∀ y, dist (u y) (p1hhV A y) < κ := fun y => by
    rw [← hu]; exact hmod _ (hAK y) _ _ ((hc0 x₀ (hx₀.trans_le b4) y).trans (half_lt_self he))
  have harea : ∀ z, chain3.X.area omS2 (p1hhV A) z = chain3.X.area omS2 u z := fun z =>
    (p1hh_area_near hreg hd hd' z (fun y => (p1hhV_smooth A y).of_le (by simp))
      fun y _ => (hnear y).trans_le k1).symm
  have hc : P1hhCls A := ⟨(harea _).trans hA0, (harea _).trans hA1, (harea _).trans hA2⟩
  -- the values at the slice points
  have hve : ∀ i : Fin 3, i ≠ 2 → p1hhV A (NTSph.comp chain3.k 0 (pt i)) = U i := fun i hi => by
    rw [p1hhV_main]
    refine Eq.trans ?_ (congrFun hu (NTSph.comp chain3.k 0 (pt i)))
    exact congrArg (p1Mob (A.c (NTSph.comp chain3.k 0 (pt i)))) (hsl x₀ i hi).symm
  have hv2 : dist (U 2) (p1hhV A (NTSph.comp chain3.k 0 (pt 2))) < κ := hnear _
  have hvalA : Injective fun i : Fin 3 => p1hhV A (NTSph.comp chain3.k 0 (pt i)) := by
    have hne : ∀ i : Fin 3, i ≠ 2 → κ ≤ dist (U i) (U 2) →
        p1hhV A (NTSph.comp chain3.k 0 (pt i)) ≠ p1hhV A (NTSph.comp chain3.k 0 (pt 2)) :=
      fun i hi hk e' => by
        rw [← e', hve i hi, dist_comm] at hv2
        exact absurd hv2 (not_lt.2 hk)
    have := p1so_inj3 (a := p1hhV A (NTSph.comp chain3.k 0 (pt 0)))
      (b := p1hhV A (NTSph.comp chain3.k 0 (pt 1))) (c := p1hhV A (NTSph.comp chain3.k 0 (pt 2)))
      (by rw [hve 0 (by decide), hve 1 (by decide)]
          exact fun e' => absurd (hval e') (by decide))
      (hne 0 (by decide) k2) (hne 1 (by decide) k3)
    refine (congrArg Injective (funext fun i => ?_)).mpr this
    fin_cases i <;> rfl
  obtain ⟨t, ht, hsep⟩ := hsep A hc fun z => by
    rw [dist_comm]; exact (hnear _).le.trans k0
  obtain ⟨i0, hsig0⟩ := hsig0 A hAK x₀ (hx₀.trans_le b2) (hsl x₀ 0 (by decide)) hu
  obtain ⟨i1, hsig1⟩ := hsig1 A hAK x₀ (hx₀.trans_le b3) (hsl x₀ 1 (by decide)) hu
  obtain ⟨ρ₁, hρ₁⟩ := p1hh_exists_flat A
  set ρ₂ := min ρ₁ (min c₀ c₁) with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min hρ₁.pos (lt_min hc₀ hc₁)
  obtain ⟨s₁, hs₁, hs₁ρ⟩ : ∃ s₁, 0 ≤ s₁ ∧ p1hfRho s₁ ≤ ρ₂ := by
    refine ⟨max 0 (-Real.log ρ₂), le_max_left _ _, ?_⟩
    rw [p1hfRho, ← Real.le_log_iff_exp_le hρ₂0]
    have h1 := le_max_right 0 (-Real.log ρ₂)
    have h2 := le_max_left 0 (-Real.log ρ₂)
    nlinarith [Real.pi_gt_three]
  have hρ : 0 < p1hfRho s₁ := p1hfRho_pos s₁
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  obtain ⟨S, hS, d4, d5, d6⟩ : ∃ S > 0, S ≤ r₄ ∧ S ≤ s₃ ∧ S ≤ t :=
    ⟨min r₄ (min s₃ t), lt_min hr₄ (lt_min hs₃ ht), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨s₁, S, hS, fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  exact
    { rad := h₁.mono hr (hrr.trans b1)
      cls := hc
      slice := fun {x} _ i hi => hsl x i hi
      inj := fun i hi => by
        fin_cases i
        · exact i0
        · exact i1
        · exact absurd rfl hi
      val := hvalA
      len := hs₁
      flat := hρ₁.mono hρ (hs₁ρ.trans (min_le_left _ _))
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le (hss.trans d5))
        linarith
      κpos := hκ
      κle := k1
      mod := fun p w w' hw => hmod _ (hAK p) w w' hw
      clo0 := fun x hx p => hc0 x (hx.trans_le (hrr.trans b4)) p
      clo10 := fun hβ a₁ ha0 ha x hx z => hc10 hβ a₁ ha0 (ha.trans_le (hss.trans d4)) x
        (hx.trans_le (hrr.trans b4)) z
      clo01 := fun hβ a₂ ha0 ha x hx z => hc01 hβ a₂ ha0 (ha.trans_le (hss.trans d4)) x
        (hx.trans_le (hrr.trans b4)) z
      clo11 := fun hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx y => hc11 hβ a₁ a₂ ha0₁
        (ha₁.trans_le (hss.trans d4)) ha0₂ (ha₂.trans_le (hss.trans d4)) x
        (hx.trans_le (hrr.trans b4)) y
      far0 := fun z hz => (hfar0' (hz.trans_lt le2)).mono
        (hs₁ρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      far1 := fun z hz => (hfar1' (hz.trans_lt le3)).mono
        (hs₁ρ.trans ((min_le_right _ _).trans (min_le_right _ _)))
      sig0 := fun x hx z hz => hsig0 x (hx.trans_le (hrr.trans b2)) (hsl x 0 (by decide)) z
        (hz.trans le0)
      sig1 := fun x hx z hz => hsig1 x (hx.trans_le (hrr.trans b3)) (hsl x 1 (by decide)) z
        (hz.trans le1)
      sep := fun a₁ a₂ a₁' a₂' k₁ k₂ k₁' k₂' e1 e2 m hN hd => by
        have l := hss.trans d6
        obtain ⟨z, hz⟩ := hsep a₁ a₂ a₁' a₂' (k₁.trans_le l) (k₂.trans_le l) (k₁'.trans_le l)
          (k₂'.trans_le l) e1 e2 m hN hd
        exact ⟨z, (mul_le_mul_of_nonneg_left k0 zero_le_two).trans hz⟩ }

end Size

/-! ## 3. Every stable map on the chain lies in a chart -/

section Main

variable (C : NTChart chain3 ntCentre3)

variable {C} in
/-- The points `(0, 0, y)`, `‖y‖ < r`, lie in the set `O` of the chart. -/
lemma p1hi_memC {β : ℝ → ℝ} (hβ : IsCutoff β) (D : P1hhDat) {y : (ntEuSc C) 0} (hy : ‖y‖ < D.r) :
    ((0, y) : (parDom (ℂ × ℂ) (ntEuSc C)) 0) ∈ p1hhO C hβ D := by
  refine ⟨(p1cuO_mem_iff C hβ).2 ⟨?_, ?_, hy, ?_⟩, ?_⟩
  · change ‖(0 : ℂ × ℂ)‖ < _
    rw [norm_zero]; exact ntSpA1_pos C
  · change ntProj C hβ (p1ccrPar (0 : ℂ × ℂ)) y = y
    rw [map_zero]; exact ntProj_zero C hβ y
  · change ‖(0 : ℂ × ℂ)‖ < _
    rw [norm_zero]; exact p1cuRho_pos C
  · change ‖(0 : ℂ × ℂ)‖ < _
    rw [norm_zero]; exact D.spos

/-- **Two slice points on the main sphere** of a map on the chain, with different values at the two
points and at the node. -/
theorem p1hi_exists_slice3 {u : chain3.X.S → S2} {d : ℝ} (hreg : P1jcReg chain3.X 3 d u)
    (hd : 0 < d) (hd' : d ≤ 2 * Real.pi)
    (hA0 : chain3.X.area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA) :
    ∃ κ : p1Conf3, p1Pt κ 2 = pt 2 ∧
      (∀ i : Fin 3, i ≠ 2 →
        MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (NTSph.comp chain3.k 0 z)) (p1Pt κ i) ∧
        Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => u (NTSph.comp chain3.k 0 z))
          (p1Pt κ i))) ∧
      Injective fun i : Fin 3 => u (NTSph.comp chain3.k 0 (p1Pt κ i)) := by
  set v : S2 → S2 := fun z => u (NTSph.comp chain3.k 0 z) with hv
  have key : ∀ Z : Set S2, Z.Finite → ∃ q : S2, v q ∉ Z ∧
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q ∧ Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v q) :=
    fun Z hZ => by
      obtain ⟨y, hy, hyZ, hC, hi⟩ := p1hi_exists_reg_pt hreg hd hd' hA0 hZ
      rw [ntoc_connectedComponent_eq (T := chain3) 0 (pt 0)] at hy
      obtain ⟨q, rfl⟩ := hy
      refine ⟨q, hyZ, ((NTSph.contMDiffAt_comp_iff chain3.k 0 u q).1 hC).mdifferentiableAt
        one_ne_zero, ?_⟩
      have h5 := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) (N := S2) chain3.k 0 u q
      intro a b hab
      have k1 := congrArg (fun L : E2 →L[ℝ] E2 => L a) h5
      have k2 := congrArg (fun L : E2 →L[ℝ] E2 => L b) h5
      exact hi ((k1.trans hab).trans k2.symm)
  obtain ⟨q₀, h0, hi0⟩ := key {v (pt 2)} (by simp)
  obtain ⟨q₁, h1, hi1⟩ := key {v (pt 2), v q₀} (by simp)
  rw [mem_singleton_iff] at h0
  rw [mem_insert_iff, mem_singleton_iff, not_or] at h1
  refine ⟨⟨(q₀, q₁, pt 2), fun e => h1.2 (congrArg v e).symm, fun e => h0 (congrArg v e),
    fun e => h1.1 (congrArg v e)⟩, rfl, fun i hi => ?_, ?_⟩
  · fin_cases i
    · exact hi0
    · exact hi1
    · exact absurd rfl hi
  · have := p1so_inj3 (a := v q₀) (b := v q₁) (c := v (pt 2)) (fun e => h1.2 e.symm) h0 h1.1
    refine (congrArg Injective (funext fun i => ?_)).mpr this
    fin_cases i <;> rfl

/-- **Every stable map on the chain of three spheres lies in a chart at a twisted centre.**  Let `u`
be a map of class `(3, δ₀)` on the chain with the labelling `lab` of the marked points, with matching
values at the nodes, of area `∫ ω` on the main sphere and `0` on the two others.  For every `b > 0`
there are a chart `D` with the radius conditions `P1hhOK`, `D.lab = lab`, radii `≤ b`, a point
`y ∈ E_c`, `‖y‖ < r_D`, and an automorphism `f` of the domain with `D.A · ex_{u₀}(η_y) = u ∘ f`. -/
theorem p1hi_mem_chart_chain (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (lab : Equiv.Perm (Fin 3)) {u : chain3.X.S → S2} (hreg : P1jcReg (chain3Dom lab) 3 (C.δ 0) u)
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : (chain3Dom lab).area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hhDat) (y : (ntEuSc C) 0) (f : (chain3Dom lab).Iso (chain3Dom lab)),
      P1hhOK C D ∧ D.lab = lab ∧ D.r ≤ b ∧ D.s ≤ b ∧ ‖y‖ < D.r ∧
      ∀ z : chain3.X.S, D.A.act (p1hhU C y) z = u (f.φ z) := by
  have hd := C.hδ0
  have hd' : C.δ 0 ≤ 2 * Real.pi := (C.hδ 0).le
  have hst : P1csgStab C := by obtain ⟨e, hσ⟩ := hσ; exact p1corner_stab e hσ
  have hreg2 : P1jcReg chain3.X 3 (C.δ 0) u := ⟨hreg.1, hreg.2, hreg.3⟩
  obtain ⟨κ, hκ2, hκi, hκv⟩ := p1hi_exists_slice3 hreg2 hd hd' hA0
  have m : ∀ i, p1Mob κ (pt i) = p1Pt κ i := p1Mob_eval κ
  set f := p1clsChainIso lab (p1MobAut κ) ((m 2).trans hκ2) with hf
  set u' : chain3.X.S → S2 := fun z => u (f.φ z) with hu'
  have hf0 : ∀ z : S2, f.φ (NTSph.comp chain3.k 0 z) = NTSph.comp chain3.k 0 (p1Mob κ z) :=
    fun z => (p1clsChainD_comp (p1MobAut κ) 0 z).trans (by rw [if_pos rfl]; rfl)
  have hfv : ∀ (v : Fin (chain3.k + 1)) (z : S2), v ≠ 0 →
      f.φ (NTSph.comp chain3.k v z) = NTSph.comp chain3.k v z := fun v z hv =>
    (p1clsChainD_comp (p1MobAut κ) v z).trans (by rw [if_neg hv])
  have hu0 : ∀ z : S2, u' (NTSph.comp chain3.k 0 z) = u (NTSph.comp chain3.k 0 (p1Mob κ z)) :=
    fun z => congrArg u (hf0 z)
  have hr1 := p1hc_reg_comp f hreg
  have hr' : P1jcReg chain3.X 3 (C.δ 0) u' := ⟨hr1.1, hr1.2, hr1.3⟩
  have ha := p1hc_area_comp f le_rfl hd hd' hreg
  have a0 : chain3.X.area omS2 u' (NTSph.comp chain3.k 0 (pt 0)) = p1soA := by
    refine (ha (NTSph.comp chain3.k 0 (pt 0))).trans (Eq.trans ?_ hA0)
    rw [hf0]
    exact p1so_area_congr_comp (X := chain3Dom lab) (p1hh_comp_congr 0 _ _)
  have a1 : chain3.X.area omS2 u' (NTSph.comp chain3.k 1 (pt 0)) = 0 :=
    (ha (NTSph.comp chain3.k 1 (pt 0))).trans (by rw [hfv 1 _ (by decide)]; exact hA1)
  have a2 : chain3.X.area omS2 u' (NTSph.comp chain3.k 2 (pt 0)) = 0 :=
    (ha (NTSph.comp chain3.k 2 (pt 0))).trans (by rw [hfv 2 _ (by decide)]; exact hA2)
  have hm' : ∀ x y, s(x, y) ∈ chain3.X.nodes → u' x = u' y := fun x y hxy =>
    hm _ _ (by
      have h1 : Sym2.map f.φ s(x, y) ∈ (chain3Dom lab).nodes := by
        rw [← f.nodes]; exact mem_image_of_mem _ hxy
      exact h1)
  have low : ∀ i : Fin 3, i ≠ 2 → P1hiLow (fun z => u' (NTSph.comp chain3.k 0 z)) (pt i) :=
    fun i hi => by
      have hp : (pt i : S2) ≠ pt 2 := fun e => hi (pt_injective e)
      have h1 := hκi i hi
      rw [← m i] at h1
      have h2 := p1hi_low_comp (f := fun z => u (NTSph.comp chain3.k 0 z)) (p1MobAut κ) hp h1.1 h1.2
      rw [funext hu0]; exact h2
  have hval : Injective fun i : Fin 3 => u' (NTSph.comp chain3.k 0 (pt i)) := by
    refine (congrArg Injective (funext fun i => ?_)).mpr hκv
    rw [hu0, m]
  obtain ⟨K, hK, H⟩ := p1hi_centres_of C ntocStd_ntCentre3 hr' hm'
    (p1hi_appr_chain C hσ hr' hd hd' hm' a0 a1 a2)
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifC C hL hst hr' a0 a1 a2 (low 0 (by decide))
    (low 1 (by decide)) hval hK
  obtain ⟨S, y, hy, hS, he⟩ := H (min r₀ b) (lt_min hr₀ hb)
  have he' : S.act (p1hhU C y) = u' := by
    rw [← he]; unfold p1hhU; rw [hL]; rfl
  obtain ⟨s₁, s₀, hs₀, hok'⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) he' lab
  exact ⟨_, y, f, hok' (min r₀ b) (min s₀ b) (lt_min hr₀ hb) (lt_min hs₀ hb) (min_le_left _ _)
    (min_le_left _ _), rfl, min_le_right _ _, min_le_right _ _, hy, fun z => congrFun he' z⟩

end Main

end GWMemoir
