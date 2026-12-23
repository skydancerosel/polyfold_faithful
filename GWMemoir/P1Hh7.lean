import GWMemoir.P1Hh6
import GWMemoir.P1Hg1

/-!
# The charts at a twisted centre on the chain of three spheres: small radii

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The radius
conditions `P1hhOK` hold for every twist `A` for which the twisted centre `V` has the areas `∫ ω`,
`0`, `0`, `dV` is injective at the slice points `e₀`, `e₁` of the main sphere, and `V(e₀)`, `V(e₁)`,
`V(e₂)` are distinct, as soon as the radii are small.

* `p1hhX_limA`, `p1hhX_limB`, `p1hhX_limC`: the limits of the models of the glued centres for
  `(a₁, a₂) → 0` at points which stay on the main, the middle, or the end sphere;
* `p1hh_lim`: for a sequence of Möbius maps `mₙ` the limit of `z ↦ Xₙ(mₙ(z))` is `V_A ∘ φ`, or,
  off a finite set, a constant or `V_B ∘ ψ`, `V_C ∘ ψ`;
* **`p1hh_exists_sep`**: a Möbius map which carries the node to the node and almost preserves the
  glued centres moves `e₀` and `e₁` little;
* **`p1hh_exists_sig`**: a slice point is determined by the value of the map;
* **`p1hh_ok_small`**: the radius conditions for small radii; `P1hhOK.mono`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. Limits of the models -/

section Lim

variable {A : P1hdTw chain3.X} {ρ : ℝ} (hA : P1hhFlat A ρ) {l : Ultrafilter ℕ}

lemma p1hh_ev_exp {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) (hρ : 0 < ρ) :
    ∀ᶠ n in (l : Filter ℕ), Real.exp (-Real.pi * glLength (a n)) ≤ ρ := by
  have h1 : Tendsto (fun n => Real.exp (-Real.pi * glLength (a n))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((p1pq_glLength_atTop ha0 ha).const_mul_atTop_of_neg
      (by linarith [Real.pi_pos]))
  exact (h1.eventually (gt_mem_nhds hρ)).mono fun n hn => hn.le

lemma p1hh_ev_c {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in (l : Filter ℕ), ‖nodeSa_c (a n)‖ ≤ t :=
  ((p1pq_c_zero ha0 ha).eventually (gt_mem_nhds ht)).mono fun n hn => hn.le

lemma p1hh_ev_disc {y : ℕ → S2} (hy : Tendsto y l (𝓝 (pt 2))) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in (l : Filter ℕ), y n ≠ -pt 2 ∧ ‖nodeU_chart (y n)‖ ≤ t := by
  have h : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < t} := ⟨pt_ne_neg 2, by
    rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]; exact ht⟩
  exact (hy.eventually ((p1hf_isOpen_disc t).mem_nhds h)).mono fun n hn => ⟨hn.1, hn.2.le⟩

lemma p1hh_mob_tendsto' {q : ℕ → p1Conf3} {p : p1Conf3} {w : ℕ → S2} {x : S2}
    (hq : Tendsto q l (𝓝 p)) (hw : Tendsto w l (𝓝 x)) :
    Tendsto (fun n => p1Mob (q n) (w n)) l (𝓝 (p1Mob p x)) := by
  have h1 := (contMDiff_p1Mob.continuous.tendsto (p, x)).comp (hq.prodMk_nhds hw)
  exact h1

/-- The limit of `M_{c(yₙ)}(wₙ)`. -/
lemma p1hh_mob_tendsto {c : S2 → p1Conf3} (hc : Continuous c) {y w : ℕ → S2} {b x : S2}
    (hy : Tendsto y l (𝓝 b)) (hw : Tendsto w l (𝓝 x)) :
    Tendsto (fun n => p1Mob (c (y n)) (w n)) l (𝓝 (p1Mob (c b) x)) :=
  p1hh_mob_tendsto' (q := fun n => c (y n)) ((hc.tendsto b).comp hy) hw

variable {a₁ a₂ : ℕ → ℂ}

/-- The two parameters tend to `0`, and their type is constant. -/
structure P1hhSeq (l : Ultrafilter ℕ) (a₁ a₂ : ℕ → ℂ) : Prop where
  type : (∀ n, a₁ n = 0) ∨ ((∀ n, a₁ n ≠ 0) ∧ ∀ n, a₂ n = 0) ∨
    ((∀ n, a₁ n ≠ 0) ∧ ∀ n, a₂ n ≠ 0)
  t₁ : Tendsto a₁ l (𝓝 0)
  t₂ : Tendsto a₂ l (𝓝 0)

lemma p1hhX_lim0 (h : ∀ n, a₁ n = 0) {y : ℕ → S2} {x : S2} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhV A (NTSph.comp chain3.k 0 x))) := by
  rw [p1hhV_main]
  refine (p1hh_mob_tendsto (p1hhCmp_smooth A 0).continuous hy hy).congr fun n => ?_
  rw [p1hhX, h n, p1hhCx_zero]

include hA in
/-- **Points which stay on the main sphere.** -/
theorem p1hhX_limA (hs : P1hhSeq l a₁ a₂) {y : ℕ → S2} {x : S2} (hy : Tendsto y l (𝓝 x))
    (hx : x ≠ pt 2) :
    Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhV A (NTSph.comp chain3.k 0 x))) := by
  have hρ := hA.pos
  obtain ⟨c, hc, hfar⟩ := p1hf_far_nhds hx
  have hfar := hy.eventually hfar
  have main : (∀ᶠ n in (l : Filter ℕ), p1hhCx A (a₁ n) (a₂ n) (y n) = p1hhCmp A 0 (y n)) →
      Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l
        (𝓝 (p1hhV A (NTSph.comp chain3.k 0 x))) := fun h => by
    rw [p1hhV_main]
    refine (p1hh_mob_tendsto (p1hhCmp_smooth A 0).continuous hy hy).congr' ?_
    filter_upwards [h] with n hn
    rw [p1hhX, hn]
  have key : (∀ n, a₁ n ≠ 0) → ∀ᶠ n in (l : Filter ℕ),
      p1hfC (p1hhT1 A) (a₁ n) (y n) = p1hhCmp A 0 (y n) := fun h => by
    filter_upwards [hfar, p1hh_ev_exp h hs.t₁ hρ, p1hh_ev_c h hs.t₁ (mul_pos hc hρ)] with n h1 h2 h3
    exact p1hfC_main hA.fst h2 (h1.imp id fun h' => ((div_le_iff₀ hρ).2 h3).trans h')
  rcases hs.type with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact p1hhX_lim0 h hy
  · refine main ?_
    filter_upwards [key h] with n hn
    rw [h' n, p1hhCx_10 A (h n), hn]
  · refine main ?_
    filter_upwards [key h, hfar, p1hh_ev_exp h hs.t₁ hρ, p1hh_ev_c h hs.t₁ (mul_pos hc hρ),
      p1hh_ev_c h hs.t₁ one_pos, p1hh_ev_exp h' hs.t₂ hρ,
      p1hh_ev_c h' hs.t₂ (mul_pos hc hρ)] with n hn h1 h2 h3 h4 h5 h6
    have hS : p1cgSc (a₁ n) ((p1c8ScAut (a₁ n)).ψ (y n)) = y n := (p1c8ScAut (a₁ n)).right _
    rw [p1hhCx_11 A (h n) (h' n), p1hhC11_main hA h2 h4 h5, p1hhC10_inl, hS, hn]
    set y' := (p1c8ScAut (a₁ n)).ψ (y n)
    by_cases hy' : y' = -pt 2
    · exact Or.inl hy'
    · refine Or.inr ?_
      have hyn : y n ≠ -pt 2 := by rw [← hS]; exact p1cgSc_ne _ hy'
      have h7 := h1.resolve_left hyn
      rw [← hS, p1hh_norm_Sc _ hy'] at h7
      rw [div_le_iff₀ hρ]
      have h8 : c ≤ ‖nodeU_chart y'‖ :=
        h7.trans (mul_le_of_le_one_left (norm_nonneg _) h4)
      nlinarith

include hA in
/-- **Points which stay on the middle sphere.** -/
theorem p1hhX_limB (hs : P1hhSeq l a₁ a₂) (h : ∀ n, a₁ n ≠ 0) {y : ℕ → S2} {b : S2}
    (hy : Tendsto y l (𝓝 (pt 2))) (hb : Tendsto (fun n => p1cgTheta (a₁ n) (y n)) l (𝓝 b))
    (ht : (∀ n, a₂ n = 0) ∨ b ≠ -pt 2) :
    Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhV A (NTSph.comp chain3.k 1 b))) := by
  have hρ := hA.pos
  have main : (∀ᶠ n in (l : Filter ℕ), p1hhCx A (a₁ n) (a₂ n) (y n) =
      p1hfC (p1hhT1 A) (a₁ n) (y n)) → Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l
        (𝓝 (p1hhV A (NTSph.comp chain3.k 1 b))) := fun h' => by
    rw [p1hhV_ghost A (by decide)]
    refine (p1hh_mob_tendsto (p1hhCmp_smooth A 1).continuous hb hy).congr' ?_
    filter_upwards [h', p1hh_ev_disc hy hρ] with n hn h2
    rw [p1hhX, hn, p1hfC_ghost hA.fst h2.1 h2.2, p1hhT1_inr]
  rcases hs.type with h0 | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact absurd (h0 0) (h 0)
  · exact main (Eventually.of_forall fun n => by rw [h' n, p1hhCx_10 A (h n)])
  · have hb' : b ≠ -pt 2 := ht.resolve_left fun h0 => h' 0 (h0 0)
    have hR : gwIso_R b ≠ pt 2 := fun e => hb' (by rw [← gwIso_R_R b, e, gwIso_R_pt2])
    have hy' : Tendsto (fun n => (p1c8ScAut (a₁ n)).ψ (y n)) l (𝓝 (gwIso_R b)) := by
      refine (gwIso_R.continuous.tendsto b |>.comp hb).congr fun n => ?_
      change gwIso_R (p1cgTheta (a₁ n) (y n)) = _
      have hS : p1cgSc (a₁ n) ((p1c8ScAut (a₁ n)).ψ (y n)) = y n := (p1c8ScAut (a₁ n)).right _
      conv_lhs => rw [← hS]
      rw [p1cgTheta_Sc, gwIso_R_R]
    obtain ⟨c, hc, hfar⟩ := p1hf_far_nhds hR
    refine main ?_
    filter_upwards [hy'.eventually hfar, p1hh_ev_exp h hs.t₁ hρ, p1hh_ev_c h hs.t₁ one_pos,
      p1hh_ev_exp h' hs.t₂ hρ, p1hh_ev_c h' hs.t₂ (mul_pos hc hρ)] with n h1 h2 h4 h5 h6
    have hS : p1cgSc (a₁ n) ((p1c8ScAut (a₁ n)).ψ (y n)) = y n := (p1c8ScAut (a₁ n)).right _
    rw [p1hhCx_11 A (h n) (h' n), p1hhC11_main hA h2 h4 h5
      (h1.imp id fun h7 => ((div_le_iff₀ hρ).2 h6).trans h7), p1hhC10_inl, hS]

include hA in
/-- **Points which stay on the end sphere.** -/
theorem p1hhX_limC (hs : P1hhSeq l a₁ a₂) (h : ∀ n, a₁ n ≠ 0) (h' : ∀ n, a₂ n ≠ 0) {y : ℕ → S2}
    {c : S2} (hy : Tendsto y l (𝓝 (pt 2)))
    (hb : Tendsto (fun n => p1cgTheta (a₁ n) (y n)) l (𝓝 (-pt 2)))
    (hc : Tendsto (fun n => p1cgTheta (a₂ n) (gwIso_R (p1cgTheta (a₁ n) (y n)))) l (𝓝 c)) :
    Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) (y n)) l (𝓝 (p1hhV A (NTSph.comp chain3.k 2 c))) := by
  have hρ := hA.pos
  have hy' : Tendsto (fun n => gwIso_R (p1cgTheta (a₁ n) (y n))) l (𝓝 (pt 2)) := by
    have := (gwIso_R.continuous.tendsto _).comp hb
    rwa [gwIso_R_neg_pt2] at this
  rw [p1hhV_ghost A (by decide)]
  refine (p1hh_mob_tendsto (p1hhCmp_smooth A 2).continuous hc hy).congr' ?_
  filter_upwards [p1hh_ev_disc hy' hρ, p1hh_ev_exp h hs.t₁ hρ, p1hh_ev_c h hs.t₁ one_pos]
    with n h1 h2 h4
  have hS : p1cgSc (a₁ n) ((p1c8ScAut (a₁ n)).ψ (y n)) = y n := (p1c8ScAut (a₁ n)).right _
  have e : gwIso_R (p1cgTheta (a₁ n) (y n)) = (p1c8ScAut (a₁ n)).ψ (y n) := by
    conv_lhs => rw [← hS]
    rw [p1cgTheta_Sc, gwIso_R_R]
  rw [e] at h1
  rw [p1hhX, p1hhCx_11 A (h n) (h' n), p1hhC11_end hA h2 h4 h1.1 h1.2, e]

include hA in
/-- **The limit of the models along a sequence of Möbius maps.** -/
theorem p1hh_lim (hs : P1hhSeq l a₁ a₂) (m : ℕ → HolAutS2) : (∃ φ, P1pqCv l m φ) ∨
    (∃ (F : Finset S2) (c : S2), ∀ z ∉ F,
      Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) ((m n).φ z)) l (𝓝 c)) ∨
    ∃ (F : Finset S2) (v : Fin (chain3.k + 1)) (ψ : HolAutS2), v ≠ 0 ∧ ∀ z ∉ F,
      Tendsto (fun n => p1hhX A (a₁ n) (a₂ n) ((m n).φ z)) l
        (𝓝 (p1hhV A (NTSph.comp chain3.k v (ψ.φ z)))) := by
  classical
  rcases p1pq_dich l m with hφ | ⟨a, b, hab⟩
  · exact Or.inl hφ
  refine Or.inr ?_
  have hm : ∀ z ≠ a, Tendsto (fun n => (m n).φ z) l (𝓝 b) := fun z hz =>
    hab _ _ tendsto_const_nhds hz
  by_cases hb : b = pt 2
  swap
  · exact Or.inl ⟨{a}, _, fun z hz => p1hhX_limA hA hs (hm z (by simpa using hz)) hb⟩
  subst hb
  by_cases h0 : ∀ n, a₁ n = 0
  · exact Or.inl ⟨{a}, _, fun z hz => p1hhX_lim0 h0 (hm z (by simpa using hz))⟩
  have h : ∀ n, a₁ n ≠ 0 := by
    rcases hs.type with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h h0
    · exact h
    · exact h
  let m₂ : ℕ → HolAutS2 := fun n => p1MAutComp (m n) (p1pqThAut (a₁ n))
  have hm₂ : ∀ n z, (m₂ n).φ z = p1cgTheta (a₁ n) ((m n).φ z) := fun _ _ => rfl
  rcases p1pq_dich l m₂ with ⟨ψ, hψ⟩ | ⟨a', b', hab'⟩
  · refine Or.inr ⟨{a, ψ.ψ (-pt 2)}, 1, ψ, by decide, fun z hz => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact p1hhX_limB hA hs h (hm z hz.1) (hψ _ _ tendsto_const_nhds)
      (Or.inr fun e => hz.2 (by rw [← e, ψ.left]))
  by_cases hb' : (∀ n, a₂ n = 0) ∨ b' ≠ -pt 2
  · refine Or.inl ⟨{a, a'}, p1hhV A (NTSph.comp chain3.k 1 b'), fun z hz => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact p1hhX_limB hA hs h (hm z hz.1) (hab' _ _ tendsto_const_nhds hz.2) hb'
  rw [not_or, not_not] at hb'
  obtain ⟨h2, rfl⟩ := hb'
  have h' : ∀ n, a₂ n ≠ 0 := by
    rcases hs.type with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h h0
    · exact absurd h h2
    · exact h
  let m₃ : ℕ → HolAutS2 := fun n => p1MAutComp (m₂ n) (p1MAutComp p1pqRAut (p1pqThAut (a₂ n)))
  have hm₃ : ∀ n z, (m₃ n).φ z = p1cgTheta (a₂ n) (gwIso_R (p1cgTheta (a₁ n) ((m n).φ z))) :=
    fun _ _ => rfl
  rcases p1pq_dich l m₃ with ⟨ψ, hψ⟩ | ⟨a'', b'', hab''⟩
  · refine Or.inr ⟨{a, a'}, 2, ψ, by decide, fun z hz => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact p1hhX_limC hA hs h h' (hm z hz.1) (hab' _ _ tendsto_const_nhds hz.2)
      (hψ _ _ tendsto_const_nhds)
  · refine Or.inl ⟨{a, a', a''}, p1hhV A (NTSph.comp chain3.k 2 b''), fun z hz => ?_⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hz
    exact p1hhX_limC hA hs h h' (hm z hz.1) (hab' _ _ tendsto_const_nhds hz.2.1)
      (hab'' _ _ tendsto_const_nhds hz.2.2)

end Lim

/-! ## 2. Separation -/

section Sep

variable {A : P1hdTw chain3.X} (hc : P1hhCls A)

/-- Two continuous maps which agree off a finite set are equal. -/
lemma p1hh_eq_of {f g : S2 → S2} (hf : Continuous f) (hg : Continuous g) (F : Finset S2)
    (h : ∀ z ∉ F, f z = g z) : f = g := by
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  have hd : Dense ((F : Set S2)ᶜ) := by
    have := (dense_univ (X := S2)).sdiff_finset F
    rwa [← compl_eq_univ_sdiff] at this
  exact Continuous.ext_on hd hf hg fun z hz => h z fun hz' => hz hz'

lemma p1hhVv_smooth (v : Fin (chain3.k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun z => p1hhV A (NTSph.comp chain3.k v z) := fun z =>
  (NTSph.contMDiffAt_comp_iff chain3.k v (p1hhV A) z).1 (p1hhV_smooth A _)

/-- The node tends to `e₂`. -/
lemma p1hh_Nd_tendsto {l : Ultrafilter ℕ} {a₁ a₂ : ℕ → ℂ} (hs : P1hhSeq l a₁ a₂) :
    Tendsto (fun n => p1hhNd (a₁ n)) l (𝓝 (pt 2)) := by
  have key : (∀ n, a₁ n ≠ 0) → Tendsto (fun n => p1hhNd (a₁ n)) l (𝓝 (pt 2)) := fun h => by
    have h1 := p1pq_chi_symm_tendsto (p1hf_c_tendsto h hs.t₁)
    rw [nodeSa_chi_symm_zero] at h1
    exact h1.congr fun n => (p1hhNd_ne (h n)).symm
  rcases hs.type with h | ⟨h, -⟩ | ⟨h, -⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [h n, p1hhNd_zero]
  · exact key h
  · exact key h

include hc in
/-- **No sequence of Möbius maps** carries the nodes to the nodes, almost preserves the glued
centres and moves `e₀` or `e₁` by more than `ε`. -/
theorem p1hh_no_seq {l : Ultrafilter ℕ} {a₁ a₂ a₁' a₂' : ℕ → ℂ} (hs : P1hhSeq l a₁ a₂)
    (hs' : P1hhSeq l a₁' a₂') {ε : ℝ} (hε : 0 < ε) (m : ℕ → HolAutS2)
    (hN : ∀ n, (m n).φ (p1hhNd (a₁ n)) = p1hhNd (a₁' n))
    (hd : ∀ n, ε < dist ((m n).φ (pt 0)) (pt 0) ∨ ε < dist ((m n).φ (pt 1)) (pt 1))
    (hX : ∀ z, Tendsto (fun n => dist (p1hhX A (a₁' n) (a₂' n) ((m n).φ z))
      (p1hhX A (a₁ n) (a₂ n) z)) l (𝓝 0)) : False := by
  classical
  obtain ⟨ρ, hA⟩ := p1hh_exists_flat A
  have hv := p1hhVv_smooth (A := A) 0
  have hA0 := (hc.val (pt 0)).1
  -- the limits agree with the centre off `e₂`
  have key : ∀ z ≠ pt 2, ∀ w, Tendsto (fun n => p1hhX A (a₁' n) (a₂' n) ((m n).φ z)) l (𝓝 w) →
      p1hhV A (NTSph.comp chain3.k 0 z) = w := fun z hz w hw => by
    have h1 := hw.dist (p1hhX_limA hA hs (y := fun _ => z) tendsto_const_nhds hz)
    exact (dist_eq_zero.1 (tendsto_nhds_unique h1 (hX z))).symm
  rcases p1hh_lim hA hs' m with ⟨φ, hφ⟩ | ⟨F, c, hF⟩ | ⟨F, v, ψ, hv0, hF⟩
  · have f2 : φ.φ (pt 2) = pt 2 :=
      tendsto_nhds_unique (hφ _ _ (p1hh_Nd_tendsto hs))
        ((p1hh_Nd_tendsto hs').congr fun n => (hN n).symm)
    have hid := p1hf_mob_id hv hA0 φ (fun y => by
      by_cases hy : y = pt 2
      · rw [hy, f2]
      · exact (key y hy _ (p1hhX_limA hA hs' (hφ _ _ tendsto_const_nhds) fun e =>
          hy (p1prop_aut_injective φ (e.trans f2.symm)))).symm) f2
    have e : ∀ i, Tendsto (fun n => dist ((m n).φ (pt i)) (pt i)) l (𝓝 0) := fun i => by
      have h1 := (hφ (fun _ => pt i) _ tendsto_const_nhds).dist
        (tendsto_const_nhds (x := (pt i : S2)))
      rwa [hid, dist_self] at h1
    obtain ⟨n, h1, h2⟩ := (((e 0).eventually (gt_mem_nhds hε)).and
      ((e 1).eventually (gt_mem_nhds hε))).exists
    rcases hd n with h3 | h3
    · exact absurd h3 (not_lt.2 h1.le)
    · exact absurd h3 (not_lt.2 h2.le)
  · refine p1hf_not_const hA0 c (p1pq_const_of hv.continuous (insert (pt 2) F) fun z hz => ?_)
    rw [Finset.mem_insert, not_or] at hz
    exact key z hz.1 _ (hF z hz.2)
  · have e : (fun z => p1hhV A (NTSph.comp chain3.k 0 z)) =
        fun z => (fun w => p1hhV A (NTSph.comp chain3.k v w)) (ψ.φ z) := by
      refine p1hh_eq_of hv.continuous
        ((p1hhVv_smooth v).continuous.comp ψ.smooth_φ.continuous) (insert (pt 2) F) fun z hz => ?_
      rw [Finset.mem_insert, not_or] at hz
      exact key z hz.1 _ (hF z hz.2)
    have h0 : (𝕊).area omS2 (fun w => p1hhV A (NTSph.comp chain3.k v w)) (pt 0) = 0 := by
      change Fin 3 at v
      fin_cases v
      · exact absurd rfl hv0
      · exact (hc.val (pt 0)).2.1
      · exact (hc.val (pt 0)).2.2
    rw [e, p1hh_area_aut ψ (f := fun w => p1hhV A (NTSph.comp chain3.k v w))
      (fun z => (p1hhVv_smooth v z).of_le (by simp)) (pt 0) (pt 0), h0] at hA0
    exact p1soA_pos.ne hA0

include hc in
/-- **Separation**: a Möbius map between the glued main spheres of two small parameters of the same
type which carries the node to the node and moves `e₀` or `e₁` by more than `ε` changes the glued
centre by at least `2t` at some point. -/
theorem p1hh_exists_sep {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∀ a₁ a₂ a₁' a₂' : ℂ, ‖a₁‖ < t → ‖a₂‖ < t → ‖a₁'‖ < t → ‖a₂'‖ < t →
      (a₁ = 0 ↔ a₁' = 0) → (a₂ = 0 ↔ a₂' = 0) → ∀ m : HolAutS2, m.φ (p1hhNd a₁) = p1hhNd a₁' →
        (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
          ∃ z, 2 * t ≤ dist (p1hhX A a₁' a₂' (m.φ z)) (p1hhX A a₁ a₂ z) := by
  have key : ∀ T : ℂ → ℂ → Prop, ((∀ a b, T a b → a = 0) ∨ (∀ a b, T a b → a ≠ 0 ∧ b = 0) ∨
      ∀ a b, T a b → a ≠ 0 ∧ b ≠ 0) → ∃ t > 0, ∀ a₁ a₂ a₁' a₂' : ℂ, ‖a₁‖ < t → ‖a₂‖ < t →
        ‖a₁'‖ < t → ‖a₂'‖ < t → T a₁ a₂ → T a₁' a₂' →
          ∀ m : HolAutS2, m.φ (p1hhNd a₁) = p1hhNd a₁' →
          (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
            ∃ z, 2 * t ≤ dist (p1hhX A a₁' a₂' (m.φ z)) (p1hhX A a₁ a₂ z) := by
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
    refine p1hh_no_seq hc (hs h1 h2 hT1) (hs h1' h2' hT2) hε m hN hd fun z => ?_
    have h3 := ht.const_mul 2
    rw [mul_zero] at h3
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hX n z).le) h3
  obtain ⟨t₁, ht₁, H1⟩ := key (fun a _ => a = 0) (Or.inl fun _ _ h => h)
  obtain ⟨t₂, ht₂, H2⟩ := key (fun a b => a ≠ 0 ∧ b = 0) (Or.inr (Or.inl fun _ _ h => h))
  obtain ⟨t₃, ht₃, H3⟩ := key (fun a b => a ≠ 0 ∧ b ≠ 0) (Or.inr (Or.inr fun _ _ h => h))
  refine ⟨min t₁ (min t₂ t₃), lt_min ht₁ (lt_min ht₂ ht₃), ?_⟩
  intro a₁ a₂ a₁' a₂' h1 h2 h1' h2' e1 e2 m hN hd
  have l1 : min t₁ (min t₂ t₃) ≤ t₁ := min_le_left _ _
  have l2 : min t₁ (min t₂ t₃) ≤ t₂ := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : min t₁ (min t₂ t₃) ≤ t₃ := (min_le_right _ _).trans (min_le_right _ _)
  by_cases k1 : a₁ = 0
  · obtain ⟨z, hz⟩ := H1 a₁ a₂ a₁' a₂' (h1.trans_le l1) (h2.trans_le l1) (h1'.trans_le l1)
      (h2'.trans_le l1) k1 (e1.1 k1) m hN hd
    exact ⟨z, (mul_le_mul_of_nonneg_left l1 zero_le_two).trans hz⟩
  · have k1' : a₁' ≠ 0 := fun h => k1 (e1.2 h)
    by_cases k2 : a₂ = 0
    · obtain ⟨z, hz⟩ := H2 a₁ a₂ a₁' a₂' (h1.trans_le l2) (h2.trans_le l2) (h1'.trans_le l2)
        (h2'.trans_le l2) ⟨k1, k2⟩ ⟨k1', e2.1 k2⟩ m hN hd
      exact ⟨z, (mul_le_mul_of_nonneg_left l2 zero_le_two).trans hz⟩
    · obtain ⟨z, hz⟩ := H3 a₁ a₂ a₁' a₂' (h1.trans_le l3) (h2.trans_le l3) (h1'.trans_le l3)
        (h2'.trans_le l3) ⟨k1, k2⟩ ⟨k1', fun h => k2 (e2.2 h)⟩ m hN hd
      exact ⟨z, (mul_le_mul_of_nonneg_left l3 zero_le_two).trans hz⟩

end Sep

/-! ## 3. The value at a slice point -/

section Sig

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable (C : NTChart chain3 ntCentre3) {A : P1hdTw chain3.X} {q : S2} (hq : q ≠ pt 2)

include hq in
/-- **A slice point is determined by the value**: for small sections which vanish at `q` the map
`y ↦ M_{A(y)}(exp_{u₀}(η)(y))` takes the value `V(q)` near `q` only at `q`. -/
theorem p1hh_exists_sig (hq2 : ‖ψm q‖ ≤ 2) (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) q)) :
    ∃ ε > 0, ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
      p1hhU C x (NTSph.comp chain3.k 0 q) = q → ∀ z : S2, dist z q ≤ ε →
      A.act (p1hhU C x) (NTSph.comp chain3.k 0 z) = p1hhV A (NTSph.comp chain3.k 0 q) →
        z = q := by
  have hVe : (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) =
      fun z : S2 => p1hfV (p1hhT1 A) (Sum.inl z) := funext fun z => p1hhV_main A z
  rw [hVe] at hinj
  obtain ⟨L, hL, hLi⟩ := p1hg_diag_inj hq hinj
  set x₁ : E2 := ψm q with hx₁
  have hx1 : (ψm).symm x₁ = q := p1ngA_symm_psi hq
  obtain ⟨c, hc, hlow⟩ := p1hf_lower hL hLi
  obtain ⟨K, U, hU, hLip⟩ := ((p1hfFc_smooth (p1hhT1 A)).contDiffAt (x := (x₁, x₁))).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp) |>.exists_lipschitzOnWith
  obtain ⟨t, ht, htU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t', ht', hlow'⟩ := Metric.eventually_nhds_iff.1 hlow
  have hK0 : (0 : ℝ) ≤ K := K.2
  set ε₁ : ℝ := min 1 (c / (2 * (K + 1))) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (by positivity)
  have hKε : K * ε₁ < c := by
    have h1 : ε₁ ≤ c / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * ε₁ ≤ K * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * (c / (2 * (K + 1))) < c := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨r, hr, hfar⟩ := p1csg_exists_far4 C C.L ntocStd_ntCentre3 p1co_zero_mem_main hε₁0
  have hcψ : ContinuousAt (ψm) q := (p1ngA_contMDiffAt_psi hq).continuousAt
  have hnb : ∀ᶠ z in 𝓝 q, dist (ψm z) x₁ < min (min (t / 2) t') 1 ∧ z ≠ pt 2 :=
    (hcψ.eventually (ball_mem_nhds _ (lt_min (lt_min (half_pos ht) ht') one_pos))).and
      (isOpen_ne.mem_nhds hq)
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1 hnb
  refine ⟨ε / 2, half_pos hε, r, hr, fun x hx hσ z hz hval => ?_⟩
  obtain ⟨hzd, hz2⟩ := hεz (hz.trans_lt (by linarith))
  obtain ⟨hcs, -, hrep, -⟩ := ntocEta_spec C x
  have hf := hfar _ x.1 hcs hrep hx
  set W : S2 → S2 := fun y : S2 => p1hhU C x (NTSph.comp chain3.k 0 y) with hW
  have hW1 : W q = q := hσ
  set p : E2 := ψm z with hp
  have hpz : (ψm).symm p = z := p1ngA_symm_psi hz2
  have hd1 : ‖p - x₁‖ < min (min (t / 2) t') 1 := by rw [← dist_eq_norm]; exact hzd
  have hd2 := hd1.trans_le (min_le_right _ _)
  have hd3 := hd1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd4 := hd1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hps : p ∈ closedBall (0 : E2) 4 := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' p x₁
    linarith
  have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := by rw [mem_closedBall_zero_iff]; linarith
  have hV1 : p1ngV W x₁ = x₁ := by
    change ψm (W ((ψm).symm x₁)) = _
    rw [hx1, hW1]
  have hder : ∀ y ∈ closedBall (0 : E2) 4,
      HasFDerivWithinAt (fun y => p1ngV W y - y)
        (fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2) (closedBall (0 : E2) 4) y :=
    fun y hy => (((hf y (mem_closedBall_zero_iff.1 hy)).2.2.1.hasFDerivAt).sub
      (hasFDerivAt_id y)).hasFDerivWithinAt
  have hbd : ∀ y ∈ closedBall (0 : E2) 4,
      ‖fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2‖ ≤ ε₁ :=
    fun y hy => (hf y (mem_closedBall_zero_iff.1 hy)).2.2.2.le
  have hVL := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (convex_closedBall (0 : E2) 4) hx₁s hps
  simp only [hV1, sub_self, sub_zero] at hVL
  have hWz : (ψm).symm (p1ngV W p) = W z := by
    change (ψm).symm (ψm (W ((ψm).symm p))) = _
    rw [hpz]
    refine p1ngA_symm_psi ?_
    have := (hf p (mem_closedBall_zero_iff.1 hps)).1
    rw [hpz] at this
    exact this
  have hF1 : p1hfFc (p1hhT1 A) (p, p1ngV W p) = p1hfFc (p1hhT1 A) (x₁, x₁) := by
    change (p1Mob ((p1hhT1 A).c (Sum.inl ((ψm).symm p))) ((ψm).symm (p1ngV W p)) : E3) =
      (p1Mob ((p1hhT1 A).c (Sum.inl ((ψm).symm x₁))) ((ψm).symm x₁) : E3)
    rw [hWz, hpz, hx1]
    rw [p1hhV_main] at hval
    exact congrArg Subtype.val hval
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hm1 : (p, p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm]
    exact ⟨by linarith, by linarith⟩)
  have hm2 : (p, p1ngV W p) ∈ U := htU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨by linarith, ?_⟩
    have h1 : p1ngV W p - x₁ = (p1ngV W p - p) + (p - x₁) := by abel
    change ‖p1ngV W p - x₁‖ < t
    rw [h1]
    have h2 := norm_add_le (p1ngV W p - p) (p - x₁)
    nlinarith [norm_nonneg (p - x₁)])
  have h1 := hlow' (show dist p x₁ < t' by rw [dist_eq_norm]; exact hd4)
  have h2 := hLip.dist_le_mul _ hm1 _ hm2
  rw [hF1, dist_eq_norm, Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _),
    norm_sub_rev p] at h2
  have h3 : c * ‖p - x₁‖ ≤ K * ε₁ * ‖p - x₁‖ := by
    refine (h1.trans h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hVL hK0
  have h4 : ‖p - x₁‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p - x₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact absurd (le_of_mul_le_mul_right h3 hpos) (not_le.2 hKε)
  have h5 : p = x₁ := sub_eq_zero.1 (norm_eq_zero.1 h4)
  rw [← hpz, h5, hx1]

end Sig

/-! ## 4. The radius conditions for small radii -/

section Small

/-- `M_{A(p)}` is uniformly continuous, uniformly in `p`. -/
theorem p1hh_exists_mod (A : P1hdTw chain3.X) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e > 0, ∀ (p : chain3.X.S) (w w' : S2), dist w w' < e →
      dist (p1Mob (A.c p) w) (p1Mob (A.c p) w') < κ := by
  obtain ⟨e₁, he₁, h₁⟩ := p1hf_exists_mod (p1hhT1 A) hκ
  obtain ⟨e₂, he₂, h₂⟩ := p1hf_exists_mod (p1hhT2 A) hκ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun p w w' hw => ?_⟩
  obtain ⟨v, y, rfl⟩ := NTSph.exists_comp (k := chain3.k) p
  change Fin 3 at v
  fin_cases v
  · exact h₁ (Sum.inl y) w w' (hw.trans_le (min_le_left _ _))
  · exact h₁ (Sum.inr y) w w' (hw.trans_le (min_le_left _ _))
  · exact h₂ (Sum.inr y) w w' (hw.trans_le (min_le_right _ _))

variable {C : NTChart chain3 ntCentre3}

/-- **The radius conditions pass to smaller radii.** -/
theorem P1hhRad.mono {D : P1hhDat} {κ e ε : ℝ} (h : P1hhRad C D κ e ε) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hhRad C { D with r := r, pos := hr, s := s, spos := hs } κ e ε where
  rad := h.rad.mono hr hr'
  cls := h.cls
  slice hx := h.slice (hx.trans_le hr')
  inj := h.inj
  val := h.val
  len := h.len
  flat := h.flat
  thin a ha0 ha := h.thin a ha0 (ha.trans_le hs')
  κpos := h.κpos
  κle := h.κle
  mod := h.mod
  clo0 x hx := h.clo0 x (hx.trans_le hr')
  clo10 hβ a₁ ha0 ha x hx := h.clo10 hβ a₁ ha0 (ha.trans_le hs') x (hx.trans_le hr')
  clo01 hβ a₂ ha0 ha x hx := h.clo01 hβ a₂ ha0 (ha.trans_le hs') x (hx.trans_le hr')
  clo11 hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx :=
    h.clo11 hβ a₁ a₂ ha0₁ (ha₁.trans_le hs') ha0₂ (ha₂.trans_le hs') x (hx.trans_le hr')
  far0 := h.far0
  far1 := h.far1
  sig0 x hx := h.sig0 x (hx.trans_le hr')
  sig1 x hx := h.sig1 x (hx.trans_le hr')
  sep a₁ a₂ a₁' a₂' h₁ h₂ h₁' h₂' := h.sep a₁ a₂ a₁' a₂' (h₁.trans_le hs') (h₂.trans_le hs')
    (h₁'.trans_le hs') (h₂'.trans_le hs')

theorem P1hhOK.mono {D : P1hhDat} (h : P1hhOK C D) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ D.r) (hs' : s ≤ D.s) :
    P1hhOK C { D with r := r, pos := hr, s := s, spos := hs } :=
  let ⟨κ, e, ε, h⟩ := h
  ⟨κ, e, ε, h.mono hr hs hr' hs'⟩

/-- The untwisted glued maps are close to their models for small radii. -/
theorem p1hh_exists_clo (C : NTChart chain3 ntCentre3) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, (∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ p, dist (p1hhU C x p) (ntCentre3.fold p) < e) ∧
      (∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ : ℂ, a₁ ≠ 0 → ‖a₁‖ < r → ∀ x : (ntEuSc C) 0, ‖x‖ < r →
        ∀ z : S2, dist (p1NGl β a₁ (p1cgW1 (p1hhU C x)) z) z < e) ∧
      (∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₂ : ℂ, a₂ ≠ 0 → ‖a₂‖ < r → ∀ x : (ntEuSc C) 0, ‖x‖ < r →
        ∀ z : S2, dist (p1NGl β a₂ (p1cgW2 (p1hhU C x)) z) (pt 2) < e) ∧
      ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < r → a₂ ≠ 0 → ‖a₂‖ < r →
        ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ y : S2,
          dist (p1cgGl11 (p1hhU C x) β a₁ a₂ y) (p1cgSc a₁ y) < e := by
  obtain ⟨r₀, hr₀, h0⟩ := p1c7_corner_close C he
  obtain ⟨e₁, he₁, s₁, hs₁, h1⟩ := p1c8_gl_close he
  obtain ⟨r₁, hr₁, h1'⟩ := p1c7_corner_close C he₁
  obtain ⟨e₂, he₂, s₂, hs₂, h2⟩ := p1c8_gl_closeF he
  obtain ⟨r₂, hr₂, h2'⟩ := p1c7_corner_close C he₂
  obtain ⟨r₃, hr₃, h3⟩ := p1c8_corner_gl_close C he
  obtain ⟨r, hr, l0, l1, l2, l3, l4, l5⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ s₁ ∧ r ≤ r₁ ∧ r ≤ s₂ ∧ r ≤ r₂ ∧
      r ≤ r₃ := by
    refine ⟨min (min r₀ (min s₁ r₁)) (min s₂ (min r₂ r₃)), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp
  refine ⟨r, hr, fun x hx p => h0 x (hx.trans_le l0) p, fun hβ a₁ ha0 ha x hx z => ?_,
    fun hβ a₂ ha0 ha x hx z => ?_, fun hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx y => ?_⟩
  · refine h1 hβ a₁ ha0 (ha.trans_le l1) _ (fun y => ?_) (fun y => ?_) z
    · have := h1' x (hx.trans_le l2) (NTSph.comp chain3.k 0 y)
      rwa [p1hh_fold0] at this
    · have := h1' x (hx.trans_le l2) (NTSph.comp chain3.k 1 y)
      rwa [p1hh_fold1] at this
  · refine h2 hβ a₂ ha0 (ha.trans_le l3) (fun _ => pt 2) _
      (fun y _ _ => by rw [dist_self]; exact he₂) (fun y => ?_) (fun y => ?_) z
    · have := h2' x (hx.trans_le l4) (NTSph.comp chain3.k 1 (rotS ntFlip y))
      rwa [p1hh_fold1] at this
    · have := h2' x (hx.trans_le l4) (NTSph.comp chain3.k 2 y)
      rwa [p1hh_fold2] at this
  · exact h3 hβ a₁ a₂ ha0₁ (ha₁.trans_le l5) ha0₂ (ha₂.trans_le l5) x (hx.trans_le l5) y

/-- **The radius conditions hold for small radii**, for every twist `A` for which the twisted centre
`V` has the areas `∫ ω`, `0`, `0`, `dV` is injective at the slice points `e₀`, `e₁` of the main
sphere, and `V(e₀)`, `V(e₁)`, `V(e₂)` are distinct. -/
theorem p1hh_ok_small (hL : C.L = p1NLoc) (hst : P1csgStab C) (A : P1hdTw chain3.X)
    (lab : Equiv.Perm (Fin 3)) (hc : P1hhCls A)
    (hinj : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (fun z : S2 => p1hhV A (NTSph.comp chain3.k 0 z)) (pt i)))
    (hval : Injective fun i : Fin 3 => p1hhV A (NTSph.comp chain3.k 0 (pt i))) :
    ∃ (s₁ : ℝ) (r₀ : ℝ) (_ : 0 < r₀), ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ r₀ → s ≤ r₀ →
      P1hhOK C { A := A, lab := lab, r := r, pos := hr, s := s, spos := hs, s₁ := s₁ } := by
  obtain ⟨r₁, h₁⟩ := p1co_exists_rad C hL p1Std
  have hsl : ∀ (x : (ntEuSc C) 0) (i : Fin 3), i ≠ 2 →
      p1hhU C x (NTSph.comp chain3.k 0 (pt i)) = pt i := fun x i hi => by
    fin_cases i
    · exact p1csg_cmp_of_zero C.L (hst.eta0 x)
    · exact p1csg_cmp_of_zero C.L (hst.eta1 x)
    · exact absurd rfl hi
  obtain ⟨ε₀, hε₀, r₂, hr₂, hsig0⟩ := p1hh_exists_sig C pt0_ne_pt2 p1hg_norm_psi_pt0
    (hinj 0 (by decide))
  obtain ⟨ε₁, hε₁, r₃, hr₃, hsig1⟩ := p1hh_exists_sig C p1np_pt1_ne_pt2 p1np_norm_psi_pt1.le
    (hinj 1 (by decide))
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
  obtain ⟨t, ht, hsep⟩ := p1hh_exists_sep hc hε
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
  set κ := min t 1 with hκdef
  have hκ : 0 < κ := lt_min ht one_pos
  obtain ⟨e, he, hmod⟩ := p1hh_exists_mod A hκ
  obtain ⟨r₄, hr₄, hc0, hc10, hc01, hc11⟩ := p1hh_exists_clo C (half_pos he)
  obtain ⟨s₃, hs₃, hlen⟩ := Neck.Trans257.germ257_len_ge (2 * (s₁ + 1))
  obtain ⟨r₀, hr₀, b1, b2, b3, b4, b5, b6⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ ∧ r ≤ s₃ ∧
      r ≤ t := by
    have := h₁.pos
    refine ⟨min (min r₁ (min r₂ r₃)) (min r₄ (min s₃ t)), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp
  refine ⟨s₁, r₀, hr₀, fun r s hr hs hrr hss => ⟨κ, e, ε, ?_⟩⟩
  exact
    { rad := h₁.mono hr (hrr.trans b1)
      cls := hc
      slice := fun {x} _ i hi => hsl x i hi
      inj := hinj
      val := hval
      len := hs₁
      flat := hρ₁.mono hρ (hs₁ρ.trans (min_le_left _ _))
      thin := fun a ha0 ha => by
        have := hlen a ha0 (ha.trans_le (hss.trans b5))
        linarith
      κpos := hκ
      κle := min_le_right _ _
      mod := hmod
      clo0 := fun x hx p => hc0 x (hx.trans_le (hrr.trans b4)) p
      clo10 := fun hβ a₁ ha0 ha x hx z => hc10 hβ a₁ ha0 (ha.trans_le (hss.trans b4)) x
        (hx.trans_le (hrr.trans b4)) z
      clo01 := fun hβ a₂ ha0 ha x hx z => hc01 hβ a₂ ha0 (ha.trans_le (hss.trans b4)) x
        (hx.trans_le (hrr.trans b4)) z
      clo11 := fun hβ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ x hx y => hc11 hβ a₁ a₂ ha0₁
        (ha₁.trans_le (hss.trans b4)) ha0₂ (ha₂.trans_le (hss.trans b4)) x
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
        have l := hss.trans b6
        obtain ⟨z, hz⟩ := hsep a₁ a₂ a₁' a₂' (k₁.trans_le l) (k₂.trans_le l) (k₁'.trans_le l)
          (k₂'.trans_le l) e1 e2 m hN hd
        exact ⟨z, (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans hz⟩ }

end Small

end GWMemoir
