import GWMemoir.P1Prop24

/-!
# The limits of the glued maps as limits with components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) and Theorem 3.22.  The convergence of the glued maps `⊕_{a_n} W_n`
(`GWMemoir.P1Prop24`) is put into the form of `GWMemoir.P1Prop21`: with coordinates `c_n` on the
domain,

* `a_n → a ≠ 0`: one component (`p1pqT0Of`);
* `a_n → 0`: two components with the coordinates `c_n` and `Θ_{a_n} ∘ c_n` (`p1pqT1Of`);
* the chain `A – B – C` with `a₁, a₂ → 0`: three components with the coordinates `S_{a₁} ∘ c_n`,
  `R ∘ c_n`, `Θ_{a₂} ∘ c_n` (`p1pqT2Of`); with `a₁ → 0`, `a₂ → a ≠ 0`: two components with the
  coordinates `S_{a₁} ∘ c_n`, `R ∘ c_n` (`p1pqT01Of`).

## Main results

`p1pqThAut`, `p1pqRAut`; `p1pq_Theta_sep`, `p1pq_Sc_sep`; **`p1pqT0OfU`**, **`p1pqT1Of`**,
**`p1pqT2Of`**, **`p1pqT01Of`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

variable {l : Ultrafilter ℕ}

/-! ## 1. The coordinates -/

/-- `R : χ ↦ 1/χ` as a holomorphic automorphism of `S²`. -/
def p1pqRAut : HolAutS2 where
  φ := gwIso_R
  ψ := gwIso_R.symm
  smooth_φ := gwIso_R.contMDiff
  smooth_ψ := gwIso_R.symm.contMDiff
  left y := gwIso_R.symm_apply_apply y
  right y := gwIso_R.apply_symm_apply y
  holo y v := (congrArg (fun L => L v) (gwIso_R_holo y)).symm

/-- **`Θ_a` as a holomorphic automorphism of `S²`.** -/
def p1pqThAut (a : ℂ) : HolAutS2 := p1MAutComp p1pqRAut (p1c8ScAut a)

lemma p1pqThAut_φ (a : ℂ) (y : S2) : (p1pqThAut a).φ y = p1cgTheta a y := rfl

lemma p1pq_continuous_chi_symm : Continuous nodeU_chart.symm := by
  rw [← continuousOn_univ]
  have := nodeU_chart.continuousOn_symm
  rwa [show nodeU_chart.target = univ from ?_] at this
  exact eq_univ_of_forall fun w => by
    rw [← nodeSa_chi_chi_symm w]
    exact nodeU_chart.map_source ((nodeSa_mem_chi_source_iff _).2 (nodeSa_chi_symm_ne w))

/-- `c(a_n) → 0` for `a_n → 0`. -/
lemma p1pq_c_zero {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun n => ‖nodeSa_c (a n)‖) l (𝓝 0) := by
  have h := p1pq_glLength_atTop ha0 ha
  have h1 : Tendsto (fun n => Real.exp (-2 * Real.pi * (glLength (a n) + 2))) l (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_atTop_add_const_right _ 2 h).const_mul_atTop_of_neg
      (by nlinarith [Real.pi_pos])
  exact h1.congr fun n => (nodeSa_norm_c (a n)).symm

/-- **The two sides of the node separate**: `y_n → z ≠ e₂` implies `Θ_{a_n}(y_n) → e₂`. -/
lemma p1pq_Theta_sep {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2}
    {z : S2} (hy : Tendsto y l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 (pt 2)) := by
  classical
  obtain ⟨r, hr, h⟩ := p1pq_nhds_far hz
  set w : ℕ → ℂ := fun n => if y n = -pt 2 then 0 else nodeSa_c (a n) / nodeU_chart (y n)
  have hw : Tendsto w l (𝓝 0) := by
    have h1 := (p1pq_c_zero ha0 ha).div_const r
    rw [zero_div] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hy.eventually h] with n hn
    simp only [w]
    split_ifs with h'
    · rw [norm_zero]; positivity
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hn.resolve_left h')
  have h2 := (p1pq_continuous_chi_symm.tendsto 0).comp hw
  rw [nodeSa_chi_symm_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hy.eventually h] with n hn
  change nodeU_chart.symm (w n) = _
  simp only [w]
  split_ifs with h'
  · rw [h', p1cgTheta, gwIso_R_neg_pt2, nodeSa_chi_symm_zero]
    exact (p1cgSc_pt2 (a n)).symm
  · refine (p1cgTheta_of (a n) h' fun h0 => ?_).symm
    have := hn.resolve_left h'
    rw [h0, norm_zero] at this
    linarith

/-- `S_{a_n}(y_n) → z ≠ e₂` implies `R(y_n) → e₂`. -/
lemma p1pq_Sc_sep {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {y : ℕ → S2}
    {z : S2} (hy : Tendsto (fun n => p1cgSc (a n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    Tendsto (fun n => gwIso_R (y n)) l (𝓝 (pt 2)) :=
  (p1pq_Theta_sep ha0 ha hy hz).congr fun n => p1cgTheta_Sc (a n) (y n)

lemma p1pq_R_tendsto {y : ℕ → S2} {z : S2} :
    Tendsto (fun n => gwIso_R (y n)) l (𝓝 z) ↔ Tendsto y l (𝓝 (gwIso_R z)) := by
  constructor
  · intro h
    exact ((gwIso_R.continuous.tendsto _).comp h).congr fun n => gwIso_R_R (y n)
  · intro h
    have := (gwIso_R.continuous.tendsto _).comp h
    rwa [gwIso_R_R] at this

/-! ## 2. One component -/

/-- **A continuously convergent sequence of maps with three marked points.** -/
def p1pqT0OfU {U : ℕ → S2 → S2} {w : ℕ → Fin 3 → S2} (c : ℕ → HolAutS2) {V : ℕ → S2 → S2}
    {v : S2 → S2} (hU : ∀ n z, U n z = V n ((c n).φ z)) (hV : P1pqU l V v) (hv : Continuous v)
    (lm : Fin 3 → S2) (hlm : ∀ i, Tendsto (fun n => (c n).φ (w n i)) l (𝓝 (lm i)))
    (hinj : Injective lm) : P1pqT0 l U w where
  P :=
    { c := fun _ => c
      N := fun _ => ∅
      F := ∅
      u := fun _ => v
      cont := fun _ => hv
      conv := fun _ y z hy _ => (hV _ z hy).congr fun n => (hU n (y n)).symm
      neck := fun y h => by
        obtain ⟨z, hz, -⟩ := h ()
        exact absurd hz (Finset.notMem_empty z)
      lim := fun _ => lm
      marks := fun _ => hlm
      A := ()
      nd := fun _ => pt 2
      sep := fun v h => absurd rfl h }
  inj := hinj

/-! ## 3. Two components -/

/-- **Two components from the convergence on the two sides and on the neck.** -/
def p1pqT1OfU {U : ℕ → S2 → S2} {w : ℕ → Fin 3 → S2} (cA cG : ℕ → HolAutS2) {uA uG : S2 → S2}
    {ν : S2} (hA : Continuous uA) (hG : Continuous uG)
    (h1 : ∀ (y : ℕ → S2) (z : S2), Tendsto (fun n => (cA n).φ (y n)) l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => U n (y n)) l (𝓝 (uA z)))
    (h2 : ∀ (y : ℕ → S2) (z : S2), Tendsto (fun n => (cG n).φ (y n)) l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => U n (y n)) l (𝓝 (uG z)))
    (h3 : ∀ y : ℕ → S2, Tendsto (fun n => (cA n).φ (y n)) l (𝓝 (pt 2)) →
      Tendsto (fun n => (cG n).φ (y n)) l (𝓝 (pt 2)) → Tendsto (fun n => U n (y n)) l (𝓝 ν))
    (hsep : ∀ (y : ℕ → S2) (z : S2), Tendsto (fun n => (cA n).φ (y n)) l (𝓝 z) → z ≠ pt 2 →
      Tendsto (fun n => (cG n).φ (y n)) l (𝓝 (pt 2)))
    (lA lG : Fin 3 → S2) (hlA : ∀ i, Tendsto (fun n => (cA n).φ (w n i)) l (𝓝 (lA i)))
    (hlG : ∀ i, Tendsto (fun n => (cG n).φ (w n i)) l (𝓝 (lG i))) (hinj : Injective lG)
    (hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2))
    (hne : ∃ z z', uA z ≠ uA z') : P1pqT1 l U w where
  P :=
    { c := fun v => if v then cG else cA
      N := fun _ => {pt 2}
      F := {ν}
      u := fun v => if v then uG else uA
      cont := by rintro (_ | _); exacts [hA, hG]
      conv := by
        rintro (_ | _) y z hy hz
        · exact h1 y z hy (by simpa using hz)
        · exact h2 y z hy (by simpa using hz)
      neck := fun y h => by
        obtain ⟨z, hz, hz'⟩ := h false
        obtain ⟨x, hx, hx'⟩ := h true
        rw [Finset.mem_singleton] at hz hx
        subst hz hx
        exact ⟨ν, Finset.mem_singleton_self _, h3 y hz' hx'⟩
      lim := fun v => if v then lG else lA
      marks := by rintro (_ | _); exacts [hlA, hlG]
      A := false
      nd := fun _ => pt 2
      sep := by
        rintro (_ | _) hv y z hy hz
        · exact absurd rfl hv
        · exact hsep y z hy (by simpa using hz) }
  hA := rfl
  hN _ := rfl
  hnd := rfl
  inj := hinj
  side := hside
  ne := hne

section One

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0)
  (ha : Tendsto a l (𝓝 0)) {W : ℕ → twoSpheres.S → S2} {W₀ : twoSpheres.S → S2}
  (hW : P1pqU l W W₀) (hWc : Continuous W₀) (hWm : W₀ (Sum.inl (pt 2)) = W₀ (Sum.inr (pt 2)))
  (hWg : ∀ z, W₀ (Sum.inr z) ≠ -pt 2) {g : S2 → S2} (hg : Continuous g)
  {U : ℕ → S2 → S2} {w : ℕ → Fin 3 → S2} (c : ℕ → HolAutS2)
  (hU : ∀ n z, U n z = g (p1NGl β (a n) (W n) ((c n).φ z)))
  (lA lG : Fin 3 → S2) (hlA : ∀ i, Tendsto (fun n => (c n).φ (w n i)) l (𝓝 (lA i)))
  (hlG : ∀ i, Tendsto (fun n => p1cgTheta (a n) ((c n).φ (w n i))) l (𝓝 (lG i)))
  (hinj : Injective lG)
  (hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2))
  (hne : ∃ z z', g (W₀ (Sum.inl z)) ≠ g (W₀ (Sum.inl z')))

include hβ ha0 ha hW hWc hWm hWg hg hU hlA hlG hinj hside hne in
/-- **The limit of `g ∘ ⊕_{a_n} W_n ∘ c_n` for `a_n → 0`**: two components with the coordinates
`c_n` and `Θ_{a_n} ∘ c_n`, and the maps `g ∘ W` on the two spheres. -/
def p1pqT1Of : P1pqT1 l U w :=
  p1pqT1OfU c (fun n => p1MAutComp (c n) (p1pqThAut (a n)))
    (uA := fun z => g (W₀ (Sum.inl z))) (uG := fun z => g (W₀ (Sum.inr z)))
    (ν := g (W₀ (Sum.inl (pt 2))))
    (hg.comp (hWc.comp continuous_inl)) (hg.comp (hWc.comp continuous_inr))
    (fun y z hy hz => by
      have h1 := hW _ _ ((continuous_inl.tendsto z).comp hy)
      have h2 := h1.congr' ((p1pq_gl_far hβ ha0 ha W hy hz).mono fun n hn => hn.symm)
      exact ((hg.tendsto _).comp h2).congr fun n => (hU n (y n)).symm)
    (fun y z hy hz => by
      have h1 := hW _ _ ((continuous_inr.tendsto z).comp hy)
      have h2 := h1.congr' ((p1pq_gl_inner hβ ha0 ha W hy hz
        (h1.eventually (isOpen_ne.mem_nhds (hWg z)))).mono fun n hn => hn.symm)
      exact ((hg.tendsto _).comp h2).congr fun n => (hU n (y n)).symm)
    (fun y hy hy' => by
      have h1 := hW _ _ ((continuous_inl.tendsto (pt 2)).comp hy)
      have h2 := hW _ _ ((continuous_inr.tendsto (pt 2)).comp hy')
      rw [← hWm] at h2
      have h3 := p1pq_gl_neck hβ (a := a) W (by rw [hWm]; exact hWg _)
        (hy.eventually (isOpen_ne.mem_nhds (pt_ne_neg 2))) h1 h2
      exact ((hg.tendsto _).comp h3).congr fun n => (hU n (y n)).symm)
    (fun y z hy hz => p1pq_Theta_sep ha0 ha hy hz)
    lA lG hlA hlG hinj hside hne

end One

/-! ## 4. The chain -/

section Chain

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℕ → ℂ} (ha0₁ : ∀ n, a₁ n ≠ 0)
  (ha0₂ : ∀ n, a₂ n ≠ 0) (hh₂ : ∀ n, ‖a₂ n‖ < 1 / 2) (ha₁ : Tendsto a₁ l (𝓝 0))
  {u : ℕ → chain3.X.S → S2} {u₀ : chain3.X.S → S2} (hu : P1pqU l u u₀) (huc : Continuous u₀)
  (hm₁ : p1cgCmp u₀ 0 (pt 2) = p1cgCmp u₀ 1 (pt 2))
  (hm₂ : p1cgCmp u₀ 1 (-pt 2) = p1cgCmp u₀ 2 (pt 2))
  (hB : ∀ z, p1cgCmp u₀ 1 z ≠ -pt 2) (hC : ∀ z, p1cgCmp u₀ 2 z ≠ -pt 2)

include hu in
lemma p1pq_cmp_tendsto (v : Fin (chain3.k + 1)) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => p1cgCmp (u n) v (y n)) l (𝓝 (p1cgCmp u₀ v z)) :=
  hu _ _ (((NTSph.continuous_comp chain3.k v).tendsto z).comp hy)

include hβ ha0₁ ha₁ hu in
/-- Type `10` in the coordinate of `A`, away from the node. -/
lemma p1pq_gl10_A {y : ℕ → S2} {z : S2} (hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 z))
    (hz : z ≠ pt 2) : Tendsto (fun n => p1cgGl10 (u n) β (a₁ n) (Sum.inl (y n))) l
      (𝓝 (p1cgCmp u₀ 0 z)) :=
  (p1pq_cmp_tendsto hu 0 hy).congr' ((p1pq_gl_far hβ ha0₁ ha₁ (fun n => p1cgW1 (u n)) hy hz).mono
    fun _ hn => hn.symm)

include hβ ha0₁ ha₁ hu hB in
/-- Type `10` in the coordinate of `B`, away from the node with `A`. -/
lemma p1pq_gl10_B {y : ℕ → S2} {z : S2} (hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 z))
    (hz : z ≠ pt 2) : Tendsto (fun n => p1cgGl10 (u n) β (a₁ n) (Sum.inl (y n))) l
      (𝓝 (p1cgCmp u₀ 1 z)) := by
  have hy' : Tendsto (fun n => p1cgTheta (a₁ n) (p1cgSc (a₁ n) (y n))) l (𝓝 z) :=
    hy.congr fun n => (p1cgTheta_Sc (a₁ n) (y n)).symm
  have h1 := p1pq_cmp_tendsto hu 1 hy'
  exact h1.congr' ((p1pq_gl_inner hβ ha0₁ ha₁ (fun n => p1cgW1 (u n)) hy' hz
    (h1.eventually (isOpen_ne.mem_nhds (hB z)))).mono fun _ hn => hn.symm)

include hβ hu hB hm₁ in
/-- Type `10` on the neck of `A` and `B`. -/
lemma p1pq_gl10_AB {y : ℕ → S2} (hy : Tendsto (fun n => p1cgSc (a₁ n) (y n)) l (𝓝 (pt 2)))
    (hy' : Tendsto (fun n => gwIso_R (y n)) l (𝓝 (pt 2))) :
    Tendsto (fun n => p1cgGl10 (u n) β (a₁ n) (Sum.inl (y n))) l
      (𝓝 (p1cgCmp u₀ 0 (pt 2))) := by
  have h2 : Tendsto (fun n => p1cgTheta (a₁ n) (p1cgSc (a₁ n) (y n))) l (𝓝 (pt 2)) :=
    hy'.congr fun n => (p1cgTheta_Sc (a₁ n) (y n)).symm
  have h3 := p1pq_cmp_tendsto hu 1 h2
  rw [← hm₁] at h3
  exact p1pq_gl_neck hβ (a := a₁) (fun n => p1cgW1 (u n)) (by rw [hm₁]; exact hB _)
    (hy.eventually (isOpen_ne.mem_nhds (pt_ne_neg 2))) (p1pq_cmp_tendsto hu 0 hy) h3

variable {g : S2 → S2} (hg : Continuous g) {U : ℕ → S2 → S2} {w : ℕ → Fin 3 → S2}
  (c : ℕ → HolAutS2) (hU : ∀ n z, U n z = g (p1cgGl11 (u n) β (a₁ n) (a₂ n) ((c n).φ z)))
  (hne : ∃ z z', g (p1cgCmp u₀ 0 z) ≠ g (p1cgCmp u₀ 0 z'))

include hβ ha0₂ hh₂ in
/-- Type `11` at sequences with limit `-e₂` is type `10`. -/
lemma p1pq_gl11_neg {y : ℕ → S2} (hy : Tendsto (fun n => gwIso_R (y n)) l (𝓝 (pt 2))) :
    ∀ᶠ n in (l : Filter ℕ), p1cgGl11 (u n) β (a₁ n) (a₂ n) (y n) =
      p1cgGl10 (u n) β (a₁ n) (Sum.inl (y n)) := by
  have hy' := p1pq_R_tendsto.1 hy
  rw [gwIso_R_pt2] at hy'
  exact p1pq_gl_far_neg hβ ha0₂ hh₂ (fun n => p1cgGl10 (u n) β (a₁ n)) hy'

/-- **The chain of three spheres as a limit**, `a₁, a₂ → 0`. -/
def p1pqT2Of (ha₂ : Tendsto a₂ l (𝓝 0)) (s : Fin 3) (m : S2) (hms : m ≠ pt 2 ∧ m ≠ -pt 2)
    (lC : Fin 3 → S2) (hinj : Injective lC) (hls : lC s = pt 2)
    (hmA : ∀ i, Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (w n i))) l (𝓝 (pt 2)))
    (hmBs : Tendsto (fun n => gwIso_R ((c n).φ (w n s))) l (𝓝 m))
    (hmB : ∀ i, i ≠ s → Tendsto (fun n => gwIso_R ((c n).φ (w n i))) l (𝓝 (-pt 2)))
    (hmC : ∀ i, Tendsto (fun n => p1cgTheta (a₂ n) ((c n).φ (w n i))) l (𝓝 (lC i))) :
    P1pqT2 l U w where
  P :=
    { c := ![fun n => p1MAutComp (c n) (p1c8ScAut (a₁ n)), fun n => p1MAutComp (c n) p1pqRAut,
        fun n => p1MAutComp (c n) (p1pqThAut (a₂ n))]
      N := ![{pt 2}, {pt 2, -pt 2}, {pt 2}]
      F := {g (p1cgCmp u₀ 0 (pt 2)), g (p1cgCmp u₀ 1 (-pt 2))}
      u := fun v z => g (p1cgCmp u₀ v z)
      cont := fun v => hg.comp (huc.comp (NTSph.continuous_comp chain3.k v))
      conv := by
        intro v y z hy hz
        fin_cases v
        · replace hy : Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (y n))) l (𝓝 z) := hy
          replace hz : z ≠ pt 2 := by simpa using hz
          have h1 := (p1pq_gl10_A hβ ha0₁ ha₁ hu hy hz).congr' ((p1pq_gl11_neg hβ ha0₂ hh₂
            (p1pq_Sc_sep ha0₁ ha₁ hy hz)).mono fun _ hn => hn.symm)
          exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm
        · replace hy : Tendsto (fun n => gwIso_R ((c n).φ (y n))) l (𝓝 z) := hy
          replace hz : z ≠ pt 2 ∧ z ≠ -pt 2 := by simpa using hz
          have hy' := p1pq_R_tendsto.1 hy
          have hz' : gwIso_R z ≠ pt 2 := fun h => hz.2 (by
            rw [← gwIso_R_R z, h, gwIso_R_pt2])
          have h1 := (p1pq_gl10_B hβ ha0₁ ha₁ hu hB hy hz.1).congr' ((p1pq_gl_far hβ ha0₂ ha₂
            (fun n => p1cgGl10 (u n) β (a₁ n)) hy' hz').mono fun _ hn => hn.symm)
          exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm
        · replace hy : Tendsto (fun n => p1cgTheta (a₂ n) ((c n).φ (y n))) l (𝓝 z) := hy
          replace hz : z ≠ pt 2 := by simpa using hz
          have h1 := p1pq_cmp_tendsto hu 2 hy
          have h2 := h1.congr' ((p1pq_gl_inner hβ ha0₂ ha₂ (fun n => p1cgGl10 (u n) β (a₁ n)) hy
            hz (h1.eventually (isOpen_ne.mem_nhds (hC z)))).mono fun _ hn => hn.symm)
          exact ((hg.tendsto _).comp h2).congr fun n => (hU n (y n)).symm
      neck := by
        intro y h
        obtain ⟨z, hz, hyA⟩ := h 0
        obtain ⟨z', hz', hyB⟩ := h 1
        obtain ⟨z'', hz'', hyC⟩ := h 2
        replace hyA : Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (y n))) l (𝓝 z) := hyA
        replace hyB : Tendsto (fun n => gwIso_R ((c n).φ (y n))) l (𝓝 z') := hyB
        replace hyC : Tendsto (fun n => p1cgTheta (a₂ n) ((c n).φ (y n))) l (𝓝 z'') := hyC
        obtain rfl : z = pt 2 := by simpa using hz
        obtain rfl : z'' = pt 2 := by simpa using hz''
        replace hz' : z' = pt 2 ∨ z' = -pt 2 := by simpa using hz'
        rcases hz' with rfl | rfl
        · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
          have h1 := (p1pq_gl10_AB hβ hu hm₁ hB hyA hyB).congr' ((p1pq_gl11_neg hβ ha0₂ hh₂
            hyB).mono fun _ hn => hn.symm)
          exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm
        · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
          have hy' := p1pq_R_tendsto.1 hyB
          rw [gwIso_R_neg_pt2] at hy'
          have h1 := p1pq_gl10_B hβ ha0₁ ha₁ hu hB hyB (pt_ne_neg 2).symm
          have h2 := p1pq_cmp_tendsto hu 2 hyC
          rw [← hm₂] at h2
          have h3 := p1pq_gl_neck hβ (a := a₂) (fun n => p1cgGl10 (u n) β (a₁ n)) (hB _)
            (hy'.eventually (isOpen_ne.mem_nhds (pt_ne_neg 2))) h1 h2
          exact ((hg.tendsto _).comp h3).congr fun n => (hU n (y n)).symm
      lim := ![fun _ => pt 2, fun i => if i = s then m else -pt 2, lC]
      marks := by
        intro v i
        fin_cases v
        · exact hmA i
        · change Tendsto (fun n => gwIso_R ((c n).φ (w n i))) l (𝓝 (if i = s then m else -pt 2))
          split_ifs with h
          · rw [h]; exact hmBs
          · exact hmB i h
        · exact hmC i
      A := 0
      nd := fun _ => pt 2
      sep := by
        intro v hv y z hy hz
        replace hy : Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (y n))) l (𝓝 z) := hy
        replace hz : z ≠ pt 2 := by simpa using hz
        have h1 := p1pq_Sc_sep ha0₁ ha₁ hy hz
        fin_cases v
        · exact absurd rfl hv
        · exact h1
        · have h2 := p1pq_R_tendsto.1 h1
          rw [gwIso_R_pt2] at h2
          exact p1pq_Theta_sep ha0₂ ha₂ h2 (pt_ne_neg 2).symm }
  nC := -pt 2
  s := s
  hA := rfl
  hN0 := rfl
  hN1 := rfl
  hN2 := rfl
  hnd2 := rfl
  hAC := pt_ne_neg 2
  lim0 _ := rfl
  lim1s := by
    change (if s = s then m else -pt 2) ≠ pt 2 ∧ (if s = s then m else -pt 2) ≠ -pt 2
    rw [if_pos rfl]; exact hms
  lim1 i hi := if_neg hi
  lim2s := hls
  inj := hinj
  ne := hne

/-- **The chain with the second node glued as a limit**, `a₁ → 0`, `a₂ → a ≠ 0`: two components
with the maps `g ∘ u_A` and `g` of the second sphere of type `01`. -/
def p1pqT01Of {a : ℂ} (ha : a ≠ 0) (hah : ‖a‖ < 1 / 2) (ha₂ : Tendsto a₂ l (𝓝 a))
    (lA lG : Fin 3 → S2)
    (hlA : ∀ i, Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (w n i))) l (𝓝 (lA i)))
    (hlG : ∀ i, Tendsto (fun n => gwIso_R ((c n).φ (w n i))) l (𝓝 (lG i))) (hinj : Injective lG)
    (hside : ∀ i, (lA i = pt 2 ∧ lG i ≠ pt 2) ∨ (lA i ≠ pt 2 ∧ lG i = pt 2)) : P1pqT1 l U w :=
  p1pqT1OfU (fun n => p1MAutComp (c n) (p1c8ScAut (a₁ n))) (fun n => p1MAutComp (c n) p1pqRAut)
    (uA := fun z => g (p1cgGl01 u₀ β a (Sum.inl z)))
    (uG := fun z => g (p1cgGl01 u₀ β a (Sum.inr z))) (ν := g (p1cgCmp u₀ 0 (pt 2)))
    (hg.comp (huc.comp (NTSph.continuous_comp chain3.k 0)))
    (hg.comp ((p1cg01_continuous huc hβ a (r := 0)
      ⟨fun y _ h => absurd h (not_lt.2 (norm_nonneg _)),
      fun v hv z => by
        fin_cases v
        · exact absurd rfl hv
        · exact hB z
        · exact hC z⟩).comp continuous_inr))
    (fun y z hy hz => by
      replace hy : Tendsto (fun n => p1cgSc (a₁ n) ((c n).φ (y n))) l (𝓝 z) := hy
      have h1 := (p1pq_gl10_A hβ ha0₁ ha₁ hu hy hz).congr' ((p1pq_gl11_neg hβ ha0₂ hh₂
        (p1pq_Sc_sep ha0₁ ha₁ hy hz)).mono fun _ hn => hn.symm)
      exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm)
    (fun y z hy hz => by
      replace hy : Tendsto (fun n => gwIso_R ((c n).φ (y n))) l (𝓝 z) := hy
      have hy' := p1pq_R_tendsto.1 hy
      have h1 := p1pq_gl_fixed_pt hβ ha ha₂ (W := fun n => p1cgGl10 (u n) β (a₁ n))
        (W₀ := p1cgW2 u₀) (r := 1) (p1cg_exp_lt_one ha hah) (fun x _ _ => hB _) (fun x => hC x)
        hy' (by
          change Tendsto _ _ (𝓝 (p1cgCmp u₀ 1 (rotS ntFlip (gwIso_R z))))
          rw [← p1cg_R_eq_flip, gwIso_R_R]
          exact p1pq_gl10_B hβ ha0₁ ha₁ hu hB hy hz)
        (fun _ => p1pq_cmp_tendsto hu 2 (p1pq_Theta_tendsto ha ha₂ ha0₂ hy'))
      exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm)
    (fun y hy hy' => by
      have h1 := (p1pq_gl10_AB hβ hu hm₁ hB hy hy').congr' ((p1pq_gl11_neg hβ ha0₂ hh₂
        hy').mono fun _ hn => hn.symm)
      exact ((hg.tendsto _).comp h1).congr fun n => (hU n (y n)).symm)
    (fun y z hy hz => p1pq_Sc_sep ha0₁ ha₁ hy hz)
    lA lG hlA hlG hinj hside hne

end Chain

end GWMemoir
