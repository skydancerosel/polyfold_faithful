import GWMemoir.Torus4ZI2

/-!
# The integral of `ev^*τ` over `Z_{0,4}(T^{2n})` from local values: the generic part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definition 9.3.5 (p. 426), (9.21) (p. 441), Theorem 9.5.4 (p. 438) and Theorem 16.2.6 (p. 721).
The statements are for an oriented regular perturbation `P` of any strong ep-bundle model `A`
and a form `ω`, with `Φ : E × ℂ → |supp Θ|` and `G = (ev₁, γ)` as data.

* `t4ziν`: the density `ε · 1_D(e) · b(κ)` on `E × ℂ`, integrable, with
  `∫ = ε · covol(Λ) · 1` (`t4ziν_integral`, from `t4γ_integral_covol`).
* `t4zi_setIntegral_sat`: `∫_{Λ + A'} 1_D(e) h(κ) = ∫_{A'} h(κ)` when the `Λ`-translates of
  `A'` in the first factor are disjoint.
* `T4ziLoc`: the local values `ν(K) = ∫_{Φ⁻¹(K)} g` near a point (Theorem 9.5.4).
* **`t4zi_loc_off`**: near a point where `G ∉ K₀`, if `ω` vanishes on the sheets over `G ∉ K₀`
  and `g ≠ 0` only over `K₀`, the local values are `0 = ∫_{Φ⁻¹(K)} g`.
* **`T4ziSmLoc ε`**: the local sheet formula at the points `Φ(e₀, κ₀)`, `κ₀ ∈ B̄(−1, ½)`, with
  sign `ε`, in the coordinates `(e, κ)` of the sheet `(e, κ) ↦ (κ, [ξ_e])`; **`t4zi_loc_sm`**:
  it gives the local values `∫_{Φ⁻¹(K)} ε 1_D b` there.
* **`t4zi_integral_gen`**: `∫_{(Θ, T̂)} ω = ε · covol(Λ) · 1`.
* **`t4zi_ev_eq_zero_of`**: `f̂^*τ` vanishes on tuples tangent to a submanifold at a point `y`
  with `τ_{f y} = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization Polyfold.EpGroupoid

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-! ## 1. The density `ε · 1_D ⊗ b` -/

/-- **The density `ε · 1_D(e) · b(κ)`** on `E × ℂ`, `D = torusDomain`. -/
def t4ziν (L : TorusLattice E) [Fact L.Cocompact] (ε : ℝ) (p : E × ℂ) : ℝ :=
  ε * ((torusDomain L Fact.out).indicator 1 p.1 * t4γBump p.2)

theorem t4ziν_integrable (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ) :
    Integrable (t4ziν L ε) ((torusBasis hm₀).addHaar.prod volume) := by
  refine Integrable.const_mul ?_ ε
  refine Integrable.mul_prod ?_ ?_
  · refine (integrable_indicator_iff (measurableSet_torusDomain L Fact.out)).2 ?_
    exact integrableOn_const (covolume_pos_lt_top L Fact.out (torusBasis hm₀)
      (torusDomain_isAddFundamentalDomain L Fact.out _)).2.ne
  · exact t4γBumpF.integrable_normed

/-- **`∫ ε · 1_D ⊗ b = ε · covol(Λ) · 1`** (`t4γ_integral_covol`). -/
theorem t4ziν_integral (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ) :
    ∫ p, t4ziν L ε p ∂((torusBasis hm₀).addHaar.prod volume) =
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  unfold t4ziν
  rw [integral_const_mul, t4γ_integral_covol L hm₀]

/-- `b(κ) ≠ 0` forces `κ ∈ B̄(−1, ½)`. -/
lemma t4zi_mem_ball_of_bump {κ : ℂ} (h : t4γBump κ ≠ 0) :
    κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  by_contra hb
  exact h (t4γBump_eq_zero (not_le.1 hb).le)

/-- `dist κ κ₀ < r ≤ ½` with `κ₀ ∈ B̄(−1, ½)` gives `κ ∈ Λ₀ = ℂ \ {0, 1}`. -/
lemma t4zi_mem_Λ_of_ball {κ₀ κ : ℂ} (hκ₀ : κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) {r : ℝ}
    (hr : r ≤ 1 / 2) (hκ : dist κ κ₀ < r) : κ ∈ torus4ΛStd := by
  have h1 : ‖κ + 1‖ < 1 := by
    have := dist_triangle κ κ₀ (-1)
    rw [Metric.mem_closedBall] at hκ₀
    rw [dist_eq_norm, sub_neg_eq_add] at this
    linarith
  refine ⟨fun h0 => ?_, fun h1' => ?_⟩
  · rw [h0, zero_add, norm_one] at h1; exact lt_irrefl _ h1
  · rw [h1'] at h1
    have : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [this] at h1; norm_num at h1

/-! ## 2. Saturations in `E × ℂ` -/

/-- **The integral over the `Λ`-saturation of `A'` against `1_D ⊗ h`**: with the lattice acting
on the first factor, `∫_{Λ + A'} 1_D(e) h(κ) = ∫_{A'} h(κ)` (`setIntegral_inter_saturation` for
`Λ × 0` and `D × ℂ`). -/
theorem t4zi_setIntegral_sat (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) {A' : Set (E × ℂ)} (hA' : MeasurableSet A')
    (hdisj : ∀ γ ∈ L.Λ, ∀ p ∈ A', (γ + p.1, p.2) ∈ A' → γ = 0) (h : ℂ → ℝ) :
    ∫ p in {p : E × ℂ | ∃ γ ∈ L.Λ, (γ + p.1, p.2) ∈ A'},
        (torusDomain L Fact.out).indicator 1 p.1 * h p.2 ∂((torusBasis hm₀).addHaar.prod volume) =
      ∫ p in A', h p.2 ∂((torusBasis hm₀).addHaar.prod volume) := by
  have := torusLattice_countable L
  set Λ' : AddSubgroup (E × ℂ) := L.Λ.prod ⊥ with hΛ'
  have hD := measurableSet_torusDomain L Fact.out
  have key : ∀ (g : Λ') (p : E × ℂ), g +ᵥ p = ((g : E × ℂ).1 + p.1, p.2) := fun g p => by
    obtain ⟨⟨a, b⟩, ha, hb⟩ := g
    have hb0 : b = 0 := hb
    subst hb0
    exact Prod.ext rfl (zero_add p.2)
  have : Countable Λ' := by
    refine Function.Injective.countable (f := fun g : Λ' => (⟨(g : E × ℂ).1, g.2.1⟩ : L.Λ)) ?_
    rintro ⟨⟨a, b⟩, ha, hb⟩ ⟨⟨a', b'⟩, ha', hb'⟩ h
    have hb0 : b = 0 := hb
    have hb0' : b' = 0 := hb'
    subst hb0 hb0'
    have : a = a' := congrArg Subtype.val h
    subst this
    rfl
  have hS : {p : E × ℂ | ∃ γ ∈ L.Λ, (γ + p.1, p.2) ∈ A'} = {p | ∃ γ : Λ', γ +ᵥ p ∈ A'} := by
    ext p
    constructor
    · rintro ⟨γ, hγ, hp⟩
      exact ⟨⟨(γ, 0), hγ, AddSubgroup.zero_mem _⟩, by rw [key]; exact hp⟩
    · rintro ⟨⟨⟨a, b⟩, ha, hb⟩, hp⟩
      have hb0 : b = 0 := hb
      subst hb0
      exact ⟨a, ha, by rw [key] at hp; exact hp⟩
  have hint : ∀ p : E × ℂ, (torusDomain L Fact.out).indicator 1 p.1 * h p.2 =
      (torusDomain L Fact.out ×ˢ univ).indicator (fun q : E × ℂ => h q.2) p := fun p => by
    by_cases hp : p.1 ∈ torusDomain L Fact.out
    · rw [indicator_of_mem hp, indicator_of_mem (mk_mem_prod hp (mem_univ _))]; simp
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h' => hp h'.1)]; simp
  simp_rw [hint]
  rw [setIntegral_indicator (hD.prod MeasurableSet.univ), hS, inter_comm]
  refine setIntegral_inter_saturation (Λ := Λ') (hD.prod MeasurableSet.univ) (fun p => ?_) hA'
    (fun γ a ha hγa => ?_) (fun γ p => ?_)
  · obtain ⟨γ, hγ, huniq⟩ := existsUnique_vadd_mem_torusDomain L Fact.out p.1
    refine ⟨⟨((γ : E), 0), γ.2, AddSubgroup.zero_mem _⟩, ⟨by rw [key]; exact hγ, mem_univ _⟩,
      fun γ' hγ' => ?_⟩
    have h2 : γ' +ᵥ p ∈ torusDomain L Fact.out ×ˢ univ := hγ'
    rw [key] at h2
    obtain ⟨⟨a, b⟩, ha, hb⟩ := γ'
    have hb0 : b = 0 := hb
    subst hb0
    have := huniq ⟨a, ha⟩ h2.1
    subst this
    rfl
  · rw [key] at hγa
    obtain ⟨⟨a', b⟩, ha', hb⟩ := γ
    have hb0 : b = 0 := hb
    subst hb0
    have := hdisj a' ha' a ha hγa
    subst this
    rfl
  · rw [key]

/-! ## 3. Local values of an oriented regular perturbation -/

section Generic

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ} (P : OrientedRegularPerturbation A f m)
  (w : A.baseEP.epFormsInfty (m + 1))

/-- **The local values `ν(K) = ∫_{Φ⁻¹(K)} g` near `s`** (Theorem 9.5.4, (9.21)): an oriented tame
structure describing `T̂`, with sheets in the integration class, over an open `O ∋ s`, whose local
measure of every Borel `K ⊆ O` is `∫_{Φ⁻¹(K)} g`. -/
def T4ziLoc {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (Φ : β → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) (g : β → ℝ)
    (s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) : Prop :=
  ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ s ∈ O ∧
    ∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
      (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
      Subtype.val '' O ⊆ A.X.π '' C.U ∧
      ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K → K ⊆ O →
        C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
          (Nat.succ_pos m)) w (Subtype.val '' K) = ∫ p in Φ ⁻¹' K, g p ∂μ

/-- **The local values vanish where `G ∉ K₀`** ((9.21)): if `ω` vanishes on the tuples tangent to
smooth submanifolds at the points over `G ∉ K₀`, and `g ≠ 0` only where `G ∘ Φ ∈ K₀`, then near a
point with `G ∉ K₀` the local measure and `∫_{Φ⁻¹(K)} g` are both `0`. -/
theorem t4zi_loc_off {Q : Type*} [TopologicalSpace Q] (G : A.X.OrbitSpace → Q)
    (hG : Continuous G) {K₀ : Set Q} (hK₀ : IsClosed K₀)
    (hw : ∀ N, A.X.PObj.IsSmoothSubmanifold N → ∀ y ∈ N, G (A.X.π y) ∉ K₀ →
      ∀ α : Fin (m + 1) → A.X.PObj.TangentSpace,
        (∀ i, α i ∈ A.X.PObj.submanifoldTangent N y) →
          (A.baseEP.epFormsInftyEval (m + 1)).ev w α = 0)
    {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (Φ : β → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) (g : β → ℝ)
    (hg : ∀ p, g p ≠ 0 → G (Φ p).1 ∈ K₀)
    (s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) (hs : G s.1 ∉ K₀) :
    T4ziLoc P w μ Φ g s := by
  obtain ⟨x, hx, hxs⟩ := s.2
  have hW' : IsOpen (A.X.π ⁻¹' (G ⁻¹' K₀ᶜ)) :=
    (hK₀.isOpen_compl.preimage hG).preimage A.X.continuous_π
  have hxW : x ∈ A.X.π ⁻¹' (G ⁻¹' K₀ᶜ) := by
    change G (A.X.π x) ∉ K₀
    rw [hxs]; exact hs
  obtain ⟨C, hS, hCT, hCW⟩ := t4zi_exists_tame_subset P hx hW' hxW
  refine ⟨Subtype.val ⁻¹' (A.X.π '' C.U),
    (A.X.proposition_7_1_8 _ C.isOpen_U).preimage continuous_subtype_val,
    ⟨x, C.mem_U, hxs⟩, x, C, hS, hCT, image_preimage_subset _ _, fun K _ hKO => ?_⟩
  rw [t4zi_localMeasure_eq_zero _ _ C _ fun i y hy α hα =>
    hw _ (C.isSmoothSubmanifold i) y hy (hCW (C.subset_U i hy)) α hα]
  refine (setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_).symm
  obtain ⟨y, hyU, hyp⟩ := hKO hp
  by_contra hne
  have h1 : G (A.X.π y) ∉ K₀ := hCW hyU
  rw [hyp] at h1
  exact h1 (hg p hne)

/-- **The local sheet formula at the smooth constant maps over `B̄(−1, ½)`, with sign `ε`**
(Definition 9.3.5, (9.21)): at `Φ(e₀, κ₀)` there are `0 < r ≤ ½`, an open `O ∋ Φ(e₀, κ₀)` inside
`Φ(B((e₀, κ₀), r))`, and an oriented tame structure `C` describing `T̂`, with sheets in the
integration class and `O ⊆ |U(C)|`, whose local measure of `Φ(A')` is `ε ∫_{A'} b(κ)` for the
measurable `A' ⊆ B((e₀, κ₀), r)` with `Φ(A') ⊆ O`. -/
def T4ziSmLoc {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) : Prop :=
  ∀ (e₀ : E) (κ₀ : ℂ), κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) →
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ Φ (e₀, κ₀) ∈ O ∧
        O ⊆ Φ '' Metric.ball (e₀, κ₀) r ∧
        ∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
          (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
          Subtype.val '' O ⊆ A.X.π '' C.U ∧
          ∀ A' ⊆ Metric.ball (e₀, κ₀) r, MeasurableSet A' → Φ '' A' ⊆ O →
            C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
              (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
              ε * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume)

/-- **The local values near the smooth constant maps** ((9.21)): from `T4ziSmLoc ε`, near
`Φ(e₀, κ₀)`, `κ₀ ∈ B̄(−1, ½)`, the local measure of the Borel `K` is `∫_{Φ⁻¹(K)} ε 1_D b`:
`Φ⁻¹(K)` is, up to points where `b = 0`, the `Λ`-saturation of `Φ⁻¹(K) ∩ B((e₀, κ₀), r)`, whose
translates are disjoint (`r ≤ ½`), and `t4zi_setIntegral_sat`. -/
theorem t4zi_loc_sm (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦeq : ∀ p q, Φ p = Φ q ↔ t4ziR p.2 = t4ziR q.2 ∧ -p.1 + q.1 ∈ L.Λ)
    (hsm : T4ziSmLoc P w hm₀ ε Φ)
    (s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hs : ∃ e : E, ∃ κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2), Φ (e, κ) = s) :
    T4ziLoc P w ((torusBasis hm₀).addHaar.prod volume) Φ (t4ziν L ε) s := by
  obtain ⟨e₀, κ₀, hκ₀, rfl⟩ := hs
  obtain ⟨r, hr0, hr, O, hO, hsO, hOΦ, x, C, hS, hCT, hOU, hloc⟩ := hsm e₀ κ₀ hκ₀
  refine ⟨O, hO, hsO, x, C, hS, hCT, hOU, fun K hK hKO => ?_⟩
  have hKm := hΦm K hK
  have hBΛ : ∀ q ∈ Metric.ball (e₀, κ₀) r, q.2 ∈ torus4ΛStd := fun q hq =>
    t4zi_mem_Λ_of_ball hκ₀ hr (lt_of_le_of_lt (le_max_right (dist q.1 e₀) _)
      (by have h := hq; rw [Metric.mem_ball, Prod.dist_eq] at h; exact h))
  have hA'K : Φ '' (Φ ⁻¹' K ∩ Metric.ball (e₀, κ₀) r) = K := by
    refine Subset.antisymm (fun _ ⟨q, hq, hq'⟩ => hq' ▸ hq.1) fun k hk => ?_
    obtain ⟨q, hq, rfl⟩ := hOΦ (hKO hk)
    exact ⟨q, ⟨hk, hq⟩, rfl⟩
  have hl := hloc _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
    (hA'K.symm ▸ hKO)
  rw [hA'K] at hl
  rw [hl]
  unfold t4ziν
  rw [integral_const_mul]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm (s := {p : E × ℂ | ∃ γ ∈ L.Λ,
      (γ + p.1, p.2) ∈ Φ ⁻¹' K ∩ Metric.ball (e₀, κ₀) r}),
    t4zi_setIntegral_sat L hm₀ (hKm.inter Metric.isOpen_ball.measurableSet)]
  · rintro γ hγ p hp hγp
    by_contra hγ0
    have h1 := L.sep γ hγ hγ0
    have h2 : dist (γ + p.1, p.2) p < 2 * r := by
      have := dist_triangle (γ + p.1, p.2) (e₀, κ₀) p
      rw [dist_comm (e₀, κ₀) p] at this
      have h3 : dist (γ + p.1, p.2) (e₀, κ₀) < r := hγp.2
      have h4 : dist p (e₀, κ₀) < r := hp.2
      linarith
    have h5 : ‖γ‖ ≤ dist (γ + p.1, p.2) p := by
      rw [Prod.dist_eq]
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [dist_eq_norm, add_sub_cancel_right]
    linarith
  · rintro p ⟨γ, hγ, hp⟩
    have he : Φ p = Φ (γ + p.1, p.2) :=
      (hΦeq p (γ + p.1, p.2)).2 ⟨rfl, by
        have h' : -p.1 + (γ + p.1) = γ := by rw [← add_assoc]; exact neg_add_cancel_comm p.1 γ
        change -p.1 + (γ + p.1) ∈ L.Λ
        rw [h']; exact hγ⟩
    change Φ p ∈ K
    rw [he]
    exact hp.1
  · rintro p ⟨hpK, hpS⟩
    by_contra hne
    have hb : t4γBump p.2 ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hpΛ := t4zi_mem_Λ (t4zi_mem_ball_of_bump hb)
    obtain ⟨q, hq, hqp⟩ := hOΦ (hKO hpK)
    obtain ⟨hR, hΛ⟩ := (hΦeq q p).1 hqp
    have h2 : q.2 = p.2 := by
      rw [← t4ziR_val (hBΛ q hq), ← t4ziR_val hpΛ, hR]
    have hq' : ((-(-q.1 + p.1) + p.1, p.2) : E × ℂ) = q := by
      rw [← h2]; exact Prod.ext (by simp) rfl
    refine hpS ⟨-(-q.1 + p.1), neg_mem hΛ, ?_, ?_⟩
    · change Φ _ ∈ K
      rw [hq', hqp]
      exact hpK
    · rw [hq']
      exact hq

/-- **`∫_{(Θ, T̂)} ω = ε · covol(Λ) · 1`** (Theorem 9.5.4 through `t4zi_integral_eq_of_param`):
`ν(K) = ∫_{Φ⁻¹(K)} ε 1_D b` near the points `Φ(e, κ)`, `κ ∈ B̄(−1, ½)` (`t4zi_loc_sm`) and near
every point with `G ∉ K₀` (`t4zi_loc_off`), and `∫ ε 1_D b = ε · covol(Λ) · 1`. -/
theorem t4zi_integral_gen (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ)
    {Q : Type*} [TopologicalSpace Q] (G : A.X.OrbitSpace → Q)
    (hG : Continuous G) {K₀ : Set Q} (hK₀ : IsClosed K₀)
    (hw : ∀ N, A.X.PObj.IsSmoothSubmanifold N → ∀ y ∈ N, G (A.X.π y) ∉ K₀ →
      ∀ α : Fin (m + 1) → A.X.PObj.TangentSpace,
        (∀ i, α i ∈ A.X.PObj.submanifoldTangent N y) →
          (A.baseEP.epFormsInftyEval (m + 1)).ev w α = 0)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦeq : ∀ p q, Φ p = Φ q ↔ t4ziR p.2 = t4ziR q.2 ∧ -p.1 + q.1 ∈ L.Λ)
    (hsm : T4ziSmLoc P w hm₀ ε Φ)
    (hphi : ∀ s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)), G s.1 ∈ K₀ →
      ∃ e : E, ∃ κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2), Φ (e, κ) = s)
    (hg : ∀ p, t4ziν L ε p ≠ 0 → G (Φ p).1 ∈ K₀) :
    P.integral w = ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  rw [← t4ziν_integral L hm₀ ε]
  refine t4zi_integral_eq_of_param P w _ Φ hΦm _ (t4ziν_integrable L hm₀ ε) fun s => ?_
  by_cases hs : G s.1 ∈ K₀
  · exact t4zi_loc_sm P w L hm₀ ε Φ hΦm hΦeq hsm s (hphi s hs)
  · exact t4zi_loc_off P w G hG hK₀ hw _ Φ _ hg s hs

end Generic

/-! ## 4. `f̂^*τ` vanishes where `τ` does -/

section Pullback

open Polyfold.PolyfoldClass EPLocalization EPLocalization.EPLoc CategoryTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) {k : ℕ}
  {Z : Type u} [TopologicalSpace Z] {p : PolyfoldStructure Z}

/-- **`f̂^*τ` vanishes on tuples tangent to a submanifold at `y` when `τ_{f y} = 0`** (2021
Theorem 16.2.6): the value is `τ_{f y}(TΦ α)` (`t4zi_ev_pullback_toScForm`). -/
theorem t4zi_ev_eq_zero_of {f : p.X.Obj → X}
    (hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f)
    (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {G : Z → X}
    (hG : ∀ x, G (p.β (p.X.X.π x)) = f x) {c : PolyfoldClass Z}
    (hp : (⟦p⟧ : PolyfoldClass Z) = c) (τ : ManifoldForm I M k)
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) {N : Set p.X.Obj}
    (hN : p.X.X.PObj.IsSmoothSubmanifold N) {y : p.X.Obj} (hy : y ∈ N)
    (hy0 : τ (h (f y)) = 0)
    {α : Fin k → p.X.X.PObj.TangentSpace} (hα : ∀ i, α i ∈ p.X.X.PObj.submanifoldTangent N y) :
    (p.X.epFormsInftyEval k).ev (ScForm.toStructure p hp
      (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hG hp) k
        (toScForm I M h τ hτ))) α = 0 :=
  (t4zi_ev_pullback_toScForm h p hf hinv hG hp τ hτ hN hy hα).trans
    (t4zi_evalFamily_eq_zero h hf τ α fun i => by rw [(hα i).1]; exact hy0)

end Pullback

end GWMemoir
