import GWMemoir.General.CompactnessContractionDetach
import GWMemoir.General.CompactnessPresentationNecks
import GWMemoir.General.BubbleTreeInitial

/-!
# The limit of the maps after a sphere is detached

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Remark 4.10.  Let `Y_n` be glued surfaces of `X` with a
sphere attached at `x`, and let the maps `U_n` converge to `V`, without loss of energy in the necks.  If `V` is constant on
the sphere, then there is no energy on the sphere in the limit.  Hence the necks of the presentation over `X`, which are
contained in the necks of the first presentation and a compact part of the sphere, have no energy in the limit.

## Main results

* `GluedPresentation.exists_charts_energy`: charts of `Y_n` of small energy near a point where `V` is constant.
* `GluedPresentation.Detaches.exists_neck_subset`: the necks after the sphere is detached.
* **`GluedPresentation.Detaches.limMass`**: no energy is lost in the necks.
* **`GluedPresentation.Detaches.exists_bubbleLimit`**: the convergence of the maps over `X`, for a subsequence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
variable {m : ℕ}

namespace GluedPresentation

/-! ## 1. Charts of small energy -/

section Charts

variable {X : NodalSurface m} {Y : ℕ → NodalSurface m} {P : GluedPresentation X Y}

/-- **Charts of small energy** near a point where the limit is constant. -/
theorem exists_charts_energy {U : ∀ n, (Y n).S → Q} {V : X.S → Q} (hVh : IsJHolMap J X V)
    (hU : ∀ n φ, P1soHolChart (Y n) φ → IsJHol J (fun z => U n (φ.symm z)) φ.target)
    (hconv : ∀ p, p ∉ nodalPts X → SmoothConvAt E2 E atTop (fun n p => U n (P.toY n p)) V p)
    {p : X.S} (hp : p ∉ nodalPts X) (hV : ∀ᶠ q in 𝓝 p, V q = V p) :
    ∃ O ∈ 𝓝 p, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∃ (Φ : OpenPartialHomeomorph (Y n).S ℂ), P1soHolChart (Y n) Φ ∧
      energy om J (fun z => U n (Φ.symm z)) Φ.target < ε ∧ ∀ q ∈ O, ∃ w ∈ Φ.target, Φ.symm w = P.toY n q := by
  have hW : {q | V q = V p} ∩ (nodalPts X)ᶜ ∈ 𝓝 p :=
    inter_mem hV ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨φ, hφ, hpφ, h0, h1, hs⟩ := exists_unit_chart (k := X.j) p hW
  have hφ' : P1soHolChart X φ := ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
  obtain ⟨f, ρ₀, hρ₀, hρ₁, hf, hΦ⟩ := P.exists_charts hp hφ hpφ h0 h1
  have hb1 : ball (0 : ℂ) ρ₀ ⊆ φ.target := fun z hz => h1 (ball_subset_closedBall (ball_subset_ball hρ₁ hz))
  have hsW : ∀ z ∈ ball (0 : ℂ) ρ₀, V (φ.symm z) = V p ∧ φ.symm z ∉ nodalPts X := fun z hz =>
    hs (φ.map_target (hb1 hz))
  -- the maps on the disc
  set u : ℕ → ℂ → Q := fun n z => U n (P.toY n (f n (φ.symm z))) with hu
  have hloc : SmoothLocConv E u (fun z => V (φ.symm z)) (ball 0 ρ₀) := by
    refine smoothLocConv_of_smoothConvAt isOpen_ball fun z hz => ?_
    exact smoothConvAt_symm_chart hφ' (hb1 hz) (SmoothConvAt.comp (f := fun n => f n) (g := fun q => q)
      (f₂ := fun n p => U n (P.toY n p)) (hconv _ (hsW z hz).2) (hf _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hΦ ρ₀ hρ₀ le_rfl)
  have hhol : ∀ n, IsJHol J (u (n + N)) (ball 0 ρ₀) := fun n => by
    obtain ⟨Φ, a1, a2, a3⟩ := hN (n + N) (Nat.le_add_left _ _)
    have := hU _ Φ a1
    simp only [a2, a3] at this
    exact this
  have hvhol : IsJHol J (fun z => V (φ.symm z)) (ball 0 ρ₀) := (hVh φ hφ').mono hb1
  have hE := (hloc.comp_index (tendsto_add_atTop_nat N)).tendsto_energy (om := om) isOpen_ball hvhol
    (Exhausts.const isOpen_ball) hhol (isCompact_closedBall (0 : ℂ) (ρ₀ / 2)) (closedBall_subset_ball (by linarith))
  have hE0 : energy om J (fun z => V (φ.symm z)) (closedBall 0 (ρ₀ / 2)) = 0 := by
    refine le_antisymm ((energy_mono _ (closedBall_subset_ball (half_lt_self hρ₀))).trans ?_) bot_le
    rw [energy_congr isOpen_ball (v := fun _ => V p) fun z hz => (hsW z hz).1, energy_const]
  rw [hE0] at hE
  -- the points which are covered
  have hcov : ∀ᶠ z in atTop ×ˢ 𝓝 p, (f z.1).symm z.2 ∈ φ.source ∧ φ ((f z.1).symm z.2) ∈ ball (0 : ℂ) (ρ₀ / 2) := by
    have a1 : Tendsto (fun z : ℕ × X.S => (f z.1).symm z.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := (smoothConvAt_symm_id hf p).tendsto
    have a2 : Tendsto φ (𝓝 p) (𝓝 0) := by have := (φ.continuousAt hpφ).tendsto; rwa [h0] at this
    exact (a1.eventually (φ.open_source.mem_nhds hpφ)).and ((a2.comp a1).eventually (ball_mem_nhds _ (half_pos hρ₀)))
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hcov
  refine ⟨{q | B q}, hB, fun ε hε => ?_⟩
  have hE1 : ∀ᶠ n in atTop, energy om J (u n) (closedBall 0 (ρ₀ / 2)) < ε :=
    (tendsto_add_atTop_iff_nat (f := fun n => energy om J (u n) (closedBall 0 (ρ₀ / 2))) N).1 hE |>.eventually
      (gt_mem_nhds hε)
  filter_upwards [hE1, hA, hΦ (ρ₀ / 2) (half_pos hρ₀) (half_le_self hρ₀.le)] with n hn hAn ⟨Φ, a1, a2, a3⟩
  refine ⟨Φ, a1, ?_, fun q hq => ?_⟩
  · rw [a2]
    have : (fun z => U n (Φ.symm z)) = u n := funext fun z => by rw [a3]
    rw [this]
    exact (energy_mono _ ball_subset_closedBall).trans_lt hn
  · obtain ⟨b1, b2⟩ := hAB hAn hq
    refine ⟨φ ((f n).symm q), a2 ▸ b2, ?_⟩
    rw [a3, φ.left_inv b1, (f n).apply_symm_apply]

end Charts

/-! ## 2. The necks -/

variable {X : NodalSurface m} {x : X.S} {Y : ℕ → NodalSurface m} {P : GluedPresentation (attach X x) Y}
  {R : GluedPresentation X Y}

variable (P) in
/-- The part of the sphere which does not lie on the discs of radius `ρ` at the nodal points. -/
def spherePart (ρ : ℝ) : Set S2 := {s | ∀ z : nodalPts (attach X x), (Sum.inr s : X.S ⊕ S2) ∉ P.𝒟.disk z ρ}

lemma isCompact_spherePart (ρ : ℝ) : IsCompact (P.spherePart ρ) := by
  refine IsClosed.isCompact ?_
  have : P.spherePart ρ = ⋂ z : nodalPts (attach X x), (Sum.inr : S2 → X.S ⊕ S2) ⁻¹' (P.𝒟.disk z ρ)ᶜ := by
    ext s; exact ⟨fun h => mem_iInter.2 fun z => h z, fun h z => mem_iInter.1 h z⟩
  rw [this]
  exact isClosed_iInter fun z => (SmallDiskStructure.isOpen_disk z ρ).isClosed_compl.preimage continuous_inr

lemma inr_notMem_nodalPts_of_spherePart {ρ : ℝ} (hρ : 0 < ρ) {s : S2} (hs : s ∈ P.spherePart ρ) :
    (Sum.inr s : X.S ⊕ S2) ∉ nodalPts (attach X x) := fun h => hs ⟨_, h⟩ (SmallDiskStructure.self_mem_disk _ hρ)

/-- **The necks after the sphere is detached** lie in the necks of the first presentation and in a compact part of the
sphere without nodal points. -/
theorem Detaches.exists_neck_subset (h : P.Detaches R) {ρ' : ℝ} (hρ' : 0 < ρ') (hρ1 : ρ' ≤ 1) {x₀ : X.S}
    {χ : OpenPartialHomeomorph X.S ℂ} (hχ : AttachDisk R.𝒟 x₀ χ) (hx₀ : x₀ ∈ nodalPts X ∨ x₀ = x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n in atTop, ∀ w : ℂ, w ≠ 0 → w ∈ annulus (‖parAt x₀ (R.c n)‖ / ρ) ρ →
      (∃ z : nodalPts (attach X x), ∃ v ∈ annulus (‖(P.c n).at' z‖ / ρ') ρ',
        P.toY n (P.𝒟.pt z v) = R.toY n (χ.symm w)) ∨
      ∃ s ∈ P.spherePart ρ', P.toY n (Sum.inr s : X.S ⊕ S2) = R.toY n (χ.symm w) := by
  classical
  set good : ℕ × ℂ → Prop := fun t => (∃ z : nodalPts (attach X x), ∃ v ∈ annulus (‖(P.c t.1).at' z‖ / ρ') ρ',
    P.toY t.1 (P.𝒟.pt z v) = R.toY t.1 (χ.symm t.2)) ∨
      ∃ s ∈ P.spherePart ρ', P.toY t.1 (Sum.inr s : X.S ⊕ S2) = R.toY t.1 (χ.symm t.2) with hgood
  set L : Filter (ℕ × ℂ) := (atTop ×ˢ 𝓝 0 ⊓ comap (fun t : ℕ × ℂ => parAt x₀ (R.c t.1) / t.2) (𝓝 0)) ⊓
    𝓟 {t | t.2 ≠ 0} with hL
  have key : ∀ᶠ t in L, good t := by
    refine mem_iff_ultrafilter.2 fun g hg => ?_
    change ∀ᶠ t in (g : Filter (ℕ × ℂ)), good t
    have g1 : Tendsto (fun t : ℕ × ℂ => t) g (atTop ×ˢ 𝓝 0) := hg.trans (inf_le_left.trans inf_le_left)
    have gn : Tendsto (fun t : ℕ × ℂ => t.1) g atTop := tendsto_fst.comp g1
    have gw : Tendsto (fun t : ℕ × ℂ => t.2) g (𝓝 0) := tendsto_snd.comp g1
    have gc : Tendsto (fun t : ℕ × ℂ => parAt x₀ (R.c t.1) / t.2) g (𝓝 0) :=
      tendsto_iff_comap.2 (hg.trans (inf_le_left.trans inf_le_right))
    have g0 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), t.2 ≠ 0 := hg.trans inf_le_right (mem_principal_self _)
    have small : ∀ {f : ℕ × ℂ → ℂ}, Tendsto f g (𝓝 0) → ∀ r : ℝ, 0 < r → ∀ᶠ t in (g : Filter (ℕ × ℂ)), ‖f t‖ < r :=
      fun {f} hf r hr => by
        have := hf.norm; rw [norm_zero] at this; exact this.eventually (gt_mem_nhds hr)
    have hχ0 : Tendsto χ.symm (𝓝 0) (𝓝 x₀) := by
      have := (χ.continuousAt_symm (hχ.target (mem_closedBall_self zero_le_one))).tendsto
      rwa [hχ.symm_zero] at this
    have hpt0 : ∀ y : nodalPts X, Tendsto (R.𝒟.pt y) (𝓝 0) (𝓝 y.1) := fun y => by
      have := (SmallDiskStructure.contMDiffAt_pt (𝒟 := R.𝒟) (x := y) (z := 0) (by simp)).continuousAt.tendsto
      rwa [SmallDiskStructure.pt_zero] at this
    -- the points of the neck over `X`
    have hq : ∀ᶠ t in (g : Filter (ℕ × ℂ)), χ.symm t.2 ∈ R.𝒟.dom (R.c t.1) ∧ ‖t.2‖ < 1 := by
      filter_upwards [small gw 1 one_pos, small gc 1 one_pos, g0] with t a1 a2 a3
      rw [norm_div, div_lt_one (norm_pos_iff.2 a3)] at a2
      exact ⟨hχ.mem_dom a1 (Or.inl a2), a1⟩
    -- limits of the lifts to the first presentation
    have claim : ∀ (p : ℕ × ℂ → X.S ⊕ S2) (p₀ : X.S ⊕ S2), (∀ᶠ t in (g : Filter (ℕ × ℂ)), P.toY t.1 (p t) =
        R.toY t.1 (χ.symm t.2)) → Tendsto p g (𝓝 p₀) → p₀ ∈ nodalPts (attach X x) ∨ p₀ ∈ range Sum.inr := by
      intro p p₀ hp hlim
      by_contra hn
      rw [not_or] at hn
      obtain ⟨hn, hnr⟩ := hn
      rcases p₀ with q | s
      swap
      · exact hnr ⟨s, rfl⟩
      have hqx : q ≠ x := fun e => hn ((mem_nodalPts_attach x).2 (Or.inl (congrArg Sum.inl e)))
      have hqn : q ∉ nodalPts X := fun e => hn ((mem_nodalPts_attach x).2 (Or.inr (Or.inr ⟨q, e, (attachPt_of_ne hqx).symm⟩)))
      have b1 : Tendsto (fun t : ℕ × ℂ => (t.1, p t)) g (atTop ×ˢ 𝓝 (Sum.inl q)) := gn.prodMk hlim
      have b3 := b1.eventually (P.eventually_mem_dom hn)
      have b0 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p t ∈ range (Sum.inl : X.S → X.S ⊕ S2) :=
        hlim.eventually (isOpen_range_inl.mem_nhds ⟨q, rfl⟩)
      set r : ℕ × ℂ → X.S := fun t => Sum.elim id (fun _ => x) (p t) with hr
      have hrl : Tendsto r g (𝓝 q) := ((continuous_id.sumElim continuous_const).tendsto (Sum.inl q)).comp hlim
      have hx0q : x₀ ≠ q := fun e => hx₀.elim (fun h => hqn (e ▸ h)) fun h => hqx (e.symm.trans h)
      by_cases hx₀n : x₀ ∈ nodalPts X
      · set y₀ : nodalPts X := ⟨x₀, hx₀n⟩ with hy₀
        have hχy : R.𝒟.chart y₀ = χ := hχ.nodal y₀ rfl
        have b4 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), r t = χ.symm t.2 ∨
            r t = R.𝒟.pt (partner y₀) (parAt x₀ (R.c t.1) / t.2) := by
          filter_upwards [hp, b0, b3, hq] with t c1 ⟨q', c2⟩ c3 c4
          have hrq : r t = q' := by rw [hr]; dsimp only; rw [← c2]; rfl
          rw [← c2] at c1 c3
          obtain ⟨d1, d2⟩ := h _ _ c3
          have c5 : R.toY t.1 (χ.symm t.2) = R.toY t.1 q' := c1.symm.trans d2.symm
          rw [hrq]
          rcases (toY_eq_iff c4.1 d1).1 c5 with c6 | ⟨y, c6⟩
          · exact Or.inl c6.symm
          · have hyx : y.1 = x₀ := by
              by_contra hne
              exact disjoint_left.1 (hχ.disjoint y hne) (SmallDiskStructure.disk_subset_cdisk _ _ c6.2.1)
                (mem_unit_disc _ c4.2.le)
            obtain rfl : y = y₀ := Subtype.ext hyx
            right
            rw [c6.eq_trans, SmallDiskStructure.trans, hχy,
              χ.right_inv (hχ.target (by simpa using c4.2.le)), parAt_of_eq x₀ _ (y := y₀) rfl]
        rcases Ultrafilter.eventually_or.1 b4 with b5 | b5
        · exact hx0q (tendsto_nhds_unique (hrl.congr' b5) (hχ0.comp gw)).symm
        · exact hqn (tendsto_nhds_unique (hrl.congr' b5) ((hpt0 (partner y₀)).comp gc) ▸ (partner y₀).2)
      · have b4 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), r t = χ.symm t.2 := by
          filter_upwards [hp, b0, b3, hq] with t c1 ⟨q', c2⟩ c3 c4
          have hrq : r t = q' := by rw [hr]; dsimp only; rw [← c2]; rfl
          rw [← c2] at c1 c3
          obtain ⟨d1, d2⟩ := h _ _ c3
          have c5 : R.toY t.1 (χ.symm t.2) = R.toY t.1 q' := c1.symm.trans d2.symm
          rw [hrq]
          rcases (toY_eq_iff c4.1 d1).1 c5 with c6 | ⟨y, c6⟩
          · exact c6.symm
          · exact absurd (mem_unit_disc _ c4.2.le) (disjoint_left.1 (hχ.disjoint y fun e => hx₀n (e ▸ y.2))
              (SmallDiskStructure.disk_subset_cdisk _ _ c6.2.1))
        exact hx0q (tendsto_nhds_unique (hrl.congr' b4) (hχ0.comp gw)).symm
    choose p hpd hpe using fun t : ℕ × ℂ => P.exists_toY t.1 (R.toY t.1 (χ.symm t.2))
    haveI : CompactSpace (X.S ⊕ S2) := (inferInstance : CompactSpace (attach X x).S)
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.ultrafilter_le_nhds (g.map p) (by simp)
    have hpl : Tendsto p g (𝓝 p₀) := hp₀
    by_cases hz : p₀ ∈ nodalPts (attach X x)
    swap
    · -- the limit is an ordinary point of the sphere
      obtain ⟨s₀, hs₀⟩ := (claim p p₀ (Eventually.of_forall hpe) hpl).resolve_left hz
      have b0 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p t ∈ range (Sum.inr : S2 → X.S ⊕ S2) :=
        hpl.eventually (isOpen_range_inr.mem_nhds ⟨s₀, hs₀⟩)
      have hann : ∀ z : nodalPts (attach X x), ∀ᶠ t in (g : Filter (ℕ × ℂ)), p t ∈ P.𝒟.disk z ρ' →
          ‖(P.c t.1).at' z‖ / ρ' < ‖P.𝒟.chart z (p t)‖ := fun z => by
        by_cases hzc : p₀ ∈ P.𝒟.cdisk z 1
        · have a1 : Tendsto (fun t => ‖P.𝒟.chart z (p t)‖) g (𝓝 ‖P.𝒟.chart z p₀‖) :=
            (((P.𝒟.chart z).continuousAt hzc.1).tendsto.comp hpl).norm
          have a2 : P.𝒟.chart z p₀ ≠ 0 := fun e => hz (by
            have := SmallDiskStructure.pt_chart hzc.1
            rw [e, SmallDiskStructure.pt_zero] at this
            exact this ▸ z.2)
          have a3 : Tendsto (fun t : ℕ × ℂ => ‖(P.c t.1).at' z‖ / ρ') g (𝓝 0) := by
            have := (((P.c_lim z).comp gn).norm).div_const ρ'
            simpa using this
          filter_upwards [a3.eventually_lt a1 (norm_pos_iff.2 a2)] with t ht _ using ht
        · filter_upwards [hpl.eventually ((SmallDiskStructure.isClosed_cdisk z le_rfl).isOpen_compl.mem_nhds hzc)] with t ht ht'
          exact absurd (SmallDiskStructure.disk_subset_cdisk _ _ (SmallDiskStructure.disk_mono hρ1 ht')) ht
      filter_upwards [b0, eventually_all.2 hann] with t ⟨s, hs⟩ c2
      by_cases c3 : ∃ z, p t ∈ P.𝒟.disk z ρ'
      · obtain ⟨z, c3⟩ := c3
        exact Or.inl ⟨z, P.𝒟.chart z (p t), ⟨c2 z c3, c3.2⟩, by rw [SmallDiskStructure.pt_chart c3.1]; exact hpe t⟩
      · refine Or.inr ⟨s, fun z hzs => c3 ⟨z, hs ▸ hzs⟩, ?_⟩
        rw [hs]; exact hpe t
    set z : nodalPts (attach X x) := ⟨p₀, hz⟩ with hzd
    have hsrc : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p t ∈ P.𝒟.disk z ρ' :=
      hpl.eventually ((SmallDiskStructure.isOpen_disk z ρ').mem_nhds (SmallDiskStructure.self_mem_disk z hρ'))
    have hne : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P.𝒟.chart z (p t) ≠ 0 := by
      filter_upwards [hsrc, hq, g0] with t c1 c2 c3 c4
      have c5 : p t = p₀ := by
        have := SmallDiskStructure.pt_chart c1.1
        rw [c4, SmallDiskStructure.pt_zero] at this; exact this.symm
      have c6 : χ.symm t.2 ∈ nodalPts X := by
        rw [← toY_mem_nodalPts_iff c2.1, ← hpe t, toY_mem_nodalPts_iff (hpd t), c5]; exact hz
      exact hχ.notMem_nodalPts (mem_unit_disc _ c2.2.le) (hχ.symm_ne c2.2.le c3) c6
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (g : Filter (ℕ × ℂ))) fun t =>
      lt_or_ge (‖(P.c t.1).at' z‖ / ρ') ‖P.𝒟.chart z (p t)‖) with d | d
    · filter_upwards [d, hsrc] with t c1 c2
      exact Or.inl ⟨z, P.𝒟.chart z (p t), ⟨c1, c2.2⟩, by rw [SmallDiskStructure.pt_chart c2.1]; exact hpe t⟩
    · have e1 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P.𝒟.RelAt (P.c t.1) z (p t) (P.𝒟.trans (P.c t.1) z (p t)) ∧
          ρ' ≤ ‖(P.c t.1).at' z / P.𝒟.chart z (p t)‖ := by
        filter_upwards [d, hsrc, hne] with t c1 c2 c3
        have c4 : 0 < ‖P.𝒟.chart z (p t)‖ := norm_pos_iff.2 c3
        have c5 : (P.c t.1).at' z ≠ 0 := fun c6 => by
          rw [c6, norm_zero, zero_div] at c1; exact absurd c1 (not_le.2 c4)
        have c7 : p t ∈ P.𝒟.disk z 1 := SmallDiskStructure.disk_mono hρ1 c2
        refine ⟨SmallDiskStructure.relAt_trans c5 c7 ((SmallDiskStructure.mem_dom_iff
          (SmallDiskStructure.disk_subset_cdisk _ _ c7)).1 (hpd t) c5), ?_⟩
        rw [norm_div, le_div_iff₀ c4]
        rw [le_div_iff₀ hρ'] at c1; linarith
      set p' : ℕ × ℂ → X.S ⊕ S2 := fun t => P.𝒟.trans (P.c t.1) z (p t) with hp'
      obtain ⟨p₁, -, hp₁⟩ := isCompact_univ.ultrafilter_le_nhds (g.map p') (by simp)
      have hpl' : Tendsto p' g (𝓝 p₁) := hp₁
      have e0 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), P.toY t.1 (p' t) = R.toY t.1 (χ.symm t.2) := by
        filter_upwards [e1] with t c1
        rw [← hpe t]
        exact ((toY_eq_iff c1.1.mem_dom c1.1.symm.mem_dom).2 (Or.inr ⟨z, c1.1⟩)).symm
      have e2 := claim p' p₁ e0 hpl'
      have e3 : ∀ᶠ t in (g : Filter (ℕ × ℂ)), p' t ∈ P.𝒟.cdisk (partner z) 1 ∧ p' t ∉ P.𝒟.disk (partner z) ρ' := by
        filter_upwards [e1] with t c1
        refine ⟨SmallDiskStructure.disk_subset_cdisk _ _ c1.1.2.2.1, fun c2 => ?_⟩
        have c3 := c1.1.2.2.2
        have c4 : P.𝒟.chart (partner z) (p' t) = (P.c t.1).at' z / P.𝒟.chart z (p t) := by
          rw [← c3, mul_div_cancel_left₀ _ c1.1.chart_ne_zero]
        have := c2.2
        rw [c4] at this
        exact absurd this (not_lt.2 c1.2)
      have e4 : p₁ ∈ P.𝒟.cdisk (partner z) 1 :=
        (SmallDiskStructure.isClosed_cdisk _ le_rfl).mem_of_tendsto hpl' (e3.mono fun t h => h.1)
      have e5 : p₁ ∉ P.𝒟.disk (partner z) ρ' :=
        (SmallDiskStructure.isOpen_disk _ _).isClosed_compl.mem_of_tendsto hpl' (e3.mono fun t h => h.2)
      have e2' : p₁ ∈ range (Sum.inr : S2 → X.S ⊕ S2) := e2.resolve_left fun e2 => by
        have e6 : (⟨p₁, e2⟩ : nodalPts (attach X x)) = partner z := SmallDiskStructure.eq_of_nodal_mem e4
        rw [← e6] at e5
        exact e5 (SmallDiskStructure.self_mem_disk (𝒟 := P.𝒟) ⟨p₁, e2⟩ hρ')
      filter_upwards [hpl'.eventually (isOpen_range_inr.mem_nhds e2'), e3, e0] with t ⟨s, hs⟩ c2 c3
      refine Or.inr ⟨s, fun z' hz' => ?_, by rw [hs]; exact c3⟩
      rw [hs] at hz'
      have := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ (SmallDiskStructure.disk_mono hρ1 hz')) c2.1
      exact c2.2 (this ▸ hz')
  obtain ⟨S₁, hS₁, S₂, hS₂, hS⟩ := mem_inf_iff_superset.1 key
  obtain ⟨S₃, hS₃, S₄, hS₄, hS'⟩ := mem_inf_iff_superset.1 hS₁
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 (show ∀ᶠ t in atTop ×ˢ 𝓝 (0 : ℂ), t ∈ S₃ from hS₃)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 hb
  obtain ⟨N, hN, hNS⟩ := mem_comap.1 hS₄
  obtain ⟨r', hr', hrN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨min 1 (min r r'), by positivity, min_le_left _ _, ha.mono fun n hn w hw0 hw => ?_⟩
  have hρ0 : 0 < min 1 (min r r') := by positivity
  refine hS ⟨hS' ⟨hab hn (hrb ?_), hNS (hrN ?_)⟩, hS₂ hw0⟩
  · rw [mem_ball_zero_iff]; exact hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.2 hw0)]
    have := hw.1
    rw [div_lt_iff₀ hρ0] at this
    refine this.trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (norm_nonneg _)

/-! ## 3. The energy of the necks -/

/-- The coordinate on a disc, in the surface `Y_n`. -/
lemma exists_discChart {x₀ : X.S} {χ : OpenPartialHomeomorph X.S ℂ} (hχ : AttachDisk R.𝒟 x₀ χ) (n : ℕ)
    (hk : ∀ q ∈ χ.symm '' closedBall 0 1, (R.k n).J q = X.j.J q) :
    ∃ Φ : OpenPartialHomeomorph (Y n).S ℂ, P1soHolChart (Y n) Φ ∧ annulus ‖parAt x₀ (R.c n)‖ 1 ⊆ Φ.target ∧
      ∀ z, Φ.symm z = R.toY n (χ.symm z) := by
  obtain ⟨ψ', h1, h2, h3⟩ := hχ.holChart_ball hk
  set A := annulus ‖parAt x₀ (R.c n)‖ 1 with hA
  have hAb : A ⊆ ψ'.target := fun z hz => h2 (by simpa using hz.2)
  have hO : IsOpen (ψ'.symm '' A) := ψ'.symm.isOpen_image_of_subset_source (isOpen_annulus _ _) hAb
  have hφ := SmallDiskStructure.P1soHolChart_restrOpen h1 hO
  set φ := ψ'.restrOpen _ hO with hφd
  have hs : φ.source = ψ'.symm '' A := by
    rw [hφd, OpenPartialHomeomorph.restrOpen_source]
    refine inter_eq_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩; exact ψ'.map_target (hAb hz)
  have hdz : ∀ z ∈ A, χ.symm z ∈ R.𝒟.dom (R.c n) := fun z hz => hχ.mem_dom hz.2 (Or.inl hz.1)
  have hd : φ.source ⊆ R.𝒟.dom (R.c n) := by
    rw [hs]; rintro _ ⟨z, hz, rfl⟩; rw [h3]; exact hdz z hz
  have hi : InjOn (R.𝒟.proj (R.c n)) φ.source := by
    rw [hs]; rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    rw [h3, h3] at hzw
    exact congrArg _ (hχ.injOn ⟨hz.2, hdz z hz⟩ ⟨hw.2, hdz w hw⟩ hzw)
  have hΦ := iso_holChart₂ (R.iso n).symm (SmallDiskStructure.pushChart_hol hd hi (R.agrees n) hφ)
  refine ⟨_, hΦ, fun z hz => ?_, fun z => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, SmallDiskStructure.pushChart_target]
    exact ⟨⟨hAb hz, ⟨z, hz, rfl⟩⟩, trivial⟩
  · change (R.iso n).φ (R.𝒟.proj (R.c n) (ψ'.symm z)) = _
    rw [h3]; rfl

private lemma exists_small (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ ε' : ℝ≥0∞, 0 < ε' ∧ ε' ≠ ⊤ ∧ (N : ℝ≥0∞) * ε' < ε := by
  set M : ℝ≥0∞ := (N : ℝ≥0∞) + 1 with hM
  have hM0 : M ≠ 0 := by simp [hM]
  have hMt : M ≠ ⊤ := by simp [hM]
  have h0 : 0 < min 1 (ε / M) := lt_min one_pos (ENNReal.div_pos hε.ne' hMt)
  have ht : min 1 (ε / M) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  refine ⟨min 1 (ε / M), h0, ht, ?_⟩
  calc (N : ℝ≥0∞) * min 1 (ε / M) < M * min 1 (ε / M) := by
        rw [hM, add_mul, one_mul]
        exact ENNReal.lt_add_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ht) h0.ne'
    _ ≤ M * (ε / M) := by gcongr; exact min_le_right _ _
    _ = ε := ENNReal.mul_div_cancel hM0 hMt

/-- **No energy is lost in the necks after a sphere is detached** on which the limit is constant; also at the point `x`, if it
is an ordinary point of `X`. -/
theorem Detaches.limMass (h : P.Detaches R) {U : ∀ n, (Y n).S → Q} {W : X.S ⊕ S2 → Q}
    (hU : ∀ n φ, P1soHolChart (Y n) φ → IsJHol J (fun z => U n (φ.symm z)) φ.target)
    (hW : IsJHolMap J (attach X x) W) (hc : P.ConvTo om J U W) (hconst : ∀ s s' : S2, W (Sum.inr s) = W (Sum.inr s'))
    {x₀ : X.S} {χ : OpenPartialHomeomorph X.S ℂ} (hχ : AttachDisk R.𝒟 x₀ χ) (hx₀ : x₀ ∈ nodalPts X ∨ x₀ = x)
    (hk : ∀ n, ∀ q ∈ χ.symm '' closedBall 0 1, (R.k n).J q = X.j.J q) :
    LimMass (fun ρ n => energy om J (fun z => U n (R.toY n (χ.symm z))) (annulus (‖parAt x₀ (R.c n)‖ / ρ) ρ)) 0 := by
  classical
  haveI : Fintype (nodalPts (attach X x)) := Fintype.ofFinite _
  refine ⟨fun ρ _ c hc => absurd hc not_lt_zero, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨ε', hε', -, hεε'⟩ := exists_small (Fintype.card (nodalPts (attach X x))) hε2
  choose r hr hre using fun z => (hc.neck z).upper ε' hε'
  obtain ⟨ρ', hρ', hρ1, hρr⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ 1 ∧ ∀ z, ρ' ≤ r z := by
    haveI : Nonempty (nodalPts (attach X x)) := ⟨nodeBase X x⟩
    obtain ⟨z₀, hz₀⟩ := Finite.exists_min r
    exact ⟨min 1 (r z₀), lt_min one_pos (hr z₀), min_le_left _ _, fun z => (min_le_right _ _).trans (hz₀ z)⟩
  obtain ⟨ρ, hρ, hρle, hsub⟩ := h.exists_neck_subset hρ' hρ1 hχ hx₀
  -- the sphere is covered by finitely many charts of small energy
  have hloc : ∀ s ∈ P.spherePart ρ', ∃ O ∈ 𝓝 s, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      ∃ (Φ : OpenPartialHomeomorph (Y n).S ℂ), P1soHolChart (Y n) Φ ∧
        energy om J (fun z => U n (Φ.symm z)) Φ.target < ε ∧
        ∀ s' ∈ O, ∃ w ∈ Φ.target, Φ.symm w = P.toY n (Sum.inr s' : X.S ⊕ S2) := fun s hs => by
    obtain ⟨O, hO, hO'⟩ := exists_charts_energy (om := om) hW hU hc.conv (inr_notMem_nodalPts_of_spherePart hρ' hs) (by
      filter_upwards [isOpen_range_inr.mem_nhds ⟨s, rfl⟩] with q ⟨s', hs'⟩
      rw [← hs']; exact hconst _ _)
    refine ⟨Sum.inr ⁻¹' O, continuous_inr.continuousAt.preimage_mem_nhds hO, fun ε hε => ?_⟩
    filter_upwards [hO' ε hε] with n ⟨Φ, a1, a2, a3⟩ using ⟨Φ, a1, a2, fun s' hs' => a3 _ hs'⟩
  choose! O hO hO' using hloc
  obtain ⟨t, htK, htc⟩ := (isCompact_spherePart (P := P) ρ').elim_nhds_subcover O hO
  obtain ⟨ε₂, hε₂, -, hεε₂⟩ := exists_small (Fintype.card t) hε2
  refine ⟨ρ, hρ, ?_⟩
  have hann : ∀ (c a b : ℝ), 0 ≤ c → 0 < a → a ≤ b → annulus (c / a) a ⊆ annulus (c / b) b := fun c a b hc ha hab z hz =>
    ⟨(div_le_div_of_nonneg_left hc ha hab).trans_lt hz.1, hz.2.trans_le hab⟩
  have hsm : ∀ (c a : ℝ), 0 ≤ c → 0 < a → a ≤ 1 → annulus (c / a) a ⊆ annulus c 1 := fun c a hc ha ha1 z hz => by
    have := hann _ _ _ hc ha ha1 hz
    rwa [div_one] at this
  filter_upwards [hsub, eventually_all.2 hre, eventually_all.2 fun s : t => hO' s.1 (htK s.1 s.2) ε₂ hε₂] with n hn hr' ht'
  choose Φ hΦ hΦt hΦs using fun z => P.exists_neckChart n z
  choose Ψ hΨ hΨe hΨc using ht'
  obtain ⟨Φ₁, hΦ₁, hΦ₁t, hΦ₁s⟩ := exists_discChart hχ n (hk n)
  have h1 := energy_le_sum_of_charts (om := om) (hU n) hΦ₁ (A := annulus (‖parAt x₀ (R.c n)‖ / ρ) ρ)
    (isOpen_annulus _ _) ((hsm _ ρ (norm_nonneg _) hρ hρle).trans hΦ₁t) (ι := nodalPts (attach X x) ⊕ t)
    (ψ := Sum.elim Φ Ψ) (fun i => by rcases i with i | i; exacts [hΦ i, hΨ i])
    (B := Sum.elim (fun z => annulus (‖(P.c n).at' z‖ / ρ') ρ') fun s => (Ψ s).target)
    (fun i => by rcases i with i | i; exacts [isOpen_annulus _ _, (Ψ i).open_target])
    (fun i => by
      rcases i with i | i
      · exact (hsm _ ρ' (norm_nonneg _) hρ' hρ1).trans (hΦt i)
      · exact subset_rfl)
    (fun w hw => by
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((div_nonneg (norm_nonneg _) hρ.le).trans_lt hw.1)
      rcases hn w hw0 hw with ⟨z, v, hv, hvw⟩ | ⟨s, hs, hsw⟩
      · exact ⟨Sum.inl z, v, hv, by change (Φ z).symm v = _; rw [hΦs, hΦ₁s, hvw]⟩
      · obtain ⟨s₀, hs₀, hs₀'⟩ := mem_iUnion₂.1 (htc hs)
        obtain ⟨v, hv, hvs⟩ := hΨc ⟨s₀, hs₀⟩ s hs₀'
        exact ⟨Sum.inr ⟨s₀, hs₀⟩, v, hv, by change (Ψ ⟨s₀, hs₀⟩).symm v = _; rw [hvs, hΦ₁s, hsw]⟩)
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr, hΦs, hΦ₁s] at h1
  refine h1.trans_lt ?_
  calc _ ≤ (∑ _z : nodalPts (attach X x), ε') + ∑ _s : t, ε₂ := add_le_add
        (Finset.sum_le_sum fun z _ => (energy_mono _ (hann _ _ _ (norm_nonneg _) hρ' (hρr z))).trans (hr' z).le)
        (Finset.sum_le_sum fun s _ => (hΨe s).le)
    _ = Fintype.card (nodalPts (attach X x)) * ε' + Fintype.card t * ε₂ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hεε' hεε₂
    _ = ε := ENNReal.add_halves ε

/-! ## 4. The limit -/

/-- The restriction of a holomorphic map to the first summand. -/
lemma isJHolMap_inl {W : X.S ⊕ S2 → Q} (hW : IsJHolMap J (attach X x) W) : IsJHolMap J X fun q => W (Sum.inl q) :=
  fun φ hφ => by
    have h1 : HolChart (X.j.sum jStd) (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) :=
      holChart_chartInl ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    exact hW (chartInl φ) ⟨h1.smooth, h1.smooth_symm, h1.holo⟩

/-- Off the point `x` the maps converge. -/
lemma Detaches.conv (h : P.Detaches R) {U : ∀ n, (Y n).S → Q} {W : X.S ⊕ S2 → Q} (hc : P.ConvTo om J U W) {q : X.S}
    (hq : q ∉ nodalPts X) (hqx : q ≠ x) :
    SmoothConvAt E2 E atTop (fun n p => U n (R.toY n p)) (fun p => W (Sum.inl p)) q := by
  have hn : (Sum.inl q : X.S ⊕ S2) ∉ nodalPts (attach X x) := fun e => by
    rcases (mem_nodalPts_attach x).1 e with e | e | ⟨y, hy, e⟩
    · exact hqx (Sum.inl_injective e)
    · exact Sum.inl_ne_inr e
    · by_cases hyx : y = x
      · rw [hyx, attachPt_self] at e; exact Sum.inl_ne_inr e
      · rw [attachPt_of_ne hyx] at e; exact hq (Sum.inl_injective e ▸ hy)
  have h1 : SmoothConvAt E2 E2 atTop (fun _ : ℕ => (Sum.inl : X.S → X.S ⊕ S2)) Sum.inl q :=
    smoothConvAt_const (Eventually.of_forall fun _ => contMDiff_sumInl.contMDiffAt)
  have h2 := SmoothConvAt.comp (f := fun _ => (Sum.inl : X.S → X.S ⊕ S2)) (g := Sum.inl)
    (f₂ := fun n p => U n (P.toY n p)) (hc.conv _ hn) h1
  refine h2.congr ?_ .rfl
  have h3 : Tendsto (fun z : ℕ × X.S => (z.1, (Sum.inl z.2 : X.S ⊕ S2))) (atTop ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 (Sum.inl q)) :=
    tendsto_id.prodMap (continuous_inl.tendsto q)
  filter_upwards [h3.eventually (P.eventually_mem_dom hn)] with z hz
  exact congrArg (U z.1) (h z.1 z.2 hz).2

/-- **The limit over `X`.** -/
theorem Detaches.exists_bubbleLimit [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (h : P.Detaches R)
    {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} (hU : IsHolSeq om J U C) {W : X.S ⊕ S2 → Q} (hW : IsJHolMap J (attach X x) W)
    (hc : P.ConvTo om J U W) (hconst : ∀ s s' : S2, W (Sum.inr s) = W (Sum.inr s')) {ψ : OpenPartialHomeomorph X.S ℂ}
    (hψ : AttachDisk R.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (R.k n).J q = X.j.J q) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), BubbleLimit om J (fun n => U (φ n)) (R.toGluedSeq.comp hφ) (fun q => W (Sum.inl q)) := by
  have hhol : IsJHolMap J X fun q => W (Sum.inl q) := isJHolMap_inl hW
  have hneck : ∀ y : nodalPts X, LimMass (R.toGluedSeq.neckEnergy om J U y.1 (R.𝒟.chart y)) 0 := fun y =>
    h.limMass hU.hol hW hc hconst (attachDisk_nodal y) (Or.inl y.2) fun n q hq =>
      R.agrees n y q ((attachDisk_nodal (𝒟 := R.𝒟) y).norm_image.1 hq)
  by_cases hx : x ∈ nodalPts X
  · exact ⟨id, strictMono_id, hhol, fun q hq => h.conv hc hq fun e => hq (e ▸ hx), hneck⟩
  obtain ⟨ε, hε0, hε'⟩ := exists_isSmallEnergy (om := om) hJ
  have hε := hε' ε hε0 le_rfl
  obtain ⟨φ, hφ, h1⟩ := AttachDisk.exists_extend (D := R.toGluedSeq) hJ hε hU hψ hk hx hhol
    (fun q hq hqx => h.conv hc (hψ.notMem_nodalPts hq hqx) hqx) strictMono_id
    (h.limMass hU.hol hW hc hconst hψ (Or.inr rfl) hk) (ENNReal.ofReal_pos.2 hε0)
  refine ⟨φ, hφ, hhol, fun q hq => ?_, fun y => (hneck y).comp hφ.tendsto_atTop⟩
  by_cases hqx : q = x
  · rw [hqx]; exact h1
  · exact (h.conv hc hq hqx).comp_index hφ.tendsto_atTop

end GluedPresentation

end GWMemoir.General
