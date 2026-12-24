import GWMemoir.General.UnorderedMarkedPoints
import GWMemoir.General.HolAtlas
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth maps near a continuous map, invariant under a finite group

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the paragraph before
Theorem 3.8 (p. 67): arbitrarily close to the map `u` of a stable map there is a smooth map with the
same symmetries.

`X` is a noded Riemann surface, `Q` a closed manifold, `G` a finite group of automorphisms of `X`
and `u : S → Q` a continuous map with `u ∘ g = u` for `g ∈ G`, which takes equal values at the
points of the nodal pairs.  The approximation is made in finitely many steps, each of them in one
chart `ψ` of `Q`: on the closed set `u⁻¹(K)`, `K` in the domain of `ψ`, the map `ψ ∘ u` is replaced
by the average over `G` of a smooth approximation.  Since `u` is invariant, so is `u⁻¹(K)`, and the
average is taken in the vector space `E`.

* `perturb ψ w h`: the map `ψ⁻¹(ψ(w) + h)`, equal to `w` where `h = 0`; `exists_perturb`: it is
  continuous and close to `w` for small `h`.
* `mem_closure_constNear`: `u` is a limit of invariant maps constant near the nodal points.
* **`mem_closure_smooth_invariant`**: `u` is a limit, in the compact-open topology, of smooth
  invariant maps, constant near each nodal point and equal at the points of each nodal pair.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Uniformity
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-! ## 1. Changing a map in one chart -/

section Perturb

variable {S : Type} [TopologicalSpace S]

open Classical in
/-- The map `ψ⁻¹(ψ(w) + h)`, equal to `w` where `h = 0`. -/
def perturb (ψ : OpenPartialHomeomorph Q E) (w : S → Q) (h : S → E) (z : S) : Q :=
  if h z = 0 then w z else ψ.symm (ψ (w z) + h z)

lemma perturb_of_zero {ψ : OpenPartialHomeomorph Q E} {w : S → Q} {h : S → E} {z : S}
    (hz : h z = 0) : perturb ψ w h z = w z := if_pos hz

lemma perturb_of_mem {ψ : OpenPartialHomeomorph Q E} {w : S → Q} {h : S → E} {z : S}
    (hz : w z ∈ ψ.source) : perturb ψ w h z = ψ.symm (ψ (w z) + h z) := by
  by_cases h0 : h z = 0
  · rw [perturb_of_zero h0, h0, add_zero, ψ.left_inv hz]
  · exact if_neg h0

lemma perturb_congr {ψ : OpenPartialHomeomorph Q E} {w : S → Q} {h : S → E} {z z' : S}
    (hw : w z = w z') (hh : h z = h z') : perturb ψ w h z = perturb ψ w h z' := by
  by_cases h0 : h z' = 0
  · rw [perturb_of_zero h0, perturb_of_zero (hh.trans h0), hw]
  · rw [perturb, perturb, if_neg h0, if_neg (hh ▸ h0), hw, hh]

/-- **Small changes in one chart are small.** -/
theorem exists_perturb [CompactSpace S] [CompactSpace Q] [T2Space Q] (w : C(S, Q))
    (ψ : OpenPartialHomeomorph Q E) {T : Set S} (hT : IsClosed T) (hTψ : ∀ z ∈ T, w z ∈ ψ.source)
    {N : Set C(S, Q)} (hN : N ∈ 𝓝 w) :
    ∃ ε > 0, ∀ h : S → E, Continuous h → (∀ z, ‖h z‖ < ε) → (∀ z ∉ T, h z = 0) →
      (∀ z ∈ T, ψ (w z) + h z ∈ ψ.target) ∧
        ∃ w' ∈ N, ∀ z, w' z = perturb ψ w h z := by
  let _ : UniformSpace Q := uniformSpaceOfCompactR1
  obtain ⟨V, hV, hVN⟩ := (nhds_basis_uniformity'
    (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact (α := S) (β := Q))).mem_iff.1 hN
  set K : Set E := (fun z => ψ (w z)) '' T
  have hK : IsCompact K := hT.isCompact.image_of_continuousOn
    (ψ.continuousOn.comp w.continuous.continuousOn hTψ)
  have hKt : K ⊆ ψ.target := by rintro _ ⟨z, hz, rfl⟩; exact ψ.map_source (hTψ z hz)
  have h1 : ∀ᶠ h : E in 𝓝 0, ∀ e ∈ K, e + h ∈ ψ.target ∧ (ψ.symm e, ψ.symm (e + h)) ∈ V := by
    refine hK.eventually_forall_of_forall_eventually fun e he => ?_
    have hadd : ContinuousAt (fun p : E × E => p.2 + p.1) (0, e) := by fun_prop
    have h2 : ∀ᶠ p : E × E in 𝓝 (0, e), p.2 + p.1 ∈ ψ.target :=
      hadd.eventually_mem (by simpa using ψ.open_target.mem_nhds (hKt he))
    have hs : ContinuousAt ψ.symm e := ψ.continuousAt_symm (hKt he)
    have h3 : ContinuousAt (fun p : E × E => (ψ.symm p.2, ψ.symm (p.2 + p.1))) (0, e) :=
      (ContinuousAt.comp (f := fun p : E × E => p.2) (g := ψ.symm) hs continuousAt_snd).prodMk
        (ContinuousAt.comp_of_eq (f := fun p : E × E => p.2 + p.1) (g := ψ.symm) hs hadd (by simp))
    refine h2.and (h3.eventually_mem ?_)
    simp only [add_zero]
    exact nhds_le_uniformity (ψ.symm e) hV
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun h hc hh h0 => ?_⟩
  have h3 : ∀ z ∈ T, ψ (w z) + h z ∈ ψ.target ∧
      (ψ.symm (ψ (w z)), ψ.symm (ψ (w z) + h z)) ∈ V := fun z hz =>
    h2 (by simpa using hh z) _ ⟨z, hz, rfl⟩
  have hcont : Continuous (perturb ψ w h) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ T
    · have h4 : ∀ᶠ z' in 𝓝 z, perturb ψ w h z' = ψ.symm (ψ (w z') + h z') := by
        filter_upwards [w.continuous.continuousAt.eventually_mem
          (ψ.open_source.mem_nhds (hTψ z hz))] with z' hz'
        exact perturb_of_mem hz'
      refine ContinuousAt.congr ?_ (h4.mono fun _ hz' => hz'.symm)
      exact ContinuousAt.comp (g := ψ.symm) (ψ.continuousAt_symm (h3 z hz).1)
        ((ContinuousAt.comp (g := ψ) (ψ.continuousAt (hTψ z hz)) w.continuous.continuousAt).add
          hc.continuousAt)
    · refine w.continuous.continuousAt.congr ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hz] with z' hz'
      exact (perturb_of_zero (h0 z' hz')).symm
  refine ⟨fun z hz => (h3 z hz).1, ⟨perturb ψ w h, hcont⟩, hVN fun z => ?_, fun _ => rfl⟩
  change (w z, perturb ψ w h z) ∈ V
  by_cases hz : z ∈ T
  · have := (h3 z hz).2
    rwa [ψ.left_inv (hTψ z hz), ← perturb_of_mem (hTψ z hz)] at this
  · rw [perturb_of_zero (h0 z hz)]
    exact refl_mem_uniformity hV

end Perturb

/-! ## 2. Invariant maps, constant near the nodal points -/

variable {m : ℕ} {X : NodalSurface m} (G : Subgroup (X.Iso X))

/-- `w ∘ g = w` for `g ∈ G`, and `w` is equal at the two points of each nodal pair. -/
structure IsInvariantMap (w : X.S → Q) : Prop where
  inv : ∀ g ∈ G, ∀ z, w (g.φ z) = w z
  matching : ∀ x y, s(x, y) ∈ X.nodes → w x = w y

variable {G}

/-- Equal images give equal values: a change `c ∘ w` of `w` is again invariant. -/
lemma IsInvariantMap.of_eq {w w' : X.S → Q} (h : IsInvariantMap G w)
    (h' : ∀ z z', w z = w z' → w' z = w' z') : IsInvariantMap G w' :=
  ⟨fun g hg z => h' _ _ (h.inv g hg z), fun x y hxy => h' _ _ (h.matching x y hxy)⟩

variable (E) in
include E in
/-- **`u` is a limit of invariant maps constant near the nodal points.** -/
theorem mem_closure_constNear [CompactSpace Q] [T2Space Q] {u : C(X.S, Q)}
    (hu : IsInvariantMap G u) (F : Finset X.S) :
    u ∈ closure {w : C(X.S, Q) | IsInvariantMap G w ∧ ∀ x ∈ F, ∀ᶠ z in 𝓝 x, w z = w x} := by
  classical
  induction F using Finset.induction_on with
  | empty => exact subset_closure ⟨hu, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x F _ ih =>
    refine closure_minimal ?_ isClosed_closure ih
    rintro w ⟨hw, hF⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    set ψ := chartAt E (w x)
    set e := ψ (w x)
    have hx : w x ∈ ψ.source := mem_chart_source E (w x)
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 ψ.open_target e (ψ.map_source hx)
    -- the closed set on which the map is changed
    set T : Set X.S := w ⁻¹' (ψ.symm '' Metric.closedBall e (r / 2))
    have hcb : Metric.closedBall e (r / 2) ⊆ ψ.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hrt
    have hT : IsClosed T := (((isCompact_closedBall e (r / 2)).image_of_continuousOn
      (ψ.continuousOn_symm.mono hcb)).isClosed).preimage w.continuous
    have hTψ : ∀ z ∈ T, w z ∈ ψ.source := by
      rintro z ⟨y, hy, hyz⟩
      rw [← hyz]; exact ψ.map_target (hcb hy)
    have hTm : ∀ z, w z ∈ ψ.source → ψ (w z) ∈ Metric.closedBall e (r / 2) → z ∈ T :=
      fun z hz hz' => ⟨_, hz', ψ.left_inv hz⟩
    obtain ⟨ε, hε, h1⟩ := exists_perturb w ψ hT hTψ hN
    set a := min (ε / 3) (r / 4)
    have ha : 0 < a := lt_min (by linarith) (by linarith)
    have haε : 2 * a < ε := by have := min_le_left (ε / 3) (r / 4); change 2 * min _ _ < ε; linarith
    have har : 2 * a ≤ r / 2 := by
      have := min_le_right (ε / 3) (r / 4); change 2 * min _ _ ≤ r / 2; linarith
    -- the displacement, as a function of the value of `w`
    let c : Q → E := fun q => if q ∈ ψ.source then
      (Real.smoothTransition (‖ψ q - e‖ / a - 1) - 1) • (ψ q - e) else 0
    have hc0 : ∀ q ∈ ψ.source, 2 * a ≤ ‖ψ q - e‖ → c q = 0 := fun q hq h => by
      have h2 : 1 ≤ ‖ψ q - e‖ / a - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
      simp only [c, if_pos hq, Real.smoothTransition.one_of_one_le h2, sub_self, zero_smul]
    have hcn : ∀ q, ‖c q‖ < ε := fun q => by
      by_cases hq : q ∈ ψ.source
      · by_cases h : 2 * a ≤ ‖ψ q - e‖
        · rw [hc0 q hq h, norm_zero]; exact hε
        · simp only [c, if_pos hq, norm_smul, Real.norm_eq_abs]
          have h2 := Real.smoothTransition.nonneg (‖ψ q - e‖ / a - 1)
          have h3 := Real.smoothTransition.le_one (‖ψ q - e‖ / a - 1)
          have h4 : |Real.smoothTransition (‖ψ q - e‖ / a - 1) - 1| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          push Not at h
          calc _ ≤ 1 * ‖ψ q - e‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
            _ < ε := by linarith
      · simp only [c, if_neg hq, norm_zero]; exact hε
    have hcT : ∀ z ∉ T, c (w z) = 0 := fun z hz => by
      by_cases hq : w z ∈ ψ.source
      · refine hc0 _ hq (not_lt.1 fun h => hz (hTm z hq ?_))
        rw [mem_closedBall_iff_norm]; linarith
      · simp only [c, if_neg hq]
    have hcc : Continuous fun z => c (w z) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ T
      · have h2 : ContinuousAt (fun z => ψ (w z)) z :=
          ContinuousAt.comp (g := ψ) (ψ.continuousAt (hTψ z hz)) w.continuous.continuousAt
        have h3 : ContinuousAt (fun z => (Real.smoothTransition (‖ψ (w z) - e‖ / a - 1) - 1) •
            (ψ (w z) - e)) z :=
          ((Real.smoothTransition.continuous.continuousAt.comp
            (((h2.sub continuousAt_const).norm.div_const a).sub continuousAt_const)).sub
              continuousAt_const).smul (h2.sub continuousAt_const)
        refine h3.congr ?_
        filter_upwards [w.continuous.continuousAt.eventually_mem
          (ψ.open_source.mem_nhds (hTψ z hz))] with z' hz'
        simp only [c, if_pos hz']
      · refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
        filter_upwards [hT.isOpen_compl.mem_nhds hz] with z' hz'
        exact (hcT z' hz').symm
    obtain ⟨-, w', hw'N, hw'⟩ := h1 (fun z => c (w z)) hcc (fun z => hcn _) hcT
    have hval : ∀ z z', w z = w z' → w' z = w' z' := fun z z' h => by
      simp only [hw', perturb, h]
    refine ⟨w', hw'N, hw.of_eq hval, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · -- near `y` the map `w'` is constant
      have h2 : ContinuousAt (fun z => ψ (w z)) y :=
        ContinuousAt.comp (g := ψ) (ψ.continuousAt hx) w.continuous.continuousAt
      have key : ∀ z, w z ∈ ψ.source → ‖ψ (w z) - e‖ ≤ a → w' z = ψ.symm e := fun z hz h => by
        rw [hw', perturb_of_mem hz]
        have h3 : ‖ψ (w z) - e‖ / a - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one ha]; exact h
        simp only [c, if_pos hz, Real.smoothTransition.zero_of_nonpos h3]
        congr 1; module
      have h4 : w' y = ψ.symm e := key y hx (by
        change ‖ψ (w y) - ψ (w y)‖ ≤ a; rw [sub_self, norm_zero]; exact ha.le)
      filter_upwards [w.continuous.continuousAt.eventually_mem (ψ.open_source.mem_nhds hx),
        h2.eventually_mem (Metric.closedBall_mem_nhds e ha)] with z hz1 hz2
      rw [h4]
      exact key z hz1 (mem_closedBall_iff_norm.1 hz2)
    · filter_upwards [hF y hy] with z hz
      exact hval _ _ hz

/-! ## 3. Averages over the group -/

section Average

variable [Finite G]

variable (G) in
/-- The average `|G|⁻¹ ∑_g f ∘ g` of a function with values in a vector space. -/
def average {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X.S → F) (z : X.S) : F :=
  haveI := Fintype.ofFinite G
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f (g.1.φ z)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X.S → F}

lemma average_inv {g : X.Iso X} (hg : g ∈ G) (z : X.S) : average G f (g.φ z) = average G f z := by
  let _ := Fintype.ofFinite G
  simp only [average]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ fun a => rfl

/-- The average of equal values. -/
lemma average_eq_of {z : X.S} {c : F} (h : ∀ g ∈ G, f (g.φ z) = c) : average G f z = c := by
  let _ := Fintype.ofFinite G
  simp only [average]
  rw [Finset.sum_congr rfl fun a _ => h a.1 a.2, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by
      exact_mod_cast Fintype.card_ne_zero), one_smul]

lemma norm_average_sub_lt {z : X.S} {c : F} {ε : ℝ} (h : ∀ g ∈ G, ‖f (g.φ z) - c‖ < ε) :
    ‖average G f z - c‖ < ε := by
  let _ := Fintype.ofFinite G
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : average G f z - c = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (f (g.1.φ z) - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rfl
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc]
  calc ‖∑ g : G, (f (g.1.φ z) - c)‖ ≤ ∑ g : G, ‖f (g.1.φ z) - c‖ := norm_sum_le _ _
    _ < ∑ _g : G, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => h g.1 g.2
    _ = Fintype.card G * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma contMDiff_average (h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (average G f) := by
  let _ := Fintype.ofFinite G
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (fun z => ∑ g : G, f (g.1.φ z)) :=
    contMDiff_finsetSum fun g _ => h.comp g.1.φ.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun _ : X.S => (Fintype.card G : ℝ)⁻¹) :=
    contMDiff_const
  exact h2.smul h1

end Average

/-! ## 4. The smooth approximation -/

section Smooth

variable [Finite G]

/-- The function `f` is smooth near the point `z`. -/
def IsSmoothNear (w : X.S → Q) (z : X.S) : Prop :=
  ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w z'

/-- Invariant smooth cut-off functions. -/
lemma exists_invariant_cutoff {C O : Set X.S} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O)
    (hGC : ∀ g ∈ G, ∀ z ∈ C, g.φ z ∈ C) (hGO : ∀ g ∈ G, ∀ z ∉ O, g.φ z ∉ O) :
    ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ g ∈ G, ∀ z, χ (g.φ z) = χ z) ∧
      (∀ z ∈ C, ∀ᶠ z' in 𝓝 z, χ z' = 1) ∧ tsupport χ ⊆ O := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2) (n := (⊤ : ℕ∞))
    hO.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCO)
  have key : ∀ {A : Set X.S} {c : ℝ}, (∀ᶠ x in 𝓝ˢ A, f x = c) → (∀ g ∈ G, ∀ z ∈ A, g.φ z ∈ A) →
      ∀ z ∈ A, ∀ᶠ z' in 𝓝 z, average G f z' = c := by
    intro A c hA hG z hz
    have h2 : ∀ᶠ z' in 𝓝 z, ∀ g : G, f (g.1.φ z') = c := eventually_all.2 fun g =>
      (g.1.φ.continuous.continuousAt (x := z)).eventually
        (eventually_nhdsSet_iff_forall.1 hA _ (hG g.1 g.2 z hz))
    exact h2.mono fun z' hz' => average_eq_of fun g hg => hz' ⟨g, hg⟩
  refine ⟨average G f, contMDiff_average f.contMDiff, fun g hg z => average_inv hg z,
    key h1 hGC, fun z hz => ?_⟩
  by_contra hzO
  exact (notMem_tsupport_iff_eventuallyEq.2 (key h0 hGO z hzO)) hz

/-- **One step of the approximation.**  `C` is a closed invariant set whose image under `w` lies in
the chart `ψ`. -/
theorem exists_smooth_step [CompactSpace Q] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {w : C(X.S, Q)}
    (hw : IsInvariantMap G w) (hc : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, w z = w x)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {C : Set X.S}
    (hC : IsClosed C) (hCψ : ∀ z ∈ C, w z ∈ ψ.source) (hGC : ∀ g ∈ G, ∀ z ∈ C, g.φ z ∈ C)
    {N : Set C(X.S, Q)} (hN : N ∈ 𝓝 w) :
    ∃ w' ∈ N, IsInvariantMap G w' ∧ (∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, w' z = w' x) ∧
      (∀ z ∈ C, IsSmoothNear (E := E) w' z) ∧
        ∀ z, IsSmoothNear (E := E) w z → IsSmoothNear (E := E) w' z := by
  set O : Set X.S := w ⁻¹' ψ.source
  have hO : IsOpen O := ψ.open_source.preimage w.continuous
  obtain ⟨χ, hχ, hχG, hχ1, hχO⟩ := exists_invariant_cutoff (G := G) hC hO hCψ hGC
    fun g hg z hz h => hz (by simpa only [O, mem_preimage, hw.inv g hg z] using h)
  set T := tsupport χ
  have hT : IsClosed T := isClosed_tsupport χ
  have hχ0 : ∀ z ∉ T, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  obtain ⟨ε, hε, h1⟩ := exists_perturb w ψ hT hχO hN
  -- the function to be approximated
  set F : X.S → E := fun z => χ z • ψ (w z)
  have hF0 : ∀ z ∉ T, F z = 0 := fun z hz => by simp only [F, hχ0 z hz, zero_smul]
  have hFG : ∀ g ∈ G, ∀ z, F (g.φ z) = F z := fun g hg z => by
    simp only [F, hχG g hg z, hw.inv g hg z]
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ T
    · exact hχ.continuous.continuousAt.smul
        (ContinuousAt.comp (g := ψ) (ψ.continuousAt (hχO hz)) w.continuous.continuousAt)
    · refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hz] with z' hz'
      exact (hF0 z' hz').symm
  have hψw : ∀ z ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w z →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => ψ (w z)) z := fun z hz h =>
    ContMDiffAt.comp (g := ψ) z (contMDiffAt_of_mem_maximalAtlas hψ hz) h
  have hFs : ∀ z, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w z → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ F z := by
    intro z hz
    by_cases hzO : z ∈ O
    · exact hχ.contMDiffAt.smul (hψw z hzO hz)
    · have h0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun _ : X.S => (0 : E)) z := contMDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds fun h => hzO (hχO h)] with z' hz'
      exact hF0 z' hz'
  -- the neighbourhood of the nodal points on which nothing is changed
  set U₁ : Set X.S := {z | IsSmoothNear (E := E) w z}
  have hU₁ : IsOpen U₁ := isOpen_setOfPred_eventually_nhds
  have hxU : ∀ x ∈ nodalPts X, x ∈ U₁ := fun x hx => by
    filter_upwards [eventually_eventually_nhds.2 (hc x hx)] with z hz
    exact contMDiffAt_const.congr_of_eventuallyEq hz
  choose! B hB1 hB2 hB3 using fun x (hx : x ∈ nodalPts X) =>
    exists_mem_nhds_isClosed_subset (hU₁.mem_nhds (hxU x hx))
  set S₁ : Set X.S := ⋃ x ∈ nodalPts X, B x
  have hS₁ : IsClosed S₁ := (finite_nodalPts X).isClosed_biUnion hB2
  have hS₁U : S₁ ⊆ U₁ := iUnion₂_subset hB3
  obtain ⟨f, hf1, hf2, hf3⟩ := hFc.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, E2) ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε) hS₁ (hU₁.mem_nhdsSet.2 hS₁U)
    fun z hz => (hFs z (Eventually.self_of_nhds hz)).contMDiffWithinAt
  set f' : X.S → E := average G f
  have hf' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f' := contMDiff_average f.contMDiff
  set h : X.S → E := fun z => f' z - F z
  have hh0 : ∀ z ∉ T, h z = 0 := fun z hz => by
    have h2 : f' z = 0 := average_eq_of fun g hg => by
      by_contra hne
      exact hf3 (mem_support.2 hne) (by rw [hFG g hg, hF0 z hz])
    simp only [h, h2, hF0 z hz, sub_self]
  have hhG : ∀ g ∈ G, ∀ z, h (g.φ z) = h z := fun g hg z => by
    simp only [h, f', average_inv hg, hFG g hg]
  have hhx : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, h z = 0 := fun x hx => by
    have h2 : ∀ᶠ z in 𝓝 x, ∀ g : G, g.1.φ z ∈ S₁ := eventually_all.2 fun g => by
      have h3 : g.1.φ x ∈ nodalPts X := by
        obtain ⟨p, hp, hxp⟩ := hx
        exact ⟨Sym2.map g.1.φ p, g.1.nodes ▸ mem_image_of_mem _ hp, Sym2.mem_map.2 ⟨x, hxp, rfl⟩⟩
      exact (g.1.φ.continuous.continuousAt (x := x)).eventually_mem
        (mem_of_superset (hB1 _ h3) (subset_biUnion_of_mem (u := B) h3))
    filter_upwards [h2] with z hz
    have h4 : f' z = F z := average_eq_of fun g hg => (hf2 (hz ⟨g, hg⟩)).trans (hFG g hg z)
    simp only [h, h4, sub_self]
  obtain ⟨h2, w', hw'N, hw'⟩ := h1 h (hf'.continuous.sub hFc) (fun z =>
    norm_average_sub_lt fun g hg => by
      rw [← hFG g hg z, ← dist_eq_norm]; exact hf1 _) hh0
  have hsymm : ∀ z ∈ O, ψ (w z) + h z ∈ ψ.target → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞
      (fun z => ψ (w z) + h z) z → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w' z := by
    intro z hz ht hs
    refine (ContMDiffAt.comp (g := ψ.symm) z
      (contMDiffAt_symm_of_mem_maximalAtlas hψ ht) hs).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hz] with z' hz'
    rw [hw']; exact perturb_of_mem hz'
  have hoff : ∀ z ∉ T, w' =ᶠ[𝓝 z] w := fun z hz => by
    filter_upwards [hT.isOpen_compl.mem_nhds hz] with z' hz'
    rw [hw']; exact perturb_of_zero (hh0 z' hz')
  have htar : ∀ z ∈ O, ψ (w z) + h z ∈ ψ.target := fun z hz => by
    by_cases hzT : z ∈ T
    · exact h2 z hzT
    · rw [hh0 z hzT, add_zero]; exact ψ.map_source hz
  refine ⟨w', hw'N, ⟨fun g hg z => ?_, fun x y hxy => ?_⟩, fun x hx => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [hw', hw']; exact perturb_congr (hw.inv g hg z) (hhG g hg z)
  · have hx := (hhx x ⟨_, hxy, Sym2.mem_mk_left x y⟩).self_of_nhds
    have hy := (hhx y ⟨_, hxy, Sym2.mem_mk_right x y⟩).self_of_nhds
    rw [hw', hw', perturb_of_zero hx, perturb_of_zero hy, hw.matching x y hxy]
  · filter_upwards [hhx x hx, hc x hx] with z hz1 hz2
    rw [hw', hw', perturb_of_zero hz1, perturb_of_zero (hhx x hx).self_of_nhds, hz2]
  · -- near `C` the map is `ψ⁻¹ ∘ f'`
    have h3 := eventually_eventually_nhds.2 (hχ1 z hz)
    filter_upwards [h3, hO.mem_nhds (hCψ z hz)] with z' hz' hzO
    refine hsymm z' hzO (htar z' hzO) (hf'.contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [hz'] with z'' hz''
    simp only [h, F, hz'', one_smul]; abel
  · filter_upwards [hz] with z' hz'
    by_cases hzO : z' ∈ O
    · exact hsymm z' hzO (htar z' hzO) ((hψw z' hzO hz').add
        (hf'.contMDiffAt.sub (hFs z' hz')))
    · exact hz'.congr_of_eventuallyEq (hoff z' fun h => hzO (hχO h))

/-- **Smooth approximation** (memoir, before Theorem 3.8).  A continuous map `u : S → Q` into a
closed manifold with `u ∘ g = u` for the elements `g` of a finite group `G` of automorphisms of the
noded surface, equal at the points of the nodal pairs, is a limit of smooth maps with the same
properties which are constant near each nodal point. -/
theorem mem_closure_smooth_invariant [CompactSpace Q] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {u : C(X.S, Q)} (hu : IsInvariantMap G u) :
    u ∈ closure {w : C(X.S, Q) | ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ w ∧ IsInvariantMap G w ∧
      ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, w z = w x} := by
  classical
  -- a finite cover by closed invariant sets, each with its image in a chart
  choose K hK1 hK2 hK3 using fun z : X.S => exists_mem_nhds_isClosed_subset
    ((chartAt E (u z)).open_source.mem_nhds (mem_chart_source E (u z)))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun z => u ⁻¹' K z) fun z _ =>
    u.continuous.continuousAt.preimage_mem_nhds (hK1 z)
  let C : X.S → Set X.S := fun z => u ⁻¹' K z
  have hC : ∀ z, IsClosed (C z) := fun z => (hK2 z).preimage u.continuous
  have hGC : ∀ c, ∀ g ∈ G, ∀ z ∈ C c, g.φ z ∈ C c := fun c g hg z hz => by
    simpa only [C, mem_preimage, hu.inv g hg z] using hz
  let D : Set C(X.S, Q) := {w | ∀ c ∈ s, MapsTo w (C c) (chartAt E (u c)).source}
  have hD : IsOpen D := by
    have : D = ⋂ c ∈ s, {w : C(X.S, Q) | MapsTo w (C c) (chartAt E (u c)).source} := by
      ext w; simp [D]
    rw [this]
    exact isOpen_biInter_finset fun c _ =>
      ContinuousMap.isOpen_setOfPred_mapsTo (hC c).isCompact (chartAt E (u c)).open_source
  let P : Finset X.S → Set C(X.S, Q) := fun t => {w | w ∈ D ∧ IsInvariantMap G w ∧
    (∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, w z = w x) ∧
      ∀ c ∈ t, ∀ z ∈ C c, IsSmoothNear (E := E) w z}
  have huD : u ∈ D := fun c _ z hz => hK3 c hz
  have key : ∀ t ⊆ s, u ∈ closure (P t) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨w, ⟨hwN, hwD⟩, hw1, hw2⟩ := mem_closure_iff_nhds.1
        (mem_closure_constNear E hu (finite_nodalPts X).toFinset) _
        (inter_mem hN (hD.mem_nhds huD))
      exact ⟨w, hwN, hwD, hw1, fun x hx => hw2 x ((finite_nodalPts X).mem_toFinset.2 hx),
        fun c hc => absurd hc (Finset.notMem_empty c)⟩
    | insert c t _ ih =>
      intro ht
      refine closure_minimal ?_ isClosed_closure (ih fun a ha => ht (Finset.mem_insert_of_mem ha))
      rintro w ⟨hwD, hw1, hw2, hw3⟩
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨w', ⟨h1, h2⟩, h3, h4, h5, h6⟩ := exists_smooth_step hw1 hw2
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (u c)) (hC c)
        (fun z hz => hwD c (ht (Finset.mem_insert_self c t)) hz) (hGC c)
        (inter_mem hN (hD.mem_nhds hwD))
      refine ⟨w', h1, h2, h3, h4, fun a ha z hz => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h5 z hz
      · exact h6 z (hw3 a ha z hz)
  refine closure_mono ?_ (key s subset_rfl)
  rintro w ⟨-, hw1, hw2, hw3⟩
  refine ⟨fun z => ?_, hw1, hw2⟩
  obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 (hs.2 (mem_univ z))
  exact (hw3 c hc z hz).self_of_nhds

end Smooth

end GWMemoir.General
