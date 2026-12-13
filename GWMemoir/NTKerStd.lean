import GWMemoir.NTKerHol
import GWMemoir.NTTreeKer
import GWMemoir.NTCompTr

/-!
# The kernel of the linearized operator along the centre `NTCentre.std` of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 1.12 (p. 9), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at the centre
`NTCentre.std T main hm` of a tree of round spheres: the identity on the components of `main`
(which carry no nodal point at `-e₂`), the constant `e₂` on the others; the generalization of
`GWMemoir.P1NCKKer` from `twoSpheres` to trees.

* On a main component `v` the section restricts to a vector field `η ∘ comp v` of `S²`, and
  holomorphy at `comp v z` is the complex differentiability of the field read in a holomorphic
  chart `σ_s` at `σ_s(z)` (`ntHolAt_main_iff`).  Its only nodal point is `e₂`; there the
  singularity of the field read in `σ₋` is removable, by continuity.
* On a ghost component `v` the section restricts to a map `η ∘ comp v : S² → T_{e₂}S²`, and
  holomorphy at `comp v z` is `d(η ∘ comp v) ∘ j = J₀ ∘ d(η ∘ comp v)` (`ntHolAt_ghost_iff`).
  Off its nodal points `±e₂` this map is holomorphic and continuous, hence constant
  (`ntEq_of_holo_off_signPts`).

## Main results

* `NTHolStd main η`: on every main component the field is complex differentiable in the two
  holomorphic charts, on every ghost component the section is constant;
* **`nt_holStd_of_holAt`**: a continuous section holomorphic off the nodal points satisfies
  `NTHolStd`; **`nt_holAt_of_holStd`**: conversely a section with `NTHolStd` is holomorphic at
  every point;
* **`nt_ker_iff`**: for a chart `C` at `NTCentre.std T main hm` and `x ∈ E_c`,
  `ntD C 0 x = 0 ↔ NTHolStd main (ntKEta C x)`; `nt_ker_iff_holAt`: equivalently `ntKEta C x` is
  holomorphic at every point.  The section `ntKEta C x` has matching values at the nodal pairs
  and vanishes at the stabilization points (`ntKEta_spec`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

variable {m : ℕ} {T : SphTree m} {main : Finset (Fin (T.k + 1))}
  {hm : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts}

local notation "cs" => NTCentre.std T main hm

/-! ## 1. The components -/

lemma nt_std_fold_main {v : Fin (T.k + 1)} (hv : v ∈ main) (z : S2) :
    (cs).fold (NTSph.comp T.k v z) = z := by
  rw [NTCentre.fold_comp_apply, NTCentre.std_u_main hv]
  rfl

lemma nt_std_fold_ghost {v : Fin (T.k + 1)} (hv : v ∉ main) (z : S2) :
    (cs).fold (NTSph.comp T.k v z) = pt 2 :=
  (cs).fold_ghost hv z

/-- On a main component a point off `e₂` is not a nodal point. -/
lemma nt_std_not_nodal {v : Fin (T.k + 1)} (hv : T.endPt (v, false) ∉ T.X.nodalPts) {z : S2}
    (hz : z ≠ pt 2) : NTSph.comp T.k v z ∉ T.X.nodalPts := fun h => by
  rcases T.nodal_on_comp h with h' | h'
  · exact hz h'
  · exact hv (by rw [SphTree.endPt, ← h']; exact h)

/-- A point off `±e₂` is not a nodal point. -/
lemma nt_comp_not_nodal {v : Fin (T.k + 1)} {z : S2} (h2 : z ≠ pt 2) (h2' : z ≠ -pt 2) :
    NTSph.comp T.k v z ∉ T.X.nodalPts := fun h => by
  rcases T.nodal_on_comp h with h' | h'
  exacts [h2 h', h2' h']

lemma nt_jStdMap_sq (z : S2) (w : E2) : jStdMap z (jStdMap z w) = -w := by
  rw [← nt_s2J_zero]
  exact p1nck_s2J_sq z 0 w

lemma nt_s2J_self_eq (z : S2) : s2J jStd z (extChartAt 𝓘(ℝ, E2) z z) = jStdMap z := by
  ext1 w
  exact p1nco_s2J_self z w

/-- **Holomorphy on a main component, in the chart of `S²` at `z`.** -/
theorem ntHolAt_main_iff' (η : Section E2 T.X) {v : Fin (T.k + 1)} (hv : v ∈ main) (z : S2) :
    NTHolAt cs η (NTSph.comp T.k v z) ↔
      DifferentiableAt ℝ (s2C z (η ∘ NTSph.comp T.k v)) (extChartAt 𝓘(ℝ, E2) z z) ∧
        fderiv ℝ (s2C z (η ∘ NTSph.comp T.k v)) (extChartAt 𝓘(ℝ, E2) z z) ∘L
            s2J jStd z (extChartAt 𝓘(ℝ, E2) z z) =
          s2J jStd z (extChartAt 𝓘(ℝ, E2) z z) ∘L
            fderiv ℝ (s2C z (η ∘ NTSph.comp T.k v)) (extChartAt 𝓘(ℝ, E2) z z) := by
  have hrd : ntRd (cs).fold z (NTSph.comp T.k v z) η = s2C z (η ∘ NTSph.comp T.k v) := by
    funext x
    simp only [ntRd, ntExtChart_symm, Function.comp_apply, nt_std_fold_main hv, s2C]
    rfl
  unfold NTHolAt ntTwAt
  rw [nt_std_fold_main hv, hrd, ntExtChart_apply, nt_jMat_self, nt_s2J_self_eq, nt_s2J_zero]
  have hj : T.X.j.J (NTSph.comp T.k v z) = jStdMap z := NTSph.ntJ_comp T.k v z
  rw [hj, p1nck_tw_iff (nt_jStdMap_sq z) (nt_jStdMap_sq z)]

/-- **Holomorphy on a main component in a holomorphic chart**: for `z` in the domain of `σ_s`,
`η` is holomorphic at `comp v z` if and only if the field `η ∘ comp v` read in `σ_s` is complex
differentiable at `σ_s(z)`. -/
theorem ntHolAt_main_iff (η : Section E2 T.X) {v : Fin (T.k + 1)} (hv : v ∈ main) {s : ℝ}
    (hs : s ^ 2 = 1) {z : S2} (hz : z ∈ (holChart s hs).source) :
    NTHolAt cs η (NTSph.comp T.k v z) ↔
      DifferentiableAt ℂ (p1kF s hs (η ∘ NTSph.comp T.k v)) (holChart s hs z) := by
  have hl : (holChart s hs).symm (holChart s hs z) = z := (holChart s hs).left_inv hz
  have h := p1nck_F_iff (η ∘ NTSph.comp T.k v) s hs (holChart s hs z) z
    (by rw [hl]; exact mem_extChartAt_source z)
  rw [hl] at h
  rw [h, ntHolAt_main_iff' η hv z]

/-- **Holomorphy on a ghost component**: `η` is holomorphic at `comp v z` if and only if
`η ∘ comp v` is differentiable at `z` with `d(η ∘ comp v) ∘ j = J₀ ∘ d(η ∘ comp v)`. -/
theorem ntHolAt_ghost_iff (η : Section E2 T.X) {v : Fin (T.k + 1)} (hv : v ∉ main) (z : S2) :
    NTHolAt cs η (NTSph.comp T.k v z) ↔
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (η ∘ NTSph.comp T.k v) z ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (η ∘ NTSph.comp T.k v) z (jStdMap z w) =
          p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (η ∘ NTSph.comp T.k v) z w) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z with hψ
  have hrd : ntRd (cs).fold (pt 2) (NTSph.comp T.k v z) η = (η ∘ NTSph.comp T.k v) ∘ ψ.symm := by
    funext x
    simp only [ntRd, ntExtChart_symm, Function.comp_apply, nt_std_fold_ghost hv]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hzz : z ∈ ψ.source := mem_extChartAt_source z
  have hev : η ∘ NTSph.comp T.k v =ᶠ[𝓝 z] ((η ∘ NTSph.comp T.k v) ∘ ψ.symm) ∘ ψ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hzz] with y hy
    simp only [Function.comp_apply, ψ.left_inv hy]
  rw [p1nck_chart_iff hzz hev p1ncJ0]
  unfold NTHolAt ntTwAt
  rw [nt_std_fold_ghost hv, hrd, ntExtChart_apply, nt_jMat_self, ← hψ, nt_s2J_self_eq]
  have hj : T.X.j.J (NTSph.comp T.k v z) = jStdMap z := NTSph.ntJ_comp T.k v z
  rw [hj]
  change _ ↔ _ ∧ _ = p1ncJ0 ∘L _
  rw [← p1nck_tw_iff (nt_jStdMap_sq z) p1ncJ0_sq]
  rfl

/-! ## 2. Holomorphic sections along the centre -/

variable (main) in
/-- **A holomorphic section along `NTCentre.std T main hm`**: on every main component `v` the
vector field `η ∘ comp v` of `S²` is complex differentiable in the two holomorphic charts, and on
every other component the section is constant. -/
def NTHolStd (η : Section E2 T.X) : Prop :=
  (∀ v ∈ main, ∀ (s : ℝ) (hs : s ^ 2 = 1), Differentiable ℂ (p1kF s hs (η ∘ NTSph.comp T.k v))) ∧
    ∀ v ∉ main, ∀ z : S2, η (NTSph.comp T.k v z) = η (NTSph.comp T.k v (pt 2))

/-- The restriction of a continuous section to a component, read in the charts at `c(·)`, is
continuous. -/
lemma nt_continuousAt_comp {η : Section E2 T.X} (hc : IsContSection (cs).fold η)
    (v : Fin (T.k + 1)) (z : S2) :
    ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) ((cs).fold (NTSph.comp T.k v y))
      ((cs).fold (NTSph.comp T.k v z)) ((cs).fold (NTSph.comp T.k v y))
        (η (NTSph.comp T.k v y))) z :=
  (hc (NTSph.comp T.k v z)).comp (NTSph.continuous_comp T.k v).continuousAt

/-- **A continuous section holomorphic off the nodal points satisfies `NTHolStd`**: the field on a
main component is complex differentiable in `σ₊`, which misses `e₂`, and in `σ₋` off `0`, where
the singularity is removable; on a ghost component the section is holomorphic off `±e₂`, hence
constant. -/
theorem nt_holStd_of_holAt {η : Section E2 T.X} (hc : IsContSection (cs).fold η)
    (h : ∀ y, y ∉ T.X.nodalPts → NTHolAt cs η y) : NTHolStd main η := by
  refine ⟨fun v hv => ?_, fun v hv z => ?_⟩
  · set ξ := η ∘ NTSph.comp T.k v with hξ
    have hFs : ∀ (s : ℝ) (hs : s ^ 2 = 1) (w : ℂ), (holChart s hs).symm w ≠ pt 2 →
        DifferentiableAt ℂ (p1kF s hs ξ) w := by
      intro s hs w hw
      have hsrc : (holChart s hs).symm w ∈ (holChart s hs).source :=
        (holChart s hs).map_target (mem_univ w)
      have h1 := (ntHolAt_main_iff η hv hs hsrc).1 (h _ (nt_std_not_nodal (hm v hv) hw))
      rwa [(holChart s hs).right_inv (mem_univ w)] at h1
    have hP : Differentiable ℂ (p1kF 1 (by norm_num) ξ) := fun w =>
      hFs 1 _ w ((mem_sig_source_iff _).1 (sig.map_target (mem_univ w)))
    have hM : Differentiable ℂ (p1kF (-1) (by norm_num) ξ) := by
      have hoff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (p1kF (-1) (by norm_num) ξ) w := by
        intro w hw
        refine hFs (-1) _ w ?_
        rw [tau_neg_eq hw]
        exact (mem_sig_source_iff _).1 (sig.map_target (mem_univ _))
      have hZ : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ξ y))
          (pt 2) := by
        have h1 := nt_continuousAt_comp hc v (pt 2)
        simp only [nt_std_fold_main hv] at h1
        exact h1
      have hcont : ContinuousAt (p1kF (-1) (by norm_num) ξ) 0 := by
        refine p1nck_continuousAt_F ξ (-1) (by norm_num) 0 (pt 2) ?_ ?_
        · rw [holChart_neg_symm_zero]; exact mem_extChartAt_source _
        · rw [holChart_neg_symm_zero]; exact hZ
      have hdo : DifferentiableOn ℂ (p1kF (-1) (by norm_num) ξ) (univ \ {0}) := fun w hw =>
        (hoff w hw.2).differentiableWithinAt
      exact differentiableOn_univ.1
        ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).1 ⟨hdo, hcont⟩)
    intro s hs
    have hs' : s = 1 ∨ s = -1 := by
      have h0 : (s - 1) * (s + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 h0 with h0 | h0
      · left; linarith
      · right; linarith
    rcases hs' with rfl | rfl
    · exact hP
    · exact hM
  · set ξ := η ∘ NTSph.comp T.k v with hξ
    have hfc : Continuous ξ := by
      refine continuous_iff_continuousAt.2 fun y => ?_
      have h1 := nt_continuousAt_comp hc v y
      simp only [nt_std_fold_ghost hv] at h1
      refine h1.congr (Eventually.of_forall fun y' => ?_)
      exact tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (pt 2 : S2))
    have H := fun y (h2 : y ≠ pt 2) (h2' : y ≠ -pt 2) =>
      (ntHolAt_ghost_iff η hv y).1 (h _ (nt_comp_not_nodal h2 h2'))
    exact ntEq_of_holo_off_signPts hfc p1ncJ0 p1ncJ0_sq (fun y h2 h2' => (H y h2 h2').1)
      (fun y h2 h2' => (H y h2 h2').2) z

/-- **A section with `NTHolStd` is holomorphic at every point.** -/
theorem nt_holAt_of_holStd {η : Section E2 T.X} (h : NTHolStd main η) (y : T.X.S) :
    NTHolAt cs η y := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := T.k) y
  by_cases hv : v ∈ main
  · by_cases h1 : z ∈ (holChart 1 (by norm_num)).source
    · exact (ntHolAt_main_iff η hv (s := 1) (by norm_num) h1).2 (h.1 v hv 1 _ _)
    · have h3 : (1 : ℝ) * (z : E3) 2 = 1 := not_not.1 h1
      have h' : z ∈ (holChart (-1) (by norm_num)).source := by
        change (-1 : ℝ) * (z : E3) 2 ≠ 1
        intro h4; linarith
      exact (ntHolAt_main_iff η hv _ h').2 (h.1 v hv (-1) _ _)
  · have hcst : η ∘ NTSph.comp T.k v = fun _ => η (NTSph.comp T.k v (pt 2)) := funext (h.2 v hv)
    refine (ntHolAt_ghost_iff η hv z).2 ?_
    rw [hcst]
    refine ⟨mdifferentiableAt_const, fun w => ?_⟩
    rw [mfderiv_const]
    exact (map_zero p1ncJ0).symm

/-! ## 3. The kernel -/

section Ker

/-- **The kernel of `D'` at `NTCentre.std`, pointwise**: `ntD C 0 x = 0` if and only if the section
`ntKEta C x` is holomorphic at every point. -/
theorem nt_ker_iff_holAt {mn : Finset (Fin (T.k + 1))}
    {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T mn hmn))
    (x : (ntEuSc C) 0) :
    ntD C 0 x = 0 ↔ ∀ y, NTHolAt (NTCentre.std T mn hmn) (ntKEta C x) y := by
  constructor
  · intro hx
    have hc : IsContSection (NTCentre.std T mn hmn).fold (ntKEta C x) := (ntKEta_spec C x).1
    have h1 : ∀ y, y ∉ T.X.nodalPts → NTHolAt (NTCentre.std T mn hmn) (ntKEta C x) y :=
      fun y hy => @nt_holAt_of_ker m T (NTCentre.std T mn hmn) C x hx y fun j hj => by
        subst hj; exact hy (C.node_nodal j)
    exact nt_holAt_of_holStd (hm := hmn) (nt_holStd_of_holAt (main := mn) (hm := hmn) hc h1)
  · exact nt_ker_of_holAt C

/-- **The kernel of `D'` at `NTCentre.std`**: `ntD C 0 x = 0` if and only if the section
`ntKEta C x` is, on every main component, a vector field of `S²` complex differentiable in the
two holomorphic charts, and constant on every other component. -/
theorem nt_ker_iff {mn : Finset (Fin (T.k + 1))}
    {hmn : ∀ v ∈ mn, T.endPt (v, false) ∉ T.X.nodalPts} (C : NTChart T (NTCentre.std T mn hmn))
    (x : (ntEuSc C) 0) : ntD C 0 x = 0 ↔ NTHolStd mn (ntKEta C x) := by
  constructor
  · intro hx
    have hc : IsContSection (NTCentre.std T mn hmn).fold (ntKEta C x) := (ntKEta_spec C x).1
    have h1 : ∀ y, y ∉ T.X.nodalPts → NTHolAt (NTCentre.std T mn hmn) (ntKEta C x) y :=
      fun y hy => @nt_holAt_of_ker m T (NTCentre.std T mn hmn) C x hx y fun j hj => by
        subst hj; exact hy (C.node_nodal j)
    exact nt_holStd_of_holAt (main := mn) (hm := hmn) hc h1
  · exact fun h => nt_ker_of_holAt C (nt_holAt_of_holStd (hm := hmn) h)

end Ker

end GWMemoir
