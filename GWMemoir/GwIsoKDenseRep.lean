import GWMemoir.GwIsoKDenseOp
import GWMemoir.LinearCRNodesOpNeck
import GWMemoir.LinearCRNodesKernel
import GWMemoir.CompletenessNodes

/-!
# The sections read by the gluing operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the space
`H^{3,δ₀}_c(S, u*TQ)` is an sc-subspace of the block space, i.e. the smooth sections are dense on
every level.  Here for a constant map and an atlas whose necks satisfy `gwIsoKD_Charts`, with
all nodal points in one nodal pair, as at the self-node `sphereNode`.

* `gwIsoKD_nk`: the neck data read on the surface, `g(σ⁻¹ y - (s₀, 0)) / β`.
* `gwIsoKD_sec`: the section `∑_i ρ_i/β · f_i + ∑_j χ_j (c̄ + g_j/β)` glued from disc data `f`,
  periodic neck data `g` and constants `c̄`.
* `gwIsoKD_continuous_sec`, `gwIsoKD_isMatching_sec`: for test functions the glued section is
  continuous and takes the value `c̄` at every nodal point.
* `gwIsoKD_disc_pt`, `gwIsoKD_neck_pt`: the glued section read in a disc chart and in polar
  coordinates at a neck, pointwise; `Φ` maps tuples to these (`GWMemoir.GwIsoKDense`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The neck data on the surface -/

/-- `g` is `1`-periodic in `t`, for integer shifts. -/
def gwIsoKD_IntPer (g : ℝ × ℝ → ℝ) : Prop := ∀ s t (n : ℤ), g (s, t + n) = g (s, t)

lemma gwIsoKD_intPer_of_isTest {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : gwIsoKD_IntPer φ := by
  intro s t n
  have hp : Function.Periodic (fun t => φ (s, t)) 1 := fun t => hφ.periodic s t
  simpa using hp.int_mul n t

lemma gwIsoKD_logE_fst {w : ℂ} : (logE w).1 = -Real.log ‖w‖ / (2 * Real.pi) := by
  simp [logE, Complex.log_re]

lemma gwIsoKD_lamN_eq (s₀ : ℝ) (w : ℂ) : lamN s₀ w = (logE w).1 - s₀ := by
  rw [gwIsoKD_logE_fst, lamN]

lemma gwIsoKD_logE_expPolar (x : ℝ × ℝ) : ∃ n : ℤ, logE (expPolar x) = (x.1, x.2 + n) := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn (expPolar_logE (expPolar_ne_zero x))
  exact ⟨n, Prod.ext h1 h2⟩

section NeckData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X)

variable (A) in
open Classical in
/-- The neck data `g` (in the coordinates `(s - s₀, t)`) read on the surface:
`g(σ_j⁻¹ y - (s₀, 0)) / β(s - s₀)` on the chart, `0` at the nodal point and off the chart. -/
def gwIsoKD_nk (j : Fin A.nn) (g : ℝ × ℝ → ℝ) (y : X.S) : ℝ :=
  if y ∈ (A.hol j).source ∧ A.hol j y ≠ 0 then
    g ((logE (A.hol j y)).1 - A.s0 j, (logE (A.hol j y)).2) /
      Real.smoothTransition ((logE (A.hol j y)).1 - A.s0 j)
  else 0

lemma gwIsoKD_nk_node (j : Fin A.nn) (g : ℝ × ℝ → ℝ) : gwIsoKD_nk A j g (A.node j) = 0 := by
  rw [gwIsoKD_nk, if_neg]
  rintro ⟨-, h⟩
  exact h (A.isHol j).2.1

include hC

lemma gwIsoKD_hol_polar (j : Fin A.nn) (x : ℝ × ℝ) :
    A.hol j (X.polar (A.hol j) x) = expPolar x := by
  rw [NodalSurface.polar_eq, (A.hol j).right_inv (by rw [hC.target j]; trivial)]

lemma gwIsoKD_nk_polar {g : ℝ × ℝ → ℝ} (hg : gwIsoKD_IntPer g) (j : Fin A.nn) (x : ℝ × ℝ) :
    gwIsoKD_nk A j g (X.polar (A.hol j) x) =
      g (x.1 - A.s0 j, x.2) / Real.smoothTransition (x.1 - A.s0 j) := by
  have hs : X.polar (A.hol j) x ∈ (A.hol j).source :=
    X.polar_mem_source (by rw [hC.target j]; trivial)
  obtain ⟨n, hn⟩ := gwIsoKD_logE_expPolar x
  rw [gwIsoKD_nk, if_pos ⟨hs, by rw [gwIsoKD_hol_polar hC]; exact expPolar_ne_zero x⟩,
    gwIsoKD_hol_polar hC, hn, hg]

/-- On the part `s ≥ s₀` of the neck `j`, `χ_{j'} · g_{j'}/β` is `χ_j(s) g_j(s - s₀, t)/β` for
`j' = j` and `0` otherwise. -/
lemma gwIsoKD_chi_nk_polar {g : ℝ × ℝ → ℝ} (hg : gwIsoKD_IntPer g) (j j' : Fin A.nn)
    {x : ℝ × ℝ} (hx : A.s0 j ≤ x.1) (c : ℝ) :
    chiSN (A.hol j') (A.s0 j') (X.polar (A.hol j) x) *
        (c + gwIsoKD_nk A j' g (X.polar (A.hol j) x)) =
      if j' = j then chiN (A.s0 j) x.1 *
        (c + g (x.1 - A.s0 j, x.2) / Real.smoothTransition (x.1 - A.s0 j)) else 0 := by
  rw [gwIsoKD_chiSN_polar_cross hC j j' hx]
  split_ifs with h
  · subst h; rw [gwIsoKD_nk_polar hC hg]
  · rw [zero_mul]

/-- `polar_j` is an open map. -/
lemma gwIsoKD_isOpenMap_polar (j : Fin A.nn) : IsOpenMap (X.polar (A.hol j)) := by
  have e : X.polar (A.hol j) = (A.hol j).symm ∘ expPolar := funext fun p => X.polar_eq (A.hol j) p
  rw [e]
  refine IsOpenMap.comp (fun U hU => (A.hol j).symm.isOpen_image_of_subset_source hU ?_)
    isOpenMap_expPolar
  rw [OpenPartialHomeomorph.symm_source, hC.target j]
  exact subset_univ _

include hT in
/-- **`χ_j · g/β` is continuous** for continuous, periodic `g` vanishing for large `s`. -/
lemma gwIsoKD_continuous_chi_nk (j : Fin A.nn) {g : ℝ × ℝ → ℝ} (hgc : Continuous g)
    (hgp : gwIsoKD_IntPer g) (hgb : ∃ R, ∀ s t, R < |s| → g (s, t) = 0) :
    Continuous fun y => chiSN (A.hol j) (A.s0 j) y * gwIsoKD_nk A j g y := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport (chiSN (A.hol j) (A.s0 j))
  swap
  · have h0 : chiSN (A.hol j) (A.s0 j) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [h0] with y' hy'
    simp [hy']
  have hys : y ∈ (A.hol j).source := gwIsoKD_mem_source_of_tsupport hC hT hy
  by_cases h0 : A.hol j y = 0
  · obtain ⟨R, hR⟩ := hgb
    set r := Real.exp (-2 * Real.pi * (A.s0 j + |R| + 1)) with hr
    have hU : (A.hol j).source ∩ A.hol j ⁻¹' Metric.ball 0 r ∈ 𝓝 y :=
      ((A.hol j).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hys, by simp [h0, hr, Real.exp_pos]⟩
    refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [hU] with y' hy'
    have hb' := hy'.2
    suffices h : gwIsoKD_nk A j g y' = 0 by simp [h]
    unfold gwIsoKD_nk
    split_ifs with hc
    · have hw := hc.2
      have hn : ‖A.hol j y'‖ < r := mem_ball_zero_iff.1 hb'
      have hl : Real.log ‖A.hol j y'‖ < -2 * Real.pi * (A.s0 j + |R| + 1) :=
        (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).2 hn
      have hL : A.s0 j + |R| + 1 < (logE (A.hol j y')).1 := by
        rw [gwIsoKD_logE_fst, lt_div_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hpos : 0 < (logE (A.hol j y')).1 - A.s0 j := by linarith [abs_nonneg R]
      rw [hR _ _ (by rw [abs_of_pos hpos]; linarith [le_abs_self R]), zero_div]
    · rfl
  · set L := logE (A.hol j y) with hLdef
    have hyL : X.polar (A.hol j) L = y := by
      rw [NodalSurface.polar_eq, hLdef, expPolar_logE h0, (A.hol j).left_inv hys]
    have hrN : ‖A.hol j y‖ ≤ rN (A.s0 j) :=
      norm_le_of_mem_zSet (hC.target j) (tsupport_chiSN_sub (hC.smooth_symm j).continuous hy)
    have hL : A.s0 j < L.1 := by
      have := lamN_ge_half h0 hrN
      rw [gwIsoKD_lamN_eq] at this
      linarith
    rw [← hyL]
    refine continuousAt_of_comp_isOpenMap (gwIsoKD_isOpenMap_polar hC j) ?_
    have hev : (fun x : ℝ × ℝ => chiN (A.s0 j) x.1 *
        (g (x.1 - A.s0 j, x.2) / Real.smoothTransition (x.1 - A.s0 j))) =ᶠ[𝓝 L]
        (fun y => chiSN (A.hol j) (A.s0 j) y * gwIsoKD_nk A j g y) ∘ X.polar (A.hol j) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hL] with x hx
      simp only [comp_apply]
      rw [gwIsoKD_chiSN_polar_cross hC j j (le_of_lt hx), if_pos rfl, gwIsoKD_nk_polar hC hgp]
    refine ContinuousAt.congr ?_ hev
    have hβ : Real.smoothTransition (L.1 - A.s0 j) ≠ 0 :=
      (Real.smoothTransition.pos_of_pos (sub_pos.2 hL)).ne'
    exact ((contDiff_chiN _).continuous.comp continuous_fst).continuousAt.mul
      ((hgc.comp (by fun_prop)).continuousAt.div
        (Real.smoothTransition.continuous.comp (by fun_prop)).continuousAt hβ)

end NeckData

/-! ## 2. The glued section -/

section Glued

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)

/-- The coordinate `k` of the glued section. -/
def gwIsoKD_secK (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ)
    (k : Fin (Module.finrank ℝ E)) (y : X.S) : ℝ :=
  ∑ i, secTerm (F.ρ i) (A.center i) (A.ε i) (f (i, k)) y +
    ∑ j, chiSN (A.hol j) (A.s0 j) y * (c k + gwIsoKD_nk A j (g (j, k)) y)

/-- **The glued section** `∑_i ρ_i/β · f_i + ∑_j χ_j (c̄ + g_j/β)`. -/
def gwIsoKD_sec (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ) :
    Section E X := fun y =>
  (Module.finBasis ℝ E).equivFun.symm fun k => gwIsoKD_secK F f g c k y

lemma gwIsoKD_crd_sec (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ)
    (k : Fin (Module.finrank ℝ E)) (y : X.S) :
    crd k (gwIsoKD_sec F f g c y) = gwIsoKD_secK F f g c k y := by
  rw [gwIsoKD_sec, crd, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

include hC in
lemma gwIsoKD_rho_node (i : Fin A.nd) (j : Fin A.nn) : F.ρ i (A.node j) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have hd := F.hρ i h
  exact hC.avoid i _ (discD_sub_closedDisc hd.2) j (discPt_placeInv (A.ε_pos i).ne' hd.1)

include hC in
/-- At every nodal point the glued section takes the value `c̄`. -/
lemma gwIsoKD_secK_node (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ)
    (k : Fin (Module.finrank ℝ E)) (j : Fin A.nn) :
    gwIsoKD_secK F f g c k (A.node j) = c k := by
  have h1 : ∀ i, secTerm (F.ρ i) (A.center i) (A.ε i) (f (i, k)) (A.node j) = 0 := fun i => by
    rw [secTerm, gwIsoKD_rho_node hC F i j, zero_div, zero_mul]
  simp only [gwIsoKD_secK, h1, Finset.sum_const_zero, zero_add, gwIsoKD_chiSN_node hC j,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, gwIsoKD_nk_node,
    add_zero]

include hC in
lemma gwIsoKD_sec_node (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ)
    (j : Fin A.nn) :
    gwIsoKD_sec F f g c (A.node j) = (Module.finBasis ℝ E).equivFun.symm c := by
  simp only [gwIsoKD_sec, gwIsoKD_secK_node hC F f g c _ j]

include hC in
/-- The glued section matches at the nodal pairs. -/
lemma gwIsoKD_isMatching_sec (f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ) (c : Fin (Module.finrank ℝ E) → ℝ) :
    IsMatchingSection X (gwIsoKD_sec F f g c) := by
  intro x y hxy
  obtain ⟨j, rfl⟩ := A.nodal_node _ hxy x (Sym2.mem_mk_left x y)
  obtain ⟨j', rfl⟩ := A.nodal_node _ hxy _ (Sym2.mem_mk_right _ y)
  rw [gwIsoKD_sec_node hC, gwIsoKD_sec_node hC]

include hC hT in
/-- For continuous disc data and continuous, periodic neck data vanishing for large `s`, the
glued section is continuous. -/
lemma gwIsoKD_continuous_sec {f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    {g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ} (c : Fin (Module.finrank ℝ E) → ℝ)
    (hf : ∀ ik, Continuous (f ik)) (hgc : ∀ jk, Continuous (g jk))
    (hgp : ∀ jk, gwIsoKD_IntPer (g jk)) (hgb : ∀ jk, ∃ R, ∀ s t, R < |s| → g jk (s, t) = 0) :
    Continuous (gwIsoKD_sec F f g c) := by
  refine ((Module.finBasis ℝ E).equivFun.symm.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_pi fun k => ?_)
  refine (continuous_finsetSum _ fun i _ => continuous_secTerm (F.ρ i).2.continuous (F.hρ i)
    (hf (i, k))).add (continuous_finsetSum _ fun j _ => ?_)
  have h := gwIsoKD_continuous_chi_nk hC hT j (hgc (j, k)) (hgp (j, k)) (hgb (j, k))
  have hχ : Continuous (chiSN (A.hol j) (A.s0 j)) := (gwIsoKD_chiSb hC j).2.continuous
  have h2 : Continuous fun y => chiSN (A.hol j) (A.s0 j) y * c k := hχ.mul continuous_const
  exact (h2.add h).congr fun y => by simp only [Pi.add_apply]; ring

end Glued

/-! ## 3. The changes of charts, pointwise -/

section Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)

include hC hT

/-- **The neck block carried into the disc `i`**, pointwise: `∑_a b_a · g(ψ_a)` is
`β · χ_j · g/β` at the disc point. -/
theorem gwIsoKD_disc_pt {g : ℝ × ℝ → ℝ} (hg : gwIsoKD_IntPer g) (i : Fin A.nd) (j : Fin A.nn)
    (p : ℝ × ℝ) :
    ∑ a, bNf A i j a p * g (Neck.shT 0 (thetaN a) ((F.Dn i j a).ψ p)) =
      discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        gwIsoKD_nk A j g (X.discPt (A.center i) (A.ε i) p) := by
  have key : ∀ a, bNf A i j a p * g (Neck.shT 0 (thetaN a) ((F.Dn i j a).ψ p)) =
      discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        tauAng a (wN A i j p) * gwIsoKD_nk A j g (X.discPt (A.center i) (A.ε i) p) := by
    intro a
    have hb' := gwIsoKD_bNf_mul hC hT (F.hDnK i j a) (F.hDnψ i j a) p
    by_cases hb : bNf A i j a p = 0
    · rw [← hb', hb]; ring
    have hK : p ∈ KDn A i j a := gwIsoKD_tsupport_bNf_sub hC hT i j a (subset_tsupport _ hb)
    have hU := gwIsoKD_KDn_sub_UDn hC hT i j a hK
    have hw : wN A i j p ≠ 0 :=
      right_ne_zero_of_mul (Complex.slitPlane_ne_zero (show cSgn a * wN A i j p ∈
        Complex.slitPlane from hU.2))
    have hrN : ‖wN A i j p‖ ≤ rN (A.s0 j) :=
      norm_le_of_mem_zSet (hC.target j) (tsupport_chiSN_sub (hC.smooth_symm j).continuous hK.2.1)
    set y := fDn A i j a p with hy
    have hψ : (F.Dn i j a).ψ p = y := F.hDnψ i j a p ((F.hDnK i j a).symm ▸ hK)
    have hpol := gwIsoKD_polarSh_fDn hC a hU.1 hw
    rw [← hy, polarSh] at hpol
    have hnk : gwIsoKD_nk A j g (X.discPt (A.center i) (A.ε i) p) =
        g (y.1, y.2 + -thetaN a) / Real.smoothTransition y.1 := by
      rw [← hpol, gwIsoKD_nk_polar hC hg, add_sub_cancel_right]
    obtain ⟨n, hn⟩ := Neck.rot_int (thetaN a) y.2
    have hg' : g (Neck.shT 0 (thetaN a) y) = g (y.1, y.2 + -thetaN a) := by
      simp only [Neck.shT, sub_zero, hn]
      rw [show y.2 - thetaN a + n = (y.2 + -thetaN a) + n by ring, hg]
    have hβ : 0 < Real.smoothTransition y.1 := by
      have h1 := lamN_ge_half hw hrN
      rw [← gwIsoKD_fDn_fst hC, ← hy] at h1
      exact Real.smoothTransition.pos_of_pos (by linarith)
    rw [hψ] at hb' ⊢
    rw [hg', hnk, ← hb']
    field_simp
  rw [Finset.sum_congr rfl fun a _ => key a]
  have e : ∀ a, discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
      tauAng a (wN A i j p) * gwIsoKD_nk A j g (X.discPt (A.center i) (A.ε i) p) =
      (discCut p * chiSN (A.hol j) (A.s0 j) (X.discPt (A.center i) (A.ε i) p) *
        gwIsoKD_nk A j g (X.discPt (A.center i) (A.ε i) p)) * tauAng a (wN A i j p) :=
    fun a => by ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum, sum_tauW, mul_one]

omit hC hT in
lemma gwIsoKD_shT_fst (θ : ℝ) (x : ℝ × ℝ) : (Neck.shT 0 θ x).1 = x.1 := by
  simp [Neck.shT]

/-- **The disc block carried into the neck `j`**, pointwise: `∑_a b_a · f(ψ_a)` is
`β(s - s₀) · ρ_i/β · f` at the neck point. -/
theorem gwIsoKD_neck_pt (j : Fin A.nn) (i : Fin A.nd) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ∑ a, bDf A j i a (F.ρ i) (Neck.shT 0 (thetaN a) x) *
        f ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      Real.smoothTransition (x.1 - A.s0 j) *
        secTerm (F.ρ i) (A.center i) (A.ε i) f (X.polar (A.hol j) x) := by
  have key : ∀ a, bDf A j i a (F.ρ i) (Neck.shT 0 (thetaN a) x) *
      f ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) =
      cutT (Neck.rot (thetaN a) x.2) * tauT a (Neck.rot (thetaN a) x.2 + thetaN a) *
        (Real.smoothTransition (x.1 - A.s0 j) *
          secTerm (F.ρ i) (A.center i) (A.ε i) f (X.polar (A.hol j) x)) := by
    intro a
    set z := Neck.shT 0 (thetaN a) x with hz
    have hpz : polarSh A j 0 (thetaN a) z = X.polar (A.hol j) x := gwIsoKD_polarSh_shT hC j a x
    have hfd : fDd A j i a z = stripPt (A.center i) (A.ε i) (X.polar (A.hol j) x) := by
      rw [fDd, hpz]; rfl
    have hn : nDf A j a (F.ρ i) z = cutT (Neck.rot (thetaN a) x.2) *
        tauT a (Neck.rot (thetaN a) x.2 + thetaN a) * Real.smoothTransition (x.1 - A.s0 j) *
          F.ρ i (X.polar (A.hol j) x) := by
      rw [nDf, hpz, hz, gwIsoKD_shT_fst]; rfl
    by_cases h : nDf A j a (F.ρ i) z = 0
    · have hb : bDf A j i a (F.ρ i) z = 0 := by simp [bDf, h]
      rw [hb, zero_mul]
      rw [hn] at h
      simp only [secTerm]
      linear_combination (-(f (stripPt (A.center i) (A.ε i) (X.polar (A.hol j) x)) /
        discCut (stripPt (A.center i) (A.ε i) (X.polar (A.hol j) x)))) * h
    · have hK : z ∈ KDd A j a (F.ρ i) := mem_KDd_of_ne' (F.hρn i j) h
      rw [F.hDdψ j i a z ((F.hDdK j i a).symm ▸ hK), bDf, hn, hfd, secTerm]
      ring
  rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.sum_mul, sum_cutT_tauT, one_mul]

end Pointwise

end GWMemoir
