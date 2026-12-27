import SFT.Orientation.NeckOffForms
import SFT.Orientation.NeckGluedChart
import SFT.Orientation.GluedLineLimit

/-!
# The stabilization of the glued operators, read in the chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

At the centre let `𝒮` be a stabilization by forms which vanish near the punctures of the pairs and by conditions which are finite sums of values at points off them. `exists_glued_chart` reads the glued orientations with stabilizations of the glued surfaces made of `𝒮`. This file gives them, and says what they are in the filled chart at the building.

* `glStab`: the glued forms, and the values at the images of the points with coefficients `g_j`; `glStab_π`.
* **`IsRead`**: such a stabilization is `𝒮`, read in the chart: the forms are in the fibre, they are `B(p) (c x)` along the glued map, and the conditions have the values of `𝒮` on the derivatives of the glued maps along the lines of the chart.
* `eventually_isRead`, `exists_coeff_chart`: for general points of the chart there are coefficients `g_t → f`.
* **`eventually_isRead_centre`**: at the points `P(r, a, v₀)` one can take `g = f`.
* **`exists_glued_chart_read`**: the theorem on the glued orientations, with these stabilizations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff)
open SFT.Fredholm (Ambient tanMap SumV sumCS)

noncomputable section

namespace SFT.Orientation

open EndSystem EndBundle BuildingDisks NodedSurface ChartData SFT.Filler SecCoord Building SFT.Glue NeckSurf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX
attribute [-instance] fintypePr

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)
  {T : ∀ j, PairFrameAt 𝒜 h j} {M : ℕ} {e : Fin M ≃ Pr X.B} {J' : ∀ _ : Fin M, ComplexStr (SumV (GWMemoir.StdE (n - 1)))} {δ' : Fin M → ℝ}
  {hBn : (mapBundle 𝒜 h.free).IsMatched} {S : ∀ _ : Fin M, SFT.Fredholm.SmLoop (SumV (GWMemoir.StdE (n - 1)))} [∀ i, FiniteDimensional ℝ (SFT.Fredholm.kerLoops (J' i) (S i).1)]
  {H' : FramePairs (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T true) (nbF e T false) 0 J' (fun i => (S i).1) δ'} {hA : (mapBundle 𝒜 h.free).IsZeroOrder (mapTerm 𝒜 X.B.a X.B.u)}
  {hE : ∀ x ∈ (endSystem δ X.hB).free.pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) U}
  {eδ : ∀ b i, (endSystem δ X.hB).free.w 0 (nbF e T b i).x = δ' i} {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) (H'.pos i).le →L[ℝ] SFT.Fredholm.kerLoops (J' i) (S i).1}
  {c₀ : NeckSurf.Csts J' S →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0} {K : Type} (𝒟 : Glued H' hA hE hBn le_rfl eδ hM lam c₀ K)
  {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] {ι : Type} [Fintype ι]

/-- **The stabilization on the glued surface** made of forms `c x` and coefficients `g` at the points `y`: the glued forms and the values at the images of the points. -/
def glStab (c : A₀ →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (y : ι → X.Srf.S) (t : K) (g : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀) :
    Stab ((sec (𝒟.hB' t) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((𝒟.B' t).sp 2 le_rfl) 0) A₀ B₀ :=
  ⟨ContinuousLinearMap.fst ℝ _ _ ∘L (𝒟.T' t).toContinuousLinearMap ∘L c, ∑ j, g j ∘L sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j))⟩

/-- **A stabilization `𝒮'` on the glued surface `t` is the stabilization `𝒮` of the centre, read in the chart at the point `v`**: `u = r(c + v)` and `p = F(u)`.

* `matched`: the forms of `𝒮` are in the fibre of the bundle over `u`.
* `form`, `neck`, `chart_neck`: the forms of `𝒮'` are the forms `B(p) (c x)` along the glued map; in the necks both vanish.
* `value`: if the value of a section at the image of `y_j` is `D e_{y_j}`, applied to the value of `(k, ξ)`, then `𝒮'` and `𝒮` have the same conditions.
* `line`: this holds for the derivative of the glued maps along a line in the chart, if `(k, ξ)` has the values of the derivative of `E_n + h`. -/
structure IsRead (b₀ : X.Srf.S → NeckSurf.Csts J' S →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (𝒮 : Stab (NeckSurf.Csts J' S × (sec hBn (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀) (r₀ : ℝ) (y : ι → X.Srf.S)
    (v : (KSrc X 𝒜 h) 1) (t : K) (𝒮' : Stab ((sec (𝒟.hB' t) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((𝒟.B' t).sp 2 le_rfl) 0) A₀ B₀) : Prop where
  matched : ∀ x, Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (frI 𝒜 h (𝒮.c x)) = frI 𝒜 h (𝒮.c x)
  form : ∀ x, ∀ z ∉ (endSystem δ X.hB).pts, z ∈ (𝒟.a t).τ.target → ∀ w,
    upC 𝒜.aP 𝒜.aK (glW X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) z).2 ((𝒟.B' t).ev le_rfl 0 ((𝒟.a t).τ.symm z) (𝒮'.c x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.a t).τ.symm z w)) =
      crdL X.N (evF 0 z (Fc.B (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (frI 𝒜 h (𝒮.c x))) (chP X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) z w))
  neck : ∀ x i, ∀ z ∈ ((𝒟.N t).θ i).τ.source, (𝒟.B' t).ev le_rfl 0 z (𝒮'.c x) = 0
  chart_neck : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, z ∉ (endSystem δ X.hB).pts → evF 0 z (Fc.B (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (frI 𝒜 h (𝒮.c x))) = 0
  value : ∀ η k ξ, (∀ j, sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j)) η = fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) (y j)) (sev hBn (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k)) →
    𝒮'.π η = 𝒮.π (k, ξ)
  line : ∀ {w : (KSrc X 𝒜 h) 0}, IsEq w → ∀ η k ξ,
    (∀ j, sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j)) η = gVel X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (velL Fch v w) (ChartData.pr (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (y j))) →
    (∀ j, sev hBn (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k = dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (y j) (retL Fch v w)) → 𝒮'.π η = 𝒮.π (k, ξ)

set_option maxHeartbeats 1600000 in
/-- **The stabilization of the centre on the glued surfaces.** Let the necks become long, let `v_t` be points of the chart with `F(r(c + v_t)) = P(w_t, v₀)`, and let `𝒮` have forms which vanish on the caps and conditions at points off them. If the coefficients `g_t` compensate the derivatives of the coordinates by sections at the points, then the stabilizations with the forms `c x` and the coefficients `g_t` are finally `𝒮`, read in the chart. -/
theorem eventually_isRead {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) {l : Filter K} {w : K → GlPar X} (hw : Tendsto w l (𝓝 0)) (h0 : ∀ t, (w t).Pos) (hR : ∀ i, Tendsto (fun t => 𝒟.R t i) l atTop) (ht : ∀ t, (𝒟.a t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒟.R t))
    {b₀ : X.Srf.S → NeckSurf.Csts J' S →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} (hb : ∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k)
    {𝒮 : Stab (NeckSurf.Csts J' S × (sec hBn (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀} {r₀ : ℝ} {y : ι → X.Srf.S} {f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
    (a1 : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev le_rfl 0 z (𝒮.c x) = 0) (a2 : ∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀)
    (a3 : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev hBn (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k))
    {v : K → (KSrc X 𝒜 h) 1} (hv : ∀ᶠ t in l, kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t) ∈ Fch.r.retract) (hp : ∀ᶠ t in l, Fch.par ((KSrc X 𝒜 h).toBase 1 (v t)) = X.retr.toFun (cenP X (w t)))
    {g : K → ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀} (g2 : ∀ᶠ t in l, ∀ j z, 𝒜.aP (emC X.L (X.B.u (y j))) z = z → g t j (fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t)))) (y j)) z) = f j z) :
    ∀ᶠ t in l, IsRead Fch 𝒟 b₀ 𝒮 r₀ y (v t) t (glStab 𝒟 𝒮.c y t (g t)) := by
  have hyp : ∀ j, y j ∉ (endSystem δ X.hB).pts := fun j => by rw [← EndSystem.free_pts]; exact (a2 j).1
  have a1' : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, evM 𝒜 h z (frI 𝒜 h (𝒮.c x)) = 0 := fun x b i z hz => (evM_frI (𝒮.c x) z).trans (a1 x b i z hz)
  have h1 : ∀ᶠ t in l, cenP X (w t) ∈ X.retr.U := (hw.eventually (eventually_cenP X)).mono fun t h2 => h2 fun m => ((h0 t).1 m).le
  have h2 : Tendsto (fun t => X.retr.toFun (cenP X (w t))) l (𝓝 X.center) := by
    have c1 : ContinuousWithinAt X.retr.toFun X.retr.U (cenP X 0) := (X.retr.isScSmooth.isSc1.isSc0.continuousOn_base) _ (X.retr.retract_subset X.center_mem)
    have c2 : X.retr.toFun (cenP X 0) = X.center := X.retr.apply_eq_self_of_mem_retract X.center_mem
    rw [← c2]
    exact c1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_cenP X).tendsto 0).comp hw, h1⟩)
  have hU : ∀ᶠ t in l, (KSrc X 𝒜 h).toBase 1 (v t) ∈ trU Fch.r := hv.mono fun t h3 => Fch.r.retract_subset h3
  have hR' : ∀ᶠ t in l, ∀ i, |r₀| + 8 ≤ 𝒟.R t i := eventually_all.2 fun i => (hR i).eventually_ge_atTop _
  have hpar := h2.congr' (hp.mono fun t h3 => h3.symm)
  filter_upwards [hv, hp, hU, g2, hR', eventually_gam Fch hU hpar a1', eventually_form 𝒟 Fc hw (fun t m => ((h0 t).1 m).le) (max r₀ 0), eventually_value_B (𝒜 := 𝒜) (h := h) Fc hw (fun t m => ((h0 t).1 m).le) (max r₀ 0), h1] with t k1 k2 k3 k4 k5 k6 k7 k8 k9
  have ho := (cen_mem X k9).1
  have out : ∀ z, (∀ b i, z ∉ cap (nbF e T b i) r₀) → z ∈ (𝒟.a t).τ.target := fun z hz => by
    rw [ht t]
    exact fun b i h3 => hz b i (ccap_sub_cap (by linarith [k5 i, le_abs_self r₀]) h3)
  have zB : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, z ∉ (endSystem δ X.hB).pts → evF 0 z (Fc.B (X.retr.toFun (cenP X (w t))) (frI 𝒜 h (𝒮.c x))) = 0 := fun x b i z hz hzp => Fc.zero_B _ (mem_tgtSet ho) _ z hzp (a1' x b i z hz)
  have val : ∀ η k ξ, (∀ j, sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j)) η = fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t)))) (y j)) (sev hBn (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k)) →
      (glStab 𝒟 𝒮.c y t (g t)).π η = 𝒮.π (k, ξ) := fun η k ξ h3 => by
    rw [a3]
    change (∑ j, g t j ∘L sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j))) η = _
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (congrArg (g t j) (h3 j)).trans (k4 j _ ?_)
    exact (map_add ((mapBundle 𝒜 h.free).P (y j)) _ _).trans (congrArg₂ (· + ·) (sev_proj hBn ξ (y j)) (hb k (y j) (a2 j).1))
  refine ⟨k6, fun x z hz hzt w' => ?_, fun x i z hz => ev_neck_zero 𝒟 k5 (a1 x) hz, fun x b i z hz hzp => by rw [k2]; exact zB x b i z hz hzp, val, fun {w'} e1 η k ξ e3 e4 => val η k ξ fun j => ?_⟩
  · rw [k2]
    by_cases hc : ∀ b i, z ∉ cap (nbF e T b i) r₀
    · exact k7 (𝒮.c x) z hz (offNecks_of_cap hc) hzt w'
    · push Not at hc
      obtain ⟨b, i, hc⟩ := hc
      have h3 := ev_glueF 𝒟 (𝒮.c x) hzt w'
      rw [a1 x b i z hc] at h3
      have h4 : crdL X.N (evF 0 z (Fc.B (X.retr.toFun (cenP X (w t))) (frI 𝒜 h (𝒮.c x))) (chP X (X.retr.toFun (cenP X (w t))) z w')) = 0 := by
        rw [zB x b i z hc hz]; exact map_zero _
      exact (congrArg (upC 𝒜.aP 𝒜.aK _) h3).trans ((map_zero _).trans h4.symm)
  · have hl : IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 (v t))) (y j) := by
      rw [k2]; exact (k8 (y j) (hyp j) (offNecks_of_cap (a2 j).2)).1
    rw [e3 j, e4 j]; exact Fch.gVel_low₀ k3 h𝒰 (hyp j) hl e1

/-- **There are coefficients which tend to the given ones**, for points `v_t → 0` of the chart. -/
theorem exists_coeff_chart {l : Filter K} {y : ι → X.Srf.S} (hy : ∀ j, y j ∉ X.B.punct) (f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀)
    {v : K → (KSrc X 𝒜 h) 1} (hv : ∀ᶠ t in l, kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t) ∈ Fch.r.retract) (hv0 : Tendsto (fun t => (KSrc X 𝒜 h).toBase 1 (v t)) l (𝓝 0)) :
    ∃ g : K → ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀, (∀ j, Tendsto (fun t => g t j) l (𝓝 (f j))) ∧ ∀ᶠ t in l, ∀ j z, 𝒜.aP (emC X.L (X.B.u (y j))) z = z → g t j (fderiv ℝ (C.S.map X.B.a (y j)) (SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t)))) (y j)) z) = f j z := by
  refine exists_condCoeff (C := C) (p := fun t => Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t))) ?_ hy f
  have h3 : Tendsto (fun t => kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t)) l (𝓝 (kcen X 𝒜 h)) := by simpa using hv0.const_add (kcen X 𝒜 h)
  exact h3.congr' (hv.mono fun t h4 => (Fch.r.apply_eq_self_of_mem_retract h4).symm)

/-- **Where the field and the section of `p` vanish, the derivative of the coordinates by sections is the identity** on the tangent vectors. -/
theorem fderiv_map_of_tot {p : (KSrc X 𝒜 h) 0} {y : X.Srf.S} (hp : SecSp.tot C.D (secO p) y = 0) {z : ℝ × (Fin X.N → ℝ)} (hz : 𝒜.aP (emC X.L (X.B.u y)) z = z) : fderiv ℝ (C.S.map X.B.a y) (SecSp.tot C.D (secO p) y) z = z := by
  have h1 : argK C p y = (C.S.χ y, emC X.L (X.B.u y), 0) := by
    rw [argK]; exact congrArg (fun v : ℝ × (Fin X.N → ℝ) => (C.S.χ y, emC X.L (X.B.u y), v.2)) hp
  have h2 := addD_zero 𝒜 C.S.F (C.S.χ y) (X.B.u y) z
  rw [hz] at h2
  rw [fderiv_map_eq, h1]; exact h2

/-- The conditions of `glStab` are the sum of the values at the images of the points. -/
theorem glStab_π (c : A₀ →L[ℝ] ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) (y : ι → X.Srf.S) (t : K) (g : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀) (η) :
    (glStab 𝒟 c y t g).π η = ∑ j, g j (sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j)) η) := by
  change (∑ j, g j ∘L sev (𝒟.hB' t) (le_rfl.trans (Nat.le_succ 2)) 0 ((𝒟.a t).τ.symm (y j))) η = _
  rw [_root_.sum_apply]; rfl

set_option maxHeartbeats 3200000 in
/-- **The stabilization with the same coefficients.** For the family of `exists_glued_chart`, `ℓ = 2` and `m = 0`, let the chart be one of `exists_faceChart_centre`, and let `v_t` be its points with `F(r(c + v_t)) = P(w_t, v₀)`. Then the stabilizations of the glued surfaces with the forms `c x` and the conditions `∑ f_j ∘ (value at the image of y_j)`, with the `f_j` of `𝒮`, are finally `𝒮`, read in the chart. -/
theorem eventually_isRead_centre (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ}
    {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e T 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1}
    {b₀ : (NodedSurface.sigma X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)} {c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)}
    (hb : ∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k)
    {κ : Type} {w : κ → GlPar X} {𝒢 : GluedMaps (agrees_cen X) κ} {𝒟 : Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T 0) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) le_rfl (weight_nbF e T 0) hM lam c₀ κ}
    (hw : ∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t) ∧ ∃ hp : X.retr.toFun (cenP X (w t)) ∈ X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) (h𝒟 : 𝒢.IsGlued hB le_rfl 𝒟)
    {𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀}
    {r₀ : ℝ} {y : ι → (NodedSurface.sigma X.Y).S} {f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
    (a1 : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev le_rfl 0 z (𝒮.c x) = 0) (a2 : ∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀)
    (a3 : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k))
    {ρ₀ ρ₁ : ℝ} (h𝒰 : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1)
    (hc : ∀ {v : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar X}, cenP X w' ∈ X.retr.U → Fch.par ((KSrc X 𝒜 h).toBase 1 v) = X.retr.toFun (cenP X w') →
      ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y = 0)
    {v : κ → (KSrc X 𝒜 h) 1} (hv : ∀ᶠ t in comap w (𝓝 0), kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t) ∈ Fch.r.retract) (hp : ∀ᶠ t in comap w (𝓝 0), Fch.par ((KSrc X 𝒜 h).toBase 1 (v t)) = X.retr.toFun (cenP X (w t))) :
    ∀ᶠ t in comap w (𝓝 0), IsRead Fch 𝒟 b₀ 𝒮 r₀ y (v t) t (glStab 𝒟 𝒮.c y t f) := by
  have hR : ∀ i, Tendsto (fun t => 𝒟.R t i) (comap w (𝓝 0)) atTop := by
    obtain ⟨ho, al, N, β, hβ, T₁, T₂, h₁, h₂, nr, rfl, -⟩ := h𝒟
    intro i
    refine (tendsto_length (X := X) tendsto_comap (fun t => (hw t).1) (fun t => by rw [← (hw t).2.1]; exact 𝒢.dom t) (e i)).congr fun t => ?_
    rw [← (hw t).2.1]; rfl
  have ht : ∀ t, (𝒟.a t).τ.target = outer (V := fun _ => SumV (GWMemoir.StdE (n - 1))) (nbF e T) (𝒟.R t) := by
    obtain ⟨ho, al, N, β, hβ, T₁, T₂, h₁, h₂, nr, rfl, h3⟩ := h𝒟
    exact fun t => (h3 t).1
  have hyp : ∀ j, y j ∉ (endSystem δ X.hB).pts := fun j => by rw [← EndSystem.free_pts]; exact (a2 j).1
  have h1 : ∀ᶠ t in comap w (𝓝 0), cenP X (w t) ∈ X.retr.U := (tendsto_comap.eventually (eventually_cenP X)).mono fun t h2 => h2 fun m => (((hw t).1).1 m).le
  refine eventually_isRead Fch 𝒟 h𝒰 tendsto_comap (fun t => (hw t).1) hR ht (fun k y hy => (hb k y hy).2) a1 a2 a3 hv hp (g := fun _ => f) ?_
  filter_upwards [hv, hp, h1, eventually_value_B (𝒜 := 𝒜) (h := h) Fc (tendsto_comap (f := w)) (fun t m => ((hw t).1.1 m).le) (max r₀ 0)] with t k1 k2 k3 k4 j z hz
  refine congrArg (f j) (fderiv_map_of_tot (hc (Fch.r.retract_subset k1) k3 k2 (hyp j) ?_) hz)
  rw [k2]; exact (k4 (y j) (hyp j) (offNecks_of_cap (a2 j).2)).1

set_option maxHeartbeats 3200000 in
/-- **The glued orientations near the centre of a chart, read by a stabilization of the centre.** The data `T`, `b₀`, `c₀`, `w`, `𝒢`, `𝒟` are those of `exists_glued_chart`. Let `𝒮` be good at the centre, by forms which vanish near the punctures of the pairs and by conditions `∑ f_j ∘ (value at y_j)` off them, with values in any space of finite dimension. The stabilizations `glStab` with the forms `c x` and the same `f_j` give for small `(r, a)` the glued orientation the reading of `o`; and in every chart of `exists_faceChart_centre` they are `𝒮`, read in the chart. -/
theorem exists_glued_chart_read [CompactSpace Q] [Nonempty (NodedSurface.sigma X.Y).S] (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (μ₀ : Marking X) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {M : ℕ} (e : Fin M ≃ Pr X.B) :
    ∃ (T : ∀ j, PairFrameAt 𝒜 h j) (_ : ∀ j, IsFitted 𝒜 h (T j)) (_ : IsMarked μ₀ T), ∀ {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : ∀ i, Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (2 + 0 + 1) ((fun i => ((framePairs_nbF e T 0).pos i).le) i) →L[ℝ] SFT.Fredholm.kerLoops (sumCS (stdCS (n - 1))) (T (e i)).S.1} {μ : Fin M → (ℝ → ℝ) → ℝ}
      (_ : ∀ i, IsAverage (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (T (e i)).S.2.2 (lam i) (μ i)),
      ∃ (b₀ : (NodedSurface.sigma X.Y).S → NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →ₗ[ℝ] ℝ × (Fin X.N → ℝ)) (c₀ : NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) →L[ℝ] (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0)) (R₀ : ℝ),
        (∀ k b i, ∀ p : ℝ × ℝ, R₀ - 6 < p.1 → expPolar p ∈ (nbF e T b i).φ.target → b₀ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) k = (nbF e T b i).Λ ((NodedSurface.sigma X.Y).polar (nbF e T b i).φ p) ((k i).1 (tt b p.2 : AddCircle (1 : ℝ)))) ∧
        (∀ k y, (mapBundle 𝒜 h.free).ev le_rfl 0 y (c₀ k) = (mapBundle 𝒜 h.free).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => b₀ z k) y) ∧
        (∀ k, ∀ y ∉ (endSystem δ X.hB).free.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ∞ (fun y => b₀ y k) y ∧ (mapBundle 𝒜 h.free).P y (b₀ y k) = b₀ y k) ∧
        (∀ x ∈ (endSystem δ X.hB).free.pts, (∀ b i, x ≠ (nbF e T b i).x) → ∀ᶠ y in 𝓝 x, ∀ k, b₀ y k = 0) ∧
        ∃ (κ : Type) (w : κ → GlPar X) (𝒢 : GluedMaps (agrees_cen X) κ) (𝒟 : Glued (S := fun i => (T (e i)).S) (framePairs_nbF e T 0) (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB) (isMatched_mapBundle 𝒜 h.free) le_rfl (weight_nbF e T 0) hM lam c₀ κ),
          Injective w ∧ (∀ᶠ v in 𝓝 (0 : GlPar X), v.Pos → v ∈ range w) ∧ (comap w (𝓝 0)).NeBot ∧ (∀ t, (w t).Pos ∧ 𝒢.x t = cenX X (w t) ∧ ∃ hp : X.retr.toFun (cenP X (w t)) ∈ X.O, 𝒢.mapOn t = chartMap hp ∧ ∀ m, (glued _ hp).IsLevel δ m) ∧ 𝒢.IsGlued hB le_rfl 𝒟 ∧
          ∀ {A₀ B₀ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
            (𝒮 : Stab (NeckSurf.Csts (fun _ : Fin M => sumCS (stdCS (n - 1))) (fun i => (T (e i)).S) × ((sec (isMatched_mapBundle 𝒜 h.free) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0)) (((mapBundle 𝒜 h.free).sp 2 le_rfl) 0) A₀ B₀)
            (h𝒮 : 𝒮.Good (colsOp c₀ (crF 0 (isMatched_mapBundle 𝒜 h.free) le_rfl (isZeroOrder_mapTerm 𝒜 h.free) (hasFrame_centre h hB)))) {r₀ : ℝ} {ι : Type} [Fintype ι] {y : ι → (NodedSurface.sigma X.Y).S} {f : ι → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀}
            (_ : ∀ x b i, ∀ z ∈ cap (nbF e T b i) r₀, (mapBundle 𝒜 h.free).ev le_rfl 0 z (𝒮.c x) = 0) (_ : ∀ j, y j ∉ (endSystem δ X.hB).free.pts ∧ ∀ b i, y j ∉ cap (nbF e T b i) r₀)
            (_ : ∀ k ξ, 𝒮.π (k, ξ) = ∑ j, f j (sev (isMatched_mapBundle 𝒜 h.free) (le_rfl.trans (Nat.le_succ 2)) 0 (y j) ξ + b₀ (y j) k)),
            (∃ σ, (∀ᶠ t in comap w (𝓝 0), 𝒟.IsShift b₀ σ t) ∧
              ∀ {Q' : ∀ t, FredholmOp ((sec (𝒟.hB' t) (2 + 1) (le_rfl.trans (Nat.le_succ 2))) 0) (((𝒟.B' t).sp 2 le_rfl) 0)} (k : ∀ t, Cpt (𝒟.D t) (Q' t)) (_ : Tendsto (fun t => ‖𝒟.opX σ t (Q' t) - 𝒟.opX σ t (𝒟.D t)‖) (comap w (𝓝 0)) (𝓝 0)),
                ∀ᶠ t in comap w (𝓝 0), ∃ h' : (glStab 𝒟 𝒮.c y t f).Good (Q' t), ∀ o, Stab.read h' (tr (k t) (totGlueOr (𝒟.near t) isIso_antiAll o)) = Stab.read h𝒮 o) ∧
            ∀ {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {ρ₀ ρ₁ : ℝ} (_ : ∀ p ∈ 𝒰 ∩ kquad X 𝒜 h, C.T.IsSmall X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1)
              (_ : ∀ {v : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar X}, cenP X w' ∈ X.retr.U → Fch.par ((KSrc X 𝒜 h).toBase 1 v) = X.retr.toFun (cenP X w') →
                ∀ {y : X.Srf.S}, y ∉ (endSystem δ X.hB).pts → IsLow X (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) y = 0)
              {v : κ → (KSrc X 𝒜 h) 1} (_ : ∀ᶠ t in comap w (𝓝 0), kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v t) ∈ Fch.r.retract) (_ : ∀ᶠ t in comap w (𝓝 0), Fch.par ((KSrc X 𝒜 h).toBase 1 (v t)) = X.retr.toFun (cenP X (w t))),
              ∀ᶠ t in comap w (𝓝 0), IsRead Fch 𝒟 b₀ 𝒮 r₀ y (v t) t (glStab 𝒟 𝒮.c y t f) := by
  obtain ⟨T, hT, hj, G⟩ := exists_glued_chart 𝒜 h μ₀ hB e (ℓ := 2) le_rfl 0
  refine ⟨T, hT, hj, fun {ρ θ} hM {lam μ} hl => ?_⟩
  obtain ⟨b₀, c₀, R₀, b1, b2, b3, b4, κ, w, 𝒢, 𝒟, w1, w2, w3, w4, w5, L⟩ := G hM hl
  refine ⟨b₀, c₀, R₀, b1, b2, b3, b4, κ, w, 𝒢, 𝒟, w1, w2, w3, w4, w5, ?_⟩
  intro A₀ B₀ _ _ _ _ _ _ 𝒮 h𝒮 r₀ ι _ y f a1 a2 a3
  refine ⟨?_, fun {C Fc D 𝒱₀ 𝒰} Fch {ρ₀ ρ₁} h𝒰 hc {v} hv hp => eventually_isRead_centre Fch hB b3 w4 w5 a1 a2 a3 h𝒰 hc hv hp⟩
  obtain ⟨σ, h2, h3⟩ := L 𝒮 h𝒮 a1 a2 a3
  exact ⟨σ, h2, fun {Q'} k hQ => h3 k hQ (𝒮' := fun t => glStab 𝒟 𝒮.c y t f) (ζ := fun _ => 𝒮.c) (Eventually.of_forall fun _ => a1) (fun x => tendsto_const_nhds) (Eventually.of_forall fun _ _ => rfl) (g := fun _ => f) (fun j => tendsto_const_nhds) (Eventually.of_forall fun t v => glStab_π 𝒟 _ _ t _ v)⟩

end SFT.Orientation
