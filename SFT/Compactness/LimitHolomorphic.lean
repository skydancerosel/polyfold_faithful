import SFT.Compactness.PointLimit
import SFT.Compactness.FloorForms
import SFT.Compactness.LimitEnds
import SFT.Compactness.SphereRemoval
import SFT.Building.NodeSmooth

/-!
# The limit is holomorphic

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1, 5.5 and 10.2.  The limits of the maps on the components of the limit surface are holomorphic off the special points, and at a point where the map has the form of a constant map with a
decaying remainder they extend to holomorphic maps.  The statements and the proofs are ours.

* `tendsto_J`: structures which converge in `C^∞` converge at each vector.
* **`cylHol_of_smoothConvAt`**: a limit in `C^∞` of maps which are holomorphic for structures `k_i → j` is holomorphic for `j`.
* **`LimitData.cylHol`**, `LimitData.cylHol_of_special`: the limits `a₀, u₀` of limit data of holomorphic maps are holomorphic off the special points.
* **`cylHol_of_decaysOn`**: a map which is holomorphic near `x` off `x`, and which differs from its value at `x` by a term `C e^{-μ s}` with three derivatives, is holomorphic at `x`.
* `setVals`, **`cylHol_setVals`**: the values at finitely many such points.
* **`LimitData.smoothConvAt_marked`**: at a marked point near which the maps are holomorphic for all large `n`, they converge with all derivatives to the limit with its value at this point.
* **`exists_values`**: the values of the limit at all nodal points and marked points at which the map has the form of a constant map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {N : ℕ} {Φ : Q → RN N}

/-! ## 1. Limits in `C^∞` -/

private theorem tendsto_clm_apply {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {T : ι → V →L[ℝ] W} {T₀ : V →L[ℝ] W} {v : ι → V} {v₀ : V} (hT : Tendsto T l (𝓝 T₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => T i (v i)) l (𝓝 (T₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := W)).continuous.tendsto (T₀, v₀)).comp (hT.prodMk_nhds hv)

/-- **Structures which converge in `C^∞` converge at each vector.** -/
theorem tendsto_J {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {ι : Type*} {l : Filter ι} {kk : ι → AlmostComplexStructure E2 S} {j : AlmostComplexStructure E2 S} (h : Tendsto kk l (𝓝 j)) (x : S) (v : E2) :
    Tendsto (fun i => (kk i).J x v) l (𝓝 (j.J x v)) := by
  have hx := mem_chart_source E2 x
  have hs : SmoothChart (chartAt E2 x) := smoothChart_chartAt x
  have h1 := (tendsto_readE_chartAt h x).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have h2 : Tendsto (fun i => dci (chartAt E2 x) x (readE (chartAt E2 x) (kk i).J (chartAt E2 x x) (dc (chartAt E2 x) x v))) l (𝓝 (dci (chartAt E2 x) x (readE (chartAt E2 x) j.J (chartAt E2 x x) (dc (chartAt E2 x) x v)))) :=
    ((dci (chartAt E2 x) x).continuous.tendsto _).comp (((ContinuousLinearMap.apply ℝ E2 (dc (chartAt E2 x) x v)).continuous.tendsto _).comp h1)
  have e : ∀ K : AlmostComplexStructure E2 S, dci (chartAt E2 x) x (readE (chartAt E2 x) K.J (chartAt E2 x x) (dc (chartAt E2 x) x v)) = K.J x v := fun K => by
    rw [readE_apply hx, hs.dci_dc hx, hs.dci_dc hx]
  simpa only [e] using h2

/-- The limit of a sequence which converges in `C^∞` at `x` is smooth at `x`. -/
theorem contMDiffAt_of_smoothConvAt {F M M' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ, F) ∞ M']
    {ι : Type*} {l : Filter ι} {f : ι → M → M'} {g : M → M'} {x : M} (h : SmoothConvAt E2 F l f g x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ g x := by
  refine contMDiffAt_iff.2 ⟨h.cont, ?_⟩
  exact h.jet.smooth_lim.self_of_nhds.contDiffWithinAt

/-- **The differential of `(a, Φ ∘ u)` in a coordinate.** -/
theorem fderiv_ambRead {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {j : AlmostComplexStructure E2 S} {φ : OpenPartialHomeomorph S ℂ} (hφ : HolChart j φ) (hΦ : IsProperEmbedding E Φ) {a : S → ℝ} {u : S → Q} {z : ℂ} (hz : z ∈ φ.target)
    (ha : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a (φ.symm z)) (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u (φ.symm z)) (w : ℂ) :
    fderiv ℝ (fun z => ((a (φ.symm z), Φ (u (φ.symm z))) : Tgt N)) z w = ((tmapM (E := E) a u (φ.symm z) (dci φ (φ.symm z) w)).1, dEmb E Φ (u (φ.symm z)) (tmapM (E := E) a u (φ.symm z) (dci φ (φ.symm z) w)).2) := by
  have h0 := hφ.smooth_symm z hz
  have hdc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z (dci φ (φ.symm z)) := by
    rw [dci, φ.right_inv hz]
    exact (h0.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := ((ha.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hdc).hasFDerivAt
  have h4 := (((hΦ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp (φ.symm z) (hu.mdifferentiableAt (by simp)).hasMFDerivAt).comp z hdc).hasFDerivAt
  have h6 : fderiv ℝ (fun z => ((a (φ.symm z), Φ (u (φ.symm z))) : Tgt N)) z = _ := (h3.prodMk h4).fderiv
  rw [h6]; rfl

/-- **A limit in `C^∞` of holomorphic maps is holomorphic**, for structures `k_i → j` on the surface. -/
theorem cylHol_of_smoothConvAt {X : NodalSurface 0} {ι : Type} {l : Filter ι} [l.NeBot] {kk : ι → AlmostComplexStructure E2 X.S} {a : ι → X.S → ℝ} {u : ι → X.S → Q} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {q : X.S} (hk : Tendsto kk l (𝓝 X.j))
    (h : ∀ᶠ i in l, CylHol J.Jtilde (kk i) (a i) (u i) q) (ha : SmoothConvAt E2 ℝ l a a₀ q) (hu : SmoothConvAt E2 E l u u₀ q) : CylHol J.Jtilde X.j a₀ u₀ q := by
  have hne : Nonempty X.S := ⟨q⟩
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨A, hA, hAJ⟩ := exists_contDiff_extension_cyl hΦ (A := J.Jtilde) J.toCylJ.smooth
  have ha0 := contMDiffAt_of_smoothConvAt ha
  have hu0 := contMDiffAt_of_smoothConvAt hu
  obtain ⟨φ, hφ', hqφ, hφ0⟩ := p1so_exists_holChart X q
  have hφ : HolChart X.j φ := ⟨hφ'.smooth, hφ'.smooth_symm, hφ'.holo⟩
  have h0t : (0 : ℂ) ∈ φ.target := hφ0 ▸ φ.map_source hqφ
  have hq0 : φ.symm 0 = q := by rw [← hφ0, φ.left_inv hqφ]
  -- the differentials converge
  let T : (X.S → ℝ) → (X.S → Q) → E2 → Tgt N := fun a u v => ((tmapM (E := E) a u q v).1, dEmb E Φ (u q) (tmapM (E := E) a u q v).2)
  have hT : ∀ (a : X.S → ℝ) (u : X.S → Q), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a q → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u q → ∀ v, T a u v = fderiv ℝ (fun z => ((a (φ.symm z), Φ (u (φ.symm z))) : Tgt N)) 0 (dc φ q v) := fun a u h1 h2 v => by
    rw [fderiv_ambRead hφ hΦ h0t (by rwa [hq0]) (by rwa [hq0]), hq0, SmoothChart.dci_dc hφ.smoothChart hqφ]
  have hjet := pointJetConv_read (L := Φ) hΦ.contMDiff ha hu (K := φ.symm) (x := (0 : ℂ)) hq0 ((φ.open_target.eventually_mem h0t).mono fun z hz => hφ.smooth_symm z hz)
  have hpt : Tendsto (fun i : ι => (i, (0 : ℂ))) l (l ×ˢ 𝓝 0) := tendsto_id.prodMk tendsto_const_nhds
  have hd : Tendsto (fun i => fderiv ℝ (fun z => ((a i (φ.symm z), Φ (u i (φ.symm z))) : Tgt N)) 0) l (𝓝 (fderiv ℝ (fun z => ((a₀ (φ.symm z), Φ (u₀ (φ.symm z))) : Tgt N)) 0)) := by
    have h1 := (hjet.tendsto 1 le_top).comp hpt
    have h2 := (continuousMultilinearCurryFin1 ℝ ℂ (Tgt N)).continuous.tendsto (iteratedFDeriv ℝ 1 (fun z => ((a₀ (φ.symm z), Φ (u₀ (φ.symm z))) : Tgt N)) 0)
    have h3 := h2.comp h1
    have e : ∀ f : ℂ → Tgt N, continuousMultilinearCurryFin1 ℝ ℂ (Tgt N) (iteratedFDeriv ℝ 1 f 0) = fderiv ℝ f 0 := fun f => by
      ext1 w; simp
    simpa only [comp_def, e] using h3
  have hsm : ∀ᶠ i in l, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (a i) q ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (u i) q := h.mono fun i hi => ⟨hi.smooth_a, hi.smooth_u⟩
  have hTv : ∀ (v : ι → E2) (v₀ : E2), Tendsto v l (𝓝 v₀) → Tendsto (fun i => T (a i) (u i) (v i)) l (𝓝 (T a₀ u₀ v₀)) := fun v v₀ hv => by
    rw [hT a₀ u₀ ha0 hu0]
    refine (tendsto_clm_apply hd (((dc φ q).continuous.tendsto v₀).comp hv)).congr' ?_
    filter_upwards [hsm] with i hi using (hT _ _ hi.1 hi.2 _).symm
  have huq : Tendsto (fun i => u i q) l (𝓝 (u₀ q)) := hu.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨ha0, hu0, fun v => ?_⟩
  have h1 := hTv (fun i => (kk i).J q v) _ (tendsto_J hk q v)
  have h2 : Tendsto (fun i => A (Φ (u i q)) (T (a i) (u i) v)) l (𝓝 (A (Φ (u₀ q)) (T a₀ u₀ v))) :=
    tendsto_clm_apply ((hA.continuous.tendsto _).comp ((hΦ.contMDiff.continuous.tendsto _).comp huq)) (hTv (fun _ => v) v tendsto_const_nhds)
  have h3 := tendsto_nhds_unique (h1.congr' (h.mono fun i hi => ?_)) h2
  · have h4 : A (Φ (u₀ q)) (T a₀ u₀ v) = ((J.Jtilde (u₀ q) (tmapM (E := E) a₀ u₀ q v)).1, dEmb E Φ (u₀ q) (J.Jtilde (u₀ q) (tmapM (E := E) a₀ u₀ q v)).2) := hAJ _ _ _
    rw [h4] at h3
    obtain ⟨h9, h10⟩ := Prod.ext_iff.1 h3
    exact Prod.ext h9 (hΦ.injective_mfderiv _ h10)
  · change ((tmapM (E := E) (a i) (u i) q ((kk i).J q v)).1, dEmb E Φ (u i q) (tmapM (E := E) (a i) (u i) q ((kk i).J q v)).2) = _
    rw [hi.holo]; exact (hAJ _ _ _).symm

/-- **The limits of limit data of holomorphic maps are holomorphic off the special points**, [BEHWZ], 10.2.2. -/
theorem LimitData.cylHol {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D a u ν σ a₀ u₀) {p : D.X.S} (h1 : p ∉ nodalPts D.X) (h2 : p ∉ range D.X.marked) (hh : ∀ᶠ n in atTop, CylHol J.Jtilde (Y n).j (a n) (u n) (D.toY n p)) : CylHol J.Jtilde D.X.j a₀ u₀ p := by
  let X₀ : NodalSurface 0 := NodalSurface.keepMarks D.X ⟨Fin.elim0, fun i => i.elim0⟩
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have hWc : connectedComponent p ∈ 𝓝 p := isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine cylHol_of_smoothConvAt (X := X₀) (kk := D.k) (l := atTop) D.k_lim ?_ (h.conv_a p h1 h2) (h.conv_u p h1 h2)
  have hd : ∀ᶠ n in atTop, p ∈ D.𝒟.dom (D.c n) := (tendsto_id.prodMk (tendsto_const_nhds (x := p))).eventually (D.eventually_mem_dom h1)
  filter_upwards [hh, hd] with n h3 h4
  refine ((CylHol.toY D h4 h3).sub_const (σ n p)).congr ?_ .rfl
  filter_upwards [hWc] with q hq
  rw [(h.shift n).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent]

/-- **The same for maps which are holomorphic off the special points of `Y_n`**: then the limit is holomorphic off the special points of the limit surface. -/
theorem LimitData.cylHol_of_special {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D a u ν σ a₀ u₀) (hh : ∀ᶠ n in atTop, ∀ q ∉ (Y n).special, CylHol J.Jtilde (Y n).j (a n) (u n) q) {p : D.X.S} (hp : p ∉ D.X.special) : CylHol J.Jtilde D.X.j a₀ u₀ p := by
  have h1 : p ∉ nodalPts D.X := fun h => hp (Or.inr h)
  have hd : ∀ᶠ n in atTop, p ∈ D.𝒟.dom (D.c n) := (tendsto_id.prodMk (tendsto_const_nhds (x := p))).eventually (D.eventually_mem_dom h1)
  refine h.cylHol h1 (fun h => hp (Or.inl h)) ?_
  filter_upwards [hh, hd] with n h2 h3
  exact h2 _ (toY_notMem_special (P := D.presentation) h3 hp)

/-! ## 2. The value at a point -/

/-- **A map with the form of a constant map is holomorphic at the point**, [BEHWZ], 5.1: let `(a, u)` be holomorphic near `x` off `x`, and let it differ from `(a(x), u(x))` by a term which is bounded with three derivatives by `C e^{-μ s}`, `z = e^{-2π(s+it)}`.  Then it is smooth and holomorphic at `x`. -/
theorem cylHol_of_decaysOn (hΦ : IsProperEmbedding E Φ) {X : NodedSurface} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {a : X.S → ℝ} {u : X.S → Q} {S C μ : ℝ} (hμ : 0 < μ) (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y)
    (h : DecaysOn S C μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - (a x, Φ (u x))) : CylHol J.Jtilde X.j a u x := by
  have hπ := Real.pi_gt_three
  -- continuity at `x`
  have hG : Tendsto (fun y => ((a y, Φ (u y)) : Tgt N)) (𝓝[≠] x) (𝓝 (a x, Φ (u x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨S₁, h1⟩ := eventually_atTop.1 (((tendsto_exp_neg hμ C).eventually (gt_mem_nhds hε)).and (eventually_gt_atTop S))
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ φ.source ∧ ‖φ y‖ < Real.exp (-2 * Real.pi * S₁) := by
      refine (φ.open_source.eventually_mem hφ.1).and ((φ.continuousAt hφ.1).norm.eventually (gt_mem_nhds ?_))
      change ‖φ x‖ < _
      rw [hφ.2.1, norm_zero]; exact Real.exp_pos _
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyx
    have h3 : φ y ≠ 0 := fun h0 => hyx (φ.injOn hy.1 hφ.1 (h0.trans hφ.2.1.symm))
    obtain ⟨p, hp⟩ := exists_expPolar h3
    have h4 : S₁ < p.1 := by
      have h5 := hy.2
      rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at h5
      nlinarith
    obtain ⟨h6, h7⟩ := h1 p.1 h4.le
    have h8 := h.bound 0 (by norm_num) p h7 (fun h => h.elim)
    have h9 : X.polar φ p = y := by rw [NodedSurface.polar, hp, φ.left_inv hy.1]
    rw [norm_iteratedFDeriv_zero, h9] at h8
    rw [dist_eq_norm]; exact h8.trans_lt h6
  have hca : ContinuousAt a x := continuousAt_iff_punctured_nhds.2 ((continuous_fst.tendsto _).comp hG)
  have hcu : ContinuousAt u x := continuousAt_iff_punctured_nhds.2 (hΦ.isClosedEmbedding.isEmbedding.tendsto_nhds_iff.2 ((continuous_snd.tendsto _).comp hG))
  have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt a y ∧ ContinuousAt u y := by
    filter_upwards [eventually_nhdsWithin_iff.1 hh] with y hy
    by_cases h : y = x
    · subst h; exact ⟨hca, hcu⟩
    · exact ⟨(hy h).smooth_a.continuousAt, (hy h).smooth_u.continuousAt⟩
  -- the classes
  obtain ⟨d, hd, hdμ, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d < μ ∧ d < 2 * Real.pi := ⟨min (μ / 2) 1, lt_min (half_pos hμ) one_pos, (min_le_left _ _).trans_lt (half_lt_self hμ), (min_le_right _ _).trans_lt (by linarith)⟩
  have h1 := end_of_decay hd.le hdμ h
  have ha : X.IsClassNear (F := ℝ) 3 d a x := by
    refine isClassNear_of_endClass hd.le hφ (hcont.mono fun _ h => h.1) ?_
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact P1WiEnd.clm h1 (ContinuousLinearMap.fst ℝ ℝ (RN N))
  have hu : X.IsClassNear (F := E) 3 d u x := by
    refine isClassNear_of_endClass hd.le hφ (hcont.mono fun _ h => h.2) (end_of_coords hd.le fun ℓ => ?_)
    have hU : (chartAt E (u x)).source ∈ 𝓝 (u x) := (chartAt E (u x)).open_source.mem_nhds (mem_chart_source E (u x))
    obtain ⟨b, hb, hb1, -, hb0⟩ := exists_bump_mem' (E := E) hU
    let g : Q → ℝ := fun q => ℓ (extChartAt 𝓘(ℝ, E) (u x) q)
    have hg : ∀ q ∈ (chartAt E (u x)).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g q := fun q hq => ℓ.contDiff.contMDiff.contMDiffAt.comp q (contMDiffAt_extChartAt' hq)
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => b q * g q := fun q => by
      by_cases h2 : q ∈ tsupport b
      · exact hb.contMDiffAt.mul (hg q (hb0 h2))
      · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h2] with q' hq'
        rw [image_eq_zero_of_notMem_tsupport hq', zero_mul]
    obtain ⟨F, hF, hFg⟩ := SFT.exists_contDiff_extension hΦ hf
    have h2 : P1WiEnd 3 d fun p => Φ (u (X.polar φ p)) - (fun _ : ℝ => Φ (u x)) p.2 := P1WiEnd.clm h1 (ContinuousLinearMap.snd ℝ ℝ (RN N))
    have h3 := end_comp_sub (by norm_num) h2 contDiff_const (fun _ => rfl) hF
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hcu.eventually hb1)
    refine h3.congr (s₁ := s) fun p hp => ?_
    have h4 : b (u (X.polar φ p)) = 1 := (hs p hp).2
    rw [hFg, hFg, h4, hb1.self_of_nhds, one_mul, one_mul, map_sub]
  obtain ⟨h2, h3⟩ := contMDiffAt_of_classNear hd hd2 hh hca hcu ha hu
  exact cylHol_of_punctured hh h2 h3

open Classical in
/-- **The map with the values `c` on `Z`.** -/
def setVals {S T : Type} (Z : Set S) (c f : S → T) (x : S) : T := if x ∈ Z then c x else f x

theorem setVals_of_mem {S T : Type} {Z : Set S} (c f : S → T) {x : S} (h : x ∈ Z) : setVals Z c f x = c x := if_pos h

theorem setVals_of_notMem {S T : Type} {Z : Set S} (c f : S → T) {x : S} (h : x ∉ Z) : setVals Z c f x = f x := if_neg h

/-- A point of a surface is not isolated. -/
private theorem neBot_punctured {X : NodedSurface} (x : X.S) : NeBot (𝓝[≠] x) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h2 : Tendsto φ.symm (𝓝[≠] (φ x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt_symm (φ.map_source hφ.1)).tendsto
      rw [φ.left_inv hφ.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source hφ.1))] with w h1 h2 h3
      exact h1 ((φ.right_inv h2).symm.trans (congrArg φ h3))
  exact h2.neBot

/-- Near `x` a finite set contains at most `x`. -/
theorem eventually_notMem_finite {S : Type} [TopologicalSpace S] [T1Space S] {Z : Set S} (hZ : Z.Finite) (x : S) : ∀ᶠ y in 𝓝[≠] x, y ∉ Z := by
  have h1 : (Z \ {x})ᶜ ∈ 𝓝 x := (hZ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hyx hyZ using hy ⟨hyZ, hyx⟩

/-- **The values at finitely many points**: if `(a, u)` is holomorphic near `x ∈ Z` off `x` and has at `x` the form of the constant `(c x, q x)`, then the map with the values `c, q` on `Z` is holomorphic at `x`. -/
theorem cylHol_setVals (hΦ : IsProperEmbedding E Φ) {X : NodedSurface} {Z : Set X.S} (hZ : Z.Finite) {c : X.S → ℝ} {q : X.S → Q} {x : X.S} (hx : x ∈ Z) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {a : X.S → ℝ} {u : X.S → Q} {S C μ : ℝ} (hμ : 0 < μ)
    (hh : ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde X.j a u y) (h : DecaysOn S C μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - (c x, Φ (q x))) : CylHol J.Jtilde X.j (setVals Z c a) (setVals Z q u) x := by
  have hZ' := eventually_notMem_finite hZ x
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem hZ'
  refine cylHol_of_decaysOn hΦ hφ (S := max S s) (C := C) hμ ?_ ((h.mono_const (le_max_left S s) le_rfl).congr' fun p hp _ => ?_)
  · filter_upwards [hh, eventually_eventually_nhdsWithin.2 hZ', self_mem_nhdsWithin] with y h1 h2 h3
    rw [(isOpen_compl_singleton (x := x)).nhdsWithin_eq h3] at h2
    exact h1.congr (h2.mono fun z hz => setVals_of_notMem _ _ hz) (h2.mono fun z hz => setVals_of_notMem _ _ hz)
  · have h1 : X.polar φ p ∉ Z := (hs p ((le_max_right S s).trans hp.le)).2
    rw [setVals_of_notMem _ _ h1, setVals_of_notMem _ _ h1, setVals_of_mem _ _ hx, setVals_of_mem _ _ hx]

/-! ## 3. The marked points -/

section Marked

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y}

/-- **Convergence at a marked point** near which the maps are holomorphic: if `(a₁, u₁)` is equal to the limit near the point off the point, and is continuous there, then the maps converge to `(a₁, u₁)` at the point, with all derivatives. -/
theorem LimitData.smoothConvAt_marked [∀ n, BorelSpace (Y n).S] {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ : ℕ → D.X.S → ℝ} {a₀ a₁ : D.X.S → ℝ} {u₀ u₁ : D.X.S → Q} (h : LimitData (E := E) D a u ν σ a₀ u₀) {i : Fin M} {Λ : ℝ} {W : Set D.X.S}
    (hW : W ∈ 𝓝 (D.X.marked i)) (hh : HolSeqOn J D a u ν Λ W) (h1 : ∀ᶠ q in 𝓝[≠] D.X.marked i, a₁ q = a₀ q ∧ u₁ q = u₀ q) (ha : ContinuousAt a₁ (D.X.marked i)) (hu : ContinuousAt u₁ (D.X.marked i)) :
    SmoothConvAt E2 ℝ atTop (fun n p => a n (D.toY n p) - σ n p) a₁ (D.X.marked i) ∧ SmoothConvAt E2 E atTop (fun n p => u n (D.toY n p)) u₁ (D.X.marked i) := by
  have hne : NeBot (𝓝[≠] D.X.marked i) := neBot_punctured (X := NodedSurface.ofNodal D.X) (D.X.marked i)
  obtain ⟨χ, hχ⟩ := exists_attachDisk_marked D.𝒟 i
  have h2 : ∀ᶠ q in 𝓝[≠] D.X.marked i, q ∉ D.X.special := eventually_notMem_finite (finite_special D.X) _
  obtain ⟨b, w, e1, e2, e3⟩ := pointLimit J D a u ν σ a₀ u₀ (D.X.marked i) χ Λ W h.shift (GWMemoir.General.marked_not_mem_nodalPts i) hχ (h.necks.marked i χ hχ)
    (h2.mono fun q hq => ⟨h.conv_a q (fun h => hq (Or.inr h)) fun h => hq (Or.inl h), h.conv_u q (fun h => hq (Or.inr h)) fun h => hq (Or.inl h)⟩) hW hh
  have h3 : ∀ᶠ q in 𝓝[≠] D.X.marked i, a₁ q = b q ∧ u₁ q = w q := by
    filter_upwards [h1, self_mem_nhdsWithin] with q hq hqx using ⟨hq.1.trans (e1 q hqx).1.symm, hq.2.trans (e1 q hqx).2.symm⟩
  have h4 : a₁ (D.X.marked i) = b (D.X.marked i) := tendsto_nhds_unique_of_eventuallyEq (ha.mono_left nhdsWithin_le_nhds) (e2.cont.mono_left nhdsWithin_le_nhds) (h3.mono fun _ h => h.1)
  have h5 : u₁ (D.X.marked i) = w (D.X.marked i) := tendsto_nhds_unique_of_eventuallyEq (hu.mono_left nhdsWithin_le_nhds) (e3.cont.mono_left nhdsWithin_le_nhds) (h3.mono fun _ h => h.2)
  have h6 : ∀ᶠ q in 𝓝 (D.X.marked i), a₁ q = b q ∧ u₁ q = w q := by
    filter_upwards [eventually_nhdsWithin_iff.1 h3] with q hq
    by_cases hqx : q = D.X.marked i
    · rw [hqx]; exact ⟨h4, h5⟩
    · exact hq hqx
  exact ⟨e2.congr (Eventually.of_forall fun _ => rfl) (h6.mono fun _ h => h.1), e3.congr (Eventually.of_forall fun _ => rfl) (h6.mono fun _ h => h.2)⟩

/-! ## 4. All points at which the form is a constant map -/

/-- **The values of the limit**, [BEHWZ], 10.2.3: at the nodal points and the marked points of kind `none` the limit has values, the constants of the forms, and it is holomorphic there.  Off these points nothing is changed. -/
theorem exists_values (hΦ : IsProperEmbedding E Φ) {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ} {κ : nodalPts D.X → EndKind H} {c₀ m₀ ϑ₀ : nodalPts D.X → ℝ} {q₀ : nodalPts D.X → Q}
    {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q} (hN : NodeForms D B Φ σ a₀ u₀ rate κ c₀ m₀ ϑ₀ q₀) (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm) (hχ : MarkedDiscs D χ) (hr : 0 < rate none)
    (hh : ∀ p ∉ D.X.special, CylHol J.Jtilde D.X.j a₀ u₀ p) :
    ∃ (a₁ : D.X.S → ℝ) (u₁ : D.X.S → Q), (∀ p ∉ {p | (∃ y, κ y = none ∧ y.1 = p) ∨ ∃ i, κm i = none ∧ D.X.marked i = p}, a₁ p = a₀ p ∧ u₁ p = u₀ p) ∧
      (∀ y, κ y = none → a₁ y.1 = c₀ y ∧ u₁ y.1 = q₀ y ∧ CylHol J.Jtilde D.X.j a₁ u₁ y.1) ∧ ∀ i, κm i = none → a₁ (D.X.marked i) = cm i ∧ u₁ (D.X.marked i) = qm i ∧ CylHol J.Jtilde D.X.j a₁ u₁ (D.X.marked i) := by
  classical
  set Z : Set D.X.S := {p | (∃ y, κ y = none ∧ y.1 = p) ∨ ∃ i, κm i = none ∧ D.X.marked i = p} with hZ
  have hZs : Z ⊆ D.X.special := by
    rintro _ (⟨y, -, rfl⟩ | ⟨i, -, rfl⟩)
    exacts [Or.inr y.2, Or.inl ⟨i, rfl⟩]
  have hZf : Z.Finite := (finite_special D.X).subset hZs
  have hmn : ∀ i, D.X.marked i ∉ nodalPts D.X := fun i => GWMemoir.General.marked_not_mem_nodalPts i
  have hinj : Injective D.X.marked := D.X.marked.injective
  let pick : {T : Type} → (nodalPts D.X → T) → (Fin M → T) → (D.X.S → T) → D.X.S → T := fun f g d p => if h : p ∈ nodalPts D.X then f ⟨p, h⟩ else if h : ∃ i, D.X.marked i = p then g h.choose else d p
  have p1 : ∀ {T : Type} (f : nodalPts D.X → T) (g : Fin M → T) (d : D.X.S → T) (y : nodalPts D.X), pick f g d y.1 = f y := fun f g d y => dif_pos y.2
  have p2 : ∀ {T : Type} (f : nodalPts D.X → T) (g : Fin M → T) (d : D.X.S → T) (i : Fin M), pick f g d (D.X.marked i) = g i := fun f g d i => by
    have h : ∃ i', D.X.marked i' = D.X.marked i := ⟨i, rfl⟩
    exact (dif_neg (hmn i)).trans ((dif_pos h).trans (congrArg g (hinj h.choose_spec)))
  have hev : ∀ x, ∀ᶠ y in 𝓝[≠] x, CylHol J.Jtilde D.X.j a₀ u₀ y := fun x => (eventually_notMem_finite (finite_special D.X) x).mono fun y hy => hh y hy
  refine ⟨setVals Z (pick c₀ cm a₀) a₀, setVals Z (pick q₀ qm u₀) u₀, fun p hp => ⟨setVals_of_notMem _ _ hp, setVals_of_notMem _ _ hp⟩, fun y hy => ?_, fun i hi => ?_⟩
  · have hy' : y.1 ∈ Z := Or.inl ⟨y, hy, rfl⟩
    refine ⟨(setVals_of_mem _ _ hy').trans (p1 ..), (setVals_of_mem _ _ hy').trans (p1 ..), ?_⟩
    obtain ⟨S, C, c, m, q, hf⟩ := hN.form y
    have h1 := hf.lim
    rw [hy] at h1
    refine cylHol_setVals (S := S) (C := C) (X := NodedSurface.ofNodal D.X) hΦ hZf hy' (φ := D.𝒟.chart y) (D.𝒟.isHolChart y) hr (hev _) ?_
    rw [p1, p1]; exact h1
  · have hi' : D.X.marked i ∈ Z := Or.inr ⟨i, hi, rfl⟩
    refine ⟨(setVals_of_mem _ _ hi').trans (p2 ..), (setVals_of_mem _ _ hi').trans (p2 ..), ?_⟩
    obtain ⟨S, C, c, m, q, hf⟩ := hM.form i
    have h1 := hf.lim
    rw [hi] at h1
    refine cylHol_setVals (S := S) (C := C) (X := NodedSurface.ofNodal D.X) hΦ hZf hi' (φ := χ i) ⟨(hχ.disc i).mem, (hχ.disc i).zero, fun y hy => ⟨((hχ.disc i).hol.smooth y hy).mdifferentiableAt (by simp), (hχ.disc i).hol.holo y hy⟩⟩ hr (hev _) ?_
    rw [p2, p2]; exact h1

end Marked

end SFT.Compactness
