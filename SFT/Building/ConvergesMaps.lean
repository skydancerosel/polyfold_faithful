import SFT.Building.ConvergesElliptic
import SFT.Building.InteriorRegularity
import GWMemoir.General.BubbleTreeCentres
import GWMemoir.General.DomainFamilyNeckMap

/-!
# Holomorphic maps into `ℝ × Q` on surfaces with converging structures

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 (CHC2) and 10.2; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*,
Memoirs AMS 248, no. 1179, §2.2.

* `CylHol J k a u y`: near the point `y` of a surface with the almost complex structure `k` the map `(a, u)` is smooth, and at `y` it is `J̃`-holomorphic; `CylHol.comp`, `CylHol.isLocalCurve`.
* **`smoothConv_of_cylHol`**: if `k_i → k` and the `J̃`-holomorphic maps `(a_i, u_i)` converge uniformly near the points of a neighbourhood of `q` to a `J̃`-holomorphic map `(a, u)`, then they converge with all
  derivatives at `q`. One freezes the structures near `q` by diffeomorphisms which converge to the identity.
* `PointJetConv.of_cylHol`: the same for `(a_i, L ∘ u_i)` in a coordinate, for a smooth map `L` of `Q` to a vector space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {J : Q → ℝ × E →L[ℝ] ℝ × E}

/-! ## 1. Holomorphic maps on a surface -/

section Hol

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']

/-- The differential of `(a, u)`. -/
def tmapM (a : M → ℝ) (u : M → Q) (y : M) : E2 →L[ℝ] ℝ × E := ContinuousLinearMap.prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y : E2 →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E)

/-- **`(a, u)` is smooth near `y` and `J̃`-holomorphic at `y`**, for the structure `k` on the surface. -/
structure CylHol (J : Q → ℝ × E →L[ℝ] ℝ × E) (k : AlmostComplexStructure E2 M) (a : M → ℝ) (u : M → Q) (y : M) : Prop where
  smooth_a : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y
  smooth_u : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y
  holo : ∀ v : E2, tmapM (E := E) a u y (k.J y v) = J (u y) (tmapM (E := E) a u y v)

variable {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'} {a : M → ℝ} {u : M → Q}

/-- Composition with a holomorphic map of surfaces. -/
theorem CylHol.comp {f : M' → M} {y : M'} (h : CylHol J k a u (f y)) (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f y)
    (hh : ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2) (k'.J y v) = k.J (f y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2) v)) :
    CylHol J k' (fun y => a (f y)) (fun y => u (f y)) y := by
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y => a (f y)) y = _ := mfderiv_comp y (h.smooth_a.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => u (f y)) y = _ := mfderiv_comp y (h.smooth_u.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have e : ∀ v : E2, tmapM (E := E) (fun y => a (f y)) (fun y => u (f y)) y v = tmapM (E := E) a u (f y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2) v) := fun v => by
    rw [tmapM, h1, h2]; rfl
  exact ⟨h.smooth_a.comp y hf, h.smooth_u.comp y hf, fun v => by rw [e, e, hh]; exact h.holo _⟩

/-- The property is local. -/
theorem CylHol.congr {a' : M → ℝ} {u' : M → Q} {y : M} (h : CylHol J k a u y) (ha : a' =ᶠ[𝓝 y] a) (hu : u' =ᶠ[𝓝 y] u) : CylHol J k a' u' y := by
  have e : tmapM (E := E) a' u' y = tmapM (E := E) a u y := by
    rw [tmapM, tmapM, ha.mfderiv_eq, hu.mfderiv_eq]
  exact ⟨h.smooth_a.congr_of_eventuallyEq ha, h.smooth_u.congr_of_eventuallyEq hu, fun v => by rw [e, hu.self_of_nhds, h.holo]⟩

/-- A shift of `a`. -/
theorem CylHol.sub_const {y : M} (h : CylHol J k a u y) (s : ℝ) : CylHol J k (fun y => a y - s) u y := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y => a y - s) y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y) := by
    have h2 := (h.smooth_a.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x - s) (a y) (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (a y)).sub_const s).hasMFDerivAt
    exact (h3.comp y h2).congr_mfderiv (by ext v; rfl)
  have e : tmapM (E := E) (fun y => a y - s) u y = tmapM (E := E) a u y := by rw [tmapM, tmapM, h1.mfderiv]
  exact ⟨h.smooth_a.sub contMDiffAt_const, h.smooth_u, fun v => by rw [e, h.holo]⟩

/-- **The map in a coordinate of the surface and a chart of `Q`.** -/
theorem CylHol.isLocalCurve {φ : OpenPartialHomeomorph M ℂ} (hφ : HolChart k φ) {q₀ : Q} {O : Set ℂ} (hO : O ⊆ φ.target) (h : ∀ z ∈ O, CylHol J k a u (φ.symm z))
    (hq : ∀ z ∈ O, u (φ.symm z) ∈ (chartAt E q₀).source) :
    IsLocalCurve (fun w : ℝ × E => cylChart J q₀ w.2) O fun z => (a (φ.symm z), extChartAt 𝓘(ℝ, E) q₀ (u (φ.symm z))) := by
  have key : ∀ z ∈ O, ContDiffAt ℝ ∞ (fun z => (a (φ.symm z), extChartAt 𝓘(ℝ, E) q₀ (u (φ.symm z)))) z := fun z hz => by
    have h1 := hφ.smooth_symm z (hO hz)
    have h2 := (h z hz).smooth_a.comp z h1
    have h3 := ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (hq z hz)).comp (φ.symm z) (h z hz).smooth_u).comp z h1
    exact (contMDiffAt_iff_contDiffAt.1 h2).prodMk (contMDiffAt_iff_contDiffAt.1 h3)
  refine ⟨fun z hz => (key z hz).contDiffWithinAt, fun z hz => ?_⟩
  set y := φ.symm z with hy
  have hys : y ∈ φ.source := φ.map_target (hO hz)
  have hyz : φ y = z := φ.right_inv (hO hz)
  obtain ⟨T, hT⟩ : ∃ T : E2 →L[ℝ] E, T = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z (dci φ y) := by
    rw [dci, hyz]
    exact ((hφ.smooth_symm z (hO hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y T := hT ▸ ((h z hz).smooth_u.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) (u y) (coframeAt (E := E) q₀ (u y)) := by
    rw [← mfderiv_extChartAt_eq (hq z hz)]
    exact (mdifferentiableAt_extChartAt (hq z hz)).hasMFDerivAt
  have h4 : HasFDerivAt (fun z => extChartAt 𝓘(ℝ, E) q₀ (u (φ.symm z))) (((coframeAt (E := E) q₀ (u y)).comp T).comp (dci φ y)) z :=
    ((h3.comp y h2).comp z h1).hasFDerivAt
  have h5 : HasFDerivAt (fun z => a (φ.symm z)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y : E2 →L[ℝ] ℝ).comp (dci φ y)) z :=
    (((h z hz).smooth_a.mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1).hasFDerivAt
  have h6 : ∀ v, fderiv ℝ (fun z => (a (φ.symm z), extChartAt 𝓘(ℝ, E) q₀ (u (φ.symm z)))) z v = chartRd q₀ (u y) (tmapM (E := E) a u y (dci φ y v)) := fun v => by
    rw [(h5.prodMk h4).fderiv, tmapM, ← hT, chartRd, idProd_apply]; rfl
  have h7 : dci φ y Complex.I = k.J y (dci φ y 1) := by
    have := hφ.dci_I hys (w := 1)
    rwa [mul_one] at this
  rw [h6, h6, h7, (h z hz).holo]
  exact (cylChart_chartRd (hq z hz) _).symm

end Hol

/-! ## 2. Convergence -/

variable {X : NodalSurface 0} {ι : Type} {l : Filter ι} {kk : ι → AlmostComplexStructure E2 X.S} {a : ι → X.S → ℝ} {u : ι → X.S → Q} {a₀ : X.S → ℝ} {u₀ : X.S → Q} {q : X.S}

/-- **Holomorphic maps which converge uniformly converge with all derivatives**, for structures `k_i → k` on the surface. -/
theorem smoothConv_of_cylHol (hJs : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) (hk : Tendsto kk l (𝓝 X.j)) (h : ∀ᶠ p in l ×ˢ 𝓝 q, CylHol J (kk p.1) (a p.1) (u p.1) p.2)
    (h₀ : ∀ᶠ y in 𝓝 q, CylHol J X.j a₀ u₀ y) (ha : ∀ᶠ y in 𝓝 q, Tendsto (fun p : ι × X.S => a p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (a₀ y)))
    (hu : ∀ᶠ y in 𝓝 q, Tendsto (fun p : ι × X.S => u p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (u₀ y))) : SmoothConvAt E2 ℝ l a a₀ q ∧ SmoothConvAt E2 E l u u₀ q := by
  obtain ⟨φ, hφ', hqφ, hφ0⟩ := p1so_exists_holChart X q
  have hφ : HolChart X.j φ := ⟨hφ'.smooth, hφ'.smooth_symm, hφ'.holo⟩
  have h0t : (0 : ℂ) ∈ φ.target := hφ0 ▸ φ.map_source hqφ
  have hq0 : φ.symm 0 = q := by rw [← hφ0, φ.left_inv hqφ]
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds h0t)
  obtain ⟨f, k', -, hf, hfh, -, hk'⟩ := exists_freeze_point hk hφ hr hrt
  have hsy : Tendsto φ.symm (𝓝 0) (𝓝 q) := by
    have := (φ.continuousAt_symm h0t).tendsto; rwa [hq0] at this
  have hsy' : Tendsto (fun p : ι × ℂ => (p.1, φ.symm p.2)) (l ×ˢ 𝓝 0) (l ×ˢ 𝓝 q) := tendsto_id.prodMap hsy
  have hfl : ∀ y, Tendsto (fun p : ι × X.S => (p.1, f p.1 p.2)) (l ×ˢ 𝓝 y) (l ×ˢ 𝓝 y) := fun y => tendsto_fst.prodMk (hf y).tendsto
  -- the maps with respect to the frozen structures
  let F : ι → ℂ → ℝ × E := fun n z => (a n (f n (φ.symm z)), extChartAt 𝓘(ℝ, E) (u₀ q) (u n (f n (φ.symm z))))
  let G : ℂ → ℝ × E := fun z => (a₀ (φ.symm z), extChartAt 𝓘(ℝ, E) (u₀ q) (u₀ (φ.symm z)))
  have hsrc : (chartAt E (u₀ q)).source ∈ 𝓝 (u₀ q) := (chartAt E (u₀ q)).open_source.mem_nhds (mem_chart_source E _)
  have hu0 : ContinuousAt u₀ q := h₀.self_of_nhds.smooth_u.continuousAt
  have hF1 : ∀ᶠ p in l ×ˢ 𝓝 (0 : ℂ), CylHol J (kk p.1) (a p.1) (u p.1) (f p.1 (φ.symm p.2)) ∧ u p.1 (f p.1 (φ.symm p.2)) ∈ (chartAt E (u₀ q)).source :=
    (((hfl q).comp hsy').eventually h).and (((hu.self_of_nhds.comp (hfl q)).comp hsy').eventually hsrc)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hF1
  have hlim : ∀ᶠ z in 𝓝 (0 : ℂ), CylHol J X.j a₀ u₀ (φ.symm z) ∧ u₀ (φ.symm z) ∈ (chartAt E (u₀ q)).source ∧
      Tendsto (fun p : ι × X.S => a p.1 p.2) (l ×ˢ 𝓝 (φ.symm z)) (𝓝 (a₀ (φ.symm z))) ∧ Tendsto (fun p : ι × X.S => u p.1 p.2) (l ×ˢ 𝓝 (φ.symm z)) (𝓝 (u₀ (φ.symm z))) :=
    hsy.eventually (h₀.and ((hu0.eventually hsrc).and (ha.and hu)))
  obtain ⟨R, hR, hRB⟩ := Metric.nhds_basis_ball.eventually_iff.1 (hB.and (hlim.and ((φ.open_target.eventually_mem h0t).and (ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity)))))
  have hj1 : PointJetConv ⊤ l F G 0 := by
    refine pointJetConv_of_local (Jc := fun w : ℝ × E => cylChart J (u₀ q) w.2) (W := univ ×ˢ (extChartAt 𝓘(ℝ, E) (u₀ q)).target) ((hJs (u₀ q)).comp contDiffOn_snd fun w hw => hw.2)
      (isOpen_univ.prod (isOpen_extChartAt_target _)) (fun w hw v => cylChart_sq hJ2 hw.2 v) hR ?_ ?_ ?_ fun z hz => ?_
    · filter_upwards [hA, hk'] with n hn hn'
      -- a coordinate for the structure `k'_n`
      have hO : IsOpen (φ.symm '' ball (0 : ℂ) R) := φ.symm.isOpen_image_of_subset_source isOpen_ball fun z hz => (hRB hz).2.2.1
      let φ' := φ.restrOpen _ hO
      have hs : ∀ y, y ∈ φ'.source ↔ y ∈ φ.source ∧ y ∈ φ.symm '' ball (0 : ℂ) R := fun y => by rw [OpenPartialHomeomorph.restrOpen_source]; rfl
      have hφ1 : HolChart (k' n) φ' := by
        refine ⟨fun y hy => hφ.smooth y ((hs y).1 hy).1, fun z hz => hφ.smooth_symm z hz.1, fun y hy v => ?_⟩
        obtain ⟨hy1, z, hz, rfl⟩ := (hs y).1 hy
        have e : (k' n).J (φ.symm z) = X.j.J (φ.symm z) := hn' z (hRB hz).2.2.2
        refine Eq.trans ?_ (hφ.holo _ hy1 v)
        exact congrArg (fun T : E2 →L[ℝ] E2 => X.areaMD φ (φ.symm z) (T v)) e
      have ht : ball (0 : ℂ) R ⊆ φ'.target := fun z hz => ⟨(hRB hz).2.2.1, mem_image_of_mem _ hz⟩
      exact CylHol.isLocalCurve hφ1 (a := fun y => a n (f n y)) (u := fun y => u n (f n y)) ht
        (fun z hz => (hAB hn (hRB hz).1).1.comp ((f n).contMDiff _) fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (hfh n (φ.symm z))) fun z hz => (hAB hn (hRB hz).1).2
    · exact CylHol.isLocalCurve hφ (fun z hz => (hRB hz).2.2.1) (fun z hz => (hRB hz).2.1.1) fun z hz => (hRB hz).2.1.2.1
    · refine ⟨mem_univ _, ?_⟩
      change extChartAt 𝓘(ℝ, E) (u₀ q) (u₀ (φ.symm 0)) ∈ _
      rw [hq0]; exact mem_extChartAt_target _
    · obtain ⟨-, ⟨-, b2, b3, b4⟩, b5, -⟩ := hRB hz
      have c1 : Tendsto (fun p : ι × ℂ => (p.1, f p.1 (φ.symm p.2))) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (φ.symm z)) := (hfl _).comp (tendsto_id.prodMap (φ.continuousAt_symm b5).tendsto)
      exact (b3.comp c1).prodMk_nhds ((continuousAt_extChartAt' (by rwa [extChartAt_source])).tendsto.comp (b4.comp c1))
  -- back to the given structures
  have hJ1 : PointJetConv ⊤ l (fun n z => a n (f n (φ.symm z))) (fun z => a₀ (φ.symm z)) (φ q) := by
    rw [hφ0]; exact hj1.smooth_comp (g₂ := Prod.fst) (Eventually.of_forall fun _ => contDiffAt_fst)
  have hJ2 : PointJetConv ⊤ l (fun n z => chartAt E (u₀ q) (u n (f n (φ.symm z)))) (fun z => chartAt E (u₀ q) (u₀ (φ.symm z))) (φ q) := by
    rw [hφ0]
    exact (hj1.smooth_comp (g₂ := Prod.snd) (Eventually.of_forall fun _ => contDiffAt_snd)).congr (Eventually.of_forall fun _ => by simp [F]) (Eventually.of_forall fun _ => by simp [G])
  have hS1 : SmoothConvAt E2 ℝ l (fun n y => a n (f n y)) a₀ q := by
    refine smoothConvAt_of_read φ (OpenPartialHomeomorph.refl ℝ) hqφ (mem_univ _) hφ.smooth (fun _ _ => contMDiffAt_id) h₀.self_of_nhds.smooth_a.continuousAt (Eventually.of_forall fun _ => mem_univ _) hJ1
  have hS2 : SmoothConvAt E2 E l (fun n y => u n (f n y)) u₀ q :=
    smoothConvAt_of_read φ (chartAt E (u₀ q)) hqφ (mem_chart_source E _) hφ.smooth
      (fun x hx => (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := u₀ q)).contMDiffAt ((chartAt E (u₀ q)).open_target.mem_nhds hx)) hu0
      ((hu.self_of_nhds.comp (hfl q)).eventually hsrc) hJ2
  have hid := smoothConvAt_symm_id hf q
  exact ⟨(hS1.comp (g := fun y => y) hid).congr (Eventually.of_forall fun p => by rw [(f p.1).apply_symm_apply]) (Eventually.of_forall fun _ => rfl),
    (hS2.comp (g := fun y => y) hid).congr (Eventually.of_forall fun p => by rw [(f p.1).apply_symm_apply]) (Eventually.of_forall fun _ => rfl)⟩

/-- **Convergence of `(a_i, L ∘ u_i)` in a coordinate**, with all derivatives. -/
theorem pointJetConv_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Q → V} (hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ L) (h1 : SmoothConvAt E2 ℝ l a a₀ q) (h2 : SmoothConvAt E2 E l u u₀ q)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : F → X.S} {x : F} (hx : K x = q) (hK : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E2) ∞ K y) :
    PointJetConv ⊤ l (fun n x => (a n (K x), L (u n (K x)))) (fun x => (a₀ (K x), L (u₀ (K x)))) x := by
  subst hx
  have hc : SmoothConvAt F E2 l (fun _ => K) K x := smoothConvAt_const hK
  exact (smoothConvAt_iff_pointJetConv.1 (h1.comp hc)).prodMk
    (smoothConvAt_iff_pointJetConv.1 (SmoothConvAt.comp (f₂ := fun _ => L) (g₂ := L) (smoothConvAt_const (Eventually.of_forall fun q => hL q)) (h2.comp hc)))

end SFT
