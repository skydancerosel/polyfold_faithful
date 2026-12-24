import GWMemoir.General.BubbleTreeSphere
import GWMemoir.P1Kt1
import GWMemoir.P1Sol7
import SFT.Building.ClassCongr
import SFT.Building.Area
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Disjoint unions of spheres, and maps in the cylinder coordinates

Material for examples of buildings (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lectures 3.1 and 3.2).

* `spheres I`: the disjoint union of the spheres `{i} × S²`, `i ∈ I` finite, without nodes; `liftChart`: the holomorphic charts;
  `polar_zeta`, `polar_eta`: positive polar coordinates at the points `0` and `∞`.
* `cyl : ℂ → ℝ × ℝ`, a pair with `e^{-2π(s+it)} = z`; `exists_local_cyl`: it is smooth up to integers;
  **`contMDiffAt_cyl`**: `G(cyl(f))` is smooth if `G` is smooth and periodic and `f` is smooth and not zero.
* **`isHlocNear_of_contMDiffAt`**: smooth maps are of class `H^k_loc`.
* **`pullOm_line`**: `u*ω = 0` where `u` factors through a line.
* **`cylHomeo : ℝ × S¹ ≃ₜ ℂ ∖ {0}`**, `(s, t) ↦ e^{-2π(s+it)}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Disjoint unions of spheres -/

/-- The sphere without marked and nodal points. -/
def sph : NodalSurface 0 where
  S := S2
  j := jStd
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- The disjoint union of the spheres `{i} × S²`. -/
def spheres (I : Type) [Finite I] : NodedSurface := NodedSurface.sigma fun _ : I => sph

section Spheres

variable {I : Type} [Finite I]

/-- The point `p` of the sphere `i`. -/
def sp (i : I) (p : S2) : (spheres I).S := ⟨i, p⟩

theorem sp_surj (x : (spheres I).S) : ∃ i p, x = sp i p := ⟨x.1, x.2, rfl⟩

theorem sp_inj {i j : I} {p q : S2} : sp i p = sp j q ↔ i = j ∧ p = q := by
  constructor
  · intro h
    obtain rfl : i = j := congrArg Sigma.fst h
    exact ⟨rfl, sigma_mk_injective (β := fun _ : I => S2) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem isOpenEmbedding_sp (i : I) : IsOpenEmbedding (sp i : S2 → (spheres I).S) :=
  IsOpenEmbedding.sigmaMk (σ := fun _ : I => S2) (i := i)

theorem nodes_spheres : (spheres I).nodes = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨c, q, hq, rfl⟩
  exact hq

theorem nodalPts_spheres : (spheres I).nodalPts = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨p, hp, -⟩
  rw [nodes_spheres] at hp
  exact hp

theorem component_sp (i : I) (p : S2) : connectedComponent (sp i p) = range (sp i) := by
  refine (connectedComponent_sigma (M := fun _ : I => S2) i p).trans ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ]; rfl

/-- The component `{i} × S²`. -/
def compHomeo (i : I) (p : S2) : S2 ≃ₜ connectedComponent (sp i p) :=
  (isOpenEmbedding_sp i).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (component_sp i p).symm)

theorem simplyConnected_component (i : I) (p : S2) : SimplyConnectedSpace (connectedComponent (sp i p)) := by
  have := p1so_simplyConnected
  exact (compHomeo i p).symm.toHomotopyEquiv.simplyConnectedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

theorem contMDiffAt_sp_iff {f : (spheres I).S → Q} {i : I} {p : S2} {m : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) m f (sp i p) ↔ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) m (fun q => f (sp i q)) p :=
  contMDiffAt_sigma_iff (M := fun _ : I => S2)

/-- A chart of the sphere `i`. -/
def liftChart (i : I) (φ : OpenPartialHomeomorph S2 ℂ) : OpenPartialHomeomorph (spheres I).S ℂ :=
  φ.lift_openEmbedding (isOpenEmbedding_sp i)

theorem liftChart_sp (i : I) (φ : OpenPartialHomeomorph S2 ℂ) (p : S2) : liftChart i φ (sp i p) = φ p :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem liftChart_symm (i : I) (φ : OpenPartialHomeomorph S2 ℂ) (z : ℂ) : (liftChart i φ).symm z = sp i (φ.symm z) := by
  rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_symm]; rfl

theorem liftChart_target (i : I) (φ : OpenPartialHomeomorph S2 ℂ) : (liftChart i φ).target = φ.target :=
  OpenPartialHomeomorph.lift_openEmbedding_target _ _

/-- The derivative of a map on the sphere `i`. -/
theorem mfderiv_sp {f : (spheres I).S → Q} {g : S2 → Q} {i : I} (h : ∀ p, f (sp i p) = g p) (q : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f (sp i q) : E2 →L[ℝ] E) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) g q := by
  obtain rfl : g = fun p => f (sp i p) := funext fun p => (h p).symm
  exact mfderiv_sigma (M := fun _ : I => S2) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E)) f i q

theorem liftChart_isHolChart (i : I) {φ : OpenPartialHomeomorph S2 ℂ} (h : HolChart jStd φ) {p : S2} (hp : p ∈ φ.source)
    (h0 : φ p = 0) : (spheres I).IsHolChart (liftChart i φ) (sp i p) := by
  refine ⟨?_, (liftChart_sp i φ p).trans h0, ?_⟩
  · rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]; exact ⟨p, hp, rfl⟩
  · intro y hy
    rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    have h1 : (fun p => liftChart i φ (sp i p)) = φ := funext fun p => liftChart_sp i φ p
    have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (liftChart i φ) (sp i q) : E2 →L[ℝ] ℂ) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ q := by
      exact mfderiv_sp (f := liftChart i φ) (fun p => liftChart_sp i φ p) q
    refine ⟨?_, fun v => ?_⟩
    · refine (mdifferentiableAt_sigma_iff (M := fun _ : I => S2) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, ℂ))).2 ?_
      exact (congrArg (fun f : S2 → ℂ => MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f q) h1).mpr
        ((h.smooth q hq).mdifferentiableAt (by simp))
    · exact (congrArg (fun T : E2 →L[ℝ] ℂ => T (jStd.J q v)) h2).trans
        ((h.holo q hq v).trans (congrArg (fun T : E2 →L[ℝ] ℂ => Complex.I * T v) h2).symm)

theorem isPolar_zeta (i : I) (s : ℝ) : (spheres I).IsPolar (liftChart i zetaS) s (sp i zeroS) :=
  ⟨liftChart_isHolChart i holChart_zetaS zeroS_mem_zetaS zetaS_zeroS, fun p _ => by rw [liftChart_target]; exact mem_univ _⟩

theorem isPolar_eta (i : I) (s : ℝ) : (spheres I).IsPolar (liftChart i etaS) s (sp i inftyS) :=
  ⟨liftChart_isHolChart i holChart_etaS inftyS_mem_etaS etaS_inftyS, fun p _ => by rw [liftChart_target]; exact mem_univ _⟩

theorem polar_zeta (i : I) (p : ℝ × ℝ) : (spheres I).polar (liftChart i zetaS) p = sp i (zetaS.symm (expPolar p)) :=
  liftChart_symm _ _ _

theorem eta_symm {z : ℂ} (hz : z ≠ 0) : etaS.symm z = zetaS.symm z⁻¹ := by
  have h1 : etaS.symm z ∈ etaS.source := etaS.map_target (mem_univ _)
  have h2 : etaS.symm z ∈ zetaS.source := mem_zetaS_source.2 fun h => hz (by
    rw [← etaS_symm_apply z, h, etaS_inftyS])
  have h3 := stereo_mul h2 h1
  rw [etaS_symm_apply] at h3
  rw [← eq_inv_of_mul_eq_one_left h3, zetaS.left_inv h2]

theorem expPolar_neg (p : ℝ × ℝ) : expPolar (-p) = (expPolar p)⁻¹ := by
  rw [expPolar, expPolar, ← Complex.exp_neg]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem polar_eta (i : I) (p : ℝ × ℝ) : (spheres I).polar (liftChart i etaS) p = sp i (zetaS.symm (expPolar (-p))) := by
  rw [expPolar_neg, ← eta_symm (expPolar_ne_zero p)]
  exact liftChart_symm _ _ _

end Spheres

/-! ## 2. The cylinder coordinates -/

/-- A pair `(s, t)` with `e^{-2π(s+it)} = z`, for `z ≠ 0`. -/
def cyl (z : ℂ) : ℝ × ℝ := (-(Complex.log z).re / (2 * Real.pi), -(Complex.log z).im / (2 * Real.pi))

theorem expPolar_log (w : ℂ) : expPolar (-w.re / (2 * Real.pi), -w.im / (2 * Real.pi)) = Complex.exp w := by
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [expPolar]
  congr 1
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast
  field_simp
  ring

theorem expPolar_cyl {z : ℂ} (hz : z ≠ 0) : expPolar (cyl z) = z := by
  rw [cyl, expPolar_log, Complex.exp_log hz]

theorem per_cyl {V : Type*} {G : ℝ × ℝ → V} (hG : ∀ s t, G (s, t + 1) = G (s, t)) (p : ℝ × ℝ) :
    G (cyl (expPolar p)) = G p := by
  obtain ⟨h1, n, h2⟩ := expPolar_injOn (expPolar_cyl (expPolar_ne_zero p))
  have h3 : cyl (expPolar p) = (p.1, p.2 + n) := Prod.ext h1 h2
  have h4 : Function.Periodic (fun t => G (p.1, t)) 1 := fun t => hG p.1 t
  rw [h3]
  simpa only [mul_one] using h4.int_mul n p.2

theorem cyl_expPolar_fst (p : ℝ × ℝ) : (cyl (expPolar p)).1 = p.1 := per_cyl (G := Prod.fst) (fun _ _ => rfl) p

/-- Near `z₀ ≠ 0` there is a smooth function `c` with `e^{-2π c} = z`. -/
theorem exists_local_cyl {z₀ : ℂ} (hz : z₀ ≠ 0) : ∃ c : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ c z₀ ∧ ∀ᶠ z in 𝓝 z₀, expPolar (c z) = z := by
  let L : ℂ → ℂ := fun z => Complex.log (z / z₀) + Complex.log z₀
  have h1 : ContDiffAt ℝ ∞ L z₀ := by
    have h2 : ContDiffAt ℂ ∞ Complex.log (z₀ / z₀) := by
      rw [div_self hz]; exact Complex.contDiffAt_log Complex.one_mem_slitPlane
    exact (ContDiffAt.comp (f := fun z : ℂ => z / z₀) z₀ h2 (contDiffAt_id.div_const z₀)).restrict_scalars ℝ |>.add
      contDiffAt_const
  refine ⟨fun z => (-(L z).re / (2 * Real.pi), -(L z).im / (2 * Real.pi)), ?_, ?_⟩
  · exact ((Complex.reCLM.contDiff.contDiffAt.comp z₀ h1).neg.div_const _).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp z₀ h1).neg.div_const _)
  · filter_upwards [isOpen_ne.mem_nhds hz] with z hz'
    rw [expPolar_log, Complex.exp_add, Complex.exp_log (div_ne_zero hz' hz), Complex.exp_log hz, div_mul_cancel₀ _ hz]

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- The local form: `G ∘ cyl = G ∘ c` with `c` smooth. -/
theorem exists_local_cyl_eq {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {f : S → ℂ} {x : S}
    (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ f x) (h0 : f x ≠ 0) :
    ∃ c : S → ℝ × ℝ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ c x ∧
      ∀ {V : Type} (G : ℝ × ℝ → V), (∀ s t, G (s, t + 1) = G (s, t)) → ∀ᶠ y in 𝓝 x, G (cyl (f y)) = G (c y) := by
  obtain ⟨c, hc, he⟩ := exists_local_cyl h0
  refine ⟨c ∘ f, hc.contMDiffAt.comp x hf, fun {V} G hG => ?_⟩
  filter_upwards [hf.continuousAt.eventually he] with y hy
  rw [comp_apply, ← per_cyl hG (c (f y)), hy]

/-- **Smooth periodic functions on the cylinder give smooth maps on `ℂ ∖ {0}`.** -/
theorem contMDiffAt_cyl {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {f : S → ℂ} {x : S}
    (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ f x) (h0 : f x ≠ 0) {G : ℝ × ℝ → Q}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ G) (hper : ∀ s t, G (s, t + 1) = G (s, t)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => G (cyl (f y))) x := by
  obtain ⟨c, hc, he⟩ := exists_local_cyl_eq hf h0
  exact ((hG _).comp x hc).congr_of_eventuallyEq (he G hper)

/-- **`u*ω = 0` if `u` factors through a line.** -/
theorem pullOm_line {om : Form E Q 2} {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {θ : S → ℝ} {γ : ℝ → Q} {x : S}
    (hθ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) θ x) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (θ x)) {u : S → Q}
    (hu : u =ᶠ[𝓝 x] fun y => γ (θ y)) : pullOm om u x = 0 := by
  rw [pullOm_congr hu]
  have key : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E2 →L[ℝ] E) (S : E2 →L[ℝ] ℝ) (R : ℝ →L[ℝ] E), (∀ a, B a a = 0) → T = R.comp S →
      B.bilinearComp T T = 0 := by
    rintro B T S R hB rfl
    ext a b
    have h : ∀ r : ℝ, R r = r • R 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
    rw [h (S _), h (S _)]
    simp [hB]
  exact key _ _ _ _ (fun a => twoL_self _ _) (mfderiv_comp x hγ hθ)

/-- `u*ω = 0` for `u = γ(cyl(f)₂)`. -/
theorem pullOm_cyl {om : Form E Q 2} {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {f : S → ℂ} {x : S}
    (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ f x) (h0 : f x ≠ 0) {g : ℝ → Q}
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g) (hper : ∀ t, g (t + 1) = g t) :
    pullOm om (fun y => g (cyl (f y)).2) x = 0 := by
  obtain ⟨c, hc, he⟩ := exists_local_cyl_eq hf h0
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y => (c y).2) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.contMDiffAt.comp x hc
  exact pullOm_line (hs.mdifferentiableAt (by simp)) (hg.mdifferentiable (by simp) _) (he (fun p => g p.2) fun s t => hper t)

/-- **Smooth maps are of class `H^k_loc`.** -/
theorem isHlocNear_of_contMDiffAt [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {k : ℕ} (hk : 3 ≤ k) {u : X.S → Q} {x : X.S}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u y) : X.IsHlocNear (F := E) k u x := by
  have hne : Nonempty X.S := ⟨x⟩
  refine NodedSurface.isHlocNear_of_sobInvHloc h.self_of_nhds.continuousAt ?_
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) y := by
    filter_upwards [h, h.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u x)).mem_nhds
      (mem_extChartAt_source (u x)))] with y hy hy'
    exact (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp y hy
  obtain ⟨O, hO, hOo, hx⟩ := eventually_nhds_iff.1 h1
  exact p1kt_sobInvHloc_of_smooth (X := X.conn) hk hOo hx hO

end Smooth

/-! ## 3. The cylinder and the punctured plane -/

/-- `(s, t) ↦ e^{-2π(s+it)}` on `ℝ × S¹`. -/
def cylMap (p : ℝ × S¹) : ℂ := (Real.exp (-2 * Real.pi * p.1) : ℂ) * (AddCircle.toCircle (-p.2) : ℂ)

theorem cylMap_coe (s t : ℝ) : cylMap (s, (t : S¹)) = expPolar (s, t) := by
  rw [cylMap, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem norm_cylMap (p : ℝ × S¹) : ‖cylMap p‖ = Real.exp (-2 * Real.pi * p.1) := by
  rw [cylMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem cylMap_ne_zero (p : ℝ × S¹) : cylMap p ≠ 0 := by
  rw [← norm_pos_iff, norm_cylMap]; exact Real.exp_pos _

theorem continuous_cylMap : Continuous cylMap := by
  have h1 : Continuous (AddCircle.toCircle : S¹ → Circle) :=
    (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).continuous.congr fun x => AddCircle.homeomorphCircle_apply _ x
  unfold cylMap
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_subtype_val.comp (h1.comp (continuous_snd.neg)))

/-- The direction of a complex number. -/
def dirC (w : {w : ℂ // w ≠ 0}) : Circle :=
  ⟨w.1 / ‖w.1‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 w.2)]⟩

theorem continuous_dirC : Continuous dirC :=
  Continuous.subtype_mk (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun w =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)) _

/-- **The cylinder and the punctured plane.** -/
def cylHomeo : ℝ × S¹ ≃ₜ {w : ℂ // w ≠ 0} where
  toFun p := ⟨cylMap p, cylMap_ne_zero p⟩
  invFun w := (-Real.log ‖w.1‖ / (2 * Real.pi), -(AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm (dirC w))
  left_inv := by
    rintro ⟨s, t⟩
    have h2 : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    refine Prod.ext ?_ ?_
    · change -Real.log ‖cylMap (s, t)‖ / (2 * Real.pi) = s
      rw [norm_cylMap, Real.log_exp]; field_simp
    · change -(AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm (dirC ⟨cylMap (s, t), _⟩) = t
      rw [neg_eq_iff_eq_neg, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
      refine Circle.ext ?_
      change cylMap (s, t) / (‖cylMap (s, t)‖ : ℂ) = _
      rw [norm_cylMap, cylMap, mul_comm, mul_div_assoc, div_self, mul_one]
      exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  right_inv := by
    intro w
    have h2 : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    have hw : (‖w.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)
    refine Subtype.ext ?_
    change cylMap (-Real.log ‖w.1‖ / (2 * Real.pi), -(AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm (dirC w)) = w.1
    rw [cylMap, neg_neg, ← AddCircle.homeomorphCircle_apply (one_ne_zero (α := ℝ)), Homeomorph.apply_symm_apply]
    have h3 : -2 * Real.pi * (-Real.log ‖w.1‖ / (2 * Real.pi)) = Real.log ‖w.1‖ := by field_simp
    simp only [h3]
    rw [Real.exp_log (norm_pos_iff.2 w.2)]
    change (‖w.1‖ : ℂ) * (w.1 / ‖w.1‖) = w.1
    rw [mul_div_cancel₀ _ hw]
  continuous_toFun := continuous_cylMap.subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_subtype_val.norm.log fun w => norm_ne_zero_iff.2 w.2).neg).div_const _
    · exact ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous.comp continuous_dirC).neg

end SFT
