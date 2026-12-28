import SFT.Building.IndexBundleTerm
import SFT.Building.EndSpacesExample
import SFT.Examples.PantsPlane

/-!
# The linearized Cauchy–Riemann operator on the pair of pants

On the sphere with the punctures `0, 1, ∞` let `dζ = (1/2π)(1/z + 1/(z - 1)) dz`, `ζ = a + it`. The equation for sections of the hyperplane field of a hyperbolic mapping torus along a map which covers `ζ`
is in the global frame `w = e^{-μt} U + i e^{μt} S` the equation `∂̄w + A w = 0` with `A(w)(v) = (μ/2) i \bar w \overline{dζ(v)}`; compare Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), §3.2, and the index formula of Eliashberg–Givental–Hofer, Proposition 1.7.1.

* `Pants.dom`, `Pants.sys d`: the sphere with the three punctures and the weights `d m x`; `Pants.pt z`: the point with the coordinate `z`.
* `Pants.term μ`: the term `A`; **`isZeroOrder_term`**.
* `Pants.ends`, `Pants.loops`, **`hasLoops_term`**, **`adm_loops`**: the asymptotic operators `-i∂_t - S`, `S w = c μ i \bar w`, `c = -1, -1, 2`; every weight below `μ` is admissible.
* **`czE_loops`**: their Conley–Zehnder index is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Pants

open EndSystem EndSystem.EndBundle Fredholm

/-! ## 1. The surface -/

/-- The sphere. -/
abbrev dom : NodedSurface := spheres Unit

/-- The coordinate `z`. -/
def Zc : OpenPartialHomeomorph dom.S ℂ := liftChart () zetaS

/-- The coordinate `1/z`. -/
def Ec : OpenPartialHomeomorph dom.S ℂ := liftChart () etaS

/-- The point with the coordinate `z`. -/
def pt (z : ℂ) : dom.S := sp () (zetaS.symm z)

/-- The point `∞`. -/
def inft : dom.S := sp () inftyS

lemma Zc_symm (z : ℂ) : Zc.symm z = pt z := liftChart_symm _ _ _
lemma Ec_symm (z : ℂ) : Ec.symm z = sp () (etaS.symm z) := liftChart_symm _ _ _
lemma Zc_pt (z : ℂ) : Zc (pt z) = z := (liftChart_sp _ _ _).trans (zetaS_symm_apply z)
lemma pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := by rw [← Zc_pt z, h, Zc_pt]
lemma Zc_target : Zc.target = univ := by rw [Zc, liftChart_target, zetaS_target]
lemma Ec_target : Ec.target = univ := by rw [Ec, liftChart_target, etaS_target]

lemma mem_Zc {y : dom.S} : y ∈ Zc.source ↔ y ≠ inft := by
  obtain ⟨i, p, rfl⟩ := sp_surj y
  rw [Zc, liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]
  constructor
  · rintro ⟨q, hq, h⟩ h'
    have h1 : q = inftyS := (sp_inj.1 (h.trans h')).2
    exact mem_zetaS_source.1 hq h1
  · intro h
    exact ⟨p, mem_zetaS_source.2 fun h' => h (by rw [h']; rfl), rfl⟩

lemma pt_mem (z : ℂ) : pt z ∈ Zc.source := by rw [← Zc_symm]; exact Zc.map_target (by rw [Zc_target]; trivial)
lemma pt_ne_inft (z : ℂ) : pt z ≠ inft := mem_Zc.1 (pt_mem z)
lemma pt_Zc {y : dom.S} (h : y ≠ inft) : pt (Zc y) = y := by rw [← Zc_symm]; exact Zc.left_inv (mem_Zc.2 h)

/-- The coordinate `z - c`. -/
def shC (c : ℂ) : OpenPartialHomeomorph S2 ℂ := zetaS.trans (Homeomorph.subRight c).toOpenPartialHomeomorph

lemma shC_source (c : ℂ) : (shC c).source = zetaS.source := by simp [shC]

lemma holChart_shC (c : ℂ) : HolChart jStd (shC c) where
  smooth y hy := by
    rw [shC_source] at hy
    exact ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt (x := zetaS y)).comp y (holChart_zetaS.smooth y hy)
  smooth_symm z _ := by
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => w + c) z := (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := zetaS.symm) z (holChart_zetaS.smooth_symm (z + c) (by simp)) h
  holo y hy v := by
    rw [shC_source] at hy
    have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) zetaS y (GWMemoir.General.dC zetaS y) := ((holChart_zetaS.smooth y hy).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w - c) (zetaS y) (ContinuousLinearMap.id ℝ ℂ) := ((hasFDerivAt_id (zetaS y)).sub_const c).hasMFDerivAt
    have h3 : GWMemoir.General.dC (shC c) y = GWMemoir.General.dC zetaS y := (h2.comp y h1).mfderiv
    rw [h3]; exact holChart_zetaS.holo y hy v

/-- The coordinate `z - c` on the surface. -/
def Zs (c : ℂ) : OpenPartialHomeomorph dom.S ℂ := liftChart () (shC c)

lemma Zs_symm (c z : ℂ) : (Zs c).symm z = pt (z + c) := liftChart_symm _ _ _

lemma hol_Zs (c : ℂ) : dom.IsHolChart (Zs c) (pt c) :=
  liftChart_isHolChart () (holChart_shC c) (by rw [shC_source]; exact zetaS.map_target (by simp)) (by
    change zetaS (zetaS.symm c) - c = 0
    rw [zetaS_symm_apply, sub_self])

lemma hol_Zc : dom.IsHolChart Zc (pt 0) := liftChart_isHolChart () holChart_zetaS zeroS_mem_zetaS zetaS_zeroS

lemma hol_Ec : dom.IsHolChart Ec inft := (isPolar_eta () 0).1

lemma Zs_source (c : ℂ) : (Zs c).source = Zc.source := by
  rw [Zs, Zc, liftChart, liftChart, OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.lift_openEmbedding_source, shC_source]

/-! ## 2. The system -/

variable (d : ℕ → dom.S → ℝ) (h0 : ∀ x, 0 < d 0 x) (hm : ∀ x, StrictMono fun m => d m x) (h2 : ∀ m x, d m x < 2 * Real.pi)

/-- The three punctures. -/
def punct : Set dom.S := {pt 0, pt 1, inft}

lemma finite_punct : punct.Finite := by rw [punct]; exact toFinite _

lemma not_punct {y : dom.S} : y ∉ punct ↔ ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ y = pt z := by
  constructor
  · intro h
    simp only [punct, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact ⟨Zc y, fun h' => h.1 (by rw [← h', pt_Zc h.2.2]), fun h' => h.2.1 (by rw [← h', pt_Zc h.2.2]), (pt_Zc h.2.2).symm⟩
  · rintro ⟨z, h0, h1, rfl⟩
    simp only [punct, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => h0 (pt_inj h), fun h => h1 (pt_inj h), pt_ne_inft z⟩

/-- **The sphere with the three punctures** and the weights `d m x`. -/
def sys : EndSystem dom  where
  Γ := punct
  D := dom.nodes
  finite := finite_punct
  sub := subset_rfl
  disj p hp := absurd hp (by rw [nodes_spheres]; exact notMem_empty p)
  w := d
  pos := h0
  mono := hm
  lt := h2

lemma sys_D : (sys d h0 hm h2).D = ∅ := nodes_spheres
lemma sys_pts : (sys d h0 hm h2).pts = punct := by
  rw [EndSystem.pts, sys_D]; simp; rfl

/-! ## 3. The term of order zero -/

/-- `c ↦ (w ↦ (u ↦ (μ/2) i \bar w \bar{c u}))`, for `u = 1`. -/
def bC (μ : ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ).flip ∘L Complex.conjCLE.toContinuousLinearMap).bilinearComp (ContinuousLinearMap.id ℝ ℂ)
    ((ContinuousLinearMap.mul ℝ ℂ ((μ / 2 : ℝ) * Complex.I)) ∘L Complex.conjCLE.toContinuousLinearMap)

lemma bC_apply (μ : ℝ) (c w : ℂ) : bC μ c w = (μ / 2 : ℝ) * Complex.I * (starRingEnd ℂ) w * (starRingEnd ℂ) c := rfl

/-- **The term of order zero**, `A(w)(v) = (μ/2) i \bar w \overline{dζ(v)}`. -/
def term (μ : ℝ) (y : dom.S) : ℂ →L[ℝ] E2 →L[ℝ] ℂ := ((bC μ).flip : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).bilinearComp (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.mul ℝ ℂ (gz (Zc y)) ∘L dom.dφ Zc y)

lemma term_apply (μ : ℝ) (y : dom.S) (w : ℂ) (v : E2) : term μ y w v = (μ / 2 : ℝ) * Complex.I * (starRingEnd ℂ) w * (starRingEnd ℂ) (gz (Zc y) * dom.dφ Zc y v) := rfl

lemma apply_term (μ : ℝ) (y : dom.S) (v : E2) : ContinuousLinearMap.apply ℝ ℂ v ∘L term μ y = bC μ (gz (Zc y) * dom.dφ Zc y v) := rfl

/-- `dz` in another coordinate. -/
lemma dφ_vec_of {φ : OpenPartialHomeomorph dom.S ℂ} {x y : dom.S} (hφ : dom.IsHolChart φ x) (hy : y ∈ φ.source) (hy' : y ∈ Zc.source) {T : ℂ → ℂ} {T' : ℂ →L[ℝ] ℂ}
    (hT : HasFDerivAt T T' (φ y)) (h : ∀ᶠ z in 𝓝 (φ y), Zc (φ.symm z) = T z) (c : ℂ) : dom.dφ Zc y (dom.vec φ y c) = T' c := by
  have h1 := (hol_Zc.dφ_vec_change hφ hy' hy).congr_of_eventuallyEq (EventuallyEq.symm h)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L c) (h1.unique hT)

lemma dφ_vec_Zs (c : ℂ) {y : dom.S} (hy : y ∈ Zc.source) (u : ℂ) : dom.dφ Zc y (dom.vec (Zs c) y u) = u :=
  dφ_vec_of (hol_Zs c) (by rwa [Zs_source]) hy (T := fun z => z + c) ((hasFDerivAt_id _).add_const c) (Eventually.of_forall fun z => by rw [Zs_symm, Zc_pt]) u

lemma Zs_apply (c : ℂ) (z : ℂ) : Zs c (pt z) = z - c := by
  refine (liftChart_sp _ _ _).trans ?_
  change zetaS (zetaS.symm z) - c = _
  rw [zetaS_symm_apply]

lemma pt_inv {w : ℂ} (h : w ≠ 0) : Ec.symm w = pt w⁻¹ := by rw [Ec_symm, eta_symm h]; rfl

lemma Ec_pt {z : ℂ} (h : z ≠ 0) : Ec (pt z) = z⁻¹ := by
  have h1 := pt_inv (inv_ne_zero h)
  rw [inv_inv] at h1
  rw [← h1]; exact Ec.right_inv (by rw [Ec_target]; trivial)

/-! ### The form `dζ(∂_s)` near the punctures -/

/-- The function `dζ(∂_s)` in the coordinate at the puncture. -/
def endQ (c : ℂ) (w : ℂ) : ℂ := -(1 + w * (w + c)⁻¹)

/-- The function `dζ(∂_s)` in the coordinate `1/z`. -/
def endQ' (w : ℂ) : ℂ := 1 + (1 - w)⁻¹

lemma polar_Zs (c : ℂ) (p : ℝ × ℝ) : dom.polar (Zs c) p = pt (expPolar p + c) := Zs_symm c _

lemma expPolar_ne (p : ℝ × ℝ) : expPolar p ≠ 0 := Complex.exp_ne_zero _

lemma dzeta_Zs {c e : ℂ} (hce : c = 0 ∧ e = -1 ∨ c = 1 ∧ e = 1) (p : ℝ × ℝ) :
    gz (Zc (dom.polar (Zs c) p)) * dom.dφ Zc (dom.polar (Zs c) p) (dom.ds (Zs c) (dom.polar (Zs c) p)) = endQ e (expPolar p) := by
  have hw := expPolar_ne p
  rw [polar_Zs, NodedSurface.ds, dφ_vec_Zs c (pt_mem _), Zs_apply, Zc_pt, add_sub_cancel_right, gz, endQ]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize expPolar p = w at hw ⊢
  rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [add_zero, sub_eq_add_neg w 1]
    generalize (w + -1)⁻¹ = b
    field_simp
  · rw [add_sub_cancel_right]
    generalize (w + 1)⁻¹ = b
    field_simp; ring

lemma dzeta_Ec {p : ℝ × ℝ} : gz (Zc (dom.polar Ec p)) * dom.dφ Zc (dom.polar Ec p) (dom.ds Ec (dom.polar Ec p)) = endQ' (expPolar p) := by
  have hw := expPolar_ne p
  have e : dom.polar Ec p = pt (expPolar p)⁻¹ := pt_inv hw
  have hE : Ec (pt (expPolar p)⁻¹) = expPolar p := by rw [Ec_pt (inv_ne_zero hw), inv_inv]
  have hs : pt (expPolar p)⁻¹ ∈ Ec.source := by rw [← pt_inv hw]; exact Ec.map_target (by rw [Ec_target]; trivial)
  have hT : HasFDerivAt (fun z : ℂ => z⁻¹) (((ContinuousLinearMap.toSpanSingleton ℂ (-((expPolar p) ^ 2)⁻¹) : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) (Ec (pt (expPolar p)⁻¹)) := by
    rw [hE]; exact (hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ
  rw [e, NodedSurface.ds, dφ_vec_of hol_Ec hs (pt_mem _) hT (by
    rw [hE]; filter_upwards [isOpen_ne.mem_nhds hw] with z hz; rw [pt_inv hz, Zc_pt]), hE, Zc_pt, gz, endQ']
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize expPolar p = w at hw ⊢
  have e1 : (w⁻¹ - 1)⁻¹ = w * (1 - w)⁻¹ := by
    rw [show w⁻¹ - 1 = w⁻¹ * (1 - w) by field_simp, mul_inv, inv_inv]
  rw [e1, inv_inv]
  generalize (1 - w)⁻¹ = b
  simp
  field_simp

lemma contDiffAt_endQ {e : ℂ} (he : e ≠ 0) : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ (endQ e) w := by
  have h : ∀ᶠ w : ℂ in 𝓝 0, w + e ≠ 0 := (continuous_id.add continuous_const).continuousAt.eventually_ne (by simpa using he)
  filter_upwards [h] with w hw
  exact (contDiffAt_const.add (contDiffAt_id.mul ((contDiffAt_id.add contDiffAt_const).inv hw))).neg

lemma contDiffAt_endQ' : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ endQ' w := by
  have h : ∀ᶠ w : ℂ in 𝓝 0, 1 - w ≠ 0 := (continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp)
  filter_upwards [h] with w hw
  exact contDiffAt_const.add ((contDiffAt_const.sub contDiffAt_id).inv hw)

/-- Smooth functions of `e^{-2π(s+it)}` which vanish at `0` decay. -/
lemma end_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : ℂ → V} (hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (k : ℕ) :
    P1WiEnd k δ fun p => f (expPolar p) - f 0 := by
  refine P1WiEnd.mono (Nat.le_add_right k 2) (end_of_coords hδ fun L => ?_)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun z => L (f z - f 0)) z := by
    filter_upwards [hf] with z hz
    exact L.contDiff.contDiffAt.comp z (hz.sub contDiffAt_const)
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ h2
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h4 : b 0 = 0 := by
    have h5 := he.self_of_nhds
    rw [sub_self, map_zero] at h5
    exact h5
  exact (end_of_smooth (Nat.le_add_left 2 k) hδ hδ' (g := fun q : ℝ × ℂ => b q.2) (hb.comp contDiff_snd) (fun _ _ => rfl) fun _ => h4).congr (s₁ := s₁) fun p hp => hs₁ p hp

/-! ### The data at the punctures -/

/-- The coordinates at the punctures. -/
def chP (x : dom.S) : OpenPartialHomeomorph dom.S ℂ := open Classical in if x = inft then Ec else Zs (Zc x)

/-- The limits of `dζ(∂_s)`: `-1` at `0` and `1`, and `2` at `∞`. -/
def limP (x : dom.S) : ℝ := open Classical in if x = inft then 2 else -1

/-- **The form `dζ(∂_s)` at the punctures.** -/
lemma exists_end {x : dom.S} (hx : x ∈ punct) : dom.IsHolChart (chP x) x ∧ ∃ Q : ℂ → ℂ, (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ Q w) ∧ Q 0 = limP x ∧
    ∀ p, gz (Zc (dom.polar (chP x) p)) * dom.dφ Zc (dom.polar (chP x) p) (dom.ds (chP x) (dom.polar (chP x) p)) = Q (expPolar p) := by
  rcases hx with rfl | rfl | rfl
  · rw [chP, limP, if_neg (pt_ne_inft 0), if_neg (pt_ne_inft 0), Zc_pt]
    exact ⟨hol_Zs 0, endQ (-1), contDiffAt_endQ (by norm_num), by simp [endQ], dzeta_Zs (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [chP, limP, if_neg (pt_ne_inft 1), if_neg (pt_ne_inft 1), Zc_pt]
    exact ⟨hol_Zs 1, endQ 1, contDiffAt_endQ (by norm_num), by simp [endQ], dzeta_Zs (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [chP, limP, if_pos rfl, if_pos rfl]
    exact ⟨hol_Ec, endQ', contDiffAt_endQ', by norm_num [endQ'], fun p => dzeta_Ec⟩

/-- **`A` is a term of order zero.** -/
theorem isZeroOrder_term (μ : ℝ) : (triv (sys d h0 hm h2) ℂ).IsZeroOrder (term μ) := by
  refine ⟨fun y hy u v => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [sys_pts, not_punct] at hy
    obtain ⟨z, -, -, rfl⟩ := hy
    have e : dom.dφ Zc (pt z) (dom.j.J (pt z) v) = Complex.I * dom.dφ Zc (pt z) v := (hol_Zc.2.2 _ (pt_mem z)).2 v
    rw [term_apply, e, triv_K, term_apply, smul_eq_mul, mul_left_comm, map_mul, Complex.conj_I]
    ring
  · rw [sys_pts, not_punct] at hy
    obtain ⟨z, hz0, hz1, rfl⟩ := hy
    refine ⟨Zs z, hol_Zs z, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 (pt z), y ∉ punct := finite_punct.isClosed.isOpen_compl.mem_nhds (not_punct.2 ⟨z, hz0, hz1, rfl⟩)
    filter_upwards [h1.eventually_nhds] with y hy
    obtain ⟨w, hw0, hw1, rfl⟩ := not_punct.1 hy.self_of_nhds
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun y => bC μ (gz (Zc y))) (pt w) := by
      have h4 : ContDiffAt ℝ ∞ (fun z => bC μ (gz z)) (Zc (pt w)) := by rw [Zc_pt]; exact (bC μ).contDiff.contDiffAt.comp w (contDiffAt_gz hw0 hw1)
      exact h4.contMDiffAt.comp (pt w) (hol_Zc.smooth _ (pt_mem w))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hy] with y hy
    obtain ⟨w, -, -, rfl⟩ := not_punct.1 hy
    rw [apply_term, dφ_vec_Zs z (pt_mem w), mul_one]
  · rw [sys_pts] at hx
    obtain ⟨h1, Q, h3, -, h4⟩ := exists_end hx
    refine ⟨chP x, h1, ?_, fun h => absurd hx h⟩
    refine (bddEnd_polar (a := fun w => bC μ (Q w)) (h3.mono fun w hw => (bC μ).contDiff.contDiffAt.comp w hw)).congr (s₁ := 0) fun p _ => ?_
    rw [apply_term, h4]

/-! ## 4. The asymptotic operators -/

/-- `w ↦ \bar w`. -/
def conjL : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

lemma isReflection_conj : IsReflection iStr conjL where
  symm u v := by
    change ⟪(starRingEnd ℂ) u, v⟫ = ⟪u, (starRingEnd ℂ) v⟫
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  sq v := Complex.conj_conj v
  anti v := by
    change (starRingEnd ℂ) (Complex.I * v) = -(Complex.I * (starRingEnd ℂ) v)
    rw [map_mul, Complex.conj_I]; ring

/-- `S w = a i \bar w`. -/
def hypS (a : ℝ) : ℂ →L[ℝ] ℂ := a • (ContinuousLinearMap.mul ℝ ℂ Complex.I ∘L conjL)

lemma hypS_apply (a : ℝ) (w : ℂ) : hypS a w = (a : ℂ) * (Complex.I * (starRingEnd ℂ) w) := rfl

/-- **The constant loop** `S w = a i \bar w`. -/
def hypLoop (a : ℝ) : SmLoop ℂ := ⟨ContinuousMap.const _ (hypS a), fun _ u v => by
    change ⟪hypS a u, v⟫ = ⟪u, hypS a v⟫
    rw [hypS_apply, hypS_apply]
    simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring, contDiff_const⟩

lemma iStr_hypS (a l : ℝ) (w : ℂ) : iStr.J (hypS a w + l • w) = -a • conjL w + l • iStr.J w := by
  change Complex.I * ((a : ℂ) * (Complex.I * (starRingEnd ℂ) w) + l • w) = -a • (starRingEnd ℂ) w + l • (Complex.I * w)
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  linear_combination (a : ℂ) * (starRingEnd ℂ) w * Complex.I_mul_I

/-- A solution of `y' = c y`, `c ≠ 0`, with period `1` is `0`. -/
lemma eq_zero_of_periodic {y : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0) (h : ∀ t, HasDerivAt y (c • y t) t) (hp : ∀ t, y (t + 1) = y t) (t : ℝ) : y t = 0 := by
  have h1 : ∀ s, HasDerivAt (fun s => Real.exp (-c * s) • y s) 0 s := fun s => by
    have h2 := (((hasDerivAt_id s).const_mul (-c)).exp).smul (h s)
    refine h2.congr_deriv ?_
    simp only [id, mul_one, smul_smul]
    module
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) (t + 1) t
  simp only [hp] at h2
  have h3 : (Real.exp (-c * (t + 1)) - Real.exp (-c * t)) • y t = 0 := by rw [sub_smul, h2, sub_self]
  refine (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun h => hc ?_)
  have := Real.exp_injective h
  linarith

/-- **The gap of the spectrum**: `-i∂_t - S` has no spectrum in `(-|a|, |a|)`. -/
theorem not_mem_spec {a l : ℝ} (h : |l| < |a|) : l ∉ specSet (Fredholm.asymOp iStr (hypLoop a).1) := by
  intro hl
  obtain ⟨u, hu, hu'⟩ := mem_specSet_iff_loop.1 hl
  refine hu (ContinuousMap.ext fun x => ?_)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (-a • conjL (u (t : S¹)) + l • iStr.J (u (t : S¹))) t := fun t => (hu' t).congr_deriv (iStr_hypS a l _)
  have h2 : 0 < a ^ 2 - l ^ 2 := by nlinarith [sq_abs a, sq_abs l, abs_nonneg l, abs_nonneg a]
  set c := Real.sqrt (a ^ 2 - l ^ 2) with hc
  have hc0 : c ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  have hc2 : c * c = a ^ 2 - l ^ 2 := Real.mul_self_sqrt h2.le
  have e1 : ∀ w : ℂ, -a • conjL (-a • conjL w + l • iStr.J w) + l • iStr.J (-a • conjL w + l • iStr.J w) = (c * c) • w := fun w => by
    rw [map_add, map_smul, map_smul, isReflection_conj.sq, isReflection_conj.anti, map_add, map_smul, map_smul, iStr.sq, hc2]
    module
  have h3 : ∀ s : ℝ, s ≠ 0 → s * s = c * c → ∀ t : ℝ, (-a • conjL (u (t : S¹)) + l • iStr.J (u (t : S¹))) + s • u (t : S¹) = 0 := fun s hs hsc t => by
    refine eq_zero_of_periodic (y := fun t : ℝ => (-a • conjL (u (t : S¹)) + l • iStr.J (u (t : S¹))) + s • u (t : S¹)) hs (fun t => ?_) (fun t => by simp only [AddCircle.coe_add_period]) t
    have h4 := (((conjL.hasFDerivAt.comp_hasDerivAt t (h1 t)).const_smul (-a)).add ((iStr.J.hasFDerivAt.comp_hasDerivAt t (h1 t)).const_smul l)).add ((h1 t).const_smul s)
    refine h4.congr_deriv ?_
    rw [e1, ← hsc]
    module
  have h5 := h3 c hc0 rfl t
  have h6 := h3 (-c) (neg_ne_zero.2 hc0) (by ring) t
  have h7 : (2 * c) • u (t : S¹) = 0 := by
    have := congrArg₂ (· - ·) h5 h6
    simp only [sub_zero] at this
    rw [← this]; module
  exact (smul_eq_zero.1 h7).resolve_left (by simpa using hc0)

/-- **The Conley–Zehnder index of the constant loop is `0`.** -/
theorem czE_hypLoop {a ε : ℝ} (ha : a ≠ 0) (hε : 0 < ε) (h : ε < |a|) : czE iStr (hypLoop a) ε = 0 := by
  have hn : ∀ d ∈ uIcc (-ε) 0, ((hypLoop a).shift d).Nd iStr := fun d hd => by
    rw [SmLoop.nd_shift]
    refine not_mem_spec (lt_of_le_of_lt ?_ h)
    rw [uIcc_of_le (by linarith)] at hd
    rw [abs_of_nonpos hd.2]; linarith [hd.1]
  rw [czE_eq (hn _ left_mem_uIcc), SmLoop.cz_shift_eq _ hn, SmLoop.cz_congr (SmLoop.shift_zero _), ← cz_hypArc isReflection_conj (-a) (neg_ne_zero.2 ha)]
  refine SmLoop.cz_eq _ ⟨fun s => Real.cosh (-a * s) • (1 : ℂ →L[ℝ] ℂ) + Real.sinh (-a * s) • conjL, fun s _ => ?_, fun t => rfl⟩
  have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) s := by simpa using (hasDerivAt_id s).const_mul (-a)
  refine ((((h1.cosh).smul_const (1 : ℂ →L[ℝ] ℂ)).add ((h1.sinh).smul_const conjL)).congr_deriv ?_).hasDerivWithinAt
  ext1 v
  have h2 := iStr_hypS a 0 (Real.cosh (-a * s) • v + Real.sinh (-a * s) • conjL v)
  rw [zero_smul, zero_smul, add_zero, add_zero] at h2
  change (Real.sinh (-a * s) * -a) • v + (Real.cosh (-a * s) * -a) • conjL v = iStr.J (hypS a (Real.cosh (-a * s) • v + Real.sinh (-a * s) • conjL v))
  rw [h2, map_add, map_smul, map_smul, isReflection_conj.sq]
  module

/-- The coordinates and the constant frames at the punctures. -/
def ends : TrivEnds (sys d h0 hm h2) ℂ where
  V _ := ℂ
  φ x := chP x.1
  hφ x := (exists_end x.2).1
  J _ := iStr
  e _ := ContinuousLinearEquiv.refl ℝ ℂ
  cplx _ _ := rfl

/-- The loops `S w = c μ i \bar w` at the punctures. -/
def loops (μ : ℝ) (x : (sys d h0 hm h2).Γ) : SmLoop ((ends d h0 hm h2).V x) := hypLoop (μ * limP x.1)

theorem hasLoops_term (μ : ℝ) : (ends d h0 hm h2).HasLoops (term μ) (loops d h0 hm h2 μ) := fun x k m => by
  obtain ⟨-, Q, h3, h5, h4⟩ := exists_end x.2
  refine (end_smooth (f := fun w => (2 : ℝ) • bC μ (Q w)) (h3.mono fun w hw => ((bC μ).contDiff.contDiffAt.comp w hw).const_smul (2 : ℝ)) ((sys d h0 hm h2).w_pos m x.1).le ((sys d h0 hm h2).lt m x.1) k).congr
    (s₁ := 0) fun p _ => ?_
  rw [TrivEnds.zoOf_const]
  have e1 : (2 : ℝ) • bC μ (Q 0) = hypS (μ * limP x.1) := by
    rw [h5]
    ext1 w
    change (2 : ℝ) • ((μ / 2 : ℝ) * Complex.I * (starRingEnd ℂ) w * (starRingEnd ℂ) (limP x.1 : ℂ)) = ((μ * limP x.1 : ℝ) : ℂ) * (Complex.I * (starRingEnd ℂ) w)
    rw [Complex.conj_ofReal, Complex.real_smul]; push_cast; ring
  rw [e1, ← h4 p]
  rfl

lemma abs_limP (x : dom.S) : 1 ≤ |limP x| := by rw [limP]; split_ifs <;> norm_num

theorem adm_loops {μ : ℝ} (hμ : ∀ m, ∀ x ∈ punct, d m x < |μ| * |limP x|) : (ends d h0 hm h2).frames.Adm (loops d h0 hm h2 μ) := fun x m l hl h => by
  refine not_mem_spec ?_ hl
  have h3 : -d m x.1 < l := h.1
  rw [abs_mul, abs_of_neg h.2]
  linarith [hμ m x.1 x.2]

theorem czE_loops {μ : ℝ} (hμ : ∀ m, ∀ x ∈ punct, d m x < |μ| * |limP x|) (x : (sys d h0 hm h2).Γ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < d 1 x.1) : czE ((ends d h0 hm h2).J x) (loops d h0 hm h2 μ x) ε = 0 := by
  have h4 : ε < |μ * limP x.1| := by rw [abs_mul]; linarith [hμ 1 x.1 x.2]
  exact czE_hypLoop (abs_pos.1 (hε.trans h4)) hε h4

end SFT.Pants
