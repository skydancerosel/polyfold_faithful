import GWMemoir.General.DomainFamilyJointSmoothness
import GWMemoir.General.DomainFamilyDiscMaps
import GWMemoir.General.DomainFamilyMap

/-!
# Families of isomorphisms which are smooth off the nodal points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

Let `k(w)`, `k'(w)` be families of complex structures on a noded surface `S`, smooth at `w = 0`, and
`g_w : (S, k(w)) → (S, k'(w))` isomorphisms with `g₀ = id`.  If `(w, p) ↦ g_w(p)` is smooth at the points `(0, p)` with
`p` not nodal, then it is smooth at all points `(0, p)`: a small disc around a nodal point is mapped into a slightly larger one,
since its image does not meet the circle between them; and in isothermal coordinates which depend smoothly on `w` the values
in the disc are given by the values on a ring, by the formula of Pompeiu.

## Main results

* **`contDiffAt_joint_punctured`**: the statement in the plane.
* `eventually_maps_disc`, **`continuousAt_of_punctured`**: families of homeomorphisms are continuous at an isolated point.
* **`contMDiffAt_isomorphisms`**: the statement on the surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

/-! ## 1. The plane -/

section Joint

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Smoothness in the parameter and the point, at a puncture.**  Let `f_w` be holomorphic maps from `k(w, ·)` to
`J(w, ·)` near `z₀`, for smooth families `k` and `J` of complex structures.  If `(w, z) ↦ f_w(z)` is continuous at `(w₀, z₀)`
and smooth at `(w₀, z)` for `z ≠ z₀` near `z₀`, then it is of class `C^n` at `(w₀, z₀)`. -/
theorem contDiffAt_joint_punctured (n : ℕ) {k J : W × ℂ → ℂ →L[ℝ] ℂ} {f : W → ℂ → ℂ} {w₀ : W} {z₀ : ℂ}
    (hk : ContDiffAt ℝ ∞ k (w₀, z₀))
    (hkz : ∀ᶠ p in 𝓝 (w₀, z₀), ContDiffAt ℝ ∞ (fun z => k (p.1, z)) p.2)
    (hksq : ∀ᶠ p in 𝓝 (w₀, z₀), ∀ v, k p (k p v) = -v)
    (hJ : ContDiffAt ℝ ∞ J (w₀, f w₀ z₀))
    (hJz : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), ContDiffAt ℝ ∞ (fun z => J (p.1, z)) p.2)
    (hJsq : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), ∀ v, J p (J p v) = -v)
    (hcf0 : ContinuousAt (fun p : W × ℂ => f p.1 p.2) (w₀, z₀))
    (hoff : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → ContDiffAt ℝ ∞ (fun p : W × ℂ => f p.1 p.2) (w₀, z))
    (hf : ∀ᶠ p : W × ℂ in 𝓝 (w₀, z₀), ContDiffAt ℝ 1 (f p.1) p.2 ∧
      ∀ v, fderiv ℝ (f p.1) p.2 (k p v) = J (p.1, f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)) :
    ContDiffAt ℝ n (fun p : W × ℂ => f p.1 p.2) (w₀, z₀) := by
  have hcF : ContinuousAt (fun p : W × ℂ => (p.1, f p.1 p.2)) (w₀, z₀) := continuousAt_fst.prodMk hcf0
  obtain ⟨ζ, hζ, hζi, hζh⟩ := exists_holCoord_general (n + 2) hk hkz hksq
  obtain ⟨η, hη, hηi, hηh⟩ := exists_holCoord_general (n + 2) hJ hJz hJsq
  obtain ⟨eζ, heζ, heζ', -⟩ := exists_fibre_inverse (n := n + 1) (p := (w₀, z₀)) hζ hζi
  obtain ⟨eη, heη, heη', heηs⟩ := exists_fibre_inverse (n := n + 1) (p := (w₀, f w₀ z₀)) hη hηi
  have hne : ((n + 2 : ℕ) : WithTop ℕ∞) ≠ ∞ := by exact_mod_cast ENat.natCast_ne_coe_top (n + 2)
  have h12 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 1 (n + 1)
  -- the neighbourhood
  have hP : ∀ᶠ p in 𝓝 (w₀, z₀), (p ∈ eζ.source ∧ ContDiffAt ℝ (n + 2 : ℕ) ζ p ∧ (dPt ζ p).IsInvertible ∧
      (∀ v, dPt ζ p (k p v) = Complex.I * dPt ζ p v)) ∧
      ((p.1, f p.1 p.2) ∈ eη.source ∧ ContDiffAt ℝ (n + 2 : ℕ) η (p.1, f p.1 p.2) ∧
      (∀ v, dPt η (p.1, f p.1 p.2) (J (p.1, f p.1 p.2) v) = Complex.I * dPt η (p.1, f p.1 p.2) v)) ∧
      ((p.2 ≠ z₀ → ContDiffAt ℝ ∞ (fun p : W × ℂ => f p.1 p.2) (w₀, p.2)) ∧ True ∧ ContDiffAt ℝ 1 (f p.1) p.2 ∧
      ∀ v, fderiv ℝ (f p.1) p.2 (k p v) = J (p.1, f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)) := by
    have h1 := (continuousAt_snd (p := (w₀, z₀))).eventually hoff
    have h4 : ∀ᶠ p in 𝓝 (w₀, z₀), p ∈ eζ.source := eζ.open_source.mem_nhds heζ
    have h5 : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), p ∈ eη.source := eη.open_source.mem_nhds heη
    refine (h4.and ((hζ.eventually hne).and
      ((eventually_dPt_invertible (hζ.of_le h12) hζi).and hζh))).and
      ((hcF.eventually (h5.and ((hη.eventually hne).and hηh))).and ?_)
    filter_upwards [h1, hf] with p hp1 hp3 using ⟨hp1, trivial, hp3⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  have hmem : ∀ w ∈ ball w₀ ρ, ∀ x ∈ ball z₀ ρ, (w, x) ∈ ball (w₀, z₀) ρ := fun w hw x hx =>
    mem_ball.2 (max_lt (mem_ball.1 hw) (mem_ball.1 hx))
  let χ : ContDiffBump z₀ := ⟨ρ / 3, 2 * ρ / 3, by positivity, by linarith⟩
  have hχU : tsupport χ ⊆ ball z₀ ρ := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by change 2 * ρ / 3 < ρ; linarith)
  let S' : TopologicalSpace.Compacts ℂ := ringC z₀ (ρ / 3) (2 * ρ / 3)
  have hS'U : (S' : Set ℂ) ⊆ ball z₀ ρ := fun x hx => closedBall_subset_ball (by linarith) hx.1
  -- the values on the ring
  obtain ⟨g, hg, hgf⟩ : ∃ g : W → C(S', ℂ), ContDiffAt ℝ n g w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ x, g w x = f w x := by
    let T : W →L[ℝ] C(S', W × ℂ) := LinearMap.mkContinuous
      { toFun := fun w => ⟨fun _ => (w, 0), by fun_prop⟩
        map_add' := fun w w' => by ext x <;> simp
        map_smul' := fun r w => by ext x <;> simp } 1 fun w => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
      change ‖(w, (0 : ℂ))‖ ≤ _
      exact max_le le_rfl (by rw [norm_zero]; exact norm_nonneg _)
    let c : C(S', W × ℂ) := ⟨fun x => ((0 : W), (x : ℂ)), by fun_prop⟩
    have hT : ∀ w (x : S'), (T w + c) x = (w, (x : ℂ)) := fun w x => by
      change (w + 0, (0 : ℂ) + x) = _
      rw [add_zero, zero_add]
    obtain ⟨G, h1, h2⟩ := exists_superposeC (n := n) (g := fun w => T w + c) (a₀ := w₀)
      (T.contDiff.contDiffAt.add contDiffAt_const) (Φ := fun p : W × ℂ => f p.1 p.2) (fun x => by
        rw [hT]
        have hx := hball (w₀, x) (hmem _ (mem_ball_self hρ) _ (hS'U x.2))
        refine (hx.2.2.1 fun h => x.2.2 ?_).of_le (by exact_mod_cast le_top)
        rw [show (x : ℂ) = z₀ from h]; exact mem_ball_self (by positivity))
    refine ⟨G, h1, h2.mono fun w hw x => ?_⟩
    rw [hw x, hT]
  have hχ0 : ∀ x ∉ (S' : Set ℂ), fderiv ℝ χ x = 0 := fun x hx => by
    by_cases h : x ∈ ball z₀ (ρ / 3)
    · have h1 : (χ : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds h] with y hy
        exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      rw [h1.fderiv_eq]; simp
    · have h1 : x ∉ tsupport χ := by rw [χ.tsupport_eq]; exact fun h2 => hx ⟨h2, h⟩
      rw [(notMem_tsupport_iff_eventuallyEq.1 h1).fderiv_eq]; simp
  -- the integrand
  let Φ : (W × ℂ) × (ℂ × ℂ) → ℂ := fun q => |(dPt ζ (q.1.1, q.2.1)).det| •
    (cauchyKer (ζ q.1 - ζ (q.1.1, q.2.1)) * (barCut (fderiv ℝ χ q.2.1) (dPt ζ (q.1.1, q.2.1)).inverse *
      η (q.1.1, q.2.2)))
  have hform : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball z₀ (ρ / 3), η (w, f w z) =
      ∫ x in (S' : Set ℂ), Φ ((w, z), (x, f w x)) := by
    intro w hw z hz
    have hz' : z ∈ ball z₀ ρ := ball_subset_ball (by linarith) hz
    have hb := fun x hx => hball (w, x) (hmem w hw x hx)
    have hd : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => ζ (w, z)) x := fun x hx =>
      ContDiffAt.comp x (g := ζ) (f := fun z => (w, z)) (((hb x hx).1.2.1).of_le (by exact_mod_cast h12))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hdη : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => η (w, z)) (f w x) := fun x hx =>
      ContDiffAt.comp (f w x) (g := η) (f := fun z => (w, z)) (((hb x hx).2.1.2.1).of_le (by exact_mod_cast h12))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hH : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => η (w, f w z)) x := fun x hx =>
      ContDiffAt.comp x (g := fun z => η (w, z)) (hdη x hx) (hb x hx).2.2.2.2.1
    have h1 := pompeiu_pullback (U := ball z₀ ρ) (ζ := fun z => ζ (w, z)) isOpen_ball
      (fun x hx y hy hxy => by
        have h2 := eζ.injOn (hb x hx).1.1 (hb y hy).1.1 (by rw [heζ', heζ']; exact Prod.ext rfl hxy)
        exact congrArg Prod.snd h2) hd (fun x hx => (hb x hx).1.2.2.1) (χ.contDiff (n := 1))
      χ.hasCompactSupport hχU hH (fun x hx v u hvu => by
        obtain ⟨L, hL⟩ := (hb x hx).1.2.2.1
        have h2 : v = k (w, x) u := by
          have h3 : dPt ζ (w, x) v = dPt ζ (w, x) (k (w, x) u) := by
            rw [(hb x hx).1.2.2.2]; exact hvu
          rw [← hL] at h3; exact L.injective h3
        have h4 : fderiv ℝ (fun z => η (w, f w z)) x = (dPt η (w, f w x)).comp (fderiv ℝ (f w) x) :=
          (HasFDerivAt.comp x (g := fun z => η (w, z)) ((hdη x hx).differentiableAt one_ne_zero).hasFDerivAt
            ((hb x hx).2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        rw [h4, h2]
        change dPt η (w, f w x) (fderiv ℝ (f w) x (k (w, x) u)) = _
        rw [(hb x hx).2.2.2.2.2]
        exact (hb x hx).2.1.2.2 _) hz'
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul] at h1
    rw [h1]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hS'U fun x hx => by
      rw [hχ0 x hx.2]; simp [barCut]
  -- smoothness of the integral
  obtain ⟨T, c, hT⟩ := exists_argument (W := W) (S := S') (S' := S') subset_rfl
  have hG : ContDiffAt ℝ n (fun p : W × ℂ => η (p.1, f p.1 p.2)) (w₀, z₀) := by
    refine contDiffAt_intC S' (g := fun p : W × ℂ => T (p, g p.1) + c) (Φ := Φ) ?_ (fun x => ?_) ?_
    · exact (T.contDiff.contDiffAt.comp (w₀, z₀) (contDiffAt_id.prodMk
        (ContDiffAt.comp (w₀, z₀) (g := g) hg contDiffAt_fst))).add
          contDiffAt_const
    · rw [hT]
      have hx : (x : ℂ) ∈ ball z₀ ρ := hS'U x.2
      have h0 := hball _ (hmem w₀ (mem_ball_self hρ) x hx)
      have h00 := hball _ (hmem w₀ (mem_ball_self hρ) z₀ (mem_ball_self hρ))
      have hgx : g w₀ ⟨x, x.2⟩ = f w₀ x := hgf.self_of_nhds _
      rw [hgx]
      have hnn : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_right n 2
      have p1 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (q.1.1, q.2.1)) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        fun_prop
      have p2 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (q.1.1, q.2.2)) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        fun_prop
      have a1 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := dPt ζ)
        ((contDiffAt_dPt (n := n + 1) h0.1.2.1).of_le (by exact_mod_cast Nat.le_succ n)) p1
      have a2 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ζ) (h0.1.2.1.of_le hnn) p1
      have a3 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ζ) (f := Prod.fst)
        (h00.1.2.1.of_le hnn) contDiffAt_fst
      have a4 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := η) (h0.2.1.2.1.of_le hnn) p2
      have hne' : ζ (w₀, z₀) - ζ (w₀, x) ≠ 0 := fun h => by
        have h2 := eζ.injOn h00.1.1 h0.1.1 (by rw [heζ', heζ', sub_eq_zero.1 h])
        have h3 : z₀ = x := congrArg Prod.snd h2
        exact x.2.2 (by rw [← h3]; exact mem_ball_self (by positivity))
      have a5 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => cauchyKer (ζ q.1 - ζ (q.1.1, q.2.1)))
          ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        unfold cauchyKer
        exact (contDiffAt_const.mul (a3.sub a2)).inv (mul_ne_zero
          (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hne')
      have a6 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => |(dPt ζ (q.1.1, q.2.1)).det|)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        (contDiff_det.contDiffAt.comp _ a1).abs (det_ne_zero_of_invertible h0.1.2.2.1)
      have a7 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (dPt ζ (q.1.1, q.2.1)).inverse)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ContinuousLinearMap.inverse)
          (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h0.1.2.2.1) a1
      have a8 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => fderiv ℝ χ q.2.1)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        ((χ.contDiff (n := (n + 1 : ℕ))).fderiv_right (by norm_cast)).contDiffAt.comp _ (by fun_prop)
      have a9 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) =>
          barCut (fderiv ℝ χ q.2.1) (dPt ζ (q.1.1, q.2.1)).inverse) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        have b : ∀ v : ℂ, ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) =>
            ((fderiv ℝ χ q.2.1 ((dPt ζ (q.1.1, q.2.1)).inverse v) : ℝ) : ℂ))
            ((w₀, z₀), ((x : ℂ), f w₀ x)) := fun v =>
          Complex.ofRealCLM.contDiff.contDiffAt.comp _ (a8.clm_apply (a7.clm_apply contDiffAt_const))
        exact contDiffAt_const.mul ((b 1).add (contDiffAt_const.mul (b Complex.I)))
      exact a6.smul (a5.mul (a9.mul a4))
    · have h1 : ∀ᶠ p : W × ℂ in 𝓝 (w₀, z₀), p.1 ∈ ball w₀ ρ ∧ p.2 ∈ ball z₀ (ρ / 3) :=
        (prod_mem_nhds (ball_mem_nhds w₀ hρ) (ball_mem_nhds z₀ (by positivity)))
      filter_upwards [h1, (continuousAt_fst (p := (w₀, z₀))).eventually hgf] with p hp hpg Ψ hΨ
      rw [hform p.1 hp.1 p.2 hp.2]
      refine (intC_apply S' Ψ (fun x => Φ ((p.1, p.2), (x, f p.1 x))) fun x => ?_).symm
      rw [hΨ, hT]
      congr 3
      exact hpg _
  have hfin : ContDiffAt ℝ n (fun p : W × ℂ => (eη.symm (p.1, η (p.1, f p.1 p.2))).2) (w₀, z₀) :=
    contDiffAt_snd.comp _ (ContDiffAt.comp (w₀, z₀) (g := eη.symm)
      (f := fun p : W × ℂ => (p.1, η (p.1, f p.1 p.2)))
      (heηs.of_le (by exact_mod_cast Nat.le_add_right n 2)) (contDiffAt_fst.prodMk hG))
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hP] with p hp
  have h1 := eη.left_inv hp.2.1.1
  rw [heη'] at h1
  rw [h1]

end Joint

/-! ## 2. Families of homeomorphisms at an isolated point -/

section Topology

variable {T M : Type} [TopologicalSpace T] [TopologicalSpace M] [T2Space M] {g : T → M → M} {t₀ : T}
  {φ : OpenPartialHomeomorph M ℂ} {z₀ : ℂ} {r s : ℝ}

/-- A small disc is mapped into a larger one: its image is connected, meets the larger disc, and does not meet the
boundary of the larger disc. -/
lemma eventually_maps_disc (hr : 0 < r) (hrs : r < s) (ht : closedBall z₀ s ⊆ φ.target)
    (hg : ∀ᶠ t in 𝓝 t₀, Continuous (g t) ∧ Injective (g t)) (h0 : ∀ p, g t₀ p = p)
    (hc : ∀ z ∈ closedBall z₀ s, z ≠ z₀ → ContinuousAt (fun q : T × M => g q.1 q.2) (t₀, φ.symm z))
    (hinv : ∀ z ∈ closedBall z₀ s, z ≠ z₀ → ∀ U ∈ 𝓝 (φ.symm z),
      ∀ᶠ q : T × M in 𝓝 (t₀, φ.symm z), ∃ p ∈ U, g q.1 p = q.2) :
    ∀ᶠ t in 𝓝 t₀, ∀ z ∈ closedBall z₀ r, g t (φ.symm z) ∈ φ.symm '' ball z₀ s := by
  have hs : 0 < s := hr.trans hrs
  have hcs : ContinuousOn φ.symm (closedBall z₀ s) := φ.continuousOn_symm.mono ht
  have hrs' : closedBall z₀ r ⊆ closedBall z₀ s := closedBall_subset_closedBall hrs.le
  have hinj : InjOn φ.symm (closedBall z₀ s) := φ.symm.injOn.mono ht
  set O : Set M := φ.symm '' ball z₀ s with hO
  have hOo : IsOpen O := by
    rw [hO, φ.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans ht)]
    exact φ.isOpen_inter_preimage isOpen_ball
  have hD : IsCompact (φ.symm '' closedBall z₀ r) := (isCompact_closedBall z₀ r).image_of_continuousOn (hcs.mono hrs')
  have hB : IsCompact (φ.symm '' closedBall z₀ s) := (isCompact_closedBall z₀ s).image_of_continuousOn hcs
  have hG : IsCompact (φ.symm '' sphere z₀ s) :=
    (isCompact_sphere z₀ s).image_of_continuousOn (hcs.mono sphere_subset_closedBall)
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ q ∈ φ.symm '' sphere z₀ s, ∃ p ∈ (φ.symm '' closedBall z₀ r)ᶜ, g t p = q := by
    refine hG.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := sphere_subset_closedBall hz
    refine hinv z hz' (fun h => ?_) _ (hD.isClosed.isOpen_compl.mem_nhds ?_)
    · rw [h, mem_sphere, dist_self] at hz; exact hs.ne hz
    · rintro ⟨z', hz1, hz2⟩
      rw [hinj (hrs' hz1) hz' hz2, mem_closedBall, mem_sphere.1 hz] at hz1
      exact absurd hz1 (not_le.2 hrs)
  set z₁ : ℂ := z₀ + r with hz₁
  have hz₁n : z₁ ≠ z₀ := by rw [hz₁]; simpa using hr.ne'
  have hz₁r : z₁ ∈ closedBall z₀ r := by
    rw [mem_closedBall, dist_eq_norm, hz₁, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h2 : ∀ᶠ t in 𝓝 t₀, g t (φ.symm z₁) ∈ O := by
    have h3 : ContinuousAt (fun t => g t (φ.symm z₁)) t₀ :=
      ContinuousAt.comp (g := fun q : T × M => g q.1 q.2) (f := fun t => (t, φ.symm z₁)) (hc z₁ (hrs' hz₁r) hz₁n)
        (by fun_prop)
    refine h3.eventually (hOo.mem_nhds ?_)
    change g t₀ _ ∈ O
    rw [h0]
    exact mem_image_of_mem _ (closedBall_subset_ball hrs hz₁r)
  filter_upwards [h1, h2, hg] with t a1 a2 a3 z hz
  have hpre : IsPreconnected (g t '' (φ.symm '' closedBall z₀ r)) :=
    (((convex_closedBall z₀ r).isPreconnected.image _ (hcs.mono hrs')).image _ a3.1.continuousOn)
  refine hpre.subset_left_of_subset_union hOo hB.isClosed.isOpen_compl ?_ ?_ ?_
    (mem_image_of_mem _ (mem_image_of_mem _ hz))
  · exact disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h : g t p ∈ φ.symm '' closedBall z₀ s
    · obtain ⟨z', hz', h3⟩ := h
      rcases (mem_closedBall.1 hz').lt_or_eq with h4 | h4
      · exact Or.inl ⟨z', h4, h3⟩
      · obtain ⟨p', hp', h5⟩ := a1 _ (mem_image_of_mem _ (mem_sphere.2 h4))
        exact (hp' (a3.2 (h5.trans h3) ▸ hp)).elim
    · exact Or.inr h
  · exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz₁r), a2⟩

/-- **A family of homeomorphisms which is continuous, with its inverses, at the points near `x` other than `x`, is
continuous at `x`.** -/
theorem continuousAt_of_punctured {x : M} (hx : x ∈ φ.source)
    (hg : ∀ᶠ t in 𝓝 t₀, Continuous (g t) ∧ Injective (g t)) (h0 : ∀ p, g t₀ p = p)
    (hc : ∀ᶠ p in 𝓝 x, p ≠ x → ContinuousAt (fun q : T × M => g q.1 q.2) (t₀, p))
    (hinv : ∀ᶠ p in 𝓝 x, p ≠ x → ∀ U ∈ 𝓝 p, ∀ᶠ q : T × M in 𝓝 (t₀, p), ∃ p' ∈ U, g q.1 p' = q.2) :
    ContinuousAt (fun q : T × M => g q.1 q.2) (t₀, x) := by
  intro U hU
  dsimp only at hU
  rw [h0] at hU
  have h1 : ∀ᶠ p in 𝓝 x, p ∈ U ∧ (p ≠ x → ContinuousAt (fun q : T × M => g q.1 q.2) (t₀, p) ∧
      ∀ U ∈ 𝓝 p, ∀ᶠ q : T × M in 𝓝 (t₀, p), ∃ p' ∈ U, g q.1 p' = q.2) := by
    filter_upwards [hU, hc, hinv] with p a1 a2 a3 using ⟨a1, fun h => ⟨a2 h, a3 h⟩⟩
  have h2 : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  rw [ContinuousAt, φ.left_inv hx] at h2
  obtain ⟨s, hs, hsb⟩ := nhds_basis_closedBall.eventually_iff.1
    ((φ.open_target.eventually_mem (φ.map_source hx)).and (h2.eventually h1))
  have hne : ∀ z ∈ closedBall (φ x) s, z ≠ φ x → φ.symm z ≠ x := fun z hz hzn h =>
    hzn (by rw [← h, φ.right_inv (hsb hz).1])
  have h3 := eventually_maps_disc (φ := φ) (z₀ := φ x) (half_pos hs) (half_lt_self hs) (fun z hz => (hsb hz).1) hg h0
    (fun z hz hzn => ((hsb hz).2.2 (hne z hz hzn)).1) (fun z hz hzn => ((hsb hz).2.2 (hne z hz hzn)).2)
  have h4 : ∀ᶠ p in 𝓝 x, p ∈ φ.source ∧ φ p ∈ closedBall (φ x) (s / 2) :=
    (φ.open_source.eventually_mem hx).and ((φ.continuousAt hx).eventually (closedBall_mem_nhds _ (half_pos hs)))
  rw [mem_map]
  filter_upwards [(continuousAt_fst (p := (t₀, x))).eventually h3, (continuousAt_snd (p := (t₀, x))).eventually h4]
    with q a1 a2
  obtain ⟨z, hz, hz1⟩ := a1 _ a2.2
  rw [φ.left_inv a2.1] at hz1
  change g q.1 q.2 ∈ U
  rw [← hz1]
  exact (hsb (ball_subset_closedBall hz)).2.1

end Topology

/-! ## 3. Families of isomorphisms -/

section Surface

variable {m : ℕ} {Y : NodalSurface m} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A holomorphic diffeomorphism read in charts. -/
lemma fderiv_read_diffeo {k k' : AlmostComplexStructure E2 Y.S} {Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞}
    (hΦ : IsHolDiffeo Φ k k') {φ ψ : OpenPartialHomeomorph Y.S ℂ} (hφ : SmoothChart φ) (hψ : SmoothChart ψ) {z : ℂ}
    (hz : z ∈ φ.target) (hz' : Φ (φ.symm z) ∈ ψ.source) :
    ContDiffAt ℝ ∞ (fun z => ψ (Φ (φ.symm z))) z ∧ ∀ v,
      fderiv ℝ (fun z => ψ (Φ (φ.symm z))) z (readE φ k.J z v) =
        readE ψ k'.J (ψ (Φ (φ.symm z))) (fderiv ℝ (fun z => ψ (Φ (φ.symm z))) z v) := by
  have hy := φ.map_target hz
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (φ.symm z) (dg Φ (φ.symm z)) :=
    (Φ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hφ.hasMFDerivAt_symm hy
  rw [φ.right_inv hz] at h3
  have h4 : HasFDerivAt (fun z => ψ (Φ (φ.symm z)))
      ((dc ψ (Φ (φ.symm z))).comp ((dg Φ (φ.symm z)).comp (dci φ (φ.symm z)))) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hψ.hasMFDerivAt hz').comp z (h1.comp z h3))
  refine ⟨?_, fun v => ?_⟩
  · rw [← contMDiffAt_iff_contDiffAt]
    have h5 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := by
      have := hφ.smooth_symm _ (φ.map_source hy)
      rwa [φ.right_inv hz] at this
    exact ContMDiffAt.comp z (hψ.smooth _ hz') (Φ.contMDiffAt.comp z h5)
  · rw [h4.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [readE_apply hz', hψ.dci_dc hz', readE]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hφ.dci_dc hy]
    exact congrArg _ (hΦ.apply _ _)

variable [FiniteDimensional ℝ W] {k k' : W → AlmostComplexStructure E2 Y.S} {g : W → Y.S → Y.S} {w₀ : W}

/-- **Families of isomorphisms are smooth at the nodal points.**  Let `k(w)`, `k'(w)` be smooth at `w₀`, let
`g_w : (S, k(w)) → (S, k'(w))` be isomorphisms and `g_{w₀} = id`.  If `(w, p) ↦ g_w(p)` is smooth at `(w₀, p)` for all `p` which
are not nodal, then it is smooth at `(w₀, p)` for all `p`. -/
theorem contMDiffAt_isomorphisms (hk : SmoothJ k w₀) (hk' : SmoothJ k' w₀)
    (hiso : ∀ᶠ w in 𝓝 w₀, ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k' w)), ∀ p, Φ.φ p = g w p)
    (h0 : ∀ p, g w₀ p = p)
    (hg : ∀ p ∉ nodalPts Y, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => g z.1 z.2) (w₀, p))
    (p : Y.S) : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × Y.S => g z.1 z.2) (w₀, p) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  by_cases hp : p ∈ nodalPts Y
  swap
  · exact hg p hp
  -- the points near `p` are not nodal
  have hiso' : ∀ᶠ p' in 𝓝 p, p' ≠ p → p' ∉ nodalPts Y := by
    have h1 : IsClosed (nodalPts Y \ {p}) := ((finite_nodalPts Y).subset sdiff_subset).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with p' h2 h3 h4 using h2 ⟨h4, h3⟩
  obtain ⟨φ, hφ, hpφ⟩ := exists_holChart Y (k w₀) p
  have hs := hφ.smoothChart
  have hcont : ContinuousAt (fun q : W × Y.S => g q.1 q.2) (w₀, p) := by
    refine continuousAt_of_punctured (φ := φ) hpφ ?_ h0 (hiso'.mono fun p' h h1 => (hg p' (h h1)).continuousAt)
      (hiso'.mono fun p' h h1 U hU => ?_)
    · filter_upwards [hiso] with w ⟨Φ, hΦ⟩
      have : g w = Φ.φ := funext fun p => (hΦ p).symm
      rw [this]; exact ⟨Φ.φ.continuous, Φ.φ.injective⟩
    · have h2 : (fun p => g w₀ p) = id := funext h0
      obtain ⟨G, hG, hG0, hG1⟩ := exists_inverse_family (F := fun q : W × Y.S => g q.1 q.2) (hg p' (h h1)) (by
        change Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => g w₀ p) p')
        rw [h2, mfderiv_id]; exact injective_id)
      simp only [h0] at hG hG0 hG1
      have h3 : ∀ᶠ z in 𝓝 (w₀, p'), G z ∈ U := hG.continuousAt.eventually (by rw [hG0]; exact hU)
      filter_upwards [h3, hG1] with z a1 a2 using ⟨_, a1, a2⟩
  -- the reading in the chart
  set z₀ := φ p with hz₀
  have hz₀t : z₀ ∈ φ.target := φ.map_source hpφ
  set f : W → ℂ → ℂ := fun w z => φ (g w (φ.symm z)) with hf
  have hf0 : ∀ z ∈ φ.target, f w₀ z = z := fun z hz => by rw [hf]; dsimp only; rw [h0, φ.right_inv hz]
  have hsy : ContinuousAt (fun q : W × ℂ => (q.1, φ.symm q.2)) (w₀, z₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := (w₀, z₀)) (g := φ.symm) (φ.continuousAt_symm hz₀t) continuousAt_snd)
  have hgs : ContinuousAt (fun q : W × ℂ => g q.1 (φ.symm q.2)) (w₀, z₀) :=
    ContinuousAt.comp (x := (w₀, z₀)) (g := fun q : W × Y.S => g q.1 q.2) (f := fun q : W × ℂ => (q.1, φ.symm q.2))
      (by dsimp only; rw [hz₀, φ.left_inv hpφ]; exact hcont) hsy
  have hval : g w₀ (φ.symm z₀) = p := by rw [h0, hz₀, φ.left_inv hpφ]
  have hsrc : ∀ᶠ q : W × ℂ in 𝓝 (w₀, z₀), g q.1 (φ.symm q.2) ∈ φ.source :=
    hgs.eventually (φ.open_source.mem_nhds (by dsimp only; rw [hval]; exact hpφ))
  have htgt : ∀ᶠ q : W × ℂ in 𝓝 (w₀, z₀), q.2 ∈ φ.target :=
    (continuousAt_snd (p := (w₀, z₀))).eventually (φ.open_target.mem_nhds hz₀t)
  have hslice : ∀ κ : W → AlmostComplexStructure E2 Y.S,
      ∀ᶠ q in 𝓝 (w₀, z₀), ContDiffAt ℝ ∞ (fun z => readE φ (κ q.1).J z) q.2 := fun κ => by
    filter_upwards [htgt] with q hq
    exact (SmoothField.contDiffOn (A := (κ q.1).J) (κ q.1).smooth hs).contDiffAt (φ.open_target.mem_nhds hq)
  have hsq : ∀ κ : W → AlmostComplexStructure E2 Y.S,
      ∀ᶠ q : W × ℂ in 𝓝 (w₀, z₀), ∀ a, readE φ (κ q.1).J q.2 (readE φ (κ q.1).J q.2 a) = -a := fun κ => by
    filter_upwards [htgt] with q hq a using readE_sq hs hq a
  have hread : ContDiffAt ℝ ∞ (fun q : W × ℂ => f q.1 q.2) (w₀, z₀) := by
    refine contDiffAt_infty.2 fun n => ?_
    refine contDiffAt_joint_punctured n (k := fun q => readE φ (k q.1).J q.2) (J := fun q => readE φ (k' q.1).J q.2)
      (contDiffAt_readE_family hφ hk hz₀t) (hslice k) (hsq k) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hf0 z₀ hz₀t]; exact contDiffAt_readE_family hφ hk' hz₀t
    · rw [hf0 z₀ hz₀t]; exact hslice k'
    · rw [hf0 z₀ hz₀t]; exact hsq k'
    · exact ContinuousAt.comp (x := (w₀, z₀)) (g := φ) (φ.continuousAt (by dsimp only; rw [hval]; exact hpφ)) hgs
    · have h2 : ContinuousAt φ.symm z₀ := φ.continuousAt_symm hz₀t
      rw [ContinuousAt, hz₀, φ.left_inv hpφ] at h2
      filter_upwards [φ.open_target.mem_nhds hz₀t, h2.eventually hiso'] with z hz h3 hzn
      have h4 := h3 fun h => hzn (by rw [hz₀, ← h, φ.right_inv hz])
      have hz' := φ.map_target hz
      rw [← contMDiffAt_iff_contDiffAt]
      have h5 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm z := by
        have := hs.smooth_symm _ (φ.map_source hz')
        rwa [φ.right_inv hz] at this
      have h6 : ContMDiffAt 𝓘(ℝ, W × ℂ) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ (fun q : W × ℂ => (q.1, φ.symm q.2)) (w₀, z) :=
        contDiff_fst.contMDiff.contMDiffAt.prodMk
          (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (w₀, z) h5 contDiff_snd.contMDiff.contMDiffAt)
      have h7 := ContMDiffAt.comp (w₀, z) (g := fun q : W × Y.S => g q.1 q.2) (hg _ h4) h6
      exact ContMDiffAt.comp (w₀, z) (g := φ) (by
        change ContMDiffAt _ _ _ _ (g w₀ (φ.symm z)); rw [h0]; exact hs.smooth _ hz') h7
    · filter_upwards [(continuousAt_fst (p := (w₀, z₀))).eventually hiso, hsrc, htgt] with q ⟨Φ, hΦ⟩ a1 a2
      have h8 := fderiv_read_diffeo (k := k q.1) (k' := k' q.1) (Φ := Φ.φ) Φ.holo hs hs a2 (by rw [hΦ]; exact a1)
      have h9 : (fun z => φ (Φ.φ (φ.symm z))) = f q.1 := funext fun z => by rw [hΦ]
      rw [h9, hΦ] at h8
      exact ⟨h8.1.of_le (by simp), h8.2⟩
  -- back to the surface
  have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × ℂ) ∞ (fun q : W × Y.S => (q.1, φ q.2)) (w₀, p) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (w₀, p) (hs.smooth _ hpφ) contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : W × Y.S => f q.1 (φ q.2)) (w₀, p) :=
    ContMDiffAt.comp (w₀, p) (g := fun q : W × ℂ => f q.1 q.2) hread.contMDiffAt h2
  have h4 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : W × Y.S => φ.symm (f q.1 (φ q.2))) (w₀, p) :=
    ContMDiffAt.comp (w₀, p) (g := φ.symm) (by
      change ContMDiffAt _ _ _ _ (f w₀ (φ p)); rw [hf0 _ hz₀t]
      exact hs.smooth_symm _ hz₀t) h3
  refine h4.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ q : W × Y.S in 𝓝 (w₀, p), g q.1 q.2 ∈ φ.source :=
    hcont.eventually (φ.open_source.mem_nhds (by dsimp only; rw [h0]; exact hpφ))
  filter_upwards [h5, (continuousAt_snd (p := (w₀, p))).eventually (φ.open_source.mem_nhds hpφ)] with q a1 a2
  change _ = φ.symm (φ (g q.1 (φ.symm (φ q.2))))
  rw [φ.left_inv a2, φ.left_inv a1]

/-- The isomorphisms close to the identity fix the nodal points. -/
lemma eventually_fix_nodal (hiso : ∀ᶠ w in 𝓝 w₀, ∃ Φ : (withJ Y (k w)).Iso (withJ Y (k' w)), ∀ p, Φ.φ p = g w p)
    (h0 : ∀ p, g w₀ p = p) (hg : ∀ p, ContinuousAt (fun z : W × Y.S => g z.1 z.2) (w₀, p)) :
    ∀ᶠ w in 𝓝 w₀, ∀ p ∈ nodalPts Y, g w p = p := by
  refine (Filter.eventually_all_finite (finite_nodalPts Y)).2 fun p hp => ?_
  have h1 : IsClosed (nodalPts Y \ {p}) := ((finite_nodalPts Y).subset sdiff_subset).isClosed
  have h2 : ContinuousAt (fun w => g w p) w₀ :=
    ContinuousAt.comp (g := fun q : W × Y.S => g q.1 q.2) (f := fun w => (w, p)) (hg p) (by fun_prop)
  filter_upwards [hiso, h2.eventually (h1.isOpen_compl.mem_nhds (by dsimp only; rw [h0]; exact fun h => h.2 rfl))] with w ⟨Φ, hΦ⟩ h3
  by_contra h4
  refine h3 ⟨?_, h4⟩
  rw [← hΦ]
  exact (nodalMap Φ ⟨p, hp⟩).2

end Surface

end GWMemoir.General
