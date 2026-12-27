import SFT.Building.IndexBundleTerm

/-!
# A frame of a bundle over the punctured surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `(P, K)` be a bundle over the punctured surface with limits at the punctures and values at the nodal points, and let `G y : F₀ → V_y` be complex linear isomorphisms, smooth off the points
of `W`, bounded with all derivatives at the ends and with values at the nodal points which agree for the two points of a pair.

* `SurfFrame`: such a frame `G` with the inverse `L`.
* `SurfFrame.mulSec`: `h ↦ G h` maps the sections of the trivial bundle bijectively to the sections of `(P, K)`.
* `SurfFrame.pull A`: the term `L (A G + ∂̄G)` on the trivial bundle; **`SurfFrame.cr_mul`**: `(∂̄ + A)(G h) = G (∂̄ + pull A) h`; **`SurfFrame.isZeroOrder_pull`**: it is a term of order zero.
* **`SurfFrame.index_pull`**: the operators `∂̄ + A` and `∂̄ + pull A` are Fredholm together and have the same index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-! ## 1. Derivatives -/

/-- **The product rule** for a map with values in linear maps. -/
lemma d_clm {G : X.S → E →L[ℝ] E'} {h : X.S → E} {y : X.S} (hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E') G y) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) h y) (w : E2) :
    X.d (fun z => G z (h z)) y w = X.d G y w (h y) + G y (X.d h y w) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
  have h2 := (hφ.d_vec hφ.1 hG).clm_apply (hφ.d_vec hφ.1 hh)
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E') (fun z => G z (h z)) y := hG.clm_apply hh
  have h5 := congrArg (fun T : ℂ →L[ℝ] E' => T (X.dφ φ y w)) ((hφ.d_vec hφ.1 h3).unique h2)
  simp only [ContinuousLinearMap.comp_apply, hφ.vec_dφ hφ.1, φ.left_inv hφ.1, _root_.add_apply, ContinuousLinearMap.flip_apply] at h5
  rw [h5, add_comm]

/-- The derivative on a coordinate vector field of a map which is smooth near a point. -/
lemma smooth_vec {g : X.S → E} {x y : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ g z) (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (c : ℂ) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => X.d g z (X.vec φ z c)) y := by
  have hy' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ g (φ.symm (φ y)) := by rw [φ.left_inv hys]; exact hg.self_of_nhds
  have h0 : ContDiffAt ℝ ∞ (fun w => g (φ.symm w)) (φ y) := contMDiffAt_iff_contDiffAt.1 (hy'.comp (φ y) (hφ.smooth_symm _ (φ.map_source hys)))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E) ∞ (fun z => fderiv ℝ (fun w => g (φ.symm w)) (φ z)) y :=
    (h0.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y (hφ.smooth y hys)
  refine (h1.clm_apply (contMDiffAt_const (c := c))).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hys, hg] with z hz hgz
  rw [(hφ.d_vec hz (hgz.mdifferentiableAt (by simp))).fderiv]; rfl

/-! ## 2. Frames over the punctured surface -/

variable {B : W.EndBundle F}

variable (B F₀) in
/-- **A complex frame of the bundle off the points of `W`**: `G y : F₀ → V_y` with the inverse `L y`; at the nodal points `G` and `L` have the limits `G x`, `L x`, of every class of the system,
and these agree at the two points of a pair. -/
structure SurfFrame where
  G : X.S → F₀ →L[ℝ] F
  L : X.S → F →L[ℝ] F₀
  G_coeff : W.IsCoeff G
  L_coeff : W.IsCoeff L
  inv : ∀ y ∉ W.pts, ∀ v, L y (G y v) = v
  proj : ∀ y ∉ W.pts, ∀ v, G y (L y v) = B.P y v
  cplx : ∀ y ∉ W.pts, ∀ v, B.K y (G y v) = G y (Complex.I • v)
  lim_G : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => G (X.polar φ p)) (G x)
  lim_L : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => L (X.polar φ p)) (L x)
  pair_G : ∀ x y, s(x, y) ∈ W.D → G x = G y
  pair_L : ∀ x y, s(x, y) ∈ W.D → L x = L y

/-- **Multiplication with a coefficient** which has values at the nodal points preserves the maps of level `m`. -/
theorem mul_maps {C : X.S → E →L[ℝ] E'} (hC : W.IsCoeff C)
    (hlim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => C (X.polar φ p)) (C x))
    (hp : ∀ x y, s(x, y) ∈ W.D → C x = C y) {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {h : X.S → E} (hh : h ∈ W.maps E ℓ hℓ m) : (fun y => C y (h y)) ∈ W.maps E' ℓ hℓ m := by
  obtain ⟨-, h2, h3, h4, h5⟩ := mem_maps.1 hh
  have c1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => C (X.polar φ p) (h (X.polar φ p))) (C x (h x)) := fun x hx => by
    by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, hφ, h6⟩ := h4 x hx
      refine ⟨φ, hφ, ((hC.bdd x hx φ hφ).mul_end h6).congr (s₁ := 0) fun p _ => ?_⟩
      rw [h2 x hΓ, map_zero, sub_zero, sub_zero]
    · obtain ⟨φ, hφ, h6⟩ := hlim x hx hΓ
      have h7 := (hC.bdd x hx φ hφ).mul_end (EndSystem.end_of_mem hh hx hφ)
      have h8 := (h6 (ℓ + m) m (by omega)).clm (ContinuousLinearMap.apply ℝ E' (h x))
      refine ⟨φ, hφ, (h7.add h8).congr (s₁ := 0) fun p _ => ?_⟩
      simp only [ContinuousLinearMap.apply_apply, map_sub]; abel
  have c2 : ∀ x ∉ W.pts, SobInvHloc (ℓ + m) (fun y => C y (h y)) x := fun x hx => by
    have : Nonempty X.S := ⟨x⟩
    exact sobInvHloc_mul (X := X.conn) ((EndSystem.eventually_notMem hx).mono fun z hz => hC.smooth z hz) (h5 x hx)
  exact mem_maps.2 ⟨continuous_of_classes hℓ c1 c2, fun x hx => by rw [h2 x hx, map_zero], fun x y hxy => by rw [h3 x y hxy, hp x y hxy], c1, c2⟩

namespace SurfFrame

variable (𝒢 : SurfFrame F₀ B)

lemma P_G {y : X.S} (hy : y ∉ W.pts) (v : F₀) : B.P y (𝒢.G y v) = 𝒢.G y v := by rw [← 𝒢.proj y hy, 𝒢.inv y hy]

lemma L_P {y : X.S} (hy : y ∉ W.pts) (v : F) : 𝒢.L y (B.P y v) = 𝒢.L y v := by rw [← 𝒢.proj y hy, 𝒢.inv y hy]

lemma L_K {y : X.S} (hy : y ∉ W.pts) (v : F) : 𝒢.L y (B.K y v) = Complex.I • 𝒢.L y v := by
  rw [← B.K_P y hy, ← 𝒢.proj y hy, 𝒢.cplx y hy, 𝒢.inv y hy]

variable {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}

theorem mul_secs {h : X.S → F₀} (hh : h ∈ (triv W F₀).secs ℓ hℓ m) : (fun y => 𝒢.G y (h y)) ∈ B.secs ℓ hℓ m :=
  ⟨mul_maps 𝒢.G_coeff 𝒢.lim_G 𝒢.pair_G hh.1, fun _ hy => 𝒢.P_G hy _⟩

theorem inv_secs {h : X.S → F} (hh : h ∈ B.secs ℓ hℓ m) : (fun y => 𝒢.L y (h y)) ∈ (triv W F₀).secs ℓ hℓ m :=
  ⟨mul_maps 𝒢.L_coeff 𝒢.lim_L 𝒢.pair_L hh.1, fun _ _ => rfl⟩

/-- **`h ↦ G h`** as a linear isomorphism of the spaces of sections of level `m`. -/
theorem exists_mulSec (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ T : (sec (isMatched_triv W F₀) ℓ hℓ) m ≃ₗ[ℝ] (sec hB ℓ hℓ) m,
    ∀ v y, y ∉ W.pts → sev hB hℓ m y (T v) = 𝒢.G y (sev (isMatched_triv W F₀) hℓ m y v) := by
  choose f hf using fun v : (sec (isMatched_triv W F₀) ℓ hℓ) m => exists_sec hB (𝒢.mul_secs (sev_mem (isMatched_triv W F₀) v))
  choose g hg using fun v : (sec hB ℓ hℓ) m => exists_sec (isMatched_triv W F₀) (𝒢.inv_secs (sev_mem hB v))
  refine ⟨{ toFun := f
            map_add' := fun v w => sev_inj hB fun y => by simp only [hf, map_add]
            map_smul' := fun c v => sev_inj hB fun y => by simp only [hf, map_smul, RingHom.id_apply]
            invFun := g
            left_inv := fun v => ?_
            right_inv := fun v => ?_ }, fun v y _ => hf v y⟩
  · exact sev_inj _ fun y => congrFun (maps_eq_of_off (sev_mem _ (g (f v))).1 (sev_mem _ v).1 fun y hy => by simp only [hg, hf]; exact 𝒢.inv y hy _) y
  · refine sev_inj _ fun y => congrFun (maps_eq_of_off (sev_mem _ (f (g v))).1 (sev_mem _ v).1 fun y hy => ?_) y
    simp only [hg, hf]
    rw [𝒢.proj y hy, sev_proj]

/-- **`ξ ↦ G ξ`** as a linear isomorphism of the spaces of forms of level `m`. -/
theorem exists_mulForm (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ T : ((triv W F₀).sp ℓ hℓ) m ≃ₗ[ℝ] (B.sp ℓ hℓ) m, ∀ v y, B.ev hℓ m y (T v) = 𝒢.G y ∘L (triv W F₀).ev hℓ m y v := by
  obtain ⟨f, hf⟩ := (triv W F₀).exists_mapOp B 𝒢.G_coeff (fun y hy v => (𝒢.cplx y hy v).symm) hℓ
  obtain ⟨g, hg⟩ := B.exists_mapOp (triv W F₀) 𝒢.L_coeff (fun y hy v => 𝒢.L_K hy v) hℓ
  have e1 : ∀ v, g m (f m v) = v := fun v => (triv W F₀).ev_inj fun y => by
    rw [hg, hf]
    by_cases hy : y ∈ W.pts
    · rw [((triv W F₀).ev_mem_forms v).1.zero y hy]; simp
    · ext w; exact 𝒢.inv y hy _
  have e2 : ∀ v, f m (g m v) = v := fun v => B.ev_inj fun y => by
    rw [hf, hg]
    by_cases hy : y ∈ W.pts
    · rw [(B.ev_mem_forms v).1.zero y hy]; simp
    · ext w
      change 𝒢.G y (𝒢.L y (B.ev hℓ m y v w)) = _
      rw [𝒢.proj y hy]
      have h1 := (B.ev_mem_forms v).1.anti y hy
      have h2 : B.ev hℓ m y v w = B.K y (B.ev hℓ m y v (X.j.J y w)) := by
        rw [h1, map_neg, B.K_K y hy, neg_neg]
        have h3 := h1 (X.j.J y w)
        rw [J_J, map_neg, h1, map_neg, B.K_K y hy, neg_neg, neg_inj] at h3
        exact h3
      rw [h2, B.P_K y hy]
  exact ⟨LinearEquiv.ofLinearMap ((f m : _ →L[ℝ] _) : _ →ₗ[ℝ] _) ((g m : _ →L[ℝ] _) : _ →ₗ[ℝ] _) (LinearMap.ext e2) (LinearMap.ext e1), fun v y => hf m v y⟩

/-! ## 3. The operator in the frame -/

/-- `∂̄G`, applied to constant vectors. -/
def dG (y : X.S) : F₀ →L[ℝ] E2 →L[ℝ] F :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.compL ℝ E2 F F (B.P y) ∘L (X.d 𝒢.G y).flip + ContinuousLinearMap.compL ℝ E2 F F (B.K y) ∘L (X.d 𝒢.G y ∘L X.j.J y).flip)

lemma dG_apply (y : X.S) (v : F₀) (w : E2) : 𝒢.dG y v w = (1 / 2 : ℝ) • (B.P y (X.d 𝒢.G y w v) + B.K y (X.d 𝒢.G y (X.j.J y w) v)) := rfl

/-- **The term `L (A G + ∂̄G)`** on the trivial bundle. -/
def pull (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (y : X.S) : F₀ →L[ℝ] E2 →L[ℝ] F₀ := ContinuousLinearMap.compL ℝ E2 F F₀ (𝒢.L y) ∘L (A y ∘L 𝒢.G y + 𝒢.dG y)

variable {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

lemma pull_apply (y : X.S) (v : F₀) (w : E2) : 𝒢.pull A y v w = 𝒢.L y (A y (𝒢.G y v) w + 𝒢.dG y v w) := rfl

lemma dG_anti {y : X.S} (hy : y ∉ W.pts) (v : F₀) (w : E2) : 𝒢.dG y v (X.j.J y w) = -B.K y (𝒢.dG y v w) := by
  rw [dG_apply, dG_apply, J_J, map_smul, map_add, B.K_P y hy, B.K_K y hy, map_neg, _root_.neg_apply, map_neg, ← smul_neg]
  congr 1; abel

lemma smooth_G {y : X.S} (hy : y ∉ W.pts) : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ 𝒢.G z :=
  (EndSystem.eventually_notMem hy).mono fun z hz => 𝒢.G_coeff.smooth z hz

/-- **`(∂̄ + A)(G h) = G (∂̄ + pull A) h`.** -/
theorem cr_mul (hA : B.IsZeroOrder A) {h : X.S → F₀} {y : X.S} (hy : y ∉ W.pts) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀) h y) :
    B.cr A (fun z => 𝒢.G z (h z)) y = 𝒢.G y ∘L (triv W F₀).cr (𝒢.pull A) h y := by
  have hG := (𝒢.smooth_G hy).self_of_nhds.mdifferentiableAt (by simp)
  have hP : ∀ u v, B.P y (A y u v) = A y u v := fun u v => by
    have h1 : A y u v = B.K y (A y u (X.j.J y v)) := by
      have h2 := hA.anti y hy u (X.j.J y v)
      rw [J_J, map_neg, neg_inj] at h2
      exact h2
    rw [h1, B.P_K y hy]
  ext w
  rw [cr_off A _ hy, ContinuousLinearMap.comp_apply, cr_off (𝒢.pull A) _ hy, _root_.add_apply, _root_.add_apply, dbar_apply B _ hy, dbar_apply (triv W F₀) _ hy, d_clm hG hh, d_clm hG hh,
    pull_apply, map_add (𝒢.G y), 𝒢.proj y hy, map_add (B.P y) (A y _ w), hP, dG_apply, triv_P, triv_K]
  simp only [map_add, map_smul, B.P_P y hy, B.P_K y hy, 𝒢.P_G hy, 𝒢.cplx y hy, smul_add]
  abel

/-! ## 4. The term in the frame is of order zero -/

/-- The value of `pull A` on `∂_s`, in polar coordinates. -/
theorem pull_ds {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 →
    𝒢.L (X.polar φ p) ∘L ((ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) ∘L 𝒢.G (X.polar φ p) +
      (1 / 2 : ℝ) • (B.P (X.polar φ p) ∘L fderiv ℝ (fun q => 𝒢.G (X.polar φ q)) p (1, 0) + B.K (X.polar φ p) ∘L fderiv ℝ (fun q => 𝒢.G (X.polar φ q)) p (0, 1))) =
    ContinuousLinearMap.apply ℝ F₀ (X.ds φ (X.polar φ p)) ∘L 𝒢.pull A (X.polar φ p) := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨s, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hs p hp
  obtain ⟨h3, h4⟩ := hφ.fderiv_st h1 ((𝒢.smooth_G h2).self_of_nhds.mdifferentiableAt (by simp))
  rw [h3, h4]; rfl

theorem isZeroOrder_pull (hA : B.IsZeroOrder A) : (triv W F₀).IsZeroOrder (𝒢.pull A) := by
  refine ⟨fun y hy u v => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [pull_apply, pull_apply, 𝒢.dG_anti hy, hA.anti y hy, ← neg_add, ← map_add, map_neg, 𝒢.L_K hy]; rfl
  · obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [h1, EndSystem.eventually_notMem hy, φ.open_source.eventually_mem hφ.1] with z hz hzW hzs
    have h2 := (hz.clm_comp (𝒢.G_coeff.smooth z hzW)).add ((contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((B.P_coeff.smooth z hzW).clm_comp (smooth_vec (𝒢.smooth_G hzW) hφ hzs 1)).add ((B.K_coeff.smooth z hzW).clm_comp (smooth_vec (𝒢.smooth_G hzW) hφ hzs Complex.I))))
    refine ((𝒢.L_coeff.smooth z hzW).clm_comp h2).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hzs] with w hw
    ext1 u
    change 𝒢.pull A w u (X.vec φ w 1) = _
    rw [pull_apply, dG_apply, hφ.J_vec hw, mul_one]; rfl
  · by_cases hΓ : x ∈ W.Γ
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := 𝒢.pull_ds (A := A) hφ
      have bG := 𝒢.G_coeff.bdd x hx φ hφ
      have b1 := (hA.bdd_any hx hφ).bilin (ContinuousLinearMap.compL ℝ F₀ F F) bG
      have b2 := (B.P_coeff.bdd x hx φ hφ).bilin (ContinuousLinearMap.compL ℝ F₀ F F) (bG.fderiv_end (1, 0)).1
      have b3 := (B.K_coeff.bdd x hx φ hφ).bilin (ContinuousLinearMap.compL ℝ F₀ F F) (bG.fderiv_end (0, 1)).1
      have b4 := (𝒢.L_coeff.bdd x hx φ hφ).bilin (ContinuousLinearMap.compL ℝ F₀ F F₀) (b1.add ((b2.add b3).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (F₀ →L[ℝ] F))))
      exact ⟨φ, hφ, b4.congr hs, fun h => absurd hΓ h⟩
    · obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
      obtain ⟨φ', hφ', h3⟩ := 𝒢.lim_G x hx hΓ
      obtain ⟨s, hs⟩ := 𝒢.pull_ds (A := A) hφ
      have hw : ∀ m, 0 ≤ W.w m x := fun m => (W.w_pos m x).le
      have bG := 𝒢.G_coeff.bdd x hx φ hφ
      have aG : Asy (fun m => W.w m x) (fun p => 𝒢.G (X.polar φ p)) fun _ => 𝒢.G x :=
        ⟨bG, .const _, fun k m => P1WiEnd.mono (Nat.le_add_right k 2) (NodedSurface.endClass_change hφ' hφ (h3 (k + 2) m (by omega)))⟩
      have aA : Asy (fun m => W.w m x) (fun p => ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p)) fun _ => 0 :=
        ⟨h1, .const _, fun k m => (h2 hΓ k m).congr (s₁ := 0) fun p _ => (sub_zero _).symm⟩
      have aP : Asy (fun m => W.w m x) (fun p => B.P (X.polar φ p)) fun p => B.P (X.polar φ p) := .refl hw (B.P_coeff.bdd x hx φ hφ)
      have aK : Asy (fun m => W.w m x) (fun p => B.K (X.polar φ p)) fun p => B.K (X.polar φ p) := .refl hw (B.K_coeff.bdd x hx φ hφ)
      have aL : Asy (fun m => W.w m x) (fun p => 𝒢.L (X.polar φ p)) fun p => 𝒢.L (X.polar φ p) := .refl hw (𝒢.L_coeff.bdd x hx φ hφ)
      obtain ⟨d1, d2⟩ := aG.fderiv
      have key := (aL.comp ((aA.comp aG).add (((aP.comp d1).add (aK.comp d2)).smul (1 / 2)))).congr (s := s) hs (f₀' := fun _ => 0) fun p _ => by
        ext v; simp
      exact ⟨φ, hφ, key.bdd, fun _ k m => (key.cls k m).congr (s₁ := 0) fun p _ => sub_zero _⟩

/-! ## 5. The index -/

/-- Operators which are carried to each other by isomorphisms have the same index. -/
theorem _root_.SFT.index_eq_of_equiv {E₁ E₂ G₁ G₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (S : E₁ ≃ₗ[ℝ] E₂) (T : G₁ ≃ₗ[ℝ] G₂) {D₁ : E₁ →L[ℝ] G₁} {D₂ : E₂ →L[ℝ] G₂} (h : ∀ v, D₂ (S v) = T (D₁ v)) :
    fredholmIndex D₂ = fredholmIndex D₁ := by
  have e1 : (LinearMap.ker (D₁ : E₁ →ₗ[ℝ] G₁)).map (S : E₁ →ₗ[ℝ] E₂) = LinearMap.ker (D₂ : E₂ →ₗ[ℝ] G₂) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : D₁ v = 0 := hv
      change D₂ (S v) = 0
      rw [h, hv', map_zero]
    · intro hw
      have hw' : D₂ w = 0 := hw
      refine ⟨S.symm w, ?_, S.apply_symm_apply w⟩
      have h1 := h (S.symm w)
      rw [S.apply_symm_apply, hw'] at h1
      exact T.map_eq_zero_iff.1 h1.symm
  have e2 : (LinearMap.range (D₁ : E₁ →ₗ[ℝ] G₁)).map (T : G₁ →ₗ[ℝ] G₂) = LinearMap.range (D₂ : E₂ →ₗ[ℝ] G₂) := by
    ext w
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨S v, h v⟩
    · rintro ⟨v, rfl⟩
      exact ⟨D₁ (S.symm v), ⟨_, rfl⟩, by rw [← S.apply_symm_apply v]; simpa using (h (S.symm v)).symm⟩
  have f1 := (S.submoduleMap (LinearMap.ker (D₁ : E₁ →ₗ[ℝ] G₁))).finrank_eq
  have f2 := (Submodule.Quotient.equiv _ _ T e2).finrank_eq
  rw [e1] at f1
  rw [fredholmIndex, fredholmIndex]
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) f1.symm f2.symm

/-- **The index does not change if the operator is read in a frame over the punctured surface.** -/
theorem index_pull (hA : B.IsZeroOrder A) (hB : B.IsMatched)
    {D : ScOperator (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)} {D₀ : ScOperator (sec (isMatched_triv W F₀) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((triv W F₀).sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD₀ : ∀ m v y, (triv W F₀).ev hℓ m y (D₀ m v) = (triv W F₀).cr (𝒢.pull A) (fun z => sev (isMatched_triv W F₀) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) :
    fredholmIndex (D m) = fredholmIndex (D₀ m) := by
  obtain ⟨S, hS⟩ := 𝒢.exists_mulSec hB (hℓ.trans (Nat.le_succ ℓ)) m
  obtain ⟨T, hT⟩ := 𝒢.exists_mulForm hℓ m
  refine index_eq_of_equiv S T fun v => B.ev_inj fun y => ?_
  rw [hD, hT, hD₀]
  by_cases hy : y ∈ W.pts
  · rw [cr_pt A _ hy, cr_pt (𝒢.pull A) _ hy]; simp
  · rw [← 𝒢.cr_mul hA hy (mdiff_of_maps (by omega) (sev_mem (isMatched_triv W F₀) v).1 hy)]
    have h1 : (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (S v)) =ᶠ[𝓝 y] fun z => 𝒢.G z (sev (isMatched_triv W F₀) (hℓ.trans (Nat.le_succ ℓ)) m z v) :=
      (EndSystem.eventually_notMem hy).mono fun z hz => hS v z hz
    have h2 : X.d (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (S v)) y = X.d (fun z => 𝒢.G z (sev (isMatched_triv W F₀) (hℓ.trans (Nat.le_succ ℓ)) m z v)) y := h1.mfderiv_eq
    rw [cr_off A _ hy, cr_off A _ hy, dbar, dbar, if_neg hy, if_neg hy, h2, hS v y hy]

end SurfFrame

end SFT.EndSystem.EndBundle
