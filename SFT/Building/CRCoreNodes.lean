import SFT.Building.CRFirstOrder
import SFT.Orbit.CauchyRiemannOrbit
import SFT.Building.SmoothLevels
import SFT.Building.EndForms

/-!
# The Cauchy–Riemann operator on the core and at the free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1 and §18.3; Hofer–Wysocki–Zehnder,
*Applications of Polyfold Theory I*, §4.3 and §4.4. The maps `h` are in the space `W.sp F (ℓ+1)` of a noded surface with weights at the points of
`W` (`SFT/Building/EndSpaces.lean`), the values are in `W'.sp G ℓ`, `ℓ ≥ 2`; the operators are multiplied by a cut-off function `κ` with support
in a disc. `W'` can have other points and weights than `W`, for example no condition at the nodes.

* `crExpr`: `½ [D + J ∘ D ∘ A]`. **`exists_coreOp`**: on a disc in the core, `(v, h) ↦ κ ½ [Dw + J(v, w) ∘ Dw ∘ A(v)]`, `w = q_v + h`, with a complex
  structure `A(v)` on the domain and a map `q_v` which depend smoothly on `v` in a finite-dimensional space, is `C^∞` on every level.
  **`exists_coreOp_mfderiv`**: the same with the derivative `T_y w` on the tangent space of the surface.
* **`lin_coreOp`**: the linearization, `κ ½ [Dk + J(w₀) Dk A + (∂_w J(w₀) k) Dw₀ A]`.
* `endRd`, `punctMap`, `punctExpr`: a map near a puncture in the coordinates `(s, t)`. **`exists_punctureOp`**: the operator
  `κ ½ [∂_s w + J(v, w̄) ∂_t w]`, `w = (T s + c, q̄(v, t)) + h - h(x)`, `s ≥ 0` or `s ≤ 0`, is `C^∞` from `H^{ℓ+1+m,δ_m}` to `H^{ℓ+m,δ_m}`.
  `punctExpr_eq`: the formula; **`lin_punctureOp`**: the linearization, for `h₀ = 0` equal to `κ ½ [∂_s + J(q̄) ∂_t + S(t)]`.
* `exists_coreOp_cover`, `exists_punctureOp_cover`: all assumptions hold for the charts and the cut-off functions of the covering used in the
  definition of the space, on every surface.

The contraction estimate `N(v, h₀ + k) - N(v, h₀ + k') = 𝓛(k - k') + e`, `‖e‖_m ≤ ε ‖k - k'‖_m`, follows for these operators from
`SmoothLevels.contraction`, with `𝓛 = SmoothLevels.lin`, whose values are given here. The nodes are in `SFT/Building/CRNodes.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit

noncomputable section

namespace SFT.EndSystem

/-! ## 1. The core -/

section Core

variable {X : NodedSurface} {W W' : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The Cauchy–Riemann expression in a coordinate**: `½ [D + J ∘ D ∘ A]` for the value `D` of the derivative of the map, `J` of the
almost complex structure of the target at the value of the map, and `A` of the complex structure of the domain. -/
def crExpr (J : F →L[ℝ] F) (A : ℂ →L[ℝ] ℂ) (D : ℂ →L[ℝ] F) : ℂ →L[ℝ] F := (1 / 2 : ℝ) • (D + J.comp (D.comp A))

lemma crExpr_apply (J : F →L[ℝ] F) (A : ℂ →L[ℝ] ℂ) (D : ℂ →L[ℝ] F) (c : ℂ) : crExpr J A D c = (1 / 2 : ℝ) • (D c + J (D (A c))) := rfl

/-- The derivative in the second variable is smooth. -/
lemma contDiffOn_fderiv_snd {O : Set P} (hO : IsOpen O) {U : Set ℂ} (hU : IsOpen U) {q : P × ℂ → F} (hq : ContDiffOn ℝ ∞ q (O ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun x : P × ℂ => fderiv ℝ (fun z => q (x.1, z)) x.2) (O ×ˢ U) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ q) (O ×ˢ U) := hq.fderiv_of_isOpen (hO.prod hU) (by simp)
  refine (h1.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ P ℂ))).congr fun x hx => ?_
  have h2 : HasFDerivAt q (fderiv ℝ q x) (x.1, x.2) :=
    ((hq.contDiffAt ((hO.prod hU).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact (h2.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv

/-- **The Cauchy–Riemann operator on the core**, on a disc `φ` without weights, multiplied by a cut-off function `κ`:

`(p, h) ↦ κ(z) ½ [D_z w + J(p, w(z)) ∘ D_z w ∘ A(p, z)]`, `w = q(p, ·) + h ∘ φ⁻¹`, `z = φ(y)`,

where `q` is the center map, `J` a smooth family of fields of endomorphisms of `F` and `A(p, ·)` a smooth family of complex structures on
the domain in the coordinate `φ`. It maps `H^{ℓ+1+m}` to `H^{ℓ+m}`, for `ℓ ≥ 2`, and is `C^∞` on every level, jointly in `p` and `h`. -/
theorem exists_coreOp (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) (h' : W'.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W'.IsCut x κ) (hκ0 : κ 0 = 0)
    {O : Set P} (hO : IsOpen O) {q : P × ℂ → F} (hq : ContDiffOn ℝ ∞ q (O ×ˢ φ.target))
    {J : P × F → F →L[ℝ] F} (hJ : ContDiffOn ℝ ∞ J (O ×ˢ univ)) {A : P × ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A (O ×ˢ φ.target)) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (by omega)) m → (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) m, SmoothLevels (W.sp F (ℓ + 1) (by omega)) (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) O N ∧
      ∀ m, ∀ p ∈ O, ∀ u, (∀ y ∈ φ.source, W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) =
        κ (φ y) • crExpr (J (p, q (p, φ y) + W.ev F (by omega) m y u)) (A (p, φ y))
          (fderiv ℝ (fun z => q (p, z) + W.rd (by omega) φ u z) (φ y))) ∧
        ∀ y ∉ φ.source, W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) = 0 := by
  have hU := φ.open_target
  let g : P × ℂ × F × (ℂ →L[ℝ] F) → ℂ →L[ℝ] F := fun s =>
    crExpr (J (s.1, q (s.1, s.2.1) + s.2.2.1)) (A (s.1, s.2.1)) (fderiv ℝ (fun z => q (s.1, z)) s.2.1 + s.2.2.2)
  have h1 : ContDiffOn ℝ ∞ (fun s : P × ℂ × F × (ℂ →L[ℝ] F) => (s.1, s.2.1)) (O ×ˢ φ.target ×ˢ univ) := by fun_prop
  have hm : MapsTo (fun s : P × ℂ × F × (ℂ →L[ℝ] F) => (s.1, s.2.1)) (O ×ˢ φ.target ×ˢ univ) (O ×ˢ φ.target) := fun s hs => ⟨hs.1, hs.2.1⟩
  have hg : ContDiffOn ℝ ∞ g (O ×ˢ φ.target ×ˢ univ) := by
    have h2 : ContDiffOn ℝ ∞ (fun s : P × ℂ × F × (ℂ →L[ℝ] F) => J (s.1, q (s.1, s.2.1) + s.2.2.1)) (O ×ˢ φ.target ×ˢ univ) :=
      hJ.comp (contDiffOn_fst.prodMk ((hq.comp h1 hm).add (by fun_prop))) fun s hs => ⟨hs.1, mem_univ _⟩
    have h3 : ContDiffOn ℝ ∞ (fun s : P × ℂ × F × (ℂ →L[ℝ] F) => fderiv ℝ (fun z => q (s.1, z)) s.2.1 + s.2.2.2) (O ×ˢ φ.target ×ˢ univ) :=
      ((contDiffOn_fderiv_snd hO hU hq).comp h1 hm).add (by fun_prop)
    exact (h3.add (h2.clm_comp (h3.clm_comp (hA.comp h1 hm)))).const_smul (1 / 2 : ℝ)
  obtain ⟨N, h2, h3⟩ := exists_firstOrder hℓ h h' hκ hκ0 hO hg
  refine ⟨N, ⟨h2, fun m p hp u => ev_injective fun y => ?_⟩, fun m p hp u => ⟨fun y hy => ?_, (h3 m p hp u).2⟩⟩
  · rw [ev_toBase]
    by_cases hy : y ∈ φ.source
    · have e : W.rd (show 2 ≤ ℓ + 1 by omega) φ (m := 0) ((W.sp F (ℓ + 1) (by omega)).toBase m u) = W.rd (by omega) φ u :=
        funext fun z => rd_toBase u z
      rw [(h3 m p hp u).1 y hy, (h3 0 p hp _).1 y hy, e]
    · rw [(h3 m p hp u).2 y hy, (h3 0 p hp _).2 y hy]
  rw [(h3 m p hp u).1 y hy]
  by_cases hκy : κ (φ y) = 0
  · rw [hκy, zero_smul, zero_smul]
  refine congrArg (κ (φ y) • ·) ?_
  have hyW : φ.symm (φ y) ∉ W.pts := fun hcon => hκy (by
    rw [φ.left_inv hy] at hcon
    have h4 : ‖φ y‖ ≤ 1 := by
      by_contra h5
      exact hκy (hκ.zero _ (not_le.1 h5).le)
    rw [h.sep y hcon hy h4, h.hol.2.1, hκ0])
  have h4 : DifferentiableAt ℝ (fun z => q (p, z)) (φ y) :=
    ((hq.contDiffAt ((hO.prod hU).mem_nhds ⟨hp, φ.map_source hy⟩)).comp (φ y) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h5 := (contDiffAt_rd (hℓ := show 2 ≤ ℓ + 1 by omega) h.hol (by omega) u (φ.map_source hy) hyW).differentiableAt one_ne_zero
  have h6 : W.rd (show 2 ≤ ℓ + 1 by omega) φ u (φ y) = W.ev F (by omega) m y u := by rw [rd, φ.left_inv hy]
  have h7 : fderiv ℝ (fun z => q (p, z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (φ y) = _ := fderiv_add h4 h5
  rw [h7, ← h6]

/-- **The Cauchy–Riemann operator on the core, without coordinates**: `(p, h) ↦ κ(φ(y)) ½ [T_y w + J(p, w(y)) ∘ T_y w ∘ j(p)_y]`, `w = q(p, ·) + h`,
as a map on the tangent space, read in the frame `T φ⁻¹ : ℂ → T_yS` of the coordinate; `j(p)` is a family of endomorphisms of the
tangent spaces of `S`, given in the coordinate by a smooth family `A`. -/
theorem exists_coreOp_mfderiv (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) (h' : W'.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W'.IsCut x κ) (hκ0 : κ 0 = 0)
    {O : Set P} (hO : IsOpen O) {q : P → X.S → F} (hq : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) ∞ (fun s : P × X.S => q s.1 s.2) (O ×ˢ φ.source))
    {J : P × F → F →L[ℝ] F} (hJ : ContDiffOn ℝ ∞ J (O ×ˢ univ)) {A : P × ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A (O ×ˢ φ.target))
    {j : P → X.S → E2 →L[ℝ] E2}
    (hj : ∀ p ∈ O, ∀ y ∈ φ.source, ∀ c : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) : ℂ →L[ℝ] E2) (A (p, φ y) c) =
      j p y ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) : ℂ →L[ℝ] E2) c)) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (by omega)) m → (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) m, SmoothLevels (W.sp F (ℓ + 1) (by omega)) (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) O N ∧
      ∀ m, ∀ p ∈ O, ∀ u, (∀ y ∈ φ.source, ∀ c : ℂ, W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) c =
        let w : X.S → F := fun y => q p y + W.ev F (by omega) m y u
        let D : E2 →L[ℝ] F := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) w y
        let c' : E2 := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) : ℂ →L[ℝ] E2) c
        κ (φ y) • (1 / 2 : ℝ) • (D c' + J (p, w y) (D (j p y c')))) ∧
        ∀ y ∉ φ.source, W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) = 0 := by
  have hq' : ContDiffOn ℝ ∞ (fun s : P × ℂ => q s.1 (φ.symm s.2)) (O ×ˢ φ.target) := by
    rintro ⟨p, z⟩ hs
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    have h1 : ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, E2) ∞ (fun s : P × ℂ => φ.symm s.2) (p, z) :=
      ContMDiffAt.comp (g := φ.symm) (I' := 𝓘(ℝ, ℂ)) (p, z) (h.hol.smooth_symm z hs.2) contDiff_snd.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := fun s : P × X.S => q s.1 s.2) (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (p, z)
      (hq.contMDiffAt ((hO.prod φ.open_source).mem_nhds ⟨hs.1, φ.map_target hs.2⟩)) (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
  obtain ⟨N, h1, h2⟩ := exists_coreOp hℓ h h' hκ hκ0 hO hq' hJ hA
  refine ⟨N, h1, fun m p hp u => ⟨fun y hy c => ?_, (h2 m p hp u).2⟩⟩
  rw [(h2 m p hp u).1 y hy]
  let w : X.S → F := fun y => q p y + W.ev F (show 2 ≤ ℓ + 1 by omega) m y u
  let D : E2 →L[ℝ] F := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) w y
  let c' : E2 := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) : ℂ →L[ℝ] E2) c
  change _ = κ (φ y) • (1 / 2 : ℝ) • (D c' + J (p, w y) (D (j p y c')))
  by_cases hκy : κ (φ y) = 0
  · rw [hκy, zero_smul, zero_smul]; rfl
  have hyW : y ∉ W.pts := fun hcon => hκy (by
    have h4 : ‖φ y‖ ≤ 1 := by
      by_contra h5
      exact hκy (hκ.zero _ (not_le.1 h5).le)
    rw [h.sep y hcon hy h4, h.hol.2.1, hκ0])
  -- the map is differentiable at `y`
  have h3 : ContDiffAt ℝ 1 (fun z => q p (φ.symm z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (φ y) :=
    (((hq'.contDiffAt ((hO.prod φ.open_target).mem_nhds ⟨hp, φ.map_source hy⟩)).comp (φ y) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).add
      (contDiffAt_rd h.hol (by omega) u (φ.map_source hy) (by rwa [φ.left_inv hy]))
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) w y := by
    have h5 := (h3.differentiableAt one_ne_zero).mdifferentiableAt.comp y ((h.hol.smooth y hy).mdifferentiableAt (by simp))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    simp only [w, comp_apply, rd, φ.left_inv hz]
  obtain ⟨V, hV⟩ : ∃ V : ℂ →L[ℝ] E2, V = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ y) := ⟨_, rfl⟩
  have h5 : HasFDerivAt (fun z => q p (φ.symm z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (D.comp V) (φ y) := by
    have h6 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, F) w (φ.symm (φ y)) D := by rw [φ.left_inv hy]; exact h4.hasMFDerivAt
    have h7 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (fun z => q p (φ.symm z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (φ y) (D.comp V) := by
      rw [hV]
      exact h6.comp (φ y) ((h.hol.smooth_symm _ (φ.map_source hy)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact h7.hasFDerivAt
  have h6 : fderiv ℝ (fun z => q p (φ.symm z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (φ y) = D.comp V := HasFDerivAt.fderiv (𝕜 := ℝ) h5
  have h7 : c' = V c := by rw [hV]; rfl
  have h8 : V (A (p, φ y) c) = j p y (V c) := by rw [hV]; exact hj p hp y hy c
  change (κ (φ y) • crExpr (J (p, q p (φ.symm (φ y)) + W.ev F (show 2 ≤ ℓ + 1 by omega) m y u)) (A (p, φ y))
    (fderiv ℝ (fun z => q p (φ.symm z) + W.rd (show 2 ≤ ℓ + 1 by omega) φ u z) (φ y))) c = _
  rw [h6, _root_.smul_apply, crExpr_apply, h7, φ.left_inv hy, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h8]

/-- An element of the dual read on the linearization. -/
lemma _root_.SFT.SmoothLevels.hasDerivAt_read {X₁ Y₁ : ScBanach} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set P}
    {N : ∀ m, P × X₁ m → Y₁ m} (h : SmoothLevels X₁ Y₁ O N) (hO : IsOpen O) {p₀ : P} (hp : p₀ ∈ O) {h₀ : X₁ 0}
    (hh : ∀ m, h₀ ∈ range (X₁.toBase m)) (m : ℕ) {u : X₁ m} (hu : X₁.toBase m u = h₀) (k : X₁ m) (L : Y₁ m →L[ℝ] G) :
    HasDerivAt (fun t : ℝ => L (N m (p₀, u + t • k))) (L (h.lin hO hp hh m k)) 0 :=
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.hasDerivAt_lin hO hp hh m hu k)

/-- **The linearization of the Cauchy–Riemann operator on the core** at `(p₀, h₀)`, `w₀ = q(p₀, ·) + h₀`, in the direction of `k`:

`κ ½ [Dk + J(p₀, w₀) ∘ Dk ∘ A + (∂_w J(p₀, w₀) k) ∘ Dw₀ ∘ A]`. -/
theorem lin_coreOp (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W'.IsCut x κ) (hκ0 : κ 0 = 0)
    {O : Set P} (hO : IsOpen O) {q : P × ℂ → F} (hq : ContDiffOn ℝ ∞ q (O ×ˢ φ.target))
    {J : P × F → F →L[ℝ] F} (hJ : ContDiffOn ℝ ∞ J (O ×ˢ univ)) {A : P × ℂ → ℂ →L[ℝ] ℂ}
    {N : ∀ m, P × (W.sp F (ℓ + 1) (by omega)) m → (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) m}
    (hN : SmoothLevels (W.sp F (ℓ + 1) (by omega)) (W'.sp (ℂ →L[ℝ] F) ℓ hℓ) O N)
    (hval : ∀ m, ∀ p ∈ O, ∀ u, ∀ y ∈ φ.source, W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) =
        κ (φ y) • crExpr (J (p, q (p, φ y) + W.ev F (by omega) m y u)) (A (p, φ y))
          (fderiv ℝ (fun z => q (p, z) + W.rd (by omega) φ u z) (φ y)))
    {p₀ : P} (hp : p₀ ∈ O) {h₀ : (W.sp F (ℓ + 1) (Nat.le_succ_of_le hℓ)) 0}
    (hh : ∀ m, h₀ ∈ range ((W.sp F (ℓ + 1) (Nat.le_succ_of_le hℓ)).toBase m))
    (m : ℕ) (k : (W.sp F (ℓ + 1) (by omega)) m) {y : X.S} (hy : y ∈ φ.source) :
    let w : ℂ → F := fun z => q (p₀, z) + W.rd (by omega) φ h₀ z
    W'.ev (ℂ →L[ℝ] F) hℓ m y (hN.lin hO hp hh m k) = κ (φ y) • (crExpr (J (p₀, w (φ y))) (A (p₀, φ y)) (fderiv ℝ (W.rd (by omega) φ k) (φ y)) +
      (1 / 2 : ℝ) • (fderiv ℝ (fun f => J (p₀, f)) (w (φ y)) (W.ev F (by omega) m y k)).comp ((fderiv ℝ w (φ y)).comp (A (p₀, φ y)))) := by
  intro w
  have hℓ1 : 2 ≤ ℓ + 1 := by omega
  obtain ⟨u, hu⟩ := hh m
  have h1 := hN.hasDerivAt_read hO hp hh m hu k (W'.ev (ℂ →L[ℝ] F) hℓ m y)
  by_cases hκy : κ (φ y) = 0
  · have h2 : HasDerivAt (fun t : ℝ => W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p₀, u + t • k))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ →L[ℝ] F)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        change W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p₀, u + t • k)) = 0
        rw [hval m p₀ hp _ y hy, hκy, zero_smul])
    rw [hκy, zero_smul]; exact h1.unique h2
  have hyW : φ.symm (φ y) ∉ W.pts := fun hcon => hκy (by
    rw [φ.left_inv hy] at hcon
    have h4 : ‖φ y‖ ≤ 1 := by
      by_contra h5
      exact hκy (hκ.zero _ (not_le.1 h5).le)
    rw [h.sep y hcon hy h4, h.hol.2.1, hκ0])
  have hr : ∀ v : (W.sp F (ℓ + 1) hℓ1) m, DifferentiableAt ℝ (W.rd hℓ1 φ v) (φ y) := fun v =>
    (contDiffAt_rd (hℓ := hℓ1) h.hol (by omega) v (φ.map_source hy) hyW).differentiableAt one_ne_zero
  have hqd : DifferentiableAt ℝ (fun z => q (p₀, z)) (φ y) :=
    ((hq.contDiffAt ((hO.prod φ.open_target).mem_nhds ⟨hp, φ.map_source hy⟩)).comp (φ y) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have hw : w = fun z => q (p₀, z) + W.rd hℓ1 φ u z := funext fun z => by
    change q (p₀, z) + W.rd hℓ1 φ h₀ z = _
    rw [← hu, rd_toBase]
  have hwy : w (φ y) = q (p₀, φ y) + W.ev F hℓ1 m y u := by rw [hw]; simp only [rd, φ.left_inv hy]
  have hwd : DifferentiableAt ℝ w (φ y) := by rw [hw]; exact hqd.add (hr u)
  -- the derivative of the map along the line
  have h3 : ∀ t : ℝ, fderiv ℝ (fun z => q (p₀, z) + W.rd hℓ1 φ (u + t • k) z) (φ y) = fderiv ℝ w (φ y) + t • fderiv ℝ (W.rd hℓ1 φ k) (φ y) :=
    fun t => by
      have e : (fun z => q (p₀, z) + W.rd hℓ1 φ (u + t • k) z) = fun z => w z + t • W.rd hℓ1 φ k z := by
        rw [hw]; funext z; simp only [rd, map_add, map_smul, add_assoc]
      rw [e]
      exact (hwd.hasFDerivAt.add ((hr k).hasFDerivAt.const_smul t)).fderiv
  have h4 : ∀ t : ℝ, q (p₀, φ y) + W.ev F hℓ1 m y (u + t • k) = w (φ y) + t • W.ev F hℓ1 m y k := fun t => by
    rw [hwy, map_add, map_smul, add_assoc]
  have h5 : HasDerivAt (fun t : ℝ => J (p₀, w (φ y) + t • W.ev F hℓ1 m y k)) (fderiv ℝ (fun f => J (p₀, f)) (w (φ y)) (W.ev F hℓ1 m y k)) 0 := by
    have h6 : DifferentiableAt ℝ (fun f => J (p₀, f)) (w (φ y) + (0 : ℝ) • W.ev F hℓ1 m y k) :=
      ((hJ.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have h7 : HasDerivAt (fun t : ℝ => w (φ y) + t • W.ev F hℓ1 m y k) (W.ev F hℓ1 m y k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (W.ev F hℓ1 m y k)).const_add (w (φ y))
    have h8 := h6.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7
    rwa [zero_smul, add_zero] at h8
  have h6 : HasDerivAt (fun t : ℝ => fderiv ℝ w (φ y) + t • fderiv ℝ (W.rd hℓ1 φ k) (φ y)) (fderiv ℝ (W.rd hℓ1 φ k) (φ y)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ (W.rd hℓ1 φ k) (φ y))).const_add (fderiv ℝ w (φ y))
  have h7 : HasDerivAt (fun t : ℝ => (fderiv ℝ w (φ y) + t • fderiv ℝ (W.rd hℓ1 φ k) (φ y)).comp (A (p₀, φ y)))
      ((fderiv ℝ (W.rd hℓ1 φ k) (φ y)).comp (A (p₀, φ y))) 0 :=
    (h6.clm_comp (hasDerivAt_const (0 : ℝ) (A (p₀, φ y)))).congr_deriv (by simp)
  have h8 := ((h6.add (h5.clm_comp h7)).const_smul (1 / 2 : ℝ)).const_smul (κ (φ y))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique (h8.congr_deriv ?_)
  · change _ = W'.ev (ℂ →L[ℝ] F) hℓ m y (N m (p₀, u + t • k))
    rw [hval m p₀ hp _ y hy, h3, h4]; rfl
  · simp only [zero_smul, add_zero]
    refine congrArg (κ (φ y) • ·) ?_
    rw [crExpr, ← smul_add]
    congr 1; abel

end Core

/-! ## 2. The values of the one-end operator -/

section Values

variable {I J : Set ℝ} {E E' : ScBanach}

/-- A continuous function which gives the values of `w` almost everywhere gives all values. -/
theorem fnC_eq_of_ae_lift (M : SobModel I E) (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) (w : E m) {f : J → ℝ → ℝ}
    (hf : Continuous fun x : J × ℝ => f x.1 x.2) (hper : ∀ s, Function.Periodic (f s) 1)
    (h : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ hy : y.1 ∈ I, M.fn w y = f ⟨y.1, hI.sub hy⟩ y.2) (s : J) (t : ℝ) : fnC J M hk w (s, (t : S1)) = f s t := by
  have hcont : Continuous fun x : J × S1 => (hper x.1).lift x.2 := by
    have h : IsOpenQuotientMap (Prod.map (id : J → J) ((↑) : ℝ → S1)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← h.continuous_comp_iff]
    exact hf
  have key := hI.eq_of_ae (continuous_restrC (J := J) (M.δ_nonneg m) hk (M.lift w)) hcont (by
    filter_upwards [h, repC_ae hk (M.lift w)] with y h1 h3 hy
    exact h3.symm.trans (h1 hy))
  exact congrFun key (s, (t : S1))

variable {M : SobModel I E} {N : SobModel I E'} {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι]

/-- **The values of `𝒟₀(p, k)`**, at every point. -/
theorem fnC_crLvl (D : CRData P ι) (h : DerivPair M N) (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) (p : P) (k : Option ι → E m) (s : J) (t : ℝ) :
    vecE ι (fun o => fnC J N (h.two_le m) (D.crLvl h m (p, k) o) (s, (t : S1))) =
      D.expr p t (vecE ι fun o => fnC J M hk (k o) (s, (t : S1))) (vecE ι fun o => fnC J N (h.two_le m) (h.ds m (k o)) (s, (t : S1)))
        (vecE ι fun o => fnC J N (h.two_le m) (h.dt m (k o)) (s, (t : S1))) := by
  let f : Option ι → J → ℝ → ℝ := fun o s t => (vecE ι).symm (D.expr p t (vecE ι fun o => fnC J M hk (k o) (s, (t : S1)))
    (vecE ι fun o => fnC J N (h.two_le m) (h.ds m (k o)) (s, (t : S1))) (vecE ι fun o => fnC J N (h.two_le m) (h.dt m (k o)) (s, (t : S1)))) o
  have hq : Continuous fun x : J × ℝ => D.q (p, x.2) := D.smooth_q.continuous.comp (by fun_prop)
  have hc : ∀ (E₁ : ScBanach) (M₁ : SobModel I E₁) (hk₁ : 2 ≤ M₁.k m) (w : Option ι → E₁ m),
      Continuous fun x : J × ℝ => vecE ι fun o => fnC J M₁ hk₁ (w o) (x.1, (x.2 : S1)) := fun E₁ M₁ hk₁ w =>
    (vecE ι).continuous.comp (continuous_pi fun o => (continuous_restrC (J := J) (M₁.δ_nonneg m) hk₁ (M₁.lift (w o))).comp
      (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd)))
  have hf : ∀ o, Continuous fun x : J × ℝ => f o x.1 x.2 := fun o => by
    refine (continuous_apply o).comp ((vecE ι).symm.continuous.comp ?_)
    have h1 := hc E M hk k
    have h2 := hc E' N (h.two_le m) fun o => h.ds m (k o)
    have h3 := hc E' N (h.two_le m) fun o => h.dt m (k o)
    have h4 : Continuous fun x : J × ℝ => D.J (p, D.q (p, x.2) + (vecE ι fun o => fnC J M hk (k o) (x.1, (x.2 : S1))).2) :=
      D.smooth_J.continuous.comp (continuous_const.prodMk (hq.add (continuous_snd.comp h1)))
    have h5 : Continuous fun x : J × ℝ => D.J (p, D.q (p, x.2)) := D.smooth_J.continuous.comp (continuous_const.prodMk hq)
    have h6 : Continuous fun x : J × ℝ => ((0 : ℝ), D.qt (p, x.2)) := continuous_const.prodMk (D.smooth_qt.continuous.comp (by fun_prop))
    exact ((h2.add (h4.clm_apply h3)).add ((h4.sub h5).clm_apply h6)).const_smul (1 / 2 : ℝ)
  have hper : ∀ o s, Function.Periodic (f o s) 1 := fun o s t => by
    have h1 : ((t + 1 : ℝ) : S1) = (t : S1) := AddCircle.coe_add_period 1 t
    simp only [f, h1, CRData.expr, D.periodic, D.periodic_qt]
  have hrep : ∀ (E₁ : ScBanach) (M₁ : SobModel I E₁) (hk₁ : 2 ≤ M₁.k m) (w : Option ι → E₁ m), ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ hy : y.1 ∈ I,
      M₁.vfn w y = vecE ι fun o => fnC J M₁ hk₁ (w o) (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := fun E₁ M₁ hk₁ w => by
    have h1 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ o, M₁.fn (w o) y = repC hk₁ (M₁.lift (w o)) (y.1, (y.2 : S1)) := ae_all_iff.2 fun o => repC_ae hk₁ _
    filter_upwards [h1] with y h2 hy
    exact congrArg (vecE ι) (funext fun o => h2 o)
  refine (vecE ι).symm.injective (funext fun o => ?_)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine fnC_eq_of_ae_lift N hI (h.two_le m) _ (hf o) (hper o) ?_ s t
  filter_upwards [D.vfn_crLvl h p k, hrep E M hk k, hrep E' N (h.two_le m) fun o => h.ds m (k o), hrep E' N (h.two_le m) fun o => h.dt m (k o)]
    with y e1 e2 e3 e4 hy
  have h1 := e1 hy
  rw [e2 hy, e3 hy, e4 hy, SobModel.vfn] at h1
  exact congrFun ((ContinuousLinearEquiv.eq_symm_apply _).2 h1) o

end Values

/-! ## 3. The free punctures -/

section Puncture

variable {X : NodedSurface} {W W' : EndSystem X} {ℓ : ℕ} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {ε : ℝ} {I J : Set ℝ}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι]

/-- **A map near a point `x`, minus its value at `x`, in the coordinates of the half-cylinder**: `(s, t) ↦ h(φ⁻¹(e^{-2π ε (s + i t)})) - h(x)`. -/
def endRd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (W : EndSystem X) (hℓ : 2 ≤ ℓ)
    (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (ε : ℝ) {m : ℕ} (h : (W.sp F ℓ hℓ) m) (y : ℝ × ℝ) : F :=
  W.ev F hℓ m (X.polar φ (ε * y.1, ε * y.2)) h - W.ev F hℓ m x h

lemma endRd_add_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) {m : ℕ}
    (h k : (W.sp F ℓ hℓ) m) (c : ℝ) : endRd W hℓ φ x ε (h + c • k) = fun y => endRd W hℓ φ x ε h y + c • endRd W hℓ φ x ε k y := by
  funext y; simp only [endRd, map_add, map_smul, smul_sub]; abel

lemma endRd_toBase {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) {m : ℕ}
    (h : (W.sp F ℓ hℓ) m) : endRd W hℓ φ x ε (m := 0) ((W.sp F ℓ hℓ).toBase m h) = endRd W hℓ φ x ε h := by
  funext y; simp only [endRd, ev_toBase]

lemma differentiableAt_endRd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) (hℓ3 : 3 ≤ ℓ)
    (h : W.IsDisk φ x) {m : ℕ} (u : (W.sp F ℓ hℓ) m) {y : ℝ × ℝ} (hy : 0 ≤ ε * y.1) : DifferentiableAt ℝ (endRd W hℓ φ x ε u) y := by
  have h1 : DifferentiableAt ℝ (W.rd hℓ φ u) (expPolar (ε * y.1, ε * y.2)) :=
    (contDiffAt_rd h.hol hℓ3 u (h.expPolar_mem hy) (h.polar_notMem hy)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ => (ε * y.1, ε * y.2)) y := by fun_prop
  have h3 : DifferentiableAt ℝ (fun y : ℝ × ℝ => expPolar (ε * y.1, ε * y.2)) y :=
    DifferentiableAt.comp (g := expPolar) (f := fun y : ℝ × ℝ => (ε * y.1, ε * y.2)) y
      (hasFDerivAt_expPolar' (ε * y.1, ε * y.2)).choose_spec.1.differentiableAt h2
  exact (h1.comp y h3).sub_const _

/-- The map near a puncture in the coordinates `(s, t)`, `s ∈ J`: `w(s, t) = (T s + c, q̄(p, t)) + h(σ(ε s, ε t)) - h(x)`. -/
def punctMap (W : EndSystem X) (hℓ : 2 ≤ ℓ) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (ε : ℝ) (D : CRData P ι) (T c : ℝ) (p : P) {m : ℕ}
    (h : (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  (T * y.1 + c, D.q (p, y.2)) + endRd W hℓ φ x ε h y

/-- The derivatives of the map near a puncture. -/
lemma fderiv_punctMap (hℓ : 2 ≤ ℓ) (hℓ3 : 3 ≤ ℓ) (h : W.IsDisk φ x) (D : CRData P ι) (T c : ℝ) (p : P) {m : ℕ}
    (u : (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m) {y : ℝ × ℝ} (hy : 0 ≤ ε * y.1) :
    fderiv ℝ (punctMap W hℓ φ x ε D T c p u) y (1, 0) = (T, 0) + fderiv ℝ (endRd W hℓ φ x ε u) y (1, 0) ∧
      fderiv ℝ (punctMap W hℓ φ x ε D T c p u) y (0, 1) = (0, D.qt (p, y.2)) + fderiv ℝ (endRd W hℓ φ x ε u) y (0, 1) := by
  have h4 : HasFDerivAt (fun y : ℝ × ℝ => ((T * y.1 + c, D.q (p, y.2)) : SFT.Orbit.Tgt ι))
      ((T • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (D.qt (p, y.2))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul T).add_const c).prodMk
      ((D.hasDerivAt_q p y.2).hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have h5 : fderiv ℝ (punctMap W hℓ φ x ε D T c p u) y = _ := (h4.add (differentiableAt_endRd hℓ hℓ3 h u hy).hasFDerivAt).fderiv
  constructor <;> rw [h5, _root_.add_apply] <;> congr 1 <;> simp

/-- The expression of `𝒟₀` at the values of a map near a puncture. -/
def punctExpr (W : EndSystem X) (hℓ : 2 ≤ ℓ) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (ε : ℝ) (D : CRData P ι) (p : P) {m : ℕ}
    (h : (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι :=
  D.expr p y.2 (endRd W hℓ φ x ε h y) (fderiv ℝ (endRd W hℓ φ x ε h) y (1, 0)) (fderiv ℝ (endRd W hℓ φ x ε h) y (0, 1))

/-- **It is `½ [∂_s w + J(p, w̄) ∂_t w]`** for the map `w` of `punctMap`, when the cylinder `(T s + c, q̄(p, t))` is a solution. -/
theorem punctExpr_eq (hℓ : 2 ≤ ℓ) (hℓ3 : 3 ≤ ℓ) (h : W.IsDisk φ x) (D : CRData P ι) {T : ℝ} (c : ℝ) {p : P} (hT : D.IsHol T p) {m : ℕ}
    (u : (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m) {y : ℝ × ℝ} (hy : 0 ≤ ε * y.1) :
    punctExpr W hℓ φ x ε D p u y = (1 / 2 : ℝ) • (fderiv ℝ (punctMap W hℓ φ x ε D T c p u) y (1, 0) +
      D.J (p, (punctMap W hℓ φ x ε D T c p u y).2) (fderiv ℝ (punctMap W hℓ φ x ε D T c p u) y (0, 1))) := by
  rw [punctExpr, D.expr_eq_of_isHol hT, (fderiv_punctMap hℓ hℓ3 h D T c p u hy).1, (fderiv_punctMap hℓ hℓ3 h D T c p u hy).2]; rfl

/-- **The Cauchy–Riemann operator at a puncture**, multiplied by a cut-off function `κ` with support in the disc and constant near the
puncture:

`(p, h) ↦ κ(z) 𝒟₀(p, h)(ε s, ε t)`, `z = φ(y) = e^{-2π(s+it)}`, `s > 0`,

with the values `punctExpr` of `𝒟₀(p, h)`; by `punctExpr_eq` this is `½ [∂_s w + J(p, w̄) ∂_t w]`, the value of the form on `∂_s`, for the
map `w` of `punctMap`. The sign `ε` is `1` for a positive and `-1` for a negative puncture. It maps `H^{ℓ+1+m,δ_m}` to `H^{ℓ+m,δ_m}`,
`δ_m = w_m(x)`, and is `C^∞` on every level, jointly in the parameters and in `h`. -/
theorem exists_punctureOp (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) (hx : x ∈ W.pts) (h' : W'.IsDisk φ x) {κ : ℂ → ℝ} (hκ : W'.IsCut x κ)
    (hw : ∀ m, x ∈ W'.pts → W'.w m x ≤ W.w m x) (hs : IsSide ε I J) (hI : ∀ s, 0 < s → ε * s ∈ I) (D : CRData P ι) :
    ∃ N : ∀ m, P × (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) m → (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m,
      SmoothLevels (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) univ N ∧ ∀ m p u,
      (∀ q : ℝ × ℝ, 0 < q.1 → W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ q) (N m (p, u)) =
        κ (expPolar q) • punctExpr W (by omega) φ x ε D p u (ε * q.1, ε * q.2)) ∧
      ∀ y, (y ∈ φ.source → 1 ≤ ‖φ y‖ ∨ φ y = 0) → W'.ev (SFT.Orbit.Tgt ι) hℓ m y (N m (p, u)) = 0 := by
  have hℓ1 : 2 ≤ ℓ + 1 := by omega
  let δ : ℕ → ℝ := fun m => W.w m x
  have hδ0 : 0 ≤ δ 0 := W.w_nonneg 0 x
  have hδ : StrictMono δ := W.mono x
  have hIo : IsOpen I := hs.half.isOpen
  let M₁ := SobModel.restr (ℓ + 1) δ hδ0 hδ I hIo.measurableSet
  let M₀ := SobModel.restr ℓ δ hδ0 hδ I hIo.measurableSet
  have hk1 : ∀ m, 2 ≤ M₁.k m := fun m => show 2 ≤ ℓ + 1 + m by omega
  have hk0 : ∀ m, 2 ≤ M₀.k m := fun m => show 2 ≤ ℓ + m by omega
  have hD : DerivPair M₁ M₀ := derivPair_restr hℓ δ hδ0 hδ hIo
  let e : SFT.Orbit.Tgt ι ≃L[ℝ] (Option ι → ℝ) := (vecE ι).symm
  obtain ⟨ρ, h1⟩ := exists_resOp h hs hk1 e hℓ1 hx (fun m => le_rfl) fun m => le_rfl
  obtain ⟨η, h2, h3⟩ := exists_extOp (M := M₀) h' hs hk0 e hℓ hκ (fun m => le_rfl) hw
  refine ⟨fun m z => η m (D.crLvl hD m (z.1, ρ m z.2)), ⟨fun m => ?_, fun m p _ u => ?_⟩,
    fun m p u => ⟨fun q hq => ?_, fun y hy => h3 m _ y hy⟩⟩
  · exact ((η m).contDiff.comp ((D.contDiff_crLvl hD m).comp (contDiff_fst.prodMk ((ρ m).contDiff.comp contDiff_snd)))).contDiffOn
  · have e1 : ((ScBanach.const P).prod (finPiSc fun _ : Option ι => Neck.scRestrOff (ℓ + 1) δ hδ0 hδ I hIo.measurableSet)).toBase m (p, ρ m u) =
        (p, ρ 0 ((W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) hℓ1).toBase m u)) := by
      rw [ScBanach.prod_toBase, ScBanach.const_toBase]; exact Prod.ext rfl (ρ.toBase_comm m u)
    exact (η.toBase_comm m _).trans (congrArg (η 0) ((D.toBase_crLvl hD m (p, ρ m u)).trans (congrArg _ e1)))
  let s₀ : J := ⟨ε * q.1, (hs.mem _).2 hq.le⟩
  let t₀ : ℝ := ε * q.2
  let y₀ : ℝ × ℝ := (ε * q.1, ε * q.2)
  have hsI : s₀.1 ∈ I := hI _ hq
  let K : Option ι → Neck.scRestrOff (ℓ + 1) δ hδ0 hδ I hIo.measurableSet m := ρ m u
  let G : ℝ × ℝ → SFT.Orbit.Tgt ι := endRd W hℓ1 φ x ε u
  have hG : ∀ o (s : J) (t : ℝ), fnC J M₁ (hk1 m) (K o) (s, (t : S1)) = e (G (s, t)) o := fun o s t => h1 m u o s t
  have hdG : DifferentiableAt ℝ G y₀ := differentiableAt_endRd hℓ1 (by omega) h u (hs.nonneg s₀.2)
  have hdo' : ∀ o v, fderiv ℝ (fun y => e (G y) o) y₀ v = e (fderiv ℝ G y₀ v) o := fun o v => by
    have h4 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) o).comp e.toContinuousLinearMap).hasFDerivAt.comp y₀
      hdG.hasFDerivAt).fderiv
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h4
  have ha : vecE ι (fun o => fnC J M₀ (hk0 m) (hD.ds m (K o)) (s₀, (t₀ : S1))) = fderiv ℝ G y₀ (1, 0) := by
    rw [← (vecE ι).apply_symm_apply (fderiv ℝ G y₀ (1, 0))]
    refine congrArg (vecE ι) (funext fun o => ?_)
    exact (fnC_deriv hD hs.half (hk1 m) (K o) (G := fun y => e (G y) o) (fun s t _ => hG o s t) s₀ hsI t₀).1.trans (hdo' o _)
  have hb : vecE ι (fun o => fnC J M₀ (hk0 m) (hD.dt m (K o)) (s₀, (t₀ : S1))) = fderiv ℝ G y₀ (0, 1) := by
    rw [← (vecE ι).apply_symm_apply (fderiv ℝ G y₀ (0, 1))]
    refine congrArg (vecE ι) (funext fun o => ?_)
    exact (fnC_deriv hD hs.half (hk1 m) (K o) (G := fun y => e (G y) o) (fun s t _ => hG o s t) s₀ hsI t₀).2.trans (hdo' o _)
  have hz : vecE ι (fun o => fnC J M₁ (hk1 m) (K o) (s₀, (t₀ : S1))) = G y₀ := by
    rw [← (vecE ι).apply_symm_apply (G y₀)]
    exact congrArg (vecE ι) (funext fun o => hG o s₀ t₀)
  have h6 := fnC_crLvl D hD hs.half (hk1 m) p K s₀ t₀
  rw [ha, hb, hz] at h6
  refine e.injective (funext fun o => ?_)
  rw [h2 m (D.crLvl hD m (p, ρ m u)) q hq.le o, map_smul, Pi.smul_apply, smul_eq_mul]
  refine congrArg (κ (expPolar q) * ·) ?_
  exact congrFun ((ContinuousLinearEquiv.eq_symm_apply _).2 h6) o

/-- **The linearization at a puncture** at `(p₀, h₀)` in the direction of `k`, for the map `w̄₀ = q̄(p₀, ·) + h̄₀` and `k̂ = k - k(x)`:

`κ ½ [∂_s k̂ + J(p₀, w̄₀) ∂_t k̂ + (∂_w J(p₀, w̄₀) k̂) ((0, ∂_t q̄) + ∂_t ĥ₀)]`.

For `h₀ = 0` this is `κ ½ [∂_s + J(p₀, q̄) ∂_t + S(t)] k̂`, `S(t) k = (∂_w J(p₀, q̄(p₀, t)) k) (0, ∂_t q̄(p₀, t))`. -/
theorem lin_punctureOp (hℓ : 2 ≤ ℓ) (h : W.IsDisk φ x) {κ : ℂ → ℝ} (hs : IsSide ε I J) (D : CRData P ι)
    {N : ∀ m, P × (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) m → (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m}
    (hN : SmoothLevels (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) (W'.sp (SFT.Orbit.Tgt ι) ℓ hℓ) univ N)
    (hval : ∀ m p u, ∀ q : ℝ × ℝ, 0 < q.1 → W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ q) (N m (p, u)) =
        κ (expPolar q) • punctExpr W (by omega) φ x ε D p u (ε * q.1, ε * q.2))
    (p₀ : P) {h₀ : (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (Nat.le_succ_of_le hℓ)) 0}
    (hh : ∀ m, h₀ ∈ range ((W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (Nat.le_succ_of_le hℓ)).toBase m))
    (m : ℕ) (k : (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) m) {q : ℝ × ℝ} (hq : 0 < q.1) :
    let y : ℝ × ℝ := (ε * q.1, ε * q.2)
    let z : ι → ℝ := D.q (p₀, y.2) + (endRd W (by omega) φ x ε h₀ y).2
    let kh : ℝ × ℝ → SFT.Orbit.Tgt ι := endRd W (by omega) φ x ε k
    W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ q) (hN.lin isOpen_univ (mem_univ p₀) hh m k) = κ (expPolar q) • (1 / 2 : ℝ) •
      (fderiv ℝ kh y (1, 0) + D.J (p₀, z) (fderiv ℝ kh y (0, 1)) +
        fderiv ℝ (fun f => D.J (p₀, f)) z (kh y).2 ((0, D.qt (p₀, y.2)) + fderiv ℝ (endRd W (by omega) φ x ε h₀) y (0, 1))) := by
  intro y z kh
  have hℓ1 : 2 ≤ ℓ + 1 := by omega
  obtain ⟨u, hu⟩ := hh m
  have hy : 0 ≤ ε * y.1 := by
    change 0 ≤ ε * (ε * q.1); rw [← mul_assoc, hs.sign.mul_self, one_mul]; exact hq.le
  have h1 := hN.hasDerivAt_read isOpen_univ (mem_univ p₀) hh m hu k (W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ q))
  have hr : endRd W hℓ1 φ x ε h₀ = endRd W hℓ1 φ x ε u := by rw [← hu, endRd_toBase]
  let g := endRd W hℓ1 φ x ε h₀
  have hg : DifferentiableAt ℝ g y := differentiableAt_endRd hℓ1 (by omega) h h₀ hy
  have hk : DifferentiableAt ℝ kh y := differentiableAt_endRd hℓ1 (by omega) h k hy
  have h2 : ∀ (t : ℝ) (v : ℝ × ℝ), fderiv ℝ (endRd W hℓ1 φ x ε (u + t • k)) y v = fderiv ℝ g y v + t • fderiv ℝ kh y v := fun t v => by
    rw [endRd_add_smul, ← hr]
    have h3 : HasFDerivAt (fun y => g y + t • kh y) _ y := hg.hasFDerivAt.add (hk.hasFDerivAt.const_smul t)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] SFT.Orbit.Tgt ι => L v) h3.fderiv
  have h3 : ∀ t : ℝ, endRd W hℓ1 φ x ε (u + t • k) y = g y + t • kh y := fun t => by rw [endRd_add_smul, ← hr]
  have hl : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V), HasDerivAt (fun t : ℝ => a + t • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h5 : HasDerivAt (fun t : ℝ => D.J (p₀, D.q (p₀, y.2) + (g y + t • kh y).2)) (fderiv ℝ (fun f => D.J (p₀, f)) z (kh y).2) 0 := by
    have h6 : DifferentiableAt ℝ (fun f => D.J (p₀, f)) (z + (0 : ℝ) • (kh y).2) :=
      (D.smooth_J.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have h8 := h6.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl z (kh y).2)
    rw [zero_smul, add_zero] at h8
    refine h8.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change D.J (p₀, D.q (p₀, y.2) + ((g y).2 + t • (kh y).2)) = D.J (p₀, D.q (p₀, y.2) + (g y).2 + t • (kh y).2)
    rw [add_assoc]
  have h6 := hl (fderiv ℝ g y (1, 0)) (fderiv ℝ kh y (1, 0))
  have h7 := hl (fderiv ℝ g y (0, 1)) (fderiv ℝ kh y (0, 1))
  have h8 := (((h6.add (h5.clm_apply h7)).add ((h5.sub_const (D.J (p₀, D.q (p₀, y.2)))).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0, D.qt (p₀, y.2)) : SFT.Orbit.Tgt ι)))).const_smul (1 / 2 : ℝ)).const_smul (κ (expPolar q))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).unique (h8.congr_deriv ?_)
  · change _ = W'.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar φ q) (N m (p₀, u + t • k))
    rw [hval m p₀ _ q hq, punctExpr, h2, h2, h3]; rfl
  · simp only [zero_smul, add_zero, map_zero, map_add]
    refine congrArg (fun v => κ (expPolar q) • (1 / 2 : ℝ) • v) ?_
    change _ + (_ + D.J (p₀, z) _) + _ = _
    abel

end Puncture

/-! ## 4. The charts of the covering -/

section Cover

variable {X : NodedSurface} (W : EndSystem X) {ℓ : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The core operator on every surface**, on the annuli of the covering, for the complex structure of the surface. -/
theorem exists_coreOp_cover {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) (i : W.cov.J)
    {q : P → X.S → F} (hq : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, F) ∞ (fun s : P × X.S => q s.1 s.2) (univ ×ˢ (W.cov.ch (Sum.inl i)).source))
    {J : P × F → F →L[ℝ] F} (hJ : ContDiff ℝ ∞ J) :
    ∃ N : ∀ m, P × (W.sp F (ℓ + 1) (by omega)) m → (W.sp (ℂ →L[ℝ] F) ℓ hℓ) m, SmoothLevels (W.sp F (ℓ + 1) (by omega)) (W.sp (ℂ →L[ℝ] F) ℓ hℓ) univ N ∧
      ∀ m p u, ∀ y ∈ (W.cov.ch (Sum.inl i)).source, ∀ c : ℂ, W.ev (ℂ →L[ℝ] F) hℓ m y (N m (p, u)) c =
        let w : X.S → F := fun y => q p y + W.ev F (by omega) m y u
        let D : E2 →L[ℝ] F := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) w y
        let c' : E2 := X.vec (W.cov.ch (Sum.inl i)) y c
        W.cov.cutC (Sum.inl i) (W.cov.ch (Sum.inl i) y) • (1 / 2 : ℝ) • (D c' + J (p, w y) (D (X.j.J y c'))) := by
  have h := W.cov.isDisk (Sum.inl i)
  obtain ⟨N, h1, h2⟩ := exists_coreOp_mfderiv (W := W) (W' := W) hℓ h h (W.cov.isCut (Sum.inl i)) (Cover.cutC_inl_zero (A := W.cov) i) isOpen_univ hq hJ.contDiffOn
    (A := fun _ => ContinuousLinearMap.restrictScalars ℝ (Complex.I • ContinuousLinearMap.id ℂ ℂ)) contDiffOn_const (j := fun _ y => X.j.J y)
    fun p _ y hy c => (h.hol.J_vec hy c).symm
  exact ⟨N, h1, fun m p u y hy c => (h2 m p (mem_univ p) u).1 y hy c⟩

/-- **The operator at every point of `W`**, on every surface, for both signs. -/
theorem exists_punctureOp_cover {ι : Type} [Fintype ι] (hℓ : 2 ≤ ℓ) (x : W.pts) (D : CRData P ι) (b : Bool) :
    ∃ N : ∀ m, P × (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) m → (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) m,
      SmoothLevels (W.sp (SFT.Orbit.Tgt ι) (ℓ + 1) (by omega)) (W.sp (SFT.Orbit.Tgt ι) ℓ hℓ) univ N ∧ ∀ m p u, ∀ q : ℝ × ℝ, 0 < q.1 →
        W.ev (SFT.Orbit.Tgt ι) hℓ m (X.polar (W.cov.ch (Sum.inr x)) q) (N m (p, u)) =
          neckCut (expPolar q) • punctExpr W (by omega) (W.cov.ch (Sum.inr x)) x (if b then 1 else -1) D p u
            ((if b then 1 else -1) * q.1, (if b then 1 else -1) * q.2) := by
  have h := W.cov.isDisk (Sum.inr x)
  cases b with
  | true =>
    obtain ⟨N, h1, h2⟩ := exists_punctureOp (W := W) (W' := W) hℓ h x.2 h (isCut_neckCut x.2) (fun _ _ => le_rfl) isSide_pos
      (fun s hs => by rw [one_mul]; exact hs) D
    exact ⟨N, h1, fun m p u => (h2 m p u).1⟩
  | false =>
    obtain ⟨N, h1, h2⟩ := exists_punctureOp (W := W) (W' := W) hℓ h x.2 h (isCut_neckCut x.2) (fun _ _ => le_rfl) isSide_neg
      (fun s hs => by rw [neg_one_mul]; exact neg_neg_iff_pos.2 hs) D
    exact ⟨N, h1, fun m p u => (h2 m p u).1⟩

end Cover

end SFT.EndSystem
