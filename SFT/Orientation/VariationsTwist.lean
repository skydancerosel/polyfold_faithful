import SFT.Orientation.VariationsOr
import SFT.Orientation.VariationsSum

/-!
# The variation of a neck as the class of a vector field

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Definition 2.12, Theorem 2.13); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Sections 18.3 and 18.4.

A change of the length and of the twist of the neck at a node of a glued surface is given by the twist `ζ ↦ ζ exp(χ(ζ) ℓ)` in the coordinate `ζ` of one of the two discs, with `ℓ = -2π (dR + i dϑ)`. Its derivative is the vector field `ℓ χ(ζ) ζ ∂_ζ`. So the variation is `2i ∂̄V` for every vector field `V` on the glued surface which is this field on the neck and holomorphic off the necks. If one side of the neck is a sphere with the two punctures `0, ∞`, then `ζ ∂_ζ` is holomorphic there and vanishes at the punctures, and `V` can be taken `0` on the other side; its values at the points of that sphere are the coordinates in which the variation of the neck is a motion of a point.

* `twistField`, `twistFieldDeriv`, `hasDerivAt_twistDeriv`: the field in the plane;
* **`fderiv_K_neck`**: the derivative of the structures on a neck; `fderiv_K_free`: off the necks;
* `IsTwistAt`: a field is the field of the twist up to a holomorphic field; **`fderiv_K_eq_dbar`**: then the derivative is `2i ∂̄V`;
* **`neckVar_eq_dbar`**, **`neckVar_cls`**: the variations of the necks and their classes in `H¹`;
* `rot_sigma_neckVar`: the complex structure of the variations of a surface with several pieces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily

noncomputable section

namespace SFT.Orientation

/-! ## 1. The field of a twist in the plane -/

section Plane

/-- **The vector field of the twist** `ζ ↦ ζ exp(χ(ζ) ℓ)`: `ℓ χ(ζ) ζ ∂_ζ`. It is `0` for `|ζ| ≥ 1` and `ℓ ζ ∂_ζ` for `|ζ| ≤ r`. -/
def twistField (r : ℝ) (ℓ z : ℂ) : ℂ := ℓ * (z * twistCut r z)

/-- Its derivative. -/
def twistFieldDeriv (r : ℝ) (z₀ ℓ : ℂ) : ℂ →L[ℝ] ℂ :=
  ℓ • ((twistCut r z₀ : ℂ) • ContinuousLinearMap.id ℝ ℂ + z₀ • Complex.ofRealCLM.comp (fderiv ℝ (twistCut r) z₀))

theorem hasFDerivAt_twistField {r : ℝ} {z₀ : ℂ} (hz : z₀ ≠ 0) (ℓ : ℂ) : HasFDerivAt (twistField r ℓ) (twistFieldDeriv r z₀ ℓ) z₀ := by
  have h1 : HasFDerivAt (fun z => (twistCut r z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (twistCut r) z₀)) z₀ := Complex.ofRealCLM.hasFDerivAt.comp z₀ (differentiableAt_twistCut hz).hasFDerivAt
  refine (((hasFDerivAt_id z₀).mul h1).const_mul ℓ).congr_fderiv ?_
  ext; simp [twistFieldDeriv]; ring

theorem hasDerivAt_twistDeriv (r : ℝ) (z₀ : ℂ) : HasDerivAt (twistDeriv r z₀) (twistFieldDeriv r z₀ 1) 0 := by
  have h1 : HasDerivAt (fun ℓ : ℂ => Complex.exp (twistCut r z₀ * ℓ)) (twistCut r z₀ : ℂ) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (twistCut r z₀ : ℂ)).cexp
    simpa using this
  have h2 : HasDerivAt (fun ℓ : ℂ => z₀ * (ℓ * Complex.exp (twistCut r z₀ * ℓ))) z₀ 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul h1).const_mul z₀
    simpa using this
  refine ((h1.smul_const (ContinuousLinearMap.id ℝ ℂ)).add (h2.smul_const (Complex.ofRealCLM.comp (fderiv ℝ (twistCut r) z₀)))).congr_deriv ?_
  rw [twistFieldDeriv, one_smul]

theorem twistFieldDeriv_smul (r : ℝ) (z₀ ℓ : ℂ) : ℓ • twistFieldDeriv r z₀ 1 = twistFieldDeriv r z₀ ℓ := by rw [twistFieldDeriv, twistFieldDeriv, one_smul]

/-- If `A_w S N_w = i A_w S` and `A_0 = 1`, then `S N' = i A' S - A' i S`. -/
theorem fderiv_conj {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : W → ℂ →L[ℝ] ℂ} {N : W → E2 →L[ℝ] E2} {S : E2 →L[ℝ] ℂ} {w₀ : W} {A' : W →L[ℝ] ℂ →L[ℝ] ℂ} (hA : HasFDerivAt A A' w₀) (hA0 : A w₀ = ContinuousLinearMap.id ℝ ℂ) (hN : DifferentiableAt ℝ N w₀)
    (h : ∀ᶠ w in 𝓝 w₀, ∀ v, A w (S (N w v)) = Complex.I * A w (S v)) (δ : W) (v : E2) : S (fderiv ℝ N w₀ δ v) = Complex.I * A' δ (S v) - A' δ (Complex.I * S v) := by
  have h0 : ∀ v, S (N w₀ v) = Complex.I * S v := fun v => by
    have := h.self_of_nhds v; rwa [hA0] at this
  have h1 : HasFDerivAt (fun w => S (N w v)) _ w₀ := S.hasFDerivAt.comp w₀ (hN.hasFDerivAt.clm_apply (hasFDerivAt_const v w₀))
  have h2 := hA.clm_apply h1
  have h3 := (hA.clm_apply (hasFDerivAt_const (S v) w₀)).const_mul Complex.I
  have h4 := h2.unique (h3.congr_of_eventuallyEq (h.mono fun w hw => hw v))
  have h5 := congrArg (fun L : W →L[ℝ] ℂ => L δ) h4
  simp [hA0] at h5
  rw [h0] at h5
  linear_combination h5

end Plane

/-! ## 2. The derivative of the structures on a neck -/

section Frozen

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y}

/-- **A coordinate of the glued surface on a neck** is given by the coordinate `z_x` of the disc. -/
theorem exists_neckCoord {x : nodalPts X} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ (B.𝒟.chart x).source) :
    ∃ φ : OpenPartialHomeomorph Y.S ℂ, HolChart Y.j φ ∧ B.q p ∈ φ.source ∧ ∀ᶠ p' in 𝓝 p, φ (B.q p') = B.𝒟.chart x p' := by
  let G := B.𝒟.plumb B.c₀
  let O : Set X.S := (GluingRel.loc (G := G) hp).source
  have hO : IsOpen O := (GluingRel.loc (G := G) hp).open_source
  let χ := (B.𝒟.chart x).restrOpen O hO
  have hsrc : ∀ p', p' ∈ χ.source ↔ p' ∈ (B.𝒟.chart x).source ∧ p' ∈ O := fun p' => by rw [OpenPartialHomeomorph.restrOpen_source]; rfl
  have hd : χ.source ⊆ B.𝒟.dom B.c₀ := fun p' h => GluingRel.loc_source_subset (G := G) hp ((hsrc p').1 h).2
  have hi : InjOn (B.𝒟.proj B.c₀) χ.source := fun a ha b hb e => (GluingRel.loc (G := G) hp).injOn ((hsrc a).1 ha).2 ((hsrc b).1 hb).2 ((congrFun (GluingRel.coe_loc (G := G) hp) a).trans (e.trans (congrFun (GluingRel.coe_loc (G := G) hp) b).symm))
  have hpχ : p ∈ χ.source := (hsrc p).2 ⟨hx, GluingRel.mem_loc_source (G := G) hp⟩
  have h1 : P1soHolChart Y (B.ψ.φ.toHomeomorph.symm.transOpenPartialHomeomorph (pushChart χ hd hi)) :=
    holChart_iso B.ψ (pushChart_hol _ _ B.agrees (holChart_withJ (P1soHolChart_restrOpen (B.𝒟.hol _) _) fun p' hp' => B.std _ p' ((hsrc p').1 hp').1))
  refine ⟨_, ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ?_, ?_⟩
  · change B.ψ.φ.symm (B.ψ.φ (B.𝒟.proj B.c₀ p)) ∈ (pushChart χ hd hi).source
    rw [B.ψ.φ.symm_apply_apply, pushChart_source]; exact ⟨p, hpχ, rfl⟩
  · filter_upwards [χ.open_source.mem_nhds hpχ] with p' hp'
    change pushChart χ hd hi (B.ψ.φ.symm (B.ψ.φ (B.𝒟.proj B.c₀ p'))) = _
    rw [B.ψ.φ.symm_apply_apply]; exact pushChart_proj _ _ hp'

variable (T : TwistFamily B.𝒟 B.c₀) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : W → GluePar B.𝒟} {w₀ : W} (h0 : τ w₀ = (⟨B.k₀, B.agrees⟩, B.c₀)) (h1 : SmoothJ (fun w => (τ w).1.1) w₀) (h2 : ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀)

include h0 h1 h2 in
/-- **On a neck the derivative of the structures is `i Dξ - Dξ i`** in the coordinate `z_x`, where `ξ` is the field of the twist with the derivative `ℓ` of `log(c(w) / c₀)`. -/
theorem fderiv_K_neck {δ : W} {x : nodalPts X} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx0 : B.c₀.at' x ≠ 0) (hx : p ∈ B.𝒟.cdisk x 1) {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : HolChart Y.j φ) (hφp : B.q p ∈ φ.source) (hφq : ∀ᶠ p' in 𝓝 p, φ (B.q p') = B.𝒟.chart x p')
    {L : W →L[ℝ] ℂ} (hL : HasFDerivAt (fun w => Complex.log ((τ w).2.1 (nodeOf x) / B.c₀.at' x)) L w₀) (v : E2) :
    dC φ (B.q p) (fderiv ℝ (fun w => (K T (τ w)).J (B.q p)) w₀ δ v) = Complex.I * twistFieldDeriv ‖B.c₀.at' x‖ (B.𝒟.chart x p) (L δ) (dC φ (B.q p) v) - twistFieldDeriv ‖B.c₀.at' x‖ (B.𝒟.chart x p) (L δ) (Complex.I * dC φ (B.q p) v) := by
  have hc0 : (τ w₀).2.1 = B.c₀.1 := by rw [h0]
  have hV : (τ w₀).2.1 ∈ T.V := by rw [hc0]; exact T.mem
  have hK : DifferentiableAt ℝ (fun w => (K T (τ w)).J (B.q p)) w₀ := (SmoothFamilyAt.contDiffAt (smoothJ_K T hV h1 h2) (B.q p)).differentiableAt (by simp)
  have hVe : ∀ᶠ w in 𝓝 w₀, (τ w).2.1 ∈ T.V := h2.continuousAt.eventually (T.isOpen.mem_nhds hV)
  have hint : ∀ᶠ w in 𝓝 w₀, Intertwines (K T (τ w)) (τ w).1.1 (fun y => T.Φ (τ w).2.1 (B.sec hp y)) (B.q p) := hVe.mono fun w hw => (eventually_intertwines_sec T hp).self_of_nhds (τ w) hw
  have hsec := (contMDiffAt_sec hp).continuousAt
  rw [ContinuousAt, sec_q hp] at hsec
  set χ := B.𝒟.chart x with hχdef
  have hχ : HolChart X.j χ := ⟨(B.𝒟.hol x).smooth, (B.𝒟.hol x).smooth_symm, (B.𝒟.hol x).holo⟩
  have hr0 : 0 < ‖B.c₀.at' x‖ := norm_pos_iff.2 hx0
  have hr1 : ‖B.c₀.at' x‖ < 1 := B.c₀.norm_lt x
  have hz : χ p ≠ 0 := fun h => hp x hx0 ⟨hx.1, by
    change ‖χ p‖ ≤ _; rw [h, norm_zero]; exact norm_nonneg _⟩
  let ell : W → ℂ := fun w => Complex.log ((τ w).2.1 (nodeOf x) / B.c₀.at' x)
  have hell0 : ell w₀ = 0 := by
    change Complex.log ((τ w₀).2.1 (nodeOf x) / B.c₀.at' x) = 0
    rw [hc0]
    change Complex.log (B.c₀.at' x / B.c₀.at' x) = 0
    rw [div_self hx0, Complex.log_one]
  -- the twist in the coordinate, near `p`
  have htw : ∀ᶠ p' in 𝓝 p, ∀ c ∈ T.V, χ (T.Φ c p') = twistMap ‖B.c₀.at' x‖ (Complex.log (c (nodeOf x) / B.c₀.at' x)) (χ p') := by
    have a1 : ∀ᶠ p' in 𝓝 p, ∀ x', x' ≠ x → p' ∉ B.𝒟.cdisk x' 1 := eventually_all.2 fun x' => by
      by_cases h : x' = x
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(SmallDiskStructure.isClosed_cdisk (𝒟 := B.𝒟) x' le_rfl).isOpen_compl.mem_nhds fun h' => h (SmallDiskStructure.eq_of_mem h' hx)] with p' h' _ using h'
    filter_upwards [a1, χ.open_source.mem_nhds hx.1] with p' a2 a3 c hc
    by_cases h : p' ∈ B.𝒟.cdisk x 1
    · exact (T.disc c hc x p' hx0 h).2
    · rw [T.off c p' fun x' _ => by
        by_cases h' : x' = x
        · rw [h']; exact h
        · exact a2 x' h']
      refine (twistMap_of_one_le hr1 hr0 _ (le_of_lt ?_)).symm
      by_contra h'
      exact h ⟨a3, not_lt.1 h'⟩
  -- the coordinate of the glued surface
  have hS' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => χ (B.sec hp y)) (B.q p) (dC φ (B.q p)) := by
    have e : (fun y => χ (B.sec hp y)) =ᶠ[𝓝 (B.q p)] φ := by
      filter_upwards [hsec.eventually hφq, eventually_q_sec hp] with y h3 h4
      rw [← h3, h4]
    exact (((hφ.smooth _ hφp).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq e
  have hA : HasFDerivAt (fun w => twistDeriv ‖B.c₀.at' x‖ (χ p) (ell w)) (L.smulRight (twistFieldDeriv ‖B.c₀.at' x‖ (χ p) 1)) w₀ := by
    have a1 : HasDerivAt (twistDeriv ‖B.c₀.at' x‖ (χ p)) (twistFieldDeriv ‖B.c₀.at' x‖ (χ p) 1) (ell w₀) := by rw [hell0]; exact hasDerivAt_twistDeriv _ _
    refine (HasFDerivAt.comp w₀ (g := twistDeriv ‖B.c₀.at' x‖ (χ p)) (f := ell) (a1.hasFDerivAt.restrictScalars ℝ) hL).congr_fderiv ?_
    ext1 δ; rfl
  have key := fderiv_conj (S := dC φ (B.q p)) hA (by rw [hell0]; exact twistDeriv_zero _ _) hK (by
    filter_upwards [hint, hVe] with w ⟨T', a1, a2⟩ hw v
    have hd := (T.disc _ hw x p hx0 hx).1
    have b1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => χ (T.Φ (τ w).2.1 (B.sec hp y))) (B.q p) ((General.dc χ (T.Φ (τ w).2.1 p)).comp T') := by
      refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := χ) (f := fun y => T.Φ (τ w).2.1 (B.sec hp y)) ?_ a1
      rw [sec_q hp]; exact hχ.smoothChart.hasMFDerivAt hd.1
    have b2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => χ (T.Φ (τ w).2.1 (B.sec hp y))) (B.q p) ((twistDeriv ‖B.c₀.at' x‖ (χ p) (ell w)).comp (dC φ (B.q p))) := by
      have b3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (twistMap ‖B.c₀.at' x‖ (ell w)) (χ (B.sec hp (B.q p))) (twistDeriv ‖B.c₀.at' x‖ (χ p) (ell w)) := by
        rw [sec_q hp]; exact (hasFDerivAt_twistMap hz _).hasMFDerivAt
      exact (HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) (B.q p) (f := fun y => χ (B.sec hp y)) b3 hS').congr_of_eventuallyEq ((hsec.eventually htw).mono fun y hy => hy _ hw)
    have b4 : ∀ u, General.dc χ (T.Φ (τ w).2.1 p) (T' u) = twistDeriv ‖B.c₀.at' x‖ (χ p) (ell w) (dC φ (B.q p) u) := fun u => congrArg (fun L : E2 →L[ℝ] ℂ => L u) (hasMFDerivAt_unique b1 b2)
    have b5 := a2 v
    dsimp only at b5
    rw [sec_q hp, (τ w).1.2 x _ hd] at b5
    rw [← b4, ← b4, b5]
    exact hχ.holo _ hd.1 _) δ v
  rw [ContinuousLinearMap.smulRight_apply, twistFieldDeriv_smul] at key
  exact key

/-- **The vector field `V` is the field of the twist on the neck, up to a holomorphic field**, near the point `q(p)`: in a coordinate which is `z_x` on the neck, `V = ℓ χ(ζ) ζ ∂_ζ + h(ζ) ∂_ζ` with holomorphic `h`. For `h = 0` the field is `0` at the outer end of the disc `x`; for `h = -ℓ ζ` it is `0` at the other end of the neck. -/
def IsTwistAt (B : FrozenBase X Y) (V : Y.S → E2) (x : nodalPts X) (ℓ : ℂ) (p : X.S) : Prop :=
  ∃ (φ : OpenPartialHomeomorph Y.S ℂ) (h : ℂ → ℂ), HolChart Y.j φ ∧ B.q p ∈ φ.source ∧ (∀ᶠ p' in 𝓝 p, φ (B.q p') = B.𝒟.chart x p') ∧ DifferentiableAt ℂ h (B.𝒟.chart x p) ∧
    ∀ᶠ p' in 𝓝 p, readVF φ V (B.q p') = twistField ‖B.c₀.at' x‖ ℓ (B.𝒟.chart x p') + h (B.𝒟.chart x p')

/-- The field `0` is the field of the twist for `ℓ = 0`. -/
theorem isTwistAt_zero {x : nodalPts X} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx : p ∈ (B.𝒟.chart x).source) : IsTwistAt B (fun _ => 0) x 0 p := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_neckCoord hp hx
  exact ⟨φ, fun _ => 0, h1, h2, h3, differentiableAt_const _, Eventually.of_forall fun p' => by rw [readVF, map_zero, twistField, zero_mul, add_zero]⟩

include h0 h1 h2 in
/-- **The derivative of the structures is `2i ∂̄V`** at the points of a neck where `V` is the field of the twist, up to a holomorphic field. -/
theorem fderiv_K_eq_dbar {δ : W} {x : nodalPts X} {p : X.S} (hp : p ∈ B.𝒟.dom B.c₀) (hx0 : B.c₀.at' x ≠ 0) (hx : p ∈ B.𝒟.cdisk x 1) {L : W →L[ℝ] ℂ} (hL : HasFDerivAt (fun w => Complex.log ((τ w).2.1 (nodeOf x) / B.c₀.at' x)) L w₀)
    {V : Y.S → E2} (hV : IsTwistAt B V x (L δ) p) {A : Omega01 Y.j} (hA : IsDbar Y.j V A.val) (v : E2) : fderiv ℝ (fun w => (K T (τ w)).J (B.q p)) w₀ δ v = ((2 * Complex.I : ℂ) • A).val (B.q p) v := by
  obtain ⟨φ, h, hφ, hφp, hφq, hh, hVp⟩ := hV
  refine hφ.dC_injective hφp ?_
  rw [fderiv_K_neck T h0 h1 h2 hp hx0 hx hφ hφp hφq hL v]
  set χ := B.𝒟.chart x
  have hz : χ p ≠ 0 := fun h => hp x hx0 ⟨hx.1, by
    change ‖χ p‖ ≤ _; rw [h, norm_zero]; exact norm_nonneg _⟩
  have hsec := (contMDiffAt_sec hp).continuousAt
  rw [ContinuousAt, sec_q hp] at hsec
  have hq0 : φ (B.q p) = χ p := hφq.self_of_nhds
  set S := dC φ (B.q p)
  have e1 : ∀ u, dC (readVF φ V) (B.q p) u = twistFieldDeriv ‖B.c₀.at' x‖ (χ p) (L δ) (S u) + deriv h (χ p) * S u := fun u => by
    have e : readVF φ V =ᶠ[𝓝 (B.q p)] fun y => twistField ‖B.c₀.at' x‖ (L δ) (φ y) + h (φ y) := by
      filter_upwards [hsec.eventually hφq, hsec.eventually hVp, eventually_q_sec hp] with y h3 h4 h5
      rw [h5] at h3 h4
      rw [h4, ← h3]
    have a1 : HasFDerivAt (fun z => twistField ‖B.c₀.at' x‖ (L δ) z + h z) (twistFieldDeriv ‖B.c₀.at' x‖ (χ p) (L δ) + (ContinuousLinearMap.toSpanSingleton ℂ (deriv h (χ p))).restrictScalars ℝ) (φ (B.q p)) := by
      rw [hq0]; exact (hasFDerivAt_twistField hz _).add (hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => twistField ‖B.c₀.at' x‖ (L δ) (φ y) + h (φ y)) (B.q p) ((twistFieldDeriv ‖B.c₀.at' x‖ (χ p) (L δ) + (ContinuousLinearMap.toSpanSingleton ℂ (deriv h (χ p))).restrictScalars ℝ).comp S) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) (B.q p) (g := fun z => twistField ‖B.c₀.at' x‖ (L δ) z + h z) (f := φ) a1.hasMFDerivAt ((hφ.smooth _ hφp).mdifferentiableAt (by simp)).hasMFDerivAt
    have a3 := congrArg (fun L : E2 →L[ℝ] ℂ => L u) (a2.congr_of_eventuallyEq e).mfderiv
    refine a3.trans ?_
    change twistFieldDeriv ‖B.c₀.at' x‖ (χ p) (L δ) (S u) + S u * deriv h (χ p) = _
    ring
  have e2 := hA φ hφ _ hφp v
  rw [e1, e1, hφ.holo _ hφp] at e2
  have e3 : S (((2 * Complex.I : ℂ) • A).val (B.q p) v) = 2 * Complex.I * S (A.val (B.q p) v) := by
    rw [Omega01.smul_apply, map_add, map_smul, map_smul, hφ.holo _ hφp]
    simp
    ring
  rw [e3]
  linear_combination -Complex.I * e2 + (-(twistFieldDeriv ‖B.c₀.at' x‖ (χ p) (L δ) (Complex.I * S v)) - Complex.I * deriv h (χ p) * S v) * Complex.I_mul_I

include h0 h2 in
/-- **The structures do not change at the points off the necks**, if only the plumbing constants change. -/
theorem fderiv_K_free (hk : ∀ᶠ w in 𝓝 w₀, (τ w).1.1 = B.k₀) {p : X.S} (hp : B.Free p) (δ : W) : fderiv ℝ (fun w => (K T (τ w)).J (B.q p)) w₀ δ = 0 := by
  have hV : (τ w₀).2.1 ∈ T.V := by rw [h0]; exact T.mem
  have e : (fun w => (K T (τ w)).J (B.q p)) =ᶠ[𝓝 w₀] fun _ => Y.j.J (B.q p) := by
    filter_upwards [hk, h2.continuousAt.eventually (T.isOpen.mem_nhds hV)] with w h3 h4
    exact K_eq_of_free T h4 hp (by rw [h3])
  rw [e.fderiv_eq, fderiv_const_apply]; rfl

end Frozen

/-! ## 3. The variations of the neck parameters are classes of fields -/

section Neck

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O)

lemma neck_at (x : nodalPts α.X) : (F.c .exponential o₀).at' x = gluingConst (o₀.1.1 (nodeOf x)) := GluingProfile.par_val .exponential _ _

/-- The logarithm of the quotient of the plumbing constants is `-2π z_n`. -/
theorem eventually_log (x : nodalPts α.X) (hx : (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), Complex.log ((F.gpar .exponential (neckO o₀ w)).2.1 (nodeOf x) / (frozenBase (short_exponential F) o₀).c₀.at' x) = -2 * Real.pi * w.1.1 (nodeOf x) := by
  have hs := short_exponential F
  have h1 : (F.c .exponential o₀).at' x ≠ 0 := fun h => hx ((frozenBase_at_eq_zero hs o₀).2 h)
  rw [neck_at] at h1
  have hc : Continuous fun w : F.Npar o₀ × F.𝔡.E => (-2 * Real.pi * w.1.1 (nodeOf x) : ℂ).im := by
    have : Continuous fun w : F.Npar o₀ × F.𝔡.E => w.1.1 (nodeOf x) := (continuous_apply (nodeOf x)).comp (continuous_subtype_val.comp continuous_fst)
    exact Complex.continuous_im.comp (continuous_const.mul this)
  have h0 : (-2 * Real.pi * (0 : F.Npar o₀ × F.𝔡.E).1.1 (nodeOf x) : ℂ).im = 0 := by
    change (-2 * Real.pi * (0 : ℂ) : ℂ).im = 0; rw [mul_zero, Complex.zero_im]
  filter_upwards [eventually_neckO o₀, eventually_const o₀, hc.continuousAt.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (lt_of_lt_of_eq (neg_lt_zero.2 Real.pi_pos) h0.symm) (lt_of_eq_of_lt h0 Real.pi_pos))] with w a1 a2 a3
  have e1 : (F.gpar .exponential (neckO o₀ w)).2.1 (nodeOf x) = (twoScale.1 : ℂ) ^ 2 * (gluingConst (o₀.1.1 (nodeOf x)) * neckFac o₀ w.1 (nodeOf x)) := by
    refine (innerPar_val (hs (neckO o₀ w)) _).trans ?_
    rw [c, GluingProfile.par_val]
    refine congrArg (fun b : ℂ => (twoScale.1 : ℂ) ^ 2 * b) ((congrArg gluingConst ?_).trans (a2 (nodeOf x)))
    exact congrFun (congrArg Prod.fst a1) (nodeOf x)
  have e2 : (frozenBase hs o₀).c₀.at' x = (twoScale.1 : ℂ) ^ 2 * gluingConst (o₀.1.1 (nodeOf x)) := by
    refine (innerPar_val (hs o₀) (nodeOf x)).trans ?_
    rw [c, GluingProfile.par_val]; rfl
  have h2 : (twoScale.1 : ℂ) ^ 2 * gluingConst (o₀.1.1 (nodeOf x)) ≠ 0 := by rwa [← e2]
  rw [e1, e2, ← mul_assoc, mul_div_cancel_left₀ _ h2]
  exact Complex.log_exp a3.1 a3.2.le

/-- **The class of the variation of a neck.** Let `z = (z_n)` be a change of the gluing lengths and twists of the necks of `α_{o₀}`, and `V` a smooth vector field on `α_{o₀}` which on the necks is `-2π z_n χ(ζ) ζ ∂_ζ` up to holomorphic fields, and satisfies `∂̄V = 0` at the points off the necks. Then the variation belonging to `(z, 0)` is the form `2i ∂̄V`. The values of `V` at the special points are arbitrary, so the class of `∂̄V` in `H¹` is in general not `0`. -/
theorem neckVar_eq_dbar (hF : IsUniformizing .exponential F) (z : F.Npar o₀) {V : (F.surf .exponential o₀).X.S → E2} {A : Omega01 (F.surf .exponential o₀).X.j} (hA : IsDbar (F.surf .exponential o₀).X.j V A.val)
    (hV : ∀ y, (∃ p, (frozenBase (short_exponential F) o₀).Free p ∧ (frozenBase (short_exponential F) o₀).q p = y ∧ A.val y = 0) ∨
      ∃ x p, p ∈ (frozenBase (short_exponential F) o₀).𝒟.dom (frozenBase (short_exponential F) o₀).c₀ ∧ (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ p ∈ (frozenBase (short_exponential F) o₀).𝒟.cdisk x 1 ∧ (frozenBase (short_exponential F) o₀).q p = y ∧
        IsTwistAt (frozenBase (short_exponential F) o₀) V x (-2 * Real.pi * z.1 (nodeOf x)) p) :
    (neckVar o₀ hF).A (z, 0) = (2 * Complex.I : ℂ) • A := by
  have hs := short_exponential F
  let ι : F.Npar o₀ →L[ℝ] F.Npar o₀ × F.𝔡.E := ContinuousLinearMap.inl ℝ _ _
  let τ : F.Npar o₀ → GluePar (frozenBase hs o₀).𝒟 := fun w => F.gpar .exponential (neckO o₀ (ι w))
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := by have := ι.continuous.tendsto 0; rwa [map_zero] at this
  have h0 : τ 0 = (⟨(frozenBase hs o₀).k₀, (frozenBase hs o₀).agrees⟩, (frozenBase hs o₀).c₀) := by
    change F.gpar .exponential (neckO o₀ (ι 0)) = _
    rw [map_zero, neckO_zero]; rfl
  have hc : ContDiffAt ℝ ∞ (fun w => (neckO o₀ (ι w)).1) 0 := ContDiffAt.comp (0 : F.Npar o₀) (g := fun w => (neckO o₀ w).1) (f := ι) (by rw [map_zero]; exact contDiffAt_neckO o₀) ι.contDiff.contDiffAt
  obtain ⟨h1, h2⟩ := smooth_gpar hs hc
  have hk : ∀ᶠ w in 𝓝 (0 : F.Npar o₀), (τ w).1.1 = (frozenBase hs o₀).k₀ := by
    filter_upwards [hι.eventually (eventually_neckO o₀)] with w hw
    change F.𝔡.j (neckO o₀ (ι w)).1.2 = F.𝔡.j o₀.1.2
    rw [hw]; exact congrArg F.𝔡.j (add_zero _)
  have hd : ∀ y, fderiv ℝ (fun w => (neckJ o₀ w).J y) 0 (z, 0) = fderiv ℝ (fun w => (K (frozenTwist hs o₀) (τ w)).J y) 0 z := fun y => by
    have a1 : HasFDerivAt (fun w => (neckJ o₀ w).J y) (fderiv ℝ (fun w => (neckJ o₀ w).J y) 0) (ι 0) := by
      rw [map_zero]; exact ((SmoothFamilyAt.contDiffAt (smoothJ_neckJ o₀) y).differentiableAt (by simp)).hasFDerivAt
    have a2 := (HasFDerivAt.comp (0 : F.Npar o₀) (g := fun w => (neckJ o₀ w).J y) (f := ι) a1 ι.hasFDerivAt).fderiv
    exact (congrArg (fun T : F.Npar o₀ →L[ℝ] E2 →L[ℝ] E2 => T z) a2).symm
  refine Omega01.ext fun y v => ?_
  rw [neckVar_val, hd]
  rcases hV y with ⟨p, hp, rfl, h⟩ | ⟨x, p, hp, hx0, hx, rfl, h⟩
  · rw [fderiv_K_free (frozenTwist hs o₀) h0 h2 hk hp, Omega01.smul_apply, h]
    simp
  · let L' : F.Npar o₀ →L[ℝ] ℂ := ((-2 * Real.pi : ℂ) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α.X.nodes => ℂ) (nodeOf x)).comp (F.Npar o₀).subtypeL)).restrictScalars ℝ
    have hL : HasFDerivAt (fun w => Complex.log ((τ w).2.1 (nodeOf x) / (frozenBase hs o₀).c₀.at' x)) L' 0 := L'.hasFDerivAt.congr_of_eventuallyEq (hι.eventually (eventually_log o₀ x hx0))
    exact fderiv_K_eq_dbar (frozenTwist hs o₀) h0 h1 h2 hp hx0 hx hL h hA v

/-- **In `H¹`** the variation belonging to `(z, 0)` is `2i [∂̄V]`. -/
theorem neckVar_cls (hF : IsUniformizing .exponential F) (z : F.Npar o₀) {V : (F.surf .exponential o₀).X.S → E2} {A : Omega01 (F.surf .exponential o₀).X.j} (hA : IsDbar (F.surf .exponential o₀).X.j V A.val)
    (hV : ∀ y, (∃ p, (frozenBase (short_exponential F) o₀).Free p ∧ (frozenBase (short_exponential F) o₀).q p = y ∧ A.val y = 0) ∨
      ∃ x p, p ∈ (frozenBase (short_exponential F) o₀).𝒟.dom (frozenBase (short_exponential F) o₀).c₀ ∧ (frozenBase (short_exponential F) o₀).c₀.at' x ≠ 0 ∧ p ∈ (frozenBase (short_exponential F) o₀).𝒟.cdisk x 1 ∧ (frozenBase (short_exponential F) o₀).q p = y ∧
        IsTwistAt (frozenBase (short_exponential F) o₀) V x (-2 * Real.pi * z.1 (nodeOf x)) p) :
    (neckVar o₀ hF).cls (z, 0) = (2 * Complex.I : ℂ) • General.H1.mk (F.surf .exponential o₀).X.j (F.surf .exponential o₀).Z A := by
  rw [DomainVar.cls_apply, neckVar_eq_dbar o₀ hF z hA hV, DomainVar.mk_smul]

end Neck

/-! ## 4. Several pieces -/

section Pieces

variable {L I : Type} [Fintype I] {α : I → MarkedSurface L} {F : ∀ c, LocalFamily (α c)} (o : ∀ c, (F c).O)

/-- **The variations of a glued surface with several pieces**: the complex structure is the multiplication by `i` on all parameters `(z_n, e)`. -/
theorem rot_sigma_neckVar (hF : ∀ c, IsUniformizing .exponential (F c)) (h𝔡 : ∀ c, (F c).𝔡.IsStronglyComplex) (w : ∀ c, (F c).Npar (o c) × (F c).𝔡.E) :
    (DomainVar.sigma fun c => neckVar (o c) (hF c)).rot w = Complex.I • w := funext fun c => by
  rw [rot_sigma, neckVar_rot _ _ (h𝔡 c)]; rfl

end Pieces

end SFT.Orientation
