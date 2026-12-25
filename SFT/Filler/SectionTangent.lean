import SFT.Filler.SectionMap

/-!
# The tangent space `C ⊕ sec`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Theorem 3.20.

The derivative of the coordinates `Θ` of `SectionMap` at the building `ũ₀ = (a, u)`, `v₀ = (n₀, h₀)`.

* `ParField.dfld`: the derivative `X_{n'}` of the field `E_n` at `n₀`. **`dfld_polar`**: in the disc at a puncture `X_{n'} = β(s) (b, Λ(Φ u) (λ ∂_t κ(γ(ε k t + m₀))))` with the constants `(b, λ)` of `n'` at the
  puncture; `dfld_off`: it vanishes off the discs; `dfld_tan`: it is tangent to `ℝ × Q`.
* `derMap`: the derivative of `v ↦ mapOf v y` at `v₀`. **`SecMap.hasFDerivAt_mapOf_fwd`**: `(n', h) ↦ X_{n'}(y) + h(y)` is the derivative of `(n, h) ↦ Θ(n, h)(y)`.
* **`SecMap.scDeriv_spec`**: the sc-derivative `T` of `Θ` at `(n₀, 0)` is `T(n', h) = (n', X_{n'} + h)`. **`SecMap.injective_scDeriv`**, **`SecMap.range_scDeriv`**: it is injective, and its image is the space of the
  elements of the space of maps whose values along `ũ₀` are tangent to `ℝ × Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [Fintype (FreePunct B)]

/-! ## 1. The derivative of the field -/

namespace ParField

variable {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) (𝒜 : Ambient J (emC L))

lemma contDiff_stdMap {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hB : B.IsBuilding 3 (δ.δ 0).δ) : ContDiff ℝ ∞ fun m : NPar B => stdMap 𝔅 L m y := by
  refine contMDiff_iff_contDiff.1 fun m => ?_
  exact ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (f := fun m => (m, y)) m (contMDiffAt_stdMap hB (q := (m, y)) hy) (contMDiffAt_id.prodMk contMDiffAt_const)

lemma contDiff_fld {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : ContDiff ℝ ∞ fun m : NPar B => D.fld 𝒜 m y := by
  classical
  have h1 : ContDiff ℝ ∞ fun m : NPar B => D.D m y := contMDiff_iff_contDiff.1 fun m =>
    ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => D.D q.1 q.2) (f := fun m => (m, y)) m (D.std_D.smooth (m, y) hy) (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contDiff_fst.comp (contDiff_stdMap (𝔅 := 𝔅) (L := L) hy hB)).sub contDiff_const).prodMk ((D.contDiff_lam 𝒜).comp (contDiff_const.prodMk h1))

/-- **The derivative of the field in the parameters.** -/
def dfld (y : (NodedSurface.sigma Y).S) : NPar B →L[ℝ] ℝ × (Fin N → ℝ) := fderiv ℝ (fun m => D.fld 𝒜 m y) (ZSp.par v₀)

lemma hasFDerivAt_fld {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : HasFDerivAt (fun m => D.fld 𝒜 m y) (D.dfld 𝒜 y) (ZSp.par v₀) :=
  ((D.contDiff_fld 𝒜 hy).differentiable (by simp) _).hasFDerivAt

/-- The derivative of the field vanishes off the discs. -/
theorem dfld_off {y : (NodedSurface.sigma Y).S} (hy : ∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) : D.dfld 𝒜 y = 0 := by
  have h1 : (fun m => D.fld 𝒜 m y) = fun _ => 0 := funext fun m => D.fld_off 𝒜 m hy
  rw [dfld, h1]; exact fderiv_const_apply _

/-- **The derivative of the field is tangent.** -/
theorem dfld_tan {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (m : NPar B) : ∃ v : E, (D.dfld 𝒜 y m).2 = tanMap E (emC L) (B.u y) v := by
  let l : ℝ × (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ)
  have h1 : HasFDerivAt (fun m => (D.fld 𝒜 m y).2) (l.comp (D.dfld 𝒜 y)) (ZSp.par v₀) := l.hasFDerivAt.comp _ (D.hasFDerivAt_fld 𝒜 hy)
  have h2 : HasFDerivAt (fun m => 𝒜.pr (emC L (B.u y)) (D.fld 𝒜 m y).2) ((𝒜.pr (emC L (B.u y))).comp (l.comp (D.dfld 𝒜 y))) (ZSp.par v₀) := (𝒜.pr (emC L (B.u y))).hasFDerivAt.comp _ h1
  have h3 : (fun m => 𝒜.pr (emC L (B.u y)) (D.fld 𝒜 m y).2) = fun m => (D.fld 𝒜 m y).2 := funext fun m => by
    obtain ⟨v, hv⟩ := D.fld_tan 𝒜 m y
    rw [hv, 𝒜.pr_tan]
  rw [h3] at h2
  have h4 := congrArg (fun T : NPar B →L[ℝ] (Fin N → ℝ) => T m) (h1.unique h2)
  obtain ⟨v, hv⟩ := 𝒜.pr_mem (B.u y) (D.dfld 𝒜 y m).2
  exact ⟨v, h4.trans hv⟩

include D in
/-- The derivative of the loops in the charts: `λ ∂_t κ(γ(ε k t + m₀))`. -/
theorem hasDerivAt_loopDiff (e : PEnd B) (m : NPar B) (t : ℝ) : HasDerivAt (fun τ : ℝ => loopDiff L κ (ZSp.par v₀) e (ZSp.par v₀ + τ • m, t))
    ((endConst m e).2 • deriv (fun t : ℝ => κ e.pt (L.γ e.pt (angE e (ZSp.par v₀, t)))) t) 0 := by
  let f : ℝ → F := fun t => κ e.pt (L.γ e.pt (angE e (ZSp.par v₀, t)))
  set c := (endConst m e).2 with hc
  have hk : e.sgn * covOf B e.pt * c = e.phase m := by
    have h1 : (covOf B e.pt : ℝ) ≠ 0 := covOf_ne_zero (B := B) _
    rw [hc, endConst]
    change _ * (e.sgn * e.phase m / _) = _
    rw [mul_div_assoc', div_eq_iff h1]
    linear_combination (e.phase m * covOf B e.pt) * e.sgn_mul_self
  have hf : ∀ τ : ℝ, loopDiff L κ (ZSp.par v₀) e (ZSp.par v₀ + τ • m, t) = f (t + τ * c) - f t := fun τ => by
    have h1 : angE e (ZSp.par v₀ + τ • m, t) = angE e (ZSp.par v₀, t + τ * c) := by
      simp only [angE, e.phase_add]
      congr 1
      linear_combination (-τ) * hk
    simp only [loopDiff, h1, f]
  have hd : DifferentiableAt ℝ (fun τ : ℝ => loopDiff L κ (ZSp.par v₀) e (ZSp.par v₀ + τ • m, t)) 0 :=
    ((D.contDiff_loopDiff e).comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const)).differentiable (by simp) 0
  have hd' := hd.hasDerivAt
  simp only [hf] at hd' ⊢
  set g' := deriv (fun τ : ℝ => f (t + τ * c) - f t) 0
  by_cases h0 : c = 0
  · rw [h0, zero_smul]
    simp only [mul_zero, add_zero, sub_self]
    exact hasDerivAt_const _ _
  · have h1 : HasDerivAt f (c⁻¹ • g') t := by
      have h2 : HasDerivAt (fun s : ℝ => (s - t) * c⁻¹) c⁻¹ t := by simpa using ((hasDerivAt_id t).sub_const t).mul_const c⁻¹
      have h3 : HasDerivAt (fun τ : ℝ => f (t + τ * c) - f t) g' ((t - t) * c⁻¹) := by rw [sub_self, zero_mul]; exact hd'
      have h4 := (h3.scomp t h2).add_const (f t)
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [comp_apply, sub_add_cancel]
      rw [inv_mul_cancel_right₀ h0, add_sub_cancel]
    rw [show deriv (fun t : ℝ => κ e.pt (L.γ e.pt (angE e (ZSp.par v₀, t)))) t = c⁻¹ • g' from h1.deriv, smul_inv_smul₀ h0]
    exact hd'

open Classical in
/-- **The derivative of the field in the disc at a puncture**, with the constants `(b, λ)` of `endConst`. -/
theorem dfld_polar (e : PEnd B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (m : NPar B) (hy : (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p ∉ B.punct) :
    D.dfld 𝒜 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) m = β₀ p.1 • ((endConst m e).1, D.lam 𝒜 (emC L (B.u ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p)))
      (Pi.single e ((endConst m e).2 • deriv (fun t : ℝ => κ e.pt (L.γ e.pt (angE e (ZSp.par v₀, t)))) p.2))) := by
  set y := (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p with hydef
  have h1 : HasDerivAt (fun τ : ℝ => D.fld 𝒜 (ZSp.par v₀ + τ • m) y) (D.dfld 𝒜 y m) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => ZSp.par v₀ + τ • m) m 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (ZSp.par v₀)
    have h3 : HasFDerivAt (fun m => D.fld 𝒜 m y) (D.dfld 𝒜 y) (ZSp.par v₀ + (0 : ℝ) • m) := by rw [zero_smul, add_zero]; exact D.hasFDerivAt_fld 𝒜 hy
    exact h3.comp_hasDerivAt 0 h2
  refine h1.unique ?_
  have h4 := D.hasDerivAt_loopDiff e m p.2
  have h5 : HasDerivAt (fun τ : ℝ => e.cst (ZSp.par v₀ + τ • m) - e.cst (ZSp.par v₀)) (endConst m e).1 0 := by
    simp only [e.cst_add, add_sub_cancel_left]
    have h8 := (hasDerivAt_id (0 : ℝ)).mul_const (e.cst m)
    rw [one_mul] at h8
    exact h8
  let l : F →L[ℝ] (Fin N → ℝ) := (𝒜.pr (emC L (B.u y))).comp (D.link e (emC L (B.u y)))
  have h6 := (h5.prodMk (l.hasFDerivAt.comp_hasDerivAt 0 h4)).const_smul (β₀ p.1)
  have h7 : (fun τ : ℝ => D.fld 𝒜 (ZSp.par v₀ + τ • m) y) = fun τ : ℝ => β₀ p.1 • (e.cst (ZSp.par v₀ + τ • m) - e.cst (ZSp.par v₀), l (loopDiff L κ (ZSp.par v₀) e (ZSp.par v₀ + τ • m, p.2))) :=
    funext fun τ => by rw [hydef, D.fld_polar 𝒜 _ e hp, D.lam_single']; rfl
  rw [h7, D.lam_single']
  exact h6

end ParField

/-! ## 2. The derivative of `Θ` -/

namespace SecSp

variable {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}

/-- The parameters as a continuous linear map. -/
def parL (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) : (SecSp 𝒜 h) 0 →L[ℝ] NPar B :=
  { toFun := par, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := continuous_par }

@[simp] lemma parL_apply (p : (SecSp 𝒜 h) 0) : parL 𝒜 h p = par p := rfl

/-- The centre on level `1`. -/
def cen₁ (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (v₀ : (ZSp δ hB N) 0) : (SecSp 𝒜 h) 1 := (ZSp.par v₀, 0)

lemma toBase_cen₁ : (SecSp 𝒜 h).toBase 1 (cen₁ 𝒜 h v₀) = cen 𝒜 h v₀ := by
  let _ := hB.fintypeFree
  exact Prod.ext rfl (map_zero ((sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase 1))

end SecSp

/-- The parameters as a continuous linear map on the space of maps. -/
def parZ (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : (ZSp δ hB N) 0 →L[ℝ] NPar B :=
  { toFun := ZSp.par, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := by
      obtain rfl : ‹Fintype (FreePunct B)› = hB.fintypeFree := Subsingleton.elim _ _
      exact continuous_fst }

/-- The part in the weighted space as a continuous linear map. -/
def restZ (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : (ZSp δ hB N) 0 →L[ℝ] ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) 0 :=
  { toFun := ZSp.rest, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := by let _ := hB.fintypeFree; exact continuous_snd }

variable (𝔅 L) in
/-- **The derivative of `v ↦ mapOf v y` at `v₀`**: the field along `ũ₀` given by an element of the space of maps. -/
def derMap (v₀ : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : (ZSp δ hB N) 0 →L[ℝ] ℝ × RN N :=
  ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y).comp (restZ hB N) + (fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀)).comp (parZ hB N)

theorem hasFDerivAt_mapOf (v₀ : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : HasFDerivAt (fun v => mapOf δ 𝔅 L hB v y) (derMap 𝔅 L v₀ y) v₀ := by
  have h1 : (fun v => mapOf δ 𝔅 L hB v y) = fun v => (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (restZ hB N v) + stdMap 𝔅 L (parZ hB N v) y := funext fun v => mapOf_eq ..
  rw [h1]
  refine (((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y).comp (restZ hB N)).hasFDerivAt.add ?_
  have h2 : HasFDerivAt (fun m : NPar B => stdMap 𝔅 L m y) (fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀)) (parZ hB N v₀) :=
    ((ParField.contDiff_stdMap (𝔅 := 𝔅) (L := L) hy hB).differentiable (by simp) _).hasFDerivAt
  exact h2.comp v₀ (parZ hB N).hasFDerivAt

namespace SecMap

variable {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}
  {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀} (M : SecMap D 𝒜 h)

/-- **The derivative of `(n, h) ↦ Θ(n, h)(y)` is `(n', h) ↦ X_{n'}(y) + h(y)`.** -/
theorem hasFDerivAt_mapOf_fwd {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) : HasFDerivAt (fun p => mapOf δ 𝔅 L hB (M.fwd p) y)
    ((cvT N).toContinuousLinearMap.comp ((D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y)) (SecSp.cen 𝒜 h v₀) := by
  have h1 : HasFDerivAt (fun p : (SecSp 𝒜 h) 0 => D.fld 𝒜 (SecSp.par p) y + SecSp.val p y) ((D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y) (SecSp.cen 𝒜 h v₀) := by
    refine HasFDerivAt.add ?_ (SecSp.valL 𝒜 h y).hasFDerivAt
    have h2 : HasFDerivAt (fun m => D.fld 𝒜 m y) (D.dfld 𝒜 y) (SecSp.parL 𝒜 h (SecSp.cen 𝒜 h v₀)) := D.hasFDerivAt_fld 𝒜 hy
    exact h2.comp _ (SecSp.parL 𝒜 h).hasFDerivAt
  have h3 : D.fld 𝒜 (SecSp.par (SecSp.cen 𝒜 h v₀)) y + SecSp.val (SecSp.cen 𝒜 h v₀) y = 0 := by rw [SecSp.val_cen, SecSp.par_cen, D.fld_zero 𝒜 hy, add_zero]
  have h4 : Differentiable ℝ (S.map B.a y) := by
    have : ContDiff ℝ ∞ (S.map B.a y) := (contDiff_const.add contDiff_fst).prodMk (S.F.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
    exact this.differentiable (by simp)
  have h5 : HasFDerivAt (S.map B.a y) (fderiv ℝ (S.map B.a y) 0) (D.fld 𝒜 (SecSp.par (SecSp.cen 𝒜 h v₀)) y + SecSp.val (SecSp.cen 𝒜 h v₀) y) := by rw [h3]; exact (h4 0).hasFDerivAt
  have h6 := (cvT N).toContinuousLinearMap.hasFDerivAt.comp _ (HasFDerivAt.comp (g := S.map B.a y) (f := fun p : (SecSp 𝒜 h) 0 => D.fld 𝒜 (SecSp.par p) y + SecSp.val p y) (SecSp.cen 𝒜 h v₀) h5 h1)
  have h7 : (fderiv ℝ (S.map B.a y) 0).comp ((D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y) = (D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y := by
    ext1 p
    obtain ⟨v₁, hv₁⟩ := D.dfld_tan 𝒜 hy (SecSp.par p)
    obtain ⟨v₂, hv₂⟩ := SecSp.val_tan p y
    have h8 : D.dfld 𝒜 y (SecSp.par p) + SecSp.val p y = ((D.dfld 𝒜 y (SecSp.par p)).1 + (SecSp.val p y).1, tanMap E (emC L) (B.u y) (v₁ + v₂)) :=
      Prod.ext rfl (by rw [Prod.snd_add, hv₁, hv₂, map_add])
    change fderiv ℝ (S.map B.a y) 0 (D.dfld 𝒜 y (SecSp.par p) + SecSp.val p y) = D.dfld 𝒜 y (SecSp.par p) + SecSp.val p y
    rw [h8, S.fderiv_map]
  rw [h7] at h6
  refine h6.congr_of_eventuallyEq ?_
  filter_upwards [(M.isOpen_O.preimage SecSp.continuous_par).mem_nhds (show SecSp.cen 𝒜 h v₀ ∈ SecSp.par ⁻¹' M.O from M.mem_O)] with p hp using M.mapOf_fwd p hp y hy

/-- The sc-derivative of `Θ` at `(n₀, 0)`. -/
def tan : (SecSp 𝒜 h) 0 →L[ℝ] (ZSp δ hB N) 0 := scDeriv (E := SecSp 𝒜 h) (F := ZSp δ hB N) {p | SecSp.par p ∈ M.O} M.fwd (SecSp.cen₁ 𝒜 h v₀)

lemma hasFDerivAt_fwd : HasFDerivAt (M.fwd ∘ (SecSp 𝒜 h).toBase 1) (M.tan.comp ((SecSp 𝒜 h).toBase 1)) (SecSp.cen₁ 𝒜 h v₀) := by
  have h1 : SecSp.cen₁ 𝒜 h v₀ ∈ (SecSp 𝒜 h).lvlSet {p | SecSp.par p ∈ M.O} 1 := by
    change SecSp.par ((SecSp 𝒜 h).toBase 1 (SecSp.cen₁ 𝒜 h v₀)) ∈ M.O
    rw [SecSp.toBase_cen₁]; exact M.mem_O
  refine (M.smooth_fwd.isSc1.isSc1With_scDeriv.hasFDerivWithinAt _ h1).hasFDerivAt ?_
  exact ((M.isOpen_O.preimage SecSp.continuous_par).preimage ((SecSp 𝒜 h).toBase 1).continuous).mem_nhds h1

lemma ext_dense {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T T' : (SecSp 𝒜 h) 0 →L[ℝ] V} (hT : T.comp ((SecSp 𝒜 h).toBase 1) = T'.comp ((SecSp 𝒜 h).toBase 1)) : T = T' :=
  ContinuousLinearMap.coeFn_injective ((SecSp 𝒜 h).denseRange_inclK 0 1 |>.equalizer T.continuous T'.continuous (funext fun x => congrArg (fun U : (SecSp 𝒜 h) 1 →L[ℝ] V => U x) hT))

/-- **The sc-derivative of `Θ`**: `T(n', h) = (n', X_{n'} + h)`. -/
theorem scDeriv_spec (h₀ : IsCenter 𝔅 L v₀) (p : (SecSp 𝒜 h) 0) : ZSp.par (M.tan p) = SecSp.par p ∧
    ∀ y ∉ B.punct, derMap 𝔅 L v₀ y (M.tan p) = cvT N (D.dfld 𝒜 y (SecSp.par p) + SecSp.val p y) := by
  have hc : M.fwd ((SecSp 𝒜 h).toBase 1 (SecSp.cen₁ 𝒜 h v₀)) = v₀ := by rw [SecSp.toBase_cen₁, M.fwd_cen h₀]
  constructor
  · have h1 : HasFDerivAt (fun x => parZ hB N (M.fwd ((SecSp 𝒜 h).toBase 1 x))) ((parZ hB N).comp (M.tan.comp ((SecSp 𝒜 h).toBase 1))) (SecSp.cen₁ 𝒜 h v₀) := (parZ hB N).hasFDerivAt.comp _ M.hasFDerivAt_fwd
    have h2 : (fun x => parZ hB N (M.fwd ((SecSp 𝒜 h).toBase 1 x))) = fun x => ((SecSp.parL 𝒜 h).comp ((SecSp 𝒜 h).toBase 1)) x := funext fun x => M.par_fwd _
    rw [h2] at h1
    have h3 := h1.unique ((SecSp.parL 𝒜 h).comp ((SecSp 𝒜 h).toBase 1)).hasFDerivAt
    have h4 : (parZ hB N).comp M.tan = SecSp.parL 𝒜 h := ext_dense h3
    exact congrArg (fun T : (SecSp 𝒜 h) 0 →L[ℝ] NPar B => T p) h4
  · intro y hy
    have h1 : HasFDerivAt (fun v => mapOf δ 𝔅 L hB v y) (derMap 𝔅 L v₀ y) ((M.fwd ∘ (SecSp 𝒜 h).toBase 1) (SecSp.cen₁ 𝒜 h v₀)) := by
      rw [comp_apply, hc]; exact hasFDerivAt_mapOf v₀ hy
    have h2 := h1.comp _ M.hasFDerivAt_fwd
    have h3 : HasFDerivAt (fun p => mapOf δ 𝔅 L hB (M.fwd p) y) ((cvT N).toContinuousLinearMap.comp ((D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y))
        ((SecSp 𝒜 h).toBase 1 (SecSp.cen₁ 𝒜 h v₀)) := by rw [SecSp.toBase_cen₁]; exact M.hasFDerivAt_mapOf_fwd hy
    have h4 := h2.unique (h3.comp _ ((SecSp 𝒜 h).toBase 1).hasFDerivAt)
    have h5 : (derMap 𝔅 L v₀ y).comp M.tan = (cvT N).toContinuousLinearMap.comp ((D.dfld 𝒜 y).comp (SecSp.parL 𝒜 h) + SecSp.valL 𝒜 h y) := ext_dense h4
    exact congrArg (fun T : (SecSp 𝒜 h) 0 →L[ℝ] ℝ × RN N => T p) h5

/-- **The sc-derivative of `Θ` is injective.** -/
theorem injective_scDeriv (h₀ : IsCenter 𝔅 L v₀) : Injective M.tan := by
  intro p q hpq
  obtain ⟨h1, h2⟩ := M.scDeriv_spec h₀ p
  obtain ⟨h3, h4⟩ := M.scDeriv_spec h₀ q
  have h5 : SecSp.par p = SecSp.par q := by rw [← h1, ← h3, hpq]
  refine SecSp.ext h5 fun y => ?_
  by_cases hy : y ∈ B.punct
  · rw [SecSp.val_punct _ hy, SecSp.val_punct _ hy]
  · have h6 := (h2 y hy).symm.trans ((congrArg _ hpq).trans (h4 y hy))
    rw [h5] at h6
    exact add_left_cancel ((cvT N).injective h6)

/-- **The image of the sc-derivative of `Θ`** is the space of the elements whose values along `ũ₀` are tangent to `ℝ × Q`. -/
theorem range_scDeriv (h₀ : IsCenter 𝔅 L v₀) : range M.tan = {w | ∀ y ∉ B.punct, ∃ v : E, crdN N (derMap 𝔅 L v₀ y w).2 = tanMap E (emC L) (B.u y) v} := by
  have hM := isMatched_mapBundle 𝒜 h
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨p, rfl⟩ y hy
    obtain ⟨v₁, hv₁⟩ := D.dfld_tan 𝒜 hy (SecSp.par p)
    obtain ⟨v₂, hv₂⟩ := SecSp.val_tan p y
    refine ⟨v₁ + v₂, ?_⟩
    rw [(M.scDeriv_spec h₀ p).2 y hy, cvT_apply, map_add, ← hv₁, ← hv₂]
    exact (crdN N).apply_symm_apply _
  · obtain ⟨T₁, hT₁⟩ := (endSystem δ hB).exists_clmOp (Nat.le_succ 2) (cvT N).symm.toContinuousLinearMap
    obtain ⟨Tp, hTp⟩ := exists_toSec hM (Nat.le_succ 2)
    let p₀ : (SecSp 𝒜 h) 0 := SecSp.mk (ZSp.par w) 0
    obtain ⟨a1, a2⟩ := M.scDeriv_spec h₀ p₀
    let p : (SecSp 𝒜 h) 0 := SecSp.mk (ZSp.par w) (Tp 0 (T₁ 0 (ZSp.rest w - ZSp.rest (M.tan p₀))))
    obtain ⟨b1, b2⟩ := M.scDeriv_spec h₀ p
    have key : ∀ y ∉ B.punct, derMap 𝔅 L v₀ y (M.tan p) = derMap 𝔅 L v₀ y w := fun y hy => by
      have c1 : (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest w - ZSp.rest (M.tan p₀)) = derMap 𝔅 L v₀ y w - derMap 𝔅 L v₀ y (M.tan p₀) := by
        change _ = ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest w) + fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀) (ZSp.par w)) -
          ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest (M.tan p₀)) + fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀) (ZSp.par (M.tan p₀)))
        rw [a1, map_sub]
        exact (add_sub_add_right_eq_sub _ _ _).symm
      have c2 : derMap 𝔅 L v₀ y (M.tan p₀) = cvT N (D.dfld 𝒜 y (ZSp.par w)) := by
        rw [a2 y hy]; congr 1; exact (congrArg _ (map_zero _)).trans (add_zero _)
      have c3 : SecSp.val p y = (cvT N).symm (derMap 𝔅 L v₀ y w) - D.dfld 𝒜 y (ZSp.par w) := by
        have e1 : SecSp.val p y = 𝒜.aP (emC L (B.u y)) ((endSystem δ hB).ev (ℝ × (Fin N → ℝ)) (Nat.le_succ 2) 0 y (T₁ 0 (ZSp.rest w - ZSp.rest (M.tan p₀)))) := hTp 0 _ y
        have e2 : (endSystem δ hB).ev (ℝ × (Fin N → ℝ)) (Nat.le_succ 2) 0 y (T₁ 0 (ZSp.rest w - ZSp.rest (M.tan p₀))) = (cvT N).symm (derMap 𝔅 L v₀ y w) - D.dfld 𝒜 y (ZSp.par w) := by
          rw [hT₁, c1, c2]
          change (cvT N).symm (_ - _) = _
          rw [map_sub, (cvT N).symm_apply_apply]
        obtain ⟨v₁, hv₁⟩ := D.dfld_tan 𝒜 hy (ZSp.par w)
        obtain ⟨v₂, hv₂⟩ := hw y hy
        have e3 : (cvT N).symm (derMap 𝔅 L v₀ y w) - D.dfld 𝒜 y (ZSp.par w) = ((derMap 𝔅 L v₀ y w).1 - (D.dfld 𝒜 y (ZSp.par w)).1, tanMap E (emC L) (B.u y) (v₂ - v₁)) := by
          refine Prod.ext rfl ?_
          rw [map_sub, ← hv₁, ← hv₂]; rfl
        rw [e1, e2, e3]
        exact 𝒜.aP_tv _ _
      rw [b2 y hy, c3, show SecSp.par p = ZSp.par w from rfl, add_sub_cancel, (cvT N).apply_symm_apply]
    refine ⟨p, ZSp.ext b1 (EndSystem.ev_injective fun y => ?_)⟩
    by_cases hy : y ∈ B.punct
    · exact ((EndSystem.ev_mem _).2.1 _ hy).trans ((EndSystem.ev_mem _).2.1 _ hy).symm
    · have d1 : (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest (M.tan p)) + fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀) (ZSp.par (M.tan p)) =
          (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest w) + fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m y) (ZSp.par v₀) (ZSp.par w) := key y hy
      rw [show ZSp.par (M.tan p) = ZSp.par w from b1] at d1
      exact add_right_cancel d1

end SecMap

end SFT.Filler
