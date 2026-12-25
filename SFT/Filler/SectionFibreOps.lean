import SFT.Filler.SectionFibreFamily
import SFT.Filler.SectionFibreLin
import SFT.Building.BundleFibreChange

/-!
# The change of the fibre: multiplication of forms by real linear maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

A `(0,1)`-form can be multiplied by complex linear maps of the values. On a disc it is given by its value on `∂_s`, and there it can also be multiplied by a real linear map `S`:
the new form has the value `S ξ(∂_s)` on `∂_s`. With `S = linP S + antP S ∘ conj` this is a sum of two multiplications by complex linear maps, one after the conjugation of `ξ(∂_s)`.

* `exists_conjOp`: the operator `ξ ↦ β(s) conj ξ(∂_s)` on the discs, `0` elsewhere.
* `MapFamily.exists_mulFamily`: multiplication by `c(w_p)`, `c` complex linear, as a family of fibre maps.
* **`MapFamily.exists_realMul`**: a family of fibre maps for a smooth family `S(q)` of real linear maps: it is `ξ ↦ S(w_p) ξ` where `S(w_p)` is complex linear on the values of `ξ`, and
  `ξ(∂_s) ↦ S(w_p) ξ(∂_s)` on the discs for `s ≥ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Orbit SFT.Filler

local notation "β₀" => Real.smoothTransition
local notation "S1" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-- The sum of two families of fibre maps. -/
theorem ScFibMap.add {E F F' : ScBanach} {C G : Set (E 0)} (hG : IsRelOpenInQuadrant E C G) {A B : E 0 → F 0 →L[ℝ] F' 0} (hA : ScFibMap G A) (hB : ScFibMap G B) : ScFibMap G fun u => A u + B u := by
  obtain ⟨A₁, a1, a2⟩ := hA.one
  obtain ⟨B₁, b1, b2⟩ := hB.one
  exact ⟨IsScSmooth.add (hG.prod_univ F).isScDomain hA.zero hB.zero, fun z => A₁ z + B₁ z, IsScSmooth.add (F := F'.shift) (hG.prod_univ F.shift).isScDomain a1 b1,
    fun u hu ξ => (map_add _ _ _).trans (congrArg₂ (· + ·) (a2 u hu ξ) (b2 u hu ξ))⟩

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local notation "𝐁" => EndBundle.const W (mulI F) mulI_mulI

/-- **The conjugation of the values on `∂_s`** on the discs, with the factor `β(s)`. -/
theorem exists_conjOp {φ : X.S → OpenPartialHomeomorph X.S ℂ} (hd : ∀ x ∈ W.pts, W.IsDisk (φ x) x)
    (hdis : ∀ x ∈ W.pts, ∀ x' ∈ W.pts, x ≠ x' → Disjoint ((φ x).symm '' closedBall 0 1) ((φ x').symm '' closedBall 0 1)) :
    ∃ R : ScOperator ((𝐁).sp 2 le_rfl) ((𝐁).sp 2 le_rfl), ∀ ξ,
      (∀ x ∈ W.pts, ∀ z : ℝ × ℝ, 0 ≤ z.1 → (𝐁).ev le_rfl 0 (X.polar (φ x) z) (R 0 ξ) =
        (𝐁).antiForm (φ x) (X.polar (φ x) z) (β₀ z.1 • conjC F ((𝐁).ev le_rfl 0 (X.polar (φ x) z) ξ (X.ds (φ x) (X.polar (φ x) z))))) ∧
      ∀ y, (∀ x ∈ W.pts, ∀ z : ℝ × ℝ, 0 ≤ z.1 → y ≠ X.polar (φ x) z) → (𝐁).ev le_rfl 0 y (R 0 ξ) = 0 := by
  classical
  let e : Cx F ≃L[ℝ] (Fin (Module.finrank ℝ (Cx F)) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have key : ∀ x : W.pts, ∃ R : ScOperator ((𝐁).sp 2 le_rfl) ((𝐁).sp 2 le_rfl), ∀ ξ, (∀ z : ℝ × ℝ, 0 ≤ z.1 → (𝐁).ev le_rfl 0 (X.polar (φ x) z) (R 0 ξ) =
        (𝐁).antiForm (φ x) (X.polar (φ x) z) (β₀ z.1 • conjC F ((𝐁).ev le_rfl 0 (X.polar (φ x) z) ξ (X.ds (φ x) (X.polar (φ x) z))))) ∧
      ∀ y, (y ∈ (φ x).source → 1 ≤ ‖φ x y‖ ∨ φ x y = 0) → (𝐁).ev le_rfl 0 y (R 0 ξ) = 0 := fun x => by
    have hw : 0 ≤ W.w 0 x := (W.pos x).le
    let M := SobModel.restr 2 (fun m => W.w m x) hw (W.mono x) (Ioi 0) measurableSet_Ioi
    have hk : ∀ m, 2 ≤ M.k m := fun m => Nat.le_add_right 2 m
    obtain ⟨A⟩ := exists_formOps (𝐁) (hd x x.2) x.2 (isCut_neckCut x.2) isSide_pos (M := M) hk ((conjC F).trans e) le_rfl (fun _ => rfl) fun _ => rfl
    obtain ⟨A'⟩ := exists_formOps (𝐁) (hd x x.2) x.2 (isCut_neckCut x.2) isSide_pos (M := M) hk e le_rfl (fun _ => rfl) fun _ => rfl
    refine ⟨A'.η.comp A.ρ, fun ξ => ⟨fun z hz => ?_, fun y hy => A'.η_zero 0 _ y hy⟩⟩
    obtain ⟨u, h1, h2⟩ := A'.η_apply 0 (A.ρ 0 ξ) z hz
    refine h1.trans (congrArg _ (e.injective (funext fun i => ?_)))
    rw [h2 hz, A.ρ_apply, neckCut_expPolar, map_smul]
    simp only [one_mul, Pi.smul_apply, smul_eq_mul]
    rfl
  choose R hR using key
  let T : X.S → ScOperator ((𝐁).sp 2 le_rfl) ((𝐁).sp 2 le_rfl) := fun x => if hx : x ∈ W.pts then R ⟨x, hx⟩ else ScOperator.zeroOp _ _
  have hT : ∀ (x) (hx : x ∈ W.pts), T x = R ⟨x, hx⟩ := fun x hx => by simp only [T, dif_pos hx]
  refine ⟨sumOp W.finite_pts.toFinset T, fun ξ => ?_⟩
  have hs : ∀ y, (𝐁).ev le_rfl 0 y (sumOp W.finite_pts.toFinset T 0 ξ) = ∑ x ∈ W.finite_pts.toFinset, (𝐁).ev le_rfl 0 y (T x 0 ξ) := fun y => by rw [sumOp_apply, map_sum]
  have h0 : ∀ x ∈ W.pts, ∀ y, (∀ z : ℝ × ℝ, 0 ≤ z.1 → y ≠ X.polar (φ x) z) → (𝐁).ev le_rfl 0 y (T x 0 ξ) = 0 := fun x hx y hy => by
    rw [hT x hx]
    refine (hR ⟨x, hx⟩ ξ).2 y fun hys => ?_
    by_contra hc
    push Not at hc
    obtain ⟨z, hz, -⟩ := exists_expPolar_eq hc.2
    refine hy z ?_ (by change y = (φ x).symm (expPolar z); rw [hz, (φ x).left_inv hys])
    have h1 := hc.1.le
    change ‖φ x y‖ ≤ 1 at h1
    rw [← hz, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at h1
    nlinarith [Real.pi_pos]
  refine ⟨fun x hx z hz => ?_, fun y hy => ?_⟩
  · rw [hs, Finset.sum_eq_single_of_mem x (W.finite_pts.mem_toFinset.2 hx) fun x' hx' hne => h0 x' (W.finite_pts.mem_toFinset.1 hx') _ fun z' hz' he => ?_, hT x hx]
    · exact (hR ⟨x, hx⟩ ξ).1 z hz
    · have m : ∀ (x : X.S) (z : ℝ × ℝ), 0 ≤ z.1 → X.polar (φ x) z ∈ (φ x).symm '' closedBall 0 1 := fun x z hz => ⟨expPolar z, by
        rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos], rfl⟩
      exact disjoint_left.1 (hdis x hx x' (W.finite_pts.mem_toFinset.1 hx') hne.symm) (m x z hz) (he ▸ m x' z' hz')
  · rw [hs]
    exact Finset.sum_eq_zero fun x hx => h0 x (W.finite_pts.mem_toFinset.1 hx) y (hy x (W.finite_pts.mem_toFinset.1 hx))

namespace MapFamily

variable {Z : ScBanach} {C U : Set (Z 0)} {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (𝓕 : W.MapFamily Z U V P) (hU : IsRelOpenInQuadrant Z C U)
include hU

/-- **Multiplication by `c(w_p)`**, `c` complex linear, as a family of fibre maps. -/
theorem exists_mulFamily {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {c : V → F →L[ℝ] F} (hc : ContDiff ℝ ∞ c)
    (hcJ : ∀ q v, c q (J₀ v) = J₀ (c q v)) :
    ∃ M : Z 0 → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W.cform hJ 2 le_rfl) 0, ScFibMap (E := Z) (F := W.cform hJ 2 le_rfl) (F' := W.cform hJ 2 le_rfl) U M ∧
      ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, (EndBundle.const W J₀ hJ).ev le_rfl 0 y (M p ξ) = (c (𝓕.w p y)).comp ((EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ) := by
  classical
  have hd := (hU.prod_univ (W.cform hJ 2 le_rfl)).isScDomain
  have hM := 𝓕.isScSmooth_mulFam hJ hc hcJ hU
  have hcont : ∀ p ∈ U, Continuous fun ξ => 𝓕.mulFam hJ hc hcJ hU (p, ξ) := fun p hp =>
    (hM.isSc1.isSc0.continuousOn_base).comp_continuous (Continuous.prodMk_right p) fun ξ => ⟨hp, mem_univ _⟩
  let M : Z 0 → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W.cform hJ 2 le_rfl) 0 := fun p => if hp : p ∈ U then ⟨(𝓕.isLinearMap_mulFam hJ hc hcJ hU hp).mk' _, hcont p hp⟩ else 0
  have hMv : ∀ p ∈ U, ∀ ξ, M p ξ = 𝓕.mulFam hJ hc hcJ hU (p, ξ) := fun p hp ξ => by simp only [M]; rw [dif_pos hp]; rfl
  obtain ⟨T₁, h1, h2⟩ := 𝓕.isScSmooth_mulFam_shift hJ hc hcJ hU
  exact ⟨M, ⟨hM.congr hd fun p hp => (hMv p.1 hp.1 p.2).symm, T₁, h1, fun p hp ξ => by rw [hMv p hp]; exact h2 p hp ξ⟩, fun p hp ξ y hy => by rw [hMv p hp]; exact 𝓕.ev_mulFam hJ hc hcJ hU hp ξ hy⟩

/-- **Multiplication by real linear maps `S(w_p)`.** There is a family of fibre maps `A(p)` such that at a point `y`
`A(p) ξ = S(w_p) ξ`, if `S(w_p(y))` commutes with `i` on the values of `ξ` at `y`; and on the discs, for `s ≥ 1`, `A(p) ξ` is the form with the value `S(w_p) ξ(∂_s)` on `∂_s`. -/
theorem exists_realMul {S : V → Cx F →L[ℝ] Cx F} (hS : ContDiff ℝ ∞ S) :
    ∃ A : Z 0 → ((𝐁).sp 2 le_rfl) 0 →L[ℝ] ((𝐁).sp 2 le_rfl) 0, ScFibMap (E := Z) (F := (𝐁).sp 2 le_rfl) (F' := (𝐁).sp 2 le_rfl) U A ∧ ∀ p ∈ U, ∀ ξ,
      (∀ y ∉ W.pts, (∀ v, S (𝓕.w p y) (mulI F ((𝐁).ev le_rfl 0 y ξ v)) = mulI F (S (𝓕.w p y) ((𝐁).ev le_rfl 0 y ξ v))) → ∀ v, (𝐁).ev le_rfl 0 y (A p ξ) v = S (𝓕.w p y) ((𝐁).ev le_rfl 0 y ξ v)) ∧
      ∀ x ∈ W.pts, ∀ z : ℝ × ℝ, 1 ≤ z.1 → (𝐁).ev le_rfl 0 (X.polar (𝓕.φ x) z) (A p ξ) (X.ds (𝓕.φ x) (X.polar (𝓕.φ x) z)) =
        S (𝓕.w p (X.polar (𝓕.φ x) z)) ((𝐁).ev le_rfl 0 (X.polar (𝓕.φ x) z) ξ (X.ds (𝓕.φ x) (X.polar (𝓕.φ x) z))) := by
  obtain ⟨M₁, a1, a2⟩ := 𝓕.exists_mulFamily hU mulI_mulI (contDiff_linP hS) fun q v => linP_mulI _ v
  obtain ⟨M₂, b1, b2⟩ := 𝓕.exists_mulFamily hU mulI_mulI (contDiff_antP hS) fun q v => antP_mulI _ v
  obtain ⟨R, hR⟩ := exists_conjOp (F := F) 𝓕.disk 𝓕.disj
  have b3 := ScFibMap.comp hU hU (isScSmooth_id hU.isScDomain) (mapsTo_id U) b1 (ScFibMap.const hU R)
  have hv : ∀ p ∈ U, ∀ ξ, ∀ y ∉ W.pts, ∀ v, (𝐁).ev le_rfl 0 y (M₁ p ξ + M₂ p (R 0 ξ)) v = linP (S (𝓕.w p y)) ((𝐁).ev le_rfl 0 y ξ v) + antP (S (𝓕.w p y)) ((𝐁).ev le_rfl 0 y (R 0 ξ) v) := fun p hp ξ y hy v => by
    rw [map_add, a2 p hp ξ y hy, b2 p hp _ y hy]; rfl
  refine ⟨fun p => M₁ p + (M₂ p).comp (R 0), a1.add hU b3, fun p hp ξ => ⟨fun y hy h v => ?_, fun x hx z hz => ?_⟩⟩
  · refine (hv p hp ξ y hy v).trans ?_
    rw [linP_eq (h v)]
    have h1 : antP (S (𝓕.w p y)) ((𝐁).ev le_rfl 0 y (R 0 ξ) v) = 0 := by
      by_cases hd : ∃ x ∈ W.pts, ∃ z : ℝ × ℝ, 0 ≤ z.1 ∧ y = X.polar (𝓕.φ x) z
      · obtain ⟨x, hx, z, hz, rfl⟩ := hd
        rw [(hR ξ).1 x hx z hz]
        have h2 : antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) (β₀ z.1 • conjC F ((𝐁).ev le_rfl 0 (X.polar (𝓕.φ x) z) ξ (X.ds (𝓕.φ x) (X.polar (𝓕.φ x) z)))) = 0 := by
          rw [map_smul, antP_eq_zero (h _), smul_zero]
        have h3 : ∀ u : Cx F, antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) u = 0 → antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) ((𝐁).antiForm (𝓕.φ x) (X.polar (𝓕.φ x) z) u v) = 0 := fun u hu => by
          have h4 : antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) (mulI F u) = 0 := (antP_mulI _ u).trans (by rw [hu, map_zero])
          have h5 := (congrArg (antP (S (𝓕.w p (X.polar (𝓕.φ x) z)))) (EndBundle.antiForm_apply (𝐁) (𝓕.φ x) (X.polar (𝓕.φ x) z) u v)).trans (map_sub _ _ _)
          rw [h5, map_smul, map_smul]
          change _ • antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) u - _ • antP (S (𝓕.w p (X.polar (𝓕.φ x) z))) (mulI F u) = 0
          rw [hu, h4, smul_zero, smul_zero, sub_zero]
        exact h3 _ h2
      · push Not at hd
        rw [(hR ξ).2 y hd]; exact map_zero _
    rw [h1, add_zero]
  · have hz0 : 0 ≤ z.1 := by linarith
    have hD := 𝓕.disk x hx
    refine (hv p hp ξ _ (hD.polar_notMem hz0) _).trans ?_
    have h0 : 𝓕.φ x (X.polar (𝓕.φ x) z) ≠ 0 := by rw [hD.apply_polar hz0]; exact expPolar_ne_zero z
    rw [(hR ξ).1 x hx z hz0, EndBundle.antiForm_ds _ hD.hol (hD.polar_mem hz0) h0, Real.smoothTransition.one_of_one_le hz, one_smul]
    exact linP_add_antP _ _

end MapFamily

end EndSystem
end SFT
