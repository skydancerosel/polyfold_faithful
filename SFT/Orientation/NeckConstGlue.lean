import SFT.Orientation.NeckGlueDisks
import SFT.Orientation.NeckGlueFree
import SFT.Building.CRNodes
import SFT.Building.FormEndOps

/-!
# The trivial bundle on a glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.1; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3.

* `DiskFrames.wide`: if the necks of a glued surface have length `2 R_i ≥ 16`, they are `Wide`.
* `constFrame`: the constant frame of the trivial bundle, in which `∂̄` is `∂_s + J ∂_t`.
* **`exists_neckSurf_const`**: for a family of noded surfaces with discs, all gluing parameters with necks of length `2 R_i ≥ 18`, and any finite set of glued pairs of punctures, the trivial bundles with the operators `∂̄` on the surface and on the glued surface satisfy the conditions `NeckSurf`, `Wide`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {W : EndSystem (srcK k)}

/-! ## 1. The length of the necks -/

section Wide

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : (srcK k).S → F →L[ℝ] E2 →L[ℝ] F}
  {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {R : 𝒩 → ℝ} {c : 𝒩 → I} {x : ∀ i, nodalPts (Y (c i))} {r : Bool → 𝒩 → ℂ} (T : DiskFrames 𝒟 a Φ R c x r)

include T in
theorem DiskFrames.only (h8 : ∀ i, 8 ≤ R i) (only : ∀ y ∈ W.pts, ∀ x : nodalPts (Y y.1), (a y.1).at' x ≠ 0 → y.2 ∈ (𝒟 y.1).cdisk x 1 → y.2 = x.1) (hx : ∀ b i, (Φ b i).x = (show (srcK k).S from (⟨c i, (pairNode x b i).1⟩ : Σ c, (Y c).S))) (b : Bool) (i : 𝒩) (y : (srcK k).S) (hy : y ∈ W.Γ) (h : y ∈ closure (cap (Φ b i) (R i - 7))) : y = (Φ b i).x := by
  have hc : IsClosed (ccap (Φ b i) (R i - 7)) := isClosed_ccap (r := R i - 8) (by linarith) fun p hp => T.mem_target b i (by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one (by linarith [h8 i]))
  have h1 : y ∈ ccap (Φ b i) (R i - 7) := closure_minimal (t := ccap (Φ b i) (R i - 7)) (fun z hz => And.intro hz.1 hz.2.le) hc h
  obtain ⟨p, hp, rfl⟩ := T.of_ccap (by linarith [h8 i]) h1
  have e : p = (pairNode x b i).1 := only _ (Or.inl hy) (pairNode x b i) (T.at_ne b i) hp
  subst e
  exact (hx b i).symm

end Wide

/-! ## 2. The constant frame -/

section Const

variable {X : NodedSurface} (W : EndSystem X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V)

/-- **The constant frame of the trivial bundle.** -/
def constFrame {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {U : Set X.S} (hU : IsOpen U) (sub : U ⊆ φ.source) (pt : ∀ y ∈ U, y ∈ W.pts → y = x) (hx : x ∈ W.pts) : (EndBundle.const W J.J J.sq).Frame V 0 where
  φ := φ
  x := x
  hφ := hφ
  U := U
  isOpen := hU
  sub := sub
  pt := pt
  off := Or.inl hx
  J₀ := J
  S := 0
  symm := Node.isSymm_zero
  smooth_S := Node.isLoopSmooth_zero
  gap m μ hμ h := by
    have h1 := W.lt m x
    have h2 := Node.eq_zero_of_mem_specSet hμ (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2, Real.pi_pos]⟩)
    exact absurd h.2 (by rw [h2]; exact lt_irrefl _)
  Λ _ := ContinuousLinearMap.id ℝ V
  Λ' _ := ContinuousLinearMap.id ℝ V
  smooth _ _ _ := contMDiffAt_const
  smooth' _ _ _ := contMDiffAt_const
  bdd _ := BddEnd.const _
  bdd' _ := BddEnd.const _
  inv _ _ _ _ := rfl
  proj _ _ _ _ := rfl
  cplx _ _ _ _ := rfl
  rest _ k m := by
    refine (p1WiEnd_zero (W.w_pos m x).le).congr (s₁ := 0) fun p _ => ?_
    have h : X.d (fun _ : X.S => ContinuousLinearMap.id ℝ V) (X.polar φ p) = 0 := mfderiv_const
    rw [zoOf, h]
    ext v; simp

theorem constFrame_loop {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {U : Set X.S} (hU : IsOpen U) (sub : U ⊆ φ.source) (pt : ∀ y ∈ U, y ∈ W.pts → y = x) (hx : x ∈ W.pts) : (constFrame W J hφ hU sub pt hx).loop = Mdl.zeroLoop V := rfl

end Const

/-! ## 3. The glued surface -/

section Glue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V) {𝒩 : Type} {c : 𝒩 → I} {x : ∀ i, nodalPts (Y (c i))}

/-- The coordinate at a point of the pair `i`: the one of the disc, rotated at the first point by the angle `ϑ` of the gluing parameter. -/
def pairChart (𝒟 : MultiDisks Y) (x : ∀ i, nodalPts (Y (c i))) (ϑ : 𝒩 → ℝ) (b : Bool) (i : 𝒩) : OpenPartialHomeomorph (srcK k).S ℂ :=
  NodedSurface.mulChart (X := NodedSurface.sigma Y) (Units.mk0 (bif b then expPolar (0, -ϑ i) else 1) (by cases b; exacts [one_ne_zero, expPolar_ne_zero _])) (sigmaChart (c i) ((𝒟 (c i)).chart (pairNode x b i)))

theorem pairChart_hol (hj : ∀ b i, ∀ p ∈ ((𝒟 (c i)).chart (pairNode x b i)).source, (k (c i)).J p = (Y (c i)).j.J p) (ϑ : 𝒩 → ℝ) (b : Bool) (i : 𝒩) :
    (srcK k).IsHolChart (pairChart (k := k) 𝒟 x ϑ b i) (⟨c i, (pairNode x b i).1⟩ : Σ c, (Y c).S) := by
  have : Nonempty (NodedSurface.sigma Y).S := ⟨⟨c i, (pairNode x b i).1⟩⟩
  have h1 : (NodedSurface.sigma Y).IsHolChart (pairChart (k := k) 𝒟 x ϑ b i) (⟨c i, (pairNode x b i).1⟩ : Σ c, (Y c).S) :=
    ((sigmaChart_isHolChart (c i) _ (SmallDiskStructure.isHolChart (𝒟 := 𝒟 (c i)) (pairNode x b i))).mulChart _).1
  have h2 := MultiDisks.isHolChart_withK (k := k) h1 fun p hp => by
    have hp' : p ∈ (sigmaChart (c i) ((𝒟 (c i)).chart (pairNode x b i))).source := hp
    rw [sigmaChart_source] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    exact hj b i q hq
  exact ⟨h2.1, h2.2.1, h2.2.2⟩

lemma pairChart_apply (ϑ : 𝒩 → ℝ) (b : Bool) (i : 𝒩) (p : (Y (c i)).S) : pairChart (k := k) 𝒟 x ϑ b i (⟨c i, p⟩ : Σ c, (Y c).S) = (bif b then expPolar (0, -ϑ i) else 1) * (𝒟 (c i)).chart (pairNode x b i) p :=
  congrArg (fun z : ℂ => (bif b then expPolar (0, -ϑ i) else 1) * z) (sigmaChart_apply (c i) _ p)

lemma mem_pairChart (ϑ : 𝒩 → ℝ) (b : Bool) (i : 𝒩) {p : (Y (c i)).S} (hp : p ∈ ((𝒟 (c i)).chart (pairNode x b i)).source) : (⟨c i, p⟩ : Σ c, (Y c).S) ∈ (pairChart (k := k) 𝒟 x ϑ b i).source := by
  have h : (⟨c i, p⟩ : Σ c, (Y c).S) ∈ (sigmaChart (c i) ((𝒟 (c i)).chart (pairNode x b i))).source := by rw [sigmaChart_source]; exact ⟨p, hp, rfl⟩
  exact h

include hk in
/-- **The trivial bundle with `∂̄` on a glued surface** is an example of `NeckSurf` with `Wide`: `x_i` are the first points of the glued pairs, which are punctures of the surface, `e^{-2π (2 R_i + iϑ_i)}` the parameters, and `W'` are the images of the points with weights which are not glued. -/
theorem exists_neckSurf_const [Finite 𝒩] [Nonempty (srcK k).S] {R ϑ : 𝒩 → ℝ} (hj : ∀ b i, ∀ p ∈ ((𝒟 (c i)).chart (pairNode x b i)).source, (k (c i)).J p = (Y (c i)).j.J p)
    (hx : ∀ b i, (⟨c i, (pairNode x b i).1⟩ : Σ c, (Y c).S) ∈ W.Γ) (only : ∀ y ∈ W.pts, ∀ x : nodalPts (Y y.1), (a y.1).at' x ≠ 0 → y.2 ∈ (𝒟 y.1).cdisk x 1 → y.2 = x.1)
    (par : ∀ i, (a (c i)).at' (x i) = expPolar (2 * R i, ϑ i)) (hR : ∀ i, 9 ≤ R i) (all : ∀ c' (y : nodalPts (Y c')), (a c').at' y ≠ 0 → ∃ b i, (⟨c', y⟩ : Σ c, nodalPts (Y c)) = ⟨c i, pairNode x b i⟩)
    (inj : ∀ b i b' i', (⟨c i, pairNode x b i⟩ : Σ c, nodalPts (Y c)) = ⟨c i', pairNode x b' i'⟩ → (b, i) = (b', i')) :
    ∃ (W' : EndSystem (𝒟.glued a hk)) (Φ : Bool → ∀ _ : 𝒩, (EndBundle.const W J.J J.sq).Frame V 0) (s : SurfLoc (EndBundle.const W J.J J.sq) (EndBundle.const W' J.J J.sq) 0 0) (N : NeckSurf s Φ (fun _ => J) R),
      GlueEnds hk W W' ∧ N.Wide ∧ (∀ b i, (Φ b i).loop = Mdl.zeroLoop V) ∧ ∀ b i, (Φ b i).x = (⟨c i, (pairNode x b i).1⟩ : Σ c, (Y c).S) := by
  obtain ⟨W', G⟩ := exists_glueEnds hk only
  have at_ne : ∀ b i, (a (c i)).at' (pairNode x b i) ≠ 0 := fun b i => by
    cases b
    · change (a (c i)).at' (partner (x i)) ≠ 0
      rw [PlumbingPar.at_partner, par]; exact expPolar_ne_zero _
    · change (a (c i)).at' (x i) ≠ 0
      rw [par]; exact expPolar_ne_zero _
  let Φ : Bool → ∀ _ : 𝒩, (EndBundle.const W J.J J.sq).Frame V 0 := fun b i =>
    constFrame W J (pairChart_hol hj ϑ b i) (U := (pairChart (k := k) 𝒟 x ϑ b i).source ∩ (pairChart (k := k) 𝒟 x ϑ b i) ⁻¹' ball 0 1) ((pairChart (k := k) 𝒟 x ϑ b i).isOpen_inter_preimage isOpen_ball) inter_subset_left
      (fun y hy hW => by
        have h1 : y ∈ (sigmaChart (c i) ((𝒟 (c i)).chart (pairNode x b i))).source := hy.1
        rw [sigmaChart_source] at h1
        obtain ⟨p, hp, rfl⟩ := h1
        have h2 := mem_ball_zero_iff.1 hy.2
        rw [pairChart_apply, norm_mul] at h2
        have h3 : ‖(bif b then expPolar (0, -ϑ i) else 1 : ℂ)‖ = 1 := by
          cases b
          · exact norm_one
          · change ‖expPolar (0, -ϑ i)‖ = 1
            rw [GWMemoir.norm_expPolar]; simp
        rw [h3, one_mul] at h2
        have e : p = (pairNode x b i).1 := only _ hW (pairNode x b i) (at_ne b i) ⟨hp, h2.le⟩
        rw [e]) (Or.inl (hx b i))
  have T : DiskFrames 𝒟 a Φ R c x (fun b i => bif b then expPolar (0, -ϑ i) else 1) := by
    refine ⟨fun b i p hp => ⟨mem_pairChart ϑ b i hp.1, pairChart_apply ϑ b i p⟩, fun b i => ?_, fun i => ?_, all, inj, fun i => by linarith [hR i]⟩
    · cases b
      · exact norm_one
      · change ‖expPolar (0, -ϑ i)‖ = 1
        rw [GWMemoir.norm_expPolar]; simp
    · change _ * (expPolar (0, -ϑ i) * 1) = _
      rw [par, mul_one, ← GWMemoir.General.expPolar_add]; exact congrArg expPolar (Prod.ext (add_zero _) (add_neg_cancel _))
  have sub : ∀ b i, ∀ r, 0 ≤ r → cap (Φ b i) r ⊆ (Φ b i).U := fun b i r hr y hy => ⟨hy.1, mem_ball_zero_iff.2 (hy.2.trans_le (T.exp_le_one hr))⟩
  have NG := T.neckGlue hk G hx fun b i => sub b i _ (by linarith [hR i])
  let bd : NeckBdl (B := EndBundle.const W J.J J.sq) (A := 0) (EndBundle.const W' J.J J.sq) 0 (𝒟.proj a hk) Φ (fun _ => J) R :=
    { P := fun _ _ _ => rfl
      K := fun _ _ _ => rfl
      A := fun _ _ _ _ _ => rfl
      J_eq := fun _ _ => rfl
      Λ := fun _ _ => ContinuousLinearMap.id ℝ V
      Λ' := fun _ _ => ContinuousLinearMap.id ℝ V
      smooth := fun _ _ _ => contMDiffAt_const
      smooth' := fun _ _ _ => contMDiffAt_const
      inv := fun _ _ _ _ => rfl
      proj := fun _ _ _ _ => rfl
      cplx := fun _ _ _ _ => rfl
      side := fun _ _ _ _ _ => rfl }
  obtain ⟨N⟩ := NG.exists_neckSurf bd hR (fun b i p hp => T.mem_target b i (by rw [GWMemoir.norm_expPolar]; exact T.exp_le_one (by linarith [hR i]))) fun b i => sub b i _ (by linarith [hR i])
  refine ⟨W', Φ, _, N, G, ⟨fun b i b' i' h => disjoint_left.2 fun y hy hy' => h (T.cap_node (s := R i - 7) (s' := R i' - 7) (by linarith [hR i]) (by linarith [hR i']) ⟨hy.1, hy.2.le⟩ ⟨hy'.1, hy'.2.le⟩), fun b i => T.only (fun i => by linarith [hR i]) only (fun _ _ => rfl) b i⟩, fun _ _ => rfl, fun _ _ => rfl⟩

end Glue

end SFT.Orientation
