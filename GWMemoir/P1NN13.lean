import GWMemoir.P1NN12

/-!
# Two ghost-bubble charts of one stratum: the far neck map gives the new neck block

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), §3.1 (p. 66, the neck blocks
`(c, β⁺(v⁺ − c))`), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a = 0` the new section of a transition is `η'(y) = ex_{u₀ y}⁻¹(g(ex_{u₀(D y)} η(D y)))`.
In the neck at the node `inl e₂` of the main sphere, read in the chart `φ` of `S²` at `e₂` (where
the local addition is affine, `GWMemoir.p1NLoc_chart`), with `G = φ ∘ g ∘ φ⁻¹`, this is the
*reading relation*

  `Γ η'(y) = G(φ(u₀(D y)) + Γ η(D y)) − φ(u₀ y)`,   `η'(node) = G(η(node))`,

`Γ = Γ_{u₀ y → e₂}` the change of the charts of `S²` (`P1NNFarRead`).  Here: when `D` is the lift
`ψ_p` of `GWMemoir.p1nn_dom_polar` in the polar coordinates of the neck (shift `s₀ = 1`), the old
neck block is that of `η` (`IsRep`), and the background is `p1nnBg` (the reading of `u₀`), the
far neck map `GWMemoir.p1nnFar` gives the neck block of `η'` on the far part `s ≥ 3/2` of the
neck: its constant is `e_k*(η'(node))` and its remainder agrees almost everywhere on `s ≥ 3/2`
with the neck representative `β⁺(s)(e_k*(Γ η'(σ(s + 1, t))) − e_k*(η'(node)))`
(**`p1nn_far_rep`**).  On `s ≥ 3/2` the cut-offs `β⁺` of the old block at `ψ(x)` (by
`GWMemoir.p1nn_lift_fst`, `ψ(x)₁ ≥ 1`), of the new block and of the background are `1`.

## Main results

* `p1nn_neckRep_far`: the neck representative at `inl e₂` for `s ≥ 1`;
* `p1nn_polar_rot`: the polar coordinates do not see `rot₀`;
* `P1NNFarRead`: the reading relation on the far neck;
* **`p1nn_far_const_rep`**, **`p1nn_far_rep`**: the far neck map gives the neck block of `η'`
  on `s ≥ 3/2`;
* `p1nn_farRead_witness`: the reading relation holds for `D = id`, `G(w, x) = x` and `η' = η`;
  `p1nn_far_dom_witness`: for `Λ = 1`, `d = 0` the domain hypothesis holds with `D = id`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck.Trans257 (lift257_η)

section FarRep

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The change of the charts of `S²` from `u₀(y)` to `e₂`. -/
abbrev p1nnGm (y : S22) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (p1NFold y) (pt 2 : S2) (p1NFold y)

/-- The polar coordinates do not see `rot₀`. -/
lemma p1nn_polar_rot (s t : ℝ) :
    twoSpheres.polar holChartInl (s, Neck.rot 0 t) = twoSpheres.polar holChartInl (s, t) := by
  obtain ⟨k, hk⟩ := Comp51.rot0_eq t
  rw [p1nn_polar_inl, p1nn_polar_inl, hk, expPolar_add_int]

include hA in
/-- **The neck representative at `inl e₂` on `s ≥ 1`** (`s₀ = 1`): `β⁺ = 1` there, so it is
`e_k*(Γ ζ(σ(s + 1, t))) − e_k*(ζ(node))`. -/
lemma p1nn_neckRep_far {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1)
    (k : Fin p1mcN) (ζ : Section E2 twoSpheres) {x : ℝ × ℝ} (hx : 1 ≤ x.1) :
    neckRep (p1NAtlas A hA) j k ζ x =
      crd k (p1nnGm (twoSpheres.polar holChartInl (x.1 + 1, x.2))
          (ζ (twoSpheres.polar holChartInl (x.1 + 1, x.2)))) -
        crd k (ζ (Sum.inl (pt 2))) := by
  have hhol : A.hol j = holChartInl := by rw [hA j, hj]; rfl
  have hβ : Real.smoothTransition x.1 = 1 := Real.smoothTransition.one_of_one_le hx
  change Real.smoothTransition x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) (p1NFold (A.node j))
      (p1NFold (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))
      (ζ (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))) - crd k (ζ (A.node j))) = _
  rw [hβ, one_mul, hhol, hs, hj]
  rfl

/-- **The reading relation on the far neck**: for `s ≥ 3/2`, with `y = σ(s + 1, t)` the point of
the neck at `inl e₂`, `Γ η'(y) = G(w, φ(u₀(D y)) + Γ η(D y)) − φ(u₀ y)`, and
`η'(node) = G(w, η(node))`. -/
def P1NNFarRead {d : ℕ} (G : (Fin d → ℝ) × E2 → E2) (w : Fin d → ℝ) (Dm : S22 → S22)
    (η η' : Section E2 twoSpheres) : Prop :=
  (∀ x : ℝ × ℝ, 3 / 2 ≤ x.1 →
    p1nnGm (twoSpheres.polar holChartInl (x.1 + 1, x.2))
        (η' (twoSpheres.polar holChartInl (x.1 + 1, x.2))) =
      G (w, φ₂ (p1NFold (Dm (twoSpheres.polar holChartInl (x.1 + 1, x.2)))) +
          p1nnGm (Dm (twoSpheres.polar holChartInl (x.1 + 1, x.2)))
            (η (Dm (twoSpheres.polar holChartInl (x.1 + 1, x.2))))) -
        φ₂ (p1NFold (twoSpheres.polar holChartInl (x.1 + 1, x.2)))) ∧
    η' (Sum.inl (pt 2)) = G (w, η (Sum.inl (pt 2)))

variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  {g : Y 0 → (ScBanach.const E2) 0} {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0}
  {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
  (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ lift257_η / 2) (hδ : ∀ n, δ n < 2 * Real.pi)

/-- The old neck block at `j` of a point of the blocks. -/
def p1nnOldB (j : Fin A.nn) (v : (blocks A δ h0 hmono) 0) : (p1mcNB δ h0 hmono) 0 :=
  fun l => v.2 (j, l)

include hA in
/-- **The constant of the far neck map is that of `η'`.** -/
theorem p1nn_far_const_rep {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2))
    {η η' : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) η v) {Dm : S22 → S22} (yb : (Y.prod (p1mcNB δ h0 hmono)) 0)
    (hyb2 : yb.2 = p1nnOldB δ h0 hmono j v)
    (hR : P1NNFarRead G (wf yb.1) Dm η η') (Ub : (p1mcNU δ h0 hmono) 0) (k : Fin p1mcN) :
    (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb k).1 =
      neckConst (p1NAtlas A hA) j k η' := by
  change (p1mcNeck hG δ h0 hmono _ k).1 + 0 = _
  rw [add_zero, p1mc_const]
  have hc : ∀ l, p1mcC δ h0 hmono 0 (p1nnPullB δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ))
      ((0 : ℂ), g yb.1) yb.2) l = crd l (η (Sum.inl (pt 2))) := fun l => by
    change (yb.2 l).1 = _
    rw [hyb2]
    refine (hv.2 j l).1.trans ?_
    change crd l (η (A.node j)) = _
    rw [hj]
  have e : ncAny_vec (p1mcC δ h0 hmono 0 (p1nnPullB δ h0 hmono
      (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) ((0 : ℂ), g yb.1) yb.2)) =
      η (Sum.inl (pt 2)) := by
    rw [show p1mcC δ h0 hmono 0 (p1nnPullB δ h0 hmono (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ))
      ((0 : ℂ), g yb.1) yb.2) = fun l => crd l (η (Sum.inl (pt 2))) from funext hc,
      ncAny_vec_crd]
  change crd k (G (wf yb.1, _)) = crd k (η' (A.node j))
  rw [e, hj, hR.2]

include hA hB hd hΛ hΛb hBs in
/-- **The far neck map gives the neck block of `η'` on `s ≥ 3/2`**: for the old block of `η`,
the background `p1nnBg` (the reading of `u₀`), `p = (0, g y) ∈ B` with `‖d(p)‖ ≤ 1/4`, `D` the
lift `ψ_p` in the polar coordinates of the neck at `inl e₂` (`s₀ = 1`) and the reading relation,
the remainder of the far neck map agrees almost everywhere on `s ≥ 3/2` with the neck
representative of `η'`. -/
theorem p1nn_far_rep {j : Fin A.nn} (hj : A.node j = Sum.inl (pt 2)) (hs : A.s0 j = 1)
    {η η' : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := p1NAtlas A hA) η v) {Dm : S22 → S22}
    (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (hyb : ((0 : ℂ), g yb.1) ∈ B)
    (hdd : ‖dd ((0 : ℂ), g yb.1)‖ ≤ 1 / 4)
    (hD : ∀ x : ℝ × ℝ, -1 / 2 ≤ x.1 → Dm (twoSpheres.polar holChartInl (x.1 + 1, x.2)) =
      twoSpheres.polar holChartInl
        ((Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), g yb.1), x)).1 + 1,
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) (((0 : ℂ), g yb.1), x)).2))
    (hyb2 : yb.2 = p1nnOldB δ h0 hmono j v)
    (hR : P1NNFarRead G (wf yb.1) Dm η η') (k : Fin p1mcN) :
    ∀ᵐ x ∂cyl, 3 / 2 ≤ x.1 →
      (H.val (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g
          (p1nnBg hA δ h0 hmono hδ j) yb k).2 : ℝ × ℝ → ℝ) x =
        neckRep (p1NAtlas A hA) j k η' x := by
  set Ψ := Neck.Trans257.lift257_Ψ dd (p1nnRc Λ) with hΨ
  set p : ℂ × E2 := ((0 : ℂ), g yb.1) with hp
  set Ub := p1nnBg hA δ h0 hmono hδ j with hUb
  obtain ⟨cc, M, hcond⟩ := (p1nn_neck_nf hB hd hΛ hΛb hBs).mapHyp.hyp.cond hyb
  have hF := p1nn_far_val δ h0 hmono hG (g := g) (wf := wf) hB hd hΛ hΛb hBs (Ub := Ub) yb hyb k
  -- the old remainders composed with `ψ̄`
  have hr : ∀ l : Fin p1mcN, ∀ᵐ x ∂cyl,
      (H.val (yb.2 l).2 : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) =
        neckRep (p1NAtlas A hA) j l η (Comp51.c51_bar (fun z => Ψ (p, z)) x) := fun l => by
    have h := (hv.2 j l).2
    rw [hyb2]
    exact Comp51.c51_comp_ae hcond h
  -- the background composed with `ψ̄`, and at `x`
  have hu : ∀ l : Fin p1mcN, ∀ᵐ x ∂cyl,
      (H.val (Ub l) : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) =
        neckRep A j l p1nnXi (Comp51.c51_bar (fun z => Ψ (p, z)) x) := fun l =>
    Comp51.c51_comp_ae hcond (p1nnBg_val hA δ h0 hmono hδ j l)
  have hu0 := p1nnBg_val hA δ h0 hmono hδ j k
  filter_upwards [hF, ae_all_iff.2 hr, ae_all_iff.2 hu, hu0] with x h1 h2 h3 h4 hx
  rw [h1]
  -- the point `ψ(x)` is in the far part of the old neck
  have hψ1 : 1 ≤ (Ψ (p, x)).1 := by
    have := p1nn_lift_fst hΛb dd p x
    have h' := (abs_le.1 this).1
    linarith
  set y := twoSpheres.polar holChartInl (x.1 + 1, x.2) with hy
  have hbar : Comp51.c51_bar (fun z => Ψ (p, z)) x = ((Ψ (p, x)).1, Neck.rot 0 (Ψ (p, x)).2) :=
    rfl
  have hDy : Dm y = twoSpheres.polar holChartInl ((Ψ (p, x)).1 + 1, Neck.rot 0 (Ψ (p, x)).2) := by
    rw [hy, hD x (by linarith), p1nn_polar_rot]
  -- the readings at `ψ̄ x`
  have eR : ∀ l, (H.val (yb.2 l).2 : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) =
      crd l (p1nnGm (Dm y) (η (Dm y))) - crd l (η (Sum.inl (pt 2))) := fun l => by
    rw [h2 l, hbar, p1nn_neckRep_far hA hj hs l η (by exact hψ1), ← hDy]
  have hU' : ∀ l, (H.val (Ub l) : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) =
      crd l (φ₂ (p1NFold (Dm y))) := fun l => by
    rw [h3 l, hbar, p1nn_neckRep_xi hA hj hs l (by simp only; linarith), hDy,
      Real.smoothTransition.one_of_one_le hψ1, one_mul, p1nn_polar_inl]
    rfl
  have hU0 : (H.val (Ub k) : ℝ × ℝ → ℝ) x = crd k (φ₂ (p1NFold y)) := by
    rw [h4, p1nn_neckRep_xi hA hj hs k (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ x.1), one_mul, hy,
      p1nn_polar_inl]
    rfl
  have hC : ∀ l, (yb.2 l).1 = crd l (η (Sum.inl (pt 2))) := fun l => by
    rw [hyb2]
    refine (hv.2 j l).1.trans ?_
    change crd l (η (A.node j)) = _
    rw [hj]
  -- the sum of the readings
  have hsum : (ncAny_vec fun l => (yb.2 l).1 +
      ((H.val (Ub l) : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) +
        (H.val (yb.2 l).2 : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x))) =
      φ₂ (p1NFold (Dm y)) + p1nnGm (Dm y) (η (Dm y)) := by
    have e : (fun l => (yb.2 l).1 +
        ((H.val (Ub l) : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x) +
          (H.val (yb.2 l).2 : ℝ × ℝ → ℝ) (Comp51.c51_bar (fun z => Ψ (p, z)) x))) =
        fun l => crd l (φ₂ (p1NFold (Dm y)) + p1nnGm (Dm y) (η (Dm y))) := by
      funext l
      rw [hC l, hU' l, eR l, map_add]
      ring
    rw [e, ncAny_vec_crd]
  have hcst : (ncAny_vec fun l => (yb.2 l).1) = η (Sum.inl (pt 2)) := by
    rw [show (fun l => (yb.2 l).1) = fun l => crd l (η (Sum.inl (pt 2))) from funext hC,
      ncAny_vec_crd]
  rw [hsum, hcst, hU0, p1nn_neckRep_far hA hj hs k η' (by linarith), ← hy, hR.1 x hx, hR.2,
    map_sub]
  ring

/-! ## Witnesses -/

/-- **Witness for the reading relation**: for `D = id`, `G(w, x) = x` and `η' = η`. -/
theorem p1nn_farRead_witness (η : Section E2 twoSpheres) :
    P1NNFarRead (fun q : (Fin 0 → ℝ) × E2 => q.2) 0 id η η :=
  ⟨fun x _ => by simp only [id]; abel, rfl⟩

/-- **Witness for the domain hypothesis of `p1nn_far_rep`**: for `Λ = 1`, `d = 0` the lift is the
identity, and `D = id` is the lift in the polar coordinates. -/
theorem p1nn_far_dom_witness (p : ℂ × E2) (x : ℝ × ℝ) :
    id (twoSpheres.polar holChartInl (x.1 + 1, x.2)) =
      twoSpheres.polar holChartInl
        ((Neck.Trans257.lift257_Ψ (fun _ => (0 : ℂ)) (p1nnRc fun _ => (1 : ℂ)) (p, x)).1 + 1,
          (Neck.Trans257.lift257_Ψ (fun _ => (0 : ℂ)) (p1nnRc fun _ => (1 : ℂ)) (p, x)).2) := by
  rw [p1nn_lift_fst_witness]; rfl

end FarRep

end GWMemoir
