import GWMemoir.SobInvGlued
import GWMemoir.LinearCRNodes

/-!
# Local `H^k` from one cut-off: re-centring, the neck, and the logarithmic chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and the semi-norms of `H^{3,δ₀}_c(S, u*TQ)` (p. 66).

The blocks of `H^{3,δ₀}_c` read a section through one cut-off at one scale: a disc cut-off
`χ` placed at the centre of a disc chart, or the neck cut-off `β(s)` on a half-cylinder.  The
class `SobInvAt` of `GWMemoir.SobInvChart` asks for all small cut-offs centred at a point.
This file passes from the first to the second.

* `saG_good_recut`: if `F` lies in `H^{k,0}`, `Θ` is the affine map
  `p ↦ p₁ + ρ (s, t - 1/2)` and `F ∘ Θ = b ∘ Θ · G` on the support of `χ` with `b` smooth
  and non-zero there, then `χ G` lies in `H^{k,0}`.
* **`saG_recentre`**: a cut-off of `g` at `z`, scale `ε`, lying in `H^{k,0}` gives the cut-off
  at every point `z + ε L(p₁ - (0, 1/2))` of the region where `χ = 1`, scale `ε/16`.
* **`saG_sobInvAt_of_cut`**: one such cut-off for every `ℓ`, and continuity, give `SobInvAt`.
* **`saG_neck_sobInvAt`**: a map `f` on the half-cylinder whose neck representatives
  `β(s) e_k*(f(s + s₀, t) - c)` lie in `H^{k,δ}` (`δ ≥ 0`) is of class `SobInvAt` at every
  point with `s ≥ s₀ + 1`, read in the strip coordinates.
* **`saG_sobInvAt_expPolar`**: the class at `p₀` of `F ∘ e^{-2π(s+it)}` gives the class of
  `F` at `e^{-2π(s₀+it₀)}` in `ℂ` (a branch of the logarithm, `saGLog`, is a smooth local
  inverse).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Elements of `H^{k,δ}` as elements of `H^{k,0}` -/

section Good

variable {k : ℕ} {δ : ℝ}

lemma saG_memH_zero {f : ℝ × ℝ → ℝ} (h : MemH k δ f) (hδ : 0 ≤ δ) : MemH k 0 f := by
  intro a b hab
  obtain ⟨g, hg, hw⟩ := h a b hab
  refine ⟨g, hg, ?_⟩
  have := memLp_of_weighted hδ hw
  convert this using 1
  funext x
  simp [wt]

/-- An element of `H^{k,δ}`, `δ ≥ 0`, represents an element of `H^{k,0}`. -/
lemma saG_good_of_H (hδ : 0 ≤ δ) (u : H k hδ) : SobInvGood k (H.val u : ℝ × ℝ → ℝ) := by
  have hm : MemH k δ (H.val u : ℝ × ℝ → ℝ) := (H.toSub u).2
  exact sobInvGood_of (Lp.memLp _) (saG_memH_zero hm hδ)

lemma saG_good_of_ae (hδ : 0 ≤ δ) (u : H k hδ) {F : ℝ × ℝ → ℝ}
    (h : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F) : SobInvGood k F :=
  (saG_good_of_H hδ u).congr_ae h

/-- The values of a finite linear combination. -/
lemma saG_val_sum (hδ : 0 ≤ δ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u : ι → H k hδ)
    {G : ι → ℝ × ℝ → ℝ} (hu : ∀ i, (H.val (u i) : ℝ × ℝ → ℝ) =ᵐ[cyl] G i) :
    (H.val (∑ i ∈ s, c i • u i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ i ∈ s, c i * G i p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact val_zero_ae
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have e : H.val (c i • u i + ∑ j ∈ s, c j • u j) =
        c i • H.val (u i) + H.val (∑ j ∈ s, c j • u j) := rfl
    rw [e]
    filter_upwards [Lp.coeFn_add (c i • H.val (u i)) (H.val (∑ j ∈ s, c j • u j)),
      Lp.coeFn_smul (c i) (H.val (u i)), hu i, ih] with p h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hi, smul_eq_mul]

end Good

/-! ## 2. The coordinates of a linear form -/

section Coord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ℓ(w) = ∑_k ℓ(e_k) e_k*(w)`. -/
lemma saG_clm_expand (ℓ : E →L[ℝ] ℝ) (w : E) :
    ℓ w = ∑ k, ℓ (Module.finBasis ℝ E k) * crd k w := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Coord

/-! ## 3. Re-cutting -/

section Recut

variable {k : ℕ}

/-- The affine map `p ↦ p₁ + ρ (s, t - 1/2)`. -/
def saGTheta (p₁ : ℝ × ℝ) (ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p₁.1 + ρ * p.1, p₁.2 + ρ * (p.2 - 1 / 2))

/-- Its inverse. -/
def saGThetaInv (p₁ : ℝ × ℝ) (ρ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 - p₁.1) / ρ, (v.2 - p₁.2) / ρ + 1 / 2)

lemma contDiff_saGTheta (p₁ : ℝ × ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (saGTheta p₁ ρ) := by
  unfold saGTheta; fun_prop

lemma contDiff_saGThetaInv (p₁ : ℝ × ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (saGThetaInv p₁ ρ) := by
  unfold saGThetaInv; fun_prop

lemma saGThetaInv_theta {ρ : ℝ} (hρ : ρ ≠ 0) (p₁ p : ℝ × ℝ) :
    saGThetaInv p₁ ρ (saGTheta p₁ ρ p) = p := by
  simp only [saGThetaInv, saGTheta]
  ext <;> field_simp <;> ring

/-- **Re-cutting.**  If `F ∈ H^{k,0}`, `F ∘ Θ = (b ∘ Θ) G` on the support of `χ`, `b` smooth and
non-zero on `Θ(K)`, `Θ(K)` in the open strip, then `χ G ∈ H^{k,0}`. -/
theorem saG_good_recut {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) {p₁ : ℝ × ℝ} {ρ : ℝ}
    (hρ : ρ ≠ 0) {b G : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hFG : ∀ p ∈ sobInv_K, F (saGTheta p₁ ρ p) = b (saGTheta p₁ ρ p) * G p)
    (hbne : ∀ p ∈ sobInv_K, b (saGTheta p₁ ρ p) ≠ 0)
    (hmaps : MapsTo (saGTheta p₁ ρ) sobInv_K openStrip) :
    SobInvGood k fun p => sobInv_χ p * G p := by
  set Θ := saGTheta p₁ ρ
  have hΘc : Continuous Θ := (contDiff_saGTheta p₁ ρ).continuous
  set O : Set (ℝ × ℝ) := {p | b (Θ p) ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (hb.continuous.comp hΘc) continuous_const
  have hKO : sobInv_K ⊆ O := fun p hp => hbne p hp
  have ha : ContDiffOn ℝ ∞ (fun p => (b (Θ p))⁻¹) O :=
    ((hb.comp (contDiff_saGTheta p₁ ρ)).contDiffOn).inv fun p hp => hp
  have hinj : InjOn Θ sobInv_K := fun p _ q _ h => by
    rw [← saGThetaInv_theta hρ p₁ p, ← saGThetaInv_theta hρ p₁ q]
    exact congrArg _ h
  have hd : ∀ p ∈ sobInv_K, Function.Injective (fderiv ℝ Θ p) := fun p _ =>
    sobInv_injective_fderiv (g := saGThetaInv p₁ ρ)
      ((contDiff_saGTheta p₁ ρ).differentiable (by simp) p)
      ((contDiff_saGThetaInv p₁ ρ).differentiable (by simp) _)
      (Eventually.of_forall fun q => saGThetaInv_theta hρ p₁ q)
  have hop := sobInv_good_op hF hO hKO (contDiff_saGTheta p₁ ρ).contDiffOn ha hinj hd hmaps
  refine hop.congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ sobInv_K
  · change sobInv_χ p * (b (Θ p))⁻¹ * F (Θ p) = sobInv_χ p * G p
    rw [hFG p hp, ← mul_assoc, mul_assoc (sobInv_χ p), inv_mul_cancel₀ (hbne p hp), mul_one]
  · change sobInv_χ p * (b (Θ p))⁻¹ * F (Θ p) = sobInv_χ p * G p
    rw [sobInv_χ_eq_zero hp]; ring

lemma saG_chi_pos {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) : 0 < sobInv_χ p :=
  Real.smoothTransition.pos_of_pos (by linarith)

lemma saG_mem_strip {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) : p ∈ openStrip :=
  sobInv_K_sub hp

lemma saG_K_le {p : ℝ × ℝ} (hp : p ∈ sobInv_K) : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp

/-- The image of the support of `χ` under the shrink by `1/16` around a point of the region where
`χ = 1` stays where `χ > 0`. -/
lemma saG_theta_small {p₁ p : ℝ × ℝ} (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16)
    (hp : p ∈ sobInv_K) :
    (saGTheta p₁ (1 / 16) p).1 ^ 2 + ((saGTheta p₁ (1 / 16) p).2 - 1 / 2) ^ 2 < 1 / 8 := by
  have hK := saG_K_le hp
  simp only [saGTheta]
  nlinarith [sq_nonneg (p₁.1 / 2 - 2 * (1 / 16 * p.1)),
    sq_nonneg ((p₁.2 - 1 / 2) / 2 - 2 * (1 / 16 * (p.2 - 1 / 2))),
    sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

section Place

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma saG_pl_theta (L : (ℝ × ℝ) ≃L[ℝ] V) (z : V) (ε ρ : ℝ) (p₁ p : ℝ × ℝ) :
    sobInv_pl L z ε (saGTheta p₁ ρ p) = sobInv_pl L (sobInv_pl L z ε p₁) (ε * ρ) p := by
  simp only [sobInv_pl, saGTheta]
  have e : ((p₁.1 + ρ * p.1, p₁.2 + ρ * (p.2 - 1 / 2) - 1 / 2) : ℝ × ℝ) =
      (p₁.1, p₁.2 - 1 / 2) + ρ • (p.1, p.2 - 1 / 2) := by
    ext <;> simp; ring
  rw [e, map_add, map_smul, smul_add, smul_smul, add_assoc]

/-- **Re-centring**: a cut-off of `g` at `z`, scale `ε`, in `H^{k,0}` gives the cut-off at every
point of the region where `χ = 1`, at the scale `ε/16`. -/
theorem saG_recentre {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {ℓ : E →L[ℝ] ℝ} {z : V} {ε : ℝ}
    (hF : SobInvGood k (sobInv_cut L g ℓ z ε)) {p₁ : ℝ × ℝ}
    (hp₁ : p₁.1 ^ 2 + (p₁.2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvGood k (sobInv_cut L g ℓ (sobInv_pl L z ε p₁) (ε * (1 / 16))) := by
  have h := saG_good_recut (k := k) hF (p₁ := p₁) (ρ := 1 / 16) (by norm_num)
    (b := sobInv_χ) (G := fun p => ℓ (g (sobInv_pl L (sobInv_pl L z ε p₁) (ε * (1 / 16)) p)))
    sobInv_contDiff_χ (fun p _ => by simp only [sobInv_cut, saG_pl_theta])
    (fun p hp => (saG_chi_pos (saG_theta_small hp₁ hp)).ne')
    (fun p hp => saG_mem_strip (saG_theta_small hp₁ hp).le)
  exact h

/-- **One cut-off at one point, for every `ℓ`, and continuity give the class `SobInvAt`.** -/
theorem saG_sobInvAt_of_cut {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {z : V} (hc : ContinuousAt g z)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut L g ℓ z ε)) :
    SobInvAt L k g z := by
  have := sobInv_comp_of_good (L₁ := L) (ψ := id) (φ := id) (h := fun _ => (1 : ℝ)) hc hε h rfl
    (Eventually.of_forall fun _ => ⟨contDiffAt_id, contDiffAt_const, rfl, differentiableAt_id⟩)
  exact this.congr (Eventually.of_forall fun y => by simp)

end Place

end Recut

/-! ## 4. The neck -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

/-- The strip placement `p ↦ p₀ + ε (s, t - 1/2)` in `ℝ × ℝ` itself. -/
abbrev saGL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)

/-- **A map on the half-cylinder with neck representatives in `H^{k,δ}` is of class `SobInvAt`
at every point with `s ≥ s₀ + 1`**, read in the strip coordinates: `f` periodic in `t`,
continuous at `p₀`, and for every coordinate `k` the representative
`β(s) e_k*(f(s + s₀, t) - c)` lies in `H^{k,δ}`, `δ ≥ 0`. -/
theorem saG_neck_sobInvAt {f : ℝ × ℝ → E} {s₀ : ℝ} {c : E} {p₀ : ℝ × ℝ} (hp₀ : s₀ + 1 ≤ p₀.1)
    (hper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t)) (hcont : ContinuousAt f p₀) {δ : ℝ}
    (hδ : 0 ≤ δ) (u : Fin (Module.finrank ℝ E) → H k hδ)
    (hu : ∀ i, (H.val (u i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 * (crd i (f (p.1 + s₀, p.2)) - crd i c)) :
    SobInvAt saGL k f p₀ := by
  set R := s₀ - p₀.1
  set ϑ := 1 / 2 - p₀.2
  -- the shifted representatives
  set G : Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ := fun i x =>
    Real.smoothTransition (x.1 + p₀.1 - s₀) *
      (crd i (f (x.1 + p₀.1, x.2 + p₀.2 - 1 / 2)) - crd i c)
  have hG : ∀ i, (H.val (Neck.shH R ϑ (u i)) : ℝ × ℝ → ℝ) =ᵐ[cyl] G i := fun i => by
    have h1 : (H.val (Neck.shH R ϑ (u i)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => (H.val (u i) : ℝ × ℝ → ℝ) (Neck.shT R ϑ x) := Neck.val_shH R ϑ (u i)
    have h2 := (Neck.measurePreserving_shT R ϑ).quasiMeasurePreserving.ae_eq_comp (hu i)
    refine h1.trans (h2.trans (Eventually.of_forall fun x => ?_))
    obtain ⟨n, hn⟩ := Neck.rot_int ϑ x.2
    simp only [Function.comp, Neck.shT, G]
    rw [hn]
    have e1 : x.1 - R = x.1 + p₀.1 - s₀ := by simp only [R]; ring
    have e2 : x.1 - R + s₀ = x.1 + p₀.1 := by simp only [R]; ring
    have e3 : x.2 - ϑ = x.2 + p₀.2 - 1 / 2 := by simp only [ϑ]; ring
    rw [hper, e2, e1, e3]
  have hgood : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut saGL f ℓ p₀ (1 / 4)) := by
    intro ℓ
    -- the shifted representative of `ℓ`
    have hGℓ : SobInvGood k fun x => Real.smoothTransition (x.1 + p₀.1 - s₀) *
        (ℓ (f (x.1 + p₀.1, x.2 + p₀.2 - 1 / 2)) - ℓ c) := by
      refine saG_good_of_ae hδ _ ((saG_val_sum hδ Finset.univ
        (fun i => ℓ (Module.finBasis ℝ E i)) (fun i => Neck.shH R ϑ (u i)) hG).trans
        (Eventually.of_forall fun x => ?_))
      simp only [G]
      rw [saG_clm_expand ℓ (f _), saG_clm_expand ℓ c, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h1 := saG_good_recut (k := k) hGℓ (p₁ := (0, 1 / 2)) (ρ := 1 / 4) (by norm_num)
      (b := fun x => Real.smoothTransition (x.1 + p₀.1 - s₀))
      (G := fun p => ℓ (f (sobInv_pl saGL p₀ (1 / 4) p)) - ℓ c)
      (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun p _ => by
        have e : ((saGTheta (0, 1 / 2) (1 / 4) p).1 + p₀.1,
            (saGTheta (0, 1 / 2) (1 / 4) p).2 + p₀.2 - 1 / 2) = sobInv_pl saGL p₀ (1 / 4) p := by
          simp only [saGTheta, sobInv_pl, ContinuousLinearEquiv.refl_apply]
          ext <;> simp <;> ring
        change Real.smoothTransition ((saGTheta (0, 1 / 2) (1 / 4) p).1 + p₀.1 - s₀) *
          (ℓ (f ((saGTheta (0, 1 / 2) (1 / 4) p).1 + p₀.1,
            (saGTheta (0, 1 / 2) (1 / 4) p).2 + p₀.2 - 1 / 2)) - ℓ c) = _
        rw [e])
      (fun p hp => by
        have hb := (sobInv_K_bdd hp).1
        refine (Real.smoothTransition.pos_of_pos ?_).ne'
        simp only [saGTheta]
        have := abs_le.1 hb
        linarith)
      (fun p hp => by
        have hb := (sobInv_K_bdd hp).2
        have := abs_le.1 hb
        refine ⟨mem_univ _, ?_, ?_⟩ <;> simp only [saGTheta] <;> nlinarith [saG_K_le hp,
          sq_nonneg (p.2 - 1 / 2), sq_nonneg p.1])
    have h2 : SobInvGood k fun p => sobInv_χ p * (fun _ => ℓ c) p :=
      sobInvGood_smooth contDiff_const
    refine (h1.add h2).congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, sobInv_cut]
    ring
  exact saG_sobInvAt_of_cut hcont (by norm_num) hgood

end Neck

/-! ## 5. The logarithmic chart -/

section Log

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A branch of the inverse of `e^{-2π(s+it)}` near `e^{-2π(s₀+it₀)}`:
`w ↦ p₀ - log(w / w₀) / 2π`. -/
def saGLog (p₀ : ℝ × ℝ) (w : ℂ) : ℝ × ℝ :=
  (p₀.1 + (-(Complex.log (w / expPolar p₀)) / (2 * Real.pi)).re,
    p₀.2 + (-(Complex.log (w / expPolar p₀)) / (2 * Real.pi)).im)

lemma expPolar_saGLog (p₀ : ℝ × ℝ) {w : ℂ} (hw : w ≠ 0) : expPolar (saGLog p₀ w) = w := by
  set ζ : ℂ := -(Complex.log (w / expPolar p₀)) / (2 * Real.pi)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : (((p₀.1 + ζ.re : ℝ) : ℂ) + ((p₀.2 + ζ.im : ℝ) : ℂ) * Complex.I) =
      ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I) + ζ := by
    conv_rhs => rw [← Complex.re_add_im ζ]
    push_cast; ring
  have e2 : -2 * (Real.pi : ℂ) * ζ = Complex.log (w / expPolar p₀) := by
    simp only [ζ]; field_simp
  change Complex.exp (-2 * Real.pi * (((p₀.1 + ζ.re : ℝ) : ℂ) +
    ((p₀.2 + ζ.im : ℝ) : ℂ) * Complex.I)) = w
  rw [e1, mul_add, e2, Complex.exp_add, Complex.exp_log (div_ne_zero hw (expPolar_ne_zero p₀))]
  change expPolar p₀ * (w / expPolar p₀) = w
  exact mul_div_cancel₀ w (expPolar_ne_zero p₀)

lemma saGLog_expPolar (p₀ : ℝ × ℝ) : saGLog p₀ (expPolar p₀) = p₀ := by
  simp [saGLog, div_self (expPolar_ne_zero p₀)]

lemma contDiffAt_saGLog (p₀ : ℝ × ℝ) {w : ℂ} (hw : w / expPolar p₀ ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (saGLog p₀) w := by
  have hd : ContDiffAt ℂ ∞ (fun w : ℂ => w / expPolar p₀) w :=
    (contDiffAt_id.div_const _)
  have hl : ContDiffAt ℂ ∞ (fun w : ℂ => -(Complex.log (w / expPolar p₀)) / (2 * Real.pi)) w :=
    ((Complex.contDiffAt_log hw).comp w hd).neg.div_const _
  have hlR := hl.restrict_scalars ℝ
  exact (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp w hlR)).prodMk
    (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w hlR))

lemma differentiable_expPolar : Differentiable ℝ expPolar := by
  unfold expPolar; fun_prop

/-- **The class of `F ∘ e^{-2π(s+it)}` at `p₀` gives the class of `F` at `e^{-2π(s₀+it₀)}`.** -/
theorem saG_sobInvAt_expPolar {F : ℂ → E} {p₀ : ℝ × ℝ}
    (h : SobInvAt saGL k (F ∘ expPolar) p₀) : SobInvAt sobInv_Lℂ k F (expPolar p₀) := by
  set w₀ := expPolar p₀
  have hU : ∀ᶠ y in 𝓝 w₀, y / w₀ ∈ Complex.slitPlane ∧ y ≠ 0 := by
    have h1 : ∀ᶠ y in 𝓝 w₀, y / w₀ ∈ Complex.slitPlane := by
      have hc : ContinuousAt (fun y : ℂ => y / w₀) w₀ := (continuous_id.div_const _).continuousAt
      refine hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_)
      simp [w₀, div_self (expPolar_ne_zero p₀)]
    exact h1.and (isOpen_ne.mem_nhds (expPolar_ne_zero p₀))
  have hc := h.comp (L₁ := sobInv_Lℂ) (ψ := saGLog p₀) (φ := expPolar) (w := w₀)
    (saGLog_expPolar p₀) (hU.mono fun y hy =>
      ⟨contDiffAt_saGLog p₀ hy.1, expPolar_saGLog p₀ hy.2, differentiable_expPolar _⟩)
  refine hc.congr (hU.mono fun y hy => ?_)
  simp only [Function.comp_apply, expPolar_saGLog p₀ hy.2]

end Log

end GWMemoir
