import GWMemoir.NTBundleG2
import GWMemoir.SaQFredW
import GWMemoir.SaQFredWLoc

/-!
# The weak `∂̄₀` of the glued neck reading as a pointwise Cauchy–Riemann equation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23 (pp. 102–118), on a chart `C : NTChart T c` on a tree of round spheres.

The middle condition `NTGlHolMid` of the zeros of the filled section asks that the weak
`∂̄₀ = ∂_s + J₀ ∂_t` of the glued neck reading `ntSmGlGlueW` vanish almost everywhere on a strip
`(a, b) × S¹`.  When the glued reading agrees almost everywhere on the strip with functions `F_l`
which are smooth there and `1`-periodic in `t`, this is the pointwise Cauchy–Riemann equation
`∂_s F_k + ∑_l (J₀)_{kl} ∂_t F_l = 0` on `(a, b) × (0, 1)`:

* `ntc_ae_cyl_Ioo`: almost every point of `ℝ × S¹` has `0 < t < 1`;
* `ntc_val_glDbar`: the value of `ntSmGlDbar` is `∂_s u_k + ∑_l (J₀)_{kl} ∂_t u_l` almost
  everywhere;
* **`ntc_van_glDbar_iff`**: the equivalence above;
* `ntcZeta C j x = ntcF ∘ c.fold + χ₄ⱼ Γ η_x`, the section read by the glued neck at `j`;
  `ntcGlRd`, its glued neck reading `β_a ρ_{jx} + (1 - β_a) ρ_{jy} ∘ τ`, `1`-periodic in `t`;
* **`ntc_glHolMid_iff_cr`**: for `eⱼ = ntcE C`, `NTGlHolMid` is the pointwise Cauchy–Riemann
  equation of the readings `ntcGlRd` of `ntcZeta C j x` on `(s₁, R_j - s₁) × (0, 1)`, for every
  node `j`, when these readings are smooth on the strip;
* `ntcGlRd_contDiff`: the glued reading of a smooth section is smooth;
* **`ntc_glHolMid_iff_cr_zero`**: at the points `(a, 0)` the smoothness holds, and `NTGlHolMid`
  is the pointwise Cauchy–Riemann equation of the glued readings of `ntcF ∘ c.fold`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (Van glLength glTwist isCutoff_stdCutoff)

/-- Almost every point of `ℝ × S¹` has `0 < t < 1`. -/
lemma ntc_ae_cyl_Ioo : ∀ᵐ x ∂cyl, x.2 ∈ Ioo (0 : ℝ) 1 := by
  have hs : MeasurableSet {x : ℝ × ℝ | x.2 ∈ Ioo (0 : ℝ) 1} := measurable_snd measurableSet_Ioo
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 (Eventually.of_forall fun _ => ?_)
  have h1 : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), y ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have h2 : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), y ∉ ({1} : Set ℝ) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton 1))
  filter_upwards [h1, h2] with y hy hy1
  exact ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩

section Neck

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "NN" => Fin (Module.finrank ℝ E2)

/-- The value of `ntSmGlDbar` at level `0`: `∂_s u_k + ∑_l (J₀)_{kl} ∂_t u_l` almost
everywhere. -/
lemma ntc_val_glDbar (J₀ : E2 →L[ℝ] E2)
    (u : NN → ((blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] H (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)))
    (k : NN) (v : (blocks C.A C.δ C.h0 C.hmono) 0) :
    (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntSmGlDbar C.δ C.h0 C.hmono 0 J₀ u k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
          (dHL C.δ C.h0 C.hmono 0 0 (u k v)) x +
        ∑ l, Jm J₀ k l * valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
          (dHL C.δ C.h0 C.hmono 0 1 (u l v)) x := by
  rw [ntSmGlDbar_apply, map_add, map_sum]
  have hs : ∀ l, (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (Jm J₀ k l • dHL C.δ C.h0 C.hmono 0 1 (u l v)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Jm J₀ k l * valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (dHL C.δ C.h0 C.hmono 0 1 (u l v)) x := fun l => by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (Jm J₀ k l) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (dHL C.δ C.h0 C.hmono 0 1 (u l v)))] with x hx
    rw [hx]
    rfl
  filter_upwards [Lp.coeFn_add (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (dHL C.δ C.h0 C.hmono 0 0 (u k v))) (∑ l, valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (Jm J₀ k l • dHL C.δ C.h0 C.hmono 0 1 (u l v))), saQW_coeFn_sum (Finset.univ : Finset NN) (fun l =>
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (Jm J₀ k l • dHL C.δ C.h0 C.hmono 0 1 (u l v))), ae_all_iff.2 hs]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2]
  congr 1
  exact Finset.sum_congr rfl fun l _ => h3 l

/-- **The weak `∂̄₀` of the glued reading is the pointwise Cauchy–Riemann equation**: if the
glued reading of `v` agrees almost everywhere on `(a, b) × S¹` with functions `F_l`, smooth on
the strip and `1`-periodic in `t`, then its weak `∂̄₀` vanishes on the strip iff
`∂_s F_k + ∑_l (J₀)_{kl} ∂_t F_l = 0` on `(a, b) × (0, 1)`. -/
theorem ntc_van_glDbar_iff (J₀ : E2 →L[ℝ] E2) {a b : ℝ} (hab : a < b) (R ϑ : ℝ)
    (jx jy : Fin C.A.nn) (v : (blocks C.A C.δ C.h0 C.hmono) 0) (F : NN → ℝ × ℝ → ℝ)
    (hF : ∀ l, ContDiffOn ℝ ∞ (F l) {x | x.1 ∈ Ioo a b})
    (hper : ∀ l s t, F l (s, t + 1) = F l (s, t))
    (hae : ∀ l, ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      H.val (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0 l v) x = F l x)
    (k : NN) :
    Van (Ioo a b) (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntSmGlDbar C.δ C.h0 C.hmono 0 J₀
          (ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0) k v)) ↔
      ∀ x : ℝ × ℝ, x.1 ∈ Ioo a b → x.2 ∈ Ioo (0 : ℝ) 1 →
        Ds (F k) x + ∑ l, Jm J₀ k l * Dt (F l) x = 0 := by
  set u := ntSmGlGlueW C.δ C.h0 C.hmono isCutoff_stdCutoff R ϑ jx jy 0
  have hloc : ∀ l, ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (dHL C.δ C.h0 C.hmono 0 0 (u l v)) x =
        Ds (F l) x ∧
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) (dHL C.δ C.h0 C.hmono 0 1 (u l v)) x =
        Dt (F l) x := fun l =>
    saQW_weak_local (hasWeakDeriv_dHL_s C.δ C.h0 C.hmono 0 _)
      (hasWeakDeriv_dHL_t C.δ C.h0 C.hmono 0 _) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
      hab (hF l) (hper l) (hae l)
  set G : ℝ × ℝ → ℝ := fun x => Ds (F k) x + ∑ l, Jm J₀ k l * Dt (F l) x with hG
  have hval : ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (ntSmGlDbar C.δ C.h0 C.hmono 0 J₀ u k v) x = G x := by
    filter_upwards [ntc_val_glDbar C J₀ u k v, ae_all_iff.2 hloc] with x h1 h2 hx
    rw [h1, (h2 k hx).1]
    simp only [hG]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [(h2 l hx).2]
  have hO : IsOpen {x : ℝ × ℝ | x.1 ∈ Ioo a b} := isOpen_Ioo.preimage continuous_fst
  constructor
  · intro h x hx ht
    have hGc : ContinuousAt G x := by
      have hn : {x : ℝ × ℝ | x.1 ∈ Ioo a b} ∈ 𝓝 x := hO.mem_nhds hx
      have hd : ∀ l, ContinuousAt (fun y => fderiv ℝ (F l) y) x := fun l =>
        ((hF l).continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt hn
      refine ((hd k).clm_apply continuousAt_const).add
        (tendsto_finsetSum _ fun l _ => continuousAt_const.mul
          ((hd l).clm_apply continuousAt_const))
    refine ntbg_eq_zero_of_ae_on isOpen_Ioo hx ht.1 ht.2 hGc ?_
    filter_upwards [h, hval] with y h1 h2 hy
    rw [← h2 hy, h1 hy]
  · intro h
    filter_upwards [hval, ntc_ae_cyl_Ioo] with x h1 h2 hx
    rw [h1 hx]
    exact h x hx h2

end Neck

/-! ## The condition `NTGlHolMid` at the centre `ntcE` -/

section Mid

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "NN" => Fin (Module.finrank ℝ E2)

/-- The section read by the glued neck at the node `j` (`ntc_isRep_node`):
`ζⱼ = ntcF ∘ c.fold + χ₄ⱼ Γ η_x`. -/
def ntcZeta (j : Fin T.k) (x : (ntEuSc C) 0) : Section E2 T.X :=
  ntcSec c + ntDown c (ntNChi4 T j) (ntKEta C x)

/-- The glued neck reading of a section `ζ` at the necks `jx`, `jy`, coordinate `l`:
`β_a(s) ρ_{jx}(s, t) + (1 - β_a(s)) ρ_{jy}(R - s, ϑ - t)` with `ρ = neckRep`. -/
def ntcGlRd (R ϑ : ℝ) (jx jy : Fin C.A.nn) (ζ : Section E2 T.X) (l : NN) : ℝ × ℝ → ℝ :=
  fun x => Neck.βa Neck.stdCutoff R x.1 * neckRep C.A jx l ζ x +
    (1 - Neck.βa Neck.stdCutoff R x.1) * neckRep C.A jy l ζ (Neck.rfT R ϑ x)

lemma ntc_rot_add_one (ϑ t : ℝ) : Neck.rot (t + 1) ϑ = Neck.rot t ϑ := by
  simp only [Neck.rot, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The glued reading is `1`-periodic in `t`. -/
lemma ntcGlRd_periodic (R ϑ : ℝ) (jx jy : Fin C.A.nn) (ζ : Section E2 T.X) (l : NN) (s t : ℝ) :
    ntcGlRd C R ϑ jx jy ζ l (s, t + 1) = ntcGlRd C R ϑ jx jy ζ l (s, t) := by
  have h := neckRep_add_int (A := C.A) jx l ζ s t 1
  simp only [Int.cast_one] at h
  simp only [ntcGlRd, Neck.rfT, ntc_rot_add_one, h]

/-- **`NTGlHolMid` at the centre `ntcE` is the pointwise Cauchy–Riemann equation of the glued
readings**: with `eⱼ = ntcE C`, the condition `NTGlHolMid` holds iff for every node `j`, on
`(s₁, R_j - s₁) × (0, 1)`, `∂_s F_k + ∑_l (J₀)_{kl} ∂_t F_l = 0` for the glued readings
`F_l = ntcGlRd` of `ζⱼ = ntcZeta C j x`, when these are smooth on the strip. -/
theorem ntc_glHolMid_iff_cr {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0} {s₁ : ℝ}
    (hs : ∀ j, s₁ < glLength (p.1 j) - s₁)
    (hF : ∀ j l, ContDiffOn ℝ ∞ (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j)
      (ntNodeY C.A j) (ntcZeta C j p.2) l) {x | x.1 ∈ Ioo s₁ (glLength (p.1 j) - s₁)}) :
    NTGlHolMid C (fun _ => ntcE C) p s₁ ↔ ∀ j k (x : ℝ × ℝ),
      x.1 ∈ Ioo s₁ (glLength (p.1 j) - s₁) → x.2 ∈ Ioo (0 : ℝ) 1 →
        Ds (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
            (ntcZeta C j p.2) k) x +
          ∑ l, Jm (jStd.J (pt 2 : S2)) k l * Dt (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) (ntcZeta C j p.2) l) x = 0 := by
  have key : ∀ j k, _ := fun j k => ntc_van_glDbar_iff C (jStd.J (pt 2 : S2)) (hs j)
    (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
    (ntcE C + ntFiDn C j 0 p.2).1 _ (hF j) (fun l => ntcGlRd_periodic C _ _ _ _ _ l)
    (fun l => (ntc_glueW_val C _ _ _ _ l (ntc_isRep_node C j p.2)).mono fun x hx _ => hx) k
  exact ⟨fun h j k => (key j k).1 (h j k), fun h j k => (key j k).2 (h j k)⟩

end Mid

/-! ## Smoothness of the glued readings, and the condition at `x = 0` -/

section Smooth

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "NN" => Fin (Module.finrank ℝ E2)

/-- The neck representatives of a smooth section are smooth. -/
lemma ntc_neckRep_contDiff {ζ : Section E2 T.X} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ζ)
    (j : Fin C.A.nn) (l : NN) : ContDiff ℝ ∞ (neckRep C.A j l ζ) := by
  set L : E2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd l)
  have hp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ζ (T.X.polar (C.A.hol j) x)) :=
    contMDiff_iff_contDiff.1 (hζ.comp (ntbg_contMDiff_polar C j))
  have ha : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((x.1 + C.A.s0 j, x.2) : ℝ × ℝ)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have e : neckRep C.A j l ζ = fun x => Real.smoothTransition x.1 *
      (L (ζ (T.X.polar (C.A.hol j) (x.1 + C.A.s0 j, x.2))) - crd l (ζ (C.A.node j))) :=
    funext fun x => neckRep_const (A := C.A) j l ζ x
  rw [e]
  exact (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((L.contDiff.comp (hp.comp ha)).sub contDiff_const)

/-- `ρ(τ(s, t)) = ρ(R - s, ϑ - t)` for the neck representatives (`1`-periodic in `t`). -/
lemma ntc_neckRep_rfT (j : Fin C.A.nn) (l : NN) (ζ : Section E2 T.X) (R ϑ : ℝ) (x : ℝ × ℝ) :
    neckRep C.A j l ζ (Neck.rfT R ϑ x) = neckRep C.A j l ζ (R - x.1, ϑ - x.2) := by
  obtain ⟨n, hn⟩ := Neck.rot_int' ϑ x.2
  change neckRep C.A j l ζ (R - x.1, Neck.rot x.2 ϑ) = _
  rw [hn]
  exact neckRep_add_int (A := C.A) j l ζ (R - x.1) (ϑ - x.2) n

/-- **The glued reading of a smooth section is smooth.** -/
theorem ntcGlRd_contDiff {ζ : Section E2 T.X} (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ζ)
    (R ϑ : ℝ) (jx jy : Fin C.A.nn) (l : NN) : ContDiff ℝ ∞ (ntcGlRd C R ϑ jx jy ζ l) := by
  have e : ntcGlRd C R ϑ jx jy ζ l = fun x => Neck.βa Neck.stdCutoff R x.1 *
      neckRep C.A jx l ζ x + (1 - Neck.βa Neck.stdCutoff R x.1) *
        neckRep C.A jy l ζ ((R - x.1, ϑ - x.2) : ℝ × ℝ) :=
    funext fun x => by simp only [ntcGlRd, ntc_neckRep_rfT]
  have hb : ContDiff ℝ ∞ (fun s => Neck.βa Neck.stdCutoff R s) :=
    (Neck.m1 isCutoff_stdCutoff R 0).smooth
  have hr : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ((R - x.1, ϑ - x.2) : ℝ × ℝ)) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  rw [e]
  exact ((hb.comp contDiff_fst).mul (ntc_neckRep_contDiff C hζ jx l)).add
    ((contDiff_const.sub (hb.comp contDiff_fst)).mul
      ((ntc_neckRep_contDiff C hζ jy l).comp hr))

/-- At `x = 0` the section read by the glued neck is the reading of the centre. -/
lemma ntcZeta_zero (j : Fin T.k) : ntcZeta C j 0 = ntcSec c := by
  have h0 : ntKEta C 0 = 0 := ntKEta_eq C (isContSection_zero (u := c.fold)) isRep_zero
  rw [ntcZeta, h0]
  have e : ntDown c (ntNChi4 T j) (0 : Section E2 T.X) = 0 := funext fun y => by
    simp only [ntDown, Pi.zero_apply, map_zero, smul_zero]
  rw [e, add_zero]

/-- **`NTGlHolMid` at the points `(a, 0)`**: with `eⱼ = ntcE C` and `x = 0`, the smoothness
hypothesis of `ntc_glHolMid_iff_cr` holds, so `NTGlHolMid` is the pointwise Cauchy–Riemann
equation of the glued readings of `ntcF ∘ c.fold`. -/
theorem ntc_glHolMid_iff_cr_zero {p : (parDom (Fin T.k → ℂ) (ntEuSc C)) 0} (hp : p.2 = 0)
    {s₁ : ℝ} (hs : ∀ j, s₁ < glLength (p.1 j) - s₁) :
    NTGlHolMid C (fun _ => ntcE C) p s₁ ↔ ∀ j k (x : ℝ × ℝ),
      x.1 ∈ Ioo s₁ (glLength (p.1 j) - s₁) → x.2 ∈ Ioo (0 : ℝ) 1 →
        Ds (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j)) (ntNodeX C.A j) (ntNodeY C.A j)
            (ntcSec c) k) x +
          ∑ l, Jm (jStd.J (pt 2 : S2)) k l * Dt (ntcGlRd C (glLength (p.1 j)) (glTwist (p.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) (ntcSec c) l) x = 0 := by
  have hz : ∀ j, ntcZeta C j p.2 = ntcSec c := fun j => by rw [hp]; exact ntcZeta_zero C j
  have h := ntc_glHolMid_iff_cr C hs (fun j l => by
    rw [hz j]
    exact (ntcGlRd_contDiff C (contMDiff_ntcSec c) _ _ _ _ l).contDiffOn)
  simp only [hz] at h
  exact h

end Smooth

end GWMemoir
