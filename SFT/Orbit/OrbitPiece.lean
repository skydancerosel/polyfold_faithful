import SFT.Orbit.GluedStructure
import SFT.Orbit.GluingDomain

/-!
# The pieces of the orbit cylinder which are cut out by the coretraction of the nodal gluing

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.2; blueprint 7.4, 8.2.

For the parameters `q = (R, c, m, ϑ) ∈ ℝ⁴` the orbit cylinder `Q(s,t) = (Ts + c, γ₀(kt + m))` gives the element
`cutQ q = (β(s - R/2 - 2) Q(s,t), β(-s' - R/2 - 2) Q(s' + R, t' + ϑ))` of `H^{3,δ}(D, ℝ × ℝᴺ)`: both cut-off functions
have support in a bounded set.

* `valP_cutQ`, `valN_cutQ`: the values; `cutQ_congr`: only `m`, `ϑ` modulo `ℤ` matter.
* **`isScSmoothMap_cutQ`**: `q ↦ cutQ q` is sc-smooth, on all of `ℝ⁴`.
* `isScSmoothOn_sc_add`, `isScSmoothOn_sc_sub`: sums and differences of sc-smooth maps into an sc-Banach space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

section Add

/-- `(x, y) ↦ x + c y` on `E ⊕ E`. -/
def addScaleOp (E : ScBanach) (c : ℝ) : ScOperator (E.prod E) E where
  lvl m := ContinuousLinearMap.fst ℝ (E m) (E m) + c • ContinuousLinearMap.snd ℝ (E m) (E m)
  incl_comm m x := by
    change E.incl m (x.1 + c • x.2) = E.incl m x.1 + c • E.incl m x.2
    rw [map_add, map_smul]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {E : ScBanach} {f g : X → E 0} {U : Set X}

theorem isScSmoothOn_sc_add (hf : P.IsScSmoothOn (scPolyfold E) f U)
    (hg : P.IsScSmoothOn (scPolyfold E) g U) :
    P.IsScSmoothOn (scPolyfold E) (fun x => f x + g x) U :=
  (IsScSmoothOn.comp (isScSmoothMap_op (addScaleOp E 1)) (isScSmoothOn_sc_pair hf hg)
    (mapsTo_univ _ _)).congr fun x _ => by
      change f x + (1 : ℝ) • g x = _
      rw [one_smul]

theorem isScSmoothOn_sc_sub (hf : P.IsScSmoothOn (scPolyfold E) f U)
    (hg : P.IsScSmoothOn (scPolyfold E) g U) :
    P.IsScSmoothOn (scPolyfold E) (fun x => f x - g x) U :=
  (IsScSmoothOn.comp (isScSmoothMap_op (addScaleOp E (-1))) (isScSmoothOn_sc_pair hf hg)
    (mapsTo_univ _ _)).congr fun x _ => by
      change f x + (-1 : ℝ) • g x = _
      rw [neg_one_smul, sub_eq_add_neg]

end Add

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)

section Piece

lemma valP_add (w w' : (WeightedOrbit.sc o) 0) (p : HalfP) :
    valP (w + w') p = valP w p + valP w' p := by
  obtain ⟨u, v, rfl⟩ := exists_reps w
  obtain ⟨u', v', rfl⟩ := exists_reps w'
  have h : swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v) +
      swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u' v') =
        swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 (u + u') (v + v')) := by
    rw [← map_add]
    exact congrArg _ (Prod.ext (funext fun i => (map_add (qPo 3 o.δ o.δ_pos.le o.δ_mono 0) (u i) (u' i)).symm)
      (funext fun i => (map_add (qNo 3 o.δ o.δ_pos.le o.δ_mono 0) (v i) (v' i)).symm))
  refine crd_ext fun i => ?_
  rw [h, crd_add, valP_mk, valP_mk, valP_mk, Pi.add_apply, repC_add]; rfl

lemma valN_add (w w' : (WeightedOrbit.sc o) 0) (p : HalfN) :
    valN (w + w') p = valN w p + valN w' p := by
  obtain ⟨u, v, rfl⟩ := exists_reps w
  obtain ⟨u', v', rfl⟩ := exists_reps w'
  have h : swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u v) +
      swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 u' v') =
        swapSc N o.δ o.δ_pos.le o.δ_mono 0 (pairMk 0 (u + u') (v + v')) := by
    rw [← map_add]
    exact congrArg _ (Prod.ext (funext fun i => (map_add (qPo 3 o.δ o.δ_pos.le o.δ_mono 0) (u i) (u' i)).symm)
      (funext fun i => (map_add (qNo 3 o.δ o.δ_pos.le o.δ_mono 0) (v i) (v' i)).symm))
  refine crd_ext fun i => ?_
  rw [h, crd_add, valN_mk, valN_mk, valN_mk, Pi.add_apply, repC_add]; rfl

variable (o γ₀) in
/-- The orbit cylinder `Q(s, t) = (Ts + c, γ₀(kt + m))`. -/
def orbQ (c : ℝ) (m : S1) (s : ℝ) (t : S1) : Tgt N := (o.T * s + c, γ₀ (o.k • t + m))

include hγ₀ in
lemma contDiff_loop : ContDiff ℝ ∞ fun t : ℝ => γ₀ (t : S1) :=
  contMDiff_iff_contDiff.1 (o.isLoopEmbedding hγ₀).smooth

include hγ₀ in
lemma contDiff_orbQ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ =>
    orbQ o γ₀ x.1 (x.2.1 : S1) x.2.2.1 (x.2.2.2 : S1) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => o.k * x.2.2.2 + x.2.1 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => o.T * x.2.2.1 + x.1 := by fun_prop
  have e : (fun x : ℝ × ℝ × ℝ × ℝ => orbQ o γ₀ x.1 (x.2.1 : S1) x.2.2.1 (x.2.2.2 : S1)) =
      fun x => (o.T * x.2.2.1 + x.1, γ₀ ((o.k * x.2.2.2 + x.2.1 : ℝ) : S1)) := funext fun x => by
    rw [orbQ, AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [e]
  exact h1.prodMk ((contDiff_loop hγ₀).comp h)

include hγ₀ hβ in
/-- The family on the parameters with `|R| < n`. -/
lemma exists_cutQ_aux (n : ℕ) : ∃ F : W4 → (WeightedOrbit.sc o) 0,
    (scPolyfold (ScBanach.const W4)).IsScSmoothOn (scPolyfold (WeightedOrbit.sc o)) F {q | |q.1| < n} ∧
    ∀ q : W4, |q.1| < n → (∀ p : HalfP, valP (F q) p =
        β (p.1.1 - q.1 / 2 - 2) • orbQ o γ₀ q.2.1 (q.2.2.1 : S1) p.1.1 p.2) ∧
      ∀ p : HalfN, valN (F q) p = β (-p.1.1 - q.1 / 2 - 2) •
        orbQ o γ₀ q.2.1 (q.2.2.1 : S1) (p.1.1 + q.1) (p.2 + (q.2.2.2 : S1)) := by
  have hO : IsOpen {q : W4 | |q.1| < n} := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hb := hβ.smooth
  have hf : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ => β (x.2.1 - x.1.1 / 2 - 2) •
      orbQ o γ₀ x.1.2.1 (x.1.2.2.1 : S1) x.2.1 (x.2.2 : S1) :=
    (hb.comp (by fun_prop : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ => x.2.1 - x.1.1 / 2 - 2)).smul
      ((contDiff_orbQ hγ₀).comp (by fun_prop : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ =>
        (x.1.2.1, x.1.2.2.1, x.2.1, x.2.2)))
  have hg : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ => β (-x.2.1 - x.1.1 / 2 - 2) •
      orbQ o γ₀ x.1.2.1 (x.1.2.2.1 : S1) (x.2.1 + x.1.1) ((x.2.2 + x.1.2.2.2 : ℝ) : S1) :=
    (hb.comp (by fun_prop : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ => -x.2.1 - x.1.1 / 2 - 2)).smul
      ((contDiff_orbQ hγ₀).comp (by fun_prop : ContDiff ℝ ∞ fun x : W4 × ℝ × ℝ =>
        (x.1.2.1, x.1.2.2.1, x.2.1 + x.1.1, x.2.2 + x.1.2.2.2)))
  obtain ⟨F, hF, hv⟩ := exists_orbitFamily (h0 := o.δ_pos.le) (hmono := o.δ_mono) hO hf.contDiffOn
    hg.contDiffOn (fun p _ s t => by simp only [coeCircle_add_one])
    (fun p _ s t => by
      have : t + 1 + p.2.2.2 = (t + p.2.2.2) + 1 := by ring
      simp only [this, coeCircle_add_one]) (S := n / 2 + 3)
    (fun p hp s hs t => by
      have := (abs_lt.1 (show |p.1| < (n : ℝ) from hp)).2
      simp only [hβ.zero_of_ge (show 1 ≤ s - p.1 / 2 - 2 by linarith), zero_smul])
    (fun p hp s hs t => by
      have := (abs_lt.1 (show |p.1| < (n : ℝ) from hp)).2
      simp only [hβ.zero_of_ge (show 1 ≤ -s - p.1 / 2 - 2 by linarith), zero_smul])
  refine ⟨F, isScSmoothOn_sc hO hF, fun q hq => ⟨fun p => ?_, fun p => ?_⟩⟩
  · obtain ⟨s, θ⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj θ
    exact (hv q hq).1 s t
  · obtain ⟨s, θ⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj θ
    refine ((hv q hq).2 s t).trans ?_
    simp only [AddCircle.coe_add]

/-- **The cut orbit cylinder** `(β(s - R/2 - 2) Q(s,t), β(-s' - R/2 - 2) Q(s' + R, t' + ϑ))`, `q = (R, c, m, ϑ)`. -/
def cutQ (q : W4) : (WeightedOrbit.sc o) 0 :=
  (exists_cutQ_aux hβ hγ₀ (⌊|q.1|⌋₊ + 1)).choose q

lemma cutQ_val (q : W4) : (∀ p : HalfP, valP (cutQ hβ hγ₀ q) p =
        β (p.1.1 - q.1 / 2 - 2) • orbQ o γ₀ q.2.1 (q.2.2.1 : S1) p.1.1 p.2) ∧
      ∀ p : HalfN, valN (cutQ hβ hγ₀ q) p = β (-p.1.1 - q.1 / 2 - 2) •
        orbQ o γ₀ q.2.1 (q.2.2.1 : S1) (p.1.1 + q.1) (p.2 + (q.2.2.2 : S1)) :=
  (exists_cutQ_aux hβ hγ₀ (⌊|q.1|⌋₊ + 1)).choose_spec.2 q (by
    push_cast; exact Nat.lt_floor_add_one _)

lemma valP_cutQ (q : W4) (p : HalfP) : valP (cutQ hβ hγ₀ q) p =
    β (p.1.1 - q.1 / 2 - 2) • orbQ o γ₀ q.2.1 (q.2.2.1 : S1) p.1.1 p.2 := (cutQ_val hβ hγ₀ q).1 p

lemma valN_cutQ (q : W4) (p : HalfN) : valN (cutQ hβ hγ₀ q) p = β (-p.1.1 - q.1 / 2 - 2) •
    orbQ o γ₀ q.2.1 (q.2.2.1 : S1) (p.1.1 + q.1) (p.2 + (q.2.2.2 : S1)) := (cutQ_val hβ hγ₀ q).2 p

/-- Only the classes of `m` and `ϑ` in `S¹` matter. -/
lemma cutQ_congr {R c m m' ϑ ϑ' : ℝ} (hm : (m : S1) = m') (hϑ : (ϑ : S1) = ϑ') :
    cutQ hβ hγ₀ (R, c, m, ϑ) = cutQ hβ hγ₀ (R, c, m', ϑ') := by
  refine val_ext (funext fun p => ?_) (funext fun p => ?_)
  · rw [valP_cutQ, valP_cutQ]; simp only [hm]
  · rw [valN_cutQ, valN_cutQ]; simp only [hm, hϑ]

/-- **`cutQ` is sc-smooth** on `ℝ⁴`. -/
theorem isScSmoothMap_cutQ : (scPolyfold (ScBanach.const W4)).IsScSmoothMap
    (scPolyfold (WeightedOrbit.sc o)) (cutQ hβ hγ₀) := by
  refine IsScSmoothOn.of_locally isOpen_univ fun q _ => ?_
  obtain ⟨F, hF, hv⟩ := exists_cutQ_aux (o := o) hβ hγ₀ (⌊|q.1|⌋₊ + 1)
  have hq : |q.1| < ((⌊|q.1|⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  refine ⟨_, hF.isOpen, hq, subset_univ _,
    hF.congr fun q' hq' => ?_⟩
  refine val_ext (funext fun p => ?_) (funext fun p => ?_)
  · rw [valP_cutQ, (hv q' hq').1]
  · rw [valN_cutQ, (hv q' hq').2]

end Piece

end SFT
