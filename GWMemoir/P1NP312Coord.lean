import GWMemoir.SaUnifInj

/-!
# The node pairs and the glued function determine a section on the discs: a manifold target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 2.49 (p. 50) and Definition 3.9 (p. 70).

`saU_coord` (`GWMemoir.SaUnifInj`) is stated for the constant map into a vector space.  Here is
the same statement for the constant map `u ≡ q` into a manifold `Q`: the sections along `u` take
their values in the one tangent space `T_qQ`, read in the chart of `Q` at `q`, and the neck
representatives are `β⁺(s)(η ∘ σ_j(s + s₀, t) - η(x_j))` (`p1np_neckRep_const`).

## Main statements

* `p1np_neckRep_const`: the neck representatives of a section along a constant map;
* **`p1np_coord`**: for the standard neck charts with shifts `s₀ⱼ = 1`, if `(a, v)`, `(a, v')`
  (`0 < |a| < 1/2`) satisfy the core condition `SaK`, `v`, `v'` represent continuous sections
  `η`, `η'` with matching values, and the glued functions `⊕_a(η ∘ σ_x, η ∘ σ_y)`,
  `⊕_a(η' ∘ σ_x, η' ∘ σ_y)` agree on `Z_a`, then `η` and `η'` agree at the nodal point `x` and on
  the two discs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Coord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "st" => Real.smoothTransition

/-- The neck representatives of a section along the constant map `q`:
`β⁺(s)(η(σ_j(s + s₀, t)) - η(x_j))`, coordinate `k`. -/
lemma p1np_neckRep_const (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : Section E twoSpheres) (x : ℝ × ℝ) :
    neckRep A j k η x = st x.1 *
      (crd k (η (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) - crd k (η (A.node j))) := by
  change st x.1 * (crd k (tangentCoordChange 𝓘(ℝ, E) q q q
    (η (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2)))) - crd k (η (A.node j))) = _
  rw [tangentCoordChange_self (mem_extChartAt_source q)]

include hβ in
/-- **The node pairs and the glued function determine the section on the discs**, for the
constant map into a manifold: for the standard neck charts with shifts `s₀ⱼ = 1`, if `(a, v)`,
`(a, v')` (`0 < |a| < 1/2`) satisfy the core condition `SaK`, `v`, `v'` represent continuous
sections `η`, `η'` with matching values, and the glued functions `⊕_a(η ∘ σ_x, η ∘ σ_y)`,
`⊕_a(η' ∘ σ_x, η' ∘ σ_y)` agree on `Z_a`, then every coordinate of `η` and `η'` agrees at the
nodal point `x` and on the two discs. -/
theorem p1np_coord (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {a : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) {v v' : (blocks A δ h0 hmono) 0} (hK : SaK A δ h0 hmono hβ a v)
    (hK' : SaK A δ h0 hmono hβ a v') {η η' : Section E twoSpheres} (hc : Continuous η)
    (hc' : Continuous η') (hm : IsMatchingSection twoSpheres η)
    (hm' : IsMatchingSection twoSpheres η') (hr : IsRep (A := A) η v)
    (hr' : IsRep (A := A) η' v')
    (hg : glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η) =
      glue β (glLength a) (glTwist a) (nodeU_pair nodeU_stdDisks η'))
    (k : Fin (Module.finrank ℝ E)) :
    crd k (η nodeU_x) = crd k (η' nodeU_x) ∧
      (∀ s, 0 ≤ s → ∀ t, crd k (η (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t))) =
        crd k (η' (twoSpheres.polar (nodeChart (Sum.inl (pt 2))) (s + 1, t)))) ∧
      ∀ s, s ≤ 0 → ∀ t, crd k (η (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t))) =
        crd k (η' (twoSpheres.polar (nodeChart (Sum.inr (pt 2))) (-s + 1, -t))) := by
  set R := glLength a
  set ϑ := glTwist a
  have hR2 : 2 ≤ R := two_le_glLength ha0 ha
  have hR4 : 4 ≤ R := (four_lt_glLength ha0 ha).le
  set X := glNodeX A
  set Y := glNodeY A
  have hX : A.node X = Sum.inl (pt 2) := glNodeX_spec
  have hY : A.node Y = Sum.inr (pt 2) := glNodeY_spec
  have hholX : A.hol X = nodeChart (Sum.inl (pt 2)) := by rw [hA X, hX]
  have hholY : A.hol Y = nodeChart (Sum.inr (pt 2)) := by rw [hA Y, hY]
  set PX := twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
  set PY := twoSpheres.polar (nodeChart (Sum.inr (pt 2)))
  set f : ℝ × ℝ → ℝ := fun x => crd k (η (PX (x.1 + 1, x.2))) - crd k (η' (PX (x.1 + 1, x.2)))
    with hf
  set g : ℝ × ℝ → ℝ := fun x => crd k (η (PY (-x.1 + 1, -x.2))) - crd k (η' (PY (-x.1 + 1, -x.2)))
    with hg'
  set c : ℝ := crd k (η nodeU_x) - crd k (η' nodeU_x) with hcdef
  have hcrd : Continuous (crd k : E → ℝ) := (crd k).continuous_of_finiteDimensional
  have hfc : Continuous f := by
    have hp : Continuous fun x : ℝ × ℝ => PX (x.1 + 1, x.2) :=
      saU_cont_inl.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    exact (hcrd.comp (hc.comp hp)).sub (hcrd.comp (hc'.comp hp))
  have hgc : Continuous g := by
    have hp : Continuous fun x : ℝ × ℝ => PY (-x.1 + 1, -x.2) :=
      saU_cont_inr.comp ((continuous_fst.neg.add continuous_const).prodMk continuous_snd.neg)
    exact (hcrd.comp (hc.comp hp)).sub (hcrd.comp (hc'.comp hp))
  have hfper : ∀ s t (n : ℤ), f (s, t + n) = f (s, t) := by
    intro s t n
    simp only [hf, PX, polar_nodeChart_inl, expPolar_add_int]
  have hgper : ∀ s t (n : ℤ), g (s, t + n) = g (s, t) := by
    intro s t n
    have e : -(t + n) = -t + ((-n : ℤ) : ℝ) := by push_cast; ring
    simp only [hg', PY, e, polar_nodeChart_inr, expPolar_add_int]
  -- the remainders of the difference
  set aH : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    neckWL δ h0 hmono 0 (X, k) v - neckWL δ h0 hmono 0 (X, k) v'
  set bH : H (3 + 0) (δ_nonneg δ h0 hmono 0) :=
    reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v) - reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v')
  have hrep : ∀ (w : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep (A := A) ζ w →
      ∀ j, (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (neckWL δ h0 hmono 0 (j, k) w) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st x.1 *
          (crd k (ζ (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) - crd k (ζ (A.node j))) :=
    fun w ζ hw j => (hw.2 j k).2.trans (Eventually.of_forall fun x => p1np_neckRep_const j k ζ x)
  have hae : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) aH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (f x - c) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (neckWL δ h0 hmono 0 (X, k) v))
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (neckWL δ h0 hmono 0 (X, k) v')),
      hrep v η hr X, hrep v' η' hr' X] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, hholX, h1 X, hX]
    simp only [hf, hcdef, PX]
    ring
  have hbr : ∀ (w : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep (A := A) ζ w →
      IsMatchingSection twoSpheres ζ →
      (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) w)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => st (-x.1) *
          (crd k (ζ (PY (-x.1 + 1, -x.2))) - crd k (ζ nodeU_x)) := by
    intro w ζ hw hmw
    have h2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving.ae_eq_comp (hrep w ζ hw Y)
    filter_upwards [val_reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) w), h2] with x e1 e2
    rw [e1]
    simp only [Function.comp_apply] at e2
    rw [e2]
    obtain ⟨n, hn⟩ := rot_int x.2 0
    simp only [rfT, hn, hholY, h1 Y, hY, zero_sub, PY]
    rw [saU_match hmw]
    simp only [polar_nodeChart_inr, expPolar_add_int]
  have hbe : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) bH : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (-x.1) * (g x - c) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0)
        (reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v)))
        (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v'))),
      hbr v η hr hm, hbr v' η' hr' hm'] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
    simp only [hg', hcdef]
    ring
  -- the anti-glued pair of the difference vanishes
  have hanti0 : ∀ w, SaK A δ h0 hmono hβ a w →
      (Phi δ h0 hmono hβ hR2 ϑ 0 (saPair δ h0 hmono k w)).2 = 0 := by
    intro w hw
    have := hw k
    unfold piSc at this
    rw [dif_pos ⟨ha0, ha⟩] at this
    exact (piLvl_eq_self_iff δ h0 hmono hβ hR2 ϑ 0 _).1 this
  have hx : saPair δ h0 hmono k v - saPair δ h0 hmono k v' =
      (c, qP δ h0 hmono 0 aH, qN δ h0 hmono 0 bH) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (neckBlock v X k).1 - (neckBlock v' X k).1 = c
      rw [(hr.2 X k).1, (hr'.2 X k).1]
      simp only [neckConst, hX, hcdef]
    · change qPo 3 δ h0 hmono 0 (neckWL δ h0 hmono 0 (X, k) v) -
        qPo 3 δ h0 hmono 0 (neckWL δ h0 hmono 0 (X, k) v') = qP δ h0 hmono 0 aH
      rw [map_sub (qP δ h0 hmono 0)]
      rfl
    · change qNo 3 δ h0 hmono 0 (reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v)) -
        qNo 3 δ h0 hmono 0 (reflH 0 0 (neckWL δ h0 hmono 0 (Y, k) v')) = qN δ h0 hmono 0 bH
      rw [map_sub (qN δ h0 hmono 0)]
      rfl
  have hanti : (Phi δ h0 hmono hβ hR2 ϑ 0 (c, qP δ h0 hmono 0 aH, qN δ h0 hmono 0 bH)).2 = 0 := by
    have e : ∀ P P' : (scG δ h0 hmono R) 0, (P - P').2 = P.2 - P'.2 := fun _ _ => rfl
    rw [← hx, map_sub, e, hanti0 v hK, hanti0 v' hK', sub_zero]
  -- the glued function of the difference vanishes
  have hglue : ∀ s ∈ Icc (0 : ℝ) R, ∀ t : ℝ,
      βa β R s * f (s, t) + (1 - βa β R s) * g (s - R, t - ϑ) = 0 := by
    intro s hs t
    have e := congrArg (crd k) (congrFun hg (⟨s, hs⟩, (t : S1)))
    rw [saU_glue_coord, saU_glue_coord] at e
    simp only [hf, hg', PX, PY]
    linear_combination e
  obtain ⟨hc0, hva, hvb⟩ := saU_pair_zero hβ hR2 hR4 ϑ hae hbe hgper hanti hglue
  -- back to the functions
  have hfz : ∀ x : ℝ × ℝ, 0 < x.1 → f x = 0 := by
    have h := saU_zero_of_ae (F := fun x => st x.1 * f x)
      ((Real.smoothTransition.continuous.comp continuous_fst).mul hfc)
      (fun s t n => by simp only [hfper]) isOpen_Ioi (by
        filter_upwards [hva, hae] with x h1x h2x hx
        rw [← h1x hx, h2x, hc0, sub_zero])
    intro x hx
    have := h x hx
    rcases mul_eq_zero.1 this with h0' | h0'
    · exact absurd h0' (Real.smoothTransition.pos_of_pos hx).ne'
    · exact h0'
  have hgz : ∀ x : ℝ × ℝ, x.1 < 0 → g x = 0 := by
    have h := saU_zero_of_ae (F := fun x => st (-x.1) * g x)
      ((Real.smoothTransition.continuous.comp continuous_fst.neg).mul hgc)
      (fun s t n => by simp only [hgper]) isOpen_Iio (by
        filter_upwards [hvb, hbe] with x h1x h2x hx
        rw [← h1x hx, h2x, hc0, sub_zero])
    intro x hx
    have := h x hx
    rcases mul_eq_zero.1 this with h0' | h0'
    · exact absurd h0' (Real.smoothTransition.pos_of_pos (neg_pos.2 hx)).ne'
    · exact h0'
  refine ⟨sub_eq_zero.1 hc0, fun s hs t => sub_eq_zero.1 (saU_extend_pos hfc hfz hs t),
    fun s hs t => sub_eq_zero.1 (saU_extend_neg hgc hgz hs t)⟩

end Coord

end GWMemoir
