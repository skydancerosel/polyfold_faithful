import GWMemoir.LinearCRNodesKernel

/-!
# Sections holomorphic on a neck: the Cauchy–Riemann equation from the neck rows

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (Proposition 4.23,
p. 118), at a constant map `u ≡ q` from a nodal surface.

`GWMemoir.holo_off_of_isFormRep_zero` derives the holomorphy of a section `η` off the nodal
points from the vanishing of all the rows of `½ (dη + J₀ dη j)`.  This file gives the statement
for one neck: if the neck rows `j` of `½ (dη + J₀ dη j)` vanish almost everywhere, then `η` is
differentiable with `dη ∘ j = J₀ ∘ dη` at every point `σ_j(s, t)`, `s > s₀`, of the neck.  The
disc rows are not used, so the statement applies to a section which is holomorphic only near the
node.

## Main results

* `p1nck_neck_CR`: `∂_t v⁺ = J₀ ∂_s v⁺` on `s > s₀`, `0 < t < 1`;
* **`p1nck_neck_holo`**: `η` is differentiable with `dη ∘ j = J₀ ∘ dη` on the neck;
* `p1nck_polar_eventually`: the points `σ_j(s, t)`, `s > s₀`, form a neighbourhood of each of
  them.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- On `s > s₀`, `0 < t < 1`: if the neck rows `j` of `projF J₀ dη` vanish almost everywhere,
then `∂_t v⁺ = J₀ ∂_s v⁺`. -/
lemma p1nck_neck_CR (hsm : NeckSmooth A) {η : Section E X} (J₀ : E →L[ℝ] E)
    (hJ : ∀ w, J₀ (J₀ w) = -w) (j : Fin A.nn)
    (hD : ∀ k, formNeckRep A j k (projF J₀ (dForm η)) =ᵐ[cyl] 0) {Vs Vt : ℝ × ℝ → E}
    (hVs : ContinuousOn Vs (neckU A j 0)) (hVt : ContinuousOn Vt (neckU A j 0))
    (hV : ∀ x ∈ neckU A j 0, HasFDerivAt (vPolar A j η)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Vs x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vt x)) x) :
    ∀ x ∈ neckU A j 0, Vt x = J₀ (Vs x) := by
  set U := neckU A j 0
  have hU := isOpen_neckU (A := A) j 0
  have hfd : ∀ x ∈ U, fderiv ℝ (vPolar A j η) x (1, 0) = Vs x ∧
      fderiv ℝ (vPolar A j η) x (0, 1) = Vt x := fun x hx => by
    rw [(hV x hx).fderiv]; simp
  have hform : ∀ x ∈ U, X.formInPolar (fun _ => q) (projF J₀ (dForm η)) (A.hol j)
      (A.node j) x = (1 / 2 : ℝ) • (Vs x + J₀ (Vt x)) := by
    intro x hx
    have hp := (A.neck_chart j x hx.1.le).1
    have hd := (mdifferentiableAt_of_polar (A.isHol j) hp (hV x hx).differentiableAt).1
    rw [formInPolar_projF (A.isHol j) hp (hsm j _ hp) hd, ← (hfd x hx).1, ← (hfd x hx).2]
    rfl
  have hzero : ∀ k, ∀ x ∈ U, Real.smoothTransition (x.1 - A.s0 j) *
      crd k ((1 / 2 : ℝ) • (Vs x + J₀ (Vt x))) = 0 := by
    intro k
    have hae := hD k
    rw [cyl_eq_vol_restrict] at hae
    have hsub : U ⊆ univ ×ˢ Ioc 0 1 := fun x hx =>
      ⟨mem_univ _, by have := hx.2; constructor <;> linarith⟩
    have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
    have heqU : EqOn (formNeckRep A j k (projF J₀ (dForm η)))
        (fun x => Real.smoothTransition (x.1 - A.s0 j) *
          crd k ((1 / 2 : ℝ) • (Vs x + J₀ (Vt x)))) U := fun x hx => by
      simp only [formNeckRep, hform x hx]
    have hae2 : (fun x => Real.smoothTransition (x.1 - A.s0 j) *
        crd k ((1 / 2 : ℝ) • (Vs x + J₀ (Vt x)))) =ᵐ[volume.restrict U] 0 := by
      filter_upwards [hae', ae_restrict_mem hU.measurableSet] with x h1 h2
      exact (heqU h2).symm.trans h1
    have hcont : ContinuousOn (fun x => Real.smoothTransition (x.1 - A.s0 j) *
        crd k ((1 / 2 : ℝ) • (Vs x + J₀ (Vt x)))) U :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).continuousOn.mul
        ((crd k).continuous_of_finiteDimensional.comp_continuousOn
          ((hVs.add (J₀.continuous.comp_continuousOn hVt)).const_smul _))
    exact Measure.eqOn_open_of_ae_eq hae2 hU hcont continuousOn_const
  intro x hx
  have hpos : 0 < Real.smoothTransition (x.1 - A.s0 j) :=
    Real.smoothTransition.pos_of_pos (by linarith [hx.1])
  have h0' : Vs x + J₀ (Vt x) = 0 := by
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have := hzero k x hx
    rw [map_smul, smul_eq_mul] at this
    have h2 : crd k (Vs x + J₀ (Vt x)) = 0 := by
      have := (mul_eq_zero.1 this).resolve_left hpos.ne'
      exact (mul_eq_zero.1 this).resolve_left (by norm_num)
    simpa using h2
  have := congrArg J₀ h0'
  rw [map_add, hJ, map_zero] at this
  exact (add_neg_eq_zero.1 this).symm

/-- **A section whose neck rows `j` of `projF J₀ dη` vanish is holomorphic on the neck `j`**:
at every point `σ_j(p)`, `s(p) > s₀`, it is differentiable with `dη ∘ j = J₀ ∘ dη`. -/
theorem p1nck_neck_holo (hsm : NeckSmooth A) {η : Section E X}
    (hc : IsContSection (fun _ => q) η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (J₀ : E →L[ℝ] E) (hJ : ∀ w, J₀ (J₀ w) = -w) (j : Fin A.nn)
    (hD : ∀ k, formNeckRep A j k (projF J₀ (dForm η)) =ᵐ[cyl] 0) {p : ℝ × ℝ}
    (hp : A.s0 j < p.1) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η (X.polar (A.hol j) p) ∧ ∀ w,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (X.polar (A.hol j) p) (X.j.J (X.polar (A.hol j) p) w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (X.polar (A.hol j) p) w) := by
  set n : ℤ := ⌊p.2⌋
  set p' : ℝ × ℝ := (p.1, p.2 - n)
  have hpp : X.polar (A.hol j) p = X.polar (A.hol j) p' := by
    have := polar_add_int (A.hol j) p.1 (p.2 - n) n
    rw [sub_add_cancel] at this
    exact this
  have ht0 : 0 ≤ p'.2 := sub_nonneg.2 (Int.floor_le p.2)
  have ht1 : p'.2 < 1 := by
    have := Int.lt_floor_add_one p.2; simp only [p']; linarith
  have hs : A.s0 j < p'.1 := hp
  obtain ⟨Vs, Vt, hVs, hVt, hV⟩ := neck_C1 hc hr j 0
  have hCR0 := p1nck_neck_CR hsm J₀ hJ j hD hVs hVt hV
  have key : DifferentiableAt ℝ (vPolar A j η) p' ∧
      fderiv ℝ (vPolar A j η) p' (0, 1) = J₀ (fderiv ℝ (vPolar A j η) p' (1, 0)) := by
    by_cases hlt : 0 < p'.2
    · have hx : p' ∈ neckU A j 0 := ⟨hs, by simpa using hlt, by simpa using ht1⟩
      refine ⟨(hV p' hx).differentiableAt, ?_⟩
      rw [(hV p' hx).fderiv]; simpa using hCR0 p' hx
    · have h0 : p'.2 = 0 := le_antisymm (not_lt.1 hlt) ht0
      obtain ⟨Vs', Vt', hVs', hVt', hV'⟩ := neck_C1 hc hr j (1 / 2)
      have hx : p' ∈ neckU A j (1 / 2) := ⟨hs, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
      refine ⟨(hV' p' hx).differentiableAt, ?_⟩
      rw [(hV' p' hx).fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero, zero_add]
      set F : ℝ × ℝ → E := fun x => Vt' x - J₀ (Vs' x)
      have hF : ContinuousOn F (neckU A j (1 / 2)) :=
        hVt'.sub (J₀.continuous.comp_continuousOn hVs')
      have hFS : ∀ x ∈ neckU A j (1 / 2) ∩ neckU A j 0, F x = 0 := by
        intro x hx
        have e1 := (hV' x hx.1).fderiv
        have e2 := (hV x hx.2).fderiv
        have hs' : Vs' x = Vs x := by
          have := congrArg (fun L => L (1, 0)) (e1.symm.trans e2); simpa using this
        have ht' : Vt' x = Vt x := by
          have := congrArg (fun L => L (0, 1)) (e1.symm.trans e2); simpa using this
        simp only [F, hs', ht', hCR0 x hx.2, sub_self]
      have hcl := mem_closure_neckU hx h0
      have hNe : (𝓝[neckU A j (1 / 2) ∩ neckU A j 0] p').NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hT1 : Tendsto F (𝓝[neckU A j (1 / 2) ∩ neckU A j 0] p') (𝓝 (F p')) :=
        ((hF p' hx).mono inter_subset_left).tendsto
      have hT2 : Tendsto F (𝓝[neckU A j (1 / 2) ∩ neckU A j 0] p') (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hFS x hx).symm)
      exact sub_eq_zero.1 (tendsto_nhds_unique hT1 hT2)
  have hp' := (A.neck_chart j p' hs.le).1
  rw [hpp]
  exact ⟨(mdifferentiableAt_of_polar (A.isHol j) hp' key.1).1,
    holo_of_polar (A.isHol j) hp' key.1 J₀ hJ key.2⟩

end Neck

section Polar

variable {m : ℕ} {X : NodalSurface m} {φ : OpenPartialHomeomorph X.S ℂ}

/-- **The points `σ(s, t)`, `s > s₀`, form a neighbourhood of each of them**: every point near
`σ(p)`, `s(p) > s₀`, is `σ(p')` with `s(p') > s₀`. -/
lemma p1nck_polar_eventually {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) {s₀ : ℝ} (hs : s₀ < p.1) :
    ∀ᶠ y in 𝓝 (X.polar φ p), ∃ p' : ℝ × ℝ, s₀ < p'.1 ∧ y = X.polar φ p' := by
  set y₀ := X.polar φ p
  have hy₀ : y₀ ∈ φ.source := X.polar_mem_source hp
  have hφy₀ : φ y₀ = expPolar p := φ.right_inv hp
  have hW : φ.source ∩ φ ⁻¹' {ζ | ζ ≠ 0} ∈ 𝓝 y₀ :=
    (φ.isOpen_inter_preimage isOpen_ne).mem_nhds ⟨hy₀, by
      rw [mem_preimage, hφy₀]; exact expPolar_ne_zero p⟩
  obtain ⟨M, hM, -⟩ := hasFDerivAt_logPolar p
  have hcont : ContinuousAt (fun y => (logPolar p (φ y)).1) y₀ := by
    have h1 : ContinuousAt (logPolar p) (φ y₀) := by rw [hφy₀]; exact hM.continuousAt
    exact continuous_fst.continuousAt.comp (h1.comp (φ.continuousAt hy₀))
  have hval : (logPolar p (φ y₀)).1 = p.1 := by rw [hφy₀, logPolar_self]
  have hlt : ∀ᶠ y in 𝓝 y₀, s₀ < (logPolar p (φ y)).1 :=
    hcont.eventually (lt_mem_nhds (show s₀ < (logPolar p (φ y₀)).1 by rw [hval]; exact hs))
  filter_upwards [hW, hlt] with y hy hy'
  refine ⟨logPolar p (φ y), hy', ?_⟩
  rw [NodalSurface.polar_eq, expPolar_logPolar p hy.2, φ.left_inv hy.1]

end Polar

end GWMemoir
