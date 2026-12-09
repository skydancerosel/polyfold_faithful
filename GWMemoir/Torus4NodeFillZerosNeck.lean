import GWMemoir.Torus4NodeFibRepTorus
import GWMemoir.SaQFredW
import GWMemoir.AreaHReg

/-!
# Zeros of the filled section on `S_a`: the necks and the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6)
(pp. 103–104) and (4.18) (p. 116), on two spheres joined at a node.

Let `(a, η)`, `a ≠ 0`, be a zero of the filled section `filledOp a = hatScale a ∘ (D + K_a)`.

* `t4fz_D_eq_neg_K`: `D η = -K_a η` (`hatScale a = 1 + Θ`, `Θ` idempotent).
* `t4fz_isFar_D`: so the representative of `∂̄η = ½(dη + J₀ dη j)` has no disc blocks, and its
  neck blocks vanish on `s ≤ σ` for `σ + 2 < R/2 + s₀`.
* **`t4fz_holo_near`**: hence `η` is `J₀`-holomorphic at every point off the nodes which is not
  `σ_j(s, t)` with `s ≥ σ`.
* **`t4fz_gv_holo`**: by (4.18), `∂̄₀ ⊕_a η = ⊕̂_a(filledOp a η) / 2 = 0` on `(1, R - 1) × S¹`,
  so `⊕_a η` is `J₀`-holomorphic on `(1, R - 1) × (0, 1)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ### 1. Holomorphy where the `∂̄`-representative vanishes -/

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The near part `s₀ < s < σ`, `t + ϑ ∈ (0, 1)`, of the neck `j`. -/
def t4fzNear (j : Fin A.nn) (ϑ σ : ℝ) : Set (ℝ × ℝ) := neckU A j ϑ ∩ {x | x.1 < σ}

lemma isOpen_t4fzNear (j : Fin A.nn) (ϑ σ : ℝ) : IsOpen (t4fzNear (A := A) j ϑ σ) :=
  (isOpen_neckU j ϑ).inter (isOpen_lt continuous_fst continuous_const)

/-- A point `(s, 0)` of the near part is a limit of points with `0 < t < ½`. -/
lemma t4fz_mem_closure_near {j : Fin A.nn} {σ : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ t4fzNear (A := A) j (1 / 2) σ) (hx0 : x.2 = 0) :
    x ∈ closure (t4fzNear (A := A) j (1 / 2) σ ∩ t4fzNear (A := A) j 0 σ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hm1 := lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)
  have hm2 := min_le_right (ε / 2) (1 / 4)
  refine ⟨(x.1, min (ε / 2) (1 / 4)), ⟨⟨⟨hx.1.1, ?_, ?_⟩, hx.2⟩, ⟨hx.1.1, ?_, ?_⟩, hx.2⟩, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, hx0, zero_sub, abs_neg,
      abs_of_pos hm1]
    exact max_lt hε (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

variable (J : AlmostComplexStructure E Q)

/-- On the near part `s₀ < s < σ`, `0 < t < 1`: if the neck blocks of the representative of
`projF J₀ dη` vanish on `s ≤ σ`, then `∂_t v⁺ = J₀ ∂_s v⁺`. -/
lemma t4fz_neck_CR (hsm : NeckSmooth A) {η : Section E X} {ζ : (fibreBlocks A δ h0 hmono) 0}
    (hD : IsFormRep (projF (J.J q) (dForm η)) ζ) {σ : ℝ} (j : Fin A.nn)
    (hζ : ∀ k, Neck.Van (Iic σ) (H.val (fNeckBlock ζ j k))) {Vs Vt : ℝ × ℝ → E}
    (hVs : ContinuousOn Vs (neckU A j 0)) (hVt : ContinuousOn Vt (neckU A j 0))
    (hV : ∀ x ∈ neckU A j 0, HasFDerivAt (vPolar A j η)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Vs x) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Vt x)) x) :
    ∀ x ∈ t4fzNear (A := A) j 0 σ, Vt x = J.J q (Vs x) := by
  set U := t4fzNear (A := A) j 0 σ
  have hU := isOpen_t4fzNear (A := A) j 0 σ
  have hUN : U ⊆ neckU A j 0 := inter_subset_left
  have hfd : ∀ x ∈ U, fderiv ℝ (vPolar A j η) x (1, 0) = Vs x ∧
      fderiv ℝ (vPolar A j η) x (0, 1) = Vt x := fun x hx => by
    rw [(hV x (hUN hx)).fderiv]; simp
  have hform : ∀ x ∈ U, X.formInPolar (fun _ => q) (projF (J.J q) (dForm η)) (A.hol j)
      (A.node j) x = (1 / 2 : ℝ) • (Vs x + J.J q (Vt x)) := by
    intro x hx
    have hp := (A.neck_chart j x (hUN hx).1.le).1
    have hd := (mdifferentiableAt_of_polar (A.isHol j) hp (hV x (hUN hx)).differentiableAt).1
    rw [formInPolar_projF (A.isHol j) hp (hsm j _ hp) hd, ← (hfd x hx).1, ← (hfd x hx).2]
    rfl
  have hzero : ∀ k, ∀ x ∈ U, Real.smoothTransition (x.1 - A.s0 j) *
      crd k ((1 / 2 : ℝ) • (Vs x + J.J q (Vt x))) = 0 := by
    intro k
    have hae : ∀ᵐ x ∂cyl, x ∈ U → formNeckRep A j k (projF (J.J q) (dForm η)) x = 0 := by
      filter_upwards [hD.2 j k, hζ k] with x e1 e2 hx
      rw [← e1]
      exact e2 (mem_Iic.2 (le_of_lt (show x.1 < σ from hx.2)))
    rw [cyl_eq_vol_restrict] at hae
    have hsub : U ⊆ univ ×ˢ Ioc 0 1 := fun x hx =>
      ⟨mem_univ _, by have := hx.1.2; constructor <;> linarith⟩
    have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
    have heqU : EqOn (formNeckRep A j k (projF (J.J q) (dForm η)))
        (fun x => Real.smoothTransition (x.1 - A.s0 j) *
          crd k ((1 / 2 : ℝ) • (Vs x + J.J q (Vt x)))) U := fun x hx => by
      simp only [formNeckRep, hform x hx]
    have hae2 : (fun x => Real.smoothTransition (x.1 - A.s0 j) *
        crd k ((1 / 2 : ℝ) • (Vs x + J.J q (Vt x)))) =ᵐ[volume.restrict U] 0 := by
      filter_upwards [hae', ae_restrict_mem hU.measurableSet] with x h1 h2
      exact (heqU h2).symm.trans (h1 h2)
    have hcont : ContinuousOn (fun x => Real.smoothTransition (x.1 - A.s0 j) *
        crd k ((1 / 2 : ℝ) • (Vs x + J.J q (Vt x)))) U :=
      (Real.smoothTransition.continuous.comp (by fun_prop)).continuousOn.mul
        ((crd k).continuous_of_finiteDimensional.comp_continuousOn
          (((hVs.mono hUN).add ((J.J q).continuous.comp_continuousOn (hVt.mono hUN))).const_smul _))
    exact Measure.eqOn_open_of_ae_eq hae2 hU hcont continuousOn_const
  intro x hx
  have hpos : 0 < Real.smoothTransition (x.1 - A.s0 j) :=
    Real.smoothTransition.pos_of_pos (by linarith [hx.1.1])
  have h0' : Vs x + J.J q (Vt x) = 0 := by
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have := hzero k x hx
    rw [map_smul, smul_eq_mul] at this
    have h2 : crd k (Vs x + J.J q (Vt x)) = 0 := by
      have := (mul_eq_zero.1 this).resolve_left hpos.ne'
      exact (mul_eq_zero.1 this).resolve_left (by norm_num)
    simpa using h2
  have := congrArg (J.J q) h0'
  rw [map_add, J.J_J, map_zero] at this
  exact (add_neg_eq_zero.1 this).symm

include J in
/-- **A section whose `∂̄`-form has a representative carried by `s > σ` on the necks is
holomorphic at every point off the nodal points not of the form `σ_j(s, t)` with `s ≥ σ`**: on a
disc core by `H³ ⊂ C¹`, on the near part of a neck by the polar chain rule. -/
theorem t4fz_holo_near (hT : ChartsOnto X) (hsm : NeckSmooth A) {η : Section E X}
    (hc : IsContSection (fun _ => q) η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    {ζ : (fibreBlocks A δ h0 hmono) 0} (hD : IsFormRep (projF (J.J q) (dForm η)) ζ)
    (hζ1 : ζ.1 = 0) {σ : ℝ} (hζ2 : ∀ j k, Neck.Van (Iic σ) (H.val (fNeckBlock ζ j k)))
    (y : X.S) (hy : ∀ p ∈ X.nodes, y ∉ p)
    (hyσ : ∀ j (p : ℝ × ℝ), A.s0 j + 1 ≤ p.1 → y = X.polar (A.hol j) p → p.1 < σ) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y ∧ ∀ w,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y (X.j.J y w) = J.J q (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y w) := by
  have hu : ∀ x, (fun _ : X.S => q) x = q := fun _ => rfl
  have hηc := continuous_of_isContSection hu hc
  rcases A.cover y with ⟨i, p₀, hp₀, rfl⟩ | ⟨j, hj | ⟨p, hp, rfl⟩⟩
  · -- a disc core
    have hp₀D : p₀ ∈ discD := mem_discD_of_core hp₀
    have D := fun k => (exists_discC1 hT hu hηc hr i k).some
    have hmd := (formDiscRep_dForm hT hu D hp₀D).1
    refine ⟨hmd, fun w => holo_of_projF (J := J) ?_ w⟩
    have hp2 : 1 / 4 ≤ p₀.2 ∧ p₀.2 ≤ 3 / 4 := by
      constructor <;> nlinarith [sq_nonneg p₀.1, sq_nonneg (p₀.2 - 1 / 4),
        sq_nonneg (p₀.2 - 3 / 4)]
    have hzero : formAt (fun _ => q) (A.center i) (projF (J.J q) (dForm η))
        (X.discPt (A.center i) (A.ε i) p₀) = 0 := by
      refine E2_ext fun d => ?_
      refine (Module.finBasis ℝ E).ext_elem fun k => ?_
      have hb : fDiscBlock ζ i d k = 0 := by
        change ζ.1 (i, d, k) = 0
        rw [hζ1]; rfl
      have hae : formDiscRep A i d k (projF (J.J q) (dForm η)) =ᵐ[cyl] 0 :=
        (hD.1 i d k).symm.trans (by
          rw [hb]; exact val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0))
      have := eq_zero_of_ae_of_continuousAt (by linarith) (by linarith)
        (continuousAt_formDiscRep_projF hT hu D hηc (J.J q) hp₀D d k) hae
      rw [formDiscRep, discCut_eq_one hp₀, one_mul] at this
      simpa using this
    refine eq_zero_of_formAt (discPt_mem_source hT _ _ _) ?_ hzero
    exact mem_extChartAt_source q
  · -- the nodal point itself
    obtain ⟨a, ha, hja⟩ := A.node_nodal j
    exact absurd (hj ▸ hja) (hy a ha)
  · -- the near part of a neck
    have hpσ := hyσ j p hp rfl
    set n : ℤ := ⌊p.2⌋
    set p' : ℝ × ℝ := (p.1, p.2 - n)
    have hpp : X.polar (A.hol j) p = X.polar (A.hol j) p' := by
      have := polar_add_int (A.hol j) p.1 (p.2 - n) n
      rw [sub_add_cancel] at this
      exact this
    have ht0 : 0 ≤ p'.2 := sub_nonneg.2 (Int.floor_le p.2)
    have ht1 : p'.2 < 1 := by
      have := Int.lt_floor_add_one p.2; simp only [p']; linarith
    have hs : A.s0 j < p'.1 := by simp only [p']; linarith
    have hsσ : p'.1 < σ := hpσ
    obtain ⟨Vs, Vt, hVs, hVt, hV⟩ := neck_C1 hc hr j 0
    have hCR0 := t4fz_neck_CR J hsm hD j (hζ2 j) hVs hVt hV
    have key : DifferentiableAt ℝ (vPolar A j η) p' ∧
        fderiv ℝ (vPolar A j η) p' (0, 1) = J.J q (fderiv ℝ (vPolar A j η) p' (1, 0)) := by
      by_cases hlt : 0 < p'.2
      · have hx : p' ∈ t4fzNear (A := A) j 0 σ :=
          ⟨⟨hs, by simpa using hlt, by simpa using ht1⟩, hsσ⟩
        refine ⟨(hV p' hx.1).differentiableAt, ?_⟩
        rw [(hV p' hx.1).fderiv]; simpa using hCR0 p' hx
      · have h0 : p'.2 = 0 := le_antisymm (not_lt.1 hlt) ht0
        obtain ⟨Vs', Vt', hVs', hVt', hV'⟩ := neck_C1 hc hr j (1 / 2)
        have hx : p' ∈ t4fzNear (A := A) j (1 / 2) σ :=
          ⟨⟨hs, by rw [h0]; norm_num, by rw [h0]; norm_num⟩, hsσ⟩
        refine ⟨(hV' p' hx.1).differentiableAt, ?_⟩
        rw [(hV' p' hx.1).fderiv]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero, zero_add]
        set F : ℝ × ℝ → E := fun x => Vt' x - J.J q (Vs' x)
        have hF : ContinuousOn F (neckU A j (1 / 2)) :=
          hVt'.sub ((J.J q).continuous.comp_continuousOn hVs')
        have hFS : ∀ x ∈ t4fzNear (A := A) j (1 / 2) σ ∩ t4fzNear (A := A) j 0 σ, F x = 0 := by
          intro x hx
          have e1 := (hV' x hx.1.1).fderiv
          have e2 := (hV x hx.2.1).fderiv
          have hs' : Vs' x = Vs x := by
            have := congrArg (fun L => L (1, 0)) (e1.symm.trans e2); simpa using this
          have ht' : Vt' x = Vt x := by
            have := congrArg (fun L => L (0, 1)) (e1.symm.trans e2); simpa using this
          simp only [F, hs', ht', hCR0 x hx.2, sub_self]
        have hcl := t4fz_mem_closure_near hx h0
        have hNe : (𝓝[t4fzNear (A := A) j (1 / 2) σ ∩ t4fzNear (A := A) j 0 σ] p').NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 hcl
        have hT1 : Tendsto F (𝓝[t4fzNear (A := A) j (1 / 2) σ ∩ t4fzNear (A := A) j 0 σ] p')
            (𝓝 (F p')) :=
          ((hF p' hx.1).mono fun x hx => hx.1.1).tendsto
        have hT2 : Tendsto F (𝓝[t4fzNear (A := A) j (1 / 2) σ ∩ t4fzNear (A := A) j 0 σ] p')
            (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hFS x hx).symm)
        exact sub_eq_zero.1 (tendsto_nhds_unique hT1 hT2)
    have hp' := (A.neck_chart j p' hs.le).1
    rw [hpp]
    exact ⟨(mdifferentiableAt_of_polar (A.isHol j) hp' key.1).1,
      holo_of_polar (A.isHol j) hp' key.1 (J.J q) (J.J_J q) key.2⟩

end Kernel

/-! ### 2. The representative of `∂̄η` at a zero of the filled section -/

section Far

open Neck (isCutoff_stdCutoff glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {p : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => p)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)

/-- **At a zero of `filledOp a = hatScale a ∘ (D + K_a)`, `D h = -K_a h`**: `hatScale a` is
`1 + Θ` with `Θ = 1 - π̂_a` idempotent. -/
lemma t4fz_D_eq_neg_K (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (hz : filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h = 0) :
    (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 =
      -(fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (glNodeX A) (glNodeY A) 0 h.1) := by
  set Θ := glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A)
    (glNodeY A) 0
  set Z := (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 +
    (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 h.1)
  have hv := filledOp_val J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h
  rw [hz, one_smul] at hv
  have hZ : Z + Θ Z = 0 := hv.symm
  have hΘ : Θ Z = 0 := by
    have e := congrArg Θ hZ
    rw [map_add, glTheta_idem (glNodeX_ne_glNodeY A), map_zero, ← two_smul ℝ] at e
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  rw [hΘ, add_zero] at hZ
  exact eq_neg_of_add_eq_zero_left hZ

/-- **The representative of `∂̄η` at a zero of the filled section is carried by the far part of
the necks**: no disc blocks, and neck blocks vanishing on `s ≤ σ` for `σ + 2 < R/2 + s₀`. -/
lemma t4fz_isFar_D (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (hz : filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h = 0) {σ : ℝ}
    (hσ : ∀ j, σ + 2 < glLength a / 2 + A.s0 j) :
    (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1.1 = 0 ∧
      ∀ j k, Neck.Van (Iic σ) (H.val (fNeckBlock (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1
        j k)) := by
  have e := t4fz_D_eq_neg_K J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h hz
  have hF := isFar_glKL (hβ := isCutoff_stdCutoff) (R := glLength a) (ϑ := glTwist a)
    (glNodeX_ne_glNodeY A) hσ h.1
  refine ⟨?_, fun j k => ?_⟩
  · rw [e]
    change -((fibreBlocks A δ h0 hmono).toBase 1 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 h.1)).1 = 0
    rw [hF.1, neg_zero]
  · have h2 := Neck.van_neg (hF.2 (j, k))
    rw [e]
    exact h2

/-- **`D h` represents `∂̄η`**: for a continuous section `η` represented by `h`, the level-`0`
value of `D` is the representative of `½ (dη + J₀ dη j)`. -/
lemma t4fz_isFormRep_D (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0) {η : Section E twoSpheres}
    (hc : IsContSection (fun _ => p) η) (hr : IsRep η h.1) :
    IsFormRep (projF (J.J p) (dForm η)) (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 := by
  have e : (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J p) h.1 :=
    toBase_linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J p) h.1
  rw [e]
  exact isFormRep_linOpN twoSpheres_chartsOnto hsm G hc hr (J.J p)

end Far

/-! ### 3. The glued cylinder -/

section Cyl

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa S1)

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E E) {p : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => p)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)

/-- At a zero of `filledOp a`, `∂̄₀ ⊕_a(h)` vanishes on `(1, R - 1) × S¹` (memoir (4.18),
p. 116). -/
lemma t4fz_van_glDbar (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (hz : filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h = 0) (k : Fin (Module.finrank ℝ E)) :
    Neck.Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glDbar δ h0 hmono 0 (J.J p) (glGlueW δ h0 hmono isCutoff_stdCutoff
        (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0) k h.1)) := by
  have h1 := memoir_equation_4_18_glue J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h k
  rw [hz] at h1
  have e : (0 : (fibScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0).1 = 0 := rfl
  rw [e, map_zero, zero_sub, map_neg, map_smul] at h1
  have h2 := Neck.van_smul (-2 : ℝ) h1
  rwa [smul_neg, smul_smul, show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
    neg_one_smul, neg_neg] at h2

/-- A continuous identity holding almost everywhere for `cyl` on an open subset of the strip
`ℝ × (0, 1]` holds everywhere on it. -/
lemma t4fz_eqOn_of_cyl {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUs : U ⊆ univ ×ˢ Ioc 0 1)
    {f g : ℝ × ℝ → ℝ} (hae : ∀ᵐ x ∂cyl, x ∈ U → f x = g x) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) : EqOn f g U := by
  rw [cyl_eq_vol_restrict] at hae
  have h1 := ae_restrict_of_ae_restrict_of_subset hUs hae
  have h2 : f =ᵐ[volume.restrict U] g := by
    filter_upwards [h1, ae_restrict_mem hU.measurableSet] with y hy hyU using hy hyU
  exact Measure.eqOn_open_of_ae_eq h2 hU hf hg

/-- The open part `(1, R - 1) × (0, 1)` of the glued cylinder. -/
def t4fzU (R : ℝ) : Set (ℝ × ℝ) := Ioo 1 (R - 1) ×ˢ Ioo 0 1

lemma isOpen_t4fzU (R : ℝ) : IsOpen (t4fzU R) := isOpen_Ioo.prod isOpen_Ioo

lemma t4fzU_sub (R : ℝ) : t4fzU R ⊆ univ ×ˢ Ioc 0 1 :=
  fun _ hx => ⟨mem_univ _, hx.2.1, hx.2.2.le⟩

lemma t4fzU_strip (R : ℝ) : t4fzU R ⊆ openStrip := fun _ hx => ⟨mem_univ _, hx.2⟩

/-- `⊕_a η` in the neck coordinates is continuous for continuous `η`. -/
lemma t4fz_gv_continuous {β : ℝ → ℝ} (hβ : Neck.IsCutoff β) (R ϑ : ℝ) {η : twoSpheres.S → E}
    (hc : Continuous η) : Continuous (saQW_gv β R ϑ η) := by
  have hb : Continuous fun x : ℝ × ℝ => βa β R x.1 :=
    (hβ.smooth.continuous.comp (continuous_id.sub continuous_const)).comp continuous_fst
  have hX : Continuous fun x : ℝ × ℝ => η (PX (x.1 + 1, x.2)) :=
    hc.comp (saU_cont_inl.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hY : Continuous fun x : ℝ × ℝ => η (PY (-(x.1 - R) + 1, -(x.2 - ϑ))) :=
    hc.comp (saU_cont_inr.comp (((continuous_fst.sub continuous_const).neg.add
      continuous_const).prodMk (continuous_snd.sub continuous_const).neg))
  exact (hb.smul hX).add ((continuous_const.sub hb).smul hY)

/-- **At a zero of `filledOp a`, `⊕_a η` is `J₀`-holomorphic on `(1, R - 1) × (0, 1)`**: it is
differentiable there, with `∂_s ⊕_a η + J₀ ∂_t ⊕_a η = 0` (memoir (4.18), p. 116, and
`H³ ⊂ C¹`). -/
theorem t4fz_gv_holo (h1 : ∀ j, A.s0 j = 1) (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (hz : filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h = 0) {η : Section E twoSpheres}
    (hc : Continuous η) (hr : IsRep η h.1) (hm : IsMatchingSection twoSpheres η)
    {x : ℝ × ℝ} (hx : x ∈ t4fzU (glLength a)) :
    ∃ Vs Vt : E, HasFDerivAt (saQW_gv stdCutoff (glLength a) (glTwist a) η)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Vs +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Vt) x ∧ Vs + J.J p Vt = 0 := by
  set R := glLength a
  set ϑ := glTwist a
  set hd := Neck.δ_nonneg δ h0 hmono 0
  set u : Fin (Module.finrank ℝ E) → H 3 hd := fun k =>
    glGlueW δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k h.1
  choose g gs gt hg hgs hgt hwg hwgs hwgt hder using fun k => exists_C1_rep (u k)
  set b := Module.finBasis ℝ E
  set U := t4fzU R
  have hU := isOpen_t4fzU R
  -- the derivatives of `glGlueW` are those of the continuous representatives
  have eS : ∀ k, (valCLM (2 + 0) hd (dHL δ h0 hmono 0 0 (u k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] gs k :=
    fun k => hwgs k
  have eT : ∀ k, (valCLM (2 + 0) hd (dHL δ h0 hmono 0 1 (u k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] gt k :=
    fun k => hwgt k
  -- the Cauchy–Riemann equation, almost everywhere, then on `U`
  have hCR : ∀ k, EqOn (fun y => gs k y + ∑ l, Jm (J.J p) k l * gt l y) 0 U := by
    intro k
    have hv := t4fz_van_glDbar J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 h hz k
    have hsplit : (valCLM (2 + 0) hd (glDbar δ h0 hmono 0 (J.J p) (glGlueW δ h0 hmono
        isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0) k h.1) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => gs k y + ∑ l, Jm (J.J p) k l * gt l y := by
      rw [glDbar_apply, map_add, map_sum]
      filter_upwards [Lp.coeFn_add (valCLM (2 + 0) hd (dHL δ h0 hmono 0 0 (u k)))
          (∑ l, valCLM (2 + 0) hd (Jm (J.J p) k l • dHL δ h0 hmono 0 1 (u l))),
        saQW_coeFn_sum Finset.univ fun l =>
          valCLM (2 + 0) hd (Jm (J.J p) k l • dHL δ h0 hmono 0 1 (u l)),
        ae_all_iff.2 fun l => Lp.coeFn_smul (Jm (J.J p) k l)
          (valCLM (2 + 0) hd (dHL δ h0 hmono 0 1 (u l))),
        eS k, ae_all_iff.2 eT] with y e1 e2 e3 e4 e5
      rw [e1, Pi.add_apply, e2, e4]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, e3 l, Pi.smul_apply, e5 l, smul_eq_mul]
    refine t4fz_eqOn_of_cyl hU (t4fzU_sub R) ?_ ?_ continuousOn_const
    · filter_upwards [hv, hsplit] with y e1 e2 hy
      rw [← e2]; exact e1 hy.1
    · exact ((hgs k).add (continuous_finsetSum _ fun l _ =>
        continuous_const.mul (hgt l))).continuousOn
  -- `g` is `⊕_a η - η(x)` on `U`
  have hgv : ∀ k, EqOn (g k)
      (fun y => crd k (saQW_gv stdCutoff R ϑ η y) - crd k (η nodeU_x)) U := by
    intro k
    refine t4fz_eqOn_of_cyl hU (t4fzU_sub R) ?_ (hg k).continuousOn ?_
    · filter_upwards [hwg k, saQM_glGlueW isCutoff_stdCutoff hA h1 hr hm R ϑ k] with y e1 e2 hy
      have hmem : y.1 ∈ Icc (0 : ℝ) R := ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
      rw [← e1]
      refine (e2 (⟨y.1, hmem⟩, (y.2 : S1)) rfl rfl hy.1.1.le hy.1.2.le).trans ?_
      rw [saQW_glue_eq]
    · exact (((crd k).continuous_of_finiteDimensional.comp
        (t4fz_gv_continuous isCutoff_stdCutoff R ϑ hc)).sub continuous_const).continuousOn
  -- the derivative
  set Vs : E := ∑ k, gs k x • b k
  set Vt : E := ∑ k, gt k x • b k
  refine ⟨Vs, Vt, ?_, ?_⟩
  · have hsum : HasFDerivAt (fun y => η nodeU_x + ∑ k, g k y • b k)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Vs +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Vt) x := by
      have hh := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hder k x (t4fzU_strip R hx)).smul_const (b k)
      refine (hh.const_add (η nodeU_x)).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, add_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, Vs, Vt, Finset.smul_sum, add_smul, Finset.sum_add_distrib, smul_smul]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring_nf
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← crd_basis_sum (saQW_gv stdCutoff R ϑ η y)]
    conv_rhs => rw [← crd_basis_sum (η nodeU_x)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgv k hy, ← add_smul]
    congr 1
    ring
  · refine b.ext_elem fun k => ?_
    have e1 : b.repr (Vs + J.J p Vt) k = crd k (Vs + J.J p Vt) := rfl
    rw [e1, map_add, saQW_crd_apply]
    have hs : ∀ l, crd l Vs = gs l x := fun l => by
      simp only [Vs, map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, b]
      simp
    have ht : ∀ l, crd l Vt = gt l x := fun l => by
      simp only [Vt, map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, b]
      simp
    simp only [hs, ht, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hCR k hx

end Cyl

end GWMemoir
