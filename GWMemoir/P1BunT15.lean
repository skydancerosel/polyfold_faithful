import GWMemoir.P1BunT14

/-!
# The hat gluing of forms on the fibres: the inverse identities and the complex structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.50 (pp. 49–52),
Theorem 2.55 (p. 56) and Lemma 3.17 (pp. 72–74), for the fibre part of the chart map `N_s → Ψ_sm`.

`E` with a constant complex structure `J₀`; an atlas `A` of `twoSpheres` with the standard necks,
the shifts `s₀ = 1` and the gluing charts, over a constant map; an atlas `As` of `sphere3` over a
constant map.  On the fibres (the closures of the representatives of the anti-linear forms) the
families `F(a)` (hat gluing) and `R(a)` (splitting) of `GWMemoir.P1BunT14` satisfy

  `F(a) R(a) = 1`,  `R(a) F(a) = 1 - Θ_a`  (`Θ_a = 1 - π̂_a`, `glTheta`),

preserve the fibres, and commute with `J₀` (`p1bt8Mul J₀`).

* `p1bu1Mul_isFormRep`: `p1bt8Mul L` represents `ν ↦ L ∘ ν` at a constant map, on every surface
  (necks included);
* **`p1bu1_exists_fibFam`**: the families with all these properties, near every `0 < |a₀| < 1/2`;
* `p1bu1_fib_witness`: atlases as in the hypotheses exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

/-! ## 1. Constant linear maps on the blocks, necks included -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {q₀ : Q} (hu : ∀ x, u x = q₀)

/-- The combination `∑_l c_l w_l` of blocks pointwise. -/
lemma p1bu1_val_comb {ι : Type} [Fintype ι] (c : ι → ℝ)
    (w : ι → H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (f : ι → ℝ × ℝ → ℝ)
    (h : ∀ l, (H.val (w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] f l) :
    (H.val (∑ l, c l • w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ l, c l * f l p := by
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have e : valCLM (2 + 0) hd (∑ l, c l • w l) = ∑ l, c l • valCLM (2 + 0) hd (w l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  change (valCLM (2 + 0) hd (∑ l, c l • w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun l => c l • valCLM (2 + 0) hd (w l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (c l) (valCLM (2 + 0) hd (w l)),
    ae_all_iff.2 h] with x h1 h2 h3
  have h3' : ∀ l, (valCLM (2 + 0) hd (w l) : ℝ × ℝ → ℝ) x = f l x := h3
  rw [h1, Finset.sum_congr rfl fun l _ => h2 l]
  simp only [Pi.smul_apply, smul_eq_mul, h3']

include hu in
/-- **`p1bt8Mul L` represents `ν ↦ L ∘ ν`** at a constant map. -/
theorem p1bu1Mul_isFormRep (L : E →L[ℝ] E) {ξ : Form E X}
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (p1bu1Clm L ξ) (p1bt8Mul A δ h0 hmono L 0 v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · change (H.val ((p1bt8Mul A δ h0 hmono L 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [p1bt8Mul_fst]
    refine (p1bu1_val_comb (h0 := h0) (hmono := hmono) _ _ _ fun l => hv.1 i d l).trans
      (.of_eq (g := formDiscRep A i d k (p1bu1Clm L ξ)) (funext fun x => ?_))
    simp only [formDiscRep, p1bu1Clm, p1bt8_formAt_const hu, ContinuousLinearMap.comp_apply,
      p1bt8c]
    rw [← sum_crd_basis L k]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · change (H.val ((p1bt8Mul A δ h0 hmono L 0 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [p1bt8Mul_snd]
    refine (p1bu1_val_comb (h0 := h0) (hmono := hmono) _ _ _ fun l => hv.2 j l).trans
      (.of_eq (g := formNeckRep A j k (p1bu1Clm L ξ)) (funext fun x => ?_))
    have hp : ∀ (ξ : Form E X), X.formInPolar u ξ (A.hol j) (A.node j) x =
        ξ (X.polar (A.hol j) x) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0)) :=
      fun ξ => by
        simp only [NodalSurface.formInPolar, hu]
        exact tangentCoordChange_self (mem_extChartAt_source q₀)
    simp only [formNeckRep, hp, p1bu1Clm, p1bt8c]
    refine Eq.trans ?_ (congrArg (Real.smoothTransition (x.1 - A.s0 j) * ·)
      (sum_crd_basis L k (ξ (X.polar (A.hol j) x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) x (1, 0)))))
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

end Mul

/-! ## 2. Maps of the fibres -/

section Fib

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A continuous map taking the representatives of the anti-linear forms into a closed set takes
the fibre into it. -/
lemma p1bu1_map_fibre (J : AlmostComplexStructure E Q) {W : Type} [TopologicalSpace W]
    {T : (fibreBlocks A δ h0 hmono) 0 → W} (hT : Continuous T) {C : Set W} (hC : IsClosed C)
    (h : ∀ ξ v, IsAntiOff J X u ξ → IsFormRep (A := A) ξ v → T v ∈ C) :
    ∀ v ∈ fibreSpace J A δ h0 hmono, T v ∈ C := by
  intro v hv
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := (formsSub J A δ h0 hmono : Set _)) (t := T ⁻¹' C)
    (by rintro w ⟨ξ, ha, hw⟩; exact h ξ w ha hw) (hC.preimage hT) hv'

end Fib

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- `J₀ ∘ ν` is anti-linear for `ν` anti-linear. -/
lemma p1bu1Clm_isAntiOff {m : ℕ} {X : NodalSurface m} {c0 : E} {ν : Form E X}
    (hν : IsAntiOff (torus4NodeJ J₀ hsq) X (fun _ => c0) ν) :
    IsAntiOff (torus4NodeJ J₀ hsq) X (fun _ => c0) (p1bu1Clm J₀ ν) := by
  intro x hx
  have h := (NodalSurface.mem_antiLinearForms _ X).1 (hν x hx)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  have h' : J₀ (ν x v) = -(ν x (X.j.J x v)) := h v
  change J₀ (J₀ (ν x v)) = -(J₀ (ν x (X.j.J x v)))
  rw [h', map_neg]

variable {c0 c0' : E}
  (As : SectionAtlas (E := E) sphere3 (fun _ => c0')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "FS" => fibreBlocks As δs h0s hmonos
local notation "FN" => fibreBlocks A δ h0 hmono
local notation "JJ" => torus4NodeJ J₀ hsq
local notation "VS" => fibreSpace (JJ) As δs h0s hmonos
local notation "VN" => fibreSpace (JJ) A δ h0 hmono

/-- **The hat gluing and the splitting on the fibres.**  Near every `0 < |a₀| < 1/2` there are
families `F(a)` from the fibre blocks of `A` to those of `As` and `R(a)` back, in the class
`IsScFam n` for every `n`, representing `Hat` on the anti-linear forms and `Spl` on all forms, with:
both preserve the fibres; `F(a) R(a) = 1` on the fibre of `As`; `R(a) F(a) = 1 - Θ_a` on the
fibre of `A` for `|a| < a₁`; both commute with `J₀`. -/
theorem p1bu1_exists_fibFam (s : Fin 3) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
    ∃ (F : ℂ → ScOperator (FN) (FS)) (R : ℂ → ScOperator (FS) (FN)),
      (∀ n, IsScFam n ℂ (FN) (FS) B F) ∧ (∀ n, IsScFam n ℂ (FS) (FN) B R) ∧
      ∀ a ∈ B,
        (∀ (ν : Form E twoSpheres) (v : (FN) 0), IsAntiOff (JJ) twoSpheres (fun _ => c0) ν →
          IsFormRep (A := A) ν v → IsFormRep (A := As) (p1bu1Hat s a ν) (F a 0 v)) ∧
        (∀ (φ : Form E sphere3) (x : (FS) 0), IsFormRep (A := As) φ x →
          IsFormRep (A := A) (p1bu1Spl s a φ) (R a 0 x)) ∧
        (∀ v ∈ VN, F a 0 v ∈ VS) ∧ (∀ x ∈ VS, R a 0 x ∈ VN) ∧
        (∀ x ∈ VS, F a 0 (R a 0 x) = x) ∧
        (‖a‖ < saA1 hG → ∀ v ∈ VN, R a 0 (F a 0 v) = v - glTheta δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 v) ∧
        (∀ v ∈ VN, F a 0 (p1bt8Mul A δ h0 hmono J₀ 0 v) =
          p1bt8Mul As δs h0s hmonos J₀ 0 (F a 0 v)) ∧
        (∀ x ∈ VS, R a 0 (p1bt8Mul As δs h0s hmonos J₀ 0 x) =
          p1bt8Mul A δ h0 hmono J₀ 0 (R a 0 x)) := by
  obtain ⟨B₁, hB₁o, ha₁, hB₁, F, hF, hrF⟩ := p1bu1_exists_hatFam As δs h0s hmonos A δ h0 hmono
    (JJ) s hA hG ha₀
  obtain ⟨B₂, hB₂o, ha₂, -, R, hR, hrR⟩ := p1bu1_exists_splFam As δs h0s hmonos A δ h0 hmono
    s hA ha₀
  refine ⟨B₁ ∩ B₂, hB₁o.inter hB₂o, ⟨ha₁, ha₂⟩, fun a ha => hB₁ ha.1, F, R,
    fun n => (hF n).mono inter_subset_left, fun n => (hR n).mono inter_subset_right,
    fun a ha => ?_⟩
  have haΛ : a ∈ t4kΛ := hB₁ ha.1
  have hF' := hrF a ha.1
  have hR' := hrR a ha.2
  have cF : Continuous (F a 0) := (F a 0).continuous
  have cR : Continuous (R a 0) := (R a 0).continuous
  refine ⟨hF', hR', ?_, ?_, ?_, fun hlt => ?_, ?_, ?_⟩
  · refine p1bu1_map_fibre (JJ) cF (isClosed_fibreSpace (JJ) As δs h0s hmonos) fun ν v hν hv => ?_
    exact formsSub_le (JJ) As δs h0s hmonos
      ⟨p1bu1Hat s a ν, p1bu1Hat_isAntiOff hsq haΛ hν, hF' ν v hν hv⟩
  · refine p1bu1_map_fibre (JJ) cR (isClosed_fibreSpace (JJ) A δ h0 hmono) fun φ x hφ hx => ?_
    exact formsSub_le (JJ) A δ h0 hmono
      ⟨p1bu1Spl s a φ, p1bu1Spl_isAntiOff hsq hφ, hR' φ x hx⟩
  · refine p1bt9_eqOn_fibreSpace (JJ) (cF.comp cR) continuous_id fun φ x hφ hx => ?_
    have h := hF' _ _ (p1bu1Spl_isAntiOff (s := s) (a := a) (c0 := c0) hsq hφ) (hR' φ x hx)
    rw [p1bu1Hat_Spl haΛ] at h
    exact h.unique hx
  · refine p1bt9_eqOn_fibreSpace (JJ) (cR.comp cF)
      (continuous_id.sub (glTheta δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0).continuous) fun ν v hν hv => ?_
    have h := hR' _ _ (hF' ν v hν hv)
    rw [p1bu1Spl_Hat haΛ] at h
    exact h.unique (hv.sub (zyTheta_rep haΛ hA h1 hG (zy_saSig_le hG haΛ.1 hlt) hv))
  · refine p1bt9_eqOn_fibreSpace (JJ) (cF.comp (p1bt8Mul A δ h0 hmono J₀ 0).continuous)
      ((p1bt8Mul As δs h0s hmonos J₀ 0).continuous.comp cF) fun ν v hν hv => ?_
    have h := hF' _ _ (p1bu1Clm_isAntiOff hsq hν) (p1bu1Mul_isFormRep (fun _ => rfl) J₀ hv)
    rw [p1bu1Hat_clm] at h
    exact h.unique (p1bu1Mul_isFormRep (fun _ => rfl) J₀ (hF' ν v hν hv))
  · refine p1bt9_eqOn_fibreSpace (JJ) (cR.comp (p1bt8Mul As δs h0s hmonos J₀ 0).continuous)
      ((p1bt8Mul A δ h0 hmono J₀ 0).continuous.comp cR) fun φ x hφ hx => ?_
    have h := hR' _ _ (p1bu1Mul_isFormRep (fun _ => rfl) J₀ hx)
    rw [p1bu1Spl_clm] at h
    exact h.unique (p1bu1Mul_isFormRep (fun _ => rfl) J₀ (hR' φ x hx))

end Main

/-! ## 3. The hypotheses are met -/

/-- **The hypotheses of `p1bu1_exists_fibFam` are met together**: an atlas of `twoSpheres` with
the standard necks, the shifts `1` and the gluing charts, read with values in `E2`; an atlas of
`sphere3` over a constant map; the complex structure `J₀ = s2J jStd q₂ 0`; a parameter
`0 < |a₀| < 1/2`. -/
theorem p1bu1_fib_witness (q₂ : S2) :
    (∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)),
      IsStdNeck (p1nsCst E2 A) ∧ (∀ j, (p1nsCst E2 A).s0 j = 1) ∧
        GlueCharts (p1nsCst E2 A)) ∧
    (p1btbJ0 q₂).comp (p1btbJ0 q₂) = -ContinuousLinearMap.id ℝ E2 ∧
    ((1 / 4 : ℂ) ∈ t4kΛ) := by
  obtain ⟨A, hA, h1, hG, -⟩ := p1n_exists_atlas
  refine ⟨⟨A, p1nsCst_isStdNeck hA, h1, p1nsCst_glueCharts hG⟩,
    ContinuousLinearMap.ext fun w => p1nck_s2J_sq q₂ 0 w, by norm_num, ?_⟩
  rw [norm_div, norm_one]; norm_num

end GWMemoir
