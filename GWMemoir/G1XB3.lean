import GWMemoir.G1XB1
import GWMemoir.G1XB2
import GWMemoir.NTTreeFD

/-!
# `D⁺` at the self-node: the cut-off, the forms `W e`, kernel and range

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8, 4.23,
4.25 (pp. 102–121), at a constant map `u ≡ q`, `q ∈ Q` any manifold with an almost complex
structure `J`, from the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`, arithmetic genus
one).  The operator `D` on the sections with matching values at `±e₂` has the constants as kernel
and a cokernel of dimension `dim E`: a smooth form `η` is `∂̄ξ` with `ξ` smooth on `S²`, unique up
to a constant, and `ξ(e₂) - ξ(-e₂)` is the obstruction.

* `g1xb_jDiscConst`, **`g1xb_holoConst`** (`NTHoloConst`), **`g1xb_kerConst`** (`NTKerConst`).
* `g1xbSmoothForm`: the forms anti-linear with smooth coefficients in both holomorphic charts of
  `S²`; `g1xb_formsDenseLv`: they are dense on every level of the fibre.
* `g1xbBeta`: the cut-off `β = θ(y₂ + 1/2)`, smooth, `1` at `e₂`, `0` at `-e₂`, constant where
  `|y₂| > 1/2`; `g1xb_height`: the parts `s ≥ 1` of both necks lie there.
* `g1xbSb`: the blocks of a smooth section, with or without matching values, on every level.
* **`g1xbW`**: `W e = D(β e)`, on every level; `g1xbW_incl`, `g1xbW_neck` (the neck blocks vanish
  for `s ≥ 1`).
* **`g1xb_ker`**: `D x + W e = 0` only for `e = 0` and `x` constant; **`g1xb_onto`**: `D x + W e` is
  onto on every level.
* **`g1xbGlobal : G1xGlobal J δ h0 hmono (g1xbNode …) E`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. `j` in the disc charts, and the kernel of `D` -/

section Kernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- In each disc chart of `sphereNode`, `j ∂_s = ±∂_t`. -/
theorem g1xb_jDiscConst : NTJDiscConst sphereNode := fun z ε => jMat_disc_const z ε

/-- A point of `S²` other than `±e₂` is off the nodal points. -/
lemma g1xb_offNode {y : S2} (h : y ≠ pt 2) (h' : y ≠ -pt 2) :
    ∀ p ∈ sphereNode.nodes, y ∉ p := fun p hp hy => by
  rw [show p = s(pt 2, -pt 2) from hp] at hy
  rcases Sym2.mem_iff.1 hy with h1 | h1
  exacts [h h1, h' h1]

/-- **A continuous section on `sphereNode`, holomorphic off the nodal points, is constant.** -/
theorem g1xb_holoConst : NTHoloConst E sphereNode := fun _ hc J₀ hJ hmd hh _ y y' =>
  (ntEq_of_holo_off_signPts hc J₀ hJ (fun z h h' => hmd z (g1xb_offNode h h'))
    (fun z h h' => hh z (g1xb_offNode h h')) y).trans
  (ntEq_of_holo_off_signPts hc J₀ hJ (fun z h h' => hmd z (g1xb_offNode h h'))
    (fun z h h' => hh z (g1xb_offNode h h')) y').symm

variable {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}

/-- **The kernel of `D` on level `0` is the constants**, on `sphereNode`. -/
theorem g1xb_kerConst (J : AlmostComplexStructure E Q) (hS : g1xbStd A) (G : GlueDataN A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    NTKerConst J g1xb_chartsOnto G δ h0 hmono := fun _ hv h =>
  (ntLinOpN_eq_zero_iff J g1xb_chartsOnto (g1xb_neckSmooth hS) g1xb_holoConst G hv).1 h

end Kernel

/-! ## 2. The smooth forms -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- A form on `sphereNode` **anti-linear for `(j, J₀)` with smooth coefficients** in both
holomorphic charts of `S²`. -/
def g1xbSmoothForm (J₀ : E →L[ℝ] E) (η : Form E sphereNode) : Prop :=
  IsAntiJ J₀ η ∧ IsSphereSmooth η

/-- Forms smooth along smooth maps project to smooth anti-linear forms
(`SphTree.ntTreeSmoothForm_of_along`). -/
theorem g1xb_smoothForm_of_along (J : AlmostComplexStructure E Q) {q : Q} {G : Form E sphereNode}
    (hG : NTAlongSmooth sphereNode G) : g1xbSmoothForm (J.J q) (projF (J.J q) G) := by
  refine ⟨fun y w => (NodalSurface.mem_antiLinearForms J sphereNode).1 (projF_mem J q G y) w, ?_⟩
  have hl : ∀ (s : ℝ) (hs : s ^ 2 = 1), ContDiff ℝ ∞ (chartCoef s hs (projF (J.J q) G)) := by
    intro s hs
    let τ : ℂ → sphereNode.S := fun z => (holChart s hs).symm z
    have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ τ := contMDiff_holChart_symm s hs
    have hhol : ∀ z, sphereNode.j.J (τ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z (1 : ℂ)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) τ z Complex.I := fun z => by
      have h := (DtauS_I s hs z 1).symm
      rw [mul_one] at h
      exact h
    exact contDiff_projF_along (J.J q) hhol (hG τ hτ)
  exact ⟨hl 1 _, hl (-1) _⟩

variable {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}

/-- **The smooth forms are dense on every level of the fibre** on `sphereNode`. -/
theorem g1xb_formsDenseLv (J : AlmostComplexStructure E Q) (hS : g1xbStd A) (hF : g1xbFar A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    NTFormsDenseLv A δ h0 hmono J (g1xbSmoothForm (J.J q)) :=
  ntFormsDenseLv_of_charts g1xb_chartsOnto J δ h0 hmono (g1xb_charts hS hF)
    (g1xb_polar_offNode hF) fun _ hG => g1xb_smoothForm_of_along J hG

end Forms

/-! ## 3. The cut-off -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cut-off** `β = θ(y₂ + 1/2)`, `θ` the smooth transition. -/
def g1xbBeta (y : S2) : ℝ := Real.smoothTransition ((y : E3) 2 + 1 / 2)

lemma g1xb_beta_nonneg (y : S2) : 0 ≤ g1xbBeta y := Real.smoothTransition.nonneg _

lemma g1xb_beta_le_one (y : S2) : g1xbBeta y ≤ 1 := Real.smoothTransition.le_one _

lemma g1xb_beta_one {y : S2} (h : 1 / 2 ≤ (y : E3) 2) : g1xbBeta y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma g1xb_beta_zero {y : S2} (h : (y : E3) 2 ≤ -(1 / 2)) : g1xbBeta y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma g1xb_beta_pt2 : g1xbBeta (pt 2) = 1 := g1xb_beta_one (by simp [pt]; norm_num)

lemma g1xb_beta_neg_pt2 : g1xbBeta (-pt 2) = 0 := g1xb_beta_zero (by simp [pt]; norm_num)

/-- The section `β e`. -/
def g1xbBe (e : E) (y : S2) : E := g1xbBeta y • e

lemma g1xb_be_smooth (e : E) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (g1xbBe e) := by
  have hL : ContDiff ℝ ∞ fun w : E3 => Real.smoothTransition (w 2 + 1 / 2) • e :=
    (Real.smoothTransition.contDiff.comp
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.add contDiff_const)).smul
        contDiff_const
  exact hL.contMDiff.comp contMDiff_coe_sphere

lemma g1xb_continuous_coe2 : Continuous fun y : S2 => (y : E3) 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val

/-- `β e` is locally constant where `|y₂| > 1/2`, so its form vanishes there. -/
lemma g1xb_dbar_be (J₀ : E →L[ℝ] E) (e : E) {y : S2} (h : 1 / 2 < |(y : E3) 2|) :
    projF (X := sphereNode) J₀ (dForm (X := sphereNode) (g1xbBe e)) y = 0 := by
  have hd : dForm (X := sphereNode) (g1xbBe e) y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (g1xbBe e) y = 0
    have hev : ∃ c : E, g1xbBe e =ᶠ[𝓝 y] fun _ => c := by
      rcases lt_abs.1 h with h1 | h1
      · refine ⟨(1 : ℝ) • e, ?_⟩
        filter_upwards [(isOpen_lt continuous_const g1xb_continuous_coe2).mem_nhds h1] with z hz
        rw [g1xbBe, g1xb_beta_one (le_of_lt hz)]
      · refine ⟨(0 : ℝ) • e, ?_⟩
        filter_upwards [(isOpen_lt g1xb_continuous_coe2 continuous_const).mem_nhds
          (show (y : E3) 2 < -(1 / 2) by linarith)] with z hz
        rw [g1xbBe, g1xb_beta_zero (le_of_lt hz)]
    obtain ⟨c, hc⟩ := hev
    rw [hc.mfderiv_eq]
    exact mfderiv_const
  exact (congrArg (fun F : E2 →L[ℝ] E => (1 / 2 : ℝ) •
    (F + J₀.comp (F.comp (sphereNode.j.J y)))) hd).trans (by simp)

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {q : Q}
  {A : SectionAtlas (E := E) sphereNode (fun _ => q)}

/-- **The part `s ≥ 1` of every neck lies in `|y₂| > 1/2`**: `|σ_s(y)|² = (1 + s y₂)/(1 - s y₂)`
is `e^{-4πs} < 1/3` there. -/
lemma g1xb_height (hS : g1xbStd A) (hF : g1xbFar A) (j : Fin A.nn) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    1 / 2 < |((show S2 from sphereNode.polar (A.hol j) p) : E3) 2| := by
  obtain ⟨⟨s, hs, hj⟩, -⟩ := hS j
  have ht : expPolar p ∈ (A.hol j).target := by rw [hF.target j]; trivial
  have hyj : sphereNode.polar (A.hol j) p ∈ (A.hol j).source := sphereNode.polar_mem_source ht
  have hval : A.hol j (sphereNode.polar (A.hol j) p) = expPolar p := by
    rw [NodalSurface.polar_eq, (A.hol j).right_inv ht]
  set y : S2 := sphereNode.polar (A.hol j) p with hy
  rw [hj] at hyj hval
  have h1 : s * (y : E3) 2 ≠ 1 := hyj
  have hn := gwIsoKD_normSq_stereo s hs y h1
  have hv : ‖stereoC s y‖ = Real.exp (-2 * Real.pi * p.1) :=
    (congrArg norm hval).trans (norm_expPolar p)
  have hN : Complex.normSq (stereoC s y) < 1 / 3 := by
    rw [Complex.normSq_eq_norm_sq, hv]
    have hpi := Real.pi_gt_three
    have h2 : Real.exp (-2 * Real.pi * p.1) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have := Real.add_one_lt_exp (x := 1) one_ne_zero
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h4 := Real.exp_pos (-2 * Real.pi * p.1)
    nlinarith
  have hS2 := S2_sq y
  have hle : s * (y : E3) 2 ≤ 1 := by
    nlinarith [sq_nonneg (s - (y : E3) 2), sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
  have hpos : 0 < 1 - s * (y : E3) 2 := sub_pos.2 (lt_of_le_of_ne hle h1)
  rw [hn, div_lt_iff₀ hpos] at hN
  have h5 : s * (y : E3) 2 < -(1 / 2) := by linarith
  have h6 : |s| = 1 := by
    have := sq_abs s
    rw [hs] at this
    nlinarith [abs_nonneg s]
  have h7 : |(y : E3) 2| = |s * (y : E3) 2| := by rw [abs_mul, h6, one_mul]
  rw [h7, lt_abs]
  right
  linarith

end Cut

/-! ## 4. The blocks of a smooth section -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) sphereNode (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hS : g1xbStd A) (hδ : ∀ n, δ n < 2 * Real.pi)

variable (h0 hmono) in
/-- **The blocks on level `M` of a smooth section** `ξ : S² → E`; matching values at `±e₂` are not
assumed. -/
def g1xbSb {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (M : ℕ) :
    (blocks A δ h0 hmono) M :=
  ntSmoothBlocksL (X := sphereNode) g1xb_chartsOnto hξ (g1xb_neckSymmSmooth hS) δ h0 hmono M (hδ M)

lemma g1xb_toBase_sb {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (M : ℕ) :
    (blocks A δ h0 hmono).toBase M (g1xbSb h0 hmono hS hδ hξ M) =
      g1xbSb h0 hmono hS hδ hξ 0 :=
  ntToBase_smoothBlocksL (X := sphereNode) _ hξ _ δ h0 hmono M (hδ M) (hδ 0)

lemma g1xb_isRep_sb {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) :
    IsRep (X := sphereNode) ξ (g1xbSb (A := A) h0 hmono hS hδ hξ 0) :=
  ntIsRep_smoothBlocksL (X := sphereNode) _ hξ _ δ h0 hmono (hδ 0)

lemma g1xb_sb_mem {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)
    (hm : IsMatchingSection sphereNode ξ) :
    g1xbSb (A := A) h0 hmono hS hδ hξ 0 ∈ sectionSpace A δ h0 hmono :=
  ntSmoothBlocksL_mem_sectionSpace (X := sphereNode) _ hξ _ δ h0 hmono hm (hδ 0)

/-- The blocks are additive in the section. -/
lemma g1xb_sb_add {ξ ξ' ζ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)
    (hξ' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ') (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ζ)
    (h : ζ = ξ + ξ') (M : ℕ) :
    g1xbSb (A := A) h0 hmono hS hδ hζ M =
      g1xbSb h0 hmono hS hδ hξ M + g1xbSb h0 hmono hS hδ hξ' M := by
  apply (blocks A δ h0 hmono).toBase_injective M
  rw [map_add, g1xb_toBase_sb, g1xb_toBase_sb, g1xb_toBase_sb]
  subst h
  exact IsRep.unique' (g1xb_isRep_sb hS hδ hζ)
    ((g1xb_isRep_sb hS hδ hξ).add (g1xb_isRep_sb hS hδ hξ'))

/-- The blocks are homogeneous in the section. -/
lemma g1xb_sb_smul {ξ ζ : S2 → E} (c : ℝ) (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)
    (hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ζ) (h : ζ = c • ξ) (M : ℕ) :
    g1xbSb (A := A) h0 hmono hS hδ hζ M = c • g1xbSb h0 hmono hS hδ hξ M := by
  apply (blocks A δ h0 hmono).toBase_injective M
  rw [map_smul, g1xb_toBase_sb, g1xb_toBase_sb]
  subst h
  exact IsRep.unique' (g1xb_isRep_sb hS hδ hζ) ((g1xb_isRep_sb hS hδ hξ).smul c)

variable (J : AlmostComplexStructure E Q) (G : GlueDataN A)

/-- **`D` of the blocks of a smooth section** represents its form `½ (dξ + J(q) dξ j)`. -/
lemma g1xb_isFormRep_sb {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (M : ℕ) :
    IsFormRep (projF (X := sphereNode) (J.J q) (dForm (X := sphereNode) ξ))
      ((fibreBlocks A δ h0 hmono).toBase M (linOpNL g1xb_chartsOnto G δ h0 hmono M (J.J q)
        (g1xbSb h0 hmono hS hδ hξ M))) := by
  rw [toBase_linOpNL, g1xb_toBase_sb]
  exact isFormRep_linOpN g1xb_chartsOnto (g1xb_neckSmooth hS) G
    (isContSection_of_const (fun _ => rfl) hξ.continuous) (g1xb_isRep_sb hS hδ hξ) (J.J q)

lemma g1xb_linOpNL_sb_mem {ξ : S2 → E} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (M : ℕ) :
    linOpNL g1xb_chartsOnto G δ h0 hmono M (J.J q) (g1xbSb h0 hmono hS hδ hξ M) ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M := by
  rw [ScBanach.mem_levelSub]
  exact formsSub_le J A δ h0 hmono
    ⟨_, fun x _ => projF_mem J q _ x, g1xb_isFormRep_sb hS hδ J G hξ M⟩

/-! ## 5. The forms `W e` -/

variable (h0 hmono) in
/-- **The forms `W e = D(β e)`**, `e ∈ E`, on level `n` of the fibre: the representatives of
`½ (dβ + J(q) dβ j) e`, although `β e` does not have matching values at `±e₂`. -/
def g1xbW (n : ℕ) : E →ₗ[ℝ] (fibreScale J A δ h0 hmono) n where
  toFun e := ⟨linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q)
    (g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) n), g1xb_linOpNL_sb_mem hS hδ J G _ n⟩
  map_add' e e' := Subtype.ext (by
    have h := g1xb_sb_add (A := A) (h0 := h0) (hmono := hmono) hS hδ (g1xb_be_smooth e)
      (g1xb_be_smooth e') (g1xb_be_smooth (e + e')) (funext fun y => smul_add _ _ _) n
    change linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q) _ =
      linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q) _ +
        linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q) _
    rw [h, map_add])
  map_smul' c e := Subtype.ext (by
    have h := g1xb_sb_smul (A := A) (h0 := h0) (hmono := hmono) hS hδ c (g1xb_be_smooth e)
      (g1xb_be_smooth (c • e)) (funext fun y => smul_comm _ _ _) n
    change linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q) _ =
      c • linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q) _
    rw [h, map_smul])

lemma g1xbW_val (n : ℕ) (e : E) : (g1xbW h0 hmono hS hδ J G n e).1 =
    linOpNL g1xb_chartsOnto G δ h0 hmono n (J.J q)
      (g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) n) := rfl

/-- A form vanishing at the point `σ_j(p)` has neck representative `0` at `p`. -/
lemma g1xb_formNeckRep_zero {m : ℕ} {X : NodalSurface m} {q : Q}
    {A : SectionAtlas (E := E) X (fun _ => q)} {j : Fin A.nn} {k : Fin (Module.finrank ℝ E)}
    {ξ : Form E X} {p : ℝ × ℝ} (h : ξ (X.polar (A.hol j) p) = 0) : formNeckRep A j k ξ p = 0 := by
  have hv : X.formInPolar (fun _ => q) ξ (A.hol j) (A.node j) p = 0 :=
    (congrArg (fun L : E2 →L[ℝ] E => tangentCoordChange 𝓘(ℝ, E) q q q
      (L (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar (A.hol j)) p (1, 0)))) h).trans (map_zero _)
  rw [formNeckRep, hv, map_zero, mul_zero]

/-- The forms `W e` on level `n + 1` lie over those on level `n`: `W e` is a smooth point. -/
theorem g1xbW_incl (n : ℕ) (e : E) :
    (fibreScale J A δ h0 hmono).incl n (g1xbW h0 hmono hS hδ J G (n + 1) e) =
      g1xbW h0 hmono hS hδ J G n e := by
  apply Subtype.ext
  apply (fibreBlocks A δ h0 hmono).toBase_injective n
  exact (g1xb_isFormRep_sb hS hδ J G (g1xb_be_smooth e) (n + 1)).unique
    (g1xb_isFormRep_sb hS hδ J G (g1xb_be_smooth e) n)

/-- **The neck blocks of `W e` vanish for `s ≥ 1`**, in every neck. -/
theorem g1xbW_neck (hF : g1xbFar A) (e : E) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    ∀ᵐ p ∂cyl, 1 ≤ p.1 →
      (H.val ((g1xbW h0 hmono hS hδ J G 0 e).1.2 (j, k)) : ℝ × ℝ → ℝ) p = 0 := by
  have h := (g1xb_isFormRep_sb (h0 := h0) (hmono := hmono) hS hδ J G (g1xb_be_smooth e) 0).2 j k
  filter_upwards [h] with p hp h1
  refine hp.trans ?_
  have hz := g1xb_dbar_be (J.J q) e (g1xb_height hS hF j h1)
  have hz' : projF (X := sphereNode) (J.J q) (dForm (X := sphereNode) (g1xbBe e))
      (sphereNode.polar (A.hol j) p) = 0 := hz
  exact g1xb_formNeckRep_zero hz'

/-! ## 6. Kernel and range of `D⁺` -/

/-- **The kernel of `D⁺`**: `D x + W e = 0` only for `e = 0`.  If `x` represents `η`, then `η + β e`
is holomorphic off `±e₂` and continuous on `S²`, hence constant, and the matching of `η` at `±e₂`
gives `e = 0`. -/
theorem g1xb_ker_zero (x : (sectionScale A δ h0 hmono) 0) (e : E)
    (h : ntCrLv J g1xb_chartsOnto (g1xb_neckSmooth hS) G δ h0 hmono 0 x +
      g1xbW h0 hmono hS hδ J G 0 e = 0) : e = 0 := by
  obtain ⟨η, hc, hm, hr⟩ :=
    (sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono).le x.2
  have hηc : Continuous η := continuous_of_isContSection (fun _ => rfl) hc
  obtain ⟨b, hb⟩ : ∃ b : Section E sphereNode, b = g1xbBe e := ⟨_, rfl⟩
  have hbc : Continuous b := hb ▸ (g1xb_be_smooth e).continuous
  have hbr : IsRep (X := sphereNode) b (g1xbSb (A := A) h0 hmono hS hδ (g1xb_be_smooth e) 0) :=
    hb ▸ g1xb_isRep_sb hS hδ (g1xb_be_smooth e)
  have hc' : IsContSection (fun _ : sphereNode.S => q) (η + b) :=
    isContSection_of_const (fun _ => rfl) (hηc.add hbc)
  have hr' : IsRep (X := sphereNode) (η + b)
      (x.1 + g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) 0) :=
    hr.add hbr
  have hD := isFormRep_linOpN g1xb_chartsOnto (g1xb_neckSmooth hS) G hc' hr' (J.J q)
  have hz : linOpN g1xb_chartsOnto G δ h0 hmono (J.J q)
      (x.1 + g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) 0) = 0 := by
    have h1 := congrArg Subtype.val h
    have h2 : linOpNL g1xb_chartsOnto G δ h0 hmono 0 (J.J q)
        (x.1 + g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) 0) = 0 := by
      rw [map_add]; exact h1
    exact (toBase_linOpNL g1xb_chartsOnto G δ h0 hmono 0 (J.J q) _).symm.trans h2
  rw [hz] at hD
  have H := fun y hy =>
    holo_off_of_isFormRep_zero J g1xb_chartsOnto (g1xb_neckSmooth hS) hc' hr' hD y hy
  have hconst := ntEq_of_holo_off_signPts (hηc.add hbc) (J.J q) (J.J_J q)
    (fun y h1 h2 => (H y (g1xb_offNode h1 h2)).1)
    (fun y h1 h2 => (H y (g1xb_offNode h1 h2)).2) (-pt 2)
  have hmat : η (pt 2) = η (-pt 2) := hm _ _ rfl
  have e1 : (η + b) (-pt 2) = η (-pt 2) := by
    change η (-pt 2) + b (-pt 2) = _
    rw [hb, g1xbBe, g1xb_beta_neg_pt2, zero_smul, add_zero]
  have e2 : (η + b) (pt 2) = η (pt 2) + e := by
    change η (pt 2) + b (pt 2) = _
    rw [hb, g1xbBe, g1xb_beta_pt2, one_smul]
  have h3 : η (-pt 2) = η (pt 2) + e := e1.symm.trans (hconst.trans e2)
  rw [← hmat] at h3
  exact left_eq_add.1 h3

/-- **The kernel of `D⁺` is the constants**, with `e = 0`. -/
theorem g1xb_ker (x : (sectionScale A δ h0 hmono) 0) (e : E)
    (h : ntCrLv J g1xb_chartsOnto (g1xb_neckSmooth hS) G δ h0 hmono 0 x +
      g1xbW h0 hmono hS hδ J G 0 e = 0) : e = 0 ∧ ∃ c : E, x = ntCstLv δ h0 hmono 0 c := by
  have he := g1xb_ker_zero hS hδ J G x e h
  refine ⟨he, ntCrLv_ker_cstLv (g1xb_neckSmooth hS) (g1xb_kerConst J hS G δ h0 hmono) 0 x ?_⟩
  rwa [he, map_zero, add_zero] at h

/-- **Every smooth form is `D x + W e`**: `η = ∂̄ξ` with `ξ` smooth on `S²`
(`exists_sphere_solution`), `e = ξ(e₂) - ξ(-e₂)`, and `x` the blocks of `ξ - β e`, which has
matching values at `±e₂`. -/
theorem g1xb_solve {η : Form E sphereNode} (hη : g1xbSmoothForm (J.J q) η) (M : ℕ)
    (z : (fibreBlocks A δ h0 hmono) M)
    (hz : IsFormRep η ((fibreBlocks A δ h0 hmono).toBase M z)) :
    ∃ x e, (ntCrLv J g1xb_chartsOnto (g1xb_neckSmooth hS) G δ h0 hmono M x +
      g1xbW h0 hmono hS hδ J G M e).1 = z := by
  obtain ⟨ξ, hξ, hsol⟩ := exists_sphere_solution (acs_sq J q) hη.1 hη.2
  set e : E := ξ (pt 2) - ξ (-pt 2) with he
  have hζ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ fun y => ξ y - g1xbBe e y := hξ.sub (g1xb_be_smooth e)
  have key : ξ (pt 2) - g1xbBe e (pt 2) = ξ (-pt 2) - g1xbBe e (-pt 2) := by
    simp only [g1xbBe, g1xb_beta_pt2, g1xb_beta_neg_pt2, one_smul, zero_smul, sub_zero, he,
      sub_sub_cancel]
  have hm : IsMatchingSection sphereNode fun y => ξ y - g1xbBe e y := fun x y hxy => by
    rcases Sym2.eq_iff.1 (show s(x, y) = s(pt 2, -pt 2) from hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key, key.symm]
  have hmem : g1xbSb (A := A) h0 hmono hS hδ hζ M ∈
      (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) M := by
    rw [ScBanach.mem_levelSub, g1xb_toBase_sb]
    exact g1xb_sb_mem hS hδ hζ hm
  refine ⟨⟨_, hmem⟩, e, ?_⟩
  change linOpNL g1xb_chartsOnto G δ h0 hmono M (J.J q) (g1xbSb h0 hmono hS hδ hζ M) +
    linOpNL g1xb_chartsOnto G δ h0 hmono M (J.J q)
      (g1xbSb h0 hmono hS hδ (g1xb_be_smooth e) M) = z
  rw [← map_add, ← g1xb_sb_add hS hδ hζ (g1xb_be_smooth e) hξ
    (funext fun y => (sub_add_cancel _ _).symm) M]
  apply (fibreBlocks A δ h0 hmono).toBase_injective M
  have h1 := g1xb_isFormRep_sb (h0 := h0) (hmono := hmono) hS hδ J G hξ M
  have h2 : projF (X := sphereNode) (J.J q) (dForm (X := sphereNode) ξ) = η := funext hsol
  rw [h2] at h1
  exact h1.unique hz

/-- **`D⁺ : (x, e) ↦ D x + W e` is onto on every level.** -/
theorem g1xb_onto (hF : g1xbFar A) (hδ0 : 0 < δ 0) (n : ℕ)
    (y : (fibreScale J A δ h0 hmono) n) :
    ∃ x e, ntCrLv J g1xb_chartsOnto (g1xb_neckSmooth hS) G δ h0 hmono n x +
      g1xbW h0 hmono hS hδ J G n e = y :=
  g1xb_onto_of (g1xb_neckSmooth hS) g1xb_jDiscConst (g1xb_kerConst J hS G δ h0 hmono) hδ0 hδ
    (g1xbW h0 hmono hS hδ J G) (g1xb_formsDenseLv J hS hF δ h0 hmono)
    (fun _ hη M z hz => g1xb_solve hS hδ J G hη M z hz) n y

/-! ## 7. `G1xGlobal` -/

variable (δ h0 hmono) in
/-- **The inputs on `D` with a cokernel hold at the self-node**, with `V = E`: for every manifold
`Q` with an almost complex structure `J`, every `q ∈ Q`, every atlas along `u ≡ q` with the
stereographic neck charts and `g1xbFar`, all gluing data `G` and all weights
`0 < δ₀ < δ₁ < ⋯ < 2π`. -/
def g1xbGlobal (hF : g1xbFar A) (hδ0 : 0 < δ 0) :
    G1xGlobal J δ h0 hmono (g1xbNode J δ h0 hmono G hS hF hδ0 hδ) E where
  W := g1xbW h0 hmono hS hδ J G
  W_incl := g1xbW_incl hS hδ J G
  W_neck_x e k := by
    filter_upwards [g1xbW_neck (h0 := h0) (hmono := hmono) hS hδ J G hF e (g1xbJx A) k] with p hp h
    refine hp ?_
    have h' : A.s0 (g1xbJx A) + 2 ≤ p.1 := h
    rw [(hS _).2] at h'
    linarith
  W_neck_y e k := by
    filter_upwards [g1xbW_neck (h0 := h0) (hmono := hmono) hS hδ J G hF e (g1xbJy A) k] with p hp h
    refine hp ?_
    have h' : A.s0 (g1xbJy A) + 2 ≤ p.1 := h
    rw [(hS _).2] at h'
    linarith
  onto := g1xb_onto hS hδ J G hF hδ0
  ker := g1xb_ker hS hδ J G

end Blocks

end GWMemoir
