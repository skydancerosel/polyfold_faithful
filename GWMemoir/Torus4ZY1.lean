import GWMemoir.Torus4ZX4

/-!
# The hat gluing of single forms on `12 | 34`, I: `(1 - π̂_a)` on forms, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, `⊖̂_a` and the projection `π̂_a`, Theorem 2.50, pp. 49–52).

On forms the hat gluing and the hat anti-gluing are pointwise: read on the first sphere, with
`P = ν₁`, `Q = I_a^* ν₂` and `b = b_a`, `⊕̂_a ν = bP + (1 - b)Q` (read on `S²` through
`M_{c(a)}⁻¹`, `zwHat`) and `⊖̂_a ν = (b - 1)P + bQ`.  The projection `1 - π̂_a` onto
`ker ⊕̂_a` along `ker ⊖̂_a` is then pointwise too (`zyTheta`):

  `(1 - π̂_a) ν = (hatG₁(b) P + hatG₂(b) Q, I_a^*(hatG₃(b) P + hatG₄(b) Q))`,

with the entries `hatGᵢ` of `glTheta` (`GWMemoir.GlueFilledOps`).

* `zyMk a ω₁ ω₂`: the form with side `ω₁` on the first sphere and `I_a^* ω₂` on the second;
  `zwHat_zyMk`: its hat gluing is `(M_{c(a)}⁻¹)^*(b ω₁ + (1 - b) ω₂)`;
* **`zwHat_zyTheta`**: `⊕̂_a (1 - π̂_a) ν = 0`;
* `zyPS`, `zyDS`: the polar coordinates `σ(s, t)` of the necks and `∂_s σ`;
  `zyI_PS`, `zyDI_PS`: `I_a σ(s, t) = σ(R + 2 - s, ϑ - t)` and `dI_a ∂_s σ = -∂_s σ`;
* `zyTheta_read_inl`, `zyTheta_read_inr`: `(1 - π̂_a) ν` read along `∂_s σ` on the two necks;
* **`zyTheta_isAntiOff`**: `(1 - π̂_a) ν` is anti-linear off the nodes when `ν` is;
* **`zyTheta_disc`**: `(1 - π̂_a) ν` vanishes on the closed discs of an atlas with the standard
  neck charts, for `R/2 ≥ σ + 3` (through `t4m5_van_disc`, applied to the section
  `((b - 1) e₀, b(I_a ·) e₀)` whose glued map vanishes).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold GWMemoir.Neck
open Neck (isCutoff_stdCutoff hatG1 hatG2 hatG3 hatG4)

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- The form on the two spheres with side `ω₁` on the first sphere and `I_a^* ω₂` on the
second. -/
def zyMk (a : ℂ) (ω₁ ω₂ : Form E sphere3) : Form E twoSpheres :=
  fun x => Sum.elim ω₁ (zwPull (t4kI a) ω₂) x

lemma zwSide_inl_zyMk (ω₁ ω₂ : Form E sphere3) : zwSide Sum.inl (zyMk a ω₁ ω₂) = ω₁ := rfl

lemma zwSide_inr_zyMk (ω₁ ω₂ : Form E sphere3) :
    zwSide Sum.inr (zyMk a ω₁ ω₂) = zwPull (t4kI a) ω₂ := rfl

lemma zwPull_refl (ξ : Form E sphere3) :
    zwPull (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) ξ = ξ := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ : S2 → S2) (y : S2) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [Diffeomorph.coe_refl]; exact mfderiv_id
  change ξ y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ : S2 → S2) (y : S2) v) = ξ y v
  rw [e]
  rfl

/-- `I_a^* I_a^* = id`. -/
lemma zwPull_I_I (ha : a ∈ t4kΛ) (ξ : Form E sphere3) :
    zwPull (t4kI a) (zwPull (t4kI a) ξ) = ξ := by
  rw [← zwPull_trans]
  have e : (t4kI a).trans (t4kI a) = Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ :=
    Diffeomorph.ext fun y => t4kI_invol ha y
  rw [e, zwPull_refl]

/-- `b_a = b_{R(a)} ∘ χ`. -/
abbrev zyB (a : ℂ) : S2 → ℝ := t4kG (glLength a)

/-- **The hat gluing of `zyMk`**: `(M_{c(a)}⁻¹)^* (b_a ω₁ + (1 - b_a) ω₂)`. -/
lemma zwHat_zyMk (ha : a ∈ t4kΛ) (ω₁ ω₂ : Form E sphere3) :
    zwHat a (zyMk a ω₁ ω₂) =
      zwPull (t4kM a).symm (zwM (zyB a) ω₁ + zwM (fun z => 1 - zyB a z) ω₂) := by
  rw [zwHat, zwSide_inl_zyMk, zwSide_inr_zyMk, zwPull_I_I ha]

lemma zwPull_zero (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) :
    zwPull N (0 : Form E sphere3) = 0 := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rfl

/-- The side `ν₁`. -/
abbrev zyP (ν : Form E twoSpheres) : Form E sphere3 := zwSide Sum.inl ν

/-- The side `ν₂` read on the first sphere, `I_a^* ν₂`. -/
abbrev zyQ (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwPull (t4kI a) (zwSide Sum.inr ν)

/-- The `+` component of `(1 - π̂_a) ν` on the first sphere. -/
def zyTh1 (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwM (fun z => hatG1 (zyB a z)) (zyP ν) + zwM (fun z => hatG2 (zyB a z)) (zyQ a ν)

/-- The `-` component of `(1 - π̂_a) ν`, read on the first sphere. -/
def zyTh2 (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwM (fun z => hatG3 (zyB a z)) (zyP ν) + zwM (fun z => hatG4 (zyB a z)) (zyQ a ν)

/-- **`(1 - π̂_a) ν`** for a form `ν` on the two spheres. -/
def zyTheta (a : ℂ) (ν : Form E twoSpheres) : Form E twoSpheres :=
  zyMk a (zyTh1 a ν) (zyTh2 a ν)

/-- **`⊕̂_a (1 - π̂_a) = 0`** on forms. -/
theorem zwHat_zyTheta (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) : zwHat a (zyTheta a ν) = 0 := by
  rw [zyTheta, zwHat_zyMk ha]
  have h0 : zwM (zyB a) (zyTh1 a ν) + zwM (fun z => 1 - zyB a z) (zyTh2 a ν) = 0 := by
    funext y
    obtain ⟨⟨e1, e2⟩, -⟩ := hatG_glue (zyB a y)
    change zyB a y • (hatG1 (zyB a y) • zyP ν y + hatG2 (zyB a y) • zyQ a ν y) +
      (1 - zyB a y) • (hatG3 (zyB a y) • zyP ν y + hatG4 (zyB a y) • zyQ a ν y) = 0
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc _ = (zyB a y * hatG1 (zyB a y) + (1 - zyB a y) * hatG3 (zyB a y)) • zyP ν y +
          (zyB a y * hatG2 (zyB a y) + (1 - zyB a y) * hatG4 (zyB a y)) • zyQ a ν y := by
          rw [add_smul, add_smul]; abel
      _ = 0 := by rw [e1, e2, zero_smul, zero_smul, add_zero]
  rw [h0, zwPull_zero]

lemma zwPull_sub' (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ η : Form E sphere3) :
    zwPull N (ξ - η) = zwPull N ξ - zwPull N η := zwPull_sub N ξ η

end Pair

/-! ## 2. The polar coordinates of the necks -/

section Polar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- The polar coordinates `σ(s, t) = χ⁻¹(e^{-2π(s + it)})` on `S²`. -/
def zyPS (p : ℝ × ℝ) : S2 := nodeU_chart.symm (expPolar p)

/-- `∂_s σ(s, t)`. -/
def zyDS (p : ℝ × ℝ) : E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p (1, 0)

lemma zyPS_chi (p : ℝ × ℝ) : nodeU_chart (zyPS p) = expPolar p := nodeSa_chi_chi_symm _

lemma zyPS_ne_neg (p : ℝ × ℝ) : zyPS p ≠ -pt 2 :=
  (nodeSa_mem_chi_source_iff _).1 (nodeU_chart.map_target (mem_univ _))

lemma zyPS_ne_pt2 (p : ℝ × ℝ) : zyPS p ≠ pt 2 := fun h =>
  expPolar_ne_zero p (by rw [← zyPS_chi, h]; exact t4kkH_pt2)

lemma zy_mdiff_PS (p : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) nodeU_chart.symm (expPolar p) :=
    mdifferentiable_holChart_symm (-1) _ _
  have hc : ContDiff ℝ ∞ expPolar := by simpa using contDiff_expPolar_sh 0 0
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p :=
    (hc.differentiable (by simp) p).mdifferentiableAt
  exact h1.comp p h2

/-- `I_a σ(s, t) = σ(R + 2 - s, ϑ - t)`. -/
lemma zyI_PS (ha : a ∈ t4kΛ) (p : ℝ × ℝ) :
    t4kI a (zyPS p) = zyPS (glLength a + 2 - p.1, glTwist a - p.2) := by
  rw [t4kI_of ha (zyPS_ne_neg p) (by rw [zyPS_chi]; exact expPolar_ne_zero p), zyPS_chi,
    t4m_c_div]
  rfl

/-- `dI_a(∂_s σ(s, t)) = -∂_s σ(R + 2 - s, ϑ - t)`. -/
lemma zyDI_PS (ha : a ∈ t4kΛ) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p) (zyDS p) =
      -zyDS (glLength a + 2 - p.1, glTwist a - p.2) := by
  set c : ℝ × ℝ := (glLength a + 2, glTwist a)
  set g : ℝ × ℝ → ℝ × ℝ := fun q => c - q with hg
  have hgp : g p = (glLength a + 2 - p.1, glTwist a - p.2) := rfl
  have hfun : (t4kI a : S2 → S2) ∘ zyPS = zyPS ∘ g := funext fun q => zyI_PS ha q
  have hI : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p) :=
    (t4kI a).contMDiff.mdifferentiableAt (by simp)
  have e1 := mfderiv_comp p hI (zy_mdiff_PS p)
  have hgd : HasFDerivAt g (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_id p).const_sub c
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p :=
    hgd.differentiableAt.mdifferentiableAt
  have e2 := mfderiv_comp p (zy_mdiff_PS (g p)) hgm
  rw [hfun] at e1
  have e3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p = -(ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    rw [mfderiv_eq_fderiv]; exact hgd.fderiv
  have e4 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS (g p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p) := e1.symm.trans e2
  have e5 := congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) e4
  have e6 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) = -(1, 0) := by
    rw [e3]; rfl
  have e7 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p) : E2 →L[ℝ] E2) (zyDS p) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS (g p) : ℝ × ℝ →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) := e5
  rw [e7, e6]
  exact (ContinuousLinearMap.map_neg
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS (g p) : ℝ × ℝ →L[ℝ] E2) (1, 0)).trans (by rw [hgp]; rfl)

/-- `b_a(σ(s + 1, t)) = β_a(s)`. -/
lemma zyB_PS (a : ℂ) (s t : ℝ) : zyB a (zyPS (s + 1, t)) = βa stdCutoff (glLength a) s := by
  rw [zyB, t4kG_of (zyPS_ne_neg _), zyPS_chi, t4m_b_exp]
  exact isCutoff_stdCutoff

lemma zy_polar_inl (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (Sum.inl (pt 2))) p = Sum.inl (zyPS p) := rfl

lemma zy_polar_inr (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (Sum.inr (pt 2))) p = Sum.inr (zyPS p) := rfl

lemma zy_mfderiv_polar_inl (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (nodeChart (Sum.inl (pt 2)))) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p := by
  have e : twoSpheres.polar (nodeChart (Sum.inl (pt 2))) = (@Sum.inl S2 S2) ∘ zyPS := rfl
  have hinl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inl S2 S2) (zyPS p) :=
    ((ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _)
  have h := mfderiv_comp p hinl (zy_mdiff_PS p)
  rw [e]
  erw [h, mfderiv_sumInl (p := Sum.inl (zyPS p))]
  rfl

lemma zy_mfderiv_polar_inr (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (nodeChart (Sum.inr (pt 2)))) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p := by
  have e : twoSpheres.polar (nodeChart (Sum.inr (pt 2))) = (@Sum.inr S2 S2) ∘ zyPS := rfl
  have hinr : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inr S2 S2) (zyPS p) :=
    ((ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable
      (by simp) _)
  have h := mfderiv_comp p hinr (zy_mdiff_PS p)
  rw [e]
  erw [h, mfderiv_sumInr]
  rfl

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']

lemma zy_formInPolar_inl (c0 : Q') (ν : Form E twoSpheres) (p : ℝ × ℝ) :
    twoSpheres.formInPolar (fun _ => c0) ν (nodeChart (Sum.inl (pt 2))) (Sum.inl (pt 2)) p =
      ν (Sum.inl (zyPS p)) (zyDS p) := by
  unfold NodalSurface.formInPolar
  rw [tcc_const, zy_mfderiv_polar_inl]
  rfl

lemma zy_formInPolar_inr (c0 : Q') (ν : Form E twoSpheres) (p : ℝ × ℝ) :
    twoSpheres.formInPolar (fun _ => c0) ν (nodeChart (Sum.inr (pt 2))) (Sum.inr (pt 2)) p =
      ν (Sum.inr (zyPS p)) (zyDS p) := by
  unfold NodalSurface.formInPolar
  rw [tcc_const, zy_mfderiv_polar_inr]
  rfl

lemma zyTh1_apply (a : ℂ) (ν : Form E twoSpheres) (z : S2) (v : E2) :
    zyTh1 a ν z v = hatG1 (zyB a z) • ν (Sum.inl z) v + hatG2 (zyB a z) • zyQ a ν z v := rfl

lemma zyTh2_apply (a : ℂ) (ν : Form E twoSpheres) (z : S2) (v : E2) :
    zyTh2 a ν z v = hatG3 (zyB a z) • ν (Sum.inl z) v + hatG4 (zyB a z) • zyQ a ν z v := rfl

/-- `I_a^* ν₂` at `σ(p)` along `∂_s`: `-ν₂(σ(R + 2 - s, ϑ - t))(∂_s)`. -/
lemma zyQ_read (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) (p : ℝ × ℝ) :
    zyQ a ν (zyPS p) (zyDS p) =
      -ν (Sum.inr (zyPS (glLength a + 2 - p.1, glTwist a - p.2)))
        (zyDS (glLength a + 2 - p.1, glTwist a - p.2)) := by
  have e1 := zyDI_PS ha p
  have e2 := zyI_PS ha p
  change ν (Sum.inr (t4kI a (zyPS p)))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p) (zyDS p)) = _
  rw [e1, map_neg, e2]

/-- **`(1 - π̂_a) ν` on the first neck**: at `σ(s + 1, t)` along `∂_s`,
`hatG₁(β_a) ν₁ - hatG₂(β_a) ν₂(σ(R + 1 - s, ϑ - t))`. -/
lemma zyTheta_read_inl (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) (s t : ℝ) :
    zyTheta a ν (Sum.inl (zyPS (s + 1, t))) (zyDS (s + 1, t)) =
      hatG1 (βa stdCutoff (glLength a) s) • ν (Sum.inl (zyPS (s + 1, t))) (zyDS (s + 1, t)) -
        hatG2 (βa stdCutoff (glLength a) s) •
          ν (Sum.inr (zyPS (glLength a + 1 - s, glTwist a - t)))
            (zyDS (glLength a + 1 - s, glTwist a - t)) := by
  have hq : ((glLength a + 2 - (s + 1, t).1, glTwist a - (s + 1, t).2) : ℝ × ℝ) =
      (glLength a + 1 - s, glTwist a - t) := by ext <;> simp <;> ring
  change zyTh1 a ν (zyPS (s + 1, t)) (zyDS (s + 1, t)) = _
  rw [zyTh1_apply, zyB_PS, zyQ_read ha, hq, smul_neg, ← sub_eq_add_neg]

/-- **`(1 - π̂_a) ν` on the second neck**: at `σ(s + 1, t)` along `∂_s`,
`-hatG₃(β_a(R - s)) ν₁(σ(R + 1 - s, ϑ - t)) + hatG₄(β_a(R - s)) ν₂`. -/
lemma zyTheta_read_inr (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) (s t : ℝ) :
    zyTheta a ν (Sum.inr (zyPS (s + 1, t))) (zyDS (s + 1, t)) =
      -(hatG3 (βa stdCutoff (glLength a) (glLength a - s)) •
          ν (Sum.inl (zyPS (glLength a + 1 - s, glTwist a - t)))
            (zyDS (glLength a + 1 - s, glTwist a - t))) +
        hatG4 (βa stdCutoff (glLength a) (glLength a - s)) •
          ν (Sum.inr (zyPS (s + 1, t))) (zyDS (s + 1, t)) := by
  have hq : ((glLength a + 2 - (s + 1, t).1, glTwist a - (s + 1, t).2) : ℝ × ℝ) =
      (glLength a - s + 1, glTwist a - t) := by ext <;> simp <;> ring
  have hq' : ((glLength a + 2 - (glLength a - s + 1, glTwist a - t).1,
      glTwist a - (glLength a - s + 1, glTwist a - t).2) : ℝ × ℝ) = (s + 1, t) := by
    ext <;> simp <;> ring
  have hq'' : ((glLength a - s + 1, glTwist a - t) : ℝ × ℝ) =
      (glLength a + 1 - s, glTwist a - t) := by ext <;> simp <;> ring
  have e1 := zyDI_PS ha (s + 1, t)
  have e2 := zyI_PS ha (s + 1, t)
  change zyTh2 a ν (t4kI a (zyPS (s + 1, t)))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS (s + 1, t)) (zyDS (s + 1, t))) = _
  rw [e1, map_neg, e2, hq, zyTh2_apply, zyB_PS, zyQ_read ha, hq', hq'', smul_neg, neg_add,
    neg_neg]

end Polar

/-! ## 3. Anti-linearity, and the closed discs -/

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

lemma zy_hatG2_one : hatG2 1 = 0 := by simp [hatG2, F4]

lemma zy_hatG3_zero : hatG3 0 = 0 := by simp [hatG3, F3]

lemma zyI_neg (ha : a ∈ t4kΛ) : t4kI a (-pt 2) = pt 2 := by
  rw [← t4kI_pt2 ha, t4kI_invol ha]

lemma zy_off_nodes {x : twoSpheres.S} (hx : ∀ p ∈ twoSpheres.nodes, x ∉ p) (y : S2)
    (hxy : x = Sum.inl y ∨ x = Sum.inr y) : y ≠ pt 2 := by
  rintro rfl
  rcases hxy with rfl | rfl
  · exact hx _ rfl (Sym2.mem_mk_left _ _)
  · exact hx _ rfl (Sym2.mem_mk_right _ _)

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  (J : AlmostComplexStructure E Q') (c0 : Q')

lemma zy_anti_side (b : Bool) (z : sphere3.S) (L : E2 →L[ℝ] E) :
    L ∈ twoSpheres.antiLinearForms J c0 (t4kkι b z) ↔ L ∈ sphere3.antiLinearForms J c0 z := by
  cases b <;> exact Iff.rfl

lemma zy_anti_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (sphere3.j.J x) =
      (sphere3.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x))
    {ξ : Form E sphere3} {z : S2} (h : ξ (N z) ∈ sphere3.antiLinearForms J c0 (N z)) :
    zwPull N ξ z ∈ sphere3.antiLinearForms J c0 z := by
  have h' := (NodalSurface.mem_antiLinearForms J sphere3).1 h
  refine (NodalSurface.mem_antiLinearForms J sphere3).2 fun v => ?_
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z (sphere3.j.J z v) =
      sphere3.j.J (N z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z v) :=
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (hhol z)
  change J.J c0 (ξ (N z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z v)) =
    -(ξ (N z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z (sphere3.j.J z v)))
  rw [e]
  exact h' _

lemma zy_anti_Q {ν : Form E twoSpheres}
    (hν : IsAntiOff J twoSpheres (fun _ => c0) ν) {z : S2} (hz : t4kI a z ≠ pt 2) :
    zyQ a ν z ∈ sphere3.antiLinearForms J c0 z := by
  refine zy_anti_pull J c0 (t4kI a) (fun x => zr_t4kN_holo _ _ _ _ a x) ?_
  exact (zy_anti_side J c0 false _ _).1 (hν _ (zx_off_nodes (b := false) hz))

lemma zy_anti_P {ν : Form E twoSpheres} (hν : IsAntiOff J twoSpheres (fun _ => c0) ν) {z : S2}
    (hz : z ≠ pt 2) : zyP ν z ∈ sphere3.antiLinearForms J c0 z :=
  (zy_anti_side J c0 true _ _).1 (hν _ (zx_off_nodes (b := true) hz))

/-- **`(1 - π̂_a) ν` is anti-linear off the nodes.** -/
theorem zyTheta_isAntiOff (ha : a ∈ t4kΛ) {ν : Form E twoSpheres}
    (hν : IsAntiOff J twoSpheres (fun _ => c0) ν) :
    IsAntiOff J twoSpheres (fun _ => c0) (zyTheta a ν) := by
  intro x hx
  rcases x with z | w
  · have hz := zy_off_nodes hx z (Or.inl rfl)
    refine (zy_anti_side J c0 true z _).2 ?_
    change zyTh1 a ν z ∈ _
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (zy_anti_P J c0 hν hz)) ?_
    by_cases hz' : z = -pt 2
    · change hatG2 (zyB a z) • zyQ a ν z ∈ _
      rw [hz', zyB, t4kG_neg, zy_hatG2_one, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (zy_anti_Q J c0 hν fun h => hz' ?_)
      rw [← t4kI_invol ha z, h, t4kI_pt2 ha]
  · have hw := zy_off_nodes hx w (Or.inr rfl)
    refine (zy_anti_side J c0 false w _).2 ?_
    refine zy_anti_pull J c0 (t4kI a) (fun x => zr_t4kN_holo _ _ _ _ a x) ?_
    change zyTh2 a ν (t4kI a w) ∈ _
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hI : t4kI a w = pt 2
      · change hatG3 (zyB a (t4kI a w)) • zyP ν (t4kI a w) ∈ _
        rw [hI, zyB, t4kG_pt2, zy_hatG3_zero, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (zy_anti_P J c0 hν hI)
    · refine Submodule.smul_mem _ _ (zy_anti_Q J c0 hν ?_)
      rw [t4kI_invol ha]
      exact hw

end Anti

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

/-- The section `(b_a - 1) e₀` on the first sphere and `b_a(I_a ·) e₀` on the second: its glued
map vanishes. -/
def zyZeta (a : ℂ) (e₀ : E) : twoSpheres.S → E :=
  fun x => Sum.elim (fun z => (zyB a z - 1) • e₀) (fun w => zyB a (t4kI a w) • e₀) x

lemma zy_glue_zeta (ha : a ∈ t4kΛ) (e₀ : E) : nodeSec_G stdCutoff a (zyZeta a e₀) = 0 := by
  funext y
  rw [nodeSec_G]
  split_ifs with h1 h2
  · change (zyB a (-pt 2) - 1) • e₀ = 0
    rw [zyB, t4kG_neg, sub_self, zero_smul]
  · change zyB a (t4kI a (-pt 2)) • e₀ = 0
    rw [zyI_neg ha, zyB, t4kG_pt2, zero_smul]
  · have hb : nodeSec_b stdCutoff (glLength a) (nodeU_chart y) = zyB a y := (t4kG_of h1).symm
    have hI : nodeU_chart.symm (nodeSa_c a / nodeU_chart y) = t4kI a y := (t4kI_of ha h1 h2).symm
    change nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • ((zyB a y - 1) • e₀) +
      (1 - nodeSec_b stdCutoff (glLength a) (nodeU_chart y)) •
        (zyB a (t4kI a (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))) • e₀) = 0
    rw [hb, hI, t4kI_invol ha, smul_smul, smul_smul, ← add_smul]
    have : zyB a y * (zyB a y - 1) + (1 - zyB a y) * zyB a y = 0 := by ring
    rw [this, zero_smul]

/-- **The closed discs of the atlas lie where `b_a = 1` on the first sphere and where
`b_a ∘ I_a = 0` on the second**, for `R/2 ≥ σ + 3`. -/
theorem zy_disc_side [Nontrivial E] (ha : a ∈ t4kΛ) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2) (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) :
    (∀ z, twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inl z → zyB a z = 1) ∧
      ∀ w, twoSpheres.discPt (A.center i) (A.ε i) p = Sum.inr w → zyB a (t4kI a w) = 0 := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have h := t4m5_van_disc isCutoff_stdCutoff (zy_glue_zeta ha e₀) hA h1 hG (glSigma_spec hG)
    (t4m5_sig_lt hG hR) (t4m5_two_lt hG hR) i hp
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rw [hz] at h
    have h' : (zyB a z - 1) • e₀ = 0 := h
    rcases smul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' he₀
  · rw [hw] at h
    have h' : zyB a (t4kI a w) • e₀ = 0 := h
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact h''
    · exact absurd h'' he₀

/-- **`(1 - π̂_a) ν` vanishes on the closed discs** of the atlas. -/
theorem zyTheta_disc (ha : a ∈ t4kΛ) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2) (ν : Form E twoSpheres)
    (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ closedDisc) :
    zyTheta a ν (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  obtain ⟨hl, hr⟩ := zy_disc_side ha hA h1 hG hR i hp
  rcases hd : twoSpheres.discPt (A.center i) (A.ε i) p with z | w
  · have hb := hl z hd
    refine ContinuousLinearMap.ext fun v => ?_
    change zyTh1 a ν z v = 0
    rw [zyTh1_apply, hb, zy_hatG2_one, zero_smul, add_zero]
    simp [hatG1, F4]
  · have hb := hr w hd
    refine ContinuousLinearMap.ext fun v => ?_
    change zyTh2 a ν (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = 0
    erw [zyTh2_apply]
    rw [hb, zy_hatG3_zero, zero_smul, zero_add]
    simp [hatG4]

end Disc

end GWMemoir
