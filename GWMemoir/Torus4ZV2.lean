import GWMemoir.Torus4ZV1

/-!
# The hat gluing of single forms on `12 | 34`, V: the form `κ` of `K_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (pp. 84, 116).

The commutator term `K_a η` of the filled section (`glKL`, `GWMemoir.GlueFilledK`) is
multiplication by `F(β_a) β_a'`, with `F = kG₁, kG₂, F₄` on the `+` side and `kG₄, kG₁, kG₆` on
the `-` side, applied to the neck representatives `r⁺ = η₁ - c`, `τr⁻ = η₂ ∘ I_a - c` and to the
constant `c'` of the trace term.  On `S²` the factor `β_a'` is `db` along `∂_s σ` (`zv_db_PS`),
and `db(∂_t σ) = 0`, `∂_t σ = j ∂_s σ` (`zv_j_DS`).  So `K_a η` is represented by the form

  `κ = (π^{0,1}(2 db ⊗ W₁), I_a^* π^{0,1}(2 db ⊗ W₂))`  (`zvKap`),

`W₁ = kG₁(b)(η₁ - c) + kG₂(b)(η₂ ∘ I_a - c) + F₄(b) c'`,
`W₂ = kG₄(b)(η₁ - c) + kG₁(b)(η₂ ∘ I_a - c) + kG₆(b) c'`.

* `zv_kap_glue`: the hat gluing of `κ` is `π^{0,1}(db ⊗ (η₁ - η₂ ∘ I_a))`, the commutator of
  `∂̄` with the gluing `b η₁ + (1 - b) η₂ ∘ I_a` (`Neck.kG_glue`);
* `zv_kap_read_inl`, `zv_kap_read_inr`: `κ` along `∂_s σ` on the two necks;
* `zv_kap_isAntiOff`: `κ` is anti-linear;
* `zv_kap_disc`: `κ` vanishes on the discs of the atlas.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Neck (isCutoff_stdCutoff kG1 kG2 kG4 kG6)

section Kap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- The form `dg ⊗ W`, `v ↦ dg(v) W`. -/
def zvTen (g : S2 → ℝ) (W : S2 → E) : Form E sphere3 :=
  fun y => (show E2 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) g y).smulRight (W y)

/-- The side `η₁` of a section of the two spheres. -/
def zvP (η : Section E twoSpheres) : S2 → E := fun y => η (Sum.inl y)

/-- The side `η₂ ∘ I_a`, read on the first sphere. -/
def zvQ (a : ℂ) (η : Section E twoSpheres) : S2 → E := fun y => η (Sum.inr (t4kI a y))

/-- The coefficient of `2 db` in the `+` component of `K_a η`. -/
def zvW1 (a : ℂ) (η : Section E twoSpheres) (c c' : E) : S2 → E := fun y =>
  kG1 (zyB a y) • (zvP η y - c) + kG2 (zyB a y) • (zvQ a η y - c) + F4 (zyB a y) • c'

/-- The coefficient of `2 db` in the `-` component of `K_a η`, read on the first sphere. -/
def zvW2 (a : ℂ) (η : Section E twoSpheres) (c c' : E) : S2 → E := fun y =>
  kG4 (zyB a y) • (zvP η y - c) + kG1 (zyB a y) • (zvQ a η y - c) + kG6 (zyB a y) • c'

/-- **The `κ` form of `K_a η`**: `(π^{0,1}(2 db ⊗ W₁), I_a^* π^{0,1}(2 db ⊗ W₂))`, with `c` the
value at the node and `c'` the constant of the trace term. -/
def zvKap (J₀ : E →L[ℝ] E) (a : ℂ) (η : Section E twoSpheres) (c c' : E) : Form E twoSpheres :=
  zyMk a (projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW1 a η c c')))
    (projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW2 a η c c')))

lemma zv_W_glue (η : Section E twoSpheres) (c c' : E) (y : S2) :
    zyB a y • zvW1 a η c c' y + (1 - zyB a y) • zvW2 a η c c' y =
      (1 / 2 : ℝ) • (zvP η y - zvQ a η y) := by
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := Neck.kG_glue (zyB a y)
  simp only [zvW1, zvW2, smul_add, smul_smul]
  have h1 : zyB a y * kG1 (zyB a y) = 1 / 2 - (1 - zyB a y) * kG4 (zyB a y) := by linarith
  have h2 : zyB a y * kG2 (zyB a y) = -(1 / 2) - (1 - zyB a y) * kG1 (zyB a y) := by linarith
  have h3 : zyB a y * F4 (zyB a y) = -((1 - zyB a y) * kG6 (zyB a y)) := by linarith
  rw [h1, h2, h3]
  module

/-- **The hat gluing of `κ`**: `b κ₁ + (1 - b) I_a^* κ₂ = π^{0,1}(db ⊗ (η₁ - η₂ ∘ I_a))`. -/
lemma zv_kap_glue (J₀ : E →L[ℝ] E) (η : Section E twoSpheres) (c c' : E) (y : S2) :
    zyB a y • projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW1 a η c c')) y +
      (1 - zyB a y) • projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW2 a η c c')) y =
      projF J₀ (zvTen (zyB a) fun y => zvP η y - zvQ a η y) y := by
  have hW := zv_W_glue (a := a) η c c' y
  have hPQ : zvP η y - zvQ a η y =
      (2 : ℝ) • (zyB a y • zvW1 a η c c' y + (1 - zyB a y) • zvW2 a η c c' y) := by
    rw [hW, smul_smul]; norm_num
  refine ContinuousLinearMap.ext fun v => ?_
  set d : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) y
  set jv : E2 := sphere3.j.J y v
  change zyB a y • ((1 / 2 : ℝ) • ((2 : ℝ) • (d v • zvW1 a η c c' y) +
      J₀ ((2 : ℝ) • (d jv • zvW1 a η c c' y)))) +
    (1 - zyB a y) • ((1 / 2 : ℝ) • ((2 : ℝ) • (d v • zvW2 a η c c' y) +
      J₀ ((2 : ℝ) • (d jv • zvW2 a η c c' y)))) =
    (1 / 2 : ℝ) • (d v • (zvP η y - zvQ a η y) + J₀ (d jv • (zvP η y - zvQ a η y)))
  rw [hPQ]
  simp only [map_smul, map_add]
  module

/-- `b_a ∘ σ = β_a(s - 1)`. -/
lemma zv_B_PS (a : ℂ) : (fun p => zyB a (zyPS p)) =
    fun p : ℝ × ℝ => βa stdCutoff (glLength a) (p.1 - 1) := by
  funext p
  have := zyB_PS a (p.1 - 1) p.2
  rw [show (p.1 - 1 + 1, p.2) = p by ext <;> simp] at this
  exact this

/-- **`db_a` along the polar coordinates**: `db(∂_s σ) = β_a'(s - 1)`, `db(∂_t σ) = 0`. -/
lemma zv_db_PS (a : ℂ) (p : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) (zyPS p) (zyDS p) = dβa stdCutoff (glLength a) (p.1 - 1) ∧
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) (zyPS p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p (0, 1)) = 0 := by
  have hb : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) (zyPS p) :=
    (t4kG_contMDiff _).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p hb (zy_mdiff_PS p)
  have hβ : HasDerivAt (βa stdCutoff (glLength a)) (dβa stdCutoff (glLength a) (p.1 - 1))
      (p.1 - 1) :=
    ((contDiff_βa isCutoff_stdCutoff).differentiable (by simp) _).hasDerivAt
  have hf : HasFDerivAt (fun p : ℝ × ℝ => βa stdCutoff (glLength a) (p.1 - 1))
      ((dβa stdCutoff (glLength a) (p.1 - 1)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst).sub_const 1
    have := hβ.comp_hasFDerivAt p h1
    exact this
  have he : zyB a ∘ zyPS = fun p : ℝ × ℝ => βa stdCutoff (glLength a) (p.1 - 1) := zv_B_PS a
  rw [he, mfderiv_eq_fderiv, hf.fderiv] at hc
  constructor
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hc
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      mul_one] at this
    exact this.symm
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hc
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      mul_zero] at this
    exact this.symm

/-- **The polar coordinates are holomorphic**: `∂_t σ = j ∂_s σ`. -/
lemma zv_j_DS (p : ℝ × ℝ) :
    sphere3.j.J (zyPS p) (zyDS p) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p (0, 1) := by
  have hsm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) holChartInl.symm (expPolar p) :=
    (zv_mdiff_inl _).comp _ ((mdifferentiable_holChart_symm (-1) (by norm_num)) _)
  have h := (polar_deriv isHolChart_inl (by rw [nodeSec_holChartInl_target]; trivial) hsm).2
  have e := zy_mfderiv_polar_inl p
  change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar holChartInl) p =
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p at e
  rw [e] at h
  exact h.symm

/-- `π^{0,1}(2 db ⊗ W)` along `∂_s σ` is `β_a'(s - 1) W`. -/
lemma zv_proj_read (J₀ : E →L[ℝ] E) (W : S2 → E) (p : ℝ × ℝ) :
    projF J₀ ((2 : ℝ) • zvTen (zyB a) W) (zyPS p) (zyDS p) =
      dβa stdCutoff (glLength a) (p.1 - 1) • W (zyPS p) := by
  obtain ⟨h1, h2⟩ := zv_db_PS a p
  set d : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) (zyPS p) with hd
  change (1 / 2 : ℝ) • ((2 : ℝ) • (d (zyDS p) • W (zyPS p)) +
      J₀ ((2 : ℝ) • (d (sphere3.j.J (zyPS p) (zyDS p)) • W (zyPS p)))) = _
  have h1' : d (zyDS p) = dβa stdCutoff (glLength a) (p.1 - 1) := h1
  have h2' : d (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) zyPS p (0, 1)) = 0 := h2
  rw [zv_j_DS, h1', h2', zero_smul, smul_zero, map_zero, add_zero, smul_smul]
  norm_num

lemma zv_kap_read_inl (J₀ : E →L[ℝ] E) (η : Section E twoSpheres) (c c' : E) (p : ℝ × ℝ) :
    zvKap J₀ a η c c' (Sum.inl (zyPS p)) (zyDS p) =
      dβa stdCutoff (glLength a) (p.1 - 1) • zvW1 a η c c' (zyPS p) :=
  zv_proj_read J₀ _ p

lemma zv_kap_read_inr (ha : a ∈ t4kΛ) (J₀ : E →L[ℝ] E) (η : Section E twoSpheres) (c c' : E)
    (p : ℝ × ℝ) :
    zvKap J₀ a η c c' (Sum.inr (zyPS p)) (zyDS p) =
      -(dβa stdCutoff (glLength a) (glLength a + 1 - p.1) •
        zvW2 a η c c' (zyPS (glLength a + 2 - p.1, glTwist a - p.2))) := by
  change projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW2 a η c c')) (t4kI a (zyPS p))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) (zyPS p) (zyDS p)) = _
  rw [zyDI_PS ha, zyI_PS ha, map_neg, zv_proj_read]
  congr 3
  ring

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']

/-- **`κ` is anti-linear.** -/
theorem zv_kap_isAntiOff (J : AlmostComplexStructure E Q') (c0 : Q') (η : Section E twoSpheres)
    (c c' : E) : IsAntiOff J twoSpheres (fun _ => c0) (zvKap (J.J c0) a η c c') := by
  intro x _
  rcases x with z | w
  · exact (zy_anti_side J c0 true z _).2 (projF_mem (X := sphere3) J c0 _ z)
  · refine (zy_anti_side J c0 false w _).2 ?_
    exact zy_anti_pull J c0 (t4kI a) (fun x => zr_t4kN_holo _ _ _ _ a x)
      (projF_mem (X := sphere3) J c0 _ _)

/-- `π^{0,1}(2 db ⊗ W)` vanishes where `db` does. -/
lemma zv_proj_zero (J₀ : E →L[ℝ] E) (W : S2 → E) {y : S2}
    (h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) y = 0) :
    projF J₀ ((2 : ℝ) • zvTen (zyB a) W) y = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  set d : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) y with hd
  have h' : d = 0 := h
  change (1 / 2 : ℝ) • ((2 : ℝ) • (d v • W y) + J₀ ((2 : ℝ) • (d (sphere3.j.J y v) • W y))) = 0
  rw [h']
  simp

/-- `db = 0` where `b` is locally constant. -/
lemma zv_db_zero {y : S2} {r : ℝ} (h : ∀ᶠ z in 𝓝 y, zyB a z = r) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ) (zyB a) y = 0 :=
  (Filter.EventuallyEq.mfderiv_eq (f := fun _ => r) h).trans (mfderiv_const)

/-- The disc points form a neighbourhood of each of their points. -/
lemma zv_nhds_disc (c : twoSpheres.S) (ε : ℝ) (hε : ε ≠ 0) {p : ℝ × ℝ} (hp : p ∈ zvD) :
    ∀ᶠ y in 𝓝 (twoSpheres.discPt c ε p), ∃ q ∈ zvD, twoSpheres.discPt c ε q = y := by
  set y₀ := twoSpheres.discPt c ε p
  have hsrc : y₀ ∈ (extChartAt 𝓘(ℝ, E2) c).source :=
    (extChartAt 𝓘(ℝ, E2) c).map_target (by rw [twoSpheres_target]; trivial)
  have hf : ContinuousAt (fun y => placeInv (X := twoSpheres) c ε (extChartAt 𝓘(ℝ, E2) c y)) y₀ :=
    (continuous_placeInv (X := twoSpheres) c ε).continuousAt.comp
      (continuousAt_extChartAt' hsrc)
  have hfy : placeInv (X := twoSpheres) c ε (extChartAt 𝓘(ℝ, E2) c y₀) = p := by
    change placeInv c ε (extChartAt 𝓘(ℝ, E2) c ((extChartAt 𝓘(ℝ, E2) c).symm
      (twoSpheres.place c ε p))) = p
    rw [PartialEquiv.right_inv _ (by rw [twoSpheres_target]; trivial)]
    exact placeInv_place c hε p
  have hD : IsOpen zvD := isOpen_lt (by fun_prop) continuous_const
  have hmem : (fun y => placeInv (X := twoSpheres) c ε (extChartAt 𝓘(ℝ, E2) c y)) y₀ ∈ zvD := by
    simp only; rw [hfy]; exact hp
  have h1 := hf.eventually (hD.mem_nhds hmem)
  filter_upwards [h1, extChartAt_source_mem_nhds' hsrc] with y hy hys
  refine ⟨_, hy, ?_⟩
  change (extChartAt 𝓘(ℝ, E2) c).symm (twoSpheres.place c ε
    (placeInv c ε (extChartAt 𝓘(ℝ, E2) c y))) = y
  rw [place_placeInv c hε, PartialEquiv.left_inv _ hys]

/-- **`κ` vanishes on the discs of the atlas**: there `b ≡ 1` on the first sphere and
`b ∘ I_a ≡ 0` on the second, so `db = 0`. -/
theorem zv_kap_disc [Nontrivial E] (ha : a ∈ t4kΛ) {q : E}
    {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2) (J₀ : E →L[ℝ] E)
    (η : Section E twoSpheres) (c c' : E) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ zvD) :
    zvKap J₀ a η c c' (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
  have hN := zv_nhds_disc (A.center i) (A.ε i) (A.ε_pos i).ne' hp
  have hside := fun q (hq : q ∈ zvD) =>
    zy_disc_side ha hA h1 hG hR i (show q ∈ closedDisc from
      (show q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 from hq).le)
  rcases hd : twoSpheres.discPt (A.center i) (A.ε i) p with z | w
  · rw [hd] at hN
    have hb : ∀ᶠ z' in 𝓝 z, zyB a z' = 1 := by
      filter_upwards [(continuous_inl.tendsto z).eventually hN] with z' ⟨q, hq, hqz⟩
      exact (hside q hq).1 z' hqz
    exact zv_proj_zero J₀ _ (zv_db_zero hb)
  · rw [hd] at hN
    have hb' : ∀ᶠ w' in 𝓝 w, zyB a (t4kI a w') = 0 := by
      filter_upwards [(continuous_inr.tendsto w).eventually hN] with w' ⟨q, hq, hqw⟩
      exact (hside q hq).2 w' hqw
    have ht : Tendsto (t4kI a) (𝓝 (t4kI a w)) (𝓝 w) := by
      have := (t4kI a).continuous.tendsto (t4kI a w)
      rwa [t4kI_invol ha] at this
    have hb : ∀ᶠ y in 𝓝 (t4kI a w), zyB a y = 0 :=
      (ht.eventually hb').mono fun y hy => by rwa [t4kI_invol ha] at hy
    refine ContinuousLinearMap.ext fun v => ?_
    change projF J₀ ((2 : ℝ) • zvTen (zyB a) (zvW2 a η c c')) (t4kI a w)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = 0
    rw [zv_proj_zero J₀ _ (zv_db_zero hb)]
    rfl

end Kap

end GWMemoir
