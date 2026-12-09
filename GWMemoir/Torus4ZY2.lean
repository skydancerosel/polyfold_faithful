import GWMemoir.Torus4ZY1

/-!
# The hat gluing of single forms on `12 | 34`, II: the blocks of `(1 - π̂_a)` and `⊕̂_a π̂_a = ⊕̂_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4.3 (the equations (4.17)–(4.18), pp. 83–84).

On the atlas of the nodal surface (standard neck charts, `s₀ = 1`, gluing charts) the map
`glTheta` (the block form of `1 - π̂_a`, `GWMemoir.GlueFilledOps`) acts on the representatives
of a form as `(1 - π̂_a)` acts on the form (`zyTheta`, `GWMemoir.Torus4ZY1`):

* `zy_neckRep_x`, `zy_neckRep_y`: the neck representatives at the two nodes, through the readings
  `zyR` along `∂_s σ`; `zy_val_shH`, `zy_val_reflH`: shifts and reflections of periodic readings;
* **`zyTheta_rep`**: if `v` represents `ν` then `glTheta v` represents `(1 - π̂_a) ν`, for
  `R/2 ≥ σ + 3`.  On the discs both sides vanish (`zyTheta_disc`); on the necks the cut-off
  `β(s - 1)` is `1` wherever `hatG₂(b)` or `hatG₃(b)` is not `0`, since there `|s - R/2| < 1`;
* **`zy_R2`**: `⊕̂_a π̂_a = ⊕̂_a` on single forms, the clause (R2) of `T4zwPt`, for
  `0 < |a| < a₁`: `ρ_a ξ` represents `ν - (1 - π̂_a) ν`, anti-linear off the nodes, with the hat
  gluing of `ν` (`zwHat_zyTheta`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Neck (isCutoff_stdCutoff hatG1 hatG2 hatG3 hatG4 shH reflH mulHL shT rfT rot)

/-! ## 1. Readings along the necks -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma zyPS_add_int (s t : ℝ) (n : ℤ) : zyPS (s, t + n) = zyPS (s, t) := by
  rw [zyPS, zyPS, expPolar_add_int]

lemma zyDS_add_int (s t : ℝ) (n : ℤ) : zyDS (s, t + n) = zyDS (s, t) := by
  have e : (fun y => zyPS (y + (0, (n : ℝ)))) = zyPS := by
    funext y
    rw [show y + (0, (n : ℝ)) = (y.1, y.2 + n) by ext <;> simp, zyPS_add_int]
  have h := mfderiv_comp_add (X := sphere3) (f := zyPS) (y := (s, t)) (c := (0, (n : ℝ)))
    (zy_mdiff_PS _)
  rw [e] at h
  have h' : ((s, t) + (0, (n : ℝ)) : ℝ × ℝ) = (s, t + n) := by ext <;> simp
  rw [h'] at h
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E2 => L (1, 0)) h).symm

/-- The reading of `ν` along `∂_s σ` on the neck of the side `ι`, coordinate `k`. -/
def zyR (ι : S2 → S22) (k : Fin (Module.finrank ℝ E)) (ν : Form E twoSpheres)
    (p : ℝ × ℝ) : ℝ :=
  crd k (ν (ι (zyPS p)) (zyDS p))

lemma zyR_add_int (ι : S2 → S22) (k : Fin (Module.finrank ℝ E)) (ν : Form E twoSpheres)
    (s t : ℝ) (n : ℤ) : zyR ι k ν (s, t + n) = zyR ι k ν (s, t) := by
  rw [zyR, zyR, zyPS_add_int, zyDS_add_int]

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  {c0 : Q'} {A : SectionAtlas (E := E) twoSpheres (fun _ => c0)}

lemma zy_neckRep_x (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (k : Fin (Module.finrank ℝ E)) (ν : Form E twoSpheres) :
    formNeckRep A j k ν = fun p => Real.smoothTransition (p.1 - 1) * zyR Sum.inl k ν p := by
  funext p
  rw [formNeckRep, h1, hA j, hj, zy_formInPolar_inl]
  rfl

lemma zy_neckRep_y (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = Sum.inr (pt 2)) (k : Fin (Module.finrank ℝ E)) (ν : Form E twoSpheres) :
    formNeckRep A j k ν = fun p => Real.smoothTransition (p.1 - 1) * zyR Sum.inr k ν p := by
  funext p
  rw [formNeckRep, h1, hA j, hj, zy_formInPolar_inr]
  rfl

end Read

/-! ## 2. Shifts and reflections of periodic readings -/

section Shift

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma zy_val_shH {u : H m hd} {F : ℝ × ℝ → ℝ} (hF : (valCLM m hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] F)
    (hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t)) (c θ : ℝ) :
    (valCLM m hd (shH c θ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => F (y.1 - c, y.2 - θ) := by
  filter_upwards [Neck.val_shH c θ u,
    (Neck.measurePreserving_shT c θ).quasiMeasurePreserving.ae_eq_comp hF] with y e1 e2
  have e2' : (valCLM m hd u : ℝ × ℝ → ℝ) (Neck.shT c θ y) = F (Neck.shT c θ y) := e2
  rw [e1, e2']
  obtain ⟨n, hn⟩ := Neck.rot_int θ y.2
  simp only [Neck.shT, hn]
  exact hper _ _ _

lemma zy_val_reflH {u : H m hd} {F : ℝ × ℝ → ℝ} (hF : (valCLM m hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] F)
    (hper : ∀ s t (n : ℤ), F (s, t + n) = F (s, t)) (c θ : ℝ) :
    (valCLM m hd (reflH c θ u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => F (c - y.1, θ - y.2) := by
  filter_upwards [val_reflH c θ u,
    (measurePreserving_rfT c θ).quasiMeasurePreserving.ae_eq_comp hF] with y e1 e2
  have e2' : (valCLM m hd u : ℝ × ℝ → ℝ) (rfT c θ y) = F (rfT c θ y) := e2
  rw [e1, e2']
  obtain ⟨n, hn⟩ := rot_int' θ y.2
  simp only [rfT, hn]
  exact hper _ _ _

lemma zy_val_neg {u : H m hd} {F : ℝ × ℝ → ℝ} (hF : (valCLM m hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] F) :
    (valCLM m hd (-u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => -F y := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (valCLM m hd u), hF] with y e1 e2
  rw [e1, Pi.neg_apply, e2]

end Shift

/-! ## 3. The representatives of `(1 - π̂_a) ν` -/

section Rep

lemma zy_hatG2_ne {b : ℝ} (h : hatG2 b ≠ 0) : b ≠ 0 ∧ b ≠ 1 := by
  refine ⟨fun h0 => h (by simp [hatG2, h0]), fun h1 => h (by simp [hatG2, Neck.F4, h1])⟩

lemma zy_hatG3_ne {b : ℝ} (h : hatG3 b ≠ 0) : b ≠ 0 ∧ b ≠ 1 := by
  refine ⟨fun h0 => h (by simp [hatG3, Neck.F3, h0]), fun h1 => h (by simp [hatG3, h1])⟩

lemma zy_βa_mid {R s : ℝ} (h0 : βa stdCutoff R s ≠ 0) (h1 : βa stdCutoff R s ≠ 1) :
    R / 2 - 1 < s ∧ s < R / 2 + 1 := by
  refine ⟨lt_of_not_ge fun h => h1 (βa_one isCutoff_stdCutoff h),
    lt_of_not_ge fun h => h0 (βa_zero isCutoff_stdCutoff h)⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ} {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "TH" => glTheta δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
  (glNodeX A) (glNodeY A) 0
local notation "st" => Real.smoothTransition

/-- **The blocks `(1 - π̂_a) v` represent `(1 - π̂_a) ν`** when `v` represents `ν`, on an atlas
with the standard neck charts, the shifts `s₀ = 1` and the gluing charts, for
`R/2 ≥ σ + 3`. -/
theorem zyTheta_rep (ha : a ∈ t4kΛ) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1)
    (hG : GlueCharts A) (hR : saSig hG + 3 ≤ glLength a / 2) {ν : Form E twoSpheres}
    {v : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ν v) :
    IsFormRep (zyTheta a ν) (TH v) := by
  have hR4 : 4 ≤ glLength a / 2 := by linarith [saSig_one hG]
  have hst : ∀ x : ℝ, 1 ≤ x → st x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
    rw [show fDiscBlock (TH v) i d k = 0 from rfl, hp]
    simp only [formDiscRep, Pi.zero_apply]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul]
    · have hθ := zyTheta_disc ha hA h1 hG hR ν i (tsupport_discCut (subset_tsupport _ hc))
      have : formAt (fun _ => q) (A.center i) (zyTheta a ν)
          (twoSpheres.discPt (A.center i) (A.ε i) p) = 0 := by
        unfold formAt; rw [hθ]; simp
      rw [this]; simp
  set R := glLength a with hRdef
  set ϑ := glTwist a with hϑdef
  have hxy := glNodeX_ne_glNodeY A
  set fX : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inl k ν p with hfX
  set fY : ℝ × ℝ → ℝ := fun p => st (p.1 - 1) * zyR Sum.inr k ν p with hfY
  have hpX : ∀ s t (n : ℤ), fX (s, t + n) = fX (s, t) := fun s t n => by
    simp only [hfX]; rw [zyR_add_int]
  have hpY : ∀ s t (n : ℤ), fY (s, t + n) = fY (s, t) := fun s t n => by
    simp only [hfY]; rw [zyR_add_int]
  have hFx : (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) (v.2 (glNodeX A, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fX := by
    have := hr.2 (glNodeX A) k
    rw [zy_neckRep_x hA h1 saU_node_x] at this
    exact this
  have hFy : (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) (v.2 (glNodeY A, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fY := by
    have := hr.2 (glNodeY A) k
    rw [zy_neckRep_y hA h1 saU_node_y] at this
    exact this
  have hP : (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glP δ h0 hmono (glNodeX A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => fX (y.1 + 1, y.2) := by
    have e := zy_val_shH hFx hpX (-A.s0 (glNodeX A)) 0
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1, sub_neg_eq_add, sub_zero]
  have hN : (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glN δ h0 hmono R ϑ (glNodeY A) 0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun y => -fY (R + 1 - y.1, ϑ - y.2) := by
    have e := zy_val_neg (zy_val_reflH hFy hpY (R + A.s0 (glNodeY A)) ϑ)
    refine e.trans (Eventually.of_forall fun y => ?_)
    simp only [h1]
  rcases sa_neck_cases hG j with rfl | rfl
  · -- the first neck
    have hTP : (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (glTP δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG1 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG2 (2 + 0)) (glP δ h0 hmono (glNodeX A) 0 k v)
        (glN δ h0 hmono R ϑ (glNodeY A) 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG1 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG2 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hX := zy_val_shH hTP hper 1 0
    change (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((TH v).2 (glNodeX A, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [glTheta_x, h1, zy_neckRep_x hA h1 saU_node_x]
    filter_upwards [hX] with p hp
    rw [hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right, sub_zero]
    rw [zyTheta_read_inl ha, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e1 : R + 1 - u - 1 = R - u := by ring
    rw [e1]
    by_cases hh : hatG2 (βa stdCutoff R u) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG2_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring
  · -- the second neck
    have hTN : (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
        (glTN δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) 0 k v) : ℝ × ℝ → ℝ)
          =ᵐ[cyl] fun y => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
            hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2) := by
      filter_upwards [Neck.val_mulHL_add (multβ isCutoff_stdCutoff R Neck.contDiff_hatG3 (2 + 0))
        (multβ isCutoff_stdCutoff R Neck.contDiff_hatG4 (2 + 0)) (glP δ h0 hmono (glNodeX A) 0 k v)
        (glN δ h0 hmono R ϑ (glNodeY A) 0 k v), hP, hN] with y e1 e2 e3
      exact e1.trans (by rw [e2, e3])
    have hper : ∀ s t (n : ℤ), (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t + n) =
        (fun y : ℝ × ℝ => hatG3 (βa stdCutoff R y.1) * fX (y.1 + 1, y.2) +
        hatG4 (βa stdCutoff R y.1) * -fY (R + 1 - y.1, ϑ - y.2)) (s, t) := fun s t n => by
      have e : ϑ - (t + n) = (ϑ - t) + ((-n : ℤ) : ℝ) := by push_cast; ring
      simp only [e, hpX, hpY]
    have hY := zy_val_neg (zy_val_reflH hTN hper (R + 1) ϑ)
    change (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) ((TH v).2 (glNodeY A, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [glTheta_y hxy, h1, zy_neckRep_y hA h1 saU_node_y]
    filter_upwards [hY] with p hp
    rw [hp]
    obtain ⟨s, t⟩ := p
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by ring⟩
    simp only [hfX, hfY, zyR, add_sub_cancel_right]
    rw [zyTheta_read_inr ha, map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hRdef, ← hϑdef]
    have e1 : R + 1 - (u + 1) = R - u := by ring
    have e2 : R + 1 - (R - u) = u + 1 := by ring
    have e3 : ϑ - (ϑ - t) = t := by ring
    have e4 : R - u + 1 = R + 1 - u := by ring
    rw [e1, e2, e3, e4, add_sub_cancel_right]
    by_cases hh : hatG3 (βa stdCutoff R (R - u)) = 0
    · rw [hh]; ring
    · obtain ⟨hb0, hb1⟩ := zy_hatG3_ne hh
      obtain ⟨hl, hu⟩ := zy_βa_mid hb0 hb1
      rw [hst u (by linarith), hst (R - u) (by linarith)]
      ring

end Rep

/-! ## 4. `⊕̂_a π̂_a = ⊕̂_a` on single forms -/

section R2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

/-- `R/2 ≥ σ + 3` for `0 < |a| < a₁`. -/
lemma zy_saSig_le {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hG : GlueCharts A)
    {a : ℂ} (ha : a ≠ 0) (hlt : ‖a‖ < saA1 hG) : saSig hG + 3 ≤ glLength a / 2 := by
  have := lt_glLength (ρ := 2 * saSig hG + 6) ha hlt
  linarith

/-- **`⊕̂_a π̂_a = ⊕̂_a` on single forms** at `0 < |a| < a₁`: `ρ_a` of a representative of an
anti-linear `ν` represents the anti-linear `ν - (1 - π̂_a) ν`, with the same hat gluing. -/
theorem zy_R2 {a : ℂ} (ha : a ≠ 0) (hlt : ‖a‖ < saA1 c₀.hG) (haΛ : a ∈ t4kΛ)
    (ν : Form E twoSpheres) (ξ : (t4zfSF L hsq c₀) 0)
    (hν : IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) ν)
    (hr : IsFormRep (A := c₀.A) ν ξ.1) :
    ∃ ν' : Form E twoSpheres,
      IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) ν' ∧
      IsFormRep (A := c₀.A) ν' (t4zhRho L hsq c₀ 0 a ξ).1 ∧
      ∀ v : (fibreBlocks As δs h0s hmonos) 0, IsFormRep (A := As) (zwHat a ν) v →
        IsFormRep (A := As) (zwHat a ν') v := by
  have hsmall : GlueSmall c₀.hG a := t4zg_glueSmall c₀.hG ha hlt
  have hR := zy_saSig_le c₀.hG ha hlt
  refine ⟨ν - zyTheta a ν, ?_, ?_, fun v hv => ?_⟩
  · have := hν.add _ ((zyTheta_isAntiOff _ _ haΛ hν).smul _ (-1))
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  · rw [saFLvl_val _ _ _ _ _ _ _ _ _ _ hsmall]
    exact hr.sub (zyTheta_rep haΛ c₀.hA c₀.h1 c₀.hG hR hr)
  · rw [zwHat_sub, zwHat_zyTheta haΛ, sub_zero]
    exact hv

end R2

end GWMemoir
