import SFT.Orbit.CutoffTerms

/-!
# The operator `β_{-2} · ⊕_a` on the half-cylinders

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §2: for
`h = (h^x, h^y)`, `h^x ∈ H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι)`, `h^y ∈ H^{ℓ,δ}(ℝ⁻ × S¹, ℝ^ι)`, and `a ≠ 0`,

`⊕_a(h)(s,t) = β(s - R/2) h^x(s,t) + (1 - β(s - R/2)) h^y(s - R, t - ϑ)`  on `[0,R] × S¹`,

and `β_{-2} · ⊕_a(h)` is the pair of `β(s - R/2 - 2) ⊕_a(h)` on `ℝ⁺ × S¹` and
`β(-s' - R/2 - 2) ⊕_a(h)` on `ℝ⁻ × S¹`, both extended by `0`; for `a = 0` it is `h`.

* `gluCut hβ a` is this operator; `gluCut_mk` is the formula above for `a ≠ 0`, with `plusRep` the
  function `⊕_a(h)`, and `gluCut_zero` is the value `h` at `a = 0`.
* Since `β(s - 2) = 1` where `β(s) ≠ 0`, it equals
  `β(s - R/2) h^x + g₁(s - R/2) h^y(s - R, t - ϑ)`, `g₁(s) = β(s - 2)(1 - β(s))` (`gCut`), and the same
  on `ℝ⁻`: the terms of (M4) and (M5).
* `isScFam_gluCut`, `isScSmooth_gluCut`: `(a, h) ↦ β_{-2} · ⊕_a(h)` is sc-smooth on `|a| < stepRad 3`,
  a disc which contains `|a| < 1/4`, for every order `ℓ` (`ℓ = 3` for the maps, `ℓ = 2` for the
  sections); `isScSmooth_gluCut_shift` is the same for the filtration shifted by one.
* `gluCut_idem`: `β_{-2} · ⊕_a` is a projection: `⊕_a(β_{-2} · w) = w` on the finite cylinder.

The restriction of `|a|` is needed for the extension by `0`: `β(s - R/2 - 2)` vanishes for
`s ≥ R/2 + 3`, and the functions on the finite cylinder are given for `s ≤ R`, so `R/2 ≥ 3` is used.
For `|a| < 1/2` one only has `R > 4`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. The cut-offs -/

/-- `g₁(s) = β(s - 2)(1 - β(s))`, with support in `[-1, 3]`. -/
def gCut (β : ℝ → ℝ) (s : ℝ) : ℝ := β (s - 2) * (1 - β s)

section Cut

variable {β : ℝ → ℝ} (hβ : IsCutoff β)
include hβ

lemma isStep_β3 : IsStep β 1 3 := (IsStep.of_cutoff hβ).mono (by norm_num)

/-- The cut-off `β(· - 2)`. -/
lemma isStep_β2 : IsStep (fun s => β (s - 2)) 1 3 := by
  have h := (IsStep.of_cutoff hβ).translate 2
  rwa [abs_two, show (1 : ℝ) + 2 = 3 by norm_num] at h

lemma isStep_gCut : IsStep (gCut β) 0 3 where
  smooth := (hβ.smooth.comp (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub hβ.smooth)
  left s hs := by rw [gCut, hβ.one_of_le s (by linarith), sub_self, mul_zero]
  right s hs := by rw [gCut, hβ.zero_of_ge (by linarith : 1 ≤ s - 2), zero_mul]

/-- `β(s - 2) β(s) = β(s)`. -/
lemma β2_mul (s : ℝ) : β (s - 2) * β s = β s := by
  rcases le_total s 1 with h | h
  · rw [hβ.one_of_le (s - 2) (by linarith), one_mul]
  · rw [hβ.zero_of_ge h, mul_zero]

lemma one_sub_β (s : ℝ) : 1 - β s = β (-s) := by linarith [hβ.symm s]

end Cut

/-! ## 2. The glued function on representatives -/

section Rep

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- `⊕_a(u, v)(s,t) = β(s - R/2) u(s,t) + (1 - β(s - R/2)) v(s - R, t - ϑ)`. -/
def plusRep (R ϑ : ℝ) (u v : H n hd) : H n hd :=
  mulHL _ (m1 hβ R n) u + mulHL _ (m2 hβ R n) (shH R ϑ v)

/-- `τ_{(e, θ)}(χ w) = χ(· - e) τ_{(e, θ)} w`. -/
lemma shH_mulHL {χ ρ : ℝ → ℝ} (hχ : Mult n χ) (hρ : Mult n ρ) (e θ : ℝ)
    (h : ∀ s, ρ s = χ (s - e)) (u : H n hd) :
    shH e θ (mulHL χ hχ u) = mulHL ρ hρ (shH e θ u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT e θ).quasiMeasurePreserving
  filter_upwards [val_mulHL ρ hρ (shH e θ u), val_shH e θ (mulHL χ hχ u),
    hq.ae_eq_comp (val_mulHL χ hχ u), val_shH e θ u] with x h1 h2 h3 h4
  simp only [Function.comp] at h3
  rw [h1, h2, h3, h4, h]; rfl

/-- `β(s - R/2 - 2) ⊕_a(u, v) = β(s - R/2) u + g₁(s - R/2) v(s - R, t - ϑ)`. -/
lemma mul_plusRep_pos (R ϑ : ℝ) (u v : H n hd) :
    mulHL _ ((isStep_β2 hβ).mult_shift (R / 2) n) (plusRep hβ R ϑ u v) =
      mulHL _ ((isStep_β3 hβ).mult_shift (R / 2) n) u +
        mulHL _ ((isStep_gCut hβ).mult_shift (R / 2) n) (shH R ϑ v) := by
  rw [plusRep, map_add]
  congr 1
  · exact mulHL_mulHL _ _ _ (fun s => β2_mul hβ _) _
  · exact mulHL_mulHL _ _ _ (fun s => rfl) _

/-- `⊕_a(u, v)` in the coordinates of `ℝ⁻ × S¹`. -/
lemma shH_plusRep (R ϑ : ℝ) (u v : H n hd) :
    shH (-R) (-ϑ) (plusRep hβ R ϑ u v) =
      mulHL _ ((isStep_β3 hβ).mult_refl (R / 2) n) v +
        mulHL _ (((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n) (shH (-R) (-ϑ) u) +
          shH (-R) (-ϑ) u := by
  have h1 : ∀ s, 1 - β (-s - R / 2) = β (s - -R - R / 2) := fun s => by
    rw [one_sub_β hβ]; congr 1; ring
  have hm : Mult n fun s => 1 - β (-s - R / 2) := by
    have h := ((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n
    have h' := mult_of_ends (f := fun s => 1 - β (-s - R / 2)) (c := 1) (c' := 0) (N := 3 + |R / 2|)
      (contDiff_const.sub (hβ.smooth.comp (contDiff_neg.sub contDiff_const)))
      (fun s hs => by
        rw [hβ.zero_of_ge (by linarith [le_abs_self (R / 2)] : 1 ≤ -s - R / 2), sub_zero])
      (fun s hs => by
        rw [hβ.one_of_le _ (by linarith [neg_abs_le (R / 2)] : -s - R / 2 ≤ -1), sub_self]) n
    exact h'
  rw [plusRep, map_add, shH_mulHL (m1 hβ R n) hm _ _ h1,
    shH_mulHL (m2 hβ R n) ((isStep_β3 hβ).mult_refl (R / 2) n) _ _
      (fun s => by simp only [βa]; rw [← h1]; ring), shH_shH, add_comm, add_assoc]
  congr 1
  rw [mulHL_sub_const hm (((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n) 1
    (fun s => by ring), one_smul, sub_add_cancel]

/-- `β(-s' - R/2 - 2) ⊕_a(u, v) = β(-s' - R/2) v + g₁(-s' - R/2) u(s' + R, t' + ϑ)`. -/
lemma mul_plusRep_neg (R ϑ : ℝ) (u v : H n hd) :
    mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n) (shH (-R) (-ϑ) (plusRep hβ R ϑ u v)) =
      mulHL _ ((isStep_β3 hβ).mult_refl (R / 2) n) v +
        mulHL _ ((isStep_gCut hβ).mult_refl (R / 2) n) (shH (-R) (-ϑ) u) := by
  rw [shH_plusRep, map_add, map_add, add_assoc]
  congr 1
  · exact mulHL_mulHL _ _ _ (fun s => β2_mul hβ _) _
  · apply valCLM_injective
    rw [map_add]
    apply Lp.ext
    set w := shH (-R) (-ϑ) u
    filter_upwards [Lp.coeFn_add (valCLM n hd (mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n)
        (mulHL _ (((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n) w)))
        (valCLM n hd (mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n) w)),
      val_mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n)
        (mulHL _ (((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n) w),
      val_mulHL _ (((isStep_β3 hβ).const_mul (-1)).mult_refl (R / 2) n) w,
      val_mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n) w,
      val_mulHL _ ((isStep_gCut hβ).mult_refl (R / 2) n) w] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5, gCut]; ring

/-- **`⊕_a(β_{-2} · w) = w`**: gluing the two pieces of `β_{-2} · w` gives back `w`. -/
lemma plusRep_mul (R ϑ : ℝ) (w : H n hd) :
    plusRep hβ R ϑ (mulHL _ ((isStep_β2 hβ).mult_shift (R / 2) n) w)
      (mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n) (shH (-R) (-ϑ) w)) = w := by
  have e : shH R ϑ (mulHL _ ((isStep_β2 hβ).mult_refl (R / 2) n) (shH (-R) (-ϑ) w)) =
      mulHL _ ((isStep_β2 hβ).mult_refl (-(R / 2)) n) w := by
    rw [shH_mulHL _ ((isStep_β2 hβ).mult_refl (-(R / 2)) n) R ϑ (fun s => by ring_nf)]
    congr 1
    have := shH_shH (hδ := hd) (-R) (-ϑ) w
    rwa [neg_neg, neg_neg] at this
  rw [plusRep, e]
  have := comb_add (m1 hβ R n) ((isStep_β2 hβ).mult_shift (R / 2) n) (m2 hβ R n)
    ((isStep_β2 hβ).mult_refl (-(R / 2)) n) (k := 1) (fun s => ?_) w
  · rw [this, one_smul]
  · have h1 := β2_mul hβ (s - R / 2)
    have h2 := β2_mul hβ (-(s - R / 2))
    simp only [βa]
    rw [one_sub_β hβ, show -s - -(R / 2) - 2 = -(s - R / 2) - 2 by ring]
    linarith [hβ.symm (s - R / 2)]

end Rep

/-! ## 3. The operator -/

section Op

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (ι : Type) [Fintype ι]

local notation "Hp" => scHalfPosOff ℓ δ h0 hmono
local notation "Hn" => scHalfNegOff ℓ δ h0 hmono

/-- The pairs `(h^x, h^y)` with values in `ℝ^ι`. -/
abbrev pairSc : ScBanach := (vecSc ι (Hp)).prod (vecSc ι (Hn))

/-- **`(a, h) ↦ β_{-2} · ⊕_a(h)`**, written with the terms of (M4) and (M5). -/
def gluCut (a : ℂ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  blockOp (vecOp (cutPP ℓ δ h0 hmono (isStep_β3 hβ) a))
    (vecOp (cutPN ℓ δ h0 hmono (isStep_gCut hβ) a))
    (vecOp (cutNN ℓ δ h0 hmono (isStep_β3 hβ) a))
    (vecOp (cutNP ℓ δ h0 hmono (isStep_gCut hβ) a))

variable {ℓ δ h0 hmono ι}

lemma gluCut_fst (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) :
    (gluCut ℓ δ h0 hmono hβ ι a m x).1 i =
      cutPP ℓ δ h0 hmono (isStep_β3 hβ) a m (x.1 i) +
        cutPN ℓ δ h0 hmono (isStep_gCut hβ) a m (x.2 i) := rfl

lemma gluCut_snd (a : ℂ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) :
    (gluCut ℓ δ h0 hmono hβ ι a m x).2 i =
      cutNN ℓ δ h0 hmono (isStep_β3 hβ) a m (x.2 i) +
        cutNP ℓ δ h0 hmono (isStep_gCut hβ) a m (x.1 i) := rfl

/-- **At `a = 0` the operator is the identity.** -/
theorem gluCut_zero (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    gluCut ℓ δ h0 hmono hβ ι 0 m x = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [gluCut_fst, cutPP_zero, cutPN_zero, one_smul, add_zero]
  · rw [gluCut_snd, cutNN_zero, cutNP_zero, one_smul, add_zero]

/-- The class of the pair `(u, v)` of `ι`-tuples of functions on `ℝ × S¹`. -/
def pairMk (m : ℕ) (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (pairSc ℓ δ h0 hmono ι) m :=
  (fun i => qPo ℓ δ h0 hmono m (u i), fun i => qNo ℓ δ h0 hmono m (v i))

lemma pairMk_surjective (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    ∃ u v, x = pairMk (h0 := h0) (hmono := hmono) m u v := by
  choose u hu using fun i => Submodule.mkQ_surjective _ (x.1 i)
  choose v hv using fun i => Submodule.mkQ_surjective _ (x.2 i)
  exact ⟨u, v, Prod.ext (funext fun i => (hu i).symm) (funext fun i => (hv i).symm)⟩

/-- **The formula of the source**, for `0 < |a| < stepRad 3`: the components of
`β_{-2} · ⊕_a([u], [v])` are the classes of `β(s - R/2 - 2) ⊕_a(u, v)` and of
`β(-s' - R/2 - 2) ⊕_a(u, v)(s' + R, t' + ϑ)`. -/
theorem gluCut_mk {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < stepRad 3) (m : ℕ)
    (u v : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    gluCut ℓ δ h0 hmono hβ ι a m (pairMk m u v) =
      pairMk m
        (fun i => mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m))
          (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))
        (fun i => mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m))
          (shH (-glLength a) (-glTwist a) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine (gluCut_fst hβ a m _ i).trans ?_
    change cutPP ℓ δ h0 hmono (isStep_β3 hβ) a m (qPo ℓ δ h0 hmono m (u i)) +
      cutPN ℓ δ h0 hmono (isStep_gCut hβ) a m (qNo ℓ δ h0 hmono m (v i)) = qPo ℓ δ h0 hmono m _
    beta_reduce
    rw [cutPP_mk _ ha, cutPN_mk _ ha ha', mul_plusRep_pos, map_add]
  · refine (gluCut_snd hβ a m _ i).trans ?_
    change cutNN ℓ δ h0 hmono (isStep_β3 hβ) a m (qNo ℓ δ h0 hmono m (v i)) +
      cutNP ℓ δ h0 hmono (isStep_gCut hβ) a m (qPo ℓ δ h0 hmono m (u i)) = qNo ℓ δ h0 hmono m _
    beta_reduce
    rw [cutNN_mk _ ha, cutNP_mk _ ha ha', mul_plusRep_neg, map_add]

/-- **`β_{-2} · ⊕_a` is a projection.** -/
theorem gluCut_idem {a : ℂ} (ha : ‖a‖ < stepRad 3) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    gluCut ℓ δ h0 hmono hβ ι a m (gluCut ℓ δ h0 hmono hβ ι a m x) =
      gluCut ℓ δ h0 hmono hβ ι a m x := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [gluCut_zero, gluCut_zero]
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [gluCut_mk hβ h ha, gluCut_mk hβ h ha]
  simp only [plusRep_mul]

/-- **The family `a ↦ β_{-2} · ⊕_a` is in the class `IsScFam n`** for every `n`. -/
theorem isScFam_gluCut (n : ℕ) :
    IsScFam n ℂ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) (Metric.ball 0 (stepRad 3))
      (gluCut ℓ δ h0 hmono hβ ι) := by
  have hs : Metric.ball (0 : ℂ) (stepRad 3) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (stepRad_le 3)
  have h1 := isScFam_vec (ι := ι) ((isScFam_cutPP (ℓ := ℓ) (h0 := h0) (hmono := hmono)
    (isStep_β3 hβ) n).mono hs)
  have h2 := isScFam_vec (ι := ι) (isScFam_cutPN (ℓ := ℓ) (h0 := h0) (hmono := hmono)
    (isStep_gCut hβ) n)
  have h3 := isScFam_vec (ι := ι) ((isScFam_cutNN (ℓ := ℓ) (h0 := h0) (hmono := hmono)
    (isStep_β3 hβ) n).mono hs)
  have h4 := isScFam_vec (ι := ι) (isScFam_cutNP (ℓ := ℓ) (h0 := h0) (hmono := hmono)
    (isStep_gCut hβ) n)
  exact isScFam_block h1 h2 h3 h4

/-- **`(a, h) ↦ β_{-2} · ⊕_a(h)` is sc-smooth**, `a = 0` included. -/
theorem isScSmooth_gluCut :
    IsScSmooth (famDom (pairSc ℓ δ h0 hmono ι) (Metric.ball (0 : ℂ) (stepRad 3)))
      (famMap (gluCut ℓ δ h0 hmono hβ ι)) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => isScFam_gluCut hβ n

/-- The same for the levels `H^{ℓ+m+1,δ_{m+1}}` (the filtration `i = 1` of the strong bundles). -/
theorem isScSmooth_gluCut_shift :
    IsScSmooth (famDom (pairSc ℓ δ h0 hmono ι).shift (Metric.ball (0 : ℂ) (stepRad 3)))
      (famMap fun a => (gluCut ℓ δ h0 hmono hβ ι a).shift) :=
  isScSmooth_shift Metric.isOpen_ball fun n => isScFam_gluCut hβ n

/-- The form used at an orbit, on `|a| < 1/4`: for sc-smooth `α` and `h` the map
`x ↦ β_{-2} · ⊕_{α(x)}(h(x))` is sc-smooth. -/
theorem isScSmooth_gluCut_comp {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U)
    {α : E 0 → ℂ} {h : E 0 → (pairSc ℓ δ h0 hmono ι) 0}
    (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α)
    (hh : IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U h) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4) :
    IsScSmooth (E := E) (F := pairSc ℓ δ h0 hmono ι) U
      (fun x => gluCut ℓ δ h0 hmono hβ ι (α x) 0 (h x)) :=
  isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_gluCut hβ n) hα hh fun x hx =>
    ball_quarter_subset (by norm_num) (by simpa using hαB x hx)

end Op

end SFT
