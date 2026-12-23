import GWMemoir.P1Wt1

/-!
# The adjusted target change for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorems 2.49, 2.50,
pp. 49–52) and Theorem 1.7 (p. 5: any strictly increasing sequence `0 < δ₀ < δ₁ < … < 2π`), for
the transitions between the nodal charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The adjusted target change `Ξ(a, ξ)` of `GWMemoir.P1NN65` is built with an exponent `κ` for all
levels, which asks `2κ < δ₀` and `δ_m ≤ D < 4κ` (`P1ndtWt`), so `sup δ_m < 2 δ₀`.  Its values do not
depend on `κ`, because the window map is quadratic in the scaled difference
(`p1wt_val_XiU`, `p1wt_val_XiV`).  For an arbitrary sequence `δ` with `0 < δ₀` the map is therefore
defined through an auxiliary sequence, and its sc-smoothness is read off level by level:

* `p1wtNar δ m`: a sequence with `δ'_m = δ_m`, `δ'_n ≤ δ_n` for `n ≥ m`, satisfying `P1ndtWt`;
* `P1wtWt δ κ D`: the condition `0 < δ₀` (the arguments `κ`, `D` play no role; they are kept so that
  the statements have the form of those with `P1ndtWt`);
* `p1wtXi`: the adjusted target change for `δ`;
* **`p1wt_isScSmooth_Xi`**: it is sc-smooth on `{|a| < 1/2} × D₂`, including `a = 0`
  (`p1wt_isSck_of_cmp`);
* `p1wt_Xi_zero`, `p1wt_Xi_Cv`, **`p1wt_glue_Xi`**: the value at `a = 0`, the constants, and the
  glued identity `⊕_a Ξ(a, ξ) = G ∘ ⊕_a ξ`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The values do not depend on the exponent -/

section Values

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- The window function is quadratic in the entries `2`, `3`. -/
lemma p1wt_Ft_scale (k : Fin 2) {E L : ℝ} (hEL : L * E ^ 2 = 1) {z z' : Fin 10 → ℝ}
    (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) (h2 : z 2 = E * z' 2) (h3 : z 3 = E * z' 3)
    (h4 : z 4 = z' 4) (h5 : z 5 = z' 5) (h6 : z 6 = z' 6) (h7 : z 7 = z' 7) (h8 : z 8 = z' 8)
    (h9 : z 9 = z' 9) : L * p1ndtFt G k z = p1ndtFt G k z' := by
  simp only [p1ndtFt, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Fin.sum_univ_two, p1ndtV_zero,
    p1ndtV_one]
  linear_combination (z' 0 * (z' 2 * z' 2 * p1ndtB (fun x => G x k) 0 0 ((z' 1,
      p1ndtV (z' 4) (z' 5) + p1ndtV (z' 8) (z' 9) + z' 1 • (p1ndtV (z' 6) (z' 7) -
        p1ndtV (z' 8) (z' 9))), p1ndtV (z' 6) (z' 7) - p1ndtV (z' 8) (z' 9)) +
    z' 2 * z' 3 * p1ndtB (fun x => G x k) 0 1 ((z' 1,
      p1ndtV (z' 4) (z' 5) + p1ndtV (z' 8) (z' 9) + z' 1 • (p1ndtV (z' 6) (z' 7) -
        p1ndtV (z' 8) (z' 9))), p1ndtV (z' 6) (z' 7) - p1ndtV (z' 8) (z' 9)) +
    (z' 3 * z' 2 * p1ndtB (fun x => G x k) 1 0 ((z' 1,
      p1ndtV (z' 4) (z' 5) + p1ndtV (z' 8) (z' 9) + z' 1 • (p1ndtV (z' 6) (z' 7) -
        p1ndtV (z' 8) (z' 9))), p1ndtV (z' 6) (z' 7) - p1ndtV (z' 8) (z' 9)) +
    z' 3 * z' 3 * p1ndtB (fun x => G x k) 1 1 ((z' 1,
      p1ndtV (z' 4) (z' 5) + p1ndtV (z' 8) (z' 9) + z' 1 • (p1ndtV (z' 6) (z' 7) -
        p1ndtV (z' 8) (z' 9))), p1ndtV (z' 6) (z' 7) - p1ndtV (z' 8) (z' 9))))) * hEL

/-- **The window input without the exponent**: `(χ, βψ, ŵ₀, ŵ₁, c₀, c₁, û₀, û₁, v̂₀, v̂₁)` with
`ŵ = û − v̂`, at a point `p` of the window. -/
def p1wtZ (β : ℝ → ℝ) (R ϑ : ℝ) (c : Fin 2 → ℝ) (U V : Fin 2 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Fin 10 → ℝ :=
  ![p1ndtChi p.1, β p.1 * p1ndtPsi p.1,
    p1ndtPsi p.1 * U 0 (Neck.shT (-(R / 2)) 0 p) - p1ndtPsi p.1 * V 0 (Neck.shT (R / 2) ϑ p),
    p1ndtPsi p.1 * U 1 (Neck.shT (-(R / 2)) 0 p) - p1ndtPsi p.1 * V 1 (Neck.shT (R / 2) ϑ p),
    c 0, c 1,
    p1ndtPsi p.1 * U 0 (Neck.shT (-(R / 2)) 0 p), p1ndtPsi p.1 * U 1 (Neck.shT (-(R / 2)) 0 p),
    p1ndtPsi p.1 * V 0 (Neck.shT (R / 2) ϑ p), p1ndtPsi p.1 * V 1 (Neck.shT (R / 2) ϑ p)]

lemma p1wt_Ct_four (c : Fin 2 → ℝ) : p1ndtCt c 4 = c 0 := rfl
lemma p1wt_Ct_five (c : Fin 2 → ℝ) : p1ndtCt c 5 = c 1 := rfl
lemma p1wt_Z_four (β : ℝ → ℝ) (R ϑ : ℝ) (c : Fin 2 → ℝ) (U V : Fin 2 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p1wtZ β R ϑ c U V p 4 = c 0 := rfl
lemma p1wt_Z_five (β : ℝ → ℝ) (R ϑ : ℝ) (c : Fin 2 → ℝ) (U V : Fin 2 → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p1wtZ β R ϑ c U V p 5 = c 1 := rfl

variable (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1ndtWt δ κ D)

/-- The values of the plus sides, as functions. -/
abbrev p1wtUf (ξ : (p1ndtD2 δ h0 hmono) 0) : Fin 2 → ℝ × ℝ → ℝ :=
  fun m => H.val (p1ndtUv δ h0 hmono 0 ξ m)

/-- The values of the minus sides, as functions. -/
abbrev p1wtVf (ξ : (p1ndtD2 δ h0 hmono) 0) : Fin 2 → ℝ × ℝ → ℝ :=
  fun m => H.val (p1ndtVv δ h0 hmono 0 ξ m)

variable {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
include ha ha'

/-- **The scaled window map does not depend on the exponent.** -/
lemma p1wt_val_Mk (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    ∀ᵐ p ∂cyl, Real.exp (-(2 * κ) * glLength a) *
        H.val (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k) p =
      p1ndtFt G k (p1wtZ β (glLength a) (glTwist a) (p1ndtCv δ h0 hmono 0 ξ)
        (p1wtUf δ h0 hmono ξ) (p1wtVf δ h0 hmono ξ) p) := by
  have hq : p1ndtT δ h0 hmono hW a 0 ξ =
      (p1ndtCv δ h0 hmono 0 ξ, p1ndtExt2 δ h0 hmono hW a 0 ξ) := p1ndtT_apply δ h0 hmono hW a ξ
  filter_upwards [p1ndt_val_Mk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k,
    p1ndt_val_Rt hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ).2,
    p1ndt_val_Ext2 δ h0 hmono hW ha ha' ξ] with p e3 e4 e5
  rw [e3]
  refine p1wt_Ft_scale k (p1ndt_exp_EL κ (glLength a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Pi.add_apply]; rw [e4.1]; exact zero_add _
  · simp only [Pi.add_apply]; rw [e4.2.1]; exact zero_add _
  · simp only [Pi.add_apply]
    rw [hq]
    refine (zero_add _).trans ((e5 0).1.trans ?_)
    simp only [p1wtZ, p1wtUf, p1wtVf, Matrix.cons_val]
    ring
  · simp only [Pi.add_apply]
    rw [hq]
    refine (zero_add _).trans ((e5 1).1.trans ?_)
    simp only [p1wtZ, p1wtUf, p1wtVf, Matrix.cons_val]
    ring
  · simp only [Pi.add_apply]; rw [e4.2.2.1, add_zero, p1wt_Ct_four, hq, p1wt_Z_four]
  · simp only [Pi.add_apply]; rw [e4.2.2.2, add_zero, p1wt_Ct_five, hq, p1wt_Z_five]
  · simp only [Pi.add_apply]; rw [hq]; exact (zero_add _).trans (e5 0).2.1
  · simp only [Pi.add_apply]; rw [hq]; exact (zero_add _).trans (e5 1).2.1
  · simp only [Pi.add_apply]; rw [hq]; exact (zero_add _).trans (e5 0).2.2
  · simp only [Pi.add_apply]; rw [hq]; exact (zero_add _).trans (e5 1).2.2

/-- **The plus side of `Ξ(a, ξ)`**, without the exponent. -/
theorem p1wt_val_XiU (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    ∀ᵐ y ∂cyl, H.val (p1ndtUv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k) y =
      (G (p1ndtCv δ h0 hmono 0 ξ + fun m => p1wtUf δ h0 hmono ξ m y) k -
        G (p1ndtCv δ h0 hmono 0 ξ) k) +
      p1ndtFt G k (p1wtZ β (glLength a) (glTwist a) (p1ndtCv δ h0 hmono 0 ξ)
        (p1wtUf δ h0 hmono ξ) (p1wtVf δ h0 hmono ξ) (Neck.shT (glLength a / 2) 0 y)) := by
  rw [p1ndt_Xi_Uv]
  filter_upwards [val_add_ae (p1ndtUv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k)
      (p1ndtPF δ h0 hmono hW a (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)),
    p1ndt_val_SU hG δ h0 hmono ξ k,
    p1ndt_val_FP δ h0 hmono hW ha ha'
      (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k),
    (Neck.measurePreserving_shT (glLength a / 2) 0).quasiMeasurePreserving.ae
      (p1wt_val_Mk hG hβ δ h0 hmono hW ha ha' ξ k)] with y e1 e2 e3 e4
  rw [e1, e2, ← e4]
  erw [e3]

/-- **The minus side of `Ξ(a, ξ)`**, without the exponent. -/
theorem p1wt_val_XiV (ξ : (p1ndtD2 δ h0 hmono) 0) (k : Fin 2) :
    ∀ᵐ y ∂cyl, H.val (p1ndtVv δ h0 hmono 0 (p1ndtXi hG hβ δ h0 hmono hW (a, ξ)) k) y =
      (G (p1ndtCv δ h0 hmono 0 ξ + fun m => p1wtVf δ h0 hmono ξ m y) k -
        G (p1ndtCv δ h0 hmono 0 ξ) k) +
      p1ndtFt G k (p1wtZ β (glLength a) (glTwist a) (p1ndtCv δ h0 hmono 0 ξ)
        (p1wtUf δ h0 hmono ξ) (p1wtVf δ h0 hmono ξ)
        (Neck.shT (-(glLength a / 2)) (-glTwist a) y)) := by
  rw [p1ndt_Xi_Vv]
  filter_upwards [val_add_ae (p1ndtVv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k)
      (p1ndtMF δ h0 hmono hW a (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k)),
    p1ndt_val_SV hG δ h0 hmono ξ k,
    p1ndt_val_FM δ h0 hmono hW ha ha'
      (p1ndtMk hG hβ δ h0 hmono (p1ndtT δ h0 hmono hW a 0 ξ) k),
    (Neck.measurePreserving_shT (-(glLength a / 2)) (-glTwist a)).quasiMeasurePreserving.ae
      (p1wt_val_Mk hG hβ δ h0 hmono hW ha ha' ξ k)] with y e1 e2 e3 e4
  rw [e1, e2, ← e4]
  erw [e3]

end Values

/-! ## 2. Node pairs for two sequences of weights -/

section Pairs

/-- **Equal values**: node pairs `ξ₁`, `ξ₂` for two sequences of weights with the same constants and
the same functions. -/
structure P1wtSame {δ₁ δ₂ : ℕ → ℝ} {h₁ : 0 ≤ δ₁ 0} {h₂ : 0 ≤ δ₂ 0} {hm₁ : StrictMono δ₁}
    {hm₂ : StrictMono δ₂} {m n : ℕ} (ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) m) (ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) n) :
    Prop where
  c : p1ndtCv δ₁ h₁ hm₁ m ξ₁ = p1ndtCv δ₂ h₂ hm₂ n ξ₂
  U : ∀ k, H.val (p1ndtUv δ₁ h₁ hm₁ m ξ₁ k) = H.val (p1ndtUv δ₂ h₂ hm₂ n ξ₂ k)
  V : ∀ k, H.val (p1ndtVv δ₁ h₁ hm₁ m ξ₁ k) = H.val (p1ndtVv δ₂ h₂ hm₂ n ξ₂ k)

variable {δ₁ δ₂ δ₃ : ℕ → ℝ} {h₁ : 0 ≤ δ₁ 0} {h₂ : 0 ≤ δ₂ 0} {h₃ : 0 ≤ δ₃ 0}
  {hm₁ : StrictMono δ₁} {hm₂ : StrictMono δ₂} {hm₃ : StrictMono δ₃} {m n l : ℕ}

lemma P1wtSame.symm {ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) m} {ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) n}
    (h : P1wtSame ξ₁ ξ₂) : P1wtSame ξ₂ ξ₁ :=
  ⟨h.c.symm, fun k => (h.U k).symm, fun k => (h.V k).symm⟩

lemma P1wtSame.trans {ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) m} {ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) n}
    {ξ₃ : (p1ndtD2 δ₃ h₃ hm₃) l} (h : P1wtSame ξ₁ ξ₂) (h' : P1wtSame ξ₂ ξ₃) : P1wtSame ξ₁ ξ₃ :=
  ⟨h.c.trans h'.c, fun k => (h.U k).trans (h'.U k), fun k => (h.V k).trans (h'.V k)⟩

/-- Node pairs for one sequence with equal values are equal. -/
lemma P1wtSame.eq {ξ₁ ξ₂ : (p1ndtD2 δ₁ h₁ hm₁) m} (h : P1wtSame ξ₁ ξ₂) : ξ₁ = ξ₂ := by
  refine Prod.ext (Prod.ext (congrFun h.c 0) (Prod.ext ?_ ?_))
    (Prod.ext (congrFun h.c 1) (Prod.ext ?_ ?_))
  · exact valCLM_injective (h.U 0)
  · exact valCLM_injective (h.V 0)
  · exact valCLM_injective (h.U 1)
  · exact valCLM_injective (h.V 1)

/-- The inclusion of a level into the base level keeps the values. -/
lemma p1wt_same_toBase (ξ : (p1ndtD2 δ₁ h₁ hm₁) m) :
    P1wtSame ((p1ndtD2 δ₁ h₁ hm₁).toBase m ξ) ξ :=
  ⟨p1ndt_toBase_Cv δ₁ h₁ hm₁ m ξ,
    fun k => by rw [p1ndt_toBase_Uv]; exact val_toBaseOff 3 δ₁ h₁ hm₁ m _,
    fun k => by rw [p1ndt_toBase_Vv]; exact val_toBaseOff 3 δ₁ h₁ hm₁ m _⟩

/-- **The inclusion of node pairs** of level `n` for `δ₂ n ≤ δ₁ n`. -/
def p1wtJ (h₁ : 0 ≤ δ₁ 0) (hm₁ : StrictMono δ₁) (h₂ : 0 ≤ δ₂ 0) (hm₂ : StrictMono δ₂) (n : ℕ)
    (h : δ₂ n ≤ δ₁ n) : (p1ndtD2 δ₁ h₁ hm₁) n →L[ℝ] (p1ndtD2 δ₂ h₂ hm₂) n :=
  let j : H (3 + n) (δ_nonneg δ₁ h₁ hm₁ n) →L[ℝ] H (3 + n) (δ_nonneg δ₂ h₂ hm₂ n) :=
    inclH _ _ le_rfl h
  let j₁ : ℝ × (H (3 + n) (δ_nonneg δ₁ h₁ hm₁ n) × H (3 + n) (δ_nonneg δ₁ h₁ hm₁ n)) →L[ℝ]
      ℝ × (H (3 + n) (δ_nonneg δ₂ h₂ hm₂ n) × H (3 + n) (δ_nonneg δ₂ h₂ hm₂ n)) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (j.prodMap j)
  j₁.prodMap j₁

lemma p1wt_same_J (h : δ₂ n ≤ δ₁ n) (ξ : (p1ndtD2 δ₁ h₁ hm₁) n) :
    P1wtSame (p1wtJ h₁ hm₁ h₂ hm₂ n h ξ) ξ :=
  ⟨by funext k; fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl,
    fun k => by fin_cases k <;> rfl⟩

/-- The inclusions of the levels keep the values. -/
lemma p1wt_same_incl (ξ : (p1ndtD2 δ₁ h₁ hm₁) (n + 1)) :
    P1wtSame ((p1ndtD2 δ₁ h₁ hm₁).incl n ξ) ξ :=
  ⟨by funext k; fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl,
    fun k => by fin_cases k <;> rfl⟩

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The sidewise target change depends only on the values. -/
lemma p1wt_same_S {ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) 0} {ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) 0}
    (h : P1wtSame ξ₁ ξ₂) :
    P1wtSame (p1ndtS hG δ₁ h₁ hm₁ ξ₁) (p1ndtS hG δ₂ h₂ hm₂ ξ₂) := by
  refine ⟨?_, fun k => Lp.ext ?_, fun k => Lp.ext ?_⟩
  · have e : ∀ {δ : ℕ → ℝ} {h : 0 ≤ δ 0} {hm : StrictMono δ} (ξ : (p1ndtD2 δ h hm) 0),
        p1ndtCv δ h hm 0 (p1ndtS hG δ h hm ξ) = G (p1ndtCv δ h hm 0 ξ) := fun ξ => by
      funext k; fin_cases k <;> rfl
    rw [e, e, h.c]
  · filter_upwards [p1ndt_val_SU hG δ₁ h₁ hm₁ ξ₁ k, p1ndt_val_SU hG δ₂ h₂ hm₂ ξ₂ k] with x e1 e2
    rw [e1, e2, h.c]
    simp only [h.U]
  · filter_upwards [p1ndt_val_SV hG δ₁ h₁ hm₁ ξ₁ k, p1ndt_val_SV hG δ₂ h₂ hm₂ ξ₂ k] with x e1 e2
    rw [e1, e2, h.c]
    simp only [h.V]

/-- **The adjusted target change depends only on the values**, not on the weights nor on the
exponents. -/
theorem p1wt_same_Xi {κ₁ D₁ κ₂ D₂ : ℝ} (hW₁ : P1ndtWt δ₁ κ₁ D₁) (hW₂ : P1ndtWt δ₂ κ₂ D₂)
    {a : ℂ} (ha : a ∈ p1ndtBall) {ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) 0} {ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) 0}
    (h : P1wtSame ξ₁ ξ₂) :
    P1wtSame (p1ndtXi hG hβ δ₁ h₁ hm₁ hW₁ (a, ξ₁)) (p1ndtXi hG hβ δ₂ h₂ hm₂ hW₂ (a, ξ₂)) := by
  by_cases h0 : a = 0
  · subst h0
    rw [p1ndt_Xi_zero, p1ndt_Xi_zero]
    exact p1wt_same_S hG h
  have ha' : ‖a‖ < 1 / 2 := ha
  have eU : p1wtUf δ₁ h₁ hm₁ ξ₁ = p1wtUf δ₂ h₂ hm₂ ξ₂ := funext fun k => by
    simp only [p1wtUf, h.U]
  have eV : p1wtVf δ₁ h₁ hm₁ ξ₁ = p1wtVf δ₂ h₂ hm₂ ξ₂ := funext fun k => by
    simp only [p1wtVf, h.V]
  refine ⟨by rw [p1ndt_Xi_Cv, p1ndt_Xi_Cv, h.c], fun k => Lp.ext ?_, fun k => Lp.ext ?_⟩
  · filter_upwards [p1wt_val_XiU hG hβ δ₁ h₁ hm₁ hW₁ h0 ha' ξ₁ k,
      p1wt_val_XiU hG hβ δ₂ h₂ hm₂ hW₂ h0 ha' ξ₂ k] with y e1 e2
    rw [e1, e2, h.c, eU, eV]
  · filter_upwards [p1wt_val_XiV hG hβ δ₁ h₁ hm₁ hW₁ h0 ha' ξ₁ k,
      p1wt_val_XiV hG hβ δ₂ h₂ hm₂ hW₂ h0 ha' ξ₂ k] with y e1 e2
    rw [e1, e2, h.c, eU, eV]

/-- The glued representative depends only on the values. -/
lemma p1wt_same_Gl (R ϑ : ℝ) {ξ₁ : (p1ndtD2 δ₁ h₁ hm₁) 0} {ξ₂ : (p1ndtD2 δ₂ h₂ hm₂) 0}
    (h : P1wtSame ξ₁ ξ₂) (k : Fin 2) (x : ℝ × ℝ) :
    p1ndtGl β δ₁ h₁ hm₁ R ϑ ξ₁ k x = p1ndtGl β δ₂ h₂ hm₂ R ϑ ξ₂ k x := by
  simp only [p1ndtGl, h.c, h.U, h.V]

end Pairs

/-! ## 3. The auxiliary sequences -/

section Nar

/-- The step of the auxiliary sequence. -/
def p1wtEps (δ : ℕ → ℝ) (m : ℕ) : ℝ := min (δ (m + 1) - δ m) (δ m / 8)

/-- **The auxiliary sequence at level `m`**: `δ'_n = δ_m + ε (1/(m+1) − 1/(n+1))`. -/
def p1wtNar (δ : ℕ → ℝ) (m n : ℕ) : ℝ :=
  δ m + p1wtEps δ m * (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1))

variable {δ : ℕ → ℝ}

lemma p1wtNar_self (δ : ℕ → ℝ) (m : ℕ) : p1wtNar δ m m = δ m := by simp [p1wtNar]

lemma p1wt_pos (h0 : 0 < δ 0) (hm : StrictMono δ) (m : ℕ) : 0 < δ m :=
  h0.trans_le (hm.monotone m.zero_le)

lemma p1wtEps_pos (h0 : 0 < δ 0) (hm : StrictMono δ) (m : ℕ) : 0 < p1wtEps δ m :=
  lt_min (sub_pos.2 (hm m.lt_succ_self)) (by have := p1wt_pos h0 hm m; positivity)

lemma p1wt_inv_bd (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩

lemma p1wtNar_mono (h0 : 0 < δ 0) (hm : StrictMono δ) (m : ℕ) : StrictMono (p1wtNar δ m) := by
  intro i j hij
  have h : 1 / ((j : ℝ) + 1) < 1 / ((i : ℝ) + 1) := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hε := p1wtEps_pos h0 hm m
  simp only [p1wtNar]
  nlinarith

lemma p1wtNar_bd (h0 : 0 < δ 0) (hm : StrictMono δ) (m n : ℕ) :
    7 / 8 * δ m ≤ p1wtNar δ m n ∧ p1wtNar δ m n ≤ 9 / 8 * δ m := by
  have hε := p1wtEps_pos h0 hm m
  have hε' : p1wtEps δ m ≤ δ m / 8 := min_le_right _ _
  obtain ⟨a1, a2⟩ := p1wt_inv_bd m
  obtain ⟨b1, b2⟩ := p1wt_inv_bd n
  simp only [p1wtNar]
  constructor <;> nlinarith

lemma p1wtNar_nonneg (h0 : 0 < δ 0) (hm : StrictMono δ) (m : ℕ) : 0 ≤ p1wtNar δ m 0 := by
  have := (p1wtNar_bd h0 hm m 0).1
  have := p1wt_pos h0 hm m
  linarith

/-- The auxiliary sequence lies below `δ` from level `m` on. -/
lemma p1wtNar_le (h0 : 0 < δ 0) (hm : StrictMono δ) {m n : ℕ} (h : m ≤ n) :
    p1wtNar δ m n ≤ δ n := by
  rcases h.eq_or_lt with rfl | h
  · exact (p1wtNar_self δ m).le
  · have hε := p1wtEps_pos h0 hm m
    have hε' : p1wtEps δ m ≤ δ (m + 1) - δ m := min_le_left _ _
    have hn : δ (m + 1) ≤ δ n := hm.monotone h
    obtain ⟨a1, a2⟩ := p1wt_inv_bd m
    obtain ⟨b1, b2⟩ := p1wt_inv_bd n
    simp only [p1wtNar]
    nlinarith

/-- **The auxiliary sequences satisfy the condition on the weights** of `GWMemoir.P1NN63`. -/
theorem p1wtNar_wt (h0 : 0 < δ 0) (hm : StrictMono δ) (m : ℕ) :
    P1ndtWt (p1wtNar δ m) (3 / 8 * δ m) (9 / 8 * δ m) := by
  have := p1wt_pos h0 hm m
  exact ⟨by positivity, by linarith [(p1wtNar_bd h0 hm m 0).1], fun n => (p1wtNar_bd h0 hm m n).2,
    by linarith⟩

end Nar

/-! ## 4. The adjusted target change for every sequence -/

/-- **The condition on the weights** for the general construction: `0 < δ₀`.  The arguments `κ`, `D`
are those of `P1ndtWt` and play no role. -/
structure P1wtWt (δ : ℕ → ℝ) (κ D : ℝ) : Prop where
  pos : 0 < δ 0

/-- **The adjusted target change** for a sequence `δ` with `0 < δ₀`, through the auxiliary sequence
at level `0`, which has the same level `0`. -/
def p1wtXi {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1wtWt δ κ D)
    (p : ((ScBanach.const ℂ).prod (p1ndtD2 δ h0 hmono)) 0) : (p1ndtD2 δ h0 hmono) 0 :=
  p1wtJ (p1wtNar_nonneg hW.pos hmono 0) (p1wtNar_mono hW.pos hmono 0) h0 hmono 0
      (p1wtNar_self δ 0).ge
    (p1ndtXi hG hβ (p1wtNar δ 0) (p1wtNar_nonneg hW.pos hmono 0) (p1wtNar_mono hW.pos hmono 0)
      (p1wtNar_wt hW.pos hmono 0)
      (p.1, p1wtJ h0 hmono (p1wtNar_nonneg hW.pos hmono 0) (p1wtNar_mono hW.pos hmono 0) 0
        (p1wtNar_self δ 0).le p.2))

section Xi

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ D : ℝ} (hW : P1wtWt δ κ D)

/-- `Ξ` has the values of the adjusted target change for every admissible sequence and exponent. -/
lemma p1wt_same_wtXi {δ' : ℕ → ℝ} {h0' : 0 ≤ δ' 0} {hm' : StrictMono δ'} {κ' D' : ℝ}
    (hW' : P1ndtWt δ' κ' D') {a : ℂ} (ha : a ∈ p1ndtBall) {ξ : (p1ndtD2 δ h0 hmono) 0}
    {ξ' : (p1ndtD2 δ' h0' hm') 0} (h : P1wtSame ξ ξ') :
    P1wtSame (p1wtXi hG hβ δ h0 hmono hW (a, ξ)) (p1ndtXi hG hβ δ' h0' hm' hW' (a, ξ')) :=
  (p1wt_same_J _ _).trans (p1wt_same_Xi hG hβ _ hW' ha ((p1wt_same_J _ _).trans h))

/-- **At `a = 0` the adjusted target change is the sidewise one.** -/
theorem p1wt_Xi_zero (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1wtXi hG hβ δ h0 hmono hW ((0 : ℂ), ξ) = p1ndtS hG δ h0 hmono ξ := by
  refine P1wtSame.eq ((p1wt_same_J _ _).trans ?_)
  rw [p1ndt_Xi_zero]
  exact p1wt_same_S hG (p1wt_same_J _ _)

/-- The constants of `Ξ(a, ξ)`. -/
theorem p1wt_Xi_Cv (a : ℂ) (ξ : (p1ndtD2 δ h0 hmono) 0) :
    p1ndtCv δ h0 hmono 0 (p1wtXi hG hβ δ h0 hmono hW (a, ξ)) = G (p1ndtCv δ h0 hmono 0 ξ) := by
  refine (p1wt_same_J _ _).c.trans ?_
  rw [p1ndt_Xi_Cv, (p1wt_same_J _ ξ).c]

/-- **The glued identity** `⊕_a Ξ(a, ξ) = G ∘ ⊕_a ξ` for `0 < |a| < 1/2`. -/
theorem p1wt_glue_Xi {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (ξ : (p1ndtD2 δ h0 hmono) 0)
    (k : Fin 2) :
    (fun x => p1ndtGl β δ h0 hmono (glLength a) (glTwist a)
        (p1wtXi hG hβ δ h0 hmono hW (a, ξ)) k x) =ᵐ[cyl]
      fun x => G (fun j => p1ndtGl β δ h0 hmono (glLength a) (glTwist a) ξ j x) k := by
  have h := p1ndt_glue_Xi hG hβ _ (p1wtNar_nonneg hW.pos hmono 0) (p1wtNar_mono hW.pos hmono 0)
    (p1wtNar_wt hW.pos hmono 0) ha ha'
    (p1wtJ h0 hmono (p1wtNar_nonneg hW.pos hmono 0) (p1wtNar_mono hW.pos hmono 0) 0
      (p1wtNar_self δ 0).le ξ) k
  filter_upwards [h] with x hx
  refine (p1wt_same_Gl _ _ (p1wt_same_J _ _) k x).trans (hx.trans ?_)
  congr 1
  funext j
  exact p1wt_same_Gl _ _ (p1wt_same_J _ _) j x

/-- The comparison of `Ξ` at level `m` with the adjusted target change of the auxiliary sequence. -/
def p1wtXiCmp (n m : ℕ) :
    P1wtCmp (E := (ScBanach.const ℂ).prod (p1ndtD2 δ h0 hmono)) (F := p1ndtD2 δ h0 hmono)
      (famDom (p1ndtD2 δ h0 hmono) p1ndtBall) (p1wtXi hG hβ δ h0 hmono hW) n m where
  E' := (ScBanach.const ℂ).prod (p1ndtD2 (p1wtNar δ m) (p1wtNar_nonneg hW.pos hmono m)
    (p1wtNar_mono hW.pos hmono m))
  F' := p1ndtD2 (p1wtNar δ m) (p1wtNar_nonneg hW.pos hmono m) (p1wtNar_mono hW.pos hmono m)
  U' := famDom _ p1ndtBall
  f' := p1ndtXi hG hβ _ _ _ (p1wtNar_wt hW.pos hmono m)
  hU' := isScDomain_famDom p1ndt_isOpen_ball
  hf' := p1ndt_isScSmooth_Xi hG hβ _ _ _ _ n
  i l h := (ContinuousLinearMap.id ℝ ℂ).prodMap
    (p1wtJ h0 hmono _ _ l (p1wtNar_le hW.pos hmono h))
  incl l h x := by
    refine Prod.ext rfl (P1wtSame.eq ?_)
    exact (p1wt_same_J _ _).trans ((p1wt_same_incl _).trans
      ((p1wt_same_incl _).trans (p1wt_same_J _ _)).symm)
  maps l h x hx := by
    have e := ScBanach.prod_toBase (ScBanach.const ℂ) (p1ndtD2 δ h0 hmono) l x
    have e' := ScBanach.prod_toBase (ScBanach.const ℂ) (p1ndtD2 (p1wtNar δ m)
      (p1wtNar_nonneg hW.pos hmono m) (p1wtNar_mono hW.pos hmono m)) l
      ((ContinuousLinearMap.id ℝ ℂ).prodMap (p1wtJ h0 hmono _ _ l (p1wtNar_le hW.pos hmono h)) x)
    rw [ScBanach.const_toBase] at e e'
    rw [ScBanach.mem_lvlSet] at hx ⊢
    rw [e] at hx
    rw [e']
    exact hx
  q := p1wtJ _ _ h0 hmono m (p1wtNar_self δ m).ge
  eq x hx := by
    set hn := p1wtNar_nonneg hW.pos hmono m
    set hm := p1wtNar_mono hW.pos hmono m
    have e := ScBanach.prod_toBase (ScBanach.const ℂ) (p1ndtD2 δ h0 hmono) m x
    have e' := ScBanach.prod_toBase (ScBanach.const ℂ) (p1ndtD2 (p1wtNar δ m) hn hm) m
      ((ContinuousLinearMap.id ℝ ℂ).prodMap
        (p1wtJ h0 hmono hn hm m (p1wtNar_le hW.pos hmono le_rfl)) x)
    rw [ScBanach.const_toBase] at e e'
    rw [ScBanach.mem_lvlSet, e] at hx
    have hx' : x.1 ∈ p1ndtBall := hx
    have hs := (p1ndt_isScSmooth_Xi hG hβ (p1wtNar δ m) hn hm (p1wtNar_wt hW.pos hmono m)
      0).isSc0.toBase_levelMap (m := m) (x := (ContinuousLinearMap.id ℝ ℂ).prodMap
        (p1wtJ h0 hmono hn hm m (p1wtNar_le hW.pos hmono le_rfl)) x)
      (by rw [ScBanach.mem_lvlSet, e']; exact hx')
    rw [e'] at hs
    refine P1wtSame.eq ((p1wt_same_toBase _).trans ((p1wt_same_J _ _).trans
      ((p1wt_same_toBase _).symm.trans ?_)))
    rw [hs, e]
    exact (p1wt_same_wtXi hG hβ δ h0 hmono hW _ hx' ((p1wt_same_toBase _).trans
      ((p1wt_same_toBase _).trans (p1wt_same_J _ _)).symm)).symm

/-- **The adjusted target change is sc-smooth** on `{|a| < 1/2} × D₂`, across `a = 0`, for every
strictly increasing sequence of weights with `0 < δ₀`. -/
theorem p1wt_isScSmooth_Xi :
    IsScSmooth (E := (ScBanach.const ℂ).prod (p1ndtD2 δ h0 hmono)) (F := p1ndtD2 δ h0 hmono)
      (famDom (p1ndtD2 δ h0 hmono) p1ndtBall) (p1wtXi hG hβ δ h0 hmono hW) :=
  fun n => p1wt_isSck_of_cmp (isScDomain_famDom p1ndt_isOpen_ball)
    (p1wtXiCmp hG hβ δ h0 hmono hW n)

end Xi

end GWMemoir
