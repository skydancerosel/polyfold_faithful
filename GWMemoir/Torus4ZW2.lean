import GWMemoir.Torus4ZW1

/-!
# The hat gluing of forms on `12 | 34` read on `S²`, II: the local forward families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, pp. 49–52), §2.6 (Theorem 2.55, p. 56) and §3.3 (Lemma 3.17, pp. 72–74).

For a form `ν` on the two spheres with sides `ν₁, ν₂` (`zwSide`), the hat gluing `⊕̂_a ν` read on
`S²` through `M_{c(a)}⁻¹` is (`zwHat`)

  `⊕̂_a ν = (M_{c(a)}⁻¹)^* (b_a ν₁ + (1 - b_a) I_a^* ν₂)`,  `b_a = b_{R(a)} ∘ χ`, `I_a(z) = c(a)/z`,

the form counterpart of `nodeSec_G` (`t4k_glue_fwd`).  As for the maps (`t4k_fwdFam_core`), with
`R₀ ≥ R(a) + 4`, `g₀ = b_{R₀} ∘ χ`, `λ_a = e^{π(R(a) - R₀)}`, `D_a = (z ↦ 1/z) ∘ (z ↦ 1/(λ_a z))`,
`T_a = D_a ∘ M_{c(a)}⁻¹`, `V₁ = D_a⁻¹`, `V₂ = I_a ∘ D_a⁻¹` (`zwTm`, `zwV₁`, `zwV₂`):

  `⊕̂_a ν = T_a^*(g₀ · V₁^*(g₀ ν₁)) + T_a^*((1 - g₀) · V₂^*(g₀ ν₂))`   (`zw_hat_eq`).

The forms `g₀ ν_i` are read from the blocks of `ν` by two constant sc-operators (`T4zwTransOut`,
the form counterpart of `T4kTransOut`); the rest are the families of `GWMemoir.Torus4ZW1` and
`GWMemoir.Torus4ZQ3`.

* `zqPull_trans`, `zw_holo_trans`: pull-backs and holomorphy of compositions.
* `zw_cut₁`, `zw_cut₂`: where `b_a ≠ 0`, `g₀ = 1`; where `b_a ≠ 1`, `g₀ ∘ I_a = 1`.
* **`zw_hat_eq`**: the identity above.
* `ZwHatRep a T`: `T` maps the representatives of an anti-linear `ν` to those of `⊕̂_a ν`.
* **`zw_fwd_loc`**: from `T4zwTransOut`, near every `0 < |a₀| < 1/2`, a family in the class
  `IsScFam n` for every `n` with `ZwHatRep a` at every `a` of the family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

/-! ## 1. Compositions -/

section Comp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ} {X : NodalSurface m}

lemma zw_mfderiv_trans (N₁ N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (y : X.S) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y) := by
  rw [Diffeomorph.coe_trans]
  exact mfderiv_comp y (N₂.contMDiff.mdifferentiableAt (by simp))
    (N₁.contMDiff.mdifferentiableAt (by simp))

lemma zw_mfderiv_trans_apply (N₁ N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (y : X.S)
    (v : E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y : E2 →L[ℝ] E2) v =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y) : E2 →L[ℝ] E2)
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y : E2 →L[ℝ] E2) v) := by
  rw [zw_mfderiv_trans]
  rfl

/-- **`(N₂ ∘ N₁)^* = N₁^* N₂^*`.** -/
lemma zqPull_trans (N₁ N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ : Form E X) :
    zqPull (N₁.trans N₂) ξ = zqPull N₁ (zqPull N₂ ξ) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rw [zqPull_apply, zw_mfderiv_trans]
  rfl

/-- **A composition of holomorphic diffeomorphisms is holomorphic.** -/
lemma zw_holo_trans {N₁ N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    (h₁ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ x).comp (X.j.J x) =
      (X.j.J (N₁ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ x))
    (h₂ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ x).comp (X.j.J x) =
      (X.j.J (N₂ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ x)) (x : X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) x).comp (X.j.J x) =
      (X.j.J ((N₁.trans N₂) x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ x : E2 →L[ℝ] E2) (X.j.J x v) =
      X.j.J (N₁ x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ x : E2 →L[ℝ] E2) v) :=
    DFunLike.congr_fun (h₁ x) v
  have e2 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ x) : E2 →L[ℝ] E2) (X.j.J (N₁ x) w) =
      X.j.J (N₂ (N₁ x)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ x) : E2 →L[ℝ] E2) w) :=
    fun w => DFunLike.congr_fun (h₂ (N₁ x)) w
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) x : E2 →L[ℝ] E2) (X.j.J x v) =
    X.j.J (N₂ (N₁ x)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) x : E2 →L[ℝ] E2) v)
  rw [zw_mfderiv_trans_apply, zw_mfderiv_trans_apply, e1]
  exact e2 _

end Comp

/-! ## 2. The hat gluing of forms read on `S²` -/

section Hat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pull-back of a form on `S²` by a diffeomorphism of `S²`. -/
def zwPull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ : Form E sphere3) : Form E sphere3 :=
  zqPull (X := sphere3) N ξ

lemma zwPull_trans (N₁ N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ : Form E sphere3) :
    zwPull (N₁.trans N₂) ξ = zwPull N₁ (zwPull N₂ ξ) :=
  zqPull_trans (X := sphere3) N₁ N₂ ξ

/-- The product of a form on `S²` with a function on `S²`. -/
def zwM (g : S2 → ℝ) (ξ : Form E sphere3) : Form E sphere3 := zwMul (X := sphere3) g ξ

lemma zwPull_zwMul (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (g : S2 → ℝ)
    (ξ : Form E sphere3) :
    zwPull N (zwM g ξ) = zwM (g ∘ N) (zwPull N ξ) :=
  zqPull_zwMul (X := sphere3) N g ξ

lemma zwPull_add (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ η : Form E sphere3) :
    zwPull N (ξ + η) = zwPull N ξ + zwPull N η :=
  zqPull_add (X := sphere3) N ξ η

lemma zwMul_zwMul (g h : S2 → ℝ) (ξ : Form E sphere3) :
    zwM g (zwM h ξ) = zwM (fun y => g y * h y) ξ := by
  funext y
  change g y • h y • ξ y = (g y * h y) • ξ y
  rw [smul_smul]

/-- The side `s` (`inl`, `inr`) of a form on the two spheres, a form on `S²`. -/
def zwSide (ι : S2 → S22) (ν : Form E twoSpheres) : Form E sphere3 := fun y => ν (ι y)

/-- **The hat gluing `⊕̂_a` of a form on the two spheres, read on `S²`**:
`(M_{c(a)}⁻¹)^* (b_a ν₁ + (1 - b_a) I_a^* ν₂)`, `b_a = b_{R(a)} ∘ χ`. -/
def zwHat (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwPull (t4kM a).symm
    (zwM (t4kG (glLength a)) (zwSide Sum.inl ν) +
      zwM (fun z => 1 - t4kG (glLength a) z) (zwPull (t4kI a) (zwSide Sum.inr ν)))

lemma zwSide_sub (ι : S2 → S22) (ν ν' : Form E twoSpheres) :
    zwSide ι (ν - ν') = zwSide ι ν - zwSide ι ν' := rfl

/-- Where `b_a ≠ 0`, `b_{R₀} = 1` (`R(a) + 4 ≤ R₀`). -/
lemma zw_cut₁ {a : ℂ} {R₀ : ℝ} (hR : glLength a + 4 ≤ R₀) {z : S2}
    (hb : t4kG (glLength a) z ≠ 0) : t4kG R₀ z = 1 := by
  by_cases h1 : z = -pt 2
  · rw [h1, t4kG_neg]
  · rw [t4kG_of h1] at hb ⊢
    exact t4k_cut_one hR hb

/-- Where `b_a ≠ 1`, `b_{R₀} ∘ I_a = 1` (`R(a) + 4 ≤ R₀`). -/
lemma zw_cut₂ {a : ℂ} (ha : a ∈ t4kΛ) {R₀ : ℝ} (hR : glLength a + 4 ≤ R₀) {z : S2}
    (hb : t4kG (glLength a) z ≠ 1) : t4kG R₀ (t4kI a z) = 1 := by
  by_cases h1 : z = -pt 2
  · exact absurd (by rw [h1, t4kG_neg]) hb
  by_cases h2 : nodeU_chart z = 0
  · have hz : z = pt 2 := (nodeSa_chi_eq_zero_iff h1).1 h2
    rw [hz, t4kI_pt2 ha, t4kG_neg]
  · rw [t4kI_of ha h1 h2, t4kG_of (nodeSa_chi_symm_ne _), nodeSa_chi_chi_symm]
    rw [t4kG_of h1] at hb
    exact t4k_cut_one' hR (nodeSa_norm_c a) h2 hb

/-- `T_a = D_a ∘ M_{c(a)}⁻¹`. -/
def zwTm (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  ((t4kM κ).symm.trans (t4kK ψ R₀ κ)).trans (t4kJ κ)

/-- `V₁ = D_a⁻¹`. -/
def zwV₁ (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (t4kJ κ).trans (t4kK ψ R₀ κ)

/-- `V₂ = I_a ∘ D_a⁻¹`. -/
def zwV₂ (ψ : ℂ → ℝ) (R₀ : ℝ) (κ : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (zwV₁ ψ R₀ κ).trans (t4kI κ)

variable {ψ : ℂ → ℝ} {R₀ : ℝ} {a : ℂ}

lemma zw_V₁_Tm (y : S2) : zwV₁ ψ R₀ a (zwTm ψ R₀ a y) = (t4kM a).symm y := by
  have hKK : ∀ z, t4kK ψ R₀ a (t4kK ψ R₀ a z) = z := fun z => by
    rw [t4kK_apply, t4kK_apply]; exact t4k_inv_invol one_ne_zero (t4kLam_ne ψ R₀ a) z
  have hJJ : ∀ z, t4kJ a (t4kJ a z) = z := fun z => by
    rw [t4kJ_apply, t4kJ_apply]; exact t4k_inv_invol one_ne_zero one_ne_zero z
  change t4kK ψ R₀ a (t4kJ a (t4kJ a (t4kK ψ R₀ a ((t4kM a).symm y)))) = _
  rw [hJJ, hKK]

/-- `V₁ ∘ T_a = M_{c(a)}⁻¹`. -/
lemma zw_Tm_V₁ : (zwTm ψ R₀ a).trans (zwV₁ ψ R₀ a) = (t4kM a).symm :=
  Diffeomorph.ext fun y => zw_V₁_Tm y

/-- `V₂ ∘ T_a = I_a ∘ M_{c(a)}⁻¹`. -/
lemma zw_Tm_V₂ : (zwTm ψ R₀ a).trans (zwV₂ ψ R₀ a) = (t4kM a).symm.trans (t4kI a) :=
  Diffeomorph.ext fun y => by
    change t4kI a (zwV₁ ψ R₀ a (zwTm ψ R₀ a y)) = t4kI a ((t4kM a).symm y)
    rw [zw_V₁_Tm]

/-- `g₀ ∘ T_a = b_a ∘ M_{c(a)}⁻¹`. -/
lemma zw_G_Tm (hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ))
    (y : S2) : t4kG R₀ (zwTm ψ R₀ a y) = t4kG (glLength a) ((t4kM a).symm y) := by
  change t4kG R₀ (t4kJ a (t4kK ψ R₀ a ((t4kM a).symm y))) = _
  rw [t4kJ_apply, t4kK_apply, hlam]
  exact t4kG_scale _ _ _

/-- **The hat gluing read on `S²` through the Möbius families**: for `R(a) + 4 ≤ R₀` and
`λ_a = e^{π(R(a) - R₀)}`,
`⊕̂_a ν = T_a^*(g₀ · V₁^*(g₀ ν₁)) + T_a^*((1 - g₀) · V₂^*(g₀ ν₂))`, `g₀ = b_{R₀} ∘ χ`. -/
theorem zw_hat_eq (ha : a ∈ t4kΛ) (hR : glLength a + 4 ≤ R₀)
    (hlam : t4kLam ψ R₀ a = ((Real.exp (Real.pi * (glLength a - R₀)) : ℝ) : ℂ))
    (ν : Form E twoSpheres) :
    zwPull (zwTm ψ R₀ a) (zwM (t4kG R₀)
        (zwPull (zwV₁ ψ R₀ a) (zwM (t4kG R₀) (zwSide Sum.inl ν)))) +
      zwPull (zwTm ψ R₀ a) (zwM (fun y => 1 - t4kG R₀ y)
        (zwPull (zwV₂ ψ R₀ a) (zwM (t4kG R₀) (zwSide Sum.inr ν)))) =
      zwHat a ν := by
  rw [zwHat, zwPull_add, zwPull_zwMul (t4kM a).symm, zwPull_zwMul (t4kM a).symm,
    ← zwPull_trans (t4kM a).symm (t4kI a), ← zw_Tm_V₂ (ψ := ψ) (R₀ := R₀),
    ← zw_Tm_V₁ (ψ := ψ) (R₀ := R₀), zwPull_zwMul (zwV₁ ψ R₀ a), zwPull_zwMul (zwV₂ ψ R₀ a),
    zwMul_zwMul, zwMul_zwMul, zwPull_zwMul (zwTm ψ R₀ a), zwPull_zwMul (zwTm ψ R₀ a),
    ← zwPull_trans, ← zwPull_trans]
  congr 2
  · funext y
    change t4kG R₀ (zwTm ψ R₀ a y) * t4kG R₀ (zwV₁ ψ R₀ a (zwTm ψ R₀ a y)) =
      t4kG (glLength a) (((zwTm ψ R₀ a).trans (zwV₁ ψ R₀ a)) y)
    rw [zw_Tm_V₁, zw_G_Tm hlam, zw_V₁_Tm]
    by_cases hb : t4kG (glLength a) ((t4kM a).symm y) = 0
    · rw [hb, zero_mul]
    · rw [zw_cut₁ hR hb, mul_one]
  · funext y
    change (1 - t4kG R₀ (zwTm ψ R₀ a y)) * t4kG R₀ (zwV₂ ψ R₀ a (zwTm ψ R₀ a y)) =
      1 - t4kG (glLength a) (((zwTm ψ R₀ a).trans (zwV₁ ψ R₀ a)) y)
    rw [zw_Tm_V₁, zw_G_Tm hlam]
    have e : zwV₂ ψ R₀ a (zwTm ψ R₀ a y) = t4kI a ((t4kM a).symm y) := by
      change t4kI a (zwV₁ ψ R₀ a (zwTm ψ R₀ a y)) = _
      rw [zw_V₁_Tm]
    rw [e]
    by_cases hb : t4kG (glLength a) ((t4kM a).symm y) = 1
    · rw [hb, sub_self, zero_mul]
    · rw [zw_cut₂ ha hR hb, mul_one]

end Hat

/-! ## 3. The constant transfer and the local families -/

section Loc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "SF" => t4zfSF L hsq c₀

/-- **The constant transfer of forms from the nodal atlas to the sphere atlas** (the form
counterpart of `T4kTransOut`): for a smooth `φ` on `S²` vanishing near `e₂`, sc-operators
`H₁, H₂ : F(c₀) → F₀` mapping the representatives of an anti-linear form `ν` on the two spheres
to those of `φ ν₁`, `φ ν₂`, `ν_i` the side `i` of `ν`. -/
def T4zwTransOut : Prop :=
  ∀ φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯, (∀ᶠ y in 𝓝 (pt 2), φ y = 0) →
    ∃ H₁ H₂ : ScOperator (SF) (F₀),
      ∀ (ν : Form E twoSpheres) (w : (SF) 0),
        IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) ν →
        IsFormRep (A := c₀.A) ν w.1 →
          IsFormRep (A := As) (zwMul φ (zwSide Sum.inl ν)) (H₁ 0 w).1 ∧
          IsFormRep (A := As) (zwMul φ (zwSide Sum.inr ν)) (H₂ 0 w).1

/-- **`T` is the hat gluing `⊕̂_a` read on `S²`**: it maps the representatives of an anti-linear
form `ν` on the two spheres to those of `zwHat a ν`. -/
def ZwHatRep (a : ℂ) (T : ScOperator (SF) (F₀)) : Prop :=
  ∀ (ν : Form E twoSpheres) (w : (SF) 0),
    IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres (fun _ => nodeQ_c (E := E) c₀.q) ν →
    IsFormRep (A := c₀.A) ν w.1 → IsFormRep (A := As) (zwHat a ν) (T 0 w).1

/-- **The local forward families**: from the constant transfer, near every `0 < |a₀| < 1/2`, a
family `F(a) : F(c₀) → F₀` in the class `IsScFam n` for every `n`, which is the hat gluing `⊕̂_a`
read on `S²` at every `a` of the family. -/
theorem zw_fwd_loc (HT : T4zwTransOut L hsq As δs h0s hmonos c₀) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧ ∃ F : ℂ → ScOperator (SF) (F₀),
      (∀ n, IsScFam n ℂ (SF) (F₀) B F) ∧ ∀ a ∈ B, ZwHatRep L hsq As δs h0s hmonos c₀ a (F a) := by
  set R₀ := glLength a₀ + 5 with hR₀
  have hn0 : 0 < ‖a₀‖ := norm_pos_iff.2 ha₀.1
  -- the bump and the scaling
  let ψ : ContDiffBump a₀ := ⟨‖a₀‖ / 4, ‖a₀‖ / 2, by positivity, by linarith⟩
  have h0ψ : (0 : ℂ) ∉ tsupport (ψ : ℂ → ℝ) := by
    rw [ψ.tsupport_eq, Metric.mem_closedBall, dist_comm, dist_zero_right]
    change ¬ ‖a₀‖ ≤ ‖a₀‖ / 2
    linarith
  have hL := t4kLam_contDiff ψ.contDiff h0ψ R₀
  have hLeq : ∀ κ ∈ Metric.ball a₀ (‖a₀‖ / 4),
      t4kLam ψ R₀ κ = ((Real.exp (Real.pi * (glLength κ - R₀)) : ℝ) : ℂ) := fun κ hκ => by
    rw [t4kLam, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ), one_mul]
  set Λ := t4kΛR (1 / 2) (glLength a₀ + 1) ∩ Metric.ball a₀ (‖a₀‖ / 4)
  have hΛo : IsOpen Λ := (isOpen_t4kΛR _ _).inter Metric.isOpen_ball
  have ha₀Λ : a₀ ∈ Λ :=
    ⟨⟨ha₀, ha₀.2, by linarith⟩, Metric.mem_ball_self (by positivity)⟩
  -- the constant operators
  obtain ⟨H₁, H₂, hH⟩ := HT (t4kGs R₀) (t4kG_eventually_zero R₀)
  -- the holomorphy of the Möbius families
  have hhM : ∀ κ (x : S2), (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM κ).symm x).comp (sphere3.j.J x) =
      (sphere3.j.J ((t4kM κ).symm x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kM κ).symm x) :=
    fun κ x => zr_holo_symm (X := sphere3) (zr_t4kN_holo _ _ _ _ κ) x
  have hhK : ∀ κ (x : S2), (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kK ψ R₀ κ) x).comp (sphere3.j.J x) =
      (sphere3.j.J (t4kK ψ R₀ κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kK ψ R₀ κ) x) :=
    fun κ x => zr_t4kN_holo _ _ _ _ κ x
  have hhJ : ∀ κ (x : S2), (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kJ κ) x).comp (sphere3.j.J x) =
      (sphere3.j.J (t4kJ κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kJ κ) x) :=
    fun κ x => zr_t4kN_holo _ _ _ _ κ x
  have hhI : ∀ κ (x : S2), (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI κ) x).comp (sphere3.j.J x) =
      (sphere3.j.J (t4kI κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI κ) x) :=
    fun κ x => zr_t4kN_holo _ _ _ _ κ x
  have hhT : ∀ κ ∈ Λ, ∀ x : S2,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwTm ψ R₀ κ) x).comp (sphere3.j.J x) =
        (sphere3.j.J (zwTm ψ R₀ κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwTm ψ R₀ κ) x) :=
    fun κ _ x => zw_holo_trans (X := sphere3) (zw_holo_trans (X := sphere3) (hhM κ) (hhK κ))
      (hhJ κ) x
  have hhV₁ : ∀ κ ∈ Λ, ∀ x : S2,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwV₁ ψ R₀ κ) x).comp (sphere3.j.J x) =
        (sphere3.j.J (zwV₁ ψ R₀ κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwV₁ ψ R₀ κ) x) :=
    fun κ _ x => zw_holo_trans (X := sphere3) (hhJ κ) (hhK κ) x
  have hhV₂ : ∀ κ ∈ Λ, ∀ x : S2,
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwV₂ ψ R₀ κ) x).comp (sphere3.j.J x) =
        (sphere3.j.J (zwV₂ ψ R₀ κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (zwV₂ ψ R₀ κ) x) :=
    fun κ _ x => zw_holo_trans (X := sphere3) (zw_holo_trans (X := sphere3) (hhJ κ) (hhK κ))
      (hhI κ) x
  -- the four families
  have hTf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => t4kJf (q.1, t4kKf ψ R₀ (q.1, t4kMif q))) (κ, y) :=
    fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kMif_contMDiffAt hκ.1.1 y) (t4kKf_contMDiffAt hL _ _))
      (t4kJf_contMDiffAt _ _)
  have hTe : ∀ κ ∈ Λ, ∀ y, zwTm ψ R₀ κ y = t4kJf (κ, t4kKf ψ R₀ (κ, t4kMif (κ, y))) :=
    fun κ hκ y => (congrArg (t4kJ κ) ((congrArg (t4kK ψ R₀ κ)
      (t4kM_symm_apply hκ.1.1 y)).trans (t4kK_apply ψ R₀ κ _))).trans (t4kJ_apply κ _)
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, P₁, hP₁, hrP₁⟩ := zw_exists_fibreFam (torusJ L J₀ hsq)
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo hTf hTe As δs h0s hmonos
    (sphere3_formsDense _ _ As δs h0s hmonos) (t4kGs R₀) hhT ha₀Λ
  obtain ⟨B₂, hB₂o, ha₀B₂, -, P₂, hP₂, hrP₂⟩ := zw_exists_fibreFam (torusJ L J₀ hsq)
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo hTf hTe As δs h0s hmonos
    (sphere3_formsDense _ _ As δs h0s hmonos) (t4kGs' R₀) hhT ha₀Λ
  obtain ⟨B₃, hB₃o, ha₀B₃, -, U₁, hU₁, hrU₁⟩ := zq_exists_fibreFam (torusJ L J₀ hsq)
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kKf ψ R₀ (q.1, t4kJf q)) (N := zwV₁ ψ R₀)
    (fun κ _ y => t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
    (fun κ _ y => (congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans (t4kK_apply ψ R₀ κ _))
    As δs h0s hmonos (sphere3_formsDense _ _ As δs h0s hmonos) hhV₁ ha₀Λ
  obtain ⟨B₄, hB₄o, ha₀B₄, -, U₂, hU₂, hrU₂⟩ := zq_exists_fibreFam (torusJ L J₀ hsq)
    (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) hΛo
    (Nf := fun q => t4kIf (q.1, t4kKf ψ R₀ (q.1, t4kJf q))) (N := zwV₂ ψ R₀)
    (fun κ hκ y => t4k_comp_contMDiffAt
      (t4k_comp_contMDiffAt (t4kJf_contMDiffAt κ y) (t4kKf_contMDiffAt hL _ _))
      (t4kIf_contMDiffAt hκ.1.1 _))
    (fun κ hκ y => (congrArg (t4kI κ) ((congrArg (t4kK ψ R₀ κ) (t4kJ_apply κ y)).trans
      (t4kK_apply ψ R₀ κ _))).trans (t4kI_apply_f hκ.1.1 _))
    As δs h0s hmonos (sphere3_formsDense _ _ As δs h0s hmonos) hhV₂ ha₀Λ
  set B := B₁ ∩ B₂ ∩ B₃ ∩ B₄ with hBdef
  have hBo : IsOpen B := ((hB₁o.inter hB₂o).inter hB₃o).inter hB₄o
  refine ⟨B, hBo, ⟨⟨⟨ha₀B₁, ha₀B₂⟩, ha₀B₃⟩, ha₀B₄⟩, fun a ha => (hB₁Λ ha.1.1.1).1.1,
    fun a => (P₁ a).comp ((U₁ a).comp H₁) + (P₂ a).comp ((U₂ a).comp H₂), fun n => ?_,
    fun a ha => ?_⟩
  · exact (IsScFam.comp hBo ((hP₁ n).mono fun _ h => h.1.1.1)
      (IsScFam.comp hBo ((hU₁ n).mono fun _ h => h.1.2) (isScFam_const n B H₁))).add
      (IsScFam.comp hBo ((hP₂ n).mono fun _ h => h.1.1.2)
        (IsScFam.comp hBo ((hU₂ n).mono fun _ h => h.2) (isScFam_const n B H₂)))
  · intro ν w hν hr
    have haΛ : a ∈ Λ := hB₁Λ ha.1.1.1
    have hR : glLength a + 4 ≤ R₀ := by have := haΛ.1.2.2; linarith
    obtain ⟨h₁, h₂⟩ := hH ν w hν hr
    have r₁ := hrP₁ a ha.1.1.1 _ _ (hrU₁ a ha.1.2 _ _ h₁)
    have r₂ := hrP₂ a ha.1.1.2 _ _ (hrU₂ a ha.2 _ _ h₂)
    have e := zw_hat_eq (ψ := ψ) haΛ.1.1 hR (hLeq a haΛ.2) ν
    rw [← e]
    exact r₁.add r₂

end Loc

end GWMemoir
