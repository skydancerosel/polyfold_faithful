import GWMemoir.P1NCRgOp
import GWMemoir.P1NCF2

/-!
# Order-zero terms raise the level: multipliers and the Leibniz rule

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), the step behind Proposition 1.1.10 of the book: the difference of two first-order
operators with the same principal part is of order zero, a smooth compactly supported multiplier,
and therefore maps level `m` to level `m + 1`.

## Generic statements on the fibre blocks

* `p1ncq_mul_lift`: for smooth functions `a_l` supported in `KP` and `w_l ∈ H^{3+m,δ_m}`, the
  function `∑_l a_l w_l` is the value of an element of `H^{2+(m+1),δ_{m+1}}`;
* **`p1ncq_fibre_raise`**: a level-`0` element of the fibre blocks whose neck blocks vanish and
  whose disc blocks are, almost everywhere, values of elements of `H^{2+(m+1),δ_{m+1}}` lies on
  level `m + 1`;
* `p1ncqM`, `contDiff_p1ncqM`: the matrix `½ (Dh(e_d) · 1 + Dh(J̃ e_d) · J₁)` along the placement
  of a disc, `h` a smooth function on the chart; `p1ncqCoef`: its entries cut off by `chiP`;
  `p1ncq_coef_sum`: `∑_l p1ncqCoef_{k,l} · β c_l = β e_k*(M c)`.

## The Leibniz rule

* **`p1ncq_twS_smul`**: for a smooth function `ρ` on `S²`, the twisted derivative of `ρ ξ` read in
  the chart `ψ_z` is `ρ · p1ncoTwS ξ + (Dh ⊗ c + J̃ (Dh ∘ J̃) ⊗ c)`, `h = ρ ∘ ψ_z⁻¹`,
  `c = s2C z ξ`, at every point where the reading of `ξ` is differentiable;
* `p1ncq_twS_zero`: it vanishes where the reading vanishes near the point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Multipliers raise the level -/

section Lev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {X : NodalSurface mX} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **A smooth multiplier with support in `KP` raises the level**: `∑_l a_l w_l` with
`w_l ∈ H^{3+m,δ_m}` is the value of an element of `H^{2+(m+1),δ_{m+1}}`. -/
lemma p1ncq_mul_lift {ι : Type} [Fintype ι] (m : ℕ) (a : ι → ℝ × ℝ → ℝ)
    (ha : ∀ l, ContDiff ℝ ∞ (a l)) (hs : ∀ l, tsupport (a l) ⊆ KP)
    (w : ι → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ l, a l p * H.val (w l) p := by
  refine ⟨∑ l, inclH (Neck.δ_nonneg δ h0 hmono (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1))
    (by omega : 2 + (m + 1) ≤ 3 + m) le_rfl
    (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) (ha l) (hs l)
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (w l)), ?_⟩
  filter_upwards [coeFn_sumH Finset.univ fun l => inclH (Neck.δ_nonneg δ h0 hmono (m + 1))
      (Neck.δ_nonneg δ h0 hmono (m + 1)) (by omega : 2 + (m + 1) ≤ 3 + m) le_rfl
      (idCC.op (3 + m) (Neck.δ_nonneg δ h0 hmono m) (ha l) (hs l)
        (Neck.δ_nonneg δ h0 hmono (m + 1)) (w l)),
    ae_all_iff.2 fun l => idCC.coeFn_op (ha l) (hs l) (Neck.δ_nonneg δ h0 hmono (m + 1)) (w l)]
    with p h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **A level-`0` element of the fibre blocks on level `m + 1`**: if its neck blocks vanish and
each disc block has, almost everywhere, the values of an element of `H^{2+(m+1),δ_{m+1}}`, it
lies in the image of level `m + 1`. -/
lemma p1ncq_fibre_raise (m : ℕ) (w : (fibreBlocks A δ h0 hmono) 0) (hn : w.2 = 0)
    (hd : ∀ o, ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (w.1 o)) :
    w ∈ range ((fibreBlocks A δ h0 hmono).toBase (m + 1)) := by
  set y : (fibreBlocks A δ h0 hmono) (m + 1) :=
    ((fun o => (hd o).choose : ∀ _ : Ix A, H (2 + (m + 1))
      (Neck.δ_nonneg δ h0 hmono (m + 1))), 0) with hy
  refine ⟨y, Prod.ext (funext fun o => ?_) ?_⟩
  · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_fibre_toBase (m + 1) _ o).trans ?_
    exact Lp.ext (hd o).choose_spec
  · refine (congrArg Prod.snd (p1ncg_fibre_toBase (m + 1) y)).trans ?_
    rw [hn]
    exact map_zero _

/-- The same for a disc block given as a sum `∑_l a_l w_l` almost everywhere. -/
lemma p1ncq_block_lift {ι : Type} [Fintype ι] (m : ℕ) (a : ι → ℝ × ℝ → ℝ)
    (ha : ∀ l, ContDiff ℝ ∞ (a l)) (hs : ∀ l, tsupport (a l) ⊆ KP)
    (w : ι → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) (b : H 2 (Neck.δ_nonneg δ h0 hmono 0))
    (hb : (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ l, a l p * H.val (w l) p) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val b := by
  obtain ⟨y, hy⟩ := p1ncq_mul_lift (h0 := h0) (hmono := hmono) m a ha hs w
  refine ⟨y, ?_⟩
  filter_upwards [hy, hb] with p h1 h2
  rw [h1, h2]

/-- A block vanishing almost everywhere is on every level. -/
lemma p1ncq_block_zero (m : ℕ) (b : H 2 (Neck.δ_nonneg δ h0 hmono 0))
    (hb : (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] 0) :
    ∃ y : H (2 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1)),
      (H.val y : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val b :=
  ⟨0, val_zero_ae.trans hb.symm⟩

end Lev

/-! ## 2. The order-zero coefficients -/

section Coef

/-- The matrix `½ (Dh(e_d) · 1 + Dh(J̃ e_d) · J₁)` at the point `P p` of a chart, for a function
`h` on the chart, the field `J̃` and a field `J₁` of endomorphisms. -/
def p1ncqM (h : E2 → ℝ) (P : ℝ × ℝ → E2) (Jt J₁ : E2 → E2 →L[ℝ] E2) (d : Fin 2) (p : ℝ × ℝ) :
    E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (fderiv ℝ h (P p) (EuclideanSpace.single d 1) • ContinuousLinearMap.id ℝ E2 +
    fderiv ℝ h (P p) (Jt (P p) (EuclideanSpace.single d 1)) • J₁ (P p))

lemma p1ncqM_apply (h : E2 → ℝ) (P : ℝ × ℝ → E2) (Jt J₁ : E2 → E2 →L[ℝ] E2) (d : Fin 2)
    (p : ℝ × ℝ) (c : E2) :
    p1ncqM h P Jt J₁ d p c = (1 / 2 : ℝ) • (fderiv ℝ h (P p) (EuclideanSpace.single d 1) • c +
      fderiv ℝ h (P p) (Jt (P p) (EuclideanSpace.single d 1)) • J₁ (P p) c) := rfl

variable {h : E2 → ℝ} {P : ℝ × ℝ → E2} {Jt J₁ : E2 → E2 →L[ℝ] E2}

lemma contDiff_p1ncqM (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P) (hJt : ContDiff ℝ ∞ Jt)
    (hJ₁ : ContDiff ℝ ∞ J₁) (d : Fin 2) : ContDiff ℝ ∞ (p1ncqM h P Jt J₁ d) := by
  have hD : ContDiff ℝ ∞ (fun p => fderiv ℝ h (P p)) :=
    (hh.fderiv_right (m := ∞) le_rfl).comp hP
  have h1 : ContDiff ℝ ∞ (fun p => fderiv ℝ h (P p) (EuclideanSpace.single d 1)) :=
    hD.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p => fderiv ℝ h (P p) (Jt (P p) (EuclideanSpace.single d 1))) :=
    hD.clm_apply ((hJt.comp hP).clm_apply contDiff_const)
  unfold p1ncqM
  exact ((h1.smul contDiff_const).add (h2.smul (hJ₁.comp hP))).const_smul _

/-- The entries of `p1ncqM`, cut off by `chiP`. -/
def p1ncqCoef (h : E2 → ℝ) (P : ℝ × ℝ → E2) (Jt J₁ : E2 → E2 →L[ℝ] E2) (d : Fin 2)
    (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  chiP p * crd k (p1ncqM h P Jt J₁ d p (Module.finBasis ℝ E2 l))

lemma contDiff_p1ncqCoef (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P) (hJt : ContDiff ℝ ∞ Jt)
    (hJ₁ : ContDiff ℝ ∞ J₁) (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1ncqCoef h P Jt J₁ d k l) := by
  unfold p1ncqCoef
  refine contDiff_chiP.mul ?_
  exact (crdL k).contDiff.comp
    ((contDiff_p1ncqM hh hP hJt hJ₁ d).clm_apply contDiff_const)

lemma tsupport_p1ncqCoef (d : Fin 2) (k l : Fin (Module.finrank ℝ E2)) :
    tsupport (p1ncqCoef h P Jt J₁ d k l) ⊆ KP :=
  tsupport_mul_subset_left.trans tsupport_chiP

/-- `∑_l p1ncqCoef_{k,l}(p) · β(p) c_l = β(p) e_k*(M(p) c)`. -/
lemma p1ncq_coef_sum (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) (c : E2) :
    ∑ l, p1ncqCoef h P Jt J₁ d k l p * (discCut p * crd l c) =
      discCut p * crd k (p1ncqM h P Jt J₁ d p c) := by
  have e := sum_crd_basis (p1ncqM h P Jt J₁ d p) k c
  have hc := p1ncb_discCut_chiP p
  simp only [p1ncqCoef]
  calc ∑ l, chiP p * crd k (p1ncqM h P Jt J₁ d p (Module.finBasis ℝ E2 l)) *
        (discCut p * crd l c)
      = (chiP p * discCut p) * ∑ l, crd k (p1ncqM h P Jt J₁ d p (Module.finBasis ℝ E2 l)) *
          crd l c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by rw [e, hc]

end Coef

/-! ## 3. The Leibniz rule for the twisted derivative -/

section Leibniz

/-- `ρ ∘ ψ_z⁻¹` is smooth for a smooth `ρ` on `S²`. -/
lemma p1ncq_contDiff_read {ρ : S2 → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ) (z : S2) :
    ContDiff ℝ ∞ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) :=
  contMDiff_iff_contDiff.1 (hρ.comp (contMDiff_extChartAt_symm sphere3_chartsOnto z))

/-- The reading of `ρ ξ` is `(ρ ∘ ψ_z⁻¹) · s2C z ξ`. -/
lemma p1ncq_s2C_smul (ρ : S2 → ℝ) (ξ : Section E2 sphere3) (z : S2) :
    s2C z (fun q => ρ q • ξ q) = fun x => (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) x • s2C z ξ x := by
  funext x
  simp only [s2C, Function.comp_apply]
  exact map_smul _ _ _

/-- **The Leibniz rule for the twisted derivative**: where the reading `c = s2C z ξ` is
differentiable at `x = ψ_z(y)`, with `h = ρ ∘ ψ_z⁻¹` and `J̃ = s2J jStd z x`,
`p1ncoTwS (ρ ξ) z y = ρ(y) p1ncoTwS ξ z y + (Dh ⊗ c + J̃ (Dh ⊗ c) J̃)`. -/
theorem p1ncq_twS_smul {ρ : S2 → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ) (ξ : Section E2 sphere3)
    {z y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hd : DifferentiableAt ℝ (s2C z ξ) (extChartAt 𝓘(ℝ, E2) z y)) :
    p1ncoTwS (fun q => ρ q • ξ q) z y = ρ y • p1ncoTwS ξ z y +
      ((fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (extChartAt 𝓘(ℝ, E2) z y)).smulRight
          (s2C z ξ (extChartAt 𝓘(ℝ, E2) z y)) +
        s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L
          (fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm) (extChartAt 𝓘(ℝ, E2) z y)).smulRight
            (s2C z ξ (extChartAt 𝓘(ℝ, E2) z y)) ∘L s2J jStd z (extChartAt 𝓘(ℝ, E2) z y)) := by
  set x := extChartAt 𝓘(ℝ, E2) z y with hx
  set hr := ρ ∘ (extChartAt 𝓘(ℝ, E2) z).symm with hhr
  have hhd : DifferentiableAt ℝ hr x :=
    ((p1ncq_contDiff_read hρ z).differentiable (by simp)) x
  have hρy : hr x = ρ y := by
    rw [hhr, Function.comp_apply, hx, (extChartAt 𝓘(ℝ, E2) z).left_inv hy]
  have hD : fderiv ℝ (s2C z (fun q => ρ q • ξ q)) x =
      hr x • fderiv ℝ (s2C z ξ) x + (fderiv ℝ hr x).smulRight (s2C z ξ x) := by
    rw [p1ncq_s2C_smul]
    exact fderiv_smul hhd hd
  unfold p1ncoTwS
  rw [← hx, hD, hρy]
  ext1 w
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add, map_smul]
  rw [smul_add]
  abel

/-- **The twisted derivative vanishes where the reading vanishes near the point.** -/
lemma p1ncq_twS_zero {ξ : Section E2 sphere3} {z y : S2}
    (h : s2C z ξ =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) z y)] 0) : p1ncoTwS ξ z y = 0 := by
  unfold p1ncoTwS
  rw [h.fderiv_eq]
  simp

end Leibniz

end GWMemoir
