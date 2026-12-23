import GWMemoir.G1XA2
import GWMemoir.HalfNormEquiv

/-!
# Functionals on the far part of a cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §5 (the elements of the
neck carried by `|s - R/2| ≤ 2`).  A bounded linear map from `H^{m,δ}(ℝ × S¹)` to a
finite-dimensional space is small on the elements which vanish for `s ≤ S`, `S` large: `H^{m,δ}`
is isometric to a subspace of a finite product of copies of `L²`, and an `L²`-function has small
norm on `s > S`.

* `g1xa_tail_L2`, **`g1xa_tail_H`**: for `lam` on `L²(cyl)` and on `H^{m,δ}`;
* **`g1xa_tail_blocks`**: for `lam` on the fibre at level `n` of a nodal surface, on the elements
  without disc part whose neck blocks vanish for `s ≤ S`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (Van)

/-! ## 1. Finite sums -/

/-- A finite sum of maps which are small under conditions `Q_S`, `S → ∞`, is small. -/
lemma g1xa_tail_sum {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Q : ℝ → X → Prop} {f : ι → X → Y}
    (h : ∀ i, ∀ eps > 0, ∀ᶠ S in atTop, ∀ x, Q S x → ‖f i x‖ ≤ eps * ‖x‖) :
    ∀ eps > 0, ∀ᶠ S in atTop, ∀ x, Q S x → ‖∑ i, f i x‖ ≤ eps * ‖x‖ := by
  intro eps heps
  have hc : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have h' := eventually_all.2 fun i => h i (eps / (Fintype.card ι + 1)) (by positivity)
  filter_upwards [h'] with S hS x hx
  calc ‖∑ i, f i x‖ ≤ ∑ i, ‖f i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, eps / (Fintype.card ι + 1) * ‖x‖ := Finset.sum_le_sum fun i _ => hS i x hx
    _ = (Fintype.card ι / (Fintype.card ι + 1)) * (eps * ‖x‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ 1 * (eps * ‖x‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one hc]; linarith
    _ = eps * ‖x‖ := one_mul _

/-! ## 2. `L²` -/

/-- The integral over `s > S` of an integrable function tends to `0`. -/
lemma g1xa_tendsto_setIntegral {μ : Measure (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (hF : Integrable F μ) :
    Tendsto (fun S : ℝ => ∫ x in {x : ℝ × ℝ | S < x.1}, F x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := μ) (f := F)
    (s := fun S : ℝ => {x : ℝ × ℝ | S < x.1})
    (fun S => measurableSet_lt measurable_const measurable_fst)
    (fun S S' h x (hx : S' < x.1) => lt_of_le_of_lt h hx) ⟨0, hF.integrableOn⟩
  have e : (⋂ S : ℝ, {x : ℝ × ℝ | S < x.1}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x.1, le_rfl⟩
  rwa [e, Measure.restrict_empty, integral_zero_measure] at h

/-- A bounded linear map from a subspace to a finite-dimensional space extends. -/
lemma g1xa_exists_extension {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Y : Submodule ℝ X)
    (f : Y →L[ℝ] V) : ∃ g : X →L[ℝ] V, ∀ y : Y, f y = g y := by
  obtain ⟨g, hg⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range f
  exact ⟨g, fun y => congrArg (fun L : Y →L[ℝ] V => L y) hg⟩

/-- A bounded linear map on an isometric subspace extends. -/
lemma g1xa_exists_extension_isometry {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (I : Y →ₗᵢ[ℝ] X) (f : Y →L[ℝ] V) :
    ∃ g : X →L[ℝ] V, ∀ y : Y, f y = g (I y) := by
  obtain ⟨g, hg⟩ := g1xa_exists_extension (LinearMap.range I.toLinearMap)
    (f.comp (I.equivRange.symm : LinearMap.range I.toLinearMap →L[ℝ] Y))
  refine ⟨g, fun y => ?_⟩
  have h := hg (I.equivRange y)
  rw [ContinuousLinearMap.comp_apply] at h
  change f (I.equivRange.symm (I.equivRange y)) = g (I y) at h
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

/-- For `f ∈ L²`, the pairing `g ↦ ⟨f, g⟩` is small on the `g` which vanish for `s ≤ S`. -/
lemma g1xa_tail_L2_gen {μ : Measure (ℝ × ℝ)} (f : Lp ℝ 2 μ)
    (hlim : Tendsto (fun S : ℝ => ∫ x in {x : ℝ × ℝ | S < x.1}, f x ^ 2 ∂μ) atTop (𝓝 0)) :
    ∀ eps > 0, ∀ᶠ S : ℝ in atTop, ∀ g : Lp ℝ 2 μ, (∀ᵐ x ∂μ, x.1 ≤ S → g x = 0) →
      ‖(inner ℝ f g : ℝ)‖ ≤ eps * ‖g‖ := by
  intro eps heps
  have hev : ∀ᶠ S : ℝ in atTop, ∫ x in {x : ℝ × ℝ | S < x.1}, f x ^ 2 ∂μ < eps ^ 2 :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with S hS g hg
  have hms : MeasurableSet {x : ℝ × ℝ | S < x.1} := measurableSet_lt measurable_const measurable_fst
  obtain ⟨fS, hfS⟩ : ∃ fS : Lp ℝ 2 μ, fS =ᵐ[μ] {x : ℝ × ℝ | S < x.1}.indicator f :=
    ⟨((Lp.memLp f).indicator hms).toLp _, MemLp.coeFn_toLp _⟩
  have hn : ‖fS‖ ^ 2 = ∫ x in {x : ℝ × ℝ | S < x.1}, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hms]
    refine integral_congr_ae ?_
    filter_upwards [hfS] with x hx
    rw [hx]
    by_cases h : x ∈ {x : ℝ × ℝ | S < x.1}
    · rw [indicator_of_mem h, indicator_of_mem h, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        sq_abs]
    · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]
  have hle : ‖fS‖ ≤ eps := by
    rw [← hn] at hS
    exact (lt_of_pow_lt_pow_left₀ 2 heps.le hS).le
  have e : (inner ℝ f g : ℝ) = inner ℝ fS g := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfS, hg] with x hx hgx
    rw [hx]
    by_cases h : x ∈ {x : ℝ × ℝ | S < x.1}
    · rw [indicator_of_mem h]
    · rw [hgx (not_lt.1 h), inner_zero_right, inner_zero_right]
  rw [e]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- A functional on `L²(cyl)` is small on the functions which vanish for `s ≤ S`. -/
lemma g1xa_tail_L2_real (mu : Lp ℝ 2 cyl →L[ℝ] ℝ) :
    ∀ eps > 0, ∀ᶠ S : ℝ in atTop, ∀ g : Lp ℝ 2 cyl, Van (Iic S) g → ‖mu g‖ ≤ eps * ‖g‖ := by
  intro eps heps
  have hmu : ∀ g, mu g = inner ℝ ((InnerProductSpace.toDual ℝ (Lp ℝ 2 cyl)).symm mu) g :=
    fun g => (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := g) (y := mu)).symm
  generalize (InnerProductSpace.toDual ℝ (Lp ℝ 2 cyl)).symm mu = f at hmu
  have hint : Integrable (fun x => f x ^ 2) cyl := (Lp.memLp f).integrable_sq
  filter_upwards [g1xa_tail_L2_gen f (g1xa_tendsto_setIntegral hint) eps heps] with S hS g hg
  rw [hmu]
  exact hS g hg

/-- A bounded linear map from `L²(cyl)` to a finite-dimensional space is small on the functions
which vanish for `s ≤ S`. -/
lemma g1xa_tail_L2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (mu : Lp ℝ 2 cyl →L[ℝ] V) :
    ∀ eps > 0, ∀ᶠ S : ℝ in atTop, ∀ g : Lp ℝ 2 cyl, Van (Iic S) g → ‖mu g‖ ≤ eps * ‖g‖ := by
  set b := Module.finBasis ℝ V
  have h := g1xa_tail_sum (Q := fun S (g : Lp ℝ 2 cyl) => Van (Iic S) g)
    (f := fun i g => b.coord i (mu g) • b i) fun i eps heps => by
      have hb : 0 < ‖b i‖ := norm_pos_iff.2 (b.ne_zero i)
      filter_upwards [g1xa_tail_L2_real ((LinearMap.toContinuousLinearMap (b.coord i)).comp mu)
        (eps / ‖b i‖) (by positivity)] with S hS g hg
      rw [norm_smul]
      calc _ ≤ eps / ‖b i‖ * ‖g‖ * ‖b i‖ := mul_le_mul_of_nonneg_right (hS g hg) hb.le
        _ = eps * ‖g‖ := by field_simp
  intro eps heps
  filter_upwards [h eps heps] with S hS g hg
  have e : ∑ i, b.coord i (mu g) • b i = mu g := b.sum_repr (mu g)
  rw [← e]
  exact hS g hg

/-! ## 3. `H^{m,δ}` -/

section H

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The weak derivatives of an element which vanishes for `s ≤ S` vanish there. -/
lemma g1xa_van_wdv {S : ℝ} {u : H m hd} (hu : Van (Iic S) (valCLM m hd u))
    (p : CylinderSobolev.idx m) : Van (Iic S) (wdv (H.toSub u) p) := by
  have hl : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Icc (S - ((n : ℝ) + 1)) (S - 1 / ((n : ℝ) + 1)) →
      dv (H.toSub u) p x = 0 := fun n => by
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine Neck.zaN_van_dv_loc (α := S - ((n : ℝ) + 2)) (β := S) (by linarith)
      (by linarith [Neck.halfN_inv_le n]) (by linarith) ?_ p
    filter_upwards [hu] with x hx hxI
    exact hx hxI.2.le
  filter_upwards [ae_all_iff.2 hl, Neck.zaN_ae_ne S, coeFn_wdv (H.toSub u) p] with x hx hne hw hxS
  have hlt : 0 < S - x.1 := sub_pos.2 (lt_of_le_of_ne hxS hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (S - x.1) (1 / (S - x.1)))
  have h1 := (le_max_left _ _).trans_lt hn
  have h2 := (le_max_right _ _).trans_lt hn
  have h3 : 1 / ((n : ℝ) + 1) ≤ S - x.1 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hlt] at h2
    nlinarith
  rw [hw, hx n ⟨by linarith, by linarith⟩, mul_zero]

/-- **A bounded linear map from `H^{m,δ}` to a finite-dimensional space is small on the elements
which vanish for `s ≤ S`**, `S → ∞`. -/
theorem g1xa_tail_H {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (lam : H m hd →L[ℝ] V) :
    ∀ eps > 0, ∀ᶠ S : ℝ in atTop, ∀ u : H m hd, Van (Iic S) (valCLM m hd u) →
      ‖lam u‖ ≤ eps * ‖u‖ := by
  set I : H m hd →ₗᵢ[ℝ] PiLp 2 (fun _ : CylinderSobolev.idx m => Lp ℝ 2 cyl) :=
    { toLinearMap := ΦH m hd, norm_map' := fun _ => rfl }
  obtain ⟨g, hg⟩ := g1xa_exists_extension_isometry I lam
  set G : (CylinderSobolev.idx m → Lp ℝ 2 cyl) →L[ℝ] V :=
    g.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : CylinderSobolev.idx m => Lp ℝ 2 cyl)).symm :
      (CylinderSobolev.idx m → Lp ℝ 2 cyl) →L[ℝ] _)
  have hG : ∀ u : H m hd, lam u = G fun p => wdv (H.toSub u) p := hg
  have hs : ∀ u : H m hd, lam u = ∑ p, G (Pi.single p (wdv (H.toSub u) p)) := fun u => by
    rw [hG, ← map_sum, Finset.univ_sum_single]
  have key := g1xa_tail_sum (Q := fun S (u : H m hd) => Van (Iic S) (valCLM m hd u))
    (f := fun p u => G (Pi.single p (wdv (H.toSub u) p))) fun p eps heps => by
      filter_upwards [g1xa_tail_L2 (G.comp (ContinuousLinearMap.single ℝ
        (fun _ : CylinderSobolev.idx m => Lp ℝ 2 cyl) p)) eps heps] with S hS u hu
      exact (hS _ (g1xa_van_wdv hu p)).trans
        (mul_le_mul_of_nonneg_left (norm_wdv_le u p) heps.le)
  intro eps heps
  filter_upwards [key eps heps] with S hS u hu
  rw [hs]
  exact hS u hu

end H

/-! ## 4. The fibre of a nodal surface -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- An element of level `n` of the fibre blocks without disc part whose neck blocks vanish for
`s ≤ S`. -/
def G1xaFar (n : ℕ) (S : ℝ) (y : (fibreBlocks A δ h0 hmono) n) : Prop :=
  y.1 = 0 ∧ ∀ jk, Van (Iic S) (H.val (y.2 jk))

/-- **A bounded linear map from a subspace of the fibre blocks to a finite-dimensional space is
small on the far elements.** -/
theorem g1xa_tail_blocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) (Y : Submodule ℝ ((fibreBlocks A δ h0 hmono) n))
    (lam : Y →L[ℝ] V) :
    ∀ eps > 0, ∀ᶠ S : ℝ in atTop, ∀ y : Y, G1xaFar δ h0 hmono n S y.1 →
      ‖lam y‖ ≤ eps * ‖y‖ := by
  obtain ⟨g, hg⟩ := g1xa_exists_extension Y lam
  have key := g1xa_tail_sum
    (Q := fun S (y : (fibreBlocks A δ h0 hmono) n) => G1xaFar δ h0 hmono n S y)
    (f := fun jk y => g (0, Pi.single jk (y.2 jk))) fun jk eps heps => by
      filter_upwards [g1xa_tail_H (g.comp ((ContinuousLinearMap.inr ℝ _ _).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) jk))) eps heps] with S hS y hy
      exact (hS (y.2 jk) (hy.2 jk)).trans (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm y.2 jk).trans (norm_snd_le y)) heps.le)
  intro eps heps
  filter_upwards [key eps heps] with S hS y hy
  have e : lam y = ∑ jk, g (0, Pi.single jk (y.1.2 jk)) := by
    have e1 : y.1 = ∑ jk, ((0, Pi.single jk (y.1.2 jk)) : (fibreBlocks A δ h0 hmono) n) := by
      refine Prod.ext ?_ ?_
      · rw [hy.1, Prod.fst_sum, Finset.sum_const_zero]
      · rw [Prod.snd_sum]
        exact (Finset.univ_sum_single y.1.2).symm
    rw [hg y]
    conv_lhs => rw [e1]
    exact map_sum g _ _
  rw [e]
  exact hS y.1 hy

end Blocks

end GWMemoir
