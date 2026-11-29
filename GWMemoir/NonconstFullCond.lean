import GWMemoir.NonconstFullProps

/-!
# Propositions 4.23 and 4.8 for the section at a nonconstant complex structure, from the
smoothness of the smooth points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (p. 118)
and 4.8 (p. 104), in memoir form (`GWMemoir.FilledSection`, `A = 0`, `H` the section space), for
`f = Γ(η, 0)⁻¹ ∂̄_J(η)` on `sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0` (block representative
`ncBlock_F`).

Bullets (1) and (3) of Proposition 4.23 are about all smooth points.  `GWMemoir.NonconstFullProps`
proves (1) at the smooth points over the blocks of smooth sections.  Here the step to all smooth
points is the named condition

  `NcFullSmoothPts`: every point of `H^{3,δ₀}_c(S², u*TQ)` lying on every level is the tuple of
  blocks `v_η` of a smooth section `η`

(Sobolev embedding on `ℝ × S¹` in each disc chart; proved in `GWMemoir.NcSmoothPts` as
`ncFull_smoothPts`).  From it:

* `ncFull_DLn_level`: on level `m`, at a point over `v_η`, `DF_m = (D₃f(η))_m`
  (`ncFull_toBase_DLn`: the level derivatives agree along the inclusions);
* **`ncFull_prop_4_23_3`**: bullet (3).  `DF_m(p_j) → DF_m(p₀)` in the operator norm, `p₀` is a
  smooth point (the limit stays in the finite-dimensional `K`), `DF_m(p₀)` is Fredholm, and the
  inclusion `F_{m+1} → F_m` is compact;
* **`memoir_proposition_4_23_nonconst_of`**: Proposition 4.23 in memoir form;
* **`memoir_proposition_4_8_nonconst_of`**: Proposition 4.8 in memoir form, through memoir
  Proposition 4.26 (the book's Theorem 3.7.1) with `B = ker D₃f(0)`, as in the proof of p. 121.
  The regularizing clause of Proposition 4.7 is not used.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (A) in
/-- **Every smooth point of `H^{3,δ₀}_c(S², u*TQ)` is the tuple of blocks of a smooth
section.** -/
def NcFullSmoothPts : Prop :=
  ∀ x : (secSc A δ h0 hmono) 0, x ∈ (secSc A δ h0 hmono).smooth →
    ∃ (η : Section Euc4 sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η),
      x = ncFull_pt δ h0 hmono hη

/-! ## The level derivatives -/

/-- The level derivatives agree along the inclusions. -/
theorem ncFull_toBase_DLn (m : ℕ) (y h : (secSc A δ h0 hmono) m) :
    (fibSc jR4 A δ h0 hmono).toBase m (ncBlock_DLn G δ h0 hmono m y h) =
      ncBlock_DLn G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase m y)
        ((secSc A δ h0 hmono).toBase m h) := by
  have h1 := ((fibSc jR4 A δ h0 hmono).toBase m).hasFDerivAt.comp y
    (ncFull_hasFDerivAt_Fn G δ h0 hmono m y)
  have h2 := (ncFull_hasFDerivAt_Fn G δ h0 hmono 0 ((secSc A δ h0 hmono).toBase m y)).comp y
    ((secSc A δ h0 hmono).toBase m).hasFDerivAt
  have e : ((fibSc jR4 A δ h0 hmono).toBase m) ∘ ncBlock_Fn G δ h0 hmono m =
      ncBlock_Fn G δ h0 hmono 0 ∘ (secSc A δ h0 hmono).toBase m :=
    funext fun x => ncBlock_toBase_Fn G δ h0 hmono m x
  rw [e] at h1
  exact congrArg (fun L : (secSc A δ h0 hmono) m →L[ℝ] (fibSc jR4 A δ h0 hmono) 0 => L h)
    (h1.unique h2)

/-- **On level `m`, at a point over the blocks of a smooth `η`, `DF_m = (D₃f(η))_m`.** -/
theorem ncFull_DLn_level {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    (m : ℕ) {y : (secSc A δ h0 hmono) m}
    (hy : (secSc A δ h0 hmono).toBase m y = ncFull_pt δ h0 hmono hη) :
    ncBlock_DLn G δ h0 hmono m y = ncD3 G δ h0 hmono hη m := by
  ext h : 1
  apply (fibSc jR4 A δ h0 hmono).toBase_injective m
  rw [ncFull_toBase_DLn, hy, ncFull_DLn_eq, ScOperator.toBase_comm]

/-! ## Bullet (3) of Proposition 4.23 -/

/-- **Bullet (3) of Proposition 4.23** (`A = 0`, `H` the section space), from
`NcFullSmoothPts`. -/
theorem ncFull_prop_4_23_3 (hsm : NcFullSmoothPts A δ h0 hmono) (hδ : 0 < δ 0) :
    ∀ (K : Submodule ℝ ((secSc A δ h0 hmono) 0)), FiniteDimensional ℝ K → K ≤ ⊤ →
      K ≤ (secSc A δ h0 hmono).smooth →
    ∀ (m : ℕ) (p : ℕ → (secSc A δ h0 hmono) (m + 1)) (p₀ : (secSc A δ h0 hmono) m)
      (h : ℕ → (secSc A δ h0 hmono) m) (y : ℕ → (fibSc jR4 A δ h0 hmono) m)
      (z : ℕ → (fibSc jR4 A δ h0 hmono) (m + 1)),
      (∀ j, (secSc A δ h0 hmono).toBase (m + 1) (p j) ∈ ⊥ ⊔ K ∧
        p j ∈ (secSc A δ h0 hmono).lvlSet univ (m + 1)) →
      (secSc A δ h0 hmono).toBase m p₀ ∈ univ →
      Tendsto (fun j => (secSc A δ h0 hmono).incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ (secSc A δ h0 hmono).levelSub ⊤ m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv univ (ncBlock_F G δ h0 hmono)) m (p j) (h j) =
        y j + (fibSc jR4 A δ h0 hmono).incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : (secSc A δ h0 hmono) m) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K _ _ hKs m p p₀ h y z hp _ hpt _ hhb hD hy hz
  -- the limit point is smooth
  have hp0K : (secSc A δ h0 hmono).toBase m p₀ ∈ K := by
    refine K.closed_of_finiteDimensional.mem_of_tendsto
      ((((secSc A δ h0 hmono).toBase m).continuous.tendsto p₀).comp hpt)
      (Eventually.of_forall fun j => ?_)
    have := (hp j).1
    rw [bot_sup_eq] at this
    exact this
  obtain ⟨η₀, hη₀, he⟩ := hsm _ (hKs hp0K)
  set T₀ := ncBlock_DLn G δ h0 hmono m p₀
  have hT₀ : T₀ = ncD3 G δ h0 hmono hη₀ m := ncFull_DLn_level G δ h0 hmono hη₀ m he
  have hF : T₀.IsFredholm := by
    rw [hT₀]; exact ((ncD3_isScFredholm G δ h0 hmono hη₀ hδ).2.2.1 m).1
  -- the operators converge
  set T : ℕ → (secSc A δ h0 hmono) m →L[ℝ] (fibSc jR4 A δ h0 hmono) m :=
    fun j => ncBlock_DLn G δ h0 hmono m ((secSc A δ h0 hmono).incl m (p j))
  have hconv : Tendsto T atTop (𝓝 T₀) :=
    ((ncFull_continuous_DLn G δ h0 hmono m).tendsto p₀).comp hpt
  have hTj : ∀ j, T j (h j) = y j + (fibSc jR4 A δ h0 hmono).incl m (z j) := fun j => by
    rw [← hD j, ncFull_levelDeriv_eq]
  obtain ⟨Mh, hMh⟩ := hhb
  have herr : Tendsto (fun j => (T₀ - T j) (h j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ((T₀ - T j).le_opNorm (h j)).trans
      (mul_le_mul_of_nonneg_left ((hMh j).trans (le_max_left Mh 0)) (norm_nonneg _))) ?_
    have := ((tendsto_const_nhds (x := T₀)).sub hconv).norm.mul_const (max Mh 0)
    simpa using this
  -- the compact part
  obtain ⟨M, hM⟩ := hz
  obtain ⟨Kc, hKc, hsub⟩ := ((fibSc jR4 A δ h0 hmono).incl_isCompactOperator m).image_closedBall_subset_compact
    (f := ((fibSc jR4 A δ h0 hmono).incl m).toLinearMap) M
  have hmem : ∀ j, (fibSc jR4 A δ h0 hmono).incl m (z j) ∈ Kc := fun j =>
    hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hc : Tendsto (fun j => T₀ ((h ∘ φ) j)) atTop (𝓝 (0 + c + 0)) := by
    have e : ∀ j, T₀ ((h ∘ φ) j) = y (φ j) + (fibSc jR4 A δ h0 hmono).incl m (z (φ j)) +
        (T₀ - T (φ j)) (h (φ j)) := fun j => by
      rw [← hTj, Function.comp_apply, sub_apply]; abel
    simp only [e]
    exact ((hy.comp hφ.tendsto_atTop).add hlim).add (herr.comp hφ.tendsto_atTop)
  obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
    exists_tendsto_subseq_of_isFredholm hF ⟨Mh, fun j => hMh (φ j)⟩ hc
  exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

/-! ## Propositions 4.23 and 4.8 -/

/-- **Memoir Proposition 4.23, p. 118, for the nonlinear `f`, in memoir form**, from
`NcFullSmoothPts` (`A = 0`, `H` the section space). -/
theorem memoir_proposition_4_23_nonconst_of (hsm : NcFullSmoothPts A δ h0 hmono)
    (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncBlock_F G δ h0 hmono) ⊥ ⊤ (ncFull_isScSmooth G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, ncFull_prop_4_23_2 G δ h0 hmono,
    ncFull_prop_4_23_3 G δ h0 hmono hsm hδ⟩
  · obtain ⟨η, hη, he⟩ := hsm _ hs
    exact (ncFull_derivOpAt_isScFredholm G δ h0 hmono hη hδ hx hs he).1
  · obtain ⟨η, hη, he⟩ := hsm _ hs
    obtain ⟨η', hη', he'⟩ := hsm _ hs'
    rw [(ncFull_derivOpAt_isScFredholm G δ h0 hmono hη hδ hx hs he).2.1,
      (ncFull_derivOpAt_isScFredholm G δ h0 hmono hη' hδ hx' hs' he').2.1]

lemma contMDiff_ncFull_zero :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ fun _ : sphere3.S => (0 : Euc4) := contMDiff_const

/-- The centre `0` is the tuple of blocks of the zero section. -/
lemma ncFull_pt_zero :
    (0 : (secSc A δ h0 hmono) 0) = ncFull_pt δ h0 hmono contMDiff_ncFull_zero :=
  Subtype.ext (ncFull_isRep_unique (isEmpty_neck_of_nodes_empty rfl A) isRep_zero
    (isRep_smoothBlocks A δ h0 hmono contMDiff_ncFull_zero))

/-- **Memoir Proposition 4.8, p. 104, for the nonlinear `f`, in memoir form**, from
`NcFullSmoothPts`: `f` is sc-smooth and `f − f(0)` is conjugated near `0` to a basic germ.  The
proof of p. 121: memoir Proposition 4.26 (the book's Theorem 3.7.1) with `B = ker D₃f(0)` and
its sc-complement, the compactness condition from Proposition 4.23 (3) and the derivative
condition from Proposition 4.25. -/
theorem memoir_proposition_4_8_nonconst_of (hsm : NcFullSmoothPts A δ h0 hmono)
    (hδ : 0 < δ 0) : Prop_4_8 univ (ncBlock_F G δ h0 hmono) := by
  have hf := ncFull_isScSmooth G δ h0 hmono
  have h423 := memoir_proposition_4_23_nonconst_of G δ h0 hmono hsm hδ
  have h425 := memoir_proposition_4_25_nonconst G δ h0 hmono
  obtain ⟨s⟩ := (ncD3_isScFredholm G δ h0 hmono contMDiff_ncFull_zero hδ).1
  have := s.finite_K
  have hD0 : scDeriv univ (ncBlock_F G δ h0 hmono) 0 =
      ncD3 G δ h0 hmono contMDiff_ncFull_zero 0 :=
    ncFull_scDeriv_smooth G δ h0 hmono contMDiff_ncFull_zero
      (by rw [map_zero]; exact ncFull_pt_zero δ h0 hmono)
  have hker : LinearMap.ker (scDeriv univ (ncBlock_F G δ h0 hmono) 0 :
      (secSc A δ h0 hmono) 0 →ₗ[ℝ] (fibSc jR4 A δ h0 hmono) 0) ≤ s.K := by
    rw [hD0, s.ker_eq]
  exact ⟨hf, memoir_proposition_4_26 isOpen_univ (mem_univ _) hf h423.1.1 h423.1.2 s.splitE hker
    (compactnessCondition371_of_prop_4_23 hf (secSc A δ h0 hmono).isScSplitting_bot_top s.splitE
      bot_le le_top h423)
    (derivCondition371_of_prop_4_25 isOpen_univ (mem_univ _)
      (secSc A δ h0 hmono).isScSplitting_bot_top s.splitE le_top h425)⟩

end GWMemoir
