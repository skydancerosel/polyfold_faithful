import GWMemoir.General.JFamilyCovers

/-!
# Radii which do not depend on the point of a path of almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §4.4,
Proposition 4.23, and Theorem 1.12 with the paragraph after Remark 1.13.

Let `J_t` be the path of `CayleyPath`.  The part of first order of the filled section for `J_t` on the necks has the coefficients
`M_t(w)` and `𝒥_t(w) = M_t(w)⁻¹ J_{t, ψ} M_t(w)`.  They are continuous in `(t, w)`.  Since `[0, 1]` is compact, and since `J_t` is
constant for `t ≤ 0` and `t ≥ 1`, the radii in the estimates of Chapter 4 may be chosen for all `t` at once.

## Main results

* `CayleyPath.continuousAt_readJ`, `CayleyPath.continuousAt_leadMat`, `CayleyPath.continuousAt_crStr`: the continuity in `(t, w)`;
* **`CayleyPath.exists_chartCoeff_path`**: the coefficients near a compact set, with one size of the neighbourhood;
* **`CayleyPath.exists_tightRadius_path`**: one radius for the conditions `IsTightVec`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The matrix `M` in two charts -/

section TwoCharts

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {ψ ψ' : OpenPartialHomeomorph Q E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : E × E}

variable (ψ ψ') in
/-- The derivative of `exp` along the fibre, in two charts. -/
private def fibD (p : E × E) : E →L[ℝ] E :=
  (rd ψ' (L.ex (tvec ψ p))).comp ((dexAt L ψ p).comp (ContinuousLinearMap.inr ℝ E E))

variable (ψ ψ') in
/-- `Γ` in two charts. -/
private def fibG (p : E × E) : E →L[ℝ] E :=
  complexPart (readJ J ψ p.1) (readJ J ψ' (ψ' (L.ex (tvec ψ p)))) (fibD L ψ ψ' p)

include hψ

private lemma contMDiffAt_exv (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) p :=
  ContMDiffAt.comp (g := L.ex) p (contMDiffAt_ex_of_mem L hO) (contMDiffAt_tvec hψ h1)

private lemma dexAt_fib (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (v : E) :
    dexAt L ψ p (0, v) = L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v) := by
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  have e2 : ∀ v, rd ψ (ψ.symm p.1) (dchartSymm ψ p.1 v) = v := fun v => by
    have := rd_rdInv hψ hq v
    rwa [rdInv, ψ.right_inv h1] at this
  have h := dexAt_inr (L := L) hψ hq (w := dchartSymm ψ p.1 p.2) hO (dchartSymm ψ p.1 v)
  rwa [ψ.right_inv h1, e2, e2] at h

include hψ'

private lemma eventually_dom (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ ψ.target ∧ tvec ψ q ∈ L.O ∧ L.ex (tvec ψ q) ∈ ψ'.source := by
  have b1 : ∀ᶠ q : E × E in 𝓝 p, q.1 ∈ ψ.target :=
    continuous_fst.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds h1)
  have b2 : ∀ᶠ q in 𝓝 p, tvec ψ q ∈ L.O :=
    (contMDiffAt_tvec hψ h1).continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds hO)
  have b3 : ∀ᶠ q in 𝓝 p, L.ex (tvec ψ q) ∈ ψ'.source :=
    (contMDiffAt_exv L hψ h1 hO).continuousAt.preimage_mem_nhds (ψ'.open_source.mem_nhds h2)
  filter_upwards [b1, b2, b3] with q c1 c2 c3 using ⟨c1, c2, c3⟩

private lemma continuousAt_fibD (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    ContinuousAt (fibD L ψ ψ') p := by
  have hc : ∀ {p : E × E}, p.1 ∈ ψ.target → tvec ψ p ∈ L.O → L.ex (tvec ψ p) ∈ ψ'.source →
      ContDiffAt ℝ ∞ (fun p => ψ' (L.ex (tvec ψ p))) p := fun {p} h1 hO h2 =>
    (((isSmoothChart_of_mem_maximalAtlas hψ').contMDiffAt h2).comp p (contMDiffAt_exv L hψ h1 hO)).contDiffAt
  have h3 : ContinuousAt (fun p => (fderiv ℝ (fun p => ψ' (L.ex (tvec ψ p))) p).comp (ContinuousLinearMap.inr ℝ E E)) p :=
    (((hc h1 hO h2).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).continuousAt
  refine h3.congr ?_
  filter_upwards [eventually_dom L hψ hψ' h1 hO h2] with q hq
  have h4 := dAt_comp (g := ψ') (f := fun p => L.ex (tvec ψ p)) (x := q)
    ((isSmoothChart_of_mem_maximalAtlas hψ').mdiff hq.2.2) ((contMDiffAt_exv L hψ hq.1 hq.2.1).mdifferentiableAt (by simp))
  rw [dAt_eq_fderiv] at h4
  exact congrArg (fun T : E × E →L[ℝ] E => T.comp (ContinuousLinearMap.inr ℝ E E)) h4

private lemma fibG_eq (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    fibG J L ψ ψ' p = (rd ψ' (L.ex (tvec ψ p))).comp ((trAt J L ψ p).comp (dchartSymm ψ p.1)) := by
  ext v
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  have e1 : ∀ v, readJ J ψ p.1 v = rd ψ (ψ.symm p.1) (J.J (ψ.symm p.1) (dchartSymm ψ p.1 v)) := fun v => rfl
  have e2 : ∀ v, dchartSymm ψ p.1 (rd ψ (ψ.symm p.1) v) = v := fun v => by
    have := rdInv_rd hψ hq v
    rwa [rdInv, ψ.right_inv h1] at this
  have e3 : ∀ w, trAt J L ψ p w = (1 / 2 : ℝ) •
      (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) w - J.J (L.ex (tvec ψ p))
        (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (J.J (ψ.symm p.1) w))) := fun w => rfl
  have e5 : ∀ v, fibD L ψ ψ' p v = rd ψ' (L.ex (tvec ψ p))
        (L.dex (ψ.symm p.1) (dchartSymm ψ p.1 p.2) (dchartSymm ψ p.1 v)) := fun v =>
    congrArg (rd ψ' (L.ex (tvec ψ p))) (dexAt_fib L hψ h1 hO v)
  change (1 / 2 : ℝ) • (fibD L ψ ψ' p v - readJ J ψ' (ψ' (L.ex (tvec ψ p))) (fibD L ψ ψ' p (readJ J ψ p.1 v))) =
    rd ψ' (L.ex (tvec ψ p)) (trAt J L ψ p (dchartSymm ψ p.1 v))
  rw [e5, e5, e3, e1, e2, readJ_apply h2, rdInv_rd hψ' h2, map_smul, map_sub]

private lemma isUnit_fibG (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    IsUnit (fibG J L ψ ψ' p) ↔ IsUnit (trAt J L ψ p) := by
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  let U : (E →L[ℝ] E)ˣ := ⟨rd ψ' (L.ex (tvec ψ p)), rdInv ψ' (L.ex (tvec ψ p)),
    by ext v; exact rd_rdInv hψ' h2 v, by ext v; exact rdInv_rd hψ' h2 v⟩
  let V : (E →L[ℝ] E)ˣ := ⟨dchartSymm ψ p.1, rd ψ (ψ.symm p.1),
    by
      ext v
      have := rdInv_rd hψ hq v
      rwa [rdInv, ψ.right_inv h1] at this,
    by
      ext v
      have := rd_rdInv hψ hq v
      rwa [rdInv, ψ.right_inv h1] at this⟩
  have e : fibG J L ψ ψ' p = U * (trAt J L ψ p * V) := fibG_eq J L hψ hψ' h1 hO h2
  rw [e, Units.isUnit_units_mul, Units.isUnit_mul_units]

/-- `M = Γ⁻¹ D₂exp` in two charts. -/
private lemma leadMat_eq (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ transportUnits L J) (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    leadMat J L ψ p = Ring.inverse (fibG J L ψ ψ' p) * fibD L ψ ψ' p := by
  have hu : IsUnit (trAt J L ψ p) := hO.2
  have hG := (isUnit_fibG J L hψ hψ' h1 hO.1 h2).2 hu
  have hq : ψ.symm p.1 ∈ ψ.source := ψ.map_target h1
  have e2 : ∀ v, dchartSymm ψ p.1 (rd ψ (ψ.symm p.1) v) = v := fun v => by
    have := rdInv_rd hψ hq v
    rwa [rdInv, ψ.right_inv h1] at this
  refine hG.mul_left_cancel ?_
  rw [← mul_assoc, Ring.mul_inverse_cancel _ hG, one_mul]
  ext v
  have h3 : leadMat J L ψ p v = rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p) (dexAt L ψ p (0, v))) := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • rd ψ (ψ.symm p.1) (Ring.inverse (trAt J L ψ p) (dexAt L ψ p (0, v)))) = _
    rw [smul_smul]; norm_num
  change fibG J L ψ ψ' p (leadMat J L ψ p v) = rd ψ' (L.ex (tvec ψ p)) (dexAt L ψ p (0, v))
  rw [h3, fibG_eq J L hψ hψ' h1 hO.1 h2]
  change rd ψ' (L.ex (tvec ψ p)) (trAt J L ψ p (dchartSymm ψ p.1 (rd ψ (ψ.symm p.1) _))) = _
  rw [e2]
  exact congrArg (rd ψ' (L.ex (tvec ψ p))) (congrArg (fun T : E →L[ℝ] E => T (dexAt L ψ p (0, v)))
    (Ring.mul_inverse_cancel _ hu))

end TwoCharts

/-! ## 2. The continuity in `(t, w)` -/

namespace CayleyPath

variable {om : SymplecticForm E Q} (P : CayleyPath om) (L : LocalAddition E Q) {ψ : OpenPartialHomeomorph Q E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

/-- A property which holds for `0 ≤ t ≤ 1` holds for all `t`. -/
lemma forall_of_Icc {p : AlmostComplexStructure E Q → Prop} (h : ∀ t ∈ Icc (0 : ℝ) 1, p (P.J t)) (t : ℝ) : p (P.J t) := by
  rcases le_total t 0 with h0 | h0
  · rw [P.J_of_le (h0.trans (by norm_num))]; exact h 0 ⟨le_rfl, zero_le_one⟩
  rcases le_total t 1 with h1 | h1
  · exact h t ⟨h0, h1⟩
  · rw [P.J_of_ge (le_trans (by norm_num) h1)]; exact h 1 ⟨zero_le_one, le_rfl⟩

include hψ

/-- `J_t` in a chart is continuous in `(t, a)`. -/
theorem continuousAt_readJ {y₀ : ℝ × E} (ha₀ : y₀.2 ∈ ψ.target) :
    ContinuousAt (fun y : ℝ × E => readJ (P.J y.1) ψ y.2) y₀ := by
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hψ ha₀
  have hs' : ContinuousAt (fun y : ℝ × E => ψ.symm y.2) y₀ :=
    ContinuousAt.comp (g := ψ.symm) (f := Prod.snd) (x := y₀) hs.continuousAt continuousAt_snd
  have h1 : ContinuousAt (inTC (fun y : ℝ × E => y.2) (fun y => ψ.symm y.2) (fun y => dchartSymm ψ y.2) y₀) y₀ :=
    ContinuousAt.comp (g := inTC (fun a : E => a) ψ.symm (fun a => dchartSymm ψ a) y₀.2) (f := Prod.snd) (x := y₀)
      (hs.mfderiv_const (m := ∞) (by simp)).continuousAt continuousAt_snd
  have h2 : ContinuousAt (inTC (fun y : ℝ × E => ψ.symm y.2) (fun y => ψ.symm y.2) (fun y => (P.J y.1).J (ψ.symm y.2)) y₀) y₀ :=
    ContinuousAt.comp (g := fun p : ℝ × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (P.J p.1).J (ψ.symm y₀.2) p.2)
      (f := fun y : ℝ × E => (y.1, ψ.symm y.2)) (x := y₀) (P.smooth (y₀.1, ψ.symm y₀.2)).continuousAt (continuousAt_fst.prodMk hs')
  have h3 : ContinuousAt (inTC (fun y : ℝ × E => ψ.symm y.2) (fun y => ψ (ψ.symm y.2)) (fun y => dchart ψ (ψ.symm y.2)) y₀) y₀ :=
    ContinuousAt.comp (g := inTC (fun q : Q => q) ψ (fun q => dchart ψ q) (ψ.symm y₀.2)) (f := fun y : ℝ × E => ψ.symm y.2)
      (x := y₀) ((contMDiffAt_of_mem_maximalAtlas hψ (ψ.map_target ha₀)).mfderiv_const (m := ∞) (by simp)).continuousAt hs'
  refine (h3.clm_comp (h2.clm_comp h1)).congr ?_
  filter_upwards [eventually_mem_chart (E := E) hs'] with y ha
  have hE : ∀ b c : E, b ∈ (chartAt E c).source := fun b c => by rw [chartAt_self_eq]; trivial
  rw [← inTC_comp (φ := fun y : ℝ × E => dchartSymm ψ y.2) (ψ := fun y => (P.J y.1).J (ψ.symm y.2)) (hE _ _) ha ha,
    ← inTC_comp (φ := fun y : ℝ × E => ((P.J y.1).J (ψ.symm y.2)).comp (dchartSymm ψ y.2))
      (ψ := fun y => dchart ψ (ψ.symm y.2)) (hE _ _) ha (hE _ _)]
  rw [inTC, inTangentCoordinates_model_space]
  rfl

variable {t₀ : ℝ} {w₀ : E × E}

/-- `Γ_t` in two charts is continuous in `(t, w)`. -/
private lemma continuousAt_fibG {ψ' : OpenPartialHomeomorph Q E} (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h : w₀.1 ∈ ψ.target) (hO : tvec ψ w₀ ∈ L.O) (h2 : L.ex (tvec ψ w₀) ∈ ψ'.source) :
    ContinuousAt (fun y : ℝ × (E × E) => fibG (P.J y.1) L ψ ψ' y.2) (t₀, w₀) := by
  have hsnd : ContinuousAt (Prod.snd : ℝ × (E × E) → E × E) (t₀, w₀) := continuousAt_snd
  have a1 : ContinuousAt (fun y : ℝ × (E × E) => readJ (P.J y.1) ψ y.2.1) (t₀, w₀) :=
    ContinuousAt.comp (g := fun y : ℝ × E => readJ (P.J y.1) ψ y.2) (f := fun y : ℝ × (E × E) => (y.1, y.2.1)) (x := (t₀, w₀))
      (P.continuousAt_readJ hψ (y₀ := (t₀, w₀.1)) h) (continuousAt_fst.prodMk hsnd.fst)
  have hex : ContinuousAt (fun p => ψ' (L.ex (tvec ψ p))) w₀ :=
    ContinuousAt.comp (g := ψ') (f := fun p => L.ex (tvec ψ p)) (x := w₀) (ψ'.continuousAt h2)
      (contMDiffAt_exv L hψ h hO).continuousAt
  have a2 : ContinuousAt (fun y : ℝ × (E × E) => readJ (P.J y.1) ψ' (ψ' (L.ex (tvec ψ y.2)))) (t₀, w₀) :=
    ContinuousAt.comp (g := fun y : ℝ × E => readJ (P.J y.1) ψ' y.2)
      (f := fun y : ℝ × (E × E) => (y.1, ψ' (L.ex (tvec ψ y.2)))) (x := (t₀, w₀))
      (P.continuousAt_readJ hψ' (y₀ := (t₀, ψ' (L.ex (tvec ψ w₀)))) (ψ'.map_source h2))
      (continuousAt_fst.prodMk (ContinuousAt.comp (g := fun p => ψ' (L.ex (tvec ψ p))) (f := Prod.snd) (x := (t₀, w₀)) hex hsnd))
  have a3 : ContinuousAt (fun y : ℝ × (E × E) => fibD L ψ ψ' y.2) (t₀, w₀) :=
    ContinuousAt.comp (g := fibD L ψ ψ') (f := Prod.snd) (x := (t₀, w₀)) (continuousAt_fibD L hψ hψ' h hO h2) hsnd
  exact ContinuousAt.comp (g := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) => complexPart p.1 p.2.1 p.2.2)
    (f := fun y : ℝ × (E × E) => (readJ (P.J y.1) ψ y.2.1, readJ (P.J y.1) ψ' (ψ' (L.ex (tvec ψ y.2))), fibD L ψ ψ' y.2))
    (x := (t₀, w₀)) (contDiff_complexPart (E := E)).continuous.continuousAt (a1.prodMk (a2.prodMk a3))

private lemma exists_inv (h : w₀ ∈ crDom (P.J t₀) L ψ) : ∃ (R : ℝ × (E × E) → E →L[ℝ] E) (D : E × E → E →L[ℝ] E),
    ContinuousAt R (t₀, w₀) ∧ ContinuousAt D w₀ ∧ IsUnit (R (t₀, w₀)) ∧ ∀ᶠ y in 𝓝 (t₀, w₀),
      (IsUnit (R y) → y.2 ∈ crDom (P.J y.1) L ψ) ∧
        (y.2 ∈ crDom (P.J y.1) L ψ → leadMat (P.J y.1) L ψ y.2 = Ring.inverse (R y) * D y.2) := by
  obtain ⟨ψ', hψ', h2⟩ : ∃ ψ' : OpenPartialHomeomorph Q E, ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
      L.ex (tvec ψ w₀) ∈ ψ'.source := ⟨_, chartAt_mem _, mem_chart_source E _⟩
  have hev : ∀ᶠ y : ℝ × (E × E) in 𝓝 (t₀, w₀), y.2.1 ∈ ψ.target ∧ tvec ψ y.2 ∈ L.O ∧ L.ex (tvec ψ y.2) ∈ ψ'.source :=
    (continuousAt_snd (p := (t₀, w₀))).eventually (eventually_dom L hψ hψ' h.1 h.2.1 h2)
  refine ⟨fun y => fibG (P.J y.1) L ψ ψ' y.2, fibD L ψ ψ', P.continuousAt_fibG L hψ hψ' h.1 h.2.1 h2,
    continuousAt_fibD L hψ hψ' h.1 h.2.1 h2,
    (isUnit_fibG (P.J t₀) L hψ hψ' h.1 h.2.1 h2).2 h.2.2, hev.mono fun y hy => ⟨fun hu => ?_, fun hc => ?_⟩⟩
  · exact ⟨hy.1, hy.2.1, (isUnit_fibG (P.J y.1) L hψ hψ' hy.1 hy.2.1 hy.2.2).1 hu⟩
  · exact leadMat_eq (P.J y.1) L hψ hψ' hc.1 hc.2 hy.2.2

/-- The pairs `(t, w)` for which `Γ` is invertible form an open set. -/
theorem eventually_mem_crDom (h : w₀ ∈ crDom (P.J t₀) L ψ) : ∀ᶠ y : ℝ × (E × E) in 𝓝 (t₀, w₀), y.2 ∈ crDom (P.J y.1) L ψ := by
  obtain ⟨R, D, hR, -, hu, h1⟩ := P.exists_inv L hψ h
  filter_upwards [h1, hR.eventually_mem (Units.isOpen.mem_nhds hu)] with y h2 h3 using h2.1 h3

/-- **`M_t(w)` is continuous in `(t, w)`.** -/
theorem continuousAt_leadMat (h : w₀ ∈ crDom (P.J t₀) L ψ) :
    ContinuousAt (fun y : ℝ × (E × E) => leadMat (P.J y.1) L ψ y.2) (t₀, w₀) := by
  obtain ⟨R, D, hR, hD, ⟨u, hu⟩, h1⟩ := P.exists_inv L hψ h
  have h2 : ContinuousAt (fun y => Ring.inverse (R y)) (t₀, w₀) :=
    ContinuousAt.comp (g := Ring.inverse) (f := R) (x := (t₀, w₀)) (by rw [← hu]; exact NormedRing.inverse_continuousAt u) hR
  have h3 : ContinuousAt (fun y : ℝ × (E × E) => D y.2) (t₀, w₀) :=
    ContinuousAt.comp (g := D) (f := Prod.snd) (x := (t₀, w₀)) hD continuousAt_snd
  refine (h2.mul h3).congr ?_
  filter_upwards [h1, P.eventually_mem_crDom L hψ h] with y h4 h5 using (h4.2 h5).symm

/-- The pairs `(t, w)` for which `M_t(w)` is invertible form an open set. -/
theorem eventually_mem_leadDom (h : w₀ ∈ leadDom (P.J t₀) L ψ) :
    ∀ᶠ y : ℝ × (E × E) in 𝓝 (t₀, w₀), y.2 ∈ leadDom (P.J y.1) L ψ := by
  filter_upwards [P.eventually_mem_crDom L hψ h.1, (P.continuousAt_leadMat L hψ h.1).eventually_mem (Units.isOpen.mem_nhds h.2)]
    with y h1 h2 using ⟨h1, h2⟩

/-- **`𝒥_t(w)` is continuous in `(t, w)`.** -/
theorem continuousAt_crStr (h : w₀ ∈ leadDom (P.J t₀) L ψ) :
    ContinuousAt (fun y : ℝ × (E × E) => crStr (P.J y.1) L ψ y.2) (t₀, w₀) := by
  have hM := P.continuousAt_leadMat L hψ h.1
  obtain ⟨u, hu⟩ := h.2
  have h2 : ContinuousAt (fun y : ℝ × (E × E) => Ring.inverse (leadMat (P.J y.1) L ψ y.2)) (t₀, w₀) :=
    ContinuousAt.comp (g := Ring.inverse) (f := fun y : ℝ × (E × E) => leadMat (P.J y.1) L ψ y.2) (x := (t₀, w₀))
      (by change ContinuousAt _ (leadMat (P.J t₀) L ψ w₀); rw [← hu]; exact NormedRing.inverse_continuousAt u) hM
  have a1 : ContinuousAt (fun y : ℝ × (E × E) => readJ (P.J y.1) ψ y.2.1) (t₀, w₀) :=
    ContinuousAt.comp (g := fun y : ℝ × E => readJ (P.J y.1) ψ y.2) (f := fun y : ℝ × (E × E) => (y.1, y.2.1)) (x := (t₀, w₀))
      (P.continuousAt_readJ hψ (y₀ := (t₀, w₀.1)) h.1.1) (continuousAt_fst.prodMk continuousAt_snd.fst)
  exact h2.clm_comp (a1.clm_comp hM)

/-! ## 3. The coefficients near a compact set -/

/-- **The coefficients near a compact set, with one size of the neighbourhood for all `t`.** -/
theorem exists_chartCoeff_path {K : Set (E × E)} (hK : IsCompact K) (hD : ∀ t, K ⊆ leadDom (P.J t) L ψ)
    (hc : ∀ t, ∀ w ∈ K, ‖(crStr (P.J t) L ψ w - readJ (P.J t) ψ w.1).comp (readJ (P.J t) ψ w.1)‖ < 1) :
    ∃ ε > 0, ∀ t, ∃ C : ChartCoeff (P.J t) L ψ K, C.ε = ε := by
  have key : ∀ᶠ y : E × E in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ K, x.2 + y ∈ leadDom (P.J x.1) L ψ ∧
      ‖(crStr (P.J x.1) L ψ (x.2 + y) - readJ (P.J x.1) ψ x.2.1).comp (readJ (P.J x.1) ψ x.2.1)‖ < 1 := by
    refine (isCompact_Icc.prod hK).eventually_forall_of_forall_eventually fun x hx => ?_
    obtain ⟨t, z⟩ := x
    have hz : z ∈ leadDom (P.J t) L ψ := hD t hx.2
    have hm : ContinuousAt (fun q : (E × E) × (ℝ × (E × E)) => (q.2.1, q.2.2 + q.1)) (0, (t, z)) := by fun_prop
    have e0 : (fun q : (E × E) × (ℝ × (E × E)) => (q.2.1, q.2.2 + q.1)) (0, (t, z)) = (t, z) := by simp
    have a1 : ContinuousAt (fun q : (E × E) × (ℝ × (E × E)) => crStr (P.J q.2.1) L ψ (q.2.2 + q.1)) (0, (t, z)) :=
      ContinuousAt.comp (g := fun y : ℝ × (E × E) => crStr (P.J y.1) L ψ y.2)
        (f := fun q : (E × E) × (ℝ × (E × E)) => (q.2.1, q.2.2 + q.1)) (x := (0, (t, z)))
        (by
          change ContinuousAt _ (t, z + 0)
          rw [add_zero]; exact P.continuousAt_crStr L hψ hz) hm
    have a2 : ContinuousAt (fun q : (E × E) × (ℝ × (E × E)) => readJ (P.J q.2.1) ψ q.2.2.1) (0, (t, z)) :=
      ContinuousAt.comp (g := fun y : ℝ × E => readJ (P.J y.1) ψ y.2)
        (f := fun q : (E × E) × (ℝ × (E × E)) => (q.2.1, q.2.2.1)) (x := (0, (t, z)))
        (P.continuousAt_readJ hψ (y₀ := (t, z.1)) hz.1.1) (by fun_prop)
    refine (hm.eventually (by rw [e0]; exact P.eventually_mem_leadDom L hψ hz)).and
      (((a1.sub a2).clm_comp a2).norm.eventually_lt continuousAt_const ?_)
    change ‖(crStr (P.J t) L ψ (z + 0) - readJ (P.J t) ψ z.1).comp (readJ (P.J t) ψ z.1)‖ < 1
    rw [add_zero]; exact hc t z hx.2
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε₀ / 2, half_pos hε₀, P.forall_of_Icc (p := fun J => ∃ C : ChartCoeff J L ψ K, C.ε = ε₀ / 2) fun t ht => ?_⟩
  have h1 : ∀ z ∈ K, ∀ w, dist w z < ε₀ → w ∈ leadDom (P.J t) L ψ ∧
      ‖(crStr (P.J t) L ψ w - readJ (P.J t) ψ z.1).comp (readJ (P.J t) ψ z.1)‖ < 1 := fun z hz w hw => by
    have := h0 (y := w - z) (by rwa [dist_zero_right, ← dist_eq_norm]) (t, z) ⟨ht, hz⟩
    simpa only [add_sub_cancel] using this
  have hK' : IsCompact (cthickening (ε₀ / 2) K) := hK.cthickening
  have hsub : cthickening (ε₀ / 2) K ⊆ leadDom (P.J t) L ψ := fun w hw => by
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' hε₀ (half_lt_self hε₀) K hw)
    exact (h1 z hz w hd).1
  have hth : thickening (ε₀ / 2) K ⊆ cthickening (ε₀ / 2) K := thickening_subset_cthickening _ _
  have ho := isOpen_leadDom (J := P.J t) (L := L) hψ
  have hcr : leadDom (P.J t) L ψ ⊆ crDom (P.J t) L ψ := fun _ h => h.1
  obtain ⟨Φ₁, b1, N₁, -, k1, -, e1⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK' hsub ((contDiffOn_crFst (J := P.J t) (L := L) hψ).mono hcr)
  obtain ⟨Φ₂, b2, N₂, -, k2, -, e2⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK' hsub ((contDiffOn_crSnd (J := P.J t) (L := L) hψ).mono hcr)
  obtain ⟨M, b3, N₃, -, k3, -, e3⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK' hsub ((contDiffOn_leadMat (J := P.J t) (L := L) hψ).mono hcr)
  obtain ⟨M', b4, N₄, -, k4, -, e4⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK' hsub (contDiffOn_leadInv (J := P.J t) (L := L) hψ)
  obtain ⟨G, b5, N₅, -, k5, -, e5⟩ :=
    exists_smooth_eqOn_nhds_vec ho hK' hsub (contDiffOn_crStr (J := P.J t) (L := L) hψ)
  exact ⟨{
    ε := ε₀ / 2
    ε_pos := half_pos hε₀
    Φ₁, Φ₂, M, M', G
    smooth₁ := b1
    smooth₂ := b2
    smooth_M := b3
    smooth_M' := b4
    smooth_G := b5
    dom := fun w hw => hsub (hth hw)
    eq₁ := fun w hw => e1 (k1 (hth hw))
    eq₂ := fun w hw => e2 (k2 (hth hw))
    eq_M := fun w hw => e3 (k3 (hth hw))
    eq_M' := fun w hw => e4 (k4 (hth hw))
    eq_G := fun w hw => e5 (k5 (hth hw))
    close := fun z hz w hw => by
      rw [e5 (k5 (hth (mem_thickening_iff.2 ⟨z, hz, hw⟩)))]
      exact (h1 z hz w (lt_trans hw (half_lt_self hε₀))).2.le }, rfl⟩

/-! ## 4. The radius -/

omit hψ in
/-- The conditions on the structures `𝒥_t` hold near the vector `0`, for all `t`. -/
theorem eventually_close_fibreStr_path (g : RiemMetric E Q) (q₀ : Q) : ∀ᶠ x in 𝓝 (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q),
    ∀ t ∈ Icc (0 : ℝ) 1, x ∈ transportUnits L (P.J t) → IsUnit (L.dex x.proj x.2) → ∀ v : E,
      metricNorm g (⟨x.proj, (fibreStr (P.J t) L x.proj x.2 - (P.J t).J x.proj) ((P.J t).J x.proj v)⟩ :
        TangentBundle 𝓘(ℝ, E) Q) ≤ 1 / 2 * metricNorm g (⟨x.proj, v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  let ψ := chartAt E q₀
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q₀
  have hq₀ : q₀ ∈ ψ.source := mem_chart_source E q₀
  have ht : ψ q₀ ∈ ψ.target := ψ.map_source hq₀
  let F : ℝ × (E × E) → E →L[ℝ] E := fun y =>
    (crStr (P.J y.1) L ψ y.2 - readJ (P.J y.1) ψ y.2.1).comp (readJ (P.J y.1) ψ y.2.1)
  let p₀ : E × E := (ψ q₀, 0)
  have h0v : tvec ψ (ψ q₀, 0) = (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
    have h := tvec_read hψ hq₀ (0 : E)
    rwa [map_zero] at h
  have hL : ∀ t, p₀ ∈ leadDom (P.J t) L ψ := fun t => by
    refine ⟨⟨ht, ?_⟩, by rw [leadMat_zero hψ ht]; exact isUnit_one⟩
    rw [h0v]; exact zeroAt_mem_transportUnits L (P.J t) q₀
  have hF0 : ∀ t, F (t, p₀) = 0 := fun t => by
    have h : crStr (P.J t) L ψ p₀ = readJ (P.J t) ψ (ψ q₀) := by
      rw [crStr, leadMat_zero hψ ht, Ring.inverse_one]; rfl
    change (crStr (P.J t) L ψ p₀ - readJ (P.J t) ψ (ψ q₀)).comp _ = 0
    rw [h, sub_self, ContinuousLinearMap.zero_comp]
  have hFc : ∀ t, ContinuousAt F (t, p₀) := fun t => by
    have a1 : ContinuousAt (fun y : ℝ × (E × E) => readJ (P.J y.1) ψ y.2.1) (t, p₀) :=
      ContinuousAt.comp (g := fun y : ℝ × E => readJ (P.J y.1) ψ y.2) (f := fun y : ℝ × (E × E) => (y.1, y.2.1)) (x := (t, p₀))
        (P.continuousAt_readJ hψ (y₀ := (t, ψ q₀)) ht) (continuousAt_fst.prodMk continuousAt_snd.fst)
    exact ((P.continuousAt_crStr L hψ (hL t)).sub a1).clm_comp a1
  have htv : ∀ p : E × E, p.1 ∈ ψ.target → ContinuousAt (tvec ψ) p := fun p hp => (contMDiffAt_tvec hψ hp).continuousAt
  have key : ∀ᶠ p in 𝓝 p₀, ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1,
      metricNorm g (tvec ψ (p.1, F (r.1, p) r.2)) < 1 / 2 * metricNorm g (tvec ψ (p.1, r.2)) := by
    refine (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)).eventually_forall_of_forall_eventually fun r hr => ?_
    obtain ⟨t, b⟩ := r
    have hb : b ∈ sphere (0 : E) 1 := hr.2
    have a0 : ContinuousAt (fun r : (E × E) × (ℝ × E) => F (r.2.1, r.1)) (p₀, (t, b)) :=
      ContinuousAt.comp (g := F) (f := fun r : (E × E) × (ℝ × E) => (r.2.1, r.1)) (x := (p₀, (t, b))) (hFc t) (by fun_prop)
    have a1 : ContinuousAt (fun r : (E × E) × (ℝ × E) => tvec ψ (r.1.1, F (r.2.1, r.1) r.2.2)) (p₀, (t, b)) := by
      refine ContinuousAt.comp (g := tvec ψ) (f := fun r : (E × E) × (ℝ × E) => (r.1.1, F (r.2.1, r.1) r.2.2))
        (x := (p₀, (t, b))) (htv _ ht) ?_
      exact (continuousAt_fst.fst).prodMk (a0.clm_apply (by fun_prop))
    have a2 : ContinuousAt (fun r : (E × E) × (ℝ × E) => tvec ψ (r.1.1, r.2.2)) (p₀, (t, b)) :=
      ContinuousAt.comp (g := tvec ψ) (f := fun r : (E × E) × (ℝ × E) => (r.1.1, r.2.2)) (x := (p₀, (t, b))) (htv _ ht)
        (by fun_prop)
    refine ((continuous_metricNorm g).continuousAt.comp a1).eventually_lt
      (continuousAt_const.mul ((continuous_metricNorm g).continuousAt.comp a2)) ?_
    change metricNorm g (tvec ψ (ψ q₀, F (t, p₀) b)) < 1 / 2 * metricNorm g (tvec ψ (ψ q₀, b))
    have e2 : tvec ψ (ψ q₀, b) = (⟨q₀, rdInv ψ q₀ b⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq₀ (rdInv ψ q₀ b)
      rwa [rd_rdInv hψ hq₀] at h
    have hb0 : rdInv ψ q₀ b ≠ 0 := fun h => by
      have h1 := rd_rdInv hψ hq₀ b
      rw [h, map_zero] at h1
      rw [mem_sphere_zero_iff_norm, ← h1, norm_zero] at hb
      exact zero_ne_one hb
    have e1 : tvec ψ (ψ q₀, F (t, p₀) b) = (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) := by rw [hF0]; exact h0v
    rw [e1, e2, metricNorm_zero]
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (g.pos q₀ _ hb0))
  have hx : ContinuousAt (fun x : TangentBundle 𝓘(ℝ, E) Q => (ψ x.proj, rd ψ x.proj x.2)) (⟨q₀, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) :=
    ((ψ.continuousAt hq₀).comp (f := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (x := ⟨q₀, 0⟩)
      continuous_proj'.continuousAt).prodMk
      ((contMDiffOn_vecCoord hψ).contMDiffAt ((isOpen_over ψ).mem_nhds hq₀)).continuousAt
  have hx0 : (fun x : TangentBundle 𝓘(ℝ, E) Q => (ψ x.proj, rd ψ x.proj x.2)) ⟨q₀, 0⟩ = p₀ :=
    Prod.ext rfl (map_zero (rd ψ q₀))
  filter_upwards [hx.eventually (by rw [hx0]; exact key), (isOpen_over ψ).mem_nhds (x := ⟨q₀, 0⟩) hq₀] with x h1 hq t ht hu hd v
  obtain ⟨q, w⟩ := x
  change q ∈ ψ.source at hq
  have hM := isUnit_fibreMat hu.2 hd
  by_cases hv : v = 0
  · subst hv
    have : (fibreStr (P.J t) L q w - (P.J t).J q) ((P.J t).J q (0 : E)) = (0 : E) := by
      rw [show (P.J t).J q (0 : E) = (0 : E) from map_zero ((P.J t).J q : E →L[ℝ] E)]
      exact map_zero (fibreStr (P.J t) L q w - (P.J t).J q)
    refine le_of_eq ((congrArg (fun z : E => metricNorm g (⟨q, z⟩ : TangentBundle 𝓘(ℝ, E) Q)) this).trans ?_)
    change metricNorm g (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = 1 / 2 * metricNorm g (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q)
    rw [metricNorm_zero, mul_zero]
  · set c := rd ψ q v with hc
    have hc0 : ‖c‖ ≠ 0 := fun h => hv (rd_injective hψ hq (by rw [← hc, norm_eq_zero.1 h, map_zero]))
    have h2 := h1 (t, ‖c‖⁻¹ • c)
      ⟨ht, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0]⟩
    have e1 : tvec ψ (ψ q, ‖c‖⁻¹ • c) = (⟨q, ‖c‖⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq (‖c‖⁻¹ • v)
      rwa [map_smul] at h
    have e2 : tvec ψ (ψ q, F (t, (ψ q, rd ψ q w)) (‖c‖⁻¹ • c)) =
        (⟨q, ‖c‖⁻¹ • (fibreStr (P.J t) L q w - (P.J t).J q) ((P.J t).J q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      have h := tvec_read hψ hq (‖c‖⁻¹ • (fibreStr (P.J t) L q w - (P.J t).J q) ((P.J t).J q v))
      rw [map_smul, ← strDiff_read hψ hq hu.1 hM v] at h
      rw [map_smul]; exact h
    change metricNorm g (tvec ψ (ψ q, F (t, (ψ q, rd ψ q w)) (‖c‖⁻¹ • c))) < 1 / 2 * metricNorm g (tvec ψ (ψ q, ‖c‖⁻¹ • c)) at h2
    rw [e1, e2, metricNorm_smul_eq, metricNorm_smul_eq] at h2
    have h3 : 0 < |‖c‖⁻¹| := abs_pos.2 (inv_ne_zero hc0)
    have h4 : |‖c‖⁻¹| * metricNorm g (⟨q, (fibreStr (P.J t) L q w - (P.J t).J q) ((P.J t).J q v)⟩ : TangentBundle 𝓘(ℝ, E) Q) <
        |‖c‖⁻¹| * (1 / 2 * metricNorm g (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q)) := h2.trans_eq (by ring)
    exact (lt_of_mul_lt_mul_left h4 h3.le).le

omit hψ in
/-- **There is a radius for which all shorter vectors satisfy the conditions `IsTightVec` for all `J_t`.** -/
theorem exists_tightRadius_path [CompactSpace Q] [T2Space Q] (g : RiemMetric E Q) : ∃ (ρ : ExpRadius L g) (ε : ℝ), ρ.ε < ε ∧
    ∀ t, ∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε → IsTightVec (P.J t) L g q w := by
  obtain ⟨ε₀, hε₀, h2⟩ := exists_expRadius L g
  obtain ⟨ε₁, hε₁, h3⟩ := exists_radius g ((fun q => (P.eventually_transportUnits L q).and (P.eventually_close_fibreStr_path L g q)))
  have hpos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  obtain ⟨ρ, hρ⟩ := h2 _ hpos (min_le_left _ _)
  obtain ⟨ρ', h3'⟩ := h2 (min (ρ.ε / 2) ε₀) (lt_min (half_pos ρ.pos) hε₀) (min_le_right _ _)
  refine ⟨ρ', ρ.ε, h3'.le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self ρ.pos)),
    P.forall_of_Icc (p := fun J => ∀ (q : Q) (w : E), metricNorm g (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) < ρ.ε →
      IsTightVec J L g q w) fun t ht q w hw => ?_⟩
  obtain ⟨k1, k2⟩ := h3 ⟨q, w⟩ (hw.trans_le (hρ.le.trans (min_le_right _ _)))
  exact ⟨k1 t, ρ.isUnit_dex hw, k2 t ht (k1 t) (ρ.isUnit_dex hw)⟩

end CayleyPath

end GWMemoir.General
