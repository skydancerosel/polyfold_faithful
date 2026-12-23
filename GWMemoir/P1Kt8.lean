import GWMemoir.P1WId17
import GWMemoir.P1Kt2

/-!
# Forms along maps of class `K` into `S²`: products and changes of charts in the class `r ≤ K`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8): the classes
`(m + 3, δ_m)` of the maps and `(k + 2, δ_k)` of the forms, `k ≤ m + 1`.

Let `K ≥ 3` be the class of the maps and `2 ≤ r ≤ K` the class of the forms (`P1ktKr K r`).  These are
the statements of the files `P1WId3`–`P1WId11`, made there for `K = 3`, `r = 2`.

* `p1ktw_mul`, `p1ktw_bilin`: the product of a function of class `K` and one of class `r`;
* `P1ktwU K u y`, `P1ktwF r u ξ y`, `P1ktwL K u v L y`: the classes of a map, of a form along `u`, and
  of a family of linear maps `T_{u(y)} → T_{v(y)}`, read in `ℝ³`;
* `p1ktw_L_trM`, `p1ktw_L_trN`: the transports of the two local additions; `P1ktwL.inv`: the inverse;
* **`p1ktw_F_iff`**: the class `r` read in `ℝ³` and the class `H^r_loc` of the library;
* `P1ktwMu K F F₀`: the limits of class `H^K` at the end of a half-cylinder; `P1ktwMu.bilin`: they are
  multipliers of the class `(r, δ)`; `p1ktw_node_change`: independence of the holomorphic coordinate.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.AreaR

noncomputable section

namespace GWMemoir

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-- **The classes `2 ≤ r ≤ K`.** -/
class P1ktKr (K r : ℕ) : Prop where
  hr : 2 ≤ r
  le : r ≤ K

/-! ## 1. Products -/

section Prod

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {L : (ℝ × ℝ) ≃L[ℝ] V} {w : V}

/-- `T ∘ g` is of class `k ≥ 3` for `g` of class `k` and `T` smooth near the value. -/
theorem p1ktw_sob_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {z : V}
    (hg : SobInvAt L K g z) {T : E → F} {U : Set E} (hU : IsOpen U) (hgz : g z ∈ U)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) : SobInvAt L K (fun v => T (g v)) z := by
  exact nodeQH_sobInvAt_comp Fact.out hg hU hgz hT

/-- **The product of two functions of the classes `K` and `r`.** -/
theorem p1ktw_mul {f g : V → ℝ} (hf : SobInvAt L K f w) (hg : SobInvAt L r g w) :
    SobInvAt L r (fun v => f v * g v) w := by
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hf.2.and hg.2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  refine saG_sobInvAt_of_cut (hf.1.mul hg.1) (ε := ε * (1 / 16)) (by positivity) fun ℓ => ?_
  obtain ⟨a, ha⟩ := h1 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨b, hb⟩ := h2 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul (m := K) (k := r) Fact.out (P1ktKr.hr (K := K)) P1ktKr.le
    le_rfl le_rfl a b
  have hP : SobInvGood r fun p =>
      sobInv_χ p ^ 2 * (f (sobInv_pl L w ε p) * g (sobInv_pl L w ε p)) := by
    refine (saG_good_of_H _ c).congr_ae ?_
    filter_upwards [ha, hb, hc] with p h1 h2 h3
    rw [h3, h1, h2]
    simp only [sobInv_cut, ContinuousLinearMap.id_apply]
    ring
  have hcen : sobInv_pl L w ε (0, 1 / 2) = w := by simp [sobInv_pl]
  have h := saG_good_recut (k := r) hP (p₁ := (0, 1 / 2)) (ρ := 1 / 16) (by norm_num)
    (b := fun p => sobInv_χ p ^ 2)
    (G := fun p => f (sobInv_pl L w (ε * (1 / 16)) p) * g (sobInv_pl L w (ε * (1 / 16)) p))
    (sobInv_contDiff_χ.pow 2)
    (fun p _ => by simp only [saG_pl_theta, hcen])
    (fun p hp => pow_ne_zero 2 (saG_chi_pos (saG_theta_small (by norm_num) hp)).ne')
    (fun p hp => saG_mem_strip (saG_theta_small (by norm_num) hp).le)
  refine (h.const_mul (ℓ 1)).congr_ae (Eventually.of_forall fun p => ?_)
  have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
    rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  simp only [sobInv_cut]
  rw [hℓ (f _ * g _)]
  ring

/-- **The product `B(f, g)` of maps of the classes `K` and `r`**, `B` bilinear. -/
theorem p1ktw_bilin (B : E →L[ℝ] F →L[ℝ] G)
    {f : V → E} {g : V → F} (hf : SobInvAt L K f w) (hg : SobInvAt L r g w) :
    SobInvAt L r (fun v => B (f v) (g v)) w := by
  have h := p1wi_sum (L := L) (k := r) (w := w) Finset.univ fun i _ =>
    p1wi_sum (L := L) (k := r) (w := w) Finset.univ fun j _ =>
      gwIsoCmpA_sobInvAt_vec (p1ktw_mul (p1wi_coord hf i) (p1wi_coord hg j))
        (B (Module.finBasis ℝ E i) (Module.finBasis ℝ F j))
  refine h.congr (Eventually.of_forall fun v => ?_)
  have e : B (f v) (g v) = B (∑ i, p1wiCo E i (f v) • Module.finBasis ℝ E i)
      (∑ j, p1wiCo F j (g v) • Module.finBasis ℝ F j) := by rw [p1wiCo_sum, p1wiCo_sum]
  refine Eq.trans ?_ e.symm
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- `T ∘ f` is of class `K` for `f` of class `K` and `T` smooth near `f(w)`. -/
theorem p1ktw_comp {f : V → E} (hf : SobInvAt L K f w) {T : E → F}
    (hT : ∀ᶠ y in 𝓝 (f w), ContDiffAt ℝ ∞ T y) : SobInvAt L K (fun v => T (f v)) w := by
  obtain ⟨U, hU, hUo, hw⟩ := _root_.eventually_nhds_iff.1 hT
  exact p1ktw_sob_comp hf hUo hw hU

/-- The composition of a class `K` and a class `r` family of linear maps. -/
theorem p1ktw_clm32 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L K A w)
    (hB : SobInvAt L r B w) : SobInvAt L r (fun v => (A v).comp (B v)) w :=
  p1ktw_bilin (ContinuousLinearMap.compL ℝ E F G) hA hB

theorem p1ktw_clm23 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L r A w)
    (hB : SobInvAt L K B w) : SobInvAt L r (fun v => (A v).comp (B v)) w :=
  p1ktw_bilin (ContinuousLinearMap.compL ℝ E F G).flip hB hA

theorem p1ktw_clm33 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L K A w)
    (hB : SobInvAt L K B w) : SobInvAt L K (fun v => (A v).comp (B v)) w :=
  p1ktw_comp (p1wi_pair hA hB) (T := fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2)
    (Eventually.of_forall fun _ => contDiffAt_fst.clm_comp contDiffAt_snd)

end Prod

/-! ## 2. The classes along a map -/

section Cls

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]

/-- The map `u` is of class `K` at `y`. -/
abbrev P1ktwU (K : ℕ) (u : S2 → S2) (y : S2) : Prop := SobInvHloc K (fun y => (u y : E3)) y

/-- **The form `ξ` along `u` is of class `r` at `y`.** -/
abbrev P1ktwF (r : ℕ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (y : S2) : Prop :=
  SobInvHloc r (fun y => p1wiHat y (u y) (ξ y)) y

/-- A family of maps `L(y) : T_{u(y)} → T_{v(y)}` of class `K` at `y`. -/
abbrev P1ktwL (K : ℕ) (u v : S2 → S2) (L : S2 → E2 →L[ℝ] E2) (y : S2) : Prop :=
  SobInvHloc K (fun y => p1wiHat (u y) (v y) (L y)) y

variable {u v w : S2 → S2} {y : S2} {ξ ζ : S2 → E2 →L[ℝ] E2} {L K' : S2 → E2 →L[ℝ] E2}

theorem P1ktwF.comp (hL : P1ktwL K u v L y) (hξ : P1ktwF r u ξ y) :
    P1ktwF r v (fun y => (L y).comp (ξ y)) y := by
  refine SobInvAt.congr (p1ktw_clm32 hL hξ) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_comp _ _ _ _ _).symm

theorem P1ktwL.comp (hK : P1ktwL K v w K' y) (hL : P1ktwL K u v L y) :
    P1ktwL K u w (fun y => (K' y).comp (L y)) y := by
  refine SobInvAt.congr (p1ktw_clm33 hK hL) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_comp _ _ _ _ _).symm

/-- A smooth function of the two maps is of class `K`. -/
theorem p1ktw_hloc_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hu : P1ktwU K u y) (hv : P1ktwU K v y) {T : E3 × E3 → E}
    (hT : ∀ᶠ p in 𝓝 ((u y : E3), (v y : E3)), ContDiffAt ℝ ∞ T p) :
    SobInvHloc K (fun x => T (u x, v x)) y := by
  refine p1ktw_comp (p1wi_pair hu hv) (T := T) ?_
  simp only [Function.comp_apply, extChartAt_to_inv]
  exact hT

/-- **The transports of the radial local addition are of class `K`.** -/
theorem p1ktw_L_trM {η : S2 → E2} (hu : P1ktwU K u y)
    (hv : P1ktwU K (fun x => ncM_localAddition.ex ⟨u x, η x⟩) y) :
    P1ktwL K u (fun x => ncM_localAddition.ex ⟨u x, η x⟩)
      (fun x => ncM_localAddition.transport jStd (u x) (η x)) y :=
  p1wi_hloc_congr (p1ktw_hloc_two hu hv (Eventually.of_forall fun _ => contDiff_p1wiTrM.contDiffAt))
    (Eventually.of_forall fun x => (p1wi_trM (u x) (η x)).symm)

/-- **The transports of `p1NLoc` are of class `K`.** -/
theorem p1ktw_L_trN {η : S2 → E2} (hu : P1ktwU K u y)
    (hv : P1ktwU K (fun x => p1NLoc.ex ⟨u x, η x⟩) y) :
    P1ktwL K u (fun x => p1NLoc.ex ⟨u x, η x⟩)
      (fun x => p1NLoc.transport jStd (u x) (η x)) y :=
  p1wi_hloc_congr (p1ktw_hloc_two hu hv (contDiffAt_p1wiTrN (p1wi_trN (u y) (η y)).2))
    (Eventually.of_forall fun x => ((p1wi_trN (u x) (η x)).1).symm)

/-- **The inverse of a family of class `K` is of class `K`.** -/
theorem P1ktwL.inv (hu : P1ktwU K u y) (hv : P1ktwU K v y) (hL : P1ktwL K u v L y)
    (h : ∀ x, (K' x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K' x) = ContinuousLinearMap.id ℝ E2) : P1ktwL K v u K' y := by
  have h1 := p1ktw_comp (p1wi_pair hL (p1wi_pair hu hv))
    (T := fun p : (E3 →L[ℝ] E3) × E3 × E3 => Ring.inverse (p1wiFl p.2.1 p.2.2 p.1) -
      (innerSL ℝ p.2.2).smulRight p.2.1) ?_
  · refine SobInvAt.congr h1 (Eventually.of_forall fun a => ?_)
    exact (p1wi_inv (h _) (h' _)).2.symm
  · have hF : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => p1wiFl p.2.1 p.2.2 p.1 :=
      contDiff_fst.add (p1wi_smulRight (contDiff_fst.comp contDiff_snd)
        (contDiff_snd.comp contDiff_snd))
    have hG : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => (innerSL ℝ p.2.2).smulRight p.2.1 :=
      p1wi_smulRight (contDiff_snd.comp contDiff_snd) (contDiff_fst.comp contDiff_snd)
    refine (hF.continuous.continuousAt.eventually (Units.isOpen.mem_nhds ?_)).mono fun p hp => ?_
    · exact (p1wi_inv (h _) (h' _)).1
    · obtain ⟨U, hU⟩ := hp
      refine ContDiffAt.sub ?_ hG.contDiffAt
      refine ContDiffAt.comp p (g := Ring.inverse) ?_ hF.contDiffAt
      rw [← hU]
      exact contDiffAt_ringInverse ℝ U

/-- **`ξ̂` is of class `r` at `y₀` exactly when the form read in charts is.** -/
theorem p1ktw_form_chart {c q₀ y₀ : S2} (hu : P1ktwU K u y₀)
    (hy : y₀ ∈ (extChartAt 𝓘(ℝ, E2) c).source) (hq : u y₀ ∈ (extChartAt 𝓘(ℝ, E2) q₀).source)
    (ξ : S2 → E2 →L[ℝ] E2) : P1ktwF r u ξ y₀ ↔
      SobInvAt sobInv_LE2 r (p1wiCh u ξ c q₀) (extChartAt 𝓘(ℝ, E2) c y₀) := by
  set ψ := extChartAt 𝓘(ℝ, E2) c
  have hsy : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hy
  have hu' := (p1wi_hloc_chart hy _).1 hu
  have hcs : Tendsto ψ.symm (𝓝 (ψ y₀)) (𝓝 y₀) := by
    have := (contMDiff_s2_symm c).continuous.tendsto (ψ y₀)
    rwa [hsy] at this
  have huc : ContinuousAt u y₀ := by
    have h1 := SobInvHloc.continuousAt hu
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1
  have hev : ∀ᶠ x in 𝓝 (ψ y₀), u (ψ.symm x) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source :=
    hcs.eventually (huc.preimage_mem_nhds ((isOpen_extChartAt_source q₀).mem_nhds hq))
  rw [P1ktwF, p1wi_hloc_chart hy]
  constructor
  · intro h
    have hA : SobInvAt sobInv_LE2 K (fun x => p1wiT1 q₀ (u (ψ.symm x))) (ψ y₀) := by
      refine p1ktw_comp hu' (T := p1wiT1 q₀) ?_
      change ∀ᶠ e in 𝓝 (u (ψ.symm (ψ y₀)) : E3), _
      rw [hsy]
      exact p1wiT1_smooth hq
    have hB : SobInvAt sobInv_LE2 K (p1wiT2 c) (ψ y₀) :=
      p1wi_smooth (Eventually.of_forall fun _ => (contDiff_p1wiT2 c).contDiffAt)
    refine (p1ktw_clm32 hA (p1ktw_clm23 h hB)).congr (hev.mono fun x hx => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    change p1wiT1 q₀ (u (ψ.symm x)) (incD (u (ψ.symm x)) (ξ (ψ.symm x)
      (retrD (ψ.symm x) (p1wiT2 c x w)))) = _
    rw [p1wiT1_incD hx, p1wiT2_eq]
    change tangentCoordChange 𝓘(ℝ, E2) _ q₀ _ (ξ (ψ.symm x) (retrD (ψ.symm x)
      (incD (ψ.symm x) (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x) w)))) = _
    rw [retrD_incD]
    rfl
  · intro h
    have hA : SobInvAt sobInv_LE2 K (fun x => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀
        (retr (u (ψ.symm x) : E3)))) (ψ y₀) := by
      refine p1ktw_comp hu' (T := fun e => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr e))) ?_
      change ∀ᶠ e in 𝓝 (u (ψ.symm (ψ y₀)) : E3), _
      rw [hsy]
      exact (p1wi_chart_retr hq).mono fun e he => (contDiff_p1wiT2 q₀).contDiffAt.comp e he
    have hB : SobInvAt sobInv_LE2 K (fun x => p1wiT1 c (ψ.symm x)) (ψ y₀) := by
      refine p1ktw_comp ((p1wi_hloc_chart hy _).1 (p1wi_hloc_id K)) (T := p1wiT1 c) ?_
      change ∀ᶠ e in 𝓝 (ψ.symm (ψ y₀) : E3), _
      rw [hsy]
      exact p1wiT1_smooth hy
    refine (p1ktw_clm32 hA (p1ktw_clm23 h hB)).congr (hev.mono fun x hx => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    change p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr (u (ψ.symm x) : E3)))
      (tangentCoordChange 𝓘(ℝ, E2) (u (ψ.symm x)) q₀ (u (ψ.symm x)) (ξ (ψ.symm x)
        (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x) (p1wiT1 c (ψ.symm x) w)))) = _
    rw [retr_coe, p1wiT2_chart hx, p1wiT1_eq (s2_symm_mem_source c x)]
    change incD (u (ψ.symm x)) (tangentCoordChange 𝓘(ℝ, E2) q₀ (u (ψ.symm x)) (u (ψ.symm x))
      (tangentCoordChange 𝓘(ℝ, E2) (u (ψ.symm x)) q₀ (u (ψ.symm x)) (ξ (ψ.symm x)
        (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x)
          (tangentCoordChange 𝓘(ℝ, E2) (ψ.symm x) c (ψ.symm x) (retrD (ψ.symm x) w)))))) = _
    rw [s2_tcc_inv _ _ hx, s2_tcc_inv _ _ (s2_symm_mem_source c x)]
    rfl

/-- **The class `r` read in `ℝ³` is continuity and the class `H^r_loc`** of the library. -/
theorem p1ktw_F_iff (hu : ∀ᶠ x in 𝓝 y, ContinuousAt u x) (hu3 : P1ktwU K u y) :
    (P1ktwF r u ξ y ∧ ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => p1wiHat x (u x) (ξ x)) x) ↔
      (∀ᶠ x in 𝓝 y, ContinuousAt (formAt (X := sphere3) u x ξ) x) ∧
        sphere3.IsFormHlocNear r u ξ y := by
  set ψ := extChartAt 𝓘(ℝ, E2) y with hψ
  have hsy : ψ.symm (ψ y) = y := ψ.left_inv (mem_extChartAt_source y)
  have hcs : Tendsto ψ.symm (𝓝 (ψ y)) (𝓝 y) := by
    have := (contMDiff_s2_symm y).continuous.tendsto (ψ y)
    rwa [hsy] at this
  have hsrc : ∀ᶠ x in 𝓝 y, u x ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source :=
    hu.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds (u y))
  have hcont : (∀ᶠ x in 𝓝 y, ContinuousAt (formAt (X := sphere3) u x ξ) x) ↔
      ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => p1wiHat x (u x) (ξ x)) x :=
    eventually_congr (hu.mono fun x hx => (p1wi_cont_iff hx).symm)
  rw [hcont, and_comm]
  refine and_congr_right fun hc => ?_
  rw [p1ktw_form_chart hu3 (mem_extChartAt_source y) (mem_extChartAt_source (u y)) ξ]
  constructor
  · intro h
    have hpl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
        u (ψ.symm (sphere3.place y ε p)) ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source := by
      obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (hcs.eventually hsrc)
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / 4 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0 p hp
      have hε0 : 0 < ε := hε0
      refine hrs ?_
      obtain ⟨h1, h2⟩ := sobInv_K_bdd (p := p) (show _ ≤ (1 / 8 : ℝ) from hp.le)
      rw [dist_eq_norm]
      change ‖ψ y + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2)) -
        ψ y‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have h3 : ‖(EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)‖ ≤
          |p.1| + |p.2 - 1/2| := by
        refine (norm_add_le _ _).trans ?_
        simp
      nlinarith [norm_nonneg
        (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)]
    obtain ⟨ε, ⟨hg, hpl⟩, hε⟩ := ((h.2.and hpl).and self_mem_nhdsWithin).exists
    refine ⟨ε, hε, fun p hp => ⟨s2_mem_target y _, hpl p hp⟩, fun i ℓ => ?_⟩
    exact (hg (ℓ.comp (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i 1)))).memH
  · rintro ⟨ε, hε, -, hH⟩
    have hcc : ∀ᶠ x in 𝓝 (ψ y), ContinuousAt (p1wiCh u ξ y (u y)) x := by
      filter_upwards [hcs.eventually hc, hcs.eventually hu, hcs.eventually hsrc,
        hcs.eventually hsrc.eventually_nhds] with x h1 h2 h3 h3'
      have hxs := s2_symm_mem_source y x
      have hxx : ψ (ψ.symm x) = x := ψ.right_inv (s2_mem_target y x)
      have hsc : ContinuousAt ψ.symm x := (contMDiff_s2_symm y).continuous.continuousAt
      have h4 : ContinuousAt (fun q => formAt (X := sphere3) u y ξ q) (ψ.symm x) := by
        have h5 : ∀ᶠ q in 𝓝 (ψ.symm x), q ∈ (extChartAt 𝓘(ℝ, E2) y).source :=
          (isOpen_extChartAt_source y).mem_nhds hxs
        refine ContinuousAt.congr ?_
          (h5.mp (h3'.mono fun q hq hq' => (p1wi_formAt_hat hq' hq).symm))
        refine ContinuousAt.clm_comp ?_ (h1.clm_comp ?_)
        · refine ContinuousAt.comp (g := p1wiT1 (u y)) (f := fun x => (u x : E3)) ?_
            (continuous_subtype_val.continuousAt.comp h2)
          exact (p1wiT1_smooth h3).self_of_nhds.continuousAt
        · exact (contDiff_p1wiT2 y).continuous.continuousAt.comp (continuousAt_extChartAt' hxs)
      exact ContinuousAt.comp (g := formAt (X := sphere3) u y ξ) h4 hsc
    have h2 : ∀ i : Fin 2, SobInvAt sobInv_LE2 r
        (fun x => p1wiCh u ξ y (u y) x (EuclideanSpace.single i 1)) (ψ y) := fun i =>
      p1wi_of_memH' (hcc.mono fun x hx => hx.clm_apply continuousAt_const) hε fun ℓ => hH i ℓ
    have h3 := (gwIsoIR_sobInvAt_clm (h2 0)
      (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 0))).add
      (gwIsoIR_sobInvAt_clm (h2 1) (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 1)))
    refine h3.congr (Eventually.of_forall fun x => ContinuousLinearMap.ext fun v => ?_)
    conv_rhs => rw [← single_add_single_eq v, single_eq_smul 0 (v 0), single_eq_smul 1 (v 1),
      map_add, map_smul, map_smul]
    rfl

/-- **The map of a stable map is of class `K` in `ℝ³`** at the points off the nodes. -/
theorem p1ktw_U_of_isHlocNear {u : S2 → S2} (hu : Continuous u) {z : S2}
    (h : sphere3.IsHlocNear (E := E2) K u z) : P1ktwU K u z := by
  obtain ⟨ε, hε, -, hH⟩ := h
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set φ := extChartAt 𝓘(ℝ, E2) (u z)
  have hsy : ψ.symm (ψ z) = z := ψ.left_inv (mem_extChartAt_source z)
  have hsc : Continuous ψ.symm := (contMDiff_s2_symm z).continuous
  have hsrc : ∀ᶠ x in 𝓝 (ψ z), u (ψ.symm x) ∈ φ.source := by
    refine (hu.comp hsc).continuousAt.preimage_mem_nhds ?_
    change φ.source ∈ 𝓝 (u (ψ.symm (ψ z)))
    rw [hsy]
    exact extChartAt_source_mem_nhds _
  have h1 : SobInvAt sobInv_LE2 K (fun x => φ (u (ψ.symm x))) (ψ z) := by
    refine p1wi_of_memH' (hsrc.mono fun x hx => ?_) hε fun ℓ => hH ℓ
    exact ContinuousAt.comp (g := φ) (f := fun x => u (ψ.symm x)) (continuousAt_extChartAt' hx)
      (hu.comp hsc).continuousAt
  have h2 := p1ktw_comp h1 (T := s2Inc (u z))
    (Eventually.of_forall fun _ => (contDiff_s2Inc _).contDiffAt)
  refine SobInvAt.congr h2 (hsrc.mono fun x hx => ?_)
  exact congrArg Subtype.val (φ.left_inv hx)

/-- **`dN` along a map of class `K` is of class `K`.** -/
theorem p1ktw_L_smooth {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1ktwU K u y) :
    P1ktwL K u (N ∘ u) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (u y)) y := by
  refine SobInvAt.congr (p1ktw_comp hu
    (T := fun e => fderiv ℝ (fun e : E3 => (N (retr e) : E3)) e) ?_)
    (Eventually.of_forall fun a => ?_)
  · change ∀ᶠ e in 𝓝 (u ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)) : E3), _
    rw [extChartAt_to_inv]
    exact p1wi_d_smooth hN (u y)
  · exact (p1wi_hat_d hN _).symm

theorem p1ktw_U_smooth {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1ktwU K u y) :
    P1ktwU K (N ∘ u) y := by
  have h0 : ∀ᶠ e in 𝓝 (u y : E3), e ≠ 0 := isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere _)
  refine SobInvAt.congr (p1ktw_comp hu (T := fun e => (N (retr e) : E3)) ?_)
    (Eventually.of_forall fun a => ?_)
  · change ∀ᶠ e in 𝓝 (u ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)) : E3), _
    rw [extChartAt_to_inv]
    exact h0.mono fun e he => contMDiffAt_iff_contDiffAt.1
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hN).contMDiffAt.comp e
        (ncM_contMDiffAt_retr he))
  · simp only [Function.comp_apply, retr_coe]

section Chart

variable {ε : ℝ} {p : ℝ × ℝ} {z : S2}

/-- The factors which change the reading in charts to the reading in `ℝ³`. -/
lemma p1ktw_disc_fac {u : S2 → S2} (hε : ε ≠ 0) (hu3 : P1ktwU K u (p1wiDi z ε p))
    {q₀ : S2} (hs : u (p1wiDi z ε p) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source) :
    SobInvAt saGL K (fun q => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (u (p1wiDi z ε q)))) p ∧
    SobInvAt saGL K (fun q => p1wiT1 q₀ (u (p1wiDi z ε q))) p ∧
    SobInvAt saGL K (fun q => p1wiT1 z (p1wiDi z ε q)) p ∧
    SobInvAt saGL K (fun q => p1wiT2 z (extChartAt 𝓘(ℝ, E2) z (p1wiDi z ε q))) p := by
  have h1 := p1wi_disc_U hε hu3
  have h2 := p1wi_disc_U (k := K) hε (p1wi_hloc_id K (y := p1wiDi z ε p))
  have key : ∀ {b : S2} {a : ℝ × ℝ → S2}, SobInvAt saGL K (fun q => (a q : E3)) p →
      a p ∈ (extChartAt 𝓘(ℝ, E2) b).source →
      SobInvAt saGL K (fun q => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (a q))) p := fun {b a} ha hab => by
    refine (p1ktw_comp ha (T := fun e => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (retr e)))
      ((p1wi_chart_retr hab).mono fun e he => (contDiff_p1wiT2 b).contDiffAt.comp e he)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [retr_coe]
  exact ⟨key h1 hs, p1ktw_comp h1 (T := p1wiT1 q₀) (p1wiT1_smooth hs),
    p1ktw_comp h2 (T := p1wiT1 z) (p1wiT1_smooth (p1wi_disc_src p)), key h2 (p1wi_disc_src p)⟩

end Chart

end Cls

/-! ## 3. Multipliers at the end of a half-cylinder -/

section Mu

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]
variable {δ : ℝ} {f g : ℝ × ℝ → ℝ}

/-- **The product of the classes `(K, 0)` and `(r, δ)`.** -/
lemma P1ktwH.mul (hf : P1WiH K 0 f) (hg : P1WiH r δ g) : P1WiH r δ fun p => f p * g p := by
  obtain ⟨h0, a, ha⟩ := hf
  obtain ⟨hδ, b, hb⟩ := hg
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul (m := K) (k := r) Fact.out (P1ktKr.hr (K := K)) P1ktKr.le h0 hδ a b
  have h : P1WiH r (0 + δ) fun p => f p * g p :=
    ⟨add_nonneg h0 hδ, c, hc.trans (by filter_upwards [ha, hb] with p h1 h2; rw [h1, h2])⟩
  rwa [zero_add] at h

variable {V W G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A multiplier with the limit `F₀`**: `F → F₀` for `s → ∞` and `F - F₀` is of class
`H^{3,0}` for large `s`. -/
structure P1ktwMu (K : ℕ) (F : ℝ × ℝ → V) (F₀ : V) : Prop where
  lim : ∀ U ∈ 𝓝 F₀, ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → F p ∈ U
  cls : P1WiEnd K 0 fun p => F p - F₀

/-- **A multiplier acts on the class `(r, δ)`.** -/
theorem P1ktwMu.bilin {F : ℝ × ℝ → V} {F₀ : V} (hF : P1ktwMu K F F₀) {g : ℝ × ℝ → W} {δ : ℝ}
    (hg : P1WiEnd r δ g) (B : V →L[ℝ] W →L[ℝ] G) : P1WiEnd r δ fun p => B (F p) (g p) := by
  have hδ := hg.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := hF.cls
  obtain ⟨s₁, h4, h5, h6⟩ := hg
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set a := max (s₀ + 1) s₁ with ha
  have ha0 : s₀ + 1 ≤ a := le_max_left _ _
  have ha1 : s₁ ≤ a := le_max_right _ _
  refine ⟨a, fun p hp => ?_, fun s t hs => ?_, fun s hs ℓ => ?_⟩
  · exact (B.continuous.continuousAt.comp (hF1 p (by linarith))).clm_apply (h4 p (by linarith))
  · simp only [hF2 s t (by linarith), h5 s t (by linarith)]
  · have k1 := P1WiH.sum (k := r) Finset.univ hδ fun i _ => P1WiH.sum (k := r) Finset.univ hδ
      fun j _ => (P1ktwH.mul (h3 s₀ le_rfl (p1wiCo V i)) (h6 s (by linarith) (p1wiCo W j))).smul
        (ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)))
    have k2 := h6 s (by linarith) (ℓ.comp (B F₀))
    refine (k1.add k2).congr' fun p => ?_
    have e1 : ∀ (x : V) (y : W), ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        (p1wiCo V i x * p1wiCo W j y) = ℓ (B x y) := fun x y => by
      conv_rhs => rw [← p1wiCo_sum x, ← p1wiCo_sum y]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, ℓ (B (Module.finBasis ℝ V i) (Module.finBasis ℝ W j)) *
        ((β (p.1 - s₀) * p1wiCo V i (F p - F₀)) * (β (p.1 - s) * p1wiCo W j (g p))) =
        β (p.1 - s) * (β (p.1 - s₀) * ℓ (B (F p - F₀) (g p))) := by
      rw [← e1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, p1wi_beta_mul (by linarith), ← mul_add, map_sub, sub_apply, map_sub]
    congr 1
    change _ - _ + ℓ (B F₀ (g p)) = _
    ring

/-- **The composition of a multiplier with a smooth map.** -/
theorem P1ktwMu.comp {F : ℝ × ℝ → V} {F₀ : V} (hF : P1ktwMu K F F₀) {T : V → G}
    (hT : ∀ᶠ y in 𝓝 F₀, ContDiffAt ℝ ∞ T y) : P1ktwMu K (fun p => T (F p)) (T F₀) := by
  obtain ⟨U, hUT, hU, hFU⟩ := _root_.eventually_nhds_iff.1 hT
  refine ⟨fun N hN => ?_, ?_⟩
  · exact hF.lim _ ((hUT _ hFU).continuousAt.preimage_mem_nhds hN)
  set L := nodeQH_L V with hL
  obtain ⟨ε, hε, hεU, hext⟩ := nodeQH_exists_ext L hU hFU
  obtain ⟨s₂, hs₂⟩ := hF.lim _ (Metric.ball_mem_nhds F₀ hε)
  obtain ⟨s₀, h1, h2, h3⟩ := hF.cls
  have hF1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt F p := fun p hp => by
    have := (h1 p hp).add (continuousAt_const (y := F₀))
    exact this.congr (Eventually.of_forall fun q => sub_add_cancel _ _)
  have hF2 : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t) := fun s t hs => by
    have := h2 s t hs
    simpa using this
  set s₁ := max (s₀ + 1) s₂ with hs₁
  have ha0 : s₀ + 1 ≤ s₁ := le_max_left _ _
  have ha1 : s₂ ≤ s₁ := le_max_right _ _
  have hsm : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → ‖F p - F₀‖ < ε := fun p hp => by
    have := hs₂ p (by linarith)
    rwa [mem_ball, dist_eq_norm] at this
  have hFU' : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → F p ∈ U := fun p hp => by
    have := hεU _ (hsm p hp)
    rwa [add_sub_cancel] at this
  refine ⟨s₁, fun p hp => ((hUT _ (hFU' p hp)).continuousAt.comp (hF1 p (by linarith))).sub
    continuousAt_const, fun s t hs => by simp only [hF2 s t (by linarith)], fun s hs ℓ => ?_⟩
  obtain ⟨g, hg, hg0, ⟨M, hM⟩, hgw⟩ := hext (fun y => ℓ (T y)) fun y hy =>
    ℓ.contDiff.contDiffAt.comp y (hUT y hy)
  set ℓl : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun l =>
    (ContinuousLinearMap.proj l).comp (L : V →L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
  set Fl : Fin (Module.finrank ℝ V) → ℝ × ℝ → ℝ := fun l p =>
    β (p.1 - s₀) * ℓl l (F p - F₀) with hFl
  have hFlH : ∀ l, P1WiH K 0 (Fl l) := fun l => h3 s₀ le_rfl (ℓl l)
  have hFlc : ∀ l, Continuous (Fl l) := fun l => p1wi_rd_cont (f := fun p => ℓl l (F p - F₀))
    (fun p hp => (ℓl l).continuous.continuousAt.comp (h1 p hp)) le_rfl
  have hFlp : ∀ l, ∀ s t, Fl l (s, t + 1) = Fl l (s, t) := fun l =>
    p1wi_rd_per (F := fun p => F p - F₀) h2 le_rfl (ℓl l)
  have hcomp := nodeQH_memH_comp Fact.out le_rfl hg hg0 hFlc
    (fun l => ((hFlH l).mono ((by norm_num : 2 ≤ 3).trans Fact.out)).bdd (hFlc l) (hFlp l)) fun l => (hFlH l).memH
  have hH := p1wi_H_of_cont le_rfl (hg.continuous.comp (continuous_pi hFlc))
    (fun a t => congrArg g (funext fun l => hFlp l a t)) hcomp
  refine (hH.cut s).congr' fun p => ?_
  by_cases hp : p.1 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have hF1 : (fun l => Fl l p) = L (F p - F₀) := by
      funext l
      simp only [hFl]
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    congr 1
    change g (fun l => Fl l p) = _
    rw [hF1, hgw _ (hsm p (by linarith)), add_sub_cancel, map_sub]

/-- Pairs of multipliers. -/
theorem P1ktwMu.pair {F : ℝ × ℝ → V} {F₀ : V} (hF : P1ktwMu K F F₀) {g : ℝ × ℝ → W} {g₀ : W}
    (hg : P1ktwMu K g g₀) : P1ktwMu K (fun p => (F p, g p)) (F₀, g₀) := by
  refine ⟨fun U hU => ?_, ?_⟩
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
    obtain ⟨a, ha⟩ := hF.lim A hA
    obtain ⟨b, hb⟩ := hg.lim B hB
    exact ⟨max a b, fun p hp => hAB ⟨ha p ((le_max_left _ _).trans hp),
      hb p ((le_max_right _ _).trans hp)⟩⟩
  · refine ((hF.cls.clm (ContinuousLinearMap.inl ℝ V W)).add
      (hg.cls.clm (ContinuousLinearMap.inr ℝ V W))).congr (s₁ := 0) fun p _ => ?_
    simp

/-- **A smooth function of `e^{-2π(s+it)}`** is a multiplier. -/
theorem p1ktw_mu_smooth {h : ℂ → V} (hh : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ h w) :
    P1ktwMu K (fun p => h (expPolar p)) (h 0) := by
  have hlim : ∀ U ∈ 𝓝 (h 0), ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → h (expPolar p) ∈ U := fun U hU =>
    areaR_exists_s_mem (hh.self_of_nhds.continuousAt.preimage_mem_nhds hU)
  refine ⟨hlim, ?_⟩
  obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff_ball.1 hh
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsm : ContDiff ℝ ∞ fun w => b w • h w := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ ball (0 : ℂ) r
    · exact b.contDiff.contDiffAt.smul (hrh w hw)
    · have hz : (fun w => b w • h w) =ᶠ[𝓝 w] fun _ => 0 := by
        have h1 : w ∈ (closedBall (0 : ℂ) (r / 2))ᶜ := fun h2 =>
          hw (closedBall_subset_ball (by linarith) h2)
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with z hz
        rw [b.zero_of_le_dist (by
          rw [mem_compl_iff, mem_closedBall, not_le] at hz; exact hz.le), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  obtain ⟨s₁, hs₁⟩ := areaR_exists_s_mem
    (Metric.ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by positivity))
  have hb : ∀ w ∈ ball (0 : ℂ) (r / 4), b w = 1 := fun w hw =>
    b.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hb0 : b 0 = 1 := hb 0 (mem_ball_self (by positivity))
  have hec : Continuous expPolar := by
    have := (contDiff_expPolar_sh 0 0).continuous
    simpa using this
  have key : P1WiEnd K 0 fun p => (b (expPolar p) • h (expPolar p)) - (b 0 • h 0) := by
    refine p1wi_end_of le_rfl (s₀ := 0)
      (fun p _ => (hsm.continuous.comp hec).continuousAt.sub continuousAt_const)
      (fun s t _ => by simp only [expPolar_add_one]) fun ℓ => ?_
    have h1 := nodeSec_memH_neck (E := ℝ) (ℓ.contDiff.comp hsm) (ContinuousLinearMap.id ℝ ℝ) K
      (δ := 0) (by positivity)
    convert h1 using 1
    funext p
    simp only [sub_zero, comp_apply, ContinuousLinearMap.id_apply, map_sub]
  refine key.congr (s₁ := s₁) fun p hp => ?_
  rw [hb _ (hs₁ p hp), hb0, one_smul, one_smul]

end Mu

/-! ## 4. The change of the holomorphic coordinate -/

section Trans

variable {K r : ℕ} [Fact (3 ≤ K)] [P1ktKr K r]

/-- **The regularity of the form from the one of its value.** -/
theorem p1ktw_ax_class {V R : ℝ × ℝ → E3} {y q : ℝ × ℝ → S2} {p : ℝ × ℝ} (hV0 : V p ≠ 0)
    (hV : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ V v)
    (hy : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ (fun v => (y v : E3)) v)
    (hq : SobInvAt saGL K (fun v => (q v : E3)) p) (hR : SobInvAt saGL r R p) :
    SobInvAt saGL r (fun v => p1wiAx (V v) (y v) (q v) (R v)) p := by
  have h0 : ∀ᶠ v in 𝓝 p, inner ℝ (V v) (V v) ≠ 0 := by
    have hc := hV.self_of_nhds.continuousAt
    exact (hc.inner hc).eventually_ne (inner_self_ne_zero.2 hV0)
  have h1 : SobInvAt saGL K (fun v => (inner ℝ (V v) (V v))⁻¹ • V v) p :=
    p1wi_smooth (by
      filter_upwards [hV, h0] with v hv hv0
      exact ((hv.inner ℝ hv).inv hv0).smul hv)
  have h2 : SobInvAt saGL K (fun v => -((inner ℝ (V v) (V v))⁻¹ • crossL (y v : E3) (V v))) p :=
    p1wi_smooth (by
      filter_upwards [hV, h0, hy] with v hv hv0 hyv
      exact (((hv.inner ℝ hv).inv hv0).smul
        ((crossL.contDiff.contDiffAt.comp v hyv).clm_apply hv)).neg)
  have h3 : SobInvAt saGL r (fun v => crossL (q v : E3) (R v)) p := p1ktw_bilin crossL hq hR
  refine ((p1ktw_bilin p1wiTe h1 hR).add (p1ktw_bilin p1wiTe h2 h3)).congr
    (Eventually.of_forall fun v => ?_)
  simp only [p1wiAx, sub_eq_add_neg, map_neg, neg_apply]; rfl

variable {ψ ψ' : OpenPartialHomeomorph S2 ℂ} {z : S2}

/-- **A multiplier `f ∘ σ`** does not depend on the holomorphic coordinate. -/
theorem p1ktw_mu_change {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hψ : P1WiHol ψ) (hψ' : P1WiHol ψ') (hz : z ∈ ψ.source) (hz' : z ∈ ψ'.source)
    (h0 : ψ z = 0) (h0' : ψ' z = 0) {f : S2 → V} (hf : ContinuousAt f z)
    (h : P1ktwMu K (fun p => f (p1wiSg ψ p)) (f z)) : P1ktwMu K (fun p => f (p1wiSg ψ' p)) (f z) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1wi_hol_trans hψ hψ' hz hz' h0 h0'
  have ht0 : (0 : ℂ) ∈ ψ'.target := by rw [← h0']; exact ψ'.map_source hz'
  have hs0 : ψ'.symm 0 = z := by rw [← h0', ψ'.left_inv hz']
  refine ⟨fun U hU => areaR_exists_s_mem (U := {w | f (ψ'.symm w) ∈ U}) ?_, ?_⟩
  · have hc := ψ'.continuousAt_symm ht0
    have hc' : Tendsto ψ'.symm (𝓝 0) (𝓝 z) := by have := hc.tendsto; rwa [hs0] at this
    exact hc'.eventually (hf.preimage_mem_nhds hU)
  · obtain ⟨s₂, hs₂⟩ := areaR_exists_s_mem h4
    refine p1wi_end_transfer h.cls h1 h2 h3 (s₂ := s₂) fun p q hp hq => ?_
    have h5 := (hs₂ p hp).2.2.1
    simp only [p1wiSg]
    rw [hq, h5]

/-- **The class of a form at a nodal point does not depend on the holomorphic coordinate.** -/
theorem p1ktw_node_change {δ : ℝ}
    (hψ : P1WiHol ψ) (hψ' : P1WiHol ψ') (hz : z ∈ ψ.source) (hz' : z ∈ ψ'.source)
    (h0 : ψ z = 0) (h0' : ψ' z = 0) {u : S2 → S2} (hu : ContinuousAt u z)
    (hu' : P1ktwMu K (fun p => (u (p1wiSg ψ p) : E3)) (u z)) {ξ : S2 → E2 →L[ℝ] E2}
    (ha : ∀ᶠ y in 𝓝[≠] z, (jStdMap (u y)).comp (ξ y) = -((ξ y).comp (jStdMap y)))
    (h : P1WiEnd r δ (p1wiRd ψ u ξ)) : P1WiEnd r δ (p1wiRd ψ' u ξ) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1wi_hol_trans hψ hψ' hz hz' h0 h0'
  have ht0 : (0 : ℂ) ∈ ψ'.target := by rw [← h0']; exact ψ'.map_source hz'
  have hs0 : ψ'.symm 0 = z := by rw [← h0', ψ'.left_inv hz']
  set e : ℂ → ℂ := fun w => ψ (ψ'.symm w) with he
  -- the factor `w e'(w) / e(w)`
  set k : ℂ → ℂ := dslope e 0 with hk
  have hk0 : k 0 = deriv e 0 := dslope_same _ _
  have hka : AnalyticAt ℂ k 0 := by
    obtain ⟨P, hP⟩ := h1
    exact ⟨P.fslope, hP.has_fpower_series_dslope_fslope⟩
  have hek : ∀ w, e w = w * k w := fun w => by
    have := sub_smul_dslope e 0 w
    rw [show e 0 = 0 from h2, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  set g : ℂ → ℂ := fun w => deriv e w / k w with hg
  have hga : AnalyticAt ℂ g 0 := h1.deriv.div hka (by rw [hk0]; exact h3)
  have hgs : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g w :=
    hga.eventually_analyticAt.mono fun w hw => hw.contDiffAt.restrict_scalars ℝ
  have hkn : ∀ᶠ w in 𝓝 (0 : ℂ), k w ≠ 0 :=
    hka.continuousAt.eventually_ne (by rw [hk0]; exact h3)
  have hc' : Tendsto ψ'.symm (𝓝 0) (𝓝 z) := by
    have := (ψ'.continuousAt_symm ht0).tendsto; rwa [hs0] at this
  have ha' : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → (jStdMap (u (ψ'.symm w))).comp (ξ (ψ'.symm w)) =
      -((ξ (ψ'.symm w)).comp (jStdMap (ψ'.symm w))) := by
    filter_upwards [hc'.eventually (eventually_nhdsWithin_iff.1 ha), h4] with w h5 h6 h7
    refine h5 fun h8 => h7 ?_
    have h9 : ψ'.symm w = z := h8
    rw [← ψ'.right_inv h6.1, h9, h0']
  obtain ⟨s₂, hs₂⟩ := areaR_exists_s_mem (h4.and (hkn.and ha'))
  -- the reading through the other coordinate
  set F : ℝ × ℝ → E3 := fun p => p1wiHF u ξ (p1wiSg ψ' p)
    (p1wiDh ψ (e (expPolar p)) (-2 * Real.pi * e (expPolar p))) with hF
  have hFe : P1WiEnd r δ F := by
    refine p1wi_end_transfer h h1 h2 h3 (s₂ := s₂) fun p q hp hq => ?_
    have h5 := (hs₂ p hp).1.2.2.1
    have hq' : expPolar q = e (expPolar p) := hq
    simp only [hF, p1wiRd, p1wiVe, p1wiSg]
    rw [hq', he, h5]
  -- the multiplier
  have hm : P1ktwMu K (fun p => (g (expPolar p), (u (p1wiSg ψ' p) : E3))) (g 0, (u z : E3)) :=
    (p1ktw_mu_smooth hgs).pair (p1ktw_mu_change hψ hψ' hz hz' h0 h0'
      (continuous_subtype_val.continuousAt.comp hu) hu')
  have hm' := hm.comp (T := fun x : ℂ × E3 => x.1.re • ContinuousLinearMap.id ℝ E3 -
    x.1.im • crossL x.2) (Eventually.of_forall fun x =>
      ((Complex.reCLM.contDiff.contDiffAt.comp x contDiffAt_fst).smul contDiffAt_const).sub
        ((Complex.imCLM.contDiff.contDiffAt.comp x contDiffAt_fst).smul
          (crossL.contDiff.contDiffAt.comp x contDiffAt_snd)))
  refine (hm'.bilin hFe (ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))).congr (s₁ := s₂) fun p hp => ?_
  obtain ⟨⟨h5, h6, h7, h8⟩, h9, h10⟩ := hs₂ p hp
  set w := expPolar p with hw
  have hw0 : w ≠ 0 := p1wi_expPolar_ne p
  have h11 := (p1wi_anti_iff _ _ _).1 (h10 hw0)
  have h12 : p1wiVe ψ' p = (g w).re • p1wiDh ψ (e w) (-2 * Real.pi * e w) +
      (g w).im • crossL (ψ'.symm w : E3) (p1wiDh ψ (e w) (-2 * Real.pi * e w)) := by
    have h13 : p1wiVe ψ' p = p1wiDh ψ (e w) (deriv e w * (-2 * Real.pi * w)) := h8 _
    have h14 : deriv e w * (-2 * Real.pi * w) = (g w).re • (-2 * Real.pi * e w : ℂ) +
        (g w).im • (Complex.I * (-2 * Real.pi * e w)) := by
      have h15 : deriv e w * w = g w * e w := by
        rw [hg, hek w]; field_simp
      have h16 : deriv e w * (-2 * Real.pi * w) = g w * (-2 * Real.pi * e w) := by
        linear_combination (-2 * Real.pi : ℂ) * h15
      rw [h16]
      conv_lhs => rw [← Complex.re_add_im (g w)]
      simp only [Complex.real_smul]; ring
    rw [h13, h14, map_add, map_smul, map_smul, hψ.holo _ h6, h7]
  have h17 : ∀ V : E3, p1wiHF u ξ (ψ'.symm w) (crossL (ψ'.symm w : E3) V) =
      -crossL (u (ψ'.symm w) : E3) (p1wiHF u ξ (ψ'.symm w) V) := fun V =>
    eq_neg_of_add_eq_zero_right (congrArg (fun T : E3 →L[ℝ] E3 => T V) h11)
  have h18 : p1wiRd ψ' u ξ p = p1wiHF u ξ (ψ'.symm w) (p1wiVe ψ' p) := rfl
  rw [h18, h12, map_add, map_smul, map_smul, h17, smul_neg, ← sub_eq_add_neg]
  rfl

end Trans

end GWMemoir
