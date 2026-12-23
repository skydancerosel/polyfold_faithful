import GWMemoir.P1Hu4
import GWMemoir.P1Hk7
import GWMemoir.P1GlGl46
import GWMemoir.P1BunG14

/-!
# The charts at twisted triple points at glued points: the twist as a family, and the objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`.

At `a ≠ 0` the object of a chart at a twisted triple point has, on the sphere with the marked
points `e₀, e₁, e₂`, the map `y ↦ M_{C_a(Θ y)}(T(y))`.  Here `Θ = Θ_T(a, κ)` is the Möbius map from
this sphere to the glued sphere, `C_a` the glued twist (`p1hfC`), and `T` the glued map of the chart
without twist with the same parameters.

* `p1hu5B T l (a, κ) y = C_a(Θ y)`, `p1hu5Bi` its inverse; **`p1hu5_tw`**, **`p1hu5_twInv`**: they
  are smooth families in `((a, κ), y)` in the sense of `P1hkTw`;
* `P1huRad C r`: the bound of the radius; it does not depend on the twist, `p1hu5_exists_rad`;
* `p1hu5D`: the chart without twist, as a member of a family `P1GData2 0 1 0`; its set of
  parameters is the one of the twisted chart (`p1hu5Q`);
* `p1hu5Tx`: the glued map of the twisted chart; **`p1hu5_Tx_eq`**; **`p1hu5_rep`**: the object is
  represented at a smooth centre by the section of `p1hu5Tx`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The twist as a family -/

section Tw

/-- The twist read on the sphere with the marked points `e₀, e₁, e₂`. -/
def p1hu5B (T : P1hdTw twoSpheres) (l : ℂ) (p : ℂ × ℂ) (y : S2) : p1Conf3 :=
  p1hfC T p.1 (p1tsTh l p.1 p.2 y)

/-- The inverse twist. -/
def p1hu5Bi (T : P1hdTw twoSpheres) (l : ℂ) (p : ℂ × ℂ) (y : S2) : p1Conf3 :=
  p1hdInv (p1hu5B T l p y)

/-- The parameters `(a, κ)` with `0 < |a| < min(σ, 1/2)` and `P1TripLam l κ`. -/
def p1hu5L (l : ℂ) (σ : ℝ) : Set (ℂ × ℂ) := p1tvΛ l ∩ {p | ‖p.1‖ < σ}

lemma p1hu5_isOpen_L (l : ℂ) (σ : ℝ) : IsOpen (p1hu5L l σ) :=
  (isOpen_p1tvΛ l).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)

/-- `((a, κ), y) ↦ Θ_T(a, κ)(y)`. -/
def p1hu5Th (l : ℂ) (q : (ℂ × ℂ) × S2) : S2 := p1tsThf l (q.1.1, q.1.2, q.2)

lemma p1hu5Th_smooth {l : ℂ} {p : ℂ × ℂ} (hp : p ∈ p1tvΛ l) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1hu5Th l) (p, y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun q : (ℂ × ℂ) × S2 => q.1.1) (p, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => q.1)
      (f := fun q : (ℂ × ℂ) × S2 => q.1) (p, y) contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst
  have h2 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun q : (ℂ × ℂ) × S2 => q.1.2) (p, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => q.2)
      (f := fun q : (ℂ × ℂ) × S2 => q.1) (p, y) contDiff_snd.contMDiff.contMDiffAt contMDiffAt_fst
  exact ContMDiffAt.comp (g := p1tsThf l) (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)))
    (f := fun q : (ℂ × ℂ) × S2 => (q.1.1, q.1.2, q.2)) (p, y) (contMDiffAt_p1tsThf l hp.1 hp.2 y)
    (h1.prodMk (h2.prodMk contMDiffAt_snd))

variable {T : P1hdTw twoSpheres} {ρ σ : ℝ}

/-- **The twist is a smooth family.** -/
theorem p1hu5_tw (hT : P1hfFlat T ρ)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ) (l : ℂ) :
    P1hkTw (p1hu5B T l) (p1hu5L l σ) where
  isOpen := p1hu5_isOpen_L l σ
  smooth p hp y := by
    have haΛ : p.1 ∈ t4kΛ := hp.1.1
    have hΘ := p1hu5Th_smooth hp.1 y
    have hΘc : ContinuousAt (p1hu5Th l) (p, y) := hΘ.continuousAt
    have hfst : ContinuousAt (fun q : (ℂ × ℂ) × S2 => q.1) (p, y) := continuousAt_fst
    have hfst' : ContinuousAt (fun q : (ℂ × ℂ) × S2 => q.1.1) (p, y) :=
      continuous_fst.continuousAt.comp hfst
    have hL : ∀ᶠ q : (ℂ × ℂ) × S2 in 𝓝 (p, y), q.1 ∈ p1hu5L l σ :=
      hfst.eventually ((p1hu5_isOpen_L l σ).mem_nhds hp)
    have hρa := hσ p.1 haΛ.1 hp.2
    by_cases h : p1hu5Th l (p, y) = -pt 2 ∨ ‖nodeSa_c p.1‖ / ρ < ‖nodeU_chart (p1hu5Th l (p, y))‖
    · -- the main sphere
      obtain ⟨k, hk1, hk2⟩ : ∃ k, ‖nodeSa_c p.1‖ / ρ < k ∧
          (p1hu5Th l (p, y) = -pt 2 ∨ k < ‖nodeU_chart (p1hu5Th l (p, y))‖) := by
        rcases h with h | h
        · exact ⟨‖nodeSa_c p.1‖ / ρ + 1, by linarith, Or.inl h⟩
        · obtain ⟨k, h1, h2⟩ := exists_between h
          exact ⟨k, h1, Or.inr h2⟩
      have hcc : ContinuousAt (fun q : (ℂ × ℂ) × S2 => ‖nodeSa_c q.1.1‖ / ρ) (p, y) :=
        (ContinuousAt.comp (g := fun b : ℂ => ‖nodeSa_c b‖ / ρ)
          (f := fun q : (ℂ × ℂ) × S2 => q.1.1)
          ((p1cs_contDiffAt_c haΛ.1).continuousAt.norm.div_const ρ) hfst')
      have h1 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : (ℂ × ℂ) × S2 => T.c (Sum.inl (p1hu5Th l q) : S22)) (p, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inl z : S22))
          (f := p1hu5Th l) (p, y) (p1hf_smooth_inl T _) hΘ
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hL, hcc.eventually_lt_const hk1,
        hΘc.preimage_mem_nhds ((p1hf_isOpen_far k).mem_nhds hk2)] with q hq hq1 hq2
      change p1hfC T q.1.1 (p1tsTh l q.1.1 q.1.2 q.2) = _
      rw [p1tsTh_eq_f l hq.1.1]
      exact p1hfC_main hT (hσ _ hq.1.1.1 hq.2) (hq2.imp id fun h => (hq1.trans h).le)
    · -- the ghost sphere
      have hy : p1hu5Th l (p, y) ≠ -pt 2 := fun e => h (Or.inl e)
      have h' : ‖nodeU_chart (p1hu5Th l (p, y))‖ < ρ :=
        (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρa)
      have hK : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : (ℂ × ℂ) × S2 => p1hk7K q.1.1) (p, y) := by
        have h1 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
            (fun q : (ℂ × ℂ) × S2 => q.1.1) (p, y) :=
          ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : ℂ × ℂ => q.1)
            (f := fun q : (ℂ × ℂ) × S2 => q.1) (p, y) contDiff_fst.contMDiff.contMDiffAt
            contMDiffAt_fst
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := p1hk7K)
          (f := fun q : (ℂ × ℂ) × S2 => q.1.1) (p, y) (p1hk7K_smooth haΛ.1) h1
      have hM := p1hd_mob_smoothAt hK hΘ
      have h1 : ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : (ℂ × ℂ) × S2 =>
            T.c (Sum.inr (p1Mob (p1hk7K q.1.1) (p1hu5Th l q)) : S22)) (p, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inr z : S22))
          (f := fun q : (ℂ × ℂ) × S2 => p1Mob (p1hk7K q.1.1) (p1hu5Th l q)) (p, y)
          (p1hf_smooth_inr T _) hM
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hL, hΘc.preimage_mem_nhds ((p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩)]
        with q hq hq2
      change p1hfC T q.1.1 (p1tsTh l q.1.1 q.1.2 q.2) = _
      rw [p1tsTh_eq_f l hq.1.1, p1hk7_mobK]
      exact p1hfC_ghost hT hq2.1 (le_of_lt hq2.2)

/-- **The inverse twist is a smooth family.** -/
theorem p1hu5_twInv (hT : P1hfFlat T ρ)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ) (l : ℂ) :
    P1hkTw (p1hu5Bi T l) (p1hu5L l σ) where
  isOpen := p1hu5_isOpen_L l σ
  smooth p hp y := p1hdInv_smoothAt ((p1hu5_tw hT hσ l).smooth p hp y)

lemma p1hu5_Bi_B (T : P1hdTw twoSpheres) (l : ℂ) (p : ℂ × ℂ) (y w : S2) :
    p1Mob (p1hu5Bi T l p y) (p1Mob (p1hu5B T l p y) w) = w := by
  rw [p1hu5Bi, p1Mob_p1hdInv, p1MobInv_p1Mob]

lemma p1hu5_B_Bi (T : P1hdTw twoSpheres) (l : ℂ) (p : ℂ × ℂ) (y w : S2) :
    p1Mob (p1hu5B T l p y) (p1Mob (p1hu5Bi T l p y) w) = w := by
  rw [p1hu5Bi, p1Mob_p1hdInv, p1Mob_p1MobInv]

/-- For fixed parameters the twist is smooth in `y`. -/
lemma p1hu5_B_smooth {R : ℂ × ℂ → S2 → p1Conf3} {Λ : Set (ℂ × ℂ)} (h : P1hkTw R Λ) {p : ℂ × ℂ}
    (hp : p ∈ Λ) : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (R p) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, E2)) (g := fun q : (ℂ × ℂ) × S2 => R q.1 q.2)
    (f := fun y : S2 => ((p, y) : (ℂ × ℂ) × S2)) y (h.smooth p hp y)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- `|χ(e_k)| = 1` for `k = 0, 1`. -/
lemma p1hu5_chi_pt {k : Fin 3} (hk : k = 0 ∨ k = 1) : ‖nodeU_chart (pt k)‖ = 1 := by
  rcases hk with rfl | rfl
  · rw [nodeU_chart_pt0, norm_one]
  · rw [nodeU_chart_pt1, Complex.norm_I]

/-- At the points `Θ⁻¹(e_k)`, `k = 0, 1`, the twist is `T(e_k)`. -/
lemma p1hu5_B_Ys (l : ℂ) {p : ℂ × ℂ} (hp : p.1 ∈ t4kΛ) {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    p1hu5B T l p (p1tsThi l p.1 p.2 (pt k)) = T.c (Sum.inl (pt k)) := by
  rw [p1hu5B, p1tsTh_p1tsThi, p1hfC_unit hp.1 hp.2 (p1hu5_chi_pt hk)]

end Tw

/-! ## 2. The bound of the radius and the chart without twist -/

section Rad

variable (C : NTChart sphTree2 ntCentre2)

/-- **The bound of the radius**: the reading of `η_x` at the node, the detection of the two slice
points, and the injectivity of the derivative of the maps without twist at the two slice points. -/
structure P1huRad (r : ℝ) : Prop where
  neck : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) r
  sig : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r
  rad0 : P1g39Rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (pt 0) r
  rad1 : P1g39Rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (pt 1) r

variable {C}

lemma P1huRad.mono {r r' : ℝ} (h : P1huRad C r) (hr : r' ≤ r) : P1huRad C r' :=
  ⟨h.neck.mono hr, p1es_sgSig_mono h.sig hr, h.rad0.mono hr, h.rad1.mono hr⟩

variable (C)

/-- **The bound holds for all small radii.** -/
theorem p1hu5_exists_rad (h1 : ∀ j, (ntA2 C).s0 j = 1) : ∃ r > 0, P1huRad C r := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1hk5_exists_neck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    fun j => (h1 j).ge
  obtain ⟨r₂, hr₂, H₂⟩ := p1nsg_exists_sigRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    fun j => by rw [h1 j]; norm_num
  obtain ⟨r₃, hr₃, H₃⟩ := p1g39_exists_rad0 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) h1
  obtain ⟨r₄, hr₄, H₄⟩ := p1g39_exists_rad1 (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) h1
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄), ?_, ?_, ?_, ?_⟩
  · exact H₁.mono ((min_le_left _ _).trans (min_le_left _ _))
  · exact p1es_sgSig_mono (H₂ _ p1nsgD_pt) ((min_le_left _ _).trans (min_le_right _ _))
  · exact H₃.mono ((min_le_right _ _).trans (min_le_left _ _))
  · exact H₄.mono ((min_le_right _ _).trans (min_le_right _ _))

end Rad

section Data

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hr : P1huRad C D.r)

lemma p1hu5_dist (y y' : S2) : dist y y' < 3 := by
  have h1 : dist y y' = ‖(y : E3) - (y' : E3)‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  have h2 := norm_sub_le (y : E3) (y' : E3)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h2
  rw [h1]; linarith

/-- **The chart without twist** with the parameters of `D`, as the only chart at a triple point of a
family. -/
def p1hu5D : P1GData2 0 1 0 :=
  let D₀ := (p1gb14_exists_fit 0 0 0).choose
  { As := D₀.As, hAs := D₀.hAs, hcov := D₀.hcov, GS := D₀.GS, δs := D₀.δs, h0s := D₀.h0s,
    hmonos := D₀.hmonos, hδs := D₀.hδs, CT := C, hle := hle, hE := hE, hEc := hEc, hT1 := h1,
    A := ntA2 C, hA := p1nb_isStdNeck C, hDN := p1nb_dense C, hG := p1nb_glueCharts C,
    hσ := p1nb_sigDisc C, h1 := h1, cN := fun _ j => j.elim0, rN := fun _ j => j.elim0,
    hRN := fun _ j => j.elim0, hSN := fun _ j => j.elim0, lT := fun _ => D.l,
    ΛT := fun _ => ball D.κ₀ D.t, hΛT := fun _ k hk => by obtain ⟨_, _, _, H⟩ := h; exact H.lam k hk,
    κT := fun _ => D.κ₀, cT := fun _ => p1Std, rT := fun _ => D.r, ρT := fun _ => D.s,
    hRT := fun _ => by obtain ⟨_, _, _, H⟩ := h; exact H.rad, hST := fun _ => hr.sig,
    hΛo := fun _ => isOpen_ball, hκT := fun _ => mem_ball_self D.tpos, hρT := fun _ => D.spos,
    CC₀ := D₀.CC₀, hC1 := D₀.hC1, hL := D₀.hL, κC := fun _ j => j.elim0,
    rC := fun _ j => j.elim0, hRC := fun _ j => j.elim0, hDC := fun _ j => j.elim0,
    εN := 0, εT := 3, hEN := fun _ j => j.elim0, hET := fun _ _ _ _ _ _ => p1hu5_dist _ _,
    hdNN := fun _ j => j.elim0, hdNT := fun _ j => j.elim0 }

/-- A point of the twisted chart as a point of the chart without twist. -/
def p1hu5Q (q : p1hgO C isCutoff_stdCutoff D) :
    (p1g2Psi (p1hu5D C hle hE hEc h1 h hr) (.T 0)).O := ULift.up q

end Data

/-! ## 3. The glued map of the twisted chart -/

section Tx

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  {hEc : P1TripEc C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {D : P1hgDat}
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hr : P1huRad C D.r)

variable (hle) in
/-- The parameters `(a, κ)` of a point of the ambient space. -/
def p1hu5P (D : P1hgDat) (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) : ℂ × ℂ :=
  (z.1.2 p1nbJ, D.κ₀ + z.1.1)

variable (hle) in
/-- **The glued map of the twisted chart** at a point of the ambient space, on the sphere with the
marked points `e₀, e₁, e₂`. -/
def p1hu5Tx (D : P1hgDat) (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) (y : S2) : S2 :=
  p1Mob (p1hu5B D.A D.l (p1hu5P D z) y) (p1g36Tx C hle D.l D.κ₀ p1Std z y)

include hE hEc h1 h hr in
/-- The glued map of the twisted chart in terms of the glued sections. -/
theorem p1hu5_Tx_eq (q : p1hgO C isCutoff_stdCutoff D) (ha : q.1.1.2 p1nbJ ≠ 0) (y : S2) :
    p1hu5Tx hle D q.1 y = p1hfGl D.A stdCutoff (q.1.1.2 p1nbJ) (p1NPre p1NLoc
      (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle q.1.2)))
      (p1tsTh D.l (q.1.1.2 p1nbJ) (D.κ₀ + q.1.1.1) y) := by
  have e := p1g44_Tx_gl (p1hu5D C hle hE hEc h1 h hr) 0 (p1hu5Q C hle hE hEc h1 h hr q) ha y
  rw [p1hu5Tx]
  exact congrArg _ (e.trans (p1Mob_std _))

include hEc h1 hr in
/-- **The object of a glued point of the twisted chart is represented at a smooth centre** by every
point whose blocks represent the section of the glued map. -/
theorem p1hu5_rep (q : p1hgO C isCutoff_stdCutoff D) (ha : q.1.1.2 p1nbJ ≠ 0)
    {C' : P1ggCentre} {R : ℝ} {z : p1ggcO C'.W R} (hh : ∀ y, p1hu5Tx hle D q.1 y ∈ ncM_hemi (C'.u y))
    (hc : IsContSection (X := sphere3) C'.u (p1g6Eta C'.u (p1hu5Tx hle D q.1)))
    (hrr : IsRep (p1g6Eta C'.u (p1hu5Tx hle D q.1)) (C'.blk z)) :
    p1ggcRep C' R (p1hgObj h (p1hgParC hle hE q)) z := by
  set p := p1hgParC hle hE q with hp
  have ha' : p.x.1.1 ≠ 0 := ha
  refine p1g38_rep_sph ((p1hgObj_ne_dom_u h p ha').1.trans
      (p1TripDomSaF_eq_sph _ _ (p1hgOK_lam h p)))
    (p1hgObj_ne_dom_u h p ha').2 _
    (p1Pt_p1tstW ha' (p1hg_a_half p) (p1hgOK_lam h p)) (fun y => ?_) hh hc hrr
  rw [p1hu5_Tx_eq (hE := hE) (hEc := hEc) (h1 := h1) h hr q ha y]
  change _ = p1hfGl D.A stdCutoff p.x.1.1 _ (nodeSa_mobInv (nodeSa_c p.x.1.1) _)
  rw [p1tst_theta_th ha' (p1hg_a_half p) (p1hgOK_lam h p) y]
  rfl

end Tx

end GWMemoir
