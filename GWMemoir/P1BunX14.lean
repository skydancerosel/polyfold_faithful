import GWMemoir.P1BunX13

/-!
# The neck part of a fibre map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

For a family of domain maps with neck data `GWMemoir.P1bxNeck` and a change `g` of the target there
is a family of fibre maps, sc-smooth with its `[1]`-part across `a = 0`, which takes the
representative of an anti-linear pair `F` to the representative of `U ν`, `ν = θ Γ(gE^±) dg W^±(D ·) dD`
on the parts of the two spheres used by the target, `θ` a cut-off near the node.

* `P1bxReg`: the maps `E^±` on the necks lie in the set where the target change is given;
* `p1bx14_GaP_val`, `p1bx14_GaM_val`: the values at a point of the neck;
* `p1bx14_GaP_ae`, `p1bx14_GaM_ae`: the readings of the forms on the necks;
* **`p1bx14_exists_neck`**: the neck part.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The values at a point -/

/-- **The readings of `E^±` lie in `O`** on the necks, for `s ≥ S₀`. -/
def P1bxReg (O : Set E2) (S₀ : ℝ) (a : ℂ) (η : Section E2 twoSpheres) : Prop :=
  (∀ s t, S₀ ≤ s → (a = 0 ∨ s ≤ glLength a - S₀) →
    p1bxMP a η (zyPS (s + 1, t)) ∈ (φp).source ∧ φp (p1bxMP a η (zyPS (s + 1, t))) ∈ O) ∧
  ∀ s t, s ≤ -S₀ → (a = 0 ∨ S₀ - glLength a ≤ s) →
    p1bxMM a η (zyPS (1 - s, -t)) ∈ (φp).source ∧ φp (p1bxMM a η (zyPS (1 - s, -t))) ∈ O

section Point

lemma p1bx14_chi {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : p1bu1Chi (zyPS (s + 1, t)) = 1 := by
  by_contra h
  linarith [p1bu1Chi_ht' h, p1bx11_ht' hs t]

lemma p1bx14_dNp (N : S2D) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) (h₁ : ℝ) (x : ℝ × ℝ)
    (h : ∀ᶠ s in 𝓝 x.1, N (zyPS (s + h₁ + 1, x.2)) = zyPS ((ψ (s, x.2)).1 + 1, (ψ (s, x.2)).2)) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (zyPS (x.1 + h₁ + 1, x.2)) (zyDS (x.1 + h₁ + 1, x.2)) =
      (_root_.fderiv ℝ ψ x (1, 0)).1 • zyDS ((ψ x).1 + 1, (ψ x).2) +
        (_root_.fderiv ℝ ψ x (1, 0)).2 • jStdMap (zyPS ((ψ x).1 + 1, (ψ x).2))
          (zyDS ((ψ x).1 + 1, (ψ x).2)) := by
  have e : ∀ s : ℝ, ((h₁ + 1, 0) + (1 : ℝ) • (s, x.2) : ℝ × ℝ) = (s + h₁ + 1, x.2) := fun s => by
    ext <;> simp; ring
  have e' : ∀ y : ℝ × ℝ, (((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • y : ℝ × ℝ) = (y.1 + 1, y.2) := fun y => by
    ext <;> simp; ring
  have h' := p1bx12_dN N hψ one_ne_zero (h₁ + 1, 0) (1, 0) x (by
    filter_upwards [h] with s hs; rw [e, e']; exact hs)
  have ex : ((h₁ + 1, 0) + (1 : ℝ) • x : ℝ × ℝ) = (x.1 + h₁ + 1, x.2) := e x.1
  rw [ex, e'] at h'
  exact h'

lemma p1bx14_dNm (N : S2D) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiff ℝ ∞ ψ) (h₁ : ℝ) (x : ℝ × ℝ)
    (h : ∀ᶠ s in 𝓝 x.1, N (zyPS (h₁ - s + 1, -x.2)) = zyPS (1 - (ψ (s, x.2)).1, -(ψ (s, x.2)).2)) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (zyPS (h₁ - x.1 + 1, -x.2)) (zyDS (h₁ - x.1 + 1, -x.2)) =
      (_root_.fderiv ℝ ψ x (1, 0)).1 • zyDS (1 - (ψ x).1, -(ψ x).2) +
        (_root_.fderiv ℝ ψ x (1, 0)).2 • jStdMap (zyPS (1 - (ψ x).1, -(ψ x).2))
          (zyDS (1 - (ψ x).1, -(ψ x).2)) := by
  have e : ∀ s : ℝ, ((h₁ + 1, 0) + (-1 : ℝ) • (s, x.2) : ℝ × ℝ) = (h₁ - s + 1, -x.2) := fun s => by
    ext <;> simp; ring
  have e' : ∀ y : ℝ × ℝ, (((1 : ℝ), (0 : ℝ)) + (-1 : ℝ) • y : ℝ × ℝ) = (1 - y.1, -y.2) := fun y => by
    ext <;> simp; ring
  have h' := p1bx12_dN N hψ (by norm_num : (-1 : ℝ) ≠ 0) (h₁ + 1, 0) (1, 0) x (by
    filter_upwards [h] with s hs; rw [e, e']; exact hs)
  have ex : ((h₁ + 1, 0) + (-1 : ℝ) • x : ℝ × ℝ) = (h₁ - x.1 + 1, -x.2) := e x.1
  rw [ex, e'] at h'
  exact h'

variable {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {D : S2D} {b : ℂ}
  (hb : ‖b‖ < 1 / 2) {η : Section E2 twoSpheres} {F : Form E2 twoSpheres}
  (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))

include Tg hb hF

/-- **`Γ(gE⁺) dg W⁺` at a point of the neck.** -/
theorem p1bx14_GaP_val {z : S2} {n : E2} {y : ℝ × ℝ} (hy0 : 0 ≤ y.1) {d : Fin 2 → ℝ}
    (hz : D z = zyPS (y.1 + 1, y.2))
    (hn : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z n = d 0 • zyDS (y.1 + 1, y.2) +
      d 1 • jStdMap (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2)))
    (hq : p1bxMP b η (zyPS (y.1 + 1, y.2)) ∈ (φp).source)
    (hO : φp (p1bxMP b η (zyPS (y.1 + 1, y.2))) ∈ O) (i : NN) :
    crd i (p1bxGaP g D b η F z n) = ∑ dj : Fin 2 × NN, d dj.1 * (p1bxFc Ge dj.1 i dj.2
      (p1nexC (φp (p1bxMP b η (zyPS (y.1 + 1, y.2))))) *
        crd dj.2 (p1bxLP b (p1bvQf F) (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2)))) := by
  generalize hR : (∑ dj : Fin 2 × NN, (_ : ℝ)) = R
  have key : ∀ (p : S2) (m : E2), p = zyPS (y.1 + 1, y.2) → m = d 0 • zyDS (y.1 + 1, y.2) +
      d 1 • jStdMap (zyPS (y.1 + 1, y.2)) (zyDS (y.1 + 1, y.2)) →
      crd i (tangentCoordChange 𝓘(ℝ, E2) (g.φ (p1bxMP b η p)) (pt 2 : S2) (g.φ (p1bxMP b η p))
        (g.d (p1bxMP b η p) (p1bxWP b η F p m))) = R := by
    rintro p m rfl hm
    rw [← hR]
    rw [p1bx11_WP_near η hb (p1bx14_chi hy0 _) F]
    exact p1bx12_side g Tg hq hO
      (p1bx13_LP_at hb (p1bvQf_anti hF) (zyPS_ne_pt2 _) (zyDS (y.1 + 1, y.2))) hm i
  exact key _ _ hz hn

/-- **`Γ(gE⁻) dg W⁻` at a point of the neck.** -/
theorem p1bx14_GaM_val {z : S2} {n : E2} {y : ℝ × ℝ} (hy0 : b = 0 ∨ -glLength b ≤ y.1)
    {d : Fin 2 → ℝ} (hz : D z = zyPS (1 - y.1, -y.2))
    (hn : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z n = d 0 • zyDS (1 - y.1, -y.2) +
      d 1 • jStdMap (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2)))
    (hq : p1bxMM b η (zyPS (1 - y.1, -y.2)) ∈ (φp).source)
    (hO : φp (p1bxMM b η (zyPS (1 - y.1, -y.2))) ∈ O) (i : NN) :
    crd i (p1bxGaM g D b η F z n) = ∑ dj : Fin 2 × NN, d dj.1 * (p1bxFc Ge dj.1 i dj.2
      (p1nexC (φp (p1bxMM b η (zyPS (1 - y.1, -y.2))))) *
        crd dj.2 (p1bxLM b (p1bvQf F) (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2)))) := by
  have hc : b = 0 ∨ p1bu1Chi (t4kI b (zyPS (1 - y.1, -y.2))) = 1 := by
    by_cases h : b = 0
    · exact Or.inl h
    · right
      rw [zyI_PS (p1bx11_mem hb h), show glLength b + 2 - (1 - y.1, -y.2).1 =
        (glLength b + y.1) + 1 by change glLength b + 2 - (1 - y.1) = _; ring]
      exact p1bx14_chi (by linarith [hy0.resolve_left h]) _
  generalize hR : (∑ dj : Fin 2 × NN, (_ : ℝ)) = R
  have key : ∀ (p : S2) (m : E2), p = zyPS (1 - y.1, -y.2) → m = d 0 • zyDS (1 - y.1, -y.2) +
      d 1 • jStdMap (zyPS (1 - y.1, -y.2)) (zyDS (1 - y.1, -y.2)) →
      crd i (tangentCoordChange 𝓘(ℝ, E2) (g.φ (p1bxMM b η p)) (pt 2 : S2) (g.φ (p1bxMM b η p))
        (g.d (p1bxMM b η p) (p1bxWM b η F p m))) = R := by
    rintro p m rfl hm
    rw [← hR]
    rw [p1bx11_WM_near η hb hc F]
    exact p1bx12_side g Tg hq hO
      (p1bx13_LM_at hb (p1bvQf_anti hF) (zyPS_ne_pt2 _) (zyDS (1 - y.1, -y.2))) hm i
  exact key _ _ hz hn

end Point

/-! ## 2. The readings on the necks -/

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "rep0" => IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "v2" => valCLM (2 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "ξs" => p1bxXs C.δ C.h0 C.hmono hA hD
set_option hygiene false in
local notation "Us" => p1bxUo C.δ C.h0 C.hmono (p1bvA0 C) 0

variable {G : Set QQ} {κ : QQ → P} {aT : QQ → ℂ} {D Cm : QQ → S2D} {B : Set P} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ (fun q : QQ => q.1) aT D Cm B N h₁ Ψp Ψm)
  {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)

include hC1 hs1 H hb₀ Tg hS₀ hS

set_option maxHeartbeats 1600000 in
/-- **The reading of `Γ(gE⁺) dg W⁺` on the first neck.** -/
theorem p1bx14_GaP_ae {q : QQ} (hq : q ∈ G) (hsm : P1bxSmN C.δ C.h0 C.hmono hA hD q.2)
    (hreg : P1bxReg O S₀ q.1 (ηe q.2))
    (hbig : q.1 ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength q.1) {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    {w : (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono) 0} (hw : rep0 (p1bvQf F) w) :
    ∀ᵐ x ∂cyl, zyPS (x.1 + h₁ + 1, x.2) ∈ p1bxWp (aT q) → S < x.1 + h₁ + 1 → ∀ i : NN,
      crd i (p1bxGaP g (D q) q.1 (ηe q.2) F (zyPS (x.1 + h₁ + 1, x.2)) (zyDS (x.1 + h₁ + 1, x.2))) =
        (v2 (p1bxNP (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono (contDiff_p1bxFc Tg.smooth) Ψp
          q.1 (κ q) (ξs b₀ q.2) (Us w) i) : ℝ × ℝ → ℝ) x := by
  have hb := H.lt_half q hq
  have hκ := H.maps hq
  have hqm := p1by_quasi H.mapP hκ
  have a1 := fun i => p1bxNP_val (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono
      (contDiff_p1bxFc Tg.smooth) H.mapP hb hκ (ξs b₀ q.2) (Us w) i
  have a2 := ae_all_iff.2 a1
  clear a1
  filter_upwards [a2,
    hqm.ae (p1bx11_readP hs1 hb₀ hsm hb),
    hqm.ae (p1bx11_formP C.δ C.h0 C.hmono (p1bvA0_std C) hC1 hw hb)] with x h1 h2 h3 hW hx i
  obtain ⟨r1, r2, r3⟩ := H.regP hq hS₀ hS hbig hx hW
  set y := Ψp (κ q, x) with hy
  have ey : c51_bar (fun y => Ψp (κ q, y)) x = (y.1, Neck.rot 0 y.2) := rfl
  have e1 : zyPS (y.1 + 1, Neck.rot 0 y.2) = zyPS (y.1 + 1, y.2) := by
    rw [p1bx11_PS_rot, sub_zero]
  have e2 : zyDS (y.1 + 1, Neck.rot 0 y.2) = zyDS (y.1 + 1, y.2) := by
    rw [p1bx11_DS_rot, sub_zero]
  rw [ey] at h1 h2 h3
  have hr1 : (1 : ℝ) ≤ y.1 := hS₀.trans r1
  have hr2 : q.1 = 0 ∨ y.1 ≤ glLength q.1 - 1 := r2.imp_right fun h => by linarith [h.2]
  have h2' := h2 hr1 hr2
  have h3' := h3 hr1 hr2
  simp only [e1, e2] at h2' h3'
  obtain ⟨hs, hO⟩ := hreg.1 y.1 y.2 r1 (r2.imp_right fun h => h.2)
  have hψ : ContDiff ℝ ∞ fun y : ℝ × ℝ => Ψp (κ q, y) :=
    H.mapP.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine (p1bx14_GaP_val Tg hb hF (y := y) (by linarith) (d := fun d => p1byDs Ψp d (κ q, x))
    r3.self_of_nhds ?_ hs hO i).trans ?_
  · exact p1bx14_dNp (D q) hψ h₁ x r3
  · refine Eq.trans ?_ (h1 i (r2.imp_right fun h => h.1)).symm
    refine Finset.sum_congr rfl fun dj _ => ?_
    have e3 := h3' dj.2
    exact congrArg (p1byDs Ψp dj.1 (κ q, x) * ·) (congrArg₂ (· * ·)
      (congrArg (p1bxFc Ge dj.1 i dj.2) h2'.symm) e3.symm)

set_option maxHeartbeats 1600000 in
/-- **The reading of `Γ(gE⁻) dg W⁻` on the second neck.** -/
theorem p1bx14_GaM_ae {q : QQ} (hq : q ∈ G) (hsm : P1bxSmN C.δ C.h0 C.hmono hA hD q.2)
    (hreg : P1bxReg O S₀ q.1 (ηe q.2))
    (hbig : q.1 ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength q.1) {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    {w : (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono) 0} (hw : rep0 (p1bvQf F) w) :
    ∀ᵐ x ∂cyl, zyPS (h₁ - x.1 + 1, -x.2) ∈ p1bxWm (aT q) → S < h₁ - x.1 + 1 → ∀ i : NN,
      crd i (p1bxGaM g (Cm q) q.1 (ηe q.2) F (zyPS (h₁ - x.1 + 1, -x.2))
        (zyDS (h₁ - x.1 + 1, -x.2))) =
        -(v2 (p1bxNM (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono (contDiff_p1bxFc Tg.smooth) Ψm
          q.1 (κ q) (ξs b₀ q.2) (Us w) i) : ℝ × ℝ → ℝ) x := by
  have hb := H.lt_half q hq
  have hκ := H.maps hq
  have hqm := p1by_quasi H.mapM hκ
  have a1 := fun i => p1bxNM_val (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono
      (contDiff_p1bxFc Tg.smooth) H.mapM hb hκ (ξs b₀ q.2) (Us w) i
  have a2 := ae_all_iff.2 a1
  clear a1
  filter_upwards [a2,
    hqm.ae (p1bx11_readM hs1 hb₀ hsm hb),
    hqm.ae (p1bx11_formM C.δ C.h0 C.hmono (p1bvA0_std C) hC1 hw hb)] with x h1 h2 h3 hW hx i
  obtain ⟨r1, r2, r3⟩ := H.regM hq hS₀ hS hbig hx hW
  set y := Ψm (κ q, x) with hy
  have ey : c51_bar (fun y => Ψm (κ q, y)) x = (y.1, Neck.rot 0 y.2) := rfl
  obtain ⟨m, hm⟩ := Neck.rot_int 0 y.2
  have em : -Neck.rot 0 y.2 = -y.2 + ((-m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
  have e1 : zyPS (1 - y.1, -Neck.rot 0 y.2) = zyPS (1 - y.1, -y.2) := by rw [em, zyPS_add_int]
  have e2 : zyDS (1 - y.1, -Neck.rot 0 y.2) = zyDS (1 - y.1, -y.2) := by rw [em, zyDS_add_int]
  rw [ey] at h1 h2 h3
  have hr1 : y.1 ≤ -1 := by linarith
  have hr2 : q.1 = 0 ∨ 1 - glLength q.1 ≤ y.1 := r2.imp_right fun h => by linarith [h.2]
  have h2' := h2 hr1 hr2
  have h3' := h3 hr1 hr2
  simp only [e1, e2] at h2' h3'
  obtain ⟨hs, hO⟩ := hreg.2 y.1 y.2 r1 (r2.imp_right fun h => h.2)
  have hψ : ContDiff ℝ ∞ fun y : ℝ × ℝ => Ψm (κ q, y) :=
    H.mapM.smooth.comp (contDiff_const.prodMk contDiff_id)
  refine (p1bx14_GaM_val Tg hb hF (y := y) (r2.imp_right fun h => by linarith [h.2])
    (d := fun d => p1byDs Ψm d (κ q, x)) r3.self_of_nhds ?_ hs hO i).trans ?_
  · exact p1bx14_dNm (Cm q) hψ h₁ x r3
  · refine Eq.trans ?_ (congrArg Neg.neg (h1 i (r2.imp_right fun h => h.1))).symm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun dj _ => ?_
    have e3 : crd dj.2 _ = _ := (neg_eq_iff_eq_neg.1 (h3' dj.2).symm)
    rw [e3, ← h2', mul_neg, mul_neg]

end Neck

end GWMemoir
