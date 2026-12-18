import GWMemoir.P1MobComp2
import GWMemoir.LocAddBlkChart

/-!
# Target composition by a family of maps of `S²`, read through the local addition `p1NLoc`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between nodal charts act on the sections by target composition), Definition 3.6 (3)
(p. 65), for the local addition `ex = p1NLoc` of `GWMemoir.P1NLocAdd`.

For a smooth family `g_w` of maps of `S²` with `g_0 = id` (`P1McFam`) the fibre map of target
composition is

  `Θ_w(x, v) = ex_x⁻¹(g_w(ex_x v))`  (`mmTh`),

with `ex_x⁻¹ = p1NLocInv x`.  Here:

* **`p1NLoc_ex_inv`**: `ex_x(ex_x⁻¹ y) = y` for every `y ≠ -c(x)` (`p1NLocImg x`); with
  `p1NLocInv_ex` of `GWMemoir.P1NLocAdd`, `ex_x` is a bijection of `T_x S²` onto `S² ∖ {-c(x)}`.
* **`mmTh_ex`**: `ex_x(Θ_w(x, v)) = g_w(ex_x v)` where `g_w(ex_x v) ≠ -c(x)`; `mmTh_zero`:
  `Θ_0(x, v) = v`; **`mmTh_eq_zero_iff`**: `Θ_w(x, v) = 0` iff `g_w(ex_x v) = x`.
* In the chart `ψ` of `S²` at `z`, with `q = ψ⁻¹ x` and `T = Γ_{z → q}`, the reading
  `Γ_{q → z} Θ_w(q, T V)` is `mmR F z (w, x, V)`, a formula in `ℝ³` (**`mmR_eq`**, `mmR_read`),
  `C^∞` on the open set `mmO F z` where `g_w(ex_q(T V)) ≠ -c(q)` (**`contDiffOn_mmR`**), which
  contains `{0} × ℝ² × ℝ²` (`zero_mem_mmO`); `mmR F z (0, x, V) = V` (`mmR_zero`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The inverse of the fibre map of `p1NLoc` -/

section Inv

lemma p1mm_line {c w u : E3} (hw : inner ℝ c w = 0) (hu : inner ℝ c u = 0) :
    HasDerivAt (fun t : ℝ => w + t • u) u 0 ∧ (fun t : ℝ => w + t • u) 0 = w ∧
      ∀ t : ℝ, inner ℝ c (w + t • u) = 0 := by
  refine ⟨?_, by simp, fun t => ?_⟩
  · have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    simpa using this
  · rw [inner_add_right, inner_smul_right, hw, hu, mul_zero, add_zero]

lemma p1mm_hasDerivAt_Sinv {c w u : E3} :
    HasDerivAt (fun t : ℝ => p1lSinv c (w + t • u)) (fderiv ℝ (p1lSinv c) w u) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    simpa using this
  have hs : HasFDerivAt (p1lSinv c) (fderiv ℝ (p1lSinv c) w) (w + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]; exact (differentiable_p1lSinv c w).hasFDerivAt
  exact hs.comp_hasDerivAt (0 : ℝ) hγ

/-- Along a line of `c^⊥`: `dσ_c(σ_c⁻¹ w) (dσ_c⁻¹(w) u) = u` for `w, u ∈ c^⊥`. -/
lemma p1mm_fderiv_S_Sinv {c w u : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0)
    (hu : inner ℝ c u = 0) :
    fderiv ℝ (p1lS c) (p1lSinv c w) (fderiv ℝ (p1lSinv c) w u) = u := by
  obtain ⟨hγ, -, hin⟩ := p1mm_line hw hu
  have h1 := p1mm_hasDerivAt_Sinv (c := c) (w := w) (u := u)
  have hs : HasFDerivAt (p1lS c) (fderiv ℝ (p1lS c) (p1lSinv c w))
      (p1lSinv c (w + (0 : ℝ) • u)) := by
    rw [zero_smul, add_zero]
    exact (differentiableAt_p1lS (p1lSinv_ne hc hw)).hasFDerivAt
  have h2 := hs.comp_hasDerivAt (0 : ℝ) h1
  have e : (p1lS c ∘ fun t : ℝ => p1lSinv c (w + t • u)) = fun t : ℝ => w + t • u :=
    funext fun t => p1lS_p1lSinv hc (hin t)
  rw [e] at h2
  exact h2.unique hγ

/-- Along a line of `c^⊥`, `dσ_c⁻¹(w) u` is tangent to the sphere at `σ_c⁻¹ w`. -/
lemma p1mm_inner_Sinv {c w u : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0)
    (hu : inner ℝ c u = 0) :
    inner ℝ (p1lSinv c w) (fderiv ℝ (p1lSinv c) w u) = 0 := by
  obtain ⟨-, -, hin⟩ := p1mm_line hw hu
  have h1 := p1mm_hasDerivAt_Sinv (c := c) (w := w) (u := u)
  have h2 := h1.inner ℝ h1
  have e : (fun t : ℝ => inner ℝ (p1lSinv c (w + t • u)) (p1lSinv c (w + t • u))) =
      fun _ => (1 : ℝ) := funext fun t => by
    rw [real_inner_self_eq_norm_sq, norm_p1lSinv hc (hin t), one_pow]
  rw [e] at h2
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [zero_smul, add_zero] at h3
  have hcomm := real_inner_comm (p1lSinv c w) (fderiv ℝ (p1lSinv c) w u)
  linarith

/-- **`ex_q ∘ ex_q⁻¹ = id`** on `S² ∖ {-c(q)}`. -/
theorem p1NLoc_ex_inv {q y : S2} (hy : y ∈ p1NLocImg q) :
    p1NLoc.ex ⟨q, p1NLocInv q y⟩ = y := by
  apply Subtype.ext
  rw [p1NLoc_ex_coe]
  set c := p1lCen (q : E3) with hcdef
  have hc : ‖c‖ = 1 := norm_p1lCen q
  have hq : 1 + inner ℝ c (q : E3) ≠ 0 := p1lCen_ne q
  have hy' : 1 + inner ℝ c (y : E3) ≠ 0 := hy
  set w := p1lS c (q : E3)
  set u := p1lS c (y : E3) - p1lS c (q : E3)
  have hw : inner ℝ c w = 0 := inner_p1lS hc _
  have hu : inner ℝ c u = 0 := by
    simp only [u, inner_sub_right, inner_p1lS hc, sub_self]
  have hSw : p1lSinv c w = q := p1lSinv_p1lS hc (norm_eq_of_mem_sphere q) hq
  have hperp : inner ℝ (q : E3) (fderiv ℝ (p1lSinv c) w u) = 0 := by
    have := p1mm_inner_Sinv hc hw hu
    rwa [hSw] at this
  have hinc : incD q (p1NLocInv q y) = fderiv ℝ (p1lSinv c) w u :=
    incD_retrD_of_perp q hperp
  rw [hinc, p1lG, p1lT]
  have hT : fderiv ℝ (p1lS c) (q : E3) (fderiv ℝ (p1lSinv c) w u) = u := by
    have := p1mm_fderiv_S_Sinv hc hw hu
    rwa [hSw] at this
  rw [hT, add_sub_cancel]
  exact p1lSinv_p1lS hc (norm_eq_of_mem_sphere y) hy'

/-- `ex_x⁻¹ x = 0`. -/
lemma p1NLocInv_self (x : S2) : p1NLocInv x x = 0 :=
  (congrArg (p1NLocInv x) (p1NLocEx_zero x).symm).trans (p1NLocInv_ex x 0)

end Inv

/-! ## 2. The fibre map of target composition -/

section Theta

variable {d : ℕ} (F : P1McFam d)

/-- **The fibre map of target composition by `g_w`**: `Θ_w(x, v) = ex_x⁻¹(g_w(ex_x v))`. -/
def mmTh (w : Fin d → ℝ) (x : S2) (v : E2) : E2 := p1NLocInv x (F.g (w, p1NLoc.ex ⟨x, v⟩))

/-- **`ex_x(Θ_w(x, v)) = g_w(ex_x v)`** where `g_w(ex_x v) ≠ -c(x)`. -/
theorem mmTh_ex {w : Fin d → ℝ} {x : S2} {v : E2}
    (h : F.g (w, p1NLoc.ex ⟨x, v⟩) ∈ p1NLocImg x) :
    p1NLoc.ex ⟨x, mmTh F w x v⟩ = F.g (w, p1NLoc.ex ⟨x, v⟩) :=
  p1NLoc_ex_inv h

/-- `Θ_0(x, v) = v`. -/
theorem mmTh_zero (x : S2) (v : E2) : mmTh F 0 x v = v := by
  rw [mmTh, F.zero]
  exact p1NLocInv_ex x v

/-- **`Θ_w(x, v) = 0` iff `g_w(ex_x v) = x`**, where `g_w(ex_x v) ≠ -c(x)`. -/
theorem mmTh_eq_zero_iff {w : Fin d → ℝ} {x : S2} {v : E2}
    (h : F.g (w, p1NLoc.ex ⟨x, v⟩) ∈ p1NLocImg x) :
    mmTh F w x v = 0 ↔ F.g (w, p1NLoc.ex ⟨x, v⟩) = x := by
  constructor
  · intro h0
    rw [← mmTh_ex F h, h0]
    exact p1NLocEx_zero x
  · intro h1
    exact (congrArg (p1NLocInv x) h1).trans (p1NLocInv_self x)

/-- `Θ_w(x, 0) = 0` when `g_w` fixes `x`. -/
theorem mmTh_fix {w : Fin d → ℝ} {x : S2} (h : F.g (w, x) = x) : mmTh F w x 0 = 0 := by
  have h' : F.g (w, p1NLoc.ex ⟨x, (0 : E2)⟩) = x := by
    have e : p1NLoc.ex ⟨x, (0 : E2)⟩ = x := p1NLocEx_zero x
    rw [e, h]
  exact (congrArg (p1NLocInv x) h').trans (p1NLocInv_self x)

end Theta

/-! ## 3. The reading in a chart of `S²` -/

section Read

variable {d : ℕ} (F : P1McFam d) (z : S2)

/-- `c(ψ⁻¹ x)` in `ℝ³`. -/
def mmCn (x : E2) : E3 := p1lCen (s2Inc z x)

/-- `T ι(Γ_{z → q} V)`, `q = ψ⁻¹ x`. -/
def mmIv (p : E2 × E2) : E3 := fderiv ℝ (s2Inc z) p.1 p.2

/-- `ex(q, Γ_{z → q} V)` in `ℝ³`. -/
def mmY1 (p : E2 × E2) : E3 := p1lG (mmCn z p.1) (s2Inc z p.1) (mmIv z p)

/-- `(w, Y) ↦ g_w(Y/‖Y‖)` in `ℝ³`. -/
def mmAmb (p : (Fin d → ℝ) × E3) : E3 := ((F.g (p.1, retr p.2) : S2) : E3)

/-- `g_w(ex(q, Γ_{z → q} V))` in `ℝ³`. -/
def mmY2 (p : (Fin d → ℝ) × E2 × E2) : E3 := mmAmb F (p.1, mmY1 z p.2)

/-- `dσ_c⁻¹(w) u`. -/
def mmSD (t : E3 × E3 × E3) : E3 := fderiv ℝ (p1lSinv t.1) t.2.1 t.2.2

/-- **The reading of `Θ_w` in the chart at `z`**: `Γ_{q → z} Θ_w(q, Γ_{z → q} V)`,
`q = ψ⁻¹ x`, as a formula in `ℝ³` (`mmR_eq`). -/
def mmR (p : (Fin d → ℝ) × E2 × E2) : E2 :=
  lbM z p.2.1 (mmSD (mmCn z p.2.1, p1lS (mmCn z p.2.1) (s2Inc z p.2.1),
    p1lS (mmCn z p.2.1) (mmY2 F z p) - p1lS (mmCn z p.2.1) (s2Inc z p.2.1)))

/-- The open set where `g_w(ex(q, Γ_{z → q} V)) ≠ -c(q)`. -/
def mmO : Set ((Fin d → ℝ) × E2 × E2) := {p | 1 + inner ℝ (mmCn z p.2.1) (mmY2 F z p) ≠ 0}

/-- `lbM z x = Γ_{q → z} ∘ T retr(q)`. -/
lemma lbM_eq_tcc (x : E2) (e : E3) :
    lbM z x e = tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (retrD (lbq z x) e) := by
  set q := lbq z x
  have hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have hrq : retr (q : E3) = q := retr_coe q
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (q : E3) :=
    (contMDiffAt_retr q).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) (retr (q : E3)) := by
    rw [hrq]; exact s2_mdifferentiableAt_chart z q hq
  have h := mfderiv_comp (q : E3) hc hr
  have e' : lbM z x = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) (lbF z) (q : E3) := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [e']
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z ∘ retr) (q : E3) e = _
  rw [h]
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) (retr (q : E3)) (retrD q e) = _
  rw [hrq, s2_mfderiv_chart z q hq]
  rfl

lemma mmY1_eq (p : E2 × E2) : mmY1 z p = ((p1NLoc.ex ⟨lbq z p.1, lbv z p⟩ : S2) : E3) := by
  rw [p1NLoc_ex_coe, mmY1, mmIv, fderiv_s2Inc_apply z p]
  rfl

lemma mmY2_eq (p : (Fin d → ℝ) × E2 × E2) :
    mmY2 F z p = ((F.g (p.1, p1NLoc.ex ⟨lbq z p.2.1, lbv z p.2⟩) : S2) : E3) := by
  simp only [mmY2, mmAmb, mmY1_eq, retr_coe]

/-- **The formula of `mmR`**: `mmR F z (w, x, V) = Γ_{q → z} Θ_w(q, Γ_{z → q} V)`. -/
theorem mmR_eq (p : (Fin d → ℝ) × E2 × E2) :
    mmR F z p = tangentCoordChange 𝓘(ℝ, E2) (lbq z p.2.1) z (lbq z p.2.1)
      (mmTh F p.1 (lbq z p.2.1) (lbv z p.2)) := by
  rw [mmR, lbM_eq_tcc, mmY2_eq]
  rfl

/-- **`mmR F z (0, ·) = id`.** -/
theorem mmR_zero (x V : E2) : mmR F z (0, x, V) = V := by
  rw [mmR_eq]
  dsimp only
  rw [mmTh_zero]
  exact s2_tcc_inv' z _ (s2_symm_mem_source z x) V

/-- **The reading at a point of the chart**: for `q` in the chart at `z`,
`mmR F z (w, ψ q, Γ_{q → z} v) = Γ_{q → z} Θ_w(q, v)`. -/
theorem mmR_read {q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) z).source) (w : Fin d → ℝ) (v : E2) :
    mmR F z (w, extChartAt 𝓘(ℝ, E2) z q, tangentCoordChange 𝓘(ℝ, E2) q z q v) =
      tangentCoordChange 𝓘(ℝ, E2) q z q (mmTh F w q v) := by
  have h1 : lbq z (extChartAt 𝓘(ℝ, E2) z q) = q := (extChartAt 𝓘(ℝ, E2) z).left_inv hq
  have h2 : lbv z (extChartAt 𝓘(ℝ, E2) z q, tangentCoordChange 𝓘(ℝ, E2) q z q v) = v := by
    simp only [lbv, h1]
    exact s2_tcc_inv z q hq v
  rw [mmR_eq]
  dsimp only
  rw [h2, h1]

lemma mem_mmO_iff (p : (Fin d → ℝ) × E2 × E2) :
    p ∈ mmO F z ↔ F.g (p.1, p1NLoc.ex ⟨lbq z p.2.1, lbv z p.2⟩) ∈ p1NLocImg (lbq z p.2.1) := by
  change 1 + inner ℝ (mmCn z p.2.1) (mmY2 F z p) ≠ 0 ↔ _
  rw [mmY2_eq]
  rfl

lemma zero_mem_mmO (x V : E2) : ((0 : Fin d → ℝ), x, V) ∈ mmO F z := by
  rw [mem_mmO_iff]
  dsimp only
  rw [F.zero]
  exact p1NLocEx_mem_img (lbq z x) (lbv z (x, V))

/-! ### Smoothness -/

lemma contDiff_mmIv : ContDiff ℝ ∞ (mmIv z) :=
  (((contDiff_s2Inc z).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd

lemma contDiffAt_mmCn (x : E2) : ContDiffAt ℝ ∞ (mmCn z) x :=
  ContDiffAt.comp (g := p1lCen) x (contDiffAt_p1lCen (lbq z x)) (contDiff_s2Inc z).contDiffAt

lemma mmCn_ne (x : E2) : 1 + inner ℝ (mmCn z x) (s2Inc z x) ≠ 0 := p1lCen_ne (lbq z x)

lemma norm_mmCn (x : E2) : ‖mmCn z x‖ = 1 := norm_p1lCen (lbq z x)

lemma contDiffAt_mmY1 (p : E2 × E2) : ContDiffAt ℝ ∞ (mmY1 z) p := by
  have hg := contDiffAt_p1lG (q := (mmCn z p.1, s2Inc z p.1, mmIv z p)) (mmCn_ne z p.1)
  have hf : ContDiffAt ℝ ∞ (fun p : E2 × E2 => (mmCn z p.1, s2Inc z p.1, mmIv z p)) p :=
    ((contDiffAt_mmCn z p.1).comp p contDiffAt_fst).prodMk
      ((((contDiff_s2Inc z).comp contDiff_fst).contDiffAt).prodMk (contDiff_mmIv z).contDiffAt)
  exact ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
    (f := fun p : E2 × E2 => (mmCn z p.1, s2Inc z p.1, mmIv z p)) p hg hf

lemma norm_mmY1 (p : E2 × E2) : ‖mmY1 z p‖ = 1 :=
  norm_p1lG (norm_mmCn z p.1) (mmCn_ne z p.1) _

lemma contDiffAt_mmAmb {p : (Fin d → ℝ) × E3} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (mmAmb F) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, (Fin d → ℝ) × E3) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) ∞
      (fun p : (Fin d → ℝ) × E3 => (p.1, retr p.2)) p :=
    contDiffAt_fst.contMDiffAt.prodMk
      (ContMDiffAt.comp (g := retr) p (ncM_contMDiffAt_retr hp) contDiffAt_snd.contMDiffAt)
  have h2 : ContMDiffAt 𝓘(ℝ, (Fin d → ℝ) × E3) 𝓘(ℝ, E3) ∞ (mmAmb F) p :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp p ((F.smooth.contMDiffAt).comp p h1)
  exact contMDiffAt_iff_contDiffAt.1 h2

lemma contDiffAt_mmY2 (p : (Fin d → ℝ) × E2 × E2) : ContDiffAt ℝ ∞ (mmY2 F z) p := by
  have hne : mmY1 z p.2 ≠ 0 := by
    intro h
    have := norm_mmY1 z p.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact ContDiffAt.comp (g := mmAmb F) (f := fun p : (Fin d → ℝ) × E2 × E2 => (p.1, mmY1 z p.2))
    p (contDiffAt_mmAmb F (p := (p.1, mmY1 z p.2)) hne)
    (contDiffAt_fst.prodMk ((contDiffAt_mmY1 z p.2).comp p contDiffAt_snd))

lemma mmSD_eq (t : E3 × E3 × E3) :
    mmSD t = fderiv ℝ (fun q : E3 × E3 => p1lSinv q.1 q.2) (t.1, t.2.1) (0, t.2.2) := by
  have hΦ : HasFDerivAt (fun q : E3 × E3 => p1lSinv q.1 q.2)
      (fderiv ℝ (fun q : E3 × E3 => p1lSinv q.1 q.2) (t.1, t.2.1)) (t.1, t.2.1) :=
    (contDiff_p1lSinv.differentiable (by simp) _).hasFDerivAt
  have hc := hΦ.comp t.2.1 (hasFDerivAt_prodMk_right t.1 t.2.1)
  have e := hc.fderiv
  change fderiv ℝ ((fun q : E3 × E3 => p1lSinv q.1 q.2) ∘ fun y => (t.1, y)) t.2.1 t.2.2 = _
  rw [e]
  rfl

lemma contDiff_mmSD : ContDiff ℝ ∞ mmSD := by
  rw [show mmSD = fun t : E3 × E3 × E3 =>
      fderiv ℝ (fun q : E3 × E3 => p1lSinv q.1 q.2) (t.1, t.2.1) (0, t.2.2) from funext mmSD_eq]
  exact ((contDiff_p1lSinv.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

lemma contDiffAt_mmCn' (p : (Fin d → ℝ) × E2 × E2) :
    ContDiffAt ℝ ∞ (fun p : (Fin d → ℝ) × E2 × E2 => mmCn z p.2.1) p :=
  ContDiffAt.comp (g := mmCn z) (f := fun p : (Fin d → ℝ) × E2 × E2 => p.2.1) p
    (contDiffAt_mmCn z p.2.1) (contDiff_fst.comp contDiff_snd).contDiffAt

lemma continuous_mmO_fun :
    Continuous fun p : (Fin d → ℝ) × E2 × E2 => 1 + inner ℝ (mmCn z p.2.1) (mmY2 F z p) :=
  continuous_iff_continuousAt.2 fun p =>
    continuousAt_const.add
      (((contDiffAt_mmCn' z p).continuousAt).inner (contDiffAt_mmY2 F z p).continuousAt)

lemma isOpen_mmO : IsOpen (mmO F z) :=
  isOpen_ne_fun (continuous_mmO_fun F z) continuous_const

/-- **`mmR` is `C^∞` on `mmO`.** -/
theorem contDiffOn_mmR : ContDiffOn ℝ ∞ (mmR F z) (mmO F z) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hCn := contDiffAt_mmCn' z p
  have hQ : ContDiffAt ℝ ∞ (fun p : (Fin d → ℝ) × E2 × E2 => s2Inc z p.2.1) p :=
    ((contDiff_s2Inc z).comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hS1 : ContDiffAt ℝ ∞
      (fun p : (Fin d → ℝ) × E2 × E2 => p1lS (mmCn z p.2.1) (s2Inc z p.2.1)) p :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun p : (Fin d → ℝ) × E2 × E2 => (mmCn z p.2.1, s2Inc z p.2.1)) p
      (contDiffAt_p1lS (q := (mmCn z p.2.1, s2Inc z p.2.1)) (mmCn_ne z _)) (hCn.prodMk hQ)
  have hS2 : ContDiffAt ℝ ∞
      (fun p : (Fin d → ℝ) × E2 × E2 => p1lS (mmCn z p.2.1) (mmY2 F z p)) p :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun p : (Fin d → ℝ) × E2 × E2 => (mmCn z p.2.1, mmY2 F z p)) p
      (contDiffAt_p1lS (q := (mmCn z p.2.1, mmY2 F z p)) hp)
      (hCn.prodMk (contDiffAt_mmY2 F z p))
  have hSD := contDiff_mmSD.contDiffAt.comp p (hCn.prodMk (hS1.prodMk (hS2.sub hS1)))
  exact (((contDiff_lbM z).comp (contDiff_fst.comp contDiff_snd)).contDiffAt).clm_apply hSD

end Read

end GWMemoir
