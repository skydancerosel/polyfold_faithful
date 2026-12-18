import GWMemoir.P1NSmInv3
import GWMemoir.P1Sm
import GWMemoir.S2MapChart
import GWMemoir.ChartChangeInstances

/-!
# The equation for `y♯` on the parameter space of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart `N_s` into the smooth chart
`Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, on `O_sm = Conf₃(S²) × (H₀ ∩ B_r)`
(`p1SmPoly`).  The point `y♯` with `M_p(ex_id(ξ)(y♯)) = t` (for the image `t` of the
stabilization point) is the zero of an explicit equation with a finite-dimensional unknown,
in the coordinates of a disc of the atlas of the sections.

## The sections of `H₀`

`H₀ ⊆ H^{3,δ₀}_c(S², u*TS²)` is an sc-subspace (`p1H0`); the inclusion `K ⊕ H₀ → K ⊕ H^{3,δ₀}_c`
is an sc-operator (`p1nsiJ`).

* `p1nsiRdH`: the moving evaluation `(λ, x) ↦ Γ ξ_x(y(κ₀ + λ))` on `K ⊕ H₀`;
  **`p1nsi_rdH_isScSmooth`**: sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}`;
* **`p1nsi_sharpH_isScSmooth`**: a continuous solution `λ = g(π, x)` on an open set of `P ⊕ H₀`,
  with injective partial derivatives along `Λ` at the points of level `1`, is sc-smooth.

## The concrete equation

`Conf₃(S²)` is read in the chart at a point `p₀` (`p1nsiCf p₀ π`, `π ∈ (ℝ²)³`); the disc of the
atlas with centre `z` is read through the chart `ψ_z` at `z`, and `T(x) = Γ_{z → ψ_z⁻¹ x}`.  For a
point `t` of `S²` and a map `X : ℝ² → ℝ²` (the chart coordinate of the moving point):

  `Φ(π, λ, w) = ψ_t(M_{p(π)}(ex(ψ_z⁻¹ X(λ), T(X(λ)) w))) − ψ_t(t)`   (`p1nsiPhi`),

with `ex(ψ_z⁻¹ x, T(x) w) = s2Ex z (x, w)` (`GWMemoir.S2MapChart`).

* **`contDiffOn_p1nsiPhi`**, `isOpen_p1nsiW`: `Φ` is `C^∞` on the open set `p1nsiW` where `π`
  lies in the chart target, `X` is smooth at `λ` and the value lies in the chart at `t`;
* **`p1nsi_Fq_eq`**: `Φ(π, λ, Γ ξ_x(y)) = ψ_t(M_{p(π)}(ex_id(ξ_x)(y))) − ψ_t(t)` at the disc point
  `y = ψ_z⁻¹(X(λ))`; **`p1nsi_Fq_eq_zero_iff`**: on `p1nsiW` the equation is
  `M_{p(π)}(ex_id(ξ_x)(y)) = t`;
* **`p1nsi_sharp_concrete`**: for the disc coordinate `X(λ) = place(q(κ₀ + λ))`, a continuous
  solution `g` of `M_{p(π)}(ex_id(ξ_x)(y(κ₀ + g))) = t` with injective partial derivatives on
  level `1` is sc-smooth on its open domain in `(ℝ²)³ ⊕ H₀`.

## Witness

`p1nsi_concrete_witness`: for `p₀ = p1Std`, the disc of any atlas and the moving points
`q(κ) = (κ₀/32, 1/2 + κ₁/32)` (`p1nsiWq`), the equation is `C^∞` on its open domain, and the
domain contains every `(π, λ, 0)` with `π` in the chart target and `M_{p(π)}(y)` in the chart at
`t`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. Restriction to `H₀` -/

section H0

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

variable (Λ) in
/-- **The inclusion** `K ⊕ H₀ → K ⊕ H^{3,δ₀}_c`, `(λ, x) ↦ (λ, x)`. -/
def p1nsiJ : ScOperator ((ScBanach.const Λ).prod (p1H0 hA δ h0 hmono))
    ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ ((p1H0 hA δ h0 hmono) m)).prod
    (((s2SecSc hA δ h0 hmono).levelSub (p1H0Sub hA δ h0 hmono) m).subtypeL.comp
      (ContinuousLinearMap.snd ℝ Λ ((p1H0 hA δ h0 hmono) m)))
  incl_comm _ _ := rfl

lemma p1nsiJ_apply (z : ((ScBanach.const Λ).prod (p1H0 hA δ h0 hmono)) 0) :
    p1nsiJ hA δ h0 hmono Λ 0 z = (z.1, z.2.1) := rfl

/-- **The moving evaluation on `K ⊕ H₀`**: `(λ, x) ↦ Γ ξ_x(y(κ₀ + λ))`. -/
def p1nsiRdH (i : Fin A.nd) (q : Λ → ℝ × ℝ) (κ₀ : Λ) :
    ((ScBanach.const Λ).prod (p1H0 hA δ h0 hmono)) 0 → E2 :=
  fun z => p1nsiRd hA δ h0 hmono i q κ₀ (z.1, z.2.1)

/-- **The moving evaluation on `K ⊕ H₀` is sc-smooth** on `{(λ, x) | κ₀ + λ ∈ Λ₀}`. -/
theorem p1nsi_rdH_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (E := (ScBanach.const Λ).prod (p1H0 hA δ h0 hmono)) (F := ScBanach.const E2)
      (famDom (p1H0 hA δ h0 hmono) (p1emV Λ₀ κ₀)) (p1nsiRdH hA δ h0 hmono i q κ₀) := by
  have hB : IsOpen (p1emV Λ₀ κ₀) := hΛ.preimage (continuous_const.add continuous_id)
  have hDom := Neck.isScDomain_famDom (X := p1H0 hA δ h0 hmono) hB
  exact IsScSmooth.comp hDom (Neck.isScDomain_famDom hB)
    (p1nsi_rd_isScSmooth hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD)
    ((p1nsiJ hA δ h0 hmono Λ).isScSmooth hDom) fun z hz => hz

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The point `y♯` of the smooth chart, on `P ⊕ H₀`, is sc-smooth**: the statement of
`p1nsi_sharp_isScSmooth` for the sections of `H₀`. -/
theorem p1nsi_sharpH_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD)
    {W : Set (P × Λ × E2)} (hW : IsOpen W) {Φ : P × Λ × E2 → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {O : Set (((ScBanach.const P).prod (p1H0 hA δ h0 hmono)) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const P).prod (p1H0 hA δ h0 hmono)) 0 → (ScBanach.const Λ) 0}
    (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq (p1emV Λ₀ κ₀) (p1nsiRdH hA δ h0 hmono i q κ₀) W)
    (hFg : ∀ x ∈ O, p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀) Φ (x, g x) = 0)
    (hA' : P1nsiInj O (p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀) Φ) g) :
    IsScSmooth (F := ScBanach.const Λ) O g :=
  p1nsi_point_isScSmooth (hΛ.preimage (continuous_const.add continuous_id))
    (p1nsi_rdH_isScSmooth hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD) hW hΦ hO hg hgU hFg hA'

end H0

/-! ## 2. The concrete equation -/

section Phi

variable (z t : S2) (p₀ : p1Conf3) (X : E2 → E2) (B : Set E2)

/-- **The point of `Conf₃(S²)` with coordinates `π`** in the chart at `p₀`. -/
def p1nsiCf (π : E2 × E2 × E2) : p1Conf3 := (extChartAt p1I3 p₀).symm π

/-- **The equation for `y♯`**: `Φ(π, λ, w) = ψ_t(M_{p(π)}(ex(ψ_z⁻¹ X(λ), T(X(λ)) w))) − ψ_t(t)`. -/
def p1nsiPhi (v : (E2 × E2 × E2) × E2 × E2) : E2 :=
  extChartAt 𝓘(ℝ, E2) t (p1Mob (p1nsiCf p₀ v.1) (s2Ex z (X v.2.1, v.2.2))) -
    extChartAt 𝓘(ℝ, E2) t t

/-- **Its domain**: `π` in the chart target, `λ ∈ B`, and the value in the chart at `t`. -/
def p1nsiW : Set ((E2 × E2 × E2) × E2 × E2) :=
  {v | v.1 ∈ (extChartAt p1I3 p₀).target ∧ v.2.1 ∈ B ∧
    p1Mob (p1nsiCf p₀ v.1) (s2Ex z (X v.2.1, v.2.2)) ∈ (extChartAt 𝓘(ℝ, E2) t).source}

variable {z t p₀ X B}

/-- The map `(π, λ, w) ↦ (p(π), ex(ψ_z⁻¹ X(λ), T(X(λ)) w))` into `Conf₃ × S²`. -/
lemma p1nsi_contMDiffOn_pair (hX : ContDiffOn ℝ ∞ X B) :
    ContMDiffOn 𝓘(ℝ, (E2 × E2 × E2) × E2 × E2) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun v : (E2 × E2 × E2) × E2 × E2 => (p1nsiCf p₀ v.1, s2Ex z (X v.2.1, v.2.2)))
      {v | v.1 ∈ (extChartAt p1I3 p₀).target ∧ v.2.1 ∈ B} := by
  refine ContMDiffOn.prodMk ?_ ?_
  · have h1 := contMDiffOn_extChartAt_symm (I := p1I3) (n := ∞) p₀
    exact h1.comp (contDiff_fst.contMDiff.contMDiffOn) fun v hv => hv.1
  · have h2 : ContDiffOn ℝ ∞ (fun v : (E2 × E2 × E2) × E2 × E2 => (X v.2.1, v.2.2))
        {v | v.1 ∈ (extChartAt p1I3 p₀).target ∧ v.2.1 ∈ B} :=
      (hX.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun v hv => hv.2).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn
    exact (contMDiff_s2Ex z).comp_contMDiffOn h2.contMDiffOn

lemma p1nsi_isOpen_dom (hB : IsOpen B) :
    IsOpen {v : (E2 × E2 × E2) × E2 × E2 | v.1 ∈ (extChartAt p1I3 p₀).target ∧ v.2.1 ∈ B} :=
  ((isOpen_extChartAt_target p₀).preimage continuous_fst).inter
    (hB.preimage (continuous_fst.comp continuous_snd))

/-- **The domain of the equation is open.** -/
theorem isOpen_p1nsiW (hB : IsOpen B) (hX : ContDiffOn ℝ ∞ X B) :
    IsOpen (p1nsiW z t p₀ X B) := by
  have hc := (contMDiff_p1Mob.comp_contMDiffOn
    (p1nsi_contMDiffOn_pair (z := z) (p₀ := p₀) hX)).continuousOn
  have h := hc.isOpen_inter_preimage (p1nsi_isOpen_dom hB)
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) t)
  convert h using 1
  ext v
  simp only [p1nsiW, mem_inter_iff, mem_ofPred_eq, mem_preimage, comp_apply, and_assoc]

/-- **The equation for `y♯` is `C^∞` on its domain.** -/
theorem contDiffOn_p1nsiPhi (hX : ContDiffOn ℝ ∞ X B) :
    ContDiffOn ℝ ∞ (p1nsiPhi z t p₀ X) (p1nsiW z t p₀ X B) := by
  have h1 := (contMDiff_p1Mob.comp_contMDiffOn
      (p1nsi_contMDiffOn_pair (z := z) (p₀ := p₀) hX)).mono
    (fun v (hv : v ∈ p1nsiW z t p₀ X B) => (⟨hv.1, hv.2.1⟩ : v.1 ∈ _ ∧ v.2.1 ∈ B))
  have h2 := (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (H := E2) (M := S2) (n := ∞)
    (x := t)).comp h1
    fun v hv => by
      rw [← extChartAt_source 𝓘(ℝ, E2)]
      exact hv.2.2
  exact (contMDiffOn_iff_contDiffOn.1 h2).sub contDiffOn_const

/-- **The equation vanishes exactly where `M_{p(π)}` sends the point to `t`**, on its domain. -/
theorem p1nsiPhi_eq_zero_iff {v : (E2 × E2 × E2) × E2 × E2} (hv : v ∈ p1nsiW z t p₀ X B) :
    p1nsiPhi z t p₀ X v = 0 ↔ p1Mob (p1nsiCf p₀ v.1) (s2Ex z (X v.2.1, v.2.2)) = t := by
  rw [p1nsiPhi, sub_eq_zero]
  constructor
  · intro h
    exact (extChartAt 𝓘(ℝ, E2) t).injOn hv.2.2 (mem_extChartAt_source t) h
  · intro h
    rw [h]

end Phi

/-! ## 3. The equation on the sections -/

section Sec

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The chart coordinate of the moving point `y(κ₀ + λ)` of the disc `i`. -/
def p1nsiX (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ : E2) (l : E2) : E2 :=
  sphere3.place (A.center i) (A.ε i) (q (κ₀ + l))

lemma p1nsiX_symm (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ l : E2) :
    (extChartAt 𝓘(ℝ, E2) (A.center i)).symm (p1nsiX i q κ₀ l) =
      p1nsiPt (A := A) i (q (κ₀ + l)) := rfl

lemma p1nsiX_contDiffOn (i : Fin A.nd) {q : E2 → ℝ × ℝ} {Λ₀ : Set E2}
    (hq : ContDiffOn ℝ ∞ q Λ₀) (κ₀ : E2) :
    ContDiffOn ℝ ∞ (p1nsiX i q κ₀) (p1emV Λ₀ κ₀) :=
  (contDiff_place (X := sphere3) (A.center i) (A.ε i)).comp_contDiffOn
    (hq.comp (contDiffOn_const.add contDiffOn_id) fun _ hl => hl)

/-- **`ex` at the disc point, read in the disc**: `s2Ex z (X, Γ v) = ex(y, v)` for
`y = ψ_z⁻¹ X`. -/
lemma p1nsi_s2Ex_tcc (i : Fin A.nd) (p : ℝ × ℝ) (v : E2) :
    s2Ex (ncMU (A.center i)) (sphere3.place (A.center i) (A.ε i) p,
      tangentCoordChange 𝓘(ℝ, E2) (ncMU (p1nsiPt (A := A) i p)) (ncMU (A.center i))
        (ncMU (p1nsiPt (A := A) i p)) v) =
      ncM_localAddition.ex ⟨ncMU (p1nsiPt (A := A) i p), v⟩ := by
  rw [s2Ex_eq]
  set y := ncMU (p1nsiPt (A := A) i p)
  have hy : (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).symm
      (sphere3.place (A.center i) (A.ε i) p) = y := rfl
  have hyz : y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source :=
    discPt_mem_source sphere3_chartsOnto (A.center i) (A.ε i) p
  have hyy : y ∈ (extChartAt 𝓘(ℝ, E2) y).source := mem_extChartAt_source y
  dsimp only
  rw [hy, tangentCoordChange_comp ⟨⟨hyy, hyz⟩, hyy⟩, tangentCoordChange_self hyy]
  rfl

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The equation on the sections**: at the disc point `y = y(κ₀ + λ)`,
`Φ(π, λ, Γ ξ_x(y)) = ψ_t(M_{p(π)}(ex_id(ξ_x)(y))) − ψ_t(t)`. -/
theorem p1nsi_Fq_eq (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ : E2) (t : S2) (p₀ : p1Conf3)
    (w : (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)).prod
      (ScBanach.const E2)) 0) :
    p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀)
        (p1nsiPhi (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀)) w =
      extChartAt 𝓘(ℝ, E2) t (p1Mob (p1nsiCf p₀ w.1.1)
        (p1SmEx (p1H0Sec hA δ h0 hmono w.1.2.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2)))))) -
      extChartAt 𝓘(ℝ, E2) t t := by
  change extChartAt 𝓘(ℝ, E2) t (p1Mob (p1nsiCf p₀ w.1.1) (s2Ex (ncMU (A.center i))
    (sphere3.place (A.center i) (A.ε i) (q (κ₀ + w.2)), tangentCoordChange 𝓘(ℝ, E2)
      (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2)))) (ncMU (A.center i))
      (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2))))
      (p1H0Ev hA δ h0 hmono (p1nsiPt (A := A) i (q (κ₀ + w.2))) w.1.2.1)))) - _ = _
  rw [p1nsi_s2Ex_tcc]
  rfl

/-- **On the domain, the equation is `M_{p(π)}(ex_id(ξ_x)(y)) = t`.** -/
theorem p1nsi_Fq_eq_zero_iff (i : Fin A.nd) (q : E2 → ℝ × ℝ) (κ₀ : E2) (t : S2) (p₀ : p1Conf3)
    {B : Set E2} {w : (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)).prod
      (ScBanach.const E2)) 0}
    (hw : w ∈ p1nsiUq B (p1nsiRdH hA δ h0 hmono i q κ₀)
      (p1nsiW (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀) B)) :
    p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀)
        (p1nsiPhi (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀)) w = 0 ↔
      p1Mob (p1nsiCf p₀ w.1.1)
        (p1SmEx (p1H0Sec hA δ h0 hmono w.1.2.1)
          (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2))))) = t := by
  rw [p1nsi_Fq_eq]
  have hw2 := hw.2
  rw [sub_eq_zero]
  have hsrc : p1Mob (p1nsiCf p₀ w.1.1)
      (p1SmEx (p1H0Sec hA δ h0 hmono w.1.2.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2))))) ∈
        (extChartAt 𝓘(ℝ, E2) t).source := by
    have h := hw2.2.2
    change p1Mob (p1nsiCf p₀ w.1.1) (s2Ex (ncMU (A.center i))
      (sphere3.place (A.center i) (A.ε i) (q (κ₀ + w.2)), tangentCoordChange 𝓘(ℝ, E2)
        (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2)))) (ncMU (A.center i))
        (ncMU (p1nsiPt (A := A) i (q (κ₀ + w.2))))
        (p1H0Ev hA δ h0 hmono (p1nsiPt (A := A) i (q (κ₀ + w.2))) w.1.2.1))) ∈ _ at h
    rw [p1nsi_s2Ex_tcc] at h
    exact h
  constructor
  · intro h
    exact (extChartAt 𝓘(ℝ, E2) t).injOn hsrc (mem_extChartAt_source t) h
  · intro h
    rw [h]

/-- **The point `y♯` in the coordinates of a disc is sc-smooth** (concrete form): for the disc
`i` with moving strip coordinates `q` as in `p1nsi_rd_isScSmooth`, a point `t`, the chart of
`Conf₃` at `p₀`, and `g` continuous on an open `O ⊆ (ℝ²)³ ⊕ H₀` with
`M_{p(π)}(ex_id(ξ_x)(y(κ₀ + g(π, x)))) = t` (and the data in the domain), injective partial
derivatives on level `1` give the sc-smoothness of `g`. -/
theorem p1nsi_sharp_concrete (i : Fin A.nd) {Λ₀ : Set E2} (hΛ : IsOpen Λ₀) (κ₀ : E2)
    {q : E2 → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) (t : S2)
    (p₀ : p1Conf3)
    {O : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 → (ScBanach.const E2) 0}
    (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq (p1emV Λ₀ κ₀) (p1nsiRdH hA δ h0 hmono i q κ₀)
      (p1nsiW (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀) (p1emV Λ₀ κ₀)))
    (hFg : ∀ x ∈ O, p1Mob (p1nsiCf p₀ x.1)
      (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1) (ncMU (p1nsiPt (A := A) i (q (κ₀ + g x))))) = t)
    (hA' : P1nsiInj O (p1nsiFq (p1nsiRdH hA δ h0 hmono i q κ₀)
      (p1nsiPhi (ncMU (A.center i)) t p₀ (p1nsiX i q κ₀))) g) :
    IsScSmooth (F := ScBanach.const E2) O g := by
  have hB : IsOpen (p1emV Λ₀ κ₀) := hΛ.preimage (continuous_const.add continuous_id)
  have hX := p1nsiX_contDiffOn (A := A) i hq κ₀
  refine p1nsi_sharpH_isScSmooth hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD (isOpen_p1nsiW hB hX)
    (contDiffOn_p1nsiPhi hX) hO hg hgU (fun x hx => ?_) hA'
  exact (p1nsi_Fq_eq_zero_iff hA δ h0 hmono i q κ₀ t p₀ (hgU x hx)).2 (hFg x hx)

end Sec

/-! ## 4. Witness -/

section Witness

/-- Moving strip coordinates on `ℝ²`: `q(κ) = (κ₀/32, 1/2 + κ₁/32)`. -/
def p1nsiWq (κ : E2) : ℝ × ℝ := (κ 0 / 32, 1 / 2 + κ 1 / 32)

/-- **The hypotheses on the moving points are satisfiable on `ℝ²`**: `q = p1nsiWq` on the unit
ball, with `q₀ = (0, 1/2)` and `ρ = 1/16`; `q` is injective. -/
theorem p1nsi_wq_hyp :
    ContDiffOn ℝ ∞ p1nsiWq (ball 0 1) ∧
      (∀ κ ∈ ball (0 : E2) 1, dist (p1nsiWq κ) (0, 1 / 2) < 1 / 16) ∧
      ball ((0, 1 / 2) : ℝ × ℝ) (2 * (1 / 16)) ⊆ discD ∧ Injective p1nsiWq := by
  obtain ⟨-, -, h3, -⟩ := p1em_witness_hyp
  refine ⟨?_, fun κ hκ => ?_, h3, fun κ κ' h => ?_⟩
  · have h0 : ContDiff ℝ ∞ fun κ : E2 => κ 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have h1 : ContDiff ℝ ∞ fun κ : E2 => κ 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact ((h0.div_const 32).prodMk (contDiff_const.add (h1.div_const 32))).contDiffOn
  · rw [mem_ball, dist_zero_right] at hκ
    have hk : ∀ j : Fin 2, |κ j| < 1 := fun j =>
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le κ j) hκ
    have h0 := abs_lt.1 (hk 0)
    have h1 := abs_lt.1 (hk 1)
    rw [p1nsiWq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · simp only [p1nsiWq, Prod.mk.injEq] at h
    ext j
    fin_cases j
    · simpa using h.1
    · simpa using h.2

/-- **Witness for the concrete equation**: for the disc `i` of any atlas, `p₀ = p1Std`, any `t`
and the moving points `p1nsiWq` on the unit ball, `Φ` is `C^∞` on its open domain, and every
`(π, λ, 0)` with `π` in the chart target, `λ` in the ball and `M_{p(π)}(y(λ))` in the chart at `t`
lies in it. -/
theorem p1nsi_concrete_witness {A : SectionAtlas (E := E2) sphere3 ncMU} (i : Fin A.nd)
    (t : S2) :
    IsOpen (p1nsiW (ncMU (A.center i)) t p1Std (p1nsiX i p1nsiWq 0) (p1emV (ball 0 1) 0)) ∧
      ContDiffOn ℝ ∞ (p1nsiPhi (ncMU (A.center i)) t p1Std (p1nsiX i p1nsiWq 0))
        (p1nsiW (ncMU (A.center i)) t p1Std (p1nsiX i p1nsiWq 0) (p1emV (ball 0 1) 0)) ∧
      ∀ (π : E2 × E2 × E2) (l : E2), π ∈ (extChartAt p1I3 p1Std).target → l ∈ ball 0 1 →
        p1Mob (p1nsiCf p1Std π) (ncMU (p1nsiPt (A := A) i (p1nsiWq (0 + l)))) ∈
          (extChartAt 𝓘(ℝ, E2) t).source →
        ((π, l, 0) : (E2 × E2 × E2) × E2 × E2) ∈
          p1nsiW (ncMU (A.center i)) t p1Std (p1nsiX i p1nsiWq 0) (p1emV (ball 0 1) 0) := by
  obtain ⟨h1, -, -, -⟩ := p1nsi_wq_hyp
  have hB : IsOpen (p1emV (ball (0 : E2) 1) 0) :=
    isOpen_ball.preimage (continuous_const.add continuous_id)
  have hX := p1nsiX_contDiffOn (A := A) i h1 0
  refine ⟨isOpen_p1nsiW hB hX, contDiffOn_p1nsiPhi hX, fun π l hπ hl hs => ⟨hπ, ?_, ?_⟩⟩
  · change 0 + l ∈ ball (0 : E2) 1
    rwa [zero_add]
  · change p1Mob (p1nsiCf p1Std π) (s2Ex (ncMU (A.center i)) (p1nsiX i p1nsiWq 0 l, 0)) ∈ _
    rw [s2Ex_zero]
    exact hs

end Witness

end GWMemoir
