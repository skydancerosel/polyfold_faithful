import GWMemoir.P1NSmInv17

/-!
# The inverse chart map `Ψ_sm → N_s`: the point of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74),
for the inverse of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

For `0 < |a| < a₁`, a continuous `T : S² → S²` with `1 + ⟪c(y), T(y)⟫ ≠ 0` and `T(e₁) = e₁`,
blocks `v_F` representing the far field of `T` (in an atlas of `sphere3`) and blocks `v_N` of
`p1NAtlas` representing `θ Γ_{e₂ → ·} ζ ⊔ ζ`, `ζ = t4mEta a Z` (`Z` the neck field of `T`),
satisfying the core condition, with `ζ` continuous and matching and `nodeSec_G a ζ = Z` (the
output of the neck family `p1nse_exists_neckFam`), the vector `v = Far(v_F) + v_N` (`p1neVec`):

* lies in `E_{u₀}` (`p1ne_mem_Eu`), with `η_v = p1neSec T ζ` (`p1ne_eta_eq`);
* is fixed by the splicing projection `π_a` (`p1ne_proj`);
* glues to `T`: `⊕_a exp_{u₀}(η_v) = T` (`p1ne_gl_vec`).

**`p1ne_mem_V`**: if moreover `|v| < r` and `T(Θ_a y) = M_c⁻¹ M_p ex_id(ξ)(y)` for a point
`z = (p, ξ)` of the smooth chart, then `q = (a, v)` is a point of `N_s` in the overlap with
`τ(q) = z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The vector of `E_{u₀}` -/

section Vec

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1)
  (Bs : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The vector of the inverse**: `Far(v_F) + v_N`. -/
def p1neVec (vF : (blocks Bs δs h0s hmonos) 0) (vN : (blocks (p1NAtlas A hA) δ h0 hmono) 0) :
    (blocks A δ h0 hmono) 0 :=
  p1nseFar hA δ h0 hmono Bs δs h0s hmonos 0 vF + vN

/-- The hypotheses on `v_N`: the output of the neck family at `a` for the neck field of `T`. -/
structure P1neNeck (a : ℂ) (T : S2 → S2) (vN : (blocks (p1NAtlas A hA) δ h0 hmono) 0) : Prop where
  rep : IsRep (A := p1NAtlas A hA)
    (p1nseZinv p1neTh (t4mEta stdCutoff a (p1neZtT a T))) vN
  core : SaK A δ h0 hmono isCutoff_stdCutoff a vN
  cont : Continuous (t4mEta stdCutoff a (p1neZtT a T))
  mtch : IsMatchingSection twoSpheres (t4mEta stdCutoff a (p1neZtT a T))
  glue : nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1neZtT a T)) = p1neZtT a T

/-- **`P1neNeck` is the conclusion of the neck family** `p1nse_exists_neckFam` at `a`, for `v`
representing the (continuous, `continuous_p1neZtT`) neck field `Z`; the hypotheses of that family
are satisfiable (`p1nse_neckFam_witness`). -/
lemma p1neNeck_of_fam {a : ℂ} {T : S2 → S2} {vN : (blocks (p1NAtlas A hA) δ h0 hmono) 0}
    (h : IsRep (A := p1NAtlas A hA) (p1nseZinv p1neTh (t4mEta stdCutoff a (p1neZtT a T))) vN ∧
      SaK A δ h0 hmono isCutoff_stdCutoff a vN ∧
      Continuous (t4mEta stdCutoff a (p1neZtT a T)) ∧
      IsMatchingSection twoSpheres (t4mEta stdCutoff a (p1neZtT a T)) ∧
      nodeSec_G stdCutoff a (t4mEta stdCutoff a (p1neZtT a T)) = p1neZtT a T) :
    P1neNeck hA δ h0 hmono a T vN :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

variable {hA δ h0 hmono hD hG hσ Bs δs h0s hmonos} {a : ℂ} {T : S2 → S2}
  {vF : (blocks Bs δs h0s hmonos) 0} {vN : (blocks (p1NAtlas A hA) δ h0 hmono) 0}

include h1 in
lemma p1ne_vec_isRep (hvF : IsRep (A := Bs) (p1neFarT T) vF) (hN : P1neNeck hA δ h0 hmono a T vN) :
    IsRep (A := p1NAtlas A hA) (p1neSec T (t4mEta stdCutoff a (p1neZtT a T)))
      (p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN) :=
  (p1nse_far_isRep hA δ h0 hmono Bs δs h0s hmonos h1
    (fun _ hy => p1neFarT_eq_zero (by linarith)) hvF).add hN.rep

include h1 in
/-- **`v` lies in `E_{u₀}`.** -/
theorem p1ne_mem_Eu (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y) (hT1 : T (pt 1) = pt 1)
    (hvF : IsRep (A := Bs) (p1neFarT T) vF) (hN : P1neNeck hA δ h0 hmono a T vN) :
    p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN ∈ p1NEu hA δ h0 hmono :=
  (mem_p1NEu_iff hA δ h0 hmono).2 ⟨_, isContSection_p1neSec hT hmar hN.cont,
    p1neSec_matching hN.mtch, p1ne_vec_isRep h1 hvF hN, p1neSec_pt1 _ hT1⟩

variable (hD) in
/-- `v` as a point of the sc-subspace `E_{u₀}`. -/
def p1neEu (hv : p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN ∈ p1NEu hA δ h0 hmono) :
    (p1NEuSc hA δ h0 hmono hD) 0 :=
  ⟨p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN, hv⟩

include h1 in
/-- **`η_v = p1neSec T ζ`.** -/
theorem p1ne_eta_eq (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hvF : IsRep (A := Bs) (p1neFarT T) vF) (hN : P1neNeck hA δ h0 hmono a T vN)
    (hv : p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN ∈ p1NEu hA δ h0 hmono) :
    p1NEta hA δ h0 hmono hD (p1neEu hD hv) = p1neSec T (t4mEta stdCutoff a (p1neZtT a T)) :=
  p1NEta_eq hA δ h0 hmono hD (isContSection_p1neSec hT hmar hN.cont) (p1ne_vec_isRep h1 hvF hN)

variable (hG hσ) in
/-- **`v` is fixed by the splicing projection `π_a`**, for `0 < |a| < a₁`. -/
theorem p1ne_proj (ha : a ≠ 0) (haA : ‖a‖ < saA1 hG) (hN : P1neNeck hA δ h0 hmono a T vN)
    (hv : p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN ∈ p1NEu hA δ h0 hmono) :
    p1NProj hA δ h0 hmono hD hG hσ isCutoff_stdCutoff a (p1neEu hD hv) = p1neEu hD hv := by
  refine p1nse_proj_of_saK hA δ h0 hmono hD hG hσ isCutoff_stdCutoff ha haA _
    (p1nse_saK_congr (v := vN) ?_ hN.core)
  have e := p1nseFar_snd hA δ h0 hmono Bs δs h0s hmonos vF
  change vN.2 = (p1nseFar hA δ h0 hmono Bs δs h0s hmonos 0 vF).2 + vN.2
  rw [e, zero_add]

include h1 in
/-- **`v` glues to `T`**: `⊕_a exp_{u₀}(η_v) = T`. -/
theorem p1ne_gl_vec (ha : a ∈ t4kΛ) (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hvF : IsRep (A := Bs) (p1neFarT T) vF) (hN : P1neNeck hA δ h0 hmono a T vN)
    (hv : p1neVec hA δ h0 hmono Bs δs h0s hmonos vF vN ∈ p1NEu hA δ h0 hmono) (y : S2) :
    p1NGl stdCutoff a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (p1neEu hD hv))) y = T y := by
  rw [p1ne_eta_eq h1 hT hmar hvF hN hv]
  exact p1ne_gl ha hmar hN.glue y

end Vec

/-! ## 2. The point of the overlap -/

section Pair

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

variable {Bs : SectionAtlas (E := E2) sphere3 ncMU} {δs' : ℕ → ℝ} {h0s' : 0 ≤ δs' 0}
  {hmonos' : StrictMono δs'} {a : ℂ} {T : S2 → S2}
  {vF : (blocks Bs δs' h0s' hmonos') 0} {vN : (blocks (p1NAtlas A hA) δ h0 hmono) 0}

/-- **The point `q = (a, v)` of `N_s`**, for `0 < |a| < a₁`, `v ∈ E_{u₀}` fixed by `π_a` with
`|v| < r`. -/
def p1neQ (ha : ‖a‖ < saA1 hG)
    (hv : p1neVec hA δ h0 hmono Bs δs' h0s' hmonos' vF vN ∈ p1NEu hA δ h0 hmono)
    (hπ : p1NProj hA δ h0 hmono hD hG hσ hβ a (p1neEu hD hv) = p1neEu hD hv)
    (hr : ‖p1neEu hD hv‖ < r) : (ΦN).O :=
  ⟨⟨(a, p1neEu hD hv), (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨ha, hπ, hr⟩⟩⟩

/-- **`q = (a, v)` lies in the overlap, with `τ(q) = z`**, for `T` as in `p1ne_gl_vec` with
`T(Θ_a y) = M_c⁻¹ M_p ex_id(ξ)(y)`, `z = (p, ξ)`. -/
theorem p1ne_mem_V (ha : a ∈ t4kΛ) (haA : ‖a‖ < saA1 hG) (hT : Continuous T)
    (hmar : ∀ y, T y ∈ p1NLocImg y) (hvF : IsRep (A := Bs) (p1neFarT T) vF)
    (hNk : P1neNeck hA δ h0 hmono a T vN)
    (hv : p1neVec hA δ h0 hmono Bs δs' h0s' hmonos' vF vN ∈ p1NEu hA δ h0 hmono)
    (hπ : p1NProj hA δ h0 hmono hD hG hσ hβ a (p1neEu hD hv) = p1neEu hD hv)
    (hr : ‖p1neEu hD hv‖ < r) (z : (Φs).O)
    (hTz : ∀ y, T (p1nsTh s a y) = p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
      (p1ssXi hAs δs h0s hmonos z).1) y))) :
    p1neQ s h hS h1 hN haA hv hπ hr ∈ p1nstV (ΦN) (Φs) ∧
      p1nstTau (ΦN) (Φs) (p1neQ s h hS h1 hN haA hv hπ hr) = z := by
  refine (p1nst_tau_iff_gl s h hS h1 hN hr' hrR' h₂ _ ha z).2 fun y => ?_
  rw [← hTz]
  exact p1ne_gl_vec h1 ha hT hmar hvF hNk hv _

end Pair

end GWMemoir
