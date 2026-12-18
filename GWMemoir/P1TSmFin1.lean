import GWMemoir.P1TSmInv10

/-!
# The transition between the chart at `D₁₂₃` and the smooth chart of `Z̄_{0,3}(ℙ¹, [ℙ¹])`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12,
Theorem 3.13 (p. 70) and Lemma 3.17 (pp. 72–74), for the pair of the chart `T` at the centre of
`D₁₂₃` (`GWMemoir.P1TSmTo1`) and the smooth chart `Ψ_sm`, `β = stdCutoff`.

* **`p1tst_localTrans'`**: the chart map `τ : T → Ψ_sm` and the local transition properties of
  `(T, Ψ_sm)` and `(Ψ_sm, T)`, from `p1tst_localTrans_of_inv` and the local inverse
  `p1tst_invLoc`, for `E_c` the sections vanishing at `inl e₀` (`P1TripEc`), `r' ≤ p1nsiRad`
  and an atlas of `sphere3` with open cores;
* **`p1tst_localTrans_min`**, **`p1tst_localTrans_inv_min`**: the local transition properties at
  the radius `r' = min(p1SmRad, p1nsiRad)`;
* **`p1tst_min_witness`**: the hypotheses `P1TripEc C` (with the other data of the chart at
  `D₁₂₃`) and the open cores of the atlas of `sphere3` hold for some choices.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Fin

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)

section Rad

variable {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The chart map `T → Ψ_sm` and the local transition properties of `(T, Ψ_sm)` and
`(Ψ_sm, T)`**, for `E_c` the sections vanishing at `inl e₀`, `r' ≤ p1nsiRad` and an atlas of
`sphere3` with open cores. -/
theorem p1tst_localTrans' (hEc : P1TripEc C) (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos)
    (hcov : P1OpenCores As) :
    (∃ g, T4gChartTo ΦT Φs (p1nstV ΦT Φs) (p1nstTau ΦT Φs) g) ∧
      T4gLocalTrans Ob haut ΦT Φs ∧ T4gLocalTrans Ob haut Φs ΦT :=
  p1tst_localTrans_of_inv hr' hrR' h₂ (p1tst_invLoc hr' hrR' h₂ hEc hrad hcov)

end Rad

section Min

variable (h₂ : p1SmOb hAs δs h0s hmonos (min_le_left (p1SmRad hAs δs h0s hmonos)
    (p1nsiRad hAs δs h0s hmonos)) (C.δ 0) ⊆ ⋃ i, Ob i)

/-- **The local transition property of `(T, Ψ_sm)` at `r' = min(p1SmRad, p1nsiRad)`**, for `E_c`
the sections vanishing at `inl e₀` and an atlas of `sphere3` with open cores. -/
theorem p1tst_localTrans_min (hEc : P1TripEc C) (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut ΦT
      (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)) :=
  (p1tst_localTrans' (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1 (min_le_left _ _) h₂ hEc
    (min_le_right _ _) hcov).2.1

/-- **The local transition property of `(Ψ_sm, T)` at `r' = min(p1SmRad, p1nsiRad)`.** -/
theorem p1tst_localTrans_inv_min (hEc : P1TripEc C) (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut
      (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)) ΦT :=
  (p1tst_localTrans' (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1 (min_le_left _ _) h₂ hEc
    (min_le_right _ _) hcov).2.2

end Min

end Fin

/-- **The hypotheses of `p1tst_localTrans_min` are satisfiable**: a chart `C` at `D₁₂₃` with
`E_c ⊆ E_{u₀}`, `s₀ = 1`, the sections of `E_c` vanishing at `inl e₀` (`P1TripObjE0`) and
exactly those (`P1TripEc`), radii `r` for every `c`; and, for every `δs`, an atlas of `sphere3`
with discs in charts and open cores, with `0 < min(p1SmRad, p1nsiRad)`. -/
theorem p1tst_min_witness :
    (∃ (C : NTChart sphTree2 ntCentre2) (_ : P1NBLe C) (_ : ∀ j, (ntA2 C).s0 j = 1)
      (_ : P1TripObjE0 C), P1TripEc C ∧
      ∀ (c : p1Conf3), ∃ r, 0 < r ∧
        P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r ∧
        P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r) ∧
    ∀ (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs),
      ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (hAs : DiscsInCharts As), P1OpenCores As ∧
        0 < p1nstRad hAs δs h0s hmonos ∧ p1nstRad hAs δs h0s hmonos ≤ p1SmRad hAs δs h0s hmonos ∧
          p1nstRad hAs δs h0s hmonos ≤ p1nsiRad hAs δs h0s hmonos :=
  ⟨p1tv_ec_witness, p1nst_min_witness⟩

end GWMemoir
