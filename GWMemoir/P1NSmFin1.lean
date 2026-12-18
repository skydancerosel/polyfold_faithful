import GWMemoir.P1NSmInv25

/-!
# The transition between a ghost-bubble chart and the smooth chart of `Z̄_{0,3}(ℙ¹, [ℙ¹])`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 3.13 (p. 70), for the pair of the one-node chart `N_s` at a centre of `D_{ij}` and the
smooth chart `Ψ_sm` (`GWMemoir.P1NSmTo2`), `β = stdCutoff`.

* **`p1nst_scLoc`**: `P1NSmScLoc`, from the openness of the overlap (`isOpen_p1nstV`), the forward
  half (`p1nst_fwd_local`) and the local inverse (`p1nst_invLoc`);
* **`p1nst_localTrans'`**, **`p1nst_localTrans_inv'`**: the local transition properties of
  `(N_s, Ψ_sm)` and `(Ψ_sm, N_s)`;
* **`p1nst_localTrans_min`**, **`p1nst_localTrans_inv_min`**: the same for the radius
  `r' = min(p1SmRad, p1nsiRad)`, with only the open-cores condition on the atlas of `sphere3`,
  which holds for some atlas (`exists_atlas_openCores`); `p1nst_min_witness` collects the
  witnesses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Fin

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

section Rad

variable {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

/-- **`P1NSmScLoc`**: the chart map `τ : N_s → Ψ_sm` is a local sc-diffeomorphism near every
point of the overlap, for `r' ≤ p1nsiRad` and an atlas of `sphere3` with open cores. -/
theorem p1nst_scLoc (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    P1NSmScLoc s h hS h1 hN hr' hrR' h₂ (haut := haut) :=
  p1nst_scLoc_of_fwd_inv (isOpen_p1nstV s h hS h1 hN hr' hrR' h₂)
    (fun _ hq₀ => p1nst_fwd_local s h hS h1 hN hr' hrR' h₂ hq₀)
    (p1nst_invLoc s h hS h1 hN hr' hrR' h₂ hrad hcov)

/-- **The local transition property of `(N_s, Ψ_sm)`** (Theorem 3.13 for the pair). -/
theorem p1nst_localTrans' (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut (p1nstN s h hS h1 hN (haut := haut))
      (p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)) :=
  p1nst_localTrans s h hS h1 hN hr' hrR' h₂ (p1nst_scLoc s h hS h1 hN hr' hrR' h₂ hrad hcov)

/-- **The local transition property of `(Ψ_sm, N_s)`.** -/
theorem p1nst_localTrans_inv' (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut (p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut))
      (p1nstN s h hS h1 hN (haut := haut)) :=
  p1nst_localTrans_inv s h hS h1 hN hr' hrR' h₂ (p1nst_scLoc s h hS h1 hN hr' hrR' h₂ hrad hcov)

end Rad

section Min

/-- The radius `r' = min(p1SmRad, p1nsiRad)`. -/
abbrev p1nstRad (hAs : DiscsInCharts As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) : ℝ :=
  min (p1SmRad hAs δs h0s hmonos) (p1nsiRad hAs δs h0s hmonos)

variable (h₂ : p1SmOb hAs δs h0s hmonos (min_le_left (p1SmRad hAs δs h0s hmonos)
    (p1nsiRad hAs δs h0s hmonos)) (δ 0) ⊆ ⋃ i, Ob i)

/-- **The local transition property of `(N_s, Ψ_sm)` at `r' = min(p1SmRad, p1nsiRad)`**, for an
atlas of `sphere3` with open cores. -/
theorem p1nst_localTrans_min (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut (p1nstN s h hS h1 hN (haut := haut))
      (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut)) :=
  p1nst_localTrans' s h hS h1 hN (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
    (min_le_left _ _) h₂ (min_le_right _ _) hcov

/-- **The local transition property of `(Ψ_sm, N_s)` at `r' = min(p1SmRad, p1nsiRad)`.** -/
theorem p1nst_localTrans_inv_min (hcov : P1OpenCores As) :
    T4gLocalTrans Ob haut
      (p1ssLift (δ := δs) (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
        (min_le_left _ _) h₂ (haut := haut))
      (p1nstN s h hS h1 hN (haut := haut)) :=
  p1nst_localTrans_inv' s h hS h1 hN (p1nst_aOf_hyp_witness hAs δs h0s hmonos).1
    (min_le_left _ _) h₂ (min_le_right _ _) hcov

end Min

end Fin

/-- **The hypotheses of `p1nst_localTrans_min` on the atlas of `sphere3` are satisfiable**: an
atlas with discs in charts and open cores exists, and `r' = min(p1SmRad, p1nsiRad)` is positive
with `r' ≤ p1SmRad`, `r' ≤ p1nsiRad`. -/
theorem p1nst_min_witness (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) :
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (hAs : DiscsInCharts As), P1OpenCores As ∧
      0 < p1nstRad hAs δs h0s hmonos ∧ p1nstRad hAs δs h0s hmonos ≤ p1SmRad hAs δs h0s hmonos ∧
        p1nstRad hAs δs h0s hmonos ≤ p1nsiRad hAs δs h0s hmonos := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  exact ⟨As, hAs, hcov, p1nst_aOf_hyp_witness hAs δs h0s hmonos⟩

end GWMemoir
