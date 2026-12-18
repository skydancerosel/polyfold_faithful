import GWMemoir.P1TSmInv6

/-!
# The inverse chart map `Ψ_sm → T`: the point of the overlap

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74),
for the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1` (`β = stdCutoff`).

A point `(a, v)` of the set `O` of the ghost-bubble chart of `twoSpheres` with `v ∈ E_c`,
`|a| < ntSpA1 C`, `|a| < ρ`, together with `κ ∈ Λ₀`, gives the point
`(κ - κ₀, a, v)` of the cut set `O_T ∩ {|a| < ρ}` of `T` (**`p1tv_mem_O`**, from `p1nb_mem_ntO`).

**`p1tv_mem_V`**: if `v = Far(v_F) + v_N` (`p1neVec`) glues to a continuous `T'`
(the hypotheses of `p1ne_gl_vec`) with `T'(Θ_T(a, κ) y) = M_c⁻¹ M_p ex_id(ξ)(y)` for a point
`z = (p, ξ)` of the smooth chart, then the point `q = (κ - κ₀, a, v)` of `T` lies in the overlap
with `τ(q) = z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Pt

variable (C : NTChart sphTree2 ntCentre2) (hβ : IsCutoff stdCutoff) {Λ₀ : Set ℂ} {κ₀ : ℂ}
  {r ρ : ℝ}

/-- **The point `(κ - κ₀, a, v)` of the cut set of `T`** from a point `(a, v)` of `O` of
`twoSpheres` with `v ∈ E_c`. -/
theorem p1tv_mem_O {κ : ℂ} (hκΛ : κ ∈ Λ₀)
    {y : ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)))
      0}
    (hy : y ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r)
    (haS : ‖y.1‖ < ntSpA1 C) (haρ : ‖y.1‖ < ρ) (hE : y.2.1 ∈ ntEu C) :
    (((κ - κ₀, fun _ => y.1), (⟨y.2.1, hE⟩ : (ntEuSc C) 0)) :
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) ∈ p1t1O C hβ Λ₀ κ₀ r ρ := by
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  have hA := ((mem_p1NO _ _ _ _ _ _ _ _ hβ).1 hy).1
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, p1nb_mem_ntO C hβ hy haS hE, ?_⟩, ?_⟩
  · change κ₀ + (κ - κ₀) ∈ Λ₀
    rwa [add_sub_cancel]
  · change ‖(fun _ : Fin sphTree2.k => y.1)‖ < _
    rwa [pi_norm_const]
  · change ‖(fun _ : Fin sphTree2.k => y.1)‖ < ρ
    rwa [pi_norm_const]

end Pt

section Pair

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
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

variable {Bs : SectionAtlas (E := E2) sphere3 ncMU} {δs' : ℕ → ℝ} {h0s' : 0 ≤ δs' 0}
  {hmonos' : StrictMono δs'} {a κ : ℂ} {Tg : S2 → S2}
  {vF : (blocks Bs δs' h0s' hmonos') 0}
  {vN : (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) 0}

/-- **The point `q = (κ - κ₀, a, v)` of `T` lies in the overlap, with `τ(q) = z`**, for `T'` as
in `p1ne_gl_vec` with `T'(Θ_T(a, κ) y) = M_c⁻¹ M_p ex_id(ξ)(y)`, `z = (p, ξ)`. -/
theorem p1tv_mem_V (ha : a ∈ t4kΛ) (hTc : Continuous Tg) (hmar : ∀ y, Tg y ∈ p1NLocImg y)
    (hvF : IsRep (A := Bs) (p1neFarT Tg) vF)
    (hNk : P1neNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono a Tg vN)
    (hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono Bs δs' h0s' hmonos' vF vN ∈
      p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono)
    (hEc : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono Bs δs' h0s' hmonos' vF vN ∈ ntEu C)
    (hz : (((κ - κ₀, fun _ => a), (⟨_, hEc⟩ : (ntEuSc C) 0)) :
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) ∈ p1t1O C hβ Λ₀ κ₀ r ρ)
    (z : (Φs).O)
    (hTz : ∀ y, Tg (p1tsTh l a κ y) = p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
      (p1ssXi hAs δs h0s hmonos z).1) y))) :
    (ULift.up ⟨_, hz⟩ : (ΦT).O) ∈ p1nstV ΦT Φs ∧
      p1nstTau ΦT Φs (ULift.up ⟨_, hz⟩ : (ΦT).O) = z := by
  set q : (ΦT).O := ULift.up ⟨_, hz⟩ with hq
  have ha0 : (p1tstX q).1.1 ≠ 0 := ha.1
  refine (p1tst_tau_iff_gl hr' hrR' h₂ q ha0 z).2 fun y => ?_
  rw [p1tst_theta_eq]
  have hK : p1tstK q = κ := add_sub_cancel κ₀ κ
  have hA : (p1tstX q).1.1 = a := rfl
  have e : (p1tstX q).1.2 = p1neEu (p1nb_dense C) hv := Subtype.ext rfl
  rw [hK, ← hTz y]
  change p1NGl stdCutoff (p1tstX q).1.1 (p1NPre p1NLoc (p1NEta (p1nb_isStdNeck C) C.δ C.h0
    C.hmono (p1nb_dense C) (p1tstX q).1.2)) _ = _
  rw [hA, e]
  exact p1ne_gl_vec h1 ha hTc hmar hvF hNk hv _

end Pair

end GWMemoir
