import GWMemoir.P1TSmTo2
import GWMemoir.P1NSmInv10
import GWMemoir.P1CrSepNT
import GWMemoir.P1CptFam

/-!
# The charts at `D₁₂₃` and the smooth chart: the Möbius map, the gluing identity, the two halves

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56),
Theorem 3.13 and Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked
points and `Q = ℙ¹ = S²`, for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

Over `a ≠ 0` the object of `T` at `q = (λ, a, η)`, read on `sphere3` through `M_{W_T(a, κ)}`
(`κ = κ₀ + λ`), is `y ↦ M_c(G(Θ_T y))`, `G = ⊕_a exp_{u₀}(η)` the glued map, with
  `Θ_T = M_{c(a)}⁻¹ ∘ M_{W_T(a, κ)}`.
This is the Möbius map with `eᵢ ↦ χ⁻¹(gᵢ)`, `g = (c/λ, 0, c/(λκ))`, `c = c(a)`
(**`p1tst_theta`**, `p1tstV_eq`): it depends on `(a, κ)` through `c(a)` and `κ` only, and the
three points lie in the ghost region `|χ| ≤ |c| e^{2π}` of the glued sphere.

* `p1tstV`: the triple `Θ_T(eᵢ)` as a point of `Conf₃`; **`p1tst_theta`**:
  `M_{c(a)}⁻¹ ∘ M_{W_T} = M_{p1tstV}`; **`p1tstV_eq`**: `Θ_T(eᵢ) = χ⁻¹(gᵢ)`;
* `p1tstU_W`: `u_x ∘ M_{W_T} = M_c ∘ G ∘ Θ_T`;
* **`p1tst_tau_iff_gl`**: `q ∈ V` and `τ(q) = z = (p, ξ)` iff
  `G(Θ_T y) = M_c⁻¹(M_p(ex_id(ξ)(y)))` for every `y` (the gluing identity);
* `P1TSmFwdLoc`, `P1TSmInvLoc`: the forward and the inverse local forms of `τ`
  (`P1nstFwdLoc`, `P1nstInvLoc` for the pair); **`p1tst_scLoc_of_fwd_inv`**: with the overlap
  open they give `P1TSmScLoc`, hence the local transition property in both orders
  (**`p1tst_localTrans_of_fwd_inv`**);
* witnesses: `p1tst_fwdLoc_self`, `p1tst_invLoc_self` (the chart `T` with itself), and
  `p1tst_witness` (the hypotheses of `p1tst_localTrans_of_fwd_inv` other than the two local
  forms and the openness, at the chart of `p1t1_exists_chart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The Möbius map `Θ_T` -/

section Theta

variable {a l κ : ℂ}

lemma p1tst_mobInv_injective {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    Injective (nodeSa_mobInv c) := fun x y e => by
  rw [← nodeSa_mob_mobInv hc1 hcI x, ← nodeSa_mob_mobInv hc1 hcI y, e]

lemma p1tst_V_ne (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) {i j : Fin 3} (hij : i ≠ j) :
    nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked i) ≠
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked j) :=
  fun e => p1tst_lab_ne ha0 ha h hij
    (p1tst_mobInv_injective (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) e)

/-- **The triple `Θ_T(eᵢ) = M_{c(a)}⁻¹(W_T(a, κ)ᵢ)`** as a point of `Conf₃`. -/
def p1tstV (a l κ : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) : p1Conf3 :=
  ⟨(nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked 0),
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked 1),
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked 2)),
    p1tst_V_ne ha0 ha h (by decide), p1tst_V_ne ha0 ha h (by decide),
    p1tst_V_ne ha0 ha h (by decide)⟩

lemma p1Pt_p1tstV (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (i : Fin 3) :
    p1Pt (p1tstV a l κ ha0 ha h) i =
      nodeSa_mobInv (nodeSa_c a) ((p1TripDomSaF a l κ ha0 ha h).marked i) := by
  fin_cases i <;> rfl

/-- **`Θ_T(eᵢ) = χ⁻¹(gᵢ)`**, `g = (c/λ, 0, c/(λκ))`, `c = c(a)`. -/
theorem p1tstV_eq (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (i : Fin 3) :
    p1Pt (p1tstV a l κ ha0 ha h) i = nodeU_chart.symm (p1crsGPos (nodeSa_c a) l κ i) := by
  rw [p1Pt_p1tstV, p1crs_tripF_marked ha0 ha h,
    nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)]

/-- The inverse of `M_c` as a holomorphic automorphism is `nodeSa_mobInv c`. -/
lemma p1tst_mcAut_ψ {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    (p1cfMcAut hc1 hcI).ψ y = nodeSa_mobInv c y := by
  have e := (p1cfMcAut hc1 hcI).right y
  rw [p1cfMcAut_φ] at e
  conv_rhs => rw [← e]
  exact (nodeSa_mobInv_mob hc1 hcI _).symm

/-- **`Θ_T = M_{c(a)}⁻¹ ∘ M_{W_T(a, κ)}` is the Möbius map `M_{p1tstV}`.** -/
theorem p1tst_theta (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (y : S2) :
    nodeSa_mobInv (nodeSa_c a) (p1Mob (p1tstW a l κ ha0 ha h) y) =
      p1Mob (p1tstV a l κ ha0 ha h) y := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  have hu := p1Mob_unique (p1tstV a l κ ha0 ha h)
    (p1MAutComp (p1MobAut (p1tstW a l κ ha0 ha h)) (p1cfMcAut hc1 hcI).symm) fun i => by
      change (p1cfMcAut hc1 hcI).ψ (p1Mob (p1tstW a l κ ha0 ha h) (pt i)) = _
      rw [p1tst_mcAut_ψ, p1Mob_eval, p1Pt_p1tstW, p1Pt_p1tstV]
  have e := congrFun hu y
  change (p1cfMcAut hc1 hcI).ψ (p1Mob (p1tstW a l κ ha0 ha h) y) = _ at e
  rw [p1tst_mcAut_ψ] at e
  exact e

end Theta

/-! ## 2. The gluing identity -/

section Pair

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {β : ℝ → ℝ} {hβ : IsCutoff β}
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

/-- The glued map `G = ⊕_a exp_{u₀}(η)` of a point of `T`. -/
abbrev p1tstGl (q : (ΦT).O) : S2 → S2 :=
  p1NGl β (p1tstX q).1.1 (p1NPre p1NLoc
    (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1tstX q).1.2))

/-- **The map of the object of `T` at `M_{W_T} y` is `M_c(G(Θ_T y))`.** -/
lemma p1tstU_W (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) (y : S2) :
    p1nstU c β (p1tstX q) (p1Mob (p1tstWx (p1tstK_lam q) (p1tstX q) ha0) y) =
      p1Mob c (p1tstGl q (p1Mob (p1tstV (p1tstX q).1.1 l (p1tstK q) ha0 (p1to_half _)
        (p1tstK_lam q)) y)) := by
  rw [← p1tst_theta]
  rfl

/-- **The chart map through the gluing identity**: for `q = (λ, a, η)` with `a ≠ 0` and
`z = (p, ξ)`, `q` lies in the overlap with `τ(q) = z` iff
`G(Θ_T y) = M_c⁻¹(M_p(ex_id(ξ)(y)))` for every `y`, `G = ⊕_a exp_{u₀}(η)`,
`Θ_T = M_{p1tstV}`. -/
theorem p1tst_tau_iff_gl (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) (z : (Φs).O) :
    (q ∈ p1nstV ΦT Φs ∧ p1nstTau ΦT Φs q = z) ↔
      ∀ y : S2, p1tstGl q (p1Mob (p1tstV (p1tstX q).1.1 l (p1tstK q) ha0 (p1to_half _)
        (p1tstK_lam q)) y) =
          p1MobInv c (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
            (p1ssXi hAs δs h0s hmonos z).1) y)) := by
  constructor
  · rintro ⟨hq, rfl⟩ y
    obtain ⟨ha0', -, hex⟩ := p1tst_tau_spec hr' hrR' h₂ hq
    rw [hex, p1tstNorm, p1Mob_p1MobInv, p1tstU_W q ha0', p1MobInv_p1Mob]
  · intro hgl
    have hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z).1) y =
        p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 z.1 y := by
      intro y
      rw [p1tstNorm, p1tstU_W q ha0, hgl, p1Mob_p1MobInv, p1MobInv_p1Mob]
    have hξ := p1SmB_lt hAs δs h0s hmonos hrR' z.2.down
    obtain ⟨f⟩ := p1tst_iso_of_norm (p1tstK_lam q) hR (p1tstX q) ha0 z.1
      (p1ssXi hAs δs h0s hmonos z) hξ hex
    have hf : StableMap.Iso ((ΦT).obj q).1 ((Φs).obj z).1 := f
    exact ⟨⟨z, ⟨hf⟩⟩, (p1tst_tau_eq hr' hrR' h₂ hf).symm⟩

/-! ## 3. The two halves of the local form -/

variable (C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT) in
/-- **The forward local form of `τ : T → Ψ_sm`**: near every point of the overlap, `τ` agrees on
the overlap with a map sc-smooth on a neighbourhood. -/
def P1TSmFwdLoc : Prop := P1nstFwdLoc ΦT Φs

variable (C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT) in
/-- **The inverse local form of `τ : T → Ψ_sm`** (Theorem 2.55 read backwards): near every
`τ(q₀)`, a map sc-smooth on a neighbourhood with values in the overlap, which `τ` inverts from
the left; by `p1tst_tau_iff_gl` it is the solution `(λ, a, η)` of the gluing identity as an
sc-smooth function of `(p, ξ)`. -/
def P1TSmInvLoc : Prop := P1nstInvLoc ΦT Φs

/-- **`P1TSmScLoc` from the two halves**, when the overlap is open. -/
theorem p1tst_scLoc_of_fwd_inv (hV : IsOpen (p1nstV ΦT Φs))
    (hF : P1TSmFwdLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut))
    (hI : P1TSmInvLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    P1TSmScLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut) :=
  p1nst_scLoc_of_fwd_inv hV hF hI

/-- **The local transition property of `(T, Ψ_sm)` and of `(Ψ_sm, T)`**, and the chart map,
from the openness of the overlap and the two halves. -/
theorem p1tst_localTrans_of_fwd_inv (hV : IsOpen (p1nstV ΦT Φs))
    (hF : P1TSmFwdLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut))
    (hI : P1TSmInvLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    (∃ g, T4gChartTo ΦT Φs (p1nstV ΦT Φs) (p1nstTau ΦT Φs) g) ∧
      T4gLocalTrans Ob haut ΦT Φs ∧ T4gLocalTrans Ob haut Φs ΦT :=
  have H := p1tst_scLoc_of_fwd_inv hr' hrR' h₂ hV hF hI
  ⟨p1tst_chartTo hr' hrR' h₂ H, p1tst_localTrans hr' hrR' h₂ H,
    p1tst_localTrans_inv hr' hrR' h₂ H⟩

end Pair

/-! ## 4. Witnesses -/

section Witness

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)

/-- **The two local forms and the openness are satisfiable**: for the chart `T` at `D₁₂₃` with
itself the overlap is everything and both local forms hold (`p1nst_scLoc_of_fwd_inv_witness`). -/
theorem p1tst_fwd_inv_self :
    IsOpen (p1nstV ΦT ΦT) ∧ P1nstFwdLoc ΦT ΦT ∧ P1nstInvLoc ΦT ΦT :=
  p1nst_scLoc_of_fwd_inv_witness

/-- **Witness for the form of `P1TSmInvLoc`** (`P1nstInvLoc`): the chart `T` with itself. -/
theorem p1tst_invLoc_self : P1nstInvLoc ΦT ΦT := p1nst_invLoc_self

/-- **Witness for the form of `P1TSmFwdLoc`** (`P1nstFwdLoc`): the chart `T` with itself. -/
theorem p1tst_fwdLoc_self : P1nstFwdLoc ΦT ΦT := p1nst_fwdLoc_self

end Witness

end GWMemoir
