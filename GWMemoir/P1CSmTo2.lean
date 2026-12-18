import GWMemoir.P1CSmTo1
import GWMemoir.P1NSmInv10

/-!
# The corner charts and the smooth chart: the evaluation, the domain map, the gluing identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56),
Theorem 3.13 and Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked
points and `Q = ℙ¹ = S²`, for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

## The `Conf₃` component

On the overlap the `Conf₃` component of `τ_C` is the evaluation `p1cEv` at the three marked
points (`p1cst_tau_fst`), which is sc-smooth on the whole corner chart (`p1cEv_isScSmooth`,
`GWMemoir.P1CornerEv`): **`p1cst_tau_fst_isScSmooth`**.

## The domain map

Over `a₁, a₂ ≠ 0` the object of `C` at `q = ((a₁, a₂), x)`, read on `sphere3` through
`Θ_C = M_{W_C(a₁, a₂)}`, is `y ↦ M_κ(G(Θ_C y))` with `G = p1cgGl11 (exp(η_x)) β a₁ a₂` the
glued map of type `11` (`p1cstGl`).  The three points of `W_C` are
`χ⁻¹(g(τ l))`, `g = (c₂, -i c₂, 1)`, `c₂ = c(a₂)` (**`p1cstW_eq`**): `Θ_C` depends on the second
gluing parameter only.

* **`p1cst_tau_iff_gl`**: `q ∈ V` and `τ_C(q) = z = (p, ξ)` iff
  `G(Θ_C y) = M_κ⁻¹(M_p(ex_id(ξ)(y)))` for every `y` (the gluing identity);
* `P1CSmFwdLoc`, `P1CSmInvLoc`: the forward and the inverse local forms of `τ_C`
  (`P1nstFwdLoc`, `P1nstInvLoc` for the pair); **`p1cst_scLoc_of_fwd_inv`**: with the overlap
  open they give `P1CSmScLoc`, hence the local transition property in both orders
  (**`p1cst_localTrans_of_fwd_inv`**);
* witnesses: `p1cst_fwd_inv_self`, `p1cst_fwdLoc_self`, `p1cst_invLoc_self` (the corner chart
  with itself), and **`p1cst_witness`**: the chart, radius, family and smooth-chart data of the
  hypotheses of `p1cst_localTrans_of_fwd_inv` exist (`p1corner_exists_chart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The `Conf₃` component of the chart map -/

section Tau

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The `Conf₃` component of `τ_C` is the restriction to the overlap of an sc-smooth map** on
the corner chart into `(S²)³`: the evaluation `p1cEv`. -/
theorem p1cst_tau_fst_isScSmooth :
    ∃ F : (ΦC).O → ULift.{1} (Fin 3 → S2), (ΦC).P.IsScSmoothMap (powMPolyfold E2 S2 3) F ∧
      ∀ q ∈ p1nstV ΦC Φs, F q = ULift.up (p1Pt (p1nstTau ΦC Φs q).1) :=
  ⟨fun z => ULift.up (p1cEv C κ τ z.down.1), p1cEv_isScSmooth C hβ hR.pos κ τ,
    fun _ hq => congrArg ULift.up (p1cst_tau_fst hr' hrR' h₂ hq).symm⟩

end Tau

/-! ## 2. The domain map `Θ_C` -/

section Theta

/-- **The three points of `Θ_C` in the chart `χ`**: `g = (c, -i c, 1)` at the labels
`z_i, z_j, z_k`. -/
def p1cstG (c : ℂ) : Fin 3 → ℂ := ![c, -Complex.I * c, 1]

lemma p1cdV_lab (c₁ c₂ : ℂ) (m : Fin 3) : p1cdV c₁ c₂ (chain3Lab m) = p1cstG c₂ m := by
  fin_cases m <;> rfl

/-- **`W_C(a₁, a₂)ᵢ = χ⁻¹(g(τ i))`**, `g = (c₂, -i c₂, 1)`, `c₂ = c(a₂)`: the domain map
`Θ_C = M_{W_C}` depends on `a₂` only. -/
theorem p1cstW_eq (τ : Equiv.Perm (Fin 3)) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (i : Fin 3) :
    p1Pt (p1cstW τ ha0₁ ha₁ ha0₂ ha₂) i = nodeU_chart.symm (p1cstG (nodeSa_c a₂) (τ i)) := by
  rw [p1Pt_p1cstW, p1cd11F_marked, p1cdV_lab]

/-- **Two values of the first parameter give the same domain map.** -/
theorem p1cstW_indep (τ : Equiv.Perm (Fin 3)) {a₁ a₁' a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
    (ha₁ : ‖a₁‖ < 1 / 2) (ha0₁' : a₁' ≠ 0) (ha₁' : ‖a₁'‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) :
    p1cstW τ ha0₁ ha₁ ha0₂ ha₂ = p1cstW τ ha0₁' ha₁' ha0₂ ha₂ := by
  have h := fun i => (p1cstW_eq τ ha0₁ ha₁ ha0₂ ha₂ i).trans
    (p1cstW_eq τ ha0₁' ha₁' ha0₂ ha₂ i).symm
  exact Subtype.ext (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

end Theta

/-! ## 3. The gluing identity -/

section Pair

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The glued map `G = p1cgGl11 (exp(η_x)) β a₁ a₂`** of a point of the corner chart, before
`M_κ`. -/
abbrev p1cstGl (q : (ΦC).O) : S2 → S2 :=
  p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C (p1cstQ q).1.2)) β (p1cstQ q).1.1.1 (p1cstQ q).1.1.2

/-- **The map of the corner object at `Θ_C y` is `M_κ(G(Θ_C y))`.** -/
lemma p1cstU_eq (q : (ΦC).O) (y : S2) :
    p1cstU C κ β (p1cstQ q).1 y = p1Mob κ (p1cstGl q y) := rfl

/-- **The chart map through the gluing identity**: for `q = ((a₁, a₂), x)` with `a₁, a₂ ≠ 0` and
`z = (p, ξ)`, `q` lies in the overlap with `τ_C(q) = z` iff
`G(Θ_C y) = M_κ⁻¹(M_p(ex_id(ξ)(y)))` for every `y`, `G = p1cgGl11 (exp(η_x)) β a₁ a₂`,
`Θ_C = M_{W_C(a₁, a₂)}`. -/
theorem p1cst_tau_iff_gl (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0)
    (ha₂ : (p1cstQ q).1.1.2 ≠ 0) (z : (Φs).O) :
    (q ∈ p1nstV ΦC Φs ∧ p1nstTau ΦC Φs q = z) ↔
      ∀ y : S2, p1cstGl q (p1Mob (p1cstWq τ (p1cstQ q) ha₁ ha₂) y) =
        p1MobInv κ (p1Mob z.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
          (p1ssXi hAs δs h0s hmonos z).1) y)) := by
  constructor
  · rintro ⟨hq, rfl⟩ y
    obtain ⟨ha₁', ha₂', -, hex⟩ := p1cst_tau_spec hr' hrR' h₂ hq
    rw [hex, p1cstNorm, p1Mob_p1MobInv, p1cstU_eq, p1MobInv_p1Mob]
  · intro hgl
    have hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z).1) y =
        p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ z.1 y := by
      intro y
      rw [p1cstNorm, p1cstU_eq, hgl, p1Mob_p1MobInv, p1MobInv_p1Mob]
    have hξ := p1SmB_lt hAs δs h0s hmonos hrR' z.2.down
    obtain ⟨f⟩ := p1cst_iso_of_norm hR hβ τ (p1cstQ q) ha₁ ha₂ z.1
      (p1ssXi hAs δs h0s hmonos z) hξ hex
    have hf : StableMap.Iso ((ΦC).obj q).1 ((Φs).obj z).1 := f
    exact ⟨⟨z, ⟨hf⟩⟩, (p1cst_tau_eq hr' hrR' h₂ hf).symm⟩

/-! ## 4. The two halves of the local form -/

variable (C h1 hL hβ hR hD τ hC) in
/-- **The forward local form of `τ_C : C → Ψ_sm`**: near every point of the overlap, `τ_C`
agrees on the overlap with a map sc-smooth on a neighbourhood. -/
def P1CSmFwdLoc : Prop := P1nstFwdLoc ΦC Φs

variable (C h1 hL hβ hR hD τ hC) in
/-- **The inverse local form of `τ_C : C → Ψ_sm`** (Theorem 2.55 read backwards): near every
`τ_C(q₀)`, a map sc-smooth on a neighbourhood with values in the overlap, which `τ_C` inverts
from the left; by `p1cst_tau_iff_gl` it is the solution `((a₁, a₂), x)` of the gluing identity
as an sc-smooth function of `(p, ξ)`. -/
def P1CSmInvLoc : Prop := P1nstInvLoc ΦC Φs

/-- **`P1CSmScLoc` from the two halves**, when the overlap is open. -/
theorem p1cst_scLoc_of_fwd_inv (hV : IsOpen (p1nstV ΦC Φs))
    (hF : P1CSmFwdLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut))
    (hI : P1CSmInvLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    P1CSmScLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut) :=
  p1nst_scLoc_of_fwd_inv hV hF hI

/-- **The local transition property of `(C, Ψ_sm)` and of `(Ψ_sm, C)`**, and the chart map,
from the openness of the overlap and the two halves. -/
theorem p1cst_localTrans_of_fwd_inv (hV : IsOpen (p1nstV ΦC Φs))
    (hF : P1CSmFwdLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut))
    (hI : P1CSmInvLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    (∃ g, T4gChartTo ΦC Φs (p1nstV ΦC Φs) (p1nstTau ΦC Φs) g) ∧
      T4gLocalTrans Ob haut ΦC Φs ∧ T4gLocalTrans Ob haut Φs ΦC :=
  have H := p1cst_scLoc_of_fwd_inv hr' hrR' h₂ hV hF hI
  ⟨p1cst_chartTo hr' hrR' h₂ H, p1cst_localTrans hr' hrR' h₂ H,
    p1cst_localTrans_inv hr' hrR' h₂ H⟩

end Pair

/-! ## 5. Witnesses -/

section Witness

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)

/-- **The two local forms and the openness are satisfiable**: for the corner chart with itself
the overlap is everything and both local forms hold (`p1nst_scLoc_of_fwd_inv_witness`). -/
theorem p1cst_fwd_inv_self :
    IsOpen (p1nstV ΦC ΦC) ∧ P1nstFwdLoc ΦC ΦC ∧ P1nstInvLoc ΦC ΦC :=
  p1nst_scLoc_of_fwd_inv_witness

/-- **Witness for the form of `P1CSmInvLoc`** (`P1nstInvLoc`): the corner chart with itself. -/
theorem p1cst_invLoc_self : P1nstInvLoc ΦC ΦC := p1nst_invLoc_self

/-- **Witness for the form of `P1CSmFwdLoc`** (`P1nstFwdLoc`): the corner chart with itself. -/
theorem p1cst_fwdLoc_self : P1nstFwdLoc ΦC ΦC := p1nst_fwdLoc_self

end Witness

/-- **The data of the pair `(C, Ψ_sm)` exist**: the chain chart of `p1corner_exists_chart`
(`s₀ = 1`, `C.L = p1NLoc`), for every `κ`, cut-off `β` and labelling `τ` a radius `r` with
`P1coRad C κ r` and `P1csgRad C r`, and for every smooth-chart datum with radius `r' > 0` the
family `p1cstOb` of the two charts, with `haut`, containing both, on which the corner chart
has the centre object `p1CCentreF τ C κ`. -/
theorem p1cst_witness :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc),
      ∀ (κ : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ (r : ℝ) (hR : P1coRad C κ r)
        (hD : P1csgRad C r), ∀ (τ : Equiv.Perm (Fin 3))
        {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
        {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {r' : ℝ}
        (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos),
        ((p1cstT C h1 hL hβ hR hD τ (p1cstOb_sub_true C hβ hR τ hrR')
          (haut := p1cst_haut_pair C hβ hR hD τ hrR')).obj
            (ULift.up (p1cuO0 C hβ hR.pos))).1 = p1CCentreF τ C κ := by
  obtain ⟨C, h1, hL, -, -, -, -, -, -, H⟩ := p1corner_exists_chart
  refine ⟨C, h1, hL, fun κ β hβ => ?_⟩
  obtain ⟨r, -, hR, hD, H'⟩ := H κ hβ
  exact ⟨r, hR, hD, fun τ _ _ _ _ _ _ hrR' => (H' τ).1⟩

end GWMemoir
