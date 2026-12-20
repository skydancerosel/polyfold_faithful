import GWMemoir.P1BunG6

/-!
# The bundle `p1bgBundle` and its section under a linear change of the parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (the bundle and
the filled Cauchy–Riemann section over a chart, Propositions 4.7, 4.23, 4.25, Theorem 4.6,
pp. 101–121), read through the 2021 book, Definitions 3.1.4 and 3.1.16.

For `L = ℓ ⊕ ι : V' ⊕ W' → V ⊕ W` (`p1gtPar`, `ℓ` a norm-preserving linear isomorphism, `ι` an
sc-isomorphism) and a base retraction `DB : P1BgBase O Φ` with `O' = L₀⁻¹(O)`:

* **`p1gb7Base`**: the base retraction `L₀⁻¹ ∘ r ∘ L₀` on `L₀⁻¹(U)` onto `O'`, for the family
  `a' ↦ Φ_{ℓ a'}` (`p1gtFam`);
* **`p1gb7_hgK`**, **`p1gb7_prop_4_7`**, **`p1gb7_point`**: the fibre condition, Proposition 4.7
  and the pointwise hypotheses `P1BgPoint` pass from `g` to `g ∘ L₀`;
* **`p1gb7_fredholm`**: the section `x' ↦ (x', g(L₀ x'))` of `p1bgBundle` over `O'` is sc-Fredholm
  with tame germs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section Conj

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  (ℓ : V' ≃L[ℝ] V) {W W' : ScBanach} (ι : ScIso W' W) (hℓ : ∀ a, ‖ℓ a‖ = ‖a‖)
  {Φ : P1FibFam V} {O : Set ((parDom V W) 0)} {O' : Set ((parDom V' W') 0)}


/-- The retraction `L₀⁻¹ ∘ r ∘ L₀` on `L₀⁻¹(U)`. -/
def p1gb7R (DB : P1BgBase O Φ) : ScRetraction (parDom V' W') (univ ×ˢ univ) where
  U := p1gtPar ℓ ι 0 ⁻¹' DB.r.U
  toFun y := (p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 y))
  relOpen := by
    rw [univ_prod_univ]; exact relOpen_of_isOpen (p1gt_isOpen (p1gtPar ℓ ι) DB.isOpen)
  mapsTo y hy := by
    change p1gtPar ℓ ι 0 ((p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 y))) ∈ DB.r.U
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact DB.r.mapsTo hy
  isScSmooth := by
    have hD' := (relOpen_of_isOpen (p1gt_isOpen (p1gtPar ℓ ι) DB.isOpen)).isScDomain
    have h1 : IsScSmooth (p1gtPar ℓ ι 0 ⁻¹' DB.r.U) (DB.r ∘ p1gtPar ℓ ι 0) :=
      p1gt_isScSmooth (p1gtPar ℓ ι) DB.isOpen DB.r.isScSmooth
    exact IsScSmooth.comp hD' (isScDomain_univ _)
      ((p1gtPar ℓ ι).symm.toScOperator.isScSmooth (isScDomain_univ _)) h1 (fun _ _ => mem_univ _)
  idem y hy := by
    rw [ContinuousLinearEquiv.apply_symm_apply, DB.r.idem _ hy]

variable (hO : ∀ y, y ∈ O' ↔ p1gtPar ℓ ι 0 y ∈ O)

include hO in
/-- **The conjugated base retraction** onto `O' = L₀⁻¹(O)`, for the family `a' ↦ Φ_{ℓ a'}`. -/
def p1gb7Base (DB : P1BgBase O Φ) : P1BgBase O' (p1gtFam ℓ hℓ Φ) where
  r := p1gb7R ℓ ι DB
  retract_eq := by
    have key : ∀ x, x ∈ O ↔ x ∈ DB.r.U ∧ DB.r x = x := fun x => by
      rw [← ScRetraction.mem_retract_iff, DB.retract_eq]
    ext y
    rw [ScRetraction.mem_retract_iff, hO, key]
    change y ∈ p1gtPar ℓ ι 0 ⁻¹' DB.r.U ∧ (p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 y)) = y ↔ _
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  isOpen := p1gt_isOpen (p1gtPar ℓ ι) DB.isOpen
  fst u hu := by
    change ((p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 u))).1 = u.1
    apply ℓ.injective
    have h := DB.fst _ hu
    have e : p1gtPar ℓ ι 0 ((p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 u))) =
        DB.r (p1gtPar ℓ ι 0 u) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have e1 : ℓ ((p1gtPar ℓ ι 0).symm (DB.r (p1gtPar ℓ ι 0 u))).1 = (DB.r (p1gtPar ℓ ι 0 u)).1 :=
      congrArg Prod.fst e
    rw [e1, h]
    rfl
  rad u hu := by
    change ‖u.1‖ < Φ.r
    have h := DB.rad _ hu
    rw [p1gtPar_apply, hℓ] at h
    exact h

variable {ι hℓ hO} (DB : P1BgBase O Φ)

lemma p1gb7Base_U : (p1gb7Base ℓ ι hℓ hO DB).r.U = p1gtPar ℓ ι 0 ⁻¹' DB.r.U := rfl

lemma p1gb7Base_r (y : (parDom V' W') 0) :
    p1gtPar ℓ ι 0 ((p1gb7Base ℓ ι hℓ hO DB).r y) = DB.r (p1gtPar ℓ ι 0 y) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

variable {g : (parDom V W) 0 → Φ.X 0}

include hO in
/-- **The fibre condition for `g ∘ L₀`.** -/
theorem p1gb7_hgK (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) :
    ∀ y ∈ O', (p1gtFam ℓ hℓ Φ).P y.1 0 ((g ∘ p1gtPar ℓ ι 0) y) = (g ∘ p1gtPar ℓ ι 0) y :=
  fun y hy => hgK _ ((hO y).1 hy)

/-- **Proposition 4.7 for `g ∘ L₀`** on the domain of the conjugated retraction. -/
theorem p1gb7_prop_4_7 (h47 : Prop_4_7 DB.r.U g) :
    Prop_4_7 (p1gb7Base ℓ ι hℓ hO DB).r.U (g ∘ p1gtPar ℓ ι 0) :=
  p1gt_prop_4_7 (p1gtPar ℓ ι) DB.isOpen h47

/-- **`P1BgPoint` for `g ∘ L₀`** at a smooth point `e'` of `O'`, from `P1BgPoint` for `g` at
`L₀ e'`. -/
theorem p1gb7_point (hg : IsScSmooth DB.r.U g) {e' : (parDom V' W') 0}
    (he' : e' ∈ (parDom V' W').smooth) (heO : e' ∈ O') (h : P1BgPoint DB g (p1gtPar ℓ ι 0 e')) :
    P1BgPoint (p1gb7Base ℓ ι hℓ hO DB) (g ∘ p1gtPar ℓ ι 0) e' := by
  have heU : e' ∈ (p1gb7Base ℓ ι hℓ hO DB).r.U := by
    have : e' ∈ (p1gb7Base ℓ ι hℓ hO DB).r.retract := by
      rw [(p1gb7Base ℓ ι hℓ hO DB).retract_eq]; exact heO
    exact (p1gb7Base ℓ ι hℓ hO DB).r.retract_subset this
  exact p1gt_point ℓ ι hℓ DB (p1gb7Base ℓ ι hℓ hO DB) (fun _ => Iff.rfl)
    (fun y _ => p1gb7Base_r ℓ DB y) hg he' heU h

/-- **The section over `O'` is sc-Fredholm with tame germs**, from Proposition 4.7 for `g` on
the domain of `DB`, the fibre condition and `P1BgPoint` for `g` at the smooth points of `O`. -/
theorem p1gb7_fredholm (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀ : O')
    (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x) (h47 : Prop_4_7 DB.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint DB g e) :
    (p1bgBundle hO' o₀ (p1gb7Base ℓ ι hℓ hO DB)).IsScFredholmSection
        (p1bgSec (p1gb7_hgK ℓ (ι := ι) (hℓ := hℓ) (hO := hO) hgK)) ∧
      (p1bgBundle hO' o₀ (p1gb7Base ℓ ι hℓ hO DB)).IsScFredholmSectionTame
        (p1bgSec (p1gb7_hgK ℓ (ι := ι) (hℓ := hℓ) (hO := hO) hgK)) :=
  p1bg_isScFredholmSectionTame hO' o₀ _ _ (p1gb7_prop_4_7 ℓ DB h47) fun e' he' hes =>
    p1gb7_point ℓ DB h47.1 hes he'
      (hpt _ ((hO e').1 he') ((p1gt_mem_smooth (p1gtPar ℓ ι)).1 hes))

end Conj

end GWMemoir
