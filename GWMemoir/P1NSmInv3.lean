import GWMemoir.P1NSmInv2

/-!
# The point where a map of the smooth chart takes a given value, in the coordinates of a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map of a ghost-bubble chart `N_s` into the smooth chart of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.  On the overlap, the gluing parameter `a` of a point `(p, ξ)` of the smooth
chart is read from the point `y♯` with `M_p(ex_{y♯}(ξ(y♯))) = M_c(e₁)`, the image under the
normalization of the stabilization point of `N_s`.  In the coordinates `q` of a disc of the atlas
of the sections, this is an equation `Φ(p, λ, Γ ξ(y(κ₀ + λ))) = 0` for the finite-dimensional
unknown `λ`, with `Φ` smooth and `(λ, ξ) ↦ Γ ξ(y(κ₀ + λ))` the moving evaluation
(`GWMemoir.p1nsi_rd_isScSmooth`).

* `p1nsiFq Rd Φ`: `((π, x), λ) ↦ Φ(π, λ, Rd(λ, x))` on `((P ⊕ S) ⊕ Λ)`, for a finite-dimensional
  parameter space `P` (the coordinates of `p`), an sc-Banach space `S` and a map `Rd` on `Λ ⊕ S`;
  `p1nsiUq B Rd W` its domain.
* **`p1nsi_isScSmooth_Fq`**: if `Rd` is sc-smooth on `{(λ, x) | λ ∈ B}` and `Φ` is `C^∞` on an
  open `W`, then `p1nsiFq Rd Φ` is sc-smooth on `p1nsiUq B Rd W`.
* **`p1nsi_point_isScSmooth`**: a continuous solution `λ = g(π, x)` of `p1nsiFq Rd Φ = 0` with an
  injective partial derivative along `Λ` at the points of level `1` is sc-smooth
  (`p1nsi_isScSmooth_implicit`).
* **`p1nsi_sharp_isScSmooth`**: the same for the moving evaluation of the sections of the smooth
  chart, `Rd = p1nsiRd` (`p1nsi_rd_isScSmooth`).

## Witness

`p1nsi_sharp_witness`: for `Φ(π, λ, w) = λ` and `g = 0`, with the moving points of
`p1nsi_rd_witness`, all hypotheses of `p1nsi_sharp_isScSmooth` hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The equation and its domain -/

section Gen

variable {P Λ Ev : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Ev] [NormedSpace ℝ Ev] [FiniteDimensional ℝ Ev] {S : ScBanach}

variable (P Λ S) in
/-- `((π, x), λ) ↦ (λ, x)`. -/
def p1nsiRho : ScOperator (((ScBanach.const P).prod S).prod (ScBanach.const Λ))
    ((ScBanach.const Λ).prod S) where
  lvl m := (ContinuousLinearMap.snd ℝ (P × S m) Λ).prod
    ((ContinuousLinearMap.snd ℝ P (S m)).comp (ContinuousLinearMap.fst ℝ (P × S m) Λ))
  incl_comm _ _ := rfl

variable (P Λ S) in
/-- `((π, x), λ) ↦ (π, λ)`. -/
def p1nsiPi : ScOperator (((ScBanach.const P).prod S).prod (ScBanach.const Λ))
    (ScBanach.const (P × Λ)) where
  lvl m := ((ContinuousLinearMap.fst ℝ P (S m)).comp (ContinuousLinearMap.fst ℝ (P × S m) Λ)).prod
    (ContinuousLinearMap.snd ℝ (P × S m) Λ)
  incl_comm _ _ := rfl

/-- **The equation for the point `y♯`**: `((π, x), λ) ↦ Φ(π, λ, Rd(λ, x))`. -/
def p1nsiFq (Rd : ((ScBanach.const Λ).prod S) 0 → Ev) (Φ : P × Λ × Ev → Λ) :
    (((ScBanach.const P).prod S).prod (ScBanach.const Λ)) 0 → (ScBanach.const Λ) 0 :=
  fun z => Φ (z.1.1, z.2, Rd (z.2, z.1.2))

/-- Its domain: `λ ∈ B` and `(π, λ, Rd(λ, x)) ∈ W`. -/
def p1nsiUq (B : Set Λ) (Rd : ((ScBanach.const Λ).prod S) 0 → Ev) (W : Set (P × Λ × Ev)) :
    Set ((((ScBanach.const P).prod S).prod (ScBanach.const Λ)) 0) :=
  {z | z.2 ∈ B ∧ (z.1.1, z.2, Rd (z.2, z.1.2)) ∈ W}

lemma p1nsi_toBase_cc (l : ℕ) (w : ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)) l) :
    ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)).toBase l w = w := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.const_toBase]

/-- **The equation is sc-smooth** where `Rd` is sc-smooth and `Φ` is `C^∞`. -/
theorem p1nsi_isScSmooth_Fq {B : Set Λ} (hB : IsOpen B) {Rd : ((ScBanach.const Λ).prod S) 0 → Ev}
    (hRd : IsScSmooth (F := ScBanach.const Ev) (famDom S B) Rd) {W : Set (P × Λ × Ev)}
    (hW : IsOpen W) {Φ : P × Λ × Ev → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W) :
    IsOpen (p1nsiUq B Rd W) ∧ IsScSmooth (p1nsiUq B Rd W) (p1nsiFq Rd Φ) := by
  have hc : ContinuousOn Rd (famDom S B) := (hRd 0).continuousOn_base
  have hB' : IsOpen {z : (((ScBanach.const P).prod S).prod (ScBanach.const Λ)) 0 | z.2 ∈ B} :=
    hB.preimage continuous_snd
  have hcm : ContinuousOn (fun z : (((ScBanach.const P).prod S).prod (ScBanach.const Λ)) 0 =>
      (z.1.1, z.2, Rd (z.2, z.1.2))) {z | z.2 ∈ B} := by
    refine (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk ?_)
    exact hc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
      fun z hz => hz
  have hUo : IsOpen (p1nsiUq B Rd W) := hcm.isOpen_inter_preimage hB' hW
  refine ⟨hUo, ?_⟩
  have hDom := p1nsi_isScDomain hUo
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hB) hRd
    ((p1nsiRho P Λ S).isScSmooth hDom) fun z hz => hz.1
  have h2 := (p1nsiPi P Λ S).isScSmooth hDom
  have h3 := IsScSmooth.scPair hDom h2 h1
  set W' : Set (((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)) 0) :=
    {w | (w.1.1, w.1.2, w.2) ∈ W} with hW'
  have hL : Continuous fun w : ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)) 0 =>
      ((w.1.1, w.1.2, w.2) : P × Λ × Ev) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hW'o : IsOpen W' := hW.preimage hL
  have hD' := p1nsi_isScDomain hW'o
  set Φ' : ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)) 0 → (ScBanach.const Λ) 0 :=
    fun w => Φ (w.1.1, w.1.2, w.2) with hΦ'
  have hΦ'c : ContDiffOn ℝ ∞ Φ' W' := by
    have hlin : ContDiff ℝ ∞ fun w : (P × Λ) × Ev => ((w.1.1, w.1.2, w.2) : P × Λ × Ev) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    exact hΦ.comp hlin.contDiffOn fun w hw => hw
  have h4 : IsScSmooth W' Φ' := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hD' fun l => ?_
    have e1 : Φ' ∘ ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)).toBase l = Φ' :=
      funext fun w => congrArg Φ' (p1nsi_toBase_cc l w)
    have e2 : ((ScBanach.const (P × Λ)).prod (ScBanach.const Ev)).lvlSet W' l = W' := by
      ext w
      rw [ScBanach.mem_lvlSet, p1nsi_toBase_cc]
    rw [e1, e2]
    exact hΦ'c.of_le (natCast_add_one_le_infty l)
  exact IsScSmooth.comp hDom hD' h4 h3 fun z hz => hz.2

/-- **A continuous solution of the equation for `y♯` is sc-smooth**: under the hypotheses of
`p1nsi_isScSmooth_Fq`, if `g` is continuous on an open `O`, `((π, x), g(π, x))` lies in the
domain, `Φ(π, g, Rd(g, x)) = 0`, and at the points of level `1` the derivative of
`λ ↦ Φ(π, λ, Rd(λ, x))` at `g(π, x)` is injective, then `g` is sc-smooth on `O`. -/
theorem p1nsi_point_isScSmooth {B : Set Λ} (hB : IsOpen B)
    {Rd : ((ScBanach.const Λ).prod S) 0 → Ev}
    (hRd : IsScSmooth (F := ScBanach.const Ev) (famDom S B) Rd) {W : Set (P × Λ × Ev)}
    (hW : IsOpen W) {Φ : P × Λ × Ev → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {O : Set (((ScBanach.const P).prod S) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const P).prod S) 0 → (ScBanach.const Λ) 0} (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq B Rd W) (hFg : ∀ x ∈ O, p1nsiFq Rd Φ (x, g x) = 0)
    (hA : P1nsiInj O (p1nsiFq Rd Φ) g) :
    IsScSmooth (F := ScBanach.const Λ) O g := by
  obtain ⟨hUo, hF⟩ := p1nsi_isScSmooth_Fq hB hRd hW hΦ
  exact p1nsi_isScSmooth_implicit hUo hF hO hg hgU hFg hA

end Gen

/-! ## 2. For the sections of the smooth chart -/

section Sharp

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P Λ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The point `y♯` of the smooth chart, in the coordinates of a disc, is sc-smooth**: for a
disc `i` of the atlas of the sections, moving strip coordinates `q` as in
`p1nsi_rd_isScSmooth`, `Φ` `C^∞` on an open `W ⊆ P × Λ × ℝ²`, and a continuous `g` on an open `O`
of `P ⊕ H^{3,δ₀}_c` with `Φ(π, g, Γ ξ_x(y(κ₀ + g))) = 0` and injective partial derivatives along
`Λ` on level `1`, `g` is sc-smooth on `O`. -/
theorem p1nsi_sharp_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD)
    {W : Set (P × Λ × E2)} (hW : IsOpen W) {Φ : P × Λ × E2 → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {O : Set (((ScBanach.const P).prod (s2SecSc hA δ h0 hmono)) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const P).prod (s2SecSc hA δ h0 hmono)) 0 → (ScBanach.const Λ) 0}
    (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq (p1emV Λ₀ κ₀) (p1nsiRd hA δ h0 hmono i q κ₀) W)
    (hFg : ∀ x ∈ O, p1nsiFq (p1nsiRd hA δ h0 hmono i q κ₀) Φ (x, g x) = 0)
    (hA' : P1nsiInj O (p1nsiFq (p1nsiRd hA δ h0 hmono i q κ₀) Φ) g) :
    IsScSmooth (F := ScBanach.const Λ) O g :=
  p1nsi_point_isScSmooth (hΛ.preimage (continuous_const.add continuous_id))
    (p1nsi_rd_isScSmooth hA δ h0 hmono i hΛ κ₀ hq hρ hqρ hD) hW hΦ hO hg hgU hFg hA'

/-- **Witness for `p1nsi_sharp_isScSmooth`**: with the moving points `q(κ) = (κ/32, 1/2)`,
`κ ∈ (−1, 1)` (`p1nsi_rd_witness`), `Φ(π, λ, w) = λ` on `W = P × ℝ × ℝ²`, `O` everything and
`g = 0`, all hypotheses hold. -/
theorem p1nsi_sharp_witness (i : Fin A.nd) :
    IsScSmooth (F := ScBanach.const ℝ)
      (univ : Set (((ScBanach.const P).prod (s2SecSc hA δ h0 hmono)) 0)) fun _ => (0 : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  refine p1nsi_sharp_isScSmooth hA δ h0 hmono i isOpen_ball 0 h1 (by norm_num) h2 h3 isOpen_univ
    (Φ := fun w : P × ℝ × E2 => w.2.1) (contDiff_fst.comp contDiff_snd).contDiffOn isOpen_univ
    continuousOn_const (fun x _ => ⟨?_, mem_univ _⟩) (fun _ _ => rfl) fun x _ => ?_
  · change (0 : ℝ) + 0 ∈ ball (0 : ℝ) 1
    simp
  · refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_, fun _ _ h => h⟩
    change HasFDerivAt (fun y : ℝ => y) _ _
    exact hasFDerivAt_id _

end Sharp

end GWMemoir
