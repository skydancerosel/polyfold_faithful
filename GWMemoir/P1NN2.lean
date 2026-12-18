import GWMemoir.P1NN1
import GWMemoir.P1NSmInv3

/-!
# Two ghost-bubble charts of one stratum: the moved stabilization point is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (the implicit
function `λ(a, η)` of the transitions between charts of the same type) and Theorem 1.12 (p. 9:
the evaluation maps are sc-smooth), for the ghost-bubble charts `N_s(c)` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`
(`GWMemoir.P1NP312Unif`).

By `GWMemoir.p1nn_iso_zero_sig` and `GWMemoir.p1nn_iso_ne_sig`, a transition
`N_s(c) → N_s(c')` moves the stabilization point `σ = e₁` of the main sphere to a point `q` with
`M_c(exp_{u₀}(η)(q)) = c'₁`: a finite-dimensional unknown `q` depending on `η ∈ E_{u₀}`.  In the
strip coordinates `λ` of a disc of the atlas this is an equation `Φ(π, λ, Γ η(y(κ₀ + λ))) = 0`
whose only infinite-dimensional ingredient is the evaluation of `η` at the moving point
`y(κ₀ + λ)`.  Here that evaluation is shown to be sc-smooth on `E_{u₀}`, and the implicit
function theorem of `GWMemoir.P1NSmInv1` is applied.

* `p1nnBl`, `p1nnIn`, `p1nnG`: the disc blocks of a point of `E_{u₀}` as an sc-operator;
  `p1nn_rep_block`: on the disc, the representative of a block is the disc representative of
  `η_x`.
* `p1nnRd i q κ₀`: `(λ, x) ↦ Γ η_x(y(κ₀ + λ))`, `y(κ) = discPt(zᵢ, εᵢ, q(κ))`, `Γ` the tangent
  coordinate change of `S²` to the chart at `u₀(zᵢ)`, as in `discRep`.
* **`p1nn_rd_isScSmooth`**: for `q` `C^∞` on an open `Λ₀` with `|q(κ) − q₀| < ρ` and the square
  `|p − q₀| < 2ρ` inside the disc, `p1nnRd` is sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}`.
* **`p1nn_sharp_isScSmooth`**: a continuous solution `λ = g(π, x)` of
  `Φ(π, λ, Γ η_x(y(κ₀ + λ))) = 0` (`Φ` `C^∞`, `π` a finite-dimensional parameter such as the
  centre `c'`), whose partial derivative along `λ` is injective at the points of level `1`, is
  sc-smooth on its open domain in `P ⊕ E_{u₀}`.

## Witness

`p1nn_rd_witness`, `p1nn_sharp_witness`: for every disc of the atlas, the moving points
`q(κ) = (κ/32, 1/2)`, `κ ∈ (−1, 1)` (`p1em_witness_hyp`), `Φ(π, λ, w) = λ` and `g = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam)
open GWMemoir.Reparam255 GWMemoir.Reparam255Disc GWMemoir.Cor255

noncomputable section

namespace GWMemoir

/-! ## 1. The disc blocks of a point of `E_{u₀}` -/

section Blocks

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The disc blocks `(x_{i,k})_k` of a tuple of blocks at level `m`. -/
def p1nnBl (i : Fin A.nd) (m : ℕ) : (blocks A δ h0 hmono) m →L[ℝ] (p1nsiB δ h0 hmono) m :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => (Neck.scCyl δ h0 hmono) m)
      (i, k)).comp
    (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono) m)
      ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) m))

/-- The inclusion `(E_{u₀})_m → (blocks)_m`. -/
def p1nnIn (m : ℕ) : (p1NEuSc hA δ h0 hmono hD) m →L[ℝ] (blocks A δ h0 hmono) m :=
  ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m).subtypeL

/-- **The disc block `i` as an sc-operator**: `(λ, x) ↦ (λ, (x_{i,k})_k)`. -/
def p1nnG (i : Fin A.nd) :
    ScOperator ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD))
      ((ScBanach.const Λ).prod (p1nsiB δ h0 hmono)) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ ((p1NEuSc hA δ h0 hmono hD) m)).prod
    (p1nnBl δ h0 hmono i m ∘L p1nnIn hA δ h0 hmono hD m ∘L
      ContinuousLinearMap.snd ℝ Λ ((p1NEuSc hA δ h0 hmono hD) m))
  incl_comm _ _ := rfl

/-- **On the disc, the representative of the block `(i, k)` is the disc representative** of the
continuous section `η_x`. -/
lemma p1nn_rep_block (x : (p1NEuSc hA δ h0 hmono hD) 0) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1emRep (discBlock x.1 i k) p = discRep (p1NAtlas A hA) i k (p1NEta hA δ h0 hmono hD x) p := by
  have hs := p1NEta_spec hA δ h0 hmono hD x
  exact p1emRep_eq (discBlock x.1 i k) isOpen_discD discD_sub
    (continuousOn_discRep (p1NAtlas A hA) contMDiff_p1NFold.continuous hs.1 i k)
    (hs.2.2.1.1 i k) hp

lemma p1nn_toBase_fst (l : ℕ) (z : ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)) l) :
    (((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)).toBase l z).1 = z.1 := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

end Blocks

/-! ## 2. The section at a moving point of a disc -/

section Main

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The point of the nodal domain at the strip coordinate `p` of the disc `i` of `A`. -/
abbrev p1nnPt (i : Fin A.nd) (p : ℝ × ℝ) : twoSpheres.S :=
  twoSpheres.discPt (A.center i) (A.ε i) p

/-- **The section at the moving point `y = y(κ₀ + λ)`, read in the trivialization of the disc
`i`**: `(λ, x) ↦ Γ η_x(y)`. -/
def p1nnRd (i : Fin A.nd) (q : Λ → ℝ × ℝ) (κ₀ : Λ) :
    ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)) 0 → E2 :=
  fun z => tangentCoordChange 𝓘(ℝ, E2) (p1NFold (p1nnPt i (q (κ₀ + z.1))))
    (p1NFold (A.center i)) (p1NFold (p1nnPt i (q (κ₀ + z.1))))
    (p1NEta hA δ h0 hmono hD z.2 (p1nnPt i (q (κ₀ + z.1))))

/-- **The section at a moving point of a disc, read in the disc, is sc-smooth** on `E_{u₀}`: for
a disc `i` of `A`, a family of strip coordinates `q`, `C^∞` on an open `Λ₀`, with
`|q(κ) − q₀| < ρ` on `Λ₀` and the square `|p − q₀| < 2ρ` inside the disc `discD`, the map
`(λ, x) ↦ Γ η_x(y(κ₀ + λ))` is sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}`. -/
theorem p1nn_rd_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD' : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (E := (ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD))
      (F := ScBanach.const E2)
      (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV Λ₀ κ₀)) (p1nnRd hA δ h0 hmono hD i q κ₀) := by
  have hF := p1em_embFamily hΛ κ₀ hq hqρ hD'
  have hDom : IsScDomain ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD))
      (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV Λ₀ κ₀)) := Neck.isScDomain_famDom hF.isOpen
  have hq₀D : q₀ ∈ discD := hD' (mem_ball_self (by linarith))
  have hq₀ : q₀ ∈ openStrip := discD_sub hq₀D
  have hqD : ∀ κ ∈ Λ₀, q κ ∈ discD := fun κ hκ =>
    hD' (ball_subset_ball (by linarith) (hqρ κ hκ))
  have hK : ({rpD_κ q₀} : Set (ℝ × ℝ)) ⊆ p1emO q₀ ρ := by
    rintro _ rfl
    change dist (rpD_ι (rpD_κ q₀)) q₀ < ρ
    rw [rpD_ι_κ, dist_self]
    exact hρ
  set Cut := c255_cut hF.isOpen_O' isCompact_singleton hK
  set Tf : Λ → ScOperator (p1nsiB δ h0 hmono) (p1nsiB δ h0 hmono) := fun l =>
    rpD_diagOp (c255_T hF Cut 3 δ h0 hmono l) with hTf
  have hT : IsScSmooth (famDom (p1nsiB δ h0 hmono) (p1emV Λ₀ κ₀)) (famMap Tf) := fun n =>
    (rpD_isScFam_diag (c255_isScFam_T hF Cut 3 δ h0 hmono n)).isSck hF.isOpen
  have hG : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV Λ₀ κ₀))
      (p1nnG hA δ h0 hmono hD (Λ := Λ) i 0) :=
    (p1nnG hA δ h0 hmono hD i).isScSmooth hDom
  have hGm : MapsTo (p1nnG hA δ h0 hmono hD (Λ := Λ) i 0)
      (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV Λ₀ κ₀))
      (famDom (p1nsiB δ h0 hmono) (p1emV Λ₀ κ₀)) := fun z hz => hz
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hF.isOpen) hT hG hGm
  have h2 := IsScSmooth.comp hDom (isScDomain_univ _) (p1nsiL_isScSmooth δ h0 hmono q₀ hq₀) h1
    (mapsTo_univ _ _)
  -- the scalar `discCut(q(κ₀ + λ))⁻¹`
  set a : ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)) 0 → ℝ :=
    fun z => (discCut (q (κ₀ + z.1)))⁻¹ with ha_def
  have ha : IsScSmooth (F := ScBanach.const ℝ)
      (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV Λ₀ κ₀)) a := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hDom fun l => ?_
    have e : a ∘ ((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)).toBase l =
        (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) ∘ (fun z => z.1) := by
      funext z
      exact congrArg (fun t : Λ => (discCut (q (κ₀ + t)))⁻¹)
        (p1nn_toBase_fst hA δ h0 hmono hD l z)
    rw [e]
    have hs : ContDiffOn ℝ ∞ (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) (p1emV Λ₀ κ₀) :=
      ContDiffOn.inv (contDiff_discCut.comp_contDiffOn
        (hq.comp (contDiffOn_const.add contDiffOn_id) fun l hl => hl))
        fun l hl => (discCut_pos (hqD _ hl)).ne'
    refine (hs.of_le (natCast_add_one_le_infty l)).comp contDiff_fst.contDiffOn ?_
    intro z hz
    have h := (ScBanach.mem_lvlSet (E := (ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD))).1 hz
    change κ₀ + (((ScBanach.const Λ).prod (p1NEuSc hA δ h0 hmono hD)).toBase l z).1 ∈ Λ₀ at h
    rw [p1nn_toBase_fst] at h
    exact h
  refine (IsScSmooth.smul hDom ha h2).congr hDom fun z hz => ?_
  -- the identity
  have hκ : κ₀ + z.1 ∈ Λ₀ := hz
  have hl : z.1 ∈ p1emV Λ₀ κ₀ := hκ
  have hyK : rpD_κ q₀ ∈ ({rpD_κ q₀} : Set (ℝ × ℝ)) := rfl
  have hφ : p1emφ q κ₀ q₀ (z.1, rpD_κ q₀) = rpD_κ (q (κ₀ + z.1)) := by
    simp only [p1emφ, add_sub_cancel]
  set w := p1nnRd hA δ h0 hmono hD i q κ₀ z with hw
  have hk : ∀ k, p1emEv q₀ hq₀ (c255_T hF Cut 3 δ h0 hmono z.1 0 (discBlock z.2.1 i k)) =
      discCut (q (κ₀ + z.1)) * crd k w := fun k => by
    refine (p1em_ev_T hF Cut δ h0 hmono hl hq₀ hyK (discBlock z.2.1 i k)).trans ?_
    rw [hφ, rpD_ι_κ]
    exact (p1nn_rep_block hA δ h0 hmono hD z.2 i k (hqD _ hκ)).trans rfl
  change a z • p1nsiL δ h0 hmono q₀ hq₀ (fun k => c255_T hF Cut 3 δ h0 hmono z.1 0
    (discBlock z.2.1 i k)) = w
  erw [p1nsiL_apply]
  simp only [hk]
  have hc0 : discCut (q (κ₀ + z.1)) ≠ 0 := (discCut_pos (hqD _ hκ)).ne'
  rw [Finset.smul_sum]
  conv_rhs => rw [← (Module.finBasis ℝ E2).sum_repr w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ha_def]
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rfl

/-- **Witness for `p1nn_rd_isScSmooth`**: for every disc of the atlas, the section at the moving
point `y(κ)`, `q(κ) = (κ/32, 1/2)`, read in the disc, is sc-smooth on `{(λ, x) | λ ∈ (−1, 1)}`. -/
theorem p1nn_rd_witness (i : Fin A.nd) :
    IsScSmooth (E := (ScBanach.const ℝ).prod (p1NEuSc hA δ h0 hmono hD)) (F := ScBanach.const E2)
      (famDom (p1NEuSc hA δ h0 hmono hD) (p1emV (ball (0 : ℝ) 1) 0))
      (p1nnRd hA δ h0 hmono hD i p1emWq 0) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  exact p1nn_rd_isScSmooth hA δ h0 hmono hD i isOpen_ball 0 h1 (by norm_num) h2 h3

end Main

/-! ## 3. The moved stabilization point -/

section Sharp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {P Λ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The moved stabilization point, in the coordinates of a disc, is sc-smooth** (Lemma 3.15):
for a disc `i` of the atlas, moving strip coordinates `q` as in `p1nn_rd_isScSmooth`, `Φ` `C^∞` on
an open `W ⊆ P × Λ × ℝ²`, and a continuous `g` on an open `O` of `P ⊕ E_{u₀}` with
`Φ(π, g, Γ η_x(y(κ₀ + g))) = 0` and injective partial derivatives along `Λ` on level `1`, `g` is
sc-smooth on `O`. -/
theorem p1nn_sharp_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD' : ball q₀ (2 * ρ) ⊆ discD)
    {W : Set (P × Λ × E2)} (hW : IsOpen W) {Φ : P × Λ × E2 → Λ} (hΦ : ContDiffOn ℝ ∞ Φ W)
    {O : Set (((ScBanach.const P).prod (p1NEuSc hA δ h0 hmono hD)) 0)} (hO : IsOpen O)
    {g : ((ScBanach.const P).prod (p1NEuSc hA δ h0 hmono hD)) 0 → (ScBanach.const Λ) 0}
    (hg : ContinuousOn g O)
    (hgU : ∀ x ∈ O, (x, g x) ∈ p1nsiUq (p1emV Λ₀ κ₀) (p1nnRd hA δ h0 hmono hD i q κ₀) W)
    (hFg : ∀ x ∈ O, p1nsiFq (p1nnRd hA δ h0 hmono hD i q κ₀) Φ (x, g x) = 0)
    (hA' : P1nsiInj O (p1nsiFq (p1nnRd hA δ h0 hmono hD i q κ₀) Φ) g) :
    IsScSmooth (F := ScBanach.const Λ) O g :=
  p1nsi_point_isScSmooth (hΛ.preimage (continuous_const.add continuous_id))
    (p1nn_rd_isScSmooth hA δ h0 hmono hD i hΛ κ₀ hq hρ hqρ hD') hW hΦ hO hg hgU hFg hA'

/-- **Witness for `p1nn_sharp_isScSmooth`**: with the moving points `q(κ) = (κ/32, 1/2)`,
`κ ∈ (−1, 1)`, `Φ(π, λ, w) = λ` on `W = P × ℝ × ℝ²`, `O` everything and `g = 0`, all hypotheses
hold. -/
theorem p1nn_sharp_witness (i : Fin A.nd) :
    IsScSmooth (F := ScBanach.const ℝ)
      (univ : Set (((ScBanach.const P).prod (p1NEuSc hA δ h0 hmono hD)) 0)) fun _ => (0 : ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  refine p1nn_sharp_isScSmooth hA δ h0 hmono hD i isOpen_ball 0 h1 (by norm_num) h2 h3
    isOpen_univ (Φ := fun w : P × ℝ × E2 => w.2.1) (contDiff_fst.comp contDiff_snd).contDiffOn
    isOpen_univ continuousOn_const (fun x _ => ⟨?_, mem_univ _⟩) (fun _ _ => rfl) fun x _ => ?_
  · change (0 : ℝ) + 0 ∈ ball (0 : ℝ) 1
    simp
  · refine ⟨ContinuousLinearMap.id ℝ ℝ, ?_, fun _ _ h => h⟩
    change HasFDerivAt (fun y : ℝ => y) _ _
    exact hasFDerivAt_id _

end Sharp

end GWMemoir
