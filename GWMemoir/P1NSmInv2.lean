import GWMemoir.P1NSmInv1
import GWMemoir.P1EvMove
import GWMemoir.P1H0

/-!
# The evaluation at a moving point on the sections of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth) and Lemma 3.17 (pp. 72–74), for the inverse of the chart map of a
ghost-bubble chart into the smooth chart `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)` of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: the point `y♯` where `M_p ∘ ex_id(ξ)` takes a given value is the solution of
an implicit equation in `(ξ, y)` (`GWMemoir.P1NSmInv1`), whose `y`-dependence is through the
evaluation of `ξ` at the moving point `y`.

The sections of the smooth chart form `s2SecSc = H^{3,δ₀}_c(S², u*TS²)` at `u = id`
(`GWMemoir.S2BlkSc`), for an atlas `A` of `sphere3` whose discs lie in the charts of `S²`; `ξ_x`
is the continuous section represented by `x` (`p1H0Sec`).  Take a disc `i` of `A` and a family of
strip coordinates `q : Λ → ℝ × ℝ`, `C^∞` on an open `Λ₀`, with `|q(κ) − q₀| < ρ` on `Λ₀` and the
square `|p − q₀| < 2ρ` inside the disc `discD`; let `y(κ)` be the point of `S²` at `q(κ)`.

* **`p1nsi_rd_isScSmooth`**: `(λ, x) ↦ Γ ξ_x(y(κ₀ + λ))`, the section read in the
  trivialization of the disc (`Γ` the tangent coordinate change to the chart at the centre of
  the disc, as in `discRep`), is sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}` (`famDom`).

The proof is the one of `GWMemoir.p1em_rd_isScSmooth` for the tree charts: the translations of
the strip coordinates are a smooth family of embeddings (`p1em_embFamily`), the operators
`T(λ) u = b · (u ∘ χ φ_λ)` of the corollary after Theorem 2.55 are a family in the class
`IsScFam n` for every `n`, and the value of `T(λ)` of a disc block at the fixed point `q₀` is the
disc representative at `q(κ₀ + λ)` (`p1em_ev_T`, `p1nsi_rep_block`).

## Witness

`p1nsi_rd_witness`: for every disc of every such atlas (they exist,
`exists_sectionAtlas_discsInCharts`), the points `q(κ) = (κ/32, 1/2)`, `κ ∈ (−1, 1)`, which move
(`p1em_witness_hyp`), satisfy the hypotheses.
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

/-! ## 1. The disc blocks of a section of the smooth chart -/

section Blocks

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The coordinates `k` of a disc block: `∏ₖ H^{3+m,δ_m}(ℝ × S¹)`. -/
abbrev p1nsiB : ScBanach := finPiSc fun _ : Fin (Module.finrank ℝ E2) => Zs δ h0 hmono 3

/-- The disc blocks `(x_{i,k})_k` of a tuple of blocks at level `m`. -/
def p1nsiBl (i : Fin A.nd) (m : ℕ) : (blocks A δ h0 hmono) m →L[ℝ] (p1nsiB δ h0 hmono) m :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => (Neck.scCyl δ h0 hmono) m)
      (i, k)).comp
    (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono) m)
      ((finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) m))

/-- The inclusion of the sections into the blocks on level `m`. -/
def p1nsiIn (m : ℕ) : (s2SecSc hA δ h0 hmono) m →L[ℝ] (blocks A δ h0 hmono) m :=
  ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL

/-- **The disc block `i` as an sc-operator**: `(λ, x) ↦ (λ, (x_{i,k})_k)`. -/
def p1nsiG (i : Fin A.nd) :
    ScOperator ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono))
      ((ScBanach.const Λ).prod (p1nsiB δ h0 hmono)) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ ((s2SecSc hA δ h0 hmono) m)).prod
    (p1nsiBl δ h0 hmono i m ∘L p1nsiIn hA δ h0 hmono m ∘L
      ContinuousLinearMap.snd ℝ Λ ((s2SecSc hA δ h0 hmono) m))
  incl_comm _ _ := rfl

lemma p1nsiG_apply (i : Fin A.nd) (z : ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) 0) :
    p1nsiG hA δ h0 hmono (Λ := Λ) i 0 z = (z.1, fun k => discBlock z.2.1 i k) := rfl

/-- `w ↦ Σₖ w_k(q₀) eₖ` on the coordinates of a disc block. -/
def p1nsiL (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) : (p1nsiB δ h0 hmono) 0 →L[ℝ] E2 :=
  ∑ k : Fin (Module.finrank ℝ E2),
    ((p1emEv q₀ hq₀).comp (ContinuousLinearMap.proj k)).smulRight (Module.finBasis ℝ E2 k)

lemma p1nsiL_apply (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) (w : (p1nsiB δ h0 hmono) 0) :
    p1nsiL δ h0 hmono q₀ hq₀ w = ∑ k, p1emEv q₀ hq₀ (w k) • Module.finBasis ℝ E2 k := by
  simp [p1nsiL]
  rfl

theorem p1nsiL_isScSmooth (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) :
    IsScSmooth (E := p1nsiB δ h0 hmono) (F := ScBanach.const E2) univ
      (p1nsiL δ h0 hmono q₀ hq₀) :=
  IsScSmooth.of_contDiffOn_levels_finiteDimensional_text (isScDomain_univ _) fun l =>
    ((p1nsiL δ h0 hmono q₀ hq₀).comp ((p1nsiB δ h0 hmono).toBase l)).contDiff.contDiffOn

/-- **On the disc, the representative of the block `(i, k)` is the disc representative** of the
continuous section `ξ_x`. -/
lemma p1nsi_rep_block (x : (s2SecSc hA δ h0 hmono) 0) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1emRep (discBlock x.1 i k) p = discRep A i k (p1H0Sec hA δ h0 hmono x) p := by
  have hs := p1H0Sec_spec hA δ h0 hmono x
  exact p1emRep_eq (discBlock x.1 i k) isOpen_discD discD_sub
    (continuousOn_discRep A contMDiff_ncMU.continuous hs.1 i k) (hs.2.1 i k) hp

lemma p1nsi_toBase_fst (l : ℕ) (z : ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) l) :
    (((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)).toBase l z).1 = z.1 := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

end Blocks

/-! ## 2. The section at a moving point of a disc -/

section Main

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The point of `S²` at the strip coordinate `p` of the disc `i` of `A`. -/
abbrev p1nsiPt (i : Fin A.nd) (p : ℝ × ℝ) : sphere3.S :=
  sphere3.discPt (A.center i) (A.ε i) p

/-- **The section at the moving point `y = y(κ₀ + λ)`, read in the trivialization of the disc
`i`**: `(λ, x) ↦ Γ ξ_x(y)`. -/
def p1nsiRd (i : Fin A.nd) (q : Λ → ℝ × ℝ) (κ₀ : Λ) :
    ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) 0 → E2 :=
  fun z => tangentCoordChange 𝓘(ℝ, E2) (ncMU (p1nsiPt i (q (κ₀ + z.1))))
    (ncMU (A.center i)) (ncMU (p1nsiPt i (q (κ₀ + z.1))))
    (p1H0Ev hA δ h0 hmono (p1nsiPt i (q (κ₀ + z.1))) z.2)

/-- **The section at a moving point of a disc, read in the disc, is sc-smooth**: for a disc `i`
of `A`, a family of strip coordinates `q`, `C^∞` on an open `Λ₀`, with `|q(κ) − q₀| < ρ` on `Λ₀`
and the square `|p − q₀| < 2ρ` inside the disc `discD`, the map `(λ, x) ↦ Γ ξ_x(y(κ₀ + λ))` is
sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}`. -/
theorem p1nsi_rd_isScSmooth (i : Fin A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (E := (ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) (F := ScBanach.const E2)
      (famDom (s2SecSc hA δ h0 hmono) (p1emV Λ₀ κ₀)) (p1nsiRd hA δ h0 hmono i q κ₀) := by
  have hF := p1em_embFamily hΛ κ₀ hq hqρ hD
  have hDom : IsScDomain ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono))
      (famDom (s2SecSc hA δ h0 hmono) (p1emV Λ₀ κ₀)) := Neck.isScDomain_famDom hF.isOpen
  have hq₀D : q₀ ∈ discD := hD (mem_ball_self (by linarith))
  have hq₀ : q₀ ∈ openStrip := discD_sub hq₀D
  have hqD : ∀ κ ∈ Λ₀, q κ ∈ discD := fun κ hκ =>
    hD (ball_subset_ball (by linarith) (hqρ κ hκ))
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
  have hG : IsScSmooth (famDom (s2SecSc hA δ h0 hmono) (p1emV Λ₀ κ₀))
      (p1nsiG hA δ h0 hmono (Λ := Λ) i 0) :=
    (p1nsiG hA δ h0 hmono i).isScSmooth hDom
  have hGm : MapsTo (p1nsiG hA δ h0 hmono (Λ := Λ) i 0)
      (famDom (s2SecSc hA δ h0 hmono) (p1emV Λ₀ κ₀))
      (famDom (p1nsiB δ h0 hmono) (p1emV Λ₀ κ₀)) := fun z hz => hz
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hF.isOpen) hT hG hGm
  have h2 := IsScSmooth.comp hDom (isScDomain_univ _) (p1nsiL_isScSmooth δ h0 hmono q₀ hq₀) h1
    (mapsTo_univ _ _)
  -- the scalar `discCut(q(κ₀ + λ))⁻¹`
  set a : ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)) 0 → ℝ :=
    fun z => (discCut (q (κ₀ + z.1)))⁻¹ with ha_def
  have ha : IsScSmooth (F := ScBanach.const ℝ)
      (famDom (s2SecSc hA δ h0 hmono) (p1emV Λ₀ κ₀)) a := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hDom fun l => ?_
    have e : a ∘ ((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)).toBase l =
        (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) ∘ (fun z => z.1) := by
      funext z
      exact congrArg (fun t : Λ => (discCut (q (κ₀ + t)))⁻¹) (p1nsi_toBase_fst hA δ h0 hmono l z)
    rw [e]
    have hs : ContDiffOn ℝ ∞ (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) (p1emV Λ₀ κ₀) :=
      ContDiffOn.inv (contDiff_discCut.comp_contDiffOn
        (hq.comp (contDiffOn_const.add contDiffOn_id) fun l hl => hl))
        fun l hl => (discCut_pos (hqD _ hl)).ne'
    refine (hs.of_le (natCast_add_one_le_infty l)).comp contDiff_fst.contDiffOn ?_
    intro z hz
    have h := (ScBanach.mem_lvlSet (E := (ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono))).1 hz
    change κ₀ + (((ScBanach.const Λ).prod (s2SecSc hA δ h0 hmono)).toBase l z).1 ∈ Λ₀ at h
    rw [p1nsi_toBase_fst] at h
    exact h
  refine (IsScSmooth.smul hDom ha h2).congr hDom fun z hz => ?_
  -- the identity
  have hκ : κ₀ + z.1 ∈ Λ₀ := hz
  have hl : z.1 ∈ p1emV Λ₀ κ₀ := hκ
  have hyK : rpD_κ q₀ ∈ ({rpD_κ q₀} : Set (ℝ × ℝ)) := rfl
  have hφ : p1emφ q κ₀ q₀ (z.1, rpD_κ q₀) = rpD_κ (q (κ₀ + z.1)) := by
    simp only [p1emφ, add_sub_cancel]
  set w := p1nsiRd hA δ h0 hmono i q κ₀ z with hw
  have hk : ∀ k, p1emEv q₀ hq₀ (c255_T hF Cut 3 δ h0 hmono z.1 0 (discBlock z.2.1 i k)) =
      discCut (q (κ₀ + z.1)) * crd k w := fun k => by
    refine (p1em_ev_T hF Cut δ h0 hmono hl hq₀ hyK (discBlock z.2.1 i k)).trans ?_
    rw [hφ, rpD_ι_κ]
    exact (p1nsi_rep_block hA δ h0 hmono z.2 i k (hqD _ hκ)).trans rfl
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

/-- **Witness**: for every disc of the atlas, the section at the moving point `y(κ)`,
`q(κ) = (κ/32, 1/2)`, read in the disc, is sc-smooth on `{(λ, x) | λ ∈ (−1, 1)}`. -/
theorem p1nsi_rd_witness (i : Fin A.nd) :
    IsScSmooth (E := (ScBanach.const ℝ).prod (s2SecSc hA δ h0 hmono)) (F := ScBanach.const E2)
      (famDom (s2SecSc hA δ h0 hmono) (p1emV (ball (0 : ℝ) 1) 0))
      (p1nsiRd hA δ h0 hmono i p1emWq 0) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  exact p1nsi_rd_isScSmooth hA δ h0 hmono i isOpen_ball 0 h1 (by norm_num) h2 h3

end Main

end GWMemoir
