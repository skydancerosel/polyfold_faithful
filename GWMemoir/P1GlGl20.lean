import GWMemoir.P1GlGl19
import GWMemoir.P1NSmInv25

/-!
# The model at a smooth centre: the section at a moving point of a disc

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75: transitions between gluing charts at glued points) and Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth), for genus `0`, three marked points and `Q = S²`.

The inverse of the one-node chart into the model at a smooth centre `C` (`P1ggCentre`, map `u`,
atlas `A` of `u`) reads the gluing parameter from the point `y♯` where `ex(u, ξ)` takes a given
value; the equation for `y♯` evaluates `ξ` at a moving point.  This file gives the moving
evaluation on the section space `C.W = H^{3,δ₀}(S², u*TS²)`, as `GWMemoir.P1NSmInv2` does at
`u = id`:

* `p1g20Sec C x`: the continuous section along `u` represented by `x ∈ C.W` (`p1g20Sec_spec`),
  unique (`p1g20Sec_eq`), linear (`p1g20Sec_add`, `p1g20Sec_smul`, `p1g20Sec_sub`);
* `p1g20G C i`: the disc block `i` as an sc-operator `(λ, x) ↦ (λ, (x_{i,k})_k)`;
* `p1g20Rd C i q κ₀ (λ, x) = Γ_{u(y) → u(z_i)} ξ_x(y)`, `y` the point at the strip coordinate
  `q(κ₀ + λ)` of the disc `i`;
* **`p1g20_rd_isScSmooth`**: for strip coordinates `q`, `C^∞` on an open `Λ₀`, with
  `|q(κ) − q₀| < ρ` and the square `|p − q₀| < 2ρ` inside the disc, the moving evaluation is
  sc-smooth on `{(λ, x) | κ₀ + λ ∈ Λ₀}` (the proof of `p1nsi_rd_isScSmooth`).

## Witness

`p1g20_rd_witness`: for every disc of every centre, the moving points `q(κ) = (κ/32, 1/2)`,
`κ ∈ (−1, 1)`.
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

/-! ## 1. The continuous representative -/

section Sec

variable (C : P1ggCentre)

/-- **The continuous section along `u` represented by a point of the model.** -/
def p1g20Sec (x : C.W 0) : Section E2 sphere3 :=
  (S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x).choose

lemma p1g20Sec_spec (x : C.W 0) : IsContSection C.u (p1g20Sec C x) ∧ IsRep (p1g20Sec C x) x.1 :=
  (S2Deg.deg_exists_rep C.hu C.hA C.δ C.h0 C.hmono x).choose_spec

variable {C}

lemma p1g20Sec_eq {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1) : p1g20Sec C x = η :=
  p1g10_rep_eq C.hu C.hA (p1g20Sec_spec C x).1 (p1g20Sec_spec C x).2 hc hr

lemma p1g20Sec_add (x x' : C.W 0) : p1g20Sec C (x + x') = p1g20Sec C x + p1g20Sec C x' := by
  have h := p1g20Sec_spec C x
  have h' := p1g20Sec_spec C x'
  exact p1g20Sec_eq (h.1.add h'.1) (h.2.add h'.2)

lemma p1g20Sec_smul (c : ℝ) (x : C.W 0) : p1g20Sec C (c • x) = c • p1g20Sec C x := by
  have h := p1g20Sec_spec C x
  exact p1g20Sec_eq (h.1.smul c) (h.2.smul c)

lemma p1g20Sec_sub (x x' : C.W 0) : p1g20Sec C (x - x') = p1g20Sec C x - p1g20Sec C x' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ x', p1g20Sec_add, p1g20Sec_smul, neg_one_smul,
    ← sub_eq_add_neg]

lemma p1g20Sec_zero : p1g20Sec C 0 = 0 := by
  have h := p1g20Sec_smul (C := C) 0 0
  rwa [zero_smul, zero_smul] at h

end Sec

/-! ## 2. The disc blocks -/

section Blocks

variable (C : P1ggCentre) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

/-- The disc blocks `(x_{i,k})_k` of a tuple of blocks of the centre at level `m`. -/
def p1g20Bl (i : Fin C.A.nd) (m : ℕ) :
    (blocks C.A C.δ C.h0 C.hmono) m →L[ℝ] (p1nsiB C.δ C.h0 C.hmono) m :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin C.A.nd × Fin (Module.finrank ℝ E2) => (Neck.scCyl C.δ C.h0 C.hmono) m)
      (i, k)).comp
    (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : Fin C.A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl C.δ C.h0 C.hmono) m)
      ((finPiSc fun _ : Fin C.A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC C.δ C.h0 C.hmono) m))

/-- The inclusion of the sections into the blocks on level `m`. -/
def p1g20In (m : ℕ) : C.W m →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) m :=
  ((blocks C.A C.δ C.h0 C.hmono).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) m).subtypeL

/-- **The disc block `i` as an sc-operator**: `(λ, x) ↦ (λ, (x_{i,k})_k)`. -/
def p1g20G (i : Fin C.A.nd) :
    ScOperator ((ScBanach.const Λ).prod C.W) ((ScBanach.const Λ).prod (p1nsiB C.δ C.h0 C.hmono)) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ (C.W m)).prod
    (p1g20Bl C i m ∘L p1g20In C m ∘L ContinuousLinearMap.snd ℝ Λ (C.W m))
  incl_comm _ _ := rfl

/-- **On the disc, the representative of the block `(i, k)` is the disc representative** of the
continuous section `ξ_x`. -/
lemma p1g20_rep_block (x : C.W 0) (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) {p : ℝ × ℝ}
    (hp : p ∈ discD) :
    p1emRep (discBlock x.1 i k) p = discRep C.A i k (p1g20Sec C x) p := by
  have hs := p1g20Sec_spec C x
  exact p1emRep_eq (discBlock x.1 i k) isOpen_discD discD_sub
    (continuousOn_discRep C.A C.hu.continuous hs.1 i k) (hs.2.1 i k) hp

lemma p1g20_toBase_fst (l : ℕ) (z : ((ScBanach.const Λ).prod C.W) l) :
    (((ScBanach.const Λ).prod C.W).toBase l z).1 = z.1 := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

end Blocks

/-! ## 3. The section at a moving point of a disc -/

section Main

variable (C : P1ggCentre) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

/-- The point of `S²` at the strip coordinate `p` of the disc `i` of the centre. -/
abbrev p1g20Pt (i : Fin C.A.nd) (p : ℝ × ℝ) : sphere3.S :=
  sphere3.discPt (C.A.center i) (C.A.ε i) p

/-- **The section at the moving point `y = y(κ₀ + λ)`, read in the trivialization of the disc
`i`**: `(λ, x) ↦ Γ_{u(y) → u(z_i)} ξ_x(y)`. -/
def p1g20Rd (i : Fin C.A.nd) (q : Λ → ℝ × ℝ) (κ₀ : Λ) :
    ((ScBanach.const Λ).prod C.W) 0 → E2 :=
  fun z => tangentCoordChange 𝓘(ℝ, E2) (C.u (p1g20Pt C i (q (κ₀ + z.1))))
    (C.u (C.A.center i)) (C.u (p1g20Pt C i (q (κ₀ + z.1))))
    (p1g20Sec C z.2 (p1g20Pt C i (q (κ₀ + z.1))))

/-- **The section at a moving point of a disc, read in the disc, is sc-smooth.** -/
theorem p1g20_rd_isScSmooth (i : Fin C.A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {q : Λ → ℝ × ℝ} (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (E := (ScBanach.const Λ).prod C.W) (F := ScBanach.const E2)
      (famDom C.W (p1emV Λ₀ κ₀)) (p1g20Rd C i q κ₀) := by
  have hF := p1em_embFamily hΛ κ₀ hq hqρ hD
  have hDom : IsScDomain ((ScBanach.const Λ).prod C.W) (famDom C.W (p1emV Λ₀ κ₀)) :=
    Neck.isScDomain_famDom hF.isOpen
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
  set Tf : Λ → ScOperator (p1nsiB C.δ C.h0 C.hmono) (p1nsiB C.δ C.h0 C.hmono) := fun l =>
    rpD_diagOp (c255_T hF Cut 3 C.δ C.h0 C.hmono l) with hTf
  have hT : IsScSmooth (famDom (p1nsiB C.δ C.h0 C.hmono) (p1emV Λ₀ κ₀)) (famMap Tf) := fun n =>
    (rpD_isScFam_diag (c255_isScFam_T hF Cut 3 C.δ C.h0 C.hmono n)).isSck hF.isOpen
  have hG : IsScSmooth (famDom C.W (p1emV Λ₀ κ₀)) (p1g20G C (Λ := Λ) i 0) :=
    (p1g20G C i).isScSmooth hDom
  have hGm : MapsTo (p1g20G C (Λ := Λ) i 0) (famDom C.W (p1emV Λ₀ κ₀))
      (famDom (p1nsiB C.δ C.h0 C.hmono) (p1emV Λ₀ κ₀)) := fun z hz => hz
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hF.isOpen) hT hG hGm
  have h2 := IsScSmooth.comp hDom (isScDomain_univ _)
    (p1nsiL_isScSmooth C.δ C.h0 C.hmono q₀ hq₀) h1 (mapsTo_univ _ _)
  set a : ((ScBanach.const Λ).prod C.W) 0 → ℝ :=
    fun z => (discCut (q (κ₀ + z.1)))⁻¹ with ha_def
  have ha : IsScSmooth (F := ScBanach.const ℝ) (famDom C.W (p1emV Λ₀ κ₀)) a := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hDom fun l => ?_
    have e : a ∘ ((ScBanach.const Λ).prod C.W).toBase l =
        (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) ∘ (fun z => z.1) := by
      funext z
      exact congrArg (fun t : Λ => (discCut (q (κ₀ + t)))⁻¹) (p1g20_toBase_fst C l z)
    rw [e]
    have hs : ContDiffOn ℝ ∞ (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) (p1emV Λ₀ κ₀) :=
      ContDiffOn.inv (contDiff_discCut.comp_contDiffOn
        (hq.comp (contDiffOn_const.add contDiffOn_id) fun l hl => hl))
        fun l hl => (discCut_pos (hqD _ hl)).ne'
    refine (hs.of_le (natCast_add_one_le_infty l)).comp contDiff_fst.contDiffOn ?_
    intro z hz
    have h := (ScBanach.mem_lvlSet (E := (ScBanach.const Λ).prod C.W)).1 hz
    change κ₀ + (((ScBanach.const Λ).prod C.W).toBase l z).1 ∈ Λ₀ at h
    rw [p1g20_toBase_fst] at h
    exact h
  refine (IsScSmooth.smul hDom ha h2).congr hDom fun z hz => ?_
  have hκ : κ₀ + z.1 ∈ Λ₀ := hz
  have hl : z.1 ∈ p1emV Λ₀ κ₀ := hκ
  have hyK : rpD_κ q₀ ∈ ({rpD_κ q₀} : Set (ℝ × ℝ)) := rfl
  have hφ : p1emφ q κ₀ q₀ (z.1, rpD_κ q₀) = rpD_κ (q (κ₀ + z.1)) := by
    simp only [p1emφ, add_sub_cancel]
  set w := p1g20Rd C i q κ₀ z with hw
  have hk : ∀ k, p1emEv q₀ hq₀ (c255_T hF Cut 3 C.δ C.h0 C.hmono z.1 0 (discBlock z.2.1 i k)) =
      discCut (q (κ₀ + z.1)) * crd k w := fun k => by
    refine (p1em_ev_T hF Cut C.δ C.h0 C.hmono hl hq₀ hyK (discBlock z.2.1 i k)).trans ?_
    rw [hφ, rpD_ι_κ]
    exact (p1g20_rep_block C z.2 i k (hqD _ hκ)).trans rfl
  change a z • p1nsiL C.δ C.h0 C.hmono q₀ hq₀ (fun k => c255_T hF Cut 3 C.δ C.h0 C.hmono z.1 0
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

/-- **Witness**: for every disc of every centre, the section at the moving point `y(κ)`,
`q(κ) = (κ/32, 1/2)`, read in the disc, is sc-smooth on `{(λ, x) | λ ∈ (−1, 1)}`. -/
theorem p1g20_rd_witness (i : Fin C.A.nd) :
    IsScSmooth (E := (ScBanach.const ℝ).prod C.W) (F := ScBanach.const E2)
      (famDom C.W (p1emV (ball (0 : ℝ) 1) 0)) (p1g20Rd C i p1emWq 0) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  exact p1g20_rd_isScSmooth C i isOpen_ball 0 h1 (by norm_num) h2 h3

end Main

end GWMemoir
