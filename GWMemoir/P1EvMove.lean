import GWMemoir.P1TripEv
import GWMemoir.Cor255Emb
import Polyfold.Chapter3.ParamPerturbation

/-!
# The evaluation at a moving point of a disc block

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth) and the corollary after Theorem 2.55 (p. 57), on the tree charts
`C : NTChart T c` (`GWMemoir.NTSec`) with the parameter domain `p1trcDom Λ₀ κ₀ U`
(`GWMemoir.P1TripCRAbs`): `(λ, a, x)`, `κ = κ₀ + λ ∈ Λ₀`, `x ∈ E_c`.

## The statement

Take a disc `i` of the atlas `C.A` and a family of points `q : Λ → ℝ × ℝ` in the strip
coordinates of the disc, `C^∞` on an open `Λ₀`, with `|q(κ) − q₀| < ρ` for `κ ∈ Λ₀` and the
square `|p − q₀| < 2ρ` inside the disc `discD` (`r² < 1/8`).  Let `y(κ)` be the point of `S` at
`q(κ)`.  Then

* **`p1em_rd_isScSmooth`**: `(λ, a, x) ↦ Γ η_x(y(κ₀ + λ))`, the section read in the
  trivialization of the disc (`Γ` the tangent coordinate change of `S²` to the chart at
  `c(zᵢ)`, as in the disc representatives `discRep`), is sc-smooth on `p1trcDom Λ₀ κ₀ U`;
* **`p1em_mov_isScSmooth`**: if `c` is constant along the points `y(κ)`, the moving evaluation
  `p1teMov` itself is sc-smooth, i.e. the named input `P1TripEvMovSc` holds for every family of
  points `p` which agrees with `y` on `Λ₀`.

## Proof

In the coordinates `x = κ(p)` of the corollary after Theorem 2.55 (`rpD_κ`, `rpD_ι`), the
translations `φ_λ(x) = x + κ(q(κ₀ + λ)) − κ(q₀)` form a smooth family of embeddings of a square
around `κ(q₀)` into a larger one (`p1em_embFamily`); with `K = {κ(q₀)}` the operators
`T(λ) u = b · (u ∘ χ φ_λ)` of `GWMemoir.Cor255` (`c255_T`) form a family in the class
`IsScFam n` for every `n` (`c255_isScFam_T`), so `(λ, u) ↦ T(λ) u` is sc-smooth on
`H^{3+m,δ_m}(ℝ × S¹)` (`IsScFam.isSck`).  The disc blocks `x_{i,k}` of `x ∈ E_c` are an
sc-operator of `(λ, a, x)` (`p1emG`).  Every `u ∈ H^{3,δ}` has a continuous representative
(`exists_continuous_rep`), and the value of that representative at a point of the open strip is
a continuous linear form (`p1emEv`); at `q₀` it reads `T(λ) u` as `b(q₀) u(ψ_λ(q₀)) = u(q(κ))`
(`p1em_ev_T`).  On the disc the representative of the block is `discCut · Γ η`
(`p1emRep_block`), and `discCut > 0` there; so the read section is
`discCut(q(κ))⁻¹ · Σₖ ev_{q₀}(T(λ) x_{i,k}) eₖ`, a product of an sc-smooth scalar of `λ` and a
composition of sc-smooth maps.

## Witness

`p1em_witness_hyp`, `p1em_witness`: for every chart and every disc, the points
`q(κ) = (κ/32, 1/2)`, `κ ∈ (−1, 1)`, which move, satisfy the hypotheses with `q₀ = (0, 1/2)`,
`ρ = 1/16`.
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

/-! ## 1. The value at a point of the strip -/

section Ev

variable {d : ℝ} {hd : 0 ≤ d}

/-- **The continuous representative** of `w ∈ H^{3,d}(ℝ × S¹)` (Sobolev embedding,
`exists_continuous_rep`). -/
def p1emRep (w : H 3 hd) : ℝ × ℝ → ℝ :=
  (exists_continuous_rep (inclL hd hd (by norm_num : 2 ≤ 3) le_rfl w)).choose

lemma p1emRep_spec (w : H 3 hd) :
    Continuous (p1emRep w) ∧ (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] p1emRep w ∧
      ∀ x, |p1emRep w x| ≤ 3 * ‖w‖ := by
  obtain ⟨h1, h2, h3⟩ :=
    (exists_continuous_rep (inclL hd hd (by norm_num : 2 ≤ 3) le_rfl w)).choose_spec
  exact ⟨h1, h2, fun x => (h3 x).trans (by gcongr; exact norm_inclL_le hd hd _ le_rfl w)⟩

/-- **The representative is every continuous representative on an open subset of the strip.** -/
lemma p1emRep_eq (w : H 3 hd) {h : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUs : U ⊆ openStrip) (hh : ContinuousOn h U) (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] h)
    {y : ℝ × ℝ} (hy : y ∈ U) : p1emRep w y = h y := by
  obtain ⟨hg, hwg, -⟩ := p1emRep_spec w
  have hae : h =ᵐ[(volume : Measure (ℝ × ℝ)).restrict U] p1emRep w := by
    have h1 : h =ᵐ[cyl] p1emRep w := hw.symm.trans hwg
    rw [cyl_eq_restrict] at h1
    exact ae_restrict_of_ae_restrict_of_subset (hUs.trans openStrip_sub) h1
  exact (Measure.eqOn_open_of_ae_eq hae hU hh hg.continuousOn hy).symm

/-- **The evaluation at a point `y` of the open strip**, `w ↦ w(y)`, a continuous linear form on
`H^{3,d}(ℝ × S¹)` (`|w(y)| ≤ 3 ‖w‖`). -/
def p1emEv (y : ℝ × ℝ) (hy : y ∈ openStrip) : H 3 hd →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => p1emRep w y
      map_add' := fun a b => by
        have ha := p1emRep_spec a
        have hb := p1emRep_spec b
        refine p1emRep_eq (a + b) isOpen_openStrip subset_rfl (ha.1.add hb.1).continuousOn ?_ hy
        filter_upwards [val_add_ae a b, ha.2.1, hb.2.1] with x h1 h2 h3
        rw [h1, h2, h3]; rfl
      map_smul' := fun r a => by
        have ha := p1emRep_spec a
        refine p1emRep_eq (r • a) isOpen_openStrip subset_rfl
          (ha.1.const_smul r).continuousOn ?_ hy
        filter_upwards [val_smul_ae r a, ha.2.1] with x h1 h2
        rw [h1, h2]; rfl }
    3 (fun w => by rw [Real.norm_eq_abs]; exact (p1emRep_spec w).2.2 y)

lemma p1emEv_apply (y : ℝ × ℝ) (hy : y ∈ openStrip) (w : H 3 hd) :
    p1emEv y hy w = p1emRep w y := rfl

end Ev

/-! ## 2. The translations in the coordinates of the corollary -/

section Transl

/-- `ι(x + κ(a) − κ(b)) = ι(x) + a − b`. -/
lemma p1em_ι_add (x a b : ℝ × ℝ) : rpD_ι (x + (rpD_κ a - rpD_κ b)) = rpD_ι x + (a - b) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [rpD_ι, rpD_κ, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

lemma p1em_band_of_mem {x : ℝ × ℝ} (hx : rpD_ι x ∈ openStrip) : x ∈ c255_band := by
  obtain ⟨-, h1, h2⟩ := hx
  simp only [rpD_ι] at h1 h2
  constructor <;> linarith

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The translations `φ_λ(x) = x + κ(q(κ₀ + λ)) − κ(q₀)`. -/
def p1emφ (q : Λ → ℝ × ℝ) (κ₀ : Λ) (q₀ : ℝ × ℝ) (z : Λ × (ℝ × ℝ)) : ℝ × ℝ :=
  z.2 + (rpD_κ (q (κ₀ + z.1)) - rpD_κ q₀)

/-- The parameters `λ` with `κ₀ + λ ∈ Λ₀`. -/
def p1emV (Λ₀ : Set Λ) (κ₀ : Λ) : Set Λ := (fun l => κ₀ + l) ⁻¹' Λ₀

/-- The square `|ι(x) − q₀| < r` in the coordinates of the corollary. -/
def p1emO (q₀ : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := rpD_ι ⁻¹' ball q₀ r

lemma p1emO_isOpen (q₀ : ℝ × ℝ) (r : ℝ) : IsOpen (p1emO q₀ r) :=
  isOpen_ball.preimage rpD_contDiff_ι.continuous

lemma p1emO_sub_band {q₀ : ℝ × ℝ} {r : ℝ} (hD : ball q₀ r ⊆ discD) : p1emO q₀ r ⊆ c255_band :=
  fun _ hx => p1em_band_of_mem (discD_sub (hD hx))

lemma fderiv_add_const_det (v x : ℝ × ℝ) :
    (fderiv ℝ (fun x : ℝ × ℝ => x + v) x).det ≠ 0 := by
  rw [fderiv_add_const, fderiv_fun_id]
  simp [ContinuousLinearMap.det]

/-- **The translations are a smooth family of embeddings** of the square `|ι(x) − q₀| < ρ` into
the square `|ι(x) − q₀| < 2ρ`. -/
theorem p1em_embFamily {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ) {q : Λ → ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ)
    (hD : ball q₀ (2 * ρ) ⊆ discD) :
    c255_EmbFamily (p1emV Λ₀ κ₀) (p1emO q₀ (2 * ρ)) (p1emO q₀ ρ) (p1emφ q κ₀ q₀) where
  isOpen := hΛ.preimage (continuous_const.add continuous_id)
  isOpen_O := p1emO_isOpen q₀ _
  isOpen_O' := p1emO_isOpen q₀ _
  sub_O := p1emO_sub_band hD
  sub_O' := by
    refine fun x hx => p1emO_sub_band hD ?_
    refine ball_subset_ball ?_ hx
    have : 0 ≤ ρ := by
      by_contra h
      exact absurd (hx : dist (rpD_ι x) q₀ < ρ) (not_lt.2 (dist_nonneg.trans' (by linarith)))
    linarith
  smooth := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Λ × (ℝ × ℝ) => q (κ₀ + z.1))
        (p1emV Λ₀ κ₀ ×ˢ (p1emO q₀ ρ)) :=
      hq.comp (contDiffOn_const.add contDiffOn_fst) fun z hz => hz.1
    exact contDiffOn_snd.add ((rpD_contDiff_κ.comp_contDiffOn h1).sub contDiffOn_const)
  mapsTo l hl x hx := by
    change dist (rpD_ι (x + (rpD_κ (q (κ₀ + l)) - rpD_κ q₀))) q₀ < 2 * ρ
    rw [p1em_ι_add, dist_eq_norm]
    have h1 : dist (rpD_ι x) q₀ < ρ := hx
    have h2 := hqρ _ hl
    rw [dist_eq_norm] at h1 h2
    calc ‖rpD_ι x + (q (κ₀ + l) - q₀) - q₀‖ = ‖(rpD_ι x - q₀) + (q (κ₀ + l) - q₀)‖ := by
          congr 1; abel
      _ ≤ ‖rpD_ι x - q₀‖ + ‖q (κ₀ + l) - q₀‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  injOn l _ x _ x' _ h := add_right_cancel h
  det_ne l _ x _ := by
    change (fderiv ℝ (fun x => x + (rpD_κ (q (κ₀ + l)) - rpD_κ q₀)) x).det ≠ 0
    exact fderiv_add_const_det _ x

end Transl

/-! ## 3. The disc blocks as an sc-operator -/

section Blocks

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The coordinates `k` of a disc block: `∏ₖ H^{3+m,δ_m}(ℝ × S¹)`. -/
abbrev p1emB : ScBanach := finPiSc fun _ : Fin (Module.finrank ℝ E2) => Zs C.δ C.h0 C.hmono 3

/-- The disc blocks `(x_{i,k})_k` of a tuple of blocks at level `m`. -/
def p1emBl (i : Fin C.A.nd) (m : ℕ) : (blocks C.A C.δ C.h0 C.hmono) m →L[ℝ] (p1emB C) m :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin C.A.nd × Fin (Module.finrank ℝ E2) => (Neck.scCyl C.δ C.h0 C.hmono) m)
      (i, k)).comp
    (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : Fin C.A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl C.δ C.h0 C.hmono) m)
      ((finPiSc fun _ : Fin C.A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC C.δ C.h0 C.hmono) m))

/-- The inclusion `(E_c)_m → (blocks)_m`. -/
def p1emIn (m : ℕ) : (ntEuSc C) m →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) m :=
  ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) m).subtypeL

/-- **The disc block `i` as an sc-operator**: `(λ, a, x) ↦ (λ, (x_{i,k})_k)`. -/
def p1emG (i : Fin C.A.nd) :
    ScOperator (parDom (Λ × V) (ntEuSc C)) ((ScBanach.const Λ).prod (p1emB C)) where
  lvl m := (ContinuousLinearMap.fst ℝ Λ V ∘L ContinuousLinearMap.fst ℝ (Λ × V) ((ntEuSc C) m)).prod
    (p1emBl C i m ∘L p1emIn C m ∘L ContinuousLinearMap.snd ℝ (Λ × V) ((ntEuSc C) m))
  incl_comm _ _ := rfl

lemma p1emG_apply (i : Fin C.A.nd) (z : (parDom (Λ × V) (ntEuSc C)) 0) :
    p1emG C (Λ := Λ) (V := V) i 0 z = (z.1.1, fun k => discBlock z.2.1 i k) := rfl

/-- `w ↦ Σₖ w_k(q₀) eₖ` on the coordinates of a disc block. -/
def p1emL (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) : (p1emB C) 0 →L[ℝ] E2 :=
  ∑ k : Fin (Module.finrank ℝ E2),
    ((p1emEv q₀ hq₀).comp (ContinuousLinearMap.proj k)).smulRight (Module.finBasis ℝ E2 k)

lemma p1emL_apply (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) (w : (p1emB C) 0) :
    p1emL C q₀ hq₀ w = ∑ k, p1emEv q₀ hq₀ (w k) • Module.finBasis ℝ E2 k := by
  simp [p1emL]
  rfl

theorem p1emL_isScSmooth (q₀ : ℝ × ℝ) (hq₀ : q₀ ∈ openStrip) :
    IsScSmooth (E := p1emB C) (F := ScBanach.const E2) univ (p1emL C q₀ hq₀) :=
  IsScSmooth.of_contDiffOn_levels_finiteDimensional_text (isScDomain_univ _) fun l =>
    ((p1emL C q₀ hq₀).comp ((p1emB C).toBase l)).contDiff.contDiffOn

end Blocks

/-! ## 4. The value of the reparametrized block at the fixed point -/

section RepT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

/-- **The fixed evaluation of `T(v) u = b · (u ∘ χ φ_v)`** at a point `y` with `κ(y) ∈ K` is the
value of `u` at `ι(φ_v(κ(y)))`. -/
theorem p1em_ev_T (hF : c255_EmbFamily V O O' φ) (Cut : c255_Cut O' K) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {v : W} (hv : v ∈ V) {y : ℝ × ℝ}
    (hy : y ∈ openStrip) (hyK : rpD_κ y ∈ K) (u : (Zs δ h0 hmono 3) 0) :
    p1emEv y hy (c255_T hF Cut 3 δ h0 hmono v 0 u) = p1emRep u (rpD_ι (φ (v, rpD_κ y))) := by
  set D := rp255_cc (c255_isCompact_Kt Cut) (c255_Kt_sub Cut hF.sub_O') (c255_cond (C := Cut) hF hv)
  have h1 := c255_coeFn_T (hF := hF) (C := Cut) (h0 := h0) (hmono := hmono) hv 0 u
  have h2 : (fun x => c255_bt Cut x * (H.val u : ℝ × ℝ → ℝ) (D.ψ x)) =ᵐ[cyl]
      fun x => c255_bt Cut x * p1emRep u (D.ψ x) :=
    ChartChange.comp_congr (D := D) (c255_tsupport_bt Cut) (p1emRep_spec u).2.1
  have hc : Continuous fun x => c255_bt Cut x * p1emRep u (c255_ψ Cut φ v x) :=
    (c255_contDiff_bt Cut).continuous.mul
      ((p1emRep_spec u).1.comp (c255_contDiff_ψ (C := Cut) hF hv).continuous)
  refine (p1emRep_eq (hd := δ_nonneg δ h0 hmono 0) (c255_T hF Cut 3 δ h0 hmono v 0 u)
    isOpen_openStrip subset_rfl hc.continuousOn (h1.trans h2) hy).trans ?_
  have e1 : c255_bt Cut y = 1 := by
    simp only [c255_bt]
    exact Cut.b_one _ hyK
  have e2 : c255_ψ Cut φ v y = rpD_ι (φ (v, rpD_κ y)) := by
    conv_lhs => rw [← rpD_ι_κ y]
    exact c255_ψ_ι v (Cut.sub_K hyK)
  rw [e1, e2, one_mul]

end RepT

/-! ## 5. The section at a moving point of a disc -/

section Main

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- The point of `S` at the strip coordinate `p` of the disc `i` of `C.A`. -/
abbrev p1emPt (i : Fin C.A.nd) (p : ℝ × ℝ) : T.X.S := T.X.discPt (C.A.center i) (C.A.ε i) p

/-- **The section at the moving point `y = y(κ₀ + λ)`, read in the trivialization of the disc
`i`**: `(λ, a, x) ↦ Γ η_x(y)`, `Γ` the tangent coordinate change of `S²` from `c(y)` to the
chart at `c(zᵢ)` (as in `discRep`). -/
def p1emRd (i : Fin C.A.nd) (q : Λ → ℝ × ℝ) (κ₀ : Λ) : (parDom (Λ × V) (ntEuSc C)) 0 → E2 :=
  fun z => tangentCoordChange 𝓘(ℝ, E2) (c.fold (p1emPt C i (q (κ₀ + z.1.1))))
    (c.fold (C.A.center i)) (c.fold (p1emPt C i (q (κ₀ + z.1.1))))
    (p1teEv C (p1emPt C i (q (κ₀ + z.1.1))) z.2)

/-- **On the disc, the representative of the block `(i, k)` is the disc representative.** -/
lemma p1emRep_block (x : (ntEuSc C) 0) (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2))
    {p : ℝ × ℝ} (hp : p ∈ discD) :
    p1emRep (discBlock x.1 i k) p = discRep C.ntAtlas i k (p1teSec C x) p := by
  have hs := p1teSec_spec C x
  exact p1emRep_eq (discBlock x.1 i k) isOpen_discD discD_sub
    (continuousOn_discRep C.ntAtlas c.contMDiff_fold.continuous hs.1 i k) (hs.2.2.1 i k) hp

/-- **The moving point of a disc, read in the trivialization of the disc, is sc-smooth**: for a
disc `i` of `C.A`, a family of strip coordinates `q`, `C^∞` on an open `Λ₀`, with
`|q(κ) − q₀| < ρ` on `Λ₀` and the square `|p − q₀| < 2ρ` inside the disc `discD`, the map
`(λ, a, x) ↦ Γ η_x(y(κ₀ + λ))` is sc-smooth on `p1trcDom Λ₀ κ₀ U` for every open `U`. -/
theorem p1em_rd_isScSmooth (i : Fin C.A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) {q : Λ → ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) :
    IsScSmooth (E := parDom (Λ × V) (ntEuSc C)) (F := ScBanach.const E2) (p1trcDom Λ₀ κ₀ U)
      (p1emRd C i q κ₀) := by
  have hDom := p1trcDom_isScDomain (V := V) (κ₀ := κ₀) hU hΛ
  have hq₀D : q₀ ∈ discD := hD (mem_ball_self (by linarith))
  have hq₀ : q₀ ∈ openStrip := discD_sub hq₀D
  have hqD : ∀ κ ∈ Λ₀, q κ ∈ discD := fun κ hκ =>
    hD (ball_subset_ball (by linarith) (hqρ κ hκ))
  have hF := p1em_embFamily hΛ κ₀ hq hqρ hD
  have hK : ({rpD_κ q₀} : Set (ℝ × ℝ)) ⊆ p1emO q₀ ρ := by
    rintro _ rfl
    change dist (rpD_ι (rpD_κ q₀)) q₀ < ρ
    rw [rpD_ι_κ, dist_self]
    exact hρ
  set Cut := c255_cut hF.isOpen_O' isCompact_singleton hK
  set Tf : Λ → ScOperator (p1emB C) (p1emB C) := fun l =>
    rpD_diagOp (c255_T hF Cut 3 C.δ C.h0 C.hmono l) with hTf
  have hT : IsScSmooth (famDom (p1emB C) (p1emV Λ₀ κ₀)) (famMap Tf) := fun n =>
    (rpD_isScFam_diag (c255_isScFam_T hF Cut 3 C.δ C.h0 C.hmono n)).isSck hF.isOpen
  have hG : IsScSmooth (p1trcDom Λ₀ κ₀ U) (p1emG C (Λ := Λ) (V := V) i 0) :=
    (p1emG C i).isScSmooth hDom
  have hGm : MapsTo (p1emG C (Λ := Λ) (V := V) i 0) (p1trcDom Λ₀ κ₀ U)
      (famDom (p1emB C) (p1emV Λ₀ κ₀)) := fun z hz => hz.1
  have h1 := IsScSmooth.comp hDom (Neck.isScDomain_famDom hF.isOpen) hT hG hGm
  have h2 := IsScSmooth.comp hDom (isScDomain_univ _) (p1emL_isScSmooth C q₀ hq₀) h1
    (mapsTo_univ _ _)
  -- the scalar `discCut(q(κ₀ + λ))⁻¹`
  set a : (parDom (Λ × V) (ntEuSc C)) 0 → ℝ := fun z => (discCut (q (κ₀ + z.1.1)))⁻¹ with ha_def
  have ha : IsScSmooth (F := ScBanach.const ℝ) (p1trcDom Λ₀ κ₀ U) a := by
    refine IsScSmooth.of_contDiffOn_levels_finiteDimensional_text hDom fun l => ?_
    have e : a ∘ (parDom (Λ × V) (ntEuSc C)).toBase l =
        (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) ∘ (fun z => z.1.1) := by
      funext z
      exact congrArg (fun t : Λ × V => (discCut (q (κ₀ + t.1)))⁻¹) (p1te_toBase_fst C l z)
    rw [e]
    have hs : ContDiffOn ℝ ∞ (fun l' : Λ => (discCut (q (κ₀ + l')))⁻¹) (p1emV Λ₀ κ₀) :=
      ContDiffOn.inv (contDiff_discCut.comp_contDiffOn
        (hq.comp (contDiffOn_const.add contDiffOn_id) fun l hl => hl))
        fun l hl => (discCut_pos (hqD _ hl)).ne'
    refine (hs.of_le (natCast_add_one_le_infty l)).comp
      ((ContinuousLinearMap.fst ℝ Λ V).contDiff.comp contDiff_fst).contDiffOn ?_
    intro z hz
    have h := ((ScBanach.mem_lvlSet (E := parDom (Λ × V) (ntEuSc C))).1 hz).1
    change κ₀ + ((parDom (Λ × V) (ntEuSc C)).toBase l z).1.1 ∈ Λ₀ at h
    rw [p1te_toBase_fst] at h
    exact h
  refine (IsScSmooth.smul hDom ha h2).congr hDom fun z hz => ?_
  -- the identity
  have hκ : κ₀ + z.1.1 ∈ Λ₀ := hz.1
  have hl : z.1.1 ∈ p1emV Λ₀ κ₀ := hκ
  have hyK : rpD_κ q₀ ∈ ({rpD_κ q₀} : Set (ℝ × ℝ)) := rfl
  have hφ : p1emφ q κ₀ q₀ (z.1.1, rpD_κ q₀) = rpD_κ (q (κ₀ + z.1.1)) := by
    simp only [p1emφ, add_sub_cancel]
  set w := p1emRd C i q κ₀ z with hw
  have hk : ∀ k, p1emEv q₀ hq₀ (c255_T hF Cut 3 C.δ C.h0 C.hmono z.1.1 0
      (discBlock z.2.1 i k)) = discCut (q (κ₀ + z.1.1)) * crd k w := fun k => by
    refine (p1em_ev_T hF Cut C.δ C.h0 C.hmono hl hq₀ hyK (discBlock z.2.1 i k)).trans ?_
    rw [hφ, rpD_ι_κ]
    exact (p1emRep_block C z.2 i k (hqD _ hκ)).trans rfl
  change a z • p1emL C q₀ hq₀ (fun k => c255_T hF Cut 3 C.δ C.h0 C.hmono z.1.1 0
    (discBlock z.2.1 i k)) = w
  erw [p1emL_apply]
  simp only [hk]
  have hc0 : discCut (q (κ₀ + z.1.1)) ≠ 0 := (discCut_pos (hqD _ hκ)).ne'
  rw [Finset.smul_sum]
  conv_rhs => rw [← (Module.finBasis ℝ E2).sum_repr w]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ha_def]
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rfl

/-- **The moving evaluation is sc-smooth where `c` is constant along the moving point**: under
the hypotheses of `p1em_rd_isScSmooth`, for every family of points `p` with `p(κ) = y(κ)` and
`c(p(κ)) = b` for `κ ∈ Λ₀`, the named input `P1TripEvMovSc` holds:
`(λ, a, x) ↦ η_x(p(κ₀ + λ))` is sc-smooth on `p1trcDom Λ₀ κ₀ U`. -/
theorem p1em_mov_isScSmooth (i : Fin C.A.nd) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) (κ₀ : Λ)
    {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) {q : Λ → ℝ × ℝ}
    (hq : ContDiffOn ℝ ∞ q Λ₀) {q₀ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hqρ : ∀ κ ∈ Λ₀, dist (q κ) q₀ < ρ) (hD : ball q₀ (2 * ρ) ⊆ discD) {p : Λ → T.X.S}
    (hp : ∀ κ ∈ Λ₀, p κ = p1emPt C i (q κ)) {b : S2} (hb : ∀ κ ∈ Λ₀, c.fold (p κ) = b) :
    P1TripEvMovSc C Λ₀ κ₀ U p := by
  have hDom := p1trcDom_isScDomain (V := V) (κ₀ := κ₀) hU hΛ
  have h := p1em_rd_isScSmooth C i hΛ κ₀ hU hq hρ hqρ hD
  set M : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) (c.fold (C.A.center i)) b b with hM_def
  have hM : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const E2) univ M :=
    isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) M.contDiff.contDiffOn
  refine (hM.comp hDom (isScDomain_univ _) h (mapsTo_univ _ _)).congr hDom fun z hz => ?_
  have hκ : κ₀ + z.1.1 ∈ Λ₀ := hz.1
  have hqD : q (κ₀ + z.1.1) ∈ discD := hD (ball_subset_ball (by linarith) (hqρ _ hκ))
  have hsrc := (C.ntAtlas.disc_chart i _ hqD).2
  change c.fold (p1emPt C i (q (κ₀ + z.1.1))) ∈
    (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source at hsrc
  rw [← hp _ hκ, hb _ hκ] at hsrc
  change M (p1emRd C i q κ₀ z) = p1teEv C (p (κ₀ + z.1.1)) z.2
  simp only [p1emRd]
  rw [← hp _ hκ, hb _ hκ, hM_def]
  exact tcc_inv hsrc _

/-! ## 6. A witness -/

/-- The points `q(κ) = (κ/32, 1/2)`. -/
def p1emWq (κ : ℝ) : ℝ × ℝ := (κ / 32, 1 / 2)

/-- **The hypotheses of `p1em_rd_isScSmooth` are met by a moving point**: `q(κ) = (κ/32, 1/2)`
on `Λ₀ = (−1, 1)`, with `q₀ = (0, 1/2)` and `ρ = 1/16`; `q` is not constant. -/
theorem p1em_witness_hyp :
    ContDiffOn ℝ ∞ p1emWq (ball 0 1) ∧
      (∀ κ ∈ ball (0 : ℝ) 1, dist (p1emWq κ) (0, 1 / 2) < 1 / 16) ∧
      ball ((0, 1 / 2) : ℝ × ℝ) (2 * (1 / 16)) ⊆ discD ∧ p1emWq (1 / 2) ≠ p1emWq 0 := by
  refine ⟨((contDiff_id.div_const 32).prodMk contDiff_const).contDiffOn, fun κ hκ => ?_,
    fun x hx => ?_, fun h => ?_⟩
  · rw [mem_ball, Real.dist_eq, sub_zero] at hκ
    rw [p1emWq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    exact max_lt (by linarith) (by norm_num)
  · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hx
    obtain ⟨h1, h2⟩ := hx
    have h1' := abs_lt.1 h1
    have h2' := abs_lt.1 h2
    change x.1 ^ 2 + (x.2 - 1 / 2) ^ 2 < 1 / 8
    nlinarith
  · have := congrArg Prod.fst h
    simp [p1emWq] at this

/-- **Witness**: for every chart, every disc, every finite-dimensional `V` and every open `U`,
the section at the moving point `y(κ)`, `q(κ) = (κ/32, 1/2)`, read in the disc, is sc-smooth on
`p1trcDom (−1, 1) 0 U`. -/
theorem p1em_witness (i : Fin C.A.nd) {U : Set ((parDom V (ntEuSc C)) 0)} (hU : IsOpen U) :
    IsScSmooth (E := parDom (ℝ × V) (ntEuSc C)) (F := ScBanach.const E2)
      (p1trcDom (ball (0 : ℝ) 1) 0 U) (p1emRd C i p1emWq 0) := by
  obtain ⟨h1, h2, h3, -⟩ := p1em_witness_hyp
  exact p1em_rd_isScSmooth C i isOpen_ball 0 hU h1 (by norm_num) h2 h3

end Main

end GWMemoir
