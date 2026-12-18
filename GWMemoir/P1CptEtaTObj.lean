import GWMemoir.P1CptEtaT
import GWMemoir.P1TripOne

/-!
# The configurations of a `T`-domain are marked values of the uniformizer at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70) and Proposition 3.12 (p. 69), for Theorem 1.12, toward Gromov compactness for
`Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan, the charts at `D₁₂₃`).

**`p1cet_T_ev`** (on `twoSpheres`, for an atlas with the standard neck charts, gluing charts, the
stabilization point in a disc and necks starting at `s₀ ≥ 0`, weights with `δ₀ < 2π`): for
`r > 0` there is `ε > 0` such that for every configuration `p` of the inversion domain
`P1cptTGood s λ` (`λ ≠ 0`) with inverted gluing parameter `|a| < ε` the point
`x(a) = (a, π_a τ(c(a)))` lies in `O_r`, its section vanishes at `inl e₀`, and for every
`κ ∈ Λ_λ` equal to the inverted cross-ratio `p1cptTK s p` and every radius `P1NFRad c r` at the
inverted centre `c = (s, s', p₁)` the object `p1TripObjF` at `x(a)` has the marked values `p`.

**`p1cet_T_obj_ev`** (on the tree chart of `GWMemoir.p1t1Unif`): the same with the point
`z = (κ - κ₀, a, π_a τ(c(a)))` of the set `O = O_T ∩ {‖a‖ < ρ}` of the uniformizer
`p1t1Unif C … Λ₀ κ₀ ρ`, for every open `Λ₀ ⊆ Λ_λ`, `κ₀ ∈ Λ₀` and `κ = p1cptTK s p ∈ Λ₀`.
It uses `P1cetEc C`: the sections of `E_{u₀}` vanishing at `inl e₀` lie in `E_c`, the converse
of `P1TripObjE0 C`; **`p1cet_exists_chart`** gives a tree chart at `D₁₂₃` with both, `s₀ = 1`,
`E_c ⊆ E_{u₀}`, and for every centre and cut-off a radius `P1NFRad` with `P1NSGSig` (the data of
`p1t1Unif`).  The region `P1cptKRegion ρ` of `p1cpt_cover_all` lies in `Λ_{ρ⁻¹}`
(`p1cpt_kappa_region_lam_inv`), an open set (`p1cet_isOpen_lam`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. On `twoSpheres` -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Every configuration of a `T`-domain with small inverted gluing parameter is the tuple of
marked values of an object at `D₁₂₃`** (`p1cet_T_ev`): for `r > 0` there is `ε > 0` such that
for every configuration `p` of `P1cptTGood s λ`, `λ ≠ 0`, with `|a| < ε`, `a = p1cptTA s λ p`,
the point `x = x(a) ∈ O_r` lies over `a`, `η_x(inl e₀) = 0`, and for every `κ ∈ Λ_λ` equal to
`p1cptTK s p` and every radius `r` of the chart at the inverted centre `c = (s, s', p₁)` the
forgetful object at `x` has the marked values `p`. -/
theorem p1cet_T_ev (hs0 : ∀ j, 0 ≤ A.s0 j) (hδ : δ 0 < 2 * Real.pi) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ {s : S2 × S2} {l : ℂ}, l ≠ 0 → ∀ {p : S2 × S2 × S2} (hp : P1cptTGood s l p),
      ‖p1cptTA s l p‖ < ε →
      ∃ x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r, x.1.1 = p1cptTA s l p ∧
        p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0 ∧
        ∀ {κ : ℂ} (h : P1TripLam l κ), κ = p1cptTK s p →
          ∀ (hR : P1NFRad hA δ h0 hmono hD ⟨p1cptTx s p, hp.1⟩ r) (i : Fin 3),
            (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked i) = p1cptV p i := by
  obtain ⟨m₁, hM⟩ := exists_etaGRad hG
  obtain ⟨ε, hε, hO⟩ := p1ce_mem_O hA δ h0 hmono hD hG hσ hδ0 hβ hM hδ hr
  refine ⟨ε, hε, fun {s l} hl {p} hp ha => ?_⟩
  obtain ⟨ha0, ha2, -, -, e0, e1, e2, -⟩ := p1cpt_T_invert hl hp
  have hcc1 : ‖nodeDef212_cc (p1cptTA s l p)‖ ≤ 1 :=
    (p1cpt_norm_cc_lt ha2).le.trans (by norm_num)
  have hcca : nodeDef212_cc (p1cptTA s l p) = nodeSa_c (p1cptTA s l p) := nodeDef212_cc_of_ne ha0
  refine ⟨⟨p1ceX hA δ h0 hmono hD hG hσ hβ hM (p1cptTA s l p), hO _ ha⟩, rfl,
    p1cet_eta_pt0 hA δ h0 hmono hD hG hσ hβ hM hs0 hcc1, fun {κ} h hκ hR i => ?_⟩
  set x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
    ⟨p1ceX hA δ h0 hmono hD hG hσ hβ hM (p1cptTA s l p), hO _ ha⟩ with hxdef
  have hx0 : x.1.1 ≠ 0 := ha0
  set c : p1Conf3 := ⟨p1cptTx s p, hp.1⟩ with hcdef
  have hmob : ∀ y, p1Mob c y = p1cfMob (s.1, s.2, p.2.1) y := fun y => (p1cfMob_of hp.1 y).symm
  have hval : ∀ {w : ℂ}, Real.exp (-2 * Real.pi) < ‖w‖ →
      p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr (nodeU_chart.symm w)) =
        p1cfMob (s.1, s.2, p.2.1) (nodeU_chart.symm (nodeSa_c (p1cptTA s l p) / w)) := by
    intro w hw
    change p1Mob c (p1NLoc.ex ⟨pt 2, p1NEta hA δ h0 hmono hD x.1.2
      (Sum.inr (nodeU_chart.symm w))⟩) = _
    rw [p1cet_eta_disc hA δ h0 hmono hD hG hσ hβ hM hs0 hcc1 (Or.inr rfl)
        (Or.inr (by rwa [nodeSa_chi_chi_symm])), etaG_inr,
      p1cet_ex_ghost hβ hM.two_le hcc1 hw (by rw [hcca]; exact (p1cet_deep_bound ha0 ha2 hw).2),
      hcca, hmob]
  have v0 : (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked 0) = p1cptV p 0 := by
    rw [p1cet_objF_ev h hR x hx0 0]
    exact (hval h.2.2.1).trans e0
  have v1 : (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked 1) = p1cptV p 1 := by
    rw [p1cet_objF_ev h hR x hx0 1]
    change p1Mob c (p1NLoc.ex ⟨pt 2, p1NEta hA δ h0 hmono hD x.1.2 (Sum.inr (-pt 2))⟩) = p.2.1
    rw [p1cet_eta_disc hA δ h0 hmono hD hG hσ hβ hM hs0 hcc1 (Or.inr rfl) (Or.inl rfl), etaG_inr,
      p1cet_ex_neg, hmob]
    exact e1
  have v2 : (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked 2) = p1cptV p 2 := by
    rw [p1cet_objF_ev h hR x hx0 2]
    refine (hval h.2.2.2).trans ?_
    rw [hκ]
    exact e2
  fin_cases i
  · exact v0
  · exact v1
  · exact v2

end Two

/-! ## 2. On the uniformizer at `D₁₂₃` -/

section Tree

/-- **The sections of `E_{u₀}` vanishing at `inl e₀` lie in `E_c`** (the converse of
`P1TripObjE0 C`), read on the block space. -/
def P1cetEc (C : NTChart sphTree2 ntCentre2) : Prop :=
  ∀ v, v ∈ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono →
    (∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
        (hmono := C.hmono) η v ∧ η (Sum.inl (pt 0)) = 0) → v ∈ ntEu C

/-- **`Λ_λ` is open.** -/
theorem p1cet_isOpen_lam (l : ℂ) : IsOpen {κ : ℂ | P1TripLam l κ} := by
  have h1 : IsOpen {κ : ℂ | κ ≠ 0} := isOpen_ne
  have h2 : IsOpen {κ : ℂ | κ ≠ 1} := isOpen_ne
  have h3 : IsOpen {κ : ℂ | Real.exp (-2 * Real.pi) < ‖l‖} := isOpen_const
  have h4 : IsOpen {κ : ℂ | Real.exp (-2 * Real.pi) < ‖l * κ‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_const.mul continuous_id))
  exact h1.inter (h2.inter (h3.inter h4))

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h1 : ∀ j, (ntA2 C).s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The object of a point of the uniformizer. -/
lemma p1cet_t1_obj {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛo : IsOpen Λ₀)
    {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) {c : p1Conf3} {r ρ : ℝ} (hρ : 0 < ρ)
    (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
    (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
    (z : (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).O) :
    ((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1 =
      p1TripObjF (p1tuLam hΛ (p1t1In z.down)) hR
        (p1toPt C hle hβ (p1tuPt (p1t1In z.down)) (p1tuPt_lt (p1t1In z.down))) :=
  rfl

/-- The point of `O` of `twoSpheres` read from a point `z = (λ, a, η)` of the cut chart is `x`
when `a` and `η` are those of `x`. -/
lemma p1cet_toPt_eq {r ρ : ℝ} {Λ₀ : Set ℂ} {κ₀ : ℂ}
    (x : p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r) (hE' : x.1.2.1 ∈ ntEu C) (z : p1t1O C hβ Λ₀ κ₀ r ρ)
    (hz1 : z.1.1.2 = fun _ => x.1.1) (hz2 : z.1.2 = ⟨x.1.2.1, hE'⟩) :
    p1toPt C hle hβ (p1tuPt (p1t1In z)) (p1tuPt_lt (p1t1In z)) = x := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [p1toPt_fst, p1tuPt_val]
    change z.1.1.2 p1nbJ = x.1.1
    rw [hz1]
  · rw [p1toPt_snd]
    refine Subtype.ext ?_
    rw [p1nbIncl_val, p1tuPt_val]
    change z.1.2.1 = x.1.2.1
    rw [hz2]

/-- The point `(κ - κ₀, a, η)` lies in `O_T ∩ {‖a‖ < ρ}`. -/
lemma p1cet_mem_t1O {r ρ : ℝ} {Λ₀ : Set ℂ} {κ₀ κ : ℂ} (hK : κ ∈ Λ₀)
    (x : p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r) (hE' : x.1.2.1 ∈ ntEu C) (ha : ‖x.1.1‖ < ntSpA1 C)
    (hρ : ‖x.1.1‖ < ρ) :
    (((κ - κ₀, fun _ => x.1.1), (⟨x.1.2.1, hE'⟩ : (ntEuSc C) 0)) :
      (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) ∈ p1t1O C hβ Λ₀ κ₀ r ρ := by
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, p1nb_mem_ntO C hβ x.2 ha hE', ?_⟩, ?_⟩
  · change κ₀ + (κ - κ₀) ∈ Λ₀
    rwa [add_sub_cancel]
  · change ‖(fun _ : Fin sphTree2.k => x.1.1)‖ < _
    rw [pi_norm_const]
    exact ((mem_p1NO _ _ _ _ _ _ _ _ hβ).1 x.2).1
  · change ‖(fun _ : Fin sphTree2.k => x.1.1)‖ < ρ
    rw [pi_norm_const]
    exact hρ

/-- **Every configuration of a `T`-domain with small inverted gluing parameter is the tuple of
marked values of an object of the uniformizer at `D₁₂₃`** (`p1cet_T_obj_ev`): for `r, ρ > 0`
there is `ε > 0` such that for every configuration `p` of `P1cptTGood s λ`, `λ ≠ 0`, with
`|a| < ε`, every open `Λ₀ ⊆ Λ_λ` containing `κ₀` and `κ = p1cptTK s p`, and every radius `r`
(with `P1NSGSig`) at the inverted centre `c = (s, s', p₁)`, there is a point `z` of the
uniformizer `p1t1Unif` of the cut chart over `(κ, a)` whose object has the marked values `p`. -/
theorem p1cet_T_obj_ev (hEc : P1cetEc C) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ {s : S2 × S2} {l : ℂ}, l ≠ 0 → ∀ {p : S2 × S2 × S2} (hp : P1cptTGood s l p)
      {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (hΛo : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀)
      (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) ⟨p1cptTx s p, hp.1⟩ r)
      (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r),
      p1cptTK s p ∈ Λ₀ → ‖p1cptTA s l p‖ < ε →
      ∃ z : (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).O,
        κ₀ + z.down.1.1.1 = p1cptTK s p ∧ z.down.1.1.2 p1nbJ = p1cptTA s l p ∧
        ∀ i, ((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1.u
            (((p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ).obj z).1.dom.marked i) =
          p1cptV p i := by
  obtain ⟨ε₁, hε₁, H⟩ := p1cet_T_ev (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ (fun j => by rw [h1 j]; norm_num) (C.hδ 0) hr
  refine ⟨min ε₁ (min (ntSpA1 C) ρ), lt_min hε₁ (lt_min (ntSpA1_pos C) hρ),
    fun {s l} hl {p} hp {Λ₀} hΛ hΛo {κ₀} hκ hR hS hK ha => ?_⟩
  obtain ⟨x, hxa, hx0, hev⟩ := H hl hp (ha.trans_le (min_le_left _ _))
  have ha' : ‖x.1.1‖ < min (ntSpA1 C) ρ := by rw [hxa]; exact ha.trans_le (min_le_right _ _)
  have hspec := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) x.1.2
  have hEu : x.1.2.1 ∈ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono := by
    have h' := x.1.2.2
    rwa [ScBanach.mem_levelSub] at h'
  have hE' : x.1.2.1 ∈ ntEu C := hEc _ hEu ⟨_, hspec.1, hspec.2.2.1, hx0⟩
  have hz := p1cet_mem_t1O C hβ (κ₀ := κ₀) hK x hE' (ha'.trans_le (min_le_left _ _))
    (ha'.trans_le (min_le_right _ _))
  refine ⟨ULift.up ⟨_, hz⟩, add_sub_cancel _ _, hxa, fun i => ?_⟩
  have hpt := p1cet_toPt_eq C hle hβ x hE' ⟨_, hz⟩ rfl rfl
  change (p1TripObjF (p1tuLam hΛ (p1t1In ⟨_, hz⟩)) hR
      (p1toPt C hle hβ (p1tuPt (p1t1In ⟨_, hz⟩)) (p1tuPt_lt (p1t1In ⟨_, hz⟩)))).u
    ((p1TripObjF (p1tuLam hΛ (p1t1In ⟨_, hz⟩)) hR
      (p1toPt C hle hβ (p1tuPt (p1t1In ⟨_, hz⟩)) (p1tuPt_lt (p1t1In ⟨_, hz⟩)))).dom.marked i) = _
  rw [hpt]
  exact hev (p1tuLam hΛ (p1t1In ⟨_, hz⟩)) (add_sub_cancel _ _) hR i

/-- **Witness** for the hypotheses on the tree chart: a chart `C` at `D₁₂₃` with `s₀ = 1`,
`E_c ⊆ E_{u₀}`, `P1TripObjE0 C` and `P1cetEc C` (so `E_c = E_{u₀} ∩ {η(inl e₀) = 0}`), the
weights `nodeWeights`, and for every centre `c` and cut-off `β` a radius `r` with `P1NFRad c r`
and `P1NSGSig`. -/
theorem p1cet_exists_chart :
    ∃ (C : NTChart sphTree2 ntCentre2) (_ : P1NBLe C) (_ : P1TripObjE0 C)
      (_ : ∀ j, (ntA2 C).s0 j = 1), P1cetEc C ∧ C.δ = nodeWeights ∧
      ∀ (c : p1Conf3), ∃ r,
        P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r ∧
        P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r := by
  obtain ⟨C, h1, -, -, -, hδ, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 C := fun v hv => ((hiff v).1 hv).2
  refine ⟨C, hle, hE, h1, fun v hv hη => (hiff v).2 ⟨hv, hη⟩, hδ, fun c => ?_⟩
  obtain ⟨r, hR, hS⟩ := p1trip_exists_rad (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) c
  exact ⟨r, hR.rad, hS⟩

end Tree

end GWMemoir
