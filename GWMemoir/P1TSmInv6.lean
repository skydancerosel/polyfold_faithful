import GWMemoir.P1TSmInv5

/-!
# The inverse chart map `Ψ_sm → T`: the two parameters on the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

## The stabilization points on the overlap

At a point `q = (λ, a, η)` of the overlap, `τ(q) = (p, ξ)` satisfies
`G(Θ_T y) = M_c⁻¹ M_p ex_id(ξ)(y)` (`p1tst_tau_iff_gl`), `G = ⊕_a exp_{u₀}(η)`.  The gluing is
the identity away from the neck and `η(inl e₀) = η(inl e₁) = 0` (`P1TripObjE0`, `E_{u₀}`), so
`G(eⱼ) = eⱼ` (`p1tst_gl_pt0`, `p1tst_gl_pt1`) and (**`p1tst_sharp`**)

  `M_p(ex_id(ξ)(Θ_T(a, κ)⁻¹ eⱼ)) = M_c(eⱼ)`, `j = 0, 1`:

the two points `y♯ⱼ = Θ_T⁻¹(eⱼ)` solve the equations of the smooth chart of
`GWMemoir.P1NSmInv7` with `t = M_c(eⱼ)`.

## The parameters near a point of the overlap

**`p1tst_exists_aOf`**: let `r' ≤ p1nsiRad` and let the atlas of the smooth chart have open
cores.  For every point `q₀` of the overlap there are an open set `O` around the chart point
`x(τ(q₀))` and `α : O → ℂ²`, sc-smooth, with `α(x(τ(q₀))) = (a₀, κ₀ + λ₀)`, such that for every
`x ∈ O`, `α(x) = (a, κ)` has `0 < |a| < 1/2`, `P1TripLam λ κ` and the two points `Θ_T(a, κ)⁻¹ eⱼ`
solve the equations at `x` (two applications of `p1nsi_exists_sharp1` and the reading of
`GWMemoir.P1TSmInv5`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The constant structure on `ℝ² × ℝ²` read from the product of the constant structures. -/
def p1tvPairOp : ScOperator ((ScBanach.const E2).prod (ScBanach.const E2))
    (ScBanach.const (E2 × E2)) where
  lvl _ := ContinuousLinearMap.id ℝ (E2 × E2)
  incl_comm _ _ := rfl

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

/-- The gluing parameter of a point of `T` with `a ≠ 0` lies in `0 < |a| < 1/2`. -/
lemma p1tst_a_mem (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) : (p1tstX q).1.1 ∈ t4kΛ :=
  ⟨ha0, p1to_half _⟩

/-- **`G(e₁) = e₁`.** -/
lemma p1tst_gl_pt1 (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) : p1tstGl q (pt 1) = pt 1 := by
  rw [p1tstGl, p1ns_gl_far hβ (p1tst_a_mem q ha0) _ (by rw [p1nsHt_pt1]; norm_num)]
  change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1tstX q).1.2 (Sum.inl (pt 1))⟩ = pt 1
  rw [(p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1tstX q).1.2).2.2.2]
  exact p1NLoc.ex_zero _

/-- **`G(e₀) = e₀`**, the sections of `E_c` vanishing at `inl e₀`. -/
lemma p1tst_gl_pt0 (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) : p1tstGl q (pt 0) = pt 0 := by
  rw [p1tstGl, p1ns_gl_far hβ (p1tst_a_mem q ha0) _ (by rw [p1nsHt_pt0]; norm_num)]
  change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 0)), p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1tstX q).1.2 (Sum.inl (pt 0))⟩ = pt 0
  rw [show (p1tstX q).1.2 = p1nbIncl C hle (p1tuPt (p1t1In q.down)).1.2 from rfl,
    p1to_eta_zero C hle hE]
  exact p1NLoc.ex_zero _

/-- **On the overlap the two stabilization points are read at `Θ_T⁻¹(eⱼ)`**: for `q` in the
overlap with `τ(q) = (p, ξ)`, `0 < |a| < 1/2` and `M_p(ex_id(ξ)(Θ_T(a, κ)⁻¹ eⱼ)) = M_c(eⱼ)`,
`j = 0, 1`. -/
theorem p1tst_sharp {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    (p1tstX q).1.1 ∈ t4kΛ ∧
      p1Mob (p1nstTau ΦT Φs q).1
        (p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1)
          (p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt 0))) = p1Mob c (pt 0) ∧
      p1Mob (p1nstTau ΦT Φs q).1
        (p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1)
          (p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt 1))) = p1Mob c (pt 1) := by
  have ha0 := p1tst_V_ne_zero hr' hrR' h₂ hq
  have hgl := (p1tst_tau_iff_gl hr' hrR' h₂ q ha0 (p1nstTau ΦT Φs q)).1 ⟨hq, rfl⟩
  have key : ∀ j : Fin 3, p1tstGl q (pt j) = pt j →
      p1Mob (p1nstTau ΦT Φs q).1
        (p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1)
          (p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt j))) = p1Mob c (pt j) := by
    intro j hj
    have e := hgl (p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt j))
    rw [p1tst_theta_eq ha0 (p1to_half _) (p1tstK_lam q), p1tsTh_p1tsThi, hj] at e
    have e' := congrArg (p1Mob c) e
    rw [p1Mob_p1MobInv] at e'
    exact e'.symm
  exact ⟨p1tst_a_mem q ha0, key 0 (p1tst_gl_pt0 q ha0), key 1 (p1tst_gl_pt1 q ha0)⟩

/-- **On the overlap the points `Θ_T⁻¹(eⱼ)` solve the equations in chart coordinates.** -/
theorem p1tst_Gv {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) (i : Fin As.nd) (p₀ : p1Conf3)
    (hp : (p1nstTau ΦT Φs q).1 ∈ (extChartAt p1I3 p₀).source) (j : Fin 3) (hj : j = 0 ∨ j = 1)
    (hy : p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt j) ∈
      (extChartAt 𝓘(ℝ, E2) (ncMU (As.center i))).source) :
    p1nsiGv hAs δs h0s hmonos i (p1nsiQ i) 0 p₀
      (p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦT Φs q),
        extChartAt 𝓘(ℝ, E2) (ncMU (As.center i)) (p1tsThi l (p1tstX q).1.1 (p1tstK q) (pt j))) =
      p1Mob c (pt j) := by
  rw [p1nsiGv_chart hAs δs h0s hmonos i p₀ _ hy]
  have e : p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau ΦT Φs q).1) = (p1nstTau ΦT Φs q).1 :=
    (extChartAt p1I3 p₀).left_inv hp
  change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ (p1nstTau ΦT Φs q).1)) _ = _
  rw [e]
  rcases hj with rfl | rfl
  · exact (p1tst_sharp hr' hrR' h₂ hq).2.1
  · exact (p1tst_sharp hr' hrR' h₂ hq).2.2

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **The parameters `(a, κ)` of the inverse of `τ` near a point of the overlap**, for
`r' ≤ p1nsiRad` and an atlas of the smooth chart with open cores. -/
theorem p1tst_exists_aOf (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos) (hcov : P1OpenCores As)
    {q₀ : (ΦT).O} (hq₀ : q₀ ∈ p1nstV ΦT Φs) :
    ∃ (O : Set (EX 0)) (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0),
      IsOpen O ∧ p1nstX hr' hrR' h₂ (p1nstTau ΦT Φs q₀).1 (p1nstTau ΦT Φs q₀) ∈ O ∧
      α (p1nstX hr' hrR' h₂ (p1nstTau ΦT Φs q₀).1 (p1nstTau ΦT Φs q₀)) =
        ((p1tstX q₀).1.1, p1tstK q₀) ∧
      (∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ P1TripLam l (α x).2 ∧
        p1Mob (p1nsiCf (p1nstTau ΦT Φs q₀).1 x.1)
          (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1) (p1tsThi l (α x).1 (α x).2 (pt 0))) =
            p1Mob c (pt 0) ∧
        p1Mob (p1nsiCf (p1nstTau ΦT Φs q₀).1 x.1)
          (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1) (p1tsThi l (α x).1 (α x).2 (pt 1))) =
            p1Mob c (pt 1)) ∧
      IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α := by
  set p₀ := (p1nstTau ΦT Φs q₀).1
  set a₀ := (p1tstX q₀).1.1
  set κ₁ := p1tstK q₀
  have ha₀ := (p1tst_sharp hr' hrR' h₂ hq₀).1
  have hκ₁ : P1TripLam l κ₁ := p1tstK_lam q₀
  obtain ⟨S, Tset, μ, hSo, hTo, ha₀S, hSΛ, hST, hμT, hμl, hμr, hμs⟩ :=
    t4n_lam_localInv ha₀.1 ha₀.2
  have hSΛ' : S ⊆ t4kΛ := fun a ha => hSΛ a ha
  set y₀ := p1tvYs l a₀ κ₁
  obtain ⟨i₀, hys0, hyb0⟩ := hcov y₀.1
  obtain ⟨i₁, hys1, hyb1⟩ := hcov y₀.2
  set z₀ := ncMU (As.center i₀)
  set z₁ := ncMU (As.center i₁)
  set ψ₀ := extChartAt 𝓘(ℝ, E2) z₀
  set ψ₁ := extChartAt 𝓘(ℝ, E2) z₁
  set x₀ := p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦT Φs q₀)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos :=
    (p1ss_xi_lt (p1nstTau ΦT Φs q₀)).trans_le hrad
  have hsol0 := p1tst_Gv hr' hrR' h₂ hq₀ i₀ p₀ (mem_extChartAt_source p₀) 0 (Or.inl rfl) hys0
  have hsol1 := p1tst_Gv hr' hrR' h₂ hq₀ i₁ p₀ (mem_extChartAt_source p₀) 1 (Or.inr rfl) hys1
  obtain ⟨O₀, g₀, hO₀, hx₀O₀, hg₀x₀, hg₀sol, -, hg₀s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₀ (p1Mob c (pt 0)) p₀ hx₀t hx₀r hyb0
      (p1nsiL1_self i₀ hyb0) hsol0
  obtain ⟨O₁, g₁, hO₁, hx₀O₁, hg₁x₀, hg₁sol, -, hg₁s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₁ (p1Mob c (pt 1)) p₀ hx₀t hx₀r hyb1
      (p1nsiL1_self i₁ hyb1) hsol1
  set Λ' := p1tvLam z₀ z₁ l Tset
  have hΛ'o : IsOpen Λ' := isOpen_p1tvLam z₀ z₁ l hTo
  set G : EX 0 → (ScBanach.const (E2 × E2)) 0 := fun x => (g₀ x, g₁ x) with hG
  have hGc : ContinuousOn G (O₀ ∩ O₁) :=
    ((hg₀s 0).continuousOn_base.mono inter_subset_left).prodMk
      ((hg₁s 0).continuousOn_base.mono inter_subset_right)
  set O := (O₀ ∩ O₁) ∩ G ⁻¹' Λ' with hOdef
  have hO : IsOpen O := hGc.isOpen_inter_preimage (hO₀.inter hO₁) hΛ'o
  set α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0 := fun x => p1tvAK μ l (p1tvCh z₀ z₁ (G x))
    with hαdef
  -- the base point
  have hGx₀ : G x₀ = (ψ₀ y₀.1, ψ₁ y₀.2) := Prod.ext hg₀x₀ hg₁x₀
  have hCh₀ : p1tvCh z₀ z₁ (G x₀) = y₀ := by
    rw [hGx₀]
    exact Prod.ext (ψ₀.left_inv hys0) (ψ₁.left_inv hys1)
  have hgood₀ : y₀ ∈ p1tvGood l Tset := p1tvYs_good ha₀ hκ₁ (hST ha₀S)
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨hx₀O₀, hx₀O₁⟩, ?_, ?_, ?_⟩
    · change (G x₀).1 ∈ ψ₀.target
      rw [hGx₀]; exact ψ₀.map_source hys0
    · change (G x₀).2 ∈ ψ₁.target
      rw [hGx₀]; exact ψ₁.map_source hys1
    · change p1tvCh z₀ z₁ (G x₀) ∈ _
      rw [hCh₀]; exact hgood₀
  have hαx₀ : α x₀ = (a₀, κ₁) := by
    change p1tvAK μ l (p1tvCh z₀ z₁ (G x₀)) = _
    rw [hCh₀]
    exact p1tvAK_Ys ha₀ hκ₁ (hμl a₀ ha₀S)
  -- the solution property
  have hsolα : ∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ P1TripLam l (α x).2 ∧
      p1Mob (p1nsiCf p₀ x.1)
        (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1) (p1tsThi l (α x).1 (α x).2 (pt 0))) =
          p1Mob c (pt 0) ∧
      p1Mob (p1nsiCf p₀ x.1)
        (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1) (p1tsThi l (α x).1 (α x).2 (pt 1))) =
          p1Mob c (pt 1) := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, ht0, ht1, hgood⟩ := hx
    obtain ⟨haS, hK, -⟩ := p1tvAK_spec hSΛ' hμT hμr hgood
    obtain ⟨e0, e1⟩ := p1tvAK_thi hSΛ' hμT hμr hgood
    refine ⟨hSΛ' haS, hK, ?_, ?_⟩
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1tsThi l (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).1
          (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).2 (pt 0))) = _
      rw [e0]
      have ht0 : g₀ x ∈ ψ₀.target := ht0
      have hgv := (hg₀sol x hx0).2
      have hsrc : ψ₀.symm (g₀ x) ∈ ψ₀.source := ψ₀.map_target ht0
      rw [← ψ₀.right_inv ht0, p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ x hsrc] at hgv
      exact hgv
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1tsThi l (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).1
          (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).2 (pt 1))) = _
      rw [e1]
      have ht1 : g₁ x ∈ ψ₁.target := ht1
      have hgv := (hg₁sol x hx1).2
      have hsrc : ψ₁.symm (g₁ x) ∈ ψ₁.source := ψ₁.map_target ht1
      rw [← ψ₁.right_inv ht1, p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ x hsrc] at hgv
      exact hgv
  -- sc-smoothness
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const (ℂ × ℂ))
    (p1nfi_isScDomain hΛ'o) (contDiffOn_p1tvAE (μ := μ) (l := l) z₀ z₁ hTo hμs)
  have hg₀' : IsScSmooth (F := ScBanach.const E2) O g₀ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.1) hg₀s
  have hg₁' : IsScSmooth (F := ScBanach.const E2) O g₁ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.2) hg₁s
  have hpair := hg₀'.scPair hOd hg₁'
  have hGs : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O
      (p1tvPairOp 0 ∘ scPair g₀ g₁) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      (p1tvPairOp.isScSmooth (isScDomain_univ _)) hpair
      (mapsTo_univ _ _)
  have hGs' : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O G :=
    hGs.congr hOd fun _ _ => rfl
  have hsm : IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α :=
    IsScSmooth.comp hOd (p1nfi_isScDomain hΛ'o) hAE hGs' fun x hx => hx.2
  exact ⟨O, α, hO, hx₀O, hαx₀, hsolα, hsm⟩

end Pair

end GWMemoir
