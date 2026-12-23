import GWMemoir.P1Ky15

/-!
# The memoir's bundle charts at a centre with two nodes are compatible with `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for the chain of three spheres.

* `p1ky_objC_iso`, `p1ky_objC_of`: the objects of the memoir's chart;
* **`p1kyC_fam`**: the fibre maps over the memoir's chart, for all small radii;
* **`P1kyChartC`**: the memoir's bundle chart, `P1kyChartC.chart`: a chart of Definition 3.9 with
  the strong bundle in which a vector over `(a₁, a₂, η)` represents
  `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`;
* **`p1kyC_loc`**: for all small radii it exists, it is comparable, with forms, with a bundle chart
  of `W`, and its section represents `∂̄`; **`p1kyC_all`**: at every normalized smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hhDat} {h : P1hhOK B.CC D} {hc : P1hiCc B D.r}
  {X : P1kwG} {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
  {Θ : chain3.X.S → E2 →L[ℝ] E2} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {y₀ : (ntEuSc B.CC) 0} {S₁ S₂ : ℝ}

/-! ## 1. The objects -/

/-- Two objects which are the memoir's glued map with the same parameters are isomorphic. -/
lemma p1ky_objC_iso {d : ℝ} {lab : Equiv.Perm (Fin 3)} {a₁ a₂ : ℂ} {η : Section E2 chain3.X}
    {α α' : StableMap omS2 3 3 d} (k : P1kjObjC L u Θ ψ₁ ψ₂ lab a₁ a₂ η α)
    (k' : P1kjObjC L u Θ ψ₁ ψ₂ lab a₁ a₂ η α') : Nonempty (α.Iso α') := by
  have key : ∀ (α α' : StableMap omS2 3 3 d), α.dom = α'.dom → HEq α.u α'.u →
      Nonempty (α.Iso α') := by
    rintro ⟨X, u, _, _, _, _, _, _⟩ ⟨X', u', _, _, _, _, _, _⟩ e1 e2
    obtain rfl : X = X' := e1
    obtain rfl : u = u' := eq_of_heq e2
    exact ⟨⟨NodalSurface.Iso.refl _, fun _ => rfl⟩⟩
  by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
  · obtain ⟨e1, e2⟩ := k.1 h1 h2
    obtain ⟨e1', e2'⟩ := k'.1 h1 h2
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)
  · obtain ⟨_, e1, e2⟩ := k.2.2.1 h2 h1
    obtain ⟨_, e1', e2'⟩ := k'.2.2.1 h2 h1
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)
  · obtain ⟨_, e1, e2⟩ := k.2.1 h1 h2
    obtain ⟨_, e1', e2'⟩ := k'.2.1 h1 h2
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)
  · obtain ⟨_, _, e1, e2⟩ := k.2.2.2 h1 h2
    obtain ⟨_, _, e1', e2'⟩ := k'.2.2.2 h1 h2
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)

/-- The object at a point with the same map is the memoir's glued map. -/
lemma p1ky_objC_of (y : p1kyOO B.CC D) {a : ℂ × ℂ} {η : Section E2 chain3.X} (e : y.1.1 = a)
    (k : P1kjcSameMap D.A L u Θ ψ₁ ψ₂ a η (p1ccUx y.1.2)) :
    P1kjObjC L u Θ ψ₁ ψ₂ D.lab a.1 a.2 η (p1hhObj h y) := by
  subst e
  obtain ⟨k00, k10, k01, k11⟩ := k
  have hU := fun x => p1hv2_U B.C_hL x
  refine ⟨fun a1 a2 => ?_, fun a1 a2 => ?_, fun a2 a1 => ?_, fun a1 a2 => ?_⟩
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_00 (h := h) (q := y) a1 a2
    refine ⟨k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k00 a1 a2
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_10 (h := h) (q := y) a1 a2
    refine ⟨p1hh_half₁ y, k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k10 a1 a2
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_01 (h := h) (q := y) a1 a2
    refine ⟨p1hh_half₂ y, k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k01 a1 a2
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_11 (h := h) (q := y) a1 a2
    refine ⟨p1hh_half₁ y, p1hh_half₂ y, k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k11 a1 a2

/-! ## 2. The fibre maps over the memoir's chart -/

variable (h hc) in
set_option maxHeartbeats 1000000 in
-- the data on the sc-Banach space are restricted to the points of the chart
/-- **The fibre maps over the memoir's chart exist for all small radii.** -/
theorem p1kyC_fam (hl : ∃ m, D.lab = p1cdTau m) (hq : Q.QC D) (hC : P1kjCenC L u Θ ψ₁ ψ₂)
    (N : P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D) : ∃ ε > 0, ε ≤ D.r ∧ ∃ G G' U U',
      ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), r ≤ ε → s ≤ ε →
      ∀ τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O,
        (∀ q, P1kjObjC L u Θ ψ₁ ψ₂ D.lab q.down.1.1.1 q.down.1.1.2 (p1kjEC B q)
          ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ q)).1) →
        P1kyFam h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ G G' U U' := by
  obtain ⟨ε₁, ε₂, f₁, f₁', f₂, f₂', D₁, D₂, e, he, hed, F, x₁, Ga, Gb, Ua, Ub, M⟩ := N.amb hC
  have hΦ : IsOpen {z : p1kyET B | ‖z.1‖ < (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)).r} :=
    isOpen_lt continuous_fst.norm continuous_const
  have oa := M.isOpen.inter hΦ
  have ob := M.isOpen'.inter hΦ
  refine ⟨e, he, hed, Ga ∩ {z | ‖z.1‖ < (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)).r},
    Gb ∩ {z | ‖z.1‖ < (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)).r}, Ua, Ub,
    fun r s hr hs hre hse τ hτ => ?_⟩
  have hin : ∀ q : p1kjOC B (D.cut hr hs), q.down.1 ∈ p1kyOO B.CC (D.cut he he) := fun q => by
    obtain ⟨k1, k2, k3, k4⟩ := (mem_p1kjcO isCutoff_stdCutoff).1 q.down.2
    exact (mem_p1kjcO isCutoff_stdCutoff).2 ⟨k1, k2, lt_of_lt_of_le k3 hre,
      k4.trans_le (min_le_min hse le_rfl)⟩
  have hrad : ∀ q : p1kjOC B (D.cut hr hs),
      ‖q.down.1.1‖ < (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)).r := fun q =>
    ((mem_p1kjcO isCutoff_stdCutoff).1 q.down.2).1.trans (p1bc_ntSpA1_lt_ntA0 B.CC)
  -- the image under the coordinate change
  have hτF : ∀ q : p1kjOC B (D.cut hr hs), (show p1kjOC B D from τ q) =
      ULift.up ⟨F q.down.1, M.maps _ (hin q)⟩ := fun q =>
    ULift.ext _ _ ((p1hh_iso_iff h B.C_h1 B.C_hL _ _).1 (p1ky_objC_iso (hτ q)
      (p1ky_objC_of (h := h) ⟨F q.down.1, M.maps _ (hin q)⟩ (M.fst _ (hin q))
        (M.same _ (hin q)))))
  have hpar : ∀ q : p1kjOC B (D.cut hr hs), (F q.down.1).1 = q.down.1.1 := fun q => M.fst _ (hin q)
  refine
    { isOpen := oa
      isOpen' := ob
      rad := fun q hq => hq.2
      rad' := fun q hq => hq.2
      fib := M.fib.mono oa inter_subset_left
      fib' := M.fib'.mono ob inter_subset_left
      mem := fun q => ⟨M.mem _ (hin q), hrad q⟩
      mem' := fun q => ?_
      par := fun q => ?_
      pt := fun q => ?_ }
  · rw [hτF q]
    refine ⟨M.mem' _ (hin q), ?_⟩
    change ‖(F q.down.1).1‖ < _
    rw [hpar q]; exact hrad q
  · rw [hτF q]; exact hpar q
  · rw [hτF q]
    have key := p1kyTpt_of (F := hc.fit) (h := h) D₁ D₂
      (⟨F q.down.1, M.maps _ (hin q)⟩ : p1kyOO B.CC D)
      (x₁ := x₁ q.down.1) (V := p1kjMC L u Θ (p1kjEC B q))
      (U := Ua q.down.1) (U' := Ub (F q.down.1))
    simp only [hpar q] at key
    exact key (M.hy _ (hin q)) (M.direct _ (hin q)) (M.reverse _ (hin q))

/-! ## 3. The bundle chart -/

variable (Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂) in
/-- **The memoir's bundle chart at a centre with two nodes**, with the radii `r`, `s`: the chart
`(a₁, a₂, η) ↦ ⊕_a exp_u(Θη)` of Definition 3.9 (`GWMemoir.P1kjChartC`) together with the strong
bundle in which a vector over `(a₁, a₂, η)` represents the form
`Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`.  The vector `ξ` is given by its coordinate in the fibre of `W`, and the fibre over `a` is the
image of the projection `ρ_a` in this coordinate; that this is the memoir's condition `ρ_a ξ = ξ`, with
`ρ_a` formed along `u` in the charts at the nodal values, is not stated. -/
def P1kyChartC (r s : ℝ) (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hl : ∃ m, D.lab = p1cdTau m) (hq : Q.QC D) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
    (τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ⟩ ∧
    (∃ g, (p1kyPT B (D.cut hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.C D h hl hc hq)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1kjOC B (D.cut hr hs), P1kjObjC L u Θ ψ₁ ψ₂ D.lab q.down.1.1.1 q.down.1.1.2
      (p1kjEC B q) ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ q)).1

/-- The chart under a bundle chart is a chart of Definition 3.9. -/
theorem P1kyChartC.chart {r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y) :
    P1kjChartC Q L u Θ ψ₁ ψ₂ D.lab r s Y.1 := by
  obtain ⟨hl, hq, hr, hs, _, τ, hτ, rfl, hd, k⟩ := k
  exact ⟨D, h, hl, hc, hq, hr, hs, τ, hτ, rfl, hd, k⟩

/-- It is compatible with the family of `W`. -/
theorem P1kyChartC.sub {r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y) :
    P1kjSub (p1hiFam (B := B) (Q := Q)) Y.1 := p1kjC_sub k.chart

variable (h hc) in
/-- **The memoir's bundle charts at a centre with two nodes are strongly compatible with `W`**: for
all small radii such a chart exists, and every one is comparable, with forms, with a chart of the
bundle family of `W` whose base contains it as an open subset; its section represents `∂̄`. -/
theorem p1kyC_loc (hl : ∃ m, D.lab = p1cdTau m) (hq : Q.QC D) (hC : P1kjCenC L u Θ ψ₁ ψ₂)
    (N : P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D) : ∃ ε > 0, ∀ r s : ℝ, r ≤ ε → s ≤ ε →
      (0 < r → 0 < s → ∃ Y, P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y) ∧
      ∀ Y, P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y →
        ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
          (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
          (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
          ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨e₁, he₁, hr₁, G, G', U, U', H⟩ := p1kyC_fam (Q := Q) h hc hl hq hC N
  obtain ⟨e₂, he₂, H₂⟩ := (p1ky_exists_R0 B X).choose_spec.2.2.2 hC N.small N.ball N.eq
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun r s hre hse => ⟨fun hr hs => ?_, fun Y hY => ?_⟩⟩
  · obtain ⟨τ, g, hd, hτ⟩ := H₂ r s hr hs (hre.trans (min_le_right _ _))
      (hse.trans (min_le_right _ _))
    have hinj : Injective τ := fun x x' e => by
      rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
    exact ⟨_, hl, hq, hr, hs, hre.trans ((min_le_left _ _).trans hr₁), τ, hinj, rfl, ⟨g, hd⟩,
      fun q => p1ky_objC_of (h := h) (τ q).down (hτ q).1 (hτ q).2⟩
  · obtain ⟨hl', hq', hr, hs, hle, τ, hτ, rfl, hd, k⟩ := hY
    have K := H r s hr hs (hre.trans (min_le_left _ _)) (hse.trans (min_le_left _ _)) τ k
    exact ⟨.C D h hl' hc hq', τ, hτ, fun _ => rfl, K.loc hd, K.dbar⟩

variable (B Q) in
/-- **The memoir's bundle charts at every normalized smooth map on the chain**: there are a chart
over `W` which contains `u`, and parameters of the fibre coordinate at `u`, for which the bundle
charts exist and are strongly compatible with `W`, for all small radii. -/
theorem p1kyC_all (X : P1kwG) (hC : P1kjCenC L u Θ ψ₁ ψ₂) (hcu : Continuous u) (m : Fin 3)
    {w₀ w₁ : S2} (hu : (⟨u, hcu⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ (D : P1hhDat) (h : P1hhOK B.CC D) (hc : P1hiCc B D.r) (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ),
      D.lab = p1cdTau m ∧ P1kyCNd B X u ψ₁ ψ₂ y₀ S₁ S₂ D ∧
      ∃ ε > 0, ∀ r s : ℝ, r ≤ ε → s ≤ ε →
        (0 < r → 0 < s → ∃ Y, P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y) ∧
        ∀ Y, P1kyChartC Q h hc X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ r s Y →
          ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
            (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
            (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
            ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨D, h, hc, hq, y₀, S₁, S₂, hl, N⟩ := p1kyCNd_exists B X Q hC hcu m hu
  exact ⟨D, h, hc, y₀, S₁, S₂, hl, N, p1kyC_loc h hc ⟨m, hl⟩ hq hC N⟩

end GWMemoir
