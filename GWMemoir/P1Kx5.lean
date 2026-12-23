import GWMemoir.P1Kx4
import GWMemoir.P1Kd18

/-!
# The memoir's bundle charts at a triple point are compatible with `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for one node and three marked points on the ghost sphere.

* `P1kxNd`: the data of the memoir's bundle at a centre `u`: a chart over `W` which contains `u`,
  the parameters of the fibre coordinate at `u`;
* **`p1kxT_fam`**: the fibre maps over the memoir's chart, for all small radii;
* **`P1kxChartT`**: the memoir's bundle chart, `P1kxChartT.chart`: a chart of Definition 3.9 with
  the strong bundle in which a vector over `(λ, a, η)` represents `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`;
* **`p1kxT_loc`**: for all small radii it exists, it is comparable, with forms, with a bundle chart
  of `W`, and its section represents `∂̄`; **`p1kxT_all`**: at every normalized smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t)
  (X : P1kwG) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
  (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (ntEuSc B.CT) 0) (S : ℝ)

local notation "hA" => p1nb_isStdNeck B.CT
local notation "hD" => p1nb_dense B.CT
local notation "ηA" => p1NEta (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)

/-- **The data of the memoir's bundle at a centre at a triple point**: `u = M_{A(z)} W_{y₀}(z)` lies
in the chart `D` over `W`, and `S` is a height above which `u` lies in the chart `ψ` at the nodal
value. -/
structure P1kxNd (D : P1hgDat) : Prop where
  ball : ‖y₀‖ < D.r
  eq : ∀ z, p1Mob (D.A.c z) (p1kjW hA B.CT.δ B.CT.h0 B.CT.hmono hD
    (p1nbIncl B.CT B.T_hle y₀) z) = u z
  st : ∃ ε f f', P1kwSt B.CT hA hD X D.A ψ (p1nbIncl B.CT B.T_hle y₀) S ε f f'

variable {h hc X L u Θ ψ y₀ S}

/-- Two objects which are the memoir's glued map with the same modulus are isomorphic. -/
lemma p1kx_objT_iso {d : ℝ} {l κ a : ℂ} {η : Section E2 twoSpheres}
    {α α' : StableMap omS2 3 3 d} (k : P1kjObjT L u Θ ψ l κ a η α)
    (k' : P1kjObjT L u Θ ψ l κ a η α') : Nonempty (α.Iso α') := by
  have key : ∀ (α α' : StableMap omS2 3 3 d), α.dom = α'.dom → HEq α.u α'.u →
      Nonempty (α.Iso α') := by
    rintro ⟨X, u, _, _, _, _, _, _⟩ ⟨X', u', _, _, _, _, _, _⟩ e1 e2
    obtain rfl : X = X' := e1
    obtain rfl : u = u' := eq_of_heq e2
    exact ⟨⟨NodalSurface.Iso.refl _, fun _ => rfl⟩⟩
  by_cases h0 : a = 0
  · obtain ⟨_, e1, e2⟩ := k.1 h0
    obtain ⟨_, e1', e2'⟩ := k'.1 h0
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)
  · obtain ⟨_, _, e1, e2⟩ := k.2 h0
    obtain ⟨_, _, e1', e2'⟩ := k'.2 h0
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)

/-- The object at a point with the same modulus and the same map is the memoir's glued map. -/
lemma p1kx_objT_of (y : p1kxOU B D) {κ a : ℂ} {η : Section E2 twoSpheres}
    (e₀ : p1kbK D y.down.1 = κ) (e : p1kjJT B y = a)
    (k : P1kjSameMap D.A stdCutoff L u Θ ψ a η (p1kjET B y)) :
    P1kjObjT L u Θ ψ D.l κ a η (p1hyOb (C := B.CT) B.T_hle B.T_hE h y.down) := by
  subst e₀ e
  set p := p1hgParC (hβ := isCutoff_stdCutoff) B.T_hle B.T_hE y.down with hp
  have hlam := p1hgOK_lam h p
  refine ⟨fun a0 => ?_, fun a0 => ?_⟩
  · obtain ⟨k1, k2⟩ := p1hgObj_zero_dom_u h p a0
    exact ⟨hlam, k1, k2.trans (heq_of_eq (k.1 a0))⟩
  · obtain ⟨k1, k2⟩ := p1hgObj_ne_dom_u h p a0
    exact ⟨p1hg_a_half p, hlam, k1, k2.trans (heq_of_eq (funext fun x =>
      congrFun (k.2 a0) (nodeSa_mobInv (nodeSa_c (p1kjJT B y)) x)))⟩

variable (h hc) in
set_option maxHeartbeats 1000000 in
-- the data on the sc-Banach space are pulled back to the points `(λ, a, η)`
/-- **The fibre maps over the memoir's chart exist for all small radii.** -/
theorem p1kxT_fam (hq : Q.QT D) (hR : P1kbTb B D.r) (hC : P1kjCen L u Θ ψ)
    (N : P1kxNd (B := B) X u ψ y₀ S D) : ∃ ε > 0, ε ≤ D.r ∧ ε ≤ D.t ∧ ∃ G G' U U',
      ∀ (t r s : ℝ) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s), t ≤ ε → r ≤ ε → s ≤ ε →
      ∀ τ : p1kxOU B (D.cut ht hr hs) → (p1hiFam (Q := Q) (.T D h hc hq)).O,
        (∀ q, P1kjObjT L u Θ ψ D.l (D.κ₀ + q.down.1.1.1) (p1kjJT B q) (p1kjET B q)
          ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ q)).1) →
        P1kxTFam h hc hq X L u Θ ψ (p1nbIncl B.CT B.T_hle y₀) S ht hr hs τ G G' U U' := by
  obtain ⟨hyr, hu, εt, f, f', H⟩ := N
  obtain ⟨e, he, hed, F, x₁, Ga, Gb, Ua, Ub, M⟩ := p1kx_exists_amb (X := X) (S := S) B.T_s0 B.T_h1
    (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) hC (D := D.nod) hc.rad.neck hR.fib
    (y₀ := p1nbIncl B.CT B.T_hle y₀) (by rw [p1nb_norm_incl]; exact hyr) hu H
  have hJ := isScSmooth_p1ttJ B.CT B.T_hle
  have hJc : Continuous (p1ttJ B.CT B.T_hle) := continuousOn_univ.1 (hJ 0).continuousOn_base
  have hΦ : IsOpen {z : p1kxET B | ‖z.1‖ < (p1bcTFam B.CT).r} :=
    isOpen_lt continuous_fst.norm continuous_const
  have oa := (M.isOpen.preimage hJc).inter hΦ
  have ob := (M.isOpen'.preimage hJc).inter hΦ
  have hJs : ∀ {W : Set (p1kxET B)}, IsOpen W → IsScSmooth W (p1ttJ B.CT B.T_hle) := fun hW =>
    hJ.of_subset (p1nsi_isScDomain hW) (subset_univ _)
  refine ⟨min e D.t, lt_min he D.tpos, (min_le_left _ _).trans hed, min_le_right _ _,
    p1ttJ B.CT B.T_hle ⁻¹' Ga ∩ {z | ‖z.1‖ < (p1bcTFam B.CT).r},
    p1ttJ B.CT B.T_hle ⁻¹' Gb ∩ {z | ‖z.1‖ < (p1bcTFam B.CT).r},
    fun z => Ua (p1ttJ B.CT B.T_hle z), fun z => Ub (p1ttJ B.CT B.T_hle z),
    fun t r s ht hr hs hte hre hse τ hτ => ?_⟩
  have hte' := hte.trans (min_le_right _ _)
  have hre' := hre.trans (min_le_left _ _)
  have hse' := hse.trans (min_le_left _ _)
  -- the points
  have hm : ∀ q : p1kxOU B (D.cut ht hr hs), D.κ₀ + q.down.1.1.1 ∈ Metric.ball D.κ₀ t ∧
      p1ttJ B.CT B.T_hle q.down.1 ∈ p1kxOO B.CT (D.nod.cut hr hs) ∧
        ‖(p1ttJ B.CT B.T_hle q.down.1).1‖ < ntSpA1 B.CT := fun q =>
    (mem_p1kjT (D := D.cut ht hr hs) B.T_hle isCutoff_stdCutoff).1 q.down.2
  have hin : ∀ q : p1kxOU B (D.cut ht hr hs), p1ttJ B.CT B.T_hle q.down.1 ∈
      p1kxOO B.CT (D.nod.cut he he) := fun q => by
    obtain ⟨⟨k1, k2⟩, k3⟩ := (hm q).2.1
    exact ⟨⟨k1, lt_of_lt_of_le k2 hre'⟩, lt_of_lt_of_le k3 hse'⟩
  have hrad : ∀ q : p1kxOU B (D.cut ht hr hs), ‖q.down.1.1‖ < (p1bcTFam B.CT).r := fun q => by
    change ‖q.down.1.1‖ < 1
    refine (Prod.norm_def q.down.1.1).trans_lt (max_lt ?_ ?_)
    · have k := (hm q).1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at k
      exact k.trans_le (hte'.trans hc.ht)
    · exact (p1hy_mem_O q.down.2).1.trans_le ((ntSpA1_le_half B.CT).trans (by norm_num))
  -- the image under the coordinate change
  have hz0 : p1NEta hA B.CT.δ B.CT.h0 B.CT.hmono hD (p1nbIncl B.CT B.T_hle y₀)
      (Sum.inl (pt 0)) = 0 := p1to_eta_zero B.CT B.T_hle B.T_hE y₀
  have hE : ∀ q : p1kxOU B (D.cut ht hr hs), p1ttFv B.CT B.T_hle F q.down.1 ∈ ntEu B.CT := fun q =>
    p1kj_mem_ntEu B.T_hEc (M.zero hz0 _ (hin q) (p1to_eta_zero B.CT B.T_hle B.T_hE q.down.1.2))
  have hFJ : ∀ q : p1kxOU B (D.cut ht hr hs), p1ttJ B.CT B.T_hle (p1kjTm B.CT B.T_hle F q.down.1) =
      F (p1ttJ B.CT B.T_hle q.down.1) := fun q => p1kjTm_J (hE q)
  have hmem : ∀ q : p1kxOU B (D.cut ht hr hs), p1kjTm B.CT B.T_hle F q.down.1 ∈
      p1hgO B.CT isCutoff_stdCutoff D := fun q => by
    refine (mem_p1kjT B.T_hle isCutoff_stdCutoff).2 ⟨ball_subset_ball hte' (hm q).1, ?_, ?_⟩
    · rw [hFJ q]; exact M.maps _ (hin q)
    · rw [hFJ q, M.fst _ (hin q)]; exact (hm q).2.2
  have hτF : ∀ q : p1kxOU B (D.cut ht hr hs), (show p1kxOU B D from τ q) =
      ULift.up ⟨p1kjTm B.CT B.T_hle F q.down.1, hmem q⟩ := fun q => by
    have k := p1kx_objT_of (h := h) (L := L) (u := u) (Θ := Θ) (ψ := ψ)
      (ULift.up ⟨p1kjTm B.CT B.T_hle F q.down.1, hmem q⟩ : p1kxOU B D)
      (κ := D.κ₀ + q.down.1.1.1) (a := p1kjJT B q) (η := p1kjET B q) rfl
      ((congrArg Prod.fst (hFJ q)).trans (M.fst _ (hin q))) (by
        change P1kjSameMap D.A stdCutoff L u Θ ψ _ _ (p1NEta hA B.CT.δ B.CT.h0 B.CT.hmono hD
          (p1ttJ B.CT B.T_hle (p1kjTm B.CT B.T_hle F q.down.1)).2)
        rw [hFJ q]
        exact M.same _ (hin q))
    exact ULift.ext _ _ ((p1hg_iso_iff B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h _ _).1
      (p1kx_objT_iso (hτ q) k))
  have hpar : ∀ q : p1kxOU B (D.cut ht hr hs),
      (p1kjTm B.CT B.T_hle F q.down.1).1 = q.down.1.1 := fun q => by
    rw [p1kjTm_par, M.fst _ (hin q)]
    exact Prod.ext rfl (p1kb7_const _)
  refine
    { isOpen := oa
      isOpen' := ob
      rad := fun q hq => hq.2
      rad' := fun q hq => hq.2
      fib := p1by_fib_pre oa M.isOpen (hJs oa) (fun z hz => hz.1) M.fib
      fib' := p1by_fib_pre ob M.isOpen' (hJs ob) (fun z hz => hz.1) M.fib'
      mem := fun q => ⟨M.mem _ (hin q), hrad q⟩
      mem' := fun q => ?_
      par := fun q => ?_
      pt := fun q => ?_ }
  · rw [hτF q]
    refine ⟨?_, ?_⟩
    · change p1ttJ B.CT B.T_hle (p1kjTm B.CT B.T_hle F q.down.1) ∈ Gb
      rw [hFJ q]; exact M.mem' _ (hin q)
    · change ‖(p1kjTm B.CT B.T_hle F q.down.1).1‖ < _
      rw [hpar q]; exact hrad q
  · rw [hτF q]; exact hpar q
  · rw [hτF q]
    have ha : (F (p1ttJ B.CT B.T_hle q.down.1)).1 = (p1ttJ B.CT B.T_hle q.down.1).1 :=
      M.fst _ (hin q)
    have key := p1kxTpt_of (hc := hc) (h := h) H
      (⟨p1kjTm B.CT B.T_hle F q.down.1, hmem q⟩ : p1kxOT B D)
      (x₁ := x₁ (p1ttJ B.CT B.T_hle q.down.1)) (V := p1kjM L u Θ (p1kjET B q))
      (U := Ua (p1ttJ B.CT B.T_hle q.down.1)) (U' := Ub (F (p1ttJ B.CT B.T_hle q.down.1)))
    change _ → _ → _ → _ → _ → _ → P1kxTpt h hc X ψ _ S _ (p1kbK D q.down.1) _ _ _ _ at key
    simp only [hFJ q, ha] at key
    have k2 := key (M.gp _ (hin q)) (M.lt _ (hin q)) (M.cen _ (hin q))
      (p1kx_cy_of (M.same _ (hin q))) (M.direct _ (hin q)) (M.reverse _ (hin q))
    change P1kxTpt h hc X ψ _ S _ _ _ _ _
      (Ub (p1ttJ B.CT B.T_hle (p1kjTm B.CT B.T_hle F q.down.1)))
    rw [hFJ q]
    exact k2

/-! ## The bundle chart -/

variable (Q h hc X L u Θ ψ y₀ S) in
/-- **The memoir's bundle chart at a centre at a triple point**, with the radii `t`, `r`, `s`: the
chart `(λ, a, η) ↦ ⊕_a exp_u(Θη)` with the modulus `κ₀ + λ` of Definition 3.9
(`GWMemoir.P1kjChartT`) together with the strong bundle in which a vector over `(λ, a, η)`
represents the form `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`.  The vector `ξ` is given by its coordinate in the fibre of `W`, and the fibre over `a` is the
image of the projection `ρ_a` in this coordinate; that this is the memoir's condition `ρ_a ξ = ξ`, with
`ρ_a` formed along `u` in the charts at the nodal values, is not stated.  Since `j` is
constant, the factor `δ(a, v)` of (3.9) does not occur. -/
def P1kxChartT (t r s : ℝ) (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hq : Q.QT D) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hlt : t ≤ D.t) (hle : r ≤ D.r)
    (τ : p1kxOU B (D.cut ht hr hs) → (p1hiFam (Q := Q) (.T D h hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kxTBd h hc hq X L u Θ ψ (p1nbIncl B.CT B.T_hle y₀) S ht hr hs hlt hle τ hτ⟩ ∧
    (∃ g, (p1kjPT B (D.cut ht hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.T D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1kxOU B (D.cut ht hr hs), P1kjObjT L u Θ ψ D.l (D.κ₀ + q.down.1.1.1) (p1kjJT B q)
      (p1kjET B q) ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ q)).1

/-- The chart under a bundle chart is a chart of Definition 3.9. -/
theorem P1kxChartT.chart {t r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y) :
    P1kjChartT Q L u Θ ψ D.l D.κ₀ t r s Y.1 := by
  obtain ⟨hq, ht, hr, hs, _, _, τ, hτ, rfl, hd, k⟩ := k
  exact ⟨D, h, hc, hq, ht, hr, hs, τ, hτ, rfl, rfl, hd, k⟩

/-- It is compatible with the family of `W`. -/
theorem P1kxChartT.sub {t r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y) : P1kjSub (p1hiFam (B := B) (Q := Q)) Y.1 :=
  p1kjT_sub k.chart

variable (h hc) in
/-- **The memoir's bundle charts at a triple point are strongly compatible with `W`**: for all small
radii such a chart exists, and every one is comparable, with forms, with a chart of the bundle
family of `W` whose base contains it as an open subset; its section represents `∂̄`. -/
theorem p1kxT_loc (hq : Q.QT D) (hR : P1kbTb B D.r) (hC : P1kjCen L u Θ ψ)
    (N : P1kxNd (B := B) X u ψ y₀ S D) : ∃ ε > 0, ∀ t r s : ℝ, t ≤ ε → r ≤ ε → s ≤ ε →
      (0 < t → 0 < r → 0 < s → ∃ Y, P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y) ∧
      ∀ Y, P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y →
        ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
          (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
          (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
          ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨e₁, he₁, hr₁, ht₁, G, G', U, U', H⟩ := p1kxT_fam (X := X) (S := S) h hc hq hR hC N
  obtain ⟨e₂, he₂, H₂⟩ := p1kj_trip_emb B.T_hE B.T_hEc B.T_h1
    (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) isCutoff_stdCutoff hC hc.rad.neck N.ball N.eq
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun t r s hte hre hse =>
    ⟨fun ht hr hs => ?_, fun Y hY => ?_⟩⟩
  · have hlt := hte.trans ((min_le_left _ _).trans ht₁)
    obtain ⟨τ, g, hd, hτ⟩ := H₂ t r s ht hr hs hlt (hre.trans (min_le_right _ _))
      (hse.trans (min_le_right _ _))
    have hinj : Injective τ := fun x x' e => by
      rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
    exact ⟨_, hq, ht, hr, hs, hlt, hre.trans ((min_le_left _ _).trans hr₁), τ, hinj, rfl, ⟨g, hd⟩,
      fun q => p1kx_objT_of (h := h) (τ q) (congrArg (D.κ₀ + ·) (hτ q).1) (hτ q).2.1 (hτ q).2.2⟩
  · obtain ⟨hq', ht, hr, hs, hlt, hle, τ, hτ, rfl, hd, k⟩ := hY
    have K := H t r s ht hr hs (hte.trans (min_le_left _ _)) (hre.trans (min_le_left _ _))
      (hse.trans (min_le_left _ _)) τ k
    exact ⟨.T D h hc hq', τ, hτ, fun _ => rfl, K.loc hd, K.dbar⟩

variable (B Q) in
/-- **Every normalized smooth map at a triple point has the data `P1kxNd`**, with given `l`,
`κ₀`. -/
theorem p1kxNd_exists (X : P1kwG) (hC : P1kjCen L u Θ ψ) (hcu : Continuous u) {l κ₀ : ℂ}
    (hl : P1TripLam l κ₀) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ (D : P1hgDat) (_ : P1hiTok B D) (_ : P1hiTc B D.r D.t) (_ : Q.QT D) (y₀ : (ntEuSc B.CT) 0)
      (S : ℝ), D.l = l ∧ D.κ₀ = κ₀ ∧ P1kxNd (B := B) X u ψ y₀ S D := by
  obtain ⟨D, h, hc, hq, el, ek, y₀, hy, he⟩ := p1kj_exists_DT B Q hl hu
  have eU : p1kwU B.CT hA hD D.A (p1nbIncl B.CT B.T_hle y₀) = u := funext he
  obtain ⟨S, ε, f, f', H⟩ := p1kw_exists_st (C := B.CT) («hA» := p1nb_isStdNeck B.CT)
    («hD» := p1nb_dense B.CT) (X := X) (T := D.A)
    (ψ := ψ) (y₀ := p1nbIncl B.CT B.T_hle y₀) B.T_h1 hC.atlas (p1kx_centre_smooth hC he)
    (by rw [eU]; exact hC.chart)
  exact ⟨D, h, hc, hq, y₀, S, el, ek, hy, he, ε, f, f', H⟩

variable (B Q) in
/-- **The memoir's bundle charts at every normalized smooth map at a triple point**: there are a
chart over `W` which contains `u` with the modulus `κ₀`, and parameters of the fibre coordinate at
`u`, for which the bundle charts exist and are strongly compatible with `W`, for all small radii. -/
theorem p1kxT_all (hQ : P1kdEx Q) (X : P1kwG) (hC : P1kjCen L u Θ ψ) (hcu : Continuous u)
    {l κ₀ : ℂ} (hl : P1TripLam l κ₀) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (y₀ : (ntEuSc B.CT) 0) (S : ℝ),
      D.l = l ∧ D.κ₀ = κ₀ ∧ P1kxNd (B := B) X u ψ y₀ S D ∧
      ∃ ε > 0, ∀ t r s : ℝ, t ≤ ε → r ≤ ε → s ≤ ε →
        (0 < t → 0 < r → 0 < s → ∃ Y, P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y) ∧
        ∀ Y, P1kxChartT Q h hc X L u Θ ψ y₀ S t r s Y →
          ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
            (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
            (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
            ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨D, h, hc, hq, y₀, S, el, ek, N⟩ := p1kxNd_exists B Q X hC hcu hl hu
  exact ⟨D, h, hc, y₀, S, el, ek, N, p1kxT_loc h hc hq (hQ.eT D hq) hC N⟩

end GWMemoir
