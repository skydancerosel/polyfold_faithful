import GWMemoir.P1Kw17

/-!
# The memoir's bundle charts at a map with one node are compatible with `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4.

* `P1kwNd`: the data of the memoir's bundle at a centre `u` with one node: a chart over `W` which
  contains `u`, the parameters of the fibre coordinate at `u`;
* **`p1kwN_fam`**: the fibre maps over the memoir's chart, for all small radii;
* **`P1kwChartN`**: the memoir's bundle chart, `P1kwChartN.chart`: a chart of Definition 3.9 with the
  strong bundle in which a vector over `(a, η)` represents `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`;
* **`p1kwN_loc`**: for all small radii it exists, it is comparable, with forms, with a bundle chart of
  `W`, and its section represents `∂̄`; **`p1kwN_all`**: at every normalized smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r)
  (X : P1kwG) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
  (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0) (S : ℝ)

local notation "hA" => p1nb_isStdNeck B.CN
local notation "hD" => p1nb_dense B.CN
local notation "ηA" => p1NEta (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
local notation "EA" => p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)

/-- **The data of the memoir's bundle at a centre with one node**: `u = M_{A(z)} W_{y₀}(z)` lies in
the chart `D` over `W`, and `S` is a height above which `u` lies in the chart `ψ` at the nodal
value. -/
structure P1kwNd (D : P1hfDat) : Prop where
  ball : ‖y₀‖ < D.r
  eq : ∀ z, p1Mob (D.A.c z) (p1kjW hA B.CN.δ B.CN.h0 B.CN.hmono hD y₀ z) = u z
  st : ∃ ε f f', P1kwSt B.CN hA hD X D.A ψ y₀ S ε f f'

variable {h hc X L u Θ ψ y₀ S}

/-- Two objects which are the memoir's glued map are isomorphic. -/
lemma p1kw_objN_iso {d : ℝ} {lab : Fin 3} {a : ℂ} {η : Section E2 twoSpheres}
    {α α' : StableMap omS2 3 3 d} (k : P1kjObjN L u Θ ψ lab a η α)
    (k' : P1kjObjN L u Θ ψ lab a η α') : Nonempty (α.Iso α') := by
  have key : ∀ (α α' : StableMap omS2 3 3 d), α.dom = α'.dom → HEq α.u α'.u →
      Nonempty (α.Iso α') := by
    rintro ⟨X, u, _, _, _, _, _, _⟩ ⟨X', u', _, _, _, _, _, _⟩ e1 e2
    obtain rfl : X = X' := e1
    obtain rfl : u = u' := eq_of_heq e2
    exact ⟨⟨NodalSurface.Iso.refl _, fun _ => rfl⟩⟩
  by_cases h0 : a = 0
  · obtain ⟨e1, e2⟩ := k.1 h0
    obtain ⟨e1', e2'⟩ := k'.1 h0
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)
  · obtain ⟨_, e1, e2⟩ := k.2 h0
    obtain ⟨_, e1', e2'⟩ := k'.2 h0
    exact key _ _ (e1.trans e1'.symm) (e2.trans e2'.symm)

/-- The object at a point with the same map is the memoir's glued map. -/
lemma p1kw_objN_of (y : p1kwOO B D) {a : ℂ} {η : Section E2 twoSpheres} (e : y.1.1 = a)
    (k : P1kjSameMap D.A stdCutoff L u Θ ψ a η (ηA y.1.2)) :
    P1kjObjN L u Θ ψ D.lab a η (p1hfObj h y) := by
  subst e
  refine ⟨fun a0 => ?_, fun a0 => ?_⟩
  · obtain ⟨k1, k2⟩ := p1hfObj_zero_dom_u h y a0
    exact ⟨k1, k2.trans (heq_of_eq (k.1 a0))⟩
  · obtain ⟨k1, k2⟩ := p1hfObj_ne_dom_u h y a0
    exact ⟨p1hf_a_half y, k1, k2.trans (heq_of_eq (funext fun x =>
      congrFun (k.2 a0) (nodeSa_mobInv (nodeSa_c y.1.1) x)))⟩

/-- The same map, as the condition `P1kwCy`. -/
lemma p1kw_cy_of {a : ℂ} {η : Section E2 twoSpheres} {x : (EA) 0}
    (k : P1kjSameMap D.A stdCutoff L u Θ ψ a η (ηA x)) :
    P1kwCy B.CN hA hD D.A ψ a (p1kjM L u Θ η) x :=
  ⟨fun a0 z => congrFun (k.1 a0) z, fun a0 y => congrFun (k.2 a0) y⟩

/-- **`W_{y₀}` is smooth.** -/
lemma p1kw_centre_smooth (hC : P1kjCen L u Θ ψ)
    (hu : ∀ z, p1Mob (D.A.c z) (p1kjW hA B.CN.δ B.CN.h0 B.CN.hmono hD y₀ z) = u z) :
    ContMDiff 𝐈 𝐈 ∞ (p1bxPre (ηA y₀) : twoSpheres.S → S2) := by
  have hus : ContMDiff 𝐈 𝐈 ∞ u := fun z => by
    rcases z with y | y
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
  have e : (p1bxPre (ηA y₀) : twoSpheres.S → S2) = fun z => p1Mob (p1hdInv (D.A.c z)) (u z) :=
    funext fun z => by
      rw [← hu z, p1Mob_p1hdInv, p1MobInv_p1Mob]
  rw [e]
  intro z
  exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun z => (p1hdInv (D.A.c z), u z)) z (contMDiff_p1Mob _)
    ((p1hdInv_smoothAt (D.A.smooth z)).prodMk (hus z))

variable (h hc) in
set_option maxHeartbeats 1000000 in
-- the coordinate change of the bases and both families of fibre maps are combined
/-- **The fibre maps over the memoir's chart exist for all small radii.** -/
theorem p1kwN_fam (hq : Q.QN D) (hR : P1kaNb B D.r) (hC : P1kjCen L u Θ ψ)
    (N : P1kwNd (B := B) X u ψ y₀ S D) : ∃ ε > 0, ε ≤ D.r ∧ ∃ G G' U U', ∀ (r s : ℝ) (hr : 0 < r)
      (hs : 0 < s), r ≤ ε → s ≤ ε → ∀ τ : p1kjON B (D.cut hr hs) →
        (p1hiFam (Q := Q) (.N D h hc hq)).O,
        (∀ q, P1kjObjN L u Θ ψ D.lab q.down.1.1 (p1kjEN B q)
          ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ q)).1) →
        P1kwNFam h hc hq X L u Θ ψ y₀ S hr hs τ G G' U U' := by
  obtain ⟨hyr, hu, εt, f, f', H⟩ := N
  obtain ⟨e₀, he₀, H₀⟩ := p1kj_two_amb hA B.CN.δ B.CN.h0 B.CN.hmono hD (p1nb_glueCharts B.CN)
    (p1nb_sigDisc B.CN) B.N_h1 B.CN.hδ0 B.CN.hδ (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi)
    isCutoff_stdCutoff hC hc.rad.neck le_rfl hyr hu
  obtain ⟨V, V', F, -, hV, hF, -, -, hsub, hmap, -, -, -, hF0, hsame, -⟩ :=
    H₀ e₀ e₀ he₀ he₀ le_rfl le_rfl
  have h00 : ((0 : ℂ), (0 : (EA) 0)) ∈ V := hsub ⟨p1NO_axis hA B.CN.δ B.CN.h0 B.CN.hmono hD
    (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff he₀
      (by rw [norm_zero]; exact saA1_pos _), by
        change ‖(0 : ℂ)‖ < e₀; rw [norm_zero]; exact he₀⟩
  -- the centre
  have hys := p1kw_centre_smooth hC hu
  have eU : p1kwU B.CN hA hD D.A y₀ = u := funext hu
  -- the map `s ↦ (s.1, 0)` and the points `x₁`
  set P₀ : (parDom ℂ (EA)) 0 → (parDom ℂ (EA)) 0 := fun s => (s.1, 0) with hP₀
  have hP₀s : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := parDom ℂ (EA)) W P₀ := fun hW =>
    IsScSmooth.scPair (p1nsi_isScDomain hW)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW))
      (isScSmooth_const_of_mem_smooth (p1nsi_isScDomain hW) (Submodule.zero_mem _))
  have hP₀c : Continuous P₀ := continuous_fst.prodMk continuous_const
  have hVd := p1nsi_isScDomain (Y := parDom ℂ (EA)) hV
  set W₁ : Set ((parDom ℂ (EA)) 0) := P₀ ⁻¹' V with hW₁
  have hW₁o : IsOpen W₁ := hV.preimage hP₀c
  set x₁ : (parDom ℂ (EA)) 0 → (EA) 0 := fun s => (F (P₀ s)).2 with hx₁
  have hFsnd : IsScSmooth (E := parDom ℂ (EA)) (F := EA) V fun s => (F s).2 :=
    ((ScBanach.prodSndOp (ScBanach.const ℂ) _).isScSmooth
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) isOpen_univ)).comp hVd
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) isOpen_univ) hF (fun _ _ => mem_univ _)
  have hx₁s : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W → W ⊆ W₁ →
      IsScSmooth (E := parDom ℂ (EA)) (F := EA) W x₁ := fun hW hs =>
    IsScSmooth.comp (f := P₀) (g := fun s : (parDom ℂ (EA)) 0 => (F s).2)
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) hW) hVd hFsnd (hP₀s hW) hs
  have hfst : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := ScBanach.const ℂ) W fun s => s.1 := fun hW =>
    (ScBanach.prodFstOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW)
  have hsnd : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := EA) W fun s => s.2 := fun hW =>
    (ScBanach.prodSndOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW)
  have hbase : ∀ y : (EA) 0, x₁ ((0 : ℂ), y) = y₀ := fun y => congrArg Prod.snd hF0
  -- the two families of fibre maps
  have o₁ : IsOpen (V ∩ W₁) := hV.inter hW₁o
  obtain ⟨Ga, Ua, Ua', a1, a2, a3, a4, -, a6⟩ := p1kw_maps B.N_s0 (p1nb_glueCharts B.CN) B.N_h1 H hys
    hc.rad.neck hR.fib hyr o₁ (s₀ := ((0 : ℂ), (0 : (EA) 0))) ⟨h00, h00⟩ (hfst o₁) rfl
    (hx₁s o₁ inter_subset_right) (hFsnd.of_subset
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) o₁) inter_subset_left) (hbase 0) (hbase 0)
  obtain ⟨Gb, Ub', Ub, b1, b2, b3, -, b5, b6⟩ := p1kw_maps B.N_s0 (p1nb_glueCharts B.CN) B.N_h1 H hys
    hc.rad.neck hR.fib hyr hW₁o (s₀ := ((0 : ℂ), y₀)) h00 (hfst hW₁o) rfl
    (hx₁s hW₁o subset_rfl) (hsnd hW₁o) (hbase y₀) rfl
  -- the radii
  have hΦ : IsOpen {s : (parDom ℂ (EA)) 0 | ‖s.1‖ < (p1kwΦ B).r} :=
    isOpen_lt continuous_fst.norm continuous_const
  have hFc : ContinuousOn F V := hF.isSc1.isSc0.continuousOn_base
  have oG := a1.inter hΦ
  have oG' := b1.inter hΦ
  have oB : IsOpen ((Ga ∩ {s | ‖s.1‖ < (p1kwΦ B).r}) ∩
      (V ∩ F ⁻¹' (Gb ∩ {s | ‖s.1‖ < (p1kwΦ B).r}))) :=
    oG.inter (hFc.isOpen_inter_preimage hV oG')
  have hrz : ‖(0 : ℂ)‖ < (p1kwΦ B).r := by rw [norm_zero]; exact (p1kwΦ B).r_pos
  obtain ⟨e₁, he₁, hbox⟩ := p1kj_box hA B.CN.δ B.CN.h0 B.CN.hmono hD oB
    ⟨⟨a2, hrz⟩, h00, by rw [mem_preimage, hF0]; exact ⟨b2, hrz⟩⟩
  refine ⟨min (min e₀ e₁) D.r, lt_min (lt_min he₀ he₁) D.pos, min_le_right _ _,
    Ga ∩ {s | ‖s.1‖ < (p1kwΦ B).r}, Gb ∩ {s | ‖s.1‖ < (p1kwΦ B).r}, Ua, Ub,
    fun r s hr hs hre hse τ hτ => ?_⟩
  have hr0 : r ≤ e₀ := hre.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs0 : s ≤ e₀ := hse.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r ≤ e₁ := hre.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs1 : s ≤ e₁ := hse.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- the points
  have hcut : ∀ q : p1kjON B (D.cut hr hs), q.down.1 ∈ p1kwOO B (D.cut he₀ he₀) := fun q => by
    obtain ⟨⟨k1, k2⟩, k3⟩ := q.down.2
    exact ⟨⟨k1, (show ‖q.down.1.2‖ < r from k2).trans_le hr0⟩,
      (show ‖q.down.1.1‖ < s from k3).trans_le hs0⟩
  have hcut0 : ∀ q : p1kjON B (D.cut hr hs), ((q.down.1.1, 0) : (parDom ℂ (EA)) 0) ∈
      p1kwOO B (D.cut he₀ he₀) := fun q =>
    ⟨p1NO_axis hA B.CN.δ B.CN.h0 B.CN.hmono hD (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
      isCutoff_stdCutoff he₀ ((mem_p1NO hA B.CN.δ B.CN.h0 B.CN.hmono hD (p1nb_glueCharts B.CN)
        (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff).1 q.down.2.1).1, (hcut q).2⟩
  have hin : ∀ q : p1kjON B (D.cut hr hs), _ := fun q => hbox q.down.1
    ((show ‖q.down.1.1‖ < s from q.down.2.2).trans_le hs1)
    ((show ‖q.down.1.2‖ < r from q.down.2.1.2).trans_le hr1)
  have hτF : ∀ q : p1kjON B (D.cut hr hs), (show p1kjON B D from τ q).down =
      ⟨F q.down.1, (hmap _ (hcut q)).1⟩ := fun q => by
    have k := p1kw_objN_of (h := h) (⟨F q.down.1, (hmap _ (hcut q)).1⟩ : p1kwOO B D)
      (hsame _ (hcut q)).1 (hsame _ (hcut q)).2
    obtain ⟨i⟩ := p1kw_objN_iso (hτ q) k
    exact p1hf_inj h _ _ B.N_h1 i
  refine
    { isOpen := oG
      isOpen' := oG'
      rad := fun q hq => hq.2
      rad' := fun q hq => hq.2
      fib := a4.mono oG inter_subset_left
      fib' := b5.mono oG' inter_subset_left
      mem := fun q => (hin q).1
      mem' := fun q => ?_
      fst := fun q => ?_
      pt := fun q => ?_ }
  · rw [hτF q]; exact (hin q).2.2
  · rw [hτF q]; exact (hsame _ (hcut q)).1
  · rw [hτF q]
    obtain ⟨m1, m2⟩ := hsame _ (hcut q)
    obtain ⟨-, m3⟩ := hsame _ (hcut0 q)
    -- `x₁` gives the glued centre
    have hx : P1kwCx B.CN hA hD D.A ψ y₀ q.down.1.1 (x₁ q.down.1) := by
      have e0 : ηA (0 : (EA) 0) = 0 := p1NEta_zero ..
      have k := p1kw_cy_of m3
      rw [show ηA ((q.down.1.1, (0 : (EA) 0)) : (parDom ℂ (EA)) 0).2 = 0 from e0, p1kjM_zero,
        ← eU] at k
      exact k
    have hfe : x₁ (F q.down.1) = x₁ q.down.1 := by
      change (F ((F q.down.1).1, 0)).2 = (F (q.down.1.1, 0)).2
      rw [m1]
    obtain ⟨g1, g2, g3, -⟩ := a6 _ (hin q).1.1 hx
    have b6' := b6 _ (hin q).2.2.1
    rw [hfe, m1] at b6'
    obtain ⟨-, -, -, g4⟩ := b6' hx
    have key := p1kwNpt_of (hc := hc) (h := h) H
      (⟨F q.down.1, (hmap _ (hcut q)).1⟩ : p1kwOO B D) (x₁ := x₁ q.down.1)
      (V := p1kjM L u Θ (p1kjEN B q)) (U := Ua q.down.1) (U' := Ub (F q.down.1))
    change (F q.down.1).1 = q.down.1.1 at m1
    simp only [m1] at key
    exact key g1 g2 hx (p1kw_cy_of m2) g3 g4

/-! ## The bundle chart -/

variable (Q h hc X L u Θ ψ y₀ S) in
/-- **The memoir's bundle chart at a centre with one node**, with the radii `r`, `s`: the chart
`(a, η) ↦ ⊕_a exp_u(Θη)` of Definition 3.9 (`GWMemoir.P1kjChartN`) together with the strong bundle in
which a vector over `(a, η)` represents the form `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`.  The vector `ξ` is given by its coordinate in the fibre of `W`, and the fibre over `a` is the
image of the projection `ρ_a` in this coordinate; that this is the memoir's condition `ρ_a ξ = ξ`, with
`ρ_a` formed along `u` in the charts at the nodal values, is not stated. -/
def P1kwChartN (r s : ℝ) (Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ) : Prop :=
  ∃ (hq : Q.QN D) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
    (τ : p1kjON B (D.cut hr hs) → (p1hiFam (Q := Q) (.N D h hc hq)).O) (hτ : Injective τ),
    Y = ⟨_, p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ⟩ ∧
    (∃ g, (p1kjPN B (D.cut hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.N D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1kjON B (D.cut hr hs), P1kjObjN L u Θ ψ D.lab q.down.1.1 (p1kjEN B q)
      ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ q)).1

/-- The chart under a bundle chart is a chart of Definition 3.9. -/
theorem P1kwChartN.chart {r s : ℝ} {Y : Σ Ψ : p1hmZCat.Uniformizer, P1hmBd Ψ}
    (k : P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y) : P1kjChartN Q L u Θ ψ D.lab r s Y.1 := by
  obtain ⟨hq, hr, hs, _, τ, hτ, rfl, hd, k⟩ := k
  exact ⟨D, h, hc, hq, hr, hs, τ, hτ, rfl, hd, k⟩

variable (h hc) in
/-- **The memoir's bundle charts at a centre with one node are strongly compatible with `W`**: for
all small radii such a chart exists, and every one is comparable, with forms, with a chart of the
bundle family of `W` whose base contains it as an open subset; its section represents `∂̄`. -/
theorem p1kwN_loc (hq : Q.QN D) (hR : P1kaNb B D.r) (hC : P1kjCen L u Θ ψ)
    (N : P1kwNd (B := B) X u ψ y₀ S D) : ∃ ε > 0, ∀ r s : ℝ, r ≤ ε → s ≤ ε →
      (0 < r → 0 < s → ∃ Y, P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y) ∧
      ∀ Y, P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y →
        ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
          (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
          (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
          ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨e₁, he₁, hle₁, G, G', U, U', H⟩ := p1kwN_fam (X := X) (S := S) h hc hq hR hC N
  obtain ⟨e₂, he₂, H₂⟩ := p1kj_two_emb hA B.CN.δ B.CN.h0 B.CN.hmono hD (p1nb_glueCharts B.CN)
    (p1nb_sigDisc B.CN) B.N_h1 B.CN.hδ0 B.CN.hδ (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi)
    isCutoff_stdCutoff hC hc.rad.neck le_rfl N.ball N.eq
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun r s hre hse => ⟨fun hr hs => ?_, fun Y hY => ?_⟩⟩
  · obtain ⟨τ, g, hd, -, hτ⟩ := H₂ r s hr hs (hre.trans (min_le_right _ _))
      (hse.trans (min_le_right _ _))
    have hinj : Injective τ := fun x x' e => by
      rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
    exact ⟨_, hq, hr, hs, hre.trans ((min_le_left _ _).trans hle₁), τ, hinj, rfl, ⟨g, hd⟩,
      fun q => p1kw_objN_of (h := h) (τ q).down (hτ q).1 (hτ q).2⟩
  · obtain ⟨hq', hr, hs, hle, τ, hτ, rfl, hd, k⟩ := hY
    have K := H r s hr hs (hre.trans (min_le_left _ _)) (hse.trans (min_le_left _ _)) τ k
    exact ⟨.N D h hc hq', τ, hτ, fun _ => rfl, K.loc hd, K.dbar⟩

variable (B Q) in
/-- **Every normalized smooth map with one node has the data `P1kwNd`.** -/
theorem p1kwNd_exists (X : P1kwG) (hC : P1kjCen L u Θ ψ) (hcu : Continuous u) (lab : Fin 3) {w : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ (D : P1hfDat) (_ : P1hiNok B D) (_ : P1hiNc B D.r) (_ : Q.QN D) (y₀ : (EA) 0) (S : ℝ),
      D.lab = lab ∧ P1kwNd (B := B) X u ψ y₀ S D := by
  obtain ⟨D, h, hc, hq, hl, y₀, hy, he⟩ := p1kj_exists_D B Q lab hu
  have eU : p1kwU B.CN hA hD D.A y₀ = u := funext he
  obtain ⟨S, ε, f, f', H⟩ := p1kw_exists_st (C := B.CN) («hA» := p1nb_isStdNeck B.CN)
    («hD» := p1nb_dense B.CN) (X := X) (T := D.A)
    (ψ := ψ) (y₀ := y₀) B.N_h1 hC.atlas (p1kw_centre_smooth hC he) (by rw [eU]; exact hC.chart)
  exact ⟨D, h, hc, hq, y₀, S, hl, hy, he, ε, f, f', H⟩

variable (B Q) in
/-- **The memoir's bundle charts at every normalized smooth map with one node**: there are a chart
over `W` which contains `u`, and parameters of the fibre coordinate at `u`, for which the bundle
charts exist and are strongly compatible with `W`, for all small radii. -/
theorem p1kwN_all (hQ : P1kdEx Q) (X : P1kwG) (hC : P1kjCen L u Θ ψ) (hcu : Continuous u)
    (lab : Fin 3) {w : S2} (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (y₀ : (EA) 0) (S : ℝ), D.lab = lab ∧
      P1kwNd (B := B) X u ψ y₀ S D ∧ ∃ ε > 0, ∀ r s : ℝ, r ≤ ε → s ≤ ε →
        (0 < r → 0 < s → ∃ Y, P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y) ∧
        ∀ Y, P1kwChartN Q h hc X L u Θ ψ y₀ S r s Y →
          ∃ (i : P1hiIdx B Q) (τ : Y.1.O → (p1hiFam i).O), Injective τ ∧
            (∀ q, Y.1.obj q = (p1hiFam i).obj (τ q)) ∧
            (∀ q, P1zbLocAt Y.2.toB (p1keBd i).toB q (τ q)) ∧
            ∀ q, Y.2.Rep (Y.2.sec q) ((Y.1.obj (Y.2.D.p (Y.2.sec q))).1.dbar jStd) := by
  obtain ⟨D, h, hc, hq, y₀, S, hl, N⟩ := p1kwNd_exists B Q X hC hcu lab hu
  exact ⟨D, h, hc, y₀, S, hl, N, p1kwN_loc h hc hq (hQ.eN D hq) hC N⟩

end GWMemoir
