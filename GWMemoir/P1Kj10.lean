import GWMemoir.P1Kj8
import GWMemoir.P1Kj9
import GWMemoir.P1Kc2

/-!
# The memoir's charts at smooth centres with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9.

* `p1kjLin ψ R`: the chart `R⁻¹ ψ`; `p1kjGl_lin`: the glueing in `R⁻¹ψ` is the glueing in `ψ`;
* **`p1kj_exists_cen`**: a map `u = T · ex(η_y)` on the two spheres, smooth on both components, has a
  frame `Θ` with `P1kjCen L u Θ (R⁻¹ψ)`, for every chart `ψ` at the nodal value in which `exp` is
  affine;
* `P1kjChartN`: the memoir's chart at `u`, `(a, η) ↦ ⊕_a exp_u(Θη)`, as a uniformizer of the category
  of all stable maps of the class;
* **`p1kjN_exists`**: it exists for every normalized smooth `u` and all small radii;
  **`p1kjN_sub`**: it is compatible with the family `p1hiFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. A linear change of the chart at the nodal value -/

section Lin

/-- The chart `R⁻¹ ψ`. -/
def p1kjLin (ψ : OpenPartialHomeomorph S2 E2) (R : E2 ≃L[ℝ] E2) : OpenPartialHomeomorph S2 E2 :=
  ψ.trans R.symm.toHomeomorph.toOpenPartialHomeomorph

variable {ψ : OpenPartialHomeomorph S2 E2} (R : E2 ≃L[ℝ] E2)

lemma p1kjLin_apply (p : S2) : p1kjLin ψ R p = R.symm (ψ p) := rfl

lemma p1kjLin_symm (x : E2) : (p1kjLin ψ R).symm x = ψ.symm (R x) := rfl

lemma p1kjLin_source : (p1kjLin ψ R).source = ψ.source := by
  rw [p1kjLin, OpenPartialHomeomorph.trans_source]
  exact inter_eq_left.2 fun _ _ => mem_univ _

/-- **The glueing does not depend on `R`.** -/
theorem p1kjGl_lin (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2) :
    p1kjGl (p1kjLin ψ R) β a W = p1kjGl ψ β a W := funext fun y => by
  unfold p1kjGl
  simp only [p1kjLin_apply, p1kjLin_symm, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

lemma p1kjLin_atlas (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) :
    p1kjLin ψ R ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 := by
  have hR : R.symm.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ 𝐈 := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨R.symm.contDiff.contDiffOn, R.contDiff.contDiffOn⟩
  intro e' he'
  obtain ⟨h1, h2⟩ := hψ e' he'
  refine ⟨?_, ?_⟩
  · rw [p1kjLin, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝐈).trans ((contDiffGroupoid ∞ 𝐈).symm hR) h1
  · rw [p1kjLin, ← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝐈).trans h2 hR

lemma p1kjLin_mfderiv (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) {q : S2} (hq : q ∈ ψ.source)
    (v : E2) : (mfderiv 𝐈 𝐈 (p1kjLin ψ R) q v : E2) = R.symm (mfderiv 𝐈 𝐈 ψ q v : E2) := by
  have h1 : MDifferentiableAt 𝐈 𝐈 ψ q := ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
    (ψ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝐈 𝐈 R.symm (ψ q) := R.symm.differentiableAt.mdifferentiableAt
  have h := mfderiv_comp (I' := 𝐈) q h2 h1
  have k := congrArg (fun L : TangentSpace 𝐈 q →L[ℝ] E2 => L v) h
  refine Eq.trans k ?_
  change (mfderiv 𝐈 𝐈 R.symm (ψ q) : E2 →L[ℝ] E2) (mfderiv 𝐈 𝐈 ψ q v : E2) = _
  rw [mfderiv_eq_fderiv, R.symm.fderiv]
  rfl

lemma p1kjLin_aff {L : LocalAddition E2 S2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (h : P1kjAff L ψ) : P1kjAff L (p1kjLin ψ R) := by
  obtain ⟨r, hr, h⟩ := h
  set c : ℝ := ‖(R : E2 →L[ℝ] E2)‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hb : ∀ x : E2, ‖R.symm x‖ < r / c → ‖x‖ < r := fun x hx => by
    calc ‖x‖ = ‖R (R.symm x)‖ := by rw [R.apply_symm_apply]
      _ ≤ ‖(R : E2 →L[ℝ] E2)‖ * ‖R.symm x‖ := (R : E2 →L[ℝ] E2).le_opNorm _
      _ ≤ c * ‖R.symm x‖ := by gcongr; linarith
      _ < c * (r / c) := by gcongr
      _ = r := by field_simp
  refine ⟨r / c, by positivity, fun p hp hp' V hV => ?_⟩
  rw [p1kjLin_source] at hp ⊢
  rw [norm_tangentSpace_vectorSpace] at hV
  have hV' : ‖(R.symm (mfderiv 𝐈 𝐈 ψ p V : E2) : E2)‖ < r / c := by
    rw [← p1kjLin_mfderiv R hψ hp V]; exact hV
  obtain ⟨h1, h2⟩ := h p hp (hb _ hp') V (by
    rw [norm_tangentSpace_vectorSpace]; exact hb _ hV')
  refine ⟨h1, ?_⟩
  rw [p1kjLin_apply, h2, map_add, p1kjLin_apply]
  exact congrArg (fun w : E2 => R.symm (ψ p) + w) (p1kjLin_mfderiv R hψ hp V).symm

/-- An injective linear map of `ℝ²` is an isomorphism. -/
lemma p1kj_exists_equiv {S : E2 →L[ℝ] E2} (hS : Injective S) :
    ∃ R : E2 ≃L[ℝ] E2, ∀ v, R v = S v :=
  ⟨(LinearEquiv.ofInjectiveEndo (S : E2 →ₗ[ℝ] E2) hS).toContinuousLinearEquiv, fun _ => rfl⟩

end Lin

/-! ## 2. The frame at a smooth centre -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "𝐖" => p1kjW hA δ h0 hmono hD

/-- **A smooth centre `u = T · ex(η_{y₀})` has a frame**, for every chart `ψ` at the nodal value in
which `exp` is affine, after a linear change of `ψ`, which does not change the glueing. -/
theorem p1kj_exists_cen {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    (hu₁ : ContMDiff 𝐈 𝐈 ∞ fun y => u (Sum.inl y)) (hu₂ : ContMDiff 𝐈 𝐈 ∞ fun y => u (Sum.inr y))
    (hn : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2))) (T : P1hdTw twoSpheres) {y₀ : EU 0}
    (hu : ∀ z, p1Mob (T.c z) (𝐖 y₀ z) = u z) {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (hs : u (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u (Sum.inl (pt 2))) = 0) (ha : P1kjAff L ψ) :
    ∃ (Θ : twoSpheres.S → E2 →L[ℝ] E2) (R : E2 ≃L[ℝ] E2), P1kjCen L u Θ (p1kjLin ψ R) := by
  have hus : ContMDiff 𝐈 𝐈 ∞ u := fun z => by
    rcases z with y | y
    · exact (hu₁.sumElim hu₂).congr (fun z => by rcases z with z | z <;> rfl) _
    · exact (hu₁.sumElim hu₂).congr (fun z => by rcases z with z | z <;> rfl) _
  have hys : ContMDiff 𝐈 𝐈 ∞ (𝐖 y₀) := by
    have e : 𝐖 y₀ = fun z => p1Mob (p1hdInv (T.c z)) (u z) := funext fun z => by
      rw [← hu z, p1Mob_p1hdInv, p1MobInv_p1Mob]
    rw [e]
    intro z
    exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
      (f := fun z => (p1hdInv (T.c z), u z)) z (contMDiff_p1Mob _)
      ((p1hdInv_smoothAt (T.smooth z)).prodMk (hus z))
  have hη : P1kjSm p1NFold (ηA y₀) := by
    have hs : P1kjSm p1NFold (p1hiSec p1NFold (𝐖 y₀)) :=
      p1kj_sec_smooth contMDiff_p1NFold hys fun y => p1NLocEx_mem_img _ _
    have he : p1hiSec p1NFold (𝐖 y₀) = ηA y₀ := funext fun y => p1NLocInv_ex _ _
    rwa [he] at hs
  have hηs : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (p1NFold y) (ηA y₀ y) :=
    contMDiff_p1l_incD.comp hη
  obtain ⟨c₀, hc₀⟩ := T.const _ (mem_singleton _)
  have t1 := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _))
  have t2 := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _))
  have t1' : T.c (Sum.inl (pt 2)) = c₀ := t1.self_of_nhds
  have t2' : T.c (Sum.inr (pt 2)) = c₀ := t2.self_of_nhds
  have hm := Finset.mem_singleton_self (pt 2 : S2)
  have e₁ : ∀ y, p1Mob (T.c (Sum.inl y)) (p1NLoc.ex ⟨id y, ηA y₀ (Sum.inl y)⟩) = u (Sum.inl y) :=
    fun y => hu (Sum.inl y)
  have e₂ : ∀ y, p1Mob (T.c (Sum.inr y)) (p1NLoc.ex ⟨pt 2, ηA y₀ (Sum.inr y)⟩) = u (Sum.inr y) :=
    fun y => hu (Sum.inr y)
  obtain ⟨Θ₁, a1, a2, a3⟩ := p1kj_frame (b := id) (η := fun y => ηA y₀ (Sum.inl y))
    (T := fun y => T.c (Sum.inl y)) contMDiff_id (hηs.comp ContMDiff.inl)
    (T.smooth.comp ContMDiff.inl) {pt 2} (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      filter_upwards [t1] with y hy using hy.trans t1'.symm) (fun p hp => Finset.mem_singleton.1 hp)
    (ψ := fun _ => ψ) (fun _ _ => hψ) (fun p hp => by
      rw [Finset.mem_singleton.1 hp, e₁]; exact hs.1)
  obtain ⟨Θ₂, b1, b2, b3⟩ := p1kj_frame (b := fun _ => pt 2) (η := fun y => ηA y₀ (Sum.inr y))
    (T := fun y => T.c (Sum.inr y)) contMDiff_const (hηs.comp ContMDiff.inr)
    (T.smooth.comp ContMDiff.inr) {pt 2} (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      filter_upwards [t2] with y hy using hy.trans t2'.symm) (fun _ _ => rfl)
    (ψ := fun _ => ψ) (fun _ _ => hψ) (fun p hp => by
      rw [Finset.mem_singleton.1 hp, e₂, ← hn]; exact hs.1)
  have a3 := a3 _ hm
  have b3 := b3 _ hm
  have hWn : p1NLoc.ex ⟨pt 2, ηA y₀ (Sum.inr (pt 2))⟩ =
      p1NLoc.ex ⟨id (pt 2 : S2), ηA y₀ (Sum.inl (pt 2))⟩ := (p1kjW_node hA δ h0 hmono hD y₀).symm
  have hTn : T.c (Sum.inr (pt 2)) = T.c (Sum.inl (pt 2)) := t2'.trans t1'.symm
  rw [hWn, hTn] at b3
  obtain ⟨R, hR⟩ := p1kj_exists_equiv (p1kjRn_inj (b := id) (η := fun y => ηA y₀ (Sum.inl y))
    (T := fun y => T.c (Sum.inl y)) contMDiff_id (hηs.comp ContMDiff.inl)
    (T.smooth.comp ContMDiff.inl) hψ (p := pt 2) rfl (by rw [e₁]; exact hs.1))
  have hsn : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inl y) ∈ ψ.source :=
    hu₁.continuous.continuousAt.eventually (ψ.open_source.mem_nhds hs.1)
  have hsn' : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inr y) ∈ ψ.source :=
    hu₂.continuous.continuousAt.eventually (ψ.open_source.mem_nhds
      ((congrArg (· ∈ ψ.source) hn).mp hs.1))
  have hkey : ∀ {q q' : S2}, q = q' → ∀ X : E2,
      (mfderiv 𝐈 𝐈 ψ q X : E2) = (mfderiv 𝐈 𝐈 ψ q' X : E2) := by rintro q _ rfl X; rfl
  simp only [e₁] at a1
  simp only [e₂] at b1
  exact ⟨Sum.elim Θ₁ Θ₂, R,
    { u_main := hu₁
      u_ghost := hu₂
      node := hn
      frame_main := a1
      frame_ghost := b1
      frame_inj := fun z => by
        rcases z with y | y
        · exact a2 y
        · exact b2 y
      atlas := p1kjLin_atlas R hψ
      chart := ⟨by rw [p1kjLin_source]; exact hs.1, by rw [p1kjLin_apply, hs.2, map_zero]⟩
      affine := p1kjLin_aff R hψ ha
      near_main := by
        filter_upwards [a3, hsn] with y hy hy' v
        exact (p1kjLin_mfderiv R hψ hy' _).trans (R.symm_apply_eq.2
          ((hkey (e₁ y).symm _).trans ((hy v).trans (hR _).symm)))
      near_ghost := by
        filter_upwards [b3, hsn'] with y hy hy' v
        exact (p1kjLin_mfderiv R hψ hy' _).trans (R.symm_apply_eq.2
          ((hkey (e₂ y).symm _).trans ((hy v).trans (hR _).symm))) }⟩

end Two

/-! ## 3. The memoir's charts of the category of all stable maps -/

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

/-- The points `(a, η)` of the chart of type `N` with the radii `r`, `s` of `D`. -/
abbrev p1kjON (B : P1hiBase) (D : P1hfDat) : Type 1 :=
  p1hfOU (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) (p1nb_glueCharts B.CN)
    (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D

/-- Its M-polyfold structure. -/
abbrev p1kjPN (B : P1hiBase) (D : P1hfDat) : MPolyfold (p1kjON B D) :=
  p1hfPoly (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) (p1nb_glueCharts B.CN)
    (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D

/-- The section `η` of a point. -/
abbrev p1kjEN (B : P1hiBase) {D : P1hfDat} (q : p1kjON B D) : Section E2 twoSpheres :=
  p1NEta (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) q.down.1.2

/-- **The stable map `⊕_a exp_u(Θη)`** of the memoir's chart: over `a = 0` the nodal domain with
`exp_u(Θη)`, over `a ≠ 0` the glued surface with the map glued in the chart `ψ`. -/
def P1kjObjN {d : ℝ} (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2) (lab : Fin 3) (a : ℂ)
    (η : Section E2 twoSpheres) (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → α.dom = p1NDom0 lab ∧ HEq α.u (p1kjM L u Θ η)) ∧
  ∀ ha0 : a ≠ 0, ∃ ha : ‖a‖ < 1 / 2, α.dom = p1NDomSa lab a ha0 ha ∧
    HEq α.u fun x : S2 => p1kjGl ψ stdCutoff a (p1kjM L u Θ η) (nodeSa_mobInv (nodeSa_c a) x)

instance p1kj_fam_sub (i : P1hiIdx B Q) : Subsingleton (p1hiFam i).G := p1hi_hG B Q i

variable (Q) in
/-- **The memoir's chart at the centre `u`** with the radii `r`, `s`, as a uniformizer: its domain is
the set `{(a, η) : π_a η = η, |a| < s, ‖η‖ < r}` with its M-polyfold structure, its group is
trivial, and its objects are the stable maps `⊕_a exp_u(Θη)`. -/
def P1kjChartN (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (ψ : OpenPartialHomeomorph S2 E2) (lab : Fin 3) (r s : ℝ) (Ψ : p1hmZCat.Uniformizer) : Prop :=
  ∃ (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D) (hr : 0 < r) (hs : 0 < s)
    (τ : p1kjON B (D.cut hr hs) → (p1hiFam (Q := Q) (.N D h hc hq)).O) (hτ : Injective τ),
    Ψ = p1kjPull (p1hiFam (Q := Q) (.N D h hc hq)) (p1kjPN B (D.cut hr hs)) τ hτ ∧
    (∃ g, (p1kjPN B (D.cut hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.N D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1kjON B (D.cut hr hs), P1kjObjN L u Θ ψ lab q.down.1.1 (p1kjEN B q)
      ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ q)).1

variable {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
  {ψ : OpenPartialHomeomorph S2 E2}

/-- **The memoir's chart is compatible with the family.** -/
theorem p1kjN_sub {lab : Fin 3} {r s : ℝ} {Ψ : p1hmZCat.Uniformizer}
    (h : P1kjChartN Q L u Θ ψ lab r s Ψ) : P1kjSub (p1hiFam (B := B) (Q := Q)) Ψ := by
  obtain ⟨D, h, hc, hq, hr, hs, τ, hτ, rfl, ⟨g, hd⟩, -⟩ := h
  exact p1kjPull_isSub hd

variable (B Q) in
/-- A normalized map on the two spheres lies in a chart of the family over `a = 0`. -/
theorem p1kj_exists_D (lab : Fin 3) {w : S2} {u : C(twoSpheres.S, S2)}
    (hu : u ∈ p1hiGoodN (B.CN.δ 0) w) : ∃ D : P1hfDat, P1hiNok B D ∧ P1hiNc B D.r ∧ Q.QN D ∧
      D.lab = lab ∧ ∃ y : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
        (p1nb_dense B.CN)) 0, ‖y‖ < D.r ∧ ∀ z, p1Mob (D.A.c z) (p1kjW (p1nb_isStdNeck B.CN) B.CN.δ
          B.CN.h0 B.CN.hmono (p1nb_dense B.CN) y z) = u z := by
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  obtain ⟨T, -, hT⟩ := p1hi_countable_goodN (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
    (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN lab w
  obtain ⟨⟨D, ⟨h1, h2, h3⟩, h4⟩, -, y, hy, he⟩ := hT u hu
  exact ⟨D, h1, h2, h3, h4, y, hy, fun z => congrFun he z⟩

variable (B Q) in
/-- **The memoir's chart exists for all small radii**, at every normalized smooth centre with one
node. -/
theorem p1kjN_exists (hC : P1kjCen L u Θ ψ) (hc : Continuous u) (lab : Fin 3) {w : S2}
    (hu : (⟨u, hc⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε → ∃ Ψ, P1kjChartN Q L u Θ ψ lab r s Ψ := by
  obtain ⟨D, h, hNc, hq, hl, y, hy, he⟩ := p1kj_exists_D B Q lab hu
  obtain ⟨ε, hε, H⟩ := p1kj_two_emb (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.N_h1 B.CN.hδ0 B.CN.hδ
    (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi) isCutoff_stdCutoff hC hNc.rad.neck le_rfl hy he
  refine ⟨ε, hε, fun r s hr hs hrε hsε => ?_⟩
  obtain ⟨τ, g, hd, -, hτ⟩ := H r s hr hs hrε hsε
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  refine ⟨_, D, h, hNc, hq, hr, hs, τ, hinj, rfl, ⟨g, hd⟩, fun q => ⟨fun a0 => ?_, fun a0 => ?_⟩⟩
  · obtain ⟨e1, e2, -⟩ := hτ q
    have a0' : (τ q).down.1.1 = 0 := e1.trans a0
    obtain ⟨k1, k2⟩ := p1hfObj_zero_dom_u h (τ q).down a0'
    rw [hl] at k1
    exact ⟨k1, k2.trans (heq_of_eq (e2 a0))⟩
  · obtain ⟨e1, -, e2⟩ := hτ q
    have a0' : (τ q).down.1.1 ≠ 0 := fun h => a0 (e1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hfObj_ne_dom_u h (τ q).down a0'
    have hh := p1hf_a_half (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1NDomSa lab a' h1 h2 = p1NDomSa lab a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a0' hh a0 e1
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq (funext fun x => ?_))⟩
    have k4 := congrFun (e2 a0) (nodeSa_mobInv (nodeSa_c q.down.1.1) x)
    refine Eq.trans ?_ k4
    unfold p1hfMapSa
    rw [e1]

end Fam

end GWMemoir
