import GWMemoir.P1OrNCon
import GWMemoir.P1OrSm3Cont

/-!
# ℙ¹, degree 1: orientations of a section over the nodal charts, and agreement with `o_sm`

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 6.6.12, Definition 6.6.16, Theorem
6.6.17 and the remarks after it (p. 275), Theorem 12.5.3 (p. 594).  Option (B) of the
orientation: B1 (an orientation on each nodal chart, by contraction) and B3 (agreement with the
orientation `o_sm` of the smooth chart, carried by a local strong bundle isomorphism, on a
preconnected overlap).

The nodal charts — the chart `N_s` at a ghost bubble (`p1NPoly`, the M-polyfold of
`p1npUnif`), the tree charts (`ntPoly`), the cut chart at `D₁₂₃` (`p1t1Poly`, of `p1t1Unif`) and
the corner chart (`p1cuPoly`, of `p1CornerUnif`) — are retracts `O ⊆ V ⊕ W` with centre `0`,
stable under the two-stage contraction `(a, x) → (a, u x) → (s a, 0)`:

* **`p1on_scale_N`**, **`p1on_scale_tree`**, **`p1on_scale_corner`**: `P1onScaleStable` for
  `p1NO`, `ntO`, `p1cuO` (the projections `π_a` are linear);
* **`p1on_scale_T`**: the same for `p1t1O` when `Λ₀` is star-shaped about `κ₀` (the coordinate
  `λ` of the marked point is scaled to `κ₀` as well); `p1on_starConvex_ball`: balls are.

Generic for such retracts (`p1on_retract_*`): `O` is tame with bump functions
(`p1_chartGood_parRetract`), and for every strong bundle over `O` and every sc-Fredholm section
with tame germs

* **`p1on_retract_exists_sectionOr`**: every element of `Or_0^f` at the centre is the value of an
  orientation of the section (Definition 6.6.16);
* **`p1on_retract_sectionOr_eq_of_eq`**: two orientations of the section which agree at one smooth
  point agree everywhere;
* **`p1on_retract_exists_sectionOr_eq_pullOrx`**: for a local strong bundle isomorphism
  `L : Y|U ≅ Y'|U'` with `f = Ψ ∘ f' ∘ ϕ` on `U`, `U_∞` preconnected, and an orientation `o'` of
  `f'`, there is an orientation of `f` equal to the carried `L⁻¹(o')` on `U_∞`.

## The nodal charts and the smooth chart

* **`p1on_N_exists_sectionOr`**, **`p1on_N_sectionOr_eq_of_eq`**: the first two statements on
  `N_s` (`p1npUnif`); **`p1on_T_exists_sectionOr`**, **`p1on_C_exists_sectionOr`**: existence on
  `p1t1Unif` (`Λ₀` star-shaped) and `p1CornerUnif`.
* **`p1on_N_sectionOr_eq_sm`** (B3 for `N_s`): for every strong bundle over `N_s` with an
  sc-Fredholm section `f` with tame germs and every local strong bundle isomorphism
  `L : Y|U ≅ (O_sm × F₀)|U'` with `f = Ψ ∘ f_sm ∘ ϕ` on `U` and `U_∞` preconnected, there are
  an orientation `o_sm` of the section of `O_sm` with `o_sm(p, 0) = p1OrMz p` for every `p ∈ Conf₃`
  (`p1_sm_sectionOr_exists`; read in `p1OrC p` it is the orientation `p1OrEv p` of `ker S`
  induced through `d ev` from the complex orientation of `(S²)³`) and an orientation `o` of `f`
  with `o = L⁻¹(o_sm)` on `U_∞`.  The same on `T` and the corner charts
  (`p1on_T_sectionOr_eq_sm`, `p1on_C_sectionOr_eq_sm`).
* `p1on_preconnected_univ_N`: `U = O` itself has `U_∞` preconnected (a witness for the
  hypothesis on `U`).

## What is not formalized here

The strong bundle over `N_s`, `T` and the corner charts with the Cauchy–Riemann section as an
sc-Fredholm section with tame germs (`GWMemoir.P1BunN` gives bundle data for a family of fibre
projections; Propositions 4.23 and 4.25 at the smooth points other than the centres are not
formalized), and the local strong bundle isomorphisms between these bundles and `O_sm × F₀` over
the overlaps, are arguments here.  The preconnectedness of the smooth part of each overlap is a
hypothesis.  On the value of the orientation at the zeros with `a = 0` see
`GWMemoir.P1OrNKer`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology

noncomputable section

namespace GWMemoir

open Polyfold

open Neck (IsCutoff)

/-! ## 1. Tame retracts with bump functions -/

section Good

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}

/-- `P1ChartGood` gives a tame M-polyfold. -/
theorem p1on_isTame_of_good (h : P1ChartGood PX) : PX.IsTame :=
  PX.isTame_of_degIndex_eq_zero fun x => (h x).1

/-- `P1ChartGood` gives sc-smooth bump functions (Proposition 5.5.8). -/
theorem p1on_bump_of_good (h : P1ChartGood PX) : PX.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun x => by
    obtain ⟨-, φ, hφ, hx, hq⟩ := h x
    exact ⟨φ, hφ, hx, hq⟩

end Good

/-! ## 2. Orientations over the retracts of the nodal charts (generic) -/

section Retract

universe v u' v'

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) (hW : QuadDominated (W 0)) (hS : P1onScaleStable O)
  (h00 : (o₀ : (parDom V W) 0) = 0)
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → ULift.{1} O}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {B : StrongBundle (saUPolyR hO o₀) P} {f : ULift.{1} O → Y}

local notation "PO" => saUPolyR hO o₀

include hW in
theorem p1on_retract_isTame : (PO).IsTame :=
  p1on_isTame_of_good (p1_chartGood_parRetract hO hW o₀)

include hW in
theorem p1on_retract_bump : (PO).AdmitsBumpFunctions :=
  p1on_bump_of_good (p1_chartGood_parRetract hO hW o₀)

include hW hS in
/-- **An orientation of the section through any element of `Or` at the centre** of a nodal
chart (Definition 6.6.16). -/
theorem p1on_retract_exists_sectionOr (hf : B.IsScFredholmSectionTame f)
    (a : Orx f hf.toIsScFredholmSection (ULift.up o₀) (p1on_up_mem_smoothSet hO o₀ h00)) :
    ∃ o : ∀ y (hy : y ∈ (PO).smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ o (ULift.up o₀) (p1on_up_mem_smoothSet hO o₀ h00) = a :=
  p1on_exists_sectionOr (p1on_retract_isTame hO o₀ hW) (p1on_retract_bump hO o₀ hW) hf
    (p1onContr hO o₀ hS h00) a

include hW hS h00 in
/-- **Uniqueness on a nodal chart**: two orientations of the section which agree at one smooth
point agree at every smooth point. -/
theorem p1on_retract_sectionOr_eq_of_eq (hf : B.IsScFredholmSectionTame f)
    {o o' : ∀ y (hy : y ∈ (PO).smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho : P1onIsSectionOr hf o) (ho' : P1onIsSectionOr hf o') {x₁ : (PO).SmoothLevel}
    (h₁ : o ((PO).smoothVal x₁) ((PO).smoothVal_mem x₁) =
      o' ((PO).smoothVal x₁) ((PO).smoothVal_mem x₁)) (x : (PO).SmoothLevel) :
    o ((PO).smoothVal x) ((PO).smoothVal_mem x) = o' ((PO).smoothVal x) ((PO).smoothVal_mem x) :=
  p1on_sectionOr_eq_of_eq (p1on_retract_isTame hO o₀ hW) (p1on_retract_bump hO o₀ hW) hf
    (p1onContr hO o₀ hS h00) ho ho' h₁ x

include hS h00 in
/-- The smooth part of a nodal chart is preconnected. -/
theorem p1on_retract_preconnected : IsPreconnected ((PO).smoothVal ⁻¹' (univ : Set (ULift O))) := by
  have := (p1onContr hO o₀ hS h00).preconnectedSpace
  rw [preimage_univ]
  exact isPreconnected_univ

variable {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X']
  {PX' : MPolyfold X'} {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y']
  {P' : Y' → X'} [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B' : StrongBundle PX' P'} {f' : X' → Y'}

include hW hS h00 in
/-- **Agreement with a carried orientation on a preconnected overlap** (B3 on a nodal chart). -/
theorem p1on_retract_exists_sectionOr_eq_pullOrx (hf : B.IsScFredholmSectionTame f)
    (hX' : PX'.IsTame) (hb' : PX'.AdmitsBumpFunctions) (hf' : B'.IsScFredholmSectionTame f')
    {U : Set (ULift.{1} O)} {U' : Set X'} (L : B.LocalIso B' U U')
    (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    {o' : ∀ y (hy : y ∈ PX'.smoothSet), Orx f' hf'.toIsScFredholmSection y hy}
    (ho' : P1onIsSectionOr hf' o') (hU : IsPreconnected ((PO).smoothVal ⁻¹' U)) :
    ∃ o : ∀ y (hy : y ∈ (PO).smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ ∀ x : (PO).SmoothLevel, (PO).smoothVal x ∈ U →
        o ((PO).smoothVal x) ((PO).smoothVal_mem x) =
          L.pullOrx hf.toIsScFredholmSection hf'.toIsScFredholmSection hfL
            (p1on_retract_bump hO o₀ hW).hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough o'
            ((PO).smoothVal x) ((PO).smoothVal_mem x) :=
  p1on_exists_sectionOr_eq_pullOrx (p1on_retract_isTame hO o₀ hW) (p1on_retract_bump hO o₀ hW)
    hf hX' hb' hf' (p1onContr hO o₀ hS h00) L hfL ho' hU

end Retract

/-! ## 3. The retracts of the nodal charts are stable under the contraction -/

section Stable

lemma p1on_norm_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : E) : ‖s • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  exact mul_le_of_le_one_left (norm_nonneg _) hs1

lemma p1on_proj_scale {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Type*} (π : F → E →ₗ[ℝ] E)
    (a : F) (b : F) (x : E) (hx : π a x = x) (u : ℝ) (h : u = 0 ∨ b = a) :
    π b (u • x) = u • x := by
  rcases h with h | h
  · subst h; simp
  · subst h; rw [map_smul, hx]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The retract of the chart `N_s` at a ghost bubble is stable under the contraction.** -/
theorem p1on_scale_N (r : ℝ) : P1onScaleStable (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) := by
  intro q hq s u hs0 hs1 hu0 hu1 hor
  obtain ⟨ha, hp, hx⟩ := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 hq
  refine (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2 ⟨?_, ?_, ?_⟩
  · exact (p1on_norm_smul_le hs0 hs1 q.1).trans_lt ha
  · change p1NProj hA δ h0 hmono hD hG hσ hβ (s • q.1) (u • q.2) = u • q.2
    exact p1on_proj_scale (fun a => (p1NProj hA δ h0 hmono hD hG hσ hβ a : _ →ₗ[ℝ] _)) q.1
      (s • q.1) q.2 hp u (hor.imp id fun h => by rw [h, one_smul])
  · exact (p1on_norm_smul_le hu0 hu1 q.2).trans_lt hx

/-- **The retract of a tree chart is stable under the contraction.** -/
theorem p1on_scale_tree {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (r : ℝ) :
    P1onScaleStable (ntO C hβ r) := by
  intro q hq s u hs0 hs1 hu0 hu1 hor
  obtain ⟨ha, hp, hx⟩ := (ntO_mem_iff C hβ).1 hq
  refine (ntO_mem_iff C hβ).2 ⟨?_, ?_, ?_⟩
  · exact (p1on_norm_smul_le hs0 hs1 q.1).trans_lt ha
  · change ntProj C hβ (s • q.1) (u • q.2) = u • q.2
    exact p1on_proj_scale (fun a => (ntProj C hβ a : _ →ₗ[ℝ] _)) q.1 (s • q.1) q.2 hp u
      (hor.imp id fun h => by rw [h, one_smul])
  · exact (p1on_norm_smul_le hu0 hu1 q.2).trans_lt hx

/-- **The retract of the corner chart is stable under the contraction.** -/
theorem p1on_scale_corner (C : NTChart chain3 ntCentre3) (r : ℝ) :
    P1onScaleStable (p1cuO C hβ r) := by
  intro q hq s u hs0 hs1 hu0 hu1 hor
  obtain ⟨ha, hp, hx, hρ⟩ := (p1cuO_mem_iff C hβ).1 hq
  refine (p1cuO_mem_iff C hβ).2 ⟨?_, ?_, ?_, ?_⟩
  · exact (p1on_norm_smul_le hs0 hs1 q.1).trans_lt ha
  · change ntProj C hβ (p1ccrPar (s • q.1)) (u • q.2) = u • q.2
    exact p1on_proj_scale (fun a => (ntProj C hβ (p1ccrPar a) : _ →ₗ[ℝ] _)) q.1 (s • q.1) q.2
      hp u (hor.imp id fun h => by rw [h, one_smul])
  · exact (p1on_norm_smul_le hu0 hu1 q.2).trans_lt hx
  · exact (p1on_norm_smul_le hs0 hs1 q.1).trans_lt hρ

/-- **The retract of the cut chart at `D₁₂₃` is stable under the contraction** when `Λ₀` is
star-shaped about `κ₀`: the coordinate `λ` of the marked point is scaled as well. -/
theorem p1on_scale_T (C : NTChart sphTree2 ntCentre2) {Λ₀ : Set ℂ} {κ₀ : ℂ}
    (hst : StarConvex ℝ κ₀ Λ₀) (r ρ : ℝ) : P1onScaleStable (p1t1O C hβ Λ₀ κ₀ r ρ) := by
  intro q hq s u hs0 hs1 hu0 hu1 hor
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hl, hn, ha⟩ := (p1tuO_mem_iff C hβ).1 hq1
  have hn' := p1on_scale_tree hβ C r (q.1.2, q.2) hn s u hs0 hs1 hu0 hu1 hor
  refine ⟨(p1tuO_mem_iff C hβ).2 ⟨?_, hn', ?_⟩, ?_⟩
  · change κ₀ + s • q.1.1 ∈ Λ₀
    have h := hst hl (sub_nonneg.2 hs1) hs0 (by ring)
    convert h using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  · exact (p1on_norm_smul_le hs0 hs1 q.1.2).trans_lt ha
  · exact (p1on_norm_smul_le hs0 hs1 q.1.2).trans_lt hq2

/-- Balls are star-shaped about their centres (a witness for `p1on_scale_T`). -/
theorem p1on_starConvex_ball (κ₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    StarConvex ℝ κ₀ (Metric.ball κ₀ ε) :=
  (convex_ball κ₀ ε).starConvex (Metric.mem_ball_self hε)

end Stable

/-! ## 4. The smooth chart carried to a nodal chart -/

section SmLink

universe v

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrRs : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrSs : rs ≤ s2RegRad As)

local notation "ΨS" => p1SmUnif hAs δs h0s hmonos hrs hrRs ds

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) (hW : QuadDominated (W 0)) (hS : P1onScaleStable O)
  (h00 : (o₀ : (parDom V W) 0) = 0)
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → ULift.{1} O}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {B : StrongBundle (saUPolyR hO o₀) P} {f : ULift.{1} O → Y}

local notation "PO" => saUPolyR hO o₀

include hW hS h00 in
/-- **B3 for a nodal chart against the smooth chart**: for an sc-Fredholm section `f` with tame
germs of a strong bundle over the nodal chart, a local strong bundle isomorphism
`L : Y|U ≅ (O_sm × F₀)|U'` with `f = Ψ ∘ f_sm ∘ ϕ` on `U` and `U_∞` preconnected, there are an
orientation `o_sm` of the section of `O_sm` with `o_sm(p, 0) = p1OrMz p` for all `p`
(`p1_sm_sectionOr_exists`) and an orientation `o` of `f` equal to `L⁻¹(o_sm)` on `U_∞`. -/
theorem p1on_retract_sectionOr_eq_sm (hf : B.IsScFredholmSectionTame f) {U : Set (ULift.{1} O)}
    {U' : Set (ΨS).O} (L : B.LocalIso (p1OrBun hAs δs h0s hmonos hrs hrRs ds) U U')
    (hfL : EqOn f (L.Ψ ∘ p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds ∘ L.ϕ) U)
    (hU : IsPreconnected ((PO).smoothVal ⁻¹' U)) :
    ∃ osm : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds)
        (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection y hy,
      P1SmIsSectionOr hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs osm ∧
      (∀ (p : p1Conf3) (hs : p1Mz hAs δs h0s hmonos hrs p ∈ (ΨS).P.smoothSet),
        osm (p1Mz hAs δs h0s hmonos hrs p) hs =
          p1OrMz hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs p) ∧
      ∃ o : ∀ y (hy : y ∈ (PO).smoothSet), Orx f hf.toIsScFredholmSection y hy,
        P1onIsSectionOr hf o ∧ ∀ x : (PO).SmoothLevel, (PO).smoothVal x ∈ U →
          o ((PO).smoothVal x) ((PO).smoothVal_mem x) =
            L.pullOrx hf.toIsScFredholmSection
              (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection
              hfL (p1on_retract_bump hO o₀ hW).hasScPlusSectionsThrough
              (p1Or_bump hAs δs h0s hmonos hrs hrRs ds).hasScPlusSectionsThrough osm
              ((PO).smoothVal x) ((PO).smoothVal_mem x) := by
  obtain ⟨osm, hosm, hmz⟩ := p1_sm_sectionOr_exists hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs
  exact ⟨osm, hosm, hmz, p1on_retract_exists_sectionOr_eq_pullOrx hO o₀ hW hS h00 hf
    (p1Or_isTame hAs δs h0s hmonos hrs hrRs ds) (p1Or_bump hAs δs h0s hmonos hrs hrRs ds)
    (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs) L hfL hosm hU⟩

end SmLink

/-! ## 5. The chart `N_s` at a ghost bubble, the cut chart at `D₁₂₃`, the corner chart -/

section Charts

universe v

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {r : ℝ} (hr : 0 < r)
  {P : Y → ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {B : StrongBundle (p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr) P}
  {f : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) → Y}

set_option quotPrecheck false in
local notation "PN" => p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ hr

/-- The M-polyfold of the uniformizer `p1npUnif` of `N_s` is `p1NPoly`. -/
theorem p1on_npUnif_P (s : Fin 3) {c : p1Conf3} (h : P1NFRad hA δ h0 hmono hD c r)
    (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1) :
    (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).P =
      p1NPoly hA δ h0 hmono hD hG hσ hδ0 hβ h.pos := rfl

/-- The centre `(0, 0)` of `N_s` is a smooth point. -/
theorem p1on_N_centre_smooth :
    (ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr)) ∈ (PN).smoothSet :=
  p1on_up_mem_smoothSet (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) rfl

/-- **The contraction of `N_s`.** -/
def p1on_N_contr : P1onContr PN :=
  p1onContr (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) (p1on_scale_N hA δ h0 hmono hD hG hσ hδ0 hβ r) rfl

/-- **An orientation of the section on `N_s` through any element of `Or` at the centre**
(Definition 6.6.16). -/
theorem p1on_N_exists_sectionOr (hf : B.IsScFredholmSectionTame f)
    (a : Orx f hf.toIsScFredholmSection _ (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ
      hr)) :
    ∃ o : ∀ y (hy : y ∈ (PN).smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ o _ (p1on_N_centre_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hr) =
        a :=
  p1on_retract_exists_sectionOr (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) (quadDominated_p1NEuSc hA δ h0 hmono hD)
    (p1on_scale_N hA δ h0 hmono hD hG hσ hδ0 hβ r) rfl hf a

/-- **Uniqueness on `N_s`**: two orientations of the section which agree at one smooth point
agree everywhere. -/
theorem p1on_N_sectionOr_eq_of_eq (hf : B.IsScFredholmSectionTame f)
    {o o' : ∀ y (hy : y ∈ (PN).smoothSet), Orx f hf.toIsScFredholmSection y hy}
    (ho : P1onIsSectionOr hf o) (ho' : P1onIsSectionOr hf o') {x₁ : (PN).SmoothLevel}
    (h₁ : o ((PN).smoothVal x₁) ((PN).smoothVal_mem x₁) =
      o' ((PN).smoothVal x₁) ((PN).smoothVal_mem x₁)) (x : (PN).SmoothLevel) :
    o ((PN).smoothVal x) ((PN).smoothVal_mem x) = o' ((PN).smoothVal x) ((PN).smoothVal_mem x) :=
  p1on_retract_sectionOr_eq_of_eq (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) (quadDominated_p1NEuSc hA δ h0 hmono hD)
    (p1on_scale_N hA δ h0 hmono hD hG hσ hδ0 hβ r) rfl hf ho ho' h₁ x

/-- **The smooth part of `N_s` is preconnected** (a witness for the hypothesis on `U` in
`p1on_N_sectionOr_eq_sm`, with `U = O`). -/
theorem p1on_preconnected_univ_N :
    IsPreconnected ((PN).smoothVal ⁻¹' (univ : Set (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ
      r)))) :=
  p1on_retract_preconnected (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr) (p1on_scale_N hA δ h0 hmono hD hG hσ hδ0 hβ r) rfl

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrRs : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrSs : rs ≤ s2RegRad As)

set_option quotPrecheck false in
local notation "ΨS" => p1SmUnif hAs δs h0s hmonos hrs hrRs ds

/-- **B3 for `N_s`**: for an sc-Fredholm section `f` with tame germs of a strong bundle over
`N_s` and a local strong bundle isomorphism `L : Y|U ≅ (O_sm × F₀)|U'` with `f = Ψ ∘ f_sm ∘ ϕ`
on `U`, `U_∞` preconnected, there are an orientation `o_sm` of the section of `O_sm` with
`o_sm(p, 0) = p1OrMz p` for all `p ∈ Conf₃` and an orientation `o` of `f` (Definition 6.6.16)
equal to `L⁻¹(o_sm)` on `U_∞`. -/
theorem p1on_N_sectionOr_eq_sm (hf : B.IsScFredholmSectionTame f)
    {U : Set (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r))} {U' : Set (ΨS).O}
    (L : B.LocalIso (p1OrBun hAs δs h0s hmonos hrs hrRs ds) U U')
    (hfL : EqOn f (L.Ψ ∘ p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds ∘ L.ϕ) U)
    (hU : IsPreconnected ((PN).smoothVal ⁻¹' U)) :
    ∃ osm : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds)
        (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection y hy,
      P1SmIsSectionOr hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs osm ∧
      (∀ (p : p1Conf3) (hs : p1Mz hAs δs h0s hmonos hrs p ∈ (ΨS).P.smoothSet),
        osm (p1Mz hAs δs h0s hmonos hrs p) hs =
          p1OrMz hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs p) ∧
      ∃ o : ∀ y (hy : y ∈ (PN).smoothSet), Orx f hf.toIsScFredholmSection y hy,
        P1onIsSectionOr hf o ∧ ∀ x : (PN).SmoothLevel, (PN).smoothVal x ∈ U →
          o ((PN).smoothVal x) ((PN).smoothVal_mem x) =
            L.pullOrx hf.toIsScFredholmSection
              (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection
              hfL (p1on_retract_bump (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
                (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr)
                (quadDominated_p1NEuSc hA δ h0 hmono hD)).hasScPlusSectionsThrough
              (p1Or_bump hAs δs h0s hmonos hrs hrRs ds).hasScPlusSectionsThrough osm
              ((PN).smoothVal x) ((PN).smoothVal_mem x) :=
  p1on_retract_sectionOr_eq_sm hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs
    (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r) (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr)
    (quadDominated_p1NEuSc hA δ h0 hmono hD) (p1on_scale_N hA δ h0 hmono hD hG hσ hδ0 hβ r) rfl
    hf L hfL hU

end N

section TC

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrRs : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrSs : rs ≤ s2RegRad As)

set_option quotPrecheck false in
local notation "ΨS" => p1SmUnif hAs δs h0s hmonos hrs hrRs ds

section T

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ} (hβ : IsCutoff β) {Λ₀ : Set ℂ}
  (hΛo : IsOpen Λ₀) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) (hst : StarConvex ℝ κ₀ Λ₀) {r ρ : ℝ} (hr : 0 < r)
  (hρ : 0 < ρ) {P : Y → ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ)}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {B : StrongBundle (p1t1Poly C hβ hΛo hκ hr hρ) P} {f : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ) → Y}

set_option quotPrecheck false in
local notation "PT" => p1t1Poly C hβ hΛo hκ hr hρ

include hst in
/-- **An orientation of the section on the cut chart at `D₁₂₃` through any element of `Or` at the
centre** (`Λ₀` star-shaped about `κ₀`; `p1t1Unif` carries `p1t1Poly`). -/
theorem p1on_T_exists_sectionOr (hf : B.IsScFredholmSectionTame f)
    (a : Orx f hf.toIsScFredholmSection (ULift.up (p1t1O0 C hβ hκ hr hρ))
      (p1on_up_mem_smoothSet (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ) rfl)) :
    ∃ o : ∀ y (hy : y ∈ (PT).smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ o (ULift.up (p1t1O0 C hβ hκ hr hρ))
        (p1on_up_mem_smoothSet (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ) rfl) =
        a :=
  p1on_retract_exists_sectionOr (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ)
    (quadDominated_ntEuSc C) (p1on_scale_T hβ C hst r ρ) rfl hf a

include hst in
/-- **B3 for the cut chart at `D₁₂₃`** (as `p1on_N_sectionOr_eq_sm`). -/
theorem p1on_T_sectionOr_eq_sm (hf : B.IsScFredholmSectionTame f)
    {U : Set (ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ))} {U' : Set (ΨS).O}
    (L : B.LocalIso (p1OrBun hAs δs h0s hmonos hrs hrRs ds) U U')
    (hfL : EqOn f (L.Ψ ∘ p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds ∘ L.ϕ) U)
    (hU : IsPreconnected ((PT).smoothVal ⁻¹' U)) :
    ∃ osm : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds)
        (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection y hy,
      P1SmIsSectionOr hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs osm ∧
      (∀ (p : p1Conf3) (hs : p1Mz hAs δs h0s hmonos hrs p ∈ (ΨS).P.smoothSet),
        osm (p1Mz hAs δs h0s hmonos hrs p) hs =
          p1OrMz hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs p) ∧
      ∃ o : ∀ y (hy : y ∈ (PT).smoothSet), Orx f hf.toIsScFredholmSection y hy,
        P1onIsSectionOr hf o ∧ ∀ x : (PT).SmoothLevel, (PT).smoothVal x ∈ U →
          o ((PT).smoothVal x) ((PT).smoothVal_mem x) =
            L.pullOrx hf.toIsScFredholmSection
              (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection
              hfL (p1on_retract_bump (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ)
                (quadDominated_ntEuSc C)).hasScPlusSectionsThrough
              (p1Or_bump hAs δs h0s hmonos hrs hrRs ds).hasScPlusSectionsThrough osm
              ((PT).smoothVal x) ((PT).smoothVal_mem x) :=
  p1on_retract_sectionOr_eq_sm hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs
    (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ) (quadDominated_ntEuSc C)
    (p1on_scale_T hβ C hst r ρ) rfl hf L hfL hU

end T

section Corner

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {r : ℝ} (hr : 0 < r)
  {P : Y → ULift.{1} (p1cuO C hβ r)}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {B : StrongBundle (p1cuPoly C hβ hr) P} {f : ULift.{1} (p1cuO C hβ r) → Y}

set_option quotPrecheck false in
local notation "PC" => p1cuPoly C hβ hr

/-- **An orientation of the section on the corner chart through any element of `Or` at the
centre** (`p1CornerUnif` carries `p1cuPoly`). -/
theorem p1on_C_exists_sectionOr (hf : B.IsScFredholmSectionTame f)
    (a : Orx f hf.toIsScFredholmSection (ULift.up (p1cuO0 C hβ hr))
      (p1on_up_mem_smoothSet (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr) rfl)) :
    ∃ o : ∀ y (hy : y ∈ (PC).smoothSet), Orx f hf.toIsScFredholmSection y hy,
      P1onIsSectionOr hf o ∧ o (ULift.up (p1cuO0 C hβ hr))
        (p1on_up_mem_smoothSet (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr) rfl) = a :=
  p1on_retract_exists_sectionOr (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr)
    (quadDominated_ntEuSc C) (p1on_scale_corner hβ C r) rfl hf a

/-- **B3 for the corner chart** (as `p1on_N_sectionOr_eq_sm`). -/
theorem p1on_C_sectionOr_eq_sm (hf : B.IsScFredholmSectionTame f)
    {U : Set (ULift.{1} (p1cuO C hβ r))} {U' : Set (ΨS).O}
    (L : B.LocalIso (p1OrBun hAs δs h0s hmonos hrs hrRs ds) U U')
    (hfL : EqOn f (L.Ψ ∘ p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds ∘ L.ϕ) U)
    (hU : IsPreconnected ((PC).smoothVal ⁻¹' U)) :
    ∃ osm : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hAs Gs δs h0s hmonos hrs hrRs ds)
        (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection y hy,
      P1SmIsSectionOr hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs osm ∧
      (∀ (p : p1Conf3) (hs : p1Mz hAs δs h0s hmonos hrs p ∈ (ΨS).P.smoothSet),
        osm (p1Mz hAs δs h0s hmonos hrs p) hs =
          p1OrMz hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs p) ∧
      ∃ o : ∀ y (hy : y ∈ (PC).smoothSet), Orx f hf.toIsScFredholmSection y hy,
        P1onIsSectionOr hf o ∧ ∀ x : (PC).SmoothLevel, (PC).smoothVal x ∈ U →
          o ((PC).smoothVal x) ((PC).smoothVal_mem x) =
            L.pullOrx hf.toIsScFredholmSection
              (p1Or_fredholmTame hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs).toIsScFredholmSection
              hfL (p1on_retract_bump (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr)
                (quadDominated_ntEuSc C)).hasScPlusSectionsThrough
              (p1Or_bump hAs δs h0s hmonos hrs hrRs ds).hasScPlusSectionsThrough osm
              ((PC).smoothVal x) ((PC).smoothVal_mem x) :=
  p1on_retract_sectionOr_eq_sm hAs Gs δs h0s hmonos hrs hrRs ds hδs hrSs
    (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hr) (quadDominated_ntEuSc C)
    (p1on_scale_corner hβ C r) rfl hf L hfL hU

end Corner

end TC

end Charts

end GWMemoir
