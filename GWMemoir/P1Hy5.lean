import GWMemoir.P1Hy3
import GWMemoir.P1Hy4
import GWMemoir.P1Ht10

/-!
# The zeros of the section at a twisted triple point, and the conditions on the bundle data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10–1.12
(pp. 7–9: `∂̄_J` vanishes exactly at the holomorphic objects), for the charts `p1hgUnif` of
`GWMemoir.P1Hg4`.

* `P1hyVan`: `∂̄ u` vanishes when it is represented by `0` and has a closed zero set;
  `p1hyAt_van`: this holds at every point of the chart;
* **`p1hyBd_hz1`**: a stable map of the chart at which `f′ + s_A` vanishes is holomorphic;
* **`p1hyBd_ok`**: the bundle data `p1hyBd` satisfy all conditions `P1hmBd.Ok` with the index `6`;
* **`p1hy_exists_ok`**: with one tree chart, at every twisted centre with the areas of the class
  `[ℙ¹]`, at every modulus and for all small radii, the hypotheses hold together and so do the
  conditions on the bundle data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Forms represented by zero -/

section Van

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L}

/-- **`∂̄ u = 0` when `∂̄ u` is represented by `0`** and its zero set is closed. -/
def P1hyVan {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1Bz10At L g₀ J X u) : Prop :=
  P.Rep 0 (X.dbar jStd u) → IsClosed {y | X.dbar jStd u y = 0} → X.dbar jStd u = 0

lemma P1hyVan.forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1hyVan P) (ι : Fin n ↪ Fin m) : P1hyVan (p1bz13Forget P ι) := h

lemma P1hyVan.set {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {P : P1Bz10At L g₀ J X u}
    (h : P1hyVan P) (z : Fin n → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p) :
    P1hyVan (p1bz13Set P z hz hzn) := h

lemma P1hyVan.two {u : S2 ⊕ S2 → S2} {P : P1Bz10At L g₀ J sphTree2.X u} (h : P1hyVan P) :
    P1hyVan (p1bz13Two P) := h

lemma P1hyVan.map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u' = u)
    {P : P1Bz10At L g₀ J X u} (h : P1hyVan P) : P1hyVan (p1bz13Map e P) := by
  subst e; exact h

lemma P1hyVan.eq {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (e : α = β)
    {P : P1Bz10At L g₀ J β.dom β.u} (h : P1hyVan P) : P1hyVan (p1bz13Eq e P) := by
  subst e; exact h

end Van

/-! ## 2. The points of the chart -/

section At

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "ΦT" => p1bcTFam C
local notation "OT" => p1hgO C isCutoff_stdCutoff D

lemma p1hyAt0_van (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) : P1hyVan (p1hyAt0 F h x ha0) :=
  (p1htReal0 C (p1hy_hyp F x).1 F.hL D.A (g₀ := p1hyg₀ F x) (g := p1hyg F h x)
    (J := p1hyJ C x.1.1) (fun v => v.1.down) (p1hy_rd_inj _) rfl (fun _ => rfl)
    (p1hyg₀_zero F x ha0) rfl).van

lemma p1hyAtSa_van (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) : P1hyVan (p1hyAtSa F h x ha0) :=
  have hm := p1hy_mem_O x.2
  have ha : x.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1hy_half x⟩
  (p1htRealSa C ha (ntKEta C x.1.2) F.hs0 ((norm_le_pi_norm _ p1nbJ).trans_lt hm.1)
    (g₀ := p1hyg₀ F x) (g := p1hyg F h x) (J := p1hyJ C x.1.1)
    (fun v => v.1.down) (p1hy_rd_inj _) rfl (p1hy_fix x) (fun _ => rfl) (p1hy_mdiff F x ha0)
    (p1bvF_isFormRep F.hL F.hs0 (p1hy_capBall F) (p1hy_pp F x) hm.1 hm.2.1 (p1hy_hyp F x).1 ha)
    D.A (s₁ := D.s₁) (ntKEta_spec C x.1.2).2.2.1 (p1hy_flat h) (p1hy_thin h x ha0) rfl).van

/-- **At every point of the chart `∂̄_J` vanishes when it is represented by `0`.** -/
theorem p1hyAt_van (x : OT) : P1hyVan (p1hyAt F hle hE h x) := by
  unfold p1hyAt
  split_ifs with ha0
  · exact ((((p1hyAt0_van F h x ha0).two.map (p1hy_map0 F hle x.1.2)).set
      (X := twoSpheres) (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal).forget p1TripLab).eq
        (p1hgObj_of_zero h (p1hgParC hle hE x) ha0)
  · exact ((((p1hyAtSa_van F h x ha0).map (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩)).set
      (X := sphere3) _ (nodeSaMarkM_injective ha0 (p1hy_half x)
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
      (fun _ _ hp => absurd hp (notMem_empty _))).forget p1TripLab).eq
        (p1hgObj_of_ne h (p1hgParC hle hE x) ha0)

end At

/-! ## 3. The conditions on the bundle data -/

section Bd

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "ΨT" => p1hyPhi hle hE h1 h Ob haut hs
local notation "𝒜" => p1hyBd F hle hE h1 h haut hs

/-- **The stable maps at the zeros of the section are holomorphic.** -/
theorem p1hyBd_hz1 (x : (ΨT).O) (hx : (𝒜).g x = 0)
    (hc : IsContForm ((ΨT).obj x).1.u (((ΨT).obj x).1.dbar jStd)) :
    ((ΨT).obj x).1.dbar jStd = 0 := by
  have h2 := (p1hyAt F hle hE h x.down).sec
  have hx' : p1hyg F h x.down = 0 := hx
  have key : ∀ v, v = 0 →
      (p1hyAt F hle hE h x.down).Rep v ((p1hyOb hle hE h x.down).dbar jStd) →
      (p1hyAt F hle hE h x.down).Rep 0 ((p1hyOb hle hE h x.down).dbar jStd) := by
    rintro _ rfl h3
    exact h3
  exact p1hyAt_van F hle hE h x.down (key _ hx' h2)
    (nodeFib_isClosed_zero (p1hyOb hle hE h x.down).continuous hc)

/-- **The bundle data over a chart at a twisted triple point satisfy all conditions**, with the
index `6`. -/
theorem p1hyBd_ok : (𝒜).Ok 6 where
  good := p1hyBd_good F hle hE h1 h haut hs
  rep := p1hyBd_rep F hle hE h1 h haut hs
  h47 := p1hyBd_h47 F hle hE h1 h haut hs
  hch := p1hyBd_chartProps F hle hE h1 h haut hs
  hfi := p1hyBd_fillerIndex F hle hE h1 h haut hs
  hz0 := p1hyBd_hz0 F hle hE h1 h haut hs
  hz1 := p1hyBd_hz1 F hle hE h1 h haut hs
  chart := p1hyBd_chart hle hE h1 h haut hs
  ev := p1hyBd_ev hle hE h1 h haut hs

end Bd

/-! ## 4. Existence -/

/-- **Bundle data at every twisted triple point.** One tree chart `C` serves every twist `T` with
the areas of the class `[ℙ¹]`, every `l` and every modulus `κ₀ ∈ Λ_l`: for all small radii the
conditions on the radii and the fit hold together, and in every family of categories which contains
the maps of the chart the bundle data satisfy `P1hmBd.Ok` with the index `6`. -/
theorem p1hy_exists_ok :
    ∃ (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
      (h1 : ∀ j, (ntA2 C).s0 j = 1), P1TripEc C ∧ NeckSmooth C.A ∧ C.L = p1NLoc ∧
      C.δ = nodeWeights ∧ (∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e) ∧
      ∀ (T : P1hdTw twoSpheres) {l κ₀ : ℂ} (hl : P1TripLam l κ₀),
        twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA →
        twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0 → ∀ {b : ℝ}, 0 < b →
        ∃ (D : P1hgDat) (f : (p1TripDom0F l κ₀ hl).Iso (p1TripDom0F l κ₀ hl)),
          D.l = l ∧ D.κ₀ = κ₀ ∧ D.r ≤ b ∧ D.s ≤ b ∧ D.t ≤ b ∧
          (∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y)) ∧
          ∀ {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t), r ≤ D.r → s ≤ D.s → t ≤ D.t →
            ∃ (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1hyDat D hr hs ht))
              (F : P1hyFit C (p1hyDat D hr hs ht)),
              (∃ haut, (p1hyBd F hle hE h1 h (ι := Unit)
                (Ob := fun _ => p1hgOb C hle hE isCutoff_stdCutoff h) haut
                (subset_iUnion (fun _ : Unit => p1hgOb C hle hE isCutoff_stdCutoff h) ())).Ok 6) ∧
              ∀ {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
                (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
                (hOb : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i),
                (p1hyBd F hle hE h1 h haut hOb).Ok 6 := by
  obtain ⟨C, hle, hE, hEc, h1, hN, hL, hδ, hσ, H⟩ := p1hy_exists_fit
  refine ⟨C, hle, hE, h1, hEc, hN, hL, hδ, hσ, fun T {l κ₀} hl hm hg {b} hb => ?_⟩
  obtain ⟨D, f, e1, e2, e3, e4, e5, hV, hD⟩ := H T hl hm hg hb
  refine ⟨D, f, e1, e2, e3, e4, e5, hV, fun hr hs ht hr' hs' ht' => ?_⟩
  obtain ⟨h, F⟩ := hD hr hs ht hr' hs' ht'
  have hau : ∀ α ∈ ⋃ _ : Unit, p1hgOb C hle hE isCutoff_stdCutoff h,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := fun α hα =>
    let ⟨_, hα'⟩ := mem_iUnion.1 hα
    p1hg_haut C hle hE isCutoff_stdCutoff h α hα'
  exact ⟨h, F, ⟨hau, p1hyBd_ok F hle hE h1 h hau _⟩, fun haut hOb =>
    p1hyBd_ok F hle hE h1 h haut hOb⟩

end GWMemoir
