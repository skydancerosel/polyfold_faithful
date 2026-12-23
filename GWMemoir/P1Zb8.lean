import GWMemoir.P1Zb7
import GWMemoir.P1OrjL8

/-!
# The comparison of the nodal charts of two families at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15),
Lemma 3.17, Proposition 3.39 (p. 98), for two families of charts at stable maps without nodes.

Both bundles are compared with the strong bundle over the small sections at one smooth centre `C`,
whose fibres are read as `(0,1)`-forms by `GWMemoir.P1ollMod`.

* `P1ollMod.iso`: the relation `P1ollMod` and the isomorphisms of stable maps;
* `P1zbTo A C hR τ q`: near `q` the bundle of the chart `A` is the bundle at `C` over `τ`, with the
  same forms; **`p1zb_locIso_iff`**: a criterion;
* **`p1zb_locAt_of_to`**: two charts compared with one centre are comparable;
* `p1zb_to_N`, `p1zb_to_T`, `p1zb_to_C`: the nodal charts at glued points;
* **`p1zb_loc_glued`**: two nodal charts of two families at glued points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The forms over the model -/

/-- **The relation `P1ollMod` along an isomorphism of stable maps.** -/
theorem P1ollMod.iso {C : P1ggCentre} {d : ℝ} {α β : StableMap omS2 3 3 d} (f : α.Iso β)
    {z : C.W 0} {w : (p1olbFb C) 0} {ζ : Form E2 α.dom} (h : P1ollMod C z w α ζ) :
    P1ollMod C z w β (f.symm.φ.pullbackForm ζ) := by
  obtain ⟨φ, η, hc, hr, he, ha, hw⟩ := h
  have hu : ∀ y, β.u ((f.symm.φ.trans φ).symm.φ y) = α.u (φ.symm.φ y) := fun y =>
    f.comm (φ.symm.φ y)
  have e : ((f.symm.φ.trans φ).symm.pullbackForm (f.symm.φ.pullbackForm ζ) : Form E2 sphere3) =
      φ.symm.pullbackForm ζ := by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact p1zb_pull_congr _ _ (fun y => f.φ.φ.symm_apply_apply (φ.symm.φ y)) ζ
  refine ⟨f.symm.φ.trans φ, η, hc, hr, fun y => (he y).trans (hu y).symm, fun y => ?_, ?_⟩
  · rw [e]; exact (hu y).symm ▸ ha y
  · rw [e]; exact hw

/-- **The relation `p1ggcRep` along an isomorphism of stable maps.** -/
theorem p1zb_crep_iso {C : P1ggCentre} {R d : ℝ} {α β : StableMap omS2 3 3 d} (f : α.Iso β)
    {z : p1ggcO C.W R} (h : p1ggcRep C R β z) : p1ggcRep C R α z := by
  obtain ⟨h0, φ, hφ⟩ := h
  exact ⟨h0, f.φ.trans φ, fun η hc hr x => (hφ η hc hr (f.φ.φ x)).trans (f.comm x)⟩

/-- **A chart near `q` is the bundle at the smooth centre `C`**, with the same forms. -/
def P1zbTo {d : ℝ} (A : P1zbB d) (C : P1ggCentre) {R : ℝ} (hR : 0 < R)
    (τ : A.O → p1ggcO C.W R) (q : A.O) : Prop :=
  ∃ (U : Set A.O) (Θ : A.K → p1olbK C.W (p1olbFb C) R), q ∈ U ∧
    MBLocIso A.B (p1olbBun C hR) τ Θ U (τ '' U) ∧
    (∀ x ∈ U, ∃ t : A.p ⁻¹' {x} →L[ℝ] p1olbP C.W (p1olbFb C) R ⁻¹' {τ x},
      ∀ k, (t k : p1olbK C.W (p1olbFb C) R) = Θ k) ∧
    ∀ k, A.p k ∈ U → ∀ ζ, A.Rep k ζ ↔
      P1ollMod C (τ (A.p k)).down.1 (p1olbCo (Θ k)) (A.ob (A.p k)) ζ

/-- **A local strong bundle isomorphism, continuous and linear on the fibres.** -/
theorem p1zb_mb_of_localIso {X Y X' Y' : Type*} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {PX : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] [TopologicalSpace X']
    [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'} [TopologicalSpace Y'] [T2Space Y']
    [ParacompactSpace Y'] {P' : Y' → X'} [∀ x, AddCommGroup (P' ⁻¹' {x})]
    [∀ x, Module ℝ (P' ⁻¹' {x})] {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X}
    {U' : Set X'} (L : StrongBundle.LocalIso B B' U U') :
    MBLocIso B B' L.ϕ L.Φ U U' ∧ ∀ x ∈ U, ∃ t : P ⁻¹' {x} →L[ℝ] P' ⁻¹' {L.ϕ x},
      ∀ k, (t k : Y') = L.Φ k := by
  refine ⟨⟨L.covers, ⟨L.g, L.base⟩, ⟨L.Ψ, L.zero⟩, ⟨L.Φ₁, L.Ψ₁, L.oneVal_Φ₁, L.one⟩⟩,
    fun x hx => ?_⟩
  have h := L.fiber_linear x _ hx rfl
  refine ⟨⟨h.mk' _, ?_⟩, fun k => rfl⟩
  refine Continuous.subtype_mk ?_ _
  have h1 : ContinuousOn L.Φ (P ⁻¹' U) := L.zero.isScSmoothOn.continuousOn
  exact h1.comp_continuous continuous_subtype_val fun k => by
    have hk : P k = x := k.2
    rw [mem_preimage, hk]; exact hx

/-! ## 2. The criterion -/

section Iso

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ) {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {χ : S2D} {p : p1Conf3} {A' : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The bundle of a nodal chart near a glued point and the bundle at a smooth centre**, with the
same forms in both directions. -/
theorem p1zb_locIso_iff (hχ : P1BvgHol χ) {hA' : DiscsInCharts A'} {C : P1ggCentre} {R : ℝ}
    (hR : 0 < R) {x : ULift.{1} O} {τ : ULift.{1} O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → ULift.{1} O} {Wb : Set (ULift.{1} O)} (hxW : x ∈ Wb)
    (hτ : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ Wb (τ '' Wb))
    (hrep : ∀ y ∈ Wb, p1ggcRep C R (ob y) (τ y))
    (hex : ∀ y v, ∃ ζ, Rp y v ζ) (huq : ∀ y v w ζ, Rp y v ζ → Rp y w ζ → v = w)
    (hS : P1ollSec ob χ p A' δs h0s hmonos x)
    (h1 : P1bvgOut Φ ob Rp χ p hA' δs h0s hmonos x)
    (h2 : P1bvgIn Φ ob Rp χ p hA' δs h0s hmonos x) :
    ∃ (U : Set (ULift.{1} O)) (Θ : P1bgY (O := O) Φ → p1olbK C.W (p1olbFb C) R), x ∈ U ∧
      MBLocIso (p1bgBundle hO o₀ DB) (p1olbBun C hR) τ Θ U (τ '' U) ∧
      (∀ y ∈ U, ∃ t : p1bgP (O := O) Φ ⁻¹' {y} →L[ℝ] p1olbP C.W (p1olbFb C) R ⁻¹' {τ y},
        ∀ k, (t k : p1olbK C.W (p1olbFb C) R) = Θ k) ∧
      ∀ (k : P1bgY (O := O) Φ), p1bgP Φ k ∈ U → ∀ (v : p1fLU Φ (p1bgP Φ k).down.1.1)
        (ζ : Form E2 (ob (p1bgP Φ k)).dom), v.1.down = k.down.1.2 → (Rp (p1bgP Φ k) v ζ ↔
        P1ollMod C (τ (p1bgP Φ k)).down.1 (p1olbCo (Θ k)) (ob (p1bgP Φ k)) ζ) := by
  obtain ⟨U, Λ, hUo, hxU, hUW, he, hf⟩ := p1oll_locIso hO o₀ DB hχ hR hxW hτ hrep hex huq hS h1 h2
  obtain ⟨G, Ao, Bo, hG, hxG, hGU, -, -, H⟩ := p1oll_half hχ (hA' := hA') hUo hxU
    (fun y hy => hrep y (hUW hy)) hS h1 h2
  obtain ⟨hmb, ht⟩ := p1zb_mb_of_localIso Λ
  rw [he] at hmb ht
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUG : {y : ULift.{1} O | y.down.1 ∈ G} ⊆ U := fun y hy => hGU y hy
  refine ⟨{y | y.down.1 ∈ G}, Λ.Φ, hxG, hmb.restrict (hG.preimage hc) hUG,
    fun y hy => ht y (hUG hy), fun k hk v ζ hv => ⟨fun h => hf k (hUG hk) v ζ hv h, fun h => ?_⟩⟩
  obtain ⟨ζ', hζ'⟩ := hex _ v
  have h3 := (H _ hk).2 _ ζ' (hf k (hUG hk) v ζ' hv hζ')
  let v' : p1fLU Φ (p1bgP Φ k).down.1.1 := ⟨⟨_⟩, (p1f_mem_LU Φ).2 h3.1⟩
  have e : v = v' := huq _ _ _ ζ' hζ' (h3.2 v' rfl)
  exact ((H _ hk).2 _ ζ h).2 v (congrArg (fun q : p1fLU Φ (p1bgP Φ k).down.1.1 => q.1.down) e)

end Iso

/-! ## 3. Two charts with one smooth centre -/

/-- **Two charts which are the bundle at one smooth centre**, over corresponding base maps, are
comparable, with forms. -/
theorem p1zb_locAt_of_to {d : ℝ} {A B : P1zbB d} {C : P1ggCentre} {R : ℝ} {hR : 0 < R}
    {q : A.O} {q' : B.O} {τB : B.O → p1ggcO C.W R} {τ : A.O → B.O} {V : Set A.O} (hV : IsOpen V)
    (hq : q ∈ V) (hqq : τ q = q') (hτ : ContinuousOn τ V)
    (hi : ∀ x ∈ V, Nonempty ((A.ob x).Iso (B.ob (τ x))))
    (hA : P1zbTo A C hR (τB ∘ τ) q) (hB : P1zbTo B C hR τB q') : P1zbLocAt A B q q' := by
  subst hqq
  obtain ⟨U₁, Θ₁, hq₁, hl₁, ht₁, hr₁⟩ := hA
  obtain ⟨U₂, Θ₂, hq₂, hl₂, ht₂, hr₂⟩ := hB
  obtain ⟨σ, hσ⟩ := hl₂.base
  obtain ⟨Ψ, hΨ⟩ := hl₂.zero
  have hl₂' : MBLocIso (p1olbBun C hR) B.B σ Ψ (τB '' U₂) U₂ :=
    hl₂.symm_of hσ.mapsTo_inv hσ.right_inv hΨ.mapsTo_inv fun y hy => hΨ.right_inv y hy
  have hVo : IsOpen ((V ∩ τ ⁻¹' U₂) ∩ U₁) :=
    (hτ.isOpen_inter_preimage hV hl₂.isOpen).inter hl₁.isOpen
  set U := (V ∩ τ ⁻¹' U₂) ∩ U₁ with hU
  have hs₁ := hl₁.restrict hVo inter_subset_right
  have hsub : (τB ∘ τ) '' U ⊆ τB '' U₂ := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨τ x, hx.1.2, rfl⟩
  have hs₂ := hl₂'.restrict hs₁.isOpen' hsub
  have hb : ∀ x ∈ U, σ (τB (τ x)) = τ x := fun x hx => hσ.left_inv _ hx.1.2
  have hc := hs₂.comp hs₁
  have hc' : MBLocIso A.B B.B τ (Ψ ∘ Θ₁) U (σ '' ((τB ∘ τ) '' U)) :=
    hc.congr (fun x hx => hb x hx) fun _ _ => rfl
  have hp₁ : ∀ k, A.p k ∈ U → p1olbP C.W (p1olbFb C) R (Θ₁ k) = τB (τ (A.p k)) := fun k hk =>
    hs₁.covers k hk
  have hP : ∀ k, A.p k ∈ U → Θ₂ (Ψ (Θ₁ k)) = Θ₁ k := fun k hk => hΨ.right_inv _ (by
    rw [mem_preimage, hp₁ k hk]; exact ⟨_, hk.1.2, rfl⟩)
  have hp : ∀ k, A.p k ∈ U → B.p (Ψ (Θ₁ k)) = τ (A.p k) := fun k hk => hc'.covers k hk
  refine ⟨U, _, τ, Ψ ∘ Θ₁, ⟨⟨hq, hq₂⟩, hq₁⟩, rfl, hc', fun x hx => hi x hx.1.1, fun x hx => ?_,
    fun k hk f => ?_⟩
  · obtain ⟨t₁, ht₁⟩ := ht₁ x hx.2
    obtain ⟨t₂, ht₂⟩ := ht₂ _ hx.1.2
    have hx₂ : τB (τ x) ∈ τB '' U₂ := ⟨_, hx.1.2, rfl⟩
    have hS : ∀ k : p1olbP C.W (p1olbFb C) R ⁻¹' {τB (τ x)}, B.p (Ψ k) = τ x := fun k => by
      have hk : p1olbP C.W (p1olbFb C) R k = τB (τ x) := k.2
      rw [hl₂'.covers k (by rw [hk]; exact hx₂), hk, hb x hx]
    have hts : ∀ k : p1olbP C.W (p1olbFb C) R ⁻¹' {τB (τ x)}, t₂ ⟨Ψ k, hS k⟩ = k := fun k => Subtype.ext (by
      rw [ht₂]
      refine hΨ.right_inv k ?_
      have hk : p1olbP C.W (p1olbFb C) R k = τB (τ x) := k.2
      rw [mem_preimage, hk]; exact hx₂)
    have hinj : Injective t₂ := fun a b hab => Subtype.ext (by
      have h : ∀ k : B.p ⁻¹' {τ x}, Ψ (t₂ k) = k := fun k => by
        rw [ht₂]
        refine hΨ.left_inv k ?_
        have hk : B.p k = τ x := k.2
        rw [mem_preimage, hk]; exact hx.1.2
      rw [← h a, ← h b, hab])
    have hcs : Continuous fun k : p1olbP C.W (p1olbFb C) R ⁻¹' {τB (τ x)} =>
        (⟨Ψ k, hS k⟩ : B.p ⁻¹' {τ x}) := by
      refine Continuous.subtype_mk ?_ _
      have h1 : ContinuousOn Ψ (p1olbP C.W (p1olbFb C) R ⁻¹' (τB '' U₂)) :=
        hΨ.symm.isScSmoothOn.continuousOn
      exact h1.comp_continuous continuous_subtype_val fun k => by
        have hk : p1olbP C.W (p1olbFb C) R k = τB (τ x) := k.2
        rw [mem_preimage, hk]; exact hx₂
    let s : p1olbP C.W (p1olbFb C) R ⁻¹' {τB (τ x)} →L[ℝ] B.p ⁻¹' {τ x} :=
      { toFun := fun k => ⟨Ψ k, hS k⟩
        map_add' := fun a b => hinj (by rw [map_add, hts, hts, hts])
        map_smul' := fun c a => hinj (by rw [RingHom.id_apply, map_smul, hts, hts])
        cont := hcs }
    exact ⟨s.comp t₁, fun k => congrArg Ψ (ht₁ k)⟩
  · have hk₂ : B.p (Ψ (Θ₁ k)) ∈ U₂ := by rw [hp k hk]; exact hk.1.2
    have r₁ := hr₁ k hk.2
    have r₂ := hr₂ _ hk₂
    have e : (τB (B.p (Ψ (Θ₁ k)))) = τB (τ (A.p k)) := congrArg τB (hp k hk)
    rw [hP k hk, e] at r₂
    exact ⟨fun ξ hξ => (r₂ _).2 (((r₁ ξ).1 hξ).iso f), fun ξ hξ =>
      (r₁ _).2 (((r₂ ξ).1 hξ).iso f.symm)⟩

/-! ## 4. The nodal charts at glued points -/

section Charts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

local notation "BB" => p1gbAllB (p1bw13Nodal CF In h322 hrN hrT hrC)
local notation "RR" => p1byReal CF In h322 hrN hrT hrC

variable (H : P1bvgHemi D) {C : P1ggCentre} {R : ℝ} (hR : 0 < R)

include H in
/-- **The glued points of `N_{s,j}`.** -/
theorem p1zb_to_N {s : Fin 3} {j : Fin nN} {x : (p1gbΨ D In h322 (.N s j)).O}
    (ha : x.down.1.1 ≠ 0) {τ : (p1gbΨ D In h322 (.N s j)).O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → (p1gbΨ D In h322 (.N s j)).O} {W : Set (p1gbΨ D In h322 (.N s j)).O}
    (hx : x ∈ W) (hτ : (p1gbΨ D In h322 (.N s j)).P.IsScDiffeoOn (p1ggcPoly C.W hR) τ σ W (τ '' W))
    (hrep : ∀ y ∈ W, p1ggcRep C R (p1bz7Ob D (.N s j) y) (τ y)) :
    P1zbTo (p1zbCh CF In h322 hrN hrT hrC (.N s j)) C hR τ x := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_N (NF := NF) In h322 hrN H x ha
  have hL := p1bvg_loc_N NF In h322 s j (hrN s j) hχ p hA' ha hn
  obtain ⟨U, Θ, hxU, hl, ht, hf⟩ := p1zb_locIso_iff (p1bt7HN D s j) (p1bt7N0 D s j)
    (p1gb10DB NF s j) hχ hR hx hτ hrep (P1Bz7Real.ex RR (.N s j)) (P1Bz7Real.uniq RR (.N s j))
    (p1oll_sec_N NF In h322 s j (hrN s j) p A' ha hn) hL.1 hL.2
  exact ⟨U, Θ, hxU, hl, ht, fun k hk ζ => hf k hk ((BB (.N s j)).fiber _ ⟨k, rfl⟩) ζ rfl⟩

include H in
/-- **The glued points of `T_j`.** -/
theorem p1zb_to_T {j : Fin nT} {x : (p1gbΨ D In h322 (.T j)).O}
    (ha : p1bvTa In h322 j x ≠ 0) {τ : (p1gbΨ D In h322 (.T j)).O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → (p1gbΨ D In h322 (.T j)).O} {W : Set (p1gbΨ D In h322 (.T j)).O}
    (hx : x ∈ W) (hτ : (p1gbΨ D In h322 (.T j)).P.IsScDiffeoOn (p1ggcPoly C.W hR) τ σ W (τ '' W))
    (hrep : ∀ y ∈ W, p1ggcRep C R (p1bz7Ob D (.T j) y) (τ y)) :
    P1zbTo (p1zbCh CF In h322 hrN hrT hrC (.T j)) C hR τ x := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_T (TF := TF) In h322 hrT H x ha
  have hL := p1bvg_loc_T TF In h322 j (hrT j) hχ p hA' ha hn
  obtain ⟨U, Θ, hxU, hl, ht, hf⟩ := p1zb_locIso_iff (p1bt7HT D j) (p1bt7T0 D j)
    (p1bcTDBj TF j) hχ hR hx hτ hrep (P1Bz7Real.ex RR (.T j)) (P1Bz7Real.uniq RR (.T j))
    (p1oll_sec_T TF In h322 j (hrT j) p A' ha hn) hL.1 hL.2
  exact ⟨U, Θ, hxU, hl, ht, fun k hk ζ => hf k hk ((BB (.T j)).fiber _ ⟨k, rfl⟩) ζ rfl⟩

include H in
/-- **The points of `C_{s,j}` with both gluing parameters `≠ 0`.** -/
theorem p1zb_to_C {s : Fin 3} {j : Fin nC} {x : (p1gbΨ D In h322 (.C s j)).O}
    (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 ≠ 0)
    {τ : (p1gbΨ D In h322 (.C s j)).O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → (p1gbΨ D In h322 (.C s j)).O} {W : Set (p1gbΨ D In h322 (.C s j)).O}
    (hx : x ∈ W) (hτ : (p1gbΨ D In h322 (.C s j)).P.IsScDiffeoOn (p1ggcPoly C.W hR) τ σ W (τ '' W))
    (hrep : ∀ y ∈ W, p1ggcRep C R (p1bz7Ob D (.C s j) y) (τ y)) :
    P1zbTo (p1zbCh CF In h322 hrN hrT hrC (.C s j)) C hR τ x := by
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1bvg_near_C CF In h322 hrC H x h1 h2
  have hL := p1bvg_loc_C CF In h322 hrC s j hχ p hA' h1 h2
    (Rp := fun y v ζ => P1Bz7Real.Rep RR (.C s j) y v ζ)
    (fun _ g1 g2 _ _ => p1bvC_rep_ne CF In h322 hrC g1 g2 hrN hrT) hn
  obtain ⟨U, Θ, hxU, hl, ht, hf⟩ := p1zb_locIso_iff (p1bt7HC D s j) (p1bt7C0 D s j)
    (p1bcCDBj CF s j) hχ hR hx hτ hrep (P1Bz7Real.ex RR (.C s j)) (P1Bz7Real.uniq RR (.C s j))
    (p1oll_sec_C CF In h322 hrC s j p A' h1 h2 hn) hL.1 hL.2
  exact ⟨U, Θ, hxU, hl, ht, fun k hk ζ => hf k hk ((BB (.C s j)).fiber _ ⟨k, rfl⟩) ζ rfl⟩

include H in
/-- **The glued points of the nodal charts.** -/
theorem p1zb_to : ∀ (i : P1GIdx nN nT nC) (x : (p1gbΨ D In h322 i).O), i ≠ .sm →
    P1p12Gl D i x → ∀ {τ : (p1gbΨ D In h322 i).O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → (p1gbΨ D In h322 i).O} {W : Set (p1gbΨ D In h322 i).O}, x ∈ W →
    (p1gbΨ D In h322 i).P.IsScDiffeoOn (p1ggcPoly C.W hR) τ σ W (τ '' W) →
    (∀ y ∈ W, p1ggcRep C R (p1bz7Ob D i y) (τ y)) →
    P1zbTo (p1zbCh CF In h322 hrN hrT hrC i) C hR τ x
  | .sm, _, h, _ => absurd rfl h
  | .N _ _, _, _, hg => fun hx hτ hr => p1zb_to_N CF In h322 hrN hrT hrC H hR hg hx hτ hr
  | .T _, _, _, hg => fun hx hτ hr => p1zb_to_T CF In h322 hrN hrT hrC H hR hg hx hτ hr
  | .C _ _, x, _, hg => fun hx hτ hr =>
    p1zb_to_C CF In h322 hrN hrT hrC H hR (x := x) hg.1 hg.2 hx hτ hr

end Charts

/-! ## 5. Two families at glued points -/

section Two

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

include S hX hY in
/-- **Two nodal charts of two families at glued points** are comparable, with forms. -/
theorem p1zb_loc_glued {i : P1GIdx X.nN X.nT X.nC} {i' : P1GIdx Y.nN Y.nT Y.nC} (h : i ≠ .sm)
    (h' : i' ≠ .sm) (q : (p1zbW X HX i).O) (q' : (p1zbW Y HY i').O) (hq : P1p12Gl X.F i q)
    (hi : Nonempty (((p1zbW X HX i).ob q).Iso ((p1zbW Y HY i').ob q'))) :
    P1zbLocAt (p1zbW X HX i) (p1zbW Y HY i') q q' := by
  have aX := S.adm hX
  have aY := S.adm hY
  have hq' : P1p12Gl Y.F i' q' := by
    obtain ⟨f⟩ := id hi
    exact p1zf_gl_of_iso2 f hq
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ :=
    p1zf_cross aX.ok aY.ok aX.charts aY.charts i i' q q' hi
  obtain ⟨C, R, hR, W, τB, σB, hqW, hdB, hrB⟩ := aY.charts i' q' hq'
  have hB : P1zbTo (p1zbW Y HY i') C hR τB q' :=
    p1zb_to Y.CF HY.choose HY.choose_spec Y.hrN Y.hrT Y.hrC (S.hemi Y hY.fit) hR i' q' h' hq' hqW
      hdB hrB
  have hWo : IsOpen W := hdB.isOpen_source
  have hc : ContinuousOn τ V := hd.isScSmoothOn.continuousOn
  have hVW : IsOpen (V ∩ τ ⁻¹' W) := hc.isOpen_inter_preimage hVo hWo
  have hqVW : q ∈ V ∩ τ ⁻¹' W := ⟨hqV, by change τ q ∈ W; rw [hqq]; exact hqW⟩
  have hd₁ := hd.restrict hVW inter_subset_left
  rw [← hd₁.image_eq] at hd₁
  have hsub : τ '' (V ∩ τ ⁻¹' W) ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hd₂ := hdB.restrict hd₁.isOpen_target hsub
  rw [← hd₂.image_eq] at hd₂
  have hd₃ := hd₂.comp hd₁
  rw [← image_comp] at hd₃
  have hA : P1zbTo (p1zbW X HX i) C hR (τB ∘ τ) q := by
    refine p1zb_to X.CF HX.choose HX.choose_spec X.hrN X.hrT X.hrC (S.hemi X hX.fit) hR i q h hq
      (W := V ∩ τ ⁻¹' W) (σ := g ∘ σB) hqVW hd₃ fun y hy => ?_
    obtain ⟨f⟩ := hiso y hy.1
    exact p1zb_crep_iso f (hrB _ hy.2)
  exact p1zb_locAt_of_to hVo hqV hqq hc hiso hA hB

end Two

end GWMemoir
