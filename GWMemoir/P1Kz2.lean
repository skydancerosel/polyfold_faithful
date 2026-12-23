import GWMemoir.P1Kz1
import GWMemoir.P1Kv12
import GWMemoir.P1Kv18

/-!
# The memoir's bundle charts at every stable map which is smooth on the spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9 and
formula (3.9), for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.

* `P1kzIdx.Cen`: the centre `u` of an index of the family `GWMemoir.p1kzFam`, as a stable map;
  `p1kz_cen_mem`: it is an object of the chart;
* `p1kzN_norm`, `p1kzT_norm`, `p1kzC_norm`: a stable map with nodes which is `C^∞` on the spheres is
  isomorphic to a normalized one with this property;
* **`p1kzN_all`**, **`p1kzT_all`**, **`p1kzC_all`**: there the family has an index for every `Γ` and
  every local addition which is affine in charts at the nodal values, for a frame `Θ` and linear
  changes of these charts;
* **`p1kz_exists`**: at every stable map `α` of `Z` which is `C^∞` on the spheres, for every `Γ` and
  every bound of the radii, the family has a chart whose centre is isomorphic to `α`.  Local
  additions with this property exist for all nodal values: `GWMemoir.p1kj_exists_aff` for one node
  and `GWMemoir.p1kv_exists_affAny` for two.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. The trivialisation along a local addition -/

/-- **The trivialisation `Γ(q, L(q, v))` along a local addition.** -/
def P1kwG.trS (X : P1kwG) (L : LocalAddition E2 S2) : P1kwTr L where
  Γ q v := X.G q (L.ex ⟨q, v⟩)
  O := {v | v ∈ L.O ∧ (v.1, L.ex v) ∈ X.V}
  isOpen := ((FiberBundle.continuous_proj E2 (TangentSpace 𝐈 : S2 → Type)).continuousOn.prodMk
    L.smooth.continuousOn).isOpen_inter_preimage L.isOpen X.isOpen
  zero_mem q := ⟨L.zero_mem q, by
    change (q, L.ex ⟨q, (0 : E2)⟩) ∈ X.V
    rw [show L.ex ⟨q, (0 : E2)⟩ = q from L.ex_zero q]; exact X.diag q⟩
  smooth := X.smooth.comp (((Bundle.contMDiff_proj (n := ∞) (IB := 𝐈)
    (TangentSpace 𝐈 : S2 → Type)).contMDiffOn.prodMk L.smooth).mono fun _ h => h.1) fun _ h => h.2
  comp_J q v h := X.comp_J _ _ h.2
  zero q := by
    rw [show L.ex ⟨q, (0 : E2)⟩ = q from L.ex_zero q]; exact X.one q

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 2. The centre of an index -/

/-- **`β` is the centre of the index `j`**: its domain is the model domain of the type of `j`, with
the marked points of `j`, and its map is the centre `u` of `j`. -/
def P1kzIdx.Cen : P1kzIdx B Q → StableMap omS2 3 3 p1zfd → Prop
  | .S _ _ u _ _ _, β => β.dom = sphere3 ∧ HEq β.u u.1
  | .N j _ _ _ _ _ _, β => β.dom = p1NDom0 j.D.lab ∧ HEq β.u j.u
  | .T j _ _ _ _, β => ∃ h : P1TripLam j.D.l j.D.κ₀,
    β.dom = p1TripDom0F j.D.l j.D.κ₀ h ∧ HEq β.u j.u
  | .C j _ _ _, β => β.dom = chain3Dom j.D.lab ∧ HEq β.u j.u

/-- **The trivialisation of the index `j` is `Γ`.** -/
def P1kzIdx.Gam (X : P1kwG) : P1kzIdx B Q → Prop
  | .S L T' _ _ _ _ => T' = X.trS L
  | .N j _ _ _ _ _ _ => j.X = X
  | .T j _ _ _ _ => j.X = X
  | .C j _ _ _ => j.X = X

/-- **The radii of the index `j` are at most `e`.** -/
def P1kzIdx.Le (e : ℝ) : P1kzIdx B Q → Prop
  | .S _ _ _ r _ _ => r ≤ e
  | .N _ r s _ _ _ _ => r ≤ e ∧ s ≤ e
  | .T _ t r s _ => t ≤ e ∧ r ≤ e ∧ s ≤ e
  | .C _ r s _ => r ≤ e ∧ s ≤ e

/-- **The centre of an index is an object of its chart.** -/
theorem p1kz_cen_mem : ∀ j : P1kzIdx B Q, ∃ q : (p1kzFam j).1.O, j.Cen ((p1kzFam j).1.obj q).1
  | .S L T' u r hr hle => by
    obtain ⟨R, hR, hr', τ, hτ, e, -, H⟩ := p1kwFam_S (B := B) (Q := Q) T' u hr hle
    change ∃ q : (p1kwFam (.S L T' u r hr hle : P1kwIdx B Q)).1.O,
      ((p1kwFam (.S L T' u r hr hle : P1kwIdx B Q)).1.obj q).1.dom = sphere3 ∧
        HEq ((p1kwFam (.S L T' u r hr hle : P1kwIdx B Q)).1.obj q).1.u u.1
    rw [e]
    obtain ⟨h1, h2⟩ := H (ULift.up ⟨0, mem_ball_self hr⟩)
    refine ⟨ULift.up ⟨0, mem_ball_self hr⟩, h1, h2.trans (heq_of_eq (funext fun y => ?_))⟩
    rw [p1g20Sec_zero]
    exact L.ex_zero _
  | .N j r s hr hs hr' hs' => by
    obtain ⟨q, h1, h2⟩ := p1kvN_obj (p1kwFam_N j hr hs hr' hs').chart (x := 0)
      (by rw [norm_zero]; exact hr)
    refine ⟨q, h1, h2.trans (heq_of_eq ?_)⟩
    rw [p1NEta_zero, p1kjM_zero]
  | .T j t r s hρ => by
    obtain ⟨q, hk, h1, h2⟩ := p1kvT_obj (p1kxFamT_spec j hρ).chart (lam := 0) (x := 0)
      (by rw [norm_zero]; exact hρ.ht) (by rw [norm_zero]; exact hρ.hr)
    refine ⟨q, ?_⟩
    have key : ∀ (κ : ℂ) (hκ : P1TripLam j.D.l κ), κ = j.D.κ₀ → ∃ h : P1TripLam j.D.l j.D.κ₀,
        p1TripDom0F j.D.l κ hκ = p1TripDom0F j.D.l j.D.κ₀ h := by rintro _ hκ rfl; exact ⟨hκ, rfl⟩
    obtain ⟨h, e⟩ := key _ hk (add_zero _)
    refine ⟨h, h1.trans e, h2.trans (heq_of_eq ?_)⟩
    rw [show p1nbIncl B.CT B.T_hle 0 = 0 from rfl, p1NEta_zero, p1kjM_zero]
  | .C j r s hρ => by
    obtain ⟨q, h1, h2⟩ := p1kvC_obj (p1kyFamC_spec j hρ).chart (x := 0)
      (by rw [norm_zero]; exact hρ.hr)
    refine ⟨q, h1, h2.trans (heq_of_eq ?_)⟩
    rw [p1cg_ntocEta_zero, p1ky_MC_zero]

/-! ## 3. Normalization -/

/-- The map of a stable map on a model domain, isomorphic to a map which is `C^∞` on the spheres. -/
lemma p1kz_smooth_of_iso {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β)
    (h : ContMDiff 𝐈 𝐈 ∞ α.u) : ContMDiff 𝐈 𝐈 ∞ β.u := by
  have e : β.u = fun z => α.u (f.symm.φ.φ z) := funext fun z => (f.symm.comm z).symm
  rw [e]; exact h.comp f.symm.φ.φ.contMDiff

/-- **Normalization, type `S`.** -/
theorem p1kzS_norm {α : StableMap omS2 3 3 p1zfd} (hα : P1hcForm .sm α)
    (hs : ContMDiff 𝐈 𝐈 ∞ α.u) : ∃ u : P1hsSm, ∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = sphere3 →
      HEq γ.u u.1 → Nonempty (α.Iso γ) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hU : ContMDiff 𝐈 𝐈 ∞ U.u := p1kz_smooth_of_iso F hs
  refine ⟨⟨U.u, hU, p1hc_class_of U.main U.ghost⟩, fun γ g1 g2 => ?_⟩
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 (NodalSurface.Iso.refl _)
    fun _ => rfl
  exact ⟨F.trans G⟩

/-- **Normalization, type `N`.** -/
theorem p1kzN_norm (B : P1hiBase) {α : StableMap omS2 3 3 p1zfd} {s : Fin 3}
    (hα : P1hcForm (.nod s) α) (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ (w : S2) (u' : C(twoSpheres.S, S2)), u' ∈ p1hiGoodN (B.CN.δ 0) w ∧
      ContMDiff 𝐈 𝐈 ∞ (fun z : S22 => u' z) ∧
      ∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = p1NDom0 s → HEq γ.u (fun z : S22 => u' z) →
        Nonempty (α.Iso γ) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hU : ContMDiff 𝐈 𝐈 ∞ U.u := p1kz_smooth_of_iso F hs
  have hgh : p1soK (p1NDom0 s) (Sum.inr (pt 0) : S22) ≠ p1soK (p1NDom0 s) (Sum.inl (pt 2) : S22) :=
    fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
        h1 ▸ mem_connectedComponent
      rw [connectedComponent_inl] at h2
      obtain ⟨z, hz⟩ := h2
      exact absurd hz (by simp)
  obtain ⟨w, -, u', hu', f, hf⟩ := p1hi_norm_nod B.CN.hδ0 (B.CN.hδ 0).le dense_univ s U.reg
    (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1NDom0 s) (p1hf_inl_comp _ _)).trans U.main) (U.ghost _ hgh)
  refine ⟨w, u', hu', ?_, fun γ g1 g2 => ?_⟩
  · have e : (fun z : S22 => u' z) = fun z => U.u (f.φ z) := funext hf
    rw [e]; exact hU.comp f.φ.contMDiff
  · obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f hf
    exact ⟨F.trans G⟩

/-- **Normalization, type `T`**, with the modulus `κ`. -/
theorem p1kzT_norm (B : P1hiBase) {α : StableMap omS2 3 3 p1zfd} (hα : P1hcForm .trip α)
    (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ (l κ : ℂ) (hl : P1TripLam l κ) (w₀ w₁ : S2) (u' : C(twoSpheres.S, S2)),
      u' ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁ ∧ ContMDiff 𝐈 𝐈 ∞ (fun z : S22 => u' z) ∧
      ∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = p1TripDom0F l κ hl →
        HEq γ.u (fun z : S22 => u' z) → Nonempty (α.Iso γ) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd with
  | trip l κ hl =>
  have hU : ContMDiff 𝐈 𝐈 ∞ U.u := p1kz_smooth_of_iso F hs
  have hgh : p1soK (p1TripDom0F l κ hl) (Sum.inr (pt 0) : S22) ≠
      p1soK (p1TripDom0F l κ hl) (Sum.inl (pt 2) : S22) := fun e => by
    have h1 := p1soK_eq'.1 e
    have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
      h1 ▸ mem_connectedComponent
    rw [connectedComponent_inl] at h2
    obtain ⟨z, hz⟩ := h2
    exact absurd hz (by simp)
  obtain ⟨w₀, -, w₁, -, u', hu', f, hf⟩ := p1hi_norm_trip B.CT.hδ0 (B.CT.hδ 0).le dense_univ hl hl
    U.reg (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inl_comp _ _)).trans U.main)
    (U.ghost _ hgh)
  refine ⟨l, κ, hl, w₀, w₁, u', hu', ?_, fun γ g1 g2 => ?_⟩
  · have e : (fun z : S22 => u' z) = fun z => U.u (f.φ z) := funext hf
    rw [e]; exact hU.comp f.φ.contMDiff
  · obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f hf
    exact ⟨F.trans G⟩

/-- **Normalization, type `C`.** -/
theorem p1kzC_norm (B : P1hiBase) {α : StableMap omS2 3 3 p1zfd} {m : Fin 3}
    (hα : P1hcForm (.chain m) α) (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ (w₀ w₁ : S2) (u' : C(chain3.X.S, S2)), u' ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁ ∧
      ContMDiff 𝐈 𝐈 ∞ (fun z : chain3.X.S => u' z) ∧
      ∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = chain3Dom (p1cdTau m) →
        HEq γ.u (fun z : chain3.X.S => u' z) → Nonempty (α.Iso γ) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hU : ContMDiff 𝐈 𝐈 ∞ U.u := p1kz_smooth_of_iso F hs
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (chain3Dom (p1cdTau m)).area omS2 U.u (NTSph.comp chain3.k v (pt 0)) = 0 := fun v hv =>
    U.ghost _ fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : NTSph.comp chain3.k v (pt 0) ∈ connectedComponent (NTSph.comp chain3.k 0 (pt 2)) :=
        h1 ▸ mem_connectedComponent
      rw [ntoc_connectedComponent_eq (T := chain3)] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 := congrArg (fun y => (NTSph.proj chain3.k y).1) hz
      have h4 : (0 : Fin (chain3.k + 1)) = v :=
        (congrArg Prod.fst (NTSph.proj_comp chain3.k 0 z)).symm.trans
          (h3.trans (congrArg Prod.fst (NTSph.proj_comp chain3.k v (pt 0))))
      exact hv h4.symm
  obtain ⟨w₀, -, w₁, -, u', hu', f, hf⟩ := p1hi_norm_chain B.CC.hδ0 (B.CC.hδ 0).le dense_univ
    (p1cdTau m) U.reg U.matching ((p1so_area_congr_comp (X := chain3Dom (p1cdTau m))
      (p1hh_comp_congr 0 _ _)).trans U.main) (hgh 1 (by decide)) (hgh 2 (by decide))
  refine ⟨w₀, w₁, u', hu', ?_, fun γ g1 g2 => ?_⟩
  · have e : (fun z : chain3.X.S => u' z) = fun z => U.u (f.φ z) := funext hf
    rw [e]; exact hU.comp f.φ.contMDiff
  · obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f hf
    exact ⟨F.trans G⟩

/-! ## 4. The indices at the smooth centres, by type -/

/-- **The memoir's bundle charts at all smooth centres of the type `N`.**  Let `α` be a stable map
with one node and two marked points on the ghost sphere, `C^∞` on both spheres.  It is isomorphic to
a map `u'` on the model domain such that for every `Γ` and every local addition `L` which is affine
in a chart `ψ` at the nodal value there are a frame `Θ` and a linear change `R` of `ψ` with an index
of the family for these data. -/
theorem p1kzN_all (hQ : P1kdEx Q) {α : StableMap omS2 3 3 p1zfd} {s : Fin 3}
    (hα : P1hcForm (.nod s) α) (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ u' : twoSpheres.S → S2, (∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = p1NDom0 s → HEq γ.u u' →
        Nonempty (α.Iso γ)) ∧
      ∀ (X : P1kwG) (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2),
        ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        u' (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u' (Sum.inl (pt 2))) = 0 → P1kjAff L ψ →
        ∃ (Θ : twoSpheres.S → E2 →L[ℝ] E2) (R : E2 ≃L[ℝ] E2), P1kjCen L u' Θ (p1kjLin ψ R) ∧
          ∃ j : P1kwNIdx B Q, j.D.lab = s ∧ j.X = X ∧ j.L = L ∧ j.u = u' ∧ j.Θ = Θ ∧
            j.ψ = p1kjLin ψ R := by
  obtain ⟨w, u', hu', hs', H⟩ := p1kzN_norm B hα hs
  refine ⟨fun z => u' z, H, fun X L ψ hψ h0 ha => ?_⟩
  obtain ⟨D, -, -, -, -, y, -, he⟩ := p1kj_exists_D B Q s hu'
  obtain ⟨Θ, R, hC⟩ := p1kj_exists_cen (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (hs'.comp ContMDiff.inl) (hs'.comp ContMDiff.inr) hu'.2.1 D.A he hψ h0 ha
  exact ⟨Θ, R, hC, p1kwNIdx_exists hQ X hC u'.continuous s hu'⟩

/-- **The memoir's bundle charts at all smooth centres of the type `T`**: as for the type `N`, with
the modulus `κ` of the marked points. -/
theorem p1kzT_all (hQ : P1kdEx Q) {α : StableMap omS2 3 3 p1zfd}
    (hα : P1hcForm .trip α) (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ (l κ : ℂ) (hl : P1TripLam l κ) (u' : twoSpheres.S → S2),
      (∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = p1TripDom0F l κ hl → HEq γ.u u' →
        Nonempty (α.Iso γ)) ∧
      ∀ (X : P1kwG) (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2),
        ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        u' (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u' (Sum.inl (pt 2))) = 0 → P1kjAff L ψ →
        ∃ (Θ : twoSpheres.S → E2 →L[ℝ] E2) (R : E2 ≃L[ℝ] E2), P1kjCen L u' Θ (p1kjLin ψ R) ∧
          ∃ j : P1kxTIdx B Q, j.D.l = l ∧ j.D.κ₀ = κ ∧ j.X = X ∧ j.L = L ∧ j.u = u' ∧ j.Θ = Θ ∧
            j.ψ = p1kjLin ψ R := by
  obtain ⟨l, κ, hl, w₀, w₁, u', hu', hs', H⟩ := p1kzT_norm B hα hs
  refine ⟨l, κ, hl, fun z => u' z, H, fun X L ψ hψ h0 ha => ?_⟩
  obtain ⟨D, -, -, -, -, -, y, -, he⟩ := p1kj_exists_DT B Q hl hu'
  obtain ⟨Θ, R, hC⟩ := p1kj_exists_cen (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) (hs'.comp ContMDiff.inl) (hs'.comp ContMDiff.inr) hu'.2.1 D.A he hψ h0 ha
  exact ⟨Θ, R, hC, p1kxTIdx_exists hQ X hC u'.continuous hl hu'⟩

/-- **The memoir's bundle charts at all smooth centres of the type `C`**: for every local addition
which is affine in charts `ψ₁`, `ψ₂` at the two nodal values.  By `GWMemoir.p1kv_exists_affAny` such
`L`, `ψ₁`, `ψ₂` exist for any two nodal values, equal or not. -/
theorem p1kzC_all {α : StableMap omS2 3 3 p1zfd} {m : Fin 3}
    (hα : P1hcForm (.chain m) α) (hs : ContMDiff 𝐈 𝐈 ∞ α.u) :
    ∃ u' : chain3.X.S → S2, (∀ γ : StableMap omS2 3 3 p1zfd, γ.dom = chain3Dom (p1cdTau m) →
        HEq γ.u u' → Nonempty (α.Iso γ)) ∧
      ∀ (X : P1kwG) (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2),
        ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 → ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        p1cgCmp u' 0 (pt 2) ∈ ψ₁.source ∧ ψ₁ (p1cgCmp u' 0 (pt 2)) = 0 →
        p1cgCmp u' 2 (pt 2) ∈ ψ₂.source ∧ ψ₂ (p1cgCmp u' 2 (pt 2)) = 0 →
        P1kjAff L ψ₁ → P1kjAff L ψ₂ →
        ∃ (Θ : chain3.X.S → E2 →L[ℝ] E2) (R₁ R₂ : E2 ≃L[ℝ] E2),
          P1kjCenC L u' Θ (p1kjLin ψ₁ R₁) (p1kjLin ψ₂ R₂) ∧
          ∃ j : P1kyCIdx B Q, j.D.lab = p1cdTau m ∧ j.X = X ∧ j.L = L ∧ j.u = u' ∧ j.Θ = Θ ∧
            j.ψ₁ = p1kjLin ψ₁ R₁ ∧ j.ψ₂ = p1kjLin ψ₂ R₂ := by
  obtain ⟨w₀, w₁, u', hu', hs', H⟩ := p1kzC_norm B hα hs
  refine ⟨fun z => u' z, H, fun X L ψ₁ ψ₂ hψ₁ hψ₂ h₁ h₂ ha₁ ha₂ => ?_⟩
  obtain ⟨n₁, n₂⟩ := p1cg_matching_nodes (u := fun z : chain3.X.S => u' z) hu'.2.1
  obtain ⟨D, -, -, -, -, -, y, -, he⟩ := p1kjc_exists_D B Q one_pos m hu'
  obtain ⟨Θ, R₁, R₂, hC⟩ := p1kjc_exists_cen
    (fun i => hs'.comp (NTSph.contMDiff_comp chain3.k i)) n₁ n₂ D.A he hψ₁ hψ₂ h₁ h₂ ha₁ ha₂
  exact ⟨Θ, R₁, R₂, hC, p1kyCIdx_exists X hC u'.continuous m hu'⟩

/-! ## 5. One statement for all types -/

/-- The normal form of an element of `Z`. -/
lemma p1kz_form (α : p1hmZCat.Obj) : ∃ t, P1hcForm t α.1 := by
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  exact (p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc).exists

/-- **The memoir's bundle charts exist at every stable map of `Z` which is `C^∞` on the spheres.**
For every such `α`, every trivialisation `Γ` and every `e > 0` the family has an index `j` with the
trivialisation `Γ` and radii at most `e` such that the centre of `j`, an object of the chart of `j`,
is isomorphic to `α`.  So `α` lies in the base of a memoir's bundle chart with the centre `α`, up to
an isomorphism. -/
theorem p1kz_exists (hQ : P1kdEx Q) (X : P1kwG) (α : p1hmZCat.Obj) (hs : ContMDiff 𝐈 𝐈 ∞ α.1.u)
    {e : ℝ} (he : 0 < e) : ∃ j : P1kzIdx B Q, j.Gam X ∧ j.Le e ∧
      ∃ q : (p1kzFam j).1.O, j.Cen ((p1kzFam j).1.obj q).1 ∧
        Nonempty (α.1.Iso ((p1kzFam j).1.obj q).1) := by
  suffices h : ∃ j : P1kzIdx B Q, j.Gam X ∧ j.Le e ∧
      ∀ γ : StableMap omS2 3 3 p1zfd, j.Cen γ → Nonempty (α.1.Iso γ) by
    obtain ⟨j, h1, h2, h3⟩ := h
    obtain ⟨q, hq⟩ := p1kz_cen_mem j
    exact ⟨j, h1, h2, q, hq, h3 _ hq⟩
  obtain ⟨t, ht⟩ := p1kz_form α
  cases t with
  | sm =>
    obtain ⟨u, H⟩ := p1kzS_norm ht hs
    have h0 := p1kwεS_pos (B := B) (Q := Q) (X.trS ncM_localAddition) u
    exact ⟨.S ncM_localAddition (X.trS _) u (min e (p1kwεS B Q (X.trS ncM_localAddition) u))
      (lt_min he h0) (min_le_right _ _), rfl, min_le_left _ _, fun γ h => H γ h.1 h.2⟩
  | nod s =>
    obtain ⟨u', H, K⟩ := p1kzN_all (B := B) hQ ht hs
    obtain ⟨L, ψ, h1, h2, h3⟩ := p1kj_exists_aff (u' (Sum.inl (pt 2)))
    obtain ⟨Θ, R, -, j, e1, e2, -, e4, -⟩ := K X L ψ h1 h2 h3
    have h0 := lt_min he (p1kwεN_pos j)
    refine ⟨.N j _ _ h0 h0 (min_le_right _ _) (min_le_right _ _), e2,
      ⟨min_le_left _ _, min_le_left _ _⟩, fun γ h => H γ (h.1.trans (by rw [e1])) ?_⟩
    exact h.2.trans (heq_of_eq e4)
  | trip =>
    obtain ⟨l, κ, hl, u', H, K⟩ := p1kzT_all (B := B) hQ ht hs
    obtain ⟨L, ψ, h1, h2, h3⟩ := p1kj_exists_aff (u' (Sum.inl (pt 2)))
    obtain ⟨Θ, R, -, j, e0, e1, e2, -, e4, -⟩ := K X L ψ h1 h2 h3
    have h0 := lt_min he (p1kxεT_pos j)
    refine ⟨.T j _ _ _ ⟨h0, h0, h0, min_le_right _ _, min_le_right _ _, min_le_right _ _⟩, e2,
      ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _⟩, fun γ h => ?_⟩
    obtain ⟨h', g1, g2⟩ := h
    subst e0 e1
    exact H γ g1 (g2.trans (heq_of_eq e4))
  | chain m =>
    obtain ⟨u', H, K⟩ := p1kzC_all (B := B) (Q := Q) ht hs
    obtain ⟨L, ψ₁, ψ₂, a1, a2, b1, b2, c1, c2⟩ :=
      p1kv_exists_affAny (p1cgCmp u' 0 (pt 2)) (p1cgCmp u' 2 (pt 2))
    obtain ⟨Θ, R₁, R₂, -, j, e1, e2, -, e4, -⟩ := K X L ψ₁ ψ₂ a1 a2 b1 b2 c1 c2
    have h0 := lt_min he (p1kyεC_pos j)
    refine ⟨.C j _ _ ⟨h0, h0, min_le_right _ _, min_le_right _ _⟩, e2,
      ⟨min_le_left _ _, min_le_left _ _⟩, fun γ h => H γ (h.1.trans (by rw [e1])) ?_⟩
    exact h.2.trans (heq_of_eq e4)

end GWMemoir
