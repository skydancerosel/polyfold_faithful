import GWMemoir.P1Kj11
import GWMemoir.P1Hd4

/-!
# The memoir's charts at all smooth centres with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9.

* **`p1kj_exists_aff`**: at every point `q ∈ S²` there are a local addition `L` and a chart `ψ`
  around `q`, `ψ(q) = 0`, in which `exp` is affine;
* **`p1kjN_all`**, **`p1kjT_all`**: let `u` be the map of a stable map of the class with one node,
  smooth on both spheres.  After an automorphism of the domain (a normalization) the memoir's charts
  at `u` exist for every `L`, `ψ` as above and all small radii; `p1kj_fold_smooth` is an example;
* **`p1kjZ_enlarge`**: every family of compatible charts can be added to the family of the charts of
  the space `Z` of all stable maps, with the same topology and all properties;
  **`p1kjZ_memoir`**: this holds for the family `p1kjFam` of all the memoir's charts with one node.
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

/-! ## 1. Local additions which are affine near a given point -/

/-- **The existence of `L` and `ψ`** at every point. -/
theorem p1kj_exists_aff (q : S2) : ∃ (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2),
    ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 ∧ (q ∈ ψ.source ∧ ψ q = 0) ∧ P1kjAff L ψ := by
  obtain ⟨c, -, hc⟩ := p1hd_exists_rot q (pt 2)
  set Φ := p1MobAut c with hΦ
  have hΦq : Φ.φ q = pt 2 := hc
  let dΦ : Diffeomorph 𝐈 𝐈 S2 S2 ∞ :=
    { toFun := Φ.φ, invFun := Φ.ψ, left_inv := Φ.left, right_inv := Φ.right,
      contMDiff_toFun := Φ.smooth_φ, contMDiff_invFun := Φ.smooth_ψ }
  let ψ : OpenPartialHomeomorph S2 E2 :=
    dΦ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E2 (pt 2 : S2))
  have hv : ∀ y, ψ y = φ₂ (Φ.φ y) := fun _ => rfl
  have hsr : ∀ y, y ∈ ψ.source ↔ Φ.φ y ∈ (φ₂).source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, extChartAt_source]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hatl : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    refine ⟨?_, ?_⟩
    · exact (contMDiffOn_chart (I := 𝐈) (x := (pt 2 : S2))).comp Φ.smooth_φ.contMDiffOn
        fun y hy => by
          have h := (hsr y).1 hy
          rw [extChartAt_source] at h
          exact h
    · refine Φ.smooth_ψ.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝐈)
        (x := (pt 2 : S2))).mono fun y hy => ?_)
      rw [OpenPartialHomeomorph.trans_target] at hy
      exact hy.1
  refine ⟨Φ.pull p1NLoc, ψ, hatl, ⟨(hsr q).2 ?_, ?_⟩, 1, one_pos, fun p hp hn V hV => ?_⟩
  · rw [hΦq]; exact mem_extChartAt_source _
  · rw [hv, hΦq]; exact p1kj_chart_e2
  · obtain ⟨-, hA⟩ := p1NLoc_affine
    have hp' := (hsr p).1 hp
    have hd : (mfderiv 𝐈 𝐈 ψ p V : E2) =
        tangentCoordChange 𝐈 (Φ.φ p) (pt 2 : S2) (Φ.φ p) (Φ.d p V) := by
      have h1 : MDifferentiableAt 𝐈 𝐈 Φ.φ p := Φ.smooth_φ.mdifferentiable (by simp) p
      have h2 : MDifferentiableAt 𝐈 𝐈 φ₂ (Φ.φ p) :=
        mdifferentiableAt_extChartAt (by rw [← extChartAt_source 𝐈]; exact hp')
      have k := congrArg (fun T : TangentSpace 𝐈 p →L[ℝ] E2 => T V)
        (mfderiv_comp (I' := 𝐈) p h2 h1)
      refine Eq.trans k ?_
      change (mfderiv 𝐈 𝐈 φ₂ (Φ.φ p) : E2 →L[ℝ] E2) (Φ.d p V) = _
      rw [mfderiv_extChartAt_eq_tcc (pt 2) hp']
      rfl
    rw [norm_tangentSpace_vectorSpace, hd] at hV
    rw [hv] at hn
    obtain ⟨-, a2, a3⟩ := hA (Φ.φ p) (Φ.d p V) hp' hn hV
    have e : Φ.φ ((Φ.pull p1NLoc).ex ⟨p, V⟩) = p1NLoc.ex ⟨Φ.φ p, Φ.d p V⟩ := Φ.right _
    refine ⟨(hsr _).2 (by rw [e]; exact a2), ?_⟩
    rw [hv, hv, e, a3]
    exact congrArg (fun w : E2 => φ₂ (Φ.φ p) + w) hd.symm

/-! ## 2. All smooth centres -/

/-- The memoir's map at `η = 0` is the centre. -/
lemma p1kjM_zero (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) : p1kjM L u Θ 0 = u := funext fun z => by
  change L.ex ⟨u z, Θ z 0⟩ = u z
  rw [map_zero]; exact L.ex_zero _

section All

variable (B : P1hiBase) (Q : P1hiExt B)

/-- **The memoir's charts at all smooth centres of the type `N`.**  Let `u` be the map of a stable
map with one node, of the class `[ℙ¹]`, smooth on both spheres.  There is an automorphism `f` of the
nodal domain such that for `u' = u ∘ f` and every local addition `L` which is affine in a chart `ψ`
at the nodal value there are a frame `Θ` of `u'^*TS²`, a linear change `R` of `ψ`, and a bound `ε`
such that the memoir's chart `(a, η) ↦ ⊕_a exp_{u'}(Θη)` exists for all radii `r, s ≤ ε`. -/
theorem p1kjN_all (lab : Fin 3) {u : S22 → S2} (hreg : P1jcReg (p1NDom0 lab) 3 (B.CN.δ 0) u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1NDom0 lab).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1NDom0 lab).area omS2 u (Sum.inr (pt 0) : S22) = 0) (hs : ContMDiff 𝐈 𝐈 ∞ u) :
    ∃ (u' : S22 → S2) (f : (p1NDom0 lab).Iso (p1NDom0 lab)), (∀ z : S22, u' z = u (f.φ z)) ∧
      ∀ (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2),
        ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        u' (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u' (Sum.inl (pt 2))) = 0 → P1kjAff L ψ →
        ∃ (Θ : twoSpheres.S → E2 →L[ℝ] E2) (R : E2 ≃L[ℝ] E2), P1kjCen L u' Θ (p1kjLin ψ R) ∧
          ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
            ∃ Ψ, P1kjChartN Q L u' Θ (p1kjLin ψ R) lab r s Ψ := by
  obtain ⟨w, -, u', hu', f, hf⟩ := p1hi_norm_nod B.CN.hδ0 (B.CN.hδ 0).le dense_univ lab hreg hm
    hmain hghost
  have hs' : ContMDiff 𝐈 𝐈 ∞ (fun z : S22 => u' z) := by
    have e : (fun z : S22 => u' z) = fun z => u (f.φ z) := funext hf
    rw [e]; exact hs.comp f.φ.contMDiff
  refine ⟨u', f, hf, fun L ψ hψ h0 ha => ?_⟩
  obtain ⟨D, -, -, -, -, y, -, he⟩ := p1kj_exists_D B Q lab hu'
  obtain ⟨Θ, R, hC⟩ := p1kj_exists_cen (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (hs'.comp ContMDiff.inl) (hs'.comp ContMDiff.inr) hu'.2.1 D.A he hψ h0 ha
  exact ⟨Θ, R, hC, p1kjN_exists B Q hC u'.continuous lab hu'⟩

/-- **The memoir's charts at all smooth centres of the type `T`**, with the modulus `κ`; the
coordinate `l'` of the first marked point is arbitrary. -/
theorem p1kjT_all {l l' κ : ℂ} (hl : P1TripLam l κ) (hl' : P1TripLam l' κ) {u : S22 → S2}
    (hreg : P1jcReg (p1TripDom0F l κ hl) 3 (B.CT.δ 0) u)
    (hm : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2)))
    (hmain : (p1TripDom0F l κ hl).area omS2 u (Sum.inl (pt 0) : S22) = p1soA)
    (hghost : (p1TripDom0F l κ hl).area omS2 u (Sum.inr (pt 0) : S22) = 0)
    (hs : ContMDiff 𝐈 𝐈 ∞ u) :
    ∃ (u' : S22 → S2) (f : (p1TripDom0F l' κ hl').Iso (p1TripDom0F l κ hl)),
      (∀ z : S22, u' z = u (f.φ z)) ∧
      ∀ (L : LocalAddition E2 S2) (ψ : OpenPartialHomeomorph S2 E2),
        ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 →
        u' (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u' (Sum.inl (pt 2))) = 0 → P1kjAff L ψ →
        ∃ (Θ : twoSpheres.S → E2 →L[ℝ] E2) (R : E2 ≃L[ℝ] E2), P1kjCen L u' Θ (p1kjLin ψ R) ∧
          ∃ ε > 0, ∀ t r s, 0 < t → 0 < r → 0 < s → t ≤ ε → r ≤ ε → s ≤ ε →
            ∃ Ψ, P1kjChartT Q L u' Θ (p1kjLin ψ R) l' κ t r s Ψ := by
  obtain ⟨w₀, -, w₁, -, u', hu', f, hf⟩ := p1hi_norm_trip B.CT.hδ0 (B.CT.hδ 0).le dense_univ hl hl'
    hreg hm hmain hghost
  have hs' : ContMDiff 𝐈 𝐈 ∞ (fun z : S22 => u' z) := by
    have e : (fun z : S22 => u' z) = fun z => u (f.φ z) := funext hf
    rw [e]; exact hs.comp f.φ.contMDiff
  refine ⟨u', f, hf, fun L ψ hψ h0 ha => ?_⟩
  obtain ⟨D, -, -, -, -, -, y, -, he⟩ := p1kj_exists_DT B Q hl' hu'
  obtain ⟨Θ, R, hC⟩ := p1kj_exists_cen (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) (hs'.comp ContMDiff.inl) (hs'.comp ContMDiff.inr) hu'.2.1 D.A he hψ h0 ha
  exact ⟨Θ, R, hC, p1kjT_exists B Q hC u'.continuous hl' hu'⟩


/-- **The conditions are satisfied** by the map which is the identity on the main sphere and
constant on the ghost sphere, for both types. -/
theorem p1kj_fold_smooth (lab : Fin 3) {l κ : ℂ} (hl : P1TripLam l κ) :
    ContMDiff 𝐈 𝐈 ∞ p1NFold ∧ p1NFold (Sum.inl (pt 2)) = p1NFold (Sum.inr (pt 2)) ∧
    P1jcReg (p1NDom0 lab) 3 (B.CN.δ 0) p1NFold ∧
    (p1NDom0 lab).area omS2 p1NFold (Sum.inl (pt 0) : S22) = p1soA ∧
    (p1NDom0 lab).area omS2 p1NFold (Sum.inr (pt 0) : S22) = 0 ∧
    P1jcReg (p1TripDom0F l κ hl) 3 (B.CT.δ 0) p1NFold ∧
    (p1TripDom0F l κ hl).area omS2 p1NFold (Sum.inl (pt 0) : S22) = p1soA ∧
    (p1TripDom0F l κ hl).area omS2 p1NFold (Sum.inr (pt 0) : S22) = 0 := by
  have hs : ∀ x : S22, ContMDiffAt 𝐈 𝐈 1 p1NFold x := fun x =>
    (contMDiff_p1NFold.of_le (by exact_mod_cast le_top)) x
  have a1 : twoSpheres.area omS2 p1NFold (Sum.inl (pt 0)) = p1soA := p1hf_area_inl hs (pt 0)
  have a2 : twoSpheres.area omS2 p1NFold (Sum.inr (pt 0)) = 0 := by
    refine (p1hf_area_inr hs (pt 0)).trans ?_
    exact p1so_area_const _ fun _ _ => rfl
  have r1 := (p1hi_reg_fold (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (B.CN.hδ 0)).jcReg
  have r2 := (p1hi_reg_fold (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)
    (B.CT.hδ 0)).jcReg
  exact ⟨contMDiff_p1NFold, rfl, ⟨r1.1, r1.2, r1.3⟩, a1, a2, ⟨r2.1, r2.2, r2.3⟩, a1, a2⟩

end All

/-! ## 3. The enlarged family -/

/-- **The space `Z` of all stable maps with further charts.**  For every family `Ψ` of uniformizers
compatible with the charts of `Z` the family `p1hiFam ⊔ Ψ` gives the same topology on `Z`, has trivial groups, second countable parameter domains, countably many charts covering `Z`, sc-smooth
transitions, and closed graphs of the isomorphisms; every chart is an open embedding. -/
theorem p1kjZ_enlarge {κ' : Type} {Ψ : κ' → p1hmZCat.Uniformizer}
    (hΨ : ∀ j, P1kjSub (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) (Ψ j)) :
    p1hmTop (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ) = p1kcTop p1hiBase0 p1kcExt0 ∧
    (∀ a, Subsingleton (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ a).G) ∧
    (∀ a, SecondCountableTopology (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ a).O) ∧
    P1hmCount (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ) ∧
    P1hmLoc (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ) ∧
    P1hmClosed (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ) ∧
    ∀ a, @Topology.IsOpenEmbedding _ _ _ (p1kcTop p1hiBase0 p1kcExt0)
      (p1hmπ (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) Ψ) a) :=
  p1kj_enlarge (p1kc_loc p1kcNk0) hΨ (p1hi_hG _ _) (p1hi_hSC _ _) (p1hi_hct _ _)
    p1kcZ0_structure.1

/-- **The memoir's charts with one node**: the centre `u`, the local addition `L`, affine in the
chart `ψ` at the nodal value, the frame `Θ`, the marked points and the radii, for the types `N`
and `T`. -/
inductive P1kjIdx (B : P1hiBase) (Q : P1hiExt B) : Type
  | N (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
      (ψ : OpenPartialHomeomorph S2 E2) (hC : P1kjCen L u Θ ψ) (lab : Fin 3) (r s : ℝ)
      (h : ∃ Ψ, P1kjChartN Q L u Θ ψ lab r s Ψ)
  | T (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
      (ψ : OpenPartialHomeomorph S2 E2) (hC : P1kjCen L u Θ ψ) (l κ : ℂ) (t r s : ℝ)
      (h : ∃ Ψ, P1kjChartT Q L u Θ ψ l κ t r s Ψ)

/-- The family of these charts. -/
def p1kjFam {B : P1hiBase} {Q : P1hiExt B} : P1kjIdx B Q → p1hmZCat.Uniformizer
  | .N _ _ _ _ _ _ _ _ h => h.choose
  | .T _ _ _ _ _ _ _ _ _ _ h => h.choose

/-- **Every one of these charts is compatible with the family of `Z`.** -/
theorem p1kjFam_sub {B : P1hiBase} {Q : P1hiExt B} :
    ∀ j : P1kjIdx B Q, P1kjSub (p1hiFam (B := B) (Q := Q)) (p1kjFam j)
  | .N _ _ _ _ _ _ _ _ h => p1kjN_sub h.choose_spec
  | .T _ _ _ _ _ _ _ _ _ _ h => p1kjT_sub h.choose_spec

/-- **All the memoir's charts with one node added to the charts of `Z`**: the topology is the same,
all charts are sc-smoothly compatible, and each is an open embedding. -/
theorem p1kjZ_memoir :
    p1hmTop (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))
      (p1kjFam (B := p1hiBase0) (Q := p1kcExt0))) =
      p1kcTop p1hiBase0 p1kcExt0 ∧
    P1hmLoc (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))
      (p1kjFam (B := p1hiBase0) (Q := p1kcExt0))) ∧
    P1hmClosed (Sum.elim (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))
      (p1kjFam (B := p1hiBase0) (Q := p1kcExt0))) ∧
    ∀ j : P1kjIdx p1hiBase0 p1kcExt0, @Topology.IsOpenEmbedding _ _ _
      (p1kcTop p1hiBase0 p1kcExt0) (p1hmπ (p1kjFam (B := p1hiBase0) (Q := p1kcExt0)) j) := by
  obtain ⟨h1, -, -, -, h2, h3, h4⟩ := p1kjZ_enlarge p1kjFam_sub
  exact ⟨h1, h2, h3, fun j => h4 (Sum.inr j)⟩

end GWMemoir
