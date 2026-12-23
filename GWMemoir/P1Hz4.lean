import GWMemoir.P1Hz3
import GWMemoir.P1Ht10

/-!
# Realisations along the twisted maps on the chain, from a gluing of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), §2.4 (Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12
(p. 9), for the charts at the twisted centres on the chain `A – B – C`.

* `P1hzInj`: a form is injective at the points of a nonempty open set;
* `P1hzGl`: the inverse `B` of a gluing `H` is additive and carries such forms to such forms;
  **`p1hzA10`**, **`p1hzA01`**, **`p1hzA11`**: it holds for the three types;
* **`p1hz_Di_dbar`**: `dM⁻¹ ∂̄(A·u) = ∂̄u + z_A(·, u)` at the points where `u` is differentiable or
  `A` is constant;
* **`p1hzReal`**: the realisation with zeros (`P1htReal`) along `y ↦ M_{A_a(y)}(G(y))`, with the
  section `g + s_A`.  The realisation over `a = 0` is in `GWMemoir.P1Hz6`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist)

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Forms which are injective on an open set -/

/-- The form `h` is injective at the points of a nonempty open set. -/
def P1hzInj {m : ℕ} (X : NodalSurface m) (h : Form E2 X) : Prop :=
  ∃ U : Set X.S, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, ∀ v : E2, h z v = 0 → v = 0

section Inj

/-- The splitting `B` at one node. -/
lemma p1hz_inj_B {a : ℂ} (ha : a ∈ t4kΛ) (T : P1Bu1Tr E2 a) {g : Form E2 sphere3}
    (h : P1hzInj sphere3 g) : P1hzInj twoSpheres (T.B g) := by
  obtain ⟨U, hU, ⟨z₀, hz₀⟩, hg⟩ := h
  change Set S2 at U
  change S2 at z₀
  have hb : Continuous (zyB a : S2 → ℝ) := (t4kG_contMDiff _).continuous
  by_cases hB : ∃ z ∈ U, zyB a z ≠ 0
  · obtain ⟨z₁, h1, h2⟩ := hB
    refine ⟨Sum.inl '' (U ∩ {z | zyB a z ≠ 0}), Topology.IsOpenEmbedding.inl.isOpenMap _
      (IsOpen.inter hU (isOpen_ne_fun hb continuous_const)), ⟨_, z₁, ⟨h1, h2⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ v hv
    exact hg z hz.1 v (p1ht_B_inl_zero T hz.2 hv)
  · push Not at hB
    refine ⟨Sum.inr '' (t4kI a ⁻¹' U), Topology.IsOpenEmbedding.inr.isOpenMap _
      (IsOpen.preimage (t4kI a).continuous hU), ⟨_, t4kI a z₀, ?_, rfl⟩, ?_⟩
    · change t4kI a (t4kI a z₀) ∈ U
      rw [t4kI_invol ha]; exact hz₀
    rintro _ ⟨w, hw, rfl⟩ v hv
    by_contra hne
    exact p1ht_diffeo_inj (t4kI a) w hne (hg _ hw _ (p1ht_B_inr_zero T (hB _ hw) hv))

lemma p1hz_inj_pull (N : S2D) {g : Form E2 sphere3} (h : P1hzInj sphere3 g) :
    P1hzInj sphere3 (zwPull N g) := by
  obtain ⟨U, hU, ⟨z₀, hz₀⟩, hg⟩ := h
  change Set S2 at U
  change S2 at z₀
  refine ⟨(N ⁻¹' U : Set S2), IsOpen.preimage N.continuous hU, ⟨N.symm z₀, ?_⟩,
    fun (w : S2) hw v hv => ?_⟩
  · change N (N.symm z₀) ∈ U
    rw [N.apply_symm_apply]; exact hz₀
  · by_contra hne
    exact p1ht_diffeo_inj N w hne (hg _ hw _ hv)

lemma p1hz_inj_two {h : Form E2 twoSpheres} (H : P1hzInj twoSpheres h) :
    P1hzInj sphere3 (p1byL h) ∨ P1hzInj sphere3 (p1byR h) := by
  obtain ⟨U, hU, ⟨z₀, hz₀⟩, hg⟩ := H
  change Set (S2 ⊕ S2) at U
  change S2 ⊕ S2 at z₀
  rcases z₀ with z | z
  · exact Or.inl ⟨(Sum.inl ⁻¹' U : Set S2), IsOpen.preimage continuous_inl hU, ⟨z, hz₀⟩,
      fun w hw v hv => hg _ hw v hv⟩
  · exact Or.inr ⟨(Sum.inr ⁻¹' U : Set S2), IsOpen.preimage continuous_inr hU, ⟨z, hz₀⟩,
      fun w hw v hv => hg _ hw v hv⟩

lemma p1hz_inj_cmp {F : Form E2 chain3.X} (v : Fin (chain3.k + 1))
    (H : P1hzInj sphere3 (p1byCmp v F)) : P1hzInj chain3.X F := by
  obtain ⟨U, hU, ⟨z₀, hz₀⟩, hg⟩ := H
  refine ⟨NTSph.comp chain3.k v '' U, (NTSph.isOpenEmbedding_comp chain3.k v).isOpenMap _ hU,
    ⟨_, z₀, hz₀, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ w hw
  exact hg z hz w hw

lemma p1hz_inj_Lic {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
    (v : Fin (chain3.k + 1)) {ξ : Form E2 sphere3} (H : P1hzInj sphere3 ξ) :
    P1hzInj sphere3 (p1byLic η v ξ) := by
  obtain ⟨U, hU, hne, hg⟩ := H
  refine ⟨U, hU, hne, fun z hz w hw => hg z hz w ?_⟩
  have e := congrArg (fun T : E2 →L[ℝ] E2 => T (ξ z w)) (p1byLg_Li hη (NTSph.comp chain3.k v z))
  exact e.symm.trans ((congrArg (p1byLg η (NTSph.comp chain3.k v z)) hw).trans (map_zero _))

/-- A nonzero anti-linear form with closed zero set is injective on a nonempty open set. -/
lemma p1hz_inj_of_ne {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {ζ : Form E2 X}
    (ha : ∀ y, ζ y ∈ X.antiLinearForms jStd (u y) y) (hc : IsClosed {y | ζ y = 0}) (h : ζ ≠ 0) :
    P1hzInj X ζ := by
  refine ⟨{y | ζ y = 0}ᶜ, hc.isOpen_compl, ?_, fun y hy v hv => ?_⟩
  · by_contra hE
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hE
    exact h (funext fun y => (eq_univ_iff_forall.1 hE) y)
  · by_contra hne
    exact hy (nodeFib_form_eq_zero jStd (ha y) hne hv)

end Inj

/-! ## 2. The gluings of the three types -/

/-- `B` is additive and preserves injectivity on open sets. -/
structure P1hzGl {C : NTChart chain3 ntCentre3} {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m}
    {G : X.S → S2} {s : (ntFib C) 0} (Q : P1byGl C a X G s) : Prop where
  add : ∀ g h, Q.B (g + h) = Q.B g + Q.B h
  inj : ∀ h, P1hzInj X h → P1hzInj chain3.X (Q.B h)

section Types

lemma p1hz_B_add {a : ℂ} (T : P1Bu1Tr E2 a) (g h : Form E2 sphere3) : T.B (g + h) = T.B g + T.B h :=
  funext fun x => p1ht_B_add T g h x

lemma p1hz_pull_add (N : S2D) (g h : Form E2 sphere3) :
    zwPull N (g + h) = zwPull N g + zwPull N h := funext fun _ => rfl

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
  (ha₂ : a₂ ∈ t4kΛ)

lemma p1hz_Lic_add (v : Fin (chain3.k + 1)) (g h : Form E2 sphere3) :
    p1byLic η v (g + h) = p1byLic η v g + p1byLic η v h :=
  funext fun _ => ContinuousLinearMap.comp_add _ _ _

lemma p1hz_B10_add (g h : Form E2 twoSpheres) :
    p1byB10 hη ha₁ (g + h) = p1byB10 hη ha₁ g + p1byB10 hη ha₁ h := by
  have e1 : (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL (g + h))) =
      (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL g)) +
        (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL h)) := by
    rw [← p1hz_B_add, ← p1hz_pull_add]; rfl
  have e2 : p1byLic η 2 (p1byR (g + h)) = p1byLic η 2 (p1byR g) + p1byLic η 2 (p1byR h) :=
    p1hz_Lic_add 2 _ _
  rw [p1byB10, e1, e2]
  exact p1by_ext3 rfl rfl rfl

lemma p1hz_B01_add (g h : Form E2 twoSpheres) :
    p1byB01 hη ha₂ (g + h) = p1byB01 hη ha₂ g + p1byB01 hη ha₂ h := by
  have e1 : (p1byT1 hη ha₂).B (p1byRot (p1byR (g + h))) =
      (p1byT1 hη ha₂).B (p1byRot (p1byR g)) + (p1byT1 hη ha₂).B (p1byRot (p1byR h)) := by
    rw [← p1hz_B_add]; exact congrArg _ (p1hz_pull_add gwIso_R _ _)
  have e2 : p1byLic η 0 (p1byL (g + h)) = p1byLic η 0 (p1byL g) + p1byLic η 0 (p1byL h) :=
    p1hz_Lic_add 0 _ _
  rw [p1byB01, e1, e2]
  refine p1by_ext3 rfl ?_ rfl
  exact p1hz_pull_add gwIso_R (p1byL ((p1byT1 hη ha₂).B (p1byRot (p1byR g))))
    (p1byL ((p1byT1 hη ha₂).B (p1byRot (p1byR h))))

lemma p1hz_Z11_add (c d : Form E2 twoSpheres) :
    p1byZ11 hη ha₁ (c + d) = p1byZ11 hη ha₁ c + p1byZ11 hη ha₁ d := by
  have e1 : (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL (c + d))) =
      (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL c)) +
        (p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm (p1byL d)) := by
    rw [← p1hz_B_add, ← p1hz_pull_add]; rfl
  rw [p1byZ11, e1]
  exact p1by_ext3 rfl rfl rfl

lemma p1hz_B11_add (g h : Form E2 sphere3) :
    p1byB11 hη ha₁ ha₂ (g + h) = p1byB11 hη ha₁ ha₂ g + p1byB11 hη ha₁ ha₂ h := by
  rw [p1byB11, p1hz_B_add, p1hz_Z11_add]; rfl

/-- The components on `A` and `B` of the forms given by `B₀`. -/
lemma p1hz_inj_S0 {ξ : Form E2 sphere3} {γ : Form E2 sphere3} (H : P1hzInj sphere3 ξ) :
    P1hzInj chain3.X (p1byMk (p1byL ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm ξ)))
      (p1byR ((p1byT0 hη ha₁).B (zwPull (p1byS2 a₁).symm ξ))) γ) := by
  rcases p1hz_inj_two (p1hz_inj_B ha₁ (p1byT0 hη ha₁) (p1hz_inj_pull (p1byS2 a₁).symm H)) with h | h
  · exact p1hz_inj_cmp 0 h
  · exact p1hz_inj_cmp 1 h

lemma p1hz_B10_inj {h : Form E2 twoSpheres} (H : P1hzInj twoSpheres h) :
    P1hzInj chain3.X (p1byB10 hη ha₁ h) := by
  rcases p1hz_inj_two H with h' | h'
  · exact p1hz_inj_S0 hη ha₁ h'
  · exact p1hz_inj_cmp 2 (p1hz_inj_Lic hη 2 h')

lemma p1hz_B01_inj {h : Form E2 twoSpheres} (H : P1hzInj twoSpheres h) :
    P1hzInj chain3.X (p1byB01 hη ha₂ h) := by
  rcases p1hz_inj_two H with h' | h'
  · exact p1hz_inj_cmp 0 (p1hz_inj_Lic hη 0 h')
  · rcases p1hz_inj_two (p1hz_inj_B ha₂ (p1byT1 hη ha₂) (p1hz_inj_pull gwIso_R h')) with h2 | h2
    · exact p1hz_inj_cmp 1 (p1hz_inj_pull gwIso_R h2)
    · exact p1hz_inj_cmp 2 h2

lemma p1hz_B11_inj {h : Form E2 sphere3} (H : P1hzInj sphere3 h) :
    P1hzInj chain3.X (p1byB11 hη ha₁ ha₂ h) := by
  rcases p1hz_inj_two (p1hz_inj_B ha₂ (p1byT2 ha₁ ha₂ η) H) with h' | h'
  · exact p1hz_inj_S0 hη ha₁ h'
  · exact p1hz_inj_cmp 2 h'

end Types

section Gl

variable {C : NTChart chain3 ntCentre3} {hcap : NTNodeDiscs ntCentre3}
  {p : (parDom (Fin chain3.k → ℂ) (ntEuSc C)) 0} (hL : C.L = p1NLoc)
  (hs0 : ∀ o, C.A.s0 o = 1) (hb : NTCapBall C (ntPtdRad C hcap))
  (hp : p ∈ ppDom (Fin chain3.k → ℂ) (ntEuSc C) (ntA0 C) {x | ‖x‖ < ntPtdRad C hcap})
  (hpa : ‖p.1‖ < ntSpA1 C) (hO : ntProj C isCutoff_stdCutoff p.1 p.2 = p.2)
  (H : NTZeroHypO C hcap p.2) (hh : ∀ j, ‖p.1 j‖ < 1 / 2)
  (Hc : P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C p.2)))

theorem p1hzA10 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG = 0) :
    P1hzGl (p1byA10 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun g h => p1hz_B10_add _ _ g h, fun _ hh => p1hz_B10_inj _ _ hh⟩

theorem p1hzA01 (h1 : p.1 p1ccrMG = 0) (h2 : p.1 p1ccrGG ≠ 0) :
    P1hzGl (p1byA01 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun g h => p1hz_B01_add _ _ g h, fun _ hh => p1hz_B01_inj _ _ hh⟩

theorem p1hzA11 (h1 : p.1 p1ccrMG ≠ 0) (h2 : p.1 p1ccrGG ≠ 0) :
    P1hzGl (p1byA11 hL hs0 hb hp hpa hO H hh Hc h1 h2) :=
  ⟨fun g h => p1hz_B11_add _ _ _ g h, fun _ hh => p1hz_B11_inj _ _ _ hh⟩

end Gl

/-! ## 3. `∂̄` of the twisted maps -/

section Dbar

variable {m : ℕ} {X : NodalSurface m} {c : X.S → p1Conf3} {u : X.S → S2}

/-- Where `A` is constant `dM⁻¹ ∂̄(A·u) = ∂̄u`, without differentiability of `u`. -/
lemma p1hz_Di_const {y : X.S} {c₀ : p1Conf3} (h : ∀ᶠ b in 𝓝 y, c b = c₀) :
    (p1htDi c u y).comp (X.dbar jStd (fun b => p1Mob (c b) (u b)) y) =
      X.dbar jStd u y + p1htZ X c y (u y) := by
  have e1 : (fun b => p1Mob (c b) (u b)) =ᶠ[𝓝 y] (p1MobAut c₀).φ ∘ u := by
    filter_upwards [h] with b hb
    rw [hb]; rfl
  have e2 : X.dbar jStd (fun b => p1Mob (c b) (u b)) y = X.dbar jStd ((p1MobAut c₀).φ ∘ u) y := by
    have hv : p1Mob (c y) (u y) = ((p1MobAut c₀).φ ∘ u) y := e1.self_of_nhds
    have hT : X.Tu (fun b => p1Mob (c b) (u b)) y = X.Tu ((p1MobAut c₀).φ ∘ u) y :=
      Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) e1
    unfold NodalSurface.dbar
    rw [hT]
    exact congrArg (fun q : S2 => (1 / 2 : ℝ) • (X.Tu ((p1MobAut c₀).φ ∘ u) y +
      (jStd.J q).comp ((X.Tu ((p1MobAut c₀).φ ∘ u) y).comp (X.j.J y)))) hv
  rw [e2, p1bz10_dbar_aut X (p1MobAut c₀) u y, p1htZ_of_const h, add_zero]
  have e3 : p1htDi c u y = p1htDi (fun _ => c₀) u y := by
    rw [p1htDi, h.self_of_nhds]; rfl
  rw [e3]
  exact ContinuousLinearMap.ext fun v => p1htDi_d (fun _ => c₀) u y _

/-- **`dM⁻¹ ∂̄(A·u) = ∂̄u + z_A(·, u)`** for a map differentiable off the nodal points. -/
theorem p1hz_Di_dbar (A : P1hdTw X) (hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u
    y) :
    (fun y => (p1htDi A.c u y).comp (X.dbar jStd (fun b => p1Mob (A.c b) (u b)) y)) =
      X.dbar jStd u + fun y => p1htZ X A.c y (u y) := by
  funext y
  by_cases hy : y ∈ X.nodalPts
  · obtain ⟨p, hp, hyp⟩ := hy
    obtain ⟨c₀, h⟩ := A.const p hp
    exact p1hz_Di_const (h y hyp)
  · exact p1ht_Di_dbar (A.smooth y) (hu y hy)

end Dbar

/-! ## 4. The realisation along the twisted map -/

section Real

variable {C : NTChart chain3 ntCentre3} {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m}
  {G : X.S → S2} (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2)
  {L : Type 1} [Zero L] {g₀ g : L} {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
  (hr0 : rd 0 = 0) (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v)
  (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)) (Q : P1byGl C a X G (rd g₀)) (E : P1hzGl Q)
  {A : P1hdTw chain3.X} {s₁ : ℝ} (hA : P1hhFlat A (p1hfRho s₁))
  (hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2) {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
  (hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
  (B : P1hdTw X) (hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y)
  (hZ : Q.H (p1hzS A η) = fun y => p1htZ X B.c y (G y))
  (hg : rd g = rd g₀ + p1hzOp A C h1 x)

lemma p1hz_Di_id {m : ℕ} {X : NodalSurface m} (G : X.S → S2) (ζ : Form E2 X) :
    p1byDi p1bxId G ζ = ζ := by
  refine funext fun y => ContinuousLinearMap.ext fun v => ?_
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) _ : E2 →L[ℝ] E2) (ζ y v) = ζ y v
  rw [mfderiv_id]; rfl

include E in
lemma p1hz_B_zero : Q.B 0 = 0 := by
  have h := E.add 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

include E hA hR hx hu hZ hs hh hg in
/-- The blocks of `∂̄` of the twisted map. -/
lemma p1hz_sec_rep : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (Q.B fun y => (p1htDi B.c G y).comp (X.dbar jStd (fun b => p1Mob (B.c b) (G b)) y))
      (rd g).1 := by
  have h2 := Q.sec.add (p1hz_BZ_rep h1 hA hs hh hR Q hx)
  rw [p1hz_Di_dbar B hu, E.add, ← hZ, hg]
  exact h2

/-- **The realisation with zeros along the twisted map**, for the section `g + s_A`. -/
def p1hzReal : P1htReal L g J X fun y => p1Mob (B.c y) (G y) where
  toP1Bz10At := p1htActAt B.c
    (show P1Bz10At L g₀ J X G from p1byGlu (J := J) h1 hs hh rd hinj hfix hrJ Q p1bxId) (by
      refine ⟨fun y => ContinuousLinearMap.ext
        ((NodalSurface.mem_antiLinearForms ..).1 (p1htDi_dbar_anti B.c G y)), ?_⟩
      rw [p1hz_Di_id]
      exact p1hz_sec_rep h1 hs hh rd Q E hA hR hx B hu hZ hg)
  zero := by
    have e : (fun y => (p1htDi B.c G y).comp ((0 : Form E2 X) y)) = (0 : Form E2 X) :=
      funext fun y => p1ht_comp_zero _
    refine ⟨fun y => ?_, ?_⟩
    · rw [e]
      exact (ContinuousLinearMap.comp_zero _).trans
        ((congrArg Neg.neg (ContinuousLinearMap.zero_comp _)).trans neg_zero).symm
    · rw [e, p1hz_Di_id, p1hz_B_zero rd Q E, hr0]
      exact p1ht_rep_zero C
  van h hc := by
    have h2 := h.2
    rw [p1hz_Di_id, hr0] at h2
    by_contra hne
    set ζ : Form E2 X := fun y =>
      (p1htDi B.c G y).comp (X.dbar jStd (fun b => p1Mob (B.c b) (G b)) y) with hζ
    have hz : ∀ y, ζ y = 0 ↔ X.dbar jStd (fun b => p1Mob (B.c b) (G b)) y = 0 := by
      intro y
      constructor
      · intro h0
        refine ContinuousLinearMap.ext fun v => ?_
        have h3 := congrArg (fun K : E2 →L[ℝ] E2 => K v) h0
        exact (p1ht_d_Di B.c G y _).symm.trans ((congrArg _ h3).trans (map_zero _))
      · intro h0
        rw [hζ]
        change (p1htDi B.c G y).comp _ = 0
        rw [h0]; exact p1ht_comp_zero _
    have hi : P1hzInj X ζ := p1hz_inj_of_ne (u := G) (fun y => p1htDi_dbar_anti B.c G y)
      (by rw [show {y | ζ y = 0} = _ from Set.ext hz]; exact hc)
      fun h0 => hne (funext fun y => (hz y).1 (congrFun h0 y))
    obtain ⟨U, hU, hUn, hV⟩ := E.inj _ hi
    obtain ⟨y, hy, v, hv, h0⟩ := p1ht_dense_zero (T := chain3) (C := C) h2 hU hUn
    exact hv (hV y hy v h0)

end Real

end GWMemoir
