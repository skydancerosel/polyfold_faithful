import GWMemoir.P1Ky2
import GWMemoir.P1BunWa9

/-!
# The relation between forms along two maps at one point, and one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

* `P1kyPt`: the relation between a form `Q` along the first map and a form `Ω` along the second map at
  one point: there is `Ξ`, related to `Q` as in `GWMemoir.P1kwTwAt`, with `dM_c Ω = Γ Ξ`;
  `P1kyPt.add`, `P1kyPt.smul`: it is linear; `p1ky_pt_far`: far from the node it does not involve
  the node; `P1kyPt.rot`: the rotation which exchanges the two nodal points of `B`;
* `P1kyRad`, `p1ky_maps1`: the condition at `y₀` for the families at one node;
* **`p1ky_node`**: the families of `GWMemoir.p1kw_maps`, stated for the glued forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The condition on the section at one node**: the readings at the node are small near `y₀`, and
the base data of the block transfer hold near `y₀` for small `a`.  It is a condition at the point
`y₀`, not on its norm: the section at the second node of a chain contains the fixed section
`GWMemoir.p1ccCol`. -/
def P1kyRad (C : NTChart sphTree2 ntCentre2)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hD : P1NDense hA C.δ C.h0 C.hmono) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) : Prop :=
  (∀ᶠ y in 𝓝 y₀, P1bxSmN C.δ C.h0 C.hmono hA hD y) ∧
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ), DiscsInCharts As ∧ 0 < rb ∧
      P1bwtRad hA C.δ C.h0 C.hmono hD As y₀ rb

/-! ## 1. One point -/

namespace P1kwTwAt

variable {S : ℝ} {N : E2 → E2 →L[ℝ] E2} {c : p1Conf3} {z q : S2} {Q Q' Ξ Ξ' : E2 →L[ℝ] E2}

lemma add (h : P1kwTwAt S N c z q Q Ξ) (h' : P1kwTwAt S N c z q Q' Ξ') :
    P1kwTwAt S N c z q (Q + Q') (Ξ + Ξ') where
  antiQ := Submodule.add_mem _ h.antiQ h'.antiQ
  anti := Submodule.add_mem _ h.anti h'.anti
  far k := by rw [h.far k, h'.far k]; exact (ContinuousLinearMap.comp_add _ _ _).symm
  rd p hp hS := by
    change Ξ (zyDS p) + Ξ' (zyDS p) = _
    rw [h.rd p hp hS, h'.rd p hp hS, ← map_add, ← map_add, ← map_add, ← map_add]
    rfl

lemma smul (r : ℝ) (h : P1kwTwAt S N c z q Q Ξ) : P1kwTwAt S N c z q (r • Q) (r • Ξ) where
  antiQ := Submodule.smul_mem _ _ h.antiQ
  anti := Submodule.smul_mem _ _ h.anti
  far k := by rw [h.far k]; exact (ContinuousLinearMap.comp_smul _ _ _).symm
  rd p hp hS := by
    change r • Ξ (zyDS p) = _
    rw [h.rd p hp hS, ← map_smul, ← map_smul, ← map_smul, ← map_smul]
    rfl

lemma zero : P1kwTwAt S N c z q 0 0 where
  antiQ := Submodule.zero_mem _
  anti := Submodule.zero_mem _
  far _ := (ContinuousLinearMap.comp_zero _).symm
  rd p _ _ := by
    change (0 : E2) = (p1MobAut c).d q (p1bxFr q (p1kwAr N _ (φp q) (p1bxTo q 0)))
    rw [map_zero, map_zero, map_zero, map_zero]

end P1kwTwAt

/-- **The relation at one point**: `Ξ` is related to `Q` and `dM_c Ω = Γ(M_c p₁, M_c p₂) Ξ`. -/
def P1kyPt (X : P1kwG) (S : ℝ) (N : E2 → E2 →L[ℝ] E2) (c : p1Conf3) (z p₁ p₂ : S2)
    (Q Ω : E2 →L[ℝ] E2) : Prop :=
  ∃ Ξ : E2 →L[ℝ] E2, P1kwTwAt S N c z p₁ Q Ξ ∧
    ((p1MobAut c).d p₂).comp Ω = (X.G (p1Mob c p₁) (p1Mob c p₂)).comp Ξ

section Pt

variable {X : P1kwG} {S S' : ℝ} {N N' : E2 → E2 →L[ℝ] E2} {c : p1Conf3} {z p₁ p₂ : S2}
  {Q Q' Ω Ω' : E2 →L[ℝ] E2}

lemma P1kyPt.add (h : P1kyPt X S N c z p₁ p₂ Q Ω) (h' : P1kyPt X S N c z p₁ p₂ Q' Ω') :
    P1kyPt X S N c z p₁ p₂ (Q + Q') (Ω + Ω') := by
  obtain ⟨Ξ, a1, a2⟩ := h
  obtain ⟨Ξ', b1, b2⟩ := h'
  refine ⟨Ξ + Ξ', a1.add b1, ?_⟩
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, a2, b2]

lemma P1kyPt.smul (r : ℝ) (h : P1kyPt X S N c z p₁ p₂ Q Ω) :
    P1kyPt X S N c z p₁ p₂ (r • Q) (r • Ω) := by
  obtain ⟨Ξ, a1, a2⟩ := h
  refine ⟨r • Ξ, a1.smul r, ?_⟩
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, a2]

lemma P1kyPt.zero : P1kyPt X S N c z p₁ p₂ 0 0 :=
  ⟨0, P1kwTwAt.zero, by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]⟩

lemma p1ky_low (hS : 1 ≤ S) (hz : p1nsHt z ≤ 999 / 1000) : p1bxTh S z ≠ 1 := by
  rw [p1bxTh_zero (hz.trans (p1ky_Hs hS).le)]; exact zero_ne_one

/-- **Far from the node** the relation is `dM_c Ω = Γ dM_c Q`. -/
lemma p1ky_pt_far (hS : 1 ≤ S) (hz : p1nsHt z ≤ 999 / 1000) :
    P1kyPt X S N c z p₁ p₂ Q Ω ↔ Q ∈ sphere3.antiLinearForms jStd p₁ z ∧
      ((p1MobAut c).d p₂).comp Ω =
        (X.G (p1Mob c p₁) (p1Mob c p₂)).comp (((p1MobAut c).d p₁).comp Q) := by
  constructor
  · rintro ⟨Ξ, a1, a2⟩
    exact ⟨a1.antiQ, by rw [a2, a1.far (Or.inl (p1ky_low hS hz))]⟩
  · rintro ⟨a1, a2⟩
    obtain ⟨Ξ, b⟩ := P1kwTwAt.exists_xi (N := N) (c := c) hS a1 fun h =>
      absurd h (not_lt.2 (hz.trans (p1ky_Hs hS).le))
    exact ⟨Ξ, b, by rw [a2, b.far (Or.inl (p1ky_low hS hz))]⟩

/-- `Q = 0` gives `Ω = 0`. -/
lemma P1kyPt.right_zero (hS : 1 ≤ S) (h : P1kyPt X S N c z p₁ p₂ 0 Ω) : Ω = 0 := by
  obtain ⟨Ξ, a1, a2⟩ := h
  rw [a1.xi_uniq hS P1kwTwAt.zero, ContinuousLinearMap.comp_zero] at a2
  exact ContinuousLinearMap.ext fun v => p1kw_d_inj c p₂
    ((congrArg (fun T : E2 →L[ℝ] E2 => T v) a2).trans (map_zero _).symm)

/-- `Ω` is determined by `Q`. -/
lemma P1kyPt.right_uniq (hS : 1 ≤ S) (h : P1kyPt X S N c z p₁ p₂ Q Ω)
    (h' : P1kyPt X S N c z p₁ p₂ Q Ω') : Ω = Ω' := by
  have k := h.add (h'.smul (-1))
  have e : Q + (-1 : ℝ) • Q = 0 := by rw [neg_one_smul, add_neg_cancel]
  rw [e] at k
  have k2 := k.right_zero hS
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at k2
  exact k2

/-- `Ω = 0` gives `Q = 0`. -/
lemma P1kyPt.left_zero (hS : 1 ≤ S) (hD : (p1Mob c p₁, p1Mob c p₂) ∈ X.D)
    (hq : p1nnHs S < p1nsHt z → p₁ ∈ (φp).source ∧ IsUnit (p1kwAr N (p1bxTh (S + 1) z) (φp p₁)))
    (h : P1kyPt X S N c z p₁ p₂ Q 0) : Q = 0 := by
  obtain ⟨Ξ, h1, h2⟩ := h
  rw [ContinuousLinearMap.comp_zero] at h2
  have e : Ξ = 0 := by
    have k := congrArg (fun T : E2 →L[ℝ] E2 =>
      (Ring.inverse (X.G (p1Mob c p₁) (p1Mob c p₂)) : E2 →L[ℝ] E2).comp T) h2
    rw [ContinuousLinearMap.comp_zero, ← ContinuousLinearMap.comp_assoc] at k
    exact ((congrArg (fun T : E2 →L[ℝ] E2 => T.comp Ξ)
      (Ring.inverse_mul_cancel _ (X.D_unit hD))).trans (ContinuousLinearMap.id_comp _)).symm.trans
        k.symm
  rw [e] at h1
  exact h1.Q_uniq hS P1kwTwAt.zero hq

/-- The rotation exchanging the two nodal points preserves anti-linear forms. -/
lemma p1ky_rot_anti {ξ : Form E2 sphere3} {p : S2}
    (h : ξ (gwIso_R z) ∈ sphere3.antiLinearForms jStd p (gwIso_R z)) :
    p1byRot ξ z ∈ sphere3.antiLinearForms jStd p z :=
  p1kw_anti_iff.2 fun v => (p1kw_anti_iff.1 h _).trans
    (congrArg (fun x : E2 => -(ξ (gwIso_R z) x))
      (congrArg (fun T : E2 →L[ℝ] E2 => T v) (gwIso_R_holo z)).symm)

/-- **The relation far from both nodal points of `B`, read from the two sides.** -/
lemma P1kyPt.rot (hS : 1 ≤ S) (hS' : 1 ≤ S') {ξ ζ : Form E2 sphere3}
    (h1 : p1nsHt z ≤ 999 / 1000) (h2 : p1nsHt (gwIso_R z) ≤ 999 / 1000)
    (h : P1kyPt X S N c (gwIso_R z) p₁ p₂ (ξ (gwIso_R z)) (ζ (gwIso_R z))) :
    P1kyPt X S' N' c z p₁ p₂ (p1byRot ξ z) (p1byRot ζ z) := by
  obtain ⟨k1, k2⟩ := (p1ky_pt_far hS h2).1 h
  refine (p1ky_pt_far hS' h1).2 ⟨p1ky_rot_anti k1, ?_⟩
  rw [p1byRot_apply, p1byRot_apply]
  have key : ∀ (A B D Q Ω L : E2 →L[ℝ] E2), A.comp Ω = B.comp (D.comp Q) →
      A.comp (Ω.comp L) = B.comp (D.comp (Q.comp L)) := fun A B D Q Ω L h =>
    (ContinuousLinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (fun T : E2 →L[ℝ] E2 => T.comp L) h).trans rfl)
  exact key _ _ _ _ _ _ k2

end Pt

/-! ## 2. One node -/

section Node

variable {C : NTChart sphTree2 ntCentre2} (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {X : P1kwG} {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2}
  {y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {S ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt C hA hD X T ψ y₀ S ε f f')
  (hy₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) : twoSpheres.S → S2))
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable (C hA hD X T ψ y₀ S) in
/-- **The relation on the two spheres**: `Q^±` along `⊕_a W_{x₁}` and `Ω^±` along `⊕_a W_{x₂}`. -/
structure P1kyNd (a : ℂ) (x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0)
    (QP QM ΩP ΩM : Form E2 sphere3) : Prop where
  P : ∀ z ∈ p1bxWp a, P1kyPt X S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inl z)) z
    (p1bucPm a (p1bxPre (ηA x₁)) z) (p1bucPm a (p1bxPre (ηA x₂)) z) (QP z) (ΩP z)
  M : ∀ w ∈ p1bxWm a, P1kyPt X S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inr w)) w
    (p1bucMm a (p1bxPre (ηA x₁)) w) (p1bucMm a (p1bxPre (ηA x₂)) w) (QM w) (ΩM w)

include hC1 hG hs1 H hy₀ in
/-- **The fibre maps between the memoir's bundle and the bundle over `W` near a nodal centre**, in
both directions, as `GWMemoir.p1kw_maps`, under the condition `P1kyRad` at `y₀`. -/
theorem p1ky_maps1 (hR : P1kyRad C hA hD y₀) {G : Set SS} (hGo : IsOpen G) {s₀ : SS}
    (hs₀ : s₀ ∈ G) {b : SS → ℂ} (hb : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G b)
    (h0 : b s₀ = 0) {x₁ x₂ : SS → (EA) 0} (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂) (e₁ : x₁ s₀ = y₀) (e₂ : x₂ s₀ = y₀) :
    ∃ (G' : Set SS) (U U' : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U' ∧
      ∀ q ∈ G', P1kwCx C hA hD T ψ y₀ (b q) (x₁ q) →
        P1kwGp C hA hD X T ψ y₀ S ε (b q) (x₁ q) (x₂ q) ∧ ‖b q‖ < ntSpA1 C ∧
        (∀ (w : (ntFib C) 0) (ΩP ΩM : Form E2 sphere3),
          P1kwMem C hA hD X T ψ y₀ S (b q) (x₁ q) (x₂ q) w ΩP ΩM →
          (b q ≠ 0 → ΩM = zwPull (t4kI (b q)) ΩP) →
          ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) (U q w).1 ∧
            p1bxWP (b q) (ηA (x₂ q)) F' = ΩP ∧ p1bxWM (b q) (ηA (x₂ q)) F' = ΩM) ∧
        ∀ (w : (ntFib C) 0) (F' : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3),
          IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) →
          repC (F' : Form E2 sphTree2.X) w.1 → p1bxWP (b q) (ηA (x₂ q)) F' = ΩP →
          p1bxWM (b q) (ηA (x₂ q)) F' = ΩM → (b q ≠ 0 → ΩM = zwPull (t4kI (b q)) ΩP) →
          (∀ z ∈ p1bxWp (b q), ΩP z ∈
            sphere3.antiLinearForms jStd (p1bucPm (b q) (p1bxPre (ηA (x₂ q))) z) z) →
          (∀ z ∈ p1bxWm (b q), ΩM z ∈
            sphere3.antiLinearForms jStd (p1bucMm (b q) (p1bxPre (ηA (x₂ q))) z) z) →
          P1kwMem C hA hD X T ψ y₀ S (b q) (x₁ q) (x₂ q) (p1b3Rho C (fun _ => b q) 0 (U' q w))
            ΩP ΩM := by
  obtain ⟨hsm, As, rb, hAs, hrb, hrad⟩ := hR
  have c₁ : Tendsto x₁ (𝓝 s₀) (𝓝 y₀) := by
    have h : ContinuousAt x₁ s₀ :=
      (hx₁.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hs₀)
    have := h.tendsto
    rwa [e₁] at this
  have c₂ : Tendsto x₂ (𝓝 s₀) (𝓝 y₀) := by
    have h : ContinuousAt x₂ s₀ :=
      (hx₂.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hs₀)
    have := h.tendsto
    rwa [e₂] at this
  have cb : Tendsto b (𝓝 s₀) (𝓝 (0 : ℂ)) := by
    have h : ContinuousAt b s₀ :=
      (hb.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hs₀)
    have := h.tendsto
    rwa [h0] at this
  -- the kernels
  have hz₁ : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (p1kwZP C hA hD y₀) :=
    (hy₀.comp ContMDiff.inl).comp contMDiff_fst
  have hz₂ : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (p1kwZM C hA hD y₀) :=
    (hy₀.comp ContMDiff.inr).comp contMDiff_fst
  have hsn : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (Prod.snd : S2 × S2 → S2) := contMDiff_snd
  have K₁ := p1kwKd_of X.fw (p1hf_smooth_inl T) hz₁ hsn
  have K₂ := p1kwKd_of X.fw (p1hf_smooth_inr T) hz₂ hsn
  have L₁ := p1kwKd_of X.inv (p1hf_smooth_inl T) hsn hz₁
  have L₂ := p1kwKd_of X.inv (p1hf_smooth_inr T) hsn hz₂
  have r₁ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₁ s₀) rb := by rw [e₁]; exact hrad
  have r₂ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₂ s₀) rb := by rw [e₂]; exact hrad
  obtain ⟨G₁, U, g1, g2, g3, g4, g5⟩ := p1kw_change C hC1 hAs hA hD hG hs1 H.smooth H.two H.disc hGo
    hs₀ hb h0 hx₁ hx₂ hx₂ (c₁.eventually hsm) (c₂.eventually hsm) hrb r₁ r₂ r₂ K₁ K₂
    (fun z _ => ⟨by rw [e₂]; exact X.D_diag _, rfl⟩) (fun z _ => ⟨by rw [e₂]; exact X.D_diag _, rfl⟩)
  obtain ⟨G₂, U', k1, k2, k3, k4, k5⟩ := p1kw_change C hC1 hAs hA hD hG hs1 H.smooth' H.two H.disc
    hGo hs₀ hb h0 hx₂ hx₁ hx₂ (c₂.eventually hsm) (c₁.eventually hsm) hrb r₂ r₁ r₂ L₁ L₂
    (fun z _ => ⟨by rw [e₂]; exact X.D_diag _, by rw [e₁]; rfl⟩)
    (fun z _ => ⟨by rw [e₂]; exact X.D_diag _, by rw [e₁]; rfl⟩)
  obtain ⟨ρ, hρ, N₀, hN₀, hgp⟩ := p1kw_gp hs1 hy₀ H hG
  have hm : 0 < min ρ (ntSpA1 C) := lt_min hρ (ntSpA1_pos C)
  obtain ⟨G₃, l1, l2, l3⟩ := _root_.mem_nhds_iff.1 (((c₁.eventually (hsm.and hN₀)).and
    (c₂.eventually (hsm.and hN₀))).and (cb.norm.eventually (gt_mem_nhds
      (show ‖(0 : ℂ)‖ < min ρ (ntSpA1 C) by rw [norm_zero]; exact hm))))
  have hOo : IsOpen (G₁ ∩ G₂ ∩ G₃) := (g1.inter k1).inter l2
  refine ⟨G₁ ∩ G₂ ∩ G₃, U, U', hOo, ⟨⟨g2, k2⟩, l3⟩, fun q hq => g3 hq.1.1,
    g4.mono hOo fun q hq => hq.1.1, k4.mono hOo fun q hq => hq.1.2, fun q hq hcx => ?_⟩
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, m5⟩ := l1 hq.2
  have Gp := hgp _ m2 m1 _ m4 m3 (b q) (m5.trans_le (min_le_left _ _)) hcx
  have hlt : ‖b q‖ < ntSpA1 C := m5.trans_le (min_le_right _ _)
  refine ⟨Gp, hlt, fun w ΩP ΩM hw hc => ?_, fun w F' ΩP ΩM ha hr hP hM hc aP aM => ?_⟩
  · obtain ⟨F, h1, h2, h3⟩ := H.mem_rel Gp hw hc
    obtain ⟨F', -, h4⟩ := g5 q hq.1.1 F w h1.off h2 ΩP ΩM h3
    exact ⟨F', h4⟩
  · obtain ⟨ΞP, ΞM, h1, h2⟩ := H.exists_Xi Gp hc
    obtain ⟨QP, QM, t1, t2, t3, t4⟩ := H.own_rel Gp h1 h2 hP hM aP aM
    obtain ⟨F₁, -, h3, h4, h5⟩ := k5 q hq.1.2 F' w ha hr QP QM t4
    exact H.own_mem Gp hC1 hlt h3 h1 t1 t2 t3 h4 h5

include hC1 hG hs1 H hy₀ in
/-- **One node**: the fibre maps carry the forms glued along `W_{x₁}` to the related forms glued along
`W_{x₂}`, and conversely. -/
theorem p1ky_node (hR : P1kyRad C hA hD y₀) {G : Set SS} (hGo : IsOpen G) {s₀ : SS}
    (hs₀ : s₀ ∈ G) {b : SS → ℂ} (hb : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G b)
    (h0 : b s₀ = 0) {x₁ x₂ : SS → (EA) 0} (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂) (e₁ : x₁ s₀ = y₀) (e₂ : x₂ s₀ = y₀) :
    ∃ (G' : Set SS) (U U' : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U' ∧
      ∀ q ∈ G', P1kwCx C hA hD T ψ y₀ (b q) (x₁ q) →
        P1kwGp C hA hD X T ψ y₀ S ε (b q) (x₁ q) (x₂ q) ∧ ‖b q‖ < ntSpA1 C ∧
        (∀ (w : (ntFib C) 0) (F : Form E2 twoSpheres) (QP QM ΩP ΩM : Form E2 sphere3),
          P1kwFull F → repC (F : Form E2 sphTree2.X) w.1 →
          (∀ z ∈ p1bxWp (b q), p1bucPf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F) z = QP z) →
          (∀ z ∈ p1bxWm (b q), p1bucMf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F) z = QM z) →
          P1kyNd C hA hD X T ψ y₀ S (b q) (x₁ q) (x₂ q) QP QM ΩP ΩM →
          (b q ≠ 0 → ΩM = zwPull (t4kI (b q)) ΩP) →
          ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) (U q w).1 ∧
            p1bucPf (b q) (p1bxPre (ηA (x₂ q))) (p1bucOm (ηA (x₂ q)) F') = ΩP ∧
            p1bucMf (b q) (p1bxPre (ηA (x₂ q))) (p1bucOm (ηA (x₂ q)) F') = ΩM) ∧
        ∀ (w : (ntFib C) 0) (F' : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3),
          IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) →
          repC (F' : Form E2 sphTree2.X) w.1 →
          p1bucPf (b q) (p1bxPre (ηA (x₂ q))) (p1bucOm (ηA (x₂ q)) F') = ΩP →
          p1bucMf (b q) (p1bxPre (ηA (x₂ q))) (p1bucOm (ηA (x₂ q)) F') = ΩM →
          (∀ z ∈ p1bxWp (b q), ΩP z ∈
            sphere3.antiLinearForms jStd (p1bucPm (b q) (p1bxPre (ηA (x₂ q))) z) z) →
          (∀ z ∈ p1bxWm (b q), ΩM z ∈
            sphere3.antiLinearForms jStd (p1bucMm (b q) (p1bxPre (ηA (x₂ q))) z) z) →
          ∃ F : Form E2 twoSpheres, P1kwFull F ∧
            repC (F : Form E2 sphTree2.X) (U' q w).1 ∧
            P1kyNd C hA hD X T ψ y₀ S (b q) (x₁ q) (x₂ q)
              (p1bucPf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F))
              (p1bucMf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F)) ΩP ΩM ∧
            (∀ z ∈ p1bxWp (b q), ΩP z = 0 →
              p1bucPf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F) z = 0) ∧
            ∀ z ∈ p1bxWm (b q), ΩM z = 0 →
              p1bucMf (b q) (p1bxPre (ηA (x₁ q))) (p1bucOm (ηA (x₁ q)) F) z = 0 := by
  obtain ⟨G', U, U', g1, g2, g3, g4, g5, g6⟩ := p1ky_maps1 hC1 hG hs1 H hy₀ hR hGo hs₀ hb h0
    hx₁ hx₂ e₁ e₂
  have hbc : ContinuousOn b G' := (hb.isSc1.isSc0.continuousOn_base).mono g3
  set G₂ : Set SS := G' ∩ {q | ‖b q‖ < ntSpA1 C} with hG₂
  have o₂ : IsOpen G₂ := (hbc.norm).isOpen_inter_preimage g1 isOpen_Iio
  have s₂ : s₀ ∈ G₂ := ⟨g2, by change ‖b s₀‖ < _; rw [h0, norm_zero]; exact ntSpA1_pos C⟩
  have hGd : IsScDomain (parDom V W) G₂ := p1nsi_isScDomain o₂
  have hP : P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G₂
      fun q => (p1b3Rho C (fun _ => b q) 0 : (ntFib C) 0 →L[ℝ] (ntFib C) 0) :=
    p1by_fib_P (V' := V) (W := W) (p1b3Fam C) o₂ (b := fun q _ => b q)
      (IsScSmooth.comp hGd (isScDomain_univ _)
        ((ScOperator.ofConst (ContinuousLinearMap.pi fun _ : Fin sphTree2.k =>
          ContinuousLinearMap.id ℝ ℂ)).isScSmooth (isScDomain_univ _))
        (hb.of_subset hGd fun q hq => g3 hq.1) (mapsTo_univ _ _))
      fun q hq => lt_trans ((pi_norm_lt_iff (ntSpA1_pos C)).2 fun _ => hq.2) (p1bc_ntSpA1_lt_ntA0 C)
  refine ⟨G₂, U, fun q => (p1b3Rho C (fun _ => b q) 0 : (ntFib C) 0 →L[ℝ] (ntFib C) 0).comp (U' q),
    o₂, s₂, fun q hq => g3 hq.1, g4.mono o₂ inter_subset_left,
    P1BvFib.comp o₂ hP (g5.mono o₂ inter_subset_left), fun q hq hcx => ?_⟩
  obtain ⟨Gp, k1, k2, k3⟩ := g6 q hq.1 hcx
  have hS1 : 1 ≤ S := by linarith [H.two]
  refine ⟨Gp, k1, fun w F QP QM ΩP ΩM hF hr hP hM hR hc => ?_,
    fun w F' ΩP ΩM ha hr hP hM aP aM => ?_⟩
  · obtain ⟨ξ, hξ⟩ := H.exists_xi hF
    obtain ⟨ΞP, ΞM, hh⟩ := H.exists_hats hξ Gp.half Gp.len
    have t := Gp.twG H hξ hh
    obtain ⟨F', h1, h2, h3⟩ := k2 w ΩP ΩM ⟨F, ξ, hF, hr, hξ, ΞP, ΞM, hh, fun z hz => by
      obtain ⟨Ξ, a1, a2⟩ := hR.P z hz
      have h := t.P z hz
      rw [hP z hz] at h
      rw [h.xi_uniq hS1 a1]; exact a2, fun z hz => by
      obtain ⟨Ξ, a1, a2⟩ := hR.M z hz
      have h := t.M z hz
      rw [hM z hz] at h
      rw [h.xi_uniq hS1 a1]; exact a2⟩ hc
    exact ⟨F', h1, by rw [← p1buc6_WP Gp.half]; exact h2, by rw [← p1buc6_WM Gp.half]; exact h3⟩
  · have hc : b q ≠ 0 → ΩM = zwPull (t4kI (b q)) ΩP := fun h => by
      rw [← hP, ← hM, p1buc6_Mf1 h]
    obtain ⟨F, ξ, h1, h2, h3, ΞP, ΞM, h4, h5⟩ := k3 w F' ΩP ΩM ha hr
      (by rw [p1buc6_WP Gp.half]; exact hP) (by rw [p1buc6_WM Gp.half]; exact hM) hc aP aM
    have t := Gp.twG H h3 h4
    have nP := fun z hz => (⟨_, t.P z hz, h5.P z hz⟩ : P1kyPt X S _ _ z _ _ _ (ΩP z))
    have nM := fun z hz => (⟨_, t.M z hz, h5.M z hz⟩ : P1kyPt X S _ _ z _ _ _ (ΩM z))
    refine ⟨F, h1, h2, ⟨nP, nM⟩, fun z hz h => ?_, fun z hz h => ?_⟩
    · have k := nP z hz
      rw [h] at k
      exact P1kyPt.left_zero hS1 (Gp.dP z hz) (H.invP Gp hz) k
    · have k := nM z hz
      rw [h] at k
      exact P1kyPt.left_zero hS1 (Gp.dM z hz) (H.invM Gp hz) k

end Node

end GWMemoir
