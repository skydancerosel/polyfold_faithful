import GWMemoir.P1Kw13
import GWMemoir.P1Ka4

/-!
# The fibre maps between the two coordinates over a nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

The vectors of the memoir's bundle over `(a, η)` are the forms `ξ` along the centre `u`, read in the
fibre coordinate `F ↦ ξ` of `GWMemoir.P1kwXi`; a vector represents the form
`Γ(⊕_a u, ⊕_a exp_u η) ⊕̂_a ξ`.  The vectors of the bundle over `W` represent the filled forms.

* `P1kwMem`: the relation between vectors and pairs of forms on the two spheres;
* **`p1kw_maps`**: over the parameters `(b, x₁, x₂)` near `(0, y₀, y₀)` there are families of fibre
  maps in both directions which carry one relation to the other.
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

section Maps

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwG) (T : P1hdTw twoSpheres)
  (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S : ℝ)

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- `dM_T Ω = Γ(M_T ⊕_a W_{x₁}, M_T ⊕_a W_{x₂}) Ξ` on the two spheres. -/
structure P1kwGam (a : ℂ) (x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0)
    (ΞP ΞM ΩP ΩM : Form E2 sphere3) : Prop where
  P : ∀ z ∈ p1bxWp a, ((p1MobAut (T.c (Sum.inl z))).d (p1bucPm a (p1bxPre (ηA x₂)) z)).comp
    (ΩP z) = (X.G (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z))
      (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z))).comp (ΞP z)
  M : ∀ w ∈ p1bxWm a, ((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp
    (ΩM w) = (X.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))
      (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w))).comp (ΞM w)

/-- **The relation of the memoir's bundle**: the vector `w` and the pair `Ω^±`. -/
def P1kwMem (a : ℂ) (x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (w : (ntFib C) 0)
    (ΩP ΩM : Form E2 sphere3) : Prop :=
  ∃ F ξ : Form E2 twoSpheres, P1kwFull F ∧ repC (F : Form E2 sphTree2.X) w.1 ∧
    P1kwXi C hA hD T ψ y₀ S F ξ ∧ ∃ ΞP ΞM, P1kwHats ψ a (p1kwU C hA hD T y₀) ξ ΞP ΞM ∧
      P1kwGam C hA hD X T a x₁ x₂ ΞP ΞM ΩP ΩM

variable {C hA hD X T ψ y₀ S} {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt C hA hD X T ψ y₀ S ε f f') {a : ℂ}
  {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (G : P1kwGp C hA hD X T ψ y₀ S ε a x₁ x₂)

include H G in
/-- `Γ` is invertible at the points of the glued maps, so `Ω` determines `Ξ`. -/
lemma P1kwGam.inv {ΞP ΞM ΩP ΩM : Form E2 sphere3} (h : P1kwGam C hA hD X T a x₁ x₂ ΞP ΞM ΩP ΩM) :
    (∀ z ∈ p1bxWp a, ΞP z =
      (X.inv.G (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z))
      (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z))).comp
        (((p1MobAut (T.c (Sum.inl z))).d (p1bucPm a (p1bxPre (ηA x₂)) z)).comp (ΩP z))) ∧
    ∀ w ∈ p1bxWm a, ΞM w =
      (X.inv.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w))
      (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))).comp
        (((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp (ΩM w)) := by
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rw [h.P z hz, ← ContinuousLinearMap.comp_assoc]
    exact ((congrArg (fun L : E2 →L[ℝ] E2 => L.comp (ΞP z))
      (Ring.inverse_mul_cancel _ (X.D_unit (G.dP z hz)))).trans
        (ContinuousLinearMap.id_comp _)).symm
  · rw [h.M w hw, ← ContinuousLinearMap.comp_assoc]
    exact ((congrArg (fun L : E2 →L[ℝ] E2 => L.comp (ΞM w))
      (Ring.inverse_mul_cancel _ (X.D_unit (G.dM w hw)))).trans
        (ContinuousLinearMap.id_comp _)).symm

/-- Forms on the two sides which agree on `W⁺` and `W⁻` are equal over `a ≠ 0`. -/
lemma p1kw_ext_of_sides {a : ℂ} (ha : a ∈ t4kΛ) {Ξ Ξ' : Form E2 sphere3}
    (h₁ : ∀ z ∈ p1bxWp a, Ξ z = Ξ' z)
    (h₂ : ∀ w ∈ p1bxWm a, zwPull (t4kI a) Ξ w = zwPull (t4kI a) Ξ' w) : Ξ = Ξ' := by
  refine funext fun z : S2 => ?_
  by_cases hz : z ∈ p1bxWp a
  · exact h₁ z hz
  · have h0 : zyB a z = 0 := by
      by_contra h
      exact hz (Or.inr h)
    have hw : t4kI a z ∈ p1bxWm a := Or.inr (by rw [t4kI_invol ha, h0]; exact zero_ne_one)
    have k := h₂ _ hw
    have e : ∀ Ω : Form E2 sphere3, zwPull (t4kI a) (zwPull (t4kI a) Ω) z = Ω z := fun Ω =>
      congrFun (zwPull_I_I ha Ω) z
    rw [← e Ξ, ← e Ξ']
    exact congrArg (fun L : E2 →L[ℝ] E2 =>
      L.comp (mfderiv 𝐈 𝐈 (t4kI a) z : E2 →L[ℝ] E2)) k

/-! ## 2. The projection to the fibre over `a` -/

/-- A pair is anti-linear at every point if its forms along `exp(η)` are. -/
lemma P1kwFull.of_Om {F : Form E2 twoSpheres} {η : Section E2 twoSpheres}
    (h₁ : ∀ z : S2, p1bucOm η F (Sum.inl z) ∈
      sphere3.antiLinearForms jStd (p1bxPre η (Sum.inl z)) z)
    (h₂ : ∀ w : S2, p1bucOm η F (Sum.inr w) ∈
      sphere3.antiLinearForms jStd (p1bxPre η (Sum.inr w)) w) : P1kwFull F := by
  refine ⟨fun z => p1kw_anti_iff.2 fun v => ?_, fun w => p1kw_anti_iff.2 fun v => ?_⟩
  · have k0 := fun x => congrArg (fun T : E2 →L[ℝ] E2 => T x)
      (Ring.inverse_mul_cancel _ (p1bu1_hU η z))
    have k1 : jStdMap (p1bxPre η (Sum.inl z)) (p1bu1M η z (F (Sum.inl z) v)) =
        p1bu1M η z (jStdMap z (F (Sum.inl z) v)) :=
      (congrArg (fun T : E2 →L[ℝ] E2 => T (F (Sum.inl z) v))
        (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))).symm
    have k2 : p1bu1M η z (jStdMap z (F (Sum.inl z) v)) =
        p1bu1M η z (-(F (Sum.inl z) (jStdMap z v))) := by
      rw [← k1, map_neg]; exact p1kw_anti_iff.1 (h₁ z) v
    exact (k0 _).symm.trans ((congrArg (fun x : E2 =>
      (Ring.inverse (p1bu1M η z) : E2 →L[ℝ] E2) x) k2).trans (k0 _))
  · have k1 := p1kw_To_at (ζ := zwSide Sum.inr (p1bucOm η F)) (p1bxPre_inr_source η w) (h₂ w) v
    have k2 := fun x => congrArg (fun T : E2 →L[ℝ] E2 => T x) (p1buc6_To_KM η w (F (Sum.inr w)))
    refine (p1ncg_j_pt _).trans ?_
    exact (congrArg p1ncJ0 (k2 v)).symm.trans (k1.trans (congrArg Neg.neg (k2 _)))

/-- The glued form does not see the values at the nodal points. -/
lemma p1kw_Pf_congr {a : ℂ} (ha : a ∈ t4kΛ) {W : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres}
    (h₁ : ∀ z : S2, z ≠ pt 2 → Φ (Sum.inl z) = Φ' (Sum.inl z))
    (h₂ : ∀ z : S2, z ≠ pt 2 → Φ (Sum.inr z) = Φ' (Sum.inr z)) :
    p1bucPf a W Φ = p1bucPf a W Φ' := by
  refine funext fun z : S2 => ?_
  have h2 : zyB a (pt 2) = 0 := t4kG_pt2 _
  by_cases h : zyB a z = 1
  · rw [p1buc6_far (Or.inr h), p1buc6_far (Or.inr h)]
    exact h₁ z fun e => by rw [e, h2] at h; exact zero_ne_one h
  · rw [p1buc6_ne ha.1 h, p1buc6_ne ha.1 h]
    have e1 : zyB a z • p1bucTp W Φ z = zyB a z • p1bucTp W Φ' z := by
      by_cases hz : z = pt 2
      · rw [hz, h2, zero_smul, zero_smul]
      · unfold p1bucTp; rw [h₁ z hz]
    have hI : t4kI a z ≠ pt 2 := fun e => h (by
      have e2 : z = -pt 2 := by rw [← t4kI_invol ha z, e]; exact t4kI_pt2 ha
      rw [e2]; exact t4kG_neg _)
    have e2 : zwPull (t4kI a) (p1bucTm W Φ) z = zwPull (t4kI a) (p1bucTm W Φ') z := by
      change (p1bucTm W Φ (t4kI a z)).comp _ = (p1bucTm W Φ' (t4kI a z)).comp _
      unfold p1bucTm; rw [h₂ _ hI]
    rw [e1, e2]

variable (hC1 : ∀ o, C.A.s0 o = 1)

include hC1 in
/-- **The projection to the fibre over `a ≠ 0`** does not change the glued form. -/
theorem p1kw_exists_proj {a : ℂ} (ha : a ∈ t4kΛ) (hs : ‖a‖ < ntSpA1 C) (η : Section E2 twoSpheres)
    {F : Form E2 twoSpheres} {w : (ntFib C) 0} (hr : repC (F : Form E2 sphTree2.X) w.1)
    (hanti : ∀ z : S2, p1bxWP a η F z ∈ sphere3.antiLinearForms jStd (p1bu1G a η z) z) :
    ∃ F' : Form E2 twoSpheres, P1kwFull F' ∧
      repC (F' : Form E2 sphTree2.X) (p1b3Rho C (fun _ => a) 0 w).1 ∧
      p1bucPf a (p1bxPre η) (p1bucOm η F') = p1bxWP a η F := by
  have hU := p1bu1_hU η
  have e1 : ∀ F, p1bxWP a η F = (p1bu1TrN ha η hU).H F := fun F => by rw [p1bxWP, dif_pos ha]
  rw [e1 F] at hanti ⊢
  have h1 := p1bz11_BH_rep ha η hU C hC1 hs hr
  have h2 := p1bx_B_anti ha η hU hanti
  obtain ⟨F', k1, k2, k3, k4⟩ := p1kw_reset C h2 h1
  refine ⟨F', k1, k2, ?_⟩
  have e2 := P1Bu1Tr.HB (p1bu1TrN ha η hU) ha ((p1bu1TrN ha η hU).H F)
  rw [← e1, p1buc6_WP ha.2] at e2
  rw [← e2]
  refine p1kw_Pf_congr ha (fun z hz => ?_) fun z hz => ?_
  · change (p1bu1M η z).comp (F' (Sum.inl z)) = (p1bu1M η z).comp _
    rw [k3 z hz]
  · change (p1bxKM η z).comp (F' (Sum.inr z)) = (p1bxKM η z).comp _
    rw [k4 z hz]

/-! ## 3. The two directions at one point -/

include H G in
/-- **First direction**: a vector of the memoir's bundle and its forms satisfy the relation of
`GWMemoir.p1kw_change`. -/
theorem P1kwSt.mem_rel {w : (ntFib C) 0} {ΩP ΩM : Form E2 sphere3}
    (h : P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM) (hc : a ≠ 0 → ΩM = zwPull (t4kI a) ΩP) :
    ∃ F : Form E2 twoSpheres, P1kwFull F ∧ repC (F : Form E2 sphTree2.X) w.1 ∧
      P1kwRel S f (p1kwKP C hA hD T y₀ X.fw) (p1kwKM C hA hD T y₀ X.fw) (p1kwZP C hA hD y₀)
        Prod.snd (p1kwZM C hA hD y₀) Prod.snd a (ηA x₁) (ηA x₂) (ηA x₂) F ΩP ΩM := by
  obtain ⟨F, ξ, h1, h2, h3, ΞP, ΞM, h4, h5⟩ := h
  exact ⟨F, h1, h2, H.rel_direct G (G.twG H h3 h4) h5.P h5.M hc⟩

lemma p1kw_comp4 (R D O L : E2 →L[ℝ] E2) : (R.comp (D.comp O)).comp L =
    R.comp (D.comp (O.comp L)) := rfl

include H G in
/-- The forms `Ξ^± = Γ⁻¹ dM_T Ω^±`. -/
lemma P1kwSt.exists_Xi {ΩP ΩM : Form E2 sphere3} (hc : a ≠ 0 → ΩM = zwPull (t4kI a) ΩP) :
    ∃ ΞP ΞM : Form E2 sphere3, P1kwGam C hA hD X T a x₁ x₂ ΞP ΞM ΩP ΩM ∧
      (a ≠ 0 → ΞM = zwPull (t4kI a) ΞP) := by
  have key : ∀ {p q : S2} (_ : (p, q) ∈ X.D) (L : E2 →L[ℝ] E2),
      L = (X.G p q).comp ((Ring.inverse (X.G p q)).comp L) := fun {p q} h L =>
    ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp L) (Ring.mul_inverse_cancel _ (X.D_unit h))).trans
      (ContinuousLinearMap.id_comp _)).symm
  by_cases h0 : a = 0
  · exact ⟨fun z => (Ring.inverse (X.G (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z))
      (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z)))).comp
        (((p1MobAut (T.c (Sum.inl z))).d (p1bucPm a (p1bxPre (ηA x₂)) z)).comp (ΩP z)),
      fun w => (Ring.inverse (X.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))
        (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w)))).comp
        (((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp (ΩM w)),
      ⟨fun z hz => key (G.dP z hz) _, fun w hw => key (G.dM w hw) _⟩, fun h => absurd h0 h⟩
  · obtain ⟨ΞP, hΞ⟩ : ∃ ΞP : Form E2 sphere3, ∀ y : S2, ΞP y =
        (Ring.inverse (X.G (p1Mob (p1hfC T a y) (p1bucPm a (p1bxPre (ηA x₁)) y))
        (p1Mob (p1hfC T a y) (p1bucPm a (p1bxPre (ηA x₂)) y)))).comp
        (((p1MobAut (p1hfC T a y)).d (p1bucPm a (p1bxPre (ηA x₂)) y)).comp (ΩP y)) :=
      ⟨_, fun _ => rfl⟩
    refine ⟨ΞP, zwPull (t4kI a) ΞP, ⟨fun z hz => ?_, fun w hw => ?_⟩, fun _ => rfl⟩
    · rw [hΞ, G.tP h0 z hz]
      exact key (G.dP z hz) _
    · have em : ∀ W : twoSpheres.S → S2, p1bucMm a W w = p1bucPm a W (t4kI a w) := fun W => by
        rw [p1buc6_Mm1 h0, p1buc6_Pm1 h0]
      have hd := G.dM w hw
      have e : zwPull (t4kI a) ΞP w =
          (Ring.inverse (X.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))
            (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w)))).comp
          (((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp (ΩM w)) := by
        rw [em, em, ← G.tM h0 w hw, hc h0]
        have e0 : zwPull (t4kI a) ΞP w =
          (ΞP (t4kI a w)).comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2) := rfl
        have e1 : zwPull (t4kI a) ΩP w =
          (ΩP (t4kI a w)).comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2) := rfl
        rw [e0, e1, hΞ]
        exact p1kw_comp4 _ _ _ _
      rw [e]
      exact key hd _

include H G in
/-- **Second direction, before the change of the vectors**: a pair of forms `Ω^±` along
`M_T ⊕_a W_{x₂}` gives a pair `Q^±` along `⊕_a W_{x₁}`. -/
theorem P1kwSt.own_rel {F' : Form E2 twoSpheres} {ΞP ΞM ΩP ΩM : Form E2 sphere3}
    (hΞ : P1kwGam C hA hD X T a x₁ x₂ ΞP ΞM ΩP ΩM) (hcΞ : a ≠ 0 → ΞM = zwPull (t4kI a) ΞP)
    (hP : p1bxWP a (ηA x₂) F' = ΩP) (hM : p1bxWM a (ηA x₂) F' = ΩM)
    (aP : ∀ z ∈ p1bxWp a, ΩP z ∈ sphere3.antiLinearForms jStd (p1bucPm a (p1bxPre (ηA x₂)) z) z)
    (aM : ∀ w ∈ p1bxWm a, ΩM w ∈ sphere3.antiLinearForms jStd (p1bucMm a (p1bxPre (ηA x₂)) w) w) :
    ∃ QP QM : Form E2 sphere3,
      (∀ z ∈ p1bxWp a, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inl z)) z
        (p1bucPm a (p1bxPre (ηA x₁)) z) (QP z) (ΞP z)) ∧
      (∀ w ∈ p1bxWm a, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inr w)) w
        (p1bucMm a (p1bxPre (ηA x₁)) w) (QM w) (ΞM w)) ∧ (a ≠ 0 → QM = zwPull (t4kI a) QP) ∧
      P1kwRel S f' (p1kwLP C hA hD T y₀ X.inv) (p1kwLM C hA hD T y₀ X.inv) Prod.snd
        (p1kwZP C hA hD y₀) Prod.snd (p1kwZM C hA hD y₀) a (ηA x₂) (ηA x₁) (ηA x₂) F' QP QM := by
  obtain ⟨i1, i2⟩ := hΞ.inv H G
  have hJ : ∀ {p q : S2}, (p, q) ∈ X.D → (X.inv.G q p).comp (jStdMap q) =
      (jStdMap p).comp (X.inv.G q p) := fun {p q} h => X.inv.comp_J q p h
  obtain ⟨QP, QM, t1, t2, t3⟩ := H.exists_QQ G (ΞP := ΞP) (ΞM := ΞM)
    (fun z hz => by
      rw [i1 z hz]; exact p1kw_G_anti (hJ (G.dP z hz)) (p1kw_d_anti _ (aP z hz)))
    (fun w hw => by
      rw [i2 w hw]; exact p1kw_G_anti (hJ (G.dM w hw)) (p1kw_d_anti _ (aM w hw))) hcΞ
  exact ⟨QP, QM, t1, t2, t3, H.rel_reverse G t1 t2 (fun z hz => by rw [hP]; exact i1 z hz)
    (fun w hw => by rw [hM]; exact i2 w hw) t3⟩

include H G hC1 in
/-- **Second direction**: the vector `ρ_a w'` of the pair `Q^±` is related to `Ω^±` in the memoir's
bundle. -/
theorem P1kwSt.own_mem (hs : ‖a‖ < ntSpA1 C) {F₁ : Form E2 twoSpheres} {w' : (ntFib C) 0}
    (hr : repC (F₁ : Form E2 sphTree2.X) w'.1) {ΞP ΞM ΩP ΩM QP QM : Form E2 sphere3}
    (hΞ : P1kwGam C hA hD X T a x₁ x₂ ΞP ΞM ΩP ΩM)
    (t₁ : ∀ z ∈ p1bxWp a, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inl z)) z
      (p1bucPm a (p1bxPre (ηA x₁)) z) (QP z) (ΞP z))
    (t₂ : ∀ w ∈ p1bxWm a, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inr w)) w
      (p1bucMm a (p1bxPre (ηA x₁)) w) (QM w) (ΞM w))
    (hc : a ≠ 0 → QM = zwPull (t4kI a) QP)
    (hP : p1bxWP a (ηA x₁) F₁ = QP) (hM : p1bxWM a (ηA x₁) F₁ = QM) :
    P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ (p1b3Rho C (fun _ => a) 0 w') ΩP ΩM := by
  have hS1 : 1 ≤ S := by linarith [H.two]
  obtain ⟨F, k1, k2, k3, k4⟩ : ∃ F : Form E2 twoSpheres, P1kwFull F ∧
      repC (F : Form E2 sphTree2.X) (p1b3Rho C (fun _ => a) 0 w').1 ∧
      p1bucPf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) = QP ∧
      p1bucMf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) = QM := by
    by_cases h0 : a = 0
    · refine ⟨F₁, ?_, ?_, by rw [← hP, p1buc6_WP G.half], by rw [← hM, p1buc6_WM G.half]⟩
      · refine P1kwFull.of_Om (η := ηA x₁) (fun z => ?_) fun w => ?_
        · have h := (t₁ z (Or.inl h0)).antiQ
          rwa [← hP, p1buc6_WP G.half, p1buc6_far (Or.inl h0), p1buc6_mfar (Or.inl h0)] at h
        · have h := (t₂ w (Or.inl h0)).antiQ
          rwa [← hM, p1buc6_WM G.half, p1buc6_far' G.half (p1bxPre_inr_source _ w) (Or.inl h0),
            p1buc6_mfar' G.half (p1bxPre_inr_source _ w) (Or.inl h0)] at h
      · have e : p1b3Rho C (fun _ => a) 0 w' = w' := by rw [h0]; exact p1b3Rho_zero C w'
        rw [e]; exact hr
    · have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
      obtain ⟨F, k1, k2, k3⟩ := p1kw_exists_proj hC1 ha hs (ηA x₁) hr fun z => by
        rw [hP]
        have eG : p1bu1G a (ηA x₁) z = p1bucPm a (p1bxPre (ηA x₁)) z := (p1buc6_Pm1 h0 z).symm
        rw [eG]
        by_cases hz : z ∈ p1bxWp a
        · exact (t₁ z hz).antiQ
        · have hz0 : zyB a z = 0 := by
            by_contra h
            exact hz (Or.inr h)
          have hw : t4kI a z ∈ p1bxWm a :=
            Or.inr (by rw [t4kI_invol ha, hz0]; exact zero_ne_one)
          have h := (t₂ _ hw).antiQ
          have e2 : p1bucMm a (p1bxPre (ηA x₁)) (t4kI a z) = p1bucPm a (p1bxPre (ηA x₁)) z := by
            rw [p1buc6_Mm1 h0, p1buc6_Pm1 h0, t4kI_invol ha]
          rw [e2] at h
          have h' := p1kw_pull_anti h
          have e3 : zwPull (t4kI a) QM z = QP z := by
            rw [hc h0]; exact congrFun (zwPull_I_I ha QP) z
          rwa [e3] at h'
      exact ⟨F, k1, k2, k3.trans hP, by rw [p1buc6_Mf1 h0, k3, hP, hc h0]⟩
  obtain ⟨ξ, hξ⟩ := H.exists_xi k1
  obtain ⟨ΞP', ΞM', hh⟩ := H.exists_hats hξ G.half G.len
  have t := G.twG H hξ hh
  have e1 : ∀ z ∈ p1bxWp a, ΞP' z = ΞP z := fun z hz => by
    have h := t.P z hz
    rw [k3] at h
    exact h.xi_uniq hS1 (t₁ z hz)
  have e2 : ∀ w ∈ p1bxWm a, ΞM' w = ΞM w := fun w hw => by
    have h := t.M w hw
    rw [k4] at h
    exact h.xi_uniq hS1 (t₂ w hw)
  exact ⟨F, ξ, k1, k2, hξ, ΞP', ΞM', hh, fun z hz => by rw [e1 z hz]; exact hΞ.P z hz,
    fun w hw => by rw [e2 w hw]; exact hΞ.M w hw⟩

end Maps

/-! ## 4. The families of fibre maps -/

section Fam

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

include hC1 hG hs1 H hy₀ in
/-- **The fibre maps between the memoir's bundle and the bundle over `W` near a nodal centre**, in
both directions, over the parameters `(b, x₁, x₂)` near `(0, y₀, y₀)` for which `M_T ⊕_b W_{x₁}` is the
glued centre. -/
theorem p1kw_maps {r : ℝ} (hN : P1hkNeck hA C.δ C.h0 C.hmono hD r)
    (hR : P1kaRad hA C.δ C.h0 C.hmono hD r) (hyr : ‖y₀‖ < r) {G : Set SS} (hGo : IsOpen G) {s₀ : SS}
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
  obtain ⟨As, rb, hAs, hrb, hrad⟩ := hR
  have hsm : ∀ᶠ y in 𝓝 y₀, P1bxSmN C.δ C.h0 C.hmono hA hD y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hyr] with y hy
    obtain ⟨ζ, z1, z2⟩ := hN y hy
    exact ⟨ζ, _, z1, z2⟩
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
  have r₁ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₁ s₀) rb := by rw [e₁]; exact hrad _ hyr
  have r₂ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₂ s₀) rb := by rw [e₂]; exact hrad _ hyr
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

end Fam

end GWMemoir
