import GWMemoir.P1Ky8

/-!
# The memoir's hat gluing on a chain and the forms glued in the chart at `e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Definition 3.9 and §4.4.

* `P1kyXi`: the form `ξ` along the centre `u` with the fibre coordinate `F`; `P1kyXi.exists`: it
  exists;
* `P1kyTw`: the relation `GWMemoir.P1kwTwAt` between two forms on the glued surface;
* **`p1ky_key`**: the memoir's hat gluing of `ξ` is related to the form of `F` glued along the map of
  `x₁`, on both necks and in between.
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

/-! ## 1. One node -/

section One

variable {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3} {r : ℝ}
  {u u' : twoSpheres.S → S2} {b : ℂ} {ξ ξ' : Form E2 twoSpheres} {P M P' M' : Form E2 sphere3}

lemma p1ky_hatsP (H : P1kwNb T ψ S c₀ r u) (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 2 * S + 8 ≤ glLength b)
    (h : P1kwHats ψ b u ξ P M) (h' : P1kwHats ψ b u' ξ' P' M') {z : S2} (hz : z ∈ p1bxWp b)
    (e1 : u (Sum.inl z) = u' (Sum.inl z) ∧ ξ (Sum.inl z) = ξ' (Sum.inl z))
    (e2 : ∀ w, 999 / 1000 < p1nsHt w → u (Sum.inr w) = u' (Sum.inr w) ∧
      ξ (Sum.inr w) = ξ' (Sum.inr w)) : P z = P' z := by
  by_cases h0 : b = 0
  · rw [(h.zero h0).1, (h'.zero h0).1]; exact e1.2
  · have hS := H.hS
    exact p1ky_hat_eq H ⟨h0, hb⟩ (hR h0) (h.ne h0).1 (h'.ne h0).1 (fun _ => e1) fun _ =>
      e2 _ (p1ky_high' ⟨h0, hb⟩ (by linarith [hR h0]) (hz.resolve_left h0))

lemma p1ky_hatsM (H : P1kwNb T ψ S c₀ r u) (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 2 * S + 8 ≤ glLength b)
    (h : P1kwHats ψ b u ξ P M) (h' : P1kwHats ψ b u' ξ' P' M') {w : S2} (hw : w ∈ p1bxWm b)
    (e1 : u (Sum.inr w) = u' (Sum.inr w) ∧ ξ (Sum.inr w) = ξ' (Sum.inr w))
    (e2 : ∀ z, 999 / 1000 < p1nsHt z → u (Sum.inl z) = u' (Sum.inl z) ∧
      ξ (Sum.inl z) = ξ' (Sum.inl z)) : M w = M' w := by
  by_cases h0 : b = 0
  · rw [(h.zero h0).2, (h'.zero h0).2]; exact e1.2
  · have hS := H.hS
    have ha : b ∈ t4kΛ := ⟨h0, hb⟩
    rw [(h.ne h0).2, (h'.ne h0).2]
    refine p1ky_pull_eq (p1ky_hat_eq H ha (hR h0) (h.ne h0).1 (h'.ne h0).1 (fun _ => ?_) fun _ => ?_)
    · exact e2 _ (p1ky_high (by linarith [hR h0]) (hw.resolve_left h0))
    · rw [t4kI_invol ha]; exact e1

lemma p1ky_hats_farP (h : P1kwHats ψ b u ξ P M) {z : S2} (hz : b = 0 ∨ zyB b z = 1) :
    P z = ξ (Sum.inl z) := by
  by_cases h0 : b = 0
  · rw [(h.zero h0).1]; rfl
  · exact (h.ne h0).1.one z (hz.resolve_left h0)

end One

section OneK

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {X : P1kwG} {T : P1hdTw twoSpheres}
  {ψ : OpenPartialHomeomorph S2 E2} {y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
  {S ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2} (H : P1kwSt C hA hD X T ψ y₀ S ε f f')
  {b : ℂ} {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
  (G : P1kwGp C hA hD X T ψ y₀ S ε b x₁ x₂) {F : Form E2 twoSpheres} (hF : P1kwFull F)
  {u' : twoSpheres.S → S2} {ξ' : Form E2 twoSpheres} {P M : Form E2 sphere3}
  (h' : P1kwHats ψ b u' ξ' P M)

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "𝐍" => p1kwN0 C hA hD T ψ y₀
local notation "𝐮" => p1kwU C hA hD T y₀

variable (C hA hD T ψ y₀ S) in
/-- The data `(u', ξ')` at a point are those of the centre and of the pair `F`. -/
def P1kyAt (F : Form E2 twoSpheres) (u' : twoSpheres.S → S2) (ξ' : Form E2 twoSpheres)
    (y : twoSpheres.S) (z : S2) : Prop :=
  p1kwU C hA hD T y₀ y = u' y ∧ P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c y) z
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) y)
    (p1bucOm (p1NEta hA C.δ C.h0 C.hmono hD y₀) F y) (ξ' y)

include H G hF h' in
/-- **The hat gluing and the form of `F`** at a point of the first sphere. -/
theorem p1ky_nkP {z : S2} (hz : z ∈ p1bxWp b) (e1 : P1kyAt C hA hD T ψ y₀ S F u' ξ' (Sum.inl z) z)
    (e2 : ∀ w : S2, 999 / 1000 < p1nsHt w → P1kyAt C hA hD T ψ y₀ S F u' ξ' (Sum.inr w) w) :
    P1kwTwAt S 𝐍 (T.c (Sum.inl z)) z (p1bucPm b (p1bxPre (ηA x₁)) z)
      (p1bucPf b (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) z) (P z) := by
  have hS : 1 ≤ S := by linarith [H.two]
  obtain ⟨ξ₁, hξ⟩ := H.exists_xi hF
  obtain ⟨P', M', k⟩ := H.exists_hats hξ G.half G.len
  obtain ⟨r, hn⟩ := H.nb
  have e := p1ky_hatsP hn G.half G.len k h' hz ⟨e1.1, (hξ.inl z).xi_uniq hS e1.2⟩
    fun w hw => ⟨(e2 w hw).1, (hξ.inr w).xi_uniq hS (e2 w hw).2⟩
  rw [← e]
  exact (P1kwGp.twG H G hξ k).P z hz

include H G hF h' in
/-- The same on the second sphere. -/
theorem p1ky_nkM {w : S2} (hw : w ∈ p1bxWm b) (e1 : P1kyAt C hA hD T ψ y₀ S F u' ξ' (Sum.inr w) w)
    (e2 : ∀ z : S2, 999 / 1000 < p1nsHt z → P1kyAt C hA hD T ψ y₀ S F u' ξ' (Sum.inl z) z) :
    P1kwTwAt S 𝐍 (T.c (Sum.inr w)) w (p1bucMm b (p1bxPre (ηA x₁)) w)
      (p1bucMf b (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) w) (M w) := by
  have hS : 1 ≤ S := by linarith [H.two]
  obtain ⟨ξ₁, hξ⟩ := H.exists_xi hF
  obtain ⟨P', M', k⟩ := H.exists_hats hξ G.half G.len
  obtain ⟨r, hn⟩ := H.nb
  have e := p1ky_hatsM hn G.half G.len k h' hw ⟨e1.1, (hξ.inr w).xi_uniq hS e1.2⟩
    fun z hz => ⟨(e2 z hz).1, (hξ.inl z).xi_uniq hS (e2 z hz).2⟩
  rw [← e]
  exact (P1kwGp.twG H G hξ k).M w hw

end OneK

/-! ## 2. The form along the centre -/

section Xi

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (T : P1hdTw chain3.X) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
  (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ)

/-- **The centre** `u = M_T U_{y₀}`. -/
def p1kyCen (z : chain3.X.S) : S2 := p1Mob (T.c z) (p1kyU C y₀ z)

/-- **The relation between two forms on the glued surface**, the first along the glued map of `U`,
the second along its image under the twist. -/
structure P1kyTw (T : P1hdTw chain3.X) (S₁ : ℝ) (N₁ : E2 → E2 →L[ℝ] E2) (S₂ : ℝ)
    (N₂ : E2 → E2 →L[ℝ] E2) (a : ℂ × ℂ) (U : chain3.X.S → S2) (Q Θ : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a.1, P1kwTwAt S₁ N₁ ((p1hhT1 T).c (Sum.inl z)) z (p1bucPm a.1 (p1cgW1 U) z)
    (p1byCmp 0 Q z) (p1byCmp 0 Θ z)
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → P1kwTwAt S₁ N₁ ((p1hhT1 T).c (Sum.inr w)) w
    (p1bucMm a.1 (p1cgW1 U) w) (p1byCmp 1 Q w) (p1byCmp 1 Θ w)
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → P1kwTwAt S₂ N₂ ((p1hhT2 T).c (Sum.inl z)) z
    (p1bucPm a.2 (p1cgW2 U) z) (p1byRot (p1byCmp 1 Q) z) (p1byRot (p1byCmp 1 Θ) z)
  C : ∀ w ∈ p1bxWm a.2, P1kwTwAt S₂ N₂ ((p1hhT2 T).c (Sum.inr w)) w (p1bucMm a.2 (p1cgW2 U) w)
    (p1byCmp 2 Q w) (p1byCmp 2 Θ w)

/-- **The form `ξ` along the centre with the fibre coordinate `F`**: the relation over `a = 0`, on
`B` near each node read from this node. -/
abbrev P1kyXi (F ξ : Form E2 chain3.X) : Prop :=
  P1kyTw T S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) S₂ (p1kyN2 C h1 T ψ₂ y₀) 0 (p1kyU C y₀) (p1kyL C y₀ F) ξ

variable {C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂}

/-- The form of a coordinate which is anti-linear at every point. -/
lemma P1kyFull.L {F : Form E2 chain3.X} (h : P1kyFull F) (x : (ntEuSc C) 0) (v : Fin 3) (z : S2) :
    p1byCmp v (p1kyL C x F) z ∈ sphere3.antiLinearForms jStd (p1cgCmp (p1kyU C x) v z) z := by
  have hF : ∀ w : E2, jStd.J (ntCentre3.fold (NTSph.comp chain3.k v z)) (p1byCmp v F z w) =
      -(p1byCmp v F z (jStdMap z w)) := fun w => by
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · rw [p1cs_fold_A]; exact p1kw_anti_iff.1 (h.A z) w
    · exact p1kw_anti_iff.1 (h.B z) w
    · exact p1kw_anti_iff.1 (h.C z) w
  refine p1kw_anti_iff.2 fun w => ?_
  have k := congrArg (fun K : E2 →L[ℝ] E2 => K (p1byCmp v F z w))
    (p1byLg_J (ntKEta C x) (NTSph.comp chain3.k v z))
  refine k.symm.trans ?_
  change (p1byLg _ _) (jStd.J _ _) = _
  rw [hF, map_neg]; rfl

lemma p1ky_fl (Y : Type) (f : S2 → Y) (z : S2) : f (rotS ntFlip z) = f (gwIso_R z) := by
  rw [p1cg_R_eq_flip]

/-- Far from both nodal points of `B` the relation is read from the two sides. -/
lemma p1ky_tw_rot {S S' : ℝ} (hS : 1 ≤ S) (hS' : 1 ≤ S') {N N' : E2 → E2 →L[ℝ] E2} {c : p1Conf3}
    {z q : S2} {ξ ζ : Form E2 sphere3} (h1 : p1nsHt z ≤ 999 / 1000)
    (h2 : p1nsHt (gwIso_R z) ≤ 999 / 1000)
    (h : P1kwTwAt S N c (gwIso_R z) q (ξ (gwIso_R z)) (ζ (gwIso_R z))) :
    P1kwTwAt S' N' c z q (p1byRot ξ z) (p1byRot ζ z) := by
  obtain ⟨Ξ, k⟩ := P1kwTwAt.exists_xi (N := N') (c := c) hS' (p1ky_rot_anti h.antiQ) fun hh =>
    absurd hh (not_lt.2 (h1.trans (p1ky_Hs hS').le))
  have e : p1byRot ζ z = Ξ := by
    rw [k.far (Or.inl (p1ky_low hS' h1)), p1byRot_apply, h.far (Or.inl (p1ky_low hS h2))]
    exact ContinuousLinearMap.comp_assoc _ _ _
  rw [e]; exact k

lemma p1ky_w1_src (x : (ntEuSc C) 0) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {z : S2}
    (hz : 1 / 2 ≤ p1nsHt z) : p1cgCmp (p1kyU C x) 0 z ∈ (φp).source := by
  have k := p1bxPre_inl_source (p1ccEt1 C (p1ccOA hσ 0 x)) hz
  rwa [(p1buc9_v1A hσ x 0 z).1] at k

/-- **The form along the centre exists.** -/
theorem p1ky_exists_xi (hS₁ : 2 ≤ S₁) (hS₂ : 2 ≤ S₂) {F : Form E2 chain3.X} (hF : P1kyFull F) :
    ∃ ξ, P1kyXi C hσ h1 T ψ₁ ψ₂ y₀ S₁ S₂ F ξ := by
  have s₁ : 1 ≤ S₁ := by linarith
  have s₂ : 1 ≤ S₂ := by linarith
  set N₁ := p1kyN1 C hσ h1 T ψ₁ y₀
  set N₂ := p1kyN2 C h1 T ψ₂ y₀
  set Λ := p1kyL C y₀ F
  have hrc : ∀ z, p1hhCmp T 1 (gwIso_R z) = (p1hhT2 T).c (Sum.inl z) := fun z =>
    (p1ky_fl _ (p1hhCmp T 1) z).symm
  have hrq : ∀ z, p1cgCmp (p1kyU C y₀) 1 (gwIso_R z) = p1cgW2 (p1kyU C y₀) (Sum.inl z) := fun z =>
    (p1ky_fl _ (p1cgCmp (p1kyU C y₀) 1) z).symm
  choose gA kA using fun z : S2 => P1kwTwAt.exists_xi (N := N₁) (c := p1hhCmp T 0 z) s₁
    (hF.L y₀ 0 z) fun hz => p1ky_w1_src y₀ hσ (p1kw_ht_half hS₁ hz)
  choose gC kC using fun z : S2 => P1kwTwAt.exists_xi (N := N₂) (c := p1hhCmp T 2 z) s₂
    (hF.L y₀ 2 z) fun _ => p1kyU_srcC y₀ z
  have key : ∀ w : S2, ∃ K : E2 →L[ℝ] E2, (-1 / 2 ≤ p1nsHt w →
      P1kwTwAt S₁ N₁ (p1hhCmp T 1 w) w (p1cgCmp (p1kyU C y₀) 1 w) (p1byCmp 1 Λ w) K) ∧
      (-1 / 2 ≤ p1nsHt (gwIso_R w) → P1kwTwAt S₂ N₂ (p1hhCmp T 1 w) (gwIso_R w)
        (p1cgCmp (p1kyU C y₀) 1 w) (p1byRot (p1byCmp 1 Λ) (gwIso_R w))
        (K.comp (p1kyDr (gwIso_R w)))) := fun w => by
    by_cases hw : -1 / 2 ≤ p1nsHt w
    · obtain ⟨K, k⟩ := P1kwTwAt.exists_xi (N := N₁) (c := p1hhCmp T 1 w) s₁ (hF.L y₀ 1 w)
        fun _ => p1kyU_srcB y₀ w
      refine ⟨K, fun _ => k, fun hr => ?_⟩
      have e := p1bv_ht_R w
      have k' : P1kwTwAt S₁ N₁ (p1hhCmp T 1 w) (gwIso_R (gwIso_R w)) (p1cgCmp (p1kyU C y₀) 1 w)
          (p1byCmp 1 Λ (gwIso_R (gwIso_R w))) ((fun _ => K : Form E2 sphere3) (gwIso_R (gwIso_R w))) := by
        rw [gwIso_R_R]; exact k
      exact p1ky_tw_rot (z := gwIso_R w) (ξ := p1byCmp 1 Λ) (ζ := fun _ => K) s₁ s₂ (by linarith) (by rw [gwIso_R_R]; linarith) k'
    · have an : p1byRot (p1byCmp 1 Λ) (gwIso_R w) ∈
          sphere3.antiLinearForms jStd (p1cgCmp (p1kyU C y₀) 1 w) (gwIso_R w) :=
        p1ky_rot_anti (by rw [gwIso_R_R]; exact hF.L y₀ 1 w)
      obtain ⟨K, k⟩ := P1kwTwAt.exists_xi (N := N₂) (c := p1hhCmp T 1 w) s₂ an
        fun _ => p1kyU_srcB y₀ w
      refine ⟨K.comp (p1kyDr w), fun h => absurd h hw, fun _ => ?_⟩
      have e : (K.comp (p1kyDr w)).comp (p1kyDr (gwIso_R w)) = K := by
        have := congrFun (p1byRot_rot fun _ => K) (gwIso_R w)
        change (K.comp (p1kyDr (gwIso_R (gwIso_R w)))).comp (p1kyDr (gwIso_R w)) = K at this
        rwa [gwIso_R_R] at this
      rw [e]; exact k
  choose gB kB using key
  refine ⟨p1byMk gA gB gC, fun z _ => ?_, fun w _ hw => ?_, fun z _ hz => ?_, fun w _ => ?_⟩
  · rw [show p1bucPm (0 : ℂ × ℂ).1 (p1cgW1 (p1kyU C y₀)) z = _ from p1buc6_Pm0 rfl z]; exact kA z
  · rw [show p1bucMm (0 : ℂ × ℂ).1 (p1cgW1 (p1kyU C y₀)) w = _ from p1buc6_Mm0 rfl w]
    exact (kB w).1 hw
  · rw [show p1bucPm (0 : ℂ × ℂ).2 (p1cgW2 (p1kyU C y₀)) z = _ from p1buc6_Pm0 rfl z, ← hrc, ← hrq]
    have k := (kB (gwIso_R z)).2
    rw [gwIso_R_R] at k
    exact k hz
  · rw [show p1bucMm (0 : ℂ × ℂ).2 (p1cgW2 (p1kyU C y₀)) w = _ from p1buc6_Mm0 rfl w]; exact kC w

/-! The four statements without the gluing. -/

section Zero

variable {F ξ : Form E2 chain3.X} (h : P1kyXi C hσ h1 T ψ₁ ψ₂ y₀ S₁ S₂ F ξ)

include h in
lemma p1ky_xiA (z : S2) : P1kwTwAt S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inl z)) z
    (p1cgW1 (p1kyU C y₀) (Sum.inl z)) (p1byPull0 (p1kyL C y₀ F) (Sum.inl z))
    (p1byPull0 ξ (Sum.inl z)) := by
  have k := h.A z (Or.inl rfl)
  rwa [show p1bucPm (0 : ℂ × ℂ).1 (p1cgW1 (p1kyU C y₀)) z = _ from p1buc6_Pm0 rfl z] at k

include h in
lemma p1ky_xiB {w : S2} (hw : -1 / 2 ≤ p1nsHt w) :
    P1kwTwAt S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inr w)) w
      (p1cgW1 (p1kyU C y₀) (Sum.inr w)) (p1byPull0 (p1kyL C y₀ F) (Sum.inr w))
      (p1byPull0 ξ (Sum.inr w)) := by
  have k := h.B₁ w (Or.inl rfl) hw
  rwa [show p1bucMm (0 : ℂ × ℂ).1 (p1cgW1 (p1kyU C y₀)) w = _ from p1buc6_Mm0 rfl w] at k

include h in
lemma p1ky_xiR {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    P1kwTwAt S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inl z)) z
      (p1cgW2 (p1kyU C y₀) (Sum.inl z)) (p1byPull1 (p1kyL C y₀ F) (Sum.inl z))
      (p1byPull1 ξ (Sum.inl z)) := by
  have k := h.B₂ z (Or.inl rfl) hz
  rwa [show p1bucPm (0 : ℂ × ℂ).2 (p1cgW2 (p1kyU C y₀)) z = _ from p1buc6_Pm0 rfl z] at k

include h in
lemma p1ky_xiC (w : S2) : P1kwTwAt S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inr w)) w
    (p1cgW2 (p1kyU C y₀) (Sum.inr w)) (p1byPull1 (p1kyL C y₀ F) (Sum.inr w))
    (p1byPull1 ξ (Sum.inr w)) := by
  have k := h.C w (Or.inl rfl)
  rwa [show p1bucMm (0 : ℂ × ℂ).2 (p1cgW2 (p1kyU C y₀)) w = _ from p1buc6_Mm0 rfl w] at k

include h in
/-- The form along the centre is anti-linear. -/
lemma p1ky_xi_anti (v : Fin 3) (z : S2) :
    p1byCmp v ξ z ∈ sphere3.antiLinearForms jStd (p1cgCmp (p1kyCen C T y₀) v z) z := by
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · exact (p1ky_xiA h z).anti
  · by_cases hw : -1 / 2 ≤ p1nsHt z
    · exact (p1ky_xiB h hw).anti
    · have e := p1bv_ht_R z
      have k := (p1ky_xiR h (z := gwIso_R z) (by linarith)).anti
      have k2 : p1byRot (p1byCmp 1 ξ) (gwIso_R z) ∈ sphere3.antiLinearForms jStd
          (p1cgCmp (p1kyCen C T y₀) 1 z) (gwIso_R z) := by
        have e2 : p1Mob ((p1hhT2 T).c (Sum.inl (gwIso_R z)))
            (p1cgW2 (p1kyU C y₀) (Sum.inl (gwIso_R z))) = p1cgCmp (p1kyCen C T y₀) 1 z := by
          change p1cgCmp (p1kyCen C T y₀) 1 (rotS ntFlip (gwIso_R z)) = _
          rw [p1ky_fl _ (p1cgCmp (p1kyCen C T y₀) 1), gwIso_R_R]
        rw [← e2]; exact k
      have k3 := p1ky_rot_anti k2
      rwa [p1byRot_rot] at k3
  · exact (p1ky_xiC h z).anti

end Zero

/-! ## 3. The hat gluing on the chain -/

section Key

variable {ε₁ ε₂ : ℝ} {f₁ f₁' f₂ f₂' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (D₁ : P1kwSt (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ f₁ f₁')
  (D₂ : P1kwSt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ f₂ f₂')
  {a : ℂ × ℂ} (L : P1kyLg a) {x₁ x₂ : (ntEuSc C) 0} (hcx : P1kyCx C hσ h1 T ψ₁ ψ₂ y₀ a x₁)
  (G₁ : P1kwGp (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ a.1 (p1ccOA hσ 0 x₁) (p1ccOA hσ 0 x₂))
  (G₂ : P1kwGp (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ a.2 (p1ccPB h1 x₁) (p1ccPB h1 x₂))
  {F ξ Θ Q : Form E2 chain3.X} (hF : P1kyFull F)
  (hξ : P1kyXi C hσ h1 T ψ₁ ψ₂ y₀ S₁ S₂ F ξ)

include hξ in
lemma p1ky_at1A (z : S2) : P1kyAt (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1hhT1 T) ψ₁
    (p1ccOA hσ 0 y₀) S₁ (p1bucI1 F) (p1cgW1 (p1kyCen C T y₀)) (p1byPull0 ξ) (Sum.inl z) z := by
  have e := p1buc9_v1A hσ y₀ F z
  have k := p1ky_xiA hξ z
  rw [← e.1, ← e.2] at k
  exact ⟨congrArg (p1Mob (p1hhCmp T 0 z)) e.1, k⟩

include hξ in
lemma p1ky_at1B {w : S2} (hw : -1 / 2 ≤ p1nsHt w) : P1kyAt (p1bucC1 C h1) (p1csA1_isStdNeck C)
    (p1ccD1 C) (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁ (p1bucI1 F) (p1cgW1 (p1kyCen C T y₀))
    (p1byPull0 ξ) (Sum.inr w) w := by
  have e := p1buc9_v1B hσ y₀ F hw
  have k := p1ky_xiB hξ hw
  rw [← e.1, ← e.2] at k
  exact ⟨congrArg (p1Mob (p1hhCmp T 1 w)) e.1, k⟩

variable {u' : twoSpheres.S → S2} {ξ' : Form E2 twoSpheres}

include hξ in
lemma p1ky_at2B {z : S2} (hz : 399 / 400 ≤ p1nsHt z)
    (e' : u' (Sum.inl z) = p1cgW2 (p1kyCen C T y₀) (Sum.inl z) ∧
      ξ' (Sum.inl z) = p1byPull1 ξ (Sum.inl z)) :
    P1kyAt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
      (p1bucI2 F) u' ξ' (Sum.inl z) z := by
  have e := p1buc9_v2B h1 y₀ F hz
  have k := p1ky_xiR hξ (z := z) (by linarith)
  rw [← e.1, ← e.2, ← e'.2] at k
  exact ⟨(congrArg (p1Mob ((p1hhT2 T).c (Sum.inl z))) e.1).trans e'.1.symm, k⟩

include hξ in
lemma p1ky_at2C (w : S2) (e' : u' (Sum.inr w) = p1cgW2 (p1kyCen C T y₀) (Sum.inr w) ∧
      ξ' (Sum.inr w) = p1byPull1 ξ (Sum.inr w)) :
    P1kyAt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
      (p1bucI2 F) u' ξ' (Sum.inr w) w := by
  have e := p1buc9_v2C y₀ F _ (p1ccUx_PB_inr h1 y₀) w
  have k := p1ky_xiC hξ w
  rw [← e.1, ← e.2, ← e'.2] at k
  exact ⟨(congrArg (p1Mob ((p1hhT2 T).c (Sum.inr w))) e.1).trans e'.1.symm, k⟩

include D₁ D₂ L hcx G₁ G₂ hF hξ in
/-- **The memoir's hat gluing of `ξ` is related to the form of `F` glued along the map of `x₁`.** -/
theorem p1ky_key (hΘ : P1kyHc ψ₁ ψ₂ a (p1kyCen C T y₀) ξ Θ)
    (hQ : P1kyGl a (p1kyU C x₁) (p1kyL C x₁ F) Q) :
    P1kyTw T S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) S₂ (p1kyN2 C h1 T ψ₂ y₀) a (p1kyU C x₁) Q Θ := by
  obtain ⟨P, M, k, kA, kB⟩ := hΘ.n₁
  obtain ⟨u', ξ', P', M', k', d1, d2, kB', kC⟩ := hΘ.n₂
  have hh : ∀ w : S2, 999 / 1000 < p1nsHt w → -1 / 2 ≤ p1nsHt w := fun w h => by linarith
  refine ⟨fun z hz => ?_, fun w hw hw' => ?_, fun z hz hz' => ?_, fun w hw => ?_⟩
  · have t := p1ky_nkP D₁ G₁ hF.I1 k hz (p1ky_at1A hξ z) fun w hw => p1ky_at1B hξ (hh w hw)
    have e : p1bucPf a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁)))
        (p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x₁)) (p1bucI1 F)) z = p1byCmp 0 Q z :=
      ((p1ky_congrP L.half₁ L.len₁ hz (p1buc9_v1A hσ x₁ F z)
        fun _ hw => p1buc9_v1B hσ x₁ F (by linarith)).2).trans (hQ.A z hz)
    have t' : P1kwTwAt S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inl z)) z
      (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) z)
      (p1bucPf a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁)))
        (p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x₁)) (p1bucI1 F)) z) (P z) := t
    rw [e, p1ky_m1P hσ x₁ L hz, ← kA z hz] at t'
    exact t'
  · have t := p1ky_nkM D₁ G₁ hF.I1 k hw (p1ky_at1B hξ hw') fun z _ => p1ky_at1A hξ z
    have e : p1bucMf a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁)))
        (p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x₁)) (p1bucI1 F)) w = p1byCmp 1 Q w :=
      ((p1ky_congrM L.half₁ L.len₁ hw (p1buc9_v1B hσ x₁ F hw')
        fun z _ => p1buc9_v1A hσ x₁ F z).2).trans (hQ.B₁ w hw hw')
    have t' : P1kwTwAt S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inr w)) w
      (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) w)
      (p1bucMf a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁)))
        (p1bucOm (p1ccEt1 C (p1ccOA hσ 0 x₁)) (p1bucI1 F)) w) (M w) := t
    rw [e, p1ky_m1M hσ x₁ L hw hw', ← kB w hw hw'] at t'
    exact t'
  · by_cases hz4 : 399 / 400 ≤ p1nsHt z
    · have t := p1ky_nkP D₂ G₂ hF.I2 k' hz (p1ky_at2B hξ hz4 (d1 z hz')) fun w _ =>
        p1ky_at2C hξ w (d2 w)
      have e : p1bucPf a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁)))
          (p1bucOm (p1ccEt2 C (p1ccPB h1 x₁)) (p1bucI2 F)) z = p1byRot (p1byCmp 1 Q) z :=
        ((p1ky_congrP L.half₂ L.len₂ hz (p1buc9_v2B h1 x₁ F hz4)
          fun w _ => p1buc9_v2C x₁ F _ (p1ccUx_PB_inr h1 x₁) w).2).trans (hQ.B₂ z hz hz')
      have t' : P1kwTwAt S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inl z)) z
        (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) z)
        (p1bucPf a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁)))
          (p1bucOm (p1ccEt2 C (p1ccPB h1 x₁)) (p1bucI2 F)) z) (P' z) := t
      rw [e, p1ky_m2P h1 x₁ L hz hz4, ← kB' z hz hz'] at t'
      exact t'
    · have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
      have hf := p1ky_lowP L.len₂ k5
      have k3 := p1bv_ht_R z
      have hm := hcx.mid (gwIso_R z) (abs_le.2 ⟨by linarith, by linarith⟩)
      have e1 : p1byRot (p1byCmp 1 Θ) z = p1byPull1 ξ (Sum.inl z) := by
        rw [kB' z hz hz', p1ky_hats_farP k' hf, (d1 z hz').2]
      have e2 : p1byRot (p1byCmp 1 Q) z = p1byPull1 (p1kyL C y₀ F) (Sum.inl z) := by
        rw [← hQ.B₂ z hz hz', p1buc6_far hf]
        refine p1ky_rot_eq ?_
        change (p1byLg _ _).comp (p1byCmp 1 F (gwIso_R z)) =
          (p1byLg _ _).comp (p1byCmp 1 F (gwIso_R z))
        rw [p1buc9_Lgh x₁ (by decide), p1buc9_Lgh y₀ (by decide)]
        exact congrArg (fun p => (p1bxFr p).comp (p1byCmp 1 F (gwIso_R z))) hm
      have e3 : p1bucPm a.2 (p1cgW2 (p1kyU C x₁)) z = p1cgW2 (p1kyU C y₀) (Sum.inl z) := by
        rw [p1ky_m3' x₁ L.len₂ k5, hm]
        exact (p1ky_fl _ (p1cgCmp (p1kyU C y₀) 1) z).symm
      rw [e1, e2, e3]
      exact p1ky_xiR hξ hz'
  · have t := p1ky_nkM D₂ G₂ hF.I2 k' hw (p1ky_at2C hξ w (d2 w)) fun z hz =>
      p1ky_at2B hξ (by linarith) (d1 z (hh z hz))
    have e : p1bucMf a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁)))
        (p1bucOm (p1ccEt2 C (p1ccPB h1 x₁)) (p1bucI2 F)) w = p1byCmp 2 Q w :=
      ((p1ky_congrM L.half₂ L.len₂ hw (p1buc9_v2C x₁ F _ (p1ccUx_PB_inr h1 x₁) w)
        fun z hz => p1buc9_v2B h1 x₁ F (by linarith)).2).trans (hQ.C w hw)
    have t' : P1kwTwAt S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inr w)) w
      (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) w)
      (p1bucMf a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁)))
        (p1bucOm (p1ccEt2 C (p1ccPB h1 x₁)) (p1bucI2 F)) w) (M' w) := t
    rw [e, p1ky_m2M h1 x₁ L hw, ← kC w hw] at t'
    exact t'

end Key

end Xi

end GWMemoir
