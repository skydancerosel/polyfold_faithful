import GWMemoir.P1Kw12

/-!
# The two relations over a nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

The notation is that of `GWMemoir.P1Kw12`.  `F` is a pair of forms along `(id, e₂)`, the fibre
coordinate of the bundle over `W`; `ξ` is the form along the centre `u` related to it by
`GWMemoir.P1kwTwAt`.

* `P1kwHats`: the hat glueing of `ξ`, for `a = 0` and `a ≠ 0`; `P1kwSt.exists_xi`, **`P1kwSt.exists_hats`**;
* **`P1kwGp.twG`**: it is related to the form of `F` along `⊕_a W_{x₁}`;
* **`P1kwSt.rel_direct`**: for `dM_T Ω = Γ(⊕_a u, ⊕_a exp_u η) ⊕̂_a ξ` the forms `Ω` and `F` satisfy
  the relation `GWMemoir.P1kwRel` with the coefficient `f`;
* **`P1kwSt.rel_reverse`**: the same in the other direction, with the coefficient `f'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open GWMemoir.Neck (glLength glTwist stdCutoff)

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The hat glueing of `ξ`** as a pair of forms on the two spheres. -/
structure P1kwHats (ψ : OpenPartialHomeomorph S2 E2) (a : ℂ) (u : twoSpheres.S → S2)
    (ξ : Form E2 twoSpheres) (ΞP ΞM : Form E2 sphere3) : Prop where
  zero : a = 0 → ΞP = zwSide Sum.inl ξ ∧ ΞM = zwSide Sum.inr ξ
  ne : a ≠ 0 → P1kwHat ψ a u ξ ΞP ∧ ΞM = zwPull (t4kI a) ΞP

/-- Forms along `exp(η)` depend on `η` through its values. -/
lemma p1kw_Om_congr {η η' : Section E2 twoSpheres} (F : Form E2 twoSpheres) {y : twoSpheres.S}
    (h : p1bxPre η y = p1bxPre η' y) : p1bucOm η F y = p1bucOm η' F y := by
  have e : η y = η' y := p1np_pre_inj h
  rcases y with y | y
  · change (p1bu1M η y).comp _ = (p1bu1M η' y).comp _
    unfold p1bu1M
    rw [e]
  · change (p1bxKM η y).comp _ = (p1bxKM η' y).comp _
    unfold p1bxKM
    rw [h]

/-- **A pair of forms along `(id, e₂)` which is anti-linear at every point**, the nodal points
included. -/
structure P1kwFull (F : Form E2 twoSpheres) : Prop where
  inl : ∀ z : S2, F (Sum.inl z) ∈ sphere3.antiLinearForms jStd z z
  inr : ∀ w : S2, F (Sum.inr w) ∈ sphere3.antiLinearForms jStd (pt 2 : S2) w

lemma P1kwFull.off {F : Form E2 twoSpheres} (h : P1kwFull F) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) :=
  p1bvc_anti2.2 ⟨fun z _ => h.inl z, fun w _ => p1bvc_anti_pt.1 (h.inr w)⟩

/-- The representative of a form does not see the values at the nodal points. -/
lemma p1kw_formRep_off {m : ℕ} {X : NodalSurface m} {u : X.S → S2}
    {A : SectionAtlas (E := E2) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (hp : ∀ j x, ∀ p ∈ X.nodes, X.polar (A.hol j) x ∉ p) {ξ ξ' : Form E2 X}
    (e : ∀ x, (∀ q ∈ X.nodes, x ∉ q) → ξ' x = ξ x) {v : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep ξ v) : IsFormRep ξ' v := by
  have e1 : ∀ i d k, formDiscRep A i d k ξ' = formDiscRep A i d k ξ := fun i d k => by
    funext p
    by_cases hp : discCut p = 0
    · simp [formDiscRep, hp]
    · have hoff := A.disc_avoid i p (discD_of_discCut_ne hp)
      simp only [formDiscRep, formAt]
      rw [e _ hoff]
  have e2 : ∀ j k, formNeckRep A j k ξ' = formNeckRep A j k ξ := fun j k => by
    funext x
    simp only [formNeckRep, NodalSurface.formInPolar]
    rw [e _ (hp j x)]
  exact ⟨fun i d k => by rw [e1]; exact hr.1 i d k, fun j k => by rw [e2]; exact hr.2 j k⟩

open Classical in
/-- **The values at the nodal points** may be set to `0`. -/
theorem p1kw_reset (C : NTChart sphTree2 ntCentre2) {F : Form E2 twoSpheres}
    (h : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    {v : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (F : Form E2 sphTree2.X) v) :
    ∃ F' : Form E2 twoSpheres, P1kwFull F' ∧ IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (F' : Form E2 sphTree2.X) v ∧
      (∀ z : S2, z ≠ pt 2 → F' (Sum.inl z) = F (Sum.inl z)) ∧
      ∀ w : S2, w ≠ pt 2 → F' (Sum.inr w) = F (Sum.inr w) := by
  let F' : Form E2 twoSpheres := fun x => if ∃ q ∈ twoSpheres.nodes, x ∈ q then 0 else F x
  have e : ∀ x : S2 ⊕ S2, (∀ q ∈ sphTree2.X.nodes, (x : sphTree2.X.S) ∉ q) → F' x = F x :=
    fun x hx => if_neg fun ⟨q, hq, hxq⟩ => (p1bv_node_iff x).1 hx q hq hxq
  have e1 : ∀ z : S2, z ≠ pt 2 → F' (Sum.inl z) = F (Sum.inl z) := fun z hz =>
    e _ ((p1bv_node_iff _).2 (zx_off_nodes (b := true) hz))
  have e2 : ∀ z : S2, z ≠ pt 2 → F' (Sum.inr z) = F (Sum.inr z) := fun z hz =>
    e _ ((p1bv_node_iff _).2 (zx_off_nodes (b := false) hz))
  have z1 : F' (Sum.inl (pt 2)) = 0 := if_pos ⟨_, mem_singleton _, Sym2.mem_mk_left _ _⟩
  have z2 : F' (Sum.inr (pt 2)) = 0 := if_pos ⟨_, mem_singleton _, Sym2.mem_mk_right _ _⟩
  obtain ⟨a1, a2⟩ := p1bvc_anti2.1 h
  refine ⟨F', ⟨fun z => ?_, fun w => ?_⟩, ?_, e1, e2⟩
  · by_cases hz : z = pt 2
    · rw [hz, z1]; exact Submodule.zero_mem _
    · rw [e1 z hz]; exact a1 z hz
  · by_cases hz : w = pt 2
    · rw [hz, z2]; exact Submodule.zero_mem _
    · rw [e2 w hz]; exact p1bvc_anti_pt.2 (a2 w hz)
  · exact p1kw_formRep_off (X := sphTree2.X) (A := C.ntAtlas)
      (SphTree.ntPolar_offNode sphTree2 C.hA C.hG) e hr

/-- **Every vector of the fibre is represented by a pair which is anti-linear at every point.** -/
theorem p1kw_exists_full (C : NTChart sphTree2 ntCentre2) (w : (ntFib C) 0) :
    ∃ F : Form E2 twoSpheres, P1kwFull F ∧ IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (F : Form E2 sphTree2.X) w.1 := by
  obtain ⟨F, h1, h2⟩ := (ntFib_mem_iff C 0 w.1).1 w.2
  rw [(fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).toBase_zero] at h2
  obtain ⟨F', h3, h4, -⟩ := p1kw_reset C h1 h2
  exact ⟨F', h3, h4⟩

/-- The pair of forms along `exp(η)` is anti-linear. -/
lemma P1kwFull.Om {F : Form E2 twoSpheres} (h : P1kwFull F) (η : Section E2 twoSpheres) :
    (∀ z : S2, p1bucOm η F (Sum.inl z) ∈ sphere3.antiLinearForms jStd (p1bxPre η (Sum.inl z)) z) ∧
      ∀ w : S2, p1bucOm η F (Sum.inr w) ∈
        sphere3.antiLinearForms jStd (p1bxPre η (Sum.inr w)) w := by
  refine ⟨fun z => p1kw_anti_iff.2 fun v => ?_, fun w => p1kw_anti_iff.2 fun v => ?_⟩
  · have k1 : jStdMap (p1bxPre η (Sum.inl z)) (p1bu1M η z (F (Sum.inl z) v)) =
        p1bu1M η z (jStdMap z (F (Sum.inl z) v)) :=
      (congrArg (fun T : E2 →L[ℝ] E2 => T (F (Sum.inl z) v))
        (p1NLoc.transport_comp_J jStd z (η (Sum.inl z)))).symm
    refine k1.trans ?_
    rw [p1kw_anti_iff.1 (h.inl z) v, map_neg]
    rfl
  · refine (p1bx13_tcc_J (p1bxPre_inr_source η w) (F (Sum.inr w) v)).trans ?_
    have k2 : p1ncJ0 (F (Sum.inr w) v) = jStdMap (pt 2 : S2) (F (Sum.inr w) v) :=
      (p1ncg_j_pt _).symm
    rw [k2, p1kw_anti_iff.1 (h.inr w) v, map_neg]
    rfl

section Rel

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {X : P1kwG} {T : P1hdTw twoSpheres}
  {ψ : OpenPartialHomeomorph S2 E2} {y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
  {S ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2} (H : P1kwSt C hA hD X T ψ y₀ S ε f f')

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "c₀" => T.c (Sum.inl (pt 2 : S2))
local notation "𝐍" => p1kwN0 C hA hD T ψ y₀
local notation "𝐮" => p1kwU C hA hD T y₀

variable (C hA hD T ψ y₀ S) in
/-- **`ξ` is related to `F`** along the centre. -/
structure P1kwXi (F ξ : Form E2 twoSpheres) : Prop where
  inl : ∀ z : S2, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inl z)) z
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inl z))
    (p1bucOm (p1NEta hA C.δ C.h0 C.hmono hD y₀) F (Sum.inl z)) (ξ (Sum.inl z))
  inr : ∀ w : S2, P1kwTwAt S (p1kwN0 C hA hD T ψ y₀) (T.c (Sum.inr w)) w
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inr w))
    (p1bucOm (p1NEta hA C.δ C.h0 C.hmono hD y₀) F (Sum.inr w)) (ξ (Sum.inr w))

/-- Height above `S` is at least `1/2`. -/
lemma p1kw_ht_half (hS : 2 ≤ S) {z : S2} (hz : p1nnHs S < p1nsHt z) : 1 / 2 ≤ p1nsHt z := by
  linarith [p1bx11_Hs1.trans (p1nnHs_mono' (show (1 : ℝ) ≤ S by linarith))]

include H in
/-- **The form along the centre exists.** -/
theorem P1kwSt.exists_xi {F : Form E2 twoSpheres} (hF : P1kwFull F) :
    ∃ ξ, P1kwXi C hA hD T ψ y₀ S F ξ := by
  have h1 : 1 ≤ S := by linarith [H.two]
  obtain ⟨o1, o2⟩ := hF.Om (ηA y₀)
  choose g₁ k₁ using fun z : S2 => P1kwTwAt.exists_xi (N := 𝐍) (c := T.c (Sum.inl z)) h1 (o1 z)
    fun hz => p1bxPre_inl_source _ (p1kw_ht_half H.two hz)
  choose g₂ k₂ using fun z : S2 => P1kwTwAt.exists_xi (N := 𝐍) (c := T.c (Sum.inr z)) h1 (o2 z)
    fun _ => p1bxPre_inr_source _ z
  exact ⟨p1byTwo g₁ g₂, k₁, k₂⟩

include H in
/-- **The hat glueing exists.** -/
theorem P1kwSt.exists_hats {F ξ : Form E2 twoSpheres} (hx : P1kwXi C hA hD T ψ y₀ S F ξ) {a : ℂ}
    (ha : ‖a‖ < 1 / 2) (hR : a ≠ 0 → 2 * S + 8 ≤ glLength a) :
    ∃ ΞP ΞM, P1kwHats ψ a 𝐮 ξ ΞP ΞM := by
  by_cases h : a = 0
  · exact ⟨_, _, fun _ => ⟨rfl, rfl⟩, fun h' => absurd h h'⟩
  · obtain ⟨r, hn⟩ := H.nb
    obtain ⟨Ξ, hΞ⟩ := hn.exists_hat (ξ := ξ) ⟨h, ha⟩ (hR h) (fun y => (hx.inl y).anti)
      fun y => (hx.inr y).anti
    exact ⟨Ξ, _, fun h' => absurd h' h, fun _ => ⟨hΞ, rfl⟩⟩

variable {a : ℂ} {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
  (G : P1kwGp C hA hD X T ψ y₀ S ε a x₁ x₂)

include H G in
/-- **The hat glueing of `ξ` is related to the form of `F` along `⊕_a W_{x₁}`.** -/
theorem P1kwGp.twG {F ξ : Form E2 twoSpheres} (hx : P1kwXi C hA hD T ψ y₀ S F ξ)
    {ΞP ΞM : Form E2 sphere3} (h : P1kwHats ψ a 𝐮 ξ ΞP ΞM) :
    P1kwTwG S 𝐍 T a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) ΞP ΞM := by
  by_cases h0 : a = 0
  · obtain ⟨e1, e2⟩ := h.zero h0
    refine ⟨fun z _ => ?_, fun w _ => ?_, fun h' => absurd h0 h'⟩
    · have e : p1NPre p1NLoc (ηA x₁) (Sum.inl z) = p1NPre p1NLoc (ηA y₀) (Sum.inl z) :=
        G.farP z (Or.inl h0)
      rw [p1buc6_mfar (Or.inl h0), p1buc6_far (Or.inl h0), e, p1kw_Om_congr F e, e1]
      exact hx.inl z
    · have e : p1bxPre (ηA x₁) (Sum.inr w) = p1bxPre (ηA y₀) (Sum.inr w) :=
        G.farM w (Or.inl h0)
      rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ w) (Or.inl h0),
        p1buc6_far' G.half (p1bxPre_inr_source _ w) (Or.inl h0), e, p1kw_Om_congr F e, e2]
      exact hx.inr w
  · obtain ⟨e1, e2⟩ := h.ne h0
    obtain ⟨r, hn⟩ := H.nb
    have k1 : ∀ (η : Section E2 twoSpheres) (y : S2), p1nnHs S < p1nsHt y → ∀ v,
        p1bxTo (p1bxPre η (Sum.inl y)) (p1bucOm η F (Sum.inl y) v) =
          p1bxTo y (F (Sum.inl y) v) := fun η y hy v =>
      congrArg (fun T : E2 →L[ℝ] E2 => T (F (Sum.inl y) v))
        (p1buc6_To_M η (p1kw_ht_half H.two hy))
    have k2 : ∀ (η : Section E2 twoSpheres) (y : S2), ∀ v,
        p1bxTo (p1bxPre η (Sum.inr y)) (p1bucOm η F (Sum.inr y) v) = F (Sum.inr y) v :=
      fun η y v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1buc6_To_KM η y (F (Sum.inr y)))
    rw [e2]
    exact p1kw_glue hn ⟨h0, G.half⟩ (G.len h0) (W₀ := p1bxPre (ηA y₀)) (Φ₀ := p1bucOm (ηA y₀) F)
      (fun _ => rfl) (fun _ => rfl) hx.inl hx.inr
      (fun z hz => p1bxPre_inl_source _ (p1kw_ht_half H.two hz))
      (fun z _ => p1bxPre_inr_source _ z) (fun z => p1bxPre_inr_source _ z) (G.glP h0) (G.glM h0)
      (fun y hy => p1kw_Om_congr F hy) (fun y hy => p1kw_Om_congr F hy)
      (fun y hy v => (k1 _ y hy v).trans (k1 _ y hy v).symm)
      (fun y _ v => (k2 _ y v).trans (k2 _ y v).symm) e1

/-! ## 3. The relation in the first direction -/

variable (C hA hD T y₀) in
/-- `dM⁻¹ Γ dM` between the values at the centre and nearby values, on the first sphere. -/
def p1kwKP (E : P1kwEn) (r : S2 × S2) : E3 →L[ℝ] E3 :=
  p1kwKh E (T.c (Sum.inl r.1))
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inl r.1)) r.2

variable (C hA hD T y₀) in
/-- The same on the second sphere. -/
def p1kwKM (E : P1kwEn) (r : S2 × S2) : E3 →L[ℝ] E3 :=
  p1kwKh E (T.c (Sum.inr r.1))
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inr r.1)) r.2

variable (C hA hD T y₀) in
/-- The maps in the other direction, on the first sphere. -/
def p1kwLP (E : P1kwEn) (r : S2 × S2) : E3 →L[ℝ] E3 :=
  p1kwKh E (T.c (Sum.inl r.1)) r.2
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inl r.1))

variable (C hA hD T y₀) in
/-- The same on the second sphere. -/
def p1kwLM (E : P1kwEn) (r : S2 × S2) : E3 →L[ℝ] E3 :=
  p1kwKh E (T.c (Sum.inr r.1)) r.2
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inr r.1))

variable (C hA hD y₀) in
/-- The values at the centre, on the first sphere. -/
def p1kwZP (r : S2 × S2) : S2 := p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inl r.1)

variable (C hA hD y₀) in
/-- The values at the centre, on the second sphere. -/
def p1kwZM (r : S2 × S2) : S2 := p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) (Sum.inr r.1)

lemma p1kw_PS_ht {p : ℝ × ℝ} (h : S < p.1) : p1nnHs S < p1nsHt (zyPS p) := by
  rw [p1bx17_ht_PS]; exact p1nnHs_strictMono h

lemma p1kw_Th_mem (z : S2) : p1bxTh (S + 1) z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

include H G in
/-- **The relation in the first direction**: `dM_T Ω = Γ(M_T ⊕_a W_{x₁}, M_T ⊕_a W_{x₂}) Ξ`. -/
theorem P1kwSt.rel_direct {F : Form E2 twoSpheres} {ΞP ΞM ΩP ΩM : Form E2 sphere3}
    (t : P1kwTwG S 𝐍 T a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) ΞP ΞM)
    (hP : ∀ z ∈ p1bxWp a, ((p1MobAut (T.c (Sum.inl z))).d (p1bucPm a (p1bxPre (ηA x₂)) z)).comp
      (ΩP z) = (X.fw.G (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z))
        (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z))).comp (ΞP z))
    (hM : ∀ w ∈ p1bxWm a, ((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp
      (ΩM w) = (X.fw.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))
        (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w))).comp (ΞM w))
    (hc : a ≠ 0 → ΩM = zwPull (t4kI a) ΩP) :
    P1kwRel S f (p1kwKP C hA hD T y₀ X.fw) (p1kwKM C hA hD T y₀ X.fw) (p1kwZP C hA hD y₀) Prod.snd
      (p1kwZM C hA hD y₀) Prod.snd a (ηA x₁) (ηA x₂) (ηA x₂) F ΩP ΩM := by
  obtain ⟨r, hn⟩ := H.nb
  have dP := fun z hz => (t.P z hz).direct X.fw (G.dP z hz) (hP z hz)
  have dM := fun z hz => (t.M z hz).direct X.fw (G.dM z hz) (hM z hz)
  refine ⟨fun z hz => (dP z hz).1, fun w hw => (dM w hw).1, fun z hz => ?_, fun w hw => ?_,
    fun p hp hSp => ?_, fun p hp hSp => ?_, hc⟩
  · have hl := G.low z hz
    have e := G.farP z hl
    have k := (dP z (hl.imp_right fun h => by rw [h]; exact one_ne_zero)).2.1 (Or.inl hz)
    rw [p1buc6_mfar hl, p1buc6_mfar hl, ← p1buc6_WP G.half] at k
    refine ⟨_, ⟨e.symm, rfl, fun v => ?_⟩, k⟩
    have k' := p1kwKh_incD X.fw (T.c (Sum.inl z)) (p1bxPre (ηA x₁) (Sum.inl z))
      (p1bxPre (ηA x₂) (Sum.inl z)) v
    refine Eq.trans ?_ k'
    change p1kwKh _ _ (p1bxPre (ηA y₀) (Sum.inl z)) _ _ = _
    rw [← e]
  · have hl := G.low' w hw
    have e := G.farM w hl
    have k := (dM w (hl.imp_right fun h => by rw [h]; exact zero_ne_one)).2.1 (Or.inl hw)
    rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ w) hl,
      p1buc6_mfar' G.half (p1bxPre_inr_source _ w) hl, ← p1buc6_WM G.half] at k
    refine ⟨_, ⟨e.symm, rfl, fun v => ?_⟩, k⟩
    have k' := p1kwKh_incD X.fw (T.c (Sum.inr w)) (p1bxPre (ηA x₁) (Sum.inr w))
      (p1bxPre (ηA x₂) (Sum.inr w)) v
    refine Eq.trans ?_ k'
    change p1kwKh _ _ (p1bxPre (ηA y₀) (Sum.inr w)) _ _ = _
    rw [← e]
  · have hh := p1kw_PS_ht hSp
    obtain ⟨s1, n1⟩ := G.rg₁.P _ hp hh
    obtain ⟨s2, n2⟩ := G.rg₂.P _ hp hh
    have k := (dP _ hp).2.2 p rfl hSp s1 s2
    rw [(hn.tw _ hh).1, ← H.eq _ _ n1 n2 _ (p1kw_Th_mem _), ← p1buc6_WP G.half] at k
    exact k
  · have hh := p1kw_PS_ht hSp
    obtain ⟨s1, n1⟩ := G.rg₁.M _ hp hh
    obtain ⟨s2, n2⟩ := G.rg₂.M _ hp hh
    have k := (dM _ hp).2.2 p rfl hSp s1 s2
    rw [(hn.tw _ hh).2, ← H.eq _ _ n1 n2 _ (p1kw_Th_mem _), ← p1buc6_WM G.half] at k
    exact k

/-! ## 4. The relation in the second direction -/

include H G in
/-- The conditions for the inversion of `Q ↦ Ξ`. -/
lemma P1kwSt.invP {z : S2} (hz : z ∈ p1bxWp a) (hh : p1nnHs S < p1nsHt z) :
    p1bucPm a (p1bxPre (ηA x₁)) z ∈ (φp).source ∧
      IsUnit (p1kwAr 𝐍 (p1bxTh (S + 1) z) (φp (p1bucPm a (p1bxPre (ηA x₁)) z))) :=
  ⟨(G.rg₁.P z hz hh).1, (H.eq' _ _ (G.rg₁.P z hz hh).2 (G.rg₁.P z hz hh).2 _ (p1kw_Th_mem _)).1⟩

include H G in
lemma P1kwSt.invM {w : S2} (hw : w ∈ p1bxWm a) (hh : p1nnHs S < p1nsHt w) :
    p1bucMm a (p1bxPre (ηA x₁)) w ∈ (φp).source ∧
      IsUnit (p1kwAr 𝐍 (p1bxTh (S + 1) w) (φp (p1bucMm a (p1bxPre (ηA x₁)) w))) :=
  ⟨(G.rg₁.M w hw hh).1, (H.eq' _ _ (G.rg₁.M w hw hh).2 (G.rg₁.M w hw hh).2 _ (p1kw_Th_mem _)).1⟩

include H G in
/-- **A pair of forms `Ξ^±` along `M_T ⊕_a W_{x₁}` comes from a pair `Q^±` along `⊕_a W_{x₁}`.** -/
theorem P1kwSt.exists_QQ {ΞP ΞM : Form E2 sphere3}
    (h₁ : ∀ z ∈ p1bxWp a, ΞP z ∈ sphere3.antiLinearForms jStd
      (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z)) z)
    (h₂ : ∀ w ∈ p1bxWm a, ΞM w ∈ sphere3.antiLinearForms jStd
      (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w)) w)
    (hc : a ≠ 0 → ΞM = zwPull (t4kI a) ΞP) : ∃ QP QM : Form E2 sphere3,
      (∀ z ∈ p1bxWp a, P1kwTwAt S 𝐍 (T.c (Sum.inl z)) z (p1bucPm a (p1bxPre (ηA x₁)) z)
        (QP z) (ΞP z)) ∧
      (∀ w ∈ p1bxWm a, P1kwTwAt S 𝐍 (T.c (Sum.inr w)) w (p1bucMm a (p1bxPre (ηA x₁)) w)
        (QM w) (ΞM w)) ∧ (a ≠ 0 → QM = zwPull (t4kI a) QP) := by
  classical
  have hS1 : 1 ≤ S := by linarith [H.two]
  have e₁ : ∀ z : S2, ∃ Q : E2 →L[ℝ] E2, z ∈ p1bxWp a → P1kwTwAt S 𝐍 (T.c (Sum.inl z)) z
      (p1bucPm a (p1bxPre (ηA x₁)) z) Q (ΞP z) := fun z => by
    by_cases hz : z ∈ p1bxWp a
    · obtain ⟨Q, hQ⟩ := P1kwTwAt.exists_Q hS1 (h₁ z hz) (H.invP G hz)
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hz⟩
  have e₂ : ∀ z : S2, ∃ Q : E2 →L[ℝ] E2, z ∈ p1bxWm a → P1kwTwAt S 𝐍 (T.c (Sum.inr z)) z
      (p1bucMm a (p1bxPre (ηA x₁)) z) Q (ΞM z) := fun z => by
    by_cases hz : z ∈ p1bxWm a
    · obtain ⟨Q, hQ⟩ := P1kwTwAt.exists_Q hS1 (h₂ z hz) (H.invM G hz)
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose q₁ k₁ using e₁
  choose q₂ k₂ using e₂
  by_cases h0 : a = 0
  · exact ⟨q₁, q₂, k₁, k₂, fun h => absurd h0 h⟩
  have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
  obtain ⟨r, hn⟩ := H.nb
  let QP : Form E2 sphere3 := fun z => if z ∈ p1bxWp a then q₁ z else zwPull (t4kI a) q₂ z
  refine ⟨QP, zwPull (t4kI a) QP, fun z hz => ?_, fun w hw => ?_, fun _ => rfl⟩
  · rw [show QP z = q₁ z from if_pos hz]; exact k₁ z hz
  · by_cases hI : t4kI a w ∈ p1bxWp a
    · have z0 : zyB a (t4kI a w) ≠ 0 := hI.resolve_left h0
      have z1 : zyB a (t4kI a w) ≠ 1 := hw.resolve_left h0
      obtain ⟨p, hp, l1, l2, l3, l4, -⟩ := hn.mid ha (G.len h0) z0 z1
      have hw' : w = zyPS (glLength a + 2 - p.1, glTwist a - p.2) := by
        rw [← zyI_PS ha p, hp, t4kI_invol ha]
      have l5 : p1nnHs S < p1nsHt w := by rwa [t4kI_invol ha] at l4
      have k := k₁ _ hI
      rw [(hn.tw _ l3).1] at k
      rw [(hn.tw _ l5).2, hc h0]
      have e : QP (t4kI a w) = q₁ (t4kI a w) := if_pos hI
      rw [← e] at k
      have em : p1bucMm a (p1bxPre (ηA x₁)) w = p1bucPm a (p1bxPre (ηA x₁)) (t4kI a w) := by
        rw [p1buc6_Mm1 h0, p1buc6_Pm1 h0]
      rw [em]
      rw [hw'] at k ⊢
      exact k.flip ha (by simp only; linarith) (by simp only; linarith)
    · have e : zwPull (t4kI a) QP w = q₂ w := by
        have e1 : QP (t4kI a w) = zwPull (t4kI a) q₂ (t4kI a w) := if_neg hI
        refine Eq.trans ?_ (congrFun (zwPull_I_I ha q₂) w)
        exact congrArg (fun L : E2 →L[ℝ] E2 =>
          L.comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2)) e1
      rw [e]; exact k₂ w hw

include H G in
/-- **The relation in the second direction**: `Ξ = Γ⁻¹ dM_T Ω` with `Ω` the form of `F'` along
`⊕_a W_{x₂}`. -/
theorem P1kwSt.rel_reverse {F' : Form E2 twoSpheres} {ΞP ΞM QP QM : Form E2 sphere3}
    (t₁ : ∀ z ∈ p1bxWp a, P1kwTwAt S 𝐍 (T.c (Sum.inl z)) z (p1bucPm a (p1bxPre (ηA x₁)) z)
      (QP z) (ΞP z))
    (t₂ : ∀ w ∈ p1bxWm a, P1kwTwAt S 𝐍 (T.c (Sum.inr w)) w (p1bucMm a (p1bxPre (ηA x₁)) w)
      (QM w) (ΞM w))
    (hP : ∀ z ∈ p1bxWp a, ΞP z = (X.inv.G (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z))
      (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z))).comp
        (((p1MobAut (T.c (Sum.inl z))).d (p1bucPm a (p1bxPre (ηA x₂)) z)).comp
          (p1bxWP a (ηA x₂) F' z)))
    (hM : ∀ w ∈ p1bxWm a, ΞM w = (X.inv.G (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w))
      (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w))).comp
        (((p1MobAut (T.c (Sum.inr w))).d (p1bucMm a (p1bxPre (ηA x₂)) w)).comp
          (p1bxWM a (ηA x₂) F' w)))
    (hc : a ≠ 0 → QM = zwPull (t4kI a) QP) :
    P1kwRel S f' (p1kwLP C hA hD T y₀ X.inv) (p1kwLM C hA hD T y₀ X.inv) Prod.snd
      (p1kwZP C hA hD y₀) Prod.snd (p1kwZM C hA hD y₀) a (ηA x₂) (ηA x₁) (ηA x₂) F' QP QM := by
  obtain ⟨r, hn⟩ := H.nb
  have dP := fun z hz => (t₁ z hz).reverse X.inv (hP z hz)
  have dM := fun z hz => (t₂ z hz).reverse X.inv (hM z hz)
  refine ⟨fun z hz => (t₁ z hz).antiQ, fun w hw => (t₂ w hw).antiQ, fun z hz => ?_, fun w hw => ?_,
    fun p hp hSp => ?_, fun p hp hSp => ?_, hc⟩
  · have hl := G.low z hz
    have e := G.farP z hl
    have k := (dP z (hl.imp_right fun h => by rw [h]; exact one_ne_zero)).1 (Or.inl hz)
    rw [p1buc6_mfar hl, p1buc6_mfar hl] at k
    refine ⟨_, ⟨rfl, e.symm, fun v => ?_⟩, k⟩
    have k' := p1kwKh_incD X.inv (T.c (Sum.inl z)) (p1bxPre (ηA x₂) (Sum.inl z))
      (p1bxPre (ηA x₁) (Sum.inl z)) v
    refine Eq.trans ?_ k'
    change p1kwKh _ _ _ (p1bxPre (ηA y₀) (Sum.inl z)) _ = _
    rw [← e]
  · have hl := G.low' w hw
    have e := G.farM w hl
    have k := (dM w (hl.imp_right fun h => by rw [h]; exact zero_ne_one)).1 (Or.inl hw)
    rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ w) hl,
      p1buc6_mfar' G.half (p1bxPre_inr_source _ w) hl] at k
    refine ⟨_, ⟨rfl, e.symm, fun v => ?_⟩, k⟩
    have k' := p1kwKh_incD X.inv (T.c (Sum.inr w)) (p1bxPre (ηA x₂) (Sum.inr w))
      (p1bxPre (ηA x₁) (Sum.inr w)) v
    refine Eq.trans ?_ k'
    change p1kwKh _ _ _ (p1bxPre (ηA y₀) (Sum.inr w)) _ = _
    rw [← e]
  · have hh := p1kw_PS_ht hSp
    obtain ⟨s1, n1⟩ := G.rg₁.P _ hp hh
    obtain ⟨s2, n2⟩ := G.rg₂.P _ hp hh
    have q := H.eq' _ _ n2 n1 _ (p1kw_Th_mem (S := S) (zyPS p))
    have k := (dP _ hp).2 p rfl hSp s1 s2 q.1
    rw [(hn.tw _ hh).1, ← q.2] at k
    exact k
  · have hh := p1kw_PS_ht hSp
    obtain ⟨s1, n1⟩ := G.rg₁.M _ hp hh
    obtain ⟨s2, n2⟩ := G.rg₂.M _ hp hh
    have q := H.eq' _ _ n2 n1 _ (p1kw_Th_mem (S := S) (zyPS p))
    have k := (dM _ hp).2 p rfl hSp s1 s2 q.1
    rw [(hn.tw _ hh).2, ← q.2] at k
    exact k

end Rel

end GWMemoir
