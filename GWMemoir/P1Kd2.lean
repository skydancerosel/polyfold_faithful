import GWMemoir.P1Kd1

/-!
# The bundle over a chart at a twisted centre on the chain and the bundles over the smooth charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

Every chart at a twisted centre on the chain `A – B – C` is compared with every smooth chart, with
the forms; only objects without nodes occur.

* `p1kd_repAt`: the forms of the chart at `a₁, a₂ ≠ 0`, on the sphere;
* `p1kd_tw_core`, **`p1kd_twC`**: the object of the twisted chart and its forms are the change of
  those without twist by the family of Möbius maps `c(a₁, a₂)`;
* `p1kd_hvU`, **`p1kd_hvC`**: the two fibre maps at a glued point, without and with twist;
* `p1kdB`, `p1kd_toB`, `p1kd_good`: the bundle chart over the retract;
* **`p1kd_Csm`**: the bundles are comparable at every pair of isomorphic objects, for all smooth
  centres, weights and radii.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Realisations along equal objects and maps -/

section Eq

variable {L : Type 1} [Zero L] {g : L} {J : L → L}

/-- The relation along equal stable maps. -/
lemma p1kd_obj_rep {n k : ℕ} {d : ℝ} {α β : StableMap omS2 n k d} (e : α = β)
    (P : P1htReal L g J β.dom β.u) (v : L) {ζ : Form E2 α.dom} {ζ₀ : Form E2 β.dom}
    (hz : HEq ζ ζ₀) : (p1hzObj e P).Rep v ζ ↔ P.Rep v ζ₀ := by
  subst e; cases eq_of_heq hz; rfl

/-- The relation along equal maps. -/
lemma p1kd_map_rep {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (e : u = u')
    (P : P1htReal L g J X u) (v : L) (ζ : Form E2 X) : (p1hzMap e P).Rep v ζ ↔ P.Rep v ζ := by
  subst e; rfl

end Eq

/-! ## 2. Two objects on the sphere -/

section Core

/-- **Two objects on the sphere with the same marked points**, with maps `U` and `V = M_c(U)` and
forms related by the derivatives of the Möbius maps. -/
theorem p1kd_tw_core {L : Type 1} {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} {d : ℝ} {U V : S2 → S2} {w : Fin 3 → S2} {hw : Injective w} {h3 : 3 ≤ 3}
    {hr : P1NRegSa a ha0 ha U} {har : P1NAreaSa a ha0 ha U}
    {hr' : P1NRegSa a' ha0' ha' V} {har' : P1NAreaSa a' ha0' ha' V} {α α' : StableMap omS2 3 3 d}
    (hα : α = p1NObjSphM ha0 ha d U w hw h3 hr har)
    (hα' : α' = p1NObjSphM ha0' ha' d V w hw h3 hr' har')
    {Rp : L → Form E2 α.dom → Prop} {Rp' : L → Form E2 α'.dom → Prop}
    {P P' : L → Form E2 sphere3 → Prop}
    (hP : ∀ v ζ (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ → (Rp v ζ ↔ P v ζ₀))
    (hP' : ∀ v ζ (ζ₀ : Form E2 sphere3), HEq ζ ζ₀ → (Rp' v ζ ↔ P' v ζ₀)) {c : S2 → p1Conf3}
    (hVU : ∀ y, V y = p1Mob (c y) (U y))
    (hPQ : ∀ v (ζ ζ' : Form E2 sphere3),
      (∀ y : S2, ζ' y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (U y)).comp (ζ y)) →
        (P' v ζ' ↔ P v ζ))
    (W : p1Conf3) (hW : ∀ i, p1Pt W i = w i) (M : S2D) (hM : ∀ y, M y = p1Mob W y)
    {C C' : P1ggCentre} {z : C.W 0} {z' : C'.W 0} (hz : ∀ y, p1hsU C z y = U (M y))
    (hz' : ∀ y, p1hsU C' z' y = V (M y)) :
    P1kbTw (L := L) α α' Rp Rp' (fun y => c (M y)) z z' := by
  subst hα hα'
  let φ : (p1NObjSphM ha0 ha d U w hw h3 hr har).dom.Iso sphere3 :=
    p1nstDomIso (w := w) (hw := hw) W hW
  have hφ : ∀ y : S2, φ.symm.φ y = M y := fun y => (hM y).symm
  refine ⟨φ, φ, fun y => ?_, fun y => ?_, fun y => ?_, fun v ζ ζ' e => ?_⟩
  · exact (hz y).trans (congrArg U (hφ y).symm)
  · exact (hz' y).trans (congrArg V (hφ y).symm)
  · rw [hz, hz', hVU]
  · refine (hP' v ζ' ζ' HEq.rfl).trans (Iff.trans ?_ (hP v ζ ζ HEq.rfl).symm)
    refine hPQ v ζ ζ' fun y => ?_
    have e1 : ∀ ξ : Form E2 sphere3, (φ.symm.pullbackForm ξ : Form E2 sphere3) = zwPull M ξ :=
      fun ξ => p1bvg_pull_eq hφ ξ
    have e2 : zwPull M ζ' = p1kbPush (fun y => c (M y)) (p1hsU C z) (zwPull M ζ) :=
      (e1 ζ').symm.trans (e.trans (congrArg _ (e1 ζ)))
    have e3 := congrFun e2 (M.symm y)
    have hy : M (M.symm y) = y := M.apply_symm_apply y
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w', hw'⟩ : ∃ w', mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w' = w :=
      (M.mfderivToContinuousLinearEquiv (by simp) (M.symm y)).surjective w
    have e4 := congrArg (fun T : E2 →L[ℝ] E2 => T w') e3
    change ζ' (M (M.symm y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w') =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c (M (M.symm y)))) (p1hsU C z (M.symm y))
        (ζ (M (M.symm y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (M.symm y) w')) at e4
    have e5 : p1hsU C z (M.symm y) = U y := (hz _).trans (congrArg U hy)
    have key : ∀ (q r u₀ : S2) (x : E2), q = y → r = y → u₀ = U y →
        ζ' r x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c q)) u₀ (ζ r x) →
        ζ' y x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (U y) (ζ y x) := by
      rintro q r u₀ x rfl rfl rfl h; exact h
    rw [hw'] at e4
    exact key _ _ _ w hy hy e5 e4

end Core

/-! ## 3. The twisted chart and the chart without twist -/

section Tw

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

local notation "β₀" => isCutoff_stdCutoff
local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)

section Pt

variable (q : p1hhO C isCutoff_stdCutoff D) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0)

include h₁ in
lemma p1kd_mem₁ : q.1.1.1 ∈ t4kΛ := ⟨h₁, p1hh_half₁ q⟩

include h₂ in
lemma p1kd_mem₂ : q.1.1.2 ∈ t4kΛ := ⟨h₂, p1hh_half₂ q⟩

/-- **The forms along the twisted glued map**, on the sphere. -/
lemma p1kd_R11 (v : p1hzL q) (ζ : Form E2 sphere3) : (p1hzR11 F h q h₁ h₂).Rep v ζ ↔
    p1kdG11 C (p1kd_mem₁ q h₁) (p1kd_mem₂ q h₂) (ntKEta C q.1.2) p1Std
      (fun y => (p1htDi (X := sphere3) (p1hhC11 D.A q.1.1.1 q.1.1.2)
        (p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2) y).comp (ζ y))
      v.1.down := by
  have hG : ∀ y, p1Mob p1Std (p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2 y) =
      p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2 y := fun y => p1Mob_std _
  unfold p1kdG11
  rw [p1kb_id]
  refine and_congr (forall_congr' fun y => ?_) Iff.rfl
  rw [hG y, NodalSurface.mem_antiLinearForms]
  exact ContinuousLinearMap.ext_iff

/-- The relation along the object of type `11`. -/
lemma p1kd_on11 {L : Type 1} [Zero L] {g : L} {J : L → L} {u : sphere3.S → S2}
    (e : u = p1hhMap11 D.A stdCutoff q.1.1.1 q.1.1.2 (p1hhU C q.1.2))
    (P : P1htReal L g J sphere3 u) (v : L) {ζ : Form E2 (p1hhObj5 h q).dom}
    {ζ₀ : Form E2 sphere3} (hz : HEq ζ ζ₀) :
    (p1hzObj (p1hhObj5_of_11 h q h₁ h₂) (p1hzOn11 h q h₁ h₂ (p1hzMap e P))).Rep v ζ ↔
      P.Rep v ζ₀ := by
  subst e
  exact p1kd_obj_rep (p1hhObj5_of_11 h q h₁ h₂) (p1hzOn11 h q h₁ h₂ P) v (ζ₀ := ζ₀) hz

/-- **The forms of the chart at `a₁, a₂ ≠ 0`**, on the sphere. -/
theorem p1kd_repAt (v : p1hzL q) {ζ : Form E2 (p1hhObj h q).dom} {ζ₀ : Form E2 sphere3}
    (hz : HEq ζ ζ₀) : (p1hzAt F h q).Rep v ζ ↔ (p1hzR11 F h q h₁ h₂).Rep v ζ₀ := by
  have e : p1hzAt5 F h q = p1hzAt11 F h q h₁ h₂ := by rw [p1hzAt5, dif_neg h₁, dif_neg h₂]
  change (p1hzAt5 F h q).Rep v ζ ↔ _
  rw [e]
  exact p1kd_on11 h q h₁ h₂ (p1hz_map11 F q) (p1hzR11 F h q h₁ h₂) v hz

include h₁ h₂ in
/-- **The object of the twisted chart is the change of the one without twist** by the twist, with
the forms. -/
theorem p1kd_twC {C₁ C' : P1ggCentre} {z : C₁.W 0} {z' : C'.W 0}
    (hz : ∀ y, p1hsU C₁ z y = p1g49Tx C D.lab p1Std q.1 y)
    (hz' : ∀ y, p1hsU C' z' y = p1hv7Tx C D q.1 y) :
    P1kbTw (L := p1fLU (ΦC) q.1.1) (p1kdOb₀ h q) (p1hhObj h q) (p1kdRp₀ h q)
      (p1hzAt F h q).Rep (p1hv7B D.A D.lab q.1.1) z z' := by
  have m₁ := p1kd_mem₁ q h₁
  have m₂ := p1kd_mem₂ q h₂
  have hob := p1kdOb₀_eq h q m₁ m₂
  have hob' : p1hhObj h q = (p1hhObj11 h q h₁ h₂).forgetMarked (p1cdLab D.lab) (by
      have k := p1hhObj5_forget h q D.lab
      rwa [p1hhObj5_of_11 h q h₁ h₂] at k) := p1kd_forget_congr (p1hhObj5_of_11 h q h₁ h₂) _ _
  have hU := p1kd_u₁ F.hL h q m₁ m₂
  have hU' : ∀ y, (p1kdOb₁ h q m₁ m₂).u y =
      p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2 y := fun y =>
    (congrFun hU y).trans (p1Mob_std _)
  have hV : ∀ y, p1hhMap11 D.A stdCutoff q.1.1.1 q.1.1.2 (p1hhU C q.1.2) y =
      p1Mob (p1hhC11 D.A q.1.1.1 q.1.1.2 y)
        (p1cgGl11 (p1byU (ntKEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2 y) := fun y =>
    (congrFun (p1hz_map11 F q) y).symm
  have k : ∃ hr har, p1kdOb₀ h q = p1NObjSphM m₁.1 m₁.2 (C.δ 0) (p1kdOb₁ h q m₁ m₂).u
      (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab)
      ((p1cdW_injective (p1cdPar_c m₁.1 m₁.2) (p1cdPar_c m₂.1 m₂.2)).comp
        (p1cdLab D.lab).injective) le_rfl hr har :=
    ⟨((p1kd_coRad h).adm _ (p1hh_norm_lt q)).reg11 β₀ p1Std m₁.1 m₁.2 m₂.1 m₂.2 m₁.1 m₁.2,
      ((p1kd_coRad h).adm _ (p1hh_norm_lt q)).area11 β₀ p1Std m₁.1 m₁.2 m₂.1 m₂.2 m₁.1 m₁.2, hob⟩
  have k' : ∃ hr har, p1hhObj h q = p1NObjSphM m₁.1 m₁.2 (C.δ 0)
      (p1hhMap11 D.A stdCutoff q.1.1.1 q.1.1.2 (p1hhU C q.1.2))
      (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab)
      ((p1cdW_injective (p1cdPar_c m₁.1 m₁.2) (p1cdPar_c m₂.1 m₂.2)).comp
        (p1cdLab D.lab).injective) le_rfl hr har :=
    ⟨p1hhOK_reg11 h q h₁ h₂, p1hhOK_areaSa h q h₁ h₂, hob'⟩
  obtain ⟨_, _, k⟩ := k
  obtain ⟨_, _, k'⟩ := k'
  refine p1kd_tw_core (w := p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab D.lab)
    (hw := (p1cdW_injective (p1cdPar_c m₁.1 m₁.2) (p1cdPar_c m₂.1 m₂.2)).comp
      (p1cdLab D.lab).injective) (h3 := le_rfl)
    (U := (p1kdOb₁ h q m₁ m₂).u)
    (V := p1hhMap11 D.A stdCutoff q.1.1.1 q.1.1.2 (p1hhU C q.1.2)) k k'
    (P := fun v ζ => p1kdG11 C m₁ m₂ (ntKEta C q.1.2) p1Std ζ v.1.down)
    (P' := fun v ζ => (p1hzR11 F h q h₁ h₂).Rep v ζ)
    (fun v ζ ζ₀ hh => p1kdRp₀_iff h q m₁ m₂ v hh)
    (fun v ζ ζ₀ hh => p1kd_repAt F h q h₁ h₂ v hh) (c := p1hhC11 D.A q.1.1.1 q.1.1.2)
    (fun y => (hV y).trans (congrArg _ (hU' y).symm)) (fun v ζ ζ' e => ?_)
    (p1cstW D.lab m₁.1 m₁.2 m₂.1 m₂.2) (p1Pt_p1cstWc _ _ _) (p1bvWC D.lab q.1.1.2)
    (fun y => congrArg (fun W : p1Conf3 => p1Mob W y)
      (p1cstW_eq_csW D.lab m₁.1 m₁.2 m₂.1 m₂.2).symm)
    (fun y => (hz y).trans (p1g51_Tx_eq C D.lab p1Std F.hL ⟨m₁, m₂⟩ y))
    fun y => (hz' y).trans (p1hv7_Tx_eq F.hL ⟨m₁, m₂⟩ y)
  refine (p1kd_R11 F h q h₁ h₂ v ζ').trans (iff_of_eq (congrArg
    (fun ξ => p1kdG11 C m₁ m₂ (ntKEta C q.1.2) p1Std ξ v.1.down) (funext fun y : S2 => ?_)))
  let B : S2 → (E2 →L[ℝ] E2) := fun u =>
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (p1hhC11 D.A q.1.1.1 q.1.1.2 y)) u : E2 →L[ℝ] E2).comp (ζ y)
  have e7 : ζ' y = B ((p1kdOb₁ h q m₁ m₂).u y) := e y
  exact (congrArg _ (e7.trans (congrArg B (hU' y)))).trans (p1kb_Di_comp _ _ y (ζ y))

include F h₁ h₂ in
/-- **At every centre the map of a point of the twisted chart** is its glued map. -/
theorem p1kd_rep_V (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hr : P1hvRad C D.r)
    {C' : P1ggCentre} {R : ℝ} {z : p1ggcO C'.W R} (k : p1ggcRep C' R (p1hhObj h q) z) (y : S2) :
    p1hsU C' z.down.1 y = p1hv7Tx C D q.1 y := by
  obtain ⟨C₂, v₀, M⟩ := p1hv8_mc F.h1 F.hL hσ h hr q.2 h₁ h₂ C.δ C.h0 C.hmono
  obtain ⟨U, S, -, hU, -, -, hS⟩ := M.fwd
  have e := hS _ hU
  let z₂ : p1ggcO C₂.W (‖S q.1‖ + 1) := ULift.up ⟨S q.1, mem_ball_zero_iff.2 (by linarith)⟩
  have k₂ : p1ggcRep C₂ (‖S q.1‖ + 1) (p1hhObj h q) z₂ :=
    p1hv7_rep F.hL h q h₁ h₂ (fun y => by rw [← e]; exact p1hk8E_hemi _ y)
      (by rw [← e]; exact p1hk8E_cont (S q.1)) (by rw [← e]; exact p1hk8E_rep (S q.1))
  exact (p1kb_rep_U k k₂ y).trans (congrFun e y)

end Pt

/-! ## 4. The two fibre maps -/

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hr : P1kdRad C D.r)
  (q : ULift.{1} (p1hhO C isCutoff_stdCutoff D)) (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0)

include F hσ hr h₁ h₂ in
/-- **The two fibre maps of the chart without twist** at a glued point, at one smooth centre. -/
theorem p1kd_hvU : ∃ (C₁ : P1ggCentre) (G : Set (ET 0)) (S : ET 0 → C₁.W 0),
      IsOpen G ∧ q.down.1 ∈ G ∧ IsScSmooth G S ∧
      (∀ z ∈ G, ∀ y, p1hsU C₁ (S z) y = p1g49Tx C D.lab p1Std z y) ∧
      P1kbHv (V := ℂ × ℂ) (W := ntEuSc C) (ΦC) (p1kdObU h) (p1kdRpU h) C₁
        (fun y => S y.down.1) q := by
  have hpL := p1hv6_mem q.down.2 h₁ h₂
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g49_continuous_Tx C D.lab p1Std hpL)
  obtain ⟨As, hAs, hDu, -, hat, -⟩ := p1hk7_exists_atlas hu.continuous hu.continuous
  obtain ⟨v₀, M⟩ := p1hv6_mc0 F.h1 F.hL hσ hr.rad.rad0 hr.rad.rad1 q.down.2 h₁ h₂ D.lab p1Std hu
    hAs hDu hat C.δ C.h0 C.hmono hh
  generalize hC₁ : p1g14C hu As hDu C.δ C.h0 C.hmono = C₁ at v₀ M
  obtain ⟨U, S, hU, hqU, hSs, hS₀, hS⟩ := M.fwd
  have hR : 0 < ‖v₀‖ + 1 := by positivity
  classical
  let τ : ULift.{1} (OC) → p1ggcO C₁.W (‖v₀‖ + 1) := fun y =>
    if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
    else ULift.up ⟨0, mem_ball_self hR⟩
  have hinc : Continuous fun y : ULift.{1} (OC) => (y.down.1 : ET 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hA : IsOpen {z : ET 0 | z.1.1 ≠ 0 ∧ z.1.2 ≠ 0} :=
    (isOpen_ne_fun (continuous_fst.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const)
  set G : Set (ET 0) := (U ∩ S ⁻¹' {v | ‖v‖ < ‖v₀‖ + 1}) ∩ {z | z.1.1 ≠ 0 ∧ z.1.2 ≠ 0} with hG
  have hSc : ContinuousOn S U := (hSs 0).continuousOn_base
  have hGo : IsOpen G := (hSc.isOpen_inter_preimage hU
    (isOpen_lt continuous_norm continuous_const)).inter hA
  have hqG : q.down.1 ∈ G :=
    ⟨⟨hqU, by change ‖S q.down.1‖ < _; rw [hS₀]; exact lt_add_one _⟩, h₁, h₂⟩
  have hτ : ∀ y : ULift.{1} (OC), y.down.1 ∈ G → (τ y).down.1 = S y.down.1 := fun y hy => by
    change ((if hy : ‖S y.down.1‖ < ‖v₀‖ + 1 then ULift.up ⟨S y.down.1, mem_ball_zero_iff.2 hy⟩
      else ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO C₁.W (‖v₀‖ + 1))).down.1 = _
    rw [dif_pos (show ‖S y.down.1‖ < ‖v₀‖ + 1 from hy.1.2)]
  have hrep : ∀ y ∈ {y : ULift.{1} (OC) | y.down.1 ∈ G},
      p1ggcRep C₁ (‖v₀‖ + 1) (p1kdObU h y) (τ y) := fun y hy => by
    have m₁ := p1kd_mem₁ y.down hy.2.1
    have m₂ := p1kd_mem₂ y.down hy.2.2
    have e : p1hk8E C₁ (τ y).down.1 = p1g49Tx C D.lab p1Std y.down.1 := by
      rw [hτ y hy]; exact hS _ hy.1.1
    obtain ⟨d, u'⟩ := p1cst_obj_ne (p1kd_coRad h) β₀ D.lab (p1cuPt (p1hhOld y.down)) hy.2.1 hy.2.2
    refine p1g38_rep_sph d u' (p1cstW D.lab m₁.1 m₁.2 m₂.1 m₂.2) (p1Pt_p1cstWc _ _ _)
      (T := p1g49Tx C D.lab p1Std y.down.1) (fun w => ?_)
      (fun w => by rw [← e]; exact p1hk8E_hemi _ w)
      (by rw [← e]; exact p1hk8E_cont (τ y).down.1) (by rw [← e]; exact p1hk8E_rep (τ y).down.1)
    refine (p1g51_Tx_eq C D.lab p1Std F.hL ⟨m₁, m₂⟩ w).trans (congrArg _ ?_)
    exact congrArg (fun W : p1Conf3 => p1Mob W w)
      (p1cstW_eq_csW D.lab m₁.1 m₁.2 m₂.1 m₂.2).symm
  obtain ⟨χ, hχ, p, A', hA', hn⟩ := p1kd_near F.h1 F.hL h q h₁ h₂ hr
  have hl := p1kd_loc F.h1 F.hL h q h₁ h₂ hχ p hA' hn
  obtain ⟨G₁, Ao, Bo, hG₁, hqG₁, hGU, hAo, hBo, H⟩ := p1oll_half hχ (hA' := hA')
    (hGo.preimage hinc) hqG hrep (p1kd_sec F.h1 F.hL h q h₁ h₂ p A' hn) hl.1 hl.2
  refine ⟨C₁, G, S, hGo, hqG, hSs.of_subset (p1nsi_isScDomain hGo) fun z hz => hz.1.1,
    fun z hz y => congrFun (hS z hz.1.1) y, G₁, Ao, Bo, hG₁, hqG₁, hAo, hBo, fun y hy => ?_⟩
  have hy' := H y hy
  rw [hτ y (hGU y hy)] at hy'
  exact hy'

include hσ hr h₁ h₂ in
/-- **The two fibre maps of the twisted chart** at a glued point, at every smooth centre at which
the objects near this point are represented. -/
theorem p1kd_hvC {C' : P1ggCentre} {R : ℝ}
    (hR : 0 < R) {τ : ULift.{1} (OC) → p1ggcO C'.W R} {W : Set (ULift.{1} (OC))} (hqW : q ∈ W)
    (hτ : (saUPolyR (p1hh_isScRetract C isCutoff_stdCutoff D)
      (p1hhO0 C isCutoff_stdCutoff D)).IsScSmoothOn (p1ggcPoly C'.W hR) τ W)
    (hrep : ∀ y ∈ W, p1ggcRep C' R (p1hhObj h y.down) (τ y)) :
    P1kbHv (V := ℂ × ℂ) (W := ntEuSc C) (ΦC) (fun y : ULift.{1} (OC) => p1hhObj h y.down)
      (fun y => (p1hzAt F h y.down).Rep) C' (fun y => (τ y).down.1) q := by
  obtain ⟨ρ, hA, hρ1, hthin⟩ := p1hv7_rho h
  have ha := p1hv6_mem q.down.2 h₁ h₂
  obtain ⟨C₁, G, S, hG, hqG, hSs, hS, hv⟩ := p1kd_hvU F h hσ hr q h₁ h₂
  obtain ⟨G', S', hG', hqG', hSs', hS'⟩ := p1kb_amb _ _ hR hτ hqW
  have hN : IsOpen {z : ET 0 | z.1.1 ≠ 0 ∧ z.1.2 ≠ 0} :=
    (isOpen_ne_fun (continuous_fst.comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const)
  have hGo := (hG.inter hG').inter hN
  have hd := p1nsi_isScDomain (Y := ET) hGo
  exact p1kb_hv_twist (Pa := ℂ × ℂ) hv (p1hv7_tw hA hρ1.le hthin D.lab)
    (p1hv7_twInv hA hρ1.le hthin D.lab) (p1hv7_B_Bi D.A D.lab) (p1hv7_Bi_B D.A D.lab) hGo
    ⟨⟨hqG, hqG'⟩, h₁, h₂⟩ (hSs.of_subset hd fun _ hz => hz.1.1)
    (hSs'.of_subset hd fun _ hz => hz.1.2)
    (((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hd)
    ⟨⟨ha.1, p1hh_lt₁ q.down⟩, ⟨ha.2, p1hh_lt₂ q.down⟩⟩
    (fun y hy => ⟨rfl, (hS' y hy.1.2).2⟩) fun y hy =>
      p1kd_twC F h y.down hy.2.1 hy.2.2 (hS _ hy.1.1)
        (p1kd_rep_V F h y.down hy.2.1 hy.2.2 hσ hr.rad (hrep y (hS' y hy.1.2).1))

end Tw

/-! ## 5. The comparison with the smooth charts -/

section Csm

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hr : P1kdRad C D.r)

/-- **The bundle chart with forms** over the retract of the chart. -/
abbrev p1kdB : P1zbB (C.δ 0) :=
  p1kaB (p1hh_isScRetract C isCutoff_stdCutoff D) (p1hhO0 C isCutoff_stdCutoff D) (p1hzDB F)
    (fun y : ULift.{1} (p1hhO C isCutoff_stdCutoff D) => p1hhObj h y.down)
    (fun y v ζ => (p1hzAt F h y.down).Rep v ζ)

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

/-- The bundle data of the chart, as a bundle chart with forms. -/
theorem p1kd_toB : (p1hzBd F h haut hs).toB = p1kdB F h := rfl

lemma p1kd_good : (p1kdB F h).Good :=
  p1hzBd_good F h (fun α hα => p1hh_haut C isCutoff_stdCutoff h α
    (iUnion_const (ι := Unit) (p1hhOb C isCutoff_stdCutoff h) ▸ hα))
    (subset_iUnion (fun _ : Unit => p1hhOb C isCutoff_stdCutoff h) ())

include hσ hr in
/-- The comparison with a smooth chart, for the bundle over the retract. -/
theorem p1kd_sm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1kdB F h) (p1hsB K hR (C.δ 0)) := by
  intro q q' hi
  have hg := p1kd_good F h
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ := p1hv8_Csm F.h1 F.hL hσ h hr.rad K hR q q' hi
  obtain ⟨h₁, h₂⟩ := p1hv8_ne_of_iso h (ULift.down q) rfl hi.some
  have hrep : ∀ y ∈ V, p1ggcRep K.C R (p1hhObj h (ULift.down y)) (τ y) := fun y hy => by
    obtain ⟨f⟩ := hiso y hy
    exact p1zb_crep_iso f (p1hs_rep _)
  have hv := p1kd_hvC F h hσ hr q h₁ h₂ hR hqV hd.isScSmoothOn hrep
  have ht : P1zbTo (p1kdB F h) K.C hR τ q :=
    p1kb_to_of_halves _ _ (p1hzDB F) hR hqV hd hrep (p1ka_ex hg)
      (fun y v w ζ hv hw => p1ka_uniq hg hv hw) hv
  exact p1zb_locAt_of_to (A := p1kdB F h) (B := p1hsB K hR (C.δ 0)) (hR := hR)
    (τB := id) hVo hqV hqq hd.isScSmoothOn.continuousOn hiso ht (p1hsB_to K hR (C.δ 0) q')

include hσ hr in
/-- **A chart at a twisted centre on the chain and a smooth chart**: the bundles with their forms
are comparable at every pair of isomorphic objects, for all smooth centres and radii. -/
theorem p1kd_Csm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1hzBd F h haut hs).toB (p1hsB K hR (C.δ 0)) :=
  p1kd_sm F h hσ hr K hR

end Csm

end GWMemoir
