import GWMemoir.P1Hk9
import GWMemoir.P1Hs4

/-!
# The twisted one-node charts at glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`;
continued from `GWMemoir.P1Hk9`.

At a point `x₀ = (a₀, η₀)`, `a₀ ≠ 0`, of a twisted one-node chart choose smooth maps `u`, `u'` near
the untwisted glued map `T_{x₀}` and the twisted one `V_{x₀}`, and one atlas for both.  Then

* `x ↦ v ↦ v'`, with `ex(u, ξ_v) = T_x` (`p1g14_fwd_raw`) and `ex(u', ξ_{v'}) = V_x`
  (`p1hk6_change` with the twist), is sc-smooth near `x₀`;
* `v' ↦ (α(v'), v') ↦ v ↦ x`, with the gluing parameter `α` of `p1hk8_param` at the twisted map,
  `p1hk6_change` with the inverse twist and the local inverse `p1g33_inv` of the untwisted chart,
  is sc-smooth near `v'₀`.

The two maps represent the same stable maps, so they are inverse to each other.

* `p1hkLift`: the twisted chart as a uniformizer on a larger full subcategory;
* **`p1hk10_chartAt`**: at every glued point the twisted chart has a local chart into the model at a
  smooth centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- A complex number as a parameter of the coefficients. -/
def p1hk10Enc : ℂ →L[ℝ] (Fin 8 → ℝ) :=
  (p1neEnc : (ℂ × (E2 × E2 × E2)) →L[ℝ] (Fin 8 → ℝ)).comp (ContinuousLinearMap.inl ℝ ℂ _)

/-- The complex number of a parameter. -/
def p1hk10Dec : (Fin 8 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ (E2 × E2 × E2)).comp
    (p1neEnc.symm : (Fin 8 → ℝ) →L[ℝ] (ℂ × (E2 × E2 × E2)))

lemma p1hk10_dec_enc (v : ℂ) : p1hk10Dec (p1hk10Enc v) = v := by
  change (p1neEnc.symm (p1neEnc (v, 0))).1 = v
  rw [p1neEnc.symm_apply_apply]

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {D : P1hfDat}

variable (hA δ h0 hmono hD) in
/-- The ambient sc-Banach space of the chart. -/
abbrev p1hkEE : ScBanach := (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)

/-! ## 1. The two maps -/

/-- **The local data of the chart at a glued point**: a smooth centre `C`, the map `F` from the
chart to the model and the map `H` back. -/
theorem p1hk10_maps (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
    (hR : P1g18Rad hA δ h0 hmono hD D.r) (hS : P1NPSig hA δ h0 hmono hD D.r)
    (x₀ : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x₀.1.1 ≠ 0) :
    ∃ (C : P1ggCentre) (U : Set (p1hkEE hA δ h0 hmono hD 0))
      (F : p1hkEE hA δ h0 hmono hD 0 → C.W 0) (O : Set (C.W 0))
      (H : C.W 0 → p1hkEE hA δ h0 hmono hD 0),
      IsOpen U ∧ x₀.1 ∈ U ∧ IsScSmooth U F ∧
      (∀ x ∈ U, x.1 ∈ t4kΛ ∧ p1hk8E C (F x) = p1hk9V hA δ h0 hmono hD D.A D.lab x) ∧
      IsOpen O ∧ F x₀.1 ∈ O ∧ IsScSmooth O H ∧
      ∀ v ∈ O, H v ∈ p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D ∧ (H v).1 ≠ 0 ∧
        p1hk8E C v = p1hk9V hA δ h0 hmono hD D.A D.lab (H v) := by
  set s := D.lab with hs
  have hrad : P1NFRad hA δ h0 hmono hD p1Std D.r := by obtain ⟨_, _, _, H⟩ := h; exact H.rad
  have haL : x₀.1.1 ∈ p1hk7L D.s := p1hk9_mem x₀ ha0
  have haΛ : x₀.1.1 ∈ t4kΛ := haL.1
  have hB := p1hk9_tw h
  have hBi := p1hk9_twInv h
  rw [← hs] at hB hBi
  -- the centres and the atlas
  obtain ⟨u, hu, hh⟩ := p1g6_exists_smooth_hemi (p1g14_continuous_Tx (c := p1Std) (hA := hA)
    (h0 := h0) (hmono := hmono) (hD := hD) s haΛ)
  obtain ⟨u', hu', hh'⟩ := p1g6_exists_smooth_hemi (p1hk9_continuous h haL)
  obtain ⟨As, hAs, hDu, hDu', hat, hat'⟩ := p1hk7_exists_atlas hu.continuous hu'.continuous
  set C₁ := p1g14C hu As hDu δ h0 hmono with hC₁
  set C₂ := p1g14C hu' As hDu' δ h0 hmono with hC₂
  -- the forward map
  obtain ⟨B, F₁, U₁, hBo, hBΛ, hF₁s, hU₁o, hx₀U₁, hU₁B, hU₁⟩ :=
    p1g14_fwd_raw (c := p1Std) hA δ h0 hmono hD hG s h1 hu hDu δ h0 hmono haΛ hh
  have hE₁ : ∀ x ∈ U₁, p1hk8E C₁ (F₁ x) = p1g14Tx p1Std hA δ h0 hmono hD s x := fun x hx =>
    p1hk8E_eq (C := C₁) (F₁ x) (hU₁ x hx).1 (hU₁ x hx).2.1 (hU₁ x hx).2.2
  have hbase : ∀ y, p1hk6Tg (p1hk7B D.A s) u x₀.1.1 (p1g20Sec C₁ (F₁ x₀.1)) y =
      p1hk9V hA δ h0 hmono hD D.A s x₀.1 y := fun y =>
    congrArg (p1Mob (p1hk7B D.A s x₀.1.1 y)) (congrFun (hE₁ _ hx₀U₁) y)
  obtain ⟨G₁, F₂, hG₁o, hG₁m, hF₂s, hF₂⟩ := p1hk6_change hu hu' hDu hDu' δ h0 hmono
    p1hk10_dec_enc hB haL (v₀ := F₁ x₀.1) (fun y => by rw [hbase y]; exact hh' y)
  have hF₁c : ContinuousOn F₁ U₁ := ((hF₁s 0).continuousOn_base).mono hU₁B
  set P : p1hkEE hA δ h0 hmono hD 0 → ((ScBanach.const ℂ).prod C₁.W) 0 :=
    fun x => (x.1, F₁ x) with hP
  have hPc : ContinuousOn P U₁ := continuous_fst.continuousOn.prodMk hF₁c
  set U : Set (p1hkEE hA δ h0 hmono hD 0) := U₁ ∩ P ⁻¹' G₁ with hU
  have hUo : IsOpen U := hPc.isOpen_inter_preimage hU₁o hG₁o
  have hUd := p1nsi_isScDomain hUo
  have hx₀U : x₀.1 ∈ U := ⟨hx₀U₁, hG₁m⟩
  have hPs : IsScSmooth (F := (ScBanach.const ℂ).prod C₁.W) U P :=
    IsScSmooth.scPair hUd
      ((ScBanach.prodFstOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth hUd)
      (IsScSmooth.of_subset hUd (inter_subset_left.trans hU₁B) hF₁s)
  set F : p1hkEE hA δ h0 hmono hD 0 → C₂.W 0 := fun x => F₂ (P x) with hF
  have hFs : IsScSmooth U F :=
    IsScSmooth.comp hUd (p1nsi_isScDomain hG₁o) hF₂s hPs fun x hx => hx.2
  have hEF : ∀ x ∈ U, p1hk8E C₂ (F x) = p1hk9V hA δ h0 hmono hD D.A s x := fun x hx => by
    funext y
    refine ((hF₂ (P x) hx.2).2 y).trans ?_
    exact congrArg (p1Mob (p1hk7B D.A s x.1 y)) (congrFun (hE₁ x hx.1) y)
  -- the gluing parameter
  have hE₀ := hEF _ hx₀U
  obtain ⟨O₂, α, hO₂o, hv₀O₂, hα₀, hαs, hα, -⟩ := p1hk8_param (C := C₂)
    (p1hk8_at hu' hDu' δ h0 hmono hat') s haΛ (v₀ := F x₀.1)
    (t := p1Mob (D.A.c (Sum.inl (pt 1))) (pt 1))
    (by rw [hE₀]; exact p1hk9_Ys x₀ ha0) (by rw [hE₀]; exact p1hk9_inj h x₀ ha0 h1)
  -- the change with the inverse twist
  have hbase' : ∀ y, p1hk6Tg (p1hk7Bi D.A s) u' x₀.1.1 (p1g20Sec C₂ (F x₀.1)) y =
      p1g14Tx p1Std hA δ h0 hmono hD s x₀.1 y := fun y =>
    (congrArg (p1Mob (p1hk7Bi D.A s x₀.1.1 y)) (congrFun hE₀ y)).trans (p1hk7_Bi_B _ _ _ _ _)
  obtain ⟨G₂, F₃, hG₂o, hG₂m, hF₃s, hF₃⟩ := p1hk6_change hu' hu hDu' hDu δ h0 hmono
    p1hk10_dec_enc hBi haL (v₀ := F x₀.1) (fun y => by rw [hbase' y]; exact hh y)
  have hF₃₀ : F₃ (x₀.1.1, F x₀.1) = F₁ x₀.1 := by
    refine p1hsU_injective (C := C₁) ?_
    funext y
    refine ((hF₃ _ hG₂m).2 y).trans ((hbase' y).trans ?_)
    exact (congrFun (hE₁ _ hx₀U₁) y).symm
  -- the inverse of the untwisted chart
  obtain ⟨O₁, Fm, hO₁o, hv₀O₁, hFms, hFO, hinv⟩ :=
    p1g33_inv (c := p1Std) (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) hAs δ h0 hmono hu hDu hat
      s h1 hR (p1hfOld x₀) ha0 hh (hU₁ _ hx₀U₁).2.1 (hU₁ _ hx₀U₁).2.2
  have hαc : ContinuousOn α O₂ := (hαs 0).continuousOn_base
  set Q : C₂.W 0 → ((ScBanach.const ℂ).prod C₂.W) 0 := fun v => (α v, v) with hQ
  have hQc : ContinuousOn Q O₂ := hαc.prodMk continuousOn_id
  set O₃ : Set (C₂.W 0) := O₂ ∩ Q ⁻¹' G₂ with hO₃
  have hO₃o : IsOpen O₃ := hQc.isOpen_inter_preimage hO₂o hG₂o
  have hO₃d := p1nsi_isScDomain hO₃o
  have hQs : IsScSmooth (F := (ScBanach.const ℂ).prod C₂.W) O₃ Q :=
    IsScSmooth.scPair hO₃d (IsScSmooth.of_subset hO₃d inter_subset_left hαs)
      ((ScOperator.id C₂.W).isScSmooth hO₃d)
  have hKs : IsScSmooth O₃ (fun v => F₃ (Q v)) :=
    IsScSmooth.comp hO₃d (p1nsi_isScDomain hG₂o) hF₃s hQs fun v hv => hv.2
  set O : Set (C₂.W 0) := O₃ ∩ (fun v => F₃ (Q v)) ⁻¹' O₁ with hO
  have hOo : IsOpen O := ((hKs 0).continuousOn_base).isOpen_inter_preimage hO₃o hO₁o
  have hOd := p1nsi_isScDomain hOo
  have hQ₀ : Q (F x₀.1) = (x₀.1.1, F x₀.1) := Prod.ext hα₀ rfl
  have hv₀O : F x₀.1 ∈ O := by
    refine ⟨⟨hv₀O₂, ?_⟩, ?_⟩
    · change Q (F x₀.1) ∈ G₂
      rw [hQ₀]; exact hG₂m
    · change F₃ (Q (F x₀.1)) ∈ O₁
      rw [hQ₀, hF₃₀]; exact hv₀O₁
  have hHs : IsScSmooth O (fun v => Fm (F₃ (Q v))) :=
    IsScSmooth.comp hOd (p1nsi_isScDomain hO₁o) hFms
      (IsScSmooth.of_subset hOd inter_subset_left hKs) fun v hv => hv.2
  refine ⟨C₂, U, F, O, fun v => Fm (F₃ (Q v)), hUo, hx₀U, hFs,
    fun x hx => ⟨(hF₂ (P x) hx.2).1.1, hEF x hx⟩, hOo, hv₀O, hHs, fun v hv => ?_⟩
  obtain ⟨hne, hT⟩ := hinv _ hv.2
  have hmem := hFO _ hv.2
  obtain ⟨hαΛ, hαt⟩ := hα v hv.1.1
  obtain ⟨hαL, hF₃v⟩ := hF₃ (Q v) hv.1.2
  -- the untwisted glued map of the image
  have hT' : ∀ y, p1g14Tx p1Std hA δ h0 hmono hD s (Fm (F₃ (Q v))) y =
      p1Mob (p1hk7Bi D.A s (α v) y) (p1hk8E C₂ v y) := fun y => (hT y).trans (hF₃v y)
  -- the parameter of the image
  have hpar : α v = (Fm (F₃ (Q v))).1 := by
    refine p1hk9_param_eq s hrad hS ⟨Fm (F₃ (Q v)), hmem⟩ hne hαΛ ?_
    refine (hT' _).trans ?_
    rw [hαt, p1hk7Bi, p1hk7_B_Ys s hαΛ, p1Mob_p1hdInv, p1MobInv_p1Mob, p1Mob_std]
  refine ⟨⟨hmem, ?_⟩, hne, ?_⟩
  · change ‖(Fm (F₃ (Q v))).1‖ < D.s
    rw [← hpar]; exact hαL.2
  · funext y
    rw [p1hk9V, hT' y, ← hpar, p1hk7_B_Bi]

/-! ## 2. The local chart -/

section Lift

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The twisted one-node chart as a uniformizer on a larger full subcategory.** -/
abbrev p1hkLift (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
    (hOb : p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h ⊆ ⋃ i, Ob i) :
    (t4gCat Ob haut).Uniformizer := t4gLiftU hOb (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1)

/-- **A twisted one-node chart at a glued point has a local chart into the model at a smooth
centre.** -/
theorem p1hk10_chartAt (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
    (hR : P1g18Rad hA δ h0 hmono hD D.r) (hS : P1NPSig hA δ h0 hmono hD D.r)
    (hOb : p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h ⊆ ⋃ i, Ob i)
    (q₀ : (p1hkLift (haut := haut) h h1 hOb).O) (ha0 : q₀.down.1.1 ≠ 0) :
    ∃ C : P1ggCentre, P1gcChartAt C (p1hkLift (haut := haut) h h1 hOb) q₀ := by
  obtain ⟨C, U, F, O, H, hUo, hx₀U, hFs, hU, hOo, hv₀O, hHs, hO⟩ :=
    p1hk10_maps h h1 hR hS q₀.down ha0
  have hFc : ContinuousOn F U := (hFs 0).continuousOn_base
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR0 : 0 < R := by positivity
  have hπ : Continuous fun q : (p1hkLift (haut := haut) h h1 hOb).O =>
      (q.down.1 : p1hkEE hA δ h0 hmono hD 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set W : Set (p1hkLift (haut := haut) h h1 hOb).O := {q | q.down.1 ∈ U ∧ ‖F q.down.1‖ < R}
    with hWdef
  have hWo : IsOpen W := by
    have k1 : IsOpen (U ∩ F ⁻¹' ball 0 R) := hFc.isOpen_inter_preimage hUo isOpen_ball
    have e : W = (fun q : (p1hkLift (haut := haut) h h1 hOb).O => q.down.1) ⁻¹'
        (U ∩ F ⁻¹' ball 0 R) := by
      ext q
      simp only [hWdef, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right]
    rw [e]
    exact k1.preimage hπ
  set τ₀ : (p1hkLift (haut := haut) h h1 hOb).O → p1ggcO C.W R := fun q =>
    if hq : ‖F q.down.1‖ < R then ULift.up ⟨F q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR0⟩ with hτ₀def
  have hτ : ∀ q ∈ W, (τ₀ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτ₀def, dif_pos hq.2]
  have hq₀W : q₀ ∈ W := ⟨hx₀U, by rw [hRdef]; linarith⟩
  have hτs : (p1hkLift (haut := haut) h h1 hOb).P.IsScSmoothOn (p1ggcPoly C.W hR0) τ₀ W :=
    saC_isScSmoothOn_retract _ _ _ _ hWo (p1nsi_isScDomain hUo) hFs (fun q hq => hq.1) hτ
  -- the representation at a point of the model with the same map
  have hrepz : ∀ (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (_ : x.1.1 ≠ 0) (z : p1ggcO C.W R),
      p1hk8E C z.down.1 = p1hk9V hA δ h0 hmono hD D.A D.lab x.1 →
      p1ggcRep C R (p1hfObj h x) z := fun x hx z hz => by
    refine p1hk9_rep h x hx (fun y => ?_) ?_ ?_
    · rw [← hz]; exact p1hk8E_hemi _ y
    · rw [← hz]; exact p1hk8E_cont _
    · rw [← hz]; exact p1hk8E_rep _
  have hτr : ∀ q ∈ W, p1ggcRep C R ((p1hkLift (haut := haut) h h1 hOb).obj q).1 (τ₀ q) :=
    fun q hq => hrepz q.down (hU _ hq.1).1.1 _ (by rw [hτ q hq]; exact (hU _ hq.1).2)
  set Z : Set (p1ggcO C.W R) := {z | z.down.1 ∈ O} with hZdef
  have hZo : IsOpen Z := hOo.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hHO : ∀ v ∈ O, H v ∈ p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D := fun v hv => (hO v hv).1
  set G : p1ggcO C.W R → (p1hkLift (haut := haut) h h1 hOb).O := fun z =>
    ULift.up (p1g34Ext O H hHO q₀.down z.down.1) with hGdef
  have hG' : ∀ z ∈ Z, (G z).down.1 = H z.down.1 := fun z hz => p1g34Ext_eq hHO q₀.down hz
  have hGs : (p1ggcPoly C.W hR0).IsScSmoothOn (p1hkLift (haut := haut) h h1 hOb).P G Z :=
    saC_isScSmoothOn_retract _ _ _ _ hZo (p1nsi_isScDomain hOo) hHs (fun z hz => hz) hG'
  have hGr : ∀ z ∈ Z, p1ggcRep C R ((p1hkLift (haut := haut) h h1 hOb).obj (G z)).1 z :=
    fun z hz => hrepz (G z).down (by rw [hG' z hz]; exact (hO _ hz).2.1) z
      (by rw [hG' z hz]; exact (hO _ hz).2.2)
  have : Subsingleton (p1hkLift (haut := haut) h h1 hOb).G :=
    p1hfUnif_subsingleton hA δ h0 hmono hD hG hσ hδ0 hβ h h1
  exact ⟨C, R, hR0, p1g30_locChart_of_inv (p1ggc_rep_uniq R) (p1ggc_rep_iso R) hq₀W hτs hτr
    (show τ₀ q₀ ∈ Z by change (τ₀ q₀).down.1 ∈ O; rw [hτ q₀ hq₀W]; exact hv₀O) hGs hGr⟩

end Lift

end GWMemoir
