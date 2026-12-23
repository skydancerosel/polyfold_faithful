import GWMemoir.P1Hu6

/-!
# Charts read in the maps, and their change by a family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`.

A chart near a point `z₀` whose objects have the domain `S²` is described by its maps
`T_z : S² → S²`.

* `P1huMC X T C z₀ v₀`: near `z₀` the maps `T_z` are the maps `w_{F(z)}` of the model at the smooth
  centre `C`, with `F` sc-smooth, `F(z₀) = v₀`; near `v₀` every map `w_v` is `T_{G(v)}`, with `G`
  sc-smooth, `G(v) ∈ X`, `G(v₀) = z₀`;
* **`p1hu7_twist`**: this passes from `T` to the maps `T'_z(y) = M_{R(ℓ(z), y)}(T_z(y))`, for a
  smooth family `R` of Möbius maps and parameters `ℓ(z)` which can be recovered from the maps `T'`;
* **`p1hu7_loc`**: a local chart into the model from `P1huMC`.

The statements apply to every kind of chart at its points without nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A point of the model is determined by its map.** -/
lemma p1hu7_E_inj {C : P1ggCentre} {v v' : C.W 0} (h : p1hk8E C v = p1hk8E C v') : v = v' := by
  have h1 := p1hk8E_rep v
  rw [h] at h1
  exact Subtype.ext (secRep_unique h1 (p1hk8E_rep v'))

/-- **A chart read in the maps.** -/
structure P1huMC {E : ScBanach} (X : Set (E 0)) (T : E 0 → S2 → S2) (C : P1ggCentre) (z₀ : E 0)
    (v₀ : C.W 0) : Prop where
  /-- The maps `T_z` near `z₀` in the model at the centre. -/
  fwd : ∃ (U : Set (E 0)) (F : E 0 → C.W 0), IsOpen U ∧ z₀ ∈ U ∧ IsScSmooth U F ∧ F z₀ = v₀ ∧
    ∀ z ∈ U, p1hk8E C (F z) = T z
  /-- The points of the model near `v₀` in the chart. -/
  inv : ∃ (O : Set (C.W 0)) (G : C.W 0 → E 0), IsOpen O ∧ v₀ ∈ O ∧ IsScSmooth O G ∧ G v₀ = z₀ ∧
    ∀ v ∈ O, G v ∈ X ∧ T (G v) = p1hk8E C v

section Twist

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R Ri : V → S2 → p1Conf3} {Λ : Set V} {u u' : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (hDu' : DiscsInChartsAt u' As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

set_option quotPrecheck false in
local notation "C₁" => p1g14C hu As hDu δs h0s hmonos
set_option quotPrecheck false in
local notation "C₂" => p1g14C hu' As hDu' δs h0s hmonos

/-- **The change of a chart by a family of Möbius maps.**  The hypothesis `hrec` recovers the
parameters: near the base point there is an sc-smooth `α` on the model at the second centre, and
`α(v') = ℓ(z)` whenever `T_z = R(α(v'))⁻¹ w_{v'}`, for `T_z` and `ℓ(z)` near those of `z₀`. -/
theorem p1hu7_twist {E : ScBanach} {X : Set (E 0)} {T T' : E 0 → S2 → S2} {z₀ : E 0}
    {v₀ : (C₁).W 0} (H : P1huMC X T C₁ z₀ v₀)
    {enc : V →L[ℝ] (Fin 8 → ℝ)} {dec : (Fin 8 → ℝ) →L[ℝ] V} (hed : ∀ v, dec (enc v) = v)
    (hR : P1hkTw R Λ) (hRi : P1hkTw Ri Λ)
    (hRRi : ∀ p y w, p1Mob (R p y) (p1Mob (Ri p y) w) = w)
    (hRiR : ∀ p y w, p1Mob (Ri p y) (p1Mob (R p y) w) = w)
    {ℓ : E 0 → (ScBanach.const V) 0} (hℓ : IsScSmooth (F := ScBanach.const V) univ ℓ)
    (hℓ₀ : ℓ z₀ ∈ Λ) (hT' : ∀ z y, T' z y = p1Mob (R (ℓ z) y) (T z y))
    (hh : ∀ y, T' z₀ y ∈ ncM_hemi (u' y))
    (hrec : ∀ v₀' : (C₂).W 0, p1hk8E C₂ v₀' = T' z₀ →
      ∃ (O : Set ((C₂).W 0)) (α : (C₂).W 0 → (ScBanach.const V) 0), IsOpen O ∧ v₀' ∈ O ∧
        α v₀' = ℓ z₀ ∧ IsScSmooth (F := ScBanach.const V) O α ∧
        ∀ᶠ q : (C₂).W 0 × ((C₁).W 0 × V) in 𝓝 (v₀', (v₀, ℓ z₀)), ∀ z ∈ X, ℓ z = q.2.2 →
          T z = p1hk8E C₁ q.2.1 →
          (∀ y, p1hk8E C₁ q.2.1 y = p1Mob (Ri (α q.1) y) (p1hk8E C₂ q.1 y)) → α q.1 = q.2.2) :
    ∃ v₀' : (C₂).W 0, P1huMC X T' C₂ z₀ v₀' := by
  obtain ⟨U, F, hUo, hz₀, hFs, hFz, hF⟩ := H.fwd
  obtain ⟨O, G, hOo, hv₀, hGs, hGv, hG⟩ := H.inv
  have hE₀ : p1hk8E C₁ v₀ = T z₀ := by rw [← hFz]; exact hF z₀ hz₀
  -- the change of centre
  obtain ⟨G₁, Φ₁, hG₁o, hG₁, hΦ₁s, hΦ₁⟩ := p1hk6_change hu hu' hDu hDu' δs h0s hmonos hed hR hℓ₀
    (v₀ := v₀) fun y => by
      have e : p1hk6Tg R u (ℓ z₀) (p1g20Sec C₁ v₀) y = T' z₀ y :=
        (congrArg (p1Mob (R (ℓ z₀) y)) (congrFun hE₀ y)).trans (hT' z₀ y).symm
      rw [e]; exact hh y
  have hΦ₁E : ∀ q ∈ G₁, ∀ y, p1hk8E C₂ (Φ₁ q) y = p1Mob (R q.1 y) (p1hk8E C₁ q.2 y) :=
    fun q hq y => (hΦ₁ q hq).2 y
  set v₀' : (C₂).W 0 := Φ₁ (ℓ z₀, v₀) with hv₀'
  have hE₀' : p1hk8E C₂ v₀' = T' z₀ := funext fun y => by
    rw [hv₀', hΦ₁E _ hG₁ y, hE₀, hT']
  refine ⟨v₀', ⟨?_, ?_⟩⟩
  · -- the forward map
    have hUd := p1nsi_isScDomain hUo
    have hpair : IsScSmooth (F := (ScBanach.const V).prod (C₁).W) U fun z => (ℓ z, F z) :=
      (hℓ.of_subset hUd (subset_univ _)).scPair hUd hFs
    set U' : Set (E 0) := U ∩ (fun z => (ℓ z, F z)) ⁻¹' G₁ with hU'
    have hU'o : IsOpen U' := (hpair 0).continuousOn_base.isOpen_inter_preimage hUo hG₁o
    refine ⟨U', fun z => Φ₁ (ℓ z, F z), hU'o, ⟨hz₀, by change (ℓ z₀, F z₀) ∈ G₁; rw [hFz]; exact hG₁⟩,
      IsScSmooth.comp (p1nsi_isScDomain hU'o) (p1nsi_isScDomain hG₁o) hΦ₁s
        (hpair.of_subset (p1nsi_isScDomain hU'o) inter_subset_left) (fun z hz => hz.2),
      by change Φ₁ (ℓ z₀, F z₀) = _; rw [hFz], fun z hz => funext fun y => ?_⟩
    rw [hΦ₁E _ hz.2 y, hF z hz.1, hT']
  -- the inverse
  obtain ⟨G₂, Φ₂, hG₂o, hG₂, hΦ₂s, hΦ₂⟩ := p1hk6_change hu' hu hDu' hDu δs h0s hmonos hed hRi hℓ₀
    (v₀ := v₀') fun y => by
      have e : p1hk6Tg Ri u' (ℓ z₀) (p1g20Sec C₂ v₀') y = p1hk8E C₁ v₀ y := by
        change p1Mob (Ri (ℓ z₀) y) (p1hk8E C₂ v₀' y) = _
        rw [hE₀']
        exact (congrArg (p1Mob (Ri (ℓ z₀) y)) (hT' z₀ y)).trans
          ((hRiR _ _ _).trans (congrFun hE₀ y).symm)
      rw [e]; exact p1hk8E_hemi v₀ y
  have hΦ₂E : ∀ q ∈ G₂, ∀ y, p1hk8E C₁ (Φ₂ q) y = p1Mob (Ri q.1 y) (p1hk8E C₂ q.2 y) :=
    fun q hq y => (hΦ₂ q hq).2 y
  have hw₀ : Φ₂ (ℓ z₀, v₀') = v₀ := p1hu7_E_inj (funext fun y => by
    rw [hΦ₂E _ hG₂ y, hE₀', hT', hRiR, hE₀])
  obtain ⟨Oα, α, hOαo, hv₀α, hαv, hαs, hev⟩ := hrec v₀' hE₀'
  have hOαd := p1nsi_isScDomain hOαo
  have hid : IsScSmooth (E := (C₂).W) (F := (C₂).W) Oα fun v => v :=
    (ScOperator.id (C₂).W).isScSmooth hOαd
  have hpair : IsScSmooth (F := (ScBanach.const V).prod (C₂).W) Oα fun v => (α v, v) :=
    hαs.scPair hOαd hid
  set N₁ : Set ((C₂).W 0) := Oα ∩ (fun v => (α v, v)) ⁻¹' G₂ with hN₁
  have hN₁o : IsOpen N₁ := (hpair 0).continuousOn_base.isOpen_inter_preimage hOαo hG₂o
  have hv₀N₁ : v₀' ∈ N₁ := ⟨hv₀α, by change (α v₀', v₀') ∈ G₂; rw [hαv]; exact hG₂⟩
  set w : (C₂).W 0 → (C₁).W 0 := fun v => Φ₂ (α v, v) with hw
  have hws : IsScSmooth N₁ w := IsScSmooth.comp (p1nsi_isScDomain hN₁o) (p1nsi_isScDomain hG₂o)
    hΦ₂s (hpair.of_subset (p1nsi_isScDomain hN₁o) inter_subset_left) fun v hv => hv.2
  have hw₀' : w v₀' = v₀ := by change Φ₂ (α v₀', v₀') = _; rw [hαv]; exact hw₀
  set N₂ : Set ((C₂).W 0) := N₁ ∩ w ⁻¹' O with hN₂
  have hN₂o : IsOpen N₂ := (hws 0).continuousOn_base.isOpen_inter_preimage hN₁o hOo
  have hv₀N₂ : v₀' ∈ N₂ := ⟨hv₀N₁, by rw [mem_preimage, hw₀']; exact hv₀⟩
  have hGws : IsScSmooth N₂ (fun v => G (w v)) :=
    IsScSmooth.comp (p1nsi_isScDomain hN₂o) (p1nsi_isScDomain hOo) hGs
      (hws.of_subset (p1nsi_isScDomain hN₂o) inter_subset_left) fun v hv => hv.2
  have hGw₀ : G (w v₀') = z₀ := by rw [hw₀', hGv]
  have hℓc : Continuous ℓ := continuousOn_univ.1 (hℓ 0).continuousOn_base
  have hq : ContinuousAt (fun v : (C₂).W 0 => (v, (w v, (ℓ (G (w v)) : V)))) v₀' := by
    have h1 : ContinuousAt w v₀' := (hws 0).continuousOn_base.continuousAt (hN₁o.mem_nhds hv₀N₁)
    have h2 : ContinuousAt (fun v => G (w v)) v₀' :=
      (hGws 0).continuousOn_base.continuousAt (hN₂o.mem_nhds hv₀N₂)
    exact continuousAt_id.prodMk (h1.prodMk (hℓc.continuousAt.comp h2))
  have hev' : ∀ᶠ v in 𝓝 v₀', ∀ z ∈ X, ℓ z = ℓ (G (w v)) → T z = p1hk8E C₁ (w v) →
      (∀ y, p1hk8E C₁ (w v) y = p1Mob (Ri (α v) y) (p1hk8E C₂ v y)) → α v = ℓ (G (w v)) := by
    have h2 : ∀ᶠ q : (C₂).W 0 × ((C₁).W 0 × V) in 𝓝 (v₀', (w v₀', ℓ (G (w v₀')))),
        ∀ z ∈ X, ℓ z = q.2.2 → T z = p1hk8E C₁ q.2.1 →
          (∀ y, p1hk8E C₁ q.2.1 y = p1Mob (Ri (α q.1) y) (p1hk8E C₂ q.1 y)) → α q.1 = q.2.2 := by
      rw [hGw₀, hw₀']; exact hev
    exact Filter.Tendsto.eventually hq h2
  obtain ⟨M, hM, hMo, hv₀M⟩ := _root_.mem_nhds_iff.1 hev'
  have hNo := hN₂o.inter hMo
  refine ⟨N₂ ∩ M, fun v => G (w v), hNo, ⟨hv₀N₂, hv₀M⟩,
    hGws.of_subset (p1nsi_isScDomain hNo) inter_subset_left, hGw₀, fun v hv => ?_⟩
  obtain ⟨hX, hTG⟩ := hG (w v) hv.1.2
  have hwE : ∀ y, p1hk8E C₁ (w v) y = p1Mob (Ri (α v) y) (p1hk8E C₂ v y) := hΦ₂E _ hv.1.1.2
  have hα := hM hv.2 _ hX rfl hTG hwE
  refine ⟨hX, funext fun y => ?_⟩
  rw [hT', ← hα, hTG, hwE, hRRi]

end Twist

/-! ## The local chart -/

section Loc

variable {E : ScBanach} {W : Set (E 0)} {Cc : Set (E 0)} {X : Set (E 0)} {T : E 0 → S2 → S2}
  {C : P1ggCentre} {d : ℝ}

/-- **A local chart into the model at the centre** from a chart read in the maps: the two maps are
sc-smooth, and the objects are represented at their values.  `A` is an open set on which the objects
have the maps `T`. -/
theorem p1hu7_loc (hX : IsScRetract E Cc X) (o : X) {q₀ : ULift.{1} X} {v₀ : C.W 0}
    (H : P1huMC X T C q₀.down.1 v₀) {A : Set (E 0)} (hA : IsOpen A) (hq₀ : q₀.down.1 ∈ A)
    {ob : ULift.{1} X → StableMap omS2 3 3 d}
    (hrep : ∀ q : ULift.{1} X, q.down.1 ∈ A → ∀ (R : ℝ) (z : p1ggcO C.W R),
      p1hk8E C z.down.1 = T q.down.1 → p1ggcRep C R (ob q) z) :
    ∃ (R : ℝ) (hR : 0 < R) (W : Set (ULift.{1} X)) (τ : ULift.{1} X → p1ggcO C.W R)
      (Z : Set (p1ggcO C.W R)) (g : p1ggcO C.W R → ULift.{1} X), q₀ ∈ W ∧ τ q₀ ∈ Z ∧
      (saUPolyR hX o).IsScSmoothOn (p1ggcPoly C.W hR) τ W ∧
      (∀ q ∈ W, p1ggcRep C R (ob q) (τ q)) ∧
      (p1ggcPoly C.W hR).IsScSmoothOn (saUPolyR hX o) g Z ∧
      ∀ z ∈ Z, p1ggcRep C R (ob (g z)) z := by
  obtain ⟨U, F, hUo, hz₀, hFs, hFz, hF⟩ := H.fwd
  obtain ⟨O, G, hOo, hv₀, hGs, hGv, hG⟩ := H.inv
  set R := ‖F q₀.down.1‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  have hπ : Continuous fun q : ULift.{1} X => (q.down.1 : E 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U' : Set (E 0) := (U ∩ F ⁻¹' ball 0 R) ∩ A with hU'
  have hU'o : IsOpen U' := ((hFs 0).continuousOn_base.isOpen_inter_preimage hUo isOpen_ball).inter hA
  set W : Set (ULift.{1} X) := (fun q => q.down.1) ⁻¹' U' with hW
  have hWo : IsOpen W := hU'o.preimage hπ
  have hWR : ∀ q ∈ W, ‖F q.down.1‖ < R := fun q hq => mem_ball_zero_iff.1 hq.1.2
  set τ : ULift.{1} X → p1ggcO C.W R := fun q =>
    if hq : ‖F q.down.1‖ < R then ULift.up ⟨F q.down.1, mem_ball_zero_iff.2 hq⟩
    else ULift.up ⟨0, mem_ball_self hR⟩ with hτdef
  have hτ : ∀ q ∈ W, (τ q).down.1 = F q.down.1 := fun q hq => by
    simp only [hτdef, dif_pos (hWR q hq)]
  have hq₀W : q₀ ∈ W := ⟨⟨hz₀, mem_ball_zero_iff.2 (by rw [hRdef]; linarith)⟩, hq₀⟩
  set O' : Set (C.W 0) := O ∩ G ⁻¹' A with hO'
  have hO'o : IsOpen O' := (hGs 0).continuousOn_base.isOpen_inter_preimage hOo hA
  have hv₀O' : v₀ ∈ O' := ⟨hv₀, by rw [mem_preimage, hGv]; exact hq₀⟩
  have hGX : ∀ v ∈ O', G v ∈ X := fun v hv => (hG v hv.1).1
  set Z : Set (p1ggcO C.W R) := {z | z.down.1 ∈ O'} with hZdef
  have hZo : IsOpen Z := hO'o.preimage (continuous_subtype_val.comp continuous_uliftDown)
  set g : p1ggcO C.W R → ULift.{1} X := fun z =>
    ULift.up (p1g34Ext O' G hGX q₀.down z.down.1) with hgdef
  have hg : ∀ z ∈ Z, (g z).down.1 = G z.down.1 := fun z hz => p1g34Ext_eq hGX q₀.down hz
  refine ⟨R, hR, W, τ, Z, g, hq₀W, ?_, ?_, fun q hq => ?_, ?_, fun z hz => ?_⟩
  · change (τ q₀).down.1 ∈ O'
    rw [hτ q₀ hq₀W, hFz]; exact hv₀O'
  · exact saC_isScSmoothOn_retract _ _ _ _ hWo (p1nsi_isScDomain hUo) hFs (fun q hq => hq.1.1) hτ
  · exact hrep q hq.2 R _ (by rw [hτ q hq]; exact hF _ hq.1.1)
  · exact saC_isScSmoothOn_retract _ _ _ _ hZo (p1nsi_isScDomain hO'o)
      (hGs.of_subset (p1nsi_isScDomain hO'o) inter_subset_left) (fun z hz => hz) hg
  · refine hrep (g z) (by rw [hg z hz]; exact hz.2) R z ?_
    rw [hg z hz]
    exact (hG _ hz.1).2.symm

end Loc

end GWMemoir
