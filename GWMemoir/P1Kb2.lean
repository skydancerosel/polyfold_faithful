import GWMemoir.P1Kb1
import GWMemoir.P1Ka1

/-!
# The bundle of a chart near an object without nodes, and its change by a family of Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 2.55 and
Proposition 3.39 (p. 98).

A chart whose bundle is of the form `p1bgBundle`, with a relation "the vector `v` represents the
form `ζ`", is compared near an object with domain `S²` with the bundle at a smooth centre `C`.

* `P1kbHv`: the two fibre maps near a point `x` between the fibres of the chart and the forms along
  the map of the centre `C`; the relation of forms is preserved in both directions;
* **`p1kb_to_of_halves`**: they give the local comparison `P1zbTo` of the bundles;
* `p1kb_amb`: a local sc-smooth map from the chart to the model is a map of the ambient spaces;
* **`p1kb_hv_twist`**: if the maps of a second chart over the same base are `R(ℓ(y), ·) · u_y`, with
  a smooth family `R` of Möbius maps, and its forms are the images `dR ζ`, then the fibre maps of
  the first chart at one centre give those of the second chart at every centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

/-! ## 1. The two fibre maps -/

section Hv

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)}

/-- **The two fibre maps near `x`** between the fibres of a chart and the forms along the map of the
smooth centre `C`; `z` is the chart map into the model at `C`. -/
def P1kbHv (Φ : P1FibFam V) {d : ℝ} (ob : ULift.{1} O → StableMap omS2 3 3 d)
    (Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop) (C : P1ggCentre)
    (z : ULift.{1} O → C.W 0) (x : ULift.{1} O) : Prop :=
  ∃ (G : Set ((parDom V W) 0)) (Ao : (parDom V W) 0 → Φ.X 0 →L[ℝ] (p1olbFb C) 0)
    (Bo : (parDom V W) 0 → (p1olbFb C) 0 →L[ℝ] Φ.X 0),
    IsOpen G ∧ x.down.1 ∈ G ∧ P1BvFib G Ao ∧ P1BvFib G Bo ∧
    ∀ y : ULift.{1} O, y.down.1 ∈ G →
      (∀ v ζ, Rp y v ζ → P1ollMod C (z y) (Ao y.down.1 v.1.down) (ob y) ζ) ∧
      ∀ w ζ, P1ollMod C (z y) w (ob y) ζ →
        Φ.P y.down.1.1 0 (Bo y.down.1 w) = Bo y.down.1 w ∧
        ∀ v : p1fLU Φ y.down.1.1, v.1.down = Bo y.down.1 w → Rp y v ζ

variable (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ) {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}

/-- **The bundle of a chart is, near `x`, the bundle at a smooth centre**, from the two fibre
maps. -/
theorem p1kb_to_of_halves {C : P1ggCentre} {R : ℝ}
    (hR : 0 < R) {x : ULift.{1} O} {τ : ULift.{1} O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → ULift.{1} O} {Wb : Set (ULift.{1} O)} (hxW : x ∈ Wb)
    (hτ : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ Wb (τ '' Wb))
    (hrep : ∀ y ∈ Wb, p1ggcRep C R (ob y) (τ y))
    (hex : ∀ y v, ∃ ζ, Rp y v ζ) (huq : ∀ y v w ζ, Rp y v ζ → Rp y w ζ → v = w)
    (H : P1kbHv Φ ob Rp C (fun y => (τ y).down.1) x) :
    P1zbTo (p1kaB hO o₀ DB ob Rp) C hR τ x := by
  classical
  obtain ⟨G, Ao, Bo, hG, hxG, hAo, hBo, H⟩ := H
  obtain ⟨A₁, hA₁, hAA⟩ := hAo.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hBo.ex
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U : Set (ULift.{1} O) := Wb ∩ {y | y.down.1 ∈ G} with hU
  have hUo : IsOpen U := hτ.isOpen_source.inter (hG.preimage hc)
  have hUW : U ⊆ Wb := inter_subset_left
  have hr : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ U (τ '' U) := by
    have h := hτ.restrict hUo hUW
    rw [h.image_eq]; exact h
  have hBA : ∀ y ∈ U, ∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → Bo y.down.1 (Ao y.down.1 ζ) = ζ :=
    fun y hy ζ hζ => by
      let v : p1fLU Φ y.down.1.1 := ⟨⟨ζ⟩, (p1f_mem_LU Φ).2 hζ⟩
      obtain ⟨ϖ, hϖ⟩ := hex y v
      have h3 := (H y hy.2).2 _ ϖ ((H y hy.2).1 v ϖ hϖ)
      let v' : p1fLU Φ y.down.1.1 := ⟨⟨Bo y.down.1 (Ao y.down.1 ζ)⟩, (p1f_mem_LU Φ).2 h3.1⟩
      exact congrArg (fun q : p1fLU Φ y.down.1.1 => q.1.down) (huq y v' v ϖ (h3.2 v' rfl) hϖ)
  have hBK : ∀ y ∈ U, ∀ w, Φ.P y.down.1.1 0 (Bo y.down.1 w) = Bo y.down.1 w := fun y hy w => by
    obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (hrep y (hUW hy)) w
    exact ((H y hy.2).2 w ζ hζ).1
  have hAB : ∀ y ∈ U, ∀ w, Ao y.down.1 (Bo y.down.1 w) = w := fun y hy w => by
    obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (hrep y (hUW hy)) w
    have h3 := (H y hy.2).2 w ζ hζ
    let v : p1fLU Φ y.down.1.1 := ⟨⟨Bo y.down.1 w⟩, (p1f_mem_LU Φ).2 h3.1⟩
    exact ((H y hy.2).1 v ζ (h3.2 v rfl)).uniq hζ
  -- an open set of the ambient space which cuts out `U`
  obtain ⟨G₁, hG₁, hG₁U⟩ := (Topology.IsInducing.subtypeVal.comp
    (Homeomorph.ulift (X := O)).isInducing).isOpen_iff.1 hUo
  have hmem : ∀ y : ULift.{1} O, y.down.1 ∈ G₁ ↔ y ∈ U := fun y => by rw [← hG₁U]; rfl
  set G₂ := G₁ ∩ G with hG₂
  have hG₂o : IsOpen G₂ := hG₁.inter hG
  have hdG : IsScDomain ((parDom V W).prod (p1olbFb C)) (G₂ ×ˢ univ) := P1BvFib.dom hG₂o
  have hAo' := hAo.mono hG₂o inter_subset_right
  have hBo' := hBo.mono hG₂o inter_subset_right
  let B : (parDom V W) 0 × (p1olbFb C) 0 → Φ.X 0 := fun q => if q.1 ∈ G₂ then Bo q.1 q.2 else 0
  have hBe : ∀ u ∈ G₂, ∀ w, B (u, w) = Bo u w := fun u hu w => if_pos hu
  have hsG : ∀ {X : ScBanach}, (G₂ ×ˢ (univ : Set (X 0))) ⊆ G ×ˢ univ := fun {X} =>
    prod_mono inter_subset_right subset_rfl
  have hfib : P1BtFibPart (p1bgBundle hO o₀ DB) (cpB (p1ollUni (p1ggcPoly C.W hR)) C.W (p1olbFb C))
      (p1bt4Fwd (p1ollUni (p1ggcPoly C.W hR)) C.W (p1olbFb C) τ fun q => Ao q.1 q.2)
      U (τ '' U) :=
    p1bt4_fibPart hO o₀ DB (Ψ := p1ollUni (p1ggcPoly C.W hR)) (τ := τ) (σ := σ) hr hG₂o
      (fun y hy => ⟨(hmem y).2 hy, hy.2⟩) hAo'.sm
      (hA₁.of_subset (P1BvFib.dom hG₂o) (prod_mono inter_subset_right subset_rfl))
      (fun u hu => hAA u hu.2) (B := B)
      (fun u hu w => by
        by_cases hu' : u ∈ G₂
        · rw [hBe u hu']; exact hBK ⟨⟨u, hu⟩⟩ ((hmem ⟨⟨u, hu⟩⟩).1 hu'.1) w
        · change Φ.P u.1 0 (if u ∈ G₂ then _ else _) = if u ∈ G₂ then _ else _
          rw [if_neg hu', map_zero])
      (hBo'.sm.congr hdG fun q hq => (hBe q.1 hq.1 q.2).symm)
      (hB₁.of_subset (P1BvFib.dom hG₂o) (prod_mono inter_subset_right subset_rfl))
      (fun u hu w => (hBB u hu.2 w).trans (hBe u hu _).symm)
      (fun y hy ζ hζ => (hBe _ ⟨(hmem y).2 hy, hy.2⟩ _).trans (hBA y hy ζ hζ))
      (fun y hy w => (congrArg (Ao y.down.1) (hBe _ ⟨(hmem y).2 hy, hy.2⟩ w)).trans (hAB y hy w))
  let Θ : P1bgY (O := O) Φ → p1olbK C.W (p1olbFb C) R := fun k =>
    p1olbMk (τ (p1bgP Φ k)) (Ao k.down.1.1 k.down.1.2)
  have hmb : MBLocIso (p1bgBundle hO o₀ DB) (p1olbBun C hR) τ Θ U (τ '' U) :=
    ⟨fun _ _ => rfl, ⟨σ, hr⟩, hfib.1, hfib.2⟩
  have hΘc : ContinuousOn Θ (p1bgP Φ ⁻¹' U) := by
    obtain ⟨Ψ, hΨ⟩ := hfib.1
    exact hΨ.isScSmoothOn.continuousOn
  have hRp : ∀ y ∈ U, ∀ v ζ, Rp y v ζ ↔ P1ollMod C (τ y).down.1 (Ao y.down.1 v.1.down) (ob y) ζ :=
    fun y hy v ζ => ⟨(H y hy.2).1 v ζ, fun h => ((H y hy.2).2 _ ζ h).2 v
      (hBA y hy _ ((p1f_mem_LU Φ).1 v.2)).symm⟩
  refine ⟨U, Θ, ⟨hxW, hxG⟩, hmb, fun (y : ULift.{1} O) hy => ?_, fun k hk ζ => hRp _ hk _ ζ⟩
  -- the fibres
  have hl := isLinearMap_p1bgFib Φ y
  have hk : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, k.1.down.1.1 = y.down.1 := fun k =>
    congrArg (fun z : ULift.{1} O => z.down.1) k.2
  have hk' : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, p1olbP C.W (p1olbFb C) R (Θ k.1) = τ y := fun k =>
    congrArg τ k.2
  have hext : ∀ a b : p1olbP C.W (p1olbFb C) R ⁻¹' {τ y}, p1olbCo a.1 = p1olbCo b.1 → a = b :=
    fun a b h => Subtype.ext (p1olbK_ext (a.2.trans b.2.symm) h)
  have ht : ∃ t : p1bgP (O := O) Φ ⁻¹' {y} →L[ℝ] p1olbP C.W (p1olbFb C) R ⁻¹' {τ y},
      ∀ k, (t k : p1olbK C.W (p1olbFb C) R) = Θ k := by
    refine ⟨{ toFun := fun k => ⟨Θ k.1, hk' k⟩
              map_add' := fun a b => hext _ _ ?_
              map_smul' := fun c a => hext _ _ ?_
              cont := Continuous.subtype_mk (hΘc.comp_continuous continuous_subtype_val
                fun k => by rw [mem_preimage, show p1bgP Φ k.1 = y from k.2]; exact hy) _ },
      fun k => rfl⟩
    · change Ao (a + b).1.down.1.1 (a + b).1.down.1.2 =
        Ao a.1.down.1.1 a.1.down.1.2 + Ao b.1.down.1.1 b.1.down.1.2
      have e := fun (k : p1bgP (O := O) Φ ⁻¹' {y}) (v : Φ.X 0) =>
        congrArg (fun T : Φ.X 0 →L[ℝ] (p1olbFb C) 0 => T v) (congrArg Ao (hk k))
      refine (e (a + b) _).trans (Eq.trans ?_ (congrArg₂ (· + ·) (e a _) (e b _)).symm)
      exact (congrArg _ (hl.map_add a b)).trans (map_add _ _ _)
    · change Ao (c • a).1.down.1.1 (c • a).1.down.1.2 = c • Ao a.1.down.1.1 a.1.down.1.2
      have e := fun (k : p1bgP (O := O) Φ ⁻¹' {y}) (v : Φ.X 0) =>
        congrArg (fun T : Φ.X 0 →L[ℝ] (p1olbFb C) 0 => T v) (congrArg Ao (hk k))
      refine (e (c • a) _).trans (Eq.trans ?_ (congrArg (c • ·) (e a _)).symm)
      exact (congrArg _ (hl.map_smul c a)).trans (map_smul _ _ _)
  exact ht

end Hv

/-! ## 2. Chart maps into the model as maps of the ambient spaces -/

section Amb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)}

/-- **A local sc-smooth map into the model** is near every point the restriction of an sc-smooth map
of the ambient space. -/
theorem p1kb_amb (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) {W' : ScBanach} {R : ℝ}
    (hR : 0 < R) {τ : ULift.{1} O → p1ggcO W' R} {S : Set (ULift.{1} O)}
    (h : (saUPolyR hO o₀).IsScSmoothOn (p1ggcPoly W' hR) τ S) {x : ULift.{1} O} (hx : x ∈ S) :
    ∃ (G : Set ((parDom V W) 0)) (f : (parDom V W) 0 → W' 0),
      IsOpen G ∧ x.down.1 ∈ G ∧ IsScSmooth G f ∧
      ∀ y : ULift.{1} O, y.down.1 ∈ G → y ∈ S ∧ f y.down.1 = (τ y).down.1 := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have hc' : (p1ggcPoly W' hR).IsChart (saURetractChart (p1ggc_isScRetract_ball W' R)
      ⟨0, Metric.mem_ball_self hR⟩) := (p1ggcPoly W' hR).isChart_of_mem (mem_singleton _)
  have h1 := h.smooth _ _ hc hc' S h.isOpen (fun y hy => ⟨hy, mem_univ _⟩) fun _ _ => mem_univ _
  obtain ⟨r, hr⟩ := id hO
  have hinj : Topology.IsInducing fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨S₁, hS₁o, hS₁⟩ := hinj.isOpen_iff.1 h.isOpen
  have hmem : ∀ y : ULift.{1} O, y ∈ S ↔ y.down.1 ∈ S₁ := fun y => by rw [← hS₁]; rfl
  have hret : (r.restrict hS₁o).retract = (saURetractChart hO o₀) '' S := by
    rw [r.restrict_retract, hr]
    ext u
    constructor
    · rintro ⟨hu, hu1⟩
      exact ⟨⟨⟨u, hu⟩⟩, (hmem ⟨⟨u, hu⟩⟩).2 hu1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.down.2, (hmem y).1 hy⟩
  have h2 := h1.comp_isScSmooth (r.restrict hS₁o) hret
  have hUo : IsOpen (r.restrict hS₁o).U := by
    obtain ⟨U', hU', e⟩ := (r.restrict hS₁o).relOpen.relOpen
    have e' : (r.restrict hS₁o).U = U' := e.trans (by rw [univ_prod_univ, inter_univ])
    rw [e']
    exact hU'
  have hfix : ∀ y : ULift.{1} O, r y.down.1 = y.down.1 := fun y => by
    refine r.apply_eq_self_of_mem_retract ?_
    rw [hr]; exact y.down.2
  have hOU : ∀ y : ULift.{1} O, y.down.1 ∈ r.U := fun y =>
    r.retract_subset (by rw [hr]; exact y.down.2)
  refine ⟨_, _, hUo, ⟨hOU x, ?_⟩, h2, fun y hy => ?_⟩
  · rw [mem_preimage, hfix]; exact (hmem x).1 hx
  · have hyS : y ∈ S := (hmem y).2 (by
      have h := hy.2
      rw [mem_preimage, hfix] at h
      exact h)
    refine ⟨hyS, ?_⟩
    have e : (saURetractChart hO o₀).symm (r y.down.1) = y := by
      rw [hfix y]
      exact (saURetractChart hO o₀).toPartialEquiv.left_inv (mem_univ y)
    exact congrArg (fun z : ULift.{1} O => (τ z).down.1) e

end Amb

/-! ## 3. The change by a family of Möbius maps -/

section Push

/-- `dR ζ` is anti-linear along `R · w` for `ζ` anti-linear along `w`. -/
lemma p1kbPush_anti {c : S2 → p1Conf3} {w : S2 → S2} {ζ : Form E2 sphere3} {y : S2}
    (h : ζ y ∈ sphere3.antiLinearForms jStd (w y) y) :
    p1kbPush c w ζ y ∈ sphere3.antiLinearForms jStd (p1Mob (c y) (w y)) y := by
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have h1 := (NodalSurface.mem_antiLinearForms _ _).1 h v
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (w y) (jStd.J (w y) (ζ y v)) =
      jStd.J (p1Mob (c y) (w y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (w y) (ζ y v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (ζ y v)) (p1bz10_d_J (p1MobAut (c y)) (w y))
  change jStd.J (p1Mob (c y) (w y)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (w y) (ζ y v)) =
    -(mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (w y) (ζ y (sphere3.j.J y v)))
  rw [← h2]
  exact (congrArg _ h1).trans (map_neg _ _)

/-- `dR (dR⁻¹ ζ) = ζ`. -/
lemma p1kbPush_push {c c' : S2 → p1Conf3} {w : S2 → S2}
    (h : ∀ y q, p1Mob (c y) (p1Mob (c' y) q) = q)
    (ζ : Form E2 sphere3) : p1kbPush c (fun y => p1Mob (c' y) (w y)) (p1kbPush c' w ζ) = ζ := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c' y)) (w y) :=
    (contMDiff_p1Mob_left (c' y)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob (c y)) (p1Mob (c' y) (w y)) :=
    (contMDiff_p1Mob_left (c y)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp (w y) h2 h1
  have h4 : p1Mob (c y) ∘ p1Mob (c' y) = id := funext fun q => h y q
  rw [h4, mfderiv_id] at h3
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T (ζ y v)) h3).symm

variable {C : P1ggCentre} {d : ℝ} {α : StableMap omS2 3 3 d}

/-- **A represented form in terms of a given identification of the domain** and of the map of the
point of the model. -/
theorem p1kb_mod_at {z : C.W 0} {w : (p1olbFb C) 0} {ζ : Form E2 α.dom} (φ : α.dom.Iso sphere3)
    (hu : ∀ y, p1hsU C z y = α.u (φ.symm.φ y)) :
    P1ollMod C z w α ζ ↔
      (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
        sphere3.antiLinearForms jStd (p1hsU C z y) y) ∧
      IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1ollRd C.u (p1g20Sec C z) (φ.symm.pullbackForm ζ)) w.1 := by
  obtain ⟨hc₀, hr₀⟩ := p1g20Sec_spec C z
  constructor
  · rintro ⟨φ', η, hc, hr, he, ha, hw⟩
    have e1 : η = p1g20Sec C z := p1olb_rep_eq C hc hr hc₀ hr₀
    have e2 : (φ'.symm.pullbackForm ζ : Form E2 sphere3) = φ.symm.pullbackForm ζ := by
      have h : φ'.symm.φ = φ.symm.φ := Diffeomorph.ext fun y => p1ol_iso_sub φ' φ y
      funext y
      change (ζ (φ'.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ'.symm.φ y) =
        (ζ (φ.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm.φ y)
      rw [h]
    rw [e1, e2] at hw
    refine ⟨fun y => ?_, hw⟩
    rw [hu y, ← p1ol_iso_sub φ' φ y, ← e2]
    exact ha y
  · rintro ⟨ha, hw⟩
    exact ⟨φ, _, hc₀, hr₀, hu, fun y => by rw [← hu y]; exact ha y, hw⟩

end Push

section Twist

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} {d d' : ℝ}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-- **The object `α'` is the change of `α` by the family `c` of Möbius maps**, in the coordinates of
the sphere with the marked points `e₀, e₁, e₂`, and `v` represents `dM_c ζ` along `α'` when it
represents `ζ` along `α`; `z`, `z'` are the points of the models at `C`, `C'`. -/
def P1kbTw {L : Type 1} (α : StableMap omS2 3 3 d) (α' : StableMap omS2 3 3 d')
    (Rp : L → Form E2 α.dom → Prop) (Rp' : L → Form E2 α'.dom → Prop) (c : S2 → p1Conf3)
    {C C' : P1ggCentre} (z : C.W 0) (z' : C'.W 0) : Prop :=
  ∃ (φ : α.dom.Iso sphere3) (φ' : α'.dom.Iso sphere3),
    (∀ y, p1hsU C z y = α.u (φ.symm.φ y)) ∧ (∀ y, p1hsU C' z' y = α'.u (φ'.symm.φ y)) ∧
    (∀ y, p1hsU C' z' y = p1Mob (c y) (p1hsU C z y)) ∧
    ∀ v ζ ζ', (φ'.symm.pullbackForm ζ' : Form E2 sphere3) =
      p1kbPush c (p1hsU C z) (φ.symm.pullbackForm ζ) → (Rp' v ζ' ↔ Rp v ζ)

lemma p1kb_pull_symm {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) (ϑ : Form E2 sphere3) :
    (φ.symm.pullbackForm (φ.pullbackForm ϑ) : Form E2 sphere3) = ϑ := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => φ.φ.apply_symm_apply y) ϑ

variable {ob : ULift.{1} O → StableMap omS2 3 3 d} {ob' : ULift.{1} O → StableMap omS2 3 3 d'}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {Rp' : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob' y).dom → Prop}
  {C C' : P1ggCentre} {z : ULift.{1} O → C.W 0} {z' : ULift.{1} O → C'.W 0} {x : ULift.{1} O}

/-- **The change of the fibre maps by a smooth family of Möbius maps.** -/
theorem p1kb_hv_twist (H : P1kbHv Φ ob Rp C z x) {R Ri : Pa → S2 → p1Conf3} {Λ : Set Pa}
    (hR : P1hkTw R Λ) (hRi : P1hkTw Ri Λ)
    (hRRi : ∀ p y w, p1Mob (R p y) (p1Mob (Ri p y) w) = w)
    (hRiR : ∀ p y w, p1Mob (Ri p y) (p1Mob (R p y) w) = w)
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hx : x.down.1 ∈ G)
    {S : (parDom V W) 0 → C.W 0} (hS : IsScSmooth (E := parDom V W) (F := C.W) G S)
    {S' : (parDom V W) 0 → C'.W 0} (hS' : IsScSmooth (E := parDom V W) (F := C'.W) G S')
    {ℓ : (parDom V W) 0 → (ScBanach.const Pa) 0}
    (hℓ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G ℓ) (hℓ₀ : ℓ x.down.1 ∈ Λ)
    (hz : ∀ y : ULift.{1} O, y.down.1 ∈ G → S y.down.1 = z y ∧ S' y.down.1 = z' y)
    (hT : ∀ y : ULift.{1} O, y.down.1 ∈ G →
      P1kbTw (ob y) (ob' y) (Rp y) (Rp' y) (R (ℓ y.down.1)) (z y) (z' y)) :
    P1kbHv Φ ob' Rp' C' z' x := by
  obtain ⟨G₀, Ao, Bo, hG₀, hxG₀, hAo, hBo, H⟩ := H
  obtain ⟨φ₀, φ₀', -, -, hu₀, -⟩ := hT x hx
  have hz₀ := hz x hx
  obtain ⟨G₁, hG₁, hxG₁, hG₁G, T, hTf, HT⟩ := p1kb_change C C' hR hG hx hS hℓ hℓ₀ fun y => by
    rw [hz₀.1, ← hu₀ y]; exact ncM_ex_mem_hemi _ _
  obtain ⟨G₂, hG₂, hxG₂, hG₂G, T', hTf', HT'⟩ := p1kb_change C' C hRi hG hx hS' hℓ hℓ₀ fun y => by
    rw [hz₀.2, hu₀ y, hRiR]; exact ncM_ex_mem_hemi _ _
  have hGo : IsOpen (G₀ ∩ (G₁ ∩ G₂)) := hG₀.inter (hG₁.inter hG₂)
  refine ⟨G₀ ∩ (G₁ ∩ G₂), fun u => (T u).comp (Ao u), fun u => (Bo u).comp (T' u), hGo,
    ⟨hxG₀, hxG₁, hxG₂⟩,
    P1BvFib.comp hGo (hTf.mono hGo fun u hu => hu.2.1) (hAo.mono hGo fun u hu => hu.1),
    P1BvFib.comp hGo (hBo.mono hGo fun u hu => hu.1) (hTf'.mono hGo fun u hu => hu.2.2),
    fun y hy => ?_⟩
  obtain ⟨φ, φ', h1, h2, h3, h4⟩ := hT y (hG₁G hy.2.1)
  obtain ⟨e1, e2⟩ := hz y (hG₁G hy.2.1)
  obtain ⟨hc, hr⟩ := p1g20Sec_spec C (z y)
  obtain ⟨hc', hr'⟩ := p1g20Sec_spec C' (z' y)
  set c := R (ℓ y.down.1) with hcdef
  set ci := Ri (ℓ y.down.1) with hcidef
  have h3' : ∀ q, p1hsU C (z y) q = p1Mob (ci q) (p1hsU C' (z' y) q) := fun q => by
    rw [h3 q]; exact (hRiR _ _ _).symm
  have hw : p1hsU C (z y) = fun q => p1Mob (ci q) (p1hsU C' (z' y) q) := funext h3'
  have hw' : p1hsU C' (z' y) = fun q => p1Mob (c q) (p1hsU C (z y) q) := funext h3
  -- the form of the first chart from the one of the second
  have key : ∀ ζ' : Form E2 (ob' y).dom, ∃ ζ : Form E2 (ob y).dom,
      (φ.symm.pullbackForm ζ : Form E2 sphere3) =
        p1kbPush ci (p1hsU C' (z' y)) (φ'.symm.pullbackForm ζ') ∧
      (φ'.symm.pullbackForm ζ' : Form E2 sphere3) =
        p1kbPush c (p1hsU C (z y)) (φ.symm.pullbackForm ζ) := fun ζ' => by
    refine ⟨φ.pullbackForm (p1kbPush ci (p1hsU C' (z' y)) (φ'.symm.pullbackForm ζ')),
      p1kb_pull_symm φ _, ?_⟩
    rw [p1kb_pull_symm, hw]
    exact (p1kbPush_push (hRRi _) _).symm
  refine ⟨fun v ζ' hv => ?_, fun w ζ' hm => ?_⟩
  · obtain ⟨ζ, hζ, hζ'⟩ := key ζ'
    have hm := (H y hy.1).1 v ζ ((h4 v ζ ζ' hζ').1 hv)
    obtain ⟨ha, hrw⟩ := (p1kb_mod_at φ h1).1 hm
    have ha' : ∀ q : S2, (φ'.symm.pullbackForm ζ' : Form E2 sphere3) q ∈
        sphere3.antiLinearForms jStd (p1hsU C' (z' y) q) q := fun q => by
      rw [hζ', h3 q]; exact p1kbPush_anti (ha q)
    refine (p1kb_mod_at φ' h2).2 ⟨ha', ?_⟩
    have ha₂ := p1ollRd_anti (η := p1g20Sec C' (z' y)) ha'
    rw [hζ'] at ha₂ ⊢
    exact HT _ hy.2.1 (p1g20Sec C (z y)) (p1g20Sec C' (z' y)) hc (by rw [e1]; exact hr)
      (fun q => (h3 q).symm) (φ.symm.pullbackForm ζ) ha₂ _ hrw
  · obtain ⟨ζ, hζ, hζ'⟩ := key ζ'
    obtain ⟨ha', hrw⟩ := (p1kb_mod_at φ' h2).1 hm
    have ha : ∀ q : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) q ∈
        sphere3.antiLinearForms jStd (p1hsU C (z y) q) q := fun q => by
      rw [hζ, h3' q]; exact p1kbPush_anti (ha' q)
    have ha₂ := p1ollRd_anti (η := p1g20Sec C (z y)) ha
    have k : IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (p1ollRd C.u (p1g20Sec C (z y)) (φ.symm.pullbackForm ζ)) (T' y.down.1 w).1 := by
      rw [hζ] at ha₂ ⊢
      exact HT' _ hy.2.2 (p1g20Sec C' (z' y)) (p1g20Sec C (z y)) hc' (by rw [e2]; exact hr')
        (fun q => (h3' q).symm) (φ'.symm.pullbackForm ζ') ha₂ _ hrw
    have hm₁ : P1ollMod C (z y) (T' y.down.1 w) (ob y) ζ := (p1kb_mod_at φ h1).2 ⟨ha, k⟩
    obtain ⟨b1, b2⟩ := (H y hy.1).2 _ ζ hm₁
    exact ⟨b1, fun v hv => (h4 v ζ ζ' hζ').2 (b2 v hv)⟩

end Twist

end GWMemoir
