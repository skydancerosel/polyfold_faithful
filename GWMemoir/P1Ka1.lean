import GWMemoir.P1Zb8
import GWMemoir.P1BunY9

/-!
# The comparison of two bundles over retracts from fibre maps in both directions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, §3.6
(Proposition 3.39) and Theorem 1.8, for two charts whose bundles are of the form `p1bgBundle` over
retracts `O`, `O'`, with a relation "the vector `v` represents the form `ζ`".

* `p1kaB`: the bundle chart with forms;
* `P1kaGeo`: a map of the fibres is the pull-back of forms along every isomorphism of the objects;
* `P1kaHalf`: ambient fibre maps near a point, in one direction;
* **`p1ka_locAt_of_halves`**: a local comparison of the bases and fibre maps in both directions give
  the local comparison `P1zbLocAt` of the bundles.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

section Gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ) {d : ℝ}
  (ob : ULift.{1} O → StableMap omS2 3 3 d)
  (Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ') (ob' : ULift.{1} O' → StableMap omS2 3 3 d)
  (Rp' : ∀ y : ULift.{1} O', p1fLU Φ' y.down.1.1 → Form E2 (ob' y).dom → Prop)

/-- **The bundle chart with forms** over a retract: the strong bundle `p1bgBundle` and a relation
`Rp y v ζ` between the vectors of the fibre and the forms on the object. -/
def p1kaB : P1zbB d where
  O := ULift.{1} O
  P := saUPolyR hO o₀
  ob := ob
  K := P1bgY (O := O) Φ
  p := p1bgP (O := O) Φ
  B := p1bgBundle hO o₀ DB
  Rep k ξ := Rp (p1bgP Φ k) (p1bz8Vec k) ξ

/-- **A map of the fibres is the pull-back of forms** along every isomorphism of the objects. -/
def P1kaGeo (y : ULift.{1} O) (y' : ULift.{1} O')
    (t : p1fLU Φ y.down.1.1 → p1fLU Φ' y'.down.1.1) : Prop :=
  ∀ (f : (ob y).Iso (ob' y')) v ζ, Rp y v ζ → Rp' y' (t v) (f.symm.φ.pullbackForm ζ)

/-- **Ambient fibre maps near `x`**: at the points near `x`, along every isomorphism with an object
of the second chart, they preserve the fibres and are the pull-back of forms. -/
def P1kaHalf (x : ULift.{1} O) : Prop :=
  ∃ (G : Set ((parDom V W) 0)) (A : (parDom V W) 0 → Φ.X 0 →L[ℝ] Φ'.X 0), IsOpen G ∧
    x.down.1 ∈ G ∧ P1BvFib G A ∧ ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 ∈ G →
      Nonempty ((ob y).Iso (ob' y')) →
      (∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → Φ'.P y'.down.1.1 0 (A y.down.1 ζ) = A y.down.1 ζ) ∧
      ∀ t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' y'.down.1.1,
        (∀ v, (t v).1.down = A y.down.1 v.1.down) → P1kaGeo ob Rp ob' Rp' y y' t

variable {hO o₀ DB ob Rp hO' o₀' DB' ob' Rp'}

/-- The vectors are determined by the forms. -/
lemma p1ka_uniq (hA : (p1kaB hO o₀ DB ob Rp).Good) {y : ULift.{1} O} {v w : p1fLU Φ y.down.1.1}
    {ζ : Form E2 (ob y).dom} (hv : Rp y v ζ) (hw : Rp y w ζ) : v = w := by
  let k : P1bgY (O := O) Φ := ULift.up ⟨(y.down.1, v.1.down), y.down.2, (p1f_mem_LU Φ).1 v.2⟩
  let k' : P1bgY (O := O) Φ := ULift.up ⟨(y.down.1, w.1.down), y.down.2, (p1f_mem_LU Φ).1 w.2⟩
  have h : k = k' := hA.uniq k k' rfl (StableMap.Iso.refl (ob y)) ζ hv (by
    have e : (StableMap.Iso.refl (ob y)).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    exact e.symm ▸ hw)
  have h2 := congrArg (fun k : P1bgY (O := O) Φ => (k.down : (parDom V W) 0 × Φ.X 0).2) h
  exact Subtype.ext (ULift.ext _ _ h2)

/-- Every vector represents a form. -/
lemma p1ka_ex (hA : (p1kaB hO o₀ DB ob Rp).Good) (y : ULift.{1} O) (v : p1fLU Φ y.down.1.1) :
    ∃ ζ, Rp y v ζ :=
  hA.ex (ULift.up ⟨(y.down.1, v.1.down), y.down.2, (p1f_mem_LU Φ).1 v.2⟩ : P1bgY (O := O) Φ)

/-- Maps of the fibres in both directions which are the pull-back of forms are inverse to each
other. -/
lemma p1ka_geo_inv (hA : (p1kaB hO o₀ DB ob Rp).Good) {y : ULift.{1} O} {y' : ULift.{1} O'}
    (f : (ob y).Iso (ob' y')) {t : p1fLU Φ y.down.1.1 → p1fLU Φ' y'.down.1.1}
    {s : p1fLU Φ' y'.down.1.1 → p1fLU Φ y.down.1.1} (ht : P1kaGeo ob Rp ob' Rp' y y' t)
    (hs : P1kaGeo ob' Rp' ob Rp y' y s) (v : p1fLU Φ y.down.1.1) : s (t v) = v := by
  obtain ⟨ζ, hζ⟩ := p1ka_ex hA y v
  have h := hs f.symm _ _ (ht f v ζ hζ)
  have e : f.symm.symm.φ.pullbackForm (f.symm.φ.pullbackForm ζ) = ζ := by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => f.φ.φ.symm_apply_apply x) ζ
  rw [e] at h
  exact p1ka_uniq hA h hζ

set_option maxHeartbeats 1000000 in
-- the fibre part, the base part and the forms are combined
/-- **The local comparison of two bundles over retracts** from a local comparison of the bases and
fibre maps in both directions. -/
theorem p1ka_locAt_of_halves (hA : (p1kaB hO o₀ DB ob Rp).Good)
    (hB : (p1kaB hO' o₀' DB' ob' Rp').Good) {q : ULift.{1} O} {q' : ULift.{1} O'}
    (hb : P1zfLocAt (saUPolyR hO o₀) ob (saUPolyR hO' o₀') ob' q q')
    (H : P1kaHalf ob Rp ob' Rp' q) (H' : P1kaHalf ob' Rp' ob Rp q') :
    P1zbLocAt (p1kaB hO o₀ DB ob Rp) (p1kaB hO' o₀' DB' ob' Rp') q q' := by
  classical
  obtain ⟨V₀, τ, σ, hV₀, hq, rfl, hi, hτ⟩ := hb
  obtain ⟨G, A, hG, hqG, hFA, HA⟩ := H
  obtain ⟨G', B, hG', hqG', hFB, HB⟩ := H'
  have hcd : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hcd' : Continuous fun y : ULift.{1} O' => (y.down : (parDom V' W') 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U : Set (ULift.{1} O) := (V₀ ∩ {y | y.down.1 ∈ G}) ∩ τ ⁻¹' {y | y.down.1 ∈ G'} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen (V₀ ∩ τ ⁻¹' {y | y.down.1 ∈ G'}) :=
      hτ.isScSmoothOn.continuousOn.isOpen_inter_preimage hV₀ (hG'.preimage hcd')
    have e : U = (V₀ ∩ τ ⁻¹' {y | y.down.1 ∈ G'}) ∩ {y | y.down.1 ∈ G} := by
      rw [hU, inter_right_comm]
    rw [e]; exact h1.inter (hG.preimage hcd)
  have hUV : U ⊆ V₀ := fun y hy => hy.1.1
  have hr := hτ.restrict hUo hUV
  have hUeq := hr.image_eq
  have hr' : (saUPolyR hO o₀).IsScDiffeoOn (saUPolyR hO' o₀') τ σ U (τ '' U) := by
    rw [hUeq]; exact hr
  have hστ : ∀ y ∈ U, σ (τ y) = y := fun y hy => hr'.left_inv y hy
  -- the fibre maps at the points
  have h1 : ∀ y ∈ U, ∀ ζ, Φ.P y.down.1.1 0 ζ = ζ →
      Φ'.P (τ y).down.1.1 0 (A y.down.1 ζ) = A y.down.1 ζ := fun y hy =>
    (HA y (τ y) hy.1.2 (hi y hy.1.1)).1
  have h2 : ∀ y ∈ U, ∀ ζ, Φ'.P (τ y).down.1.1 0 ζ = ζ →
      Φ.P y.down.1.1 0 (B (τ y).down.1 ζ) = B (τ y).down.1 ζ := fun y hy =>
    (HB (τ y) y hy.2 ((hi y hy.1.1).map fun f => f.symm)).1
  have mkL : ∀ {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
      [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] (Φ₁ : P1FibFam V₁)
      (Φ₂ : P1FibFam V₂) (a : V₁) (b : V₂) (L : Φ₁.X 0 →L[ℝ] Φ₂.X 0)
      (_ : ∀ ζ, Φ₁.P a 0 ζ = ζ → Φ₂.P b 0 (L ζ) = L ζ),
      ∃ t : p1fLU Φ₁ a →L[ℝ] p1fLU Φ₂ b, ∀ v, (t v).1.down = L v.1.down := by
    intro V₁ V₂ _ _ _ _ _ _ Φ₁ Φ₂ a b L hL
    let L' : ULift.{1} (Φ₁.X 0) →L[ℝ] ULift.{1} (Φ₂.X 0) :=
      ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := Φ₂.X 0)).symm : Φ₂.X 0 →L[ℝ] _).comp
        (L.comp ((ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := Φ₁.X 0)) :
          ULift.{1} (Φ₁.X 0) →L[ℝ] _))
    exact ⟨(L'.comp (p1fLU Φ₁ a).subtypeL).codRestrict (p1fLU Φ₂ b) fun v =>
      (p1f_mem_LU Φ₂).2 (hL _ ((p1f_mem_LU Φ₁).1 v.2)), fun v => rfl⟩
  have ht : ∀ y ∈ U, ∃ t : p1fLU Φ y.down.1.1 →L[ℝ] p1fLU Φ' (τ y).down.1.1,
      (∀ v, (t v).1.down = A y.down.1 v.1.down) ∧ P1kaGeo ob Rp ob' Rp' y (τ y) t := fun y hy => by
    obtain ⟨t, h⟩ := mkL Φ Φ' _ _ (A y.down.1) (h1 y hy)
    exact ⟨t, h, (HA y (τ y) hy.1.2 (hi y hy.1.1)).2 t h⟩
  have hs : ∀ y ∈ U, ∃ s : p1fLU Φ' (τ y).down.1.1 →L[ℝ] p1fLU Φ y.down.1.1,
      (∀ v, (s v).1.down = B (τ y).down.1 v.1.down) ∧ P1kaGeo ob' Rp' ob Rp (τ y) y s :=
      fun y hy => by
    obtain ⟨t, h⟩ := mkL Φ' Φ _ _ (B (τ y).down.1) (h2 y hy)
    exact ⟨t, h, (HB (τ y) y hy.2 ((hi y hy.1.1).map fun f => f.symm)).2 t h⟩
  have hBA : ∀ y ∈ U, ∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → B (τ y).down.1 (A y.down.1 ζ) = ζ := by
    intro y hy ζ hζ
    obtain ⟨t, t1, t2⟩ := ht y hy
    obtain ⟨s, s1, s2⟩ := hs y hy
    obtain ⟨f⟩ := hi y hy.1.1
    have h := p1ka_geo_inv hA f t2 s2 ⟨ULift.up ζ, (p1f_mem_LU Φ).2 hζ⟩
    have h' := congrArg (fun v : p1fLU Φ y.down.1.1 => v.1.down) h
    simp only [s1, t1] at h'
    exact h'
  have hAB : ∀ y ∈ U, ∀ ζ, Φ'.P (τ y).down.1.1 0 ζ = ζ → A y.down.1 (B (τ y).down.1 ζ) = ζ := by
    intro y hy ζ hζ
    obtain ⟨t, t1, t2⟩ := ht y hy
    obtain ⟨s, s1, s2⟩ := hs y hy
    obtain ⟨f⟩ := hi y hy.1.1
    have h := p1ka_geo_inv hB f.symm s2 t2 ⟨ULift.up ζ, (p1f_mem_LU Φ').2 hζ⟩
    have h' := congrArg (fun v : p1fLU Φ' (τ y).down.1.1 => v.1.down) h
    simp only [s1, t1] at h'
    exact h'
  -- the bundle maps
  let M : P1bgY (O := O) Φ → P1bgY (O := O') Φ' := fun k =>
    if h : p1bgP Φ k ∈ U then ULift.up ⟨((τ (p1bgP Φ k)).down.1, A k.down.1.1 k.down.1.2),
      (τ (p1bgP Φ k)).down.2, h1 _ h _ k.down.2.2⟩
    else ULift.up ⟨((τ (p1bgP Φ k)).down.1, 0), (τ (p1bgP Φ k)).down.2, map_zero _⟩
  let N : P1bgY (O := O') Φ' → P1bgY (O := O) Φ := fun k =>
    if h : ∃ y ∈ U, τ y = p1bgP Φ' k then ULift.up ⟨((σ (p1bgP Φ' k)).down.1,
      B k.down.1.1 k.down.1.2), (σ (p1bgP Φ' k)).down.2, by
        obtain ⟨y, hy, hyk⟩ := h
        have e1 : σ (p1bgP Φ' k) = y := by rw [← hyk]; exact hστ y hy
        have e2 : k.down.1.1 = (τ y).down.1 := by rw [hyk]; rfl
        have h3 := k.down.2.2
        change Φ.P (σ (p1bgP Φ' k)).down.1.1 0 (B k.down.1.1 k.down.1.2) = B k.down.1.1 k.down.1.2
        rw [e1]
        rw [e2] at h3 ⊢
        exact h2 y hy _ h3⟩
    else ULift.up ⟨((σ (p1bgP Φ' k)).down.1, 0), (σ (p1bgP Φ' k)).down.2, map_zero _⟩
  have hM : ∀ k, p1bgP Φ k ∈ U → ((M k).down : (parDom V' W') 0 × Φ'.X 0) =
      ((τ (p1bgP Φ k)).down.1, A k.down.1.1 k.down.1.2) := fun k hk => by
    simp only [M, dif_pos hk]
  have hN : ∀ k, p1bgP Φ' k ∈ τ '' U → ((N k).down : (parDom V W) 0 × Φ.X 0) =
      ((σ (p1bgP Φ' k)).down.1, B k.down.1.1 k.down.1.2) := fun k hk => by
    simp only [N, dif_pos (show ∃ y ∈ U, τ y = p1bgP Φ' k from hk)]
  obtain ⟨A₁, hA₁, hAA⟩ := hFA.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hFB.ex
  have hfib : P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M U (τ '' U) :=
    p1bt6_fibPart hO o₀ DB hO' o₀' DB' hr' hG (fun y hy => hy.1.2) hG'
      (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) (A := fun p => A p.1 p.2) hFA.sm hA₁ hAA
      (B := fun p => B p.1 p.2) hFB.sm hB₁ hBB hBA
      (by
        rintro _ ⟨y, hy, rfl⟩ w hw
        change A (σ (τ y)).down.1 (B (τ y).down.1 w) = w
        rw [hστ y hy]; exact hAB y hy w hw) hM hN
  have hcov : ∀ k, p1bgP Φ k ∈ U → p1bgP Φ' (M k) = τ (p1bgP Φ k) := fun k hk =>
    ULift.ext _ _ (Subtype.ext (congrArg Prod.fst (hM k hk)))
  have hmb : MBLocIso (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') τ M U (τ '' U) :=
    ⟨hcov, ⟨σ, hr'⟩, hfib.1, hfib.2⟩
  refine ⟨U, τ '' U, τ, M, ⟨⟨hq, hqG⟩, hqG'⟩, rfl, hmb, fun y hy => hi y hy.1.1,
    fun (y : ULift.{1} O) hy => ?_,
    fun k hk f => ?_⟩
  · -- the maps on the fibres
    have hy' : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, p1bgP Φ k.1 ∈ U := fun k => by
      have h : p1bgP Φ k.1 = y := k.2
      rw [h]; exact hy
    have hk' : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, p1bgP Φ' (M k.1) = τ y := fun k => by
      rw [hcov _ (hy' k)]; exact congrArg τ k.2
    have hk1 : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, (k.1.down.1).1 = y.down.1 := fun k =>
      congrArg (fun z : ULift.{1} O => z.down.1) (show p1bgP Φ k.1 = y from k.2)
    have hsnd : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, ((M k.1).down.1).2 = A y.down.1 (k.1.down.1).2 :=
      fun k => by
        have h := congrArg Prod.snd (hM k.1 (hy' k))
        refine h.trans ?_
        change A (k.1.down.1).1 (k.1.down.1).2 = _
        rw [hk1]
    have hext : ∀ a b : p1bgP (O := O') Φ' ⁻¹' {τ y}, (a.1.down.1).2 = (b.1.down.1).2 → a = b :=
      fun a b h => by
        refine (p1bgFibEquiv Φ' (τ y)).injective (Subtype.ext ?_)
        exact h
    have L := isLinearMap_p1bgFib (O := O) Φ y
    have L' := isLinearMap_p1bgFib (O := O') Φ' (τ y)
    have hMc : ContinuousOn M (p1bgP Φ ⁻¹' U) := by
      obtain ⟨Ψ, hΨ⟩ := hfib.1
      exact hΨ.isScSmoothOn.continuousOn
    have hL : ∃ t : p1bgP (O := O) Φ ⁻¹' {y} →L[ℝ] p1bgP (O := O') Φ' ⁻¹' {τ y},
        ∀ k, (t k).1 = M k.1 := by
      refine ⟨{ toFun := fun k => ⟨M k.1, hk' k⟩
                map_add' := fun a b => hext _ _ ?_
                map_smul' := fun c a => hext _ _ ?_
                cont := Continuous.subtype_mk (hMc.comp_continuous continuous_subtype_val hy') _ },
        fun k => rfl⟩
      · refine (hsnd (a + b)).trans (Eq.trans ?_ (L'.map_add _ _).symm)
        refine (congrArg (A y.down.1) (L.map_add a b)).trans ((map_add _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (hsnd a) (hsnd b)).symm
      · refine (hsnd (c • a)).trans (Eq.trans ?_ (L'.map_smul _ _).symm)
        refine (congrArg (A y.down.1) (L.map_smul c a)).trans ((map_smul _ _ _).trans ?_)
        exact (congrArg (c • ·) (hsnd a)).symm
    exact hL
  · -- the forms
    have hk0 : p1bgP Φ k ∈ U := hk
    obtain ⟨t, t1, t2⟩ := ht _ hk0
    obtain ⟨s, s1, s2⟩ := hs _ hk0
    have key : ∀ (z' : ULift.{1} O') (_ : z' = τ (p1bgP Φ k)) (w : p1fLU Φ' z'.down.1.1)
        (_ : w.1.down = A k.down.1.1 k.down.1.2) (f : (ob (p1bgP Φ k)).Iso (ob' z')),
        (∀ ξ, Rp (p1bgP Φ k) (p1bz8Vec k) ξ → Rp' z' w (f.symm.φ.pullbackForm ξ)) ∧
          ∀ ξ, Rp' z' w ξ → Rp (p1bgP Φ k) (p1bz8Vec k) (f.φ.pullbackForm ξ) := by
      rintro _ rfl w hw f
      have e1 : t (p1bz8Vec k) = w := Subtype.ext (ULift.ext _ _ ((t1 _).trans hw.symm))
      have e2 : s w = p1bz8Vec k := by rw [← e1]; exact p1ka_geo_inv hA f t2 s2 _
      refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
      · rw [← e1]; exact t2 f _ _ hξ
      · rw [← e2]; exact s2 f.symm _ _ hξ
    exact key _ (hcov k hk0) (p1bz8Vec (M k)) (congrArg Prod.snd (hM k hk0)) f

end Gen

end GWMemoir
