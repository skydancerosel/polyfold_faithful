import GWMemoir.P1CCa21
import GWMemoir.P1TTa10

/-!
# The transition between two corner charts over `a₁ = a₂ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3 (transitions
between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

For two corner charts at the same corner `s`, on one chart `C` of the chain, with triples `κ`, `κ'`:

* `p1ccG`, **`p1ccG_isScSmoothOn`**: the chart map of an sc-smooth ambient map;
* **`p1cc_exists_lift`**: the transition data `P1ccAmb` at a point of the overlap over
  `a₁ = a₂ = 0`;
* **`p1cc_isoLift`**, **`p1cc_scLocAt`**: the transition is a local sc-diffeomorphism at these
  points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

section Pair

variable (C : NTChart chain3 ntCentre3) (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ κ' : p1Conf3} {r r' : ℝ} (hRr : P1coRad C κ r)
  (hD : P1csgRad C r) (hRr' : P1coRad C κ' r') (hD' : P1csgRad C r') (s : Fin 3)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hC : p1cuOb C hβ hRr (p1cdTau s) ⊆ ⋃ i, Ob i)
  (hC' : p1cuOb C hβ hRr' (p1cdTau s) ⊆ ⋃ i, Ob i)

set_option hygiene false in
local notation "Φ₁" => p1cstT C hs1 hL hβ hRr hD (p1cdTau s) hC (haut := haut)
set_option hygiene false in
local notation "Φ₂" => p1cstT C hs1 hL hβ hRr' hD' (p1cdTau s) hC' (haut := haut)
set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-! ## 1. The chart map of an ambient map -/

open Classical in
/-- **The chart map of an ambient map** `F`: `q ↦ F(q)` where `F(q)` lies in the target set. -/
def p1ccG (q₀' : (Φ₂).O) (F : DC 0 → DC 0) (q : (Φ₁).O) : (Φ₂).O :=
  if hq : F q.down.1 ∈ p1cuO C hβ r' then ULift.up ⟨_, hq⟩ else q₀'

lemma p1ccG_val {q₀' : (Φ₂).O} {F : DC 0 → DC 0} {q : (Φ₁).O} (hq : F q.down.1 ∈ p1cuO C hβ r') :
    (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' (haut := haut) q₀' F q).down.1 = F q.down.1 := by
  have e : p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' (haut := haut) q₀' F q =
      (ULift.up ⟨_, hq⟩ : ULift.{1} (p1cuO C hβ r')) := dif_pos hq
  rw [e]

/-- **The chart map of an sc-smooth ambient map is sc-smooth.** -/
theorem p1ccG_isScSmoothOn (q₀' : (Φ₂).O) {V : Set (DC 0)} (hVo : IsOpen V) {F : DC 0 → DC 0}
    (hF : IsScSmooth (E := DC) (F := DC) V F) (hFO : ∀ x ∈ V, F x ∈ p1cuO C hβ r') :
    (Φ₁).P.IsScSmoothOn (Φ₂).P (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
  have hc : Continuous fun q : (Φ₁).O => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {q : (Φ₁).O | q.down.1 ∈ V} := hVo.preimage hc
  have hcont : ContinuousOn
      (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' (haut := haut) q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
    have hind : Topology.IsInducing (fun z : ULift.{1} (p1cuO C hβ r') => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hc.continuousOn fun q hq => hq).congr fun q hq =>
      p1ccG_val C hs1 hL hβ hRr hD hRr' hD' s hC hC' (hFO _ hq)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun q hq => ?_
  set φ := saURetractChart (p1cu_isScRetract C hβ r) (p1cuO0 C hβ hRr.pos)
  set ψ := saURetractChart (p1cu_isScRetract C hβ r') (p1cuO0 C hβ hRr'.pos)
  have hφ : (Φ₁).P.IsChart φ := (Φ₁).P.isChart_of_mem (mem_singleton _)
  have hψ : (Φ₂).P.IsChart ψ := (Φ₂).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, {q : (Φ₁).O | q.down.1 ∈ V}, hφ, hψ, hUo, hq, fun p hp => ⟨hp, trivial⟩,
    fun _ _ => mem_univ _, ?_⟩
  have hrt := p1cu_isScRetract C hβ r
  rw [univ_prod_univ] at hrt
  obtain ⟨R, hRe⟩ := hrt
  have himg : φ '' {q : (Φ₁).O | q.down.1 ∈ V} = p1cuO C hβ r ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.down.2, hp⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨ULift.up ⟨x, hx⟩, hxV, rfl⟩
  have hRr1 : (R.restrict hVo).retract = φ '' {q : (Φ₁).O | q.down.1 ∈ V} := by
    rw [ScRetraction.restrict_retract, hRe, himg]
  have hC₀ : φ.model.C = univ := univ_prod_univ
  rw [hC₀]
  refine (isScSmoothRetractMap_iff_exists ⟨R.restrict hVo, hRr1⟩).2
    ⟨fun _ _ => (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' (haut := haut) q₀' F _).down.2,
      R.restrict hVo, hRr1, ?_⟩
  have hdom := (R.restrict hVo).isScDomain
  have hmem : ∀ x ∈ (R.restrict hVo).U, R.restrict hVo x ∈ p1cuO C hβ r ∩ V := fun x hx => by
    rw [← himg, ← hRr1]; exact mem_image_of_mem _ hx
  have h2 := hF.comp hdom (p1nsi_isScDomain hVo) (R.restrict hVo).isScSmooth
    fun x hx => (hmem x hx).2
  refine IsScSmooth.congr hdom (fun x hx => ?_) h2
  obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hmem x hx
  change F (R.restrict hVo x) =
    (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' (haut := haut) q₀' F
      (φ.symm (R.restrict hVo x))).down.1
  rw [← hpx, φ.symm_apply_apply (mem_univ p)]
  exact (p1ccG_val C hs1 hL hβ hRr hD hRr' hD' s hC hC' (hFO _ hp)).symm

/-! ## 2. The transition -/

variable {C} {R : p1Conf3 → ℝ} (hR : P1ccRadF C β R)

include hR in
/-- **The transition data at a point of the overlap over `a₁ = a₂ = 0`.** -/
theorem p1cc_exists_lift (hr : r ≤ R κ) (hr' : r' ≤ R κ') (q₀ : (Φ₁).O) (q₀' : (Φ₂).O)
    (ha : q₀.down.1.1 = 0) (hiso : Nonempty (StableMap.Iso ((Φ₁).obj q₀).1 ((Φ₂).obj q₀').1)) :
    q₀'.down.1.1 = 0 ∧ ∃ D, P1ccRel0 C κ κ' q₀.down.1.2 q₀'.down.1.2 D ∧
      ∃ AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N V w q X W,
        P1ccAmb C hβ κ κ' r' D q₀.down.1 q₀'.down.1.2 AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N
          V w q X W := by
  obtain ⟨f⟩ := hiso
  obtain ⟨-, h1, h2, D, hrel⟩ := p1cc_iso_zero hRr hRr' hβ (p1cuPt q₀.down) (p1cuPt q₀'.down)
    (congrArg Prod.fst ha) (congrArg Prod.snd ha) f
  exact ⟨Prod.ext h1 h2, D, hrel, p1cc_exists_amb hR ha ((p1cu_lt_r q₀.down).trans_le hr)
    ((p1cu_lt_r q₀'.down).trans_le hr') (p1cu_lt_r q₀'.down) hrel⟩

include hR in
/-- **Near a point over `a₁ = a₂ = 0` of the overlap the identification of objects lifts to an
sc-smooth map.** -/
theorem p1cc_isoLift (hr : r ≤ R κ) (hr' : r' ≤ R κ') (q₀ : (Φ₁).O) (q₀' : (Φ₂).O)
    (ha : q₀.down.1.1 = 0) (hiso : Nonempty (StableMap.Iso ((Φ₁).obj q₀).1 ((Φ₂).obj q₀').1)) :
    P1nlIsoLift Φ₁ Φ₂ q₀ := by
  obtain ⟨-, D, -, AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, V, w, q, X, W, H⟩ :=
    p1cc_exists_lift hs1 hL hβ hRr hD hRr' hD' s hC hC' hR hr hr' q₀ q₀' ha hiso
  refine ⟨{y : (Φ₁).O | y.down.1 ∈ W},
    H.isOpen.preimage (continuous_subtype_val.comp continuous_uliftDown), H.mem,
    p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC' q₀' fun z => p1ccPrj C hβ (q z) (X z),
    p1ccG_isScSmoothOn C hs1 hL hβ hRr hD hRr' hD' s hC hC' q₀' H.isOpen H.smooth H.mem_O,
    fun y hy => ?_⟩
  exact H.iso hL hs1 hRr hRr' (p1cuPt y.down) (p1cuPt (p1ccG C hs1 hL hβ hRr hD hRr' hD' s hC hC'
    (haut := haut) q₀' (fun z => p1ccPrj C hβ (q z) (X z)) y).down) hy
    (p1ccG_val C hs1 hL hβ hRr hD hRr' hD' s hC hC' (H.mem_O _ hy)) s

include hR in
/-- **The transition is a local sc-diffeomorphism at the points over `a₁ = a₂ = 0`.** -/
theorem p1cc_scLocAt (hr : r ≤ R κ) (hr' : r' ≤ R κ') {q₀ : (Φ₁).O} (hq₀ : q₀ ∈ p1nstV Φ₁ Φ₂)
    (ha : q₀.down.1.1 = 0) : P1nstScLocAt Φ₁ Φ₂ q₀ := by
  obtain ⟨q₀', hiso⟩ := hq₀
  have e : q₀' = p1nstTau Φ₁ Φ₂ q₀ := by
    obtain ⟨f⟩ := id hiso
    exact p1nstTau_eq_of_iso f
  subst e
  obtain ⟨f⟩ := id hiso
  have ha' := (p1cc_exists_lift hs1 hL hβ hRr hD hRr' hD' s hC hC' hR hr hr' q₀ _ ha hiso).1
  exact p1nl_scLocAt_of_isoLift
    (p1cc_isoLift hs1 hL hβ hRr hD hRr' hD' s hC hC' hR hr hr' q₀ _ ha hiso)
    (p1cc_isoLift hs1 hL hβ hRr' hD' hRr hD s hC' hC hR hr' hr _ q₀ ha' ⟨f.symm⟩)

end Pair

end GWMemoir
