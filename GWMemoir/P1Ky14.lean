import GWMemoir.P1Ky13
import GWMemoir.P1Kd18
import GWMemoir.P1Kj20

/-!
# The memoir's bundle over its chart at a smooth centre with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for the chain of three spheres.

* `p1kyFit`, **`p1kyBd`**: the bundle data over the chart `(a₁, a₂, η) ↦ ⊕_a exp_u(Θη)`: the strong
  bundle with the fibre `im ρ_a`, in which a vector over `(a₁, a₂, η)` represents the form
  `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`; the section is the vector which represents `∂̄`;
* `P1kyFam`: fibre maps in both directions over an embedding `τ` into the chart over `W`;
* `P1kyFam.good`, `P1kyFam.half`, `P1kyFam.half'`, **`P1kyFam.loc`**, **`P1kyFam.dbar`**: the
  comparison with the bundle over `W`, and the section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hhDat} (h : P1hhOK B.CC D)
  (hl : ∃ m, D.lab = p1cdTau m) (hc : P1hiCc B D.r)
  (hq : Q.QC D) (X : P1kwG) (L : LocalAddition E2 S2) (u : chain3.X.S → S2)
  (Θ : chain3.X.S → E2 →L[ℝ] E2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
  (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ)
  {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
  (τ : p1kjOC B (D.cut hr hs) → (p1hiFam (Q := Q) (.C D h hl hc hq)).O) (hτ : Injective τ)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam B.CC)

/-- The points `(a₁, a₂, η)` of the chart, in the scale. -/
abbrev p1kyET (B : P1hiBase) := (parDom (ℂ × ℂ) (ntEuSc B.CC)) 0

/-- The polyfold structure of the points `(a₁, a₂, η)`. -/
abbrev p1kyPT (B : P1hiBase) (D : P1hhDat) := p1hhPoly B.CC isCutoff_stdCutoff D

/-- The fit of the chart for smaller radii. -/
theorem p1kyFit (hc : P1hiCc B D.r) (hle : r ≤ D.r) : P1hzFit B.CC (D.cut hr hs).r where
  h1 := hc.fit.h1
  hL := hc.fit.hL
  hs := hc.fit.hs
  hrR := hle.trans hc.fit.hrR
  hrz := hle.trans hc.fit.hrz
  hr7 := hle.trans hc.fit.hr7

/-- **A vector over `(a₁, a₂, η)` and a form on the object.** -/
def p1kyRep₀ (y : p1kjOC B (D.cut hr hs)) (v : p1fLU (ΦC) y.down.1.1)
    (ζ : Form E2 ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1.dom) : Prop :=
  P1kyRp B.CC B.C_hσ B.C_h1 X D.A D.lab ψ₁ ψ₂ y₀ S₁ S₂ y.down.1.1 (p1kjMC L u Θ (p1kjEC B y))
    v.1.down ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1 ζ

/-- The fibres `im ρ_a`, with the trivial action. -/
def p1kyBunRep : GwIsoBunRep (p1kjPull (p1hiFam (Q := Q) (.C D h hl hc hq))
    (p1kyPT B (D.cut hr hs)) τ hτ) (ULift.{1} ((ΦC).X 0)) where
  L q := p1fLU (ΦC) (ULift.down q).1.1
  isClosed_L _ := (p1f_isClosed_L (ΦC) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action on the total space. -/
@[instance_reducible] def p1kyAct (B : P1hiBase) (O : Set (p1kyET B)) :
    MulAction PUnit.{2} (P1bgY (O := O) (ΦC)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The strong bundle** with fibre `im ρ_a` over `(a₁, a₂, η)`. -/
def p1kyBun (hc : P1hiCc B D.r) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r) :=
  p1bgBundle (V := ℂ × ℂ) (W := ntEuSc B.CC)
    (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (Φ := ΦC)
    (p1hh_isScRetract B.CC isCutoff_stdCutoff (D.cut hr hs))
    (p1hhO0 B.CC isCutoff_stdCutoff (D.cut hr hs)) (p1hzDB (p1kyFit hr hs hc hle))

/-- **The bundle data without the forms.** -/
def p1kyDat : GwIsoBunData (p1kjPull (p1hiFam (Q := Q) (.C D h hl hc hq))
    (p1kyPT B (D.cut hr hs)) τ hτ) (ULift.{1} ((ΦC).X 0)) where
  rep := p1kyBunRep h hl hc hq hr hs τ hτ
  K := P1bgY (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (ΦC)
  p := p1bgP (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (ΦC)
  addK q := p1bgFibAddCommGroup (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (ΦC) q
  modK q := p1bgFibModule (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (ΦC) q
  B := p1kyBun hc hr hs hle
  actK := p1kyAct B _
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ := StrongBundle.IsStrongBundleMap.id (p1kyBun hc hr hs hle)
  fiber q := (p1htFibCLE (ΦC)
    (show ULift.{1} (p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) from q)).trans (p1fUpCLE (ΦC) _)
  fiber_smul _ _ := rfl

open scoped Classical in
/-- **The bundle data of the memoir over its chart at a centre with two nodes.** -/
def p1kyBd : P1hmBd (p1kjPull (p1hiFam (Q := Q) (.C D h hl hc hq))
    (p1kyPT B (D.cut hr hs)) τ hτ) where
  F := ULift.{1} ((ΦC).X 0)
  D := p1kyDat h hl hc hq hr hs hle τ hτ
  Rep k ζ := p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ (p1bgP (ΦC) k) (p1bz8Vec k) ζ
  g y := if h' : ∃ v, p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y v
      (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1.dbar jStd) then h'.choose else 0

/-- The bundle chart with forms is the one of `GWMemoir.p1kaB`. -/
lemma p1kyBd_toB : (p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).toB =
    p1kaB (p1hh_isScRetract B.CC isCutoff_stdCutoff (D.cut hr hs))
      (p1hhO0 B.CC isCutoff_stdCutoff (D.cut hr hs)) (p1hzDB (p1kyFit hr hs hc hle))
      (fun y => ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1)
      (p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ) := rfl

/-- **Fibre maps in both directions over the embedding `τ`.** -/
structure P1kyFam (G G' : Set (p1kyET B)) (U U' : p1kyET B → (ntFib B.CC) 0 →L[ℝ] (ntFib B.CC) 0) :
    Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  rad : ∀ q ∈ G, ‖q.1‖ < (ΦC).r
  rad' : ∀ q ∈ G', ‖q.1‖ < (ΦC).r
  fib : P1BvFib (V := ℂ × ℂ) (W := ntEuSc B.CC) (X := ntFib B.CC) (Y := ntFib B.CC) G U
  fib' : P1BvFib (V := ℂ × ℂ) (W := ntEuSc B.CC) (X := ntFib B.CC) (Y := ntFib B.CC) G' U'
  mem : ∀ y : p1kjOC B (D.cut hr hs), y.down.1 ∈ G
  mem' : ∀ y : p1kjOC B (D.cut hr hs), (show p1kjOC B D from τ y).down.1 ∈ G'
  par : ∀ y : p1kjOC B (D.cut hr hs), (show p1kjOC B D from τ y).down.1.1 = y.down.1.1
  pt : ∀ y : p1kjOC B (D.cut hr hs), P1kyTpt B.C_hσ B.C_h1 hc.fit h X ψ₁ ψ₂ y₀ S₁ S₂
    (p1kjMC L u Θ (p1kjEC B y)) (show p1kjOC B D from τ y).down (U y.down.1)
    (U' (show p1kjOC B D from τ y).down.1)

variable {h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ}
  {G G' : Set (p1kyET B)} {U U' : p1kyET B → (ntFib B.CC) 0 →L[ℝ] (ntFib B.CC) 0}
  (H : P1kyFam h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ G G' U U')

/-- A vector of the fibre over a point of a chart is fixed by `ρ_a`. -/
lemma p1ky_proj_eq {D : P1hhDat} (y : p1kjOC B D) (v : p1fLU (ΦC) y.down.1.1) :
    p1kyPj B.CC y.down.1.1 v.1.down = v.1.down := (p1f_mem_LU (ΦC)).1 v.2

/-- `ρ_a w` as a vector of the fibre over a point of a chart. -/
lemma p1ky_mem {D : P1hhDat} (y : p1kjOC B D) (w : (ntFib B.CC) 0) :
    (ULift.up (p1kyPj B.CC y.down.1.1 w) : ULift.{1} ((ΦC).X 0)) ∈ p1fLU (ΦC) y.down.1.1 :=
  (p1f_mem_LU (ΦC)).2 (p1b3Rho_idem B.CC _ _)

/-- The relation on the object which corresponds to a point of the chart over `W`. -/
lemma P1kyFam.rp_iff (y : p1kjOC B (D.cut hr hs))
    (H : P1kyFam h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ G G' U U') {w : (ntFib B.CC) 0}
    {ζ : Form E2 ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1.dom} :
    P1kyRp B.CC B.C_hσ B.C_h1 X D.A D.lab ψ₁ ψ₂ y₀ S₁ S₂ y.down.1.1 (p1kjMC L u Θ (p1kjEC B y)) w
      ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1 ζ ↔
    p1kyRpC B.C_hσ B.C_h1 h X ψ₁ ψ₂ y₀ S₁ S₂ (p1kjMC L u Θ (p1kjEC B y))
      (show p1kjOC B D from τ y).down w ζ := by
  unfold p1kyRpC
  rw [H.par y]
  exact Iff.rfl

include H hτ in
/-- **Every vector represents a form, which determines it.** -/
theorem P1kyFam.good :
    (p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).toB.Good where
  ex k := by
    obtain ⟨ζ, hζ⟩ := (H.pt (p1bgP (ΦC) k)).ex (p1bz8Vec k).1.down
    exact ⟨ζ, (P1kyFam.rp_iff _ H).2 hζ⟩
  uniq k k' hk f ξ hξ hξ' := by
    refine (p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).D.ext hk ?_
    have key : ∀ (y y' : p1kjOC B (D.cut hr hs)) (_ : y = y')
        (v : p1fLU (ΦC) y.down.1.1) (v' : p1fLU (ΦC) y'.down.1.1)
        (f : (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1).Iso
          (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y')).1)) ξ,
        p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y v ξ →
        p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y' v' (f.symm.φ.pullbackForm ξ) →
          (v : ULift.{1} ((ΦC).X 0)) = v' := by
      rintro y _ rfl v v' f ξ h2 h3
      obtain rfl := p1hh_aut h _ f
      have e : (StableMap.Iso.refl (p1hhObj h (ULift.down (τ y)))).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      have h3' : p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y v' ξ := by
        convert h3 using 1; exact e.symm
      have ep := H.par y
      refine ULift.ext _ _ ((H.pt y).inj _ _ ξ ?_ ?_ ((P1kyFam.rp_iff y H).1 h2)
        ((P1kyFam.rp_iff y H).1 h3'))
      · rw [ep]; exact p1ky_proj_eq y v
      · rw [ep]; exact p1ky_proj_eq y v'
    exact key _ _ hk _ _ f ξ hξ hξ'
  rigid x f := p1hh_aut h _ f
  inj x y := fun hi => hτ (ULift.ext _ _ ((p1hh_iso_iff h B.C_h1 B.C_hL _ _).1 hi))

/-- `ρ_a` after a family of fibre maps. -/
lemma p1ky_fib_proj (hG : IsOpen G) (hr : ∀ q ∈ G, ‖q.1‖ < (ΦC).r)
    (hU : P1BvFib (V := ℂ × ℂ) (W := ntEuSc B.CC) (X := ntFib B.CC) (Y := ntFib B.CC) G U) :
    P1BvFib (V := ℂ × ℂ) (W := ntEuSc B.CC) (X := (ΦC).X) (Y := (ΦC).X) G
      fun q => ((ΦC).P q.1 0 : (ΦC).X 0 →L[ℝ] (ΦC).X 0).comp (U q) := by
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc B.CC) (ΦC) hG (b := fun q => q.1)
    ((ScBanach.prodFstOp (ScBanach.const (ℂ × ℂ)) _).isScSmooth (p1nsi_isScDomain hG)) hr
  exact P1BvFib.comp hG hP hU

include H in
/-- The fibre maps from the memoir's bundle to the bundle over `W`. -/
theorem P1kyFam.half (x : p1kjOC B (D.cut hr hs)) :
    P1kaHalf (W := ntEuSc B.CC) (O := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs))
      (Φ := ΦC) (fun y => ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1)
      (p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ)
      (W' := ntEuSc B.CC) (O' := p1hhO B.CC isCutoff_stdCutoff D) (Φ' := ΦC)
      (fun y => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt hc.fit h y.down).Rep v ζ) x := by
  refine ⟨G, _, H.isOpen, H.mem x, p1ky_fib_proj H.isOpen H.rad H.fib, fun y y' _ hyy => ?_⟩
  obtain rfl : (show p1kjOC B D from τ y) = y' := ULift.ext _ _
    ((p1hh_iso_iff h B.C_h1 B.C_hL _ _).1 hyy)
  have e := H.par y
  refine ⟨fun ζ _ => ?_, fun t' ht' f v ζ hv => ?_⟩
  · change (ΦC).P (show p1kjOC B D from τ y).down.1.1 0 ((ΦC).P y.down.1.1 0 (U y.down.1 ζ)) = _
    rw [e]
    exact p1b3Rho_idem B.CC _ _
  · obtain rfl := p1hh_aut h _ f
    have e' : (StableMap.Iso.refl (p1hhObj h (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k1 : (t' v).1.down = p1kyPj B.CC y.down.1.1 (U y.down.1 v.1.down) := ht' v
    have k2 : p1kyPj B.CC (show p1kjOC B D from τ y).down.1.1 (U y.down.1 v.1.down) =
        p1kyPj B.CC y.down.1.1 (U y.down.1 v.1.down) :=
      congrArg (fun a => p1kyPj B.CC a (U y.down.1 v.1.down)) e
    have k := (H.pt y).direct v.1.down (t' v) ζ ((P1kyFam.rp_iff y H).1 hv) (k1.trans k2.symm)
    exact e'.symm ▸ k

include H in
/-- The fibre maps from the bundle over `W` to the memoir's bundle. -/
theorem P1kyFam.half' (x : p1kjOC B (D.cut hr hs)) :
    P1kaHalf (W := ntEuSc B.CC) (O := p1hhO B.CC isCutoff_stdCutoff D) (Φ := ΦC)
      (fun y => p1hhObj h y.down) (fun y v ζ => (p1hzAt hc.fit h y.down).Rep v ζ)
      (W' := ntEuSc B.CC) (O' := p1hhO B.CC isCutoff_stdCutoff (D.cut hr hs)) (Φ' := ΦC)
      (fun y => ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1)
      (p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ) (show p1kjOC B D from τ x) := by
  refine ⟨G', _, H.isOpen', H.mem' x, p1ky_fib_proj H.isOpen' H.rad' H.fib', fun y' y _ hyy => ?_⟩
  obtain rfl : y' = (show p1kjOC B D from τ y) := ULift.ext _ _
    ((p1hh_iso_iff h B.C_h1 B.C_hL _ _).1 hyy)
  have e := H.par y
  refine ⟨fun ζ _ => ?_, fun t' ht' f v ζ hv => ?_⟩
  · change (ΦC).P y.down.1.1 0 ((ΦC).P (show p1kjOC B D from τ y).down.1.1 0 _) = _
    rw [e]
    exact p1b3Rho_idem B.CC _ _
  · obtain rfl := p1hh_aut h _ f
    have e' : (StableMap.Iso.refl (p1hhObj h (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k := (H.pt y).reverse v ζ hv
    have k3 : p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y (t' v) ζ := by
      refine (P1kyFam.rp_iff y H).2 ?_
      have k2 : (t' v).1.down = p1kyPj B.CC (show p1kjOC B D from τ y).down.1.1
        (U' (show p1kjOC B D from τ y).down.1 v.1.down) := ht' v
      rw [k2]
      exact k
    exact e'.symm ▸ k3

include H in
/-- **The memoir's bundle chart is comparable, with forms, with the bundle chart over `W`.** -/
theorem P1kyFam.loc (hd : ∃ g, (p1kyPT B (D.cut hr hs)).IsScDiffeoOn
      (p1hiFam (Q := Q) (.C D h hl hc hq)).P τ g univ (τ '' univ)) (x : p1kjOC B (D.cut hr hs)) :
    P1zbLocAt (p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).toB
      (p1keBd (Q := Q) (.C D h hl hc hq)).toB x (τ x) := by
  have g₁ := H.good (hle := hle) (hτ := hτ)
  rw [p1kyBd_toB] at g₁
  have g₂ : (p1keBd (Q := Q) (.C D h hl hc hq)).toB.Good := p1kd_good hc.fit h
  have h₁ := H.half x
  have h₂ := H.half' x
  have hb : P1zfLocAt (p1kyPT B (D.cut hr hs))
      (fun y => ((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1) (p1kyPT B D)
      (fun y => p1hhObj h y.down) x (τ x) := by
    obtain ⟨g, hg⟩ := hd
    exact ⟨univ, τ, g, isOpen_univ, mem_univ _, rfl, fun y _ => ⟨StableMap.Iso.refl _⟩, hg⟩
  have key := p1ka_locAt_of_halves (V := ℂ × ℂ) (V' := ℂ × ℂ) g₁
    (hO' := p1hh_isScRetract B.CC isCutoff_stdCutoff D) (o₀' := p1hhO0 B.CC isCutoff_stdCutoff D)
    (DB' := p1hzDB hc.fit) (ob' := fun y => p1hhObj h y.down)
    (Rp' := fun y v ζ => (p1hzAt hc.fit h y.down).Rep v ζ) g₂ hb h₁ h₂
  exact key

include H in
/-- **The section represents `∂̄`.** -/
theorem P1kyFam.dbar (x : p1kjOC B (D.cut hr hs)) :
    (p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).Rep
      ((p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).sec x)
      (((p1kjPull (p1hiFam (Q := Q) (.C D h hl hc hq)) (p1kyPT B (D.cut hr hs)) τ hτ).obj
        ((p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).D.p
          ((p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).sec x))).1.dbar jStd) := by
  have h1 : ∃ v, p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ x v
      (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ x)).1.dbar jStd) := by
    obtain ⟨w, k⟩ : ∃ w, p1kyRpC B.C_hσ B.C_h1 h X ψ₁ ψ₂ y₀ S₁ S₂ (p1kjMC L u Θ (p1kjEC B x))
        (show p1kjOC B D from τ x).down (p1kyPj B.CC (show p1kjOC B D from τ x).down.1.1 w)
        (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ x)).1.dbar jStd) :=
      ⟨_, (H.pt x).reverse _ _ (p1hzAt hc.fit h (ULift.down (τ x))).sec⟩
    refine ⟨⟨ULift.up (p1kyPj B.CC x.down.1.1 w), p1ky_mem x w⟩, ?_⟩
    have k' := (P1kyFam.rp_iff x H).2 k
    have e : p1kyPj B.CC (show p1kjOC B D from τ x).down.1.1 w = p1kyPj B.CC x.down.1.1 w :=
      congrArg (fun a => p1kyPj B.CC a w) (H.par x)
    rw [e] at k'
    exact k'
  have h2 := h1.choose_spec
  have key : ∀ (y : p1kjOC B (D.cut hr hs)) (v : p1fLU (ΦC) y.down.1.1), y = x →
      (v : ULift.{1} ((ΦC).X 0)) = h1.choose →
        p1kyRep₀ h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs τ y v
          (((p1hiFam (Q := Q) (.C D h hl hc hq)).obj (τ y)).1.dbar jStd) := by
    rintro _ v rfl hv
    obtain rfl : v = h1.choose := Subtype.ext hv
    exact h2
  refine key _ _ ((p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).D.p_lift x _) ?_
  refine ((p1kyBd h hl hc hq X L u Θ ψ₁ ψ₂ y₀ S₁ S₂ hr hs hle τ hτ).D.ι_lift x _).trans ?_
  exact congrArg Subtype.val (dif_pos h1)

end GWMemoir
