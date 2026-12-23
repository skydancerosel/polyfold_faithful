import GWMemoir.P1Kw16
import GWMemoir.P1Kw2

/-!
# The memoir's bundle over its chart at a map with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4.

* `p1kwNFit`, **`p1kwNBd`**: the bundle data over the chart `(a, η) ↦ ⊕_a exp_u(Θη)`: the strong
  bundle with the fibre `im ρ_a`, in which a vector over `(a, η)` represents the form
  `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`; the section is the vector which represents `∂̄`;
* `P1kwNFam`: fibre maps in both directions over an embedding `τ` into the chart over `W`;
* `P1kwNFam.good`, `P1kwNFam.half`, `P1kwNFam.half'`, **`P1kwNFam.loc`**, **`P1kwNFam.dbar`**: the
  comparison with the bundle over `W`, and the section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r)
  (hq : Q.QN D) (X : P1kwG) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
  (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0) (S : ℝ)
  {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r)
  (τ : p1kjON B (D.cut hr hs) → (p1hiFam (Q := Q) (.N D h hc hq)).O) (hτ : Injective τ)

/-- The family of the fibres `im ρ_a`. -/
abbrev p1kwΦ (B : P1hiBase) : P1FibFam ℂ := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam B.CN)

/-- The fit of the tree chart for smaller radii. -/
def p1kwNFit (hc : P1hiNc B D.r) (hle : r ≤ D.r) : P1htFit (A := ntA2 B.CN) B.CN.δ r where
  C := B.CN
  hAe := rfl
  hδe := rfl
  hs0 := B.N_s0
  hL := B.N_hL
  hE := B.N_hE
  hrR := hle.trans hc.hrR
  hrz := hle.trans hc.hrz
  hmain := B.N_main

/-- **A vector over `(a, η)` and a form on the object.** -/
def p1kwNRp (y : p1kjON B (D.cut hr hs)) (v : p1fLU (p1kwΦ B) y.down.1.1)
    (ζ : Form E2 ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1.dom) : Prop :=
  P1kwRp B.CN (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) X D.A ψ y₀ S (p1ncLN D.lab) y.down.1.1
    (p1kjM L u Θ (p1kjEN B y)) v.1.down ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1 ζ

/-- The fibres `im ρ_a`, with the trivial action. -/
def p1kwNRep : GwIsoBunRep (p1kjPull (p1hiFam (Q := Q) (.N D h hc hq)) (p1kjPN B (D.cut hr hs)) τ hτ)
    (ULift.{1} ((p1kwΦ B).X 0)) where
  L q := p1fLU (p1kwΦ B) (ULift.down q).1.1
  isClosed_L _ := (p1f_isClosed_L (p1kwΦ B) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action on the total space. -/
@[instance_reducible] def p1kwNAct (B : P1hiBase) (O : Set ((parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN)
    B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))) 0)) :
    MulAction PUnit.{2} (P1bgY (O := O) (p1kwΦ B)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The strong bundle** with fibre `im ρ_a` over `(a, η)`. -/
def p1kwNBun (hc : P1hiNc B D.r) (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r) :=
  p1bgBundle (V := ℂ) (W := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN)) (O := p1kwOO B (D.cut hr hs)) (Φ := p1kwΦ B)
    (p1hf_isScRetract (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff (D.cut hr hs))
    (p1hfO0 (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff (D.cut hr hs))
    (p1htDB (D := D.cut hr hs) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
      (p1kwNFit hc hle))

/-- **The bundle data without the forms.** -/
def p1kwNDat : GwIsoBunData (p1kjPull (p1hiFam (Q := Q) (.N D h hc hq)) (p1kjPN B (D.cut hr hs)) τ hτ)
    (ULift.{1} ((p1kwΦ B).X 0)) where
  rep := p1kwNRep h hc hq hr hs τ hτ
  K := P1bgY (O := p1kwOO B (D.cut hr hs)) (p1kwΦ B)
  p := p1bgP (O := p1kwOO B (D.cut hr hs)) (p1kwΦ B)
  addK q := p1bgFibAddCommGroup (O := p1kwOO B (D.cut hr hs)) (p1kwΦ B) q
  modK q := p1bgFibModule (O := p1kwOO B (D.cut hr hs)) (p1kwΦ B) q
  B := p1kwNBun hc hr hs hle
  actK := p1kwNAct B _
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ := StrongBundle.IsStrongBundleMap.id (p1kwNBun hc hr hs hle)
  fiber q := (p1htFibCLE (p1kwΦ B) (show ULift.{1} (p1kwOO B (D.cut hr hs)) from q)).trans
    (p1fUpCLE (p1kwΦ B) _)
  fiber_smul _ _ := rfl

open scoped Classical in
/-- **The bundle data of the memoir over its chart at a map with one node.** -/
def p1kwNBd : P1hmBd (p1kjPull (p1hiFam (Q := Q) (.N D h hc hq)) (p1kjPN B (D.cut hr hs)) τ hτ) where
  F := ULift.{1} ((p1kwΦ B).X 0)
  D := p1kwNDat h hc hq hr hs hle τ hτ
  Rep k ζ := p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ (p1bgP (p1kwΦ B) k) (p1bz8Vec k) ζ
  g y := if h' : ∃ v, p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y v
      (((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1.dbar jStd) then h'.choose else 0

/-- The bundle chart with forms is the one of `GWMemoir.p1kaB`. -/
lemma p1kwNBd_toB : (p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).toB =
    p1kaB (p1hf_isScRetract (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff (D.cut hr hs))
    (p1hfO0 (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff (D.cut hr hs))
    (p1htDB (D := D.cut hr hs) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
      (p1kwNFit hc hle)) (fun y => ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1)
      (p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ) := rfl

/-- **Fibre maps in both directions over the embedding `τ`.** -/
structure P1kwNFam (G G' : Set ((parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN))) 0))
    (U U' : (parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))) 0 →
      (ntFib B.CN) 0 →L[ℝ] (ntFib B.CN) 0) : Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  rad : ∀ q ∈ G, ‖q.1‖ < (p1kwΦ B).r
  rad' : ∀ q ∈ G', ‖q.1‖ < (p1kwΦ B).r
  fib : P1BvFib (V := ℂ) (X := ntFib B.CN) (Y := ntFib B.CN) G U
  fib' : P1BvFib (V := ℂ) (X := ntFib B.CN) (Y := ntFib B.CN) G' U'
  mem : ∀ y : p1kjON B (D.cut hr hs), y.down.1 ∈ G
  mem' : ∀ y : p1kjON B (D.cut hr hs), (show p1kjON B D from τ y).down.1 ∈ G'
  fst : ∀ y : p1kjON B (D.cut hr hs), (show p1kjON B D from τ y).down.1.1 = y.down.1.1
  pt : ∀ y : p1kjON B (D.cut hr hs), P1kwNpt h hc X ψ y₀ S y.down.1.1 (p1kjM L u Θ (p1kjEN B y))
    (show p1kjON B D from τ y).down (U y.down.1) (U' (show p1kjON B D from τ y).down.1)

variable {h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ}
  {G G' : Set ((parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN))) 0)}
  {U U' : (parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))) 0 →
      (ntFib B.CN) 0 →L[ℝ] (ntFib B.CN) 0}
  (H : P1kwNFam h hc hq X L u Θ ψ y₀ S hr hs τ G G' U U')

include H hτ in
/-- **Every vector represents a form, which determines it.** -/
theorem P1kwNFam.good : (p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).toB.Good where
  ex k := (H.pt _).ex _
  uniq k k' hk f ξ hξ hξ' := by
    refine (p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).D.ext hk ?_
    have key : ∀ (y y' : p1kjON B (D.cut hr hs)) (_ : y = y') (v : p1fLU (p1kwΦ B) y.down.1.1)
        (v' : p1fLU (p1kwΦ B) y'.down.1.1)
        (f : (((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1).Iso
          (((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y')).1)) ξ,
        p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y v ξ →
        p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y' v' (f.symm.φ.pullbackForm ξ) →
          (v : ULift.{1} ((p1kwΦ B).X 0)) = v' := by
      rintro y _ rfl v v' f ξ h2 h3
      obtain rfl := p1hf_aut h (ULift.down (τ y)) f
      have e : (StableMap.Iso.refl (p1hfObj h (ULift.down (τ y)))).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      have h3' : p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y v' ξ := by
        convert h3 using 1; exact e.symm
      exact ULift.ext _ _ ((H.pt y).inj _ _ ξ ((p1f_mem_LU (p1kwΦ B)).1 v.2)
        ((p1f_mem_LU (p1kwΦ B)).1 v'.2) h2 h3')
    exact key _ _ hk _ _ f ξ hξ hξ'
  rigid x f := p1hf_aut h (ULift.down (τ x)) f
  inj x y := fun ⟨f⟩ => hτ (ULift.ext _ _ (p1hf_inj h _ _ B.N_h1 f))

/-- `ρ_b` after a family of fibre maps. -/
lemma p1kw_fib_proj (hG : IsOpen G) (hr : ∀ q ∈ G, ‖q.1‖ < (p1kwΦ B).r)
    (hU : P1BvFib (V := ℂ) (X := ntFib B.CN) (Y := ntFib B.CN) G U) :
    P1BvFib (V := ℂ) (X := (p1kwΦ B).X) (Y := (p1kwΦ B).X) G
      fun q => ((p1kwΦ B).P q.1 0 : (p1kwΦ B).X 0 →L[ℝ] (p1kwΦ B).X 0).comp (U q) := by
  have hP := p1by_fib_P (V' := ℂ) (W := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN)) (p1kwΦ B) hG (b := fun q => q.1)
    ((ScBanach.prodFstOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain
      (Y := parDom ℂ (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)))
      hG)) hr
  exact P1BvFib.comp hG hP hU

include H in
/-- The fibre maps from the memoir's bundle to the bundle over `W`. -/
theorem P1kwNFam.half (x : p1kjON B (D.cut hr hs)) :
    P1kaHalf (W := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))
      (O := p1kwOO B (D.cut hr hs)) (Φ := p1kwΦ B)
      (fun y => ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1)
      (p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ)
      (W' := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))
      (O' := p1kwOO B D) (Φ' := p1kwΦ B) (fun y => p1hfObj h y.down)
      (fun y v ζ => (p1htAt hc.fit h y.down).Rep v ζ) x := by
  refine ⟨G, _, H.isOpen, H.mem x, p1kw_fib_proj H.isOpen H.rad H.fib, fun y y' _ hyy => ?_⟩
  obtain rfl : (show p1kjON B D from τ y) = y' := by
    obtain ⟨i⟩ := hyy
    exact ULift.ext _ _ (p1hf_inj h _ _ B.N_h1 i)
  have e := H.fst y
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change p1b3Rho B.CN (fun _ => (show p1kjON B D from τ y).down.1.1) 0
      (p1b3Rho B.CN (fun _ => y.down.1.1) 0 (U y.down.1 ζ)) = _
    rw [e]
    exact p1b3Rho_idem B.CN _ _
  · obtain rfl := p1hf_aut h (ULift.down (τ y)) f
    have e' : (StableMap.Iso.refl (p1hfObj h (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k := (H.pt y).direct v.1.down (t v) ζ hv (ht v)
    exact e'.symm ▸ k

include H in
/-- The fibre maps from the bundle over `W` to the memoir's bundle. -/
theorem P1kwNFam.half' (x : p1kjON B (D.cut hr hs)) :
    P1kaHalf (W := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))
      (O := p1kwOO B D) (Φ := p1kwΦ B) (fun y => p1hfObj h y.down)
      (fun y v ζ => (p1htAt hc.fit h y.down).Rep v ζ)
      (W' := p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN))
      (O' := p1kwOO B (D.cut hr hs)) (Φ' := p1kwΦ B)
      (fun y => ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1)
      (p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ) (show p1kjON B D from τ x) := by
  refine ⟨G', _, H.isOpen', H.mem' x, p1kw_fib_proj H.isOpen' H.rad' H.fib', fun y' y _ hyy => ?_⟩
  obtain rfl : y' = (show p1kjON B D from τ y) := by
    obtain ⟨i⟩ := hyy
    exact ULift.ext _ _ (p1hf_inj h _ _ B.N_h1 i)
  have e := H.fst y
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change p1b3Rho B.CN (fun _ => y.down.1.1) 0
      (p1b3Rho B.CN (fun _ => (show p1kjON B D from τ y).down.1.1) 0 _) = _
    rw [e]
    exact p1b3Rho_idem B.CN _ _
  · obtain rfl := p1hf_aut h (ULift.down (τ y)) f
    have e' : (StableMap.Iso.refl (p1hfObj h (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k := (H.pt y).reverse v ζ hv
    have k2 : (t v).1.down = p1b3Rho B.CN (fun _ => y.down.1.1) 0
        (U' (show p1kjON B D from τ y).down.1 (p1htRd hc.fit _ v)) := by
      have k0 : (t v).1.down = p1b3Rho B.CN (fun _ => (show p1kjON B D from τ y).down.1.1) 0
        (U' (show p1kjON B D from τ y).down.1 (p1htRd hc.fit _ v)) := ht v
      refine k0.trans ?_
      exact congrArg (fun a : ℂ => p1b3Rho B.CN (fun _ => a) 0
        (U' (show p1kjON B D from τ y).down.1 (p1htRd hc.fit _ v))) e
    have k3 : p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y (t v) ζ :=
      (congrArg (fun w => p1kwRpN h X ψ y₀ S y.down.1.1 (p1kjM L u Θ (p1kjEN B y))
        (show p1kjON B D from τ y).down w ζ) k2).mpr k
    exact e'.symm ▸ k3

variable (h hc) in
/-- The bundle chart over `W` as a chart `GWMemoir.p1kaB`. -/
lemma p1kw_own_good : (p1kaB (p1hf_isScRetract (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D)
    (p1hfO0 (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
      (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D)
    (p1htDB (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 hc.fit)
    (fun y : ULift.{1} (p1kwOO B D) => p1hfObj h y.down)
    (fun y v ζ => (p1htAt hc.fit h y.down).Rep v ζ)).Good :=
  p1ht_good (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h)

include H in
/-- **The memoir's bundle chart is comparable, with forms, with the bundle chart over `W`.** -/
theorem P1kwNFam.loc (hd : ∃ g, (p1kjPN B (D.cut hr hs)).IsScDiffeoOn
      (p1hiFam (Q := Q) (.N D h hc hq)).P τ g univ (τ '' univ)) (x : p1kjON B (D.cut hr hs)) :
    P1zbLocAt (p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).toB
      (p1keBd (Q := Q) (.N D h hc hq)).toB x (τ x) := by
  have g₁ := H.good (hle := hle) (hτ := hτ)
  rw [p1kwNBd_toB] at g₁
  have h₁ := H.half x
  have h₂ := H.half' x
  have hb : P1zfLocAt (p1kjPN B (D.cut hr hs))
      (fun y => ((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1) (p1kjPN B D)
      (fun y => p1hfObj h y.down) x (τ x) := by
    obtain ⟨g, hg⟩ := hd
    exact ⟨univ, τ, g, isOpen_univ, mem_univ _, rfl, fun y _ => ⟨StableMap.Iso.refl _⟩, hg⟩
  have key := p1ka_locAt_of_halves (V := ℂ) (V' := ℂ) g₁ (p1kw_own_good h hc) hb h₁ h₂
  exact key

include H in
/-- **The section represents `∂̄`.** -/
theorem P1kwNFam.dbar (x : p1kjON B (D.cut hr hs)) :
    (p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).Rep
      ((p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).sec x)
      (((p1kjPull (p1hiFam (Q := Q) (.N D h hc hq)) (p1kjPN B (D.cut hr hs)) τ hτ).obj
        ((p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).D.p
          ((p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).sec x))).1.dbar jStd) := by
  have h1 : ∃ v, p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ x v
      (((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ x)).1.dbar jStd) :=
    ⟨⟨ULift.up _, (p1f_mem_LU (p1kwΦ B)).2 (p1b3Rho_idem B.CN _ _)⟩,
      (H.pt x).reverse _ _ (p1htAt hc.fit h _).sec⟩
  have h2 := h1.choose_spec
  have key : ∀ (y : p1kjON B (D.cut hr hs)) (v : p1fLU (p1kwΦ B) y.down.1.1), y = x →
      (v : ULift.{1} ((p1kwΦ B).X 0)) = h1.choose → p1kwNRp h hc hq X L u Θ ψ y₀ S hr hs τ y v
        (((p1hiFam (Q := Q) (.N D h hc hq)).obj (τ y)).1.dbar jStd) := by
    rintro _ v rfl hv
    obtain rfl : v = h1.choose := Subtype.ext hv
    exact h2
  refine key _ _ ((p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).D.p_lift x _) ?_
  refine ((p1kwNBd h hc hq X L u Θ ψ y₀ S hr hs hle τ hτ).D.ι_lift x _).trans ?_
  exact congrArg Subtype.val (dif_pos h1)

end GWMemoir
