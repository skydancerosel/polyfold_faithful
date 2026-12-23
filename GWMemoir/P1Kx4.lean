import GWMemoir.P1Kx3

/-!
# The memoir's bundle over its chart at a triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for one node and three marked points on the ghost sphere.

* `p1kxTFit`, **`p1kxTBd`**: the bundle data over the chart `(λ, a, η) ↦ ⊕_a exp_u(Θη)` with the
  modulus `κ₀ + λ`: the strong bundle with the fibre `im ρ_a`, in which a vector over `(λ, a, η)`
  represents the form `Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ`; the section is the vector which represents
  `∂̄`;
* `P1kxTFam`: fibre maps in both directions over an embedding `τ` into the chart over `W`;
* `P1kxTFam.good`, `P1kxTFam.half`, `P1kxTFam.half'`, **`P1kxTFam.loc`**, **`P1kxTFam.dbar`**: the
  comparison with the bundle over `W`, and the section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B} {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t)
  (hq : Q.QT D) (X : P1kwG) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
  (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)) 0) (S : ℝ)
  {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hlt : t ≤ D.t) (hle : r ≤ D.r)
  (τ : p1hgOU B.CT isCutoff_stdCutoff (D.cut ht hr hs) →
    (p1hiFam (Q := Q) (.T D h hc hq)).O) (hτ : Injective τ)

/-- The points `(λ, a, η)` of the chart of type `T`, in the scale. -/
abbrev p1kxET (B : P1hiBase) := (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc B.CT)) 0

/-- The points of the chart with the radii of `D`. -/
abbrev p1kxOU (B : P1hiBase) (D : P1hgDat) := p1hgOU B.CT isCutoff_stdCutoff D

/-- The fit of the tree chart for smaller radii. -/
theorem p1kxTFit (hc : P1hiTc B D.r D.t) (hlt : t ≤ D.t) (hle : r ≤ D.r) :
    P1hyFit B.CT (D.cut ht hr hs) where
  hL := hc.fit.hL
  hs0 := hc.fit.hs0
  hs := hc.fit.hs
  hrR := hle.trans hc.fit.hrR
  hrz := hle.trans hc.fit.hrz
  ht := hlt.trans hc.fit.ht

/-- **A vector over `(λ, a, η)` and a form on the object.** -/
def p1kxTRp (y : p1kxOU B (D.cut ht hr hs)) (v : p1fLU (p1bcTFam B.CT) y.down.1.1)
    (ζ : Form E2 ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1.dom) : Prop :=
  P1kxRp B.CT (p1nb_isStdNeck B.CT) (p1nb_dense B.CT) X D.A ψ y₀ S
    (p1kbZ D.l (p1kbK D y.down.1)) (p1kbQ (p1kjJT B y) D.l (p1kbK D y.down.1)) (p1kjJT B y)
    (p1kjM L u Θ (p1kjET B y)) v.1.down ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1 ζ

/-- The fibres `im ρ_a`, with the trivial action. -/
def p1kxTRep : GwIsoBunRep (p1kjPull (p1hiFam (Q := Q) (.T D h hc hq))
    (p1kjPT B (D.cut ht hr hs)) τ hτ) (ULift.{1} ((p1bcTFam B.CT).X 0)) where
  L q := p1fLU (p1bcTFam B.CT) (ULift.down q).1.1
  isClosed_L _ := (p1f_isClosed_L (p1bcTFam B.CT) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action on the total space. -/
@[instance_reducible] def p1kxTAct (B : P1hiBase) (O : Set (p1kxET B)) :
    MulAction PUnit.{2} (P1bgY (O := O) (p1bcTFam B.CT)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The strong bundle** with fibre `im ρ_a` over `(λ, a, η)`. -/
def p1kxTBun (hc : P1hiTc B D.r D.t) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hlt : t ≤ D.t)
    (hle : r ≤ D.r) :=
  p1bgBundle (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT)
    (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (Φ := p1bcTFam B.CT)
    (p1hg_isScRetract B.CT isCutoff_stdCutoff (D.cut ht hr hs))
    (p1hgO0 B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (p1hyDB (p1kxTFit ht hr hs hc hlt hle))

/-- **The bundle data without the forms.** -/
def p1kxTDat : GwIsoBunData (p1kjPull (p1hiFam (Q := Q) (.T D h hc hq))
    (p1kjPT B (D.cut ht hr hs)) τ hτ) (ULift.{1} ((p1bcTFam B.CT).X 0)) where
  rep := p1kxTRep h hc hq ht hr hs τ hτ
  K := P1bgY (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (p1bcTFam B.CT)
  p := p1bgP (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (p1bcTFam B.CT)
  addK q := p1bgFibAddCommGroup (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs))
    (p1bcTFam B.CT) q
  modK q := p1bgFibModule (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (p1bcTFam B.CT) q
  B := p1kxTBun hc ht hr hs hlt hle
  actK := p1kxTAct B _
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ := StrongBundle.IsStrongBundleMap.id (p1kxTBun hc ht hr hs hlt hle)
  fiber q := (p1hyFibCLE
    (show ULift.{1} (p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs)) from q)).trans
    (p1fUpCLE (p1bcTFam B.CT) _)
  fiber_smul _ _ := rfl

open scoped Classical in
/-- **The bundle data of the memoir over its chart at a triple point.** -/
def p1kxTBd : P1hmBd (p1kjPull (p1hiFam (Q := Q) (.T D h hc hq))
    (p1kjPT B (D.cut ht hr hs)) τ hτ) where
  F := ULift.{1} ((p1bcTFam B.CT).X 0)
  D := p1kxTDat h hc hq ht hr hs hlt hle τ hτ
  Rep k ζ := p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ (p1bgP (p1bcTFam B.CT) k) (p1bz8Vec k) ζ
  g y := if h' : ∃ v, p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y v
      (((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1.dbar jStd) then h'.choose else 0

/-- The bundle chart with forms is the one of `GWMemoir.p1kaB`. -/
lemma p1kxTBd_toB : (p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).toB =
    p1kaB (p1hg_isScRetract B.CT isCutoff_stdCutoff (D.cut ht hr hs))
      (p1hgO0 B.CT isCutoff_stdCutoff (D.cut ht hr hs)) (p1hyDB (p1kxTFit ht hr hs hc hlt hle))
      (fun y => ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1)
      (p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ) := rfl

/-- **Fibre maps in both directions over the embedding `τ`.** -/
structure P1kxTFam (G G' : Set (p1kxET B)) (U U' : p1kxET B → (ntFib B.CT) 0 →L[ℝ] (ntFib B.CT) 0) :
    Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  rad : ∀ q ∈ G, ‖q.1‖ < (p1bcTFam B.CT).r
  rad' : ∀ q ∈ G', ‖q.1‖ < (p1bcTFam B.CT).r
  fib : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT) (X := ntFib B.CT)
    (Y := ntFib B.CT) G U
  fib' : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT) (X := ntFib B.CT)
    (Y := ntFib B.CT) G' U'
  mem : ∀ y : p1kxOU B (D.cut ht hr hs), y.down.1 ∈ G
  mem' : ∀ y : p1kxOU B (D.cut ht hr hs), (show p1kxOU B D from τ y).down.1 ∈ G'
  par : ∀ y : p1kxOU B (D.cut ht hr hs), (show p1kxOU B D from τ y).down.1.1 = y.down.1.1
  pt : ∀ y : p1kxOU B (D.cut ht hr hs), P1kxTpt h hc X ψ y₀ S (p1kjJT B y) (p1kbK D y.down.1)
    (p1kjM L u Θ (p1kjET B y)) (show p1kxOU B D from τ y).down (U y.down.1)
    (U' (show p1kxOU B D from τ y).down.1)

variable {h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ}
  {G G' : Set (p1kxET B)} {U U' : p1kxET B → (ntFib B.CT) 0 →L[ℝ] (ntFib B.CT) 0}
  (H : P1kxTFam h hc hq X L u Θ ψ y₀ S ht hr hs τ G G' U U')

/-- The projection of the fibre over a point of a chart. -/
lemma p1kx_P {D : P1hgDat} (y : p1kxOU B D) :
    (p1bcTFam B.CT).P y.down.1.1 = p1b3Rho B.CT (fun _ => p1kjJT B y) := by
  rw [p1hy_P (p1hy_mem_O y.down.2).1.le]
  exact congrArg (p1b3Rho B.CT) (p1kb7_const _).symm

/-- A vector of the fibre over a point of a chart is fixed by `ρ_a`. -/
lemma p1kx_proj_eq {D : P1hgDat} (y : p1kxOU B D) (v : p1fLU (p1bcTFam B.CT) y.down.1.1) :
    p1b3Rho B.CT (fun _ => p1kjJT B y) 0 v.1.down = v.1.down := by
  have k := (p1f_mem_LU (p1bcTFam B.CT)).1 v.2
  rw [p1kx_P y] at k
  exact k

/-- `ρ_a w` as a vector of the fibre over a point of a chart. -/
lemma p1kx_mem {D : P1hgDat} (y : p1kxOU B D) (w : (ntFib B.CT) 0) :
    (ULift.up (p1b3Rho B.CT (fun _ => p1kjJT B y) 0 w) : ULift.{1} ((p1bcTFam B.CT).X 0)) ∈
      p1fLU (p1bcTFam B.CT) y.down.1.1 := by
  refine (p1f_mem_LU (p1bcTFam B.CT)).2 ?_
  rw [p1kx_P y]
  exact p1b3Rho_idem B.CT _ _

include H hτ in
/-- **Every vector represents a form, which determines it.** -/
theorem P1kxTFam.good : (p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).toB.Good where
  ex k := (H.pt _).ex _
  uniq k k' hk f ξ hξ hξ' := by
    refine (p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).D.ext hk ?_
    have key : ∀ (y y' : p1kxOU B (D.cut ht hr hs)) (_ : y = y')
        (v : p1fLU (p1bcTFam B.CT) y.down.1.1) (v' : p1fLU (p1bcTFam B.CT) y'.down.1.1)
        (f : (((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1).Iso
          (((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y')).1)) ξ,
        p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y v ξ →
        p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y' v' (f.symm.φ.pullbackForm ξ) →
          (v : ULift.{1} ((p1bcTFam B.CT).X 0)) = v' := by
      rintro y _ rfl v v' f ξ h2 h3
      obtain rfl := p1hg_aut h _ f
      have e : (StableMap.Iso.refl (p1hyOb (C := B.CT) B.T_hle B.T_hE h
          (ULift.down (τ y)))).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      have h3' : p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y v' ξ := by
        convert h3 using 1; exact e.symm
      exact ULift.ext _ _ ((H.pt y).inj _ _ ξ (p1kx_proj_eq y v) (p1kx_proj_eq y v') h2 h3')
    exact key _ _ hk _ _ f ξ hξ hξ'
  rigid x f := p1hg_aut h _ f
  inj x y := fun hi => hτ (ULift.ext _ _
    ((p1hg_iso_iff B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h _ _).1 hi))

/-- `ρ_a` after a family of fibre maps. -/
lemma p1kx_fib_proj (hG : IsOpen G) (hr : ∀ q ∈ G, ‖q.1‖ < (p1bcTFam B.CT).r)
    (hU : P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT) (X := ntFib B.CT)
      (Y := ntFib B.CT) G U) :
    P1BvFib (V := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT) (X := (p1bcTFam B.CT).X)
      (Y := (p1bcTFam B.CT).X) G
      fun q => ((p1bcTFam B.CT).P q.1 0 : (p1bcTFam B.CT).X 0 →L[ℝ] (p1bcTFam B.CT).X 0).comp
        (U q) := by
  have hP := p1by_fib_P (V' := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc B.CT) (p1bcTFam B.CT) hG
    (b := fun q => q.1)
    ((ScBanach.prodFstOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) _).isScSmooth
      (p1nsi_isScDomain hG)) hr
  exact P1BvFib.comp hG hP hU

include H in
/-- The fibre maps from the memoir's bundle to the bundle over `W`. -/
theorem P1kxTFam.half (x : p1kxOU B (D.cut ht hr hs)) :
    P1kaHalf (W := ntEuSc B.CT) (O := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs))
      (Φ := p1bcTFam B.CT) (fun y => ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1)
      (p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ)
      (W' := ntEuSc B.CT) (O' := p1hgO B.CT isCutoff_stdCutoff D) (Φ' := p1bcTFam B.CT)
      (fun y => p1hyOb (C := B.CT) B.T_hle B.T_hE h y.down)
      (fun y v ζ => (p1hyAt hc.fit B.T_hle B.T_hE h y.down).Rep v ζ) x := by
  refine ⟨G, _, H.isOpen, H.mem x, p1kx_fib_proj H.isOpen H.rad H.fib, fun y y' _ hyy => ?_⟩
  obtain rfl : (show p1kxOU B D from τ y) = y' := ULift.ext _ _
    ((p1hg_iso_iff B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h _ _).1 hyy)
  have e := H.par y
  refine ⟨fun ζ _ => ?_, fun t' ht' f v ζ hv => ?_⟩
  · change (p1bcTFam B.CT).P (show p1kxOU B D from τ y).down.1.1 0
      ((p1bcTFam B.CT).P y.down.1.1 0 (U y.down.1 ζ)) = _
    rw [e, p1kx_P y]
    exact p1b3Rho_idem B.CT _ _
  · obtain rfl := p1hg_aut h _ f
    have e' : (StableMap.Iso.refl (p1hyOb (C := B.CT) B.T_hle B.T_hE h
        (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k := (H.pt y).direct v.1.down (t' v) ζ hv (by
      have k1 := ht' v
      rw [← p1kx_P y]
      exact k1)
    exact e'.symm ▸ k

include H in
/-- The fibre maps from the bundle over `W` to the memoir's bundle. -/
theorem P1kxTFam.half' (x : p1kxOU B (D.cut ht hr hs)) :
    P1kaHalf (W := ntEuSc B.CT) (O := p1hgO B.CT isCutoff_stdCutoff D) (Φ := p1bcTFam B.CT)
      (fun y => p1hyOb (C := B.CT) B.T_hle B.T_hE h y.down)
      (fun y v ζ => (p1hyAt hc.fit B.T_hle B.T_hE h y.down).Rep v ζ)
      (W' := ntEuSc B.CT) (O' := p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs))
      (Φ' := p1bcTFam B.CT) (fun y => ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1)
      (p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ) (show p1kxOU B D from τ x) := by
  refine ⟨G', _, H.isOpen', H.mem' x, p1kx_fib_proj H.isOpen' H.rad' H.fib', fun y' y _ hyy => ?_⟩
  obtain rfl : y' = (show p1kxOU B D from τ y) := ULift.ext _ _
    ((p1hg_iso_iff B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h _ _).1 hyy)
  have e := H.par y
  refine ⟨fun ζ _ => ?_, fun t' ht' f v ζ hv => ?_⟩
  · change (p1bcTFam B.CT).P y.down.1.1 0
      ((p1bcTFam B.CT).P (show p1kxOU B D from τ y).down.1.1 0 _) = _
    rw [e, p1kx_P y]
    exact p1b3Rho_idem B.CT _ _
  · obtain rfl := p1hg_aut h _ f
    have e' : (StableMap.Iso.refl (p1hyOb (C := B.CT) B.T_hle B.T_hE h
        (ULift.down (τ y)))).symm.φ.pullbackForm ζ = ζ :=
      NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ζ
    have k := (H.pt y).reverse v ζ hv
    have k2 : (t' v).1.down = p1b3Rho B.CT (fun _ => p1kjJT B y) 0
        (U' (show p1kxOU B D from τ y).down.1 v.1.down) := by
      have kP : (p1bcTFam B.CT).P (show p1kxOU B D from τ y).down.1.1 =
          p1b3Rho B.CT (fun _ => p1kjJT B y) := (congrArg (p1bcTFam B.CT).P e).trans (p1kx_P y)
      refine (ht' v).trans ?_
      change (p1bcTFam B.CT).P (show p1kxOU B D from τ y).down.1.1 0 _ = _
      rw [kP]
      rfl
    have k3 : p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y (t' v) ζ := by
      unfold p1kxTRp
      rw [k2]
      exact k
    exact e'.symm ▸ k3

include H in
/-- **The memoir's bundle chart is comparable, with forms, with the bundle chart over `W`.** -/
theorem P1kxTFam.loc (hd : ∃ g, (p1kjPT B (D.cut ht hr hs)).IsScDiffeoOn
      (p1hiFam (Q := Q) (.T D h hc hq)).P τ g univ (τ '' univ)) (x : p1kxOU B (D.cut ht hr hs)) :
    P1zbLocAt (p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).toB
      (p1keBd (Q := Q) (.T D h hc hq)).toB x (τ x) := by
  have g₁ := H.good (hlt := hlt) (hle := hle) (hτ := hτ)
  rw [p1kxTBd_toB] at g₁
  have g₂ : (p1keBd (Q := Q) (.T D h hc hq)).toB.Good :=
    p1hyBd_good hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)
  have h₁ := H.half x
  have h₂ := H.half' x
  have hb : P1zfLocAt (p1kjPT B (D.cut ht hr hs))
      (fun y => ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1) (p1kjPT B D)
      (fun y => p1hyOb (C := B.CT) B.T_hle B.T_hE h y.down) x (τ x) := by
    obtain ⟨g, hg⟩ := hd
    exact ⟨univ, τ, g, isOpen_univ, mem_univ _, rfl, fun y _ => ⟨StableMap.Iso.refl _⟩, hg⟩
  have key := p1ka_locAt_of_halves (V := ℂ × (Fin sphTree2.k → ℂ))
    (V' := ℂ × (Fin sphTree2.k → ℂ)) g₁
    (hO' := p1hg_isScRetract B.CT isCutoff_stdCutoff D) (o₀' := p1hgO0 B.CT isCutoff_stdCutoff D)
    (DB' := p1hyDB hc.fit) (ob' := fun y => p1hyOb (C := B.CT) B.T_hle B.T_hE h y.down)
    (Rp' := fun y v ζ => (p1hyAt hc.fit B.T_hle B.T_hE h y.down).Rep v ζ) g₂ hb h₁ h₂
  exact key

include H in
/-- **The section represents `∂̄`.** -/
theorem P1kxTFam.dbar (x : p1kxOU B (D.cut ht hr hs)) :
    (p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).Rep
      ((p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).sec x)
      (((p1kjPull (p1hiFam (Q := Q) (.T D h hc hq)) (p1kjPT B (D.cut ht hr hs)) τ hτ).obj
        ((p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).D.p
          ((p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).sec x))).1.dbar jStd) := by
  have h1 : ∃ v, p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ x v
      (((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ x)).1.dbar jStd) :=
    ⟨⟨ULift.up _, p1kx_mem x _⟩,
      (H.pt x).reverse _ _ (p1hyAt hc.fit B.T_hle B.T_hE h _).sec⟩
  have h2 := h1.choose_spec
  have key : ∀ (y : p1kxOU B (D.cut ht hr hs)) (v : p1fLU (p1bcTFam B.CT) y.down.1.1), y = x →
      (v : ULift.{1} ((p1bcTFam B.CT).X 0)) = h1.choose →
        p1kxTRp h hc hq X L u Θ ψ y₀ S ht hr hs τ y v
          (((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ y)).1.dbar jStd) := by
    rintro _ v rfl hv
    obtain rfl : v = h1.choose := Subtype.ext hv
    exact h2
  refine key _ _ ((p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).D.p_lift x _) ?_
  refine ((p1kxTBd h hc hq X L u Θ ψ y₀ S ht hr hs hlt hle τ hτ).D.ι_lift x _).trans ?_
  exact congrArg Subtype.val (dif_pos h1)

end GWMemoir
