import GWMemoir.General.StabilizationFamilies
import GWMemoir.General.LiftedProposition339
import GWMemoir.General.CoreSmoothGermsClosed

/-!
# The map `γ` in the good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8: the map `γ`, which assigns to a stable map
the stabilization of its domain, is sc-smooth.  In a good uniformizing family it is given by the sc-smooth map
`q ↦ μ(a', v)` into a universal family of stable surfaces (`StabilizationFamily`).  Here the values on the morphisms are
shown to be continuous: the isomorphisms `α_q → α'_{ν(q)}` of a germ of transitions, Theorem 3.13, induce isomorphisms of the
stabilizations, and these are the isomorphisms of a germ of transitions of the universal families, Theorem 2.16.

* `CurveRep.eq_of`, `curveCS_iff`: the core-smoothness of transitions does not depend on the representation of a uniformizer.
* `StabilizationFamily.unif`, `IsUniversalFamily.constructionUnif`: the uniformizers of the two polyfold constructions.
* **`StabilizationFamily.lift`**: the local lift of `γ`.
* **`StabilizationFamily.isContinuous_lift`**: two such lifts are compatible.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GroupoidStr
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open NodalSurface MarkedSurface

/-! ## 1. The germs of transitions between universal families -/

section Curves

variable {L : Type} {κ : GluingProfile} {γ γ' : MarkedSurface L} {F : LocalFamily γ} {F' : LocalFamily γ'}

/-- **A uniformizer is given by one family only**, since the objects have names. -/
theorem CurveRep.eq_of {Ψ : (stableCurves L).Uniformizer} (r r' : CurveRep κ Ψ) : r = r' := by
  obtain ⟨α, F, h, rfl⟩ := r
  obtain ⟨α', F', h', e'⟩ := r'
  have key : ∀ Ψ' : (stableCurves L).Uniformizer, h.toIsUniformizing.uniformizer = Ψ' →
      ∃ x : Ψ'.O, Ψ'.obj x = h.toIsUniformizing.curveObj 0 := by
    rintro _ rfl; exact ⟨ULift.up 0, rfl⟩
  obtain ⟨x, hx⟩ := key _ e'
  have h1 : (some ⟨α', F', (h'.toIsUniformizing.curvePar x).1⟩ : StableCurveName L) = some ⟨α, F, (0 : F.O).1⟩ :=
    congrArg Prod.snd hx
  have h2 := Option.some.inj h1
  rw [Sigma.mk.injEq] at h2
  obtain ⟨rfl, h3⟩ := h2
  have h4 := eq_of_heq h3
  rw [Sigma.mk.injEq] at h4
  obtain ⟨rfl, -⟩ := h4
  rfl

/-- **The germs of transitions between two universal families.** -/
theorem curveCS_iff (h : IsUniversalFamily κ F) (h' : IsUniversalFamily κ F')
    (hm : ∃ a, h.toIsUniformizing.uniformizer ∈ (stableCurveUniformizers L κ).F a)
    (hm' : ∃ a, h'.toIsUniformizing.uniformizer ∈ (stableCurveUniformizers L κ).F a)
    {Φ : h.toIsUniformizing.uniformizer.O → h.toIsUniformizing.uniformizer.Trans h'.toIsUniformizing.uniformizer}
    {V : Set h.toIsUniformizing.uniformizer.O} :
    curveCS L κ ⟨h.toIsUniformizing.uniformizer, hm⟩ ⟨h'.toIsUniformizing.uniformizer, hm'⟩ Φ V ↔
      IsOpen V ∧ h.toIsUniformizing.CurveGerm h'.toIsUniformizing Φ V := by
  unfold curveCS
  rw [CurveRep.eq_of (curveRep _) ⟨_, _, h, rfl⟩, CurveRep.eq_of (curveRep _) ⟨_, _, h', rfl⟩]
  exact Iff.rfl

lemma IsUniversalFamily.uniformizer_mem (h : IsUniversalFamily κ F) :
    h.toIsUniformizing.uniformizer ∈ (stableCurveUniformizers L κ).F (h.toIsUniformizing.curveObj 0) :=
  ⟨h.toIsUniformizing.uniformizer_isAt (ULift.up 0), γ, F, h, rfl⟩

/-- **A universal family as a uniformizer** of the polyfold construction of the space of stable surfaces. -/
def IsUniversalFamily.constructionUnif (h : IsUniversalFamily κ F)
    (DC : OrbifoldData (stableCurveUniformizers L κ) (curveCS L κ)) : DC.construction.Unif :=
  ⟨BasicConstruction.toLocalUniformizer DC.metrizable_natTop h.uniformizer_mem, _, h.uniformizer_mem⟩

end Curves

/-! ## 2. The local lifts -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

open GoodData GoodData.UniformizingDomain

namespace StabilizationFamily

variable (B B₁ B₂ : StabilizationFamily om m δ)

lemma uniformizer_mem : uniformizer B.V ∈ (goodUniformizers om m δ).F ((uniformizer B.V).obj (centrePt B.V)) :=
  ⟨uniformizer_isAt _, B.α, B.D, B.within, B.o, B.β, B.hβ, B.hT, B.V, rfl⟩

variable {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  (DC : OrbifoldData (stableCurveUniformizers (Fin m) .logarithmic) (curveCS (Fin m) .logarithmic))

/-- **The good uniformizing family** as a uniformizer of the polyfold construction of `Z`. -/
def unif : (liftedConstruction hm).Unif :=
  ⟨BasicConstruction.toLocalUniformizer hm B.uniformizer_mem, _, B.uniformizer_mem⟩

/-- **The local lift of `γ`** on a good uniformizing family: `q ↦ μ(a', v)`. -/
def lift : LocalLift (stabilizationFunctor om m δ) DC.construction (B.unif hm) where
  target := B.chart.universal.constructionUnif DC
  V := univ
  isOpen := isOpen_univ
  f x := (ULift.up (B.curvePar (par x)) : ULift.{1} B.chart.F'.O)
  smooth := B.smooth_curvePar
  s := B.choice
  base_s _ _ := rfl
  obj_s _ _ := rfl

/-! ## 3. The values on the transitions -/

variable {B₁ B₂}

/-- The isomorphism of the stabilizations of the domains for a transition `(q, Φ, q')`. -/
def curveIso (a : (uniformizer B₁.V).Trans (uniformizer B₂.V)) :
    MarkedSurface.Iso (B₁.chart.F'.surf .logarithmic (B₁.curvePar (trSrc a)))
      (B₂.chart.F'.surf .logarithmic (B₂.curvePar (trTgt a))) :=
  StabilizationChoice.iso (s := B₁.choice a.src) (t := B₂.choice a.tgt) (trIso a)

lemma incl_curveIso (a : (uniformizer B₁.V).Trans (uniformizer B₂.V))
    (ζ : B₁.chart.F'.𝒟.Glued (B₁.chart.F'.c .logarithmic (B₁.curvePar (trSrc a)))) :
    B₂.incl (trTgt a) ((curveIso a).φ ζ) = trMap a (B₁.incl (trSrc a) ζ) :=
  StabilizationChoice.incl_iso (s := B₁.choice a.src) (t := B₂.choice a.tgt) (trIso a) ζ

/-- The value of the lifts on a transition. -/
lemma lift_eq (a : (uniformizer B₁.V).Trans (uniformizer B₂.V)) (h) :
    (B₁.lift hm DC).lift (B₂.lift hm DC) ⟨a, h⟩ = B₁.isUniformizing.curveTrans B₂.isUniformizing (curveIso a) :=
  TransitionSet.ext rfl (StabilizationChoice.mor_eq (s := B₁.choice a.src) (t := B₂.choice a.tgt) a.src_mor a.tgt_mor) rfl

/-- **The value of the lifts is a given transition of the universal families**, if this is so for the inclusions of the
stabilizations. -/
lemma lift_eq_curveTrans {a : (uniformizer B₁.V).Trans (uniformizer B₂.V)} {x : B₁.V.Space} (hx : a.src = x)
    {y : B₂.D.params B₂.o B₂.hβ} (hy : y = trTgt a)
    {φ : B₁.D.𝒟.Glued (gl (par x)).toPlumbing → B₂.D.𝒟.Glued (gl y).toPlumbing}
    (hφ : ∀ p p', trMap a (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p' → φ (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p')
    {o' : B₂.chart.F'.O} (e : o' = B₂.curvePar y)
    {ψ : MarkedSurface.Iso (B₁.chart.F'.surf .logarithmic (B₁.curvePar (par x))) (B₂.chart.F'.surf .logarithmic o')}
    (H : ∀ ζ, ∀ q ∈ B₂.chart.F'.𝒟.dom (B₂.chart.F'.c .logarithmic o'), ψ.φ ζ = B₂.chart.F'.𝒟.proj _ q →
      φ (B₁.incl (par x) ζ) = B₂.incl y (B₂.chart.F'.𝒟.proj (B₂.chart.F'.c .logarithmic (B₂.curvePar y)) q)) (h) :
    (B₁.lift hm DC).lift (B₂.lift hm DC) ⟨a, h⟩ = B₁.isUniformizing.curveTrans B₂.isUniformizing ψ := by
  subst hx hy
  rw [lift_eq]
  have hφ' : ∀ ζ, φ ζ = trMap a ζ := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := B₁.D.𝒟.plumb (gl (trSrc a)).toPlumbing) ζ
    obtain ⟨p', hp', e'⟩ := GluingRel.exists_rep (G := B₂.D.𝒟.plumb (gl (trTgt a)).toPlumbing) (trMap a (B₁.D.𝒟.proj _ p))
    exact (hφ p p' e'.symm).trans e'
  refine (B₁.isUniformizing.curveTrans_congr B₂.isUniformizing e ?_).symm
  refine B₁.isUniformizing.curveMor_eq_of_proj B₂.isUniformizing e fun ζ q hq hζ => ?_
  refine (B₂.stabilizesTo a.tgt.down.2.2).isHolEmb.inj ?_
  exact (incl_curveIso a ζ).trans ((hφ' _).symm.trans (H ζ q hq hζ))

/-- The maps of the transition data are continuous in the topology of the transition sets. -/
private lemma continuousAt_map_src {C : GroupoidalCategory.{1}} (B : C.BasicConstruction) {F : B.U.TransitionData}
    (hF : (⟦F⟧ : B.U.TransitionConstruction) = B.𝓕) (Ψ Ψ' : B.U.Unif) (h : Ψ.1.Trans Ψ'.1) :
    ContinuousAt (Y := B.M Ψ Ψ') (fun q => F.map Ψ Ψ' h q) h.src :=
  (((B.proposition_19_3_4 hF Ψ Ψ').2.1 h).1).continuousAt ((F.isOpen_dom Ψ Ψ' h).mem_nhds (F.mem_dom Ψ Ψ' h))

/-- A transition of the universal families which is the value of the lifts, in terms of the inclusions. -/
lemma of_lift_eq_curveTrans {a : (uniformizer B₁.V).Trans (uniformizer B₂.V)}
    {y : B₂.D.params B₂.o B₂.hβ} (hy : y = trTgt a)
    {φ : B₁.D.𝒟.Glued (gl (trSrc a)).toPlumbing → B₂.D.𝒟.Glued (gl y).toPlumbing}
    (hφ : ∀ p p', trMap a (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p' → φ (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p')
    {o' : B₂.chart.F'.O}
    {ψ : MarkedSurface.Iso (B₁.chart.F'.surf .logarithmic (B₁.curvePar (trSrc a))) (B₂.chart.F'.surf .logarithmic o')} {h}
    (H : B₁.isUniformizing.curveTrans B₂.isUniformizing ψ = (B₁.lift hm DC).lift (B₂.lift hm DC) ⟨a, h⟩) :
    o' = B₂.curvePar y ∧ ∀ ζ, ∀ q ∈ B₂.chart.F'.𝒟.dom (B₂.chart.F'.c .logarithmic o'), ψ.φ ζ = B₂.chart.F'.𝒟.proj _ q →
      φ (B₁.incl (trSrc a) ζ) = B₂.incl y (B₂.chart.F'.𝒟.proj (B₂.chart.F'.c .logarithmic (B₂.curvePar y)) q) := by
  subst hy
  rw [lift_eq] at H
  have e : o' = B₂.curvePar (trTgt a) := congrArg ULift.down
    (congrArg (fun b : B₁.isUniformizing.uniformizer.Trans B₂.isUniformizing.uniformizer =>
      (show ULift.{1} B₂.chart.F'.O from b.tgt)) H)
  refine ⟨e, fun ζ q _ hq => ?_⟩
  have h1 := B₁.isUniformizing.proj_of_curveMor_eq B₂.isUniformizing e
    (congrArg (fun b : B₁.isUniformizing.uniformizer.Trans B₂.isUniformizing.uniformizer => b.mor) H) hq
  have hφ' : ∀ ζ, φ ζ = trMap a ζ := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := B₁.D.𝒟.plumb (gl (trSrc a)).toPlumbing) ζ
    obtain ⟨p', hp', e'⟩ := GluingRel.exists_rep (G := B₂.D.𝒟.plumb (gl (trTgt a)).toPlumbing) (trMap a (B₁.D.𝒟.proj _ p))
    exact (hφ p p' e'.symm).trans e'
  exact (hφ' _).trans ((incl_curveIso a ζ).symm.trans (congrArg (B₂.incl (trTgt a)) h1))

/-- **The lifts of `γ` in two good uniformizing families are compatible**: the isomorphisms of the stabilizations depend
continuously on the transition. -/
theorem isContinuous_lift (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    (B₁ B₂ : StabilizationFamily om m δ) : (B₁.lift hm DC).IsContinuous (B₂.lift hm DC) := by
  refine LocalLift.isContinuous_of_germs _ _ fun a₀ h₁ h₂ => ?_
  let Ψ₁ : (goodUniformizers om m δ).Unif := ⟨uniformizer B₁.V, _, B₁.uniformizer_mem⟩
  let Ψ₂ : (goodUniformizers om m δ).Unif := ⟨uniformizer B₂.V, _, B₂.uniformizer_mem⟩
  let a : (uniformizer B₁.V).Trans (uniformizer B₂.V) := a₀
  obtain ⟨S, hS, haS, hΦ0, hsrc, -, hcs⟩ := hTD Ψ₁ Ψ₂ a
  obtain ⟨ν, φ, hν, hφ⟩ := ((goodCS_iff (V := B₁.V) (V' := B₂.V) _ _).1 hcs).exists_isTransitionGerm hS hsrc
  -- the germ of transitions of the universal families
  let Ψ₁' : (stableCurveUniformizers (Fin m) .logarithmic).Unif := ⟨_, _, B₁.chart.universal.uniformizer_mem⟩
  let Ψ₂' : (stableCurveUniformizers (Fin m) .logarithmic).Unif := ⟨_, _, B₂.chart.universal.uniformizer_mem⟩
  let b₀ : Ψ₁'.1.Trans Ψ₂'.1 := (B₁.lift hm DC).lift (B₂.lift hm DC) ⟨a₀, h₁, h₂⟩
  obtain ⟨S', -, -, hbS, hΦ0', -, -, hcs'⟩ := DC.T_germ (Ψ := Ψ₁') (Ψ' := Ψ₂') b₀
  obtain ⟨ρ, χ, hχ⟩ := ((curveCS_iff B₁.chart.universal B₂.chart.universal _ _).1 hcs').2 (B₁.curvePar (trSrc a)) hbS
  refine ⟨fun q => TD.map Ψ₁ Ψ₂ a q, fun q => DC.T.map Ψ₁' Ψ₂' b₀ q, hΦ0,
    continuousAt_map_src (basicOf (goodUniformizers om m δ) TD) (F := TD) rfl Ψ₁ Ψ₂ a,
    Filter.eventually_of_mem (hS.mem_nhds haS) hsrc,
    continuousAt_map_src (basicOf (stableCurveUniformizers (Fin m) .logarithmic) DC.T) (F := DC.T) rfl Ψ₁' Ψ₂' b₀, ?_⟩
  -- the identity of the two families of isomorphisms
  obtain ⟨hχt, hrep⟩ := hχ.self_of_nhds
  obtain ⟨ψ₀, hψ₀, hψ₀'⟩ := hrep
  have hgerm := hν _ haS
  have hνt : ν (trSrc a) = trTgt a := (hφ _ haS).1.trans (congrArg (fun b => trTgt b) hΦ0)
  have hφt : ∀ p p', trMap a (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p' → φ (trSrc a) (B₁.D.𝒟.proj _ p) = B₂.D.𝒟.proj _ p' := by
    have h3 := (hφ _ haS).2
    rw [hΦ0] at h3
    exact h3
  have hmem₂ : (ν (trSrc a)).1 ∈ B₂.V.W := by rw [hνt]; exact a.tgt.down.2.2
  have hνc : ContinuousAt ν (trSrc a) := by
    obtain ⟨W, hW, hqW, F, hF, hFe⟩ := hgerm.smooth
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have h4 : ContinuousAt F (trSrc a).1 := (hF 0).continuousOn_base.continuousAt (hW.mem_nhds hqW)
    refine (h4.comp (f := Subtype.val) continuousAt_subtype_val).congr ?_
    exact Filter.eventually_of_mem ((hW.preimage continuous_subtype_val).mem_nhds hqW) fun q hq => (hFe q hq).symm
  have hc₂ : ContinuousAt (fun q : B₂.D.params B₂.o B₂.hβ => (gl q).toPlumbing) (ν (trSrc a)) :=
    ((B₂.D.family.continuous_c .exponential).comp B₂.continuous_base).continuousAt
  have hφc : CoreContinuousAt B₁.D.𝒟 B₂.D.𝒟 (fun q : B₁.D.params B₁.o B₁.hβ => (gl q).toPlumbing)
      (fun q => (gl (ν q)).toPlumbing) φ (trSrc a) := by
    obtain ⟨P, _, _, _, θ, W, hW, hqW, hθ, H⟩ := hgerm.core
    have h4 : ContinuousAt θ (trSrc a).1 := (hθ 0).continuousOn_base.continuousAt (hW.mem_nhds hqW)
    exact (H _ hqW).2.2.coreContinuousAt (h4.comp (f := Subtype.val) continuousAt_subtype_val)
  have key := stabilization_germ_unique (F₁ := B₁.chart.F') (F₂ := B₂.chart.F') (c₁ := fun q => (gl q).toPlumbing)
    (c₂ := fun q => (gl q).toPlumbing) (E₁ := B₁.incl) (E₂ := B₂.incl) (φ := φ) (χ := χ) (t₀ := trSrc a) B₂.isUniformizing
    (B₁.continuousAt_curvePar a.src.down.2.2) hνc (B₂.continuousAt_curvePar hmem₂) hc₂ hχt.continuousAt
    (B₁.stabContinuousAt a.src.down.2.2) (B₂.stabContinuousAt hmem₂) (B₁.stabilizesTo a.src.down.2.2).isHolEmb.inj
    (B₂.stabilizesTo hmem₂).isHolEmb.inj hφc hχt.coreContinuousAt (hχ.mono fun _ h => h.1.iso) ?_ ?_
  · have hpar : Continuous (par : B₁.V.Space → B₁.D.params B₁.o B₁.hβ) :=
      (continuous_subtype_val.comp continuous_uliftDown).subtype_mk _
    have hx := (hpar.tendsto (show B₁.V.Space from a.src))
    filter_upwards [hx.eventually key, hx.eventually ((B₁.continuousAt_curvePar a.src.down.2.2).eventually hχ),
      hS.mem_nhds haS] with x k1 k2 k3 h4
    obtain ⟨-, ψ, k5, k6⟩ := k2
    refine (lift_eq_curveTrans hm DC (hsrc x k3) (hφ x k3).1 (hφ x k3).2 k1.1 (ψ := ψ) (fun ζ q hq e => ?_) h4).trans k6.symm
    exact k1.2 ζ q hq ((k5 ζ).symm.trans e)
  · have h6 : ∀ᶠ q : B₁.D.params B₁.o B₁.hβ in 𝓝 (trSrc a), q.1 ∈ B₁.V.W :=
      (B₁.V.isOpen.preimage continuous_subtype_val).mem_nhds a.src.down.2.2
    have h7 : ∀ᶠ q in 𝓝 (trSrc a), (ν q).1 ∈ B₂.V.W :=
      hνc.eventually ((B₂.V.isOpen.preimage continuous_subtype_val).mem_nhds hmem₂)
    filter_upwards [h6, h7, hgerm.iso] with q h8 h9 h10
    obtain ⟨f, hf⟩ := h10
    obtain ⟨g, hg, -⟩ := (B₁.stabilizesTo h8).existsUnique_iso (B₂.stabilizesTo h9) (admissible_ofOrdered _)
      (B₁.isUniformizing.stable _) (B₂.isUniformizing.stable _) (orderedIso f.φ)
    exact ⟨g, fun ζ => (hg ζ).trans (hf _)⟩
  · have h5 := of_lift_eq_curveTrans hm DC hνt hφt (ψ := ψ₀) (hψ₀'.symm.trans hΦ0')
    exact ⟨h5.1, fun ζ q hq e => h5.2 ζ q hq ((hψ₀ ζ).trans e)⟩

end StabilizationFamily

end GWMemoir.General
