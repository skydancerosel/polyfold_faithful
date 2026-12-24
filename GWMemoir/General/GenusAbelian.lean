import GWMemoir.General.GenusCohomology

/-!
# Closed surfaces with abelian fundamental group

A closed surface component with abelian fundamental group has genus at most one.  This is the fact
about the components of a glued surface which enters the comparison of the stability of `S` and of
`S_a` for surfaces without marked points (Memoir, Section 2.1).

If the genus of the component `C` is at least two, then the space of the periods has dimension at
least four, and there are closed `1`-forms `α`, `β` on `C` with linearly independent periods and
`∫_C α ∧ β = 0`.  Hence `α ∧ β = dλ`.  Along paths consider the solutions of `da = α`, `db = β`,
`dk = a β - λ`.  The last equation is integrable, since `d(a β - λ) = 0`; thus the increments depend
on the homotopy class only.  For two commuting loops `γ`, `δ` this gives
`α(γ) β(δ) = α(δ) β(γ)`, so that the periods of `α` and `β` are proportional, if the fundamental group
is abelian.

## Main results

* `IteratedPrim`, `twistedPrim`, `twistedPrim_cocycle`: the local primitives of `a β - λ`.
* `periods_proportional`: `α(γ) β(δ) = α(δ) β(γ)` for commuting loops.
* `exists_iteratedPrim`: the local primitives exist if `α ∧ β = dλ`.
* **`genusOf_le_one_of_commute`**: abelian fundamental group implies genus at most one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

/-! ## 1. Iterated primitives on a topological space -/

section Iterated

variable {C : Type*} [TopologicalSpace C] {K : Type*} [TopologicalSpace K] {A B P : C → C → ℝ}
  {φ : K → C} {a a' b k k' : K → ℝ}

/-- `P_p` is near `p` a primitive of `A_p β - λ`, with the closed form `β` given by `B`: the
functions `P_p` and `P_q + (A_p - A_q) B_q` differ by a constant. -/
def IteratedPrim (A B P : C → C → ℝ) : Prop :=
  ∀ p, ∀ᶠ q in 𝓝 p, ∀ᶠ w in 𝓝 q, P p w - P q w - (A p q - A q q) * B q w =
    P p q - P q q - (A p q - A q q) * B q q

/-- The local primitives of `a β - λ` along `φ : K → C`, where `a` is a primitive of `α`. -/
def twistedPrim (A B P : C → C → ℝ) (φ : K → C) (a : K → ℝ) (z w : K) : ℝ :=
  P (φ z) (φ w) + (a z - A (φ z) (φ z)) * B (φ z) (φ w)

lemma primitive_comp_continuous {K' : Type*} [TopologicalSpace K'] {F : C → C → ℝ} {g : K → ℝ}
    (h : P1utLift F φ g) {i : K' → K} (hi : Continuous i) : P1utLift F (φ ∘ i) (g ∘ i) := fun t =>
  hi.continuousAt.eventually (h (i t))

lemma twistedPrim_lift_comp {K' : Type*} [TopologicalSpace K']
    (h : P1utLift (twistedPrim A B P φ a) id k) {i : K' → K} (hi : Continuous i) :
    P1utLift (twistedPrim A B P (φ ∘ i) (a ∘ i)) id (k ∘ i) := fun t =>
  hi.continuousAt.eventually (h (i t))

lemma cocycle_comp_continuous {F : C → C → ℝ} (h : P1utCo F) (hφ : Continuous φ) :
    P1utCo fun z w => F (φ z) (φ w) := fun z => by
  filter_upwards [hφ.continuousAt.eventually (h (φ z))] with w hw
  exact hφ.continuousAt.eventually hw

theorem twistedPrim_cocycle (hB : P1utCo B) (hP : IteratedPrim A B P) (hφ : Continuous φ)
    (ha : P1utLift A φ a) : P1utCo (twistedPrim A B P φ a) := by
  intro z₀
  filter_upwards [hφ.continuousAt.eventually (hP (φ z₀)), hφ.continuousAt.eventually (hB (φ z₀)), ha z₀]
    with z h1 h2 h3
  filter_upwards [hφ.continuousAt.eventually h1, hφ.continuousAt.eventually h2] with w h4 h5
  simp only [twistedPrim]
  have h6 : a z - A (φ z) (φ z) = a z₀ - A (φ z₀) (φ z₀) + (A (φ z₀) (φ z) - A (φ z) (φ z)) := by
    linarith
  rw [h6]
  linear_combination h4 + (a z₀ - A (φ z₀) (φ z₀)) * h5

/-- **Change of the primitive `a` by a constant.** -/
theorem twistedPrim_shift [PreconnectedSpace K] (ha : P1utLift A φ a) (ha' : P1utLift A φ a')
    (hb : P1utLift B φ b) (hk : P1utLift (twistedPrim A B P φ a) id k)
    (hk' : P1utLift (twistedPrim A B P φ a') id k') (s t : K) :
    k' s - k s - (k' t - k t) = (a' t - a t) * (b s - b t) := by
  have hl : IsLocallyConstant fun z => k' z - k z - (a' t - a t) * b z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [hk z, hk' z, hb z] with w h1 h2 h3
      have h4 : a' z - a z = a' t - a t := by linarith [ha.sub_const ha' z t]
      simp only [id, twistedPrim] at h1 h2
      rw [← h4]
      linear_combination h2 - h1 - (a' z - a z) * h3
  have h := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ t)
  linear_combination h

end Iterated

/-! ## 2. Commuting loops -/

section Loops

open unitInterval

variable {C : Type*} [TopologicalSpace C] {A B P : C → C → ℝ}

/-- `t ↦ t / 2`. -/
def firstHalf (t : I) : I := ⟨t / 2, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩

/-- `t ↦ (1 + t) / 2`. -/
def secondHalf (t : I) : I :=
  ⟨(1 + t) / 2, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩

lemma continuous_firstHalf : Continuous firstHalf := by unfold firstHalf; fun_prop

lemma continuous_secondHalf : Continuous secondHalf := by unfold secondHalf; fun_prop

lemma trans_firstHalf {x y z : C} (γ : Path x y) (δ : Path y z) (t : I) :
    (γ.trans δ) (firstHalf t) = γ t := by
  have h1 : ((firstHalf t : I) : ℝ) ≤ 1 / 2 := by
    change (t : ℝ) / 2 ≤ 1 / 2; have := t.2.2; linarith
  rw [Path.trans_apply, dif_pos h1]
  congr 1
  exact Subtype.ext (by change 2 * ((t : ℝ) / 2) = t; ring)

lemma trans_secondHalf {x y z : C} (γ : Path x y) (δ : Path y z) (t : I) :
    (γ.trans δ) (secondHalf t) = δ t := by
  rw [Path.trans_apply]
  split_ifs with h
  · have h1 : (1 + (t : ℝ)) / 2 ≤ 1 / 2 := h
    have h2 : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
    have h3 : t = 0 := Subtype.ext h2
    subst h3
    rw [δ.source]
    convert γ.target using 2
    exact Subtype.ext (by change 2 * ((1 + (0 : ℝ)) / 2) = 1; ring)
  · congr 1
    exact Subtype.ext (by change 2 * ((1 + (t : ℝ)) / 2) - 1 = t; ring)

/-- **The periods along commuting loops are proportional**: `α(γ) β(δ) = α(δ) β(γ)`, if `α ∧ β` is
exact. -/
theorem periods_proportional (hA : P1utCo A) (hB : P1utCo B) (hP : IteratedPrim A B P) {y : C}
    (γ δ : Path y y) (h : (γ.trans δ).Homotopic (δ.trans γ)) {aγ bγ aδ bδ : I → ℝ}
    (h1 : P1utLift A γ aγ) (h2 : P1utLift B γ bγ) (h3 : P1utLift A δ aδ) (h4 : P1utLift B δ bδ) :
    (aγ 1 - aγ 0) * (bδ 1 - bδ 0) = (aδ 1 - aδ 0) * (bγ 1 - bγ 0) := by
  obtain ⟨H⟩ := h
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hH : Continuous (H : I × I → C) := H.continuous
  obtain ⟨a, ha'⟩ := exists_primitive_of_simplyConnected (cocycle_comp_continuous hA hH)
  have ha : P1utLift A (H : I × I → C) a := ha'
  obtain ⟨k, hk⟩ := exists_primitive_of_simplyConnected (twistedPrim_cocycle hB hP hH ha)
  -- the four inclusions
  let i₁ : I → I × I := fun t => (0, firstHalf t)
  let i₂ : I → I × I := fun t => (0, secondHalf t)
  let i₃ : I → I × I := fun t => (1, firstHalf t)
  let i₄ : I → I × I := fun t => (1, secondHalf t)
  have c₁ : Continuous i₁ := continuous_const.prodMk continuous_firstHalf
  have c₂ : Continuous i₂ := continuous_const.prodMk continuous_secondHalf
  have c₃ : Continuous i₃ := continuous_const.prodMk continuous_firstHalf
  have c₄ : Continuous i₄ := continuous_const.prodMk continuous_secondHalf
  have e₁ : (H : I × I → C) ∘ i₁ = γ := funext fun t => (H.apply_zero _).trans (trans_firstHalf γ δ t)
  have e₂ : (H : I × I → C) ∘ i₂ = δ := funext fun t => (H.apply_zero _).trans (trans_secondHalf γ δ t)
  have e₃ : (H : I × I → C) ∘ i₃ = δ := funext fun t => (H.apply_one _).trans (trans_firstHalf δ γ t)
  have e₄ : (H : I × I → C) ∘ i₄ = γ := funext fun t => (H.apply_one _).trans (trans_secondHalf δ γ t)
  have a₁ := primitive_comp_continuous ha c₁
  have a₂ := primitive_comp_continuous ha c₂
  have a₃ := primitive_comp_continuous ha c₃
  have a₄ := primitive_comp_continuous ha c₄
  have k₁ := twistedPrim_lift_comp hk c₁
  have k₂ := twistedPrim_lift_comp hk c₂
  have k₃ := twistedPrim_lift_comp hk c₃
  have k₄ := twistedPrim_lift_comp hk c₄
  rw [e₁] at a₁ k₁
  rw [e₂] at a₂ k₂
  rw [e₃] at a₃ k₃
  rw [e₄] at a₄ k₄
  have s₁ := twistedPrim_shift a₁ a₄ h2 k₁ k₄ 1 0
  have s₂ := twistedPrim_shift a₂ a₃ h4 k₂ k₃ 1 0
  have p₁ := a₁.sub_const h1 1 0
  have p₃ := a₃.sub_const h3 1 0
  -- the sides on which the homotopy is constant
  have hconst : ∀ t : I, (∀ s, H (s, t) = y) → a (1, t) = a (0, t) ∧ k (1, t) = k (0, t) := fun t ht => by
    let i : I → I × I := fun s => (s, t)
    have ci : Continuous i := continuous_id.prodMk continuous_const
    have ei : (H : I × I → C) ∘ i = fun _ => y := funext ht
    have l₁ := primitive_comp_continuous ha ci
    have l₂ := twistedPrim_lift_comp hk ci
    rw [ei] at l₁ l₂
    have l₁' : P1utLift A (fun _ : I => y) fun _ => 0 := fun _ => Eventually.of_forall fun _ => rfl
    have l₂' : P1utLift (twistedPrim A B P (fun _ : I => y) (a ∘ i)) id fun _ => 0 := fun _ =>
      Eventually.of_forall fun _ => rfl
    have q₁ := l₁.sub_const l₁' 1 0
    have q₂ := l₂.sub_const l₂' 1 0
    simp only [comp_apply, i] at q₁ q₂
    constructor <;> linarith
  obtain ⟨u₁, u₂⟩ := hconst 0 fun s => H.source s
  obtain ⟨v₁, v₂⟩ := hconst 1 fun s => H.target s
  have f0 : firstHalf 0 = 0 := Subtype.ext (by change (0 : ℝ) / 2 = 0; ring)
  have f1 : firstHalf 1 = secondHalf 0 := Subtype.ext (by change (1 : ℝ) / 2 = (1 + 0) / 2; ring)
  have f2 : secondHalf 1 = 1 := Subtype.ext (by change (1 + (1 : ℝ)) / 2 = 1; ring)
  simp only [comp_apply, i₁, i₂, i₃, i₄, f0, f1, f2] at s₁ s₂ p₁ p₃
  rw [u₁, u₂] at s₂
  rw [u₁] at p₃
  rw [v₂] at s₁
  rw [← p₁, ← p₃]
  linear_combination s₁ + s₂

/-- The same statement for the period homomorphisms of an abelian fundamental group. -/
theorem periodMap_proportional (hA : P1utCo A) (hB : P1utCo B) (hP : IteratedPrim A B P) {y : C}
    (hab : ∀ p q : FundamentalGroup C y, p * q = q * p) (p q : FundamentalGroup C y) :
    (p1utPer hA y p).toAdd * (p1utPer hB y q).toAdd =
      (p1utPer hA y q).toAdd * (p1utPer hB y p).toAdd := by
  obtain ⟨γ, rfl⟩ : ∃ γ : Path y y, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = p :=
    Quotient.exists_rep (FundamentalGroup.toPath p)
  obtain ⟨δ, rfl⟩ : ∃ δ : Path y y, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = q :=
    Quotient.exists_rep (FundamentalGroup.toPath q)
  have h : (γ.trans δ).Homotopic (δ.trans γ) := Path.Homotopic.Quotient.exact
    (congrArg FundamentalGroup.toPath (hab (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
  obtain ⟨a, h1, -, -⟩ := p1ut_exists_lift hA γ 0
  obtain ⟨b, h2, -, -⟩ := p1ut_exists_lift hB γ 0
  obtain ⟨a', h3, -, -⟩ := p1ut_exists_lift hA δ 0
  obtain ⟨b', h4, -, -⟩ := p1ut_exists_lift hB δ 0
  rw [p1ut_per_eq hA γ h1, p1ut_per_eq hB γ h2, p1ut_per_eq hA δ h3, p1ut_per_eq hB δ h4]
  exact periods_proportional hA hB hP γ δ h h1 h2 h3 h4

end Loops

/-! ## 3. Iterated primitives on a surface -/

variable {m : ℕ} {X : NodalSurface m}

lemma SmoothCocycle.eventually_smooth {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) (p : X.S) :
    ∀ᶠ z in 𝓝 p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (F p) z := by
  filter_upwards [hF.1 p] with z hz
  refine ((hF.2 z).add (contMDiffAt_const (c := F p z - F z z))).congr_of_eventuallyEq ?_
  filter_upwards [hz] with w hw
  change F p w = F z w + (F p z - F z z)
  linarith

/-- **If `α ∧ β = dλ`, then the local primitives of `a β - λ` exist.** -/
theorem exists_iteratedPrim {A B : X.S → X.S → ℝ} (hA : SmoothCocycle A) (hB : SmoothCocycle B)
    {lam : X.S → E2 →L[ℝ] ℝ} (hl : IsPrimitive lam fun z => wedge (formOf A z) (formOf B z)) :
    ∃ P, IteratedPrim A B P := by
  have hl' := isPrimitive_iff.1 (hl.smul (-1))
  have h1 : ∀ p, ∀ᶠ z in 𝓝 p, PrimAt (fun z => A p z • formOf B z + (-1 : ℝ) • lam z)
      (fun _ => 0) z := fun p => by
    filter_upwards [hA.eventually_smooth p, formOf_eventuallyEq hA.1 p] with z h1 h2
    refine (((hB.primAt z).smul_fun h1).add (hl' z)).congr (EventuallyEq.refl _ _) ?_
    change 0 = wedge (differential (A p) z) (formOf B z) + A p z • (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ) +
      (-1 : ℝ) • wedge (formOf A z) (formOf B z)
    rw [h2, smul_zero, add_zero, neg_one_smul, add_neg_cancel]
  choose P hP using fun p => exists_local_potential (h1 p)
  refine ⟨P, fun p => ?_⟩
  filter_upwards [eventually_eventually_nhds.2 (hP p), hA.1 p] with q h2 h3
  refine eventually_const_of_differential
    (f := fun w => P p w - P q w - (A p q - A q q) * B q w) ?_
  filter_upwards [h2, hP q, hB.eventually_smooth q, h3, formOf_eventuallyEq hB.1 q]
    with w h4 h5 h6 h7 h8
  have m1 := (h4.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have m2 := (h5.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have m3 := (h6.mdifferentiableAt (by simp)).hasMFDerivAt
  have m4 := (m1.sub m2).sub (m3.const_smul (A p q - A q q))
  refine ⟨m4.mdifferentiableAt, m4.mfderiv.trans ?_⟩
  change differential (P p) w - differential (P q) w - (A p q - A q q) • differential (B q) w = 0
  rw [h4.2, h5.2, ← h8]
  have h9 : A p w = A q w + (A p q - A q q) := by linarith
  rw [h9, add_smul]; abel

/-- The restriction of iterated primitives to a subspace. -/
lemma IteratedPrim.restrict {A B P : X.S → X.S → ℝ} (h : IteratedPrim A B P) (s : Set X.S) :
    IteratedPrim (fun a b : s => A a b) (fun a b : s => B a b) fun a b : s => P a b := fun p => by
  filter_upwards [continuous_subtype_val.continuousAt.eventually (h p.1)] with q hq
  exact continuous_subtype_val.continuousAt.eventually hq

/-- The product of two closed forms over a component, one of which vanishes off the component, is
exact if its integral is zero. -/
theorem exists_iteratedPrim_of_cutPairing {x : X.S} (F G : smoothCocycles X)
    (h : cutPairing (isClopen_component (X := X) x) F G = 0) :
    ∃ P, IteratedPrim (fun a b : connectedComponent x => F.1.1 a b)
      (fun a b : connectedComponent x => G.1.1 a b) P := by
  set hW := isClopen_component (X := X) x
  obtain ⟨h1, h2⟩ := F.2.cut hW
  set F' : X.S → X.S → ℝ := fun p z => (connectedComponent x).indicator (fun _ => (1 : ℝ)) p * F.1.1 p z
  have h2' : formOf F' = fun z => (connectedComponent x).indicator (fun _ => (1 : ℝ)) z •
    formOf F.1.1 z := funext h2
  obtain ⟨lam, hl⟩ := exact_of_integral₂_eq_zero
    (wedgeForm (formOf F') (formOf G.1.1) h1.oneSmoothAt G.2.oneSmoothAt) fun c hc => by
      have h3 : mulForm c (contMDiff_of_locallyConstant hc)
          (wedgeForm (formOf F') (formOf G.1.1) h1.oneSmoothAt G.2.oneSmoothAt) =
          c x • wedgeForm (formOf F') (formOf G.1.1) h1.oneSmoothAt G.2.oneSmoothAt :=
        Subtype.ext (funext fun z => by
          change c z • wedge (formOf F' z) (formOf G.1.1 z) =
            c x • wedge (formOf F' z) (formOf G.1.1 z)
          by_cases hz : z ∈ connectedComponent x
          · rw [hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hz
              mem_connectedComponent]
          · have h4 : wedge (formOf F' z) (formOf G.1.1 z) = 0 := by
              rw [h2 z, indicator_of_notMem hz]; ext v w; simp
            rw [h4, smul_zero, smul_zero])
      rw [h3, map_smul]
      have h4 : integral₂ (wedgeForm (formOf F') (formOf G.1.1) h1.oneSmoothAt G.2.oneSmoothAt) = 0 := by
        rw [cutPairing_apply, ← h2'] at h
        exact h
      rw [h4, smul_zero]
  obtain ⟨P, hP⟩ := exists_iteratedPrim h1 G.2 hl
  refine ⟨fun a b => P a b, ?_⟩
  have h5 := hP.restrict (connectedComponent x)
  have h6 : (fun a b : connectedComponent x => F' a b) =
      fun a b : connectedComponent x => F.1.1 a b := by
    funext a b
    simp only [F', indicator_of_mem a.2, one_mul]
  rwa [h6] at h5

/-! ## 4. The genus -/

/-- **A component with abelian fundamental group has genus at most one.** -/
theorem genusOf_le_one_of_commute (x : X.S)
    (hab : ∀ a b : FundamentalGroup (connectedComponent x) (compBase X x), a * b = b * a) :
    NodalSurface.genusOf (connectedComponent x) (compBase X x) ≤ 1 := by
  by_contra hg
  have h2 := two_mul_genusOf (X := X) x
  have h3 : 3 ≤ finrank ℝ (PeriodSpace (connectedComponent x) (compBase X x)) := by omega
  let π := (componentPeriods X x).comp (smoothCocycles X).subtype
  have hπ : Surjective π := smooth_componentPeriods_surjective x
  let bs := finBasis ℝ (PeriodSpace (connectedComponent x) (compBase X x))
  let v : Fin 3 → PeriodSpace (connectedComponent x) (compBase X x) := fun i => bs (Fin.castLE h3 i)
  have hv : LinearIndependent ℝ v := bs.linearIndependent.comp _ (Fin.castLE_injective h3)
  choose F hF using fun i => hπ (v i)
  -- the periods of two forms with integral zero of the product are proportional
  have key : ∀ G : smoothCocycles X, cutPairing (isClopen_component (X := X) x) (F 0) G = 0 →
      ∃ c : ℝ, π G = c • v 0 := by
    intro G hG
    obtain ⟨P, hP⟩ := exists_iteratedPrim_of_cutPairing (F 0) G hG
    have h4 : ∀ p q, π (F 0) (Additive.ofMul (Abelianization.of p)) *
        π G (Additive.ofMul (Abelianization.of q)) =
        π (F 0) (Additive.ofMul (Abelianization.of q)) *
          π G (Additive.ofMul (Abelianization.of p)) := fun p q =>
      periodMap_proportional (restrictComponent X x (F 0).1).2 (restrictComponent X x G.1).2 hP hab p q
    rw [hF] at h4
    have h5 : ∃ p, v 0 (Additive.ofMul (Abelianization.of p)) ≠ 0 := by
      by_contra H
      push Not at H
      refine hv.ne_zero 0 ?_
      ext p
      exact H p
    obtain ⟨p, hp⟩ := h5
    refine ⟨π G (Additive.ofMul (Abelianization.of p)) / v 0 (Additive.ofMul (Abelianization.of p)), ?_⟩
    ext q
    change π G (Additive.ofMul (Abelianization.of q)) = _ * v 0 (Additive.ofMul (Abelianization.of q))
    have h6 := h4 p q
    field_simp
    linarith
  set f₁ := cutPairing (isClopen_component (X := X) x) (F 0) (F 1) with hf₁
  set f₂ := cutPairing (isClopen_component (X := X) x) (F 0) (F 2) with hf₂
  have hli := Fintype.linearIndependent_iff.1 hv
  by_cases h0 : f₁ = 0
  · obtain ⟨c, hc⟩ := key (F 1) h0
    rw [hF] at hc
    have := hli ![-c, 1, 0] (by simp [Fin.sum_univ_three, hc]) 1
    simp at this
  · obtain ⟨c, hc⟩ := key (f₁ • F 2 - f₂ • F 1) (by
      rw [map_sub, map_smul, map_smul, ← hf₁, ← hf₂, smul_eq_mul, smul_eq_mul]; ring)
    rw [map_sub, map_smul, map_smul, hF, hF] at hc
    have := hli ![-c, -f₂, f₁] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [neg_smul, ← hc, neg_smul]; abel) 2
    exact h0 (by simpa using this)

end GWMemoir.General
