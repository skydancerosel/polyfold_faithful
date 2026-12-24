import GWMemoir.General.LiftedCocycle
import GWMemoir.G2C4

/-!
# The strong bundle `W → Z` from the lifted families (Proposition 3.39)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 94–98, Proposition 3.39
and Theorem 1.10; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §17.7.

* `exists_mbLocIso_of_fibreMaps`: over a local sc-diffeomorphism of the bases, sc-smooth families of
  fibre maps in both directions, inverse to each other on the fibres, define a local strong bundle
  isomorphism.
* `LiftedChart.Represents`: a map `T` of the spaces `F` represents the transition `(q, Φ, q')` if
  `ξ' = T(q) ξ` is the solution of `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`, `ρ_{a'} ξ' = ξ'`.
* **`LiftedChart.SmoothOnFibres`**: the solution `ξ'(q, ξ)` along a germ `q ↦ (q, Φ_q, f(q))` of
  transitions is given by an sc-smooth family of operators, on the levels `(n, n)` and `(n, n + 1)`.
* **`liftedLocalData`**, **`lifted_proposition_3_39`**: for transition data (Theorem 3.13) with this
  property the lifted families define a strong bundle over the polyfold construction of the good
  uniformizing families, and the transitions between them are strong bundle maps;
  **`lifted_theorem_1_10`**: the strong polyfold bundle structure of `W → Z`.
* `exists_countable_liftedCharts`: countably many lifted families meet every class if the topology of
  `Z` is second countable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Local strong bundle isomorphisms from fibre maps -/

section Abstract

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V}
  (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O) (DB : P1BgBase O Φ)
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
  (hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O') (o₀' : O') {Φ' : P1FibFam V'}
  (DB' : P1BgBase O' Φ')

/-- **Local strong bundle isomorphisms from fibre maps in both directions**: over an sc-diffeomorphism
`τ : U → τ(U)` with the inverse `σ`, sc-smooth families `A`, `B` of fibre maps which preserve the
fibres and are inverse to each other on them define a local strong bundle isomorphism. -/
theorem exists_mbLocIso_of_fibreMaps {τ : ULift.{1} O → ULift.{1} O'}
    {σ : ULift.{1} O' → ULift.{1} O} {U : Set (ULift.{1} O)}
    (hτ : (saUPolyR hO o₀).IsScDiffeoOn (saUPolyR hO' o₀') τ σ U (τ '' U))
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hUG : ∀ x ∈ U, x.down.1 ∈ G)
    {G' : Set ((parDom V' W') 0)} (hG' : IsOpen G') (hUG' : ∀ x ∈ U, (τ x).down.1 ∈ G')
    {A : (parDom V W) 0 → Φ.X 0 →L[ℝ] Φ'.X 0} (hA : P1BvFib G A)
    {B : (parDom V' W') 0 → Φ'.X 0 →L[ℝ] Φ.X 0} (hB : P1BvFib G' B)
    (h1 : ∀ x ∈ U, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → Φ'.P (τ x).down.1.1 0 (A x.down.1 ζ) = A x.down.1 ζ)
    (h2 : ∀ x ∈ U, ∀ ζ, Φ'.P (τ x).down.1.1 0 ζ = ζ →
      Φ.P x.down.1.1 0 (B (τ x).down.1 ζ) = B (τ x).down.1 ζ)
    (hBA : ∀ x ∈ U, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → B (τ x).down.1 (A x.down.1 ζ) = ζ)
    (hAB : ∀ x ∈ U, ∀ ζ, Φ'.P (τ x).down.1.1 0 ζ = ζ → A x.down.1 (B (τ x).down.1 ζ) = ζ) :
    ∃ M : P1bgY (O := O) Φ → P1bgY (O := O') Φ',
      MBLocIso (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') τ M U (τ '' U) ∧
      ∀ k, p1bgP Φ k ∈ U → ((M k).down : (parDom V' W') 0 × Φ'.X 0) =
        ((τ (p1bgP Φ k)).down.1, A k.down.1.1 k.down.1.2) := by
  classical
  have hστ : ∀ y ∈ U, σ (τ y) = y := fun y hy => hτ.left_inv y hy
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
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hB.ex
  have hfib : P1BtFibPart (p1bgBundle hO o₀ DB) (p1bgBundle hO' o₀' DB') M U (τ '' U) :=
    p1bt6_fibPart hO o₀ DB hO' o₀' DB' hτ hG hUG hG'
      (by rintro _ ⟨y, hy, rfl⟩; exact hUG' y hy) (A := fun p => A p.1 p.2) hA.sm hA₁ hAA
      (B := fun p => B p.1 p.2) hB.sm hB₁ hBB hBA
      (by
        rintro _ ⟨y, hy, rfl⟩ w hw
        change A (σ (τ y)).down.1 (B (τ y).down.1 w) = w
        rw [hστ y hy]; exact hAB y hy w hw) hM hN
  exact ⟨M, ⟨fun k hk => ULift.ext _ _ (Subtype.ext (congrArg Prod.fst (hM k hk))), ⟨σ, hτ⟩,
    hfib.1, hfib.2⟩, hM⟩

end Abstract

/-! ## 2. The transitions of the lifted families as strong bundle maps -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

open GoodData GoodData.UniformizingDomain

namespace LiftedChart

variable {A A' : LiftedChart om m δ J}

/-- **The family `T` of maps `F → F'` represents the transition `b = (q, Φ, q')`** on the fibres: for
`ξ` with `ρ_a ξ = ξ` the element `ξ' = T(q) ξ` satisfies `ρ_{a'} ξ' = ξ'` and
`Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`. -/
def Represents (T : A.D.ParSp 0 → A.D.Fu J 0 →L[ℝ] A'.D.Fu J 0) (b : A.unif.Trans A'.unif) : Prop :=
  ∀ w ∈ hatFibre J (par (show A.V.Space from b.src)) 0,
    T (show A.V.Space from b.src).down.1 w ∈ hatFibre J (par (show A'.V.Space from b.tgt)) 0 ∧
      (transIso b).φ.pullbackForm (liftForm A'.hT (par (show A'.V.Space from b.tgt))
        (T (show A.V.Space from b.src).down.1 w)) =
          liftForm A.hT (par (show A.V.Space from b.src)) w

/-- **The solution `ξ'(q, ξ)` is sc-smooth** (Proposition 3.39, p. 96): along the germ
`q ↦ F(q) = (q, Φ_q, f(q))` of transitions through `h` the maps `ξ ↦ ξ'` are given by a family of
operators `F → F'` which is sc-smooth in `(q, ξ)` on the levels `(n, n)` and `(n, n + 1)`. -/
def SmoothOnFibres (h : A.unif.Trans A'.unif) (F : A.V.Space → A.unif.Trans A'.unif) : Prop :=
  ∃ (N : Set (A.D.ParSp 0)) (T : A.D.ParSp 0 → A.D.Fu J 0 →L[ℝ] A'.D.Fu J 0), IsOpen N ∧
    (show A.V.Space from h.src).down.1 ∈ N ∧ P1BvFib (X := A.D.Fu J) (Y := A'.D.Fu J) N T ∧
      ∀ q : A.V.Space, q.down.1 ∈ N → (F q).src = q → Represents T (F q)

/-- A family which represents `b` is the transition on the fibres. -/
theorem Represents.eq_trans {T : A.D.ParSp 0 → A.D.Fu J 0 →L[ℝ] A'.D.Fu J 0}
    {b : A.unif.Trans A'.unif} (hT : Represents T b) (w : A.data.rep.L b.src) :
    T (show A.V.Space from b.src).down.1 w.1.down = (trans b w).1.down := by
  obtain ⟨h1, h2⟩ := hT w.1.down (A.fibreEquiv b.src w).2
  exact eq_fibreMap A.hT A'.hT A.short A'.short (transIso b) h1 h2

end LiftedChart

open LiftedChart

section Main

variable (TD : (goodUniformizers om m δ).TransitionData)
  (hB : (goodUniformizers om m δ).HasClassUniformizers)
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)

/-- The chart as a member of the uniformizer construction. -/
def liftedUnif (i : κ) : (goodUniformizers om m δ).Unif :=
  ⟨(A i).unif, _, (A i).unif_mem (centrePt (A i).V)⟩

/-- **The transitions of the lifted families are sc-smooth** on the fibres along the maps of the
transition data. -/
def LiftedTransitionsSmooth : Prop :=
  ∀ (i j : κ) (h : (A i).unif.Trans (A j).unif),
    SmoothOnFibres h (TD.map (liftedUnif A i) (liftedUnif A j) h)

variable {TD hB}

/-- The GCT of the stable maps: the category with the natural topology of `Z`. -/
abbrev liftedGCT : GCT.{1} := (basicOf (goodUniformizers om m δ) TD).toGCTOfMetrizable hB hm

/-- The polyfold construction of the good uniformizing families. -/
abbrev liftedConstruction : (liftedGCT hm).PolyfoldConstruction :=
  BasicConstruction.toPolyfoldConstruction hm

/-- The chart as a local uniformizer. -/
abbrev liftedLU (i : κ) : (liftedGCT hm).LocalUniformizer :=
  BasicConstruction.toLocalUniformizer hm ((A i).unif_mem (centrePt (A i).V))

theorem liftedLU_mem (i : κ) : ∃ a, liftedLU hm A i ∈ (liftedConstruction hm).F a :=
  ⟨_, (A i).unif_mem (centrePt (A i).V)⟩

/-- The bundle data over the local uniformizers. -/
abbrev liftedData (i : κ) : GwIsoBunData (liftedLU hm A i).toUniformizer (A i).F := (A i).data

/-- The cocycle over the local uniformizers. -/
abbrev liftedT : G2cCocycle (Φ := fun i => (liftedLU hm A i).toUniformizer) (liftedData hm A) :=
  liftedCocycle A

/-- **The local strong bundle isomorphisms** along the maps of the transition data. -/
theorem liftedLocalData (hs : LiftedTransitionsSmooth TD A) (i j : κ)
    (a : (liftedConstruction hm).Tr (mbU (liftedConstruction hm) (liftedLU_mem hm A) i)
      (mbU (liftedConstruction hm) (liftedLU_mem hm A) j)) :
    G2cLocalData (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A) i j a := by
  let h : (A i).unif.Trans (A j).unif := a
  let F := TD.map (liftedUnif A i) (liftedUnif A j) h
  let F' := TD.map (liftedUnif A j) (liftedUnif A i) h.inv
  let dom := TD.dom (liftedUnif A i) (liftedUnif A j) h
  let dom' := TD.dom (liftedUnif A j) (liftedUnif A i) h.inv
  obtain ⟨N, T, hN, hhN, hT, hrep⟩ := hs i j h
  obtain ⟨N', T', hN', hhN', hT', hrep'⟩ := hs j i h.inv
  let τ : (A i).V.Space → (A j).V.Space := fun q => (F q).tgt
  have hdo : IsOpen dom := TD.isOpen_dom (liftedUnif A i) (liftedUnif A j) h
  have hdo' : IsOpen dom' := TD.isOpen_dom (liftedUnif A j) (liftedUnif A i) h.inv
  have hsrc : ∀ q ∈ dom, (F q).src = q := TD.src_map (liftedUnif A i) (liftedUnif A j) h
  have hFh : F h.src = h := TD.map_src (liftedUnif A i) (liftedUnif A j) h
  have hcd : Continuous fun y : (A i).V.Space => (y.down : (A i).D.ParSp 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hcd' : Continuous fun y : (A j).V.Space => (y.down : (A j).D.ParSp 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  let U : Set (A i).V.Space := (dom ∩ τ ⁻¹' (dom' ∩ {y | y.down.1 ∈ N'})) ∩ {y | y.down.1 ∈ N}
  have hUo : IsOpen U := ((TD.continuousOn_fmap (liftedUnif A i) (liftedUnif A j) h).isOpen_inter_preimage hdo
    (hdo'.inter (hN'.preimage hcd'))).inter (hN.preimage hcd)
  have hUd : U ⊆ dom := fun q hq => hq.1.1
  have hhU : h.src ∈ U := by
    refine ⟨⟨TD.mem_dom (liftedUnif A i) (liftedUnif A j) h, ?_⟩, hhN⟩
    change (F h.src).tgt ∈ dom' ∩ {y : (A j).V.Space | y.down.1 ∈ N'}
    rw [hFh]
    exact ⟨TD.mem_dom (liftedUnif A j) (liftedUnif A i) h.inv, hhN'⟩
  obtain ⟨σ, hr⟩ := TD.isScDiffeoOn_fmap_restrict (liftedUnif A i) (liftedUnif A j) h hUo hUd
  have hR : ∀ q ∈ U, Represents T (F q) := fun q hq => hrep q hq.2 (hsrc q (hUd hq))
  have hinv : ∀ q ∈ U, F' (τ q) = (F q).inv := fun q hq => TD.inversion (liftedUnif A i) (liftedUnif A j) h q (hUd hq) hq.1.2.1
  have hR' : ∀ q ∈ U, Represents T' (F q).inv := fun q hq => by
    rw [← hinv q hq]
    exact hrep' (τ q) hq.1.2.2 (congrArg GroupoidStr.TransitionSet.src (hinv q hq))
  -- the fibre maps at one transition
  have key : ∀ (b : (A i).unif.Trans (A j).unif) (q : (A i).V.Space) (_ : b.src = q)
      (_ : Represents T b) (_ : Represents T' b.inv),
      (∀ w ∈ hatFibre J (par q) 0, T q.down.1 w ∈
          hatFibre J (par (show (A j).V.Space from b.tgt)) 0 ∧
        T' (show (A j).V.Space from b.tgt).down.1 (T q.down.1 w) = w) ∧
      ∀ w ∈ hatFibre J (par (show (A j).V.Space from b.tgt)) 0,
        T' (show (A j).V.Space from b.tgt).down.1 w ∈ hatFibre J (par q) 0 ∧
        T q.down.1 (T' (show (A j).V.Space from b.tgt).down.1 w) = w := by
    rintro b _ rfl hb hb'
    refine ⟨fun w hw => ⟨(hb w hw).1, ?_⟩, fun w hw => ⟨(hb' w hw).1, ?_⟩⟩
    · let v := ((A i).fibreEquiv b.src).symm ⟨w, hw⟩
      have e1 : T (show (A i).V.Space from b.src).down.1 w = (trans b v).1.down := hb.eq_trans v
      have e2 := hb'.eq_trans (trans b v)
      have e3 := congrArg (fun x => x.1.down) ((liftedCocycle A).T_inv_T b v)
      rw [e1]
      exact e2.trans e3
    · let v := ((A j).fibreEquiv b.tgt).symm ⟨w, hw⟩
      have e1 : T' (show (A j).V.Space from b.tgt).down.1 w = (trans b.inv v).1.down :=
        hb'.eq_trans v
      have e2 := hb.eq_trans (trans b.inv v)
      have e3 := congrArg (fun x => x.1.down) ((liftedCocycle A).T_T_inv b v)
      rw [e1]
      exact e2.trans e3
  have key' : ∀ q ∈ U, _ := fun q hq => key (F q) q (hsrc q (hUd hq)) (hR q hq) (hR' q hq)
  obtain ⟨Θ, hl, hΘ⟩ := exists_mbLocIso_of_fibreMaps (A i).V.isScRetract ⟨0, (A i).V.zero_mem_dom⟩
    ((A i).V.bundleBase J) (A j).V.isScRetract ⟨0, (A j).V.zero_mem_dom⟩ ((A j).V.bundleBase J)
    (τ := τ) (σ := σ) (U := U) hr hN (fun q hq => hq.2) hN' (fun q hq => hq.1.2.2) hT hT'
    (fun q hq w hw => (formFam_apply_iff (τ q) _).2
      ((key' q hq).1 w ((formFam_apply_iff q w).1 hw)).1)
    (fun q hq w hw => (formFam_apply_iff q _).2
      ((key' q hq).2 w ((formFam_apply_iff (τ q) w).1 hw)).1)
    (fun q hq w hw => ((key' q hq).1 w ((formFam_apply_iff q w).1 hw)).2)
    (fun q hq w hw => ((key' q hq).2 w ((formFam_apply_iff (τ q) w).1 hw)).2)
  have hNo := TD.isOpen_image_map (liftedUnif A i) (liftedUnif A j) h hUo hUd
  have hNo' : IsOpen (X := (liftedConstruction hm).Tr
      (mbU (liftedConstruction hm) (liftedLU_mem hm A) i)
        (mbU (liftedConstruction hm) (liftedLU_mem hm A) j)) (F '' U) :=
    ((basicOf (goodUniformizers om m δ) TD).isOpen_M_iff (F := TD) rfl).2 hNo
  refine ⟨F '' U, U, τ '' U, τ, Θ, hNo', ⟨h.src, hhU, hFh⟩, hl, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have key2 : ∀ b : (A i).unif.Trans (A j).unif, b.src = q → b = F q → b.src ∈ U ∧ b.tgt = τ b.src ∧
      ∀ (k : (A i).data.K) (hk : (A i).data.p k = b.src),
        Θ k = (A j).data.lift b.tgt ((liftedCocycle A).T i j b ((A i).data.fiber _ ⟨k, hk⟩)) := by
    rintro b rfl hb
    refine ⟨hq, congrArg GroupoidStr.TransitionSet.tgt hb, fun k hk => ?_⟩
    have hkU : p1bgP ((A i).V.formFam J) k ∈ U := by
      have : (A i).data.p k ∈ U := by rw [hk]; exact hq
      exact this
    have e := hΘ k hkU
    refine g2c_eq_lift (T := liftedCocycle A) hk ?_ ?_
    · refine (hl.covers k hkU).trans ?_
      change τ ((A i).data.p k) = b.tgt
      rw [hk]; exact (congrArg GroupoidStr.TransitionSet.tgt hb).symm
    · refine ULift.ext _ _ ?_
      have hb1 : Represents T b := by rw [hb]; exact hR _ hq
      refine Eq.trans ?_ (hb1.eq_trans ((A i).data.fiber b.src ⟨k, hk⟩))
      refine (congrArg Prod.snd e).trans ?_
      have e1 : k.down.1.1 = (show (A i).V.Space from b.src).down.1 :=
        congrArg (fun y : (A i).V.Space => y.down.1) hk
      change T k.down.1.1 k.down.1.2 = T (show (A i).V.Space from b.src).down.1 k.down.1.2
      rw [e1]
  exact key2 (F q) (hsrc q (hUd hq)) rfl

/-! ## 3. Proposition 3.39 -/

variable (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
  Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))

include hcov in
/-- The charts meet every isomorphism class. -/
theorem lifted_cov : G1ycCov fun i => (liftedLU hm A i).toUniformizer := fun a => by
  obtain ⟨i, x, hx⟩ := hcov a.1
  exact ⟨i, x, (namedCategory_isomorphic_iff le_rfl a _).2 hx⟩

/-- The transitions of the lifted families are strong bundle maps and local strong bundle
isomorphisms. -/
theorem lifted_trans (hs : LiftedTransitionsSmooth TD A) :
    G2cTrans (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A) :=
  g2c_trans_of_local fun i j a => liftedLocalData hm A hs i j a

/-- **The bundle `W → Z` over the category of stable maps**: the vector bundle whose fibre over `α_q`
is the fibre of `K̂` over `q`; the topology of its orbit space is the finest one for which the maps
`K̂ → W` are continuous (p. 97). -/
abbrev liftedBundle (hs : LiftedTransitionsSmooth TD A) : (liftedGCT hm).VectorBundle :=
  g2cV (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs)

/-- **The strong bundle uniformizers** `G ⋉ K̂ → W` of the lifted families. -/
abbrev liftedBundleUniformizers (hs : LiftedTransitionsSmooth TD A) :
    (liftedBundle hm A hcov hs).StrongBundleUniformizerConstruction (liftedConstruction hm) :=
  g2cFb (lifted_cov hm A hcov) (liftedT hm A) (liftedConstruction hm) (liftedLU_mem hm A)
    (lifted_trans hm A hs)

/-- **Proposition 3.39** for the lifted families: on every transition set the transition between two
strong bundle uniformizers is a strong bundle map and a local strong bundle isomorphism.  The
hypotheses are: transition data for the good uniformizing families (Theorem 3.13), of which every
class meets one (Proposition 3.10), a metrizable natural topology of `Z` (Theorem 3.22 and the second
countability), a family of lifted families which meets every class, and the sc-smoothness of the
solutions `ξ'(q, ξ)`. -/
theorem lifted_proposition_3_39 (hs : LiftedTransitionsSmooth TD A) :
    Proposition_3_39 (liftedBundleUniformizers hm A hcov hs) :=
  g2c_proposition_3_39 _ _ _ _ (lifted_trans hm A hs)

/-- The topology of `W` is metrizable. -/
theorem lifted_metrizable (hs : LiftedTransitionsSmooth TD A) :
    @MetrizableSpace _ (g2cTopE (lifted_cov hm A hcov) (liftedT hm A)) :=
  g2c_metrizableE _ _ _ _ (lifted_trans hm A hs)

/-- **Theorem 1.10**: if the polyfold construction is effective and satisfies the condition of Zhou,
`W → Z` carries a strong polyfold bundle structure over the polyfold structure of `Z`, which does not
depend on the covering family of strong bundle uniformizers. -/
theorem lifted_theorem_1_10 (hs : LiftedTransitionsSmooth TD A)
    (hZ : (liftedConstruction hm).IsZhou) (hE : (liftedConstruction hm).IsEffective) :
    ∃ P : StrongPolyfoldBundle (liftedBundle hm A hcov hs).proj.orbitMap,
      P.polyfold = (liftedConstruction hm).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
          (lifted_proposition_3_39 hm A hcov hs)).BundleCoveringFamily,
        P = bundleOf hZ hE
          (ofProposition_3_39 (liftedBundleUniformizers hm A hcov hs)
            (lifted_proposition_3_39 hm A hcov hs)) c :=
  g2c_theorem_1_10 _ _ _ _ (lifted_trans hm A hs) hZ hE fun i q => (A i).unif_mem q

include hm in
/-- **Countably many lifted families suffice**: if every stable map is isomorphic to a member of a lifted
family (Proposition 3.10) and the natural topology of `Z` is second countable, countably many of them
meet every isomorphism class. -/
theorem exists_countable_liftedCharts
    (h : ∀ γ : StableMap om m 3 (δ 0), ∃ (B : LiftedChart om m δ J) (x : B.V.Space),
      Nonempty (StableMap.Iso γ (fam B.hT (par x))))
    (hsc : Theorem_1_6_sc (goodUniformizers om m δ) TD hB) :
    ∃ (κ : Type) (_ : Countable κ) (B : κ → LiftedChart om m δ J),
      ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (B i).V.Space),
        Nonempty (StableMap.Iso γ (fam (B i).hT (par x))) := by
  choose B x hx using h
  have hsc' : SecondCountableTopology (liftedGCT hm).toGroupoidStr.OrbitSpace := hsc
  let foot : StableMap om m 3 (δ 0) → Set (liftedGCT hm).toGroupoidStr.OrbitSpace := fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).footprint
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable foot fun γ =>
    (liftedLU hm (fun _ : Unit => B γ) ()).isOpen_footprint
  have : Countable T := hT
  obtain ⟨f, hf⟩ := exists_injective_nat T
  refine ⟨range f, inferInstance, fun n => B n.2.choose.1, fun γ => ?_⟩
  have h1 : (stableMaps om m δ).π (γ, none) ∈ ⋃ γ, foot γ := mem_iUnion.2 ⟨γ,
    (liftedLU hm (fun _ : Unit => B γ) ()).mem_footprint_iff.2 ⟨x γ, ((namedCategory_π_eq_iff le_rfl _ _).2 (hx γ)).symm⟩⟩
  rw [← hTU] at h1
  obtain ⟨γ₀, h2⟩ := mem_iUnion.1 h1
  obtain ⟨hγ₀, h3⟩ := mem_iUnion.1 h2
  obtain ⟨y, hy⟩ := (liftedLU hm (fun _ : Unit => B γ₀) ()).mem_footprint_iff.1 h3
  obtain ⟨g⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 hy
  have key : ∀ t : T, t = ⟨γ₀, hγ₀⟩ → ∃ y : (B t.1).V.Space,
      Nonempty (StableMap.Iso γ (fam (B t.1).hT (par y))) := by
    rintro _ rfl; exact ⟨y, ⟨g.symm⟩⟩
  exact ⟨⟨f ⟨γ₀, hγ₀⟩, _, rfl⟩, key _ (hf (Exists.choose_spec (⟨_, rfl⟩ : ∃ t, f t = f ⟨γ₀, hγ₀⟩)))⟩

end Main

end GWMemoir.General
