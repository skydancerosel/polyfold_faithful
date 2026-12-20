import GWMemoir.P1BunT1

/-!
# The bundle transitions over the chart family `P1GData2` from fibre charts: the base parts from
the chart transitions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12,
p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`, following `GWMemoir.Torus4ZF1`.

The coordinates of `GWMemoir.P1BunT1` are taken in `W = Y × X`:

* at the points isomorphic to an object of `Ψ_sm` (all points of `Ψ_sm`, the points of the
  overlap `p1g2V D i` of a nodal chart) a fibre goes to `Y` (the fibre `F₀` of the smooth chart)
  through a fibre chart `Φ_i(x) : L_i(x) → Y` with inverse `Φ⁻¹_i(x)`: over the overlap of a
  nodal chart with the smooth chart, the pullback of `(0,1)`-forms by the isomorphism of domains
  which gives the chart map;
* at the other points (`p1btZ`: objects isomorphic to no object of `Ψ_sm`) it goes to `X`
  through `T_i(x) : L_i(x) → X` with left inverses `T⁻¹_i(x)`.

A local strong bundle isomorphism (`MBLocIso`) has a base part and a fibre part.  The base part
is given by the chart transitions which are already built: the chart maps of every nodal chart
into the smooth chart on the overlap (`p1g2_chartTo`: `p1nst_scLoc`, `p1tst_localTrans'`,
`p1cst_localTrans_of_inv`) and the local forms off the overlap (the fields `offNN`, `offNC`,
`offTT`, `offTC`, `offCC` of `P1G2TransIn`), all along `τ = p1nstTau`.  What is asked is the fibre
part (`P1BtFibPart`: the total-space map an sc-diffeomorphism on the levels `[0]` and `[1]`).

## Main results

* `P1BtFibPart`, **`p1bt_locIso_of_fibPart`**: a base sc-diffeomorphism on `W`, `f` injective on an
  open `U`, and the fibre part over `U` give an `MBLocIso` over `U ∩ W`;
* `p1bt_tau_injOn`: `p1nstTau` is injective on the overlap (trivial groups);
* `p1btEc`, `p1btRc`: the coordinates in `Y × X`; `p1btNMap`: the bundle map of a fibre chart;
* `P1BtFib` (fibre charts: inverse to each other on the points isomorphic to a smooth object,
  carrying the section to the section of `Ψ_sm`, fibre part of `p1btNMap` along the chart map);
  `P1BtZero` (the coordinates `T` at the other points); `P1BtOffFib` (fibre part of the
  coordinate map along `p1nstTau` off the overlap, for the ordered pairs of `P1BtOff`);
* **`p1bt_hN`**: (N) of `GWMemoir.P1BunT1` from `P1BtFib` and the chart maps `p1g2_chartTo`;
  **`p1bt_off`**: `P1BtOff` from `P1BtOffFib` and the fields `offNN`, …, `offCC` of `In`;
* **`p1bt_coords_fib`**, **`p1bt_trans_fib`**: `P1GBCoords` and `P1GBTrans` from `P1BtFib`,
  `P1BtZero`, `P1BtOffFib`;
* `p1bt_fib_nil`, `p1bt_zero_nil`, `p1bt_offFib_nil`: the hypotheses hold on the family with the
  smooth chart alone, for the data `p1gbNodal_nil` (witnesses), and `p1bt_trans_fib_nil`.

The fibre charts `Φ_i` on the nodal charts are not built here: the bundle data on `N_{s,j}`
(`p1gbNData`) is defined for a general family of projections `P_a` on a space of forms, and the
bundle data on `T_j`, `C_{s,j}` and the Cauchy–Riemann sections on the nodal charts are inputs
(`P1GBNodal`); the fibre part of the pullback of forms along the chart maps is what `P1BtFib.fib`
asks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.GCT Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Base part and fibre part of a local strong bundle isomorphism -/

section Fib

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]

/-- **The fibre part of a local strong bundle isomorphism over `U`** (the fields `zero` and
`one` of `MBLocIso`): `Φ` is an sc-diffeomorphism `P⁻¹(U) → P'⁻¹(U')` on `[0]` and, through a
map of the `[1]`-parts equal to `Φ` over `U`, on `[1]`. -/
def P1BtFibPart (B : StrongBundle PX P) (B' : StrongBundle PX' P') (Φ : Y → Y') (U : Set X)
    (U' : Set X') : Prop :=
  (∃ Ψ : Y' → Y, B.toMPolyfold0.IsScDiffeoOn B'.toMPolyfold0 Φ Ψ (P ⁻¹' U) (P' ⁻¹' U')) ∧
    ∃ (Φ₁ : B.One → B'.One) (Ψ₁ : B'.One → B.One),
      (∀ u, P (B.oneVal u) ∈ U → B'.oneVal (Φ₁ u) = Φ (B.oneVal u)) ∧
        B.toMPolyfold1.IsScDiffeoOn B'.toMPolyfold1 Φ₁ Ψ₁ ((P ∘ B.oneVal) ⁻¹' U)
          ((P' ∘ B'.oneVal) ⁻¹' U')

variable {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- **A local strong bundle isomorphism from a base part and a fibre part**: an sc-diffeomorphism
`f : W → f(W)` of the bases, `f` injective on an open `U`, a map `Φ` covering `f` over `U`, and
the fibre part of `Φ` over `U` give an `MBLocIso` over `U ∩ W`. -/
theorem p1bt_locIso_of_fibPart {f : X → X'} {g : X' → X} {Φ : Y → Y'} {U W : Set X}
    (hU : IsOpen U) (hinj : InjOn f U) (hcov : ∀ y, P y ∈ U → P' (Φ y) = f (P y))
    (hb : PX.IsScDiffeoOn PX' f g W (f '' W)) (hfib : P1BtFibPart B B' Φ U (f '' U)) :
    MBLocIso B B' f Φ (U ∩ W) (f '' (U ∩ W)) := by
  have hUW : IsOpen (U ∩ W) := hU.inter hb.isOpen_source
  have hr := hb.restrict hUW inter_subset_right
  obtain ⟨⟨Ψ, hΨ⟩, ⟨Φ₁, Ψ₁, hΦ₁, hd⟩⟩ := hfib
  have hset : ∀ u ∈ U, (u ∈ U ∩ W ↔ f u ∈ f '' (U ∩ W)) := by
    intro u hu
    refine ⟨fun h => ⟨u, h, rfl⟩, ?_⟩
    rintro ⟨u', hu', hfu'⟩
    rw [← hinj hu'.1 hu hfu']
    exact hu'
  refine ⟨fun y hy => hcov y hy.1, ⟨g, ?_⟩, ⟨Ψ, ?_⟩, ⟨Φ₁, Ψ₁, fun u hu => hΦ₁ u hu.1, ?_⟩⟩
  · rw [hr.image_eq]
    exact hr
  · have e := hΨ.restrict (hUW.preimage B.continuous) (preimage_mono inter_subset_left)
    have hs : P' ⁻¹' (f '' U) ∩ Ψ ⁻¹' (P ⁻¹' (U ∩ W)) = P' ⁻¹' (f '' (U ∩ W)) := by
      ext y'
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : P (Ψ y') ∈ U := hΨ.mapsTo_inv h1
        have h4 : f (P (Ψ y')) = P' y' := by
          rw [← hcov _ h3, hΨ.right_inv y' h1]
        rw [← h4]
        exact (hset _ h3).1 h2
      · intro h
        have h1 : P' y' ∈ f '' U := image_mono inter_subset_left h
        have h3 : P (Ψ y') ∈ U := hΨ.mapsTo_inv h1
        have h4 : f (P (Ψ y') ) = P' y' := by
          rw [← hcov _ h3, hΨ.right_inv y' h1]
        refine ⟨h1, (hset _ h3).2 ?_⟩
        rw [h4]
        exact h
    rwa [hs] at e
  · have hc : Continuous (P ∘ B.oneVal) := B.continuous.comp B.continuous_oneVal
    have e := hd.restrict (hUW.preimage hc) (preimage_mono inter_subset_left)
    have hs : (P' ∘ B'.oneVal) ⁻¹' (f '' U) ∩ Ψ₁ ⁻¹' ((P ∘ B.oneVal) ⁻¹' (U ∩ W)) =
        (P' ∘ B'.oneVal) ⁻¹' (f '' (U ∩ W)) := by
      have key : ∀ w, P' (B'.oneVal w) ∈ f '' U →
          P (B.oneVal (Ψ₁ w)) ∈ U ∧ f (P (B.oneVal (Ψ₁ w))) = P' (B'.oneVal w) := by
        intro w hw
        have h3 : P (B.oneVal (Ψ₁ w)) ∈ U := hd.mapsTo_inv hw
        refine ⟨h3, ?_⟩
        have h2 := congrArg B'.oneVal (hd.right_inv w hw)
        rw [hΦ₁ _ h3] at h2
        rw [← h2, hcov _ h3]
      ext w
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := key w h1
        rw [← h4]
        exact (hset _ h3).1 h2
      · intro h
        have h1 : P' (B'.oneVal w) ∈ f '' U := image_mono inter_subset_left h
        obtain ⟨h3, h4⟩ := key w h1
        refine ⟨h1, (hset _ h3).2 ?_⟩
        rw [h4]
        exact h
    rwa [hs] at e

end Fib

/-! ## 2. `p1nstTau` is injective on the overlap -/

section Inj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ₀ : (t4gCat Ob haut).Uniformizer}

/-- **`p1nstTau` is injective on the overlap** when `Ψ` has a trivial group: `Ψ(q) ≅ Ψ₀(τ q)`
and `Ψ(q') ≅ Ψ₀(τ q')`. -/
theorem p1bt_tau_injOn [Nonempty Φ₀.O] [Subsingleton Φ.G] :
    InjOn (p1nstTau Φ Φ₀) (p1nstV Φ Φ₀) := by
  intro a ha b hb hab
  obtain ⟨fa⟩ := p1nstTau_iso ha
  obtain ⟨fb⟩ := p1nstTau_iso hb
  rw [hab] at fa
  exact t4g_eq_of_iso (fa.trans fb.symm)

end Inj

/-! ## 3. The coordinates `W = Y × X` and the hypotheses -/

section Coords

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i))
  (g : ∀ i x, (B i).rep.L x)
  {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "ΨB" => p1gbΨ D In h322
local notation "ZB" => p1btZ D In h322

variable {D In h322 B} in
open scoped Classical in
/-- **The coordinates** `e_i(x) : L_i(x) → Y × X`: `T_i(x)` into `X` at the points isomorphic to
no object of `Ψ_sm`, `Φ_i(x)` into `Y` elsewhere. -/
def p1btEc (Φ : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] Y)
    (T : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] X) (i) (x : (ΨB i).O) :
    (B i).rep.L x →L[ℝ] Y × X :=
  if ZB i x then (ContinuousLinearMap.inr ℝ Y X).comp (T i x)
  else (ContinuousLinearMap.inl ℝ Y X).comp (Φ i x)

variable {D In h322 B} in
open scoped Classical in
/-- **The inverse coordinates** `r_i(x) : Y × X → L_i(x)`. -/
def p1btRc (Φi : ∀ i (x : (ΨB i).O), Y →L[ℝ] (B i).rep.L x)
    (Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (B i).rep.L x) (i) (x : (ΨB i).O) :
    Y × X →L[ℝ] (B i).rep.L x :=
  if ZB i x then (Ti i x).comp (ContinuousLinearMap.snd ℝ Y X)
  else (Φi i x).comp (ContinuousLinearMap.fst ℝ Y X)

section Lemmas

variable {D In h322 B}
variable {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (B i).rep.L x}
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (B i).rep.L x}

theorem p1btEc_of {i : P1GIdx nN nT nC} {x : (ΨB i).O} (h : ZB i x) (v : (B i).rep.L x) :
    p1btEc Φ T i x v = (0, T i x v) := by
  classical
  simp only [p1btEc, if_pos h]; rfl

theorem p1btEc_not {i : P1GIdx nN nT nC} {x : (ΨB i).O} (h : ¬ ZB i x) (v : (B i).rep.L x) :
    p1btEc Φ T i x v = (Φ i x v, 0) := by
  classical
  simp only [p1btEc, if_neg h]; rfl

theorem p1btRc_of {i : P1GIdx nN nT nC} {x : (ΨB i).O} (h : ZB i x) (w : Y × X) :
    p1btRc Φi Ti i x w = Ti i x w.2 := by
  classical
  simp only [p1btRc, if_pos h]; rfl

theorem p1btRc_not {i : P1GIdx nN nT nC} {x : (ΨB i).O} (h : ¬ ZB i x) (w : Y × X) :
    p1btRc Φi Ti i x w = Φi i x w.1 := by
  classical
  simp only [p1btRc, if_neg h]; rfl

end Lemmas


variable {D In h322 B} in
/-- **The bundle map of the fibre charts** from `Ψ_i` to `Ψ_sm` along `θ`:
`k ↦ lift_{θ(p k)}(Φ⁻¹_sm(θ(p k)) Φ_i(p k) k)`. -/
def p1btNMap (Φ : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] Y)
    (Φi : ∀ i (x : (ΨB i).O), Y →L[ℝ] (B i).rep.L x) (i : P1GIdx nN nT nC)
    (θ : (ΨB i).O → (ΨB .sm).O) (k : (B i).K) : (B .sm).K :=
  (B .sm).lift (θ ((B i).p k)) (Φi .sm _ (Φ i _ ((B i).fiber _ ⟨k, rfl⟩)))

/-- **The fibre charts** (memoir Lemma 3.17 with Theorem 2.55 for the fibres): maps
`Φ_i(x) : L_i(x) → Y`, `Φ⁻¹_i(x) : Y → L_i(x)`, inverse to each other at the points isomorphic
to an object of `Ψ_sm`, carrying the section `g_i` to the section `g_sm` at isomorphic objects,
and, near every point of the overlap `p1g2V D i` of a nodal chart with the smooth chart, the
fibre part of the bundle map `p1btNMap` along the chart map `τ = p1nstTau` into `Ψ_sm`. -/
structure P1BtFib (Φ : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] Y)
    (Φi : ∀ i (x : (ΨB i).O), Y →L[ℝ] (B i).rep.L x) : Prop where
  inv₁ : ∀ i x, ¬ ZB i x → ∀ v, Φi i x (Φ i x v) = v
  inv₂ : ∀ i x, ¬ ZB i x → ∀ w, Φ i x (Φi i x w) = w
  sec : ∀ i x z, MBRel (ΨB) i x .sm z → Φ i x (g i x) = Φ .sm z (g .sm z)
  fib : ∀ i, i ≠ .sm → ∀ x ∈ p1g2V D i, ∃ U : Set (ΨB i).O, IsOpen U ∧ x ∈ U ∧
    U ⊆ p1g2V D i ∧ P1BtFibPart (B i).B (B .sm).B
      (p1btNMap Φ Φi i (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm))) U
      (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm) '' U)

/-- **The coordinates at the points isomorphic to no object of `Ψ_sm`**: `T_i(x)` has the left
inverse `T⁻¹_i(x)`, and at isomorphic such points `T_j(y) T⁻¹_j(y)` fixes the image of `T_i(x)`
and `T_i(x) g_i(x) = T_j(y) g_j(y)`. -/
structure P1BtZero (T : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (B i).rep.L x) : Prop where
  inv : ∀ i x, ZB i x → ∀ v, Ti i x (T i x v) = v
  proj : ∀ i x j y, MBRel (ΨB) i x j y → ZB i x →
    ∀ v, T j y (Ti j y (T i x v)) = T i x v
  sec : ∀ i x j y, MBRel (ΨB) i x j y → ZB i x → T i x (g i x) = T j y (g j y)

/-- **The fibre part off the overlap for the pair `(i, i')`**: near every point `x` of `Ψ_i`
isomorphic to no object of `Ψ_sm` and to an object of `Ψ_{i'}`, the fibre part of the coordinate
map `mbCoordMap` of `p1btEc`, `p1btRc` along `τ = p1nstTau` into `Ψ_{i'}`. -/
def P1BtOffFibPair (Φ : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] Y)
    (Φi : ∀ i (x : (ΨB i).O), Y →L[ℝ] (B i).rep.L x)
    (T : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (B i).rep.L x) (i i' : P1GIdx nN nT nC) : Prop :=
  ∀ x y, ZB i x → MBRel (ΨB) i x i' y → ∃ U : Set (ΨB i).O, IsOpen U ∧ x ∈ U ∧
    U ⊆ p1nstV (p1g2Psi D i) (p1g2Psi D i') ∧ P1BtFibPart (B i).B (B i').B
      (mbCoordMap (p1btEc Φ T) (p1btRc Φi Ti) i i' (p1nstTau (p1g2Psi D i) (p1g2Psi D i'))) U
      (p1nstTau (p1g2Psi D i) (p1g2Psi D i') '' U)

/-- **The fibre parts off the overlap for the ordered nodal pairs** of the fields `offNN`,
`offNC`, `offTT`, `offTC`, `offCC` of `P1G2TransIn`. -/
structure P1BtOffFib (Φ : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] Y)
    (Φi : ∀ i (x : (ΨB i).O), Y →L[ℝ] (B i).rep.L x)
    (T : ∀ i (x : (ΨB i).O), (B i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (ΨB i).O), X →L[ℝ] (B i).rep.L x) : Prop where
  offNN : ∀ s j j', j < j' → P1BtOffFibPair D In h322 B Φ Φi T Ti (.N s j) (.N s j')
  offNC : ∀ s j s' j', P1BtOffFibPair D In h322 B Φ Φi T Ti (.N s j) (.C s' j')
  offTT : ∀ j j', j < j' → P1BtOffFibPair D In h322 B Φ Φi T Ti (.T j) (.T j')
  offTC : ∀ j s j', P1BtOffFibPair D In h322 B Φ Φi T Ti (.T j) (.C s j')
  offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1BtOffFibPair D In h322 B Φ Φi T Ti (.C s j) (.C s' j')

end Coords

/-! ## 4. The coordinate data from the chart transitions and the fibre parts -/

section Data

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}
  {Y : Type 1} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Φ : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] Y}
  {Φi : ∀ i (x : (p1gbΨ D In h322 i).O), Y →L[ℝ] (B i).rep.L x}
  {T : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] X}
  {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (B i).rep.L x}

local notation "ΨB" => p1gbΨ D In h322
local notation "ZB" => p1btZ D In h322

/-- **(N) from the fibre charts and the chart maps into the smooth chart**: at every point of a
nodal chart isomorphic to an object of `Ψ_sm`, coordinate data into `Ψ_sm` along the chart map
`τ = p1nstTau` of `p1g2_chartTo` (the base part), with the fibre part of `P1BtFib`. -/
theorem p1bt_hN (H : P1BtFib D In h322 B g Φ Φi) :
    ∀ i, i ≠ .sm → ∀ x z, MBRel (ΨB) i x .sm z →
      MBCoordData (p1btEc Φ T) (p1btRc Φi Ti) i .sm x := by
  intro i hi x z hxz
  have hxV : x ∈ p1g2V D i := ⟨z, (p1bt_rel_iff x z).1 hxz⟩
  obtain ⟨U, hU, hxU, hUV, hfib⟩ := H.fib i hi x hxV
  obtain ⟨gi, Hc⟩ := p1g2_chartTo D In i hi
  have hinj : InjOn (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm)) U := Hc.diffeo.injOn.mono hUV
  have hl := p1bt_locIso_of_fibPart (B := (B i).B) (B' := (B .sm).B) hU hinj
    (fun k _ => (B .sm).p_lift _ _) Hc.diffeo hfib
  refine ⟨U ∩ p1g2V D i, _, p1nstTau (p1g2Psi D i) (p1g2Psi D .sm), hU.inter Hc.isOpen,
    ⟨hxU, hxV⟩, fun y hy => (p1bt_rel_iff y _).2 (p1nstTau_iso hy.2),
    hl.congr (fun _ _ => rfl) fun k hk => ?_⟩
  have ha : ¬ ZB i ((B i).p k) := fun h => ((p1btZ_iff_not_mem _).1 h) hk.2
  simp only [mbCoordMap, p1btEc_not ha]
  exact congrArg _ (p1btRc_not (B := B) (Φi := Φi) (Ti := Ti) (p1btZ_sm _)
    (Φ i _ ((B i).fiber _ ⟨k, rfl⟩), 0)).symm

/-- **Coordinate data off the overlap for one pair**, from the local form off the overlap (the
base part, a field of `P1G2TransIn`) and the fibre part `P1BtOffFibPair`. -/
theorem p1bt_offPair {i i' : P1GIdx nN nT nC}
    (hbase : P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i))
    (H : P1BtOffFibPair D In h322 B Φ Φi T Ti i i') :
    P1BtOffPair (p1btEc Φ T) (p1btRc Φi Ti) i i' := by
  intro x y hx hxy
  have hxV' : x ∈ p1nstV (p1g2Psi D i) (p1g2Psi D i') := ⟨y, (p1bt_rel_iff x y).1 hxy⟩
  obtain ⟨W, gW, hxW, hWV, hW⟩ := hbase x hxV' ((p1btZ_iff_not_mem x).1 hx)
  obtain ⟨U, hU, hxU, hUV, hfib⟩ := H x y hx hxy
  have hinj : InjOn (p1nstTau (p1g2Psi D i) (p1g2Psi D i')) U := p1bt_tau_injOn.mono hUV
  have hl := p1bt_locIso_of_fibPart (B := (B i).B) (B' := (B i').B) hU hinj
    (fun k _ => p_mbCoordMap _ k) hW hfib
  exact ⟨U ∩ W, _, p1nstTau (p1g2Psi D i) (p1g2Psi D i'), hU.inter hW.isOpen_source,
    ⟨hxU, hxW⟩, fun q hq => (p1bt_rel_iff q _).2 (p1nstTau_iso (hWV hq.2)), hl⟩

/-- **`P1BtOff` from the fields `offNN`, `offNC`, `offTT`, `offTC`, `offCC` of `P1G2TransIn` and
the fibre parts `P1BtOffFib`.** -/
theorem p1bt_off (H : P1BtOffFib D In h322 B Φ Φi T Ti) :
    P1BtOff (p1btEc Φ T) (p1btRc Φi Ti) where
  offNN s j j' h := p1bt_offPair (In.offNN s j j' h) (H.offNN s j j' h)
  offNC s j s' j' := p1bt_offPair (In.offNC s j s' j') (H.offNC s j s' j')
  offTT j j' h := p1bt_offPair (In.offTT j j' h) (H.offTT j j' h)
  offTC j s j' := p1bt_offPair (In.offTC j s j') (H.offTC j s j')
  offCC s j s' j' h := p1bt_offPair (In.offCC s j s' j' h) (H.offCC s j s' j' h)

variable [∀ i, CompleteSpace (F i)]

/-- **`P1GBCoords` from the fibre charts `P1BtFib`, the coordinates `P1BtZero` and the fibre
parts off the overlap `P1BtOffFib`**, the base parts being the chart transitions of
`p1g2_chartTo` and of the fields of `In`. -/
theorem p1bt_coords_fib (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (HO : P1BtOffFib D In h322 B Φ Φi T Ti) : P1GBCoords D In h322 B g := by
  have hre : ∀ i x v, p1btRc Φi Ti i x (p1btEc Φ T i x v) = v := by
    intro i x v
    by_cases hx : ZB i x
    · rw [p1btEc_of hx, p1btRc_of hx]
      exact HZ.inv i x hx v
    · rw [p1btEc_not hx, p1btRc_not hx]
      exact HF.inv₁ i x hx v
  have hproj : ∀ i x j y, MBRel (ΨB) i x j y → ∀ v,
      p1btEc Φ T j y (p1btRc Φi Ti j y (p1btEc Φ T i x v)) = p1btEc Φ T i x v := by
    intro i x j y hxy v
    by_cases hx : ZB i x
    · have hy := (p1btZ_iff hxy).1 hx
      rw [p1btEc_of hx, p1btRc_of hy, p1btEc_of hy, HZ.proj i x j y hxy hx v]
    · have hy : ¬ ZB j y := fun h => hx ((p1btZ_iff hxy).2 h)
      rw [p1btEc_not hx, p1btRc_not hy, p1btEc_not hy, HF.inv₂ j y hy]
  have hsec : ∀ i x j y, MBRel (ΨB) i x j y →
      p1btEc Φ T i x (g i x) = p1btEc Φ T j y (g j y) := by
    intro i x j y hxy
    by_cases hx : ZB i x
    · have hy := (p1btZ_iff hxy).1 hx
      rw [p1btEc_of hx, p1btEc_of hy, HZ.sec i x j y hxy hx]
    · have hy : ¬ ZB j y := fun h => hx ((p1btZ_iff hxy).2 h)
      obtain ⟨z, hz⟩ := p1bt_exists_sm hx
      rw [p1btEc_not hx, p1btEc_not hy, HF.sec i x z hz, HF.sec j y z (hxy.symm.trans hz)]
  exact p1bt_coords hre hproj hsec (p1bt_hN HF) (p1bt_off HO)

/-- **The bundle transitions `P1GBTrans` from the fibre charts `P1BtFib`, the coordinates
`P1BtZero` and the fibre parts off the overlap `P1BtOffFib`.** -/
theorem p1bt_trans_fib (HF : P1BtFib D In h322 B g Φ Φi) (HZ : P1BtZero D In h322 B g T Ti)
    (HO : P1BtOffFib D In h322 B Φ Φi T Ti) : P1GBTrans D In h322 B g :=
  p1gb_trans_of_coords D In h322 B g (p1bt_coords_fib HF HZ HO)

end Data

/-! ## 5. A witness -/

section Witness

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

local notation "N0" => p1gbNodal_nil D In h322

/-- The fibre charts on the family with the smooth chart alone: the inclusion of the fibre
`L(x) = F₀` of `Ψ_sm`. -/
def p1btΦ0 : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB (N0) i).rep.L x →L[ℝ] p1gbFsm D
  | .sm, x => p1gb0E D In h322 .sm x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- The inverse fibre charts on the family with the smooth chart alone. -/
def p1btΦi0 : ∀ i (x : (p1gbΨ D In h322 i).O), p1gbFsm D →L[ℝ] (p1gbAllB (N0) i).rep.L x
  | .sm, x => p1gb0R D In h322 .sm x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **`P1BtFib` is satisfiable**: on the family with the smooth chart alone, for the data
`p1gbNodal_nil`. -/
theorem p1bt_fib_nil :
    P1BtFib D In h322 (p1gbAllB (N0)) (p1gbAllG (N0)) (p1btΦ0 D In h322) (p1btΦi0 D In h322) where
  inv₁ := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x - v
    · rfl
    all_goals exact j.elim0
  inv₂ := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x - w
    · rfl
    all_goals exact j.elim0
  sec := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      rfl
    all_goals exact j.elim0
  fib := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) hi
    · exact absurd rfl hi
    all_goals exact j.elim0

/-- **`P1BtZero` is satisfiable**: on the family with the smooth chart alone no point is off the
smooth overlap, for any `T`, `T⁻¹`. -/
theorem p1bt_zero_nil {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB (N0) i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB (N0) i).rep.L x) :
    P1BtZero D In h322 (p1gbAllB (N0)) (p1gbAllG (N0)) T Ti where
  inv := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x hx
    · exact absurd hx (p1btZ_sm x)
    all_goals exact j.elim0
  proj := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x k y - hx
    · exact absurd hx (p1btZ_sm x)
    all_goals exact j.elim0
  sec := by
    rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x k y - hx
    · exact absurd hx (p1btZ_sm x)
    all_goals exact j.elim0

/-- **`P1BtOffFib` is satisfiable**: on the family with the smooth chart alone there is no nodal
pair. -/
theorem p1bt_offFib_nil {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB (N0) i).rep.L x →L[ℝ] X)
    (Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB (N0) i).rep.L x) :
    P1BtOffFib D In h322 (p1gbAllB (N0)) (p1btΦ0 D In h322) (p1btΦi0 D In h322) T Ti where
  offNN _ j _ _ := j.elim0
  offNC _ j _ _ := j.elim0
  offTT j _ _ := j.elim0
  offTC j _ _ := j.elim0
  offCC _ j _ _ _ := j.elim0

/-- **`P1GBTrans` from `p1bt_trans_fib` on the family with the smooth chart alone**: the
hypotheses `P1BtFib`, `P1BtZero`, `P1BtOffFib` hold together (`T = 0`, `T⁻¹ = 0`). -/
theorem p1bt_trans_fib_nil :
    P1GBTrans D In h322 (p1gbAllB (N0)) (p1gbAllG (N0)) :=
  p1bt_trans_fib (p1bt_fib_nil D In h322) (p1bt_zero_nil D In h322 (X := p1gbFsm D) 0 0)
    (p1bt_offFib_nil D In h322 0 0)

end Witness

end GWMemoir
