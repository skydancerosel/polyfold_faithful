import GWMemoir.G3C2
import GWMemoir.G1WC2

/-!
# General position of the multisection of a family of branches

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 15.1.7,
15.3.5 and 16.6.4, over the model `g2fMX hH` with the section functor `g2fFF hH hs k' δ'` (the
family of the sections `f_i(q) = lift_q(g_i(q))`).

* **`g3cLam_g2fFF`**, `g3cLam_g2fFF_pos_iff`: `Λ_b(f(x)) = #{l | g_i(q) = value l at q}/k` at
  `x = (i, q)`, and it is positive iff `g_i(q)` is a value of `b`;
  `g3cLam_smul_g2fFF_pos_iff`: for `β b`, iff `g_i(q) = β(q) · value l`.
* `g3c_isInGeneralPosition_of_surjective`: over a base without boundary, general position is
  surjectivity of the operators of the linearization.
* `g3cDer c f s q`: the derivative of `f̂ − ŝ` in a strong bundle chart `c` at `q`; `G3cOnto`: it is
  onto the fibre.
* `g3cCh`: the chart of the model given by a chart over `O_i`; `subDeriv_g3cCh`: the derivative in
  it.
* **`mem_support_linearization_g3c`**: the operators of the linearization of `(f, Λ_b)` at `(i, q)`
  are those of the branches through `f(q)`.
* **`isInGeneralPosition_g3cLam`**, **`isInGeneralPositionWith_g3cT`**: general position from the
  transversality of the branches in charts over the `O_i`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.StrongBundle.LocalIso Polyfold.EpStrongBundle Polyfold.SBLocalization
open Polyfold.StrongPolyfoldBundleStructure Polyfold.StrongRetr Polyfold.Linearization15
open Polyfold.MPolyfold

/-! ## 1. General position over a base without boundary -/

section Gen

universe u

/-- **Over a base without boundary, general position is transversality**: it suffices that every
operator of the linearization is onto. -/
theorem g3c_isInGeneralPosition_of_surjective {A : SEP.{u}} {f : A.Obj → A.W}
    {Λ : A.W → ℚ≥0} (hd : ∀ x, A.X.PObj.degIndex x = 0)
    (h : ∀ x : A.X.PObj.Level 1, 0 < Λ (f (A.X.PObj.levelVal 1 x)) →
      ∀ L ∈ (linearization f Λ x).support, Surjective L) : IsInGeneralPosition A f Λ := by
  refine isInGeneralPosition_iff_exists.2 fun x hpos => ?_
  obtain ⟨χ, hχ, hx, hdχ⟩ := A.X.PObj.exists_isChart_degIndex_eq (A.X.PObj.levelVal 1 x)
  obtain ⟨k, V, T, hT⟩ := χ.model.isPartialQuadrant
  have h0 : Polyfold.degIndex χ.model.E χ.model.C (χ (A.X.PObj.levelVal 1 x)) = 0 := by
    have := hd (A.X.PObj.levelVal 1 x); rw [hdχ] at this; exact this
  have hint : χ (A.X.PObj.levelVal 1 x) ∈ interior χ.model.C :=
    (degIndex_eq_zero_iff χ.model.isPartialQuadrant (χ.apply_mem_C hx)).1 h0
  have htop : MPolyfold.reducedTangentFiber hχ hx T = ⊤ := by
    change (minimalSubspaceWith T (χ (A.X.PObj.levelVal 1 x))).comap _ = ⊤
    rw [minimalSubspaceWith_eq_top_of_mem_interior T hT hint, Submodule.comap_top]
  refine ⟨χ, hχ, hx, k, V, T, hT, fun L hL w => ?_⟩
  obtain ⟨α, hα⟩ := h x hpos L hL w
  exact ⟨⟨α, by rw [htop]; exact Submodule.mem_top⟩, hα⟩

/-- **The linearization of `(f, Λ)`** in a local representation on `O` and a chart `c` over `O`: its
operators are the `(f − s_l)'(x)` with `s_l(x) = f(x)`. -/
theorem g3c_mem_support_linearization {A : SEP.{u}} {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {O : Set A.Obj} (hO : IsOpen O) {k : ℕ}
    {s : Fin k → A.Obj → A.W} {σ : Fin k → ℚ≥0} (hrep : IsLocalRepOn A Λ O s σ)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hsub : c.φ.source ⊆ O)
    {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    L ∈ (linearization f Λ x).support ↔
      ∃ l, s l (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) ∧
        toIntr c hx (subDeriv c f (s l) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) = L := by
  rw [linearization_eq hf ⟨O, hO, k, s, σ, hrep, c, hc, hsub, hx⟩]
  exact mem_support_linSumIntr_iff hf.1.1.1 hrep.1 (fun l y hy => (hrep.2.1 l).1 y hy) hsub hx L

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- **The derivative of `f̂ − ŝ` in the strong bundle chart `c` at `q`**: `D((f̂ − ŝ) ∘ r)(z)`, `z`
the point of level `1` over `φ(q)`. -/
def g3cDer (c : StrongBundleChart PX P) (f s : X → Y) (q : X) :
    c.φ.model.E 0 →L[ℝ] c.F 0 :=
  scDeriv c.U ((fun y => c.principal f y - c.principal s y) ∘ r c.R) (levelLift c.φ 1 q)

/-- **`(f − s)'(q)` is onto, in the chart `c`**: `D((f̂ − ŝ) ∘ r)(z)` maps `T_z O` onto the
fibre `K_z`. -/
def G3cOnto (c : StrongBundleChart PX P) (f s : X → Y) (q : X) : Prop :=
  ∀ w, (c.φ.model.E.toBase 1 (levelLift c.φ 1 q), w) ∈ c.K →
    ∃ v ∈ rangeS (scDeriv c.U (r c.R) (levelLift c.φ 1 q)), g3cDer c f s q v = w

end Gen

/-! ## 2. The model -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k₀ : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T) {k : ℕ} (b : G3Br T k)
  {Lb : StableMapLabel om m k₀ δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ)

local notation "MM" => g2fMX hH
local notation "FF" => g2fFF hH hs k' δ'

theorem g2fFF_mk (i : G2cIx Φ) (q : (Φ i.1).O) :
    FF (g3cMk hH i q) = ⟨ULift.up i, g2fS g i.1 q⟩ :=
  congrFun (g2fFF_eq hH hs k' δ') (g3cMk hH i q)

/-- The section of the model given by `s` agrees with `f` at `(i, q)` iff `s(q) = f_i(q)`. -/
theorem g3cBr_eq_iff (i : G2cIx Φ) (s : (Φ i.1).O → (D i.1).K) (q : (Φ i.1).O) :
    g3cBr hH i s (g3cMk hH i q) = FF (g3cMk hH i q) ↔ s q = g2fS g i.1 q := by
  have e1 : g3cBr hH i s (g3cMk hH i q) = ⟨ULift.up i, s q⟩ := g3cBr_mk hH i s q
  have e2 := g2fFF_mk hH hs k' δ' i q
  constructor
  · intro h
    have h' : (⟨ULift.up i, s q⟩ : Σ j : ULift.{1} (G2cIx Φ), (D j.down.1).K) =
        ⟨ULift.up i, g2fS g i.1 q⟩ := e1.symm.trans (h.trans e2)
    exact eq_of_heq (Sigma.mk.inj h').2
  · intro h
    exact e1.trans ((congrArg (Sigma.mk (ULift.up i)) h).trans e2.symm)

/-- **`Λ_b(f(x)) = #{l | g_i(q) = value l at q}/k`** at `x = (i, q)`. -/
theorem g3cLam_g2fFF (i : G2cIx Φ) (q : (Φ i.1).O) :
    g3cLam hH b (FF (g3cMk hH i q)) = (g3cCount b i.1 q (g i.1 q) : ℚ≥0) / k := by
  rw [g2fFF_mk]
  exact g3cLam_mk hH b (ULift.up i) q (g i.1 q)

/-- **The perturbed solutions**: `Λ_b(f(x)) > 0` iff `g_i(q)` is a value of `b` at `q`. -/
theorem g3cLam_g2fFF_pos_iff (i : G2cIx Φ) (q : (Φ i.1).O) :
    0 < g3cLam hH b (FF (g3cMk hH i q)) ↔ ∃ l, g i.1 q = b.val i.1 q l := by
  rw [g2fFF_mk]
  exact g3cLam_pos_iff hH b (ULift.up i) q (g i.1 q)

/-- **The perturbed solutions for `β b`**: `g_i(q) = β(q) · value l` for some `l`. -/
theorem g3cLam_smul_g2fFF_pos_iff (β : G3Fn Φ) (i : G2cIx Φ) (q : (Φ i.1).O) :
    0 < g3cLam hH (b.smul β) (FF (g3cMk hH i q)) ↔
      ∃ l, g i.1 q = β.toFun i.1 q • b.val i.1 q l :=
  g3cLam_g2fFF_pos_iff hH (b.smul β) hs k' δ' i q

/-! ## 3. Charts of the model -/

/-- The chart of the model given by the strong bundle chart `c` of `K_i → O_i`. -/
abbrev g3cCh (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p) :
    StrongBundleChart (MM).X.PObj (MM).P :=
  (g2fSg hH i).symm.transportChart c (subset_univ _)

theorem isChart_g3cCh (i : G2cIx Φ) {c : StrongBundleChart (Φ i.1).P (D i.1).p}
    (hc : (D i.1).B.IsChart c) : (MM).B.IsChart (g3cCh hH i c) :=
  (g2fSg hH i).symm.isChart_transportChart c (subset_univ _) hc

theorem g3cCh_source (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p) :
    (g3cCh hH i c).φ.source ⊆ Sigma.mk (ULift.up i) '' c.φ.source := by
  rintro x ⟨⟨q, rfl⟩, hq⟩
  have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q := (g2fSg hH i).base.left_inv q (mem_univ _)
  have hq' : (g2fSg hH i).g ((g2fSg hH i).ϕ q) ∈ c.φ.source := hq
  rw [h] at hq'
  exact ⟨q, hq', rfl⟩

theorem mem_g3cCh_source (i : G2cIx Φ) {c : StrongBundleChart (Φ i.1).P (D i.1).p}
    {q : (Φ i.1).O} (hq : q ∈ c.φ.source) : g3cMk hH i q ∈ (g3cCh hH i c).φ.source := by
  have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q := (g2fSg hH i).base.left_inv q (mem_univ _)
  refine ⟨⟨q, rfl⟩, ?_⟩
  change (g2fSg hH i).g ((g2fSg hH i).ϕ q) ∈ c.φ.source
  rwa [h]

theorem g3cCh_φ (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p) (q : (Φ i.1).O) :
    (g3cCh hH i c).φ (g3cMk hH i q) = c.φ q := by
  have h : (g2fSg hH i).g ((g2fSg hH i).ϕ q) = q := (g2fSg hH i).base.left_inv q (mem_univ _)
  exact congrArg c.φ h

/-- The principal part in the chart of the model. -/
theorem g3cCh_principal (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p)
    {G : (MM).Obj → (MM).W} {s : (Φ i.1).O → (D i.1).K}
    (h : ∀ q, G (g3cMk hH i q) = ⟨ULift.up i, s q⟩) (z : c.φ.model.E 0) :
    (g3cCh hH i c).principal G z = c.principal s z := by
  have h1 : (g2fSg hH i).Ψ ((g2fSg hH i).Φ (s (c.φ.symm z))) = s (c.φ.symm z) :=
    (g2fSg hH i).zero.left_inv _ (mem_univ _)
  change (c ((g2fSg hH i).Ψ (G (g3cMk hH i (c.φ.symm z))))).2 = (c (s (c.φ.symm z))).2
  rw [h]
  exact congrArg (fun y => (c y).2) h1

/-- **The derivative of `f − s_l` in the chart of the model** is the one over `O_i`. -/
theorem subDeriv_g3cCh (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p)
    (s : (Φ i.1).O → (D i.1).K) (q : (Φ i.1).O) :
    subDeriv (g3cCh hH i c) (FF) (g3cBr hH i s)
        (levelLift (g3cCh hH i c).φ 1 (g3cMk hH i q)) = g3cDer c (g2fS g i.1) s q := by
  have h1 : (fun y => (g3cCh hH i c).principal (FF) y - (g3cCh hH i c).principal (g3cBr hH i s) y) =
      fun y => c.principal (g2fS g i.1) y - c.principal s y := by
    funext y
    exact congrArg₂ (fun a b : c.F 0 => a - b)
      (g3cCh_principal hH i c (g2fFF_mk hH hs k' δ' i) y)
      (g3cCh_principal hH i c (g3cBr_mk hH i s) y)
  have h2 : levelLift (g3cCh hH i c).φ 1 (g3cMk hH i q) = levelLift c.φ 1 q := by
    have h := g3cCh_φ hH i c q
    exact congrArg (invFun (c.φ.model.E.toBase 1)) h
  unfold subDeriv g3cDer
  rw [h1, h2]
  rfl

variable (hk : 0 < k)

/-- **Ontoness in the chart of the model** is ontoness in the chart over `O_i`. -/
theorem chartOnto_g3cCh (i : G2cIx Φ) (c : StrongBundleChart (Φ i.1).P (D i.1).p)
    (s : (Φ i.1).O → (D i.1).K) (q : (Φ i.1).O) :
    ChartOnto (g3cCh hH i c) (subDeriv (g3cCh hH i c) (FF) (g3cBr hH i s)
        (levelLift (g3cCh hH i c).φ 1 (g3cMk hH i q)))
      (levelLift (g3cCh hH i c).φ 1 (g3cMk hH i q)) ↔ G3cOnto c (g2fS g i.1) s q := by
  have h2 : levelLift (g3cCh hH i c).φ 1 (g3cMk hH i q) = levelLift c.φ 1 q :=
    congrArg (invFun (c.φ.model.E.toBase 1)) (g3cCh_φ hH i c q)
  rw [subDeriv_g3cCh hH hs k' δ' i c s q, h2]
  exact Iff.rfl

include hk in
/-- The local representation of `Λ_b` on the open set of the model over `V`. -/
theorem g3c_rep_data (i : G2cIx Φ) {V : Set (Φ i.1).O} (hV : IsOpen V)
    {s : Fin k → (Φ i.1).O → (D i.1).K} (hsV : ∀ l, (D i.1).B.IsScPlusSectionOn (s l) V)
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i.1).lift q (b.val i.1 q (π l)))
    {c : StrongBundleChart (Φ i.1).P (D i.1).p} (hcV : c.φ.source ⊆ V) :
    ∃ O : Set (MM).Obj, IsOpen O ∧ (g3cCh hH i c).φ.source ⊆ O ∧
      IsLocalRepOn (MM) (g3cLam hH b) O (fun l => g3cBr hH i (s l)) fun _ => (1 / k : ℚ≥0) :=
  ⟨_, isOpenMap_sigmaMk (σ := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O)
    (i := ULift.up i) _ hV, (g3cCh_source hH i c).trans (image_mono hcV),
    isLocalRepOn_g3cLam hH b hk i hV hsV hπ⟩

include hk in
/-- **The linearization of `(f, Λ_b)`** (Definition 15.1.7) at a point `x = (i, q)` of level `1`: in
an open set `V ∋ q` where the values of `b` are those of the sc⁺-sections `s_l`, and a strong bundle
chart `c` over `V`, its operators are the operators `(f − s_l)'(q)` with `s_l(q) = f(q)`, read in
the chart of the model given by `c` (`subDeriv_g3cCh`); such an operator is onto iff it is onto in
`c`. -/
theorem mem_support_linearization_g3c (hf : (MM).E.IsScFredholmSectionFunctor (FF))
    {x : (MM).X.PObj.Level 1} {i : G2cIx Φ} {q : (Φ i.1).O}
    (hx : (MM).X.PObj.levelVal 1 x = g3cMk hH i q) {V : Set (Φ i.1).O} (hV : IsOpen V)
    {s : Fin k → (Φ i.1).O → (D i.1).K} (hsV : ∀ l, (D i.1).B.IsScPlusSectionOn (s l) V)
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i.1).lift q (b.val i.1 q (π l)))
    {c : StrongBundleChart (Φ i.1).P (D i.1).p} (hc : (D i.1).B.IsChart c)
    (hcV : c.φ.source ⊆ V) (hx' : (MM).X.PObj.levelVal 1 x ∈ (g3cCh hH i c).φ.source)
    (L : (MM).X.PObj.tangentFiber x →ₗ[ℝ] (MM).P ⁻¹' {(MM).X.PObj.levelVal 1 x})
    (hL : L ∈ (linearization (FF) (g3cLam hH b) x).support) :
    ∃ l, s l q = g2fS g i.1 q ∧
      toIntr (g3cCh hH i c) hx' (subDeriv (g3cCh hH i c) (FF) (g3cBr hH i (s l))
        (levelLift (g3cCh hH i c).φ 1 ((MM).X.PObj.levelVal 1 x))) = L ∧
      (Surjective L ↔ G3cOnto c (g2fS g i.1) (s l) q) := by
  obtain ⟨O, hO, hsub, hrep⟩ := g3c_rep_data hH b hk i hV hsV hπ hcV
  obtain ⟨l, hl, rfl⟩ := (g3c_mem_support_linearization hf hO hrep (isChart_g3cCh hH i hc) hsub hx'
    L).1 hL
  have hl' : s l q = g2fS g i.1 q := by
    rw [hx] at hl
    exact (g3cBr_eq_iff hH hs k' δ' i (s l) q).1 hl
  refine ⟨l, hl', rfl, ?_⟩
  refine (surjective_toIntr_subDeriv_iff hf.1.1 (hrep.2.1 l) (isChart_g3cCh hH i hc) hsub hx'
      hl.symm).trans ?_
  rw [hx]
  exact chartOnto_g3cCh hH hs k' δ' i c (s l) q

/-- **Transversality of the branches of `b` in charts**: at every point `q ∈ O_i` of level `1` where
`g_i(q)` is a value of `b`, for some open `V ∋ q`, sc⁺-sections `s_l` over `V` giving the values of
`b`, and some strong bundle chart over `V`, each `f_i − s_l` with `s_l(q) = f_i(q)` has a derivative
onto the fibre. -/
def G3cTransv (g : ∀ i q, (D i).rep.L q) : Prop :=
  ∀ (i : κ) (q : (Φ i).O), q ∈ (Φ i).P.levelSet 1 → (∃ l, g i q = b.val i q l) →
    ∃ (V : Set (Φ i).O) (s : Fin k → (Φ i).O → (D i).K) (c : StrongBundleChart (Φ i).P (D i).p),
      IsOpen V ∧ (∀ l, (D i).B.IsScPlusSectionOn (s l) V) ∧
      (∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i).lift q (b.val i q (π l))) ∧
      (D i).B.IsChart c ∧ c.φ.source ⊆ V ∧ q ∈ c.φ.source ∧
      ∀ l, s l q = g2fS g i q → G3cOnto c (g2fS g i) (s l) q

variable {b} (hdeg : ∀ i q, (Φ i).P.degIndex q = 0) (ht : G3cTransv b g)

include hk hdeg ht in
/-- **General position on the model** (Definition 15.3.5) from the transversality of the branches in
charts. -/
theorem isInGeneralPosition_g3cLam (hf : (MM).E.IsScFredholmSectionFunctor (FF)) :
    IsInGeneralPosition (MM) (FF) (g3cLam hH b) := by
  refine g3c_isInGeneralPosition_of_surjective ?_ fun x hpos L hL => ?_
  · rintro ⟨i, q⟩
    exact (MPolyfold.degIndex_sigma (fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P) q).trans
      (hdeg i.down.1 q)
  obtain ⟨⟨i, q⟩, hx⟩ : ∃ y : Σ i : G2cIx Φ, (Φ i.1).O,
      (MM).X.PObj.levelVal 1 x = g3cMk hH y.1 y.2 := ⟨⟨_, _⟩, rfl⟩
  have hq1 : q ∈ (Φ i.1).P.levelSet 1 := by
    have h := (MM).X.PObj.levelVal_mem x
    rw [hx] at h
    exact (MPolyfold.mem_levelSet_sigma_iff (fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P) q
      1).1 h
  rw [hx] at hpos
  obtain ⟨V, s, c, hV, hsV, hπ, hc, hcV, hq, ho⟩ :=
    ht i.1 q hq1 ((g3cLam_g2fFF_pos_iff hH b hs k' δ' i q).1 hpos)
  have hx' : (MM).X.PObj.levelVal 1 x ∈ (g3cCh hH i c).φ.source := by
    rw [hx]; exact mem_g3cCh_source hH i hq
  obtain ⟨l, hl, -, h2⟩ := mem_support_linearization_g3c hH b hs k' δ' hk hf hx hV hsV hπ hc hcV
    hx' L hL
  exact h2.2 (ho l hl)

include hdeg ht in
/-- **`(∂̄_J, λ_b)` is in general position** (Definition 16.6.4), `λ_b` the class of `Λ_b`. -/
theorem isInGeneralPositionWith_g3cT
    (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :
    (g2cSecOf hH hs k' δ' hcr).1.IsInGeneralPositionWith (g3cT hH b hk) :=
  ⟨g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) _ _ _ _ _ hcr, g3cLam hH b,
    isScPlusMultisection_g3cLam hH b hk, rfl, rfl,
    isInGeneralPosition_g3cLam hH hs k' δ' hk hdeg ht (g2cDbar_mem_fredholm hcr)⟩

end Fam

end GWMemoir
