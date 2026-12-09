import GWMemoir.Torus4ZM2

/-!
# `(∂̄_J, Λ₀)` is transversal and in general position on the model of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Definitions 15.2.1 (p. 688) and 15.3.5
(p. 693), and Theorem 15.1.1 (the linearization along morphisms).

The model is `X_Ψ = Σ_i O_i` over the smooth chart `Λ₀ × E₀ / Λ'` and the nodal charts of the three
splittings.  The zeros of `F = ∂̄_J` are the constant maps.

* On the smooth chart, `F` reads `(c, v) ↦ Dv` and `D` is onto (`t4zm_torus4CR_fillerOnto`).
* At a nodal point with `a = 0`, the linearization is `D` on the two spheres joined at the node,
  onto (`t4zm_node_fillerOnto_zero`).
* A nodal point with `a ≠ 0` is the target of a morphism of `X_Ψ` from a point of the smooth chart
  (`t4zm_mor_of_ne` in `GWMemoir.Torus4ZM4`, from the chart maps `T4gNodeSmSc`), and
  `T(F, Λ₀)` onto is carried along morphisms (`isOntoAtLevel_of_mor`, Theorem 15.1.1).

Results:

* `t4zm_isTransversal_of`, `t4zm_onto_tgt`, `t4zm_onto_of_fillerOnto` (generic): transversality
  to `Λ₀` from the zeros, along morphisms, and from a surjective filling.
* `t4zm_model_fillerOnto`, `t4zm_model_chartUniv` (generic): the data of a piece give those of the
  model functor at `(i, x)`.
* **`t4zm_isTransversal_of_mor`**: `(F, Λ₀)` is transversal (Definition 15.2.1), given the
  morphisms to the nodal points `a ≠ 0`.
* **`t4zm_isInGeneralPosition_of_mor`**: `(F, Λ₀)` is in general position (Definition 15.3.5): all
  charts at the smooth points have `C = E₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### 1. Transversality to `Λ₀` from the zeros -/

section Gen

open MPolyfold

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- At a point where `Λ₀(f(x)) > 0`, `f(x) = 0_x`. -/
theorem t4zm_zero_of_pos (hf : IsSection A.P f) {x : A.Obj}
    (h : 0 < zeroMultisection A (f x)) : f x = fiberZero A.P x := by
  have h' := (zeroMultisection_pos_iff _).1 h
  rwa [hf x] at h'

/-- **`Λ₀ ∘ f` is invariant along morphisms**: `Λ₀(f(t φ)) = Λ₀(f(s φ))` (`f` is functorial and
`Λ₀` is a functor on `W`). -/
theorem t4zm_zero_tgt_iff (hf : A.E.IsScSmoothSectionFunctor f) (φ : A.Mor) :
    zeroMultisection A (f (A.X.tgt φ)) = zeroMultisection A (f (A.X.src φ)) := by
  obtain ⟨hs, hfun⟩ := hf
  rw [hfun φ]
  exact isWFunctor_zeroMultisection A _

/-- **`T(f, Λ₀)` onto at `t φ` from `T(f, Λ₀)` onto at `s φ`** (Theorem 15.1.1), for a zero
`t φ`. -/
theorem t4zm_onto_tgt (hf : A.E.IsScFredholmSectionFunctor f)
    (hft : A.B.IsScFredholmSectionTame f) (φ : A.Mor)
    (hpos : 0 < zeroMultisection A (f (A.X.tgt φ)))
    (H : A.X.src φ ∈ A.X.PObj.smoothSet → ∀ hx1 : A.X.src φ ∈ A.X.PObj.levelSet 1,
      IsOntoAtLevel f (zeroMultisection A) (A.X.PObj.levelMk 1 _ hx1))
    (hy1 : A.X.tgt φ ∈ A.X.PObj.levelSet 1) :
    IsOntoAtLevel f (zeroMultisection A) (A.X.PObj.levelMk 1 _ hy1) := by
  rw [t4zm_zero_tgt_iff hf.1 φ] at hpos
  have hs := mem_smoothSet_of_pos hft (isScPlusMultisection_zeroMultisection A) hpos
  have hx1 : A.X.src φ ∈ A.X.PObj.levelSet 1 := mem_iInter.1 hs 1
  exact isOntoAtLevel_of_mor hf (isScPlusMultisection_zeroMultisection A) φ
    (x := A.X.PObj.levelMk 1 _ hx1) rfl rfl (H hs hx1)

/-- **Transversality to `Λ₀` from the zeros**: if `T(f, Λ₀)(x)` is onto at every smooth zero `x`
of `f`, then `(f, Λ₀)` is transversal (the zeros are smooth, `mem_smoothSet_of_pos`). -/
theorem t4zm_isTransversal_of (hft : A.B.IsScFredholmSectionTame f)
    (H : ∀ x : A.Obj, 0 < zeroMultisection A (f x) → x ∈ A.X.PObj.smoothSet →
      ∀ hx1 : x ∈ A.X.PObj.levelSet 1, IsOntoAtLevel f (zeroMultisection A)
        (A.X.PObj.levelMk 1 x hx1)) :
    IsTransversal f (zeroMultisection A) := by
  intro x hpos
  have hs := mem_smoothSet_of_pos hft (isScPlusMultisection_zeroMultisection A) hpos
  have hx1 : x ∈ A.X.PObj.levelSet 1 := mem_iInter.1 hs 1
  exact ⟨hpos, hx1, H x hpos hs hx1⟩

/-- **`T(f, Λ₀)(x)` onto from a surjective filling at a zero `x`.** -/
theorem t4zm_onto_of_fillerOnto (hf : A.E.IsScFredholmSectionFunctor f) {x : A.Obj}
    (hx1 : x ∈ A.X.PObj.levelSet 1) (hpos : 0 < zeroMultisection A (f x))
    (h : T4zmFillerOnto A.B f x) :
    IsOntoAtLevel f (zeroMultisection A) (A.X.PObj.levelMk 1 x hx1) := by
  have hx0 := t4zm_zero_of_pos hf.1.1.1 hpos
  exact t4zm_isOntoAtLevel_of_isLinSurjAt hf hx0
    (t4zm_isLinSurjAt_of_fillerOnto hf.1.1 hx0 h)

end Gen

/-! ### 2. From the pieces to the model -/

section Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q} {k' : ℕ} {δ' : ℝ}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel om m k δ C}
  {ιV : FibreRepresentation om m k δ L V.toBanachFunctor J k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **A surjective filling of a piece `F_λ` at `x` is one of the model functor at `(λ, x)`.** -/
theorem t4zm_model_fillerOnto {i : c.ι} {x : (c.Ψ i).1.base.O}
    {gi : (c.Ψ i).1.base.O → (c.Ψ i).1.K} (he : dbarPiece Fb h339 ιV hd c i = gi)
    (h : T4zmFillerOnto (c.Ψ i).1.B gi x) :
    T4zmFillerOnto ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B (dbarFunctor Fb h339 ιV hd c)
      ⟨i, x⟩ := by
  change T4zmFillerOnto (StrongBundle.sigma fun i => (c.Ψ i).1.B) (dbarFunctor Fb h339 ιV hd c)
    ⟨i, x⟩
  rw [eq_sigmaSection_pieces (p := fun i => (c.Ψ i).1.p) (dbarFunctor Fb h339 ιV hd c)
    (isSection_modelSection (ofProposition_3_39 Fb h339) c.Ψ (ιV.dbar hd))]
  subst he
  exact t4zm_fillerOnto_sigmaSection (B := fun i => (c.Ψ i).1.B) _ h

/-- A smooth point `(λ, x)` of the model has `x` smooth in `O_λ`. -/
theorem t4zm_model_smooth {i : c.ι} {x : (c.Ψ i).1.base.O}
    (hs : (⟨i, x⟩ : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj) ∈
      ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj.smoothSet) :
    x ∈ (c.Ψ i).1.base.P.smoothSet :=
  (MPolyfold.mem_smoothSet_sigma_iff (fun i => (c.Ψ i).1.base.P) x).1 hs

/-- **A chart of a piece with `C = E₀` at `x` gives one of the model at `(λ, x)`.** -/
theorem t4zm_model_chartUniv {i : c.ι} {x : (c.Ψ i).1.base.O}
    (h : ∃ d : StrongBundleChart (c.Ψ i).1.base.P (c.Ψ i).1.p, (c.Ψ i).1.B.IsChart d ∧
      x ∈ d.φ.source ∧ d.φ.model.C = univ) :
    ∃ d : StrongBundleChart ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).X.PObj
        ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).P,
      ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).B.IsChart d ∧
        (⟨i, x⟩ : ((ofProposition_3_39 Fb h339).modelSEP c.Ψ).Obj) ∈ d.φ.source ∧
        d.φ.model.C = univ :=
  t4zm_chartUniv_sigma (B := fun i => (c.Ψ i).1.B) h

end Model

/-! ### 3. The pieces of `Z_{0,4}(T^{2n})` -/

section Z

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "JT" => torusJ L J₀ hsq
local notation "JN" => torus4NodeJ J₀ hsq
local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "FZ" => dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ)
local notation "HC" => t4zb_hcov L hsq hskew As δs h0s hmonos c hL h322
local notation "HG" => t4zb_hG L hsq hskew As δs h0s hmonos c hL h322
local notation "HS" => t4zb_memS L hsq hskew As δs h0s hmonos c hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322
local notation "LZ" => t4zbLabel L hsq hskew As δs h0s hmonos c

/-- **The model `W_Ψ̄ → X_Ψ` of the Gromov–Witten bundle of `Z_{0,4}(T^{2n})`.** -/
abbrev t4zmSEP := (ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ

local notation "SEPZ" => t4zmSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The piece of `F = ∂̄_J` on the chart `i` is `x ↦ lift_x(g_i(x))` (`mb_dbarPiece_eq`). -/
theorem t4zm_piece_eq (i : (CZ).ι) :
    dbarPiece (FBZ) (PZ) (IZ) (DZ) (CZ) i = fun z =>
      (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i.down).lift z (GZ i.down z) :=
  mb_dbarPiece_eq (HC) hT.choose (HG) (HS) hT.choose_spec.1 (LZ) (GZ) hT.choose_spec.2
    (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
    (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ' i

include hδs in
set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **A surjective filling of `F` at every smooth point of the smooth chart.** -/
theorem t4zm_fillerOnto_none
    (x : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 none).O)
    (hx : x ∈ (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 none).P.smoothSet) :
    T4zmFillerOnto (SEPZ).B (FZ) ⟨ULift.up none, x⟩ := by
  refine t4zm_model_fillerOnto
    (t4zm_piece_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' _) ?_
  change T4zmFillerOnto (t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).B
    (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).lift z (GZ none z)) x
  rw [t4zb_sec_none]
  exact t4zm_torus4CR_fillerOnto torus4ΛStd torus4ΛStd_spec L hsq hskew JT As Gs δs h0s hmonos
    (nodeWeights 0) hδs x hx

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **A surjective filling of `F` at every smooth nodal point with `a = 0`.** -/
theorem t4zm_fillerOnto_zero (s : Fin 3) (j : Fin N)
    (x : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).O)
    (hx : x ∈ (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).P.smoothSet)
    (ha : x.down.1.1 = 0) :
    T4zmFillerOnto (SEPZ).B (FZ) ⟨ULift.up (some (s, j)), x⟩ := by
  refine t4zm_model_fillerOnto
    (t4zm_piece_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' _) ?_
  change T4zmFillerOnto (t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).B
    (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).lift z
      (GZ (some (s, j)) z)) x
  rw [t4zb_sec_some]
  exact t4zm_node_fillerOnto_zero (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG x hx ha

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Every smooth nodal point lies in a chart of the model with `C = E₀`.** -/
theorem t4zm_chartUniv_some (s : Fin 3) (j : Fin N)
    (x : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).O)
    (hx : x ∈ (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).P.smoothSet) :
    ∃ d : StrongBundleChart (SEPZ).X.PObj (SEPZ).P, (SEPZ).B.IsChart d ∧
      (⟨ULift.up (some (s, j)), x⟩ : (SEPZ).Obj) ∈ d.φ.source ∧ d.φ.model.C = univ :=
  t4zm_model_chartUniv (Fb := FBZ) (h339 := PZ) (c := CZ) (i := ULift.up (some (s, j)))
    (t4zm_node_chartUniv (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG x hx)

local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs

include hδs in
set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`T(F, Λ₀)` is onto at the zeros of the smooth chart and at the nodal zeros with
`a = 0`.** -/
theorem t4zm_onto_good (x : (SEPZ).Obj)
    (hx : x.1 = ULift.up none ∨ ∃ (s : Fin 3) (j : Fin N)
      (p : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).O),
      x = ⟨ULift.up (some (s, j)), p⟩ ∧ p.down.1.1 = 0)
    (hpos : 0 < zeroMultisection (SEPZ) ((FZ) x)) (hs : x ∈ (SEPZ).X.PObj.smoothSet)
    (hx1 : x ∈ (SEPZ).X.PObj.levelSet 1) :
    IsOntoAtLevel (FZ) (zeroMultisection (SEPZ)) ((SEPZ).X.PObj.levelMk 1 x hx1) := by
  refine t4zm_onto_of_fillerOnto (dbarFunctor_mem_fredholm (RZ)) hx1 hpos ?_
  rcases hx with h | ⟨s, j, p', rfl, ha⟩
  · obtain ⟨⟨i⟩, p⟩ := x
    cases h
    exact t4zm_fillerOnto_none L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs p
      (t4zm_model_smooth hs)
  · exact t4zm_fillerOnto_zero L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' s j p'
      (t4zm_model_smooth hs) ha

include hδs in
set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(F, Λ₀)` is transversal on the model of `Z_{0,4}(T^{2n})`** (Definition 15.2.1), as soon
as every nodal point with `a ≠ 0` is the target of a morphism from a point of the smooth chart:
`T(F, Λ₀)` is onto on the smooth chart and at the nodal zeros `a = 0`, and is carried along
morphisms (Theorem 15.1.1). -/
theorem t4zm_isTransversal_of_mor
    (hmor : ∀ (s : Fin 3) (j : Fin N)
      (p : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).O), p.down.1.1 ≠ 0 →
      ∃ (φ : (SEPZ).Mor) (p' : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 none).O),
        (SEPZ).X.src φ = ⟨ULift.up none, p'⟩ ∧ (SEPZ).X.tgt φ = ⟨ULift.up (some (s, j)), p⟩) :
    IsTransversal (A := SEPZ) (FZ) (zeroMultisection (SEPZ)) := by
  have hft := memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
  have hf := dbarFunctor_mem_fredholm (RZ)
  refine t4zm_isTransversal_of hft ?_
  rintro ⟨⟨i⟩, p⟩ hpos hs hx1
  cases i with
  | none =>
    exact t4zm_onto_good L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs _ (Or.inl rfl)
      hpos hs hx1
  | some sj =>
    obtain ⟨s, j⟩ := sj
    by_cases ha : p.down.1.1 = 0
    · exact t4zm_onto_good L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs _
        (Or.inr ⟨s, j, p, rfl, ha⟩) hpos hs hx1
    · obtain ⟨φ, p', hsrc, htgt⟩ := hmor s j p ha
      revert hpos hx1
      rw [← htgt]
      intro hpos hx1
      have hpos' : 0 < zeroMultisection (SEPZ) ((FZ) ((SEPZ).X.src φ)) := by
        rw [← t4zm_zero_tgt_iff hf.1 φ]; exact hpos
      refine t4zm_onto_tgt hf hft φ hpos (fun hs' hx1' => ?_) hx1
      revert hpos' hs' hx1'
      rw [hsrc]
      intro hpos' hs' hx1'
      exact t4zm_onto_good L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs _ (Or.inl rfl)
        hpos' hs' hx1'

include hδs in
set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(F, Λ₀)` is in general position on the model of `Z_{0,4}(T^{2n})`** (Definition 15.3.5),
under the hypothesis of `t4zm_isTransversal_of_mor`: every smooth point of the smooth chart and
of the nodal charts lies in a chart with `C = E₀`. -/
theorem t4zm_isInGeneralPosition_of_mor
    (htr : IsTransversal (A := SEPZ) (FZ) (zeroMultisection (SEPZ))) :
    IsInGeneralPosition (SEPZ) (FZ) (zeroMultisection (SEPZ)) := by
  have hft := memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
  refine t4zm_isInGeneralPosition (fun x hpos => ?_) (fun x hpos => ?_)
  · exact (htr _ hpos).2.2
  · have hs := mem_smoothSet_of_pos hft (isScPlusMultisection_zeroMultisection _) hpos
    generalize (SEPZ).X.PObj.levelVal 1 x = y at hs ⊢
    obtain ⟨⟨i⟩, p⟩ := y
    cases i with
    | none =>
      obtain ⟨d, hd, hxd, -, hC, -⟩ := t4zm_fillerOnto_none L hsq hskew As Gs δs h0s hmonos c hL
        h322 hT k' δ' hδs p (t4zm_model_smooth hs)
      exact ⟨d, hd, hxd, hC⟩
    | some sj =>
      obtain ⟨s, j⟩ := sj
      exact t4zm_chartUniv_some L hsq hskew As Gs δs h0s hmonos c hL h322 hT s j p
        (t4zm_model_smooth hs)

end Z

end GWMemoir
