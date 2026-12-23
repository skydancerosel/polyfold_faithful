import GWMemoir.P1Hq11

/-!
# Theorem 1.12 over the space `Z` of a family of charts: the statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1hqStd`, `P1hqJ`: the conclusion for `jStd` and for a biholomorphic map
  `ψ : (S², jStd) → (S², J)`;
* **`P1hqHyp`**: the conditions on a family of charts with bundle data, all of them together;
* **`p1hq_theorem_1_12`**: under these conditions there is, for every locally finite shrinking,
  exactly one natural orientation of `∂̄_J`, and the conclusions hold for it;
* **`p1hq_witness`**: there are families of charts with all these conditions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 1. The conclusions -/

section Concl

variable {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)}
  (h : P1hmZH Φ A (6 : ℕ)) (T : P1hmShr Φ)

/-- The objects of `Z`: the stable maps of the shrunk charts. -/
abbrev P1hqObj := (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).Obj

/-- The section `∂̄_J` for `J` on `W → Z`. -/
abbrev p1hqZDbarJ {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J) (k' : ℕ)
    (δ' : ℝ) : FredholmSection (p1hmZW h T) :=
  p1hqDbarJ U hJ (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)
    (p1hmZA_ok h T) (p1hmZA_loc h T) k' δ'

theorem p1hqZ_dbarJ_eq {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)
    (k' : ℕ) (δ' : ℝ) : p1hqZDbarJ h T U hJ k' δ' = p1hmZDbar h T k' δ' :=
  p1hq_dbarJ_eq U hJ _ _ _ _ _ _ _ _ _ _ _ _

/-- The evaluation for `J`. -/
abbrev p1hqZevJ {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) :=
  p1hqEvJ U (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)
    (p1hmZA_ok h T) (p1hmZA_loc h T) (p1hmZ_bundle h T).2.2

/-- The vector of `∂̄_J (ψ ∘ u)` in the fibre `W_u`. -/
abbrev p1hqZval {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J) (k' : ℕ)
    (δ' : ℝ) (a : P1hqObj h T) :=
  p1hqValJ U hJ (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)
    (p1hmZA_ok h T) (p1hmZA_loc h T) k' δ' a

variable {k' : ℕ} {δ' : ℝ}

/-- **The conclusion of Theorem 1.12 for `jStd` and an orientation `r`**: `∂Z = ∅`; the solution set
is compact, the index is `6`, control pairs and admissible perturbations exist, and the integral of
`ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` is `∫α₁ · ∫α₂ · ∫α₃` for all of them (`P1jcInv`); `ev` takes the class
of `u` to `(u(z₁), u(z₂), u(z₃))`; every solution is isomorphic to an object of `Z`. -/
def P1hqStd (r : OrientationRep (p1hmZDbar h T k' δ')) : Prop :=
  ((p1hmZW h T).polyfold.boundary = ∅ ∧ P1jcInv (p1hmZDbar h T k' δ') r (p1hqZev h T)) ∧
  (p1hqZev h T).toFun = evOrbit (subLabel (⋃ i, p1hmObR (T.fam h.hG) i)
    (t4gOb_finite _ (p1hmObR_haut _))) ∧
  ∀ α : StableMap omS2 3 3 p1zfd, P1soSol α → ∃ a : P1hqObj h T, Nonempty (α.Iso a.1)

/-- **The conclusion of Theorem 1.12 for `J`**, a biholomorphic map `ψ : (S², jStd) → (S², J)` and the
orientation which corresponds to `r`; the objects of `Z` are read as the maps `ψ ∘ u`.  The space and
the bundle are those for `jStd`.  The vector of `∂̄_J (ψ ∘ u)` in the fibre over `u` is by definition
the vector of `∂̄ u` for `jStd`, which corresponds to it under `dψ` (`P1jcUnif.dbar`).  The section
vanishes at `ψ ∘ u` exactly when `ψ ∘ u` is `J`-holomorphic. -/
def P1hqJ (r : OrientationRep (p1hmZDbar h T k' δ')) {J : AlmostComplexStructure E2 S2}
    (U : P1jcUnif J) (hJ : P1jcTame J) : Prop :=
  ((p1hmZW h T).polyfold.boundary = ∅ ∧ P1jcInv (p1hqZDbarJ h T U hJ k' δ')
    (p1jcOr (p1hqZ_dbarJ_eq h T U hJ k' δ') r) (p1hqZevJ h T U)) ∧
  (p1hqZevJ h T U).toFun = evOrbit (p1hqLab U hJ _ (p1hmObR_haut (T.fam h.hG))) ∧
  (∀ a : P1hqObj h T, p1hqZval h T U hJ k' δ' a = 0 ↔ (p1hqPush U hJ a.1).IsHolomorphic J) ∧
  ∀ β : StableMap omS2 3 3 p1zfd, P1jcSol J β →
    ∃ a : P1hqObj h T, Nonempty (β.Iso (p1hqPush U hJ a.1))

end Concl

/-! ## 2. The theorem -/

/-- **The conditions on a family of charts with bundle data** for Theorem 1.12:

* `zh`: the conditions on charts and pairs of charts (`P1hmZH`) with index `6`;
* `or`: in every chart the points with a nodal domain are thin and the complex orientation at the
  smooth maps is locally constant (`P1hpOr`);
* `sol`: the section vanishes only at solutions, the solutions are of the class `[ℙ¹]` and of
  arithmetic genus zero, and every such solution is isomorphic to an object of a chart;
* `cmp`: at the solutions the charts are comparable to the charts around the solutions of all
  sufficiently small finite families. -/
structure P1hqHyp (Φ : κ → (t4gCat Ob haut).Uniformizer) (A : ∀ i, P1hmBd (Φ i)) : Prop where
  zh : P1hmZH Φ A (6 : ℕ)
  or : ∀ i, P1hpOr (A i).toB
  sol : P1hqSol Φ A
  cmp : P1hqCmp A

section Main

variable {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)}

/-- Every solution is isomorphic to an object of the shrunk charts. -/
theorem p1hq_Z_cov (h : P1hmZH Φ A (6 : ℕ)) (T : P1hmShr Φ) (hs : P1hqSol Φ A)
    {α : StableMap omS2 3 3 p1zfd} (hα : P1soSol α) : ∃ a : P1hqObj h T, Nonempty (a.1.Iso α) :=
  let ⟨i, x, g⟩ := (hs.shr h T).cov α hα
  ⟨(t4gPsi _ (p1hmObR_haut (T.fam h.hG)) _ _ i).obj x, g⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The conclusion for `jStd`. -/
theorem p1hq_std (H : P1hqHyp Φ A) (T : P1hmShr Φ) {k' : ℕ} {δ' : ℝ} (o : P1hpZOr H.zh T k' δ')
    (ho : P1hpZNat H.zh T o) : P1hqStd H.zh T (p1hpZ_rep H.zh T H.or o ho) :=
  ⟨p1hq_Z_inv H.zh T H.or H.sol H.cmp o ho, p1hqGev_toFun _ _ _ _ _ _ _ _ _ _ _, fun _ hα =>
    (p1hq_Z_cov H.zh T H.sol hα).imp fun _ ⟨g⟩ => ⟨g.symm⟩⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The conclusion for `J`. -/
theorem p1hq_J (H : P1hqHyp Φ A) (T : P1hmShr Φ) {k' : ℕ} {δ' : ℝ} (o : P1hpZOr H.zh T k' δ')
    (ho : P1hpZNat H.zh T o) {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)
    (hJ : P1jcTame J) : P1hqJ H.zh T (p1hpZ_rep H.zh T H.or o ho) U hJ := by
  have h1 := p1hq_Z_inv H.zh T H.or H.sol H.cmp o ho
  refine ⟨⟨h1.1, P1jcInv.transport (p1hqZ_dbarJ_eq H.zh T U hJ k' δ') (h1.2.cube U hJ)⟩,
    p1hqEvJ_toFun U hJ _ _ _ _ _ _ _ _ _ _ _, fun a => ?_, fun β hβ => ?_⟩
  · exact p1hq_valJ_zero U hJ _ _ _ _ _ _ _ _ _ _ _ _ (H.sol.shr H.zh T).zero a
  · obtain ⟨α, hα, hg⟩ := p1hqPush_sol U hJ hβ
    obtain ⟨a, ha⟩ := p1hq_Z_cov H.zh T H.sol hα
    exact ⟨a, hg _ ha⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` over a family of charts:
`Ψ(α₁, α₂, α₃) = ∫α₁ · ∫α₂ · ∫α₃`** (p. 9).

Let `Φ` be a family of charts with bundle data `A` and the conditions `P1hqHyp`.  Then there are
locally finite shrinkings of `Φ`, and for each of them:

1. there is exactly one orientation of `∂̄_J` on `W → Z` given by a continuous family, invariant under
   the morphisms, which is complex at every smooth map (`P1hpZNat`);
2. for it the conclusion of Theorem 1.12 holds for `jStd` (`P1hqStd`);
3. for every smooth almost complex structure `J` compatible with `ω` biholomorphic maps
   `ψ : (S², jStd) → (S², J)` exist, and for each of them the conclusion holds for the maps `ψ ∘ u`
   and the corresponding orientation (`P1hqJ`). -/
theorem p1hq_theorem_1_12 (H : P1hqHyp Φ A) : Nonempty (P1hmShr Φ) ∧
    ∀ (T : P1hmShr Φ) (k' : ℕ) (δ' : ℝ), ∃ (o : P1hpZOr H.zh T k' δ') (ho : P1hpZNat H.zh T o),
      (∀ o', P1hpZNat H.zh T o' → o' = o) ∧
      P1hqStd H.zh T (p1hpZ_rep H.zh T H.or o ho) ∧
      ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J), Nonempty (P1jcUnif J) ∧
        ∀ U : P1jcUnif J,
          P1hqJ H.zh T (p1hpZ_rep H.zh T H.or o ho) U ((p1jc_tame_iff J).2 hJ) := by
  refine ⟨H.zh.exists_shr, fun T k' δ' => ?_⟩
  obtain ⟨o, ho⟩ := p1hpZ_exists H.zh T k' δ' H.or
  exact ⟨o, ho, fun o' ho' => p1hpZ_unique H.zh T H.or ho' ho, p1hq_std H T o ho,
    fun J hJ => ⟨p1jc_exists_unif J, fun U => p1hq_J H T o ho U _⟩⟩

end Main

/-! ## 3. The conditions hold together -/

/-- **There are families of charts with bundle data which satisfy all conditions `P1hqHyp`**: the
charts of a finite family whose size is small enough. -/
theorem p1hq_witness : ∃ (X : P1zbFam)
    (A : ∀ i, P1hmBd (p1zfUPsi X.toP1zfPack X.toP1zfPack i)),
    P1hqHyp (p1zfUPsi X.toP1zfPack X.toP1zfPack) A := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  obtain ⟨X, hX, -, HX, τ, oX, w, -, gd, hall⟩ := p1hq_exists_small S σ
  refine ⟨X, p1hmUA S hX hX HX HX, p1hpU_zh S hX hX HX HX, p1hmUA_or S hX hX HX HX,
    ⟨?_, ?_, fun α hα => ?_⟩, σ, fun Y hY HY i z j w _ e => ?_⟩
  · rintro (i | i) x hx
    · exact funext (p1hq_small_sol τ gd i x hx).holo
    · exact funext (p1hq_small_sol τ gd i x hx).holo
  · rintro (i | i) x hx
    · exact ⟨congrFun hx, ((S.adm hX).cls i x).1, ((S.adm hX).cls i x).2⟩
    · exact ⟨congrFun hx, ((S.adm hX).cls i x).1, ((S.adm hX).cls i x).2⟩
  · obtain ⟨⟨β, hβ⟩, ⟨g⟩⟩ := hall _ hα
    obtain ⟨j, w, hw⟩ := p1gb_hcov X.F HX.choose HX.choose_spec ⟨β, hβ⟩
    refine ⟨.inl j, w, ?_⟩
    have e : (p1zbW X HX j).ob w = β := congrArg Subtype.val hw
    change Nonempty (((p1zbW X HX j).ob w).Iso α)
    rw [e]; exact ⟨g.symm⟩
  · rcases i with i | i
    · exact p1zb_loc_two S hX hY HX HY i j z w e
    · exact p1zb_loc_two S hX hY HX HY i j z w e

end GWMemoir
