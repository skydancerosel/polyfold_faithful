import GWMemoir.General.IndependenceInvariants
import GWMemoir.General.Theorem112Stabilization

/-!
# Independence of the covering family for all closed forms, and for the invariants with `γ^*β`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 and Appendix 5.11.

The strong bundles `W → Z_{g,m,A}` which belong to different coverings by lifted families have the same base polyfold.  A closed
form on `Z_{g,m,A}` can therefore be integrated over the solution sets for any covering, and the result does not depend on the
covering.  The forms `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` of Theorem 1.12 are an example.

## Main definitions and results

* `castForm`, `castMap`: forms and maps on two equal polyfold classes; `castForm_mixedForm`, `castForm_evGammaProduct`;
* `isFormMap_castForm`, `castMap_eq_of_isMapOver`: homeomorphisms of bundles which cover the identity of the base;
* `gwBase_eq`: the base polyfolds for two coverings, also for two almost complex structures, are equal;
* `castMap_gwGamma`, `castMap_typeEv_of_covers`, `castForm_gwGammaProduct`: the maps `γ`, `ev` and the forms
  `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` are the same;
* **`integral_eq_of_covers`**, **`count_eq_of_covers`**: `∫_{(S(∂̄_J, λ), ϑ)} θ = ∫_{(S(∂̄_J, λ'), ϑ')} θ` for every closed form `θ` on
  `Z_{g,m,A}`, two coverings, and all admissible perturbations;
* **`isGWPairing_unique_of_covers`**, **`isGWPairingZero_unique_of_covers`**: the multilinear map
  `H^*(Q)^m → H^*(M̄_{g,m})'` of Theorem 1.12 does not depend on the covering.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

universe u v

/-! ## 1. Forms and maps on equal classes -/

section Cast

variable {Z : Type u} [TopologicalSpace Z] {c c' c'' : PolyfoldClass Z} {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']
  {d : PolyfoldClass W} {d' : PolyfoldClass W'}

/-- A form on `(Z, c)` as a form on `(Z, c')`, if `c = c'`. -/
def castForm (h : c = c') (k : ℕ) : ScForm c k →ₗ[ℝ] ScForm c' k := by
  subst h; exact LinearMap.id

/-- A map on `(Z, c)` as a map on `(Z, c')`, if `c = c'`. -/
def castMap (h : c = c') (e : ScMap c d) : ScMap c' d := by
  subst h; exact e

@[simp] theorem castForm_rfl {k : ℕ} (θ : ScForm c k) : castForm rfl k θ = θ := rfl

@[simp] theorem castMap_rfl (e : ScMap c d) : castMap rfl e = e := rfl

theorem castForm_trans (h : c = c') (h' : c' = c'') {k : ℕ} (θ : ScForm c k) :
    castForm h' k (castForm h k θ) = castForm (h.trans h') k θ := by
  subst h h'; rfl

theorem castMap_trans (h : c = c') (h' : c' = c'') (e : ScMap c d) : castMap h' (castMap h e) = castMap (h.trans h') e := by
  subst h h'; rfl

theorem d_castForm (h : c = c') {k : ℕ} (θ : ScForm c k) : ScForm.d (castForm h k θ) = castForm h (k + 1) (ScForm.d θ) := by
  subst h; rfl

theorem d_castForm_eq_zero (h : c = c') {k : ℕ} {θ : ScForm c k} (hθ : ScForm.d θ = 0) : ScForm.d (castForm h k θ) = 0 := by
  rw [d_castForm, hθ, map_zero]

theorem castForm_pullback (h : c = c') (e : ScMap c d) {k : ℕ} (τ : ScForm d k) :
    castForm h k (e.pullback k τ) = (castMap h e).pullback k τ := by
  subst h; rfl

theorem toFun_castMap (h : c = c') (e : ScMap c d) : (castMap h e).toFun = e.toFun := by
  subst h; rfl

/-- The products of the pull-backs. -/
theorem castForm_mixedForm {m : ℕ} (h : c = c') (γ : ScMap c d') (p : Fin m → ScMap c d) {l : ℕ} {r : Fin m → ℕ} (n : ℕ)
    (β : ScForm d' l) (α : ∀ i, ScForm d (r i)) :
    castForm h n (mixedForm γ p n β α) = mixedForm (castMap h γ) (fun i => castMap h (p i)) n β α := by
  subst h; rfl

end Cast

/-! ## 2. Homeomorphisms of bundles over the identity -/

section Over

variable {Y Y' Z : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] {p : Y → Z} {p' : Y' → Z}
  {h : BundleHomeo p p'} {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'}

private lemma toStructure_castForm {b b' : PolyfoldClass Z} (E : b = b') {X : EP.{u}} {h1 : X.X.HasParacompactOrbitSpace}
    {h2 : X.X.IsZhou} {β β' : X.X.OrbitSpace ≃ₜ Z} (hβ : β = β') (hq : (⟦⟨X, h1, h2, β⟩⟧ : PolyfoldClass Z) = b)
    (hq' : (⟦⟨X, h1, h2, β'⟩⟧ : PolyfoldClass Z) = b') {k : ℕ} (θ : ScForm b k) :
    ScForm.toStructure _ hq' (castForm E k θ) = ScForm.toStructure _ hq θ := by
  subst E hβ; rfl

private lemma castMap_mk {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} {b b' : PolyfoldClass Z} (E : b = b') {X : EP.{u}}
    {h1 : X.X.HasParacompactOrbitSpace} {h2 : X.X.IsZhou} {β β' : X.X.OrbitSpace ≃ₜ Z} (hβ : β = β')
    (hp : (⟦⟨X, h1, h2, β⟩⟧ : PolyfoldClass Z) = b) (hp' : (⟦⟨X, h1, h2, β'⟩⟧ : PolyfoldClass Z) = b') {q : PolyfoldStructure W}
    (hq : (⟦q⟧ : PolyfoldClass W) = d) (φ : PSHom ⟨X, h1, h2, β⟩ q) (φ' : PSHom ⟨X, h1, h2, β'⟩ q) (hφ : φ'.gen = φ.gen) :
    castMap E (ScMap.mk _ hp q hq φ) = ScMap.mk _ hp' q hq φ' := by
  subst E hβ
  obtain rfl := PSHom.ext hφ
  rfl

private lemma trans_base (hb : ∀ z, h.base z = z) {X : Type u} [TopologicalSpace X] (e : X ≃ₜ Z) : e = e.trans h.base :=
  Homeomorph.ext fun x => (hb (e x)).symm

/-- **A form on `Z` gives corresponding forms** on two bundles over `Z`, for a homeomorphism of the bundles over the identity. -/
theorem isFormMap_castForm (hb : ∀ z, h.base z = z) {hc : h.bundleMap c = c'} (E : c.polyfold = c'.polyfold)
    {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) {k : ℕ} (θ : ScForm c.polyfold k) :
    BundleHomeo.IsFormMap hc S hS θ (castForm E k θ) :=
  toStructure_castForm E (trans_base hb S.γ) _ _ θ

/-- **Corresponding maps on `Z` are equal**, for a homeomorphism of the bundles over the identity. -/
theorem castMap_eq_of_isMapOver (hb : ∀ z, h.base z = z) {hc : h.bundleMap c = c'} (E : c.polyfold = c'.polyfold)
    {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} {e : ScMap c.polyfold d} {e' : ScMap c'.polyfold d}
    (H : BundleHomeo.IsMapOver hc e e') : castMap E e = e' := by
  obtain ⟨S, hS, q, hq, φ, φ', hφ, rfl, rfl⟩ := H
  exact castMap_mk E (trans_base hb S.γ) _ _ hq φ φ' hφ

end Over

/-! ## 3. The base polyfold and the maps on it -/

open GoodData GoodData.UniformizingDomain LiftedChart NodalSurface MarkedSurface

private lemma castMap_scMapTo {C C' : GCT.{u}} {F : Anafunctor.{u, v} C.toGroupoidStr C'.toGroupoidStr} {S : C.PolyfoldConstruction}
    {S' : C'.PolyfoldConstruction} {b : S.CoveringFamily} (b' : S'.CoveringFamily)
    (l : ∀ x : S.ModelObj b.Ψ, LocalLift F S' (b.Ψ x.1)) (hx : ∀ x : S.ModelObj b.Ψ, x.2 ∈ (l x).V)
    (hl : ∀ x x', (l x).IsContinuous (l x')) (hZ : S.IsZhou) (hZ' : S'.IsZhou)
    {W : Type u} [TopologicalSpace W] (e₀ : C'.toGroupoidStr.OrbitSpace ≃ₜ W) {f : C.toGroupoidStr.OrbitSpace → W}
    (hf : ∀ s, f (C.toGroupoidStr.π (F.base s)) = e₀ (C'.toGroupoidStr.π (F.obj s)))
    {c₁ c₂ : PolyfoldClass C.toGroupoidStr.OrbitSpace} (hc₁ : S.polyfoldClass hZ = c₁) (hc₂ : S.polyfoldClass hZ = c₂) (h : c₁ = c₂) :
    castMap h (Anafunctor.scMapTo b' l hx hl hZ hZ' e₀ hf hc₁) = Anafunctor.scMapTo b' l hx hl hZ hZ' e₀ hf hc₂ := by
  subst h hc₁; rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J J' : AlmostComplexStructure E Q}

/-- The products `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`. -/
theorem castForm_evGammaProduct {Z : Type 1} [TopologicalSpace Z] {c c' : PolyfoldClass Z} (h : c = c') {W : Type 1} [TopologicalSpace W]
    {b : PolyfoldClass W} (γ : ScMap c b) (ev : ScMap c (powClass E Q m)) (n : ℕ) {l : ℕ} (β : closedScForms b l) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    castForm h n (evGammaProduct Homeomorph.ulift Homeomorph.ulift γ ev n β α) =
      evGammaProduct Homeomorph.ulift Homeomorph.ulift (castMap h γ) (castMap h ev) n β α := by
  subst h; rfl

theorem d_evGammaProduct {Z : Type 1} [TopologicalSpace Z] {c : PolyfoldClass Z} {W : Type 1} [TopologicalSpace W]
    {b : PolyfoldClass W} (γ : ScMap c b) (ev : ScMap c (powClass E Q m)) (n : ℕ) {l : ℕ} (β : closedScForms b l) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    ScForm.d (evGammaProduct Homeomorph.ulift Homeomorph.ulift γ ev n β α) = 0 :=
  d_mixedForm γ (componentMap Homeomorph.ulift Homeomorph.ulift ev) n β fun i => closedToSc Homeomorph.ulift (d i) (α i)

section Base

variable [Nontrivial E] (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
  (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (A' : κ' → LiftedChart om m δ J')
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))

/-- **The base polyfold `Z_{g,m,A}`** is the same for two coverings and for two almost complex structures. -/
theorem gwBase_eq : gwBase h0 h1 g c D A hcov = gwBase h0 h1 g c D A' hcov' :=
  (polyfold_bundleOf _ _ _ _).trans (polyfold_bundleOf _ _ _ _).symm

/-- **The map `γ : Z_{g,m,A} → M̄_{g,m}`** is the same for two coverings and for two almost complex structures. -/
theorem castMap_gwGamma : castMap (gwBase_eq h0 h1 g c D A A' hcov hcov') (gwGamma h0 h1 hmono hlt g h3 c D A hcov) =
    gwGamma h0 h1 hmono hlt g h3 c D A' hcov' := by
  delta gwGamma typeGamma
  exact castMap_scMapTo _ _ _ _ _ _ _ _ _ _ _

/-- **The forms `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m`** are the same as soon as the evaluation maps are the same. -/
theorem castForm_gwGammaProduct
    (hev : castMap (gwBase_eq h0 h1 g c D A A' hcov hcov') (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) =
      typeEv h0 h1 g c D.metrizable_natTop A' hcov' (D.liftedTransitionsSmooth A'))
    (n : ℕ) {l : ℕ} (β : closedScForms (moduliBarClass .logarithmic g m) l) {d : Fin m → ℕ} (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    castForm (gwBase_eq h0 h1 g c D A A' hcov hcov') n (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n β α) =
      gwGammaProduct h0 h1 hmono hlt g h3 c D A' hcov' n β α := by
  refine (castForm_evGammaProduct _ _ _ n β α).trans ?_
  rw [hev, castMap_gwGamma]
  rfl

/-- `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` is closed. -/
theorem d_gwGammaProduct (n : ℕ) {l : ℕ} (β : closedScForms (moduliBarClass .logarithmic g m) l) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) : ScForm.d (gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov n β α) = 0 :=
  d_evGammaProduct _ _ n β α

end Base

/-! ## 4. Two coverings -/

section Subfamily

variable [Nontrivial E] (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (f : κ' → κ)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A (f i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (A (f i)).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A)

/-- **The inclusion of the model of a covering subfamily covers the identity of `Z_{g,m,A}`.** -/
theorem equivalenceHomeo_typeModelMap_base (z : (typeGCT hm h0 h1 g c).toGroupoidStr.OrbitSpace) :
    (equivalenceHomeo (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _
        (typeCover h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)))
      (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A hcov hs))
      (typeModelMap h0 h1 g c hm A f hcov hcov' hs) (equivalences_typeModelMap h0 h1 g c hm A f hcov hcov' hs)).base z = z := by
  obtain ⟨q, rfl⟩ := (g2cStructure (isZhou_type hm) (isEffective_type hm) _ _
        (typeCover h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j))).γ.surjective z
  obtain ⟨x, rfl⟩ := (typeModel h0 h1 g c hm (fun i => A (f i)) hcov' fun i j => hs (f i) (f j)).X.surjective_π q
  exact equivalenceHomeo_base _ _ _ _ _

end Subfamily

section Final

variable [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential) (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (h3 : 3 ≤ 2 * g + m)
  (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (A' : κ' → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hest' : ∀ i, (A' i).V.CRSectionEstimates (A' i).short)
  (hA : CoversSmoothPart hJ.isTame A) (hA' : CoversSmoothPart hJ.isTame A')

private lemma castMap_typeEv_of_comp {ι : Type} (B : ι → LiftedChart om m δ J) (f : κ → ι) (hf : (fun i => B (f i)) = A)
    (hcovB : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : ι) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x)))) :
    castMap (gwBase_eq h0 h1 g c D A B hcov hcovB) (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) =
      typeEv h0 h1 g c D.metrizable_natTop B hcovB (D.liftedTransitionsSmooth B) := by
  subst hf
  exact castMap_eq_of_isMapOver (equivalenceHomeo_typeModelMap_base h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B)) _
    (isMapOver_typeEv h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B))

/-- **The evaluation map** is the same for two coverings. -/
theorem castMap_typeEv_of_covers :
    castMap (gwBase_eq h0 h1 g c D A A' hcov hcov') (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) =
      typeEv h0 h1 g c D.metrizable_natTop A' hcov' (D.liftedTransitionsSmooth A') := by
  have e1 := castMap_typeEv_of_comp h0 h1 g c D A hcov (Sum.elim A A') Sum.inl rfl (covers_sum hcov)
  have e2 := castMap_typeEv_of_comp h0 h1 g c D A' hcov' (Sum.elim A A') Sum.inr rfl (covers_sum hcov)
  have e3 := congrArg (castMap (gwBase_eq h0 h1 g c D (Sum.elim A A') A' (covers_sum hcov) hcov')) (e1.trans e2.symm)
  rwa [castMap_trans, castMap_trans] at e3

include h213 hmono hlt in
private theorem canonicalInput_forms {n : ℕ} (hd : IsExpectedIndex m J g c n) :
    CanonicalInput_all (gwOrientation hJ h0 h1 g c D A hcov hest hA) n :=
  ⟨(g2cCR_theorem_1_11 (isZhou_type D.metrizable_natTop) (isEffective_type D.metrizable_natTop) _ _ _ _ _
    (type_crProps h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A) hest)).1,
    isIndexAt_gwSection h213 h0 h1 hmono hlt g c D A hcov hest hd rfl⟩

set_option maxHeartbeats 2000000 in -- the section and its orientation are unfolded
include h213 hmono hlt in
private theorem integral_eq_of_comp_closed {ι : Type} (B : ι → LiftedChart om m δ J) (f : κ → ι) (hf : (fun i => B (f i)) = A)
    (hcovB : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : ι) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
    (hestB : ∀ i, (B i).V.CRSectionEstimates (B i).short) (hAB : CoversSmoothPart hJ.isTame B) {k : ℕ}
    (hd : IsExpectedIndex m J g c (k + 1 : ℕ)) {P : OrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1 k}
    {R : OrientedPerturbation (gwSection h0 h1 g c D B hcovB hestB).1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k)
    (hR : R ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D B hcovB hestB hAB) k)
    {θ : ScForm (gwBase h0 h1 g c D A hcov) (k + 1)} (hθ : ScForm.d θ = 0) :
    P.integral θ = R.integral (castForm (gwBase_eq h0 h1 g c D A B hcov hcovB) (k + 1) θ) := by
  subst hf
  exact (subfamilyEquivalence h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B) hJ.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hAB hA hestB).integral_eq
    (type_bump h0 h1 g c D.metrizable_natTop B hcovB (D.liftedTransitionsSmooth B))
    (type_boundary h0 h1 g c D.metrizable_natTop B hcovB (D.liftedTransitionsSmooth B))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D B hcovB hestB)
    (canonicalInput_forms h213 hJ h0 h1 hmono hlt g c D B hcovB hestB hAB hd) hP hR
    (isFormMap_castForm (equivalenceHomeo_typeModelMap_base h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B)) _ _ θ)
    (d_castForm_eq_zero _ hθ)

set_option maxHeartbeats 2000000 in -- the section and its orientation are unfolded
include h213 hmono hlt in
private theorem count_eq_of_comp_closed {ι : Type} (B : ι → LiftedChart om m δ J) (f : κ → ι) (hf : (fun i => B (f i)) = A)
    (hcovB : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : ι) (x : (B i).V.Space), Nonempty (StableMap.Iso γ (fam (B i).hT (par x))))
    (hestB : ∀ i, (B i).V.CRSectionEstimates (B i).short) (hAB : CoversSmoothPart hJ.isTame B)
    (hd : IsExpectedIndex m J g c (0 : ℕ)) {P : PointOrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1}
    {R : PointOrientedPerturbation (gwSection h0 h1 g c D B hcovB hestB).1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA))
    (hR : R ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D B hcovB hestB hAB))
    {θ : ScForm (gwBase h0 h1 g c D A hcov) 0} (hθ : ScForm.d θ = 0) :
    P.count θ = R.count (castForm (gwBase_eq h0 h1 g c D A B hcov hcovB) 0 θ) := by
  subst hf
  exact (subfamilyEquivalence h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B) hJ.isTame
    (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hAB hA hestB).count_eq
    (type_bump h0 h1 g c D.metrizable_natTop B hcovB (D.liftedTransitionsSmooth B))
    (type_boundary h0 h1 g c D.metrizable_natTop B hcovB (D.liftedTransitionsSmooth B))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D B hcovB hestB)
    (canonicalInput_forms h213 hJ h0 h1 hmono hlt g c D B hcovB hestB hAB hd) hP hR
    (isFormMap_castForm (equivalenceHomeo_typeModelMap_base h0 h1 g c D.metrizable_natTop B f hcovB hcov (D.liftedTransitionsSmooth B)) _ _ θ)
    (d_castForm_eq_zero _ hθ)

include h213 hmono hlt in
/-- **The integral of a closed form `θ` on `Z_{g,m,A}` does not depend on the covering** (positive index):

`∫_{(S(∂̄_J, λ), ϑ)} θ = ∫_{(S(∂̄_J, λ'), ϑ')} θ`

for the sections `∂̄_J` of the bundles given by `A` and by `A'`, their complex orientations and all admissible perturbations. -/
theorem integral_eq_of_covers {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {P : OrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1 k} {P' : OrientedPerturbation (gwSection h0 h1 g c D A' hcov' hest').1 k}
    (hP : P ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA) k)
    (hP' : P' ∈ admissiblePerturbations (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') k)
    {θ : ScForm (gwBase h0 h1 g c D A hcov) (k + 1)} (hθ : ScForm.d θ = 0) :
    P.integral θ = P'.integral (castForm (gwBase_eq h0 h1 g c D A A' hcov hcov') (k + 1) θ) := by
  obtain ⟨R, hR⟩ := admissiblePerturbations_nonempty
    (type_bump h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest'))
    (canonicalInput_forms h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest') (coversSmoothPart_sum hA) hd)
  have e1 := integral_eq_of_comp_closed h213 hJ h0 h1 hmono hlt g c D A hcov hest hA (Sum.elim A A') Sum.inl rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP hR hθ
  have e2 := integral_eq_of_comp_closed h213 hJ h0 h1 hmono hlt g c D A' hcov' hest' hA' (Sum.elim A A') Sum.inr rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP' hR (d_castForm_eq_zero (gwBase_eq h0 h1 g c D A A' hcov hcov') hθ)
  rw [castForm_trans] at e2
  exact e1.trans e2.symm

include h213 hmono hlt in
/-- **The count of a closed function on `Z_{g,m,A}` does not depend on the covering** (index `0`). -/
theorem count_eq_of_covers (hd : IsExpectedIndex m J g c (0 : ℕ))
    {P : PointOrientedPerturbation (gwSection h0 h1 g c D A hcov hest).1} {P' : PointOrientedPerturbation (gwSection h0 h1 g c D A' hcov' hest').1}
    (hP : P ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A hcov hest hA))
    (hP' : P' ∈ admissiblePointPerturbations (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA'))
    {θ : ScForm (gwBase h0 h1 g c D A hcov) 0} (hθ : ScForm.d θ = 0) :
    P.count θ = P'.count (castForm (gwBase_eq h0 h1 g c D A A' hcov hcov') 0 θ) := by
  obtain ⟨R, hR⟩ := admissiblePointPerturbations_nonempty
    (type_bump h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (type_boundary h0 h1 g c D.metrizable_natTop (Sum.elim A A') (covers_sum hcov) (D.liftedTransitionsSmooth _))
    (compact_solutionSet_gwSection h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest'))
    (canonicalInput_forms h213 hJ h0 h1 hmono hlt g c D (Sum.elim A A') (covers_sum hcov) (estimates_sum hest hest') (coversSmoothPart_sum hA) hd)
  have e1 := count_eq_of_comp_closed h213 hJ h0 h1 hmono hlt g c D A hcov hest hA (Sum.elim A A') Sum.inl rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP hR hθ
  have e2 := count_eq_of_comp_closed h213 hJ h0 h1 hmono hlt g c D A' hcov' hest' hA' (Sum.elim A A') Sum.inr rfl (covers_sum hcov)
    (estimates_sum hest hest') (coversSmoothPart_sum hA) hd hP' hR (d_castForm_eq_zero (gwBase_eq h0 h1 g c D A A' hcov hcov') hθ)
  rw [castForm_trans] at e2
  exact e1.trans e2.symm

/-- **The multilinear map `H^*(Q)^m → H^*(M̄_{g,m})'` of Theorem 1.12 does not depend on the covering** (positive index). -/
theorem isGWPairing_unique_of_covers {k : ℕ} (hd : IsExpectedIndex m J g c (k + 1 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (hΦ : IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) k Φ)
    (hΦ' : IsGWPairing hmono hlt h3 (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') k Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α l β => ?_⟩
  refine Eq.trans ?_ (hΦ.integral_eq P hP d α l β)
  have h := integral_eq_of_covers (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A A' hcov hcov' hest hest' hA hA' hd hP hP'
    (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov (k + 1) β α)
  rw [castForm_gwGammaProduct h0 h1 hmono hlt g h3 c D A A' hcov hcov' (castMap_typeEv_of_covers h0 h1 g c D A A' hcov hcov')] at h
  exact h.symm

/-- **The multilinear map `H^*(Q)^m → H^*(M̄_{g,m})'` of Theorem 1.12 does not depend on the covering** (index `0`). -/
theorem isGWPairingZero_unique_of_covers (hd : IsExpectedIndex m J g c (0 : ℕ))
    {Φ Φ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (hΦ : IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A hcov hest hA) Φ)
    (hΦ' : IsGWPairingZero hmono hlt h3 (gwOrientation hJ h0 h1 g c D A' hcov' hest' hA') Φ') : Φ = Φ' := by
  obtain ⟨P, hP⟩ := hΦ.nonempty
  obtain ⟨P', hP'⟩ := hΦ'.nonempty
  refine hΦ'.unique Φ ⟨P', hP', fun d α l β => ?_⟩
  refine Eq.trans ?_ (hΦ.count_eq P hP d α l β)
  have h := count_eq_of_covers (theorem_2_13 Unit) hJ h0 h1 hmono hlt g c D A A' hcov hcov' hest hest' hA hA' hd hP hP'
    (d_gwGammaProduct h0 h1 hmono hlt g h3 c D A hcov 0 β α)
  rw [castForm_gwGammaProduct h0 h1 hmono hlt g h3 c D A A' hcov hcov' (castMap_typeEv_of_covers h0 h1 g c D A A' hcov hcov')] at h
  exact h.symm

end Final

end GWMemoir.General
