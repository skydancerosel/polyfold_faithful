import GWMemoir.General.OrientationNaturalRenumbering
import GWMemoir.General.IndependenceForms
import GWMemoir.General.JFamilyEvaluation

/-!
# The evaluation maps and the renumbering of the marked points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4,
Theorem 1.12 (the symmetry of the invariants in the marked points).

For a permutation `σ` the stable map `α^σ` has the marked points `z_{σ(1)}, …, z_{σ(m)}`; hence `ev_j(α^σ) = ev_{σ(j)}(α)`.  The strong
bundle equivalence between the models for the families `A_i` and `A_i^σ` therefore carries `ev_{σ(j)}^*τ` to `ev_j^*τ`, and, if `σ`
exchanges `i` and `i + 1`, the form `γ^*β ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for `A^σ` corresponds, up to the sign
`(-1)^{deg α_i deg α_{i+1}}`, to the product for `A` in which `α_i` and `α_{i+1}` are exchanged.

## Main results

* `BundleHomeo.isFormMap_iff`: forms correspond if one is the pull-back of the other; **`BundleHomeo.isFormMap_mixedForm`**: products of
  corresponding forms correspond;
* `isMapOver_typeEv_permuted`, **`RenumberingFunctor.isMapOver_ev`**: the evaluation maps for `A` and `A^σ` correspond up to the
  permutation of the factors of `Q^m`; `isFormMap_component`: their components;
* **`isFormMap_evGammaProduct_swap`**: the products with two factors exchanged.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc
open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure
open Polyfold.GCT Polyfold.GCT.VectorBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GWMemoir GoodData GoodData.UniformizingDomain

universe u

/-! ## 1. Products of corresponding forms -/

section Product

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'} {h : BundleHomeo p p'} {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'}

/-- The homeomorphism of the bases as an sc-smooth map `Z → Z'`. -/
def BundleHomeo.baseMap (hc : h.bundleMap c = c') (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c) :
    ScMap c.polyfold c'.polyfold :=
  ScMap.mk S.toPolyfoldStructure (toPolyfoldStructure_mem hS) (h.structureMap S).toPolyfoldStructure
    (BundleHomeo.toPolyfoldStructure_map_mem hc hS) ⟨h.base, 𝟙 _, funext fun q => (congrArg (fun q => h.base (S.γ q)) (congrFun (orbitMap_id _) q)).symm⟩

/-- **Two forms correspond if and only if one is the pull-back of the other** by the homeomorphism of the bases. -/
theorem BundleHomeo.isFormMap_iff (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) {k : ℕ}
    {θ : ScForm c.polyfold k} {θ' : ScForm c'.polyfold k} :
    BundleHomeo.IsFormMap hc S hS θ θ' ↔ (BundleHomeo.baseMap hc S hS).pullback k θ' = θ := by
  have h1 : (BundleHomeo.baseMap hc S hS).pullback k θ' = ScForm.mk S.toPolyfoldStructure (toPolyfoldStructure_mem hS)
      (ScForm.toStructure (h.structureMap S).toPolyfoldStructure (BundleHomeo.toPolyfoldStructure_map_mem hc hS) θ') := by
    conv_lhs => rw [← ScForm.mk_toStructure _ (BundleHomeo.toPolyfoldStructure_map_mem hc hS) θ']
    unfold BundleHomeo.baseMap
    rw [ScMap.pullback_mk]
    congr 1
    exact LinearMap.congr_fun (formsPullback_id _ _) _
  rw [h1]
  constructor
  · intro H
    exact (congrArg (ScForm.mk S.toPolyfoldStructure (toPolyfoldStructure_mem hS)) H).trans (ScForm.mk_toStructure _ _ θ)
  · intro H
    rw [← H]
    unfold BundleHomeo.IsFormMap
    exact (ScForm.toStructure_mk S.toPolyfoldStructure (toPolyfoldStructure_mem hS) _).symm

variable {W W' W₁ W₁' : Type u} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace W₁] [TopologicalSpace W₁']
  {b : PolyfoldClass W} {b' : PolyfoldClass W'} {b₁ : PolyfoldClass W₁} {b₁' : PolyfoldClass W₁'} {m l : ℕ} {d : Fin m → ℕ}

/-- **The products `γ^*β ∧ p₁^*α₁ ∧ … ∧ p_m^*α_m` correspond** if the factors correspond. -/
theorem BundleHomeo.isFormMap_mixedForm (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c)
    {γ : ScMap c.polyfold b'} {q : Fin m → ScMap c.polyfold b} {γ₁ : ScMap c'.polyfold b₁'} {q₁ : Fin m → ScMap c'.polyfold b₁}
    {β : ScForm b' l} {β₁ : ScForm b₁' l} {α : ∀ i, ScForm b (d i)} {α₁ : ∀ i, ScForm b₁ (d i)}
    (hγ : BundleHomeo.IsFormMap hc S hS (γ.pullback l β) (γ₁.pullback l β₁))
    (hq : ∀ i, BundleHomeo.IsFormMap hc S hS ((q i).pullback (d i) (α i)) ((q₁ i).pullback (d i) (α₁ i))) (n : ℕ) :
    BundleHomeo.IsFormMap hc S hS (mixedForm γ q n β α) (mixedForm γ₁ q₁ n β₁ α₁) := by
  rw [BundleHomeo.isFormMap_iff] at hγ ⊢
  simp only [BundleHomeo.isFormMap_iff] at hq
  unfold mixedForm
  rw [← formPart_pullbackForms, map_mul, productMultilinear_apply, productMultilinear_apply, pullbackForms_prod_ofFn]
  simp only [pullbackForms_ofForm, hγ, hq]

end Product


/-! ## 2. The evaluation maps -/

section Trivial

variable {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']

/-- **Maps to a manifold followed by a map of manifolds**: if `f' ∘ ψ = s ∘ f` on the objects, the generalized maps given by `s ∘ f` and
`f'` correspond. -/
theorem toTrivialPSHom_comp_gen_eq {X X' : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace X']
    [T2Space X'] [ParacompactSpace X'] {P : MPolyfold X} {P' : MPolyfold X'}
    {r : PolyfoldStructure Z} {r' : PolyfoldStructure Z'} (ψ : r.X ⟶ r'.X) {f : r.X.Obj → X} {f' : r'.X.Obj → X'} {s : X → X'}
    (hf : r.X.X.PObj.IsScSmoothMap P f) (hinv : ∀ φ : r.X.Mor, f (r.X.X.src φ) = f (r.X.X.tgt φ)) {F : Z → X}
    (hF : ∀ x, F (r.β (r.X.X.π x)) = f x) (hs : P.IsScSmoothMap P' s)
    (hinvs : ∀ φ : (trivialStructure P).X.Mor, s ((trivialStructure P).X.X.src φ) = s ((trivialStructure P).X.X.tgt φ)) {S : X → X'}
    (hS : ∀ x, S ((trivialStructure P).β ((trivialStructure P).X.X.π x)) = s x) (hf' : r'.X.X.PObj.IsScSmoothMap P' f')
    (hinv' : ∀ φ : r'.X.Mor, f' (r'.X.X.src φ) = f' (r'.X.X.tgt φ)) {F' : Z' → X'}
    (hF' : ∀ x, F' (r'.β (r'.X.X.π x)) = f' x) (h : ∀ x, f' (EpFunctor.toGroupoidFunctor ψ |>.obj x) = s (f x)) :
    ((toTrivialPSHom r P hf hinv hF).comp (toTrivialPSHom (trivialStructure P) P' hs hinvs hS)).gen =
      localizationFunctor.map ψ ≫ (toTrivialPSHom r' P' hf' hinv' hF').gen := by
  refine (localizationFunctor.map_comp (show r.X ⟶ EP.mk X X (EpGroupoid.trivial P) from toTrivialFunctor r P hf hinv)
    (show EP.mk X X (EpGroupoid.trivial P) ⟶ EP.mk X' X' (EpGroupoid.trivial P') from
      toTrivialFunctor (trivialStructure P) P' hs hinvs)).symm.trans (Eq.trans ?_ (localizationFunctor.map_comp ψ
    (show r'.X ⟶ EP.mk X' X' (EpGroupoid.trivial P') from toTrivialFunctor r' P' hf' hinv')))
  refine congrArg localizationFunctor.map (EpFunctor.ext (funext fun x => (h x).symm) (funext fun φ => ?_))
  exact (h _).symm.trans (congrArg f' ((EpFunctor.toGroupoidFunctor ψ).src_mor φ).symm)

end Trivial

section Evaluation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J J' : AlmostComplexStructure E Q}
  (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (c : Module.Dual ℝ (DeRhamH2 E Q))
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ κ' : Type} (A : κ → LiftedChart om m δ J) (A' : κ' → LiftedChart om m δ J')
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ') (x : (A' i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A' i).hT (par x))))
  (hs : LiftedTransitionsSmooth TD A) (hs' : LiftedTransitionsSmooth TD A')
  (Ψ : typeModel h0 h1 g c hm A hcov hs ⟶ typeModel h0 h1 g c hm A' hcov' hs') (hΨ : SEP.equivalences Ψ)
  (σ : Equiv.Perm (Fin m))

/-- **The evaluation maps correspond up to the permutation of the factors of `Q^m`**, under an equivalence with
`ev_j(ψ(x)) = ev_{σ(j)}(x)`. -/
theorem isMapOver_typeEv_permuted
    (h : ∀ x j, typeModelEv h0 h1 g c hm A' hcov' hs' ((SEP.Hom.ϕ Ψ).obj x) j = typeModelEv h0 h1 g c hm A hcov hs x (σ j)) :
    BundleHomeo.IsMapOver (bundleMap_equivalenceHomeo (Ψ := Ψ) (hΨ := hΨ)
        (S := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A hcov hs))
        (S' := g2cStructure (isZhou_type hm) (isEffective_type hm) _ _ (typeCover h0 h1 g c hm A' hcov' hs')) rfl rfl)
      (ScMap.comp (manifoldClass_isEffective Homeomorph.ulift) (typeEv h0 h1 g c hm A hcov hs) (factorPerm Homeomorph.ulift σ))
      (typeEv h0 h1 g c hm A' hcov' hs') := by
  have e : ScMap.comp (manifoldClass_isEffective Homeomorph.ulift) (typeEv h0 h1 g c hm A hcov hs)
      (factorPerm Homeomorph.ulift σ) = _ :=
    ScMap.comp_mk (manifoldClass_isEffective Homeomorph.ulift) _ _ _ rfl _ rfl (toTrivialPSHom _ _ _ _ _) (toTrivialPSHom _ _ _ _ _)
  refine Eq.mpr (congrArg (fun a => BundleHomeo.IsMapOver _ a _) e) ?_
  refine isMapOver_equivalenceHomeo _ _ _ _ rfl rfl rfl ((toTrivialPSHom _ _ _ _ _).comp (toTrivialPSHom _ _ _ _ _)) (toTrivialPSHom _ _ _ _ _) ?_
  exact toTrivialPSHom_comp_gen_eq _ _ _ _ _ _ _ _ _ _ fun x => congrArg ULift.up (funext fun j => h x j)

end Evaluation


/-! ## 3. The components -/

section Component

variable {Y Z Y' Z' : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'} {h : BundleHomeo p p'} {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] {m : ℕ}
  {σ : Equiv.Perm (Fin m)} {ev : ScMap c.polyfold (powClass E Q m)} {ev' : ScMap c'.polyfold (powClass E Q m)}

/-- If `ev'` corresponds to `(w_j) ↦ (w_{σ(j)})` after `ev`, then `ev'_i^*τ` corresponds to `ev_{σ(i)}^*τ`. -/
theorem isFormMap_component (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c)
    (H : BundleHomeo.IsMapOver hc (ScMap.comp (manifoldClass_isEffective Homeomorph.ulift) ev (factorPerm Homeomorph.ulift σ)) ev')
    (i : Fin m) {k : ℕ} (τ : smoothForms 𝓘(ℝ, E) Q k) :
    BundleHomeo.IsFormMap hc S hS
      ((componentMap Homeomorph.ulift Homeomorph.ulift ev (σ i)).pullback k (toScFormₗ Homeomorph.ulift k τ))
      ((componentMap Homeomorph.ulift Homeomorph.ulift ev' i).pullback k (toScFormₗ Homeomorph.ulift k τ)) := by
  have h1 := H.isFormMap hS ((projScMap (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift Homeomorph.ulift i).pullback k (toScFormₗ Homeomorph.ulift k τ))
  unfold componentMap
  rw [ScMap.pullback_comp, ScMap.pullback_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [ScMap.pullback_comp, LinearMap.comp_apply, pullback_projScMap, pullback_factorPerm_projectionForm] at h1
  rw [pullback_projScMap, pullback_projScMap]
  exact h1

variable {W W' : Type 1} [TopologicalSpace W] [TopologicalSpace W'] {b : PolyfoldClass W} {b' : PolyfoldClass W'}
  {γ : ScMap c.polyfold b} {γ' : ScMap c'.polyfold b'}

/-- **The product for `ev'` corresponds to the product for `ev` with two factors exchanged**, up to the sign, if `σ` is the exchange of
`i` and `i + 1`. -/
theorem isFormMap_evGammaProduct_swap (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) (i : ℕ)
    (hi : i + 1 < m) (hσ : σ = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)
    (H : BundleHomeo.IsMapOver hc (ScMap.comp (manifoldClass_isEffective Homeomorph.ulift) ev (factorPerm Homeomorph.ulift σ)) ev')
    {l : ℕ} {β : closedScForms b l} {β' : closedScForms b' l}
    (hγ : BundleHomeo.IsFormMap hc S hS (γ.pullback l β.1) (γ'.pullback l β'.1)) (n : ℕ) {d : Fin m → ℕ}
    (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) :
    BundleHomeo.IsFormMap hc S hS (((-1 : ℝ) ^ (d ⟨i, by omega⟩ * d ⟨i + 1, hi⟩)) • evGammaProduct Homeomorph.ulift Homeomorph.ulift γ ev n β
        fun j => α (σ j)) (evGammaProduct Homeomorph.ulift Homeomorph.ulift γ' ev' n β' α) := by
  have h1 := BundleHomeo.isFormMap_mixedForm hc hS hγ (fun j => isFormMap_component hc hS H j (α j).1) n
  subst hσ
  rw [mixedForm_swap γ _ n _ _ i hi] at h1
  simp only [Equiv.swap_apply_self] at h1
  exact h1

end Component

/-! ## 4. The invariants -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  (hJ : IsCompatible om J) (h0 : 0 < δ 0)
  (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) (g : ℤ) (h3 : 3 ≤ 2 * g + m)
  (c : Module.Dual ℝ (DeRhamH2 E Q)) (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ))
  {κ : Type} (A : κ → LiftedChart om m δ J)
  (hcov : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (A i).V.Space),
    Nonempty (StableMap.Iso γ (fam (A i).hT (par x))))
  (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short)
  (hA : CoversSmoothPart hJ.isTame A)

/-- The values at the marked points for the object given by the parameter `q` of the family `A_i`. -/
theorem typeModelEv_typeModelObj {TD : (goodUniformizers om m δ).TransitionData}
    {hB : (goodUniformizers om m δ).HasClassUniformizers} {hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB)} {hs : LiftedTransitionsSmooth TD A} (i : TypeIndex h0 h1 g c hm A)
    (q : (A i.1).V.Space) (j : Fin m) :
    typeModelEv h0 h1 g c hm A hcov hs (typeModelObj h0 h1 g c hm A hcov hs i q) j =
      (fam (A i.1).hT (par q)).u ((fam (A i.1).hT (par q)).dom.marked j) := rfl

/-- The evaluation of `A^σ` after the functor: `ev_j(ψ(x)) = ev_{σ(j)}(x)`. -/
theorem RenumberingFunctor.typeModelEv_eq {σ : Equiv.Perm (Fin m)} {TD : (goodUniformizers om m δ).TransitionData}
    {hB : (goodUniformizers om m δ).HasClassUniformizers} {hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB)} {hcov' : ∀ γ : StableMap om m 3 (δ 0), ∃ (i : κ) (x : (permutedChart σ (A i)).V.Space),
    Nonempty (StableMap.Iso γ (fam (permutedChart σ (A i)).hT (par x)))}
    {hs : LiftedTransitionsSmooth TD A} {hs' : LiftedTransitionsSmooth TD fun i => permutedChart σ (A i)}
    (R : RenumberingFunctor σ h0 h1 g c hm A hcov hcov' hs hs') (x) (j : Fin m) :
    typeModelEv h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' ((SEP.Hom.ϕ R.Ψ).obj x) j =
      typeModelEv h0 h1 g c hm A hcov hs x (σ j) := by
  obtain ⟨⟨i⟩, q⟩ := x
  refine (congrArg (fun y => typeModelEv h0 h1 g c hm (fun i => permutedChart σ (A i)) hcov' hs' y j) (R.obj i q)).trans ?_
  refine (typeModelEv_typeModelObj h0 h1 g c (fun i => permutedChart σ (A i)) hcov' ⟨i.1, R.hι i⟩ (permutedPoint σ (A i.1) q) j).trans ?_
  refine Eq.trans ?_ (typeModelEv_typeModelObj h0 h1 g c A hcov i q (σ j)).symm
  exact congrArg (fun γ : StableMap om m 3 (δ 0) => γ.u (γ.dom.marked j)) (fam_permutedPoint σ (A i.1) q)

section Sigma

variable {h0 h1 g c D A hcov} {σ : Equiv.Perm (Fin m)}
  (R : RenumberingFunctor σ h0 h1 g c D.metrizable_natTop A hcov (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth A)
    (D.liftedTransitionsSmooth fun j => permutedChart σ (A j)))

/-- **The evaluation maps for `A` and `A^σ` correspond up to the permutation of the factors of `Q^m`.** -/
theorem RenumberingFunctor.isMapOver_ev : BundleHomeo.IsMapOver
    (renumberingEquivalence R hJ.isTame (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) hA (coversSmoothPart_permutedChart σ hA) hest
      fun i => estimates_permutedChart σ (hest i)).bundleMap
    (ScMap.comp (manifoldClass_isEffective Homeomorph.ulift)
      (typeEv h0 h1 g c D.metrizable_natTop A hcov (D.liftedTransitionsSmooth A)) (factorPerm Homeomorph.ulift σ))
    (typeEv h0 h1 g c D.metrizable_natTop (fun j => permutedChart σ (A j)) (covers_permutedChart σ hcov) (D.liftedTransitionsSmooth _)) :=
  isMapOver_typeEv_permuted h0 h1 g c D.metrizable_natTop A (fun j => permutedChart σ (A j))
    hcov (covers_permutedChart _ hcov) (D.liftedTransitionsSmooth A) (D.liftedTransitionsSmooth _) R.Ψ R.isEquivalence _
    (R.typeModelEv_eq h0 h1 g c A hcov)

end Sigma

end Main

end GWMemoir.General
