import GWMemoir.General.GromovWittenTheorem
import Polyfold.Examples.ConstantFormClosed

/-!
# Theorem 1.12 with homology classes of `M̄_{g,m}`

HWZ, *Applications of Polyfold Theory I*, Theorem 1.12 and Theorem 2.2.

The memoir writes `Ψ_{A,g,m}([α₁], …, [α_m]; τ) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for `τ ∈ H_*(M̄_{g,m}; ℝ)`.  In
`gromovWitten_theorem_1_12` the class `[β] ∈ H^*(M̄_{g,m}; ℝ)` takes the place of `PD(τ)`.  Here `V` is any real vector space with a linear map
`PD : V → H^*(M̄_{g,m}; ℝ)`, for instance the homology with the Poincaré duality map.  There is exactly one multilinear map
`Ψ_V : H^*(Q; ℝ)^m → Hom(V, ℝ)` with the formula above, for all compatible `J`, all coverings, all perturbations in general position and
all indices `d ∈ ℤ`; it is `Ψ ∘ PD`.

The class `PD(τ)` is a finite sum of classes of closed forms `β_l` of degree `l`, and the integral of the sum is the sum of the
integrals over the `β_l`.  That `PD` is an isomorphism is not used and not proved.

The second part shows that `M̄_{g,m}` is not empty for `g ≥ 0` and `2g + m ≥ 3`, a part of Theorem 2.2.  The sphere with `g` nodal pairs and
`m` marked points has the arithmetic genus `g`, and it is stable since it carries `2g + m ≥ 3` special points.  Hence the class
`1 ∈ H⁰(M̄_{g,m}; ℝ)` is not zero.

## Main definitions and results

* `nodalSphere`, `arithGenus_nodalSphere`: the sphere with `n` nodal pairs and its arithmetic genus;
* **`nonempty_typeSet`**, **`nonempty_moduliBar`**: the spaces of stable noded surfaces are not empty;
* `oneClass_ne_zero`, **`oneClass_moduliBar_ne_zero`**: the class `1` is not zero;
* `IsGromovWittenHomologyMap`: the integral formula with `PD(τ)`;
* `IsGromovWittenMap.homology`: `Ψ ∘ PD` satisfies it;
* **`existsUnique_isGromovWittenHomologyMap`**, **`gromovWitten_theorem_1_12_homology`**: Theorem 1.12 with homology classes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir.General

/-! ## 1. The spaces `M̄_{g,m}` are not empty -/

section Nonempty

private lemma infinite_sphere : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
  rw [← zetaS_symm_apply z, h, zetaS_symm_apply]

variable {n : ℕ} (e : Fin n × Bool ↪ S2)

private lemma nodePair_inj {i j : Fin n} {x : S2} (hi : x ∈ s(e (i, false), e (i, true))) (hj : x ∈ s(e (j, false), e (j, true))) : i = j := by
  rcases Sym2.mem_iff.1 hi with rfl | rfl <;> rcases Sym2.mem_iff.1 hj with h | h <;> exact (Prod.ext_iff.1 (e.injective h)).1

/-- **The sphere with `n` nodal pairs** `{p_i, q_i}`, all on the one component; its arithmetic genus is `n`. -/
def nodalSphere : NodalSurface 0 where
  S := S2
  j := jStd
  marked := ⟨fun i => i.elim0, fun i => i.elim0⟩
  nodes := range fun i : Fin n => s(e (i, false), e (i, true))
  finite_nodes := finite_range _
  not_diag := by
    rintro _ ⟨i, rfl⟩ h
    exact absurd (Prod.ext_iff.1 (e.injective (Sym2.mk_isDiag_iff.1 h))).2 (by simp)
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hi hj
    rw [nodePair_inj e hi hj]
  marked_not_nodal i := i.elim0
  connected := connectedSpace_quot _

lemma nodalPts_nodalSphere : nodalPts (nodalSphere e) = range e := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    rcases Sym2.mem_iff.1 h with rfl | rfl
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    cases b
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

lemma connectedComponent_nodalSphere (x : (nodalSphere e).S) : connectedComponent x = univ :=
  haveI : ConnectedSpace (nodalSphere e).S := (inferInstance : ConnectedSpace S2)
  PreconnectedSpace.connectedComponent_eq_univ x

/-- **The arithmetic genus of the sphere with `n` nodal pairs is `n`.** -/
theorem arithGenus_nodalSphere : (nodalSphere e).arithGenus = n := by
  classical
  have hsc : SimplyConnectedSpace S2 := p1so_simplyConnected
  have hc := connectedComponent_nodalSphere e
  haveI : Subsingleton (ConnectedComponents (nodalSphere e).S) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact ConnectedComponents.coe_eq_coe.2 ((hc a).trans (hc b).symm)
  have h0 : ∀ p : (nodalSphere e).S, NodalSurface.genusOf (connectedComponent p) (compBase (nodalSphere e) p) = 0 := fun p => by
    have h1 : SimplyConnectedSpace (connectedComponent p) := by
      rw [hc p]
      exact ((Homeomorph.Set.univ S2).toHomotopyEquiv.simplyConnectedSpace : SimplyConnectedSpace (univ : Set S2))
    have : Subsingleton (FundamentalGroup (connectedComponent p) (compBase (nodalSphere e) p)) := inferInstance
    have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent p) (compBase (nodalSphere e) p)))) :=
      (QuotientGroup.mk_surjective (s := commutator
        (FundamentalGroup (connectedComponent p) (compBase (nodalSphere e) p)))).subsingleton
    rw [NodalSurface.genusOf, Module.finrank_zero_of_subsingleton]
  have hn : (nodalSphere e).nodes.ncard = n := by
    have hi : Injective fun i : Fin n => s(e (i, false), e (i, true)) := fun i j h => by
      have h' : s(e (i, false), e (i, true)) = s(e (j, false), e (j, true)) := h
      exact nodePair_inj e (Sym2.mem_mk_left _ _) (h' ▸ Sym2.mem_mk_left _ _)
    change (range fun i : Fin n => s(e (i, false), e (i, true))).ncard = n
    rw [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin]
  rw [NodalSurface.arithGenus, hn]
  have : Unique (ConnectedComponents (nodalSphere e).S) :=
    { default := ConnectedComponents.mk (zeroS : S2), uniq := fun a => Subsingleton.elim _ _ }
  rw [finsum_unique]
  rw [show (NodalSurface.genusOf (connectedComponent (default : ConnectedComponents (nodalSphere e).S).out)
    ⟨(default : ConnectedComponents (nodalSphere e).S).out, mem_connectedComponent⟩) = 0 from
      h0 (default : ConnectedComponents (nodalSphere e).S).out]
  norm_num

variable {L : Type}

/-- **For `2g + m ≥ 3` there is a stable noded surface of arithmetic genus `g ≥ 0` with `m(l)` marked points with the label `l`** (the last
part of Theorem 2.2): the sphere with `g` nodal pairs and `m` marked points. -/
theorem nonempty_typeSet {g : ℤ} (hg : 0 ≤ g) {m : L → ℕ} (hm : (support m).Finite) (h : 3 ≤ 2 * g + ∑ᶠ l, (m l : ℤ)) :
    (typeSet g m).Nonempty := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  -- the marked points and the nodal points
  let S := hm.toFinset
  let I := Σ l : L, Fin (m l)
  have hS : ∀ l, Fin (m l) → l ∈ S := fun l i => hm.mem_toFinset.2 fun h0 => (Fin.cast h0 i).elim0
  have hI : Finite I := Finite.of_surjective (fun x : Σ l : S, Fin (m l) => (⟨x.1.1, x.2⟩ : I)) fun ⟨l, i⟩ => ⟨⟨⟨l, hS l i⟩, i⟩, rfl⟩
  have hcard : ∑ᶠ l, (m l : ℤ) = Nat.card I := by
    have h1 : Nat.card I = Nat.card (Σ l : S, Fin (m l)) := Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, hS x.1 x.2⟩, x.2⟩, invFun := fun x => ⟨x.1.1, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h2 : Nat.card (Σ l : S, Fin (m l)) = ∑ l : S, m l := by simp
    rw [h1, h2, finsum_eq_sum_of_support_subset (s := S) _ fun l hl => by
      simpa [S] using hl]
    push_cast
    exact (Finset.sum_coe_sort S fun l => (m l : ℤ)).symm
  have := infinite_sphere
  have hf : Finite (I ⊕ (Fin n × Bool)) := inferInstance
  let u : I ⊕ (Fin n × Bool) ↪ S2 := (Finite.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding S2))
  let e : Fin n × Bool ↪ S2 := Embedding.inr.trans u
  let α : MarkedSurface L := ⟨nodalSphere e, fun l => range fun i : Fin (m l) => u (Sum.inl ⟨l, i⟩)⟩
  have hmarks : α.marks = range (u ∘ Sum.inl) := by
    ext x
    refine mem_iUnion.trans ⟨?_, ?_⟩
    · rintro ⟨l, i, rfl⟩; exact ⟨⟨l, i⟩, rfl⟩
    · rintro ⟨⟨l, i⟩, rfl⟩; exact ⟨l, i, rfl⟩
  have hadm : α.Admissible := by
    refine ⟨?_, fun l l' hl => ?_, ?_⟩
    · rw [hmarks]; exact finite_range _
    · refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact hl (congrArg Sigma.fst (Sum.inl_injective (u.injective hj))).symm
    · rw [hmarks, show nodalPts α.X = range e from nodalPts_nodalSphere e]
      refine disjoint_left.2 ?_
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      exact Sum.inr_ne_inl (u.injective hj)
  have hZ : (α.marks ∪ nodalPts α.X) = range u := by
    rw [hmarks, show nodalPts α.X = range e from nodalPts_nodalSphere e]
    exact (Sum.range_eq u).symm
  have hZcard : 3 ≤ (range u).ncard := by
    rw [← image_univ, ncard_image_of_injective _ u.injective, ncard_univ, Nat.card_sum, Nat.card_prod, Nat.card_fin]
    have h2 : Nat.card Bool = 2 := by simp
    rw [hcard] at h
    rw [h2]
    omega
  have hst : α.IsStable := by
    refine MarkedSurface.isStable_of_components hadm fun x hx => ?_
    have hc : connectedComponent x = univ := connectedComponent_nodalSphere e x
    have hZ' : (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x = range u := by
      rw [hc, inter_univ]; exact hZ
    rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · have h1 : (range u).ncard ≤ 2 := (congrArg (fun Z : Set S2 => Z.ncard) hZ').symm.trans_le hx
      omega
    · have h1 : (range u).ncard = 0 := (congrArg (fun Z : Set S2 => Z.ncard) (hZ'.symm.trans hx)).trans (ncard_empty _)
      omega
  refine ⟨_, α, hadm, hst, rfl, arithGenus_nodalSphere e, fun l => ?_⟩
  change (range fun i : Fin (m l) => u (Sum.inl ⟨l, i⟩)).ncard = m l
  rw [← image_univ, ncard_image_of_injective _ fun i j hij => ?_, ncard_univ, Nat.card_fin]
  exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (u.injective hij))).2

/-- **`M̄_{g,m}` is not empty** for `g ≥ 0` and `2g + m ≥ 3`. -/
theorem nonempty_moduliBar {g : ℤ} {m : ℕ} (hg : 0 ≤ g) (h3 : 3 ≤ 2 * g + m) : Nonempty (ModuliBar g m) :=
  (nonempty_typeSet hg (toFinite _) (by rw [finsum_eq_sum_of_fintype]; simpa using h3)).to_subtype

end Nonempty

/-! ## 2. The class `1` -/

section One

open Polyfold Polyfold.PolyfoldClass

universe u

/-- **The class `1 ∈ H⁰(Z; ℝ)` of a nonempty space `Z` with a polyfold structure is not zero**: a representative of `0` in degree `0` is
the zero form, and the constant form `1` has the value `1` at a smooth point. -/
theorem oneClass_ne_zero {Z : Type u} [TopologicalSpace Z] [Nonempty Z] (c : PolyfoldClass Z) : oneClass c ≠ 0 := by
  intro h
  have h1 : scClassOf c 0 (closedOne c) = 0 := by
    have := DirectSum.of_injective (β := fun n => ScCohomology c n) 0
    apply this; rw [map_zero]; exact h
  have h2 : (closedOne c).1 = 0 := by
    have h3 := (scClassOf_eq_iff (α := closedOne c) (β := 0)).1 (by rw [h1, map_zero])
    simpa [exactScForms] using h3
  have h4 : epOne c.out.X = 0 := by
    have e : ScForm.toStructure c.out (Quotient.out_eq c) (scOne c) = epOne c.out.X := ScForm.toStructure_mk _ _ _
    rw [← e, show scOne c = 0 from h2]; exact ScForm.toStructure_zero _ _
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨x, -⟩ := GroupoidStr.surjective_π _ (c.out.β.symm z)
  have : Nonempty c.out.X.Obj := ⟨x⟩
  obtain ⟨p, hp⟩ := (Polyfold.MPolyfold.dense_smoothSet (P := c.out.X.X.PObj)).nonempty
  have h5 := congrArg (fun w => c.out.X.zeroFormEval w p) h4
  simp only [map_zero, Pi.zero_apply] at h5
  have h6 : c.out.X.zeroFormEval (epOne c.out.X) p = 1 := EP.zeroFormEval_constFormInfty (A := c.out.X) 1 hp
  rw [h6] at h5
  exact one_ne_zero h5

/-- **The class `1 ∈ H⁰(M̄_{g,m}; ℝ)` is not zero** for `g ≥ 0` and `2g + m ≥ 3`. -/
theorem oneClass_moduliBar_ne_zero (κ : GluingProfile) {g : ℤ} {m : ℕ} (hg : 0 ≤ g) (h3 : 3 ≤ 2 * g + m) :
    oneClass (moduliBarClass κ g m) ≠ 0 :=
  haveI := nonempty_moduliBar hg h3
  oneClass_ne_zero _

end One

/-! ## 3. The integral formula with homology classes -/

section Homology

open Filter TopologicalSpace Module CategoryTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open GoodData GoodData.UniformizingDomain LiftedChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] [Nontrivial E]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The Gromov–Witten map with homology classes**, for a linear map `PD : V → H^*(M̄_{g,m}; ℝ)`.  For all choices `(J, A)` as in
`IsGromovWittenMap` there are perturbations `λ` in general position, and for all of them
`Ψ_V([α₁], …, [α_m])(τ) = ∑_l ∫_{(S(∂̄_J, λ), ϑ)} γ^*β_l ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` whenever `PD(τ) = ∑_l [β_l]` with closed forms `β_l` of
degree `l`. -/
structure IsGromovWittenHomologyMap (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    (g : ℤ) (h3 : 3 ≤ 2 * g + m) (c : Module.Dual ℝ (DeRhamH2 E Q))
    (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m))
    (Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ)) : Prop where
  /-- Index `k + 1`: the values are the integrals over the oriented solution sets `S(∂̄_J, λ)`. -/
  integral : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A) (k : ℕ),
    IsExpectedIndex m J g c (k + 1 : ℕ) →
      (canonicalPerturbations (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA) k).Nonempty ∧
      ∀ P ∈ canonicalPerturbations (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA) k,
        ∀ (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) (τ : V) (s : Finset ℕ)
          (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
          Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) τ =
            ∑ l ∈ s, P.integral (gwGammaProduct h0 h1 hmono hlt g h3 c (gwPolyfoldData h0 hmono hlt) A hcov (k + 1) (β l) α)
  /-- Index `0`: the values are the weighted signed counts over the finite sets `S(∂̄_J, λ)`. -/
  count : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (hA : CoversSmoothPart hJ.isTame A),
    IsExpectedIndex m J g c (0 : ℕ) →
      (canonicalPointPerturbations (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA)).Nonempty ∧
      ∀ P ∈ canonicalPointPerturbations (gwOrientation hJ h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest hA),
        ∀ (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) (τ : V) (s : Finset ℕ)
          (β : ∀ l, closedScForms (moduliBarClass .logarithmic g m) l), PD τ = ∑ l ∈ s, totalScClass _ l (β l) →
          Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) τ =
            ∑ l ∈ s, P.count (gwGammaProduct h0 h1 hmono hlt g h3 c (gwPolyfoldData h0 hmono hlt) A hcov 0 (β l) α)
  /-- Negative index: the solution sets `S(∂̄_J, λ)` are empty, and `Ψ_V = 0`. -/
  negative : ∀ (J : AlmostComplexStructure E Q) (hJ : IsCompatible om J) (κ : Type) (A : κ → LiftedChart om m δ J)
    (hcov : CoversStableMaps A) (hest : ∀ i, (A i).V.CRSectionEstimates (A i).short) (_ : CoversSmoothPart hJ.isTame A) (d : ℤ),
    IsExpectedIndex m J g c d → d < 0 → HasEmptyPerturbations (gwSection h0 h1 g c (gwPolyfoldData h0 hmono hlt) A hcov hest) ∧ Ψ = 0

variable {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {hmono : StrictMono δ} {hlt : ∀ n, δ n < 2 * Real.pi}
  {g : ℤ} {h3 : 3 ≤ 2 * g + m} {c : Module.Dual ℝ (DeRhamH2 E Q)}

private lemma multilinear_ext_hom {Ψ Ψ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ)}
    (h : ∀ (d : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (d i)) (τ : V),
      Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ = Ψ' (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (d i) (α i)) τ) : Ψ = Ψ' := by
  refine MultilinearMap.ext fun v => LinearMap.ext fun τ => ?_
  have key : (LinearMap.applyₗ τ).compMultilinearMap Ψ = (LinearMap.applyₗ τ).compMultilinearMap Ψ' :=
    multilinear_ext_deRham fun d α => h d α τ
  exact congrArg (fun f => f v) key

/-- **`Ψ ∘ PD` is a Gromov–Witten map with homology classes.** -/
theorem IsGromovWittenMap.homology {Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q)
      (TotalScCohomology (moduliBarClass .logarithmic g m) →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Ψ) (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)) :
    IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD ((LinearMap.lcomp ℝ ℝ PD).compMultilinearMap Ψ) where
  integral J hJ κ A hcov hest hA k hd := by
    have h' := h.integral J hJ κ A hcov hest hA k hd
    refine ⟨h'.nonempty.mono admissiblePerturbations_subset, fun P hP a α τ s β hτ => ?_⟩
    change Ψ _ (PD τ) = _
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => (h'.integral_eq_all P hP a α l (β l)).symm
  count J hJ κ A hcov hest hA hd := by
    have h' := h.count J hJ κ A hcov hest hA hd
    refine ⟨h'.nonempty.mono admissiblePointPerturbations_subset, fun P hP a α τ s β hτ => ?_⟩
    change Ψ _ (PD τ) = _
    rw [hτ, map_sum]
    exact Finset.sum_congr rfl fun l _ => (h'.count_eq_all P hP a α l (β l)).symm
  negative J hJ κ A hcov hest hA d hd hneg := by
    obtain ⟨h', rfl⟩ := h.negative J hJ κ A hcov hest hA d hd hneg
    exact ⟨h', MultilinearMap.ext fun _ => LinearMap.ext fun _ => rfl⟩

/-- **The integral formula determines the map.** -/
theorem IsGromovWittenHomologyMap.unique {PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)}
    {Ψ Ψ' : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ)}
    (h : IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD Ψ)
    (h' : IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD Ψ') {d : ℤ} (hd : IsGromovWittenIndex om m g c d) : Ψ = Ψ' := by
  obtain ⟨J, hJ⟩ := exists_isCompatible om
  obtain ⟨κ, -, A, hcov, hest, hA⟩ := exists_gwChoices (m := m) (h0 := h0) (hmono := hmono) (hlt := hlt) hJ
  rcases lt_or_ge d 0 with hd0 | hd0
  · rw [(h.negative J hJ κ A hcov hest hA d (hd J hJ) hd0).2, (h'.negative J hJ κ A hcov hest hA d (hd J hJ) hd0).2]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
    refine multilinear_ext_hom fun a α τ => ?_
    obtain ⟨s, β, hτ⟩ := exists_eq_sum_totalScClass (PD τ)
    rcases n with _ | k
    · obtain ⟨⟨P, hP⟩, e⟩ := h.count J hJ κ A hcov hest hA (hd J hJ)
      exact (e P hP a α τ s β hτ).trans ((h'.count J hJ κ A hcov hest hA (hd J hJ)).2 P hP a α τ s β hτ).symm
    · obtain ⟨⟨P, hP⟩, e⟩ := h.integral J hJ κ A hcov hest hA k (hd J hJ)
      exact (e P hP a α τ s β hτ).trans ((h'.integral J hJ κ A hcov hest hA k (hd J hJ)).2 P hP a α τ s β hτ).symm

variable (h0 h1 hmono hlt g h3 c)

/-- **There is exactly one Gromov–Witten map with homology classes**, for every linear map `PD : V → H^*(M̄_{g,m}; ℝ)` and every index
`d ∈ ℤ`. -/
theorem existsUnique_isGromovWittenHomologyMap {d : ℤ} (hd : IsGromovWittenIndex om m g c d)
    (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)) :
    ∃! Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD Ψ := by
  obtain ⟨J, hJ⟩ := exists_isCompatible om
  obtain ⟨Ψ, h, -⟩ := existsUnique_isGromovWittenMap h0 h1 hmono hlt g h3 c hJ (hd J hJ)
  exact ⟨_, h.homology PD, fun Ψ' h' => h'.unique (h.homology PD) hd⟩

/-- **Memoir Theorem 1.12 with homology classes of `M̄_{g,m}`.**  Let `PD : V → H^*(M̄_{g,m}; ℝ)` be a linear map.  There is exactly one
multilinear map `Ψ_V : H^*(Q; ℝ)^m → Hom(V, ℝ)` with
`Ψ_V([α₁], …, [α_m])(τ) = ∫_{(S(∂̄_J, λ), ϑ)} γ^*PD(τ) ∧ ev₁^*α₁ ∧ … ∧ ev_m^*α_m` for all compatible `J`, all coverings and all perturbations in
general position (`IsGromovWittenHomologyMap`).  It is `Ψ ∘ PD` for the map `Ψ` of `gromovWitten_theorem_1_12`; it vanishes if
`deg PD(τ) + ∑ deg α_i ≠ d`; and it is super-symmetric: if `PD(τ')` is the class `PD(τ)` with the marked points `i`, `i + 1` exchanged, then
exchanging `α_i`, `α_{i+1}` and replacing `τ` by `τ'` multiplies the value by `(-1)^{deg α_i deg α_{i+1}}`. -/
theorem gromovWitten_theorem_1_12_homology {d : ℤ} (hd : IsGromovWittenIndex om m g c d)
    (PD : V →ₗ[ℝ] TotalScCohomology (moduliBarClass .logarithmic g m)) :
    ∃ Ψ : MultilinearMap ℝ (fun _ : Fin m => TotalDeRham 𝓘(ℝ, E) Q) (V →ₗ[ℝ] ℝ),
      -- the integral formula determines the map
      IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD Ψ ∧
      (∀ Ψ', IsGromovWittenHomologyMap (om := om) h0 h1 hmono hlt g h3 c PD Ψ' → Ψ' = Ψ) ∧
      -- the composition with `PD`
      (∀ Φ, IsGromovWittenMap (om := om) h0 h1 hmono hlt g h3 c Φ → ∀ x τ, Ψ x τ = Φ x (PD τ)) ∧
      -- the degrees
      (∀ (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) (l : ℕ) (β : closedScForms (moduliBarClass .logarithmic g m) l) (τ : V),
        PD τ = totalScClass _ l β → ((l + ∑ i, a i : ℕ) : ℤ) ≠ d → Ψ (fun i => totalDeRhamClass 𝓘(ℝ, E) Q (a i) (α i)) τ = 0) ∧
      -- super-symmetry
      ∀ (i : ℕ) (hi : i + 1 < m) (a : Fin m → ℕ) (α : ∀ i, closedForms 𝓘(ℝ, E) Q (a i)) (τ τ' : V),
        let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
        PD τ' = renumberClass g σ (PD τ) →
        Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a j) (α j)) τ = (-1 : ℝ) ^ (a ⟨i, by omega⟩ * a ⟨i + 1, hi⟩) *
          Ψ (fun j => totalDeRhamClass 𝓘(ℝ, E) Q (a (σ j)) (α (σ j))) τ' := by
  obtain ⟨-, Φ, h, hu, hdeg, hsym⟩ := gromovWitten_theorem_1_12 h0 h1 hmono hlt g h3 c hd
  refine ⟨(LinearMap.lcomp ℝ ℝ PD).compMultilinearMap Φ, h.homology PD, fun Ψ' h' => h'.unique (h.homology PD) hd,
    fun Φ' h' x τ => ?_, fun a α l β τ hτ hne => ?_, ?_⟩
  · rw [hu Φ' h']; rfl
  · change Φ _ (PD τ) = 0
    rw [hτ]; exact hdeg a α l β hne
  · intro i hi a α τ τ' σ hτ
    change Φ _ (PD τ) = _ * Φ _ (PD τ')
    rw [hτ]; exact (hsym i hi a α).1 (PD τ)

end Homology

end GWMemoir.General
