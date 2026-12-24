import GWMemoir.General.OrientationTangent
import GWMemoir.General.IndexFormula
import GWMemoir.General.IndexVectorFields
import GWMemoir.General.GoodFamilyClass

/-!
# The index of the filled section at the centre of a good family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11), §4.4, Proposition 2.5.

Let `D` be good data centred at a stable map `α = (S, j, M, D, u)` with stabilization `Σ`.  The linearization of the filled
section at the centre is defined on `ℂ^{#D} ⊕ E ⊕ E_u`; on `E_u` it is the linearized Cauchy–Riemann operator `D_u`,
restricted to the sections with values in `H_{u(z)}` at the points `z ∈ Σ`, a subspace of codimension `2 #Σ`.  Hence

  `ind D f̂(0) = 2 #D + 2 dim_ℂ E + ind D_u - 2 #Σ`.

With `dim_ℂ E = 3g - 3 + #M + #Σ - #D` and `ind D_u = 2 c₁(A) + dim_ℝ Q · (1 - g)` this is
`2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2 #M`.

* `linIndex_of_injective`, `fredholmIndex_comp_of_finite_codim`: restriction to a subspace of finite codimension;
* `GoodData.finrank_quotient_incE`: the codimension of `E_u`; `GoodData.finrank_quotient_etaInc`;
* **`GoodData.fredholmIndex_fill`**: the first formula;
* `IsExpectedIndex`, **`GoodData.fredholmIndex_fill_eq`**: the second one, by the
  index formula for `D_u` and Proposition 2.5.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Restriction to a subspace of finite codimension -/

section Algebra

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

/-- An injective map with finite-dimensional cokernel has index `-dim coker`. -/
theorem linIndex_of_injective {i : X →ₗ[ℝ] Y} (hi : Injective i) [FiniteDimensional ℝ (Y ⧸ LinearMap.range i)] :
    HasFiniteIndex i ∧ linIndex i = -(finrank ℝ (Y ⧸ LinearMap.range i) : ℤ) := by
  have hk : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.2 hi
  refine ⟨⟨by rw [hk]; infer_instance, inferInstance⟩, ?_⟩
  rw [linIndex, hk, finrank_bot]
  simp

end Algebra

section Banach

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **The index of the restriction** of an operator to a subspace of finite codimension. -/
theorem fredholmIndex_comp_of_finite_codim {i : X →L[ℝ] Y} (hi : Injective i)
    (hf : FiniteDimensional ℝ (Y ⧸ i.range)) {T : Y →L[ℝ] Z} (hT : HasFiniteIndex (T : Y →ₗ[ℝ] Z)) :
    fredholmIndex (T.comp i) = fredholmIndex T - finrank ℝ (Y ⧸ i.range) := by
  have : FiniteDimensional ℝ (Y ⧸ LinearMap.range (i : X →ₗ[ℝ] Y)) := hf
  obtain ⟨h1, h2⟩ := linIndex_of_injective (i := (i : X →ₗ[ℝ] Y)) hi
  have h3 := linIndex_comp h1 hT
  rw [h2] at h3
  change linIndex ((T : Y →ₗ[ℝ] Z) ∘ₗ (i : X →ₗ[ℝ] Y)) = _
  rw [h3]
  change _ = linIndex (T : Y →ₗ[ℝ] Z) - _
  ring

end Banach

/-! ## 2. The codimensions -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-- The constraint `H_{u(z)}` has codimension `2`. -/
lemma finrank_quotient_constr (i : Fin D.constr.ns) : finrank ℝ (E ⧸ D.constr.H i) = 2 := by
  have hz : (D.stabFinset.equivFin.symm i).1 ∈ D.stabSet := D.constr_pt_mem i
  have h1 := Submodule.finrank_add_eq_of_isCompl (D.T.isCompl_tangent hz)
  have h2 : finrank ℝ (LinearMap.range ((dAt α.u (D.stabFinset.equivFin.symm i).1 : E2 →L[ℝ] E) : E2 →ₗ[ℝ] E)) = 2 := by
    rw [LinearMap.finrank_range_of_inj, finrank_euclideanSpace_fin]
    exact (D.stab.symplectic _ hz).1
  have h3 := Submodule.finrank_quotient_add_finrank (D.constr.H i)
  have h4 : finrank ℝ (D.constr.H i) = finrank ℝ (D.T.tangent (α.u (D.stabFinset.equivFin.symm i).1)
    (α.u (D.stabFinset.equivFin.symm i).1)) := rfl
  omega

/-- The values at the points of `Σ` modulo the constraints. -/
def valuesMod : D.centre.sections 0 →ₗ[ℝ] ∀ i : Fin D.constr.ns, E ⧸ D.constr.H i :=
  LinearMap.pi fun i => (D.constr.H i).mkQ ∘ₗ
    ((LinearMap.proj (D.constr.pt i) : Section E α.dom →ₗ[ℝ] E) ∘ₗ D.centre.sec)

lemma ker_valuesMod : LinearMap.ker D.valuesMod = LinearMap.range (D.incE : D.Eu 0 →ₗ[ℝ] D.centre.sections 0) := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := D.exists_sec_eq (v := v) fun z hz => by
      obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
      exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun h i)
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (D.sec_mem_tangent w (D.constr_pt_mem i))

/-- **The values at the points of `Σ` are arbitrary.** -/
lemma surjective_valuesMod : Surjective D.valuesMod := by
  intro c
  choose c' hc' using fun i => Submodule.mkQ_surjective (D.constr.H i) (c i)
  have hns : ∀ i, D.constr.pt i ∉ nodalPts α.dom := fun i hi =>
    D.stab.toIsPartialStabilization.notMem_special (D.constr_pt_mem i) (Or.inr hi)
  have hinj : Injective D.constr.pt := fun i j hij => D.stabFinset.equivFin.symm.injective (Subtype.ext hij)
  have key : ∀ i, ∃ w ∈ D.centre.sections.smooth, (D.centre.sec w (D.constr.pt i) : E) = c' i ∧
      ∀ j, j ≠ i → (D.centre.sec w (D.constr.pt j) : E) = 0 := fun i => by
    have hN : (⋃ j ∈ ({i}ᶜ : Set (Fin D.constr.ns)), {D.constr.pt j})ᶜ ∈ 𝓝 (D.constr.pt i) := by
      refine ((toFinite _).isClosed_biUnion fun j _ => isClosed_singleton).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
      exact fun j hj h => hj (hinj h.symm)
    obtain ⟨w, h1, h2, h3⟩ := D.centre.exists_smooth_section_value (hns i) hN (c' i)
    exact ⟨w, h1, h2, fun j hj => h3 _ fun h => h (mem_biUnion hj rfl)⟩
  choose w _ hw hw' using key
  refine ⟨∑ i, w i, funext fun j => ?_⟩
  have e : (D.centre.sec (∑ i, w i) (D.constr.pt j) : E) = c' j := by
    rw [map_sum]
    have e : ((∑ i, D.centre.sec (w i)) (D.constr.pt j) : E) = ∑ i, (D.centre.sec (w i) (D.constr.pt j) : E) :=
      Finset.sum_apply _ _ _
    rw [e, Finset.sum_eq_single j (fun i _ hij => hw' i j hij.symm) fun h => (h (Finset.mem_univ j)).elim, hw]
  exact (congrArg (D.constr.H j).mkQ e).trans (hc' j)

/-- **`E_u` has codimension `2 #Σ`** in the space of all sections. -/
theorem finrank_quotient_incE : finrank ℝ (D.centre.sections 0 ⧸ D.incE.range) = 2 * D.stabSet.ncard := by
  have h1 : D.incE.range = LinearMap.ker D.valuesMod := D.ker_valuesMod.symm
  rw [h1, (D.valuesMod.quotKerEquivOfSurjective D.surjective_valuesMod).finrank_eq, finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ => D.finrank_quotient_constr i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]
  congr 1
  exact (ncard_eq_toFinset_card _ D.stab.finite).symm

/-- The projection to the finite-dimensional parameters `(a, v)`. -/
def surfProj : D.ParSp 0 →ₗ[ℝ] (α.dom.nodes → ℂ) × D.family.𝔡.E where
  toFun p := (p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finite_quotient_etaInc : FiniteDimensional ℝ (D.ParSp 0 ⧸ D.etaInc.range) ∧
    finrank ℝ (D.ParSp 0 ⧸ D.etaInc.range) = 2 * α.dom.nodes.ncard + 2 * finrank ℂ D.family.𝔡.E := by
  have h1 : D.etaInc.range = LinearMap.ker D.surfProj := by
    ext p
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩; rfl
    · intro h
      exact ⟨p.2.2, Prod.ext (congrArg Prod.fst h).symm (Prod.ext (congrArg Prod.snd h).symm rfl)⟩
  have hs : Surjective D.surfProj := fun q => ⟨((q.1, (q.2, 0)) : D.ParSp 0), rfl⟩
  have hfin := α.dom.finite_nodes.to_subtype
  have := Fintype.ofFinite α.dom.nodes
  have : FiniteDimensional ℝ D.family.𝔡.E := FiniteDimensional.complexToReal _
  let e := D.surfProj.quotKerEquivOfSurjective hs
  rw [h1]
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, finrank_prod, finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => Complex.finrank_real_complex,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← finrank_real_of_complex]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ## 3. The index -/

variable {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **The index of the linearization of the filled section at the centre.** -/
theorem fredholmIndex_fill : fredholmIndex (scDeriv D.fillDom (fill hβ hU) 0) =
    2 * α.dom.nodes.ncard + 2 * finrank ℂ D.family.𝔡.E + (linearizedCR J D.L D.centre.smooth).index D.centre
      - 2 * D.stabSet.ncard := by
  set T := scDeriv D.fillDom (fill hβ hU) 0
  set P := (linearizedCR J D.L D.centre.smooth).op D.centre 0
  have hT : T.IsFredholm := by
    have h := (isScFredholm_iff.1 (D.fillLin_isScFredholm hβ hU)).1
    rwa [fillLin_zero] at h
  have hP : P.IsFredholm := (linearizedCR J D.L D.centre.smooth).isFredholm D.centre 0
  have h1 : T.comp D.etaInc = P.comp D.incE := ContinuousLinearMap.ext (D.scDeriv_fill_eta hβ hU)
  obtain ⟨f1, f2⟩ := D.finite_quotient_etaInc
  have h2 := fredholmIndex_comp_of_finite_codim (i := D.etaInc)
    (fun a b h => congrArg (fun p : D.ParSp 0 => p.2.2) h) f1 (IsFredholm.hasFiniteIndex hT)
  have h3 := fredholmIndex_comp_of_finite_codim D.incE_injective D.finite_quotient_incE (IsFredholm.hasFiniteIndex hP)
  replace h2 := (congrArg fredholmIndex h1).symm.trans h2
  replace h2 := h3.symm.trans h2
  rw [f2, D.finrank_quotient_incE] at h2
  have h4 : (linearizedCR J D.L D.centre.smooth).index D.centre = fredholmIndex P := rfl
  rw [h4]
  push_cast at h2
  linarith

end GoodData

variable (m) in
/-- **The index of `∂̄_J` on `Z_{g,m,A}`** (Theorem 1.11): `d = 2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`. -/
def IsExpectedIndex [T2Space Q] [CompactSpace Q] (J : AlmostComplexStructure E Q) (g : ℤ)
    (c : Module.Dual ℝ (DeRhamH2 E Q)) (d : ℤ) : Prop :=
  (d : ℝ) = 2 * chernNumber J c + ((finrank ℝ E : ℝ) - 6) * (1 - (g : ℝ)) + 2 * m

namespace GoodData

variable [T2Space Q] [CompactSpace Q] (D : GoodData α) {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hU : D.IsShort J)

/-- **Theorem 4.6, the index at the centre**: `2 c₁(A) + (dim_ℝ Q - 6)(1 - g) + 2m`. -/
theorem fredholmIndex_fill_eq {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ} {c : Module.Dual ℝ (DeRhamH2 E Q)}
    (hα : HasInvariants h0 h1 g c α) {d : ℤ} (hd : IsExpectedIndex m J g c d) :
    fredholmIndex (scDeriv D.fillDom (fill hβ hU) 0) = d := by
  obtain ⟨hg, hc⟩ := hα
  have e1 := D.fredholmIndex_fill hβ hU
  have e2 : ((linearizedCR J D.L D.centre.smooth).index D.centre : ℝ) =
      2 * chernNumber J c + finrank ℝ E * (1 - (g : ℝ)) := by
    rw [(classicalIndexFormula (E := E) (Q := Q)).linearizedCR J D.L D.centre, ← hg, ← hc]
    rfl
  have e3 := dimensionFormula Unit (stabSurface α D.stabSet) (admissible_stabSurface D.stab.toIsPartialStabilization)
    (isStable_stabSurface D.stab)
  have e4 : finrank ℂ D.family.𝔡.E = finrank ℂ (stabSurface α D.stabSet).H1 :=
    D.family.𝔡.natural.choose.finrank_eq
  have e5 : (stabSurface α D.stabSet).marks.ncard = m + D.stabSet.ncard := by
    rw [marks_stabSurface]
    refine (ncard_union_eq (D.stab.disjoint_special.mono_right subset_union_left).symm (finite_range _)
      D.stab.finite).trans (congrArg (· + D.stabSet.ncard) ?_)
    exact (Nat.card_coe_set_eq _).symm.trans ((Nat.card_range_of_injective α.dom.marked.injective).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_fin m)))
  have e6 : (stabSurface α D.stabSet).X.arithGenus = g := hg
  have e7 : (stabSurface α D.stabSet).X.nodes.ncard = α.dom.nodes.ncard := rfl
  rw [e5, e6, e7, ← e4] at e3
  have e8 : (finrank ℂ D.family.𝔡.E : ℝ) = 3 * g + (m + D.stabSet.ncard) - α.dom.nodes.ncard - 3 := by
    exact_mod_cast e3
  have e9 : (fredholmIndex (scDeriv D.fillDom (fill hβ hU) 0) : ℝ) = d := by
    rw [e1, hd]
    push_cast
    rw [e2, e8]
    ring
  exact_mod_cast e9

end GoodData

end GWMemoir.General
