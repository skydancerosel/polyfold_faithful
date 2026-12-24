import GWMemoir.General.FilledCRSectionLinearization
import GWMemoir.General.OrientationLinearized
import GWMemoir.General.OrientationSlices
import GWMemoir.General.HolomorphicEnergy

/-!
# The complex structure of the tangent space of the parameters

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11 (complex orientations of the linearized operators), Definitions 3.1 and 3.6,
§4.3.

Let `D` be good data for a stable map `α = (S, j, M, D, u)` on an arbitrary noded surface.  The tangent space at
the centre of the parameters `(a, v, η)` is `ℂ^{#D} ⊕ E ⊕ E_u`, where `E_u` consists of the sections with
`η(z) ∈ H_{u(z)}` for `z` in the stabilization `Σ`.  The constraints `H_{u(z)}` are in general not complex
subspaces.  On the sections which vanish on `Σ` the complex structure is `η ↦ J(u) η`; it is extended by a
complex structure of the finite-dimensional space of the `(a, v, (η(z))_{z ∈ Σ})`.

* **`exists_complexStructure_of_read`**, **`exists_scPlus_conj_of_read`**: the extension of a complex structure from
  a subspace of finite codimension, and complex linearity up to sc⁺-operators;
* `IsCentre.exists_smooth_section_value`: smooth sections with a given value at a point which is not nodal;
* `GoodData.finitePart`, **`GoodData.surjective_finitePart`**: the map to the finite-dimensional part is onto;
* **`GoodData.exists_tangentStructure`**: the complex structure `J_T`;
* **`GoodData.exists_scPlus_fillLin`**: the linearization `L` of the filled Cauchy–Riemann section at the centre
  is complex linear up to an sc⁺-operator, `L + J L J_T`;
* `preservesRay_of_form`, **`GoodData.exists_constraintStructures`**: the constraints are oriented by
  `H_{u(z)} ⊕ T_z S ≅ T_{u(z)} Q`; this uses that `u^*ω` is positive on `T_z S`, `z ∈ Σ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open HolAtlas

/-! ## 1. Extension of complex structures from subspaces of finite codimension -/

section Abstract

variable {F : ScBanach} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Extension of a complex structure.**  Let `ρ : F → W` be a surjection onto a finite-dimensional complex
space and let `I` be a complex structure of `ker ρ` which preserves the levels.  There is an sc-operator `J`
with `J² = -1` which agrees with `I` on `ker ρ` and for which `ρ` is complex linear. -/
theorem exists_complexStructure_of_read (ρ : F 0 →L[ℝ] W) (hρ : Surjective ρ) {JW : Module.End ℝ W}
    (hW : JW * JW = -1) {Z : Submodule ℝ (F 0)} (hZ : ∀ v, v ∈ Z ↔ ρ v = 0) (I : Z →L[ℝ] Z)
    (hI : ∀ z, I (I z) = -z)
    (hIs : ∀ k, ∀ z : Z, (z : F 0) ∈ range (F.toBase k) →
      (I z : F 0) ∈ range (F.toBase k)) :
    ∃ J : F 0 →L[ℝ] F 0, IsScOperator J ∧ (∀ v, J (J v) = -v) ∧ (∀ v, ρ (J v) = JW (ρ v)) ∧
      ∀ z : Z, J z = I z := by
  obtain ⟨R, hR, hRs⟩ := exists_smooth_rightInverse ρ
  have hr : ∀ w, w ∈ LinearMap.range (ρ : F 0 →ₗ[ℝ] W) := fun w => hρ w
  let σ : W →ₗ[ℝ] F 0 := R ∘ₗ (LinearMap.id.codRestrict _ hr)
  have hσ : ∀ w, ρ (σ w) = w := fun w => hR _
  have hσs : ∀ w, σ w ∈ F.smooth := fun w => hRs _
  let σ' : W →L[ℝ] F 0 := LinearMap.toContinuousLinearMap σ
  let JW' : W →L[ℝ] W := LinearMap.toContinuousLinearMap JW
  let P : F 0 →L[ℝ] Z :=
    (ContinuousLinearMap.id ℝ (F 0) - σ' ∘L ρ).codRestrict _ fun v => (hZ _).2 <| by
      change ρ (v - σ (ρ v)) = 0
      rw [map_sub, hσ, sub_self]
  have hP : ∀ v, (P v : F 0) = v - σ (ρ v) := fun _ => rfl
  have hPz : ∀ z : Z, P z = z := fun z => Subtype.ext (by
    have hz : ρ (z : F 0) = 0 := (hZ _).1 z.2
    rw [hP, hz, map_zero, sub_zero])
  have hPσ : ∀ w, P (σ w) = 0 := fun w => Subtype.ext (by rw [hP, hσ, sub_self]; rfl)
  let J : F 0 →L[ℝ] F 0 := (Submodule.subtypeL _) ∘L I ∘L P + σ' ∘L JW' ∘L ρ
  have hJ : ∀ v, J v = (I (P v) : F 0) + σ (JW (ρ v)) := fun _ => rfl
  have hker : ∀ z : Z, ρ (z : F 0) = 0 := fun z => (hZ _).1 z.2
  have hρJ : ∀ v, ρ (J v) = JW (ρ v) := fun v => by rw [hJ, map_add, hker, hσ, zero_add]
  refine ⟨J, isScOperator_of_mapsTo fun k v => ?_, fun v => ?_, hρJ, fun z => ?_⟩
  · have h1 : ∀ w, σ w ∈ range (F.toBase k) := fun w => F.mem_smooth_iff.1 (hσs w) k
    have h2 : (I (P (F.toBase k v)) : F 0) ∈ range (F.toBase k) := by
      refine hIs k _ ?_
      obtain ⟨y, hy⟩ := h1 (ρ (F.toBase k v))
      exact ⟨v - y, by rw [map_sub, hy, hP]⟩
    obtain ⟨y₁, h3⟩ := h2
    obtain ⟨y₂, h4⟩ := h1 (JW (ρ (F.toBase k v)))
    exact ⟨y₁ + y₂, by rw [map_add, h3, h4, hJ]⟩
  · have h1 : P (J v) = I (P v) := by rw [hJ, map_add, hPσ, add_zero, hPz]
    rw [hJ (J v), h1, hI, hρJ, p1orc_J_J hW, map_neg, Submodule.coe_neg, hP]; abel
  · rw [hJ, hPz, hker, map_zero, map_zero, add_zero]

/-- **Complex linearity up to sc⁺-operators from the kernel**: let `L`, `J`, `J'` be sc-operators and let
`ρ : F → W` be a surjection onto a finite-dimensional space.  If `L + J' L J` agrees on `ker ρ` with an
operator which raises the level by one, it is an sc⁺-operator. -/
theorem exists_scPlus_conj_of_read {G : ScBanach} (ρ : F 0 →L[ℝ] W) (hρ : Surjective ρ) (L : ScOperator F G)
    {J : F 0 →L[ℝ] F 0} (hJ : IsScOperator J) (J' : ScOperator G G)
    (h : ∀ k, ∀ z : F 0, ρ z = 0 → z ∈ range (F.toBase k) →
      L 0 z + J' 0 (L 0 (J z)) ∈ range (G.toBase (k + 1))) :
    ∃ S : ScPlus F G, ∀ v, S.toScOperator 0 v = L 0 v + J' 0 (L 0 (J v)) := by
  obtain ⟨R, hR, hRs⟩ := exists_smooth_rightInverse ρ
  have hr : ∀ w, w ∈ LinearMap.range (ρ : F 0 →ₗ[ℝ] W) := fun w => hρ w
  let 𝒥 := hJ.toScOperator
  have h𝒥 : ∀ v, 𝒥 0 v = J v := fun v => by rw [hJ.toScOperator_zero]
  let K : ScOperator F G := ⟨fun n => L n + (J' n) ∘L (L n) ∘L (𝒥 n), fun n x => by
    change G.incl n (L (n + 1) x + J' (n + 1) (L (n + 1) (𝒥 (n + 1) x))) = _
    rw [map_add, L.incl_comm, J'.incl_comm, L.incl_comm, 𝒥.incl_comm]; rfl⟩
  have hK : ∀ v, K 0 v = L 0 v + J' 0 (L 0 (J v)) := fun v => by rw [← h𝒥]; rfl
  obtain ⟨S, hS⟩ := exists_scPlus_of_raise K fun k x => by
    set v := F.toBase k x with hv
    set r := R ⟨ρ v, hr _⟩ with hrr
    have h1 : ρ r = ρ v := hR _
    have h2 : r ∈ F.smooth := hRs _
    obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 h2 k
    obtain ⟨y', hy'⟩ := F.mem_smooth_iff.1 h2 (k + 1)
    obtain ⟨g, hg⟩ := h k (v - r) (by rw [map_sub, h1, sub_self]) ⟨x - y, by rw [map_sub, hy]⟩
    refine ⟨g + K (k + 1) y', ?_⟩
    have h3 : G.toBase (k + 1) (K (k + 1) y') = K 0 r := by rw [K.toBase_comm, hy']
    rw [map_add, hg, h3, ← hK, ← map_add, sub_add_cancel]
  exact ⟨S, fun v => (hS v).trans (hK v)⟩

end Abstract

/-! ## 2. Smooth sections with a given value -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Smooth sections with a given value** at a point `y` which is not nodal, and with support near `y`. -/
theorem IsCentre.exists_smooth_section_value {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
    {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) {y : X.S} (hy : y ∉ nodalPts X)
    {N : Set X.S} (hN : N ∈ 𝓝 y) (c : E) :
    ∃ v ∈ h.sections.smooth, (h.sec v y : E) = c ∧ ∀ z ∉ N, (h.sec v z : E) = 0 := by
  obtain ⟨a, hya, haN, -, hn⟩ := exists_patch (E := E) h.smooth.continuous y hN
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) y).mem_iff.1
    (a.κ.open_source.mem_nhds hya)
  let c' : E := rd a.ψ (u y) c
  let η : Section E X := a.secOf fun z => b z • c'
  have hoff : ∀ z ∉ tsupport b, b z • c' = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have h1 : ∀ n, SecClass (3 + n) (δ n) u η := fun n =>
    Patch.secClass_secOf (isClosed_tsupport _).isCompact hb hoff (fun z hz =>
      Patch.PtAt.of_smooth hz (Eventually.of_forall fun w =>
        ((b.contMDiff w).smul contMDiffAt_const).sub contMDiffAt_const) (fun _ => sub_self _)
        (h.nonneg n) (h.lt n)) (h.nonneg n)
  have h2 : ∀ z, z ∉ a.κ.source → (η z : E) = 0 := fun z hz => if_neg hz
  have h3 : ∀ z ∈ nodalPts X, (η z : E) = 0 := fun z hz => h2 z fun hza => hy (hn z hza hz ▸ hz)
  have hm : IsMatchingSection X η := fun z w hzw => by
    change (η z : E) = η w
    rw [h3 z ⟨_, hzw, Sym2.mem_mk_left _ _⟩, h3 w ⟨_, hzw, Sym2.mem_mk_right _ _⟩]
  obtain ⟨v, hv⟩ := h.exists_sec_eq hm (h1 0)
  refine ⟨v, h.sections.mem_smooth_iff.2 fun n => h.mem_sections_level.2 (hv ▸ h1 n), ?_, fun z hz => ?_⟩
  · rw [hv]
    refine (if_pos hya).trans ?_
    change rdInv a.ψ (u y) (b y • c') = c
    rw [b.eq_one, one_smul]
    exact rdInv_rd a.mem (a.image y hya) c
  · rw [hv]; exact h2 z fun hza => hz (haN hza)

/-! ## 3. The tangent space of the parameters at the centre -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- The values at the points of `Σ`, in the constraints `H_{u(z)}`. -/
abbrev ConstrValues : Type := ∀ i : Fin D.constr.ns, ↥(D.constr.H i)

/-- The section vanishes at the points of `Σ`. -/
def VanishesOnStab (η : Section E α.dom) : Prop := ∀ z ∈ D.stabSet, (η z : E) = 0

lemma vanishesOnStab_iff {η : Section E α.dom} :
    D.VanishesOnStab η ↔ ∀ i, (η (D.constr.pt i) : E) = 0 :=
  ⟨fun h i => h _ (D.constr_pt_mem i), fun h z hz => by
    obtain ⟨i, rfl⟩ := D.exists_constr_pt hz; exact h i⟩

/-- **The finite-dimensional part `(a, v, η) ↦ (a, v, (η(z))_{z ∈ Σ})`** of the parameters. -/
def finitePart : D.ParSp 0 →L[ℝ] (α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues :=
  let e : ∀ i, D.Eu 0 →L[ℝ] ↥(D.constr.H i) := fun i =>
    (⟨(LinearMap.proj (D.constr.pt i) : Section E α.dom →ₗ[ℝ] E) ∘ₗ D.centre.sec,
      D.centre.continuous_sec _⟩ ∘L D.incE).codRestrict _ fun w => by
        exact D.sec_mem_tangent w (D.constr_pt_mem i)
  let p1 : D.ParSp 0 →L[ℝ] (α.dom.nodes → ℂ) := ContinuousLinearMap.fst ℝ _ ((D.Vsp.prod D.Eu) 0)
  let p2 : D.ParSp 0 →L[ℝ] (D.Vsp.prod D.Eu) 0 := ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) _
  let q1 : (D.Vsp.prod D.Eu) 0 →L[ℝ] D.family.𝔡.E := ContinuousLinearMap.fst ℝ _ (D.Eu 0)
  let q2 : (D.Vsp.prod D.Eu) 0 →L[ℝ] D.Eu 0 := ContinuousLinearMap.snd ℝ (D.Vsp 0) _
  p1.prod ((q1 ∘L p2).prod ((ContinuousLinearMap.pi e) ∘L q2 ∘L p2))

lemma finitePart_fst (p : D.ParSp 0) : (D.finitePart p).1 = p.1 := rfl
lemma finitePart_snd (p : D.ParSp 0) : (D.finitePart p).2.1 = p.2.1 := rfl
lemma finitePart_value (p : D.ParSp 0) (i : Fin D.constr.ns) :
    ((D.finitePart p).2.2 i : E) = D.secOf p (D.constr.pt i) := rfl

lemma finitePart_eq_zero {p : D.ParSp 0} : D.finitePart p = 0 ↔
    p = D.etaInc p.2.2 ∧ D.VanishesOnStab (D.secOf p) := by
  rw [vanishesOnStab_iff]
  constructor
  · intro h
    have h1 : p.1 = 0 := congrArg Prod.fst h
    have h2 : p.2.1 = 0 := congrArg (fun q => q.2.1) h
    refine ⟨Prod.ext h1 (Prod.ext h2 rfl), fun i => ?_⟩
    rw [← finitePart_value, h]; rfl
  · rintro ⟨h1, h2⟩
    have h3 : p.1 = 0 := congrArg Prod.fst h1
    have h4 : p.2.1 = 0 := congrArg (fun q : D.ParSp 0 => q.2.1) h1
    exact Prod.ext h3 (Prod.ext h4 (funext fun i => Subtype.ext (h2 i)))

/-- The kernel of the finite-dimensional part: the sections in `E_u` which vanish on `Σ`. -/
def finiteKer : Submodule ℝ (D.ParSp 0) := D.finitePart.ker

lemma mem_finiteKer (p : D.ParSp 0) : p ∈ D.finiteKer ↔ D.finitePart p = 0 := LinearMap.mem_ker

/-- **The values at the points of `Σ` are arbitrary.** -/
theorem surjective_finitePart : Surjective D.finitePart := by
  rintro ⟨a, v, c⟩
  have hns : ∀ i, D.constr.pt i ∉ nodalPts α.dom := fun i hi =>
    D.stab.toIsPartialStabilization.notMem_special (D.constr_pt_mem i) (Or.inr hi)
  have hinj : Injective D.constr.pt := fun i j hij =>
    D.stabFinset.equivFin.symm.injective (Subtype.ext hij)
  have key : ∀ i, ∃ w ∈ D.centre.sections.smooth, (D.centre.sec w (D.constr.pt i) : E) = c i ∧
      ∀ j, j ≠ i → (D.centre.sec w (D.constr.pt j) : E) = 0 := fun i => by
    have hN : (⋃ j ∈ ({i}ᶜ : Set (Fin D.constr.ns)), {D.constr.pt j})ᶜ ∈ 𝓝 (D.constr.pt i) := by
      refine ((toFinite _).isClosed_biUnion fun j _ => isClosed_singleton).isOpen_compl.mem_nhds ?_
      simp only [mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
      exact fun j hj h => hj (hinj h.symm)
    obtain ⟨w, h1, h2, h3⟩ := D.centre.exists_smooth_section_value (hns i) hN (c i)
    exact ⟨w, h1, h2, fun j hj => h3 _ fun h => h (mem_biUnion hj rfl)⟩
  choose w _ hw hw' using key
  have hsum : ∀ j, (D.centre.sec (∑ i, w i) (D.constr.pt j) : E) = c j := fun j => by
    rw [map_sum]
    have e : ((∑ i, D.centre.sec (w i)) (D.constr.pt j) : E) = ∑ i, (D.centre.sec (w i) (D.constr.pt j) : E) :=
      Finset.sum_apply _ _ _
    rw [e, Finset.sum_eq_single j (fun i _ hij => hw' i j hij.symm)
      fun h => (h (Finset.mem_univ j)).elim, hw]
  obtain ⟨η, hη⟩ := D.exists_sec_eq (v := ∑ i, w i) fun z hz => by
    obtain ⟨j, rfl⟩ := D.exists_constr_pt hz
    rw [hsum]; exact (c j).2
  refine ⟨((a, (v, η)) : D.ParSp 0), Prod.ext rfl (Prod.ext rfl (funext fun j => Subtype.ext ?_))⟩
  change (D.centre.sec (D.incE η) (D.constr.pt j) : E) = c j
  rw [hη, hsum]

variable (J : AlmostComplexStructure E Q)

/-- `J ∘ u` agrees at the nodal pairs. -/
lemma isMatched_JJ : (D.JJ J).IsMatched := ComplexAlong.isMatched_of J D.centre.smooth D.centre.matching

/-- The operator `η ↦ J(u) η` preserves the sections which vanish on `Σ`. -/
theorem exists_jSec_eq {w : D.Eu 0} (hw : D.VanishesOnStab (D.sec w)) : ∃ w' : D.Eu 0,
    D.incE w' = D.centre.jSec (D.isMatched_JJ J) 0 (D.incE w) ∧ D.VanishesOnStab (D.sec w') := by
  have h : ∀ y ∈ D.stabSet, (D.centre.sec (D.centre.jSec (D.isMatched_JJ J) 0 (D.incE w)) y : E) = 0 :=
    fun y hy => by
      have h1 : (D.centre.sec (D.incE w) y : E) = 0 := hw y hy
      rw [D.centre.sec_jSec, h1, map_zero]
  obtain ⟨w', hw'⟩ := D.exists_sec_eq (v := D.centre.jSec (D.isMatched_JJ J) 0 (D.incE w)) fun y hy => by
    rw [h y hy]; exact Submodule.zero_mem _
  exact ⟨w', hw', fun y hy => by rw [sec, hw']; exact h y hy⟩

lemma toBase_eta (k : ℕ) (x : D.ParSp k) : (D.ParSp.toBase k x).2.2 = D.Eu.toBase k x.2.2 := by
  rw [parDom_toBase]
  exact congrArg (fun p : (D.Vsp.prod D.Eu) 0 => p.2) (ScBanach.prod_toBase D.Vsp D.Eu k x.2)

lemma isScOperator_incE_mem {k : ℕ} {w : D.Eu 0} (h : w ∈ range (D.Eu.toBase k)) :
    D.incE w ∈ range (D.centre.sections.toBase k) := by
  obtain ⟨y, rfl⟩ := h
  have := (D.isScOperator_incE.toScOperator).toBase_comm k y
  rw [IsScOperator.toScOperator_zero] at this
  exact ⟨_, this⟩

/-- **The complex structure `η ↦ J(u) η` on the sections which vanish on `Σ`.** -/
theorem exists_kerStructure : ∃ I : D.finiteKer →L[ℝ]
    D.finiteKer, (∀ z, I (I z) = -z) ∧
    (∀ z : D.finiteKer, D.incE (I z : D.ParSp 0).2.2 =
      D.centre.jSec (D.isMatched_JJ J) 0 (D.incE (z : D.ParSp 0).2.2)) ∧
    ∀ k, ∀ z : D.finiteKer, (z : D.ParSp 0) ∈ range (D.ParSp.toBase k) → (I z : D.ParSp 0) ∈ range (D.ParSp.toBase k) := by
  have : CompleteSpace D.finiteKer :=
    IsClosed.completeSpace_coe (s := (D.finitePart.ker : Set (D.ParSp 0))) (hs := D.finitePart.isClosed_ker)
  have hK : ∀ z : D.finiteKer, (z : D.ParSp 0) = D.etaInc (z : D.ParSp 0).2.2 ∧
      D.VanishesOnStab (D.sec (z : D.ParSp 0).2.2) := fun z => D.finitePart_eq_zero.1 ((D.mem_finiteKer _).1 z.2)
  have c2 : Continuous fun z : D.finiteKer => D.incE (z : D.ParSp 0).2.2 :=
    D.incE.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hinj : ∀ z z' : D.finiteKer, D.incE (z : D.ParSp 0).2.2 = D.incE (z' : D.ParSp 0).2.2 → z = z' := fun z z' h =>
    Subtype.ext (by rw [(hK z).1, (hK z').1, D.incE_injective h])
  obtain ⟨I, hI⟩ := exists_clm_of_relation (E := D.finiteKer) (F := D.finiteKer)
    (fun z z' => D.incE (z' : D.ParSp 0).2.2 = D.centre.jSec (D.isMatched_JJ J) 0 (D.incE (z : D.ParSp 0).2.2))
    (fun z => by
      obtain ⟨w, h1, h2⟩ := D.exists_jSec_eq J (hK z).2
      exact ⟨⟨D.etaInc w, (D.mem_finiteKer _).2 (D.finitePart_eq_zero.2 ⟨rfl, h2⟩)⟩, h1⟩)
    (fun z z₁ z₂ h1 h2 => hinj _ _ (h1.trans h2.symm))
    (fun z₁ z₂ z₁' z₂' h1 h2 => by
      change D.incE ((z₁' : D.ParSp 0).2.2 + (z₂' : D.ParSp 0).2.2) =
        D.centre.jSec (D.isMatched_JJ J) 0 (D.incE ((z₁ : D.ParSp 0).2.2 + (z₂ : D.ParSp 0).2.2))
      rw [map_add, map_add, map_add, h1, h2])
    (fun c z z' h => by
      change D.incE (c • (z' : D.ParSp 0).2.2) =
        D.centre.jSec (D.isMatched_JJ J) 0 (D.incE (c • (z : D.ParSp 0).2.2))
      rw [map_smul, map_smul, map_smul, h])
    fun x y a b h1 h2 h3 => tendsto_nhds_unique ((c2.tendsto b).comp h3)
      (((((D.centre.jSec (D.isMatched_JJ J) 0).continuous.comp c2).tendsto a).comp h2).congr
        fun i => (h1 i).symm)
  refine ⟨I, fun z => hinj _ _ ?_, hI, fun k z hz => ?_⟩
  · change _ = D.incE (-(z : D.ParSp 0).2.2)
    rw [hI, hI, D.centre.jSec_sq, map_neg]
  · obtain ⟨x, hx⟩ := hz
    have hy : D.Eu.toBase k x.2.2 = (z : D.ParSp 0).2.2 := by rw [← hx, toBase_eta]
    obtain ⟨y₁, hy₁⟩ := D.isScOperator_incE_mem ⟨x.2.2, hy⟩
    obtain ⟨y₂, hy₂⟩ : (I z : D.ParSp 0).2.2 ∈ range (D.Eu.toBase k) := by
      refine D.mem_level_of_incE ?_
      rw [hI, ← hy₁]
      exact ⟨_, (D.centre.jSec (D.isMatched_JJ J)).toBase_comm k y₁⟩
    refine ⟨((0, (0, y₂)) : D.ParSp k), ?_⟩
    rw [(hK (I z)).1, ← hy₂, D.etaInc_apply]
    refine (parDom_toBase k _).trans (Prod.ext rfl ?_)
    exact (ScBanach.prod_toBase _ _ k _).trans (Prod.ext (map_zero _) rfl)

/-- **The complex structure of the tangent space at the centre.**  For every complex structure `J_W` of the
finite-dimensional part there is an sc-operator `J_T` of `ℂ^{#D} ⊕ E ⊕ E_u` with `J_T² = -1`, for which the
finite-dimensional part is complex linear, and which is `η ↦ J(u) η` on the sections which vanish on `Σ`. -/
theorem exists_tangentStructure {JW : Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues)}
    (hW : JW * JW = -1) : ∃ JT : D.ParSp 0 →L[ℝ] D.ParSp 0, IsScOperator JT ∧ (∀ v, JT (JT v) = -v) ∧
      (∀ v, D.finitePart (JT v) = JW (D.finitePart v)) ∧
      ∀ w : D.Eu 0, D.VanishesOnStab (D.sec w) → ∃ w' : D.Eu 0, JT (D.etaInc w) = D.etaInc w' ∧
        D.incE w' = D.centre.jSec (D.isMatched_JJ J) 0 (D.incE w) := by
  obtain ⟨I, h1, h2, h3⟩ := D.exists_kerStructure J
  obtain ⟨JT, a1, a2, a3, a4⟩ := exists_complexStructure_of_read D.finitePart D.surjective_finitePart hW D.mem_finiteKer I h1 h3
  refine ⟨JT, a1, a2, a3, fun w hw => ?_⟩
  let z : D.finiteKer := ⟨D.etaInc w, (D.mem_finiteKer _).2 (D.finitePart_eq_zero.2 ⟨rfl, hw⟩)⟩
  exact ⟨(I z : D.ParSp 0).2.2, (a4 z).trans (D.finitePart_eq_zero.1 ((D.mem_finiteKer _).1 (I z).2)).1, h2 z⟩

variable {J} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)

/-- **The linearization of the filled Cauchy–Riemann section is complex linear up to an sc⁺-operator**, for an
arbitrary noded surface, with the gluing parameters and the deformation parameters: `D f̂(0) + J D f̂(0) J_T` is
an sc⁺-operator for every structure `J_T` as in `exists_tangentStructure`. -/
theorem exists_scPlus_fillLin {JT : D.ParSp 0 →L[ℝ] D.ParSp 0} (h1 : IsScOperator JT)
    (h2 : ∀ w : D.Eu 0, D.VanishesOnStab (D.sec w) → ∃ w' : D.Eu 0, JT (D.etaInc w) = D.etaInc w' ∧
      D.incE w' = D.centre.jSec (D.isMatched_JJ J) 0 (D.incE w)) :
    ∃ S : ScPlus D.ParSp (D.Fu J), ∀ v, S.toScOperator 0 v = D.fillLin hβ hU 0 v +
      D.centre.jForm (D.isMatched_JJ J) 0 (D.fillLin hβ hU 0 (JT v)) := by
  obtain ⟨S, hS⟩ := (linearizedCR J D.L D.centre.smooth).exists_scPlus_conj D.centre (D.isMatched_JJ J)
  refine exists_scPlus_conj_of_read D.finitePart D.surjective_finitePart (D.fillLin hβ hU) h1 _ fun k z hz hk => ?_
  obtain ⟨e, hv⟩ := D.finitePart_eq_zero.1 hz
  obtain ⟨w', e1, e2⟩ := h2 z.2.2 hv
  obtain ⟨x, hx⟩ := hk
  have hy : D.Eu.toBase k x.2.2 = z.2.2 := by rw [← hx, toBase_eta]
  have h3 := S.toScOperator_mem_range_toBase_succ (D.isScOperator_incE_mem ⟨x.2.2, hy⟩)
  have h4 := hS (D.incE z.2.2)
  rw [← e2] at h4
  have h5 : D.etaOp J 0 z.2.2 + D.centre.jForm (D.isMatched_JJ J) 0 (D.etaOp J 0 w') =
      S.toScOperator 0 (D.incE z.2.2) :=
    (congrArg₂ (· + ·) (D.etaOp_apply z.2.2)
      (congrArg (D.centre.jForm (D.isMatched_JJ J) 0) (D.etaOp_apply w'))).trans h4.symm
  rw [e, e1, D.fillLin_etaInc, D.fillLin_etaInc]
  exact h5 ▸ h3

end GoodData

/-! ## 4. The orientation of the constraints -/

/-- **Two-dimensional spaces**: if `ω(A x, A j x) > 0` and `ω(v, J v) > 0` for `x, v ≠ 0`, then `A` preserves
the orientations given by `j` and `J`. -/
theorem preservesRay_of_form {S V : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {j : Module.End ℝ S} {J : Module.End ℝ V}
    (hj : j * j = -1) (hJ : J * J = -1) (hS : finrank ℝ S = 2) (A : S ≃ₗ[ℝ] V) (om : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h0 : ∀ v w, om v w = -om w v) (h1 : ∀ x, x ≠ 0 → 0 < om (A x) (A (j x)))
    (h2 : ∀ v, v ≠ 0 → 0 < om v (J v)) : PreservesRay hj hJ A := by
  obtain ⟨g, hg⟩ := exists_complexEquiv hj hJ A.finrank_eq
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have h00 : ∀ v, om v v = 0 := fun v => by have := h0 v v; linarith
  -- the basis `x, j x`
  have hli : LinearIndependent ℝ ![x, j x] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e1 : a • g x + b • J (g x) = 0 := by rw [← hg, ← map_smul, ← map_smul, ← map_add, hab, map_zero]
    have h3 := h2 (g x) (g.map_ne_zero_iff.2 hx)
    have e2 := congrArg (om (g x)) e1
    have e3 := congrArg (fun v => om v (J (g x))) e1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, smul_eq_mul, mul_zero,
      zero_add, add_zero, map_zero, LinearMap.zero_apply] at e2 e3
    exact ⟨(mul_eq_zero.1 e3).resolve_right h3.ne', (mul_eq_zero.1 e2).resolve_right h3.ne'⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hS, Fintype.card_fin])
  have hb0 : b 0 = x := by simp [b]
  have hb1 : b 1 = j x := by simp [b]
  rw [preservesRay_iff_det hg]
  set f : S →ₗ[ℝ] S := ((A.trans g.symm : S ≃ₗ[ℝ] S) : S →ₗ[ℝ] S)
  have hf : ∀ y, g (f y) = A y := fun y => g.apply_symm_apply (A y)
  have e0 : f x = b.repr (f x) 0 • x + b.repr (f x) 1 • j x := by
    conv_lhs => rw [← b.sum_repr (f x), Fin.sum_univ_two, hb0, hb1]
  have e1 : f (j x) = b.repr (f (j x)) 0 • x + b.repr (f (j x)) 1 • j x := by
    conv_lhs => rw [← b.sum_repr (f (j x)), Fin.sum_univ_two, hb0, hb1]
  have hd : LinearMap.det f = b.repr (f x) 0 * b.repr (f (j x)) 1 - b.repr (f (j x)) 0 * b.repr (f x) 1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hb0, hb1]
  have h3 := h1 x hx
  rw [← hf, ← hf, e0, e1] at h3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, smul_eq_mul, mul_zero,
    zero_add, add_zero, h0 (g (j x)) (g x)] at h3
  have h4 := h2 (g x) (g.map_ne_zero_iff.2 hx)
  rw [← hg] at h4
  rw [hd]
  refine pos_of_mul_pos_left (b := om (g x) (g (j x))) ?_ h4.le
  linarith

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

lemma almostComplex_sq {M : Type} [TopologicalSpace M] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] (J : AlmostComplexStructure V M) (x : M) :
    ((J.J x : V →ₗ[ℝ] V) : Module.End ℝ V) * (J.J x : V →ₗ[ℝ] V) = -1 :=
  LinearMap.ext fun v => congrArg (fun L : V →L[ℝ] V => L v) (J.sq x)

/-- **The orientations of the constraints.**  For a tame almost complex structure `J` each `H_{u(z)}`, `z ∈ Σ`,
has a complex structure for which `H_{u(z)} ⊕ T_z S → T_{u(z)}Q`, `(h, x) ↦ h + T_z u x`, preserves the
orientations.  The maps `T_z u` need not be complex linear. -/
theorem exists_constraintStructures {J : AlmostComplexStructure E Q} (hJ : IsTame om J)
    (i : Fin D.constr.ns) : ∃ N : (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E,
      (∀ h x, N (h, x) = (h : E) + (dAt α.u (D.constr.pt i) : E2 →L[ℝ] E) x) ∧
      ∃ (JH : Module.End ℝ ↥(D.constr.H i)) (hH : JH * JH = -1),
        PreservesRay (prodJ_sq hH (almostComplex_sq α.dom.j (D.constr.pt i)))
          (almostComplex_sq J (α.u (D.constr.pt i))) N := by
  set z := D.constr.pt i
  have hz := D.constr_pt_mem i
  let d : E2 →L[ℝ] E := dAt α.u z
  obtain ⟨hinj, hpos⟩ := D.stab.symplectic z hz
  have hc : IsCompl (LinearMap.range (d : E2 →ₗ[ℝ] E)) (D.constr.H i) := D.T.isCompl_tangent hz
  let e : E2 ≃ₗ[ℝ] LinearMap.range (d : E2 →ₗ[ℝ] E) := LinearEquiv.ofInjective (d : E2 →ₗ[ℝ] E) hinj
  let N : (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E :=
    ((LinearEquiv.refl ℝ _).prodCongr e).trans (Submodule.prodEquivOfIsCompl _ _ hc.symm)
  have hN : ∀ h x, N (h, x) = (h : E) + d x := fun h x =>
    Submodule.coe_prodEquivOfIsCompl' _ _ hc.symm (h, e x)
  refine ⟨N, hN, ?_⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ ↥(D.constr.H i)) with h0 | h0
  · have hs : Subsingleton ↥(D.constr.H i) := Module.finrank_zero_iff.1 h0
    have hH : (0 : Module.End ℝ ↥(D.constr.H i)) * 0 = -1 := Subsingleton.elim _ _
    refine ⟨0, hH, ?_⟩
    let r : (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E2 := LinearEquiv.ofBijective
      (LinearMap.snd ℝ ↥(D.constr.H i) E2)
      ⟨fun v w h => Prod.ext (Subsingleton.elim _ _) h, fun x => ⟨(0, x), rfl⟩⟩
    have hr : ∀ w, r w = w.2 := fun _ => rfl
    let A : E2 ≃ₗ[ℝ] E := r.symm.trans N
    have hA : ∀ x, A x = d x := fun x => by
      change N (r.symm x) = d x
      have e1 : r.symm x = (0, x) := by rw [LinearEquiv.symm_apply_eq]; rfl
      rw [e1, hN]; simp
    have h2d : finrank ℝ E2 = 2 := by simp
    have h1 : PreservesRay (almostComplex_sq α.dom.j z) (almostComplex_sq J (α.u z)) A :=
      preservesRay_of_form (almostComplex_sq α.dom.j z) (almostComplex_sq J (α.u z)) h2d A
        ((ContinuousLinearMap.coeLM ℝ).comp (om.form (α.u z) : E →ₗ[ℝ] E →L[ℝ] ℝ)) (om.antisymm _)
        (fun x hx => by rw [hA, hA]; exact hpos x hx) (hJ _)
    have h2 : PreservesRay (prodJ_sq hH (almostComplex_sq α.dom.j z)) (almostComplex_sq α.dom.j z) r :=
      PreservesRay.of_linear _ _ _ fun _ => rfl
    have h3 : N = r.trans A := LinearEquiv.ext fun w => by
      change N w = N (r.symm (r w)); rw [LinearEquiv.symm_apply_apply]
    rw [h3]; exact h2.trans h1
  · exact exists_constraint_structure (almostComplex_sq J (α.u z)) (almostComplex_sq α.dom.j z) N h0

end GoodData

end GWMemoir.General
