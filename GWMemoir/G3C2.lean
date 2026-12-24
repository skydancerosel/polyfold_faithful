import GWMemoir.G3C1
import GWMemoir.G2E1
import Polyfold.Chapter12.BumpEp
import Polyfold.Chapter14.NormControl
import Polyfold.Chapter15.CylinderExtensionBump
import Polyfold.Chapter16.PolyfoldFredholmSections

/-!
# Cut-off functions and the control of the norm

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 13.2.3,
13.2.10, 16.5.1, 16.5.4, 16.6.3 and Theorem 12.3.2.

* **`g3c_cutoff`**: for a compact set `K` in the orbit space of an ep-groupoid with sc-smooth bump
  functions and an open `U ⊇ K`, an invariant sc-smooth `β` with values in `[0, 1]`, `β = 1` over an
  open neighbourhood of `K`, `supp β` over `U`.
* `g3c_exists_norm_lt`: over a compact set the norm of an sc⁺-multisection is bounded, and the bound
  holds over an open set.
* `g3cPt`, `g3cFn`: the function on the charts of the family given by an invariant function on the
  model; `g3cFun`: the function on the model given by a function on the charts.
* **`g3cLam_smul`**: `Λ_{β b} = β ⊙ Λ_b` (Definition 13.2.10).
* `g3cT`: the class of `Λ_b`, an sc⁺-multisection of the bundle `g2eBun hH`;
  **`eq_g3cLam_of_mk_eq`**: its only representative on the model is `Λ_b`.
* **`exists_isControlledBy_g3cT`**: for a compact set `K ⊆ U` and an auxiliary norm `n` there are a
  cut-off function `β` and `t₀ > 0` such that the class of `Λ_{t β b}` is controlled by `(n, U)` for
  all `0 ≤ t ≤ t₀`; `exists_isControlledBy_of_controlsCompactness`: the case of the solution set.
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
open Polyfold.StrongPolyfoldBundleStructure
open GroupoidStr (TransitionSet)

/-! ## 1. Cut-off functions on an ep-groupoid -/

section Cut

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}

/-- **Cut-off functions**: `β = 1` over a neighbourhood of the compact set `K`, `supp β` over the
open set `U`. -/
theorem g3c_cutoff (h : X.PObj.AdmitsBumpFunctions) {K U : Set X.OrbitSpace} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ β : Obj → ℝ, X.PObj.IsScSmoothMap realPolyfold β ∧ (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      (∀ φ : Mor, β (X.src φ) = β (X.tgt φ)) ∧ tsupport β ⊆ X.π ⁻¹' U ∧
      ∃ N : Set X.OrbitSpace, IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧ ∀ x, X.π x ∈ N → β x = 1 := by
  classical
  have hp := EpGroupoid.theorem_12_3_2_1.2 h
  have hUo : IsOpen (X.π ⁻¹' U) := hU.preimage X.continuous_π
  have hUs : X.IsSaturated (X.π ⁻¹' U) := by
    change X.π ⁻¹' (X.π '' (X.π ⁻¹' U)) = X.π ⁻¹' U
    rw [image_preimage_eq _ X.surjective_π]
  have hz : ∀ z : K, ∃ x, X.π x = z.1 := fun z => X.surjective_π z.1
  choose x hx using hz
  have hb := fun z : K => EpGroupoid.theorem_12_3_2_2 hp hUo hUs
    (show x z ∈ X.π ⁻¹' U by rw [mem_preimage, hx]; exact hKU z.2)
  choose β hβ hβ01 hβ1 hβU hβinv using hb
  let V : K → Set X.OrbitSpace := fun z => X.π '' {y | 1 / 2 < β z y}
  have hVo : ∀ z, IsOpen (V z) := fun z =>
    X.proposition_7_1_8 _ (isOpen_lt continuous_const (continuousOn_univ.1 (hβ z).continuousOn))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo fun z hz => mem_iUnion.2
    ⟨⟨z, hz⟩, x ⟨z, hz⟩, by change (1 : ℝ) / 2 < _; rw [hβ1]; norm_num, hx ⟨z, hz⟩⟩
  have hval : ∀ z y, X.π y ∈ V z → 1 / 2 < β z y := by
    rintro z y ⟨y', hy', e⟩
    obtain ⟨φ, rfl, rfl⟩ := X.π_eq_π_iff.1 e
    rw [← hβinv]
    exact hy'
  have hVU : ∀ z, V z ⊆ U := by
    rintro z _ ⟨y, hy, rfl⟩
    refine hβU z (subset_tsupport _ ?_)
    rw [mem_support]
    intro h0
    change (1 : ℝ) / 2 < β z y at hy
    rw [h0] at hy
    norm_num at hy
  refine ⟨fun y => Real.smoothTransition (2 * ∑ z ∈ t, β z y), ?_, fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun φ => ?_, ?_,
    ⋃ z ∈ t, V z, isOpen_biUnion fun z _ => hVo z, ht, iUnion₂_subset fun z _ => hVU z,
    fun y hy => ?_⟩
  · exact ((isScSmoothMap_real_const 2).real_mul
      (isScSmoothMap_real_finsetSum t fun z _ => hβ z)).comp_contDiff Real.smoothTransition.contDiff
  · simp only [hβinv]
  · have hcl : IsClosed (⋃ z ∈ t, tsupport (β z)) :=
      t.finite_toSet.isClosed_biUnion fun z _ => isClosed_tsupport _
    refine (closure_minimal (fun y hy => ?_) hcl).trans (iUnion₂_subset fun z _ => hβU z)
    by_contra hn
    refine hy ?_
    have h0 : ∀ z ∈ t, β z y = 0 := fun z hz => by
      by_contra h0
      exact hn (mem_iUnion₂.2 ⟨z, hz, subset_tsupport _ h0⟩)
    change Real.smoothTransition _ = 0
    rw [Finset.sum_eq_zero h0, mul_zero]
    exact Real.smoothTransition.zero_of_nonpos le_rfl
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 := hval z y hyz
    have h2 : β z y ≤ ∑ z ∈ t, β z y :=
      Finset.single_le_sum (f := fun z => β z y) (fun z _ => (hβ01 z y).1) hz
    linarith

end Cut

section Norm

universe u

variable {A : SEP.{u}}

/-- **Over a compact set the norm of an sc⁺-multisection is bounded**, and the bound holds over an
open set of the orbit space. -/
theorem g3c_exists_norm_lt {N : A.B.One → ℝ} (hN : A.E.IsAuxNorm N) {Λ : A.W → ℚ≥0}
    (hΛ : IsScPlusMultisection A Λ) {K : Set A.X.OrbitSpace} (hK : IsCompact K) :
    ∃ (m : ℕ) (V : Set A.X.OrbitSpace), IsOpen V ∧ K ⊆ V ∧
      ∀ x, A.X.π x ∈ V → pointwiseNorm N Λ x < m := by
  let V : ℕ → Set A.X.OrbitSpace := fun m => A.X.π '' {x | pointwiseNorm N Λ x < m}
  have hVo : ∀ m, IsOpen (V m) := fun m =>
    A.X.proposition_7_1_8 _ (isOpen_pointwiseNorm_lt hN.isAuxNorm hΛ continuous_const)
  have hmono : Monotone V := fun m m' h => image_mono fun x hx =>
    lt_of_lt_of_le (mem_ofPred_eq ▸ hx) (Nat.cast_le.2 h)
  obtain ⟨m, hm⟩ := hK.elim_directed_cover V hVo (fun z _ => by
    obtain ⟨x, rfl⟩ := A.X.surjective_π z
    obtain ⟨m, hm⟩ := exists_nat_gt (pointwiseNorm N Λ x)
    exact mem_iUnion.2 ⟨m, x, hm, rfl⟩) hmono.directed_le
  refine ⟨m, V m, hVo m, hm, ?_⟩
  rintro y ⟨y', hy', e⟩
  obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 e
  rw [pointwiseNorm_tgt hN hΛ]
  exact hy'

end Norm

/-! ## 2. Functions on the charts and on the model -/

section Fam

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T) {k : ℕ} (b : G3Br T k)

local notation "MM" => g2fMX hH

/-- The point `q ∈ O_i` as a point of the model, for an index of the model. -/
abbrev g3cMk (i : G2cIx Φ) (q : (Φ i.1).O) : (MM).Obj := ⟨ULift.up i, q⟩

/-- Equal uniformizers have the same points. -/
def g3cCast {Ψ Ψ' : C.Uniformizer} (e : Ψ = Ψ') (q : Ψ'.O) : Ψ.O := e ▸ q

/-- The point `q ∈ O_i`, `i` any index of the family, as a point of the model. -/
def g3cPt (i : κ) (q : (Φ i).O) : (MM).Obj :=
  g3cMk hH (g2cIx_exists (Φ := Φ) i).choose (g3cCast (g2cIx_exists (Φ := Φ) i).choose_spec q)

/-- A transition between two uniformizers of the family as a morphism of the model. -/
theorem g3c_exists_mor {Ψ Ψ' : C.Uniformizer} (i j : G2cIx Φ) (e : Φ i.1 = Ψ) (e' : Φ j.1 = Ψ')
    (h : Ψ.Trans Ψ') : ∃ σ : (MM).Mor, (MM).X.src σ = g3cMk hH i (g3cCast e h.src) ∧
      (MM).X.tgt σ = g3cMk hH j (g3cCast e' h.tgt) := by
  subst e e'
  exact ⟨⟨(ULift.up i, ULift.up j), h⟩, rfl, rfl⟩

theorem g3cPt_trans (i j : κ) (h : (Φ i).Trans (Φ j)) : ∃ σ : (MM).Mor,
    (MM).X.src σ = g3cPt hH i h.src ∧ (MM).X.tgt σ = g3cPt hH j h.tgt :=
  g3c_exists_mor hH _ _ (g2cIx_exists (Φ := Φ) i).choose_spec
    (g2cIx_exists (Φ := Φ) j).choose_spec h

theorem g3cPt_self (i : G2cIx Φ) (q : (Φ i.1).O) : ∃ σ : (MM).Mor,
    (MM).X.src σ = g3cMk hH i q ∧ (MM).X.tgt σ = g3cPt hH i.1 q :=
  g3c_exists_mor hH i _ rfl (g2cIx_exists (Φ := Φ) i.1).choose_spec
    (TransitionSet.unit q : (Φ i.1).Trans (Φ i.1))

/-- **The function on the charts given by an invariant sc-smooth function on the model.** -/
def g3cFn (β : (MM).Obj → ℝ) (hβ : (MM).X.PObj.IsScSmoothMap realPolyfold β)
    (hinv : ∀ φ : (MM).Mor, β ((MM).X.src φ) = β ((MM).X.tgt φ)) : G3Fn Φ where
  toFun i q := β (g3cPt hH i q)
  inv i j h := by
    obtain ⟨σ, h1, h2⟩ := g3cPt_trans hH i j h
    rw [← h1, ← h2, hinv]
  smooth i := by
    have key : ∀ (Ψ : C.Uniformizer) (i' : G2cIx Φ) (e : Φ i'.1 = Ψ),
        Ψ.P.IsScSmoothMap realPolyfold fun q => β (g3cMk hH i' (g3cCast e q)) := by
      rintro _ i' rfl
      exact (MPolyfold.isScSmoothMap_sigma_iff
        (P := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P)).1 hβ (ULift.up i')
    exact key _ _ (g2cIx_exists (Φ := Φ) i).choose_spec

theorem g3cFn_apply (β : (MM).Obj → ℝ) (hβ : (MM).X.PObj.IsScSmoothMap realPolyfold β)
    (hinv : ∀ φ : (MM).Mor, β ((MM).X.src φ) = β ((MM).X.tgt φ)) (i : G2cIx Φ)
    (q : (Φ i.1).O) : (g3cFn hH β hβ hinv).toFun i.1 q = β (g3cMk hH i q) := by
  obtain ⟨σ, h1, h2⟩ := g3cPt_self hH i q
  change β (g3cPt hH i.1 q) = _
  rw [← h1, ← h2, hinv]

/-- The function on the model given by a function on the charts. -/
def g3cFun (β : G3Fn Φ) : (MM).Obj → ℝ := fun x => β.toFun x.1.down.1 x.2

theorem g3cFun_smooth (β : G3Fn Φ) : (MM).X.PObj.IsScSmoothMap realPolyfold (g3cFun hH β) :=
  (MPolyfold.isScSmoothMap_sigma_iff (P := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P)).2
    fun i => β.smooth i.down.1

theorem g3cFun_inv (β : G3Fn Φ) (φ : (MM).Mor) :
    g3cFun hH β ((MM).X.src φ) = g3cFun hH β ((MM).X.tgt φ) := by
  obtain ⟨⟨i, j⟩, a⟩ := φ
  exact β.inv i.down.1 j.down.1 a

/-! ## 3. `Λ_{β b} = β ⊙ Λ_b` -/

/-- Multiplication in the fibre of the model. -/
theorem g3c_smul_mk (x : (MM).Obj) (u : (MM).P ⁻¹' {x}) (v : (D x.1.down.1).rep.L x.2)
    (hu : (u : (MM).W) = ⟨x.1, (D x.1.down.1).lift x.2 v⟩) (a : ℝ) :
    ((a • u : (MM).P ⁻¹' {x}) : (MM).W) = ⟨x.1, (D x.1.down.1).lift x.2 (a • v)⟩ := by
  let q' : (Φ x.1.down.1).O := x.2
  let v' : (D x.1.down.1).rep.L q' := v
  let u' : (D x.1.down.1).p ⁻¹' {q'} := ((D x.1.down.1).fiber q').symm v'
  have h1 := ((g2fSg hH x.1.down).fiber_linear q' x (mem_univ _) rfl).map_smul a u'
  have h3 : a • u' = ((D x.1.down.1).fiber q').symm (a • v') := (map_smul _ _ _).symm
  rw [h3] at h1
  have hm : (g2fSg hH x.1.down).Φ u' ∈ (MM).P ⁻¹' {x} := by
    have := u.2
    rwa [hu] at this
  have h4 : u = ⟨(g2fSg hH x.1.down).Φ u', hm⟩ := Subtype.ext hu
  rw [h4]
  exact (congrArg Subtype.val h1).symm

theorem g3cCount_smul_zero (β : G3Fn Φ) {i : κ} {q : (Φ i).O} (h : β.toFun i q = 0) :
    g3cCount (b.smul β) i q 0 = k := by
  classical
  unfold g3cCount
  rw [Finset.filter_true_of_mem fun l _ => by rw [G3Br.smul_val, h, zero_smul],
    Finset.card_univ, Fintype.card_fin]

theorem g3cCount_smul_of_ne (β : G3Fn Φ) {i : κ} {q : (Φ i).O} (h : β.toFun i q = 0)
    {v : (D i).rep.L q} (hv : v ≠ 0) : g3cCount (b.smul β) i q v = 0 := by
  classical
  unfold g3cCount
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ hl => hv ?_)
  rw [hl, G3Br.smul_val, h, zero_smul]

theorem g3cCount_smul (β : G3Fn Φ) {i : κ} {q : (Φ i).O} (h : β.toFun i q ≠ 0)
    (v : (D i).rep.L q) :
    g3cCount (b.smul β) i q v = g3cCount b i q ((β.toFun i q)⁻¹ • v) := by
  classical
  unfold g3cCount
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  rw [G3Br.smul_val, inv_smul_eq_iff₀ h]

/-- `Λ_{β b}` in the fibre over `x`. -/
theorem g3cLam_smulAt (hk : 0 < k) (β : G3Fn Φ) (x : (MM).Obj) (u : (MM).P ⁻¹' {x}) :
    g3cLam hH (b.smul β) (u : (MM).W) = smulAt (g3cFun hH β x) (g3cLam hH b) x u := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, (u : (MM).W) = ⟨x.1, (D x.1.down.1).lift x.2 v⟩ := by
    obtain ⟨⟨i, y⟩, hy⟩ := u
    obtain rfl : (⟨i, (D i.down.1).p y⟩ : (MM).Obj) = x := hy
    exact ⟨_, congrArg (Sigma.mk i) (g3c_lift_fiber _ y rfl).symm⟩
  have hinj : ∀ {v v' : (D x.1.down.1).rep.L x.2}, (⟨x.1, (D x.1.down.1).lift x.2 v⟩ : (MM).W) =
      ⟨x.1, (D x.1.down.1).lift x.2 v'⟩ → v = v' := fun h =>
    g3c_lift_injective _ _ (eq_of_heq (Sigma.mk.inj h).2)
  have h00 : ((0 : (MM).P ⁻¹' {x}) : (MM).W) = ⟨x.1, (D x.1.down.1).lift x.2 0⟩ := by
    have e := g3c_smul_mk hH x u v hv 0
    rwa [zero_smul, zero_smul] at e
  have hu0 : u = 0 ↔ v = 0 := by
    constructor
    · rintro rfl
      exact hinj (hv.symm.trans h00)
    · rintro rfl
      exact Subtype.ext (hv.trans h00.symm)
  have hk' : (k : ℚ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have e1 : g3cLam hH (b.smul β) (u : (MM).W) =
      (g3cCount (b.smul β) x.1.down.1 x.2 v : ℚ≥0) / k := by
    rw [hv]; exact g3cLam_mk hH (b.smul β) x.1 x.2 v
  rw [e1]
  unfold smulAt
  split_ifs with h0 hu
  · obtain rfl := hu0.1 hu
    have h1 : g3cCount (b.smul β) x.1.down.1 x.2 0 = k := g3cCount_smul_zero b β h0
    rw [h1, div_self hk']
  · have h1 : g3cCount (b.smul β) x.1.down.1 x.2 v = 0 :=
      g3cCount_smul_of_ne b β h0 fun h => hu (hu0.2 h)
    rw [h1, Nat.cast_zero, zero_div]
  · rw [g3c_smul_mk hH x u v hv]
    refine Eq.trans ?_ (g3cLam_mk hH b x.1 x.2 _).symm
    exact congrArg (fun n : ℕ => (n : ℚ≥0) / k) (g3cCount_smul b β h0 v)

/-- **`Λ_{β b} = β ⊙ Λ_b`** (Definition 13.2.10). -/
theorem g3cLam_smul (hk : 0 < k) (β : G3Fn Φ) :
    g3cLam hH (b.smul β) = multisectionSmulFun (g3cFun hH β) (g3cLam hH b) := by
  funext w
  exact g3cLam_smulAt hH b hk β ((MM).P w) (toFib w)

/-! ## 4. The class and the control -/

variable (hk : 0 < k)

/-- The orbit space `Z` of the family, with the topology of the polyfold. -/
abbrev g3cZ : Type 1 := (g2cGCT hH.base).toGroupoidStr.OrbitSpace

/-- The total space of the bundle over `Z`. -/
abbrev g3cY : Type 1 := (g2cBdl hH).groupoid.OrbitSpace

/-- The class in `Z` of the object of `q ∈ O_i`. -/
abbrev g3cCl (i : κ) (q : (Φ i).O) : g3cZ hH := C.toGroupoidStr.π ((Φ i).obj q)

/-- The structure of the bundle `g2eBun hH` with the model `g2fMX hH`. -/
abbrev g3cStr : StrongPolyfoldBundleStructure (g2cBdl hH).proj.orbitMap :=
  g2cStructure (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
    (g2cBdlC hH)

/-- The homeomorphism from the orbit space of the model onto `Z`. -/
abbrev g3cγ : (MM).X.OrbitSpace ≃ₜ g3cZ hH := (g3cStr hH).γ

/-- **The sc⁺-multisection of the strong polyfold bundle given by the branches `b`**: the class of
`Λ_b` (Definition 16.5.1). -/
def g3cT : ScPlusMultisection (g2eBun hH) :=
  ⟦ofFunctor (g3cStr hH) rfl (g3cLam hH b) (isScPlusMultisection_g3cLam hH b hk)⟧

/-- **The representative of the class on the model is `Λ_b`.** -/
theorem eq_g3cLam_of_mk_eq {Λ' : (MM).W → ℚ≥0} (hΛ : IsScPlusMultisection (MM) Λ')
    (h : (⟦ofFunctor (g3cStr hH) rfl Λ' hΛ⟧ : ScPlusMultisection (g2eBun hH)) = g3cT hH b hk) :
    Λ' = g3cLam hH b := by
  funext w
  have h1 := congrFun (congrArg ScPlusMultisection.toFun h)
    ((g3cStr hH).Γ ((g3cStr hH).A.E.toEpGroupoid.π w))
  have ca := (ofFunctor (c := g2eBun hH) (g3cStr hH) rfl Λ' hΛ).comm w
  have cb := (ofFunctor (c := g2eBun hH) (g3cStr hH) rfl (g3cLam hH b)
    (isScPlusMultisection_g3cLam hH b hk)).comm w
  exact ca.symm.trans (h1.trans cb)

/-- The class in the orbit space of the object of `q ∈ O_i`. -/
theorem g3cPt_class (i : κ) (q : (Φ i).O) :
    g3cγ hH ((MM).X.π (g3cPt hH i q)) = g3cCl hH i q := by
  have key : ∀ (Ψ : C.Uniformizer) (i' : G2cIx Φ) (e : Φ i'.1 = Ψ) (q : Ψ.O),
      g3cγ hH ((MM).X.π (g3cMk hH i' (g3cCast e q))) = C.toGroupoidStr.π (Ψ.obj q) := by
    rintro _ i' rfl q
    rfl
  exact key _ _ (g2cIx_exists (Φ := Φ) i).choose_spec q

/-- **A cut-off function `β` for `K ⊆ U`** in the orbit space `Z`: values in `[0, 1]`, `β = 1` over
an open neighbourhood of `K`, the support over `U`. -/
structure G3Cut (K U : Set (g3cZ hH)) (β : G3Fn Φ) : Prop where
  mem_Icc : ∀ i q, β.toFun i q ∈ Icc (0 : ℝ) 1
  eq_one : ∃ N : Set (g3cZ hH), IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧
    ∀ i q, g3cCl hH i q ∈ N → β.toFun i q = 1
  supp : closure {z | ∃ i q, g3cCl hH i q = z ∧ β.toFun i q ≠ 0} ⊆ U

theorem G3Cut.mono {K U U' : Set (g3cZ hH)} {β : G3Fn Φ} (h : G3Cut hH K U β) (hU : U ⊆ U') :
    G3Cut hH K U' β :=
  ⟨h.mem_Icc, let ⟨N, h1, h2, h3, h4⟩ := h.eq_one; ⟨N, h1, h2, h3.trans hU, h4⟩, h.supp.trans hU⟩

/-- `β = 1` over `K`. -/
theorem G3Cut.one_of_mem {K U : Set (g3cZ hH)} {β : G3Fn Φ} (h : G3Cut hH K U β) {i : κ}
    {q : (Φ i).O} (hq : g3cCl hH i q ∈ K) : β.toFun i q = 1 := by
  obtain ⟨N, -, h2, -, h4⟩ := h.eq_one
  exact h4 i q (h2 hq)

/-- `β = 0` off `U`. -/
theorem G3Cut.zero_of_notMem {K U : Set (g3cZ hH)} {β : G3Fn Φ} (h : G3Cut hH K U β) {i : κ}
    {q : (Φ i).O} (hq : g3cCl hH i q ∉ U) : β.toFun i q = 0 := by
  by_contra h0
  exact hq (h.supp (subset_closure ⟨i, q, rfl, h0⟩))

variable (hb : ∀ i, (Φ i).P.AdmitsBumpFunctions)

include hb in
/-- **Cut-off functions on the charts**, and on the model. -/
theorem exists_g3Cut {K U : Set (g3cZ hH)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ β : G3Fn Φ, G3Cut hH K U β := by
  have hK' : IsCompact ((g3cγ hH) ⁻¹' K) := (g3cγ hH).isCompact_preimage.2 hK
  obtain ⟨β, h1, h2, h3, h4, N, hN, hKN, hNU, h5⟩ := g3c_cutoff (X := (MM).X) (g2fMX_bump hH hb) hK'
    (hU.preimage (g3cγ hH).continuous) (preimage_mono hKU)
  refine ⟨g3cFn hH β h1 h3, fun i q => h2 _, ⟨(g3cγ hH).symm ⁻¹' N,
    hN.preimage (g3cγ hH).symm.continuous, fun z hz => hKN ?_, fun z hz => ?_,
    fun i q hq => h5 _ ?_⟩, ?_⟩
  · change g3cγ hH ((g3cγ hH).symm z) ∈ K
    rwa [Homeomorph.apply_symm_apply]
  · have := hNU hz
    change g3cγ hH ((g3cγ hH).symm z) ∈ U at this
    rwa [Homeomorph.apply_symm_apply] at this
  · have : (g3cγ hH).symm (g3cCl hH i q) ∈ N := hq
    rwa [← g3cPt_class, Homeomorph.symm_apply_apply] at this
  · have hsat : (MM).X.IsSaturated (support β) := (MM).X.isSaturated_iff.2 fun φ hφ => by
      exact fun h0 => hφ ((h3 φ).trans h0)
    have e : (MM).X.π '' tsupport β = closure ((MM).X.π '' support β) :=
      ((MM).X.lemma_12_4_4_1 hsat).symm
    have e2 : closure ((g3cγ hH) '' ((MM).X.π '' support β)) =
        (g3cγ hH) '' ((MM).X.π '' tsupport β) := by
      rw [e, (g3cγ hH).image_closure]
    refine (closure_mono (t := (g3cγ hH) '' ((MM).X.π '' support β)) ?_).trans ?_
    · rintro _ ⟨i, q, rfl, h0⟩
      exact ⟨_, ⟨g3cPt hH i q, h0, rfl⟩, g3cPt_class hH i q⟩
    · rw [e2]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact h4 hx

include hk in
/-- `N(Λ_{γ b}) ≤ |γ| N(Λ_b)` on the model. -/
theorem pointwiseNorm_g3cLam_smul_le {N : (MM).B.One → ℝ} (hN : (MM).E.IsAuxNorm N) (γ : G3Fn Φ)
    (x : (MM).Obj) : pointwiseNorm N (g3cLam hH (b.smul γ)) x ≤
      |g3cFun hH γ x| * pointwiseNorm N (g3cLam hH b) x := by
  have hΛ' := isScPlusMultisection_g3cLam hH (b.smul γ) hk
  have e := g3cLam_smul hH b hk γ
  have h := pointwiseNorm_smulFun_le hN.isAuxNorm (isScPlusMultisection_g3cLam hH b hk)
    (β := g3cFun hH γ) (e ▸ hΛ') x
  rwa [← e] at h

include hk in
/-- `N(Λ_{t β b}) ≤ 1` on the model, if `N(Λ_b) < m` where `β ≠ 0` and `0 ≤ t ≤ 1/m`. -/
theorem pointwiseNorm_g3cLam_le_one {N : (MM).B.One → ℝ} (hN : (MM).E.IsAuxNorm N) {β : G3Fn Φ}
    {m : ℕ} (h01 : ∀ i q, β.toFun i q ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x, g3cFun hH β x ≠ 0 → pointwiseNorm N (g3cLam hH b) x < m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * m ≤ 1) (x : (MM).Obj) :
    pointwiseNorm N (g3cLam hH (b.smul ((G3Fn.const t).mul β))) x ≤ 1 := by
  refine (pointwiseNorm_g3cLam_smul_le hH b hk hN _ x).trans ?_
  have hfun : g3cFun hH ((G3Fn.const t).mul β) x = t * g3cFun hH β x := rfl
  rw [hfun]
  by_cases h0 : g3cFun hH β x = 0
  · rw [h0, mul_zero, abs_zero, zero_mul]; exact zero_le_one
  have h1 : g3cFun hH β x ∈ Icc (0 : ℝ) 1 := h01 x.1.down.1 x.2
  have h2 : |t * g3cFun hH β x| ≤ t := by
    rw [abs_of_nonneg (mul_nonneg ht0 h1.1)]
    exact mul_le_of_le_one_right ht0 h1.2
  exact (mul_le_mul h2 (hm x h0).le (pointwiseNorm_nonneg hN.isAuxNorm _ _) ht0).trans ht

/-- **The bound of the norm of `t β b`**: if `n(Λ_b) < m` over `V` and the support of `β` is over
`U ∩ V`, the class of `Λ_{t β b}` is controlled by `(n, U)` for `0 ≤ t ≤ 1/m`. -/
theorem isControlledBy_of_norm_lt {n : g3cY hH → ℝ} (hn : (g2eBun hH).IsAuxNorm n)
    {K U V : Set (g3cZ hH)} {m : ℕ}
    (hV : ∀ x : (MM).Obj, g3cγ hH ((MM).X.π x) ∈ V →
      pointwiseNorm ((g3cStr hH).normOf n) (g3cLam hH b) x < m)
    {β : G3Fn Φ} (hβ : G3Cut hH K (U ∩ V) β) {t : ℝ} (ht0 : 0 ≤ t) (ht : t * m ≤ 1) :
    (g3cT hH (b.smul ((G3Fn.const t).mul β)) hk).IsControlledBy n U := by
  have hN : (MM).E.IsAuxNorm ((g3cStr hH).normOf n) := hn (g3cStr hH) rfl
  have hΛ' := isScPlusMultisection_g3cLam hH (b.smul ((G3Fn.const t).mul β)) hk
  have hsupp : ∀ x : (MM).Obj, g3cFun hH β x ≠ 0 → g3cγ hH ((MM).X.π x) ∈ U ∩ V := by
    rintro ⟨i, q⟩ hx
    exact hβ.supp (subset_closure ⟨i.down.1, q, rfl, hx⟩)
  set a := ofFunctor (c := g2eBun hH) (g3cStr hH) rfl
    (g3cLam hH (b.smul ((G3Fn.const t).mul β))) hΛ' with ha
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (g3cStr hH).surjective_γπ z
    have h := normLam_eq (c := g2eBun hH) (S := g3cStr hH) rfl n
      (g3cLam hH (b.smul ((G3Fn.const t).mul β))) a.lam x fun w _ => a.comm w
    exact h.le.trans (pointwiseNorm_g3cLam_le_one hH b hk hN hβ.mem_Icc
      (fun x hx => hV x (hsupp x hx).2) ht0 ht x)
  · have hrem := remark_16_5_3 a
    change ScPlusMultisection.domSupp ⟦a⟧ ⊆ U
    rw [← hrem]
    have hcont : Continuous fun x : (MM).Obj => g3cγ hH ((MM).X.π x) :=
      (g3cStr hH).continuous_γπ
    have hsub : SBLocalization.domSupp (g3cLam hH (b.smul ((G3Fn.const t).mul β))) ⊆
        (fun x : (MM).Obj => g3cγ hH ((MM).X.π x)) ⁻¹'
          closure {z | ∃ i q, g3cCl hH i q = z ∧ β.toFun i q ≠ 0} := by
      rw [g3cLam_smul hH b hk]
      refine (domSupp_smulFun_subset _ (isClosed_closure.preimage hcont) ?_).trans
        inter_subset_left
      rintro ⟨i, q⟩ hx
      exact subset_closure ⟨i.down.1, q, rfl, right_ne_zero_of_mul hx⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hβ.supp (hsub hx)).1

include hb in
/-- **Control** (Definition 16.5.4): for a compact set `K` of the orbit space, an open `U ⊇ K` and
an auxiliary norm `n` there are a cut-off function `β` for `K ⊆ U` and `t₀ > 0` such that for all
`0 ≤ t ≤ t₀` the class of `Λ_{t β b}` is controlled by `(n, U)`. -/
theorem exists_isControlledBy_g3cT {K U : Set (g3cZ hH)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {n : g3cY hH → ℝ} (hn : (g2eBun hH).IsAuxNorm n) :
    ∃ (β : G3Fn Φ) (t₀ : ℝ), G3Cut hH K U β ∧ 0 < t₀ ∧ ∀ t, 0 ≤ t → t ≤ t₀ →
      (g3cT hH (b.smul ((G3Fn.const t).mul β)) hk).IsControlledBy n U := by
  have hK' : IsCompact ((g3cγ hH) ⁻¹' K) := (g3cγ hH).isCompact_preimage.2 hK
  obtain ⟨m, V, hVo, hKV, hV⟩ := g3c_exists_norm_lt (A := MM) (hn (g3cStr hH) rfl)
    (isScPlusMultisection_g3cLam hH b hk) hK'
  have hVo' : IsOpen ((g3cγ hH).symm ⁻¹' V) := hVo.preimage (g3cγ hH).symm.continuous
  obtain ⟨β, hβ⟩ := exists_g3Cut hH hb (U := U ∩ (g3cγ hH).symm ⁻¹' V) hK (hU.inter hVo')
    fun z hz => ⟨hKU hz, hKV (by
      change g3cγ hH ((g3cγ hH).symm z) ∈ K
      rwa [Homeomorph.apply_symm_apply])⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  refine ⟨β, 1 / (m + 1), hβ.mono hH inter_subset_left, by positivity, fun t h0 ht => ?_⟩
  refine isControlledBy_of_norm_lt hH b hk hn (m := m) (fun x hx => hV x ?_) hβ h0 ?_
  · have hx' : (g3cγ hH).symm (g3cγ hH ((MM).X.π x)) ∈ V := hx
    rwa [Homeomorph.symm_apply_apply] at hx'
  · calc t * m ≤ 1 / (m + 1) * m := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hm]; linarith

include hb in
/-- **Control for a pair controlling compactness** (Definition 16.6.3): for an sc-smooth section `s`
of the bundle with compact solution set and a pair `(n, U)` controlling compactness there are a
cut-off function `β`, equal to `1` near the solution set and supported over `U`, and `t₀ > 0` such
that the class of `Λ_{t β b}` is controlled by `(n, U)` for `0 ≤ t ≤ t₀`. -/
theorem exists_isControlledBy_of_controlsCompactness {s : ScSection (g2eBun hH)}
    (hs : s.HasCompactSolutionSet) {n : g3cY hH → ℝ} {U : Set (g3cZ hH)}
    (hcc : s.ControlsCompactness n U) :
    ∃ (β : G3Fn Φ) (t₀ : ℝ), G3Cut hH s.solutionSet U β ∧ 0 < t₀ ∧ ∀ t, 0 ≤ t → t ≤ t₀ →
      (g3cT hH (b.smul ((G3Fn.const t).mul β)) hk).IsControlledBy n U :=
  exists_isControlledBy_g3cT hH b hk hb hs hcc.2.1 hcc.2.2.1 hcc.1

end Fam

end GWMemoir
