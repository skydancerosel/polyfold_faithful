import SFT.Perturbation.ProductPosition

/-!
# The branches of a product of multisections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 16; HWZ, *Polyfold and Fredholm Theory*, Theorem 15.1.1.

Let `Λ` be near `x` the product of multisections `Λ_b` at finitely many further points `x_b`, along a germ of variations (`VarGerm`). Then not only the weights multiply, but also the branches: the formal sum `T(f, Λ)(x)` of the linearizations is, read along the germ, the product of the formal
sums `T(f, Λ_b)(x_b)`.

* `wsum_family_eq`: two finite families of sc-smooth maps with weights, which have near `0` the same weighted counts of all values, have at `0` the same weighted counts of the pairs (value, derivative).
* `VarGerm.IsProductAlong`: `Λ` is along the germ the product of the `Λ_b`.
* `VarGerm.Related`: the operator `L` at `x` restricts along the germ to the operators `L_b` at `x_b`.
* **`VarGerm.sum_linearization_eq_prod`**: `∑_L T(f,Λ)(x)(L) S(L) = ∏_b ∑_{L_b} T(f,Λ_b)(x_b)(L_b) S_b(L_b)` for all functions with `S(L) = ∏_b S_b(L_b)` for related operators. In the application the `S`, `S_b` are signs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

open Linearization15

universe u

/-! ## 1. Weighted counts -/

section Counts

open scoped Classical

/-- Two finite families with weights of the same total mass, where the count of each value for the first one is at most the count for the second one, have the same counts. -/
theorem wsum_eq_of_le {ι κ Y : Type*} [Fintype ι] [Fintype κ] {a : ι → Y} {b : κ → Y} {σ : ι → ℚ≥0} {τ : κ → ℚ≥0} (hm : ∑ i, σ i = ∑ j, τ j) (h : ∀ v, wsum a σ v ≤ wsum b τ v) (v : Y) : wsum a σ v = wsum b τ v := by
  let S : Finset Y := (Finset.univ.image a ∪ Finset.univ.image b) ∪ {v}
  have h1 : ∑ q ∈ S, wsum a σ q = ∑ i, σ i := by
    unfold wsum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))))]
  have h2 : ∑ q ∈ S, wsum b τ q = ∑ j, τ j := by
    unfold wsum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))))]
  exact (Finset.sum_eq_sum_iff_of_le fun q _ => h q).1 (h1.trans (hm.trans h2.symm)) v (Finset.mem_union_right _ (Finset.mem_singleton_self v))

/-- The weighted count of a product family is the product of the weighted counts. -/
theorem wsum_pi {B : Type*} [Fintype B] {k : B → ℕ} {Y : B → Type*} (a : ∀ b, Fin (k b) → Y b) (σ : ∀ b, Fin (k b) → ℚ≥0) (v : ∀ b, Y b) :
    wsum (fun (j : ∀ b, Fin (k b)) b => a b (j b)) (fun j => ∏ b, σ b (j b)) v = ∏ b, wsum (a b) (σ b) (v b) := by
  unfold wsum
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ∀ b, a b (j b) = v b
  · rw [if_pos (funext h)]
    exact Finset.prod_congr rfl fun b _ => (if_pos (h b)).symm
  · rw [if_neg fun h' => h (congrFun h')]
    obtain ⟨b, hb⟩ := not_forall.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)).symm

/-- Two families with the same weighted counts give the same weighted sums of functions which agree at equal values. -/
theorem sum_eq_of_wsum_eq {ι κ Y R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R] (c : ℚ≥0 →+* R) {a : ι → Y} {b : κ → Y} {σ : ι → ℚ≥0} {τ : κ → ℚ≥0} (hσ : ∀ i, 0 < σ i) (hτ : ∀ j, 0 < τ j)
    (h : ∀ v, wsum a σ v = wsum b τ v) {S : ι → R} {T : κ → R} (hST : ∀ i j, a i = b j → S i = T j) (P : Y → Prop) :
    (∑ i, if P (a i) then c (σ i) * S i else 0) = ∑ j, if P (b j) then c (τ j) * T j else 0 := by
  have hex : ∀ i, ∃ j, b j = a i := fun i => by
    by_contra hne
    have h1 : wsum b τ (a i) = 0 := Finset.sum_eq_zero fun j _ => if_neg fun hj => hne ⟨j, hj⟩
    have h2 : 0 < wsum a σ (a i) := Finset.sum_pos' (fun _ _ => zero_le) ⟨i, Finset.mem_univ i, by rw [if_pos rfl]; exact hσ i⟩
    exact h2.ne' ((h _).trans h1)
  have hex' : ∀ j, ∃ i, a i = b j := fun j => by
    by_contra hne
    have h1 : wsum a σ (b j) = 0 := Finset.sum_eq_zero fun i _ => if_neg fun hi => hne ⟨i, hi⟩
    have h2 : 0 < wsum b τ (b j) := Finset.sum_pos' (fun _ _ => zero_le) ⟨j, Finset.mem_univ j, by rw [if_pos rfl]; exact hτ j⟩
    exact h2.ne' ((h _).symm.trans h1)
  -- one function of the values
  let F : Y → R := fun y => if h : ∃ i, a i = y then S h.choose else 0
  have hSS : ∀ i i', a i = a i' → S i = S i' := fun i i' hi => by
    obtain ⟨j, hj⟩ := hex i
    rw [hST i j hj.symm, hST i' j (hi.symm.trans hj.symm)]
  have hFa : ∀ i, F (a i) = S i := fun i => by
    have h1 : ∃ i', a i' = a i := ⟨i, rfl⟩
    change (if h : ∃ i', a i' = a i then S h.choose else 0) = _
    rw [dif_pos h1]
    exact hSS _ _ h1.choose_spec
  have hFb : ∀ j, F (b j) = T j := fun j => by
    obtain ⟨i, hi⟩ := hex' j
    rw [← hi, hFa, hST i j hi]
  let Z : Finset Y := Finset.univ.image a ∪ Finset.univ.image b
  have h1 : (∑ i, if P (a i) then c (σ i) * S i else 0) = ∑ q ∈ Z, c (wsum a σ q) * if P q then F q else 0 := by
    simp only [wsum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (a i) (fun q _ hq => by rw [if_neg hq.symm, map_zero, zero_mul]) fun hi => absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))) hi, if_pos rfl, hFa]
    split_ifs <;> simp
  have h2 : (∑ j, if P (b j) then c (τ j) * T j else 0) = ∑ q ∈ Z, c (wsum b τ q) * if P q then F q else 0 := by
    simp only [wsum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (b i) (fun q _ hq => by rw [if_neg hq.symm, map_zero, zero_mul]) fun hi => absurd (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))) hi, if_pos rfl, hFb]
    split_ifs <;> simp
  rw [h1, h2]
  exact Finset.sum_congr rfl fun q _ => by rw [h q]

/-- **Equal weighted counts give equal weighted counts of the derivatives** (the argument of Theorem 15.1.1 of HWZ for families of maps into several spaces). -/
theorem wsum_family_eq {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {B : Type*} {F : B → ScBanach} {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ι → ℚ≥0} {τ : κ → ℚ≥0}
    {a : ι → ∀ b, V 0 → F b 0} {a' : κ → ∀ b, V 0 → F b 0} (ha : ∀ i b, IsScSmooth (E := V) (F := F b) U (a i b)) (ha' : ∀ j b, IsScSmooth (E := V) (F := F b) U (a' j b))
    (hc : ∀ u ∈ U, ∀ v : ∀ b, F b 0, wsum (fun i b => a i b u) σ v = wsum (fun j b => a' j b u) τ v) (q : (∀ b, F b 0) × (∀ b, V 0 → F b 0)) :
    wsum (fun i => ((fun b => a i b 0), fun b => (⇑(scDeriv (E := V) (F := F b) U (a i b) 0) : V 0 → F b 0))) σ q =
      wsum (fun j => ((fun b => a' j b 0), fun b => (⇑(scDeriv (E := V) (F := F b) U (a' j b) 0) : V 0 → F b 0))) τ q := by
  have hUd := (relOpen_univ hU).isScDomain
  let sc : ι ⊕ κ → ∀ b, V 0 → F b 0 := Sum.elim a a'
  have hsc : ∀ α b, IsSc1 (E := V) (F := F b) U (sc α b) := fun α b => by
    cases α with
    | inl i => exact (ha i b).isSc1
    | inr j => exact (ha' j b).isSc1
  let Z := ↥(V.lvlSet U 1)
  let C : ι ⊕ κ → Z → ∀ b, F b 0 := fun α u b => sc α b (V.toBase 1 (u : V 1))
  let D : ι ⊕ κ → Z → ∀ b, V 0 → F b 0 := fun α u b => ⇑(scDeriv (E := V) (F := F b) U (sc α b) (u : V 1))
  have hC : ∀ α, ContinuousOn (C α) univ := fun α => (continuous_pi fun b => (continuousOn_comp_toBase_one (hsc α b).isSc0).domRestrict).continuousOn
  have hD : ∀ α, ContinuousOn (D α) univ := fun α => (continuous_pi fun b => (continuousOn_scDeriv_coe (hsc α b)).domRestrict).continuousOn
  have hloc : ∀ u ∈ (univ : Set Z), ∀ α β, C α =ᶠ[𝓝 u] C β → D α u = D β u := by
    intro u _ α β h
    refine funext fun b => congrArg DFunLike.coe (scDeriv_eq_of_eventuallyEq_lvl hUd (hsc α b) (hsc β b) u.2 ?_)
    rw [nhdsWithin_eq_map_subtype_coe u.2, Filter.EventuallyEq, Filter.eventually_map]
    exact h.mono fun w hw => congrFun hw b
  have h0' : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have key := wsum_pair_eq_of_isLocal C D σ τ isOpen_univ hC hD (fun u _ v => hc _ u.2 v) hloc (x₀ := (⟨0, h0'⟩ : Z)) (mem_univ _) q
  have e : V.toBase 1 (0 : V 1) = 0 := map_zero _
  simp only [C, D, sc, Sum.elim_inl, Sum.elim_inr, e] at key
  exact key

end Counts

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold

variable {A : SEP.{u}}

/-! ## 2. The branches along a germ -/

/-- **The branches of `Λ` along a germ `g` through `x`**, with their linearizations. -/
theorem LocalLinData.exists_branches {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (d : LocalLinData A Λ x) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) {g : V 0 → c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O) (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x)) :
    ∃ (k : ℕ) (s : Fin k → A.Obj → A.W) (σ : Fin k → ℚ≥0) (L : Fin k → A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) (U' : Set (V 0)), IsOpen U' ∧ (0 : V 0) ∈ U' ∧ U' ⊆ U ∧ (∀ i, IsSection A.P (s i)) ∧ (∀ i, 0 < σ i) ∧ ∑ i, σ i = 1 ∧
      (∀ u ∈ U', ∀ w, A.P w = c.φ.symm (g u) → Λ w = open Classical in ∑ i, if w = s i (c.φ.symm (g u)) then σ i else 0) ∧ (∀ i, IsScSmooth (E := V) (F := c.F) U' (fun u => c.principal f (g u) - c.principal (s i) (g u))) ∧
      linearization f Λ x = (open Classical in ∑ i, if s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) then Finsupp.single (L i) (σ i) else 0) ∧
      ∀ i, s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) → ∀ v, ∃ α : A.X.PObj.tangentFiber x, fiberCoord c.isChart hx α = scDeriv U g 0 v ∧
        scDeriv (E := V) (F := c.F) U' (fun u => c.principal f (g u) - c.principal (s i) (g u)) 0 v = c.fiberLin hx (L i α) := by
  classical
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  have hxO : A.X.PObj.levelVal 1 x ∈ d.O := d.sub d.mem
  set s : Fin d.k → A.Obj → A.W := fun i => extendZero d.O (d.s i) with hsdef
  have hs : ∀ i, IsSection A.P (s i) := fun i => isSection_extendZero d.O _
  have hrep : IsLocalRepOn A Λ d.O s d.σ := d.rep.extendZero
  set c' := c.restrictInter d.isOpen with hc'def
  have hc' : A.B.IsChart c' := hc.restrict _ _
  have hsub : c'.φ.source ⊆ d.O := c.restrictInter_source_subset d.isOpen
  have hx' : A.X.PObj.levelVal 1 x ∈ c'.φ.source := ⟨hx, hxO⟩
  obtain ⟨U', hU's, hU'o, h0'⟩ := mem_nhds_iff.1 ((eventually_mem_restrictInter d.isOpen hU h0 hx hxO hg hgO hg0).and (hU.mem_nhds h0))
  have hU'U : U' ⊆ U := fun u hu => (hU's hu).2
  have hUd := (relOpen_univ hU'o).isScDomain
  have hg' : IsScSmooth U' g := (IsScSmooth.of_subset hUd hU'U hg)
  have hgO' : MapsTo g U' c'.φ.model.O := fun u hu => (hU's hu).1
  let d' : LocalLinData A Λ x := ⟨d.O, d.isOpen, d.k, s, d.σ, hrep, c', hc', hsub, hx'⟩
  refine ⟨d.k, s, d.σ, fun i => toIntr c' hx' (subDeriv c' f (s i) (levelLift c'.φ 1 (A.X.PObj.levelVal 1 x))), U', hU'o, h0', hU'U, hs, hrep.1, hrep.2.2.1, fun u hu w hw => ?_,
    fun i => isScSmooth_along (c := c') hU'o hfs (hrep.2.1 i) hc' hsub hg' hgO', ?_, fun i hi v => ?_⟩
  · have h1 := hrep.2.2.2 w (by rw [hw]; exact hsub (c'.φ.symm_mapsTo (hgO' hu)))
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw]
  · rw [linearization_eq hf d']
    change linSumIntr c' hx' f s d.σ = _
    unfold linSumIntr linSumModelMap
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ite_iff_congr ?_ _ _
    rw [A.X.PObj.toBase_levelLift c'.isChart hx' (levelVal_mem x)]
    exact principal_eq_iff hsecf (fun y _ => hs i y) hsub hx'
  · obtain ⟨α, hα, hα'⟩ := scDeriv_along (c := c') (x := x) hU'o h0' hfs (hrep.2.1 i) hc' hsub hx' hi.symm hg' hgO' hg0 v
    refine ⟨α, ?_, hα'⟩
    rw [← fiberCoord_restrictInter d.isOpen hx hx', ← scDeriv_shrink hU'o hU'U h0' hg.isSc1]
    exact hα

/-- A tangent vector is determined by its coordinate in a chart. -/
theorem fiberCoord_inj {φ : MChart A.Obj} (hφ : A.X.PObj.IsChart φ) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ φ.source) {α β : A.X.PObj.tangentFiber x} (h : fiberCoord hφ hx α = fiberCoord hφ hx β) : α = β := by
  rw [fiberCoord_eq_coe, fiberCoord_eq_coe] at h
  exact (tangentFiberEquiv hφ hx).injective (Subtype.ext h)

/-! ## 3. The product -/

namespace VarGerm

variable {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G)

/-- **`Λ` is along the germ the product of the `Λ_b`.** For `u` near `0`: every vector `w` over `g(u)` with `Λ(w) > 0` has restrictions `w_b` over `g_b(u)`, and `Λ(w) = ∏_b Λ_b(w_b)`; and two such vectors with the same restrictions are equal. -/
def IsProductAlong [Fintype B] (Λ : A.W → ℚ≥0) (Λb : B → A.W → ℚ≥0) : Prop :=
  ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), (∀ w : A.W, A.P w = 𝔤.pt u → 0 < Λ w → ∃ wb : B → A.W, (∀ b, A.P (wb b) = 𝔤.ptb b u ∧ ((𝔤.cb b) (wb b)).2 = 𝔤.n b u (𝔤.c w).2) ∧ Λ w = ∏ b, Λb b (wb b)) ∧
    ∀ w w' : A.W, A.P w = 𝔤.pt u → A.P w' = 𝔤.pt u → 0 < Λ w → 0 < Λ w' → (∀ b, 𝔤.n b u (𝔤.c w).2 = 𝔤.n b u (𝔤.c w').2) → w = w'

/-- **The operator `L` at `x` restricts along the germ to the operators `L_b` at the `x_b`**: `n_b(L(Dg v)) = L_b(Dg_b v)` for all variations `v`. -/
def Related (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) (Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}) : Prop :=
  ∀ (v : 𝔤.V 0) (α : A.X.PObj.tangentFiber x), fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ b (αb : A.X.PObj.tangentFiber (xb b)), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) αb = scDeriv 𝔤.U (𝔤.gb b) 0 v →
    𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb b αb)

/-- **The formal sum of the linearizations of a product is the product of the formal sums.** Let `Λ` be along the germ the product of the `Λ_b`, let the germ be compatible with the section `f`, and let `Λ(f(x)) > 0`. For functions `S`, `S_b` of the operators with `S(L) = ∏_b S_b(L_b)`, whenever
`L` restricts to the `L_b`,
`∑_L T(f,Λ)(x)(L) S(L) = ∏_b ∑_{L_b} T(f,Λ_b)(x_b)(L_b) S_b(L_b)`. -/
theorem sum_linearization_eq_prod [Fintype B] {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hn : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.n b u (𝔤.c.principal f (𝔤.g u)) = (𝔤.cb b).principal f (𝔤.gb b u))
    {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hprod : 𝔤.IsProductAlong Λ Λb) (d : LocalLinData A Λ x) (db : ∀ b, LocalLinData A (Λb b) (xb b)) (hpos : 0 < Λ (f (A.X.PObj.levelVal 1 x)))
    {R : Type*} [CommSemiring R] (c : ℚ≥0 →+* R) {S : (A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) → R} {Sb : ∀ b, (A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}) → R}
    (hS : ∀ L ∈ (linearization f Λ x).support, ∀ Lb, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) → 𝔤.Related L Lb → S L = ∏ b, Sb b (Lb b)) :
    ((linearization f Λ x).sum fun L q => c q * S L) = ∏ b, (linearization f (Λb b) (xb b)).sum fun L q => c q * Sb b L := by
  classical
  have hsecf : IsSection A.P f := hf.1.1.1
  obtain ⟨k, s, σ, L, U₁, hU₁, h01, hU₁U, hs, hσ, hσ1, hΛ, hsm, hlin, hL⟩ := d.exists_branches hf 𝔤.isOpen 𝔤.zero_mem 𝔤.isChart 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero
  choose kb sb σb Lb Ub hUb h0b hUbU hsb hσb hσb1 hΛb hsmb hlinb hLb using fun b => (db b).exists_branches hf 𝔤.isOpen 𝔤.zero_mem (𝔤.isChartb b) (𝔤.memb b) (𝔤.smooth_gb b) (𝔤.maps_gb b) (𝔤.gb_zero b)
  obtain ⟨U', hU's, hU', h0'⟩ := mem_nhds_iff.1 (hprod.and ((show ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ U₁ from hU₁.mem_nhds h01).and (eventually_all.2 fun b => show ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ Ub b from (hUb b).mem_nhds (h0b b))))
  have h1 : U' ⊆ U₁ := fun u hu => (hU's hu).2.1
  have h2 : ∀ b, U' ⊆ Ub b := fun b u hu => (hU's hu).2.2 b
  have hΛ' : ∀ u ∈ U₁, ∀ w, A.P w = 𝔤.pt u → Λ w = ∑ i, if w = s i (𝔤.pt u) then σ i else 0 := fun u hu w hw => (hΛ u hu w hw).trans (Finset.sum_congr rfl fun i _ => ite_iff_congr Iff.rfl _ _)
  have hΛb' : ∀ b, ∀ u ∈ Ub b, ∀ w, A.P w = 𝔤.ptb b u → Λb b w = ∑ i, if w = sb b i (𝔤.ptb b u) then σb b i else 0 := fun b u hu w hw => (hΛb b u hu w hw).trans (Finset.sum_congr rfl fun i _ => ite_iff_congr Iff.rfl _ _)
  have hUd := (relOpen_univ hU').isScDomain
  -- the two families
  let D : Fin k → 𝔤.V 0 → 𝔤.c.F 0 := fun i u => 𝔤.c.principal f (𝔤.g u) - 𝔤.c.principal (s i) (𝔤.g u)
  have hD : ∀ i, IsScSmooth (E := 𝔤.V) (F := 𝔤.c.F) U' (D i) := fun i => IsScSmooth.of_subset hUd h1 (hsm i)
  let a : Fin k → ∀ b, 𝔤.V 0 → (𝔤.cb b).F 0 := fun i b u => 𝔤.n b u (D i u)
  let a' : (∀ b, Fin (kb b)) → ∀ b, 𝔤.V 0 → (𝔤.cb b).F 0 := fun j b u => (𝔤.cb b).principal f (𝔤.gb b u) - (𝔤.cb b).principal (sb b (j b)) (𝔤.gb b u)
  have hnU : ∀ b, IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := (𝔤.cb b).F) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.n b p.1 p.2) := fun b =>
    IsScSmooth.of_subset ((relOpen_univ hU').prod_univ 𝔤.c.F).isScDomain (prod_mono (h1.trans hU₁U) subset_rfl) (𝔤.smooth_n b)
  have ha : ∀ i b, IsScSmooth (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a i b) := fun i b => isScSmooth_linear_comp hU' (hnU b) (hD i)
  have ha' : ∀ j b, IsScSmooth (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a' j b) := fun j b => IsScSmooth.of_subset hUd (h2 b) (hsmb b (j b))
  -- a vector is determined by the chart
  have hchart : ∀ (b : B) (u : 𝔤.V 0), u ∈ U' → ∀ w w' : A.W, A.P w = 𝔤.ptb b u → A.P w' = 𝔤.ptb b u → (((𝔤.cb b) w).2 = ((𝔤.cb b) w').2 ↔ w = w') := fun b u hu w w' hw hw' => by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hy : 𝔤.ptb b u ∈ (𝔤.cb b).φ.source := (𝔤.cb b).φ.symm_mapsTo (𝔤.maps_gb b (hU₁U (h1 hu)))
    exact congrArg Subtype.val ((𝔤.cb b).fiberLin_injective hy (show (𝔤.cb b).fiberLin hy ⟨w, hw⟩ = (𝔤.cb b).fiberLin hy ⟨w', hw'⟩ from h))
  have ha_eq : ∀ i b, ∀ u ∈ U', a i b u = (𝔤.cb b).principal f (𝔤.gb b u) - 𝔤.n b u (𝔤.c (s i (𝔤.pt u))).2 := fun i b u hu => by
    refine (map_sub (𝔤.n b u) _ _).trans ?_
    rw [hn b u (hU₁U (h1 hu))]
    rfl
  have hΛs : ∀ i, ∀ u ∈ U', 0 < Λ (s i (𝔤.pt u)) := fun i u hu => by
    rw [hΛ' u (h1 hu) _ (hs i _)]
    exact Finset.sum_pos' (fun _ _ => zero_le) ⟨i, Finset.mem_univ i, by rw [if_pos rfl]; exact hσ i⟩
  have hcount : ∀ u ∈ U', ∀ v : ∀ b, (𝔤.cb b).F 0, wsum (fun i b => a i b u) σ v = wsum (fun j b => a' j b u) (fun j => ∏ b, σb b (j b)) v := fun u hu => by
    obtain ⟨hp1, hp2⟩ := (hU's hu).1
    refine wsum_eq_of_le ?_ fun v => ?_
    · rw [hσ1, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
      exact (Finset.prod_eq_one fun b _ => hσb1 b).symm
    · by_cases hv : ∃ i, (fun b => a i b u) = v
      swap
      · rw [show wsum (fun i b => a i b u) σ v = 0 from Finset.sum_eq_zero fun i _ => if_neg fun h => hv ⟨i, h⟩]
        exact zero_le
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨wb, hwb, hw⟩ := hp1 _ (hs i (𝔤.pt u)) (hΛs i u hu)
      have e1 : wsum (fun i b => a i b u) σ (fun b => a i b u) = Λ (s i (𝔤.pt u)) := by
        rw [hΛ' u (h1 hu) _ (hs i _)]
        refine Finset.sum_congr rfl fun i' _ => ite_iff_congr ⟨fun h => ?_, fun h => ?_⟩ _ _
        · refine hp2 _ _ (hs i _) (hs i' _) (hΛs i u hu) (hΛs i' u hu) fun b => ?_
          have h3 := congrFun h b
          simp only [ha_eq _ _ u hu] at h3
          exact (sub_right_injective h3).symm
        · refine funext fun b => ?_
          simp only [ha_eq _ _ u hu]
          have h' : s i (𝔤.pt u) = s i' (𝔤.pt u) := h
          rw [h']
      have e2 := wsum_pi (fun b j => (𝔤.cb b).principal f (𝔤.gb b u) - (𝔤.cb b).principal (sb b j) (𝔤.gb b u)) σb (fun b => a i b u)
      rw [e1, hw]
      refine le_of_eq (Eq.trans (Finset.prod_congr rfl fun b _ => ?_) e2.symm)
      rw [hΛb' b u (h2 b hu) _ (hwb b).1]
      refine Finset.sum_congr rfl fun j _ => ite_iff_congr ?_ _ _
      rw [ha_eq _ _ u hu, sub_right_inj, ← (hwb b).2]
      exact ((hchart b u hu _ _ (hwb b).1 (hsb b j _)).symm.trans eq_comm)
  have key := wsum_family_eq hU' h0' ha ha' hcount
  -- the values at `0`
  have hv0 : ∀ i, (fun b => a i b 0) = 0 ↔ s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) := fun i => by
    obtain ⟨-, hp2⟩ := (hU's h0').1
    constructor
    · intro h
      rw [← 𝔤.pt_zero]
      refine hp2 _ _ (hs i _) (hsecf _) (hΛs i 0 h0') (by rw [𝔤.pt_zero]; exact hpos) fun b => ?_
      have h3 := congrFun h b
      simp only [ha_eq _ _ 0 h0', Pi.zero_apply] at h3
      exact (sub_eq_zero.1 h3).symm.trans (hn b 0 𝔤.zero_mem).symm
    · intro h
      refine funext fun b => ?_
      rw [← 𝔤.pt_zero] at h
      simp only [ha_eq _ _ 0 h0', Pi.zero_apply, h]
      exact sub_eq_zero.2 (hn b 0 𝔤.zero_mem).symm
  have hv0b : ∀ b j, (𝔤.cb b).principal f (𝔤.gb b 0) - (𝔤.cb b).principal (sb b j) (𝔤.gb b 0) = 0 ↔ sb b j (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b)) := fun b j => by
    rw [sub_eq_zero, ← 𝔤.ptb_zero]
    exact (hchart b 0 h0' _ _ (hsecf _) (hsb b j _)).trans eq_comm
  -- the sums over the branches
  have hsum : ((linearization f Λ x).sum fun L q => c q * S L) = ∑ i, if (fun b => a i b 0) = 0 then c (σ i) * S (L i) else 0 := by
    rw [hlin, ← Finsupp.sum_finsetSum_index (fun _ => by rw [map_zero, zero_mul]) fun _ _ _ => by rw [map_add, add_mul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x)
    · rw [if_pos h, if_pos ((hv0 i).2 h), Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
    · rw [if_neg h, if_neg (mt (hv0 i).1 h), Finsupp.sum_zero_index]
  have hsumb : ∀ b, ((linearization f (Λb b) (xb b)).sum fun L q => c q * Sb b L) = ∑ j, if sb b j (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b)) then c (σb b j) * Sb b (Lb b j) else 0 := fun b => by
    rw [hlinb b, ← Finsupp.sum_finsetSum_index (fun _ => by rw [map_zero, zero_mul]) fun _ _ _ => by rw [map_add, add_mul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
    · rw [Finsupp.sum_zero_index]
  have hmem : ∀ i, s i (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) → L i ∈ (linearization f Λ x).support := fun i hi => by
    rw [Finsupp.mem_support_iff, hlin, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun _ _ => zero_le) ⟨i, Finset.mem_univ i, ?_⟩).ne'
    rw [if_pos hi, Finsupp.single_eq_same]
    exact hσ i
  have hmemb : ∀ b j, sb b j (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b)) → Lb b j ∈ (linearization f (Λb b) (xb b)).support := fun b i hi => by
    rw [Finsupp.mem_support_iff, hlinb b, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun _ _ => zero_le) ⟨i, Finset.mem_univ i, ?_⟩).ne'
    rw [if_pos hi, Finsupp.single_eq_same]
    exact hσb b i
  -- equal derivatives give related operators
  have hrel : ∀ i j, (fun b => a i b 0) = 0 → (∀ b, sb b (j b) (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b))) →
      (fun b => (⇑(scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a i b) 0) : 𝔤.V 0 → (𝔤.cb b).F 0)) = (fun b => ⇑(scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a' j b) 0)) → 𝔤.Related (L i) fun b => Lb b (j b) := by
    intro i j hi hj he v α hα b αb hαb
    have hi' := (hv0 i).1 hi
    obtain ⟨α₁, h3, h4⟩ := hL i hi' v
    obtain ⟨α₂, h5, h6⟩ := hLb b (j b) (hj b) v
    obtain rfl : α = α₁ := fiberCoord_inj 𝔤.c.isChart 𝔤.mem (hα.trans h3.symm)
    obtain rfl : αb = α₂ := fiberCoord_inj (𝔤.cb b).isChart (𝔤.memb b) (hαb.trans h5.symm)
    have hD0 : D i 0 = 0 := by
      refine sub_eq_zero.2 ?_
      change (𝔤.c (f (𝔤.pt 0))).2 = (𝔤.c (s i (𝔤.pt 0))).2
      rw [𝔤.pt_zero, hi']
    have h7 := (scDeriv_linear_comp hU' h0' (hnU b) (hD i) hD0).2 v
    have h8 : scDeriv (E := 𝔤.V) (F := 𝔤.c.F) U' (D i) 0 = scDeriv (E := 𝔤.V) (F := 𝔤.c.F) U₁ (D i) 0 := scDeriv_shrink hU' h1 h0' (hsm i).isSc1
    have h9 : scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a' j b) 0 = scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) (Ub b) (a' j b) 0 := scDeriv_shrink hU' (h2 b) h0' (hsmb b (j b)).isSc1
    have h10 : scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a i b) 0 v = scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a' j b) 0 v := congrFun (congrFun he b) v
    rw [← h4, ← h6]
    refine (congrArg (𝔤.n b 0) (congrArg (fun T : 𝔤.V 0 →L[ℝ] 𝔤.c.F 0 => T v) h8)).symm.trans (h7.symm.trans (h10.trans ?_))
    exact congrArg (fun T : 𝔤.V 0 →L[ℝ] (𝔤.cb b).F 0 => T v) h9
  rw [hsum, Finset.prod_congr rfl fun b _ => hsumb b, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 := sum_eq_of_wsum_eq c (a := fun i => ((fun b => a i b 0), fun b => (⇑(scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a i b) 0) : 𝔤.V 0 → (𝔤.cb b).F 0)))
    (b := fun j => ((fun b => a' j b 0), fun b => (⇑(scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (a' j b) 0) : 𝔤.V 0 → (𝔤.cb b).F 0))) hσ (fun j => Finset.prod_pos fun b _ => hσb b (j b)) key
    (S := fun i => if (fun b => a i b 0) = 0 then S (L i) else 0) (T := fun j => if (fun b => a' j b 0) = 0 then ∏ b, Sb b (Lb b (j b)) else 0) (fun i j h => ?_) (fun q => q.1 = 0)
  · have h4 : ∀ j : ∀ b, Fin (kb b), (fun b => a' j b 0) = 0 ↔ ∀ b, sb b (j b) (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b)) := fun j => funext_iff.trans (forall_congr' fun b => hv0b b (j b))
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h3.trans (Finset.sum_congr rfl fun j _ => ?_))
    · split_ifs <;> rfl
    · by_cases h : (fun b => a' j b 0) = 0
      · have h5 := (h4 j).1 h
        rw [if_pos h, if_pos h, map_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun b _ => (if_pos (h5 b)).symm
      · rw [if_neg h]
        obtain ⟨b, hb⟩ := not_forall.1 (mt (h4 j).2 h)
        exact (Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)).symm
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    have e1 : (fun b => a i b 0) = fun b => a' j b 0 := e1
    by_cases h5 : (fun b => a i b 0) = 0
    · have h6 : (fun b => a' j b 0) = 0 := e1 ▸ h5
      have h7 : ∀ b, sb b (j b) (A.X.PObj.levelVal 1 (xb b)) = f (A.X.PObj.levelVal 1 (xb b)) := fun b => (hv0b b (j b)).1 (congrFun h6 b)
      simp only [if_pos h5, if_pos h6]
      exact hS _ (hmem i ((hv0 i).1 h5)) _ (fun b => hmemb b _ (h7 b)) (hrel i j h5 h7 e2)
    · simp only [if_neg h5, if_neg (fun h6 => h5 (e1.trans h6) : ¬ (fun b => a' j b 0) = 0)]

end VarGerm

end SBLocalization

end Polyfold
