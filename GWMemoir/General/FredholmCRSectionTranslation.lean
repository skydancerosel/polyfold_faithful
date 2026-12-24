import GWMemoir.General.FredholmCRSectionFiller
import GWMemoir.P1BunN4Coord

/-!
# Propositions 4.23 and 4.25 at a smooth point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, Propositions 4.8, 4.23 and 4.25,
pp. 117–121.

The germ of the Cauchy–Riemann section is studied at the smooth points of the parameter set `O` of a good
uniformizing family.  At the centre `(0, 0, 0)` the filled section has the properties of Propositions 4.23
and 4.25.  At a smooth point `e = (a₀, v₀, η₀)` the same argument uses these properties for the translated
section `y ↦ f̂(y + e)`.  Here they are stated for a map `f : U → F` on an open set of an sc-Banach space and a
smooth point `e`, in terms of `f` itself, and carried over to the translate.

* **`FilledEstimates`**: the statements of Propositions 4.23 and 4.25 at a smooth point `e`;
  **`filledEstimates_zero_iff`**: for `e = 0` they are `Prop_4_23` and `Prop_4_25`.
* `FilledEstimates.mono`: restriction to a smaller open set.
* **`FilledEstimates.prop_4_23`**, **`FilledEstimates.prop_4_25`**: the two propositions for the translate.
* `parFst`, `parSnd`, `isScSplitting_par₂`, `exists_splitting_of_le_smooth`: the splitting
  `N ⊕ E ⊕ E_u = (N ⊕ E) ⊕ E_u`, and splittings `B ⊕ X` with `N ⊕ E ⊆ B`, `X ⊆ E_u`, such that `B` contains a
  given finite-dimensional space of smooth points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir.General

variable {E F : ScBanach}

/-! ## 1. The statements at a smooth point -/

/-- **Propositions 4.23 and 4.25 at a smooth point `e`** for an sc-smooth map `f : U → F` and a splitting
`A ⊕ H` of the space; for the filled section `A = {(a, v, 0)}` and `H = {(0, 0, η)}`:
(1) the linearizations at the smooth points of `U` are sc-Fredholm, of the same index;
(2) `η ↦ f(e + a + η)` is of class `C¹` on every level, for `a ∈ A` small;
(3) the compactness property for `D₃f` along `A ⊕ K`, `K ⊆ H` finite-dimensional;
(4) `|[D₃f(e + a) - D₃f(e + a + η)] h|_m ≤ λ |h|_m` for `a ∈ A` small and `η` small on level `m`.
For `e = 0` these are the statements of the two propositions (`filledEstimates_zero_iff`). -/
structure FilledEstimates (U : Set (E 0)) (f : E 0 → F 0) (A H : Submodule ℝ (E 0)) {e : E 0}
    (he : e ∈ E.smooth) (hf : IsScSmooth U f) : Prop where
  isScFredholm : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
    IsScFredholm (derivOpAt hf hx hs)
  scIndex_eq : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1)
    (x' : E 1) (hx' : x' ∈ E.lvlSet U 1) (hs' : x' ∈ E.smoothLvl 1),
    scIndex (derivOpAt hf hx hs) = scIndex (derivOpAt hf hx' hs')
  contDiffOn : ∀ m : ℕ, ∃ r > 0, ∀ a : E m, E.toBase m a ∈ A → ‖E.toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : E.levelSub H m => levelMap f m (a + η + ncMap_lift he m))
      {η | a + (η : E m) + ncMap_lift he m ∈ E.lvlSet U m}
  compact : ∀ (K : Submodule ℝ (E 0)), FiniteDimensional ℝ K → K ≤ H → K ≤ E.smooth →
    ∀ (m : ℕ) (p : ℕ → E (m + 1)) (p₀ : E m) (h : ℕ → E m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
      (∀ j, E.toBase (m + 1) (p j) ∈ A ⊔ K ∧ p j ∈ E.lvlSet U (m + 1)) →
      E.toBase m p₀ ∈ U → Tendsto (fun j => E.incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ E.levelSub H m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv U f) m (p j) (h j) = y j + F.incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀)
  contraction : ∀ m : ℕ, ∀ lam > 0, ∃ r > 0, ∀ a : E (m + 1), E.toBase (m + 1) a ∈ A →
    ‖E.toBase (m + 1) a‖ < r → a + ncMap_lift he (m + 1) ∈ E.lvlSet U (m + 1) →
    ∀ η : E (m + 1), η ∈ E.levelSub H (m + 1) → ‖E.incl m η‖ < r →
    a + η + ncMap_lift he (m + 1) ∈ E.lvlSet U (m + 1) → ∀ h : E m, h ∈ E.levelSub H m →
      ‖levelDeriv (scDeriv U f) m (a + ncMap_lift he (m + 1)) h -
        levelDeriv (scDeriv U f) m (a + η + ncMap_lift he (m + 1)) h‖ ≤ lam * ‖h‖

variable {U : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

lemma lift_zero (m : ℕ) : ncMap_lift (E.smooth.zero_mem) m = (0 : E m) :=
  E.toBase_injective m (by rw [ncMap_toBase_lift, map_zero])

/-- **At `e = 0`** the statements are those of Propositions 4.23 and 4.25. -/
theorem filledEstimates_zero_iff (hf : IsScSmooth U f) :
    FilledEstimates U f A H E.smooth.zero_mem hf ↔ Prop_4_23 U f A H hf ∧ Prop_4_25 U f A H := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [lift_zero, add_zero] at h3 h5
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    refine ⟨h1, h2, ?_, h4, ?_⟩
    · simp only [lift_zero, add_zero]; exact h3
    · simp only [lift_zero, add_zero]; exact h5

/-- The statements at `e` hold on every smaller open set. -/
theorem FilledEstimates.mono {e : E 0} {he : e ∈ E.smooth} {hf : IsScSmooth U f}
    (h : FilledEstimates U f A H he hf) {U' : Set (E 0)} (hU' : IsOpen U') (hs : U' ⊆ U) :
    FilledEstimates U' f A H he (hf.of_subset (relOpen_of_isOpen hU').isScDomain hs) := by
  have hD := (relOpen_of_isOpen hU').isScDomain
  refine ⟨fun x hx hx' => ?_, fun x hx hs₁ x' hx' hs' => ?_, fun m => ?_, ?_, fun m lam hl => ?_⟩
  · rw [derivOpAt_eq_of_subset hD hs hf hx hx']; exact h.isScFredholm _ _ _
  · rw [derivOpAt_eq_of_subset hD hs hf hx hs₁, derivOpAt_eq_of_subset hD hs hf hx' hs']
    exact h.scIndex_eq _ _ _ _ _ _
  · obtain ⟨r, hr, hc⟩ := h.contDiffOn m
    exact ⟨r, hr, fun a hA ha => (hc a hA ha).mono fun η hη => E.lvlSet_mono hs m hη⟩
  · intro K hK hKH hKs m p p₀ hh y z hp hp₀ hpt hH hb hD' hy hz
    refine h.compact K hK hKH hKs m p p₀ hh y z (fun j => ⟨(hp j).1, E.lvlSet_mono hs _ (hp j).2⟩)
      (hs hp₀) hpt hH hb (fun j => ?_) hy hz
    rw [← levelDeriv_eq_of_subset hD hs hf.isSc1 (hp j).2]; exact hD' j
  · obtain ⟨r, hr, hb⟩ := h.contraction m lam hl
    refine ⟨r, hr, fun a hA ha hU η hη hη' haη k hk => ?_⟩
    rw [levelDeriv_eq_of_subset hD hs hf.isSc1 hU, levelDeriv_eq_of_subset hD hs hf.isSc1 haη]
    exact hb a hA ha (E.lvlSet_mono hs _ hU) η hη hη' (E.lvlSet_mono hs _ haη) k hk

/-! ## 2. The translate -/

section Translate

variable {e : E 0} (he : e ∈ E.smooth)

include he in
lemma levelMap_translate (m : ℕ) (x : E m) :
    levelMap (fun v => f (v + e)) m x = levelMap f m (x + ncMap_lift he m) := by
  simp only [levelMap, map_add, ncMap_toBase_lift]

variable {he} {hf : IsScSmooth U f} (h : FilledEstimates U f A H he hf) (hU : IsOpen U)
  (hAH : E.IsScSplitting A H) (hAs : A ≤ E.smooth)
  (hg : IsScSmooth ((fun v => v + e) ⁻¹' U) fun v => f (v + e))

include h hU hAH hAs in
/-- **Proposition 4.23 for the translate** `v ↦ f(v + e)` on `U - e`. -/
theorem FilledEstimates.prop_4_23 :
    Prop_4_23 ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) A H hg := by
  refine ⟨⟨fun x hx hs => ?_, fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩
  · rw [p1b4_derivOpAt_transl hU hU subset_rfl he hf hg]
    exact h.isScFredholm _ _ _
  · rw [p1b4_derivOpAt_transl hU hU subset_rfl he hf hg,
      p1b4_derivOpAt_transl hU hU subset_rfl he hf hg]
    exact h.scIndex_eq _ _ _ _ _ _
  · obtain ⟨r, hr, hc⟩ := h.contDiffOn m
    refine ⟨r, hr, fun a hA ha => ?_⟩
    simp only [levelMap_translate he]
    refine (hc a hA ha).mono fun η hη => ?_
    exact p1b4_mem_transl subset_rfl he hη
  · intro K hK hKH hKs m q q₀ hh y z hq hq₀ hqt hH hhb hD hy hz
    -- the components of `e`
    obtain ⟨eA, heA, eH, heH, hsum⟩ : ∃ eA ∈ A, ∃ eH ∈ H, eA + eH = e :=
      ⟨ScBanach.splitProjB hAH e, (ScBanach.splitProjB hAH e).2, _,
        ScBanach.sub_splitProjB_mem hAH e, by abel⟩
    have heHs : eH ∈ E.smooth := by
      have : eH = e - eA := by rw [← hsum]; abel
      rw [this]; exact E.smooth.sub_mem he (hAs heA)
    set K' : Submodule ℝ (E 0) := K ⊔ Submodule.span ℝ {eH}
    have hK' : FiniteDimensional ℝ K' := Submodule.finiteDimensional_sup _ _
    have hK'H : K' ≤ H := sup_le hKH ((Submodule.span_singleton_le_iff_mem _ _).2 heH)
    have hK's : K' ≤ E.smooth := sup_le hKs ((Submodule.span_singleton_le_iff_mem _ _).2 heHs)
    have heA' : e ∈ A ⊔ K' := by
      rw [← hsum]
      exact Submodule.add_mem _ (Submodule.mem_sup_left heA) (Submodule.mem_sup_right
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    refine h.compact K' hK' hK'H hK's m (fun j => q j + ncMap_lift he (m + 1))
      (q₀ + ncMap_lift he m) hh y z
      (fun j => ⟨?_, p1b4_mem_transl subset_rfl he (hq j).2⟩) ?_ ?_ hH hhb (fun j => ?_) hy hz
    · rw [map_add, ncMap_toBase_lift]
      exact Submodule.add_mem _
        (SetLike.le_def.1 (sup_le_sup_left (show K ≤ K' from le_sup_left) _) (hq j).1) heA'
    · rw [map_add, ncMap_toBase_lift]
      exact hq₀
    · refine (hqt.add_const (ncMap_lift he m)).congr fun j => ?_
      rw [map_add, ncMap_incl_lift]
    · rw [← p1b4_levelDeriv_transl hU hU subset_rfl he hf.isSc1 hg.isSc1 (hq j).2]
      exact hD j

include h hU in
/-- **Proposition 4.25 for the translate** `v ↦ f(v + e)` on `U - e`. -/
theorem FilledEstimates.prop_4_25 (hg : IsScSmooth ((fun v => v + e) ⁻¹' U) fun v => f (v + e)) :
    Prop_4_25 ((fun v => v + e) ⁻¹' U) (fun v => f (v + e)) A H := by
  intro m lam hl
  obtain ⟨r, hr, hb⟩ := h.contraction m lam hl
  refine ⟨r, hr, fun a hA ha haU η hη hη' haη k hk => ?_⟩
  rw [p1b4_levelDeriv_transl hU hU subset_rfl he hf.isSc1 hg.isSc1 haU,
    p1b4_levelDeriv_transl hU hU subset_rfl he hf.isSc1 hg.isSc1 haη]
  exact hb a hA ha (p1b4_mem_transl subset_rfl he haU) η hη hη' (p1b4_mem_transl subset_rfl he haη) k hk

end Translate

/-! ## 3. The splitting `N ⊕ E ⊕ E_u = (N ⊕ E) ⊕ E_u` -/

section Splitting

variable (N V : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (W : ScBanach)

/-- The space of the parameters `(a, v, 0)`. -/
def parFst : Submodule ℝ ((parDom N ((ScBanach.const V).prod W)) 0) :=
  (⊤ : Submodule ℝ N).prod ((⊤ : Submodule ℝ V).prod (⊥ : Submodule ℝ (W 0)))

/-- The space of the elements `(0, 0, η)`. -/
def parSnd : Submodule ℝ ((parDom N ((ScBanach.const V).prod W)) 0) :=
  (⊥ : Submodule ℝ N).prod ((⊥ : Submodule ℝ V).prod (⊤ : Submodule ℝ (W 0)))

variable {N V W}

/-- `N ⊕ E ⊕ W = (N ⊕ E ⊕ X) ⊕ X'` for a splitting `W = X ⊕ X'`. -/
lemma isScSplitting_par_prod {X X' : Submodule ℝ (W 0)} (h : W.IsScSplitting X X') :
    (parDom N ((ScBanach.const V).prod W)).IsScSplitting
      ((⊤ : Submodule ℝ N).prod ((⊤ : Submodule ℝ V).prod X))
      ((⊥ : Submodule ℝ N).prod ((⊥ : Submodule ℝ V).prod X')) :=
  IsScSplitting.prod (ScBanach.const N).isScSplitting_bot_top.symm
    (IsScSplitting.prod (ScBanach.const V).isScSplitting_bot_top.symm h)

variable (N V W) in
/-- `N ⊕ E ⊕ W = (N ⊕ E) ⊕ W`. -/
theorem isScSplitting_par₂ :
    (parDom N ((ScBanach.const V).prod W)).IsScSplitting (parFst N V W) (parSnd N V W) :=
  isScSplitting_par_prod W.isScSplitting_bot_top

lemma finiteDimensional_par_prod (X : Submodule ℝ (W 0)) [FiniteDimensional ℝ X] :
    FiniteDimensional ℝ ((⊤ : Submodule ℝ N).prod ((⊤ : Submodule ℝ V).prod X)) := by
  refine FiniteDimensional.of_injective
    ({ toFun := fun p => (p.1.1, p.1.2.1, (⟨p.1.2.2, p.2.2.2⟩ : X)), map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } :
        (⊤ : Submodule ℝ N).prod ((⊤ : Submodule ℝ V).prod X) →ₗ[ℝ] N × V × X) fun p q h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x => x.2.1) h
  have h3 := congrArg (fun x => (x.2.2 : W 0)) h
  exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

instance finiteDimensional_parFst : FiniteDimensional ℝ (parFst N V W) :=
  finiteDimensional_par_prod ⊥

/-- **The splitting `B ⊕ X` of the proof of Proposition 4.8** (p. 118): for a finite-dimensional space `K`
of smooth points there is a splitting with `N ⊕ E ⊕ 0 ⊆ B`, `K ⊆ B`, `B` finite-dimensional and
`X ⊆ 0 ⊕ 0 ⊕ W`. -/
theorem exists_splitting_of_le_smooth
    (K : Submodule ℝ ((parDom N ((ScBanach.const V).prod W)) 0)) [FiniteDimensional ℝ K]
    (hK : K ≤ (parDom N ((ScBanach.const V).prod W)).smooth) :
    ∃ B X : Submodule ℝ ((parDom N ((ScBanach.const V).prod W)) 0),
      (parDom N ((ScBanach.const V).prod W)).IsScSplitting B X ∧ FiniteDimensional ℝ B ∧
        parFst N V W ≤ B ∧ X ≤ parSnd N V W ∧ K ≤ B := by
  let π : (parDom N ((ScBanach.const V).prod W)) 0 →ₗ[ℝ] W 0 :=
    (LinearMap.snd ℝ V (W 0)).comp (LinearMap.snd ℝ N (V × W 0))
  set K' : Submodule ℝ (W 0) := K.map π
  have hK'f : FiniteDimensional ℝ K' := inferInstance
  have hK's : K' ≤ W.smooth := by
    rintro v ⟨p, hp, rfl⟩
    refine W.mem_smooth_iff.2 fun n => ?_
    obtain ⟨q, hq⟩ := (parDom N ((ScBanach.const V).prod W)).mem_smooth_iff.1 (hK hp) n
    exact ⟨q.2.2, by rw [← hq, parDom_toBase, ScBanach.prod_toBase]; rfl⟩
  obtain ⟨X', hX'⟩ := W.proposition_1_1_7 K' hK's
  exact ⟨_, _, isScSplitting_par_prod hX', finiteDimensional_par_prod K',
    Submodule.prod_mono le_rfl (Submodule.prod_mono le_rfl bot_le),
    Submodule.prod_mono le_rfl (Submodule.prod_mono le_rfl le_top),
    fun p hp => ⟨Submodule.mem_top, Submodule.mem_top, ⟨p, hp, rfl⟩⟩⟩

end Splitting

end GWMemoir.General
