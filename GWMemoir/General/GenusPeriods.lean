import GWMemoir.General.ArithmeticGenus

/-!
# Closed `1`-forms, periods, and the genus

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §2.1: the genus of the domain components, and the arithmetic genus
`g_a = 1 + #D + Σ_C (g(C) - 1)`.

A closed real `1`-form on a space `C` is given by its local primitives (`P1utCo`); it is exact if it
has a primitive (`P1utLift F id G`).  The number `genusOf C` is half the rank of the abelianized
fundamental group.  This file identifies this rank with the dimension of the space of closed forms
modulo exact ones, for a component of a closed surface, and sums over the components.

## Main definitions and results

* `finrank_int_eq_finrank_hom`: the rank of a finitely generated abelian group `A` is the dimension of
  `Hom(A, ℝ)`.
* `cocycles C`, `exactCocycles C`: the closed and the exact forms, in terms of local primitives.
* `periodMap y`: the periods, with values in `PeriodSpace C y = Hom(π₁(C, y)^{ab}, ℝ)`;
  **`ker_periodMap`**: its kernel are the exact forms; **`periodMap_surjective`**: every
  homomorphism is the period homomorphism of a closed form.
* `componentPeriods X x`: the periods on the component through `x` of the forms on `S`;
  **`componentPeriods_surjective`**: all homomorphisms occur for forms which vanish off the component.
* **`sum_finrank_periodSpace`**: `Σ_C b₁(C) = dim (closed forms on S / exact forms)`, a finite number.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

/-! ## 1. The rank of an abelian group -/

/-- **The rank of `A` is the dimension of `Hom(A, ℝ)`**, for a finitely generated abelian group. -/
theorem finrank_int_eq_finrank_hom (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    finrank ℤ A = finrank ℝ (A →+ ℝ) ∧ Module.Finite ℝ (A →+ ℝ) := by
  let T := (AddCommGroup.torsion A).toIntSubmodule
  let B := A ⧸ T
  have hB : finrank ℤ B = finrank ℤ A := finrank_quotient_torsion_eq
  have htf : Module.IsTorsionFree ℤ B := by
    have h : Module.IsTorsionFree ℤ (A ⧸ Submodule.torsion ℤ A) := inferInstance
    have e : T = Submodule.torsion ℤ A := by
      ext a
      exact ⟨fun h => by
        obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
        exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, by
          change (n : ℤ) • a = 0
          rw [natCast_zsmul, h0]⟩, fun ⟨⟨n, hn⟩, h0⟩ => by
        have h0' : n • a = 0 := h0
        exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, nonZeroDivisors.ne_zero hn, h0'⟩⟩
    change Module.IsTorsionFree ℤ (A ⧸ T)
    rw [e]; exact h
  have hfree : Module.Free ℤ B := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ B
  have hz : ∀ (f : A →+ ℝ) (a : A), a ∈ T → f a = 0 := fun f a ha => by
    obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ha
    have h1 : (n : ℝ) * f a = 0 := by rw [← nsmul_eq_mul, ← map_nsmul, h0, map_zero]
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn.ne')
  choose r hr using fun i => T.mkQ_surjective (b i)
  let L : (A →+ ℝ) →ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ B → ℝ) :=
    { toFun := fun f i => f (r i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hL : Bijective L := by
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun f hf => ?_
      let g : B →ₗ[ℤ] ℝ := T.liftQ f.toIntLinearMap fun a ha => LinearMap.mem_ker.2 (hz f a ha)
      have hg : g = 0 := b.ext fun i => by
        rw [← hr i]; exact congrFun hf i
      ext a
      exact congrArg (fun k : B →ₗ[ℤ] ℝ => k (T.mkQ a)) hg
    · intro v
      refine ⟨((b.constr ℤ v).comp T.mkQ).toAddMonoidHom, funext fun i => ?_⟩
      change b.constr ℤ v (T.mkQ (r i)) = v i
      rw [hr, Basis.constr_basis]
  let e := LinearEquiv.ofBijective L hL
  refine ⟨?_, Module.Finite.equiv e.symm⟩
  rw [e.finrank_eq, ← hB, finrank_eq_card_chooseBasisIndex, finrank_fintype_fun_eq_card]

/-! ## 2. Closed and exact forms -/

section Cocycles

variable (C : Type*) [TopologicalSpace C]

/-- **The closed `1`-forms** on `C`, given by their local primitives. -/
def cocycles : Submodule ℝ (C → C → ℝ) where
  carrier := {F | P1utCo F}
  zero_mem' := fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  add_mem' := fun {F F'} h h' => by
    have := P1utCo.comb h h' 1 1
    simp only [one_mul] at this
    exact this
  smul_mem' := fun c F h => by
    have := P1utCo.comb h h c 0
    simp only [zero_mul, add_zero] at this
    exact this

variable {C}

lemma mem_cocycles {F : C → C → ℝ} : F ∈ cocycles C ↔ P1utCo F := Iff.rfl

/-- A form with a primitive is closed. -/
lemma P1utLift.cocycle {F : C → C → ℝ} {G : C → ℝ} (h : P1utLift F id G) : P1utCo F := fun y => by
  filter_upwards [eventually_eventually_nhds.2 (h y)] with z hz
  have h1 := hz.self_of_nhds
  filter_upwards [hz, h z] with w h2 h3
  simp only [id] at h1 h2 h3
  linear_combination h3 - h2 + h1

variable (C) in
/-- **The exact `1`-forms**: those with a primitive on `C`. -/
def exactCocycles : Submodule ℝ (C → C → ℝ) where
  carrier := {F | ∃ G : C → ℝ, P1utLift F id G}
  zero_mem' := ⟨0, fun _ => Eventually.of_forall fun _ => rfl⟩
  add_mem' := fun {F F'} ⟨G, h⟩ ⟨G', h'⟩ => by
    have := h.comb h' 1 1
    simp only [one_mul] at this
    exact ⟨_, this⟩
  smul_mem' := fun c F ⟨G, h⟩ => by
    have := h.comb h c 0
    simp only [zero_mul, add_zero] at this
    exact ⟨_, this⟩

lemma mem_exactCocycles {F : C → C → ℝ} :
    F ∈ exactCocycles C ↔ ∃ G : C → ℝ, P1utLift F id G := Iff.rfl

/-- The differential of an arbitrary function. -/
lemma lift_const (G : C → ℝ) : P1utLift (fun _ w => G w) id G := fun _ =>
  Eventually.of_forall fun _ => by simp

/-! ## 3. Periods -/

/-- The space of homomorphisms `π₁(C, y)^{ab} → ℝ`. -/
abbrev PeriodSpace (C : Type*) [TopologicalSpace C] (y : C) : Type _ :=
  Additive (Abelianization (FundamentalGroup C y)) →+ ℝ

/-- **The periods of a closed form.** -/
def periodMap (y : C) : cocycles C →ₗ[ℝ] PeriodSpace C y where
  toFun F := MonoidHom.toAdditiveLeft (Abelianization.lift (p1utPer F.2 y))
  map_add' F F' := by
    ext q
    have h := p1ut_per_comb F.2 F'.2 1 1 y q
    simp only [one_mul] at h
    exact h
  map_smul' c F := by
    ext q
    have h := p1ut_per_comb F.2 F.2 c 0 y q
    simp only [zero_mul, add_zero] at h
    exact h

lemma periodMap_apply (y : C) (F : cocycles C) (q : FundamentalGroup C y) :
    periodMap y F (Additive.ofMul (Abelianization.of q)) = (p1utPer F.2 y q).toAdd := rfl

/-- **A closed form is exact if and only if its periods are zero.** -/
theorem ker_periodMap [PathConnectedSpace C] [LocallyPathConnectedSpace C] (y : C)
    (F : cocycles C) : periodMap y F = 0 ↔ F.1 ∈ exactCocycles C := by
  constructor
  · intro h
    exact p1ut_primitive F.2 y fun q => by rw [← periodMap_apply, h]; rfl
  · rintro ⟨G, hG⟩
    ext q
    obtain ⟨γ, rfl⟩ : ∃ γ : Path y y,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
      Quotient.exists_rep (FundamentalGroup.toPath q)
    have h1 : P1utLift F.1 γ (G ∘ γ) := fun t => γ.continuous.continuousAt.eventually (hG (γ t))
    refine (periodMap_apply y F _).trans ((p1ut_per_eq F.2 γ h1).trans ?_)
    simp

lemma period_mul {y : C} (φ : PeriodSpace C y) (a b : FundamentalGroup C y) :
    φ (Additive.ofMul (Abelianization.of (a * b))) =
      φ (Additive.ofMul (Abelianization.of a)) + φ (Additive.ofMul (Abelianization.of b)) := by
  rw [map_mul, ofMul_mul, map_add]

open CategoryTheory in
/-- A homomorphism on the loops at `y` extends to an additive function on all classes of paths. -/
lemma exists_additive_extension [PathConnectedSpace C] {y : C} (φ : PeriodSpace C y) :
    ∃ ψ : ∀ a b : C, (FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) → ℝ,
      (∀ a b c p q, ψ a c (p ≫ q) = ψ a b p + ψ b c q) ∧
        ∀ q : FundamentalGroup C y, ψ y y q = φ (Additive.ofMul (Abelianization.of q)) := by
  let f : FundamentalGroup C y → ℝ := fun q => φ (Additive.ofMul (Abelianization.of q))
  have hf : ∀ p q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y,
      f (p ≫ q) = f p + f q := fun p q => by
    have h2 := period_mul φ q p
    exact Eq.trans h2 (add_comm _ _)
  let k : ∀ a, FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk a := fun a =>
    p1utA (PathConnectedSpace.somePath y a)
  have h1 : f (𝟙 _) = 0 := by
    have := hf (𝟙 _) (𝟙 _)
    rw [Category.id_comp] at this; linarith
  refine ⟨fun a b q => f (k a ≫ q ≫ Groupoid.inv (k b)), fun a b c p q => ?_, fun q => ?_⟩
  · dsimp only
    rw [← hf]
    congr 1
    simp only [Category.assoc, p1ut_inv_comp]
  · change f (k y ≫ q ≫ Groupoid.inv (k y)) = f q
    have h2 : f (k y ≫ Groupoid.inv (k y)) = 0 := by rw [Groupoid.comp_inv, h1]
    have e1 := hf (k y) (q ≫ Groupoid.inv (k y))
    have e2 := hf q (Groupoid.inv (k y))
    have e3 := hf (k y) (Groupoid.inv (k y))
    linarith

open CategoryTheory in
/-- **Every homomorphism `π₁(C, y) → ℝ` is the period homomorphism of a closed form**, if `C` is
connected, locally path connected, and small loops are contractible in `C`. -/
theorem periodMap_surjective [PathConnectedSpace C] [LocallyPathConnectedSpace C] (hC : P1utLS C)
    (y : C) : Surjective (periodMap y) := by
  classical
  intro φ
  obtain ⟨ψ, hψ, hψφ⟩ := exists_additive_extension φ
  choose U hUo hxU hUh using hC
  -- path connected open neighbourhoods
  have hV : ∀ z, ∀ O : Set C, IsOpen O → z ∈ O → ∃ V ⊆ O, IsOpen V ∧ z ∈ V ∧ IsPathConnected V :=
    fun z O hO hz => ⟨pathComponentIn O z, pathComponentIn_subset, hO.pathComponentIn z,
      mem_pathComponentIn_self hz, isPathConnected_pathComponentIn hz⟩
  choose V hVU hVo hxV hVp using fun z => hV z (U z) (hUo z) (hxU z)
  have hP : ∀ z a b, a ∈ V z → b ∈ V z → ∃ γ : Path a b, range γ ⊆ V z := fun z a b ha hb => by
    obtain ⟨γ, hγ⟩ := (hVp z).joinedIn a ha b hb
    exact ⟨γ, range_subset_iff.2 hγ⟩
  let F : C → C → ℝ := fun z w => if h : w ∈ V z then ψ z w (p1utA (hP z z w (hxV z) h).choose) else 0
  -- `F z` is a primitive of `ψ` along the paths in `V z`
  have key : ∀ z a b (γ : Path a b), range γ ⊆ V z → F z b - F z a = ψ a b (p1utA γ) := by
    intro z a b γ hγ
    have ha : a ∈ V z := hγ ⟨0, γ.source⟩
    have hb : b ∈ V z := hγ ⟨1, γ.target⟩
    have e1 := (hP z z a (hxV z) ha).choose_spec
    have e2 := (hP z z b (hxV z) hb).choose_spec
    have h1 : p1utA (hP z z b (hxV z) hb).choose =
        p1utA (hP z z a (hxV z) ha).choose ≫ p1utA γ := by
      rw [← p1ut_A_trans]
      refine p1ut_A_eq (hUh z _ _ _ _ (e2.trans (hVU z)) ?_)
      rw [Path.trans_range]
      exact (union_subset e1 hγ).trans (hVU z)
    simp only [F, dif_pos ha, dif_pos hb, h1, hψ]; ring
  have hF : P1utCo F := by
    intro z
    filter_upwards [(hVo z).mem_nhds (hxV z)] with z' hz'
    obtain ⟨W, hW, hWo, hzW, hWp⟩ := hV z' (V z ∩ V z') ((hVo z).inter (hVo z')) ⟨hz', hxV z'⟩
    filter_upwards [hWo.mem_nhds hzW] with w hw
    obtain ⟨γ, hγ⟩ := hWp.joinedIn z' hzW w hw
    have h1 := key z z' w γ (range_subset_iff.2 fun t => (hW (hγ t)).1)
    have h2 := key z' z' w γ (range_subset_iff.2 fun t => (hW (hγ t)).2)
    linarith
  refine ⟨⟨F, hF⟩, ?_⟩
  have hinc : ∀ (a b : C) (γ : Path a b),
      p1utInc hF (Path.Homotopic.Quotient.mk γ) = ψ a b (p1utA γ) := by
    intro a b γ
    refine p1ut_path_induction (W := V) hVo (fun z => ⟨z, hxV z⟩)
      (fun a b q => p1utInc hF q = ψ a b q) (fun a b γ i hγ => ?_) (fun a b c p q hp hq => ?_) γ
    · have h1 : P1utLift F γ fun t => F i (γ t) := by
        intro t
        obtain ⟨W, hW, hWo, hzW, hWp⟩ := hV (γ t) (V i ∩ V (γ t)) ((hVo i).inter (hVo _))
          ⟨hγ ⟨t, rfl⟩, hxV _⟩
        filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds hzW)] with s hs
        obtain ⟨τ, hτ⟩ := hWp.joinedIn (γ t) hzW (γ s) hs
        have h1 := key i _ _ τ (range_subset_iff.2 fun t => (hW (hτ t)).1)
        have h2 := key (γ t) _ _ τ (range_subset_iff.2 fun t => (hW (hτ t)).2)
        linarith
      refine (p1ut_inc_eq hF γ h1).trans ?_
      rw [γ.source, γ.target, key i a b γ hγ]
    · exact (p1ut_inc_trans hF p q).trans (by rw [hp, hq, hψ])
  ext q
  obtain ⟨γ, rfl⟩ : ∃ γ : Path y y, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q :=
    Quotient.exists_rep (FundamentalGroup.toPath q)
  exact (hinc y y γ).trans (hψφ _)

end Cocycles

/-! ## 4. The components of a closed surface -/

section Components

variable {m : ℕ} (X : NodalSurface m)

/-- The restriction of a closed form to a component. -/
def restrictComponent (x : X.S) : cocycles X.S →ₗ[ℝ] cocycles (connectedComponent x) where
  toFun F := ⟨fun a b => F.1 a.1 b.1, fun a => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (F.2 a.1)] with b hb
    exact continuous_subtype_val.continuousAt.eventually hb⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The base point of the component of `x`. -/
def compBase (x : X.S) : connectedComponent x := ⟨x, mem_connectedComponent⟩

/-- **The periods on the component of `x`** of a closed form on `S`. -/
def componentPeriods (x : X.S) :
    cocycles X.S →ₗ[ℝ] PeriodSpace (connectedComponent x) (compBase X x) :=
  (periodMap (compBase X x)).comp (restrictComponent X x)

variable {X}

/-- The periods on the component are zero if and only if there is a primitive on the component. -/
theorem componentPeriods_eq_zero_iff (x : X.S) (F : cocycles X.S) :
    componentPeriods X x F = 0 ↔
      ∃ G : X.S → ℝ, ∀ p ∈ connectedComponent x, ∀ᶠ q in 𝓝 p, G q - F.1 p q = G p - F.1 p p := by
  classical
  have hopen := (isClopen_component (X := X) x).isOpen
  refine (ker_periodMap (compBase X x) (restrictComponent X x F)).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun z => if hz : z ∈ connectedComponent x then g ⟨z, hz⟩ else 0, fun p hp => ?_⟩
    have h1 := hg ⟨p, hp⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, hopen.mem_nhds hp] with z hz hzC
    rw [dif_pos hzC, dif_pos hp]
    exact hz ⟨z, hzC⟩ rfl
  · rintro ⟨G, hG⟩
    exact ⟨fun z => G z.1, fun p =>
      continuous_subtype_val.continuousAt.eventually (hG p.1 p.2)⟩

/-- **All homomorphisms occur** as periods of closed forms on `S` which vanish off the component. -/
theorem componentPeriods_surjective (x : X.S)
    (φ : PeriodSpace (connectedComponent x) (compBase X x)) :
    ∃ F : cocycles X.S, componentPeriods X x F = φ ∧ ∀ p ∉ connectedComponent x, ∀ q, F.1 p q = 0 := by
  classical
  obtain ⟨f, hf⟩ := periodMap_surjective (p1ut_ls X x) (compBase X x) φ
  have hC := isClopen_component (X := X) x
  let F : X.S → X.S → ℝ := fun p q => if h : p ∈ connectedComponent x ∧ q ∈ connectedComponent x then
    f.1 ⟨p, h.1⟩ ⟨q, h.2⟩ else 0
  have hF1 : ∀ p q (hp : p ∈ connectedComponent x) (hq : q ∈ connectedComponent x),
    F p q = f.1 ⟨p, hp⟩ ⟨q, hq⟩ := fun p q hp hq => dif_pos ⟨hp, hq⟩
  have hF0 : ∀ p ∉ connectedComponent x, ∀ q, F p q = 0 := fun p hp q => dif_neg fun h => hp h.1
  have hF : P1utCo F := by
    intro p
    by_cases hp : p ∈ connectedComponent x
    · have h1 := f.2 ⟨p, hp⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at h1
      filter_upwards [h1, hC.isOpen.mem_nhds hp] with z hz hzC
      have h2 := hz ⟨z, hzC⟩ rfl
      rw [nhds_subtype_eq_comap, eventually_comap] at h2
      filter_upwards [h2, hC.isOpen.mem_nhds hzC] with w hw hwC
      rw [hF1 p w hp hwC, hF1 z w hzC hwC, hF1 p z hp hzC, hF1 z z hzC hzC]
      exact hw ⟨w, hwC⟩ rfl
    · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with z hz
      exact Eventually.of_forall fun w => by rw [hF0 p hp, hF0 z hz, hF0 p hp, hF0 z hz]
  refine ⟨⟨F, hF⟩, ?_, hF0⟩
  have h1 : restrictComponent X x ⟨F, hF⟩ = f := Subtype.ext (funext fun a => funext fun b =>
    hF1 a.1 b.1 a.2 b.2)
  rw [componentPeriods, LinearMap.comp_apply, h1, hf]

/-- The period spaces are finite dimensional, and the genus is half their dimension. -/
theorem genusOf_component (x : X.S) :
    NodalSurface.genusOf (connectedComponent x) (compBase X x) =
        finrank ℝ (PeriodSpace (connectedComponent x) (compBase X x)) / 2 ∧
      Module.Finite ℝ (PeriodSpace (connectedComponent x) (compBase X x)) := by
  have h0 := p1ut_comp_fg X x (compBase X x)
  have h1 : Group.FG (Abelianization (FundamentalGroup (connectedComponent x) (compBase X x))) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  have h2 : AddGroup.FG (Additive (Abelianization
      (FundamentalGroup (connectedComponent x) (compBase X x)))) := GroupFG.iff_add_fg.1 h1
  have h3 : Module.Finite ℤ (Additive (Abelianization
      (FundamentalGroup (connectedComponent x) (compBase X x)))) :=
    Module.Finite.iff_addGroup_fg.2 h2
  obtain ⟨h4, h5⟩ := finrank_int_eq_finrank_hom (Additive (Abelianization
      (FundamentalGroup (connectedComponent x) (compBase X x))))
  exact ⟨by rw [NodalSurface.genusOf, h4], h5⟩

instance (x : X.S) : Module.Finite ℝ (PeriodSpace (connectedComponent x) (compBase X x)) :=
  (genusOf_component x).2

variable (X)

instance : Finite (ConnectedComponents X.S) := by
  have : CompactSpace (ConnectedComponents X.S) := Quotient.compactSpace
  have : DiscreteTopology (ConnectedComponents X.S) := inferInstance
  exact finite_of_compact_of_discrete

/-- All periods of a closed form on `S`. -/
def allPeriods : cocycles X.S →ₗ[ℝ] ∀ C : ConnectedComponents X.S,
    PeriodSpace (connectedComponent C.out) (compBase X C.out) :=
  LinearMap.pi fun C => componentPeriods X C.out

/-- The exact forms, as a subspace of the closed ones. -/
def exactIn : Submodule ℝ (cocycles X.S) := (exactCocycles X.S).comap (cocycles X.S).subtype

/-- **The first cohomology of `S`**: closed forms modulo exact ones. -/
abbrev FirstCohomology : Type := cocycles X.S ⧸ exactIn X

variable {X}

lemma mem_exactIn {F : cocycles X.S} : F ∈ exactIn X ↔ ∃ G : X.S → ℝ, P1utLift F.1 id G := Iff.rfl

theorem ker_allPeriods : LinearMap.ker (allPeriods X) = exactIn X := by
  classical
  ext F
  rw [LinearMap.mem_ker, mem_exactIn]
  constructor
  · intro h
    choose G hG using fun C => (componentPeriods_eq_zero_iff _ F).1 (congrFun h C)
    refine ⟨fun z => G (ConnectedComponents.mk z) z, fun p => ?_⟩
    have hp : p ∈ connectedComponent (ConnectedComponents.mk p).out :=
      ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk p)).symm
    filter_upwards [hG (ConnectedComponents.mk p) p hp,
      (isClopen_component (X := X) p).isOpen.mem_nhds mem_connectedComponent] with q h1 h2
    rw [ConnectedComponents.coe_eq_coe'.2 h2]
    exact h1
  · rintro ⟨G, hG⟩
    exact funext fun C => (componentPeriods_eq_zero_iff _ F).2 ⟨G, fun p _ => hG p⟩

lemma allPeriods_surjective : Surjective (allPeriods X) := by
  classical
  have : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
  intro φ
  choose F hF hF0 using fun C : ConnectedComponents X.S =>
    componentPeriods_surjective (X := X) C.out (φ C)
  refine ⟨∑ C : ConnectedComponents X.S, F C, funext fun C => ?_⟩
  change componentPeriods X C.out (∑ C' : ConnectedComponents X.S, F C') = φ C
  rw [map_sum, Finset.sum_eq_single C _ (fun h => (h (Finset.mem_univ _)).elim), hF]
  intro C' _ hne
  refine (componentPeriods_eq_zero_iff _ _).2 ⟨0, fun p hp => Eventually.of_forall fun q => ?_⟩
  have hp' : p ∉ connectedComponent (Quotient.out C') := fun h => hne (by
    have e1 := ConnectedComponents.coe_eq_coe'.2 h
    have e2 := ConnectedComponents.coe_eq_coe'.2 hp
    have e3 : ConnectedComponents.mk (Quotient.out C') = C' := Quotient.out_eq C'
    have e4 : ConnectedComponents.mk (Quotient.out C) = C := Quotient.out_eq C
    rw [← e3, ← e4]; exact e1.symm.trans e2)
  rw [hF0 C' p hp', hF0 C' p hp']; rfl

/-- The first cohomology of `S` is the product of the period spaces of the components. -/
def firstCohomologyEquiv : FirstCohomology X ≃ₗ[ℝ] ∀ C : ConnectedComponents X.S,
    PeriodSpace (connectedComponent C.out) (compBase X C.out) :=
  (Submodule.quotEquivOfEq _ _ ker_allPeriods.symm).trans
    ((allPeriods X).quotKerEquivOfSurjective allPeriods_surjective)

instance (C : ConnectedComponents X.S) :
    Module.Finite ℝ (PeriodSpace (connectedComponent (C.out : X.S)) (compBase X C.out)) :=
  (genusOf_component _).2

instance : Module.Finite ℝ (FirstCohomology X) :=
  Module.Finite.equiv (firstCohomologyEquiv (X := X)).symm

/-- **`Σ_C b₁(C) = dim H¹(S)`.** -/
theorem sum_finrank_periodSpace [Fintype (ConnectedComponents X.S)] :
    ∑ C : ConnectedComponents X.S,
        finrank ℝ (PeriodSpace (connectedComponent C.out) (compBase X C.out)) =
      finrank ℝ (FirstCohomology X) := by
  rw [firstCohomologyEquiv.finrank_eq, finrank_pi_fintype]

end Components

end GWMemoir.General
