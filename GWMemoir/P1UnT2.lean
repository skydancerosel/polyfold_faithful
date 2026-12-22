import GWMemoir.P1UnT1
import GWMemoir.Skeleton

/-!
# Finite generation of `π₁`, and dependent periods for genus zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the topological
part of the uniformization theorem in genus zero for the domain components.

* `P1utLS C`: every point of `C` has a neighbourhood in which all paths with the same end points are
  homotopic in `C`;
* `p1ut_cover`: for a compact metric space with this property and with local path connectedness a
  finite cover `W` by path connected open sets such that every union `W_x ∪ W_y` with
  `W_x ∩ W_y ≠ ∅` lies in such a neighbourhood;
* **`p1ut_fg`**: `π₁(C, b)` is finitely generated: a loop is subdivided into paths in the sets of
  the cover, and there is one generator for each pair of sets that meet;
* **`p1ut_dep`**: if the genus `⌊rank π₁^{ab} / 2⌋` is zero, any two homomorphisms `π₁(C, b) → ℝ`
  are linearly dependent.  The rank is `0` or `1` here; the genus is zero for both.
-/

set_option linter.unusedSectionVars false

open scoped Topology unitInterval
open Set Function Filter Metric CategoryTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The cover -/

/-- Every point has a neighbourhood in which all paths with the same end points are homotopic in
the whole space. -/
def P1utLS (C : Type*) [TopologicalSpace C] : Prop :=
  ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
    ∀ (a b : C) (γ γ' : Path a b), range γ ⊆ U → range γ' ⊆ U → γ.Homotopic γ'

/-- **The finite cover.** -/
theorem p1ut_cover {C : Type*} [PseudoMetricSpace C] [CompactSpace C]
    [LocallyPathConnectedSpace C] (hC : P1utLS C) :
    ∃ (T : Finset C) (W : C → Set C), (∀ x, IsOpen (W x)) ∧ (∀ x, x ∈ W x) ∧
      (∀ x, IsPathConnected (W x)) ∧ (∀ z, ∃ x ∈ T, z ∈ W x) ∧
      ∀ x y, (W x ∩ W y).Nonempty → ∀ (a b : C) (γ γ' : Path a b),
        range γ ⊆ W x ∪ W y → range γ' ⊆ W x ∪ W y → γ.Homotopic γ' := by
  choose U hU hxU hUh using hC
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := C)) hU
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have hd : 0 < δ / 4 := by linarith
  set W : C → Set C := fun x => pathComponentIn (ball x (δ / 4)) x with hW
  have hWo : ∀ x, IsOpen (W x) := fun x => isOpen_ball.pathComponentIn x
  have hWx : ∀ x, x ∈ W x := fun x => mem_pathComponentIn_self (mem_ball_self hd)
  have hWb : ∀ x, W x ⊆ ball x (δ / 4) := fun x => pathComponentIn_subset
  obtain ⟨T, hT⟩ := (isCompact_univ (X := C)).elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, hWx x⟩
  refine ⟨T, W, hWo, hWx, fun x => isPathConnected_pathComponentIn (mem_ball_self hd),
    fun z => by simpa using hT (mem_univ z), ?_⟩
  rintro x y ⟨c, hcx, hcy⟩ a b γ γ' h1 h2
  obtain ⟨i, hi⟩ := hL x trivial
  have h3 : W x ∪ W y ⊆ U i := by
    refine (union_subset (fun z hz => ?_) fun z hz => ?_).trans hi
    · have := mem_ball.1 (hWb x hz)
      exact mem_ball.2 (by linarith)
    · have e1 := mem_ball.1 (hWb y hz)
      have e2 := mem_ball.1 (hWb y hcy)
      have e3 := mem_ball.1 (hWb x hcx)
      have e4 := dist_triangle z y x
      have e5 := dist_triangle y c x
      rw [dist_comm y c] at e5
      exact mem_ball.2 (by linarith)
  exact hUh i a b γ γ' (h1.trans h3) (h2.trans h3)

/-! ## 2. Finite generation -/

section FG

variable {C : Type*} [TopologicalSpace C]

/-- The class of a path as an arrow of the fundamental groupoid. -/
def p1utA {a b : C} (γ : Path a b) : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)

lemma p1ut_A_trans {a b c : C} (γ : Path a b) (γ' : Path b c) :
    p1utA (γ.trans γ') = p1utA γ ≫ p1utA γ' := rfl

lemma p1ut_A_eq {a b : C} {γ γ' : Path a b} (h : γ.Homotopic γ') : p1utA γ = p1utA γ' :=
  (FundamentalGroupoid.fromPath_eq_iff_homotopic γ γ').2 h

lemma p1ut_A_symm {a b : C} (γ : Path a b) : p1utA γ.symm = Groupoid.inv (p1utA γ) := rfl

lemma p1ut_A_surj {a b : C} (q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) :
    ∃ γ : Path a b, p1utA γ = q := Quotient.exists_rep q

lemma p1ut_inv_comp {a b c : FundamentalGroupoid C} (f : a ⟶ b) (g : b ⟶ c) :
    Groupoid.inv f ≫ f ≫ g = g := by
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- **Subdivision of paths**: a property of arrows of the fundamental groupoid that is stable under
composition and holds for paths inside the sets of an open cover holds for all paths. -/
theorem p1ut_path_induction {ι : Type*} {W : ι → Set C} (hW : ∀ i, IsOpen (W i))
    (hc : ∀ z, ∃ i, z ∈ W i)
    (P : ∀ a b : C, (FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) → Prop)
    (hs : ∀ (a b : C) (γ : Path a b) (i : ι), range γ ⊆ W i → P a b (p1utA γ))
    (ht : ∀ (a b c : C) (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
      (q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c), P a b p → P b c q →
        P a c (p ≫ q)) {a b : C} (γ : Path a b) : P a b (p1utA γ) := by
  obtain ⟨t, h0, hm, ⟨n, hn⟩, hI⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' W i) (fun i => (hW i).preimage γ.continuous)
    (fun s _ => mem_iUnion.2 (hc (γ s)))
  have key : ∀ k, P _ _ (p1utA (γ.subpath (t 0) (t k))) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := hc (γ (t 0))
      refine hs _ _ _ i ?_
      rw [Path.subpath_self]
      rintro _ ⟨s, rfl⟩
      exact hi
    | succ k ih =>
      obtain ⟨i, hi⟩ := hI k
      have h1 := ht _ _ _ _ _ ih (hs _ _ (γ.subpath (t k) (t (k + 1))) i (by
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ k)), image_subset_iff]
        exact hi))
      rwa [← p1ut_A_trans,
        p1ut_A_eq ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t k) (t (k + 1))⟩] at h1
  have h1 := key n
  rw [h0, hn n le_rfl, Path.subpath_zero_one] at h1
  have h2 : ∀ (a' b' : C) (ha : a' = a) (hb : b' = b), P a' b' (p1utA (γ.cast ha hb)) →
      P a b (p1utA γ) := by
    rintro _ _ rfl rfl h
    exact h
  exact h2 _ _ _ _ h1

/-- **`π₁` is finitely generated** for a space with a finite cover as in `p1ut_cover`. -/
theorem p1ut_fg_of_cover [PathConnectedSpace C] (b : C) (T : Finset C) (W : C → Set C)
    (hWo : ∀ x, IsOpen (W x)) (hWx : ∀ x, x ∈ W x) (hWp : ∀ x, IsPathConnected (W x))
    (hT : ∀ z, ∃ x ∈ T, z ∈ W x)
    (hh : ∀ x y, (W x ∩ W y).Nonempty → ∀ (a b : C) (γ γ' : Path a b),
        range γ ⊆ W x ∪ W y → range γ' ⊆ W x ∪ W y → γ.Homotopic γ') :
    Group.FG (FundamentalGroup C b) := by
  classical
  let τ : ∀ x, Path b x := fun x => PathConnectedSpace.somePath b x
  -- the generators
  let S : C → C → Set (FundamentalGroup C b) := fun x y =>
    {g | ∃ (c : C) (α : Path x c) (β : Path y c), range α ⊆ W x ∧ range β ⊆ W y ∧
      g = p1utA (τ x) ≫ p1utA α ≫ Groupoid.inv (p1utA β) ≫ Groupoid.inv (p1utA (τ y))}
  have hSs : ∀ x y, (S x y).Subsingleton := by
    rintro x y _ ⟨c, α, β, h1, h2, rfl⟩ _ ⟨c', α', β', h1', h2', rfl⟩
    have hne : (W x ∩ W y).Nonempty := ⟨c, h1 ⟨1, α.target⟩, h2 ⟨1, β.target⟩⟩
    have h3 : p1utA (α.trans β.symm) = p1utA (α'.trans β'.symm) := by
      refine p1ut_A_eq (hh x y hne _ _ _ _ ?_ ?_)
      · rw [Path.trans_range, Path.symm_range]; exact union_subset_union h1 h2
      · rw [Path.trans_range, Path.symm_range]; exact union_subset_union h1' h2'
    rw [p1ut_A_trans, p1ut_A_trans, p1ut_A_symm, p1ut_A_symm] at h3
    rw [← Category.assoc (p1utA α), ← Category.assoc (p1utA α'), h3]
  have hSf : (⋃ x ∈ T, ⋃ y ∈ T, S x y).Finite :=
    T.finite_toSet.biUnion fun x _ => T.finite_toSet.biUnion fun y _ => (hSs x y).finite
  set H : Subgroup (FundamentalGroup C b) := Subgroup.closure (⋃ x ∈ T, ⋃ y ∈ T, S x y) with hH
  have hSH : ∀ x ∈ T, ∀ y ∈ T, ∀ g ∈ S x y, g ∈ H := fun x hx y hy g hg =>
    Subgroup.subset_closure (mem_biUnion hx (mem_biUnion hy hg))
  -- composition in the group
  have hmul : ∀ p q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b,
      (p : FundamentalGroup C b) ∈ H → (q : FundamentalGroup C b) ∈ H →
        ((p ≫ q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b) :
          FundamentalGroup C b) ∈ H := fun p q hp hq => H.mul_mem hq hp
  -- all paths
  have key := @p1ut_path_induction C _ T (fun x => W x) (fun x => hWo x)
    (fun z => by obtain ⟨x, hx, h⟩ := hT z; exact ⟨⟨x, hx⟩, h⟩)
    (fun a c q => ∀ x ∈ T, ∀ y ∈ T, ∀ (α : Path x a) (β : Path y c), range α ⊆ W x →
      range β ⊆ W y → ((p1utA (τ x) ≫ p1utA α ≫ q ≫ Groupoid.inv (p1utA β) ≫
        Groupoid.inv (p1utA (τ y)) : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b) :
          FundamentalGroup C b) ∈ H)
    (by
      rintro a c γ ⟨z, hz⟩ hγ x hx y hy α β hα hβ
      dsimp only at hγ
      have haz : a ∈ W z := hγ ⟨0, γ.source⟩
      obtain ⟨ζ, hζ⟩ := (hWp z).joinedIn z (hWx z) a haz
      have hζ' : range ζ ⊆ W z := range_subset_iff.2 hζ
      have e1 := hSH x hx z hz _ ⟨a, α, ζ, hα, hζ', rfl⟩
      have e2 := hSH z hz y hy _ ⟨c, ζ.trans γ, β, by
        rw [Path.trans_range]; exact union_subset hζ' hγ, hβ, rfl⟩
      have e3 := hmul _ _ e1 e2
      rw [p1ut_A_trans] at e3
      simpa only [Category.assoc, p1ut_inv_comp] using e3)
    (by
      intro a c d p q hp hq x hx y hy α β hα hβ
      obtain ⟨z, hz, hcz⟩ := hT c
      obtain ⟨ζ, hζ⟩ := (hWp z).joinedIn z (hWx z) c hcz
      have hζ' : range ζ ⊆ W z := range_subset_iff.2 hζ
      have e3 := hmul _ _ (hp x hx z hz α ζ hα hζ') (hq z hz y hy ζ β hζ' hβ)
      simpa only [Category.assoc, p1ut_inv_comp] using e3)
  -- the loops at `b`
  obtain ⟨x, hx, hbx⟩ := hT b
  obtain ⟨α, hα⟩ := (hWp x).joinedIn x (hWx x) b hbx
  have hα' : range α ⊆ W x := range_subset_iff.2 hα
  set c : FundamentalGroup C b := p1utA (τ x) ≫ p1utA α with hc
  have hall : ∀ g : FundamentalGroup C b, c⁻¹ * g * c ∈ H := by
    intro g
    obtain ⟨γ, hγ⟩ := p1ut_A_surj (a := b) (b := b) g
    have h1 := key γ x hx x hx α α hα' hα'
    have h2 : (c⁻¹ * g * c : FundamentalGroup C b) = p1utA (τ x) ≫ p1utA α ≫ p1utA γ ≫
        Groupoid.inv (p1utA α) ≫ Groupoid.inv (p1utA (τ x)) := by
      have h3 : (c⁻¹ : FundamentalGroup C b) =
          Groupoid.inv (p1utA α) ≫ Groupoid.inv (p1utA (τ x)) := by
        rw [inv_eq_iff_mul_eq_one]
        change (Groupoid.inv (p1utA α) ≫ Groupoid.inv (p1utA (τ x))) ≫ p1utA (τ x) ≫ p1utA α = 𝟙 _
        simp only [Category.assoc, p1ut_inv_comp, Groupoid.inv_comp]
      rw [h3, ← hγ, hc]
      change (p1utA (τ x) ≫ p1utA α) ≫ p1utA γ ≫ Groupoid.inv (p1utA α) ≫
        Groupoid.inv (p1utA (τ x)) = _
      simp only [Category.assoc]
    rw [h2]; exact h1
  have htop : H = ⊤ := by
    refine (Subgroup.eq_top_iff' H).2 fun g => ?_
    have h1 := hall (c * g * c⁻¹)
    have h2 : c⁻¹ * (c * g * c⁻¹) * c = g := by group
    rwa [h2] at h1
  exact ⟨⟨hSf.toFinset, by rw [Finite.coe_toFinset]; exact htop⟩⟩

end FG

/-- **The fundamental group of a compact surface is finitely generated**; here for compact metric
spaces, locally path connected with `P1utLS`. -/
theorem p1ut_fg {C : Type*} [PseudoMetricSpace C] [CompactSpace C] [PathConnectedSpace C]
    [LocallyPathConnectedSpace C] (hC : P1utLS C) (b : C) : Group.FG (FundamentalGroup C b) := by
  obtain ⟨T, W, h1, h2, h3, h4, h5⟩ := p1ut_cover hC
  exact p1ut_fg_of_cover b T W h1 h2 h3 h4 h5

/-! ## 3. Genus zero -/

/-- Two homomorphisms to `ℝ` from a finitely generated abelian group of rank at most one are
linearly dependent. -/
lemma p1ut_dep_int {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (hA : Module.finrank ℤ A ≤ 1)
    (c₁ c₂ : A →+ ℝ) : ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ ∀ v, a * c₁ v + b * c₂ v = 0 := by
  by_cases h : ∀ v, c₁ v = 0
  · exact ⟨1, 0, by simp, fun v => by rw [h v]; ring⟩
  push Not at h
  obtain ⟨v₀, hv₀⟩ := h
  refine ⟨c₂ v₀, -c₁ v₀, fun h => hv₀ (by simpa using congrArg Prod.snd h), fun v => ?_⟩
  have hli : ¬LinearIndependent ℤ ![v₀, v] := fun hl => by
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  rw [LinearIndependent.pair_iff] at hli
  push Not at hli
  obtain ⟨s, t, hst, hne⟩ := hli
  have h1 : (s : ℝ) * c₁ v₀ + t * c₁ v = 0 := by
    have := congrArg c₁ hst
    simpa only [map_add, map_zsmul, map_zero, zsmul_eq_mul] using this
  have h2 : (s : ℝ) * c₂ v₀ + t * c₂ v = 0 := by
    have := congrArg c₂ hst
    simpa only [map_add, map_zsmul, map_zero, zsmul_eq_mul] using this
  have ht : (t : ℝ) ≠ 0 := fun ht => by
    rw [ht, zero_mul, add_zero] at h1
    have hs : s = 0 := by
      have := (mul_eq_zero.1 h1).resolve_right hv₀
      exact_mod_cast this
    exact hne hs (by exact_mod_cast ht)
  apply mul_left_cancel₀ ht
  linear_combination c₂ v₀ * h1 - c₁ v₀ * h2

/-- **Genus zero: two homomorphisms `π₁ → ℝ` are linearly dependent.** -/
theorem p1ut_dep {C : Type} [TopologicalSpace C] (b : C) (hfg : Group.FG (FundamentalGroup C b))
    (hg : NodalSurface.genusOf C b = 0) (c₁ c₂ : FundamentalGroup C b →* Multiplicative ℝ) :
    ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ ∀ q, s * (c₁ q).toAdd + t * (c₂ q).toAdd = 0 := by
  have h1 : Group.FG (Abelianization (FundamentalGroup C b)) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  have h2 : AddGroup.FG (Additive (Abelianization (FundamentalGroup C b))) :=
    GroupFG.iff_add_fg.1 h1
  have h3 : Module.Finite ℤ (Additive (Abelianization (FundamentalGroup C b))) :=
    Module.Finite.iff_addGroup_fg.2 h2
  have h4 : Module.finrank ℤ (Additive (Abelianization (FundamentalGroup C b))) ≤ 1 := by
    have : Module.finrank ℤ (Additive (Abelianization (FundamentalGroup C b))) / 2 = 0 := hg
    omega
  obtain ⟨s, t, hst, h⟩ := p1ut_dep_int h4 (MonoidHom.toAdditiveLeft (Abelianization.lift c₁))
    (MonoidHom.toAdditiveLeft (Abelianization.lift c₂))
  exact ⟨s, t, hst, fun q => h (Additive.ofMul (Abelianization.of q))⟩

end GWMemoir
