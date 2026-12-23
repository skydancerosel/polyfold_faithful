import GWMemoir.ReductionsRegularity

/-!
# Families of uniformizers with finite groups: invariants of transitions and Theorem 3.13

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness),
Proposition 3.12, Theorem 3.13, read against the 2021 book, Properties (19.3).

`C` is a groupoidal category and `Φ_i : G_i ⋉ O_i → C`, `i ∈ κ`, a family of uniformizers; the
groups `G_i` are finite and may act with isotropy.  For trivial groups an element of `M(Φ_i, Φ_j)`
is determined by its source.  In general there are `|G_j|` elements over one source, and a family
`q ↦ F(q) ∈ M(Φ_i, Φ_j)` may jump between them.  The jumps are excluded by a continuous invariant.

* `g1ycUC Φ`: the uniformizer construction `F(α) = {Φ_i : Φ_i is at α}`.
* **`G1ycInv Φ Λ`**: an invariant of transitions with values in a Hausdorff topological group `Λ`:
  maps `λ_ij : M(Φ_i, Φ_j) → Λ`, multiplicative, with `q ↦ λ_ii(Φ̂_i(g, q))` continuous, and such
  that `g ∗ q = q` and `λ_ii(Φ̂_i(g, q)) = 1` give `g = 1`.  For maps on tori `ℂ/(iℤ + τℤ)` it is
  the multiplier `c` of an isomorphism `ζ ↦ c ζ`.
* `G1ycInv.lam_eq`: source, target and `λ` determine a transition.
* **`G1ycLoc I i j`**: through the source of every transition there are an sc-diffeomorphism `τ`
  between open sets, isomorphisms `Φ_i(q) → Φ_j(τ q)`, and `λ` is continuous along them.
  `G1ycLoc.self`, `G1ycLoc.symm`, `G1ycLoc.trans`: it holds for `i = j`, is symmetric, and may be
  checked through a third chart.
* `g1ycCS I`: core-smoothness: `V` is open, `q ↦ t(F(q))` and `q ↦ λ(F(q))` are continuous on `V`.
* **`g1yc_csClosed`**, **`g1yc_germ_unique`**, **`g1yc_theorem_3_13`**, **`g1yc_pointFinite`**:
  the hypotheses `CSClosed`, Theorem 3.13 and `PointFinite` of `reduction_3_13`.

The values lie in a group because the inverse and the composite of two families have to be
continuous again; `Λ` is any Hausdorff topological group, for instance `ℂˣ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

universe u

open GroupoidStr (TransitionSet)

/-! ## 1. Two lemmas on transitions -/

section Trans

variable {C : GroupoidalCategory.{u}} {A B D : C.Uniformizer}

/-- Two transitions with composable morphisms have a common middle point. -/
theorem g1yc_src_eq_tgt {a : B.Trans D} {b : A.Trans B}
    (h : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor) : a.src = b.tgt :=
  B.injective_obj (a.src_mor.symm.trans (h.trans b.tgt_mor))

/-- `(q, q')` are the source and target of an element of `M(A, B)` iff `A(q) ≅ B(q')`. -/
theorem g1yc_trans_exists_iff {q : A.O} {q' : B.O} :
    (∃ a : A.Trans B, a.src = q ∧ a.tgt = q') ↔
      C.toGroupoidStr.Isomorphic (A.obj q) (B.obj q') := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨a.mor, a.src_mor, a.tgt_mor⟩
  · rintro ⟨φ, hs, ht⟩
    exact ⟨⟨q, φ, q', hs, ht⟩, rfl, rfl⟩

theorem g1yc_iso_of_trans (a : A.Trans B) :
    C.toGroupoidStr.Isomorphic (A.obj a.src) (B.obj a.tgt) :=
  ⟨a.mor, a.src_mor, a.tgt_mor⟩

theorem g1yc_iso_symm {α β : C.Obj} (h : C.toGroupoidStr.Isomorphic α β) :
    C.toGroupoidStr.Isomorphic β α := by
  obtain ⟨φ, hs, ht⟩ := h
  exact ⟨C.toGroupoidStr.inv φ, (C.toGroupoidStr.src_inv φ).trans ht,
    (C.toGroupoidStr.tgt_inv φ).trans hs⟩

theorem g1yc_iso_trans {α β γ : C.Obj} (h : C.toGroupoidStr.Isomorphic α β)
    (h' : C.toGroupoidStr.Isomorphic β γ) : C.toGroupoidStr.Isomorphic α γ :=
  C.π_eq_π_iff.1 ((C.π_eq_π_iff.2 h).trans (C.π_eq_π_iff.2 h'))

/-- The translate of a transition is the composite with `B̂(g, t(a))`. -/
theorem g1yc_transl_eq (g : B.G) (a : A.Trans B) : transl g a =
    TransitionSet.comp (B.hat (g, a.tgt)) a (TransitionSet.mor_composable_of_src_eq_tgt rfl) := rfl

end Trans

/-! ## 2. The construction and the invariant -/

section Fam

variable {C : GroupoidalCategory.{u}} {κ : Type*} (Φ : κ → C.Uniformizer)

/-- **The uniformizer construction** `F(α) = {Φ_i : Φ_i is at α}` (2021 Definition 19.1.3). -/
def g1ycUC : C.UniformizerConstruction where
  F α := {Ψ | ∃ i, Ψ = Φ i ∧ (Φ i).IsAt α}
  isAt _ _ := by
    rintro ⟨i, rfl, h⟩
    exact h

variable {Φ} in
theorem g1ycUC_unif (Ψ : (g1ycUC Φ).Unif) : ∃ i, Ψ.1 = Φ i :=
  let ⟨_, _, i, h, _⟩ := Ψ
  ⟨i, h⟩

variable {Φ} in
/-- An index of a member of the construction. -/
def g1ycIdx (Ψ : (g1ycUC Φ).Unif) : κ := (g1ycUC_unif Ψ).choose

variable {Φ} in
theorem g1ycIdx_spec (Ψ : (g1ycUC Φ).Unif) : Ψ.1 = Φ (g1ycIdx Ψ) := (g1ycUC_unif Ψ).choose_spec

/-- **An invariant of the transitions of the family** with values in a topological group `Λ`. -/
structure G1ycInv (Λ : Type*) [Group Λ] [TopologicalSpace Λ] where
  /-- The maps `λ_ij : M(Φ_i, Φ_j) → Λ`. -/
  lam : ∀ i j, (Φ i).Trans (Φ j) → Λ
  /-- `λ(a ∘ b) = λ(a) λ(b)`. -/
  lam_comp : ∀ i j k (a : (Φ j).Trans (Φ k)) (b : (Φ i).Trans (Φ j)) (h : a.src = b.tgt),
    lam i k (TransitionSet.comp a b (TransitionSet.mor_composable_of_src_eq_tgt h)) =
      lam j k a * lam i j b
  /-- `λ` is continuous along the action of `g ∈ G_i`. -/
  hat_cont : ∀ i (g : (Φ i).G), Continuous fun q => lam i i ((Φ i).hat (g, q))
  /-- An isotropy element with `λ = 1` is the identity. -/
  hat_sep : ∀ i (g : (Φ i).G) (q : (Φ i).O), g • q = q → lam i i ((Φ i).hat (g, q)) = 1 → g = 1

variable {Φ} {Λ : Type*} [Group Λ] [TopologicalSpace Λ] (I : G1ycInv Φ Λ)

namespace G1ycInv

/-- The invariant of a subfamily. -/
def comap {κ' : Type*} (f : κ' → κ) : G1ycInv (Φ ∘ f) Λ where
  lam i j := I.lam (f i) (f j)
  lam_comp i j k := I.lam_comp (f i) (f j) (f k)
  hat_cont i := I.hat_cont (f i)
  hat_sep i := I.hat_sep (f i)

theorem lam_transl {i j : κ} (g : (Φ j).G) (a : (Φ i).Trans (Φ j)) :
    I.lam i j (transl g a) = I.lam j j ((Φ j).hat (g, a.tgt)) * I.lam i j a := by
  rw [g1yc_transl_eq]
  exact I.lam_comp i j j _ a rfl

/-- `λ` of a unit is `1`. -/
theorem lam_unit (i : κ) (q : (Φ i).O) :
    I.lam i i (TransitionSet.unit q : (Φ i).Trans (Φ i)) = 1 := by
  have h := I.lam_comp i i i (TransitionSet.unit q) (TransitionSet.unit q) rfl
  have e : TransitionSet.comp (TransitionSet.unit q : (Φ i).Trans (Φ i))
      (TransitionSet.unit q : (Φ i).Trans (Φ i))
      (TransitionSet.mor_composable_of_src_eq_tgt rfl) = TransitionSet.unit q :=
    TransitionSet.comp_unit (TransitionSet.unit q : (Φ i).Trans (Φ i))
  rw [e] at h
  exact (mul_eq_left.1 h.symm)

/-- `λ(a⁻¹) = λ(a)⁻¹`. -/
theorem lam_inv {i j : κ} (a : (Φ i).Trans (Φ j)) : I.lam j i a.inv = (I.lam i j a)⁻¹ := by
  have h := I.lam_comp i j i a.inv a rfl
  rw [show TransitionSet.comp a.inv a (TransitionSet.mor_composable_of_src_eq_tgt rfl) =
    TransitionSet.unit a.src from TransitionSet.inv_comp a, I.lam_unit] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **A transition is determined by its source, its target and `λ`.** -/
theorem lam_eq {i j : κ} {a b : (Φ i).Trans (Φ j)} (hs : a.src = b.src) (ht : a.tgt = b.tgt)
    (hl : I.lam i j a = I.lam i j b) : a = b := by
  obtain ⟨g, rfl⟩ := exists_transl (a := b) (b := a) hs
  have hg : g = 1 := I.hat_sep j g b.tgt ht (by
    rw [I.lam_transl] at hl
    exact mul_eq_right.1 hl)
  rw [hg, transl_one]

end G1ycInv

/-! ## 3. The local transition property -/

/-- **The local transition property of the pair `(i, j)`**: for every `h ∈ M(Φ_i, Φ_j)` there are
an open `V ∋ s(h)`, an sc-diffeomorphism `τ` of `V` onto an open set, and a function `c`,
continuous on `V`, such that for `q ∈ V` there is an isomorphism `Φ_i(q) → Φ_j(τ q)` with
`λ = c(q)`.  The value at `s(h)` need not be `h`. -/
def G1ycLoc (i j : κ) : Prop :=
  ∀ h : (Φ i).Trans (Φ j), ∃ (V : Set (Φ i).O) (τ : (Φ i).O → (Φ j).O) (g : (Φ j).O → (Φ i).O)
    (c : (Φ i).O → Λ), IsOpen V ∧ h.src ∈ V ∧ (Φ i).P.IsScDiffeoOn (Φ j).P τ g V (τ '' V) ∧
    ContinuousOn c V ∧
      ∀ q ∈ V, ∃ a : (Φ i).Trans (Φ j), a.src = q ∧ a.tgt = τ q ∧ I.lam i j a = c q

variable {I}

/-- **The pairs `(i, i)`**: `τ = id`. -/
theorem G1ycLoc.self (i : κ) : G1ycLoc I i i := fun h =>
  ⟨univ, id, id, fun _ => 1, isOpen_univ, mem_univ _, by
    rw [image_id]
    exact ⟨(Φ i).P.isScSmoothMap_id, (Φ i).P.isScSmoothMap_id, mapsTo_id _, mapsTo_id _,
      fun _ _ => rfl, fun _ _ => rfl⟩,
    continuousOn_const, fun q _ => ⟨TransitionSet.unit q, rfl, rfl, I.lam_unit i q⟩⟩

section Germ

/-- **The family of transitions through `h`**, normalized by `F(s(h)) = h`. -/
theorem G1ycLoc.exists_germ [IsTopologicalGroup Λ] {i j : κ} (hL : G1ycLoc I i j)
    (h : (Φ i).Trans (Φ j)) :
    ∃ (V : Set (Φ i).O) (F : (Φ i).O → (Φ i).Trans (Φ j)), IsOpen V ∧ h.src ∈ V ∧ F h.src = h ∧
      (∀ q ∈ V, (F q).src = q) ∧
      (∃ g, (Φ i).P.IsScDiffeoOn (Φ j).P (fun q => (F q).tgt) g V ((fun q => (F q).tgt) '' V)) ∧
      ContinuousOn (fun q => I.lam i j (F q)) V := by
  classical
  obtain ⟨V, τ, g, c, hV, hsV, hd, hc, ha⟩ := hL h
  choose a hs ht hl using ha
  obtain ⟨γ, hγ⟩ := exists_transl (a := a h.src hsV) (b := h) (hs _ hsV).symm
  let F : (Φ i).O → (Φ i).Trans (Φ j) := fun q => if hq : q ∈ V then transl γ (a q hq) else h
  have hF : ∀ q (hq : q ∈ V), F q = transl γ (a q hq) := fun q hq => dif_pos hq
  have hFt : EqOn (fun q => γ • τ q) (fun q => (F q).tgt) V := fun q hq => by
    simp only [hF q hq, transl_tgt, ht q hq]
  have hs' : (Φ j).P.IsScDiffeoOn (Φ j).P (fun y => γ • y) (fun y => γ⁻¹ • y) univ univ :=
    ⟨(Φ j).smooth_smul γ, (Φ j).smooth_smul γ⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun y _ => inv_smul_smul γ y, fun y _ => smul_inv_smul γ y⟩
  have hd' := ((hs'.restrict hd.isOpen_target (subset_univ _)).comp hd).congr_left hFt
  refine ⟨V, F, hV, hsV, by rw [hF _ hsV, hγ], fun q hq => by rw [hF q hq, transl_src, hs q hq],
    ⟨_, hd'.image_eq.symm ▸ hd'⟩, ?_⟩
  have h1 : ContinuousOn (fun q => I.lam j j ((Φ j).hat (γ, τ q)) * c q) V :=
    ((I.hat_cont j γ).comp_continuousOn hd.isScSmoothOn.continuousOn).mul hc
  refine h1.congr fun q hq => ?_
  simp only [hF q hq, I.lam_transl, ht q hq, hl q hq]

/-- **The local transition property is symmetric.** -/
theorem G1ycLoc.symm [IsTopologicalGroup Λ] {i j : κ} (hL : G1ycLoc I i j) : G1ycLoc I j i := by
  intro h
  obtain ⟨V, F, hV, hsV, hFs, hsrc, ⟨g, hd⟩, hc⟩ := hL.exists_germ h.inv
  have hsV' : h.tgt ∈ V := hsV
  have hFs' : F h.tgt = h.inv := hFs
  have hgo := hd.symm
  have hi : g '' ((fun q => (F q).tgt) '' V) = V := hgo.image_eq
  refine ⟨(fun q => (F q).tgt) '' V, g, fun q => (F q).tgt,
    fun p => (I.lam i j (F (g p)))⁻¹, hd.isOpen_target, ⟨h.tgt, hsV', ?_⟩, ?_, ?_, ?_⟩
  · change (F h.tgt).tgt = h.src
    rw [hFs']
    rfl
  · rw [hi]
    exact hgo
  · exact (hc.comp hd.isScSmoothOn_inv.continuousOn hd.mapsTo_inv).inv
  · rintro _ ⟨q, hq, rfl⟩
    have e : g (F q).tgt = q := hd.left_inv q hq
    refine ⟨(F q).inv, rfl, ?_, ?_⟩
    · change (F q).src = g (F q).tgt
      rw [e, hsrc q hq]
    · change I.lam j i (F q).inv = (I.lam i j (F (g (F q).tgt)))⁻¹
      rw [I.lam_inv, e]

/-- **The local transition property through a third chart** which meets the common objects. -/
theorem G1ycLoc.trans [IsTopologicalGroup Λ] {i j k : κ} (hij : G1ycLoc I i j)
    (hjk : G1ycLoc I j k)
    (hm : ∀ a : (Φ i).Trans (Φ k), ∃ b : (Φ i).Trans (Φ j), b.src = a.src) : G1ycLoc I i k := by
  intro h
  obtain ⟨b, hb⟩ := hm h
  let e : (Φ j).Trans (Φ k) := TransitionSet.comp h b.inv
    (TransitionSet.mor_composable_of_src_eq_tgt hb.symm)
  obtain ⟨V, F, hV, hsV, hFs, hsrc, ⟨g, hd⟩, hc⟩ := hij.exists_germ b
  obtain ⟨V', F', hV', hsV', hFs', hsrc', ⟨g', hd'⟩, hc'⟩ := hjk.exists_germ e
  have hes : e.src = b.tgt := rfl
  have hcont : ContinuousOn (fun q => (F q).tgt) V := hd.isScSmoothOn.continuousOn
  have hdc := hd.comp_inter hd'
  refine ⟨V ∩ (fun q => (F q).tgt) ⁻¹' V', (fun p => (F' p).tgt) ∘ fun q => (F q).tgt, g ∘ g',
    fun q => I.lam j k (F' (F q).tgt) * I.lam i j (F q),
    hcont.isOpen_inter_preimage hV hV', ⟨hb ▸ hsV, ?_⟩, ?_, ?_, ?_⟩
  · change (F h.src).tgt ∈ V'
    rw [← hb, hFs]
    exact hsV'
  · rw [hdc.image_eq]
    exact hdc
  · exact (hc'.comp (hcont.mono inter_subset_left) fun q hq => hq.2).mul
      (hc.mono inter_subset_left)
  · intro q hq
    have hqs : (F' (F q).tgt).src = (F q).tgt := hsrc' _ hq.2
    exact ⟨TransitionSet.comp (F' (F q).tgt) (F q)
      (TransitionSet.mor_composable_of_src_eq_tgt hqs), hsrc q hq.1, rfl,
      I.lam_comp i j k _ _ hqs⟩

/-- For a linear order on the indices the pairs `i < j` suffice. -/
theorem g1ycLoc_of_lt [IsTopologicalGroup Λ] [LinearOrder κ]
    (h : ∀ i j, i < j → G1ycLoc I i j) (i j : κ) : G1ycLoc I i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · exact .self i
  · exact (h j i hij).symm

end Germ

/-! ## 4. Uniqueness of germs -/

/-- **Two continuous families of transitions which agree at a point agree near it**
(uniqueness in Theorem 3.13). -/
theorem g1yc_germ_unique [IsTopologicalGroup Λ] [T2Space Λ] {i j : κ} {V₁ V₂ : Set (Φ i).O}
    {F₁ F₂ : (Φ i).O → (Φ i).Trans (Φ j)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hs₁ : ∀ q ∈ V₁, (F₁ q).src = q) (hs₂ : ∀ q ∈ V₂, (F₂ q).src = q)
    (ht₁ : ContinuousOn (fun q => (F₁ q).tgt) V₁) (ht₂ : ContinuousOn (fun q => (F₂ q).tgt) V₂)
    (hc₁ : ContinuousOn (fun q => I.lam i j (F₁ q)) V₁)
    (hc₂ : ContinuousOn (fun q => I.lam i j (F₂ q)) V₂) {q₀ : (Φ i).O} (h₁ : q₀ ∈ V₁)
    (h₂ : q₀ ∈ V₂) (h₀ : F₁ q₀ = F₂ q₀) :
    ∃ W : Set (Φ i).O, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn F₁ F₂ W := by
  have := (Φ j).continuousConstSMul
  have n₁ := hV₁.mem_nhds h₁
  have n₂ := hV₂.mem_nhds h₂
  -- for `g ≠ 1` the family `g F₁` is not `F₂` near `q₀`
  have key : ∀ g : (Φ j).G, ∀ᶠ q in 𝓝 q₀, transl g (F₁ q) = F₂ q → g = 1 := by
    intro g
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ _ => hg
    have hne : (g • (F₁ q₀).tgt, I.lam j j ((Φ j).hat (g, (F₁ q₀).tgt)) * I.lam i j (F₁ q₀)) ≠
        ((F₂ q₀).tgt, I.lam i j (F₂ q₀)) := by
      rw [← h₀]
      intro e
      exact hg (I.hat_sep j g _ (congrArg Prod.fst e) (mul_eq_right.1 (congrArg Prod.snd e)))
    have c1 : ContinuousAt (fun q => (g • (F₁ q).tgt,
        I.lam j j ((Φ j).hat (g, (F₁ q).tgt)) * I.lam i j (F₁ q))) q₀ :=
      ((ht₁.continuousAt n₁).const_smul g).prodMk
        (((I.hat_cont j g).continuousAt.comp (ht₁.continuousAt n₁)).mul (hc₁.continuousAt n₁))
    have c2 : ContinuousAt (fun q => ((F₂ q).tgt, I.lam i j (F₂ q))) q₀ :=
      (ht₂.continuousAt n₂).prodMk (hc₂.continuousAt n₂)
    filter_upwards [(c1.prodMk c2).tendsto.eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (show _ ∉ diagonal _ from hne))] with q hq e
    refine absurd ?_ hq
    rw [← e, I.lam_transl]
    rfl
  obtain ⟨W, hW, hWo, hqW⟩ := mem_nhds_iff.1
    ((eventually_all.2 key).and (inter_mem n₁ n₂))
  refine ⟨W, hWo, hqW, fun q hq => (hW hq).2, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hW hq
  obtain ⟨g, hg⟩ := exists_transl (a := F₁ q) (b := F₂ q) ((hs₂ q h3).trans (hs₁ q h2).symm)
  rw [← hg, h1 g hg, transl_one]

/-! ## 5. Core-smoothness -/

/-- `λ` on `A × B`-transitions for uniformizers equal to `Φ_i` and `Φ_j`. -/
def g1ycLamOf (I : G1ycInv Φ Λ) {A B : C.Uniformizer} {i j : κ} (hA : A = Φ i) (hB : B = Φ j)
    (a : A.Trans B) : Λ := by
  subst hA hB
  exact I.lam i j a

variable (I) in
/-- `λ` on the transitions of two members of the construction. -/
def g1ycLam (Ψ Ψ' : (g1ycUC Φ).Unif) : Ψ.1.Trans Ψ'.1 → Λ :=
  g1ycLamOf I (g1ycIdx_spec Ψ) (g1ycIdx_spec Ψ')

section LamOf

variable {A B D : C.Uniformizer} {i j k : κ} (hA : A = Φ i) (hB : B = Φ j) (hD : D = Φ k)

theorem g1ycLamOf_comp (a : B.Trans D) (b : A.Trans B)
    (h : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor) :
    g1ycLamOf I hA hD (TransitionSet.comp a b h) = g1ycLamOf I hB hD a * g1ycLamOf I hA hB b := by
  subst hA hB hD
  exact I.lam_comp i j k a b (g1yc_src_eq_tgt h)

theorem g1ycLamOf_inv (a : A.Trans B) :
    g1ycLamOf I hB hA a.inv = (g1ycLamOf I hA hB a)⁻¹ := by
  subst hA hB
  exact I.lam_inv a

theorem g1ycLamOf_hat_cont (g : A.G) : Continuous fun q => g1ycLamOf I hA hA (A.hat (g, q)) := by
  subst hA
  exact I.hat_cont i g

end LamOf

theorem g1ycLam_comp (Ψ Ψ' Ψ'' : (g1ycUC Φ).Unif) (a : Ψ'.1.Trans Ψ''.1) (b : Ψ.1.Trans Ψ'.1)
    (h : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor) :
    g1ycLam I Ψ Ψ'' (TransitionSet.comp a b h) = g1ycLam I Ψ' Ψ'' a * g1ycLam I Ψ Ψ' b :=
  g1ycLamOf_comp _ _ _ a b h

theorem g1ycLam_inv (Ψ Ψ' : (g1ycUC Φ).Unif) (a : Ψ.1.Trans Ψ'.1) :
    g1ycLam I Ψ' Ψ a.inv = (g1ycLam I Ψ Ψ' a)⁻¹ := g1ycLamOf_inv _ _ a

theorem g1ycLam_hat_cont (Ψ : (g1ycUC Φ).Unif) (g : Ψ.1.G) :
    Continuous fun q => g1ycLam I Ψ Ψ (Ψ.1.hat (g, q)) := g1ycLamOf_hat_cont _ g

variable (I) in
/-- **Core-smoothness of a family of transitions** `F` on `V`: `V` is open, and `q ↦ t(F(q))` and
`q ↦ λ(F(q))` are continuous on `V`. -/
def g1ycCS : CSPred (g1ycUC Φ) := fun Ψ Ψ' F V =>
  IsOpen V ∧ ContinuousOn (fun q => (F q).tgt) V ∧ ContinuousOn (fun q => g1ycLam I Ψ Ψ' (F q)) V

/-- **`CSClosed`**: core-smoothness holds for `q ↦ Ψ̂(g, q)` and is stable under translation,
inversion and composition. -/
theorem g1yc_csClosed [IsTopologicalGroup Λ] : CSClosed (g1ycUC Φ) (g1ycCS I) where
  hat Ψ g := by
    have := Ψ.1.continuousConstSMul
    exact ⟨isOpen_univ, (continuous_const_smul g).continuousOn, (g1ycLam_hat_cont Ψ g).continuousOn⟩
  transl Ψ Ψ' F V g h := by
    have := Ψ'.1.continuousConstSMul
    refine ⟨h.1, h.2.1.const_smul g, ?_⟩
    have h1 : ContinuousOn (fun q => g1ycLam I Ψ' Ψ' (Ψ'.1.hat (g, (F q).tgt)) *
        g1ycLam I Ψ Ψ' (F q)) V :=
      ((g1ycLam_hat_cont Ψ' g).comp_continuousOn h.2.1).mul h.2.2
    refine h1.congr fun q _ => ?_
    exact g1ycLam_comp Ψ Ψ' Ψ' (Ψ'.1.hat (g, (F q).tgt)) (F q)
      (TransitionSet.mor_composable_of_src_eq_tgt rfl)
  inv Ψ Ψ' F V ginv h hV hs hd := by
    have hc : ContinuousOn ginv ((fun q => (F q).tgt) '' V) := hd.isScSmoothOn_inv.continuousOn
    refine ⟨hd.isOpen_target, hc.congr fun p hp => hs _ (hd.mapsTo_inv hp), ?_⟩
    refine ((h.2.2.comp hc hd.mapsTo_inv).inv).congr fun p _ => ?_
    exact g1ycLam_inv Ψ Ψ' _
  comp Ψ Ψ' Ψ'' F F' V V' d h h' hV hV' _ hs' hc := by
    have hcomp : ∀ q ∈ V ∩ (fun q => (F q).tgt) ⁻¹' V',
        C.toGroupoidStr.src (F' (F q).tgt).mor = C.toGroupoidStr.tgt (F q).mor := fun q hq =>
      TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hq.2)
    have hc' := hc.mono (inter_subset_left (t := (fun q => (F q).tgt) ⁻¹' V'))
    refine ⟨hc.isOpen_inter_preimage hV hV',
      (h'.2.1.comp hc' fun q hq => hq.2).congr fun q hq => ?_,
      ((h'.2.2.comp hc' fun q hq => hq.2).mul (h.2.2.mono inter_subset_left)).congr
        fun q hq => ?_⟩
    · simp only [compGerm_eq _ F' F d q (hcomp q hq), TransitionSet.tgt_comp]
      rfl
    · simp only [compGerm_eq _ F' F d q (hcomp q hq), g1ycLam_comp]
      rfl

/-! ## 6. Theorem 3.13 and point-finiteness -/

theorem g1yc_thm313_aux [IsTopologicalGroup Λ] [T2Space Λ] {A B : C.Uniformizer} {i j : κ}
    (hA : A = Φ i) (hB : B = Φ j) (hL : G1ycLoc I i j) (h : A.Trans B) :
    (∃ (V : Set A.O) (F : A.O → A.Trans B), IsOpen V ∧ h.src ∈ V ∧ F h.src = h ∧
      (∀ q ∈ V, (F q).src = q) ∧
      (∃ g, A.P.IsScDiffeoOn B.P (fun q => (F q).tgt) g V ((fun q => (F q).tgt) '' V)) ∧
      ContinuousOn (fun q => g1ycLamOf I hA hB (F q)) V) ∧
    ∀ (V₁ : Set A.O) (F₁ : A.O → A.Trans B) (V₂ : Set A.O) (F₂ : A.O → A.Trans B),
      IsOpen V₁ → IsOpen V₂ → (∀ q ∈ V₁, (F₁ q).src = q) → (∀ q ∈ V₂, (F₂ q).src = q) →
      ContinuousOn (fun q => (F₁ q).tgt) V₁ → ContinuousOn (fun q => (F₂ q).tgt) V₂ →
      ContinuousOn (fun q => g1ycLamOf I hA hB (F₁ q)) V₁ →
      ContinuousOn (fun q => g1ycLamOf I hA hB (F₂ q)) V₂ → h.src ∈ V₁ → h.src ∈ V₂ →
      F₁ h.src = F₂ h.src →
      ∃ W : Set A.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn F₁ F₂ W := by
  subst hA hB
  exact ⟨hL.exists_germ h, fun _ _ _ _ hV₁ hV₂ hs₁ hs₂ ht₁ ht₂ hc₁ hc₂ h₁ h₂ h₀ =>
    g1yc_germ_unique (I := I) hV₁ hV₂ hs₁ hs₂ ht₁ ht₂ hc₁ hc₂ h₁ h₂ h₀⟩

/-- **Memoir Theorem 3.13** for the family, from the local transition property. -/
theorem g1yc_thm313 [IsTopologicalGroup Λ] [T2Space Λ] (hL : ∀ i j, G1ycLoc I i j) :
    Thm313 (g1ycUC Φ) (g1ycCS I) := by
  intro Ψ Ψ' h
  obtain ⟨hex, huniq⟩ := g1yc_thm313_aux (g1ycIdx_spec Ψ) (g1ycIdx_spec Ψ') (hL _ _) h
  constructor
  · obtain ⟨V, F, hV, hsV, hFs, hsrc, ⟨g, hd⟩, hc⟩ := hex
    exact ⟨V, F, hV, hsV, hFs, hsrc, ⟨g, hd⟩, hV, hd.isScSmoothOn.continuousOn, hc⟩
  · rintro V₁ F₁ V₂ F₂ ⟨hV₁, h₁, hF₁, hs₁, -, -, ht₁, hc₁⟩ ⟨hV₂, h₂, hF₂, hs₂, -, -, ht₂, hc₂⟩
    exact huniq V₁ F₁ V₂ F₂ hV₁ hV₂ hs₁ hs₂ ht₁ ht₂ hc₁ hc₂ h₁ h₂ (hF₁.trans hF₂.symm)

variable (Φ) in
/-- **The family is point-finite**: every `Φ_i(q)` is isomorphic to objects of finitely many
charts only. -/
def G1ycPF : Prop :=
  ∀ i (q : (Φ i).O), {j | ∃ q', C.toGroupoidStr.Isomorphic ((Φ i).obj q) ((Φ j).obj q')}.Finite

theorem g1ycPF_of_finite [Finite κ] : G1ycPF Φ := fun _ _ => Set.toFinite _

/-- **`PointFinite`** for the construction. -/
theorem g1yc_pointFinite (hf : G1ycPF Φ) : PointFinite (g1ycUC Φ) := fun Ψ o => by
  obtain ⟨i, hi⟩ := g1ycUC_unif Ψ
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = Φ i at hi
  subst hi
  refine ((hf i o).image Φ).preimage Subtype.val_injective.injOn |>.subset ?_
  rintro Ψ' ⟨e, rfl⟩
  obtain ⟨j, hj⟩ := g1ycUC_unif Ψ'
  obtain ⟨Ψ', hm'⟩ := Ψ'
  change Ψ' = Φ j at hj
  subst hj
  exact ⟨j, ⟨e.tgt, g1yc_iso_of_trans e⟩, rfl⟩

end Fam

/-- **Memoir Theorem 3.13** in the form of `GWMemoir.Skeleton`. -/
theorem g1yc_theorem_3_13 {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
    {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
    {I : G1ycInv Φ Λ} (hL : ∀ i j, G1ycLoc I i j) : Theorem_3_13 (g1ycUC Φ) (g1ycCS I) :=
  g1yc_thm313 hL

end GWMemoir
