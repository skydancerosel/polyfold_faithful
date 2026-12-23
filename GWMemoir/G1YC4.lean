import GWMemoir.G1YC3
import GWMemoir.GwIsoLenRedStruct

/-!
# Families of uniformizers with finite groups: slices of one uniformizer, and a witness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6; 2021 book,
Definition 19.1.2.

`Ψ : G ⋉ O → C` is a uniformizer.  A **slice** (`G1ycSl Ψ`) is a subgroup `H ⊆ G` with a nonempty
open `H`-invariant `V ⊆ O` such that `g V ∩ V ≠ ∅` only for `g ∈ H`; it gives the uniformizer
`H ⋉ V → C`.

* `G1ycSl.unif`: the uniformizer of a slice; `g1ycSl_tf`: tangent-faithfulness passes to it.
* `g1ycSlInv`: the invariant of the transitions between slices of `Ψ`: the group element, with
  values in the discrete group `G`.
* `g1ycSl_loc`, `g1ycSl_closed`: the local transition property and the closure condition.
* **`g1ycSl_data`**: a finite family of slices which meet all orbits of `O` satisfies `G1ycData`.
* `G1ycSl.tube`, **`g1ycTubeShape`**: the slices `sh⁻¹(D)` for an invariant map `sh : O → M`, and
  the shapes for a family of these, with `R` the equality in `M`.
* `g1yc_exists_slice`: every `q ∈ O` lies in a slice whose group is the stabilizer of `q`.
* **`g1yc_witness`**: three uniformizers with groups `ℤ/2`, `ℤ/2`, `1` at the self-node which
  satisfy `G1ycData`; the first two overlap, neither contains the other, and an object of the
  first has isotropy `ℤ/2`.  **`g1yc_shape_witness`**: the first two have shapes in `ℂ` with all
  conditions of `G1ycData.of_shape`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

universe u

open GroupoidStr (TransitionSet)

/-! ## 1. Slices -/

/-- The group `G` with the discrete topology. -/
def G1ycDisc (G : Type*) : Type _ := G

instance {G : Type*} [Group G] : Group (G1ycDisc G) := inferInstanceAs (Group G)
instance {G : Type*} : TopologicalSpace (G1ycDisc G) := ⊥
instance {G : Type*} : DiscreteTopology (G1ycDisc G) := ⟨rfl⟩

section Slice

variable {C : GroupoidalCategory.{u}} (Ψ : C.Uniformizer)

/-- **A slice** of a uniformizer. -/
structure G1ycSl where
  /-- The group of the slice. -/
  H : Subgroup Ψ.G
  /-- The open set of the slice. -/
  V : Set Ψ.O
  isOpen : IsOpen V
  nonempty : Nonempty V
  smul_mem : ∀ h ∈ H, ∀ v ∈ V, h • v ∈ V
  mem_of : ∀ (g : Ψ.G), ∀ v ∈ V, g • v ∈ V → g ∈ H

attribute [instance] G1ycSl.nonempty

variable {Ψ}

namespace G1ycSl

variable (s : G1ycSl Ψ)

instance : ParacompactSpace s.V := Ψ.P.paracompactSpace_subtype s.V

instance : MulAction s.H s.V where
  smul g v := ⟨g.1 • v.1, s.smul_mem _ g.2 _ v.2⟩
  one_smul v := Subtype.ext (one_smul _ v.1)
  mul_smul g h v := Subtype.ext (mul_smul g.1 h.1 v.1)

theorem coe_smul (g : s.H) (v : s.V) : ((g • v : s.V) : Ψ.O) = g.1 • v.1 := rfl

theorem smooth_smul (g : s.H) : (Ψ.P.restrictOpen s.isOpen).IsScSmoothMap
    (Ψ.P.restrictOpen s.isOpen) fun v : s.V => g • v := by
  have h1 : (Ψ.P.restrictOpen s.isOpen).IsScSmoothMap Ψ.P fun v : s.V => g.1 • v.1 :=
    (Ψ.smooth_smul g.1).comp (MPolyfold.isScSmoothMap_subtypeVal s.isOpen)
  have h2 := MPolyfold.IsScSmoothOn.comp (MPolyfold.isScSmoothOn_openRetraction (P := Ψ.P) s.isOpen)
    h1 fun v _ => s.smul_mem _ g.2 _ v.2
  have e : (fun v : s.V => g • v) =
      MPolyfold.openRetraction s.V ∘ fun v : s.V => g.1 • v.1 := funext fun v =>
    (MPolyfold.openRetraction_of_mem (s.smul_mem _ g.2 _ v.2)).symm
  rw [e]
  exact h2

/-- **The uniformizer** `H ⋉ V → C` of a slice. -/
def unif : C.Uniformizer where
  O := s.V
  P := Ψ.P.restrictOpen s.isOpen
  G := s.H
  smooth_smul := s.smooth_smul
  functor :=
    { obj := fun v => Ψ.obj v.1
      mor := fun p => Ψ.mor (p.1.1, p.2.1)
      src_mor := fun p => Ψ.src_mor (p.1.1, p.2.1)
      tgt_mor := fun p => Ψ.tgt_mor (p.1.1, p.2.1)
      mor_comp := fun p p' h => Ψ.functor.mor_comp (p.1.1, p.2.1) (p'.1.1, p'.2.1)
        (congrArg Subtype.val h)
      mor_unit := fun v => Ψ.functor.mor_unit v.1 }
  injective_obj := fun v v' h => Subtype.ext (Ψ.injective_obj h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun v v' ψ hs ht => ?_
    obtain ⟨g, hg, hm⟩ := Ψ.exists_smul_eq_mor hs ht
    exact ⟨(⟨g, s.mem_of g v.1 v.2 (hg ▸ v'.2)⟩, v), rfl, Subtype.ext hg, hm⟩
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs ht he => ?_
    have h2 := congrArg Prod.fst (Ψ.mor_injective he)
    exact Prod.ext (Subtype.ext h2) hs

theorem unif_obj (v : s.V) : s.unif.obj v = Ψ.obj v.1 := rfl

theorem unif_secondCountable (h : SecondCountableTopology Ψ.O) :
    SecondCountableTopology s.unif.O := inferInstanceAs (SecondCountableTopology s.V)

/-- `Ψ(v) ≅ Ψ(v')` if and only if `v` and `v'` are in one orbit of `G`. -/
theorem iso_iff (s' : G1ycSl Ψ) (v : s.V) (v' : s'.V) :
    C.toGroupoidStr.Isomorphic (s.unif.obj v) (s'.unif.obj v') ↔ ∃ g : Ψ.G, g • v.1 = v'.1 := by
  constructor
  · rintro ⟨φ, hs, ht⟩
    obtain ⟨g, hg, -⟩ := Ψ.exists_smul_eq_mor hs ht
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨Ψ.mor (g, v.1), Ψ.src_mor _, (Ψ.tgt_mor _).trans (congrArg Ψ.obj hg)⟩

end G1ycSl

/-- **Tangent-faithfulness passes to a slice.** -/
theorem g1ycSl_tf (s : G1ycSl Ψ) (h : ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
    (y : s.unif.P.SmoothLevel) : IsTangentFaithfulAt s.unif y := by
  intro g hg hT
  let v : s.V := s.unif.P.smoothVal y
  have hv : v.1 ∈ Ψ.P.smoothSet :=
    (MPolyfold.mem_smoothSet_restrictOpen_iff s.isOpen v).1 (s.unif.P.smoothVal_mem y)
  let y' : Ψ.P.SmoothLevel := ⟨v.1, hv⟩
  have hι := MPolyfold.isScSmoothMap_subtypeVal (P := Ψ.P) s.isOpen
  refine Subtype.ext (h y' g.1 (congrArg Subtype.val hg) fun w hw => ?_)
  have hwV : w ∈ Ψ.P.tangentPreimage s.V := by
    change Ψ.P.levelVal 1 (Ψ.P.tangentProj w) ∈ s.V
    rw [show Ψ.P.tangentProj w = Ψ.P.smoothIncl y' 1 from hw]
    exact v.2
  rw [← MPolyfold.range_tangentMap_subtypeVal s.isOpen] at hwV
  obtain ⟨α, rfl⟩ := hwV
  have hα : s.unif.tangentSmul g α = α := by
    refine hT α (MPolyfold.level_ext (Subtype.ext ?_))
    have e := MPolyfold.levelVal_tangentProj_tangentMap_subtypeVal (P := Ψ.P) s.isOpen α
    rw [show Ψ.P.tangentProj (MPolyfold.tangentMap hι α) = Ψ.P.smoothIncl y' 1 from hw] at e
    exact e.symm
  have e1 := congrFun (MPolyfold.tangentMap_comp (Ψ.smooth_smul g.1) hι) α
  have e2 := congrFun (MPolyfold.tangentMap_comp hι (s.smooth_smul g)) α
  change MPolyfold.tangentMap (Ψ.smooth_smul g.1) (MPolyfold.tangentMap hι α) = _
  refine e1.symm.trans (e2.trans ?_)
  exact congrArg (MPolyfold.tangentMap hι) hα

/-! ## 2. The transitions between slices -/

section Trans

variable {s s' s'' : G1ycSl Ψ}

theorem g1ycSl_exists (a : s.unif.Trans s'.unif) :
    ∃ g : Ψ.G, g • (a.src : s.V).1 = (a.tgt : s'.V).1 ∧ Ψ.mor (g, (a.src : s.V).1) = a.mor :=
  Ψ.exists_smul_eq_mor a.src_mor a.tgt_mor

/-- The group element of a transition. -/
def g1ycSlLam (a : s.unif.Trans s'.unif) : Ψ.G := (g1ycSl_exists a).choose

theorem g1ycSlLam_smul (a : s.unif.Trans s'.unif) :
    g1ycSlLam a • (a.src : s.V).1 = (a.tgt : s'.V).1 := (g1ycSl_exists a).choose_spec.1

theorem g1ycSlLam_mor (a : s.unif.Trans s'.unif) :
    Ψ.mor (g1ycSlLam a, (a.src : s.V).1) = a.mor := (g1ycSl_exists a).choose_spec.2

theorem g1ycSlLam_eq {a : s.unif.Trans s'.unif} {g : Ψ.G}
    (h : Ψ.mor (g, (a.src : s.V).1) = a.mor) : g1ycSlLam a = g :=
  Ψ.mor_eq_mor_iff.1 ((g1ycSlLam_mor a).trans h.symm)

theorem g1ycSlLam_comp (a : s'.unif.Trans s''.unif) (b : s.unif.Trans s'.unif)
    (h : a.src = b.tgt) :
    g1ycSlLam (TransitionSet.comp a b (TransitionSet.mor_composable_of_src_eq_tgt h)) =
      g1ycSlLam a * g1ycSlLam b := by
  refine g1ycSlLam_eq ?_
  have hc : (GroupoidStr.translation Ψ.G Ψ.O).src (g1ycSlLam a, (a.src : s'.V).1) =
      (GroupoidStr.translation Ψ.G Ψ.O).tgt (g1ycSlLam b, (b.src : s.V).1) :=
    (congrArg Subtype.val h).trans (g1ycSlLam_smul b).symm
  have e := Ψ.functor.mor_comp _ _ hc
  change Ψ.mor (g1ycSlLam a * g1ycSlLam b, (b.src : s.V).1) =
    C.toGroupoidStr.comp a.mor b.mor
  rw [← g1ycSlLam_mor a, ← g1ycSlLam_mor b]
  exact e

/-- The transition `v → g v`. -/
def g1ycSlTr (g : Ψ.G) (v : s.V) (v' : s'.V) (h : g • v.1 = v'.1) : s.unif.Trans s'.unif where
  src := v
  mor := Ψ.mor (g, v.1)
  tgt := v'
  src_mor := Ψ.src_mor _
  tgt_mor := (Ψ.tgt_mor _).trans (congrArg Ψ.obj h)

theorem g1ycSlLam_tr (g : Ψ.G) (v : s.V) (v' : s'.V) (h : g • v.1 = v'.1) :
    g1ycSlLam (g1ycSlTr g v v' h) = g := g1ycSlLam_eq rfl

end Trans

variable {κ : Type*} (s : κ → G1ycSl Ψ)

/-- **The invariant of a family of slices**: the group element, in the discrete group `G`. -/
def g1ycSlInv : G1ycInv (fun i => (s i).unif) (G1ycDisc Ψ.G) where
  lam _ _ a := g1ycSlLam a
  lam_comp _ _ _ a b h := g1ycSlLam_comp a b h
  hat_cont i g := by
    have e : (fun q => (g1ycSlLam ((s i).unif.hat (g, q)) : G1ycDisc Ψ.G)) =
        fun _ => (show (s i).H from g).1 := funext fun q => g1ycSlLam_eq rfl
    rw [e]
    exact continuous_const
  hat_sep i g q _ h := by
    have e : g1ycSlLam ((s i).unif.hat (g, q)) = (show (s i).H from g).1 := g1ycSlLam_eq rfl
    exact Subtype.ext (e.symm.trans h)

/-- **The local transition property for slices**: `τ = g` on `V_i ∩ g⁻¹ V_j`. -/
theorem g1ycSl_loc (i j : κ) : G1ycLoc (g1ycSlInv s) i j := by
  intro h
  let g : Ψ.G := g1ycSlLam h
  have d1 := MPolyfold.isScDiffeoOn_subtypeVal (P := Ψ.P) (s i).isOpen
  have d2 := MPolyfold.isScDiffeoOn_subtypeVal (P := Ψ.P) (s j).isOpen
  have dg : Ψ.P.IsScDiffeoOn Ψ.P (fun y => g • y) (fun y => g⁻¹ • y) univ univ :=
    ⟨Ψ.smooth_smul g, Ψ.smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun y _ => inv_smul_smul g y, fun y _ => smul_inv_smul g y⟩
  have d := (d1.comp_inter dg).comp_inter d2.symm
  have hmem : ∀ v : (s i).V, v ∈ (univ ∩ Subtype.val ⁻¹' univ) ∩
      ((fun y => g • y) ∘ Subtype.val) ⁻¹' (s j).V ↔ g • v.1 ∈ (s j).V := fun v =>
    ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, mem_univ _⟩, h⟩⟩
  refine ⟨_, _, _, fun _ => g, d.isScSmoothOn.isOpen, (hmem h.src).2 ?_,
    d.image_eq.symm ▸ d, continuousOn_const, fun v hv => ?_⟩
  · rw [show g • (h.src : (s i).V).1 = (h.tgt : (s j).V).1 from g1ycSlLam_smul h]
    exact (h.tgt : (s j).V).2
  · have hv' := (hmem v).1 hv
    refine ⟨g1ycSlTr g v ⟨g • v.1, hv'⟩ rfl, rfl, ?_, g1ycSlLam_tr _ _ _ _⟩
    exact (MPolyfold.openRetraction_of_mem hv').symm

/-- **The closure condition for slices.** -/
theorem g1ycSl_closed : G1ycClosed fun i => (s i).unif := by
  have := Ψ.continuousConstSMul
  intro i o
  change (s i).V at o
  obtain ⟨N, hN, hNc, hNV⟩ := exists_mem_nhds_isClosed_subset ((s i).isOpen.mem_nhds o.2)
  obtain ⟨N', hN', hNo, hoN⟩ := mem_nhds_iff.1 hN
  refine ⟨Subtype.val ⁻¹' N', hNo.preimage continuous_subtype_val, hoN,
    fun j x p p₀ hx hiso hp => ?_⟩
  change ℕ → (s i).V at x
  change ℕ → (s j).V at p
  change (s j).V at p₀
  choose g hg using fun k => ((s i).iso_iff (s j) (x k) (p k)).1 (hiso k)
  obtain ⟨γ, hγ⟩ : ∃ γ : Ψ.G, ∃ᶠ k in atTop, g k = γ := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := (eventually_all.2 hno).exists
    exact hk (g k) rfl
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hγ
  have hlim : Tendsto (fun k => γ⁻¹ • (p (φ k)).1) atTop (𝓝 (γ⁻¹ • p₀.1)) :=
    (((continuous_subtype_val.tendsto p₀).comp hp).comp hφ.tendsto_atTop).const_smul γ⁻¹
  have hmem : γ⁻¹ • p₀.1 ∈ N := hNc.mem_of_tendsto hlim (Eventually.of_forall fun k => by
    rw [← hg (φ k), hP k, inv_smul_smul]
    exact hN' (hx _))
  exact ⟨(⟨γ⁻¹ • p₀.1, hNV hmem⟩ : (s i).V),
    ((s i).iso_iff (s j) _ p₀).2 ⟨γ, smul_inv_smul γ p₀.1⟩⟩

end Slice

/-! ## 3. The conditions for slices -/

/-- The covering condition for slices which meet all orbits. -/
theorem g1ycSl_cov {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} {κ : Type*}
    (s : κ → G1ycSl Ψ) (hΨ : ∀ α, ∃ q, C.toGroupoidStr.Isomorphic α (Ψ.obj q))
    (hs : ∀ q : Ψ.O, ∃ i, ∃ g : Ψ.G, g • q ∈ (s i).V) : G1ycCov fun i => (s i).unif := fun α => by
  obtain ⟨q, hq⟩ := hΨ α
  obtain ⟨i, g, hg⟩ := hs q
  exact ⟨i, (⟨g • q, hg⟩ : (s i).V), g1yc_iso_trans hq ⟨Ψ.mor (g, q), Ψ.src_mor _, Ψ.tgt_mor _⟩⟩

/-- **The conditions of `G1ycData` for a finite family of slices** of a tangent-faithful `Ψ` with
second countable `O`, if `Ψ` meets all isomorphism classes and the slices meet all orbits. -/
theorem g1ycSl_data {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {κ : Type*} [Finite κ]
    (s : κ → G1ycSl Ψ) (hΨ : ∀ α, ∃ q, C.toGroupoidStr.Isomorphic α (Ψ.obj q))
    (hs : ∀ q : Ψ.O, ∃ i, ∃ g : Ψ.G, g • q ∈ (s i).V) (hsc : SecondCountableTopology Ψ.O)
    (htf : ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y) :
    G1ycData (fun i => (s i).unif) (g1ycSlInv s) where
  cov := g1ycSl_cov s hΨ hs
  loc i j _ := .inl (g1ycSl_loc s i j)
  closed := g1ycSl_closed s
  pf := g1ycPF_of_finite
  sc i := (s i).unif_secondCountable hsc
  tf i := g1ycSl_tf (s i) htf

/-! ## 4. Tubes over an invariant map, and slices at a point -/

section Tube

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} {M : Type*} [TopologicalSpace M]
  {sh : Ψ.O → M} (hsh : Continuous sh) (hinv : ∀ (g : Ψ.G) q, sh (g • q) = sh q)

/-- **The slice** `sh⁻¹(D)`, with the whole group. -/
def G1ycSl.tube (D : Set M) (hD : IsOpen D) (hne : ∃ q, sh q ∈ D) : G1ycSl Ψ where
  H := ⊤
  V := sh ⁻¹' D
  isOpen := hD.preimage hsh
  nonempty := let ⟨q, h⟩ := hne; ⟨⟨q, h⟩⟩
  smul_mem g _ v hv := by
    change sh (g • v) ∈ D
    rw [hinv]
    exact hv
  mem_of _ _ _ _ := Subgroup.mem_top _

variable {κ : Type*} (D : κ → Set M) (hD : ∀ i, IsOpen (D i)) (hne : ∀ i, ∃ q, sh q ∈ D i)

/-- **The shapes of a family of tubes**: `B_i = D_i`, and `R_ij(b, c)` is `b = c` in `M`. -/
def g1ycTubeShape :
    G1ycShape fun i => (G1ycSl.tube hsh hinv (D i) (hD i) (hne i)).unif where
  B i := D i
  sh _ q := ⟨sh (Subtype.val q), Subtype.property q⟩
  sh_cont _ := (hsh.comp continuous_subtype_val).subtype_mk _
  R _ _ b c := b.1 = c.1
  R_of_iso i j q q' h := by
    obtain ⟨g, hg⟩ := (G1ycSl.iso_iff _ _ q q').1 h
    change sh (Subtype.val q) = sh (Subtype.val q')
    rw [← hg, hinv]
  exists_over i j b q' h := by
    have h' : b.1 = sh (Subtype.val q') := h
    refine ⟨⟨Subtype.val q', ?_⟩, Subtype.ext h'.symm, (G1ycSl.iso_iff _ _ _ q').2 ⟨1, one_smul _ _⟩⟩
    change sh (Subtype.val q') ∈ D i
    rw [← h']
    exact b.2

theorem g1ycTubeShape_isClosed [T2Space M] (i j : κ) :
    IsClosed {p : (g1ycTubeShape hsh hinv D hD hne).B i × (g1ycTubeShape hsh hinv D hD hne).B j |
      (g1ycTubeShape hsh hinv D hD hne).R i j p.1 p.2} :=
  isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)

theorem g1ycTubeShape_locallyCompact [LocallyCompactSpace M] (i : κ) :
    WeaklyLocallyCompactSpace ((g1ycTubeShape hsh hinv D hD hne).B i) := by
  have : LocallyCompactSpace (D i) := (hD i).locallyCompactSpace
  exact inferInstanceAs (WeaklyLocallyCompactSpace (D i))

end Tube

/-- **Every point lies in a slice whose group is its stabilizer.** -/
theorem g1yc_exists_slice {C : GroupoidalCategory.{u}} (Ψ : C.Uniformizer) (q : Ψ.O) :
    ∃ s : G1ycSl Ψ, q ∈ s.V ∧ s.H = MulAction.stabilizer Ψ.G q := by
  have := Ψ.continuousConstSMul
  let H := MulAction.stabilizer Ψ.G q
  have h1 : ∀ g : Ψ.G, ∃ W : Set Ψ.O, IsOpen W ∧ q ∈ W ∧ (g ∉ H → ∀ v ∈ W, g • v ∉ W) := by
    intro g
    by_cases hg : g ∈ H
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd hg h⟩
    · obtain ⟨A, B, hA, hB, hqA, hgB, hAB⟩ := t2_separation (show g • q ≠ q from hg)
      refine ⟨B ∩ (fun v => g • v) ⁻¹' A, hB.inter (hA.preimage (continuous_const_smul g)),
        ⟨hgB, hqA⟩, fun _ v hv hgv => ?_⟩
      exact disjoint_left.1 hAB hv.2 hgv.1
  choose W hWo hqW hW using h1
  let W₀ : Set Ψ.O := ⋂ g, W g
  have hW₀ : IsOpen W₀ := isOpen_iInter_of_finite hWo
  let V : Set Ψ.O := ⋂ h : H, (fun v => h.1 • v) ⁻¹' W₀
  have hV : IsOpen V := isOpen_iInter_of_finite fun h => hW₀.preimage (continuous_const_smul h.1)
  have hqV : q ∈ V := mem_iInter.2 fun h => by
    change h.1 • q ∈ W₀
    rw [show h.1 • q = q from h.2]
    exact mem_iInter.2 hqW
  have hVW : V ⊆ W₀ := fun v hv => by
    have := mem_iInter.1 hv 1
    simpa using this
  refine ⟨⟨H, V, hV, ⟨⟨q, hqV⟩⟩, fun h hh v hv => mem_iInter.2 fun k => ?_,
    fun g v hv hgv => ?_⟩, hqV, rfl⟩
  · change k.1 • h • v ∈ W₀
    rw [← mul_smul]
    exact mem_iInter.1 hv (k * ⟨h, hh⟩)
  · by_contra hg
    exact hW g hg v (mem_iInter.1 (hVW hv) g) (mem_iInter.1 (hVW hgv) g)

/-! ## 5. The witness at the self-node -/

section Witness

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Family

variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoLF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ

/-- The gluing parameter `a` of `(a, v) ∈ O`. -/
def g1ycW_sh (x : (PSI).O) : ℂ := x.down.1.1

theorem g1ycW_sh_cont : Continuous (g1ycW_sh om S j hD hS hF hδ0 hδ hβ) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

theorem g1ycW_sh_smul (g : (PSI).G) (x : (PSI).O) :
    g1ycW_sh om S j hD hS hF hδ0 hδ hβ (g • x) = g1ycW_sh om S j hD hS hF hδ0 hδ hβ x := rfl

theorem g1ycW_sh_lt (x : (PSI).O) :
    ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ x‖ < gwIsoKP_a1 A hF := x.down.2.1

/-- The point `(a, 0)` of `O`. -/
def g1ycW_pt (a : ℂ) (ha : ‖a‖ < gwIsoKP_a1 A hF) : (PSI).O :=
  ULift.up ⟨(a, 0), by
    change ‖a‖ < gwIsoKP_a1 A hF ∧ gwIsoLS_proj S j hβ hF hD a 0 = 0
    exact ⟨ha, map_zero _⟩⟩

theorem g1ycW_exists (r : ℝ) (h : 0 ≤ r) (hr : r < gwIsoKP_a1 A hF) :
    ∃ x : (PSI).O, ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ x‖ = r := by
  have e : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg h]
  exact ⟨g1ycW_pt om S j hD hS hF hδ0 hδ hβ r (e.symm ▸ hr), e⟩

/-- The sets `{|a| < 2 a₁/3}` and `{|a| > a₁/3}`. -/
def g1ycW_D (b : Bool) : Set ℂ :=
  match b with
  | false => {a | ‖a‖ < 2 * (gwIsoKP_a1 A hF / 3)}
  | true => {a | gwIsoKP_a1 A hF / 3 < ‖a‖}

theorem g1ycW_D_open (b : Bool) : IsOpen (g1ycW_D hF b) := by
  cases b
  · exact isOpen_lt continuous_norm continuous_const
  · exact isOpen_lt continuous_const continuous_norm

theorem g1ycW_D_ne (b : Bool) : ∃ x, g1ycW_sh om S j hD hS hF hδ0 hδ hβ x ∈ g1ycW_D hF b := by
  have h1 := gwIsoKP_a1_pos hF
  obtain ⟨x, hx⟩ := g1ycW_exists om S j hD hS hF hδ0 hδ hβ (gwIsoKP_a1 A hF / 2) (by linarith)
    (by linarith)
  refine ⟨x, ?_⟩
  cases b
  · change ‖_‖ < _
    rw [hx]
    linarith
  · change _ < ‖_‖
    rw [hx]
    linarith

/-- **The two slices** `{|a| < 2 a₁/3}` and `{|a| > a₁/3}` of `Ψ`, with group `ℤ/2`. -/
def g1ycW_sl (b : Bool) : G1ycSl (PSI) :=
  .tube (g1ycW_sh_cont om S j hD hS hF hδ0 hδ hβ) (g1ycW_sh_smul om S j hD hS hF hδ0 hδ hβ)
    (g1ycW_D hF b) (g1ycW_D_open hF b) (g1ycW_D_ne om S j hD hS hF hδ0 hδ hβ b)

/-- **The three slices**: the two tubes, and a slice at a point `q` with the stabilizer of `q` as
its group. -/
def g1ycW_sl3 (q : (PSI).O) : Option Bool → G1ycSl (PSI)
  | some b => g1ycW_sl om S j hD hS hF hδ0 hδ hβ b
  | none => (g1yc_exists_slice (PSI) q).choose

theorem g1ycW_cover (x : (PSI).O) : ∃ b, x ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ b).V := by
  have h1 := gwIsoKP_a1_pos hF
  rcases lt_or_ge ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ x‖ (2 * (gwIsoKP_a1 A hF / 3)) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, lt_of_lt_of_le (by linarith) h⟩

theorem g1ycW_all (α : (CC).Obj) : ∃ q, (CC).toGroupoidStr.Isomorphic α ((PSI).obj q) := by
  obtain ⟨q, rfl⟩ := gwIsoLF_unif_surjective om S j hD hS hF hδ0 hδ hβ α
  exact ⟨q, (CC).π_eq_π_iff.1 rfl⟩

theorem g1ycW_card : Nat.card (PSI).G = 2 := by
  change Nat.card (ULift.{1} (Multiplicative (ZMod 2))) = 2
  rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem g1ycW_card_sl (b : Bool) :
    Nat.card (g1ycW_sl om S j hD hS hF hδ0 hδ hβ b).unif.G = 2 := by
  change Nat.card (⊤ : Subgroup (PSI).G) = 2
  rw [Subgroup.card_top, g1ycW_card]

/-- The two slices overlap, and neither contains the other. -/
theorem g1ycW_two :
    (∃ q q', (CC).toGroupoidStr.Isomorphic ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.obj q)
      ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).unif.obj q')) ∧
    (∃ q, ∀ q', ¬ (CC).toGroupoidStr.Isomorphic
      ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.obj q)
      ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).unif.obj q')) ∧
    ∃ q', ∀ q, ¬ (CC).toGroupoidStr.Isomorphic
      ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.obj q)
      ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).unif.obj q') := by
  have h1 := gwIsoKP_a1_pos hF
  have key : ∀ (q : (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).V)
      (q' : (g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).V),
      (CC).toGroupoidStr.Isomorphic ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.obj q)
        ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).unif.obj q') →
      ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ q.1‖ = ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ q'.1‖ := by
    intro q q' h
    obtain ⟨g, hg⟩ := (G1ycSl.iso_iff _ _ q q').1 h
    rw [← hg, g1ycW_sh_smul]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := g1ycW_exists om S j hD hS hF hδ0 hδ hβ (gwIsoKP_a1 A hF / 2) (by linarith)
      (by linarith)
    have hf : x ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).V := by
      change ‖_‖ < _
      rw [hx]
      linarith
    have ht : x ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).V := by
      change _ < ‖_‖
      rw [hx]
      linarith
    exact ⟨⟨x, hf⟩, ⟨x, ht⟩, (G1ycSl.iso_iff _ _ _ _).2 ⟨1, one_smul _ _⟩⟩
  · obtain ⟨x, hx⟩ := g1ycW_exists om S j hD hS hF hδ0 hδ hβ 0 le_rfl h1
    have hf : x ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).V := by
      change ‖_‖ < _
      rw [hx]
      linarith
    refine ⟨⟨x, hf⟩, fun q' h => ?_⟩
    have e := key _ q' h
    have h2 : gwIsoKP_a1 A hF / 3 < ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ (Subtype.val q')‖ :=
      Subtype.property q'
    rw [← e, hx] at h2
    linarith
  · obtain ⟨x, hx⟩ := g1ycW_exists om S j hD hS hF hδ0 hδ hβ (3 * (gwIsoKP_a1 A hF / 4))
      (by linarith) (by linarith)
    have ht : x ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ true).V := by
      change _ < ‖_‖
      rw [hx]
      linarith
    refine ⟨⟨x, ht⟩, fun q h => ?_⟩
    have e := key q _ h
    have h2 : ‖g1ycW_sh om S j hD hS hF hδ0 hδ hβ (Subtype.val q)‖ < 2 * (gwIsoKP_a1 A hF / 3) :=
      Subtype.property q
    rw [e, hx] at h2
    linarith

/-- The object `Ψ(0, 0)` of the first slice has an automorphism group of order `2`. -/
theorem g1ycW_isotropy : ∃ q, Nat.card ((CC).toGroupoidStr.Isotropy
    ((g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.obj q)) = 2 := by
  have h1 := gwIsoKP_a1_pos hF
  have hf : gwIsoLF_zero S j hD hF hδ0 hβ ∈ (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).V := by
    change ‖(0 : ℂ)‖ < 2 * (gwIsoKP_a1 A hF / 3)
    rw [norm_zero]
    linarith
  let z : (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.O := ⟨_, hf⟩
  refine ⟨z, ?_⟩
  have e : MulAction.stabilizer (g1ycW_sl om S j hD hS hF hδ0 hδ hβ false).unif.G z = ⊤ :=
    eq_top_iff.2 fun g _ => Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext rfl (map_zero _))))
  rw [← Nat.card_congr (g1ycStabEquiv _ z).toEquiv, e, Subgroup.card_top, g1ycW_card_sl]

/-- **The conditions of `G1ycData` for the three slices.** -/
theorem g1ycW_data [Nontrivial E] (q : (PSI).O) :
    G1ycData (fun i => (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q i).unif)
      (g1ycSlInv (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q)) :=
  g1ycSl_data _ (g1ycW_all om S j hD hS hF hδ0 hδ hβ)
    (fun x => let ⟨b, h⟩ := g1ycW_cover om S j hD hS hF hδ0 hδ hβ x
      ⟨some b, 1, (one_smul (PSI).G x).symm ▸ h⟩)
    (gwIsoLRed_core_secondCountable om S j hD hS hF hδ0 hδ hβ)
    (gwIsoLF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ)

end Family

/-- **Shapes for two uniformizers with group `ℤ/2`**: at the self-node, for every `E ≠ 0`, there
are two uniformizers with an invariant and with shapes in open subsets of `ℂ` (the gluing
parameter) satisfying all conditions of `G1ycData.of_shape`; they overlap, and neither contains
the other. -/
theorem g1yc_shape_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (C : GroupoidalCategory.{1}) (Φ : Bool → C.Uniformizer) (G : Type 1) (_ : Group G)
      (I : G1ycInv Φ (G1ycDisc G)) (S : G1ycShape.{1, 0, 0} Φ),
      (∀ i, WeaklyLocallyCompactSpace (S.B i)) ∧
      (∀ i j, IsClosed {p : S.B i × S.B j | S.R i j p.1 p.2}) ∧ G1ycCov Φ ∧
      (∀ i j, i ≠ j → G1ycLoc I i j ∨ G1ycLoc I j i) ∧
      (∀ i, SecondCountableTopology (Φ i).O) ∧
      (∀ i (y : (Φ i).P.SmoothLevel), IsTangentFaithfulAt (Φ i) y) ∧
      (∀ i, Nat.card (Φ i).G = 2) ∧
      (∃ q q', C.toGroupoidStr.Isomorphic ((Φ false).obj q) ((Φ true).obj q')) ∧
      (∃ q, ∀ q', ¬ C.toGroupoidStr.Isomorphic ((Φ false).obj q) ((Φ true).obj q')) ∧
      ∃ q', ∀ q, ¬ C.toGroupoidStr.Isomorphic ((Φ false).obj q) ((Φ true).obj q') := by
  obtain ⟨A, S, j, hD, hS, hF, -⟩ := gwIsoLF_witness om hβ
  have hδ0 := nodeWeights_spec.1
  have hδ := nodeWeights_spec.2.2 0
  exact ⟨_, fun b => (g1ycW_sl om S j hD hS hF hδ0 hδ hβ b).unif, _, inferInstance,
    g1ycSlInv (g1ycW_sl om S j hD hS hF hδ0 hδ hβ),
    g1ycTubeShape _ (g1ycW_sh_smul om S j hD hS hF hδ0 hδ hβ) (g1ycW_D hF) (g1ycW_D_open hF) _,
    g1ycTubeShape_locallyCompact _ _ _ _ _, g1ycTubeShape_isClosed _ _ _ _ _,
    g1ycSl_cov _ (g1ycW_all om S j hD hS hF hδ0 hδ hβ)
      (fun x => let ⟨b, h⟩ := g1ycW_cover om S j hD hS hF hδ0 hδ hβ x
        ⟨b, 1, (one_smul (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ).G x).symm ▸ h⟩),
    fun i j _ => .inl (g1ycSl_loc _ i j),
    fun i => (g1ycW_sl om S j hD hS hF hδ0 hδ hβ i).unif_secondCountable
      (gwIsoLRed_core_secondCountable om S j hD hS hF hδ0 hδ hβ),
    fun i => g1ycSl_tf _ (gwIsoLF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ),
    g1ycW_card_sl om S j hD hS hF hδ0 hδ hβ, g1ycW_two om S j hD hS hF hδ0 hδ hβ⟩

/-- **The conditions of `G1ycData` hold for three uniformizers with groups `ℤ/2`, `ℤ/2`, `1`** at
the self-node, for every `E ≠ 0`: the first two overlap and neither contains the other, and an
object of the first has an automorphism group of order `2`. -/
theorem g1yc_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (C : GroupoidalCategory.{1}) (Φ : Option Bool → C.Uniformizer) (G : Type 1) (_ : Group G)
      (I : G1ycInv Φ (G1ycDisc G)), G1ycData Φ I ∧
      (∀ b, Nat.card (Φ (some b)).G = 2) ∧ Nat.card (Φ none).G = 1 ∧
      (∃ q q', C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q) ((Φ (some true)).obj q')) ∧
      (∃ q, ∀ q', ¬ C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q)
        ((Φ (some true)).obj q')) ∧
      (∃ q', ∀ q, ¬ C.toGroupoidStr.Isomorphic ((Φ (some false)).obj q)
        ((Φ (some true)).obj q')) ∧
      ∃ q, Nat.card (C.toGroupoidStr.Isotropy ((Φ (some false)).obj q)) = 2 := by
  obtain ⟨A, S, j, hD, hS, hF, -, hc, ⟨g, q, hg, hq, -⟩, -, -⟩ := gwIsoLF_witness om hβ
  have hδ0 := nodeWeights_spec.1
  have hδ := nodeWeights_spec.2.2 0
  obtain ⟨h1, h2, h3⟩ := g1ycW_two om S j hD hS hF hδ0 hδ hβ
  refine ⟨_, fun i => (g1ycW_sl3 om S j hD hS hF hδ0 hδ hβ q i).unif, _, inferInstance, _,
    g1ycW_data om S j hD hS hF hδ0 hδ hβ q, g1ycW_card_sl om S j hD hS hF hδ0 hδ hβ, ?_,
    h1, h2, h3, ?_⟩
  · have e := (g1yc_exists_slice (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ) q).choose_spec.2
    change Nat.card (g1yc_exists_slice (gwIsoLF_unif om S j hD hS hF hδ0 hδ hβ) q).choose.H = 1
    rw [e, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    intro k hk
    rcases gwIsoTS_G_cases k with rfl | rfl
    · rfl
    · rcases gwIsoTS_G_cases g with rfl | rfl
      · exact absurd rfl hg
      · exact absurd hk hq
  · exact g1ycW_isotropy om S j hD hS hF hδ0 hδ hβ

end Witness

end GWMemoir
