import GWMemoir.SaCoreShrink

/-!
# Theorem 3.13 for two good families with different small disk structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 70–74), Theorem 3.22, read against the 2021 book, Properties
(19.3); at the constant map `u ≡ q` from two spheres joined at a node, `Q = E`.

The uniformizer construction `saCU h` on `saUCat` has two good uniformizing families: `saUUnif`
on the full set `O` (the core of `saSplicing`, small disk structure `D`) and `saShUnif` on the
full set `O'` of the shrunken disks `D.shrink h` (`GWMemoir.SaCoreShrink`).

* `saCMk`: the morphism `Ψ(q) → Ψ'(q')` (a unit) when `Ψ'(q') = Ψ(q)`; `saC_germ_of_diffeo`:
  an sc-diffeomorphism `f` of open sets with `Ψ'(f(q)) = Ψ(q)` gives a core-smooth transition
  germ through every morphism with source in its domain.
* **`saCU_theorem_3_13_shrink`**: Theorem 3.13 for `saCU h` and core-smoothness `saCCS`; the
  germ from `saUUnif` to `saShUnif` is the change of parameters `(a, v) ↦ (α_h(a), v)` on
  `{|a| < saCε h}`, the one from `saShUnif` to `saUUnif` is `(a', v) ↦ (A_h(a'), v)` on `O'`.
* **`saCU_germ_eq`**: every transition germ from `saUUnif` to `saShUnif` is the change of
  parameters on its domain; for `h > 0` it moves every `a ≠ 0` (`saFwd_ne`).
* `saCU_pointFinite`, `saCU_hasClassUniformizers`, the transition data `saCUT`,
  **`saCU_theorem_3_22`** (every transition data).
* **`saCU_theorem_3_13_shrink_uncond`**: the witness, for every `ω`, `J`, `q` and `h > 0`,
  with a point of `O` where the transition moves the parameter.

## Readings

* The name carries the suffix `_shrink`: the second family is the one of the shrunken disks,
  with its objects represented on `S_{A_h(a')}` (see `GWMemoir.SaCoreShrink`), and the families
  are the two of the uniformizer construction; the memoir's Theorem 3.13 is stated for all good
  uniformizing families.
* Core-smoothness reads the domain isomorphisms on the core `S \ (D_x ∪ D_y)`; in the
  representatives used here they are the identity there, as `φ_a` of Lemma 3.14 is the
  identity on the core of `D` (`lem314_θ_core`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Germs from sc-diffeomorphisms -/

section Germ

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The morphism `Ψ(q) → Ψ'(q')`, the unit of `Ψ(q)`, when `Ψ'(q') = Ψ(q)`. -/
def saCMk {Ψ Ψ' : (CC).Uniformizer} (x : Ψ.O) (y : Ψ'.O) (e : Ψ'.obj y = Ψ.obj x) :
    Ψ.Trans Ψ' :=
  ⟨x, (CC).toGroupoidStr.unit (Ψ.obj x), y, (CC).toGroupoidStr.src_unit _,
    ((CC).toGroupoidStr.tgt_unit _).trans e.symm⟩

/-- The target of a morphism `Ψ(q) → Ψ'(q')` has the same object. -/
theorem saC_obj_tgt {Ψ Ψ' : (CC).Uniformizer} (e : Ψ.Trans Ψ') : Ψ'.obj e.tgt = Ψ.obj e.src :=
  e.tgt_mor.symm.trans ((saUCat_src_eq_tgt h1 e.mor).symm.trans e.src_mor)

/-- **A core-smooth transition germ from an sc-diffeomorphism**: if `f : V → f(V)` is an
sc-diffeomorphism of open sets with `Ψ'(f(q)) = Ψ(q)` on `V`, every morphism with source in
`V` extends to the germ `q ↦ (q, 1, f(q))` on `V`. -/
theorem saC_germ_of_diffeo (U : (CC).UniformizerConstruction) {Ψ Ψ' : U.Unif}
    (e : Ψ.1.Trans Ψ'.1) {V : Set Ψ.1.O} (hV : IsOpen V) (hs : e.src ∈ V)
    {f : Ψ.1.O → Ψ'.1.O} {g : Ψ'.1.O → Ψ.1.O} (hobj : ∀ x ∈ V, Ψ'.1.obj (f x) = Ψ.1.obj x)
    (hd : Ψ.1.P.IsScDiffeoOn Ψ'.1.P f g V (f '' V)) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm U (saCCS U) Ψ Ψ' e V Φ := by
  classical
  let Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1 := fun x =>
    if hx : x ∈ V then saCMk x (f x) (hobj x hx) else e
  have hsrc : ∀ x ∈ V, (Φ x).src = x := fun x hx => by
    simp only [Φ, dif_pos hx]; rfl
  have htgt : EqOn (fun x => (Φ x).tgt) f V := fun x hx => by
    simp only [Φ, dif_pos hx]; rfl
  have himg : (fun x => (Φ x).tgt) '' V = f '' V := image_congr htgt
  refine ⟨V, Φ, hV, hs, saC_trans_eq_of_src (hsrc _ hs), hsrc, ⟨g, ?_⟩, saCCS_iff.2 hV⟩
  rw [himg]
  exact ⟨hd.isScSmoothOn.congr fun x hx => (htgt hx).symm, hd.isScSmoothOn_inv,
    fun x hx => by
      have := hd.mapsTo hx
      rwa [← show (Φ x).tgt = f x from htgt hx] at this, hd.mapsTo_inv,
    fun x hx => by simp only [htgt hx]; exact hd.left_inv x hx,
    fun y hy => by simp only [htgt (hd.mapsTo_inv hy)]; exact hd.right_inv y hy⟩

end Germ

/-! ## 2. The uniformizer construction with the two families -/

section Two

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => saShUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh
local notation "FD" => saFwdDom J hsm G δ h0 hmono hA hδ hδ0 hG hβ h

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** (2021 Definition 19.1.3):
`F(α) = {saUUnif} ∪ {saShUnif | α in its image}`. -/
def saCU : (CC).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saUObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => saCU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh

theorem saCU_cases {Ψ : (CC).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saUUnif` of the construction. -/
def saCU0 : (UU).Unif :=
  ⟨Ψ₀, saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saShUnif` of the shrunken disks in the construction. -/
def saCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (saShCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saUUnif`. -/
theorem saCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

/-- The germ from `saUUnif` to `saShUnif`. -/
theorem saCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saC_obj_tgt e
  have hsrc : e.src = saBwd hh e.tgt :=
    ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine saC_germ_of_diffeo (UU) e isOpen_saFwdDom (hsrc ▸ saBwd_mem e.tgt)
    (f := saFwd hh) (g := saBwd hh) (fun x hx => ?_) ?_
  · change saUObjC h1 (saBwd hh (saFwd hh x)).down = saUObjC h1 x.down
    rw [saBwd_saFwd hx]
  · change (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saShPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) (saFwd hh) (saBwd hh) FD (saFwd hh '' FD)
    rw [saFwd_image]
    exact saFwd_isScDiffeoOn

/-- The germ from `saShUnif` to `saUUnif`. -/
theorem saCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := saBwd hh) (g := saFwd hh)
    (fun x _ => rfl) ?_
  change (saShPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).IsScDiffeoOn
    (saUPoly J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saBwd hh) (saFwd hh) univ (saBwd hh '' univ)
  rw [saBwd_image]
  exact saFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem saCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saCCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and `D.shrink h`**
(p. 70): every morphism `h ∈ M(Ψ, Ψ')` between the families `saUUnif` (on the full set `O`)
and `saShUnif` (on the full set `O'` of the shrunken disks) extends to a core-smooth
transition germ, unique near `s(h)`; from `O` to `O'` it is `(a, v) ↦ (α_h(a), v)`. -/
theorem saCU_theorem_3_13_shrink : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saC_germ_unique _ Ψ Ψ' e⟩
  rcases saCU_cases hh Ψ.2 with e0 | e0 <;> rcases saCU_cases hh Ψ'.2 with e1 | e1
  · exact saCU_germ_self hh Ψ Ψ' (e0.trans e1.symm) e
  · exact saCU_germ01 hh Ψ Ψ' e0 e1 e
  · exact saCU_germ10 hh Ψ Ψ' e0 e1 e
  · exact saCU_germ_self hh Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saUUnif` to `saShUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), v)` on its domain, and its domain lies in `{|a| < saCε h}`. -/
theorem saCU_germ_eq {e : (saCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).1.Trans
      (saCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).1} {V : Set (ULift.{1} _)} {Φ}
    (hΦ : TransGerm (UU) (saCCS (UU)) (saCU0 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
      (saCU1 om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = saFwd hh x := by
  have key : ∀ x ∈ V, x = saBwd hh (Φ x).tgt := fun x hx => by
    have ht := saC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saUObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ saBwd_mem _, fun x hx => ?_⟩
  exact (saFwd_saBwd _).symm.trans (congrArg (saFwd hh) (key x hx).symm)

theorem saCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases saCU_cases hh Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev saCUT : (UU).TransitionData :=
  gwTransitionData (saCU_theorem_3_13_shrink hh) (saC_csClosed _) (saCU_pointFinite hh)

theorem saCU_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ
        h1 hh)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saU_surjective_π

/-- **Memoir Theorem 3.22 for the two families** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem saCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)).2
    (((basicOf (UU) T).proposition_19_4_7
      (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)).1
        (saCU_metrizable hh T)).1

end Two

/-! ## 3. Witness -/

/-- **Witness**: for every `ω`, `J`, `q` and `h > 0`, with the weights `δ_m = π - 1/(m+2)` and
the standard cut-off, there are an atlas with the standard neck charts and all shifts
`s₀ⱼ = 1` and gluing data such that, for the two families of the disk structures `D` and
`D.shrink h`, Theorem 3.13 holds for `saCCS` with the closure properties and
point-finiteness, Theorem 3.22 holds for every transition data, every germ from `saUUnif` to
`saShUnif` is the change of parameters, and there is a point of `O` in its domain whose
parameter it moves. -/
theorem saCU_theorem_3_13_shrink_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {h : ℝ} (hh0 : 0 < h) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saCCS _) ∧
      CSClosed (saCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saCCS _) ∧
      PointFinite (saCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le) ∧
      (∀ T, Theorem_3_22 (saCU om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) T) ∧
      ∃ x ∈ saFwdDom J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h,
        (saFwd hh0.le x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  refine ⟨A, hsm, G, hA, hG, hs, saCU_theorem_3_13_shrink hh0.le, saC_csClosed _,
    saCU_pointFinite hh0.le, fun T => saCU_theorem_3_22 hh0.le T, ?_⟩
  set ε := saCε hG h with hε
  have hε0 : 0 < ε := saCε_pos hG hh0.le
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  let x : ULift.{1} (saUCore J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), hn.trans_le (saCε_le_a1 hG), map_zero _⟩
  exact ⟨x, hn, saFwd_ne hh0 hn hne⟩

end GWMemoir
