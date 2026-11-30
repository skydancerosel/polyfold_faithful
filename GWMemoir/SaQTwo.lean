import GWMemoir.SaQShrink

/-!
# Theorem 3.13 for the two families of disk structures on `O_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2 (Theorem 3.13 and
its proof, Lemmas 3.14–3.17, pp. 70–74), Theorems 3.22, 1.6 and 1.10, read against the 2021
book, Properties (19.3), Definition 19.4.1 and Theorems 19.2.2, 19.5.3; at the constant map
`u ≡ q` from two spheres joined at a node into a finite-dimensional manifold `Q` with a
symplectic form `ω`, read in the chart at `q`.

The uniformizer construction `saQCU h` on `saQCat` has two good uniformizing families:
`saQUnif` on `O_q` (small disk structure `D`, `GWMemoir.SaQFam`) and `saQShUnif` on `O'_q`
(the shrunken disks `D.shrink h`, `GWMemoir.SaQShrink`).  It is the construction `saCU h` of
`GWMemoir.SaCoreTwo` for `Q = E`, on the points whose sections stay in the chart at `q`.

* `saQCMk`, `saQC_obj_tgt`, `saQC_germ_of_diffeo`: an sc-diffeomorphism `f` of open sets with
  `Ψ'(f(q)) = Ψ(q)` gives a core-smooth transition germ through every morphism with source in
  its domain.
* **`saQCU_theorem_3_13_shrink`**: Theorem 3.13 for `saQCU h` and core-smoothness `saQCS`; the
  germ from `saQUnif` to `saQShUnif` is `(a, v) ↦ (α_h(a), v)` on `{|a| < saCε h}`, the one
  back is `(a', v) ↦ (A_h(a'), v)` on `O'_q`.
* **`saQCU_germ_eq`**: every transition germ from `saQUnif` to `saQShUnif` is the change of
  parameters on its domain.
* `saQCU_pointFinite`, `saQCU_hasClassUniformizers`, the transition data `saQCUT`,
  **`saQCU_theorem_3_22`**, **`saQCU_theorem_1_6_sc_shrink`** (every transition data).
* **`memoir_polyfold_structure_saQCU_shrink`** and **`memoir_theorem_1_10_saQCU_shrink`**.
* **`memoir_polyfold_structure_saQCU_shrink_uncond`**: the witness, for every `ω` on `Q`, `J`,
  `q` and `h > 0`, with a point of `O_q` where the transition moves the parameter.

## Readings

* The suffix `_shrink` follows `saCU_theorem_3_13_shrink`: the second family is the one of the
  shrunken disks, with its objects represented on `S_{A_h(a')}`, and the families are the two
  of the uniformizer construction.
* The change of parameters keeps the section `v`, so `O_q` and `O'_q` are cut out of `O` and
  `O'` by the same condition `‖v‖ < r_q / (K + 1)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck Trans257

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Germs from sc-diffeomorphisms -/

section Germ

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The morphism `Ψ(q) → Ψ'(q')`, the unit of `Ψ(q)`, when `Ψ'(q') = Ψ(q)`. -/
def saQCMk {Ψ Ψ' : (CQ).Uniformizer} (x : Ψ.O) (y : Ψ'.O) (e : Ψ'.obj y = Ψ.obj x) :
    Ψ.Trans Ψ' :=
  ⟨x, (CQ).toGroupoidStr.unit (Ψ.obj x), y, (CQ).toGroupoidStr.src_unit _,
    ((CQ).toGroupoidStr.tgt_unit _).trans e.symm⟩

/-- The target of a morphism `Ψ(q) → Ψ'(q')` has the same object. -/
theorem saQC_obj_tgt {Ψ Ψ' : (CQ).Uniformizer} (e : Ψ.Trans Ψ') :
    Ψ'.obj e.tgt = Ψ.obj e.src :=
  e.tgt_mor.symm.trans ((saQCat_src_eq_tgt h1 e.mor).symm.trans e.src_mor)

/-- **A core-smooth transition germ from an sc-diffeomorphism**: if `f : V → f(V)` is an
sc-diffeomorphism of open sets with `Ψ'(f(q)) = Ψ(q)` on `V`, every morphism with source in
`V` extends to the germ `q ↦ (q, 1, f(q))` on `V`. -/
theorem saQC_germ_of_diffeo (U : (CQ).UniformizerConstruction) {Ψ Ψ' : U.Unif}
    (e : Ψ.1.Trans Ψ'.1) {V : Set Ψ.1.O} (hV : IsOpen V) (hs : e.src ∈ V)
    {f : Ψ.1.O → Ψ'.1.O} {g : Ψ'.1.O → Ψ.1.O} (hobj : ∀ x ∈ V, Ψ'.1.obj (f x) = Ψ.1.obj x)
    (hd : Ψ.1.P.IsScDiffeoOn Ψ'.1.P f g V (f '' V)) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm U (saQCS U) Ψ Ψ' e V Φ := by
  classical
  let Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1 := fun x =>
    if hx : x ∈ V then saQCMk x (f x) (hobj x hx) else e
  have hsrc : ∀ x ∈ V, (Φ x).src = x := fun x hx => by
    simp only [Φ, dif_pos hx]; rfl
  have htgt : EqOn (fun x => (Φ x).tgt) f V := fun x hx => by
    simp only [Φ, dif_pos hx]; rfl
  have himg : (fun x => (Φ x).tgt) '' V = f '' V := image_congr htgt
  refine ⟨V, Φ, hV, hs, saQ_trans_eq_of_src (hsrc _ hs), hsrc, ⟨g, ?_⟩, saQCS_iff.2 hV⟩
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

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h)

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₁" => saQShUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh
local notation "FD" => saQFwdDom q J hsm G δ h0 hmono hA hδ hδ0 hG hβ (h := h)

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The uniformizer construction with the two families** on `O_q` and `O'_q` (2021
Definition 19.1.3): `F(α) = {saQUnif} ∪ {saQShUnif | α in its image}`. -/
def saQCU : (CQ).UniformizerConstruction where
  F α := {Ψ₀} ∪ {Ψ | Ψ = Ψ₁ ∧ ∃ x, (Ψ₁).obj x = α}
  isAt α Ψ hΨ := by
    rcases hΨ with hΨ | ⟨rfl, hx⟩
    · rw [mem_singleton_iff.1 hΨ]
      obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
      exact ⟨ULift.up x, rfl⟩
    · exact hx

local notation "UU" => saQCU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh

theorem saQCU_cases {Ψ : (CQ).Uniformizer} (hΨ : ∃ α, Ψ ∈ (UU).F α) : Ψ = Ψ₀ ∨ Ψ = Ψ₁ := by
  obtain ⟨_, hΨ | ⟨e, -⟩⟩ := hΨ
  · exact Or.inl (mem_singleton_iff.1 hΨ)
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQUnif` of the construction. -/
def saQCU0 : (UU).Unif :=
  ⟨Ψ₀, saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ), Or.inl rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The family `saQShUnif` of the shrunken disks in the construction. -/
def saQCU1 : (UU).Unif :=
  ⟨Ψ₁, (Ψ₁).obj (ULift.up (saQShCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh)),
    Or.inr ⟨rfl, _, rfl⟩⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **Memoir Proposition 3.10 for the construction**: every class meets `saQUnif`. -/
theorem saQCU_hasClassUniformizers : (UU).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, Or.inl rfl⟩

local notation "hBQ" => saQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh

/-- The germ from `saQUnif` to `saQShUnif`. -/
theorem saQCU_germ01 (Ψ Ψ' : (UU).Unif) (e0 : Ψ.1 = Ψ₀) (e1 : Ψ'.1 = Ψ₁)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  have ht := saQC_obj_tgt e
  have hsrc : e.src = saQBwd hh e.tgt :=
    ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine saQC_germ_of_diffeo (UU) e isOpen_saQFwdDom (hsrc ▸ saQBwd_mem e.tgt)
    (f := saQFwd hh) (g := saQBwd hh) (fun x hx => ?_) ?_
  · change saQObjC h1 (saQBwd hh (saQFwd hh x)).down = saQObjC h1 x.down
    rw [saQBwd_saQFwd hx]
  · change (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).IsScDiffeoOn
      (saQShPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh) (saQFwd hh) (saQBwd hh) FD
      (saQFwd hh '' FD)
    rw [saQFwd_image]
    exact saQFwd_isScDiffeoOn

/-- The germ from `saQShUnif` to `saQUnif`. -/
theorem saQCU_germ10 (Ψ Ψ' : (UU).Unif) (e1 : Ψ.1 = Ψ₁) (e0 : Ψ'.1 = Ψ₀)
    (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain ⟨Ψ, hΨ⟩ := Ψ
  obtain ⟨Ψ', hΨ'⟩ := Ψ'
  dsimp only at e0 e1
  subst e0 e1
  refine saQC_germ_of_diffeo (UU) e isOpen_univ (mem_univ _) (f := saQBwd hh)
    (g := saQFwd hh) (fun x _ => rfl) ?_
  change (saQShPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ hh).IsScDiffeoOn
    (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saQBwd hh) (saQFwd hh) univ
    (saQBwd hh '' univ)
  rw [saQBwd_image]
  exact saQFwd_isScDiffeoOn.symm

/-- The germ from a family to itself. -/
theorem saQCU_germ_self (Ψ Ψ' : (UU).Unif) (e' : Ψ.1 = Ψ'.1) (e : Ψ.1.Trans Ψ'.1) :
    ∃ (V : Set Ψ.1.O) (Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1), TransGerm (UU) (saQCS (UU)) Ψ Ψ' e V Φ := by
  obtain rfl : Ψ = Ψ' := Subtype.ext e'
  have hh' : Ψ.1.hat (1, e.src) = e := saQ_trans_eq_of_src rfl
  have := hatGerm (saQ_csClosed (UU)) Ψ 1 e.src
  rw [hh'] at this
  exact ⟨_, _, this⟩

/-- **Memoir Theorem 3.13 for the two families of the disk structures `D` and `D.shrink h`,
target `Q`** (p. 70): every morphism `h ∈ M(Ψ, Ψ')` between `saQUnif` (on `O_q`) and
`saQShUnif` (on `O'_q`) extends to a core-smooth transition germ, unique near `s(h)`; from
`O_q` to `O'_q` it is `(a, v) ↦ (α_h(a), v)`. -/
theorem saQCU_theorem_3_13_shrink : Theorem_3_13 (UU) (saQCS (UU)) := by
  intro Ψ Ψ' e
  refine ⟨?_, saQ_germ_unique _ Ψ Ψ' e⟩
  rcases saQCU_cases hh Ψ.2 with e0 | e0 <;> rcases saQCU_cases hh Ψ'.2 with e1 | e1
  · exact saQCU_germ_self hh Ψ Ψ' (e0.trans e1.symm) e
  · exact saQCU_germ01 hh Ψ Ψ' e0 e1 e
  · exact saQCU_germ10 hh Ψ Ψ' e0 e1 e
  · exact saQCU_germ_self hh Ψ Ψ' (e0.trans e1.symm) e

/-- **Every transition germ from `saQUnif` to `saQShUnif` is the change of parameters**
`(a, v) ↦ (α_h(a), v)` on its domain, and its domain lies in `{|a| < saCε h}`. -/
theorem saQCU_germ_eq {e : (saQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).1.Trans
      (saQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).1} {V : Set (ULift.{1} _)} {Φ}
    (hΦ : TransGerm (UU) (saQCS (UU)) (saQCU0 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
      (saQCU1 om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh) e V Φ) :
    V ⊆ FD ∧ ∀ x ∈ V, (Φ x).tgt = saQFwd hh x := by
  have key : ∀ x ∈ V, x = saQBwd hh (Φ x).tgt := fun x hx => by
    have ht := saQC_obj_tgt (Φ x)
    rw [hΦ.2.2.2.1 x hx] at ht
    exact ULift.ext _ _ (saQObjC_injective h1 ht).symm
  refine ⟨fun x hx => (key x hx) ▸ saQBwd_mem _, fun x hx => ?_⟩
  exact (saQFwd_saQBwd _).symm.trans (congrArg (saQFwd hh) (key x hx).symm)

theorem saQCU_pointFinite : PointFinite (UU) := fun _ _ => by
  refine Set.Finite.subset (((Set.finite_singleton Ψ₁).insert Ψ₀).preimage
    Subtype.val_injective.injOn) fun Ψ' _ => ?_
  rcases saQCU_cases hh Ψ'.2 with e | e
  · exact Or.inl e
  · exact Or.inr e

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 for the two families. -/
abbrev saQCUT : (UU).TransitionData :=
  gwTransitionData (saQCU_theorem_3_13_shrink hh) (saQ_csClosed _) (saQCU_pointFinite hh)

theorem saQCU_metrizable (T : (UU).TransitionData) :
    @MetrizableSpace _ ((basicOf (UU) T).natTop (hBQ)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Ψ := Ψ₀) (Or.inl rfl)
    saQ_surjective_π

/-- **Memoir Theorem 3.22 for the two families on `O_q`** (properness (v1) of Definition
19.4.1), for every transition data. -/
theorem saQCU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UU) T).proposition_19_4_7 (hBQ)).1 (saQCU_metrizable hh T)).1

/-- **Memoir Theorem 1.6, second countability, for the two families on `O_q`**, for every
transition data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem saQCU_theorem_1_6_sc_shrink (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T (hBQ) := by
  let _ := (basicOf (UU) T).natTop (hBQ)
  have := saQCU_metrizable hh T
  have := saQ_core q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  have : SecondCountableTopology (Ψ₀).O :=
    (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  have hc : Continuous fun x : (Ψ₀).O => (CQ).π ((Ψ₀).obj x) :=
    (basicOf (UU) T).continuous_π_obj (hBQ)
      (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (Or.inl rfl)
  have hs : Surjective fun x : (Ψ₀).O => (CQ).π ((Ψ₀).obj x) := fun z => saQ_surjective_π z
  have : SeparableSpace (CQ).OrbitSpace := hs.denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CQ).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CQ).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem saQCU_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases saQCU_cases hh ⟨α, hΨ⟩ with rfl | rfl <;> exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saQCU_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases saQCU_cases hh ⟨α, hΨ⟩ with rfl | rfl <;> exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the two families on `O_q`, target `Q`**, with no named
proposition (memoir Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10,
Theorem 3.13 for `saQCS` (with the transition of the shrunken disks), `CSClosed`,
`PointFinite`, Theorems 3.22 and 1.6 (second countability), and the faithfulness of the
actions hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_saQCU_shrink :
    SaSepPolyfold (UU) (saQCUT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh) (hBQ) :=
  memoir_polyfold_structure (hBQ) (saQCU_theorem_3_13_shrink hh) (saQ_csClosed _)
    (saQCU_pointFinite hh) (saQCU_theorem_3_22 hh _) (saQCU_theorem_1_6_sc_shrink hh _)
    (saQCU_tangentFaithful hh) (saQCU_locallyFaithful hh)

end Two

/-! ## 3. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1) {h : ℝ} (hh : 0 ≤ h)

/-- The GCT `Z` for the two families on `O_q` (Theorem 19.5.3 (1)). -/
abbrev saQCUGCT : GCT.{1} :=
  gwGCT (saQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
    (saQCU_theorem_3_13_shrink hh) (saQ_csClosed _) (saQCU_pointFinite hh)
    (saQCU_theorem_3_22 hh _) (saQCU_theorem_1_6_sc_shrink hh _)

/-- The polyfold construction of `Z` for the two families on `O_q` (Theorem 19.5.3 (2)). -/
abbrev saQCUPC :
    (saQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).PolyfoldConstruction :=
  gwPolyfoldConstruction
    (saQCU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
    (saQCU_theorem_3_13_shrink hh) (saQ_csClosed _) (saQCU_pointFinite hh)
    (saQCU_theorem_3_22 hh _) (saQCU_theorem_1_6_sc_shrink hh _)

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}

/-- **Memoir Theorem 1.10 for the two families on `O_q`, target `Q`** (p. 7): for every vector
bundle GCT `V` over `Z` with strong bundle uniformizers satisfying Proposition 3.39 and
`HasBundleUniformizers`, there is the strong polyfold bundle `W → Z` of the book, the same for
every covering family. -/
theorem memoir_theorem_1_10_saQCU_shrink
    {V : (saQCUGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction
      (saQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (saQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).IsZhou)
      (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (saQCUPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ (saQCU_locallyFaithful hh)) _ c :=
  memoir_theorem_1_10 (saQCU_tangentFaithful hh) (saQCU_locallyFaithful hh) Fb h339 hF.onClasses

end Bundle

/-! ## 4. Witness -/

section Witness

/-- **Witness for the two families on `O_q`, target `Q`**: for every symplectic form `ω` on
`Q`, every almost complex structure `J` on `E`, every `q ∈ Q` and every `h > 0`, with the
weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas at `φ_q(q)` with the
standard neck charts and all shifts `s₀ⱼ = 1` and gluing data such that, for the two families
of the disk structures `D` and `D.shrink h`, Theorem 3.13 holds for `saQCS` with `CSClosed`
and `PointFinite`, Theorems 3.22 and 1.6 hold for every transition data, `Z` has the polyfold
structure, and there is a point of `O_q` in the domain of the change of parameters whose
parameter it moves. -/
theorem memoir_polyfold_structure_saQCU_shrink_uncond (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) {h : ℝ} (hh0 : 0 < h) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) (saQCS _) ∧
      CSClosed (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saQCS _) ∧
      PointFinite (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le) ∧
      (∀ T, Theorem_3_22 (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) T) ∧
      (∀ T, Theorem_1_6_sc (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) T
        (saQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le)) ∧
      SaSepPolyfold
        (saQCU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saQCUT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saQCU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) ∧
      ∃ x ∈ saQFwdDom q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff (h := h),
        (saQFwd hh0.le x).down.1.1 ≠ x.down.1.1 := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ :=
    saU_exists_glueAtlas_one (E := E) (nodeQ_c (E := E) q)
  refine ⟨A, hsm, G, hA, hG, hs, saQCU_theorem_3_13_shrink hh0.le, saQ_csClosed _,
    saQCU_pointFinite hh0.le, fun T => saQCU_theorem_3_22 hh0.le T,
    fun T => saQCU_theorem_1_6_sc_shrink hh0.le T,
    memoir_polyfold_structure_saQCU_shrink om q J hsm G _ _ _ hA _ _ hG _ hs hh0.le, ?_⟩
  set ε := saCε hG h with hε
  have hε0 : 0 < ε := saCε_pos hG hh0.le
  have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]
    exact half_lt_self hε0
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε0).ne'
  have hb : ‖(0 : (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0)‖ < saQRad (E := E) q := by
    rw [norm_zero]
    exact saQRad_pos (E := E) q
  let x : ULift.{1} (saQCore q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff) :=
    ULift.up ⟨(((ε / 2 : ℝ) : ℂ), 0), ⟨hn.trans_le (saCε_le_a1 hG), map_zero _⟩, hb⟩
  exact ⟨x, hn, saQFwd_ne hh0 hn hne⟩

end Witness

end GWMemoir
