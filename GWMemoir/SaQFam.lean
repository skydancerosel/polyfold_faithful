import GWMemoir.SaQSup
import GWMemoir.SaUnifFam
import GWMemoir.NodeQHGlued

/-!
# The good uniformizing family on `O` at the nodal constant map into a general target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definitions 3.9, 3.11,
Propositions 3.10, 3.12, pp. 65–70), read against the 2021 book, Definitions 19.1.2–19.1.3, at
the constant map `u ≡ q` from two spheres joined at a node into a finite-dimensional manifold
`Q` with a symplectic form `ω`, read in the chart `φ_q` at `q` (`GWMemoir.NodeQBase`).

The sections of `u*TQ = E` are read in the chart at `q`; the section space `H^{3,δ₀}_c`, the
splicing `saSplicing` of Theorem 2.49 and its core `O` are those of `GWMemoir.SaUnifFam` at the
centre `φ_q(q)` of the chart.  The exponential map of `Q` in the chart,
`exp_q(v) = φ_q⁻¹(φ_q(q) + v)`, is defined on the ball `‖v‖ < r_q` (`nodeQ_r`).  The parameter
set is

  `O_q = {(a, v) ∈ O : ‖v‖ < r_q / (K + 1)}`,

an open subset of `O`, hence an sc-smooth retract (Proposition 2.3.1 (1), 2021 Proposition
2.3.1), whose sections have values in that ball by the sup bound `‖η‖ ≤ K ‖v‖`
(`saQ_norm_lt`).

* `saQCoreSet`, `saQ_isScRetract`: the set `O_q` and its retract property; `saQEta p`: the
  section of class `(3, δ₀)` represented by `p`; `saQ_small`: its values lie in `‖v‖ < r_q`.
* `saQObj p`: the glued map `⊕_a exp_u(η_p)` into `Q`, a stable map of class `(3, δ₀)`
  (`nodeQHGlued0`, `nodeQHGluedSa`); `saQObj_isFam`: it represents `α_{(a,η_p)}`
  (`nodeQ_IsFam`); `saQObj_area`: its area vanishes on every component, for every `ω` on `Q`.
* **`saQ_proposition_3_12`** (Proposition 3.12 on `O_q`): an isomorphism `saQObj p → saQObj p'`
  forces `p = p'`, and every automorphism is the identity.  The chart identifies the glued maps
  into `Q` with those into `E` (`nodeQ_chart_glued`), and `saU_eta_eq` gives `η_p = η_{p'}`.
* `saQCat`: the full subcategory of these stable maps; every morphism is a unit.
* **`saQUnif`**: the uniformizer `{1} ⋉ O_q → C`, fully faithful and injective on objects;
  `saQU`: the uniformizer construction `F(α) = {Ψ}`; `saQU_hasClassUniformizers`
  (Proposition 3.10).

## Readings

* The family is indexed by the sections of `O` whose values stay in one chart of `Q` at `q`;
  `G = {1}`, as on `O` for `Q = E`.  The almost complex structure `J` on `E` enters the
  sc-structure of `H^{3,δ₀}_c` only through the density of the smooth sections, as in
  `GWMemoir.SaUnifFam`; the objects do not involve it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The parameter set `O_q` -/

section Core

variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The radius of the blocks whose sections stay in the chart at `q`. -/
def saQRad : ℝ := nodeQ_r E q / (saQK E + 1)

lemma saQRad_pos : 0 < saQRad (E := E) q :=
  div_pos (nodeQ_r_pos q) (by linarith [saQK_nonneg (E := E)])

/-- The ball `‖v‖ < r_q / (K + 1)` of `ℂ ⊕ H^{3,δ₀}_c`. -/
def saQBall : Set (((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  {x | ‖x.2‖ < saQRad (E := E) q}

lemma isOpen_saQBall : IsOpen (saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

/-- **The set `O_q`**: the points of the core `O` of `saSplicing` whose blocks lie in the ball
`‖v‖ < r_q / (K + 1)`. -/
def saQCoreSet : Set (((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core ∩ saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **`O_q` is an sc-smooth retract** (Proposition 2.3.1 (1)): an open subset of the core. -/
theorem saQ_isScRetract :
    IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
      (univ ×ˢ univ) (saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :=
  proposition_2_3_1_one (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScRetract_core
    (isOpen_saQBall q J hsm G δ h0 hmono hA hδ hδ0 hG)

/-- The set `O_q` as a type. -/
abbrev saQCore : Type := saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ

variable {q J hsm G δ h0 hmono hA hδ hδ0 hG hβ}

/-- A point of `O_q` as a point of `O`. -/
def saQToU (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ :=
  ⟨p.1, p.2.1⟩

lemma saQCore_half (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : ‖p.1.1‖ < 1 / 2 :=
  saUCore_half (saQToU p)

/-- The section `η_p` of class `(3, δ₀)` represented by the point `p` of `O_q`. -/
def saQEta (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : Section E twoSpheres :=
  saUEta (saQToU p)

lemma saQEta_spec (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    IsContSection (fun _ => nodeQ_c (E := E) q) (saQEta p) ∧
      IsMatchingSection twoSpheres (saQEta p) ∧
      IsRep (saQEta p) p.1.2.1 ∧ SobInvSec 3 (δ 0) (saQEta p) :=
  saUEta_spec (saQToU p)

/-- **The sections of `O_q` stay in the chart at `q`**: `‖η_p(z)‖ < r_q`. -/
theorem saQ_small (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    NodeQSmall q (saQEta p) := fun y =>
  saQ_norm_lt (saQEta_spec p).1 (saQEta_spec p).2.2.1 p.2.2 y

/-- Two points of `O_q` with the same parameter and the same section are equal. -/
lemma saQCore_ext {p p' : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ} (ha : p.1.1 = p'.1.1)
    (hη : saQEta p = saQEta p') : p = p' := by
  have h := congrArg Subtype.val (saUCore_ext (p := saQToU p) (p' := saQToU p') ha hη)
  exact Subtype.ext h

variable (q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The point `(0, 0)` of `O_q`. -/
def saQCore0 : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ :=
  ⟨0, (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ).2, by
    change ‖(0 : ((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0).2‖ <
      saQRad (E := E) q
    rw [Prod.snd_zero, norm_zero]
    exact saQRad_pos (E := E) q⟩

end Core

/-! ## 2. Proposition 3.12 for the glued maps into `Q` over `a ≠ 0` -/

section Iso

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ} {q : Q} {β : ℝ → ℝ}

/-- An isomorphism between stable maps into `Q` representing `α_{(a,η)}` and `α_{(a',η')}`,
`a, a' ≠ 0`, forces `a = a'` and identifies the glued maps on `S_a` (`nodeSa_iso_eq`). -/
theorem saQ_iso_glued {α α' : StableMap om 4 k δ} {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2} {η η' : twoSpheres.S → E}
    (hα : nodeQ_IsUnif q β α a ha0 ha η) (hα' : nodeQ_IsUnif q β α' a' ha0' ha' η')
    (f : StableMap.Iso α α') :
    a = a' ∧ nodeQ_glued q nodeU_stdDisks β a η = nodeQ_glued q nodeU_stdDisks β a η' := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := α'
  obtain ⟨h, hu⟩ := hα
  obtain ⟨h', hu'⟩ := hα'
  dsimp only at h h' hu hu'
  subst h h'
  replace hu : ∀ z, u (nodeSa_Psi a z) = nodeQ_glued q nodeU_stdDisks β a η z := hu
  replace hu' : ∀ z, u' (nodeSa_Psi a' z) = nodeQ_glued q nodeU_stdDisks β a' η' z := hu'
  obtain ⟨rfl, hid⟩ := nodeSa_iso_eq (ha0 := ha0) (ha := ha) (ha0' := ha0') (ha' := ha') f.φ
  have huu : ∀ x, u' x = u x := fun x => (congrArg u' (hid x)).symm.trans (f.comm x)
  exact ⟨rfl, funext fun z => (hu z).symm.trans ((huu (nodeSa_Psi a z)).symm.trans (hu' z))⟩

/-- For small sections, equal glued maps into `Q` give equal glued maps into `E`. -/
theorem saQ_gluedE_eq (hβ : IsCutoff β) {a : ℂ} {η η' : twoSpheres.S → E}
    (hs : NodeQSmall q η) (hs' : NodeQSmall q η')
    (hg : nodeQ_glued q nodeU_stdDisks β a η = nodeQ_glued q nodeU_stdDisks β a η') :
    nodeU_glued (Equiv.refl E) (nodeQ_c q) nodeU_stdDisks β a η =
      nodeU_glued (Equiv.refl E) (nodeQ_c q) nodeU_stdDisks β a η' := funext fun z => by
  rw [← nodeQ_chart_glued hβ hs z, ← nodeQ_chart_glued hβ hs' z, hg]

end Iso

/-! ## 3. The objects over `O_q` -/

section Obj

variable (om : SymplecticForm E Q) {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The objects of the family**: `saQObj p` is the glued map `⊕_a exp_u(η_p)` into `Q` on
`S_a`, `p = (a, v) ∈ O_q`: `twoSpheres` for `a = 0`, `nodeSa_surf a` for `a ≠ 0`. -/
def saQObj (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) : StableMap om 4 3 (δ 0) :=
  if h : p.1.1 = 0 then
    nodeQHGlued0 3 om le_rfl q (saQEta_spec p).2.2.2 hδ0 (hδ 0).le (saQ_small p)
      (saU_match (saQEta_spec p).2.1)
  else nodeQHGluedSa 3 om hβ le_rfl q (saQEta_spec p).2.2.2 (saQ_small p) p.1.1 h
    (saQCore_half p)

/-- **`saQObj p` represents `α_{(a,η_p)}`** (Definition 3.9, target `Q`, `nodeQ_IsFam`). -/
theorem saQObj_isFam (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    nodeQ_IsFam q β (saQObj om p) p.1.1 (saQCore_half p) (saQEta p) := by
  unfold nodeQ_IsFam
  split_ifs with h0'
  · rw [saQObj, dif_pos h0']
    exact ⟨rfl, fun _ => rfl⟩
  · rw [saQObj, dif_neg h0']
    exact ⟨rfl, fun z => nodeQ_u_Psi hβ h0' (saQCore_half p) (saQEta p) z⟩

/-- The area of the objects vanishes on every component, for every symplectic form on `Q`. -/
theorem saQObj_area (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)
    (z : (saQObj om p).dom.S) : (saQObj om p).dom.area om (saQObj om p).u z = 0 := by
  by_cases h0' : p.1.1 = 0
  · have e : saQObj om p = nodeQHGlued0 3 om le_rfl q (saQEta_spec p).2.2.2 hδ0 (hδ 0).le
        (saQ_small p) (saU_match (saQEta_spec p).2.1) := by rw [saQObj, dif_pos h0']
    have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGlued0 3 om le_rfl q
        (saQEta_spec p).2.2.2 hδ0 (hδ 0).le (saQ_small p) (saU_match (saQEta_spec p).2.1) →
        ∀ z : α.dom.S, α.dom.area om α.u z = 0 := by
      rintro _ rfl z
      exact nodeQH_area0 om le_rfl q (saQEta_spec p).2.2.2 hδ0 (hδ 0).le (saQ_small p) z
    exact key _ e z
  · have e : saQObj om p = nodeQHGluedSa 3 om hβ le_rfl q (saQEta_spec p).2.2.2 (saQ_small p)
        p.1.1 h0' (saQCore_half p) := by rw [saQObj, dif_neg h0']
    have key : ∀ α : StableMap om 4 3 (δ 0), α = nodeQHGluedSa 3 om hβ le_rfl q
        (saQEta_spec p).2.2.2 (saQ_small p) p.1.1 h0' (saQCore_half p) →
        ∀ z : α.dom.S, α.dom.area om α.u z = 0 := by
      rintro _ rfl z
      exact nodeQH_areaSa om hβ le_rfl q (saQEta_spec p).2.2.2 (saQ_small p) h0'
        (saQCore_half p) z
    exact key _ e z

/-- **Proposition 3.12 on `O_q`** (Memoir p. 69, target `Q`): for the standard neck charts with
shifts `s₀ⱼ = 1`, an isomorphism `saQObj p → saQObj p'` forces `p = p'`, and every automorphism
of `saQObj p` is the identity. -/
theorem saQ_proposition_3_12 (h1 : ∀ j, A.s0 j = 1)
    {p p' : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ} :
    (Nonempty ((saQObj om p).Iso (saQObj om p')) → p = p') ∧
      ∀ g : (saQObj om p).Iso (saQObj om p), g = StableMap.Iso.refl _ := by
  have hα := saQObj_isFam (om := om) p
  have hα' := saQObj_isFam (om := om) p'
  unfold nodeQ_IsFam at hα hα'
  by_cases h0' : p.1.1 = 0 <;> by_cases h0'' : p'.1.1 = 0
  · rw [dif_pos h0'] at hα
    rw [dif_pos h0''] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom0 hα.1⟩
    obtain ⟨hη, -⟩ := nodeQ_proposition_3_12_zero (saQ_small p) (saQ_small p') hα hα' f
    exact saQCore_ext (h0'.trans h0''.symm) hη
  · rw [dif_pos h0'] at hα
    rw [dif_neg h0''] at hα'
    exact ⟨fun ⟨f⟩ => (nodeSa_not_iso_of_dom hα'.1 hα.1 f.symm).elim,
      nodeSa_aut_of_dom0 hα.1⟩
  · rw [dif_neg h0'] at hα
    rw [dif_pos h0''] at hα'
    exact ⟨fun ⟨f⟩ => (nodeSa_not_iso_of_dom hα.1 hα'.1 f).elim, nodeSa_aut_of_dom hα.1⟩
  · rw [dif_neg h0'] at hα
    rw [dif_neg h0''] at hα'
    refine ⟨fun ⟨f⟩ => ?_, nodeSa_aut_of_dom hα.1⟩
    obtain ⟨ha, hg⟩ := saQ_iso_glued hα hα' f
    have hE := saQ_gluedE_eq hβ (saQ_small p) (saQ_small p') hg
    have hK := saUCore_saK (saQToU p) h0'
    have hK' := saUCore_saK (saQToU p') h0''
    change SaK A δ h0 hmono hβ p'.1.1 p'.1.2.1 at hK'
    rw [← ha] at hK'
    have hη := saU_eta_eq hβ hA h1 h0' (saQCore_half p) hK hK' (saQEta_spec p).2.2.2.1
      (saQEta_spec p').2.2.2.1 (saQEta_spec p).2.1 (saQEta_spec p').2.1 (saQEta_spec p).2.2.1
      (saQEta_spec p').2.2.1 hE
    exact saQCore_ext ha hη

end Obj

/-! ## 4. The category and the uniformizer -/

section Unif

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- The objects: the glued maps into `Q` of the points of `O_q`. -/
def saQOb : Set (StableMap om 4 3 (δ 0)) := range fun p : OQ => saQObj om p

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ}

include h1 in
lemma saQ_subsingleton_iso {p p' : OQ} : Subsingleton ((saQObj om p).Iso (saQObj om p')) := by
  refine ⟨fun f g => ?_⟩
  obtain rfl := (saQ_proposition_3_12 om h1).1 ⟨f⟩
  exact ((saQ_proposition_3_12 om h1 (p' := p)).2 f).trans
    ((saQ_proposition_3_12 om h1 (p' := p)).2 g).symm

include h1 in
lemma saQOb_finite : ∀ α ∈ saQOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ,
    ∀ α' ∈ saQOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ, Finite (StableMap.Iso α α') := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have := saQ_subsingleton_iso (om := om) h1 (p := x) (p' := y)
  exact Finite.of_subsingleton

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The full subcategory of the glued maps into `Q` of `O_q`.** -/
abbrev saQCat : GroupoidalCategory.{1} :=
  gwSub (saQOb om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) (saQOb_finite h1)

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The object `saQObj p` of the category. -/
def saQObjC (p : OQ) : (CQ).Obj := ⟨saQObj om p, p, rfl⟩

theorem saQObjC_injective {p p' : OQ} (h : saQObjC (om := om) h1 p = saQObjC h1 p') :
    p = p' := by
  have f : (saQObj om p).Iso (saQObj om p') := by
    rw [show saQObj om p = saQObj om p' from congrArg Subtype.val h]
    exact StableMap.Iso.refl _
  exact (saQ_proposition_3_12 om h1).1 ⟨f⟩

theorem exists_saQObjC (α : (CQ).Obj) : ∃ p : OQ, saQObjC h1 p = α := by
  obtain ⟨_, p, rfl⟩ := α
  exact ⟨p, rfl⟩

/-- **Every morphism of `saQCat` is a unit** (Proposition 3.12 with `G = {1}`). -/
theorem saQCat_mor_eq_unit (φ : (CQ).Mor) :
    φ = (CQ).toGroupoidStr.unit ((CQ).toGroupoidStr.src φ) := by
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change saQObj om x = α at hx
  change saQObj om y = α' at hy
  subst hx hy
  obtain rfl := (saQ_proposition_3_12 om h1).1 ⟨f⟩
  have hf := (saQ_proposition_3_12 om h1 (p' := x)).2 f
  subst hf
  rfl

theorem saQCat_src_eq_tgt (φ : (CQ).Mor) :
    (CQ).toGroupoidStr.src φ = (CQ).toGroupoidStr.tgt φ := by
  conv_rhs => rw [saQCat_mor_eq_unit h1 φ]
  exact ((CQ).toGroupoidStr.tgt_unit _).symm

variable (q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **`O_q` as an M-polyfold**: the sc-smooth retract `O_q ⊂ ℂ ⊕ H^{3,δ₀}_c` with its single
chart, on `ULift` of `O_q`. -/
abbrev saQPoly : MPolyfold (ULift.{1} OQ) :=
  saUPolyR (saQ_isScRetract q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)
    (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The functor `{1} ⋉ O_q → C`, `p ↦ saQObj p`. -/
def saQFunctor : @GroupoidFunctor _ _ _ _
    (@GroupoidStr.translation PUnit.{2} (ULift.{1} OQ) _ trivAct) (CQ).toGroupoidStr :=
  letI := trivAct (Q := OQ)
  { obj := fun x => saQObjC h1 x.down
    mor := fun p => (CQ).toGroupoidStr.unit (saQObjC h1 p.2.down)
    src_mor := fun _ => (CQ).toGroupoidStr.src_unit _
    tgt_mor := fun _ => (CQ).toGroupoidStr.tgt_unit _
    mor_comp := fun x y h => by
      have h' : x.2 = y.2 := h
      change (CQ).toGroupoidStr.unit (saQObjC h1 y.2.down) =
        (CQ).toGroupoidStr.comp ((CQ).toGroupoidStr.unit (saQObjC h1 x.2.down))
          ((CQ).toGroupoidStr.unit (saQObjC h1 y.2.down))
      rw [h']
      exact ((CQ).toGroupoidStr.unit_comp_of_eq ((CQ).toGroupoidStr.tgt_unit _)).symm
    mor_unit := fun _ => rfl }

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The uniformizer on `O_q`** (Definition 3.9, 2021 Definition 19.1.2, target `Q`): `O_q` an
M-polyfold, `G = {1}`, `Ψ(a, v) = ⊕_a exp_u(η_v)` into `Q`; fully faithful and injective on
objects (Proposition 3.12 on `O_q`). -/
def saQUnif : (CQ).Uniformizer where
  O := ULift.{1} OQ
  P := saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  G := PUnit.{2}
  topG := ⊥
  discG := ⟨rfl⟩
  act := trivAct
  smooth_smul _ := (saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScSmoothMap_id
  functor := saQFunctor om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
  injective_obj x x' h := ULift.ext _ _ (saQObjC_injective h1 h)
  full := by
    refine (GroupoidFunctor.full_iff _).2 fun x x' φ hs ht => ?_
    have hx : x = x' := ULift.ext _ _ (saQObjC_injective h1
      (hs.symm.trans ((saQCat_src_eq_tgt h1 φ).trans ht)))
    subst hx
    refine ⟨(PUnit.unit, x), rfl, rfl, ?_⟩
    change (CQ).toGroupoidStr.unit (saQObjC h1 x.down) = φ
    rw [saQCat_mor_eq_unit h1 φ, hs]
    rfl
  faithful := by
    refine (GroupoidFunctor.faithful_iff _).2 fun p p' hs _ _ => ?_
    exact Prod.ext (Subsingleton.elim _ _) hs

theorem saQUnif_obj (x : (saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).O) :
    (saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).obj x = saQObjC h1 x.down := rfl

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The uniformizer construction** `F(α) = {Ψ}` (2021 Definition 19.1.3). -/
def saQU : (CQ).UniformizerConstruction where
  F _ := {saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}
  isAt α Ψ h := by
    rw [mem_singleton_iff.1 h]
    obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
    exact ⟨ULift.up x, rfl⟩

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **Memoir Proposition 3.10 on `O_q`**: every class meets the uniformizer. -/
theorem saQU_hasClassUniformizers :
    (saQU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).HasClassUniformizers :=
  UniformizerConstruction.HasUniformizers.hasClassUniformizers fun _ => ⟨_, rfl⟩

theorem saQUnif_surjective (α : (CQ).Obj) :
    ∃ x : (saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).O,
      (saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).obj x = α := by
  obtain ⟨x, rfl⟩ := exists_saQObjC h1 α
  exact ⟨ULift.up x, rfl⟩

end Unif

end GWMemoir
