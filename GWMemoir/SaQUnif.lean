import GWMemoir.SaQFam
import GWMemoir.SaSepThm16

/-!
# Theorems 3.13, 3.22, 1.6, 1.10 and the polyfold structure on `O_q`, target `Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), §3.2 (Theorem 3.13, p. 70), Theorems 3.22, 1.6 and 1.10, read against the 2021
book, Properties (19.3), Definition 19.4.1 and Theorems 19.2.2, 19.5.3; at the constant map
`u ≡ q` from two spheres joined at a node into a finite-dimensional manifold `Q` with a
symplectic form `ω`, for the good uniformizing family `saQUnif` on the set `O_q` of the points
of `O` whose sections stay in the chart at `q` (`GWMemoir.SaQFam`).

* `saQ_chart_glued0`, `saQ_chart_glued`: the objects read in the chart at `q` are the glued maps
  into `E` of `GWMemoir.SaUnifFam`; **`saQ_iso_iff`**: two objects into `Q` are isomorphic
  exactly when the objects into `E` of the same points of `O` are.
* `saQCoreMap`: the domain isomorphism of a morphism of `saQCat`, read on the core
  `S \ (D_x ∪ D_y)`; `saQCoreMap_eq`: it is the identity (Proposition 3.12 on `O_q`).
* **`saQCS`**: core-smoothness for every uniformizer construction on `saQCat`; `saQCS_iff`: it
  holds exactly on the open sets; `saQ_csClosed`: the closure properties `CSClosed`.
* **`saQ_theorem_3_13`**: Theorem 3.13 for `saQU` and `saQCS`; `saQ_pointFinite`; the
  transition data `saQT`; **`saQ_theorem_3_22`**: Theorem 3.22 for every transition data.
* `saQ_core`: `O_q` is second countable (a subspace of `ℂ ⊕ H^{3,δ₀}_c`,
  `GWMemoir.SaSepLevels`); **`saQ_theorem_1_6_sc`**: Theorem 1.6 (second countability of `Z`)
  for every transition data.
* **`memoir_polyfold_structure_saQ`**: all the hypotheses of `memoir_polyfold_structure` hold;
  `Z` is metrizable, with (ZHOU), effective, with its polyfold class.
* **`memoir_theorem_1_10_saQ`**: Theorem 1.10 for this family.
* **`memoir_polyfold_structure_saQ_uncond`**: the witness, for every symplectic form `ω` on `Q`,
  every `J` on `E` and every `q ∈ Q`, with the weights `δ_m = π - 1/(m+2)`.

## Readings

* As on `O` for `Q = E`, every morphism of `saQCat` is a unit, so core-smoothness reduces to the
  openness of the domain.
* `O_q` is the open subset of `O` where the sections stay in one chart of `Q` at `q`; the glued
  maps of the other points of `O` leave that chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The transport along the chart at `q` -/

section Transport

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- `O_q ⊂ O` is injective. -/
theorem saQToU_injective : Injective (saQToU : OQ → _) := fun p p' h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- **The objects over `a = 0` read in the chart at `q`** are the glued maps into `E` at the
centre `φ_q(q)`. -/
theorem saQ_chart_glued0 (p : OQ) (z : twoSpheres.S) :
    extChartAt 𝓘(ℝ, E) q (nodeQ_glued0 q (saQEta p) z) =
      nodeU_glued0 (Equiv.refl E) (nodeQ_c q) (saQEta p) z :=
  (extChartAt 𝓘(ℝ, E) q).right_inv (nodeQ_ball_subset q (nodeQH_glued0_mem (saQ_small p) z))

/-- **The objects over `a ≠ 0` read in the chart at `q`** are the glued maps into `E` at the
centre `φ_q(q)`. -/
theorem saQ_chart_glued (p : OQ) (z : nodeU_Sa nodeU_stdDisks (glLength p.1.1)) :
    extChartAt 𝓘(ℝ, E) q (nodeQ_glued q nodeU_stdDisks β p.1.1 (saQEta p) z) =
      nodeU_glued (Equiv.refl E) (nodeQ_c q) nodeU_stdDisks β p.1.1 (saQEta p) z :=
  nodeQ_chart_glued hβ (saQ_small p) z

/-- **The morphisms match**: for any symplectic form `ω_E` on `E`, the objects into `Q` of two
points of `O_q` are isomorphic exactly when the objects into `E` of the same points of `O` are;
both happen exactly when the points are equal (Proposition 3.12). -/
theorem saQ_iso_iff (omE : SymplecticForm E E) (h1 : ∀ j, A.s0 j = 1) {p p' : OQ} :
    Nonempty ((saQObj om p).Iso (saQObj om p')) ↔
      Nonempty ((saUObj omE (saQToU p)).Iso (saUObj omE (saQToU p'))) := by
  constructor
  · intro h
    obtain rfl := (saQ_proposition_3_12 om h1).1 h
    exact ⟨StableMap.Iso.refl _⟩
  · intro h
    obtain rfl := saQToU_injective ((saU_proposition_3_12 omE h1).1 h)
    exact ⟨StableMap.Iso.refl _⟩

end Transport

/-! ## 2. The domain isomorphisms on the core -/

section Core

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The gluing parameter of a point of `O_q`, in `B_{1/2}`. -/
def saQBallPt (p : OQ) : nodeGoodBall := ⟨p.1.1, mem_ball_zero_iff.2 (saQCore_half p)⟩

lemma saQObj_dom (p : OQ) : (saQObj om p).dom = nodeGoodDom (saQBallPt p) := by
  unfold saQObj
  split_ifs with h
  · exact (nodeGoodDom_zero (a := saQBallPt p) h).symm
  · exact (nodeGoodDom_ne (a := saQBallPt p) h).symm

theorem saQIsCorePt_obj (p : OQ) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := saQObj om p)
      (cast (congrArg NodalSurface.S (saQObj_dom p).symm) (nodeGoodCoreIn (saQBallPt p) z)) z :=
  ⟨hz, saQBallPt p, saQObj_dom p, by rw [cast_cast, cast_eq]⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28): for
`φ : α → β`, `z ↦ z'` with `φ(z) = z'` for the core points `z ∈ S_α`, `z' ∈ S_β`; off the core,
the identity. -/
def saQCoreMap (φ : (CQ).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `saQCat` is the identity on the core. -/
theorem saQCoreMap_eq (φ : (CQ).Mor) : saQCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change saQObj om x = α at hx
  change saQObj om y = α' at hy
  subst hx hy
  obtain rfl := (saQ_proposition_3_12 om h1).1 ⟨f⟩
  have hf := (saQ_proposition_3_12 om h1 (p' := x)).2 f
  subst hf
  unfold saQCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x', NodeGoodIsCorePt (α := saQObj om x) x' z ∧
        NodeGoodIsCorePt (α := saQObj om x) x' z' :=
      ⟨z, _, saQIsCorePt_obj x hz, saQIsCorePt_obj x hz⟩
    obtain ⟨x', h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

/-! ## 3. Core-smoothness -/

/-- **Core-smoothness** (memoir pp. 27–28) for a uniformizer construction on `saQCat`: the
domain isomorphisms of a germ `q ↦ Φ(q)`, read on the core, form an sc-smooth family on
`V × (S \ (D_x ∪ D_y))`. -/
def saQCS (U : (CQ).UniformizerConstruction) : CSPred U := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => saQCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem saQCS_iff {U : (CQ).UniformizerConstruction} {Ψ Ψ' : U.Unif}
    {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1} {V : Set Ψ.1.O} : saQCS U Ψ Ψ' Φ V ↔ IsOpen V := by
  let _ := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  constructor
  · intro h
    have ho : IsOpen (V ×ˢ nodeGoodCore) := h.isOpen
    have hc : Continuous fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22)) :=
      continuous_id.prodMk continuous_const
    have := ho.preimage hc
    rwa [show (fun q : Ψ.1.O => (q, (Sum.inl (-pt 2) : S22))) ⁻¹' (V ×ˢ nodeGoodCore) = V by
      ext q; simp [nodeGood_mem_core]] at this
  · intro hV
    have he : (fun x : Ψ.1.O × S22 => saQCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (saQCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => saQCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

/-- **The closure properties of core-smoothness** (`CSClosed`). -/
theorem saQ_csClosed (U : (CQ).UniformizerConstruction) : CSClosed U (saQCS U) where
  hat _ _ := saQCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := saQCS_iff.2 (saQCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := saQCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := saQCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-! ## 4. Uniqueness of the germs -/

/-- **A morphism `Ψ(q) → Ψ'(q')` is determined by `q`**, for any two uniformizers of `saQCat`. -/
theorem saQ_trans_eq_of_src {Ψ Ψ' : (CQ).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor = (CQ).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (saQCat_mor_eq_unit h1 c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((saQCat_src_eq_tgt h1 c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

/-- **Uniqueness in Theorem 3.13** for every uniformizer construction on `saQCat`. -/
theorem saQ_germ_unique (U : (CQ).UniformizerConstruction) (Ψ Ψ' : U.Unif)
    (h : Ψ.1.Trans Ψ'.1) (V₁ : Set Ψ.1.O) (Φ₁ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (V₂ : Set Ψ.1.O)
    (Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (g₁ : TransGerm U (saQCS U) Ψ Ψ' h V₁ Φ₁)
    (g₂ : TransGerm U (saQCS U) Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W :=
  ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
    saQ_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

end Core

/-! ## 5. Theorems 3.13, 3.22 and 1.6 for `saQU` -/

section Single

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "CQ" => saQCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "UQ" => saQU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "ΨQ" => saQUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "hBQ" => saQU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

theorem saQU_unif_eq (Ψ : (UQ).Unif) : Ψ.1 = ΨQ :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

/-- **Memoir Theorem 3.13 on `O_q`** (p. 70, target `Q`): every `h ∈ M(Ψ, Ψ)` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem saQ_theorem_3_13 : Theorem_3_13 (UQ) (saQCS (UQ)) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((saQU_unif_eq Ψ').trans (saQU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, saQ_germ_unique _ Ψ' Ψ' h⟩
  have hh : Ψ'.1.hat (1, h.src) = h := saQ_trans_eq_of_src rfl
  have := hatGerm (saQ_csClosed (UQ)) Ψ' 1 h.src
  rw [hh] at this
  exact this

theorem saQ_pointFinite : PointFinite (UQ) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((saQU_unif_eq Ψ').trans (saQU_unif_eq Ψ).symm))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 on `O_q`. -/
abbrev saQT : (UQ).TransitionData :=
  gwTransitionData saQ_theorem_3_13 (saQ_csClosed _) saQ_pointFinite

theorem saQ_surjective_π :
    ∀ z : (CQ).OrbitSpace, ∃ x : (ΨQ).O, (CQ).π ((ΨQ).obj x) = z := by
  intro z
  obtain ⟨a, rfl⟩ := (CQ).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := saQUnif_surjective h1 a
  exact ⟨x, congrArg (CQ).π hx⟩

theorem saQ_metrizable (T : (UQ).TransitionData) :
    @MetrizableSpace _ ((basicOf (UQ) T).natTop (hBQ)) :=
  (basicOf (UQ) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Ψ := ΨQ) (mem_singleton _) saQ_surjective_π

/-- **Memoir Theorem 3.22 on `O_q`** (properness (v1) of Definition 19.4.1), for every
transition data. -/
theorem saQ_theorem_3_22 (T : (UQ).TransitionData) : Theorem_3_22 (UQ) T :=
  ((basicOf (UQ) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UQ) T).proposition_19_4_7 (hBQ)).1 (saQ_metrizable T)).1

variable (q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **`O_q` is second countable**: a subspace of `ℂ ⊕ H^{3,δ₀}_c`. -/
theorem saQ_core : SecondCountableTopology (saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) := by
  have := saSep_ambient J hsm G δ h0 hmono hA hδ hδ0 hG
  exact inferInstanceAs (SecondCountableTopology
    (saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG hβ))

/-- **Memoir Theorem 1.6, second countability, on `O_q`** (target `Q`), for every transition
data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem saQ_theorem_1_6_sc (T : (UQ).TransitionData) : Theorem_1_6_sc (UQ) T (hBQ) := by
  let _ := (basicOf (UQ) T).natTop (hBQ)
  have := saQ_metrizable T
  have := saQ_core q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  have : SecondCountableTopology (ΨQ).O :=
    (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  have hc : Continuous fun x : (ΨQ).O => (CQ).π ((ΨQ).obj x) :=
    (basicOf (UQ) T).continuous_π_obj (hBQ)
      (α := saQObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (mem_singleton _)
  have hs : Surjective fun x : (ΨQ).O => (CQ).π ((ΨQ).obj x) := fun z => saQ_surjective_π z
  have : SeparableSpace (CQ).OrbitSpace := hs.denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CQ).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CQ).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem saQ_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UQ).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saQ_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UQ).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` on `O_q`, target `Q`**, with no named proposition (memoir
Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10, Theorem 3.13 for the
core-smoothness `saQCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second
countability), and the faithfulness of the actions hold; `Z` is metrizable, with (ZHOU),
effective, with its polyfold class. -/
theorem memoir_polyfold_structure_saQ :
    SaSepPolyfold (UQ) (saQT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) (hBQ) :=
  memoir_polyfold_structure (hBQ) saQ_theorem_3_13 (saQ_csClosed _) saQ_pointFinite
    (saQ_theorem_3_22 _) (saQ_theorem_1_6_sc _) saQ_tangentFaithful saQ_locallyFaithful

end Single

/-! ## 6. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (om : SymplecticForm E Q) (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h1 : ∀ j, A.s0 j = 1)

/-- The GCT `Z` on `O_q` (Theorem 19.5.3 (1)). -/
abbrev saQGCT : GCT.{1} :=
  gwGCT (saQU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)
    saQ_theorem_3_13 (saQ_csClosed _) saQ_pointFinite (saQ_theorem_3_22 _)
    (saQ_theorem_1_6_sc _)

/-- The polyfold construction of `Z` on `O_q` (Theorem 19.5.3 (2)). -/
abbrev saQPC : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).PolyfoldConstruction :=
  gwPolyfoldConstruction (saQU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)
    saQ_theorem_3_13 (saQ_csClosed _) saQ_pointFinite (saQ_theorem_3_22 _)
    (saQ_theorem_1_6_sc _)

variable {om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1}

/-- **Memoir Theorem 1.10 on `O_q`, target `Q`** (p. 7): for every vector bundle GCT `V` over
`Z` with strong bundle uniformizers satisfying Proposition 3.39 and `HasBundleUniformizers`,
there is the strong polyfold bundle `W → Z` of the book, the same for every covering family. -/
theorem memoir_theorem_1_10_saQ
    {V : (saQGCT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction
      (saQPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1))
    (h339 : Proposition_3_39 Fb) (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (saQPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).IsZhou)
      (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (saQPC om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ saQ_locallyFaithful) _ c :=
  memoir_theorem_1_10 saQ_tangentFaithful saQ_locallyFaithful Fb h339 hF.onClasses

end Bundle

/-! ## 7. Witness -/

section Witness

/-- **Witness for the family on `O_q` into a general `Q`**: for every symplectic form `ω` on
`Q`, every almost complex structure `J` on `E` and every `q ∈ Q`, with the weights
`δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas at `φ_q(q)` with the standard
neck charts and all shifts `s₀ⱼ = 1` and gluing data such that `O_q` has a point with `a ≠ 0`,
the objects represent `α_{(a,η_p)}` with area zero, Proposition 3.12 holds on `O_q`,
Theorem 3.13 holds for `saQCS` with `CSClosed` and `PointFinite`, Theorems 3.22 and 1.6 hold
for every transition data, and `Z` has the polyfold structure. -/
theorem memoir_polyfold_structure_saQ_uncond (om : SymplecticForm E Q)
    (J : AlmostComplexStructure E E) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      (∃ p : saQCore q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff, p.1.1 ≠ 0) ∧
      (∀ p : saQCore q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff,
        nodeQ_IsFam q Neck.stdCutoff (saQObj om p) p.1.1 (saQCore_half p) (saQEta p) ∧
        NodeQSmall q (saQEta p) ∧ SobInvSec 3 (nodeWeights 0) (saQEta p) ∧
        ∀ x, (saQObj om p).dom.area om (saQObj om p).u x = 0) ∧
      (∀ p p' : saQCore q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff,
        Nonempty ((saQObj om p).Iso (saQObj om p')) → p = p') ∧
      Theorem_3_13 (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saQCS _) ∧
      CSClosed (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) (saQCS _) ∧
      PointFinite (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) ∧
      (∀ T, Theorem_3_22 (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1) T) ∧
      (∀ T, Theorem_1_6_sc (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1) T
        (saQU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1)) ∧
      SaSepPolyfold
        (saQU om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saQT om q J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saQU_hasClassUniformizers om q J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1) := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ :=
    saU_exists_glueAtlas_one (E := E) (nodeQ_c (E := E) q)
  refine ⟨A, hsm, G, hA, hG, hs, ?_, fun p => ⟨saQObj_isFam (om := om) p, saQ_small p,
    (saQEta_spec p).2.2.2, saQObj_area (om := om) p⟩,
    fun p p' h => (saQ_proposition_3_12 om hs).1 h, saQ_theorem_3_13, saQ_csClosed _,
    saQ_pointFinite, fun T => saQ_theorem_3_22 T, fun T => saQ_theorem_1_6_sc T,
    memoir_polyfold_structure_saQ om q J hsm G _ _ _ hA _ _ hG _ hs⟩
  have ha1 := saA1_pos hG
  have hn : ‖((saA1 hG / 2 : ℝ) : ℂ)‖ < saA1 hG := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos ha1).le]
    exact half_lt_self ha1
  have hne : ((saA1 hG / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos ha1).ne'
  refine ⟨⟨(((saA1 hG / 2 : ℝ) : ℂ), 0), ⟨hn, map_zero _⟩, ?_⟩, hne⟩
  change ‖(0 : (secScN J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
    nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0)‖ < saQRad (E := E) q
  rw [norm_zero]
  exact saQRad_pos (E := E) q

end Witness

end GWMemoir
