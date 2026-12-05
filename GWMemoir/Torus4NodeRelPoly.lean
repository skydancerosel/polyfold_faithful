import GWMemoir.Torus4NodeRel
import GWMemoir.Torus4Node

/-!
# The three nodal charts of `Z_{0,4}(T^{2n})` in class `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28), Theorem 3.13 (p. 70), Theorems 3.22 and 1.6, read against the 2021 book, Definition
19.4.1 and Theorems 19.2.2, 19.5.3; for the relabelled family `t4nUnif σ` of
`GWMemoir.Torus4NodeRel` (the marked points of `saQUnif` read as `i ↦ z_{σ(i)}`).

## What is formalized

* `NodalSurface.relabelMarked_injective`; `t4nObj_dom`: the domains are the relabelled `S_a`.
* `t4nIsCorePt`, `t4nCoreMap` (the domain isomorphism read on the core), `t4nCoreMap_eq` (it is
  the identity), the core-smoothness `t4nCS`, `t4nCS_iff`, **`t4n_csClosed`**.
* **`t4n_theorem_3_13`**, `t4n_pointFinite`, the transition data `t4nT`, **`t4n_theorem_3_22`**,
  **`t4n_theorem_1_6_sc`** for every transition data, faithfulness, and
  **`memoir_polyfold_structure_t4n`**: no named proposition, for every permutation `σ`.
* On the torus: **`memoir_polyfold_structure_torus4_node_rel`** for every `σ`;
  `torus4Node13_marked_component`, `torus4Node14_marked_component`: with `σ = (2 3)` the marked
  points `z₁, z₃` lie on the first sphere and `z₂, z₄` on the second, with `σ = (2 4)` the points
  `z₁, z₄` and `z₂, z₃`; **`memoir_polyfold_structure_torus4_nodes`**: the charts at the three
  splittings `12 | 34`, `13 | 24`, `14 | 23` all carry the polyfold structure.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

namespace NodalSurface

variable {m : ℕ}

theorem relabelMarked_relabelMarked (X : NodalSurface m) (σ τ : Equiv.Perm (Fin m)) :
    (X.relabelMarked σ).relabelMarked τ = X.relabelMarked (τ.trans σ) := rfl

theorem relabelMarked_refl (X : NodalSurface m) : X.relabelMarked (Equiv.refl _) = X := rfl

theorem relabelMarked_injective (σ : Equiv.Perm (Fin m)) :
    Injective fun X : NodalSurface m => X.relabelMarked σ := fun X Y h => by
  have h' := congrArg (fun Z : NodalSurface m => Z.relabelMarked σ.symm) h
  simpa only [relabelMarked_relabelMarked, Equiv.symm_trans_self, relabelMarked_refl] using h'

end NodalSurface

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The domain isomorphisms on the core -/

section CorePt

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- `x ∈ S_α` is the core point `z`: the domain of `α` is some relabelled `S_a` and `x` is `z`
in it. -/
def t4nIsCorePt (σ : Equiv.Perm (Fin 4)) {α : StableMap om 4 k δ} (x : α.dom.S) (z : S22) :
    Prop :=
  z ∈ nodeGoodCore ∧ ∃ (a : nodeGoodBall) (h : α.dom = (nodeGoodDom a).relabelMarked σ),
    cast (congrArg NodalSurface.S h) x = nodeGoodCoreIn a z

theorem t4nIsCorePt_unique {σ : Equiv.Perm (Fin 4)} {α : StableMap om 4 k δ} {x : α.dom.S}
    {z z' : S22} (h : t4nIsCorePt σ x z) (h' : t4nIsCorePt σ x z') : z = z' := by
  obtain ⟨hz, a, ha, hx⟩ := h
  obtain ⟨hz', a', ha', hx'⟩ := h'
  obtain rfl := nodeGoodDom_injective (NodalSurface.relabelMarked_injective σ (ha.symm.trans ha'))
  exact nodeGoodCoreIn_injOn a hz hz' (hx.symm.trans hx')

end CorePt

section Core

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {σ : Equiv.Perm (Fin 4)}

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "CQ" => t4nCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ

lemma t4nObj_dom (p : OQ) :
    (t4nObj om σ p).dom = (nodeGoodDom (saQBallPt p)).relabelMarked σ := by
  change (saQObj om p).dom.relabelMarked σ = _
  rw [saQObj_dom]

theorem t4nIsCorePt_obj (p : OQ) {z : S22} (hz : z ∈ nodeGoodCore) :
    t4nIsCorePt σ (α := t4nObj om σ p)
      (cast (congrArg NodalSurface.S (t4nObj_dom p).symm) (nodeGoodCoreIn (saQBallPt p) z)) z :=
  ⟨hz, saQBallPt p, t4nObj_dom p, eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28): for
`φ : α → β`, `z ↦ z'` with `φ(z) = z'` for the core points `z ∈ S_α`, `z' ∈ S_β`; off the core,
the identity. -/
def t4nCoreMap (φ : (CQ).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, t4nIsCorePt σ (α := φ.1.1) x z ∧ t4nIsCorePt σ (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `t4nCat σ` is the identity on the core. -/
theorem t4nCoreMap_eq (φ : (CQ).Mor) : t4nCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change t4nObj om σ x = α at hx
  change t4nObj om σ y = α' at hy
  subst hx hy
  obtain rfl := (t4n_proposition_3_12 om σ h1).1 ⟨f⟩
  have hf := (t4n_proposition_3_12 om σ h1 (p' := x)).2 f
  subst hf
  unfold t4nCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x', t4nIsCorePt σ (α := t4nObj om σ x) x' z ∧
        t4nIsCorePt σ (α := t4nObj om σ x) x' z' :=
      ⟨z, _, t4nIsCorePt_obj x hz, t4nIsCorePt_obj x hz⟩
    obtain ⟨x', h, h'⟩ := Classical.epsilon_spec hex
    exact (t4nIsCorePt_unique h h').symm
  · rfl

/-- **Core-smoothness** (memoir pp. 27–28) for a uniformizer construction on `t4nCat σ`: the
domain isomorphisms of a germ, read on the core, form an sc-smooth family on
`V × (S \ (D_x ∪ D_y))`. -/
def t4nCS (U : (CQ).UniformizerConstruction) : CSPred U := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => t4nCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem t4nCS_iff {U : (CQ).UniformizerConstruction} {Ψ Ψ' : U.Unif}
    {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1} {V : Set Ψ.1.O} : t4nCS U Ψ Ψ' Φ V ↔ IsOpen V := by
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
    have he : (fun x : Ψ.1.O × S22 => t4nCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (t4nCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => t4nCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

/-- **The closure properties of core-smoothness** (`CSClosed`). -/
theorem t4n_csClosed (U : (CQ).UniformizerConstruction) : CSClosed U (t4nCS U) where
  hat _ _ := t4nCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := t4nCS_iff.2 (t4nCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := t4nCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := t4nCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **A morphism `Ψ(q) → Ψ'(q')` is determined by `q`**, for any two uniformizers. -/
theorem t4n_trans_eq_of_src {Ψ Ψ' : (CQ).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor = (CQ).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (t4nCat_mor_eq_unit h1 c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((t4nCat_src_eq_tgt h1 c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

/-- **Uniqueness in Theorem 3.13** for every uniformizer construction on `t4nCat σ`. -/
theorem t4n_germ_unique (U : (CQ).UniformizerConstruction) (Ψ Ψ' : U.Unif)
    (h : Ψ.1.Trans Ψ'.1) (V₁ : Set Ψ.1.O) (Φ₁ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (V₂ : Set Ψ.1.O)
    (Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (g₁ : TransGerm U (t4nCS U) Ψ Ψ' h V₁ Φ₁)
    (g₂ : TransGerm U (t4nCS U) Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W :=
  ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
    t4n_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

end Core

/-! ## 2. Theorems 3.13, 3.22 and 1.6 -/

section Single

variable {om : SymplecticForm E Q} {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {σ : Equiv.Perm (Fin 4)}

local notation "CQ" => t4nCat om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ
local notation "UQ" => t4nU om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ
local notation "ΨQ" => t4nUnif om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ
local notation "hBQ" => t4nU_hasClassUniformizers om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ

theorem t4nU_unif_eq (Ψ : (UQ).Unif) : Ψ.1 = ΨQ :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

/-- **Memoir Theorem 3.13 for the relabelled family** (p. 70): every `h ∈ M(Ψ, Ψ)` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem t4n_theorem_3_13 : Theorem_3_13 (UQ) (t4nCS (UQ)) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((t4nU_unif_eq Ψ').trans (t4nU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, t4n_germ_unique _ Ψ' Ψ' h⟩
  have hh : Ψ'.1.hat (1, h.src) = h := t4n_trans_eq_of_src rfl
  have := hatGerm (t4n_csClosed (UQ)) Ψ' 1 h.src
  rw [hh] at this
  exact this

theorem t4n_pointFinite : PointFinite (UQ) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((t4nU_unif_eq Ψ').trans (t4nU_unif_eq Ψ).symm))

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ) in
/-- The transition data of Theorem 3.13 for the relabelled family. -/
abbrev t4nT : (UQ).TransitionData :=
  gwTransitionData t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite

theorem t4n_surjective_π :
    ∀ z : (CQ).OrbitSpace, ∃ x : (ΨQ).O, (CQ).π ((ΨQ).obj x) = z := by
  intro z
  obtain ⟨a, rfl⟩ := (CQ).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := t4nUnif_surjective h1 a
  exact ⟨x, congrArg (CQ).π hx⟩

theorem t4n_metrizable (T : (UQ).TransitionData) :
    @MetrizableSpace _ ((basicOf (UQ) T).natTop (hBQ)) :=
  (basicOf (UQ) T).metrizableSpace_natTop_of_surjective (hBQ)
    (α := t4nObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Ψ := ΨQ) (mem_singleton _) t4n_surjective_π

/-- **Memoir Theorem 3.22 for the relabelled family** (properness (v1) of Definition 19.4.1),
for every transition data. -/
theorem t4n_theorem_3_22 (T : (UQ).TransitionData) : Theorem_3_22 (UQ) T :=
  ((basicOf (UQ) T).proposition_19_4_2_one_iff_two (hBQ)).2
    (((basicOf (UQ) T).proposition_19_4_7 (hBQ)).1 (t4n_metrizable T)).1

/-- **Memoir Theorem 1.6, second countability, for the relabelled family**, for every
transition data: `Z` is the continuous image of the second countable `O_q` and metrizable. -/
theorem t4n_theorem_1_6_sc (T : (UQ).TransitionData) : Theorem_1_6_sc (UQ) T (hBQ) := by
  let _ := (basicOf (UQ) T).natTop (hBQ)
  have := t4n_metrizable T
  have := saQ_core q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  have : SecondCountableTopology (ΨQ).O :=
    (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  have hc : Continuous fun x : (ΨQ).O => (CQ).π ((ΨQ).obj x) :=
    (basicOf (UQ) T).continuous_π_obj (hBQ)
      (α := t4nObjC h1 (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) (mem_singleton _)
  have hs : Surjective fun x : (ΨQ).O => (CQ).π ((ΨQ).obj x) := fun z => t4n_surjective_π z
  have : SeparableSpace (CQ).OrbitSpace := hs.denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CQ).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CQ).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

theorem t4n_tangentFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UQ).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem t4n_locallyFaithful : ∀ (α : (CQ).Obj), ∀ Ψ ∈ (UQ).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ) in
/-- **The polyfold structure of `Z` for the relabelled family**, with no named proposition
(memoir Theorem 1.6 through `memoir_polyfold_structure`). -/
theorem memoir_polyfold_structure_t4n :
    SaSepPolyfold (UQ) (t4nT om q J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 σ) (hBQ) :=
  memoir_polyfold_structure (hBQ) t4n_theorem_3_13 (t4n_csClosed _) t4n_pointFinite
    (t4n_theorem_3_22 _) (t4n_theorem_1_6_sc _) t4n_tangentFaithful t4n_locallyFaithful

end Single

/-! ## 3. The three splittings on the torus -/

section Torus

/-- With `σ = (2 3)` the marked points `z₁, z₃` lie on the first sphere: the splitting
`13 | 24`. -/
theorem torus4Node13_marked_component (i : Fin 4) :
    (twoSpheres.relabelMarked (Equiv.swap 1 2)).marked i ∈ range (Sum.inl : S2 → S22) ↔
      i = 0 ∨ i = 2 := by
  fin_cases i
  · exact iff_of_true ⟨pt 0, rfl⟩ (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)
  · exact iff_of_true ⟨pt 1, rfl⟩ (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)

/-- With `σ = (2 4)` the marked points `z₁, z₄` lie on the first sphere: the splitting
`14 | 23`. -/
theorem torus4Node14_marked_component (i : Fin 4) :
    (twoSpheres.relabelMarked (Equiv.swap 1 3)).marked i ∈ range (Sum.inl : S2 → S22) ↔
      i = 0 ∨ i = 3 := by
  fin_cases i
  · exact iff_of_true ⟨pt 0, rfl⟩ (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)
  · exact iff_of_false (fun ⟨_, h⟩ => Sum.inl_ne_inr h) (by decide)
  · exact iff_of_true ⟨pt 1, rfl⟩ (by decide)

variable (L : TorusLattice E) (J₀ : E →L[ℝ] E) (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **The nodal chart of `Z_{0,4}(T^{2n})` at the splitting given by `σ`**, with no named
proposition: for every `q ∈ T^{2n}`, with `ω = ω₀`, `J = J₀`, the weights `δ_m = π - 1/(m+2)`
and the atlas and gluing data of `memoir_polyfold_structure_torus4_node`, Theorem 3.13 with
`CSClosed` and `PointFinite`, Theorems 3.22 and 1.6 for every transition data hold for the
relabelled family, and `Z` has the polyfold structure. -/
theorem memoir_polyfold_structure_torus4_node_rel (q : TorusQ L) (σ : Equiv.Perm (Fin 4)) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ) (t4nCS _) ∧
      CSClosed (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ) (t4nCS _) ∧
      PointFinite (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ) ∧
      (∀ T, Theorem_3_22 (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 σ) T) ∧
      (∀ T, Theorem_1_6_sc (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 σ) T
        (t4nU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 σ)) ∧
      SaSepPolyfold
        (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ)
        (t4nT (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ)
        (t4nU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 σ) := by
  obtain ⟨A, hsm, G, hA, hG, h1, -⟩ := memoir_polyfold_structure_torus4_node L J₀ hsq hskew q
  exact ⟨A, hsm, G, hA, hG, h1, t4n_theorem_3_13, t4n_csClosed _, t4n_pointFinite,
    fun T => t4n_theorem_3_22 T, fun T => t4n_theorem_1_6_sc T,
    memoir_polyfold_structure_t4n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- **The three nodal charts of `Z_{0,4}(T^{2n})`**: at every `q`, for each of the splittings
`12 | 34` (`σ = 1`), `13 | 24` (`σ = (2 3)`) and `14 | 23` (`σ = (2 4)`), there are an atlas
and gluing data for which the relabelled family gives `Z` its polyfold structure. -/
theorem memoir_polyfold_structure_torus4_nodes (q : TorusQ L) :
    ∀ σ ∈ ({Equiv.refl _, Equiv.swap 1 2, Equiv.swap 1 3} : Set (Equiv.Perm (Fin 4))),
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q))
      (hsm : NeckSmooth A) (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (h1 : ∀ j, A.s0 j = 1),
      SaSepPolyfold
        (t4nU (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ)
        (t4nT (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1
          hG Neck.isCutoff_stdCutoff h1 σ)
        (t4nU_hasClassUniformizers (torusOmega L J₀ hsq hskew) q (torus4NodeJ J₀ hsq) hsm G
          nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2
          nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 σ) := fun σ _ => by
  obtain ⟨A, hsm, G, hA, hG, h1, -, -, -, -, -, h⟩ :=
    memoir_polyfold_structure_torus4_node_rel L J₀ hsq hskew q σ
  exact ⟨A, hsm, G, hA, hG, h1, h⟩

end Torus

end GWMemoir
