import GWMemoir.SaUnifFam

/-!
# Core-smoothness and Theorem 3.13 for the family on the full set `O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28 and Definition 3.9) and §3.2 (Theorem 3.13, p. 70), Theorem 3.22, read against the
2021 book, Properties (19.3) and Definition 19.4.1; at the constant map `u ≡ q` from two spheres
joined at a node, for the good uniformizing family `saUUnif` on the core `O` of the splicing
`saSplicing` of `H^{3,δ₀}_c` (`GWMemoir.SaUnifFam`).

* `saCCoreMap`: the domain isomorphism of a morphism of `saUCat`, read on the core
  `S \ (D_x ∪ D_y)`; `saCCoreMap_eq`: it is the identity (Proposition 3.12 on `O`).
* **`saCCS`**: core-smoothness for every uniformizer construction on `saUCat`: the family
  `(q, z) ↦ φ_q(z)` of the domain isomorphisms of a germ, read on the core, is sc-smooth on
  `V × (S \ (D_x ∪ D_y))`; `saCCS_iff`: it holds exactly on the open sets; `saC_csClosed`: the
  closure properties `CSClosed` of `reduction_3_13`.
* `saC_trans_eq_of_src`: a morphism `Ψ(q) → Ψ'(q')` is determined by `q`, for any two
  uniformizers of `saUCat`; `saC_germ_unique`: the uniqueness part of Theorem 3.13 for every
  uniformizer construction on `saUCat`.
* **`saU_theorem_3_13`**: Theorem 3.13 for `saUU` and `saCCS`; `saU_pointFinite`; the transition
  data `saUT`; **`saU_theorem_3_22`**: Theorem 3.22 for every transition data.
* `saC_unif_uncond`: the witness, for every `ω`, `J` and `q`.

## Readings

* Every morphism of `saUCat` is a unit, so the domain isomorphisms are the identity on the core
  and core-smoothness is the openness of the domain, as for the slices
  (`GWMemoir.AreaHSecUnif`).  A transition between two families with different small disk
  structures is in `GWMemoir.SaCoreTwo`.
* The second countability of Theorem 1.6 asks for the separability of `H^{3,δ₀}_c`; it is not
  taken up here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The domain isomorphisms on the core -/

section Core

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "OO" => saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- The gluing parameter of a point of the core, in `B_{1/2}`. -/
def saCBall (p : OO) : nodeGoodBall := ⟨p.1.1, mem_ball_zero_iff.2 (saUCore_half p)⟩

lemma saUObj_dom (p : OO) : (saUObj om p).dom = nodeGoodDom (saCBall p) := by
  unfold saUObj
  split_ifs with h
  · exact (nodeGoodDom_zero (a := saCBall p) h).symm
  · exact (nodeGoodDom_ne (a := saCBall p) h).symm

theorem saCIsCorePt_obj (p : OO) {z : S22} (hz : z ∈ nodeGoodCore) :
    NodeGoodIsCorePt (α := saUObj om p)
      (cast (congrArg NodalSurface.S (saUObj_dom p).symm) (nodeGoodCoreIn (saCBall p) z)) z :=
  ⟨hz, saCBall p, saUObj_dom p, by rw [cast_cast, cast_eq]⟩

/-- **The domain isomorphism of a morphism, read on the core** (memoir pp. 27–28): for
`φ : α → β`, `z ↦ z'` with `φ(z) = z'` for the core points `z ∈ S_α`, `z' ∈ S_β`; off the core,
the identity. -/
def saCCoreMap (φ : (CC).Mor) (z : S22) : S22 := by
  classical
  exact if z ∈ nodeGoodCore then Classical.epsilon fun z' =>
      ∃ x, NodeGoodIsCorePt (α := φ.1.1) x z ∧ NodeGoodIsCorePt (α := φ.1.2.1) (φ.1.2.2.φ.φ x) z'
    else z

/-- Every domain isomorphism of `saUCat` is the identity on the core. -/
theorem saCCoreMap_eq (φ : (CC).Mor) : saCCoreMap φ = id := by
  funext z
  obtain ⟨⟨α, α', f⟩, hα, hα'⟩ := φ
  obtain ⟨x, hx⟩ := hα
  obtain ⟨y, hy⟩ := hα'
  change saUObj om x = α at hx
  change saUObj om y = α' at hy
  subst hx hy
  obtain rfl := (saU_proposition_3_12 om h1).1 ⟨f⟩
  have hf := (saU_proposition_3_12 om h1 (p' := x)).2 f
  subst hf
  unfold saCCoreMap
  split_ifs with hz
  · have hex : ∃ z', ∃ x', NodeGoodIsCorePt (α := saUObj om x) x' z ∧
        NodeGoodIsCorePt (α := saUObj om x) x' z' :=
      ⟨z, _, saCIsCorePt_obj x hz, saCIsCorePt_obj x hz⟩
    obtain ⟨x', h, h'⟩ := Classical.epsilon_spec hex
    exact (nodeGoodIsCorePt_unique h h').symm
  · rfl

/-! ## 2. Core-smoothness -/

/-- **Core-smoothness** (memoir pp. 27–28) for a uniformizer construction on `saUCat`: the
domain isomorphisms of a germ `q ↦ Φ(q)`, read on the core, form an sc-smooth family on
`V × (S \ (D_x ∪ D_y))`. -/
def saCCS (U : (CC).UniformizerConstruction) : CSPred U := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P nodeGoodS22Poly
  (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
    (fun x => saCCoreMap (Φ x.1).mor x.2) (V ×ˢ nodeGoodCore)

/-- Core-smoothness holds exactly on the open sets. -/
theorem saCCS_iff {U : (CC).UniformizerConstruction} {Ψ Ψ' : U.Unif}
    {Φ : Ψ.1.O → Ψ.1.Trans Ψ'.1} {V : Set Ψ.1.O} : saCCS U Ψ Ψ' Φ V ↔ IsOpen V := by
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
    have he : (fun x : Ψ.1.O × S22 => saCCoreMap (Φ x.1).mor x.2) = Prod.snd :=
      funext fun x => congrFun (saCCoreMap_eq _) x.2
    change (Ψ.1.P.prod nodeGoodS22Poly).IsScSmoothOn nodeGoodS22Poly
      (fun x => saCCoreMap (Φ x.1).mor x.2) _
    rw [he]
    exact (MPolyfold.isScSmoothMap_snd Ψ.1.P nodeGoodS22Poly).mono
      (hV.prod nodeGood_isOpen_core) (subset_univ _)

/-- **The closure properties of core-smoothness** (`CSClosed`). -/
theorem saC_csClosed (U : (CC).UniformizerConstruction) : CSClosed U (saCCS U) where
  hat _ _ := saCCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := saCCS_iff.2 (saCCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := saCCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := saCCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-! ## 3. Uniqueness of the germs -/

/-- **A morphism `Ψ(q) → Ψ'(q')` is determined by `q`**, for any two uniformizers of `saUCat`. -/
theorem saC_trans_eq_of_src {Ψ Ψ' : (CC).Uniformizer} {a b : Ψ.Trans Ψ'}
    (h : a.src = b.src) : a = b := by
  have hm : ∀ c : Ψ.Trans Ψ', c.mor = (CC).toGroupoidStr.unit (Ψ.obj c.src) :=
    fun c => (saUCat_mor_eq_unit h1 c.mor).trans (congrArg _ c.src_mor)
  have ht : ∀ c : Ψ.Trans Ψ', Ψ'.obj c.tgt = Ψ.obj c.src := fun c =>
    c.tgt_mor.symm.trans ((saUCat_src_eq_tgt h1 c.mor).symm.trans c.src_mor)
  refine GroupoidStr.TransitionSet.ext h ?_ ?_
  · rw [hm a, hm b, h]
  · exact Ψ'.injective_obj ((ht a).trans (h ▸ (ht b).symm))

/-- **Uniqueness in Theorem 3.13** for every uniformizer construction on `saUCat`: two germs
through `h` agree on the intersection of their domains. -/
theorem saC_germ_unique (U : (CC).UniformizerConstruction) (Ψ Ψ' : U.Unif)
    (h : Ψ.1.Trans Ψ'.1) (V₁ : Set Ψ.1.O) (Φ₁ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (V₂ : Set Ψ.1.O)
    (Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (g₁ : TransGerm U (saCCS U) Ψ Ψ' h V₁ Φ₁)
    (g₂ : TransGerm U (saCCS U) Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W :=
  ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
    saC_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

end Core

/-! ## 4. Theorem 3.13 and Theorem 3.22 for `saUU` -/

section Single

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "UU" => saUU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

theorem saUU_unif_eq (Ψ : (UU).Unif) : Ψ.1 = saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 :=
  let ⟨_, _, h⟩ := Ψ
  mem_singleton_iff.1 h

/-- **Memoir Theorem 3.13 on the full set `O`** (p. 70): every `h ∈ M(Ψ, Ψ)` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem saU_theorem_3_13 : Theorem_3_13 (UU) (saCCS (UU)) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((saUU_unif_eq Ψ').trans (saUU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, saC_germ_unique _ Ψ' Ψ' h⟩
  have hh : Ψ'.1.hat (1, h.src) = h := saC_trans_eq_of_src rfl
  have := hatGerm (saC_csClosed (UU)) Ψ' 1 h.src
  rw [hh] at this
  exact this

theorem saU_pointFinite : PointFinite (UU) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((saUU_unif_eq Ψ').trans (saUU_unif_eq Ψ).symm))

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- The transition data of Theorem 3.13 on the full set `O`. -/
abbrev saUT : (UU).TransitionData :=
  gwTransitionData saU_theorem_3_13 (saC_csClosed _) saU_pointFinite

theorem saU_surjective_π :
    ∀ z : (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).OrbitSpace,
      ∃ x : (saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).O,
        (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).π
          ((saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).obj x) = z := by
  intro z
  obtain ⟨a, rfl⟩ := (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := saUUnif_surjective h1 a
  exact ⟨x, congrArg (saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1).π hx⟩

theorem saU_metrizable (T : (UU).TransitionData) :
    @TopologicalSpace.MetrizableSpace _
      ((basicOf (UU) T).natTop (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ
        h1)) :=
  (basicOf (UU) T).metrizableSpace_natTop_of_surjective
    (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)
    (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Ψ := saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) (mem_singleton _) saU_surjective_π

/-- **Memoir Theorem 3.22 on the full set `O`** (properness (v1) of Definition 19.4.1), for
every transition data. -/
theorem saU_theorem_3_22 (T : (UU).TransitionData) : Theorem_3_22 (UU) T :=
  ((basicOf (UU) T).proposition_19_4_2_one_iff_two
      (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)).2
    (((basicOf (UU) T).proposition_19_4_7
      (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)).1
        (saU_metrizable T)).1

end Single

/-! ## 5. Witness -/

/-- **Witness**: for every `ω`, `J` and `q`, with the weights `δ_m = π - 1/(m+2)` and the
standard cut-off, there are an atlas with the standard neck charts and all shifts `s₀ⱼ = 1` and
gluing data such that, on the full set `O`, Theorem 3.13 holds for core-smoothness `saCCS`, with
the closure properties and point-finiteness, and Theorem 3.22 holds for every transition data. -/
theorem saC_unif_uncond (om : SymplecticForm E E) (J : AlmostComplexStructure E E) (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      Theorem_3_13 (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saCCS _) ∧
      CSClosed (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) (saCCS _) ∧
      PointFinite (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) ∧
      ∀ T, Theorem_3_22 (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) T := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  exact ⟨A, hsm, G, hA, hG, hs, saU_theorem_3_13, saC_csClosed _, saU_pointFinite,
    fun T => saU_theorem_3_22 T⟩

end GWMemoir
