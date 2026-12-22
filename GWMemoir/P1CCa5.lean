import GWMemoir.P1CrSepCC
import GWMemoir.P1CornerAutF
import GWMemoir.P1Cls4

/-!
# Isomorphisms between objects of two corner charts over `a₁ = a₂ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 and §3.2, for
the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The object of a corner chart over `a₁ = a₂ = 0` is a map on the chain `A – B – C`; its three marked
points lie on the ghosts, `z_k` on `B` and `z_i, z_j` on `C`, and at the corner `τ_s` the label
`s` is the point `z_k`.

* **`p1cc_corner_eq`**: an object over `a₂ = 0` of a corner chart at `τ_s` is not isomorphic to an
  object of a corner chart at `τ_{s'}`, `s' ≠ s` (no condition on the centres or radii);
* **`p1cc_type_zero`**: an object isomorphic to one over `a₁ = a₂ = 0` is over `a₁ = a₂ = 0`;
* **`p1cc_iso_chain`**: an isomorphism of the forgetful chains is the identity on `B` and on `C`,
  and on `A` a holomorphic automorphism of `S²` fixing the nodal point `e₂`;
* **`p1cc_iso_zero`**: the relation of the two sections.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The corner and the type -/

section CType

variable {C C' : NTChart chain3 ntCentre3} {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r)
  (hR' : P1coRad C' κ' r') {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
  (q : p1coO C r) (q' : p1coO C' r')

/-- **Two corners never meet over `a₂ = 0`.** -/
theorem p1cc_corner_eq {s s' : Fin 3} (h₂ : q.1.1.2 = 0)
    (f : (p1CObjF hR hβ q (p1cdTau s)).dom.Iso (p1CObjF hR' hβ' q' (p1cdTau s')).dom) :
    s = s' := by
  by_contra h
  exact p1crs_comp_false (Ne.symm h) (p1crs_obj34 hR' hβ' q') (p1crs_objN2 hR hβ q h₂) f.symm

lemma p1cc_nodes_00 (τ : Equiv.Perm (Fin 3)) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    (p1CObjF hR hβ q τ).dom.nodes.ncard = 2 := by
  rw [p1CObjF_dom_00 hR hβ q τ h₁ h₂]; exact p1cd00_nodes_ncard

/-- **The object with two nodes lies over `a₁ = a₂ = 0`.** -/
theorem p1cc_nodes_two (τ : Equiv.Perm (Fin 3)) (h : (p1CObjF hR hβ q τ).dom.nodes.ncard = 2) :
    q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · exact ⟨h₁, h₂⟩
    · rw [p1CObjF_dom_01 hR hβ q τ h₁ h₂] at h
      have := (p1cd01c_nodes_ncard (p1cdPar_c h₂ (p1co_half₂ q))).symm.trans h
      omega
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObjF_dom_10 hR hβ q τ h₁ h₂] at h
      have := (p1cd10c_nodes_ncard (p1cdPar_c h₁ (p1co_half₁ q))).symm.trans h
      omega
    · rw [p1CObjF_dom_11 hR hβ q τ h₁ h₂] at h
      have := (p1cd11c_nodes_ncard (p1cdPar_c h₁ (p1co_half₁ q))
        (p1cdPar_c h₂ (p1co_half₂ q))).symm.trans h
      omega

/-- **The type `00` is kept by isomorphisms.** -/
theorem p1cc_type_zero {τ τ' : Equiv.Perm (Fin 3)} (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0)
    (f : (p1CObjF hR hβ q τ).dom.Iso (p1CObjF hR' hβ' q' τ').dom) :
    q'.1.1.1 = 0 ∧ q'.1.1.2 = 0 :=
  p1cc_nodes_two hR' hβ' q' τ'
    ((p1cd_nodes_ncard f).symm.trans (p1cc_nodes_00 hR hβ q τ h₁ h₂))

end CType

/-! ## 2. The isomorphisms of the forgetful chain -/

section Chain

variable {τ : Equiv.Perm (Fin 3)} (f : (chain3Dom τ).Iso (chain3Dom τ))

lemma p1cc_marked (i : Fin 3) :
    f.φ (chain3.X.marked (chain3Lab i)) = chain3.X.marked (chain3Lab i) := by
  have h := f.marked (τ.symm i)
  have e : (chain3Dom τ).marked (τ.symm i) = chain3.X.marked (chain3Lab i) := by
    change chain3.X.marked (p1cdLab τ (τ.symm i)) = _
    rw [p1co_lab_symm]
  rwa [e] at h

lemma p1cc_fix_B : f.φ (NTSph.comp 2 1 (pt 0)) = NTSph.comp 2 1 (pt 0) := p1cc_marked f 2

lemma p1cc_fix_C : f.φ (NTSph.comp 2 2 (pt 0)) = NTSph.comp 2 2 (pt 0) := p1cc_marked f 0

lemma p1cc_fix_C1 : f.φ (NTSph.comp 2 2 (pt 1)) = NTSph.comp 2 2 (pt 1) := p1cc_marked f 1

lemma p1cc_node_mem {x y x' y' : chain3.X.S} (hx : f.φ x = x') (hy : f.φ y = y')
    (h : s(x, y) ∈ chain3.X.nodes) : s(x', y') ∈ chain3.X.nodes := by
  have e : Sym2.map f.φ '' chain3.X.nodes = chain3.X.nodes := f.nodes
  rw [← e, ← hx, ← hy]
  exact ⟨_, h, rfl⟩

/-- **The nodal points are fixed.** -/
theorem p1cc_nodes_fix :
    f.φ (NTSph.comp 2 0 (pt 2)) = NTSph.comp 2 0 (pt 2) ∧
      f.φ (NTSph.comp 2 1 (pt 2)) = NTSph.comp 2 1 (pt 2) ∧
      f.φ (NTSph.comp 2 1 (-pt 2)) = NTSph.comp 2 1 (-pt 2) ∧
      f.φ (NTSph.comp 2 2 (pt 2)) = NTSph.comp 2 2 (pt 2) := by
  have sB := p1caRestr_spec (k := 2) f.φ 1 (pt 0) (p1cc_fix_B f)
  have sC := p1caRestr_spec (k := 2) f.φ 2 (pt 0) (p1cc_fix_C f)
  have m1 := p1cc_node_mem f rfl (sB (pt 2)) p1cd00_node0
  have m2 := p1cc_node_mem f (sB (-pt 2)) (sC (pt 2)) p1cd00_node1
  rw [chain3_nodes] at m1 m2
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have k2 : f.φ (NTSph.comp 2 1 (-pt 2)) = NTSph.comp 2 1 (-pt 2) ∧
      f.φ (NTSph.comp 2 2 (pt 2)) = NTSph.comp 2 2 (pt 2) := by
    rcases m2 with m2 | m2
    · rcases Sym2.eq_iff.1 m2 with ⟨e3, -⟩ | ⟨-, e4⟩
      · exact absurd e3 (p1ca_comp_ne n01.symm)
      · exact absurd e4 (p1ca_comp_ne n02.symm)
    · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m2) with ⟨e3, e4⟩ | ⟨e3, -⟩
      · exact ⟨(sB _).trans e3, (sC _).trans e4⟩
      · exact absurd e3 (p1ca_comp_ne n12)
  rcases m1 with m1 | m1
  · rcases Sym2.eq_iff.1 m1 with ⟨e1, e2⟩ | ⟨-, e2⟩
    · exact ⟨e1, (sB _).trans e2, k2⟩
    · exact absurd e2 (p1ca_comp_ne n01.symm)
  · exfalso
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m1) with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact absurd e2 (p1ca_comp_ne n12)
    · have h := f.φ.injective (((sB (pt 2)).trans e2).trans k2.1.symm)
      exact pt_ne_neg 2 (NTSph.comp_inj.1 h).2

/-- The isomorphism read on the main sphere `A`. -/
def p1ccA : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1caRestr (k := 2) f.φ 0 (pt 2) (p1cc_nodes_fix f).1

/-- **The isomorphisms of the forgetful chain**: the identity on `B` and `C`, and on `A` a
holomorphic automorphism of `S²` fixing `e₂`. -/
theorem p1cc_iso_chain :
    (∀ z, f.φ (NTSph.comp 2 0 z) = NTSph.comp 2 0 (p1ccA f z)) ∧
      (∀ z, f.φ (NTSph.comp 2 1 z) = NTSph.comp 2 1 z) ∧
      (∀ z, f.φ (NTSph.comp 2 2 z) = NTSph.comp 2 2 z) ∧ p1ccA f (pt 2) = pt 2 ∧
      ∀ z, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ccA f) z).comp (jStdMap z) =
        (jStdMap (p1ccA f z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ccA f) z) := by
  obtain ⟨hA2, hB2, hBn, hC2⟩ := p1cc_nodes_fix f
  have hg := f.holo
  have hB := nodeSa_eq_id_of_fix (p1caRestr_of (h0 := p1cc_fix_B f) (p1cc_fix_B f))
    (p1caRestr_of (h0 := p1cc_fix_B f) hBn) (p1caRestr_of (h0 := p1cc_fix_B f) hB2)
    (p1caRestr_holo (k := 2) f.φ 1 (pt 0) (p1cc_fix_B f) hg)
  have hC := eq_id_of_fix (ψ := p1caRestr (k := 2) f.φ 2 (pt 0) (p1cc_fix_C f)) (fun i => by
      fin_cases i
      · exact p1caRestr_of (p1cc_fix_C f)
      · exact p1caRestr_of (p1cc_fix_C1 f)
      · exact p1caRestr_of hC2)
    (p1caRestr_holo (k := 2) f.φ 2 (pt 0) (p1cc_fix_C f) hg)
  refine ⟨fun z => p1caRestr_spec (k := 2) f.φ 0 (pt 2) hA2 z, fun z => ?_, fun z => ?_,
    p1caRestr_of hA2, p1caRestr_holo (k := 2) f.φ 0 (pt 2) hA2 hg⟩
  · exact (p1caRestr_spec (k := 2) f.φ 1 (pt 0) (p1cc_fix_B f) z).trans (congrArg _ (hB z))
  · exact (p1caRestr_spec (k := 2) f.φ 2 (pt 0) (p1cc_fix_C f) z).trans (congrArg _ (hC z))

end Chain

/-! ## 3. The relation of the two sections -/

section Rel

variable {C : NTChart chain3 ntCentre3} {κ κ' : p1Conf3} {r r' : ℝ} (hR : P1coRad C κ r)
  (hR' : P1coRad C κ' r') {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r) (q' : p1coO C r')

/-- **The relation over `a₁ = a₂ = 0`** between a point `x` of the source chart (centre `κ`) and a
point `x'` of the target chart (centre `κ'`): `D` is a holomorphic automorphism of the main sphere
of the target domain onto that of the source domain, `D(e₂) = e₂`, and
`M_{κ'} ∘ exp(η') = M_κ ∘ exp(η) ∘ (D ⊔ id ⊔ id)`. -/
structure P1ccRel0 (C : NTChart chain3 ntCentre3) (κ κ' : p1Conf3) (x x' : (ntEuSc C) 0)
    (D : HolAutS2) : Prop where
  fix : D.φ (pt 2) = pt 2
  relA : ∀ z, p1CMapE00 C κ' x' (NTSph.comp 2 0 z) = p1CMapE00 C κ x (NTSph.comp 2 0 (D.φ z))
  relB : ∀ z, p1CMapE00 C κ' x' (NTSph.comp 2 1 z) = p1CMapE00 C κ x (NTSph.comp 2 1 z)
  relC : ∀ z, p1CMapE00 C κ' x' (NTSph.comp 2 2 z) = p1CMapE00 C κ x (NTSph.comp 2 2 z)

lemma p1ccObjF_00 (τ : Equiv.Perm (Fin 3)) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    p1CObjF hR hβ q τ = (p1CObj00 (C.δ 0) (p1CMapE00 C κ q.1.2) (hR.obj _ (p1co_lt q)).1
      (hR.obj _ (p1co_lt q)).2).forgetMarked (p1cdLab τ) (p1CObj00_forget τ _ _ _ _) := by
  unfold p1CObjF
  congr 1
  exact p1CObj_of_00 hR hβ q h₁ h₂

/-- **Isomorphic objects of two corner charts over `a₁ = a₂ = 0`**: the corners agree, the other
point is over `a₁ = a₂ = 0`, and the sections are related by an automorphism of the main sphere. -/
theorem p1cc_iso_zero {s s' : Fin 3} (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0)
    (f : (p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ q' (p1cdTau s'))) :
    s = s' ∧ q'.1.1.1 = 0 ∧ q'.1.1.2 = 0 ∧ ∃ D, P1ccRel0 C κ κ' q.1.2 q'.1.2 D := by
  obtain ⟨h₁', h₂'⟩ := p1cc_type_zero hR hR' hβ hβ q q' h₁ h₂ f.φ
  have hs := p1cc_corner_eq hR hR' hβ hβ q q' h₂ f.φ
  subst hs
  refine ⟨rfl, h₁', h₂', ?_⟩
  rw [p1ccObjF_00 hR hβ q _ h₁ h₂, p1ccObjF_00 hR' hβ q' _ h₁' h₂'] at f
  let g : (chain3Dom (p1cdTau s)).Iso (chain3Dom (p1cdTau s)) := f.φ.symm
  have hg : ∀ y, p1CMapE00 C κ q.1.2 (g.φ y) = p1CMapE00 C κ' q'.1.2 y := fun y => f.symm.comm y
  obtain ⟨hA, hB, hC, h2, hol⟩ := p1cc_iso_chain g
  refine ⟨⟨p1ccA g, (p1ccA g).symm, (p1ccA g).contMDiff, (p1ccA g).symm.contMDiff,
    (p1ccA g).symm_apply_apply, (p1ccA g).apply_symm_apply,
    fun y v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hol y)).symm⟩, h2, fun z => ?_, fun z => ?_,
    fun z => ?_⟩
  · exact (hg _).symm.trans (congrArg _ (hA z))
  · exact (hg _).symm.trans (congrArg _ (hB z))
  · exact (hg _).symm.trans (congrArg _ (hC z))

/-- **The relation gives an isomorphism.** -/
theorem p1cc_iso_of_rel (s : Fin 3) (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) (h₁' : q'.1.1.1 = 0)
    (h₂' : q'.1.1.2 = 0) {D : HolAutS2} (H : P1ccRel0 C κ κ' q.1.2 q'.1.2 D) :
    Nonempty ((p1CObjF hR hβ q (p1cdTau s)).Iso (p1CObjF hR' hβ q' (p1cdTau s))) := by
  rw [p1ccObjF_00 hR hβ q _ h₁ h₂, p1ccObjF_00 hR' hβ q' _ h₁' h₂']
  let F : ((p1CObj00 (C.δ 0) (p1CMapE00 C κ' q'.1.2) (hR'.obj _ (p1co_lt q')).1
      (hR'.obj _ (p1co_lt q')).2).forgetMarked (p1cdLab (p1cdTau s))
        (p1CObj00_forget (p1cdTau s) _ _ _ _)).Iso
      ((p1CObj00 (C.δ 0) (p1CMapE00 C κ q.1.2) (hR.obj _ (p1co_lt q)).1
      (hR.obj _ (p1co_lt q)).2).forgetMarked (p1cdLab (p1cdTau s))
        (p1CObj00_forget (p1cdTau s) _ _ _ _)) := by
    refine ⟨p1clsChainIso (p1cdTau s) D H.fix, fun x => ?_⟩
    change p1CMapE00 C κ q.1.2 (p1clsChainD D x) = p1CMapE00 C κ' q'.1.2 x
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
    rw [p1clsChainD_comp]
    fin_cases v
    · exact (H.relA z).symm
    · exact (H.relB z).symm
    · exact (H.relC z).symm
  exact ⟨F.symm⟩

end Rel

end GWMemoir
