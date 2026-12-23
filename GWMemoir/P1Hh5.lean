import GWMemoir.P1Hh4
import GWMemoir.P1CornerAutF

/-!
# The charts at a twisted centre on the chain of three spheres: isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12.  For a chart
with the conditions `P1hhOK`:

* `p1hhG`, `p1hhW`: the maps on the sphere which contains the main sphere, in the coordinate of the
  main sphere; `p1hhW_close`: they are `κ`-close to their models; `p1hhW_far`: away from the node
  they do not depend on the gluing parameters;
* **`p1hh_slice`**: a Möbius map between the main spheres which carries the node to the node and
  one map to the other fixes both slice points;
* **`p1hh_type`**: isomorphic objects have the same type;
* **`p1hh_lift`**: an isomorphism of two objects keeps the slice points;
* **`p1hh_aut`**, **`p1hh_inj`**, **`p1hh_iso_eq`**: automorphisms are trivial, isomorphic objects
  have the same parameter, and there is at most one isomorphism.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The maps on the main sphere -/

section Main

variable (β : ℝ → ℝ) (a₁ a₂ : ℂ) (u : chain3.X.S → S2)

open Classical in
/-- The untwisted map on the sphere which contains the main sphere, in the coordinate of the main
sphere. -/
def p1hhG (z : S2) : S2 :=
  if a₁ = 0 then u (NTSph.comp chain3.k 0 z)
  else if a₂ = 0 then p1NGl β a₁ (p1cgW1 u) z
  else p1cgGl11 u β a₁ a₂ ((p1c8ScAut a₁).ψ z)

/-- The twisted map on that sphere. -/
def p1hhW (A : P1hdTw chain3.X) (z : S2) : S2 := p1Mob (p1hhCx A a₁ a₂ z) (p1hhG β a₁ a₂ u z)

variable (A : P1hdTw chain3.X)

lemma p1hhW_00 (z : S2) : p1hhW β 0 a₂ u A z = A.act u (NTSph.comp chain3.k 0 z) := by
  rw [p1hhW, p1hhCx_zero, p1hhG, if_pos rfl]; rfl

lemma p1hhW_10 {a₁ : ℂ} (h : a₁ ≠ 0) (y : S2) :
    p1hhW β a₁ 0 u A (p1cgSc a₁ y) = p1hhMap10 A β a₁ u (Sum.inl y) := by
  rw [p1hhW, p1hhCx_10 A h, p1hhG, if_neg h, if_pos rfl]; rfl

lemma p1hhW_11 {a₁ a₂ : ℂ} (h : a₁ ≠ 0) (h' : a₂ ≠ 0) (y : S2) :
    p1hhW β a₁ a₂ u A (p1cgSc a₁ y) = p1hhMap11 A β a₁ a₂ u y := by
  rw [p1hhW, p1hhCx_11 A h h', p1hhG, if_neg h, if_neg h', ← p1c8ScAut_φ, (p1c8ScAut a₁).left]
  rfl

end Main

/-! ## 2. The slice points are fixed -/

section Slice

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} {κ e ε : ℝ} (h : P1hhRad C D κ e ε)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include h

lemma P1hhRad.ε_nonneg : 0 ≤ ε := by
  by_contra hε
  push Not at hε
  obtain ⟨z, hz⟩ := h.sep 0 0 0 0 (by rw [norm_zero]; exact D.spos) (by rw [norm_zero]; exact D.spos)
    (by rw [norm_zero]; exact D.spos) (by rw [norm_zero]; exact D.spos) Iff.rfl Iff.rfl
    ⟨id, id, contMDiff_id, contMDiff_id, fun _ => rfl, fun _ => rfl,
      fun y v => by rw [mfderiv_id]; rfl⟩ rfl (Or.inl (by simpa using hε))
  have := h.κpos
  simp only [id, dist_self] at hz
  linarith

lemma P1hhRad.lt_e {t : ℝ} (ht : 0 ≤ t) (h' : t < e / 2) : t < e := by linarith

include hβ in
/-- The maps are `κ`-close to their models. -/
lemma p1hhW_close {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₁ a₂ : ℂ} (h₁ : ‖a₁‖ < D.s)
    (h₂ : ‖a₂‖ < D.s) (z : S2) :
    dist (p1hhW β a₁ a₂ (p1hhU C x) D.A z) (p1hhX D.A a₁ a₂ z) < κ := by
  obtain ⟨p, hp⟩ := p1hhCx_mem D.A a₁ a₂ z
  unfold p1hhW p1hhX
  rw [hp]
  refine h.mod p _ _ (h.lt_e dist_nonneg ?_)
  unfold p1hhG
  split_ifs with h0 h0'
  · have := h.clo0 x hx (NTSph.comp chain3.k 0 z)
    rwa [p1hh_fold0] at this
  · exact h.clo10 hβ a₁ h0 h₁ x hx z
  · have := h.clo11 hβ a₁ a₂ h0 h₁ h0' h₂ x hx ((p1c8ScAut a₁).ψ z)
    rwa [← p1c8ScAut_φ, (p1c8ScAut a₁).right] at this

include hβ in
/-- **Away from the node the maps do not depend on the gluing parameters.** -/
lemma p1hhW_far (u : chain3.X.S → S2) {a₁ a₂ : ℂ} (h₁ : ‖a₁‖ < D.s) (h₂ : ‖a₂‖ < D.s) {z : S2}
    (hz : P1hfFar (p1hfRho D.s₁) z) :
    p1hhW β a₁ a₂ u D.A z = D.A.act u (NTSph.comp chain3.k 0 z) := by
  by_cases h0 : a₁ = 0
  · subst h0; exact p1hhW_00 β a₂ u D.A z
  have hρ₁ := h.exp_le h0 h₁
  have hf := h.flat
  have c1 : p1hfC (p1hhT1 D.A) a₁ z = p1hhCmp D.A 0 z :=
    p1hfC_main hf.fst hρ₁ (hz.imp id fun h' => (p1hf_c_div_lt hρ₁).le.trans h')
  have g1 : p1NGl β a₁ (p1cgW1 u) z = u (NTSph.comp chain3.k 0 z) :=
    p1cg_gl_far hβ a₁ _ (hz.imp id hρ₁.trans)
  by_cases h0' : a₂ = 0
  · subst h0'
    rw [p1hhW, p1hhCx_10 D.A h0, c1, p1hhG, if_neg h0, if_pos rfl, g1]; rfl
  have hρ₂ := h.exp_le h0' h₂
  have hρ0 := hf.pos
  have hle1 := h.rho_le
  have hS : p1cgSc a₁ ((p1c8ScAut a₁).ψ z) = z := (p1c8ScAut a₁).right z
  set y := (p1c8ScAut a₁).ψ z with hy
  have hfar : y = -pt 2 ∨ 1 / p1hfRho D.s₁ ≤ ‖nodeU_chart y‖ := by
    by_cases hy' : y = -pt 2
    · exact Or.inl hy'
    · refine Or.inr ?_
      have hzn : z ≠ -pt 2 := by rw [← hS]; exact p1cgSc_ne a₁ hy'
      have h3 := hz.resolve_left hzn
      rw [← hS, p1hh_norm_Sc a₁ hy'] at h3
      have h4 := p1hf_c_div_lt hρ₁
      have hc := p1hh_norm_c_pos a₁
      rw [div_lt_iff₀ hρ0] at h4
      rw [div_le_iff₀ hρ0]
      by_contra hlt
      push Not at hlt
      have h5 : ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ * p1hfRho D.s₁ < ‖nodeSa_c a₁‖ := by
        nlinarith
      nlinarith
  have hone : 1 ≤ 1 / p1hfRho D.s₁ := by rw [le_div_iff₀ hρ0]; linarith
  have c2 : p1hhC11 D.A a₁ a₂ y = p1hhCmp D.A 0 z := by
    rw [p1hhC11_main hf hρ₁ (h.norm_c_le h0 h₁) hρ₂
      (hfar.imp id fun h' => ((p1hf_c_div_lt hρ₂).le.trans hle1).trans (hone.trans h')),
      p1hhC10_far hf hρ₁ hfar, hS]
  have g2 : p1cgGl11 u β a₁ a₂ y = u (NTSph.comp chain3.k 0 z) := by
    rw [p1cg11_eq_10 u hβ (hfar.imp id fun h' => (hρ₂.trans hle1).trans (hone.trans h')),
      p1cgGl10_inl, hS, g1]
  rw [p1hhW, p1hhCx_11 D.A h0 h0', p1hhG, if_neg h0, if_neg h0', ← hy, c2, g2]; rfl

include hβ in
/-- **The slice points are fixed**: a Möbius map `m` between the main spheres which carries the node
to the node and the map of `x` to the map of `x'` fixes `e₀` and `e₁`. -/
theorem p1hh_slice {x x' : (ntEuSc C) 0} (hx : ‖x‖ < D.r) (hx' : ‖x'‖ < D.r) {a₁ a₂ a₁' a₂' : ℂ}
    (h₁ : ‖a₁‖ < D.s) (h₂ : ‖a₂‖ < D.s) (h₁' : ‖a₁'‖ < D.s) (h₂' : ‖a₂'‖ < D.s)
    (t₁ : a₁ = 0 ↔ a₁' = 0) (t₂ : a₂ = 0 ↔ a₂' = 0) (m : HolAutS2)
    (hm : m.φ (p1hhNd a₁) = p1hhNd a₁')
    (hc : ∀ z, p1hhW β a₁' a₂' (p1hhU C x') D.A (m.φ z) = p1hhW β a₁ a₂ (p1hhU C x) D.A z) :
    m.φ (pt 0) = pt 0 ∧ m.φ (pt 1) = pt 1 := by
  have hle : dist (m.φ (pt 0)) (pt 0) ≤ ε ∧ dist (m.φ (pt 1)) (pt 1) ≤ ε := by
    by_contra hlt
    have hlt' : ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1) := by
      by_contra h3
      push Not at h3
      exact hlt h3
    obtain ⟨z, hz⟩ := h.sep a₁ a₂ a₁' a₂' h₁ h₂ h₁' h₂' t₁ t₂ m hm hlt'
    have e1 := p1hhW_close h hβ hx' h₁' h₂' (m.φ z)
    have e2 := p1hhW_close h hβ hx h₁ h₂ z
    rw [hc z] at e1
    have := dist_triangle_left (p1hhX D.A a₁' a₂' (m.φ z)) (p1hhX D.A a₁ a₂ z)
      (p1hhW β a₁ a₂ (p1hhU C x) D.A z)
    linarith
  have hfix : ∀ i : Fin 3, ntCentre3.fold (NTSph.comp chain3.k 0 (pt i)) = pt i :=
    fun i => p1hh_fold0 _
  have hval : ∀ i : Fin 3, i ≠ 2 → p1hhU C x (NTSph.comp chain3.k 0 (pt i)) = pt i := h.slice hx
  constructor
  · refine h.sig0 x' hx' _ hle.1 ?_
    rw [← p1hhW_far h hβ _ h₁' h₂' (h.far0 _ hle.1), hc,
      p1hhW_far h hβ _ h₁ h₂ (h.far0 _ (by rw [dist_self]; exact h.ε_nonneg))]
    change p1Mob _ (p1hhU C x _) = p1Mob _ (ntCentre3.fold _)
    rw [hval 0 (by decide), hfix]
  · refine h.sig1 x' hx' _ hle.2 ?_
    rw [← p1hhW_far h hβ _ h₁' h₂' (h.far1 _ hle.2), hc,
      p1hhW_far h hβ _ h₁ h₂ (h.far1 _ (by rw [dist_self]; exact h.ε_nonneg))]
    change p1Mob _ (p1hhU C x _) = p1Mob _ (ntCentre3.fold _)
    rw [hval 1 (by decide), hfix]

end Slice

/-! ## 3. Isomorphisms of the domains -/

section Dom

/-- **An isomorphism which carries a parametrized component to another one is a Möbius map in the
parametrizations.** -/
lemma p1hh_mob {n : ℕ} {X Y : NodalSurface n} (f : X.Iso Y) {x : X.S} {y : Y.S} {g : S2 → X.S}
    {g' : S2 → Y.S} (h : P1soPar X x g) (h' : P1soPar Y y g') {p p' : S2}
    (hp : f.φ (g p) = g' p') :
    ∃ m : HolAutS2, (∀ z, f.φ (g z) = g' (m.φ z)) ∧ m.φ p = p' := by
  have h1 := p1hc_par_iso f h
  have h2 : f.φ (g p) ∈ connectedComponent (f.φ x) := h1.mem p
  have h3 : g' p' ∈ connectedComponent y := h'.mem p'
  have hK : p1soK Y (f.φ x) = p1soK Y y :=
    (p1soK_eq.2 h2).symm.trans ((congrArg (p1soK Y) hp).trans (p1soK_eq.2 h3))
  obtain ⟨m, hm⟩ := p1hc_par_unique h1 h' hK
  exact ⟨m, hm, h'.inj ((hm p).symm.trans hp)⟩

/-- An isomorphism of domains carries nodes to nodes. -/
lemma p1hh_node_mem {n : ℕ} {X Y : NodalSurface n} (f : X.Iso Y) {x y : X.S} {x' y' : Y.S}
    (hx : f.φ x = x') (hy : f.φ y = y') (h : s(x, y) ∈ X.nodes) : s(x', y') ∈ Y.nodes := by
  rw [← f.nodes, ← hx, ← hy]
  exact ⟨_, h, rfl⟩

variable {τ : Equiv.Perm (Fin 3)}

lemma p1hh_mark00 (f : (chain3Dom τ).Iso (chain3Dom τ)) (l : Fin 3) :
    f.φ (chain3.X.marked (chain3Lab l)) = chain3.X.marked (chain3Lab l) := by
  have e := f.marked (τ.symm l)
  change f.φ (chain3.X.marked (chain3Lab (τ (τ.symm l)))) =
    chain3.X.marked (chain3Lab (τ (τ.symm l))) at e
  rwa [τ.apply_symm_apply] at e

/-- **An automorphism of the chain with its three marked points is a Möbius map on the main sphere
which fixes the node.** -/
theorem p1hh_iso00 (f : (chain3Dom τ).Iso (chain3Dom τ)) :
    ∃ m : HolAutS2, (∀ z, f.φ (NTSph.comp chain3.k 0 z) = NTSph.comp chain3.k 0 (m.φ z)) ∧
      m.φ (pt 2) = pt 2 := by
  have hB : f.φ (NTSph.comp 2 1 (pt 0)) = NTSph.comp 2 1 (pt 0) := p1hh_mark00 f 2
  have hC : f.φ (NTSph.comp 2 2 (pt 0)) = NTSph.comp 2 2 (pt 0) := p1hh_mark00 f 0
  have sB := p1caRestr_spec (k := 2) f.φ 1 (pt 0) hB
  have sC := p1caRestr_spec (k := 2) f.φ 2 (pt 0) hC
  obtain ⟨x, hx⟩ : ∃ x : chain3.X.S, f.φ (NTSph.comp 2 0 (pt 2)) = x := ⟨_, rfl⟩
  have m1 : s(x, NTSph.comp 2 1 _) ∈ chain3.X.nodes :=
    p1hh_node_mem f hx (sB (pt 2)) p1cd00_node0
  have m2 : s(NTSph.comp 2 1 _, NTSph.comp 2 2 _) ∈ chain3.X.nodes :=
    p1hh_node_mem f (sB (-pt 2)) (sC (pt 2)) p1cd00_node1
  rw [chain3_nodes] at m1 m2
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have hC2 : f.φ (NTSph.comp 2 2 (pt 2)) = NTSph.comp 2 2 (pt 2) := by
    refine (sC (pt 2)).trans ?_
    rcases m2 with m2 | m2
    · rcases Sym2.eq_iff.1 m2 with ⟨e3, -⟩ | ⟨-, e4⟩
      · exact absurd e3 (p1ca_comp_ne n01.symm)
      · exact absurd e4 (p1ca_comp_ne n02.symm)
    · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m2) with ⟨-, e4⟩ | ⟨e3, -⟩
      · exact e4
      · exact absurd e3 (p1ca_comp_ne n12)
  have hA2 : f.φ (NTSph.comp 2 0 (pt 2)) = NTSph.comp 2 0 (pt 2) := by
    refine hx.trans ?_
    rcases m1 with m1 | m1
    · rcases Sym2.eq_iff.1 m1 with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact e1
      · exact absurd e2 (p1ca_comp_ne n01.symm)
    · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m1) with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact absurd e2 (p1ca_comp_ne n12)
      · exact absurd (f.φ.injective (hx.trans (e1.trans hC2.symm))) (p1ca_comp_ne n02)
  have hpar := p1soG_par (k := 2) (ψ := (NodalSurface.Iso.refl (chain3Dom τ)).φ)
    (NodalSurface.Iso.refl (chain3Dom τ)).holo 0
  exact p1hh_mob f hpar hpar hA2

/-- The first sphere of a domain on two spheres. -/
lemma p1hh_par_inl {n : ℕ} (z : Fin n → S22) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p) :
    P1soPar (twoSpheres.setMarked z hz hzn) (Sum.inl (pt 0) : S22) fun y => (Sum.inl y : S22) :=
  p1soG_par (k := 1) (ψ := (NodalSurface.Iso.refl (twoSpheres.setMarked z hz hzn)).φ)
    (NodalSurface.Iso.refl (twoSpheres.setMarked z hz hzn)).holo 0

variable {a a' : ℂ} {h0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {h0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}

lemma p1hh_mark10 (f : (p1CDom10F τ a h0 ha).Iso (p1CDom10F τ a' h0' ha')) (l : Fin 3) :
    f.φ (p1cdZ10 (nodeSa_c a) (chain3Lab l)) = p1cdZ10 (nodeSa_c a') (chain3Lab l) := by
  have e := f.marked (τ.symm l)
  change f.φ (p1cdZ10 (nodeSa_c a) (chain3Lab (τ (τ.symm l)))) =
    p1cdZ10 (nodeSa_c a') (chain3Lab (τ (τ.symm l))) at e
  rwa [τ.apply_symm_apply] at e

lemma p1hh_mark01 (f : (p1CDom01F τ a h0 ha).Iso (p1CDom01F τ a' h0' ha')) (l : Fin 3) :
    f.φ (p1cdZ01 (nodeSa_c a) (chain3Lab l)) = p1cdZ01 (nodeSa_c a') (chain3Lab l) := by
  have e := f.marked (τ.symm l)
  change f.φ (p1cdZ01 (nodeSa_c a) (chain3Lab (τ (τ.symm l)))) =
    p1cdZ01 (nodeSa_c a') (chain3Lab (τ (τ.symm l))) at e
  rwa [τ.apply_symm_apply] at e

/-- **Type `10`**: a Möbius map on the glued sphere, which fixes the marked point `e₀`. -/
theorem p1hh_iso10 (f : (p1CDom10F τ a h0 ha).Iso (p1CDom10F τ a' h0' ha')) :
    ∃ m : HolAutS2, (∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22)) ∧
      m.φ (pt 0) = pt 0 := by
  have hA := p1cdAdm10 (p1cdPar_c h0 ha)
  have hA' := p1cdAdm10 (p1cdPar_c h0' ha')
  exact p1hh_mob f
    (p1hh_par_inl (fun i => p1cdZ10 (nodeSa_c a) (p1cdLab τ i))
      (fun i j e => (p1cdLab τ).injective (hA.inj e)) fun i => hA.not_nodal _)
    (p1hh_par_inl (fun i => p1cdZ10 (nodeSa_c a') (p1cdLab τ i))
      (fun i j e => (p1cdLab τ).injective (hA'.inj e)) fun i => hA'.not_nodal _)
    (p1hh_mark10 f 2)

/-- **Type `01`**: a Möbius map on the main sphere, which fixes the node. -/
theorem p1hh_iso01 (f : (p1CDom01F τ a h0 ha).Iso (p1CDom01F τ a' h0' ha')) :
    ∃ m : HolAutS2, (∀ z : S2, f.φ (Sum.inl z : S22) = (Sum.inl (m.φ z) : S22)) ∧
      m.φ (pt 2) = pt 2 := by
  have hA := p1cdAdm01 (p1cdPar_c h0 ha)
  have hA' := p1cdAdm01 (p1cdPar_c h0' ha')
  have hR : f.φ (Sum.inr (pt 0) : S22) = (Sum.inr (pt 0) : S22) := p1hh_mark01 f 2
  have h3 : f.φ (Sum.inl (pt 2) : S22) = (Sum.inl (pt 2) : S22) := by
    obtain ⟨y, hy⟩ := nodeU_mapsTo_inr (g := f.φ) f.φ.continuous hR (pt 2)
    obtain ⟨x, hx⟩ : ∃ x : S22, f.φ (Sum.inl (pt 2) : S22) = x := ⟨_, rfl⟩
    have h2 : s(x, (Sum.inr y : S22)) ∈ twoSpheres.nodes :=
      p1hh_node_mem f (x := (Sum.inl (pt 2) : S22)) (y := (Sum.inr (pt 2) : S22)) hx hy rfl
    refine hx.trans ?_
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h2) with ⟨h4, -⟩ | ⟨-, h4⟩
    · exact h4
    · exact absurd h4 Sum.inr_ne_inl
  exact p1hh_mob f
    (p1hh_par_inl (fun i => p1cdZ01 (nodeSa_c a) (p1cdLab τ i))
      (fun i j e => (p1cdLab τ).injective (hA.inj e)) fun i => hA.not_nodal _)
    (p1hh_par_inl (fun i => p1cdZ01 (nodeSa_c a') (p1cdLab τ i))
      (fun i j e => (p1cdLab τ).injective (hA'.inj e)) fun i => hA'.not_nodal _)
    h3

/-- **Type `11`**: a Möbius map, which fixes the marked point `e₀`. -/
theorem p1hh_iso11 {b b' : ℂ} {k0 : b ≠ 0} {hb : ‖b‖ < 1 / 2} {k0' : b' ≠ 0} {hb' : ‖b'‖ < 1 / 2}
    (f : (p1CDom11F τ a b h0 ha k0 hb).Iso (p1CDom11F τ a' b' h0' ha' k0' hb')) :
    ∃ m : HolAutS2, (∀ z : S2, f.φ (z : S2) = m.φ z) ∧ m.φ (pt 0) = pt 0 := by
  let m : HolAutS2 :=
    { φ := f.φ
      ψ := f.φ.symm
      smooth_φ := f.φ.contMDiff
      smooth_ψ := f.φ.symm.contMDiff
      left := fun y => f.φ.symm_apply_apply y
      right := fun y => f.φ.apply_symm_apply y
      holo := fun y v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (f.holo y)).symm }
  refine ⟨m, fun _ => rfl, ?_⟩
  have e := f.marked (τ.symm 2)
  change f.φ (p1cdW (nodeSa_c a) (nodeSa_c b) (chain3Lab (τ (τ.symm 2)))) =
    p1cdW (nodeSa_c a') (nodeSa_c b') (chain3Lab (τ (τ.symm 2))) at e
  rw [τ.apply_symm_apply] at e
  have e1 : ∀ c c' : ℂ, p1cdW c c' (chain3Lab 2) = pt 0 := fun _ _ => p1cd_pt0_eq.symm
  rwa [e1, e1] at e

/-- Types `10` and `01` are not isomorphic: the marked points of the first type lie on both
spheres. -/
theorem p1hh_not_iso_10_01 (f : (p1CDom10F τ a h0 ha).Iso (p1CDom01F τ a' h0' ha')) : False := by
  have key : ∀ l, f.φ (p1cdZ10 (nodeSa_c a) (chain3Lab l)) =
      p1cdZ01 (nodeSa_c a') (chain3Lab l) := fun l => by
    have e := f.marked (τ.symm l)
    change f.φ (p1cdZ10 (nodeSa_c a) (chain3Lab (τ (τ.symm l)))) =
      p1cdZ01 (nodeSa_c a') (chain3Lab (τ (τ.symm l))) at e
    rwa [τ.apply_symm_apply] at e
  have k0 : f.φ (Sum.inr (pt 0) : S22) =
    (Sum.inr (nodeU_chart.symm (1 / nodeSa_c a')) : S22) := key 0
  have k2 : f.φ (Sum.inl (pt 0) : S22) = (Sum.inr (pt 0) : S22) := key 2
  have s0 : f.φ.symm (Sum.inr (nodeU_chart.symm (1 / nodeSa_c a')) : S22) =
      (Sum.inr (pt 0) : S22) := by rw [← k0]; exact f.φ.symm_apply_apply _
  have s2 : f.φ.symm (Sum.inr (pt 0) : S22) = (Sum.inl (pt 0) : S22) := by
    rw [← k2]; exact f.φ.symm_apply_apply _
  let g : S22 → S22 := f.φ.symm
  have hg : Continuous g := f.φ.symm.continuous
  have hc : IsPreconnected (g '' range (Sum.inr : S2 → S22)) :=
    (isConnected_range continuous_inr).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl (pt 0)) ⟨_, ⟨pt 0, rfl⟩, s2⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨nodeU_chart.symm (1 / nodeSa_c a'), rfl⟩, rfl⟩
  exact Sum.inl_ne_inr (hy.trans s0)

end Dom

/-! ## 4. The slice points under isomorphisms of the objects -/

section Fix

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} {κ e ε : ℝ} (h : P1hhRad C D κ e ε)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {x x' : (ntEuSc C) 0} (hx : ‖x‖ < D.r) (hx' : ‖x'‖ < D.r)
  {τ : Equiv.Perm (Fin 3)}

include h hβ hx hx'

lemma p1hh_fix00 (f : (chain3Dom τ).Iso (chain3Dom τ))
    (hc : ∀ z, D.A.act (p1hhU C x') (f.φ z) = D.A.act (p1hhU C x) z) :
    f.φ (NTSph.comp chain3.k 0 (pt 0)) = NTSph.comp chain3.k 0 (pt 0) ∧
      f.φ (NTSph.comp chain3.k 0 (pt 1)) = NTSph.comp chain3.k 0 (pt 1) := by
  obtain ⟨m, hm, m2⟩ := p1hh_iso00 f
  have h0 : ‖(0 : ℂ)‖ < D.s := by rw [norm_zero]; exact D.spos
  obtain ⟨e0, e1⟩ := p1hh_slice h hβ hx hx' h0 h0 h0 h0 Iff.rfl Iff.rfl m
    (by rw [p1hhNd_zero, m2]) fun z => by
      rw [p1hhW_00, p1hhW_00, ← hm]; exact hc _
  exact ⟨(hm _).trans (congrArg _ e0), (hm _).trans (congrArg _ e1)⟩

variable {a a' : ℂ} {h0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {h0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
  (has : ‖a‖ < D.s) (has' : ‖a'‖ < D.s)

include has has'

lemma p1hh_fix01 (f : (p1CDom01F τ a h0 ha).Iso (p1CDom01F τ a' h0' ha'))
    (hc : ∀ z : S22, p1hhMap01 D.A β a' (p1hhU C x') (f.φ z) = p1hhMap01 D.A β a (p1hhU C x) z) :
    f.φ (Sum.inl (pt 0) : S22) = (Sum.inl (pt 0) : S22) ∧
      f.φ (Sum.inl (pt 1) : S22) = (Sum.inl (pt 1) : S22) := by
  obtain ⟨m, hm, m2⟩ := p1hh_iso01 f
  have hz : ‖(0 : ℂ)‖ < D.s := by rw [norm_zero]; exact D.spos
  obtain ⟨e0, e1⟩ := p1hh_slice h hβ hx hx' hz has hz has' Iff.rfl
    (iff_of_false h0 h0') m (by rw [p1hhNd_zero, m2]) fun z => by
      rw [p1hhW_00, p1hhW_00]
      have h2 := hc (Sum.inl z)
      rw [hm] at h2
      exact h2
  exact ⟨(hm _).trans (congrArg _ e0), (hm _).trans (congrArg _ e1)⟩

omit h hβ hx hx' has has' in
/-- A Möbius map between two glued spheres in the coordinates of the main spheres. -/
lemma p1hh_conj (h0 : a ≠ 0) (h0' : a' ≠ 0) (m : HolAutS2) (m0 : m.φ (pt 0) = pt 0) :
    (∃ m' : HolAutS2, (∀ y, m'.φ (p1cgSc a y) = p1cgSc a' (m.φ y)) ∧
      m'.φ (p1hhNd a) = p1hhNd a') := by
  have hN : ∀ {b : ℂ}, b ≠ 0 → p1hhNd b = p1cgSc b (pt 0) := fun {b} hb => by
    rw [p1hhNd_ne hb]
    conv_rhs => rw [p1cd_pt0_eq]
    rw [p1cgSc_chi, mul_one]
  have key : ∀ y, (p1MAutComp (p1c8ScAut a).symm (p1MAutComp m (p1c8ScAut a'))).φ (p1cgSc a y) =
      p1cgSc a' (m.φ y) := fun y => by
    change p1cgSc a' (m.φ ((p1c8ScAut a).ψ ((p1c8ScAut a).φ y))) = _
    rw [(p1c8ScAut a).left]
  exact ⟨_, key, by rw [hN h0, hN h0', key, m0]⟩

lemma p1hh_fix10 (f : (p1CDom10F τ a h0 ha).Iso (p1CDom10F τ a' h0' ha'))
    (hc : ∀ z : S22, p1hhMap10 D.A β a' (p1hhU C x') (f.φ z) = p1hhMap10 D.A β a (p1hhU C x) z) :
    f.φ (Sum.inl (p1cdP (nodeSa_c a)) : S22) = (Sum.inl (p1cdP (nodeSa_c a')) : S22) ∧
      f.φ (Sum.inl (p1cdQ (nodeSa_c a)) : S22) = (Sum.inl (p1cdQ (nodeSa_c a')) : S22) := by
  obtain ⟨m, hm, m0⟩ := p1hh_iso10 f
  obtain ⟨m', hm', m2⟩ := p1hh_conj h0 h0' m m0
  have hz : ‖(0 : ℂ)‖ < D.s := by rw [norm_zero]; exact D.spos
  obtain ⟨e0, e1⟩ := p1hh_slice h hβ hx hx' has hz has' hz (iff_of_false h0 h0') Iff.rfl m' m2
    fun z => by
      obtain ⟨y, rfl⟩ : ∃ y, p1cgSc a y = z := ⟨_, (p1c8ScAut a).right z⟩
      rw [hm', p1hhW_10 _ _ _ h0, p1hhW_10 _ _ _ h0']
      have h2 := hc (Sum.inl y)
      rw [hm] at h2
      exact h2
  rw [← (p1csg_Sc_pt0 a _).2 rfl, hm'] at e0
  rw [← (p1csg_Sc_pt1 a _).2 rfl, hm'] at e1
  refine ⟨(hm _).trans (congrArg _ ((p1csg_Sc_pt0 a' _).1 (e0.trans ?_))),
    (hm _).trans (congrArg _ ((p1csg_Sc_pt1 a' _).1 (e1.trans ?_)))⟩
  · exact (p1csg_Sc_pt0 a _).2 rfl
  · exact (p1csg_Sc_pt1 a _).2 rfl

lemma p1hh_fix11 {b b' : ℂ} {k0 : b ≠ 0} {hb : ‖b‖ < 1 / 2} {k0' : b' ≠ 0} {hb' : ‖b'‖ < 1 / 2}
    (hbs : ‖b‖ < D.s) (hbs' : ‖b'‖ < D.s)
    (f : (p1CDom11F τ a b h0 ha k0 hb).Iso (p1CDom11F τ a' b' h0' ha' k0' hb'))
    (hc : ∀ z : S2, p1hhMap11 D.A β a' b' (p1hhU C x') (f.φ z) =
      p1hhMap11 D.A β a b (p1hhU C x) z) :
    f.φ (p1cdP (nodeSa_c a) : S2) = (p1cdP (nodeSa_c a') : S2) ∧
      f.φ (p1cdQ (nodeSa_c a) : S2) = (p1cdQ (nodeSa_c a') : S2) := by
  obtain ⟨m, hm, m0⟩ := p1hh_iso11 f
  obtain ⟨m', hm', m2⟩ := p1hh_conj h0 h0' m m0
  obtain ⟨e0, e1⟩ := p1hh_slice h hβ hx hx' has hbs has' hbs' (iff_of_false h0 h0')
    (iff_of_false k0 k0') m' m2 fun z => by
      obtain ⟨y, rfl⟩ : ∃ y, p1cgSc a y = z := ⟨_, (p1c8ScAut a).right z⟩
      rw [hm', p1hhW_11 _ _ _ h0 k0, p1hhW_11 _ _ _ h0' k0']
      have h2 := hc y
      rw [hm] at h2
      exact h2
  rw [← (p1csg_Sc_pt0 a _).2 rfl, hm'] at e0
  rw [← (p1csg_Sc_pt1 a _).2 rfl, hm'] at e1
  refine ⟨(hm _).trans ((p1csg_Sc_pt0 a' _).1 (e0.trans ?_)),
    (hm _).trans ((p1csg_Sc_pt1 a' _).1 (e1.trans ?_))⟩
  · exact (p1csg_Sc_pt0 a _).2 rfl
  · exact (p1csg_Sc_pt1 a _).2 rfl

end Fix

/-! ## 5. Isomorphisms of the objects -/

section Five

/-- Type `10` with the slice points: an isomorphism forces equal domains and equal maps. -/
lemma p1hh5_10 {d : ℝ} {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'} {u u' : S22 → S2}
    {hr : P1NReg0 d u} {har : P1NArea0 u} {hr' : P1NReg0 d u'} {har' : P1NArea0 u'}
    (f : (p1NObjM d u (p1cdZ10 c) (p1cdAdm10 hc) hr har).Iso
      (p1NObjM d u' (p1cdZ10 c') (p1cdAdm10 hc') hr' har')) :
    c = c' ∧ p1NObjM d u (p1cdZ10 c) (p1cdAdm10 hc) hr har =
      p1NObjM d u' (p1cdZ10 c') (p1cdAdm10 hc') hr' har' := by
  obtain ⟨rfl, hid⟩ := p1ca10c_iso_id (hc := hc) (hc' := hc') f.φ
  refine ⟨rfl, p1ca_sm_ext rfl (heq_of_eq (funext fun x => ?_))⟩
  exact (f.comm x).symm.trans (congrArg u' (hid x))

/-- Type `01` with the slice points. -/
lemma p1hh5_01 {d : ℝ} {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'} {u u' : S22 → S2}
    {hr : P1NReg0 d u} {har : P1NArea0 u} {hr' : P1NReg0 d u'} {har' : P1NArea0 u'}
    (f : (p1NObjM d u (p1cdZ01 c) (p1cdAdm01 hc) hr har).Iso
      (p1NObjM d u' (p1cdZ01 c') (p1cdAdm01 hc') hr' har')) :
    c = c' ∧ p1NObjM d u (p1cdZ01 c) (p1cdAdm01 hc) hr har =
      p1NObjM d u' (p1cdZ01 c') (p1cdAdm01 hc') hr' har' := by
  obtain ⟨rfl, hid⟩ := p1ca01c_iso_id (hc := hc) (hc' := hc') f.φ
  refine ⟨rfl, p1ca_sm_ext rfl (heq_of_eq (funext fun x => ?_))⟩
  exact (f.comm x).symm.trans (congrArg u' (hid x))

/-- Type `11` with the slice points. -/
lemma p1hh5_11 {d : ℝ} {a₁ a₂ a₁' a₂' : ℂ} {h₁ : a₁ ≠ 0} {k₁ : ‖a₁‖ < 1 / 2} {h₂ : a₂ ≠ 0}
    {k₂ : ‖a₂‖ < 1 / 2} {h₁' : a₁' ≠ 0} {k₁' : ‖a₁'‖ < 1 / 2} {h₂' : a₂' ≠ 0}
    {k₂' : ‖a₂'‖ < 1 / 2} {u u' : S2 → S2} {hw : Injective (p1cdW (nodeSa_c a₁) (nodeSa_c a₂))}
    {hw' : Injective (p1cdW (nodeSa_c a₁') (nodeSa_c a₂'))} {h3 : 3 ≤ 5}
    {hr : P1NRegSa a₁ h₁ k₁ u} {har : P1NAreaSa a₁ h₁ k₁ u} {hr' : P1NRegSa a₁' h₁' k₁' u'}
    {har' : P1NAreaSa a₁' h₁' k₁' u'}
    (f : (p1NObjSphM h₁ k₁ d u _ hw h3 hr har).Iso (p1NObjSphM h₁' k₁' d u' _ hw' h3 hr' har')) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ p1NObjSphM h₁ k₁ d u _ hw h3 hr har =
      p1NObjSphM h₁' k₁' d u' _ hw' h3 hr' har' := by
  obtain ⟨rfl, rfl, hid⟩ := p1ca11_iso_id (h01 := h₁) (h1 := k₁) (h02 := h₂) (h2 := k₂)
    (k01 := h₁') (k1 := k₁') (k02 := h₂') (k2 := k₂') f.φ
  refine ⟨rfl, rfl, p1ca_sm_ext rfl (heq_of_eq (funext fun x => ?_))⟩
  exact (f.comm x).symm.trans (congrArg u' (hid x))

end Five

section Obj

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (h : P1hhOK C D) (q q' : p1hhO C hβ D)

open Classical in
/-- **The number of nodes**: two over `a₁ = a₂ = 0`, one if exactly one of `a₁`, `a₂` is `0`, none
otherwise. -/
theorem p1hhObj_ncard : (p1hhObj h q).dom.nodes.ncard =
    (if q.1.1.1 = 0 then 1 else 0) + (if q.1.1.2 = 0 then 1 else 0) := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [(p1hhObj_dom_u_00 h q h₁ h₂).1, if_pos h₁, if_pos h₂]; exact p1cd00_nodes_ncard
    · rw [(p1hhObj_dom_u_01 h q h₁ h₂).1, if_pos h₁, if_neg h₂]; exact ncard_singleton _
  · by_cases h₂ : q.1.1.2 = 0
    · rw [(p1hhObj_dom_u_10 h q h₁ h₂).1, if_neg h₁, if_pos h₂]; exact ncard_singleton _
    · rw [(p1hhObj_dom_u_11 h q h₁ h₂).1, if_neg h₁, if_neg h₂]; exact ncard_empty _

/-- **Isomorphic objects have the same type.** -/
theorem p1hh_type (f : (p1hhObj h q).Iso (p1hhObj h q')) :
    (q.1.1.1 = 0 ↔ q'.1.1.1 = 0) ∧ (q.1.1.2 = 0 ↔ q'.1.1.2 = 0) := by
  have key : ∀ q q' : p1hhO C hβ D, q.1.1.1 ≠ 0 → q.1.1.2 = 0 → q'.1.1.1 = 0 → q'.1.1.2 ≠ 0 →
      (p1hhObj h q).dom.Iso (p1hhObj h q').dom → False := fun q q' h₁ h₂ h₁' h₂' g => by
    have k : ∀ X Y : NodalSurface 3, X = p1CDom10F D.lab q.1.1.1 h₁ (p1hh_half₁ q) →
        Y = p1CDom01F D.lab q'.1.1.2 h₂' (p1hh_half₂ q') → X.Iso Y → False := by
      rintro _ _ rfl rfl g
      exact p1hh_not_iso_10_01 g
    exact k _ _ (p1hhObj_dom_u_10 h q h₁ h₂).1 (p1hhObj_dom_u_01 h q' h₁' h₂').1 g
  have hn := p1cd_nodes_ncard f.φ
  rw [p1hhObj_ncard, p1hhObj_ncard] at hn
  by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0 <;>
    by_cases h₁' : q'.1.1.1 = 0 <;> by_cases h₂' : q'.1.1.2 = 0 <;>
    first
    | exact ⟨iff_of_true h₁ h₁', iff_of_true h₂ h₂'⟩
    | exact ⟨iff_of_true h₁ h₁', iff_of_false h₂ h₂'⟩
    | exact ⟨iff_of_false h₁ h₁', iff_of_true h₂ h₂'⟩
    | exact ⟨iff_of_false h₁ h₁', iff_of_false h₂ h₂'⟩
    | exact (key q q' h₁ h₂ h₁' h₂' f.φ).elim
    | exact (key q' q h₁' h₂' h₁ h₂ f.φ.symm).elim
    | (exfalso; simp [h₁, h₂, h₁', h₂'] at hn; done)

/-- **An isomorphism of two objects keeps the slice points**: it is an isomorphism of the objects
with the slice points. -/
theorem p1hh_lift (f : (p1hhObj h q).Iso (p1hhObj h q')) :
    ∃ g : (p1hhObj5 h q).Iso (p1hhObj5 h q'), ∀ z, g.φ.φ z = f.φ.φ z := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  obtain ⟨t₁, t₂⟩ := p1hh_type h q q' f
  have hx := p1hh_norm_lt q
  have hx' := p1hh_norm_lt q'
  suffices H : f.φ.φ ((p1hhObj5 h q).dom.marked 0) = (p1hhObj5 h q').dom.marked 0 ∧
      f.φ.φ ((p1hhObj5 h q).dom.marked 1) = (p1hhObj5 h q').dom.marked 1 from
    ⟨p1caLift f H.1 H.2, fun _ => rfl⟩
  have red : ∀ X X' : StableMap omS2 5 3 (C.δ 0), X = p1hhObj5 h q → X' = p1hhObj5 h q' →
      (∀ (hX hX') (f : (X.forgetMarked (p1cdLab D.lab) hX).Iso
        (X'.forgetMarked (p1cdLab D.lab) hX')),
        f.φ.φ (X.dom.marked 0) = X'.dom.marked 0 ∧ f.φ.φ (X.dom.marked 1) = X'.dom.marked 1) →
      f.φ.φ ((p1hhObj5 h q).dom.marked 0) = (p1hhObj5 h q').dom.marked 0 ∧
      f.φ.φ ((p1hhObj5 h q).dom.marked 1) = (p1hhObj5 h q').dom.marked 1 := by
    rintro _ _ rfl rfl H
    exact H _ _ f
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' := t₁.1 h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' := t₂.1 h₂
      refine red _ _ (p1hhObj5_of_00 h q h₁ h₂).symm (p1hhObj5_of_00 h q' h₁' h₂').symm
        fun _ _ f => ?_
      exact p1hh_fix00 hR hβ hx hx' (τ := D.lab) f.φ f.comm
    · have h₂' := fun h' => h₂ (t₂.2 h')
      refine red _ _ (p1hhObj5_of_01 h q h₁ h₂).symm (p1hhObj5_of_01 h q' h₁' h₂').symm
        fun _ _ f => ?_
      exact p1hh_fix01 hR hβ hx hx' (p1hh_lt₂ q) (p1hh_lt₂ q') (τ := D.lab) (h0 := h₂)
        (ha := p1hh_half₂ q) (h0' := h₂') (ha' := p1hh_half₂ q') f.φ f.comm
  · have h₁' := fun h' => h₁ (t₁.2 h')
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' := t₂.1 h₂
      refine red _ _ (p1hhObj5_of_10 h q h₁ h₂).symm (p1hhObj5_of_10 h q' h₁' h₂').symm
        fun _ _ f => ?_
      exact p1hh_fix10 hR hβ hx hx' (p1hh_lt₁ q) (p1hh_lt₁ q') (τ := D.lab) (h0 := h₁)
        (ha := p1hh_half₁ q) (h0' := h₁') (ha' := p1hh_half₁ q') f.φ f.comm
    · have h₂' := fun h' => h₂ (t₂.2 h')
      refine red _ _ (p1hhObj5_of_11 h q h₁ h₂).symm (p1hhObj5_of_11 h q' h₁' h₂').symm
        fun _ _ f => ?_
      exact p1hh_fix11 hR hβ hx hx' (p1hh_lt₁ q) (p1hh_lt₁ q') (τ := D.lab) (h0 := h₁)
        (ha := p1hh_half₁ q) (h0' := h₁') (ha' := p1hh_half₁ q') (k0 := h₂)
        (hb := p1hh_half₂ q) (k0' := h₂') (hb' := p1hh_half₂ q') (p1hh_lt₂ q) (p1hh_lt₂ q')
        f.φ f.comm

/-- **An isomorphism of two objects forces equal gluing parameters and equal objects.** -/
theorem p1hh_iso (f : (p1hhObj h q).Iso (p1hhObj h q')) :
    q.1.1 = q'.1.1 ∧ p1hhObj5 h q = p1hhObj5 h q' := by
  obtain ⟨g, -⟩ := p1hh_lift h q q' f
  obtain ⟨t₁, t₂⟩ := p1hh_type h q q' f
  clear f
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' := t₁.1 h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' := t₂.1 h₂
      refine ⟨Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm), ?_⟩
      revert g
      rw [p1hhObj5_of_00 h q h₁ h₂, p1hhObj5_of_00 h q' h₁' h₂']
      intro g
      exact p1CObj00_congr _ _ _ _ (p1ca00_obj g) _ _
    · have h₂' := fun h' => h₂ (t₂.2 h')
      revert g
      rw [p1hhObj5_of_01 h q h₁ h₂, p1hhObj5_of_01 h q' h₁' h₂']
      intro g
      obtain ⟨hc, he⟩ := p1hh5_01 (hc := p1cdPar_c h₂ (p1hh_half₂ q))
        (hc' := p1cdPar_c h₂' (p1hh_half₂ q')) g
      exact ⟨Prod.ext (h₁.trans h₁'.symm) (nodeSa_c_injective h₂ h₂' hc), he⟩
  · have h₁' := fun h' => h₁ (t₁.2 h')
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' := t₂.1 h₂
      revert g
      rw [p1hhObj5_of_10 h q h₁ h₂, p1hhObj5_of_10 h q' h₁' h₂']
      intro g
      obtain ⟨hc, he⟩ := p1hh5_10 (hc := p1cdPar_c h₁ (p1hh_half₁ q))
        (hc' := p1cdPar_c h₁' (p1hh_half₁ q')) g
      exact ⟨Prod.ext (nodeSa_c_injective h₁ h₁' hc) (h₂.trans h₂'.symm), he⟩
    · have h₂' := fun h' => h₂ (t₂.2 h')
      revert g
      rw [p1hhObj5_of_11 h q h₁ h₂, p1hhObj5_of_11 h q' h₁' h₂']
      intro g
      obtain ⟨e1, e2, he⟩ := p1hh5_11 (h₂ := h₂) (k₂ := p1hh_half₂ q) (h₂' := h₂')
        (k₂' := p1hh_half₂ q') g
      exact ⟨Prod.ext e1 e2, he⟩

/-- Every automorphism of an object with the slice points is the identity. -/
theorem p1hh_aut5 (g : (p1hhObj5 h q).Iso (p1hhObj5 h q)) : g = StableMap.Iso.refl _ := by
  by_cases h₁ : q.1.1.1 = 0 <;> by_cases h₂ : q.1.1.2 = 0
  · revert g
    rw [p1hhObj5_of_00 h q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => p1ca00_iso_id g.φ z
  · revert g
    rw [p1hhObj5_of_01 h q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca01c_iso_id (hc := p1cdPar_c h₂ (p1hh_half₂ q))
      (hc' := p1cdPar_c h₂ (p1hh_half₂ q)) g.φ).2 z
  · revert g
    rw [p1hhObj5_of_10 h q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca10c_iso_id (hc := p1cdPar_c h₁ (p1hh_half₁ q))
      (hc' := p1cdPar_c h₁ (p1hh_half₁ q)) g.φ).2 z
  · revert g
    rw [p1hhObj5_of_11 h q h₁ h₂]
    intro g
    exact StableMap.Iso.ext fun z => (p1ca11_iso_id (h01 := h₁) (h1 := p1hh_half₁ q)
      (h02 := h₂) (h2 := p1hh_half₂ q) (k01 := h₁) (k1 := p1hh_half₁ q) (k02 := h₂)
      (k2 := p1hh_half₂ q) g.φ).2.2 z

/-- **Every automorphism of an object is the identity**: the isotropy of the chart is trivial. -/
theorem p1hh_aut (f : (p1hhObj h q).Iso (p1hhObj h q)) : f = StableMap.Iso.refl _ := by
  obtain ⟨g, hg⟩ := p1hh_lift h q q f
  have e := p1hh_aut5 h q g
  exact StableMap.Iso.ext fun z => (hg z).symm.trans (congrArg (fun k => k.φ.φ z) e)

/-- **Isomorphic objects have the same parameter** (Proposition 3.12), for the standard neck charts
with shifts `s₀ⱼ = 1`. -/
theorem p1hh_inj (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (f : (p1hhObj h q).Iso (p1hhObj h q')) : q = q' := by
  obtain ⟨ha, he⟩ := p1hh_iso h q q' f
  have hu : HEq (p1hhObj h q).u (p1hhObj h q').u := by
    change HEq (p1hhObj5 h q).u (p1hhObj5 h q').u
    rw [he]
  have hA := p1cu_lt_spA1 (p1hhOld q)
  have hc := p1cu_core (p1hhOld q)
  have hc' : ntProj C hβ (p1ccrPar q.1.1) q'.1.2 = q'.1.2 := by
    rw [ha]; exact p1cu_core (p1hhOld q')
  have ha₁ : q'.1.1.1 = q.1.1.1 := by rw [ha]
  have ha₂ : q'.1.1.2 = q.1.1.2 := by rw [ha]
  suffices hx : q.1.2 = q'.1.2 from Subtype.ext (Prod.ext ha hx)
  have tw : ∀ {X : Type} {c : X → p1Conf3} {v v' : X → S2},
      (fun x => p1Mob (c x) (v x)) = (fun x => p1Mob (c x) (v' x)) → v = v' :=
    fun e => funext fun x => p1Mob_injective _ (congrFun e x)
  by_cases h₁ : q.1.1.1 = 0
  · have h₁' : q'.1.1.1 = 0 := ha₁.trans h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' : q'.1.1.2 = 0 := ha₂.trans h₂
      have e := eq_of_heq (((p1hhObj_dom_u_00 h q h₁ h₂).2.symm.trans hu).trans
        (p1hhObj_dom_u_00 h q' h₁' h₂').2)
      refine p1ci_map00_inj C hL p1Std ?_
      have e2 : p1hhU C q.1.2 = p1hhU C q'.1.2 := tw e
      exact congrArg (fun v : chain3.X.S → S2 => fun x => p1Mob p1Std (v x)) e2
    · have h₂' : q'.1.1.2 ≠ 0 := ha₂ ▸ h₂
      have e := eq_of_heq (((p1hhObj_dom_u_01 h q h₁ h₂).2.symm.trans hu).trans
        (p1hhObj_dom_u_01 h q' h₁' h₂').2)
      rw [ha₂] at e
      refine p1ci_inj01 C h1 hL hβ p1Std hA hc hc' h₂ ?_
      have e2 : p1cgGl01 (p1hhU C q.1.2) β q.1.1.2 = p1cgGl01 (p1hhU C q'.1.2) β q.1.1.2 := tw e
      exact congrArg (fun v : twoSpheres.S → S2 => fun x => p1Mob p1Std (v x)) e2
  · have h₁' : q'.1.1.1 ≠ 0 := ha₁ ▸ h₁
    by_cases h₂ : q.1.1.2 = 0
    · have h₂' : q'.1.1.2 = 0 := ha₂.trans h₂
      have e := eq_of_heq (((p1hhObj_dom_u_10 h q h₁ h₂).2.symm.trans hu).trans
        (p1hhObj_dom_u_10 h q' h₁' h₂').2)
      rw [ha₁] at e
      refine p1ci_inj10 C h1 hL hβ p1Std hA hc hc' h₁ ?_
      have e2 : p1cgGl10 (p1hhU C q.1.2) β q.1.1.1 = p1cgGl10 (p1hhU C q'.1.2) β q.1.1.1 := tw e
      exact congrArg (fun v : twoSpheres.S → S2 => fun x => p1Mob p1Std (v x)) e2
    · have h₂' : q'.1.1.2 ≠ 0 := ha₂ ▸ h₂
      have e := eq_of_heq (((p1hhObj_dom_u_11 h q h₁ h₂).2.symm.trans hu).trans
        (p1hhObj_dom_u_11 h q' h₁' h₂').2)
      rw [ha₁, ha₂] at e
      refine p1ci_inj11 C h1 hL hβ p1Std hA hc hc' h₁ h₂ ?_
      have e2 : p1cgGl11 (p1hhU C q.1.2) β q.1.1.1 q.1.1.2 =
        p1cgGl11 (p1hhU C q'.1.2) β q.1.1.1 q.1.1.2 := tw e
      exact congrArg (fun v : S2 → S2 => fun x => p1Mob p1Std (v x)) e2

/-- **There is at most one isomorphism between two objects of the chart.** -/
theorem p1hh_iso_eq (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (f g : (p1hhObj h q).Iso (p1hhObj h q')) : f = g := by
  obtain rfl := p1hh_inj h q q' h1 hL f
  rw [p1hh_aut h q f, p1hh_aut h q g]

end Obj

end GWMemoir
