import GWMemoir.P1CornerDomIso
import GWMemoir.NTObjCoreArea

/-!
# Automorphisms of the domains of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.3 (p. 3),
Definition 2.12 (third condition, p. 30) and Proposition 3.12 (p. 69), for the four types of
domains of the corner charts of `M̄₀,₃(ℙ¹, 1)` (`GWMemoir.P1CornerDom`).  An isomorphism between
two domains of one type keeps each sphere (the marked points `σ₁`, `z_k`, `z_i` lie on the three
spheres `A`, `B`, `C` of the chain), fixes the nodal points, and fixes three special points on
each sphere, so it is the identity.

## Main results

* `p1caPr k v`: the projection of `NTSph k` onto its component `v` (`pt 0` off it), smooth;
  `p1caRestr g v z₀`: a diffeomorphism `g` of `NTSph k` fixing `comp v z₀`, read on the
  component `v`, a diffeomorphism of `S²`; **`p1caRestr_holo`**: `j`-holomorphic if `g` is;
* **`p1ca_id_of_fix3`**: a `j`-holomorphic diffeomorphism of `S²` fixing three distinct points
  `χ⁻¹ a, χ⁻¹ b, χ⁻¹ c` is the identity;
* **`p1ca00_iso_id`**: every automorphism of the chain `p1CDom00` (with its five marked points)
  is the identity; `p1ca00_iso_eq_refl`, `p1ca00_isStable`;
* **`p1ca10c_iso_id`**, **`p1ca01c_iso_id`**, **`p1ca11_iso_id`**: an isomorphism between two
  domains of type `10`, `01`, `11` forces equal gluing constants, and it is the identity;
  `p1ca10_iso_id`, `p1ca01_iso_id` over the gluing parameters.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Reading a diffeomorphism of a tree of spheres on one component -/

section Restr

variable {k : ℕ}

/-- The projection of `NTSph k` onto the component `v`: `comp v z ↦ z`, other components
`↦ e₀`. -/
def p1caPr (k : ℕ) (v : Fin (k + 1)) (y : NTSph k) : S2 :=
  if (NTSph.proj k y).1 = v then (NTSph.proj k y).2 else pt 0

lemma p1caPr_comp (v w : Fin (k + 1)) (z : S2) :
    p1caPr k v (NTSph.comp k w z) = if w = v then z else pt 0 := by
  unfold p1caPr
  rw [NTSph.proj_comp]

@[simp] lemma p1caPr_comp_self (v : Fin (k + 1)) (z : S2) :
    p1caPr k v (NTSph.comp k v z) = z := by
  rw [p1caPr_comp, if_pos rfl]

lemma p1caPr_comp_fun (v w : Fin (k + 1)) :
    p1caPr k v ∘ NTSph.comp k w = fun z => if w = v then z else pt 0 :=
  funext fun z => p1caPr_comp v w z

/-- **The projection onto a component is smooth.** -/
theorem p1caPr_contMDiff (v : Fin (k + 1)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1caPr k v) := by
  intro y
  obtain ⟨w, z, rfl⟩ := NTSph.exists_comp (k := k) y
  rw [NTSph.contMDiffAt_comp_iff, p1caPr_comp_fun]
  by_cases h : w = v
  · simp only [if_pos h]
    exact contMDiffAt_id
  · simp only [if_neg h]
    exact contMDiffAt_const

lemma p1caPr_mfderiv (v : Fin (k + 1)) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caPr k v) (NTSph.comp k v z) : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  have e : p1caPr k v ∘ NTSph.comp k v = id := funext fun z => p1caPr_comp_self v z
  rw [NTSph.mfderiv_comp_eq, e, mfderiv_id]
  rfl

/-- **A continuous self-map of `NTSph k` fixing a point of the component `v` maps the
component `v` into itself.** -/
lemma p1ca_mapsTo {g : NTSph k → NTSph k} (hg : Continuous g) {v : Fin (k + 1)} {z₀ : S2}
    (h0 : g (NTSph.comp k v z₀) = NTSph.comp k v z₀) (z : S2) :
    ∃ z', g (NTSph.comp k v z) = NTSph.comp k v z' := by
  have hc : IsPreconnected (g '' range (NTSph.comp k v)) :=
    (isConnected_range (NTSph.continuous_comp k v)).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := NTSph.comp k v z₀) ⟨_, ⟨z₀, rfl⟩, h0⟩
  obtain ⟨z', hz'⟩ := ntoc_connectedComponent_sub v z₀ (hsub ⟨_, ⟨z, rfl⟩, rfl⟩)
  exact ⟨z', hz'.symm⟩

variable (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph k) (NTSph k) ∞) (v : Fin (k + 1))
  (z₀ : S2) (h0 : g (NTSph.comp k v z₀) = NTSph.comp k v z₀)

include h0 in
lemma p1ca_symm_fix : g.symm (NTSph.comp k v z₀) = NTSph.comp k v z₀ := by
  conv_lhs => rw [← h0]
  exact g.symm_apply_apply _

include h0 in
lemma p1ca_g_comp (z : S2) :
    g (NTSph.comp k v z) = NTSph.comp k v (p1caPr k v (g (NTSph.comp k v z))) := by
  obtain ⟨z', hz'⟩ := p1ca_mapsTo g.continuous h0 z
  rw [hz', p1caPr_comp_self]

/-- **The diffeomorphism `g` of `NTSph k`, fixing `comp v z₀`, read on the component `v`.** -/
def p1caRestr : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun z := p1caPr k v (g (NTSph.comp k v z))
  invFun z := p1caPr k v (g.symm (NTSph.comp k v z))
  left_inv z := by
    simp only
    rw [← p1ca_g_comp g v z₀ h0 z, g.symm_apply_apply, p1caPr_comp_self]
  right_inv z := by
    simp only
    rw [← p1ca_g_comp g.symm v z₀ (p1ca_symm_fix g v z₀ h0) z, g.apply_symm_apply,
      p1caPr_comp_self]
  contMDiff_toFun :=
    (p1caPr_contMDiff v).comp (g.contMDiff.comp (NTSph.contMDiff_comp k v))
  contMDiff_invFun :=
    (p1caPr_contMDiff v).comp (g.symm.contMDiff.comp (NTSph.contMDiff_comp k v))

lemma p1caRestr_apply (z : S2) : p1caRestr g v z₀ h0 z = p1caPr k v (g (NTSph.comp k v z)) :=
  rfl

lemma p1caRestr_spec (z : S2) :
    g (NTSph.comp k v z) = NTSph.comp k v (p1caRestr g v z₀ h0 z) :=
  p1ca_g_comp g v z₀ h0 z

variable {g v z₀ h0} in
lemma p1caRestr_of {x y : S2} (h : g (NTSph.comp k v x) = NTSph.comp k v y) :
    p1caRestr g v z₀ h0 x = y := by
  rw [p1caRestr_apply, h, p1caPr_comp_self]

/-- **The reading on a component of a `j`-holomorphic diffeomorphism is `j`-holomorphic.** -/
theorem p1caRestr_holo
    (hg : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x).comp ((NTSph.ntJ k).J x) =
      ((NTSph.ntJ k).J (g x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x)) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caRestr g v z₀ h0) z).comp (jStdMap z) =
      (jStdMap (p1caRestr g v z₀ h0 z)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caRestr g v z₀ h0) z) := by
  have hs := p1caRestr_spec g v z₀ h0 z
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caPr k v) (g (NTSph.comp k v z)) :=
    (p1caPr_contMDiff v _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ NTSph.comp k v) z :=
    ((g.contMDiff.comp (NTSph.contMDiff_comp k v)) z).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caRestr g v z₀ h0) z : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (NTSph.comp k v z) := by
    have e : (p1caRestr g v z₀ h0 : S2 → S2) = p1caPr k v ∘ (g ∘ NTSph.comp k v) := rfl
    rw [e]
    erw [mfderiv_comp z hd1 hd2]
    have e2 := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) k v (g : NTSph k → NTSph k) z
    have e3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1caPr k v) (g (NTSph.comp k v z)) :
        E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 := by
      rw [hs]; exact p1caPr_mfderiv v _
    erw [e3, ContinuousLinearMap.id_comp]
    exact e2.symm
  have h := hg (NTSph.comp k v z)
  rw [hs, NTSph.ntJ_comp, NTSph.ntJ_comp] at h
  rw [hD]
  exact h

end Restr

/-! ## 2. Holomorphic diffeomorphisms of `S²` fixing three points -/

/-- **A `j`-holomorphic diffeomorphism of `S²` fixing three distinct points `χ⁻¹ a, χ⁻¹ b,
χ⁻¹ c` is the identity**: conjugated by the Möbius map `p1cdMob a b c` it fixes `e₀, -e₂, e₂`
(`p1nmSph_iso_eq_id`). -/
theorem p1ca_id_of_fix3 {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ψ (nodeU_chart.symm a) = nodeU_chart.symm a)
    (hb : ψ (nodeU_chart.symm b) = nodeU_chart.symm b)
    (hc : ψ (nodeU_chart.symm c) = nodeU_chart.symm c) (x : S2) : ψ x = x := by
  let Ψ : (p1nmSph (p1cdTri a b c) (p1cdTri_injective hab hac hbc)).Iso
      (p1nmSph (p1cdTri a b c) (p1cdTri_injective hab hac hbc)) :=
    { φ := ψ
      holo := hholo
      marked := fun i => by
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
      nodes := Set.image_empty _ }
  let M := p1cdMobIso hab hac hbc
  have hid : ∀ y : S2,
      p1cdMobD hab hac hbc (ψ ((p1cdMobD hab hac hbc).symm y)) = y := fun y =>
    (p1nmSph_iso_eq_id (M.symm.trans (Ψ.trans M)) (i₀ := 0) (i₁ := 1) (i₂ := 2)
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩).1 y
  have h := hid (p1cdMobD hab hac hbc x)
  rw [Diffeomorph.symm_apply_apply] at h
  exact (p1cdMobD hab hac hbc).injective h

/-! ## 3. Type `00`: the chain -/

section Chain

variable (f : p1CDom00.Iso p1CDom00)

lemma p1ca00_fix_A : f.φ (NTSph.comp 2 0 (pt 0)) = NTSph.comp 2 0 (pt 0) := f.marked 0

lemma p1ca00_fix_B : f.φ (NTSph.comp 2 1 (pt 0)) = NTSph.comp 2 1 (pt 0) := f.marked 2

lemma p1ca00_fix_C : f.φ (NTSph.comp 2 2 (pt 0)) = NTSph.comp 2 2 (pt 0) := f.marked 3

/-- The automorphism read on `A`. -/
abbrev p1ca00A : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1caRestr (k := 2) f.φ 0 (pt 0) (p1ca00_fix_A f)

/-- The automorphism read on `B`. -/
abbrev p1ca00B : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1caRestr (k := 2) f.φ 1 (pt 0) (p1ca00_fix_B f)

/-- The automorphism read on `C`. -/
abbrev p1ca00C : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1caRestr (k := 2) f.φ 2 (pt 0) (p1ca00_fix_C f)

lemma p1ca00_node_mem {x y x' y' : p1CDom00.S} (hx : f.φ x = x') (hy : f.φ y = y')
    (h : s(x, y) ∈ p1CDom00.nodes) : s(x', y') ∈ p1CDom00.nodes := by
  rw [← f.nodes, ← hx, ← hy]
  exact ⟨_, h, rfl⟩

lemma p1ca_comp_ne {v w : Fin 3} (h : v ≠ w) {x y : S2} :
    (NTSph.comp 2 v x : NTSph 2) ≠ NTSph.comp 2 w y := fun e => h (NTSph.comp_inj.1 e).1

/-- **The nodal points are fixed**: `e₂ ∈ A`, `e₂ ∈ B`, `-e₂ ∈ B`, `e₂ ∈ C`. -/
theorem p1ca00_nodes_fix :
    p1ca00A f (pt 2) = pt 2 ∧ p1ca00B f (pt 2) = pt 2 ∧ p1ca00B f (-pt 2) = -pt 2 ∧
      p1ca00C f (pt 2) = pt 2 := by
  have sA := p1caRestr_spec (k := 2) f.φ 0 (pt 0) (p1ca00_fix_A f)
  have sB := p1caRestr_spec (k := 2) f.φ 1 (pt 0) (p1ca00_fix_B f)
  have sC := p1caRestr_spec (k := 2) f.φ 2 (pt 0) (p1ca00_fix_C f)
  have m1 := p1ca00_node_mem f (sA (pt 2)) (sB (pt 2)) p1cd00_node0
  have m2 := p1ca00_node_mem f (sB (-pt 2)) (sC (pt 2)) p1cd00_node1
  rw [chain3_nodes] at m1 m2
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  rcases m1 with m1 | m1
  · rcases Sym2.eq_iff.1 m1 with ⟨e1, e2⟩ | ⟨e1, -⟩
    · rcases m2 with m2 | m2
      · rcases Sym2.eq_iff.1 m2 with ⟨e3, -⟩ | ⟨-, e4⟩
        · exact absurd e3 (p1ca_comp_ne n01.symm)
        · exact absurd e4 (p1ca_comp_ne n02.symm)
      · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m2) with ⟨e3, e4⟩ | ⟨e3, -⟩
        · exact ⟨(NTSph.comp_inj.1 e1).2, (NTSph.comp_inj.1 e2).2, (NTSph.comp_inj.1 e3).2,
            (NTSph.comp_inj.1 e4).2⟩
        · exact absurd e3 (p1ca_comp_ne n12)
    · exact absurd e1 (p1ca_comp_ne n01)
  · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 m1) with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact absurd e1 (p1ca_comp_ne n01)
    · exact absurd e1 (p1ca_comp_ne n02)

/-- **Every automorphism of the chain with its five marked points is the identity**: it keeps
`A`, `B`, `C` (through `σ₁`, `z_k`, `z_i`), fixes the nodal points, and fixes `e₀, e₁, e₂` on
`A` and `C`, `e₀, ±e₂` on `B`. -/
theorem p1ca00_iso_id (x : p1CDom00.S) : f.φ x = x := by
  obtain ⟨hA2, hB2, hBn, hC2⟩ := p1ca00_nodes_fix f
  have hg := f.holo
  have hA : ∀ z, p1ca00A f z = z := eq_id_of_fix (fun i => by
      fin_cases i
      · exact p1caRestr_of (f.marked 0)
      · exact p1caRestr_of (f.marked 1)
      · exact hA2)
    (p1caRestr_holo (k := 2) f.φ 0 (pt 0) (p1ca00_fix_A f) hg)
  have hB : ∀ z, p1ca00B f z = z := nodeSa_eq_id_of_fix (p1caRestr_of (f.marked 2)) hBn hB2
    (p1caRestr_holo (k := 2) f.φ 1 (pt 0) (p1ca00_fix_B f) hg)
  have hC : ∀ z, p1ca00C f z = z := eq_id_of_fix (fun i => by
      fin_cases i
      · exact p1caRestr_of (f.marked 3)
      · exact p1caRestr_of (f.marked 4)
      · exact hC2)
    (p1caRestr_holo (k := 2) f.φ 2 (pt 0) (p1ca00_fix_C f) hg)
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) x
  fin_cases v
  · exact (p1caRestr_spec (k := 2) f.φ 0 (pt 0) (p1ca00_fix_A f) z).trans
      (congrArg _ (hA z))
  · exact (p1caRestr_spec (k := 2) f.φ 1 (pt 0) (p1ca00_fix_B f) z).trans
      (congrArg _ (hB z))
  · exact (p1caRestr_spec (k := 2) f.φ 2 (pt 0) (p1ca00_fix_C f) z).trans
      (congrArg _ (hC z))

/-- Every automorphism of the domain of type `00` is the identity. -/
theorem p1ca00_iso_eq_refl : f = NodalSurface.Iso.refl _ :=
  NodalSurface.Iso.ext fun x => p1ca00_iso_id f x

end Chain

/-- **The domain of type `00` is stable** (Definition 1.3). -/
theorem p1ca00_isStable : p1CDom00.IsStable :=
  have : Subsingleton (p1CDom00.Iso p1CDom00) :=
    ⟨fun f g => (p1ca00_iso_eq_refl f).trans (p1ca00_iso_eq_refl g).symm⟩
  Finite.of_subsingleton

/-! ## 4. Types `10`, `01`, `11` -/

/-- **Type `10`**: an isomorphism `p1CDom10c c → p1CDom10c c'` forces `c = c'`, and it is the
identity: on the glued sphere it fixes `χ⁻¹(1/c), χ⁻¹(i/c), e₀`, on the second sphere
`e₀, e₁` and the nodal point `e₂`. -/
theorem p1ca10c_iso_id {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'}
    (f : (p1CDom10c c hc).Iso (p1CDom10c c' hc')) : c = c' ∧ ∀ x : S22, @Eq S22 (f.φ x) x := by
  obtain rfl := p1cd10c_iso_eq f
  refine ⟨rfl, ?_⟩
  have hL : f.φ (Sum.inl (pt 0)) = Sum.inl (pt 0) := f.marked 2
  have hR : f.φ (Sum.inr (pt 0)) = Sum.inr (pt 0) := f.marked 3
  have hg := f.holo
  have idL : ∀ y, p1cdRestrL f.φ hL y = y := by
    refine p1ca_id_of_fix3 (p1cdRestrL_holo f.φ hg hL) hc.inv_ne_I_div hc.inv_ne1 hc.I_div_neI
      (p1cdRestrL_of f.φ (f.marked 0)) (p1cdRestrL_of f.φ (f.marked 1)) ?_
    rw [← p1cd_pt0_eq]; exact p1cdRestrL_of f.φ hL
  have idR : ∀ y, p1cdRestrR f.φ hR y = y := by
    refine eq_id_of_fix (fun i => ?_) (p1cdRestrR_holo f.φ hg hR)
    fin_cases i
    · exact p1cdRestrR_of f.φ hR
    · exact p1cdRestrR_of f.φ (f.marked 4)
    · exact p1cdRestrR_of f.φ (p1cd_node_inr f hR)
  rintro (y | y)
  · exact (p1cd_g_inl f.φ hL y).trans (congrArg Sum.inl (idL y))
  · exact (p1cd_g_inr f.φ hR y).trans (congrArg Sum.inr (idR y))

/-- **Type `01`**: an isomorphism `p1CDom01c c → p1CDom01c c'` forces `c = c'`, and it is the
identity: on the first sphere it fixes `e₀, e₁` and the nodal point `e₂`, on the glued sphere
`e₀`, the nodal point `e₂` and `χ⁻¹(1/c)`. -/
theorem p1ca01c_iso_id {c c' : ℂ} {hc : P1cdPar c} {hc' : P1cdPar c'}
    (f : (p1CDom01c c hc).Iso (p1CDom01c c' hc')) : c = c' ∧ ∀ x : S22, @Eq S22 (f.φ x) x := by
  obtain rfl := p1cd01c_iso_eq f
  refine ⟨rfl, ?_⟩
  have hL : f.φ (Sum.inl (pt 0)) = Sum.inl (pt 0) := f.marked 0
  have hR : f.φ (Sum.inr (pt 0)) = Sum.inr (pt 0) := f.marked 2
  have hg := f.holo
  have idL : ∀ y, p1cdRestrL f.φ hL y = y := by
    refine eq_id_of_fix (fun i => ?_) (p1cdRestrL_holo f.φ hg hL)
    fin_cases i
    · exact p1cdRestrL_of f.φ hL
    · exact p1cdRestrL_of f.φ (f.marked 1)
    · exact p1cdRestrL_of f.φ (p1cd_node_inl f hL)
  have idR : ∀ y, p1cdRestrR f.φ hR y = y := by
    refine p1ca_id_of_fix3 (p1cdRestrR_holo f.φ hg hR) one_ne_zero hc.inv_ne1.symm
      hc.inv_ne0.symm ?_ ?_ (p1cdRestrR_of f.φ (f.marked 3))
    · rw [← p1cd_pt0_eq]; exact p1cdRestrR_of f.φ hR
    · rw [← p1cd_pt2_eq]; exact p1cdRestrR_of f.φ (p1cd_node_inr f hR)
  rintro (y | y)
  · exact (p1cd_g_inl f.φ hL y).trans (congrArg Sum.inl (idL y))
  · exact (p1cd_g_inr f.φ hR y).trans (congrArg Sum.inr (idR y))

/-- **Type `10`**: an isomorphism `p1CDom10 a₁ → p1CDom10 a₁'` forces `a₁ = a₁'`, and it is the
identity. -/
theorem p1ca10_iso_id {a₁ a₁' : ℂ} {h0 : a₁ ≠ 0} {h : ‖a₁‖ < 1 / 2} {h0' : a₁' ≠ 0}
    {h' : ‖a₁'‖ < 1 / 2} (f : (p1CDom10 a₁ h0 h).Iso (p1CDom10 a₁' h0' h')) :
    a₁ = a₁' ∧ ∀ x : S22, @Eq S22 (f.φ x) x :=
  ⟨p1cd10_iso_eq f, (p1ca10c_iso_id f).2⟩

/-- **Type `01`**: an isomorphism `p1CDom01 a₂ → p1CDom01 a₂'` forces `a₂ = a₂'`, and it is the
identity. -/
theorem p1ca01_iso_id {a₂ a₂' : ℂ} {h0 : a₂ ≠ 0} {h : ‖a₂‖ < 1 / 2} {h0' : a₂' ≠ 0}
    {h' : ‖a₂'‖ < 1 / 2} (f : (p1CDom01 a₂ h0 h).Iso (p1CDom01 a₂' h0' h')) :
    a₂ = a₂' ∧ ∀ x : S22, @Eq S22 (f.φ x) x :=
  ⟨p1cd01_iso_eq f, (p1ca01c_iso_id f).2⟩

/-- **Type `11`**: an isomorphism `p1CDom11 a₁ a₂ → p1CDom11 a₁' a₂'` forces `a₁ = a₁'`,
`a₂ = a₂'`, and it is the identity: it fixes `χ⁻¹(1/c₁), χ⁻¹(i/c₁), χ⁻¹(1)`. -/
theorem p1ca11_iso_id {a₁ a₂ a₁' a₂' : ℂ} {h01 : a₁ ≠ 0} {h1 : ‖a₁‖ < 1 / 2} {h02 : a₂ ≠ 0}
    {h2 : ‖a₂‖ < 1 / 2} {k01 : a₁' ≠ 0} {k1 : ‖a₁'‖ < 1 / 2} {k02 : a₂' ≠ 0}
    {k2 : ‖a₂'‖ < 1 / 2}
    (f : (p1CDom11 a₁ a₂ h01 h1 h02 h2).Iso (p1CDom11 a₁' a₂' k01 k1 k02 k2)) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ ∀ x : S2, @Eq S2 (f.φ x) x := by
  obtain ⟨rfl, rfl⟩ := p1cd11_iso_eq f
  have hc := p1cdPar_c h01 h1
  exact ⟨rfl, rfl, p1ca_id_of_fix3 f.holo hc.inv_ne_I_div hc.inv_ne1 hc.I_div_neI
    (f.marked 0) (f.marked 1) (f.marked 2)⟩

end GWMemoir
