import GWMemoir.NodalPair
import GWMemoir.SphereStability
import GWMemoir.Groupoid

/-!
# The automorphism group at the nodal constant map is trivial

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1: Definition 3.1 (the
stabilization), Definition 3.6 (1), (10), Definition 3.11 and Proposition 3.12 (pp. 61–70), at
the constant map `u ≡ q` from two spheres joined at a node (`twoSpheres`, marked points `e₀, e₁` on
each sphere, nodal pair `{e₂, e₂}`).

* `nodeU_iso_apply`: **every automorphism of `twoSpheres` is the identity.**  An isomorphism maps
  each sphere onto itself (it keeps the marked point `e₀` of each and is continuous), keeps `e₀`,
  `e₁` and, since it preserves the nodal pair, `e₂`; on each sphere it is then the identity by
  `eq_id_of_fix` (Liouville, `GWMemoir.SphereStability`).
* `memoir_automorphism_group_node`: the automorphism group `G` of the stable map
  `(twoSpheres, u ≡ q)` is trivial (`Subsingleton`, every automorphism is `Iso.refl`).
* `memoir_stabilization_node`: `Σ = ∅` is a stabilization (Definition 3.1): the domain is
  already stable, every component carrying three special points.  So the good data of Definition
  3.6 carry no constraint points and `E_u = H^{3,δ₀}_c(S, u*TQ)` (p. 68); no transversal
  constraint (Proposition 2.54, Lemma 3.15) enters at this map.  At a constant map no point could
  carry one anyway: `T u(z) = 0` is never injective (`GWMemoir.ConstraintIndex`).
* `memoir_proposition_3_12_node_zero`: **Proposition 3.12 over `a = 0`**: two stable maps on the
  domain `twoSpheres` which are isomorphic are equal, and the isomorphism is the identity.  For
  `α_{(0,η)} = (twoSpheres, exp_u(η))` this gives `exp_u(η) = exp_u(η')`
  (`memoir_proposition_3_12_node_zero_exp`), hence `η = η'` whenever `exp_q` is injective.

All of this is proved with no named proposition: at `a = 0` the glued surface is the nodal surface
itself, and the Deligne–Mumford input of Definition 2.12 reduces to Liouville's theorem on each
sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Projections of `S² ⊔ S²` onto the summands -/

/-- `S² ⊔ S² → S²`, the identity on the first summand. -/
def nodeU_prL : S22 → S2 := Sum.elim id fun _ => pt 0

/-- `S² ⊔ S² → S²`, the identity on the second summand. -/
def nodeU_prR : S22 → S2 := Sum.elim (fun _ => pt 0) id

lemma nodeU_contMDiff_prL : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ nodeU_prL :=
  contMDiff_id.sumElim contMDiff_const

lemma nodeU_contMDiff_prR : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ nodeU_prR :=
  contMDiff_const.sumElim contMDiff_id

lemma nodeU_mfderiv_prL (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (Sum.inl y) : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  rw [mfderiv_inl]
  have : nodeU_prL ∘ Sum.inl = id := rfl
  rw [this, mfderiv_id]
  rfl

lemma nodeU_mfderiv_prR (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (Sum.inr y) : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  rw [mfderiv_inr]
  have : nodeU_prR ∘ Sum.inr = id := rfl
  rw [this, mfderiv_id]
  rfl

/-! ## 2. An automorphism preserves each sphere -/

section Aut

variable (f : twoSpheres.Iso twoSpheres)

lemma nodeU_marked0 : twoSpheres.marked 0 = (Sum.inl (pt 0) : S22) := rfl
lemma nodeU_marked1 : twoSpheres.marked 1 = (Sum.inl (pt 1) : S22) := rfl
lemma nodeU_marked2 : twoSpheres.marked 2 = (Sum.inr (pt 0) : S22) := rfl
lemma nodeU_marked3 : twoSpheres.marked 3 = (Sum.inr (pt 1) : S22) := rfl

/-- A continuous self-map of `S² ⊔ S²` with `inl e₀ ↦ inl e₀` maps the first sphere into itself. -/
lemma nodeU_mapsTo_inl {g : S22 → S22} (hg : Continuous g) (h0 : g (Sum.inl (pt 0)) = Sum.inl (pt 0))
    (x : S2) : ∃ y, g (Sum.inl x) = Sum.inl y := by
  have hc : IsPreconnected (g '' range (Sum.inl : S2 → S22)) :=
    (isConnected_range continuous_inl).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inl (pt 0)) ⟨_, ⟨pt 0, rfl⟩, h0⟩
  rw [connectedComponent_inl] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

/-- A continuous self-map of `S² ⊔ S²` with `inr e₀ ↦ inr e₀` maps the second sphere into itself. -/
lemma nodeU_mapsTo_inr {g : S22 → S22} (hg : Continuous g) (h0 : g (Sum.inr (pt 0)) = Sum.inr (pt 0))
    (x : S2) : ∃ y, g (Sum.inr x) = Sum.inr y := by
  have hc : IsPreconnected (g '' range (Sum.inr : S2 → S22)) :=
    (isConnected_range continuous_inr).isPreconnected.image _ hg.continuousOn
  have hsub := hc.subset_connectedComponent (x := Sum.inr (pt 0)) ⟨_, ⟨pt 0, rfl⟩, h0⟩
  rw [connectedComponent_inr] at hsub
  obtain ⟨y, hy⟩ := hsub ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy.symm⟩

lemma nodeU_iso_inl (x : S2) : f.φ (Sum.inl x) = Sum.inl (nodeU_prL (f.φ (Sum.inl x))) := by
  obtain ⟨y, hy⟩ := nodeU_mapsTo_inl (g := f.φ) f.φ.continuous (f.marked 0) x
  rw [hy]; rfl

lemma nodeU_iso_inr (x : S2) : f.φ (Sum.inr x) = Sum.inr (nodeU_prR (f.φ (Sum.inr x))) := by
  obtain ⟨y, hy⟩ := nodeU_mapsTo_inr (g := f.φ) f.φ.continuous (f.marked 2) x
  rw [hy]; rfl

/-- The automorphism read on the first sphere. -/
def nodeU_restrL : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prL (f.φ (Sum.inl x))
  invFun x := nodeU_prL (f.symm.φ (Sum.inl x))
  left_inv x := by
    simp only
    rw [← nodeU_iso_inl f x]
    exact congrArg nodeU_prL (NodalSurface.Iso.symm_apply_apply f (Sum.inl x : twoSpheres.S))
  right_inv x := by
    simp only
    rw [← nodeU_iso_inl f.symm x]
    exact congrArg nodeU_prL (NodalSurface.Iso.apply_symm_apply f (Sum.inl x : twoSpheres.S))
  contMDiff_toFun := nodeU_contMDiff_prL.comp (f.φ.contMDiff.comp ContMDiff.inl)
  contMDiff_invFun := nodeU_contMDiff_prL.comp (f.symm.φ.contMDiff.comp ContMDiff.inl)

/-- The automorphism read on the second sphere. -/
def nodeU_restrR : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun x := nodeU_prR (f.φ (Sum.inr x))
  invFun x := nodeU_prR (f.symm.φ (Sum.inr x))
  left_inv x := by
    simp only
    rw [← nodeU_iso_inr f x]
    exact congrArg nodeU_prR (NodalSurface.Iso.symm_apply_apply f (Sum.inr x : twoSpheres.S))
  right_inv x := by
    simp only
    rw [← nodeU_iso_inr f.symm x]
    exact congrArg nodeU_prR (NodalSurface.Iso.apply_symm_apply f (Sum.inr x : twoSpheres.S))
  contMDiff_toFun := nodeU_contMDiff_prR.comp (f.φ.contMDiff.comp ContMDiff.inr)
  contMDiff_invFun := nodeU_contMDiff_prR.comp (f.symm.φ.contMDiff.comp ContMDiff.inr)

lemma nodeU_restrL_apply (x : S2) : nodeU_restrL f x = nodeU_prL (f.φ (Sum.inl x)) := rfl
lemma nodeU_restrR_apply (x : S2) : nodeU_restrR f x = nodeU_prR (f.φ (Sum.inr x)) := rfl

/-- The derivative of the restriction is that of the automorphism. -/
lemma nodeU_mfderiv_restrL (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrL f) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ (Sum.inl x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (f.φ (Sum.inl x)) :=
    (nodeU_contMDiff_prL _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => f.φ (Sum.inl y)) x :=
    ((f.φ.contMDiff.comp ContMDiff.inl) x).mdifferentiableAt (by simp)
  have e : (nodeU_restrL f : S2 → S2) = nodeU_prL ∘ fun y : S2 => f.φ (Sum.inl y) := rfl
  rw [e]
  erw [mfderiv_comp x hd1 hd2]
  have e2 := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) (f.φ : S22 → S22) x
  have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prL (f.φ (Sum.inl x)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [nodeU_iso_inl f x]; exact nodeU_mfderiv_prL _
  erw [e3, ContinuousLinearMap.id_comp]
  exact e2.symm

lemma nodeU_mfderiv_restrR (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrR f) x : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ (Sum.inr x) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (f.φ (Sum.inr x)) :=
    (nodeU_contMDiff_prR _).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => f.φ (Sum.inr y)) x :=
    ((f.φ.contMDiff.comp ContMDiff.inr) x).mdifferentiableAt (by simp)
  have e : (nodeU_restrR f : S2 → S2) = nodeU_prR ∘ fun y : S2 => f.φ (Sum.inr y) := rfl
  rw [e]
  erw [mfderiv_comp x hd1 hd2]
  have e2 := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) (f.φ : S22 → S22) x
  have e3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) nodeU_prR (f.φ (Sum.inr x)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [nodeU_iso_inr f x]; exact nodeU_mfderiv_prR _
  erw [e3, ContinuousLinearMap.id_comp]
  exact e2.symm

lemma nodeU_restrL_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrL f) x).comp (jStdMap x) =
      (jStdMap (nodeU_restrL f x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrL f) x) := by
  have h := f.holo (Sum.inl x)
  rw [nodeU_iso_inl f x] at h
  rw [nodeU_mfderiv_restrL]
  exact h

lemma nodeU_restrR_holo (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrR f) x).comp (jStdMap x) =
      (jStdMap (nodeU_restrR f x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (nodeU_restrR f) x) := by
  have h := f.holo (Sum.inr x)
  rw [nodeU_iso_inr f x] at h
  rw [nodeU_mfderiv_restrR]
  exact h

/-- An automorphism maps each nodal point to itself. -/
lemma nodeU_iso_node : f.φ (Sum.inl (pt 2)) = Sum.inl (pt 2) ∧
    f.φ (Sum.inr (pt 2)) = Sum.inr (pt 2) := by
  have hmem : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) ∈ twoSpheres.nodes := by
    rw [← f.nodes]
    exact ⟨_, rfl, rfl⟩
  have hmem' : s(f.φ (Sum.inl (pt 2)), f.φ (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
  rcases Sym2.eq_iff.1 hmem' with h | h
  · exact h
  · exfalso
    have hl := nodeU_iso_inl f (pt 2)
    rw [h.1] at hl
    exact Sum.inr_ne_inl hl

/-- **Every automorphism of `twoSpheres` is the identity.** -/
theorem nodeU_iso_apply (z : twoSpheres.S) : f.φ z = z := by
  have hptL : ∀ i, nodeU_restrL f (pt i) = pt i := by
    intro i
    rw [nodeU_restrL_apply]
    fin_cases i
    · change nodeU_prL (f.φ (twoSpheres.marked 0)) = _
      rw [f.marked 0]; rfl
    · change nodeU_prL (f.φ (twoSpheres.marked 1)) = _
      rw [f.marked 1]; rfl
    · change nodeU_prL (f.φ (Sum.inl (pt 2))) = _
      rw [(nodeU_iso_node f).1]; rfl
  have hptR : ∀ i, nodeU_restrR f (pt i) = pt i := by
    intro i
    rw [nodeU_restrR_apply]
    fin_cases i
    · change nodeU_prR (f.φ (twoSpheres.marked 2)) = _
      rw [f.marked 2]; rfl
    · change nodeU_prR (f.φ (twoSpheres.marked 3)) = _
      rw [f.marked 3]; rfl
    · change nodeU_prR (f.φ (Sum.inr (pt 2))) = _
      rw [(nodeU_iso_node f).2]; rfl
  rcases z with x | x
  · have h := eq_id_of_fix (ψ := nodeU_restrL f) hptL (nodeU_restrL_holo f) x
    rw [nodeU_iso_inl f x]
    exact congrArg Sum.inl h
  · have h := eq_id_of_fix (ψ := nodeU_restrR f) hptR (nodeU_restrR_holo f) x
    rw [nodeU_iso_inr f x]
    exact congrArg Sum.inr h

theorem nodeU_iso_eq_refl : f = NodalSurface.Iso.refl twoSpheres :=
  NodalSurface.Iso.ext fun z => nodeU_iso_apply f z

end Aut

instance nodeU_subsingleton_iso : Subsingleton (twoSpheres.Iso twoSpheres) :=
  ⟨fun f g => (nodeU_iso_eq_refl f).trans (nodeU_iso_eq_refl g).symm⟩

/-- **Memoir Definition 1.3 for `twoSpheres`**: the domain is stable, with trivial automorphism
group. -/
theorem memoir_definition_1_3_node : twoSpheres.IsStable := Finite.of_subsingleton

/-! ## 3. The automorphism group of the stable map, the stabilization, Proposition 3.12 at `a = 0` -/

section StableMapAut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The automorphism group `G` of the nodal constant map is trivial** (Memoir p. 61, the group
`G` of Definitions 3.6, 3.11): every automorphism of `(twoSpheres, u ≡ q)` is the identity. -/
theorem memoir_automorphism_group_node (om : SymplecticForm E Q) (q : Q) (k : ℕ) (δ : ℝ)
    (f : StableMap.Iso (twoSpheresStableMap om q k δ) (twoSpheresStableMap om q k δ)) :
    f = StableMap.Iso.refl _ ∧ ∀ z, f.φ.φ z = z :=
  ⟨StableMap.Iso.ext fun z => nodeU_iso_apply f.φ z, fun z => nodeU_iso_apply f.φ z⟩

instance nodeU_subsingleton_stableIso (om : SymplecticForm E Q) (q : Q) (k : ℕ) (δ : ℝ) :
    Subsingleton (StableMap.Iso (twoSpheresStableMap om q k δ) (twoSpheresStableMap om q k δ)) :=
  ⟨fun f g => (memoir_automorphism_group_node om q k δ f).1.trans
    (memoir_automorphism_group_node om q k δ g).1.symm⟩

/-- **Definition 3.1 at the nodal constant map: `Σ = ∅` is a stabilization.**  Conditions (1),
(2), (4)–(6) are about points of `Σ` and hold vacuously; (3) asks that `(S, j, M ∪ Σ, D)` be
stable, and every component of `twoSpheres` carries three special points
(`twoSpheres_not_unstable`), so its automorphism group is finite (here trivial). -/
theorem memoir_stabilization_node :
    (∀ x : twoSpheres.S, ¬ twoSpheres.IsUnstableComponent x) ∧ twoSpheres.IsStable :=
  ⟨twoSpheres_not_unstable, memoir_definition_1_3_node⟩

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- **Proposition 3.12 over `a = 0`, at the nodal constant map.**  Two stable maps on the domain
`twoSpheres` (the glued surface `S₀` of the uniformizer) which are isomorphic are equal, and the
isomorphism is the identity: `G = {1}` and `(a', η') = g * (a, η)` reads `η' = η`. -/
theorem memoir_proposition_3_12_node_zero (α β : StableMap om 4 k δ) (hα : α.dom = twoSpheres)
    (hβ : β.dom = twoSpheres) (f : StableMap.Iso α β) : α = β := by
  obtain ⟨d, u, c, n, r, mt, an, st⟩ := α
  obtain ⟨d', u', c', n', r', mt', an', st'⟩ := β
  simp only at hα hβ
  subst hα hβ
  obtain rfl : u = u' := funext fun z => by
    have := f.comm z
    rw [nodeU_iso_apply f.φ z] at this
    exact this.symm
  rfl

/-- **Witness**: the nodal constant map is a stable map on the domain `twoSpheres`, so the
hypotheses of `memoir_proposition_3_12_node_zero` hold for `α = β = twoSpheresStableMap`. -/
theorem memoir_proposition_3_12_node_zero_witness (om : SymplecticForm E Q) (q : Q) (k : ℕ)
    (δ : ℝ) : (twoSpheresStableMap om q k δ).dom = twoSpheres ∧
      Nonempty (StableMap.Iso (twoSpheresStableMap om q k δ) (twoSpheresStableMap om q k δ)) :=
  ⟨rfl, ⟨StableMap.Iso.refl _⟩⟩

end StableMapAut

/-- The same at the level of the maps: an isomorphism `(twoSpheres, f) → (twoSpheres, f')`, i.e.
`φ` with `f' ∘ φ = f`, is the identity and `f = f'`. -/
theorem memoir_proposition_3_12_node_zero_maps {Q : Type*} {f f' : twoSpheres.S → Q}
    (φ : twoSpheres.Iso twoSpheres) (h : ∀ z, f' (φ.φ z) = f z) : φ = NodalSurface.Iso.refl _ ∧ f = f' :=
  ⟨nodeU_iso_eq_refl φ, funext fun z => by rw [← h z, nodeU_iso_apply φ z]⟩

/-- **Proposition 3.12 over `a = 0` for `α_{(0,η)} = (twoSpheres, exp_u(η))`**: if
`(twoSpheres, exp_q ∘ η) ≅ (twoSpheres, exp_q ∘ η')` and `exp_q` is injective on the values of
the sections, then `η = η'` and the isomorphism is the identity. -/
theorem memoir_proposition_3_12_node_zero_exp {Q T : Type*} (ex : T → Q) {η η' : twoSpheres.S → T}
    (hex : ∀ z, ex (η z) = ex (η' z) → η z = η' z)
    (φ : twoSpheres.Iso twoSpheres) (h : ∀ z, ex (η' (φ.φ z)) = ex (η z)) :
    φ = NodalSurface.Iso.refl _ ∧ η = η' := by
  obtain ⟨h1, h2⟩ := memoir_proposition_3_12_node_zero_maps (f := ex ∘ η) (f' := ex ∘ η') φ h
  exact ⟨h1, funext fun z => hex z (congrFun h2 z)⟩

end GWMemoir
