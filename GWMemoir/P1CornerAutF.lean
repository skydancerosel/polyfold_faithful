import GWMemoir.P1CornerAut

/-!
# Proposition 3.12 at the corner charts: the objects with `σ₁, σ₂` forgotten

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1
(stabilizations, p. 63), Proposition 3.12 (p. 69) and Definition 3.9 (p. 70), for the corner
charts of `M̄₀,₃(ℙ¹, 1)` and the forgetful objects `p1CObjF τ hR hβ q` of
`GWMemoir.P1CornerObjMap` (three marked points `z₁, z₂, z₃`, labels `p1cdLab τ`).

The stabilization points are detected by the values of the map: if the map of an object takes
the value `c₀ = M_κ(e₀)` exactly at `σ₁` and `c₁ = M_κ(e₁)` exactly at `σ₂` (`P1caSig`), every
isomorphism of forgetful objects with this property keeps `σ₁, σ₂`, so it is an isomorphism of
the five-pointed objects (`p1caLift`), and `GWMemoir.P1CornerAut` applies.  At the centre of the
chart the map is `M_κ ∘ c.fold`, which is `M_κ` on `A` and `M_κ(e₂)` on `B`, `C`, so the
detection holds there (`p1ca_sig_centre`).

## Main results

* `P1caSig α c₀ c₁`; `p1caLift`; **`p1ca_fix_of_sig`**: isomorphisms of forgetful objects
  with `P1caSig` keep `σ₁, σ₂`;
* **`p1c_autF`**, **`p1c_iso_paramF`**, **`p1c_iso_eqF`**: Proposition 3.12 for the forgetful
  objects at points with `P1caSig`;
* `p1ca_sig_centre`, `p1ca_sig_zero`: the detection at the centre;
* **`p1ca_witness`**: a chart on the chain (`p1co_witness`) with a radius for every `κ`, on which
  every automorphism of an object is the identity, isomorphic objects have equal gluing
  parameters and are equal, and the detection holds at the centre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Detection of `σ₁, σ₂` and lifting -/

section Lift

variable {d : ℝ}

/-- **Detection of the stabilization points**: the map of `α` takes the value `c₀` exactly at
`σ₁` and the value `c₁` exactly at `σ₂`. -/
def P1caSig (α : StableMap omS2 5 3 d) (c₀ c₁ : S2) : Prop :=
  (∀ y, α.u y = c₀ ↔ y = α.dom.marked 0) ∧ (∀ y, α.u y = c₁ ↔ y = α.dom.marked 1)

lemma p1ca_lab_two (τ : Equiv.Perm (Fin 3)) : p1cdLab τ (τ.symm 2) = 2 := p1co_lab_symm τ 2

lemma p1ca_lab_zero (τ : Equiv.Perm (Fin 3)) : p1cdLab τ (τ.symm 0) = 3 := p1co_lab_symm τ 0

lemma p1ca_lab_one (τ : Equiv.Perm (Fin 3)) : p1cdLab τ (τ.symm 1) = 4 := p1co_lab_symm τ 1

/-- **An isomorphism of the forgetful objects which keeps `σ₁, σ₂` is an isomorphism of the
five-pointed objects.** -/
def p1caLift {τ : Equiv.Perm (Fin 3)} {α α' : StableMap omS2 5 3 d}
    {hα : ∀ y, (α.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α.dom.area omS2 α.u y}
    {hα' : ∀ y, (α'.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α'.dom.area omS2 α'.u y}
    (f : (α.forgetMarked (p1cdLab τ) hα).Iso (α'.forgetMarked (p1cdLab τ) hα'))
    (e0 : f.φ.φ (α.dom.marked 0) = α'.dom.marked 0)
    (e1 : f.φ.φ (α.dom.marked 1) = α'.dom.marked 1) : α.Iso α' where
  φ :=
    { φ := f.φ.φ
      holo := f.φ.holo
      marked := fun i => by
        have key : ∀ l : Fin 3, f.φ.φ (α.dom.marked (p1cdLab τ l)) =
            α'.dom.marked (p1cdLab τ l) := f.φ.marked
        fin_cases i
        · exact e0
        · exact e1
        · have e := key (τ.symm 2); rw [p1ca_lab_two] at e; exact e
        · have e := key (τ.symm 0); rw [p1ca_lab_zero] at e; exact e
        · have e := key (τ.symm 1); rw [p1ca_lab_one] at e; exact e
      nodes := f.φ.nodes }
  comm := f.comm

lemma p1caLift_apply {τ : Equiv.Perm (Fin 3)} {α α' : StableMap omS2 5 3 d}
    {hα : ∀ y, (α.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α.dom.area omS2 α.u y}
    {hα' : ∀ y, (α'.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α'.dom.area omS2 α'.u y}
    (f : (α.forgetMarked (p1cdLab τ) hα).Iso (α'.forgetMarked (p1cdLab τ) hα'))
    (e0 : f.φ.φ (α.dom.marked 0) = α'.dom.marked 0)
    (e1 : f.φ.φ (α.dom.marked 1) = α'.dom.marked 1) (z : α.dom.S) :
    (p1caLift f e0 e1).φ.φ z = f.φ.φ z := rfl

/-- **Isomorphisms of forgetful objects with the detection property keep `σ₁, σ₂`**: the map
of the target takes the value `u(σ_l) = c_l` only at `σ_l'`. -/
theorem p1ca_fix_of_sig {τ : Equiv.Perm (Fin 3)} {α α' : StableMap omS2 5 3 d} {c₀ c₁ : S2}
    (hs : P1caSig α c₀ c₁) (hs' : P1caSig α' c₀ c₁)
    {hα : ∀ y, (α.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α.dom.area omS2 α.u y}
    {hα' : ∀ y, (α'.dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < α'.dom.area omS2 α'.u y}
    (f : (α.forgetMarked (p1cdLab τ) hα).Iso (α'.forgetMarked (p1cdLab τ) hα')) :
    f.φ.φ (α.dom.marked 0) = α'.dom.marked 0 ∧ f.φ.φ (α.dom.marked 1) = α'.dom.marked 1 := by
  have c0 : α'.u (f.φ.φ (α.dom.marked 0)) = α.u (α.dom.marked 0) := f.comm _
  have c1 : α'.u (f.φ.φ (α.dom.marked 1)) = α.u (α.dom.marked 1) := f.comm _
  exact ⟨(hs'.1 _).1 (c0.trans ((hs.1 _).2 rfl)), (hs'.2 _).1 (c1.trans ((hs.2 _).2 rfl))⟩

end Lift

/-! ## 2. The forgetful objects of the corner chart -/

section Forget

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (τ : Equiv.Perm (Fin 3))

/-- **An isomorphism of forgetful objects of the corner chart at points with the detection
property is an isomorphism of the five-pointed objects.** -/
def p1cLiftF {q q' : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (hs' : P1caSig (p1CObj hR hβ q') c₀ c₁)
    (f : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) :
    (p1CObj hR hβ q).Iso (p1CObj hR hβ q') :=
  p1caLift f (p1ca_fix_of_sig hs hs' f).1 (p1ca_fix_of_sig hs hs' f).2

lemma p1cLiftF_apply {q q' : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (hs' : P1caSig (p1CObj hR hβ q') c₀ c₁)
    (f : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) (z : (p1CObj hR hβ q).dom.S) :
    (p1cLiftF hR hβ τ hs hs' f).φ.φ z = f.φ.φ z := rfl

/-- **Every automorphism of a forgetful object of the corner chart is the identity**, at a
point with the detection property. -/
theorem p1c_autF {q : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (g : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q τ)) : g = StableMap.Iso.refl _ := by
  have e := p1c_aut hR hβ q (p1cLiftF hR hβ τ hs hs g)
  exact StableMap.Iso.ext fun z => congrArg (fun k => k.φ.φ z) e

/-- **Proposition 3.12 at the corner charts for the forgetful objects, injectivity**: an
isomorphism `p1CObjF τ hR hβ q ≅ p1CObjF τ hR hβ q'` at points with the detection property
forces equal gluing parameters and equal objects. -/
theorem p1c_iso_paramF {q q' : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (hs' : P1caSig (p1CObj hR hβ q') c₀ c₁)
    (f : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) :
    q.1.1 = q'.1.1 ∧ p1CObj hR hβ q = p1CObj hR hβ q' :=
  p1c_iso_param hR hβ q q' (p1cLiftF hR hβ τ hs hs' f)

/-- **Isomorphic forgetful objects at points with the detection property are equal.** -/
theorem p1c_objF_eq {q q' : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (hs' : P1caSig (p1CObj hR hβ q') c₀ c₁)
    (f : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) :
    p1CObjF hR hβ q τ = p1CObjF hR hβ q' τ := by
  have e := (p1c_iso_paramF hR hβ τ hs hs' f).2
  unfold p1CObjF
  congr 1

/-- **There is at most one isomorphism between two forgetful objects** at points with the
detection property. -/
theorem p1c_iso_eqF {q q' : p1coO C r} {c₀ c₁ : S2} (hs : P1caSig (p1CObj hR hβ q) c₀ c₁)
    (hs' : P1caSig (p1CObj hR hβ q') c₀ c₁)
    (f g : (p1CObjF hR hβ q τ).Iso (p1CObjF hR hβ q' τ)) : f = g :=
  p1ca_iso_eq_of (p1c_objF_eq hR hβ τ hs hs' f) (p1c_autF hR hβ τ hs) f g

end Forget

/-! ## 3. The detection at the centre -/

/-- **At the centre the stabilization points are detected**: `M_κ ∘ c.fold` takes the values
`M_κ(e₀)`, `M_κ(e₁)` only at `σ₁ = e₀ ∈ A`, `σ₂ = e₁ ∈ A`, since `c.fold` is the identity on
`A` and `e₂` on `B`, `C`. -/
theorem p1ca_sig_centre (C : NTChart chain3 ntCentre3) (κ : p1Conf3) :
    P1caSig (p1CCentre C κ) (p1Mob κ (pt 0)) (p1Mob κ (pt 1)) := by
  have key : ∀ i : Fin 3, i ≠ 2 → ∀ y : chain3.X.S,
      p1Mob κ (ntCentre3.fold y) = p1Mob κ (pt i) ↔ y = NTSph.comp chain3.k 0 (pt i) := by
    intro i hi y
    rw [(p1Mob_injective κ).eq_iff]
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
    rw [ntCentre3.fold_comp_apply]
    by_cases hv : v = 0
    · subst hv
      rw [p1cg_u_main]
      exact ⟨fun h => h ▸ rfl, fun h => (NTSph.comp_inj.1 h).2⟩
    · rw [p1cg_u_ghost hv]
      refine ⟨fun h => absurd (pt_injective h).symm hi, fun h => absurd (NTSph.comp_inj.1 h).1 hv⟩
  exact ⟨key 0 (by decide), key 1 (by decide)⟩

/-- **The detection holds at the centre `q = 0` of the corner chart.** -/
theorem p1ca_sig_zero {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ}
    (hR : P1coRad C κ r) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    P1caSig (p1CObj hR hβ (p1coO0 hR.pos)) (p1Mob κ (pt 0)) (p1Mob κ (pt 1)) := by
  rw [p1CObj_centre hR hβ]
  exact p1ca_sig_centre C κ

/-! ## 4. Witness -/

/-- **Witness**: a chart on the chain with `C.L = p1NLoc`, `C.δ = nodeWeights` and a radius for
every `κ` (`p1co_witness`); on it every automorphism of an object is the identity, isomorphic
objects have equal gluing parameters and are equal, the detection of `σ₁, σ₂` holds at the
centre, and every automorphism of the forgetful centre is the identity. -/
theorem p1ca_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∀ κ : p1Conf3, ∃ r, ∃ hR : P1coRad C κ r, ∀ {β : ℝ → ℝ} (hβ : IsCutoff β),
        (∀ (q : p1coO C r) (g : (p1CObj hR hβ q).Iso (p1CObj hR hβ q)),
          g = StableMap.Iso.refl _) ∧
        (∀ q q' : p1coO C r, Nonempty ((p1CObj hR hβ q).Iso (p1CObj hR hβ q')) →
          q.1.1 = q'.1.1 ∧ p1CObj hR hβ q = p1CObj hR hβ q') ∧
        P1caSig (p1CObj hR hβ (p1coO0 hR.pos)) (p1Mob κ (pt 0)) (p1Mob κ (pt 1)) ∧
        ∀ (τ : Equiv.Perm (Fin 3))
          (g : (p1CObjF hR hβ (p1coO0 hR.pos) τ).Iso (p1CObjF hR hβ (p1coO0 hR.pos) τ)),
          g = StableMap.Iso.refl _ := by
  obtain ⟨C, hL, hδ, hrad⟩ := p1co_witness
  refine ⟨C, hL, hδ, fun κ => ?_⟩
  obtain ⟨r, hR⟩ := hrad κ
  exact ⟨r, hR, fun hβ => ⟨fun q g => p1c_aut hR hβ q g,
    fun q q' ⟨f⟩ => p1c_iso_param hR hβ q q' f, p1ca_sig_zero hR hβ,
    fun τ g => p1c_autF hR hβ τ (p1ca_sig_zero hR hβ) g⟩⟩

end GWMemoir
