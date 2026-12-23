import GWMemoir.P1Hs3

/-!
# The local comparison of the smooth charts with all charts of the library

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 70), for the
good uniformizing families `Ψ_u` at the smooth maps `u : S² → S²` of the class `[ℙ¹]`
(`GWMemoir.P1Hs1`) and the charts of a family `D : P1GData2` (the smooth chart, one ghost bubble,
`D₁₂₃`, the corners).

The parameter space of `Ψ_u` is the ball model at the centre `u`, and the identity is a local chart
into this model at every point (`P1gcChartAt`).  The change of centre and the local charts of the
other families at the points without nodes give the comparisons.

* `p1hsUOb`, **`p1hsUcat D K R`**, `p1hsUPsi`: the full subcategory of the stable maps on the
  images of the charts `Ψ_{K k}`, `k ∈ κ`, of radii `R k`, and of the charts of `D`; `κ` is any
  type;
* **`p1hs_chartAt`**: every point of `Ψ_u` has a local chart into the model at `u`;
* **`p1hs_loc`**: `Ψ_u` and `Ψ_{u'}` are locally comparable, for all smooth `u`, `u'` of the class
  `[ℙ¹]`, all weights and radii;
* **`p1hs_loc_sm`**: `Ψ_u` and the smooth chart `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)`;
* **`p1hs_loc_fam`**: `Ψ_u` and every chart of a family with local charts at its points without
  nodes (`P1zfCharts`);
* **`p1hsU_theorem_3_13`**: Theorem 3.13 on `p1hsUcat D K R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The category on the images of the charts -/

section Union

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {κ : Type} (K : κ → P1hsCen) (R : κ → ℝ)

/-- The images of the charts `Ψ_{K k}` and of the charts of `D`. -/
def p1hsUOb : κ ⊕ P1GIdx nN nT nC → Set (StableMap omS2 3 3 D.d)
  | .inl k => p1hsOb (K k) (R k) D.d
  | .inr i => p1g2Ob D i

theorem p1hsUOb_fin :
    ∀ i, ∀ α ∈ p1hsUOb D K R i, ∀ β ∈ p1hsUOb D K R i, Finite (StableMap.Iso α β)
  | .inl k => p1hsOb_fin (K k) (R k) D.d
  | .inr i => p1g2Ob_fin D i

/-- **Every object has only the identity as automorphism.** -/
theorem p1hsU_haut :
    ∀ α ∈ ⋃ i, p1hsUOb D K R i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα
  obtain ⟨k | i, hi⟩ := mem_iUnion.1 hα
  · exact p1hs_haut (K k) (R k) D.d α hi
  · exact p1g2_haut D α (mem_iUnion.2 ⟨i, hi⟩)

/-- **The full subcategory of stable maps on the images of all these charts.** -/
abbrev p1hsUcat : GroupoidalCategory.{1} := t4gCat (p1hsUOb D K R) (p1hsU_haut D K R)

variable {R} (hR : ∀ k, 0 < R k)

/-- The charts on their own images. -/
def p1hsUUnif : ∀ i, (gwSub (p1hsUOb D K R i) (p1hsUOb_fin D K R i)).Uniformizer
  | .inl k => p1hsUnif (K k) (hR k) D.d
  | .inr i => p1g2Unif D i

theorem p1hsUUnif_surj : ∀ i, ∀ α : (gwSub (p1hsUOb D K R i) (p1hsUOb_fin D K R i)).Obj,
    ∃ x, (p1hsUUnif D K hR i).obj x = α
  | .inl k => p1hsUnif_surjective (K k) (hR k) D.d
  | .inr i => p1g2_hsurj D i

theorem p1hsUUnif_hG : ∀ i, Subsingleton (p1hsUUnif D K hR i).G
  | .inl k => p1hsUnif_subsingleton (K k) (hR k) D.d
  | .inr i => p1g2_hG D i

/-- The charts on `p1hsUcat`. -/
abbrev p1hsUPsi (i : κ ⊕ P1GIdx nN nT nC) : (p1hsUcat D K R).Uniformizer :=
  t4gPsi _ _ (p1hsUOb_fin D K R) (p1hsUUnif D K hR) i

end Union

/-! ## 2. The local charts into the models -/

section Chart

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **`Ψ_u` as a uniformizer on a larger full subcategory.** -/
abbrev p1hsLift (K : P1hsCen) {R : ℝ} (hR : 0 < R) (h : p1hsOb K R d ⊆ ⋃ i, Ob i) :
    (t4gCat Ob haut).Uniformizer := t4gLiftU h (p1hsUnif K hR d)

lemma p1hs_id_diffeo {O : Type*} [TopologicalSpace O] [T2Space O] [ParacompactSpace O]
    (P : MPolyfold O) : P.IsScDiffeoOn P id id univ (id '' univ) := by
  rw [image_id]; exact MPolyfold.isScDiffeoOn_id isOpen_univ

/-- **The identity is a local chart into the model at `u` at every point of `Ψ_u`.** -/
theorem p1hs_chartAt (K : P1hsCen) {R : ℝ} (hR : 0 < R) (h : p1hsOb K R d ⊆ ⋃ i, Ob i)
    (z : (p1hsLift (haut := haut) K hR h).O) : P1gcChartAt K.C (p1hsLift (haut := haut) K hR h) z :=
  ⟨R, hR, univ, id, id, mem_univ z, p1hs_id_diffeo (p1ggcPoly K.C.W hR), fun z _ => p1hs_rep z⟩

end Chart

/-! ## 3. The comparisons -/

section Loc

/-- **Two smooth charts are locally comparable**: `Ψ_u` and `Ψ_{u'}` for all centres, weights and
radii.  Near a pair `(η, η')` with `Ψ_u(η) ≅ Ψ_{u'}(η')` the transition is
`v ↦ ex_{u'}⁻¹ ∘ ex(u, v)`. -/
theorem p1hs_loc (K K' : P1hsCen) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (d : ℝ) :
    P1zfLoc (p1ggcPoly K.C.W hR) (p1hsMap K R d) (p1ggcPoly K'.C.W hR') (p1hsMap K' R' d) :=
  fun q q' hi => by
    have h₁ : p1hsOb K R d ⊆ ⋃ _ : Unit, p1hsOb K R d := subset_iUnion (fun _ : Unit => _) ()
    have h₂ : p1hsOb K' R' d ⊆ ⋃ _ : Unit, p1hsOb K' R' d := subset_iUnion (fun _ : Unit => _) ()
    have a₁ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R d, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α :=
      fun α hα => p1hs_haut K R d α (iUnion_const (ι := Unit) (p1hsOb K R d) ▸ hα)
    have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K' R' d, ∀ g : StableMap.Iso α α,
        g = StableMap.Iso.refl α :=
      fun α hα => p1hs_haut K' R' d α (iUnion_const (ι := Unit) (p1hsOb K' R' d) ▸ hα)
    exact p1zf_locAt_of_charts (Φ₁ := p1hsLift (haut := a₁) K hR h₁)
      (Φ₂ := p1hsLift (haut := a₂) K' hR' h₂) hi ⟨_, p1hs_chartAt K hR h₁ q⟩
      ⟨_, p1hs_chartAt K' hR' h₂ q'⟩

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- `Ψ_u` and a chart of a family at two points, of which the second one has a local chart into a
model at a smooth centre. -/
theorem p1hs_locAt_fam (K : P1hsCen) {R : ℝ} (hR : 0 < R) (i : P1GIdx nN nT nC)
    {q : p1ggcO K.C.W R} {q' : (p1g2Psi D i).O}
    (hi : Nonempty (StableMap.Iso (p1hsMap K R D.d q) (p1zfo D i q')))
    (h : ∃ C, P1gcChartAt C (p1g2Psi D i) q') :
    P1zfLocAt (p1ggcPoly K.C.W hR) (p1hsMap K R D.d) (p1g2Psi D i).P (p1zfo D i) q q' := by
  have h₁ : p1hsOb K R D.d ⊆ ⋃ _ : Unit, p1hsOb K R D.d := subset_iUnion (fun _ : Unit => _) ()
  have a₁ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R D.d, ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α :=
    fun α hα => p1hs_haut K R D.d α (iUnion_const (ι := Unit) (p1hsOb K R D.d) ▸ hα)
  exact p1zf_locAt_of_charts (Φ₁ := p1hsLift (haut := a₁) K hR h₁) (Φ₂ := p1g2Psi D i) hi
    ⟨_, p1hs_chartAt K hR h₁ q⟩ h

/-- **`Ψ_u` and the smooth chart of a family are locally comparable**, with no condition on the
family. -/
theorem p1hs_loc_sm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zfLoc (p1ggcPoly K.C.W hR) (p1hsMap K R D.d) (p1g2Psi D .sm).P (p1zfo D .sm) :=
  fun _ q' hi => p1hs_locAt_fam D K hR .sm hi (p1zf_sm_chartAt_D D q')

variable {D}

/-- A map without nodes is not isomorphic to an object at a point with nodes. -/
lemma p1hs_gl_of_iso {K : P1hsCen} {R : ℝ} {i : P1GIdx nN nT nC} {q : p1ggcO K.C.W R}
    {q' : (p1g2Psi D i).O} (f : StableMap.Iso (p1hsMap K R D.d q) (p1zfo D i q')) :
    P1p12Gl D i q' := by
  by_contra h
  exact (p1pq_isEmpty_nodal D h (α := p1hsMap K R D.d q) rfl).false f.symm

/-- **`Ψ_u` and every chart of a family are locally comparable**, for the families with local
charts at the points without nodes. -/
theorem p1hs_loc_fam (hD : P1zfCharts D) (K : P1hsCen) {R : ℝ} (hR : 0 < R)
    (i : P1GIdx nN nT nC) :
    P1zfLoc (p1ggcPoly K.C.W hR) (p1hsMap K R D.d) (p1g2Psi D i).P (p1zfo D i) := fun _ q' hi =>
  p1hs_locAt_fam D K hR i hi (hD i q' (p1hs_gl_of_iso hi.some))

end Fam

/-- **`Ψ_u` and the smooth chart `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)`** of any atlas, weights and
admissible radius. -/
theorem p1hs_loc_smUnif (K : P1hsCen) {R : ℝ} (hR : 0 < R)
    {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) :
    P1zfLoc (p1ggcPoly K.C.W hR) (p1hsMap K R d) (p1SmUnif hA δ h0 hmono hr hrR d).P
      (fun z => ((p1SmUnif hA δ h0 hmono hr hrR d).obj z).1) := fun q q' hi => by
  have h₁ : p1hsOb K R d ⊆ ⋃ _ : Unit, p1hsOb K R d := subset_iUnion (fun _ : Unit => _) ()
  have a₁ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R d, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α :=
    fun α hα => p1hs_haut K R d α (iUnion_const (ι := Unit) (p1hsOb K R d) ▸ hα)
  have h₂ : p1SmOb hA δ h0 hmono hrR d ⊆ ⋃ _ : Unit, p1SmOb hA δ h0 hmono hrR d :=
    subset_iUnion (fun _ : Unit => _) ()
  have a₂ : ∀ α ∈ ⋃ _ : Unit, p1SmOb hA δ h0 hmono hrR d, ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := fun α hα =>
    p1ss_haut hA δ h0 hmono hrR d α (iUnion_const (ι := Unit) (p1SmOb hA δ h0 hmono hrR d) ▸ hα)
  exact p1zf_locAt_of_charts (Φ₁ := p1hsLift (haut := a₁) K hR h₁)
    (Φ₂ := p1ssLift hr hrR h₂ (haut := a₂)) hi ⟨_, p1hs_chartAt K hR h₁ q⟩
    (p1zf_sm_chartAt hr hrR h₂ q')

end Loc

/-! ## 4. Theorem 3.13 on the category of all these charts -/

section Thm

variable {ρ : P1zfRho} {X : P1zfPack} (hX : P1zfAdm ρ X.E) {κ : Type} (K : κ → P1hsCen)
  {R : κ → ℝ} (hR : ∀ k, 0 < R k)

include hX in
/-- **The local transition property for all pairs of charts.** -/
theorem p1hsU_hL : ∀ i j, i ≠ j → T4gLocalTrans (p1hsUOb X.E K R) (p1hsU_haut X.E K R)
    (p1hsUPsi X.E K hR i) (p1hsUPsi X.E K hR j) := by
  rintro (k | i) (k' | j) - <;> refine (p1zf_localTrans_iff _ _).2 ?_
  · exact p1hs_loc (K k) (K k') (hR k) (hR k') X.E.d
  · exact p1hs_loc_fam hX.charts (K k) (hR k) j
  · exact (p1hs_loc_fam hX.charts (K k') (hR k') i).symm
  · exact p1zf_cross hX.ok hX.ok hX.charts hX.charts i j

/-- The uniformizer construction. -/
abbrev p1hsUUC : (p1hsUcat X.E K R).UniformizerConstruction :=
  t4gUC _ _ (p1hsUOb_fin X.E K R) (p1hsUUnif X.E K hR)

include hX in
/-- **Memoir Theorem 3.13** for the charts of the family `X` and the smooth charts `Ψ_{K k}`,
`k ∈ κ`, for any set `κ` of centres and any radii. -/
theorem p1hsU_theorem_3_13 : Theorem_3_13 (p1hsUUC (X := X) K hR) (t4gCS _ _ _ _) :=
  t4g_theorem_3_13 (p1hsUUnif_hG X.E K hR) (p1hsU_hL hX K hR)

end Thm

end GWMemoir
